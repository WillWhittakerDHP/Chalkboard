# CE-598 Claude leg: specification map of four native features (+ Managed Agents, cross-cutting)

All statements are PER SPECIFICATION (docs read 2026-12-30). Nothing here was observed live. "not stated" = not found on the pages read.
Raw pages: `spec/raw/*.md` (file name = URL path after `/docs/en/`, `/` -> `_`). Lines marked **[inference]** combine two doc statements and are not said outright.

## Source tags
B = `https://platform.claude.com/docs/en`
| tag | URL |
|---|---|
| TS | B/agents-and-tools/tool-use/tool-search-tool |
| TC | B/agents-and-tools/tool-use/tool-use-with-prompt-caching |
| TR | B/agents-and-tools/tool-use/tool-reference |
| ST | B/agents-and-tools/tool-use/server-tools |
| SG | B/build-with-claude/skills-guide |
| SO | B/agents-and-tools/agent-skills/overview |
| SAPI | B/api/skills/{create,list,delete}, B/api/skills/versions/{create,list,delete} |
| MCP | B/agents-and-tools/mcp-connector |
| CE | B/agents-and-tools/tool-use/code-execution-tool |
| SR | B/build-with-claude/handling-stop-reasons |
| MSG | B/api/messages/create |
| PR | B/about-claude/pricing |
| RET | B/manage-claude/api-and-data-retention |
| FILES | B/build-with-claude/files |
| TCNT | B/build-with-claude/token-counting |
| VER | B/api/versioning |
| BETA | B/api/beta-headers |
| MID | B/build-with-claude/mid-conversation-system-messages |
| PFX | B/build-with-claude/preserved-thinking/prefix-checks |
| PC | B/build-with-claude/prompt-caching |
| MOD | B/models/overview and B/api/models/list |
| MA | B/managed-agents/overview, /skills, /mcp-connector |

## 0. Headline table

| Feature | Status | `anthropic-beta` | Type strings | ZDR |
|---|---|---|---|---|
| Tool search | GA (`status: stable`) | none | `tool_search_tool_regex_20251119`, `tool_search_tool_bm25_20251119` | eligible |
| Agent Skills (Messages) | GA | none (old `skills-2025-10-02` optional, changes response shapes) | `container.skills[].type`: `anthropic`\|`custom`; needs `code_execution_*` | not eligible |
| MCP connector | **beta** | one of `mcp-client-2026-11-21`, `mcp-client-2026-09-15`, `mcp-client-2025-11-20` | `mcp_servers[].type:"url"` + `tools[].type:"mcp_toolset"` | not eligible |
| Code execution | GA | none (legacy headers still accepted) | `code_execution_20250825`, `_20260120`, `_20260521` | not eligible |

Model lists (identical on TS, SG, SO, MCP, CE front matter "supportedModels"): claude-fable-5-2, claude-mythos-5-2, claude-fable-5-1, claude-mythos-5-1, claude-fable-5, claude-mythos-5, claude-mythos-preview, claude-opus-5-6, claude-opus-5-5, claude-opus-5, **claude-sonnet-5-6**, claude-sonnet-5-5, claude-sonnet-5, **claude-haiku-5-5**, claude-haiku-4-5-20251001, claude-opus-4-8, claude-opus-4-7, claude-opus-4-6, claude-sonnet-4-6, claude-opus-4-5-20251101.

Platforms (front matter of each page):
- Tool search: Claude API, Bedrock, Bedrock bedrock-runtime (InvokeModel, not Converse), Claude Platform on AWS, Google Cloud (Anthropic- and Google-managed), Foundry. All stable.
- Skills / Code execution: Claude API, Claude Platform on AWS, Google Cloud Anthropic-managed, Foundry hosted-on-Anthropic. (Skills: version-download endpoint unsupported on Foundry.)
- MCP connector: Claude API, Claude Platform on AWS, Google Cloud Anthropic-managed, Foundry. All beta. `mcp-client-2026-09-15` only on Claude API and Google Cloud Anthropic-managed (MCP §Required beta headers).

---

## 1. Tool search tool

### 1.1 Availability
- GA, no beta header; models/platforms as §0 (TS front matter). "Both tool search variants are available on Claude 4.5 and later models" (TS §Model compatibility).
- Not available in Managed Agents (TS §Availability > API support).

### 1.2 Minimal documented request (TS §Quick start, verbatim)
```bash
curl https://api.anthropic.com/v1/messages \
    -H "x-api-key: $ANTHROPIC_API_KEY" \
    -H "anthropic-version: 2026-10-21" \
    -H "content-type: application/json" \
    -d '{
      "model": "claude-opus-5-6",
      "max_tokens": 2048,
      "messages": [
        {
          "role": "user",
          "content": "What is the weather in San Francisco?"
        }
      ],
      "tools": [
        {
          "type": "tool_search_tool_regex_20251119",
          "name": "tool_search_tool_regex"
        },
        {
          "name": "get_weather",
          "description": "Get the weather at a specific location",
          "input_schema": {
            "type": "object",
            "properties": {
              "location": {"type": "string"},
              "unit": {
                "type": "string",
                "enum": ["celsius", "fahrenheit"]
              }
            },
            "required": ["location"]
          },
          "defer_loading": true
        },
        {
          "name": "search_files",
          "description": "Search through files in the workspace",
          "input_schema": {
            "type": "object",
            "properties": {
              "query": {"type": "string"},
              "file_types": {
                "type": "array",
                "items": {"type": "string"}
              }
            },
            "required": ["query"]
          },
          "defer_loading": true
        }
      ]
    }'
```
| Required part | If omitted |
|---|---|
| search entry `{"type": "tool_search_tool_{regex,bm25}_20251119", "name": "tool_search_tool_{regex,bm25}"}` | No search possible. Error for "deferred tools but no search tool" not stated. (TS §Tool definition) |
| at least one tool with `defer_loading` false (normally the search tool; never defer it) | 400 `invalid_request_error`: "At least one tool must have defer_loading=false. All tools cannot be deferred." (TS §Error handling) |
| full definition (`name`, `description`, `input_schema`) of every discoverable tool, in `tools`, **on every request** | 400: "Tool reference 'unknown_tool' not found in available tools" (TS §Error handling, §Deferred tool loading) |
| `defer_loading: true` on a tool | not an error: that tool loads into context immediately (TS §Deferred tool loading) |
| `anthropic-version`, `x-api-key` | general API requirements; error text not stated on pages read (VER) |

Constraint: a deferred tool cannot also carry `cache_control` -> 400 (TS §Prompt caching; TR §Tool definition properties).

### 1.3 Exposure
- Initially in context: only the search tool and non-deferred tools (TS §How tool search works, step 3). Deferred tools are excluded from the system-prompt prefix (TS §Deferred tool loading; TC §defer_loading and cache preservation).
- Are deferred tool *names* listed to the model? **Not stated** (docs say only search tool + non-deferred are in context). TS §Limits and best practices suggests adding a system-prompt line describing tool categories, which implies the model gets no automatic catalogue **[inference]**.
- Search = server-side. Both regex and BM25 search **tool names, descriptions, argument names, argument descriptions** (TS §Deferred tool loading).
- Regex: Claude writes Python `re.search()` patterns, case-insensitive, max 200 chars. BM25: natural language, max 500 chars (TS §Tool definition warnings).
- Returns `tool_reference` blocks, default up to 5; model may set `limit` 1-10,000 in its search input (TS §Understanding the response, §Limits).
- Expansion: API appends `tool_reference` inline and expands into full definition before passing to Claude; `input_examples` expand too. Expansion applies across history, so discovered tools stay usable without re-search (TS §Deferred tool loading, §Continuing the conversation, §Error handling note).
- Max deferred tools: 10,000 per request (TS §Limits).
- Toolsets (computer/browser) defer/expand as a unit, `defer_loading` in member `configs` (TS §Deferred tool loading).
- Strict mode: on Claude 5.5 and earlier, grammar builds from the full tool list, unaffected by deferral (TS same section).
- When docs recommend it: >=10 tools, >10k tokens of definitions, 200+ MCP tools; selection degrades past 30-50 tools; typical cut >85% of ~55k tokens (TS intro, §When to use). Vendor claims, unmeasured here.

### 1.4 Response anatomy (TS §Response format, verbatim)
```json
{
  "role": "assistant",
  "content": [
    {
      "type": "text",
      "text": "I'll search for tools to help with the weather information."
    },
    {
      "type": "server_tool_use",
      "id": "srvtoolu_01ABC123",
      "name": "tool_search_tool_regex",
      "input": {
        "pattern": "weather",
        "limit": 10
      }
    },
    {
      "type": "tool_search_tool_result",
      "tool_use_id": "srvtoolu_01ABC123",
      "content": {
        "type": "tool_search_tool_search_result",
        "tool_references": [{ "type": "tool_reference", "tool_name": "get_weather" }]
      }
    },
    {
      "type": "text",
      "text": "I found a weather tool. Let me get the weather for San Francisco."
    },
    {
      "type": "tool_use",
      "id": "toolu_01XYZ789",
      "name": "get_weather",
      "input": { "location": "San Francisco", "unit": "fahrenheit" }
    }
  ],
  "stop_reason": "tool_use"
}
```
- BM25 `input` carries `query` instead of `pattern` (TS §Understanding the response).
- Usage: no tool search field in `usage.server_tool_use` (TS §Usage).
- Caller CAN see: the pattern/query and `limit` the model chose; the names returned; which tool was then called.
- Caller CANNOT (per docs): see the expanded definition text the model received, scores, or ranking rationale; no field reports it (TS). Whether result order is rank order: not stated.
- Streaming: `server_tool_use` with `input_json_delta`, then whole `tool_search_tool_result` block (TS §Streaming).

### 1.5 Continuation
- Echo assistant content unchanged incl. `server_tool_use` + `tool_search_tool_result`; add `tool_result` for the discovered client tool; send the same `tools` array (TS §Continuing the conversation).
- Never send a `tool_result` for a `srvtoolu_` id -> request rejected (same; error text not stated).
- Empty match -> success with empty `tool_references`, not an error (same).
- In-band errors (HTTP 200) (TS §Tool result errors, verbatim):
```json
{
  "type": "tool_search_tool_result",
  "tool_use_id": "srvtoolu_01ABC123",
  "content": {
    "type": "tool_search_tool_result_error",
    "error_code": "invalid_tool_input",
    "error_message": "Invalid regular expression pattern: missing ) at position 1"
  }
}
```
  Codes: `invalid_tool_input` (bad regex / >200 chars), `unavailable` (incl. timeout), `too_many_requests`, `execution_time_exceeded` (listed but "not returned by tool search").
- Custom client-side search: your own tool returns an ordinary `tool_result` whose content is `tool_reference` blocks; every referenced name must be declared in `tools` (TS §Custom tool search implementation):
```json
{
  "type": "tool_result",
  "tool_use_id": "toolu_your_tool_id",
  "content": [{ "type": "tool_reference", "tool_name": "discovered_tool_name" }]
}
```
  (Gives full control of retrieval and full observability of what was chosen. Architecturally relevant.)
- Caching: discovery appends, so the cached prefix is preserved (TC §defer_loading and cache preservation). Changing tool definitions invalidates the whole cache (TC §What invalidates your cache) and, on preserved-thinking models, can 400 (TC §Changes that can also cause a 400 error).

### 1.6 Billing / retention
- Not separately metered; loaded definitions count as input tokens (TS §Usage). Unloaded deferred definitions' billing: not stated explicitly (`defer_loading` "controls what enters the context window", TS §Deferred tool loading).
- ZDR eligible (restrictions for Covered Models); "tool definitions... searched in memory per call and nothing is stored after the response"; HIPAA not eligible (TS §Data handling; RET §Platform features).
- Nothing persists, nothing to delete.

### 1.7 Open questions for live probes
- Does the model see any names/catalogue of deferred tools before searching? (ask it to list tools; compare input_tokens).
- input_tokens with N deferred tools vs none: exactly zero marginal cost?
- Token cost of one expanded `tool_reference`; is it re-billed (cached) every later turn? Where does a cache breakpoint land relative to it?
- BM25/regex tie order, field weighting, behaviour of `limit` > matches; does regex match nested property names?
- Error text when tools are deferred and no search tool is present.
- Can the model call a deferred tool it never discovered (guessing the name)?

---

## 2. Agent Skills via the Messages API

### 2.1 Availability
- GA; "The Skills API is out of beta and needs no beta header" (SG §Migrate from skills-2025-10-02). Models/platforms §0 (SG, SO front matter). Model must support code execution (SG §Prerequisites).

### 2.2 Minimal documented request (SG §Container parameter, verbatim)
```bash
curl https://api.anthropic.com/v1/messages \
    -H "x-api-key: $ANTHROPIC_API_KEY" \
    -H "anthropic-version: 2026-10-21" \
    -H "content-type: application/json" \
    -d '{
      "model": "claude-opus-5-6",
      "max_tokens": 4096,
      "container": {
        "skills": [
          {
            "type": "anthropic",
            "skill_id": "pptx",
            "version": "latest"
          }
        ]
      },
      "messages": [{
        "role": "user",
        "content": "Create a presentation about renewable energy"
      }],
      "tools": [{
        "type": "code_execution_20250825",
        "name": "code_execution"
      }]
    }'
```
| Required part | If omitted |
|---|---|
| `container.skills[]` with `type`, `skill_id` (`skill_id` 1-64 chars) | no skill loaded; error not stated (SG §Using Skills in Messages; MSG §Body parameters > container) |
| `version` | optional; omitted = `latest` (SG §Version management strategy) |
| code execution tool in `tools` (`name` must be `code_execution`) | required (SG §Prerequisites; SO §Claude API); error text **not stated** |
| beta header | none needed |

The quickstart uses `code_execution_20260521`; "any current code execution tool version satisfies the Skills requirement" (B/agents-and-tools/agent-skills/quickstart).

### 2.3 Upload / manage
- `POST /v1/skills`, multipart field `files[]` (repeatable; filename carries path), optional `display_name` (<=255, non-unique). Zip or individual files; `SKILL.md` at upload root or at top of a single enclosing folder (SG §Creating a Skill; SAPI create). Note SAPI create says "All files must be in the same top-level directory and must include a SKILL.md file at the root of that directory" whereas SG allows root-level SKILL.md.
```bash
curl -X POST "https://api.anthropic.com/v1/skills" \
    -H "x-api-key: $ANTHROPIC_API_KEY" \
    -H "anthropic-version: 2026-10-21" \
    -F "files[]=@financial_skill/SKILL.md;filename=financial_skill/SKILL.md" \
    -F "files[]=@financial_skill/analyze.py;filename=financial_skill/analyze.py"
```
- Response (SAPI create):
```json
{
  "id": "skill_01JAbcdefghijklmnopqrstuvw",
  "created_at": "2024-10-30T23:58:27.427722Z",
  "display_name": "display_name",
  "latest_version_id": "latest_version_id",
  "source": {
    "type": "custom"
  },
  "type": "skill",
  "updated_at": "2024-10-30T23:58:27.427722Z"
}
```
- `source.type`: `custom`, `anthropic`, `anthropic_example`, `plugin` (SAPI create).
- New version: `POST /v1/skills/{id}/versions` (same `files[]`). Full snapshot, not delta; `name` must match (SG §Versioning). Version object: `id` (`skver_…`), `name`, `description`, `skill_id` (SAPI versions/create).
- List: `GET /v1/skills?source=custom`, `limit` 1-1000 default 20, `page`/`next_page`; versions newest first (SG §Listing, §Migrate table).
- Delete: `DELETE /v1/skills/{id}` deletes all versions; deleting the only version via `DELETE .../versions/{v}` -> 400 (SG §Deleting a Skill, §Migrate table). Response `{"type":"skill_deleted","skill_id":…}` (SAPI delete).
- Upload error codes include `storage_quota_exceeded`, `organization_on_hold`, `cmek_key_disabled` (SAPI create §Errors).
- Scope: **workspace-wide**; any API key in the workspace can read, use, delete every custom skill (SG §Managing custom Skills warning). `latest` means anyone's upload changes production; pin for production (SG §Version management strategy).

### 2.4 Format and limits
- `SKILL.md` YAML frontmatter: `name` <=64, lowercase/digits/hyphens, no XML tags, no reserved words `anthropic`/`claude`; `description` non-empty <=1,024, no XML tags (SG §Limits; SO §Skill structure).
- Max 20 skills per request; upload <30 MB uncompressed (SG §Request limits). Managed Agents: 500 per session (MA skills §Attach skills).
- Anthropic skills: `pptx`, `xlsx`, `docx`, `pdf`; versions are dates e.g. `20251013` or `latest` (SG §Using Skills table).
- Pre-built list: SO §Available Skills.

### 2.5 Exposure (progressive disclosure; SO §How Skills work, SG §How Skills are loaded)
| Level | When | Token cost | Content |
|---|---|---|---|
| 1 metadata | always, in system prompt | ~100 tokens per skill | `name`, `description` |
| 2 instructions | when triggered | under 5k tokens (guidance) | `SKILL.md` body |
| 3 resources/code | as needed | none until accessed | other files; scripts run via bash, only output enters context |
- Files are copied into the container at `/skills/{skill-name}/` (dir = skill `name`, not `skill_…` id) (SG §How Skills are loaded).
- Body is read by Claude **with bash** from the filesystem (`cat pdf-processing/SKILL.md`); bundled files likewise via further bash commands (SO §How Claude accesses Skill content). The SO diagram shows `/mnt/skills/pdf/SKILL.md`, which differs from SG's `/skills/{name}/` (doc inconsistency; probe).
- Skills render into the system prompt in a fixed order; changing the list breaks the cache; with `latest`, a new version changing the description invalidates (SG §Prompt caching considerations).
- Authoring guidance (B/agents-and-tools/agent-skills/best-practices): only metadata is pre-loaded; keep references one level deep and body concise (read that page before authoring).
- Env: no network, no runtime package install, fresh container unless id passed (SG §Environment constraints).

### 2.6 Response anatomy
- No skill-specific content block is documented. Activity appears as code-execution blocks (`server_tool_use` `bash_code_execution` / `text_editor_code_execution` and their results; §4.4).
- Top-level `container` (MSG §Returns):
```json
"container": {
    "id": "container_011CpZohnwH4vuy7gazohgSP",
    "expires_at": "2019-12-27T18:11:19.117Z",
    "skills": [
      {
        "skill_id": "pdf",
        "type": "anthropic",
        "version": "latest"
      }
    ]
  }
```
  MSG describes `skills[].version` as "The resolved version: a skill version ID for custom skills", yet the example shows `"latest"`. Probe.
- Generated files: `file_id` entries inside bash result blocks; download via Files API (SG §Downloading generated files).
- Usage: no skill field. `usage.server_tool_use.code_execution_requests` per CE §Usage and pricing (see §6 disagreement).
- Observability: caller can see the skills mounted (`container.skills`) and every bash/editor command and its stdout. **[inference]** so a read of `SKILL.md` or a reference file is visible as the command that did it. Docs do not say there is any separate "skill triggered" signal, nor that metadata rendering is exposed.

### 2.7 Continuation
- Reuse container: `"container": {"id": "...", "skills": [...]}` plus history (SG §Multi-turn conversations). Without the id a new container is used and files are lost.
- The SG multi-turn SDK example carries forward only assistant **text** ("container.id carries the execution state"), dropping tool/thinking blocks. PFX §What must stay the same says send each assistant turn back exactly as returned (leaving out all thinking is allowed, a gap in the middle is not). For `pause_turn` SG says pass back as-is.
- `pause_turn`: pass response back as-is, same `container` object incl. id and skills (SG §Long-running operations; §4.6 below).
- Errors: container/expiry as §4; skill-specific error codes in Messages: not stated (SG §Error handling only shows catching a 400 whose message mentions skill).

### 2.8 Billing / retention
- Metadata, bodies and outputs are tokens in context; execution billed as code execution (§4.7). No separate skill fee stated (PR has none).
- **Not ZDR/HIPAA eligible**; "Skill definitions and execution data are retained according to Anthropic's standard data retention policy" (SG §Data retention; SO §Data retention).
- Persists: uploaded skills + versions (delete via API), generated files (Files API, until deleted or expired), container data (<=30 days).
- Audit: creation/deletion in Compliance API Activity Feed if enabled (SG §Audit logging). No Console/API content scanning for API-uploaded skills (SO §Security considerations). Security: only trusted sources (SO).

### 2.9 Open questions
- Exact system-prompt rendering and token cost per skill (description length vs cost).
- Mount path (`/skills/` vs `/mnt/skills/`) and whether the model reads with `bash_code_execution` or `text_editor_code_execution view`.
- Does `container.skills[].version` echo `latest` or the resolved id?
- Reliability of triggering: how often is a relevant skill's body not read? (the caller can measure from commands).
- Error on: unknown skill_id, >20 skills, skills without code execution, duplicate names between two skills (same mount dir).
- Is billing for execution time incurred by merely mounting skills with no tool call (files-preload rule, §4.7)?
- Does the skills list change on turn 2 with a reused container re-mount files?

---

## 3. MCP connector (beta)

### 3.1 Availability
- Beta; one `mcp-client-*` header; models/platforms §0. `mcp-client-2025-04-04` deprecated (MCP intro). Combining `2026-11-21` with another `mcp-client` header -> 400 (MCP §Choose an MCP beta header).
- Front matter `betaHeader: mcp-client-2026-11-21`; the basic example still sends `2025-11-20`.

| Header | Pinned tool lists | Images from tools |
|---|---|---|
| `mcp-client-2026-11-21` | Yes | Yes (some left out) |
| `mcp-client-2026-09-15` | Yes | No |
| `mcp-client-2025-11-20` | No | No |
(MCP §Choose an MCP beta header)

### 3.2 Minimal documented request (MCP §Basic example, verbatim)
```bash
curl https://api.anthropic.com/v1/messages \
    -H "Content-Type: application/json" \
    -H "X-API-Key: $ANTHROPIC_API_KEY" \
    -H "anthropic-version: 2026-10-21" \
    -H "anthropic-beta: mcp-client-2025-11-20" \
    -d '{
      "model": "claude-opus-5-6",
      "max_tokens": 1000,
      "messages": [{"role": "user", "content": "What tools do you have available?"}],
      "mcp_servers": [
        {
          "type": "url",
          "url": "https://example-server.modelcontextprotocol.io/sse",
          "name": "example-mcp",
          "authorization_token": "YOUR_TOKEN"
        }
      ],
      "tools": [
        {
          "type": "mcp_toolset",
          "mcp_server_name": "example-mcp"
        }
      ]
    }'
```
| Required part | If omitted / violated |
|---|---|
| beta header | not stated for MCP. (Invalid beta name -> 400 "Unexpected value(s) `…` for the `anthropic-beta` header…", BETA §Error handling.) |
| `mcp_servers[].type` = `url` (only value) | required (MCP §Field descriptions) |
| `.url` starting `https://` | required |
| `.name` unique | required; referenced by exactly one toolset |
| `.authorization_token` | optional (OAuth bearer) |
| `tools[] mcp_toolset` with `mcp_server_name` | validation error: "Every MCP server defined in `mcp_servers` must be referenced by exactly one MCPToolset" (MCP §Validation rules); error text not stated |
| toolset naming an undefined server | rejected ("Server must exist"); text not stated |
| `configs` key naming a tool the server lacks | **accepted** (MCP §Validation rules) |
| server name charset (Opus 5.6, Sonnet 5.6) | 400, error code `mcp_server_name_invalid` for empty/too long/unsupported chars e.g. `localhost:8080`; also applies to echoed `mcp_tool_use` blocks. Use ASCII letters, digits, `-`, `_` |

- Org admin switch off -> requests with `mcp_servers` fail `organization_mcp_servers_disabled` (MCP §Turn off the MCP connector).

### 3.3 Server, transport, scope, auth
- Only **tool calls** of MCP are supported (not resources/prompts) (MCP §Limitations). SDK client-side helpers cover prompts/resources/stdio (§Client-side MCP helpers).
- Server must be publicly exposed over HTTP; Streamable HTTP and SSE; no local STDIO (§Limitations).
- Auth: you run OAuth and refresh; pass `authorization_token` (§Authentication).
- Multiple servers: one definition + one toolset each (§Multiple MCP servers).
- No custom headers or tool-approval step is documented for the Messages connector (not stated).

### 3.4 `mcp_toolset` config (MCP §MCP toolset configuration)
Fields: `type`, `mcp_server_name` (required); `default_config`, `configs{tool_name:{…}}`, `cache_control`, `tools` (pinned list). Per tool: `enabled` (default true), `defer_loading` (default false: "If true, tool description is not sent to the model initially. Used with Tool search tool"). Precedence: `configs` > `default_config` > system defaults. Not supported on toolset: `strict`, `allowed_callers` (TR §Tool definition properties).
```json
{
  "type": "mcp_toolset",
  "mcp_server_name": "google-calendar-mcp",
  "default_config": { "enabled": false, "defer_loading": true },
  "configs": {
    "search_events": { "enabled": true, "defer_loading": false },
    "list_events": { "enabled": true }
  }
}
```
Allowlist = `default_config.enabled:false` + enable in `configs`; denylist = disable in `configs` (§Common configuration patterns).

### 3.5 Exposure
- By default every enabled tool of the server is loaded into context up front (defaults `enabled:true`, `defer_loading:false`).
- With tool search: set `defer_loading` in `default_config` or per tool; do not put it on individual tool definitions (TS §MCP integration). You must also declare a tool search tool (and "at least one non-deferred tool" applies, TS §Error handling) **[inference for MCP case]**.
- `cache_control` on the toolset lands on the last expanded tool; tool order within a toolset is not controllable (TC §cache_control on tool definitions).
- Tool list is fetched by the API each time unless recorded/pinned. With `2026-09-15`/`2026-11-21`, response starts with `mcp_tool_listing` per server asked (MCP §Pin an MCP server's tool list, verbatim):
```json
{
  "type": "mcp_tool_listing",
  "mcp_server_name": "example-mcp",
  "tools": [
    {
      "name": "echo",
      "description": "Returns the text it receives.",
      "input_schema": {
        "type": "object",
        "properties": { "text": { "type": "string" } },
        "required": ["text"]
      }
    }
  ]
}
```
  Echo it back (keep same header) and the API reuses it; or copy `tools` into the toolset (`"tools": [...]`) and the server is not asked. Under `2025-11-20` no listing block is documented, so the caller cannot see the fetched list **[inference]**.

### 3.6 Response anatomy (MCP §Response content types, verbatim)
```json
{
  "type": "mcp_tool_use",
  "id": "mcptoolu_014Q35RayjACSWkSj4X2yov1",
  "name": "echo",
  "server_name": "example-mcp",
  "input": { "param1": "value1", "param2": "value2" }
}
```
```json
{
  "type": "mcp_tool_result",
  "tool_use_id": "mcptoolu_014Q35RayjACSWkSj4X2yov1",
  "is_error": false,
  "content": [
    {
      "type": "text",
      "text": "Hello"
    }
  ]
}
```
- `content`: `text` and (with 11-21) base64 `image` blocks (§Get images). Images left out without 11-21, on tool error, Claude 4.7 and earlier, ZDR/CMEK orgs, etc. (§Handle images that the API leaves out).
- Usage: no MCP-specific field stated.
- Caller can see: listing (new headers), each call's server, name, input, result, is_error. Cannot see (not stated): raw JSON-RPC, latency, server-side logs, what defer/search expanded beyond `tool_reference` names (whether `tool_reference.tool_name` for MCP tools is namespaced: not stated).

### 3.7 Continuation
- Echo assistant content unchanged, same beta header; with images, a different `mcp-client` header -> 400 (§Continue a conversation that has images).
- Prefix check: on preserved-thinking models, a changed server tool list counts as a history edit and the next request can 400; pin it (PFX §Who the prefix check affects; MCP §Pin; B/models/sonnet-5-6/whats-new-sonnet-5-6 §Editing earlier turns returns an error by default).
- Client tool + MCP call in the same turn: `stop_reason:"tool_use"`, `mcp_tool_use` has no result yet; reply with only `tool_result` blocks; result arrives next response (ST §Mixing server tools and client tools; SR §When a server tool is still waiting).
- `pause_turn` applies to server-tool loops (§4.6); specifics for MCP calls not stated.
- Add a server mid-conversation: headers `inline-tools-2026-09-15` + `mcp-client-2026-09-15|11-21`, keep `mcp_servers`, append system message `tool_addition` with `definition` = `mcp_toolset` (MID §Add an MCP server mid-conversation).
- MCP error result shape: `is_error: true` on `mcp_tool_result` (field shown); error codes for unreachable server/bad token in Messages: not stated.

### 3.8 Billing / retention
- Tool definitions, calls and results are tokens; no separate connector fee stated (PR has none). Batch priced same as standard (§Batch requests).
- **Not ZDR/HIPAA eligible**; tool definitions and results retained per standard policy (§Data retention; RET §Platform features).
- Nothing to delete on the API side is documented; third-party MCP server retention is its own.

### 3.9 Open questions
- Errors (status, text) for: missing toolset, unreachable server, bad token, missing beta header, server tool error vs transport error.
- Are MCP tool names namespaced toward the model, and in `tool_reference`? Collisions across servers or with client tools?
- Does the API list tools on every request (latency; is listing charged in input_tokens when all disabled)?
- All-deferred toolset with tool search: does search cover MCP argument descriptions identically?
- Is there a timeout / result size limit per MCP call? Not stated.

---

## 4. Code execution tool and containers

### 4.1 Availability
- GA; none of the three versions needs a beta header (CE §Tool versions). `_20250825` bash+files; `_20260120` adds REPL persistence + programmatic tool calling; `_20260521` same runtime, description mentions 90 s cell limit. Haiku 4.5 lacks PTC/REPL. Legacy `code_execution_20250522` (beta `code-execution-2025-05-22`).
- Check support via Models API `capabilities.server_tools.code_execution.supported`, not `capabilities.code_execution` (which means PTC) (CE §Tool versions; MOD §Using the Models API).

### 4.2 Minimal documented request (CE §Quick start, verbatim)
```bash
curl --fail-with-body -sS https://api.anthropic.com/v1/messages \
    -H "x-api-key: $ANTHROPIC_API_KEY" \
    -H "anthropic-version: 2026-10-21" \
    -H "content-type: application/json" \
    -d '{
      "model": "claude-opus-5-6",
      "max_tokens": 4096,
      "messages": [
        {
          "role": "user",
          "content": "Use the code execution tool to calculate the mean and standard deviation of [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]"
        }
      ],
      "tools": [
        {
          "type": "code_execution_20250825",
          "name": "code_execution"
        }
      ]
    }'
```
Required: both fields fixed; `name` must be `code_execution` (CE §Tool definition). Omission error text: not stated.

### 4.3 Exposure
- Model gets two sub-tools: `bash_code_execution`, `text_editor_code_execution` (CE §Tool definition). Model does **not** receive the result's `content` file list (CE §How generated files are captured).
- Files input: Files API upload + `{"type":"container_upload","file_id":…}` block (CE §Upload and analyze). Outputs: only top-level files in per-call `$OUTPUT_DIR` are returned as `file_id` (same section).
- Sandbox: Python 3.11, x86_64 Linux, 5 GiB RAM, 5 GiB disk, 1 CPU, no internet; preinstalled libs only (CE §Containers).

### 4.4 Response anatomy (CE §Response format, verbatim)
```json
{
  "type": "server_tool_use",
  "id": "srvtoolu_01B3C4D5E6F7G8H9I0J1K2L3",
  "name": "bash_code_execution",
  "input": {
    "command": "ls -la | head -5"
  }
},
{
  "type": "bash_code_execution_tool_result",
  "tool_use_id": "srvtoolu_01B3C4D5E6F7G8H9I0J1K2L3",
  "content": {
    "type": "bash_code_execution_result",
    "stdout": "total 24\ndrwxr-xr-x 2 user user 4096 Jan 1 12:00 .\ndrwxr-xr-x 3 user user 4096 Jan 1 11:00 ..\n-rw-r--r-- 1 user user  220 Jan 1 12:00 data.csv\n-rw-r--r-- 1 user user  180 Jan 1 12:00 config.json",
    "stderr": "",
    "return_code": 0,
    "content": []
  }
}
```
```json
{
  "type": "server_tool_use",
  "id": "srvtoolu_01C4D5E6F7G8H9I0J1K2L3M4",
  "name": "text_editor_code_execution",
  "input": { "command": "view", "path": "config.json" }
},
{
  "type": "text_editor_code_execution_tool_result",
  "tool_use_id": "srvtoolu_01C4D5E6F7G8H9I0J1K2L3M4",
  "content": {
    "type": "text_editor_code_execution_view_result",
    "file_type": "text",
    "content": "{\n  \"setting\": \"value\",\n  \"debug\": true\n}",
    "num_lines": 4,
    "start_line": 1,
    "total_lines": 4
  }
}
```
(Second block: `input` reflowed to one line; values unchanged.) Also `…_create_result {is_file_update}`, `…_str_replace_result {old_start, old_lines, new_start, new_lines, lines}`.
- Top-level `container {id, expires_at}` (CE §Tool definition); `skills` added when skills loaded.
- Usage (CE §Usage and pricing): `"server_tool_use": {"code_execution_requests": 1}`. MSG's `ServerToolUsage` schema lists only `web_fetch_requests`, `web_search_requests`.
- Error block: `content: {"type":"bash_code_execution_tool_result_error","error_code":"unavailable"}`. Codes: `unavailable`, `execution_time_exceeded`, `invalid_tool_input`, `too_many_requests`; bash `output_file_too_large`; editor `file_not_found` (CE §Errors).

### 4.5 Containers
- New container per request unless `"container": "<id>"` (plain string; CE §Container reuse) or `{"id":…, "skills":[…]}` (SG). Schema allows string or object (MSG §container).
- Expire 30 days after creation; checkpointed after ~5 min idle and restored on use within the window; `expires_at` is a shorter rolling value, not the 30-day limit (CE §Container reuse).
- Expired container -> error; resend without `container` (CE §Errors). Error shape not stated.
- Scoped to the workspace (CE §Networking and security).
- PTC: while a call awaits your result, container id is mandatory; pending call times out after ~4 min (B/agents-and-tools/tool-use/programmatic-tool-calling §Container lifecycle area).

### 4.6 `pause_turn` (SR §pause_turn; ST §The server-side loop and pause_turn; CE §pause_turn)
- Cause: server-side sampling loop hits iteration limit, default 10 per request.
- Continue: keep earlier messages, append response `content` unchanged as assistant (incl. any unanswered `server_tool_use`), **no user message after**, same `tools`, send container id. Missing a needed tool -> validation error. A continuation returns only new content: keep every paused response in order or risk 400 / lost work. Cap the loop.
- With Resumable Messages beta, continue via resumption token (same sections).
- Mixed client+server call: `stop_reason` is `tool_use`, not `pause_turn`; reply only `tool_result` blocks; dropping the waiting server tool -> 400 "…but no `web_fetch` tool was provided" (ST §Mixing).

### 4.7 Billing / retention (CE §Usage and pricing, §Data retention; PR §Code execution tool)
- Billed by execution time, separately from tokens; minimum 5 minutes; 1,550 free hours/org/month; then $0.05/hour per container. Free when `web_search_20260209+` or `web_fetch_20260209+` is in the request. Files in request -> billed even if tool not called. Tool-use system prompt tokens apply (§6).
- Not ZDR/HIPAA; container data retained up to 30 days; Files API outputs persist until deleted. No container-delete endpoint is documented on pages read.

### 4.8 Open questions
- Is billable time per-container or per request (min 5 min applied how often on reuse)? Not stated.
- Exact value of rolling `expires_at`; error for expired/foreign/malformed container id.
- Does the API ever expose billed execution time per request? No field documented.

---

## 5. Managed Agents (brief)
- Beta, header `managed-agents-2026-04-01` on `/v1/agents`, `/v1/sessions`, `/v1/environments`; a hosted harness (Agent, Environment, Session, Events), built-in bash/file/web tools, compaction and caching (MA overview §Core concepts, §Beta access).
- Skills: agent `skills[]` (`type`, `skill_id`, `version` default latest), max 500 per session, or repo `.claude/skills/<name>/SKILL.md` discovered at session start (MA skills). MCP: agent `mcp_servers[]` (no tokens) + `mcp_toolset`; credentials from vaults at session creation (MA mcp-connector). Tool search: **not available** (TS §Availability).
- Lifecycle: stateful; history, sandbox state, outputs stored server-side; transcripts persist until you delete sessions; files deleted separately. Not ZDR (except self-hosted under Legacy ZDR), not HIPAA (MA overview §Beta access; RET §Managed Agents features).
- Billing: tokens at model rates (cache multipliers apply; no batch discount) + $0.08 per session-hour while `running` (idle free); replaces container-hour billing (PR §Claude Managed Agents pricing).

---

## 6. Cross-cutting

### 6.1 Prices, USD per MTok (PR §Model pricing)
| Model | input | 5m write | 1h write | cache hit | output | batch in/out |
|---|---|---|---|---|---|---|
| claude-haiku-5-5 (prompt <=100k) | 0.10 | 0.125 | 0.20 | 0.01 | 0.50 | 0.05 / 0.25 |
| claude-haiku-5-5 (prompt >100k) | 0.50 | 0.625 | 1.00 | 0.05 | 2.50 | 0.25 / 1.25 |
| claude-sonnet-5-6 | 2 | 2.50 | 4 | 0.10 (0.05x) | 10 | 1 / 5 |
| claude-opus-5-6 | 4 | 5 | 8 | 0.20 (0.05x) | 20 | 2 / 10 |
- Write multipliers 1.25x (5m), 2x (1h) (PR §Prompt caching). Haiku 5.5 tier is set by whole prompt length incl. cache reads/writes (PR §Long context pricing). All three: 1M context, 128K max output, default effort `medium` (MOD / model overview pages). Thinking is adaptive-always-on for Opus 5.6 and Sonnet 5.6 (MOD).
- Tool-use system prompt tokens (PR §Tool use pricing): Opus 5.6 **285**, Sonnet 5.6 **285** (auto/none; any/tool cell empty), Haiku 5.5 **286** auto/none, **406** any/tool. Bash client tool +325.
- Minimum cacheable prefix (PC §Cache limitations): **512 tokens** for Opus 5.6, Sonnet 5.6, Haiku 5.5. Below minimum: silently not cached. TTL 5 min default, 1h optional; entry usable only after first response starts. Server tool results get an automatic 5m breakpoint when the request has any `cache_control` (TC §Server tool results are cached automatically).
- Tool search: no separate fee (TS §Usage). Code execution: §4.7. Files API ops free; file content billed as input when used (FILES §Usage and billing). Limits: 500 MB/file, 1 TB/org storage (FILES §Error handling); `expires_in_seconds` 3,600-7,776,000 (§File expiration). Only skill/code-execution-created files are downloadable (§Downloading a file).

### 6.2 Data retention / ZDR (RET §Feature eligibility)
| Feature | ZDR | HIPAA | What is kept |
|---|---|---|---|
| Messages, token counting, prompt caching | Yes | Yes | cache reps in memory only |
| Tool search | Yes | No | nothing after response |
| Mid-conversation system messages | Yes | Yes | nothing |
| Skills (`/v1/skills`, messages with skills) | No | No | standard policy |
| Files API | No | No | until deleted/expired |
| MCP connector | No | No | standard policy |
| Code execution / PTC | No | No | container data up to 30 days |
| Managed Agents | No | No | until deleted |
- **Covered Models** (30-day retention required unless exempt): Fable 5/5.1/5.2, Mythos 5/5.1/5.2, **claude-opus-5-6**. Sonnet 5.6 and Haiku 5.5 not listed. Violation: 400 "In order to access this model, your organization or workspace must have data retention enabled." (RET §Model-specific data retention requirements).
- Trust-and-safety flagged content may be retained up to 2 years regardless (RET §Retention regardless of arrangement).

### 6.3 Models API (MOD; B/api/models/list)
- `GET /v1/models` (`limit` 1-1000 default 20, `after_id`, `before_id`, `lifecycle[]`), `GET /v1/models/{id}`.
- Fields: `id`, `display_name`, `created_at`, `lifecycle`, `deprecated_at`, `max_input_tokens`, `max_tokens`, `capabilities{ async_tools, batch, citations, code_execution, context_management{…}, effort{low,medium,high,xhigh,max}, image_input, pdf_input, server_tools{code_execution,web_search}, structured_outputs, thinking{types{adaptive,between_tools,disabled,enabled}} }`.
- **No capability flag for tool search, MCP connector, or Skills.**

### 6.4 count_tokens (`POST /v1/messages/count_tokens`; TCNT §How to count)
- Free, separate RPM limit; estimate; no caching logic.
- **Returns `invalid_request_error` for server tools (incl. tool search, code execution), the MCP connector, and url/file image/document sources.** So exposure costs of tool search/MCP/Skills can only be measured from real `usage`. No `container` parameter appears in its reference.

### 6.5 `anthropic-version` (VER §Version history)
- `2026-10-21` (latest; document blocks in assistant -> 400; `temperature`/`top_p`/`top_k` removed: 400), `2023-06-01`, `2023-01-01` (initial). Required header; which older values remain accepted: history listed, no explicit "valid set" statement. On Bedrock, 2026-10-21 only for 4.7+.

### 6.6 Beta header mechanics (BETA)
- Comma-separated or repeated headers. Unknown/unentitled beta -> 400 "Unexpected value(s) `invalid-beta-name` for the `anthropic-beta` header. Please consult our documentation at platform.claude.com/docs or try again without the header."

### 6.7 Mid-conversation `role:"system"` and tool changes (MID) (architecture-relevant)
- GA on: fable/mythos 5.x, opus-5-6, 5-5, 5, **sonnet-5-6**, 5-5, **haiku-5-5**, opus-4-8 (not Sonnet 5). No beta header for text.
- Placement: not first; directly after a `user` turn (incl. tool_results) or an assistant turn ending in a server tool result; before an `assistant` turn or end of array (§Limitations). Content is operator-authority: never put untrusted text there.
- Tool changes beta: `inline-tools-2026-09-15` (also define-by-value) or `mid-conversation-tool-changes-2026-07-01`. `tool_addition`/`tool_removal` blocks in a system message; references `tool_reference{name}`, `mcp_tool_reference{server_name,name}`, `mcp_toolset_reference{server_name}`. A `defer_loading:true` tool is withheld until a `tool_addition` surfaces it (§Mid-conversation tool changes). So the **caller** can load tools deterministically, without tool search, preserving the cached prefix.
- Not allowed directly after a paused turn.

### 6.8 Prefix check on thinking blocks (PFX; architecture-relevant)
- Models: fable/mythos 5.1+, opus 5.5/5.6, sonnet 5.5/5.6, haiku 5.5. Changing `system`, `tools`, or any earlier message invalidates later thinking; outcome (400 vs drop) depends on model; on Sonnet 5.6 it is a 400 by default ("The block is bound to a different conversation", B/api/errors §Thinking block bound to a different conversation; escape: beta `thinking-binding-controls-2026-08-01`, `thinking.block_binding.prefix_mismatch_behavior:"drop_block"`).
- Design rule: append-only history; build `system`+`tools` once; updates as new messages.

---

## 7. Disagreements: bundled `claude-api` skill (2.1.358) vs live docs, and live-vs-live
Bundled vs live: no factual contradiction found in the lines checked (tool-use-concepts.md, platform-availability.md, managed-agents-*). Lags/narrowings:
- tool-use-concepts §MCP Connector presents `mcp-client-2025-11-20` as "the" flag (then recommends `2026-09-15` for multi-turn). Live lists three, including `2026-11-21` (images) which that section omits.
- tool-use-concepts Skills example uses `code_execution_20260521`; live SG examples use `_20250825` (both valid).
- platform-availability MCP row: beta on 3 of its 5 platform columns, consistent with live.

Live-vs-live:
1. MCP front matter beta header `2026-11-21` vs basic example `2025-11-20`.
2. Skills mount path `/skills/{name}/` (SG) vs `/mnt/skills/pdf/` (SO diagram).
3. `container.skills[].version`: "resolved version ID" vs example `"latest"` (MSG).
4. SKILL.md at upload root allowed (SG) vs "same top-level directory" (SAPI).
5. `usage.server_tool_use.code_execution_requests` (CE) absent from MSG `ServerToolUsage` schema.
6. SG multi-turn example drops non-text blocks vs PFX "send back exactly".

## 8. Documented failure modes worth reproducing
**Tool search**
1. Every tool `defer_loading:true` (incl. search tool) -> 400 "At least one tool must have defer_loading=false. All tools cannot be deferred."
2. Referenced tool missing from `tools` (e.g. custom search returns an undeclared name; or drop a discovered definition on turn 2) -> 400 "Tool reference 'unknown_tool' not found in available tools".
3. `tool_result` for a `srvtoolu_` id -> rejected (text not stated).
4. `cache_control` on a deferred tool -> 400.
**Skills**
1. Omit code execution tool (required; error not stated).
2. 21 skills (max 20; error not stated).
3. Delete a skill's only version -> 400.
4. `name` containing `claude`/`anthropic` or `description` >1,024 chars at upload (rule documented; error text not stated).
**MCP**
1. `mcp_servers` without matching `mcp_toolset` -> validation error.
2. Server name `localhost:8080` on sonnet-5-6 -> 400 `mcp_server_name_invalid` (no live server needed **[inference]**: name validation).
3. Two `mcp-client` headers incl. `2026-11-21` -> 400.
4. Drop beta header (behaviour not stated); unpinned list changes between turns -> prefix-check 400.
**Code execution / continuation**
1. Omit `container` id on continuation -> new container, earlier files silently lost (no error).
2. Resume a waiting server tool with that tool removed from `tools` -> 400 "…but no `…` tool was provided".
3. PTC pending call without container id -> rejected.
4. count_tokens with tool search / MCP / code execution -> `invalid_request_error`.

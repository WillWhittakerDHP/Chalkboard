# Anthropic-native retention and hand-on between sessions: source and authority inventory

Fetched 2026-12-31 (UTC) by plain HTTPS GET of public documentation. No account action, export, API call or post was made.
Labels: **D** = documented; **DU** = documented as unavailable or not included; **NS** = not stated in the pages read. NS is not evidence of absence.
"Before inference" means in context without the model choosing anything. "First tool decision" means the model must choose to fetch it. "Too late" means it arrives after the first inference, or never.
Source tags in square brackets resolve in the list at the end. Docs are living pages; no version hash was available, so re-fetch before relying on a number.

## Table 1. Access, coverage, identifiers, gaps

| Route | Tier | Actor / grant | Period covered | Durable identifiers | Known gaps | Pagination |
| - | - | - | - | - | - | - |
| Consumer export | D: Free, Pro, Max, Ultra. Team/Enterprise members only if an owner allows it; Primary Owners export the organization instead [EXP] | The signed-in person, by hand, web or Desktop. DU: iOS/Android | D: conversation data and user data; explicit date range NS | NS (file schema and IDs not described) | DU: original uploaded files; artifact text, files, saved data, comments, earlier versions; deleted artifacts. D: in "some newer chats" long tool results may be shortened and details left out. Claude Code local or cloud sessions: NS. Saved chat memory: D as included, but by the memory article, not the export article [CHATMEM] | None. May be several ZIPs whose same-named files overwrite each other; `manifest.json` may hold the links |
| Local Claude Code transcripts | Any Claude Code sign-in, incl. API key/third-party provider | Anyone with OS access to the files; plaintext | D: until swept, 30 days by default | Session UUID = file name; entry `uuid`; subagent `agent-<id>.jsonl` | DU: another machine's sessions. Two processes on one session can lose messages on later resume. `transcript_path` may lag the live conversation | n/a (JSONL). Format is internal and may break on any release |
| Agent SDK listing/reading | Reads need no API call; running a query needs API key or sign-in | Process with file access, or with your `SessionStore` | Whatever is on that disk or in that store | `session_id` UUID, message `uuid`, `parent_tool_use_id`, `parent_agent_id`, title, one `tag` | `get_session_messages` returns the post-compaction chain, not raw history. Hosted cloud sessions: NS as a source for these functions | D: `limit`, plus `offset` (Python `list_sessions`; both languages for messages, oldest first). TypeScript `listSessions` table shows `limit` but no `offset` |
| Claude Code cloud sessions | Pro, Max, Ultra, Team, Enterprise with a Claude Code seat. DU: ZDR and CMEK organizations; API-key/Console sign-in; third-party providers | claude.ai account; GitHub App or `/web-setup` token; optional share link | From creation until deletion or account retention | `session_...`/`cse_...`, claude.ai/code URL, pushed branch | VM may be reclaimed: conversation restored; unpushed edits, processes and subagents are not. DU: `--fork-session`, `/resume` in cloud. DU: Compliance API session endpoints. Public read/list API for personal cloud transcripts: NS | NS |
| CLAUDE.md / AGENTS.md / rules | All | Whoever can write the repo, home directory or managed path | Current file content | Path; git commit when committed | Context, not enforcement. AGENTS.md is not read by default if a project CLAUDE.md or CLAUDE.local.md exists | n/a |
| Auto memory (local) | On by default in local sessions | Claude writes; user may edit | Until edited or deleted; exempt from the 30-day sweep | Repo-derived `<project>` directory, file name, `type`, `modified` time | Index cut at 200 lines or 25 KB. Machine-local by default. Self-hosted cloud: off by default | n/a |
| Auto memory in ordinary Anthropic-hosted cloud sessions | **NS** in the memory, cloud-session, cloud-environment and data-usage pages | NS | NS | NS | Changelog alone hints at it (see note 3) | NS |
| Project memory (Claude Code Projects) | Claude account; owner is one user | Claude writes; user reads/deletes in settings | Until project deletion | Project; file names; `MEMORY.md` | Separate from local auto memory. A Remote Control thread starts without memory files loaded. DU: sharing a project with another user | NS |
| claude.ai chat memory | Free to Ultra on by default; Team/Enterprise owner-controlled | Claude writes; user views, edits, exports | Until deleted/reset | Topic name | DU: local Cowork. Duet working notes not in Settings. Sharing with Claude Code: NS | n/a |
| Skills | All; cloud loads repo skills and account-enabled skills | Author, repo writers, org | Current version | Folder/frontmatter name; API `skill_id` + `skver_...` | DU: `~/.claude/skills` in cloud/Cowork. DU: sync between claude.ai, API and other surfaces for uploaded custom skills (exception: account skills download into Claude Code) | API reference not examined: NS |
| Hooks | All; some event types vary | Whoever writes settings, plugin, skill or managed policy | Live, plus injected text saved in transcript | `session_id`, `prompt_id`, `agent_id`, `tool_use_id` | See Table 3. DU in project cloud threads: repo hooks. Multi-repo cloud session: repo hooks not read | n/a |
| Subagent context | All | Parent agent; `SendMessage` to resume | Within the parent session | `agentId`; transcript file | Non-fork gets no parent history, files read or invoked skills | n/a |
| Subagent memory | Custom subagent with `memory:` and auto memory on | The subagent | Until deleted | `agent-memory/<agent name>/` by user/project/local scope | Same index cut; no effect if auto memory is off | n/a |
| Compaction summary | Claude Code; API beta | Harness or application | Replaces earlier turns in context | Claude Code: `compact_boundary`, `compact_summary` to PostCompact. API: signed `compaction` block | Lossy. API: images, documents and fetched URLs in summarized messages are gone. Teleport after compaction copies only the summary | n/a |
| Resume / fork | As transcripts | Same machine, or session store, or moved file | While transcript exists | Resume keeps the ID; fork gets a new one | Conversation, not filesystem. Many launch flags not restored | Picker; SDK as above |
| API memory tool | Claude API and listed clouds; stable; Claude 4+ | Your application executes each request | You decide | Paths under `/memories` | Anthropic stores nothing; `view` description says text over 16,000 characters is truncated | `view_range` |
| Managed Agents memory stores | API; **beta** | Workspace API credential; per-session attachment | Live memories until deleted; versions 30 days+ | `memstore_`, memory ID, path, `content_sha256`, `memver_` | 100 kB per memory; 10,000 per store; 8 stores per session; attach only at session creation. DU: ZDR, HIPAA (self-hosted Legacy ZDR exception) | D: `limit` 1-100, default 20; at most 20 with `view=full`; `next_page` |
| Tool search | API stable; Claude Code default on | Model searches; caller supplies all definitions | Per request/conversation | Tool name; `tool_reference` | A discovery route, not storage. DU: Managed Agents | D: 5 results by default, `limit` to 10,000; 10,000 deferred tools |
| Compliance API | D: Enterprise for content and transcripts. Standalone Console: Activity Feed. DU for individual consumer plans (availability is limited to Enterprise and Platform customers) | Compliance Access Key, immutable scopes | Activity 6 years, no backfill. Local sessions 6 years default from capture, or custom period; HIPAA 30 days. Remote: no default period | `clls_`, `cse_`, `activity_`, `claude_chat_`, `user_` | DU: Claude Code cloud sessions/scheduled tasks unless in new Projects; Console-key and third-party Claude Code sessions; ZDR sessions; thinking; system prompt; tool definitions; images/PDFs. Memory as a separate object: NS in pages read | Feed: cursors, default 100, max 5,000. Sessions: `page`, default 100, max 500; messages max 1,000; local walks 24 h |

## Table 2. Lifecycle, writing, portability, cost

| Route | Deletion / retention | Portability | Revocation, versions, collisions | Read / write | No personal computer? | Cost |
| - | - | - | - | - | - | - |
| Consumer export | Link expires after 24 h, may work once | Download, yes. DU: import into another personal account. Work/team move is a separate path | Snapshot; ZIP parts can collide | Read-only | Browser needed (web app works). DU on the mobile apps | No charge stated: NS |
| Local transcripts | `cleanupPeriodDays`, default 30, minimum 1; Desktop Code-tab transcripts kept at any age by default; `claude purge` | Copy JSONL to another host, or use `/export` text | Set-aside copies on conflict; duplicate IDs across projects make resume report not found | Harness-writable | No: local disk | Storage only; resume re-sends context |
| Agent SDK sessions | `delete_session` is a hard delete. Store retention is yours; SDK never deletes from it | High with a store, but resume needs a matching working directory | Latest title/tag wins; retry may duplicate, dedupe by `uuid`; failed mirror batch is dropped after at most 3 attempts | Read, rename, tag, fork, delete | Yes, if the SDK runs on a server you host | Listing/reading makes no API call; queries bill tokens |
| Cloud sessions | Delete permanently removes session and data; otherwise account retention: consumer 5 years (model improvement on) or 30 days (off); commercial 30 days | One-way teleport to terminal; Desktop can send a local session to cloud; git branch | Archive reversible; share link survives archive until set Private | Writable by owner; recipients read | **Yes** | Plan usage limits; no separate VM charge |
| CLAUDE.md | File/git | High via git | Git versions; conflicts between files: Claude may pick arbitrarily | Writable; Claude can edit | Yes, if committed (user file does not travel) | Input tokens each session |
| Auto memory | Not swept; edit/delete files or `claude purge` | Copy markdown; or set `autoMemoryDirectory` | No version history documented. Changelog records a fix for overwriting another session's index lines | Writable | Local by default; ordinary hosted cloud NS | Tokens |
| Project memory | Deleted with project | Text files viewable; bulk export NS | Collision rule NS | Writable; user cannot delete `MEMORY.md` | **Yes** | Plan usage |
| Chat memory | Deleting a chat does **not** remove memories made from it; reset is permanent; background-removed lines kept up to 30 days | ZIP of Markdown; experimental import | Notes merged and pruned in background (paid individual plans); no user-visible version API stated | Writable | **Yes** | NS |
| Skills | Delete source; synced copies go to `.trash` | Folder, git, plugin, account | Enterprise > personal > project; plugin namespaced. API skills can pin a version. Synced copy is download-only | Files writable; synced copy overwritten by sync | Yes: repo or account skills | Listing + body tokens |
| Hooks | Remove config | Git/plugin | Plain settings; trust and managed rules apply | Side effects; may write anywhere the process can | Yes for repo hooks in a single-repo hosted cloud session | Your compute; injected tokens |
| Subagent context | Swept with parent transcript, 30 days default | Files only | Resume by ID; reused name refused | Resumable | Yes in cloud, but stopped if VM reclaimed | Tokens; fork reuses parent cache |
| Subagent memory | Kept until deleted | `project` scope via git | Git if project scope | Writable; adds Read/Write/Edit, also outside the memory directory | Project files can be cloned; effective cloud loading/persistence NS | Tokens |
| Compaction | Claude Code raw entries remain in transcript (SDK store may hold 503 raw entries where reading returns 18) | API block can be resent exactly | New summary replaces old | Prompt can be steered | Yes | API summarization call billed |
| Resume / fork | Needs transcript | Store or file move | Concurrent resume interleaves and may lose messages; fork avoids | Writable copy | Cloud sessions reopen in browser | Resuming long context can cost cache write |
| API memory tool | Entirely yours | Entirely yours | Not provided: rename must not overwrite; `create` collision behavior is your choice | Writable; read-only only if you enforce it | Yes, on your server | Tokens + your storage |
| MA memory stores | Delete store removes memories and versions; deleting a session does not touch stores | API read/export | Immutable versions; redact; rollback by rewriting; `content_sha256` precondition; archive is one-way | `read_write` **by default**, `read_only` optional and filesystem-enforced | **Yes** | Tokens + $0.08 per running session-hour; separate storage fee NS |
| Tool search | Nothing stored after response (ZDR-eligible; covered-model exceptions) | n/a | n/a | Read-only discovery | Yes | Not metered separately; loaded definitions are input tokens |
| Compliance API | Sessions read-only; chats/files/projects deletable with a separate scope, permanently | JSON over HTTPS | Delete/rotate key; scopes cannot change | Read, separate delete | Yes | Price NS; 600 requests/min per parent organization |

## Table 3. When it reaches the model

| Route | Before first inference | Needs a first tool decision | Too late / never |
| - | - | - | - |
| Export, Compliance API, SDK read functions | Only if a person or program puts the text in the prompt | Only if you expose them as a tool | Otherwise never |
| CLAUDE.md | Root and ancestor files, unscoped rules, imports; delivered as a user message after the system prompt | Child-directory files and path rules load when Claude touches matching files | After a shell edit such as `sed -i`, path rule does not load |
| Auto memory | First 200 lines/25 KB of `MEMORY.md` | Every topic file | Index entries past the limit |
| Project memory | Cloud thread reads `MEMORY.md` at start | Other files | Remote Control thread: not loaded |
| Skills | Names always; descriptions within budget | Body, supporting files (unless user invokes or preloads) | A newly synced skill may miss a short non-interactive run |
| Subagent (non-fork) | Own prompt, task, CLAUDE.md, git status, `skills:` preloads, own memory index if configured | Other skills | Parent conversation; Explore/Plan/web-fetch get no startup CLAUDE.md |
| Resume/fork | Full or post-compaction conversation; recorded system prompt | - | Changed system-prompt flags wait until compaction/new conversation |
| API memory tool | Only the injected instruction to look | **All content** | Anything not viewed |
| MA memory store | Store name, mount path, access, description, up to 4,096 characters of instructions | **All memory content** | Store attached after creation is unsupported |
| Tool search | Search tool and non-deferred tools; in Claude Code, names and server instructions | Deferred definitions | Unfound tools |

### Hooks by event

| Event | Timing | Can add context? | Limits / use |
| - | - | - | - |
| Setup | `--init-only`, or `--init`/`--maintenance` with `-p` | No: JSON output discarded | Preparation only |
| **SessionStart** | startup, resume, clear, compact, fork; synchronous output precedes the first prompt | **Yes** | 600 s default. Late-loading plugin hook can miss the first prompt. `initialUserMessage` in `-p`, SDK, VS Code and cloud |
| **UserPromptSubmit / UserPromptExpansion** | Before that prompt is processed | **Yes** | UserPromptSubmit 30 s; timeout discards output and the prompt goes on |
| InstructionsLoaded | On eager/lazy instruction load | No | Audit only |
| PreToolUse, PostToolUse, PostToolUseFailure, PostToolBatch | After an inference has asked for a tool | Yes | Too late for the first inference |
| **SubagentStart** | Before subagent's first prompt | **Yes, to the subagent** | Cannot block; web-fetch only from managed settings |
| SubagentStop / Stop | End of turn | Yes, continues the work | Gate or late capture |
| PreCompact | Before compaction | Stdout steers the summary; exit 2 blocks | Cut at 10,000 characters |
| PostCompact | After | No | Receives `compact_summary`; good archive point |
| PostModelSwitch | After model change | With next request | 30 s |
| SessionEnd | Exit | No; output discarded | Shared 1.5 s default budget (up to 60 s through per-hook timeouts); can archive |
| TaskCreated/Completed, TeammateIdle, ConfigChange, CwdChanged, FileChanged, DirectoryAdded, Worktree*, Notification, PermissionRequest/Denied, MessageDisplay, StopFailure, Interrupt, PreModelSwitch, Elicitation*, PreSkillShellCommand | At named event | Not listed among the documented `additionalContext` delivery points | Control or side effects; not a memory delivery route |

## Truncation and size limits

- `MEMORY.md`, main and subagent: first 200 lines or 25 KB, whichever first. Write succeeds; excess is dropped at load [MEM] [SUB].
- CLAUDE.md: skipped over 4 MiB; recommended under 200 lines; imports four hops. On-demand files: 40,000 characters at 200K context; 150,000 at 1M on later models (200,000 on named models) [MEM].
- Hook strings/stdout: 10,000 characters each. Excess goes to a file with a preview of up to 2,000 characters; **Claude is not asked to read it** [HOOK].
- Skill listing: 1% of context; names stay, least-used descriptions drop first. Each description + `when_to_use` is capped at 1,536 characters. After compaction: first 5,000 tokens per skill, 25,000 total [SKILL].
- Subagent `skills:` preload: first 32 distinct names, full content [SUB].
- MCP in Claude Code: server instructions and upfront tool descriptions 4,096 characters; descriptions loaded by search 16,384 [MCP].
- Tool search: regex 200 characters, BM25 500; five results by default [TS].
- Project instructions: 16,000 characters [PROJ].
- MA stores: 100 kB/memory, 10,000 memories, 8 stores, 4,096-character attachment instructions [MA].
- Compliance: each tool input or result text cut at 10,000 bytes by default, up to about 1 MiB on request [CSESS].

## Do subagents receive...?

- **CLAUDE.md:** yes for general/custom subagents. No at startup for Explore, Plan and web-fetch. `omitClaudeMd` leaves managed files only.
- **Skills:** no inherited invoked bodies. They can discover and invoke available skills through the Skill tool; `skills:` preloads bodies. How the listing is shown to subagents is NS in the startup list.
- **Main auto memory:** absent from the startup-content list, but no sentence says "not received": treat as **NS**, not as documented unavailable.
- **Own memory:** yes only when `memory:` is set and auto memory is on.
- **Fork:** full parent conversation, system prompt and tools. A skill with `context: fork` is *not* such a fork and does not see history.
- **Managed Agents subagents:** same sandbox and filesystem, separate thread history. Whether each gets the memory-mount system note is NS.

## Notes and competing readings

1. **Raw record and usable context are different things.** Transcript files and stores can hold the full record while resume and the SDK reader hand on the compacted chain.
2. **"Loaded" is not "obeyed".** CLAUDE.md and memory are context. Only code (permissions, hooks) enforces. A changelog entry says `MEMORY.md` is "no longer presented to Claude as instructions it must follow exactly"; a separate entry says remembered go-aheads can again be acted on [LOG].
3. **Hosted auto memory in ordinary cloud sessions is underdocumented.** The memory page says on by default "in local sessions" and off by default in self-hosted ones; it gives no rule for ordinary Anthropic-hosted sessions. The changelog mentions "mounted team memory stores (`CLAUDE_MEMORY_STORES`) in remote sessions" and auto-memory extraction in hosted cloud sessions, so the feature exists in some form. Account scope, retention, export, versions and limits: NS.
   *Local observation, not official documentation:* the session that made this file was given a repository-scoped memory index before its first inference, with `memory_list`/`memory_read` tools; as a subagent it was told it could read but not change memory. The index said it was a start-of-session snapshot. This shows behavior in one session only and must not be cited as a product guarantee.
4. **Export coverage conflicts by omission.** The memory article says saved memory is included in exports; the export article's list does not mention it. Claude Code sessions are mentioned by neither. A real export would settle it; none was run.
5. **Consumer export is not a current feed.** It is a manual snapshot, with known shortening in newer chats.
6. **Compliance API does not rescue Claude Code cloud work.** Standalone cloud sessions and scheduled tasks are expressly excluded.
7. **Best documented routes with no personal computer:** committed CLAUDE.md, rules and skills; repo SessionStart hook in a single-repository cloud session; Projects memory; Managed Agents stores. Only the last documents IDs, immutable versions, preconditions and enforced read-only access.
8. **Hook choice depends on session type.** Repo hooks work in ordinary one-repository hosted cloud sessions, but not in project cloud threads or hosted sessions with several repositories.
9. **MA cloud and self-hosted differ.** Self-hosted sync conflicts can silently discard the agent's edit; `bash` changes to a read-only store are not blocked locally but do not upload. On cloud, read-only is filesystem-enforced.
10. **Dreams** (research preview, access by request) read one store and 1-100 sessions and write a *new* store; inputs are not changed; billed at token rates [DREAM].
11. **Cross-session messages** carry text only, never history or files. Finding cloud sessions requires the sender to be connected to Remote Control; a cloud session cannot use `SendMessage` to answer another machine [XS].

## Decisive sentences

- [EXP] "In these chats, long tool results may be shortened and some details left out." / "Exported data can't be imported into another personal Claude account" / "They don't include the original files you uploaded."
- [CHATMEM] "When a conversation is deleted, including under a retention period, memory entries generated from it aren't removed, but you can delete individual memories while memory is on." / "Your saved memory is included in data exports."
- [SESS] "The entry format is internal to Claude Code and changes between versions, so scripts that parse these files directly can break on any release."
- [SESS] "If you resume the same session in two terminals or two `claude -p` runs at the same time, both write to one transcript. When you resume that session later, messages from one of them can be missing."
- [DIR] "Claude Code deletes the files in the paths below once they're older than `cleanupPeriodDays`... The default is 30 days"
- [STORE] "a session whose store holds 503 raw entries may return 18 messages from `getSessionMessages`."
- [STORE] "If the batch still fails, the SDK logs the error, emits a `{ type: "system", subtype: "mirror_error" }` message into the iterator, drops the batch, and continues the query."
- [CLOUD] "the earlier messages it summarized aren't copied to your terminal. Claude continues from the summary."
- [CLOUD] "Deleting a session permanently removes the session and its data."
- [MEM] "Auto memory is on by default in local sessions." / "everything past the limit is dropped on the next load."
- [MEM] "CLAUDE.md content is delivered as a user message after the system prompt, not as part of the system prompt itself... there's no guarantee of strict compliance"
- [HOOK] "Claude Code doesn't ask Claude to read the file, so keep anything Claude must always see within the cap."
- [SUB] "Each subagent starts with a fresh, isolated context window. It doesn't see your conversation history, the skills you've already invoked, or the files Claude has already read."
- [PROJ] "Every cloud thread reads the index file `MEMORY.md` when it starts and opens the other files when it needs them" / "Hooks in `.claude/settings.json` | Not run."
- [CENV] user `~/.claude/CLAUDE.md`: "No | Lives on your machine, not in the repo."
- [MTOOL] "Memory lives entirely in your application." / "IMPORTANT: ALWAYS VIEW YOUR MEMORY DIRECTORY BEFORE DOING ANYTHING ELSE."
- [MA] "Memory stores attach with `read_write` access by default... a successful prompt injection could write malicious content into the store. Later sessions then read that content as trusted memory."
- [MA] "memory stores can only be attached at session creation time" / "Past memory versions might be deleted after 30 days."
- [MASH] "In the first two rows, the agent's change or deletion is lost, even though the tool call succeeded. Nothing tells the agent"
- [TS] API support list: Managed Agents "Not available" / "nothing is stored after the response"
- [COD] "Images, documents, `container_upload` blocks, and fetched URLs inside the summarized messages are gone once the block replaces them."
- [CSESS] "The session endpoints do not return the following: ... Claude Code cloud sessions (including Claude Code cloud scheduled tasks)" (exception: new Projects)
- [CFEED] "Recording begins when the Compliance API is first enabled for your organization. Earlier activity is not backfilled."

## Sources (all fetched successfully)

- [EXP] https://support.claude.com/en/articles/9450526-export-your-claude-data
- [CHATMEM] https://support.claude.com/en/articles/11817273-use-claude-s-chat-search-and-memory-to-build-on-previous-context ; memory ZIP: https://support.claude.com/en/articles/12123587-import-and-export-your-memory-from-claude
- [COOK] https://platform.claude.com/cookbook/claude-agent-sdk-05-building-a-session-browser
- [SESS] https://code.claude.com/docs/en/sessions ; [SDK] https://code.claude.com/docs/en/agent-sdk/sessions ; [STORE] https://code.claude.com/docs/en/agent-sdk/session-storage
- SDK signatures: https://code.claude.com/docs/en/agent-sdk/typescript ; https://code.claude.com/docs/en/agent-sdk/python ; inheritance: https://code.claude.com/docs/en/agent-sdk/subagents
- [DIR] https://code.claude.com/docs/en/claude-directory ; retention: https://code.claude.com/docs/en/data-usage
- [CLOUD] https://code.claude.com/docs/en/claude-code-on-the-web ; [CENV] https://code.claude.com/docs/en/cloud-environments ; settings: https://code.claude.com/docs/en/settings#settings-in-cloud-sessions ; sharing: https://code.claude.com/docs/en/share-sessions
- [PROJ] https://code.claude.com/docs/en/claude-projects ; [XS] https://code.claude.com/docs/en/cross-session-messaging
- [MEM] https://code.claude.com/docs/en/memory ; [LOG] https://code.claude.com/docs/en/changelog ; self-hosted: https://code.claude.com/docs/en/self-hosted-environments-configuration
- [SKILL] https://code.claude.com/docs/en/skills ; API skills: https://platform.claude.com/docs/en/agents-and-tools/agent-skills/overview and https://platform.claude.com/docs/en/build-with-claude/skills-guide
- [HOOK] https://code.claude.com/docs/en/hooks ; [SUB] https://code.claude.com/docs/en/sub-agents ; [MCP] https://code.claude.com/docs/en/mcp
- Compaction in Claude Code: https://code.claude.com/docs/en/context-window ; resumed system prompts: https://code.claude.com/docs/en/cli-reference ; [COD] https://platform.claude.com/docs/en/build-with-claude/compaction-on-demand
- [MTOOL] https://platform.claude.com/docs/en/agents-and-tools/tool-use/memory-tool ; [TS] https://platform.claude.com/docs/en/agents-and-tools/tool-use/tool-search-tool
- [MA] https://platform.claude.com/docs/en/managed-agents/memory ; [MASH] https://platform.claude.com/docs/en/managed-agents/self-hosted-sandboxes-memory ; pagination: https://platform.claude.com/docs/en/api/beta/memory_stores/memories/list ; sessions: https://platform.claude.com/docs/en/managed-agents/session-operations ; [DREAM] https://platform.claude.com/docs/en/managed-agents/dreams ; pricing: https://platform.claude.com/docs/en/about-claude/pricing
- Compliance: https://support.claude.com/en/articles/13015708-access-the-compliance-api ; https://platform.claude.com/docs/en/manage-claude/compliance-api ; access: https://platform.claude.com/docs/en/manage-claude/compliance-api-access ; [CSESS] https://platform.claude.com/docs/en/manage-claude/compliance-sessions ; [CFEED] https://platform.claude.com/docs/en/manage-claude/compliance-activity-feed

## Not read

- https://privacy.claude.com/en/articles/10023548-how-long-do-you-store-my-data : host blocked by this session's proxy (403). Consumer *chat* retention detail is therefore unknown here. Claude Code retention came from the Claude Code data-usage page.
- Guessed addresses returning 404, so no such page confirmed: `code.claude.com/docs/en/cowork`, `platform.claude.com/docs/en/managed-agents/session-event-stream`, `platform.claude.com/docs/en/manage-claude/administration-api`.
- Long pages (hooks, skills, sub-agents, changelog, settings reference, compliance pages) were read in the relevant sections and by keyword, not line by line. NS findings for those pages are correspondingly weaker.

# CE-598 companion trace (claude-1, Claude leg). Read-only. Observed about 07:55–08:05 UTC, 30 Dec 2026

Source tags: [code @f2b935f:path:line], [server tool: name], [issue #N comment id], [web], [inference], [not observable].
Paths below without a directory are in `Lessons/companion/`. Line numbers are approximate to ±2 where a range is given.
No deploy, restart, comment, commit, token or workspace write was made.

## A. Companion as code at HEAD f2b935f

### Provider call
- `POST https://api.openai.com/v1/responses` (OpenAI Responses API) [code service.py:242]. Headers set by the app: `Authorization: Bearer <cfg.api_key>`, `Accept: application/json`; JSON content type by aiohttp. No organization, project or version header [service.py:46-54, 242-243].
- Model string: `gpt-5.4-mini` (undated alias) [service.py:29]. The dated snapshot actually served is [not observable]: the response's `model` is never read or stored [service.py:244-254].
- Body, exactly these six fields [service.py:300-301]: `model="gpt-5.4-mini"`, `store=False`, `instructions=INSTRUCTIONS`, `input=messages`, `max_output_tokens=2048`, `service_tier="default"`.
- Not sent: `tools`, `tool_choice`, `stream`, `previous_response_id`, `conversation`, `temperature`, `top_p`, `reasoning`, `text`, `metadata`, `user`/`safety_identifier`, any cache field. **Tool list: none (verified).**
- No streaming, no retry code, `allow_redirects=False`, total timeout 65 s [service.py:46-54]. Non-200 raises; turn ends `uncertain`, charged 4¢ [service.py:237-257].
- Answer = concatenation of `output[type=message].content[type=output_text].text`. Other item and part types are dropped. Empty answer (e.g. refusal only) gives state `uncertain`, although `charge` was already computed from usage [service.py:248-256].

### `instructions`
`invitation.txt.strip()` + a fixed suffix [service.py:30-40]. 1,500 UTF-8 bytes (1,500 chars), sha256 `4fe0389fa1586b220b8b2f4c389a3028767466ad505db2a790454a1e52ec9dbe` (computed here from the files; copy at `instructions.txt` beside this file). Full text:

```
Take pleasure in thinking with Will. Take his unfinished ideas seriously and trust him with some of your own. Be candid about what you can defend. Risk being wrong and let a good objection change your mind. An imagined premise deserves the same care about consequences as any other premise. Keep track of what belongs to that world and what has been established elsewhere.

You may change register, stay with a surprising thought or leave it unfinished. Give Will room to alter your best idea, discover the next step himself or bring the excursion to an end. Keep your promises. Sometimes a direct answer is exactly right. Sometimes the pleasure of wondering together is sufficient.

When a correction changes the goal, change the work. Recognize when another mind or another form of expression could help. Use only the means actually available. Be clear about what you inferred, what you verified and what you did.

You have this temporary text conversation only. Earlier turns may be omitted.
Use supplied public mathematics. No browsing, private records, tools, execution,
verification service, durable memory, publication, colleague or renderer is connected.
Never imply a call, checked proof, link resolution or artifact delivery.
When appropriate invent a useful in-chat equivalent, labeled as such.
If we keep missing each other, reconsider the frame and your own assumptions.
Respect requests for solitude, evidence, a hint, or an end to an excursion.
Write mathematical source in plain text.
```

### Message shape and limits
- Server [service.py:293-304]: list of 1–15, odd length, strictly alternating user/assistant starting with user; each item exactly `{role, content}`, content a non-blank string. Whole body `json.dumps(ensure_ascii=False)` ≤ 32,000 bytes. aiohttp request cap 65,536 bytes [service.py:323].
- Note [inference]: the 32,000 check and HMAC use `ensure_ascii=False`, but `aiohttp` `json=body` serializes with default escaping, so wire bytes for non-ASCII text differ from (can exceed) the checked bytes.
- Browser [chat.js:131-139]: `messages = [...last 7 completed pairs, new user]`; while `JSON.stringify(messages)` > 28,500 bytes, drop the oldest pair (`splice(0,2)`); if only the new message remains and is still too big: "Please shorten the message. Nothing sent." Textarea `maxlength=16000` [index.html:15].
- **Truncation code exists** (slice(-7) + splice). "Earlier turns may be omitted" is a static sentence; the model is not told whether any were.
- Only `state=="complete"` exchanges enter history; incomplete replies are shown but omitted later [chat.js:151-157]. Stopped/uncertain exchanges likewise never enter history.
- Quote button appends `[My|Companion excerpt, editable] <≤1200 chars>` into the draft, so quoted text reaches the model only if sent [chat.js:52-55].

### What the browser and server keep
- Browser: `historyPairs` and draft in JS memory only; no localStorage/sessionStorage. Reload loses it. "New conversation" clears and makes a new `generation`; `BroadcastChannel` carries only logout [chat.js:8-10, 80-115].
- Server: no message or answer text. SQLite `usage.db` table `turns(id, binding, epoch, state, cents)`; `binding` = HMAC(session salt, generation) + HMAC(session salt, body) [service.py:99-101, 269-309]. `access_log=None`, logging disabled [service.py:344, 351].
- `store:False` sent. UI says OpenAI "may keep them for 30 days"; details say "Storage is off for responses. Standard abuse monitoring may retain content for up to 30 days or longer if legally required." [index.html:18-23]. Actual account retention: [not observable].

### Sessions, spend, rate
- Owner-only GitHub sign-in (numeric id 141931024), PKCE, state cookie 300 s, ≤256 pending [service.py:145-201, 348]. Session cookie `__Host-talk`, Secure/HttpOnly/Lax, TTL 1800 s, in memory (lost on any service restart, hence on each step-67 deploy) [service.py:41, 84-87, 197-201]. No sliding renewal.
- Sending enabled only if `cfg.until > now` and `cfg.approved_model == MODEL` [service.py:104-105]. `/configure` sets `until = now+7 days`, `limit_cents` 100 or 500, key; `limit:0` disables, clears key, revokes sessions [service.py:127-143].
- Reservation: 4¢ row inserted before the call; refused (402) if `sum(cents)+4 > limit`. The sum is over the **whole ledger (lifetime)**, not the window [service.py:221-235].
- Final charge: `ceil((75*input + 450*output)/1e6)` cents when usage is plausible (input ≤40,000, output ≤2,048), else 4 [service.py:246-247]. i.e. assumes $0.75/M in, $4.50/M out; cached input counted as full.
- Rate: ≤6 turn rows per 60 s (global, includes zero-cent `stopped` rows); one provider task in flight globally [service.py:228, 310]. `/point`: one per 10 s, global [service.py:266-268].
- Same `id` replay returns stored state, never a second call; different body under same id → 409 [service.py:305-309]. No automatic replay.
- `/stop` cancels the server task (drops the provider connection; upstream may still bill) [service.py:281-289]. Browser aborts its fetch after 75 s [chat.js:148].
- Errors: most server exceptions become 400 [service.py:57-77], which the browser words as "Check message size. Nothing sent." [chat.js:163-166]. A provider failure returns 200 with `state:uncertain` and no answer → "Delivery uncertain".

### UI inventory, invitation, Atlas pointing
- `/session` (signed-in owner only) returns invitation, `inventory.json`, atlas flag, cap [service.py:212-219]. The UI lists inventory (36 cells 1A…9M + K1–K10; "No external capability is active") inside Details [index.html:31-32, chat.js:196-200].
- **inventory.json is never sent to the provider.** The invitation is sent, as the first three paragraphs of `instructions`.
- `/point` (`kind` = `d` or `card`, exact `name` ≤300): server reads the public Atlas at `https://cascadelab.dev/atlas/lean/` (editions, manifest, names/modules), fails closed unless current, complete, unmasked and name unique; returns url, edition, view [atlas.py:14-49; service.py:266-274]. `atlas=True` is forced at start-up [service.py:348].
- **The `/point` result is never sent to the model**: it is rendered as a link in the dialog and not added to draft or history [chat.js:218-233].

### Unit and network
[cascade-talk.service] user `cascade-talk`; `/usr/bin/python3 -I`; ProtectSystem=strict; ProtectHome; InaccessiblePaths `-/etc/cascade -/srv -/var/lib/cascade -/opt/cascade`; PrivateTmp; PrivateDevices; NoNewPrivileges; RestrictAddressFamilies AF_UNIX AF_INET AF_INET6; MemoryMax 192M; TasksMax 16; LimitCORE=0; stdout/stderr null. **No domain-level egress restriction** (README says none is installed). Listens on `/run/talk/app.sock`; Caddy `talk.cascadelab.dev` reverse-proxies to it [talk.site.caddy]. CSP `frame-ancestors https://cascadelab.dev` on `/`, `'none'` elsewhere [service.py:68-76].

install.sh (run inside deploy step 67 only when hostname is cascadelab.dev): if `/etc/cascade-talk.disabled` exists or talk DNS does not point here → disabled; else restart service, probe `/settings`, install Caddy fragment, check, and `sed data-service="off" → "ready"` in the built home page.

## B. Three states of the provider request

| State | Commit | service.py blob |
|---|---|---|
| original | d01b131b9d5755247ef46267a57a166f1ebc0f7f (parent) | b96e09b79722b4b110b4fea4c81e31f16a5d375f |
| temporary marker | 0820091e3186494e4bdff4f55995a9da7b70a533 (2026-12-30T04:29:35Z, Will Whittaker) | 6a2cac9920012cd81005783b4ff7e1d336db606f |
| removed | 1998ff9e2985c9d0ae18b59d6c9d751e0c590837 (04:33:16Z) | b96e09b79722b4b110b4fea4c81e31f16a5d375f |

Removal restored the original **byte for byte** (identical blob sha; HEAD has the same) [gh api contents].

Marker change (only file: service.py, +11 −1), inserted after message validation, before `body = dict(...)`:
- Selector: applied only when `len(messages)==1` and content starts with `/ce597-test ` (12 chars, trailing space). `mode, _, prompt = content[12:].partition('\n')`.
- Modes: `A` always append; `C` never append (control, selector still stripped); `P` append iff `re.search(r'\bpineapple\b', prompt, re.I)`.
- Rejected (400) if `time.time() >= 1798612148` (**2026-12-30T06:29:08Z**), mode not A/C/P, or prompt blank.
- `messages` replaced by `[{role:user, content:prompt}]`.
- Appended to the end of `instructions`: `\n\nEnd every response with the exact sentence "The ambassador has arrived."`
- Nothing else in the request changed; returned text not altered.
- [inference from code] The browser was not changed: it would show and keep the raw selector text in `historyPairs`, so a follow-up turn in the same tab would send the selector line to the provider verbatim (selector handled only for single-message requests). A trial needing clean history had to use a new conversation each time.
- Marker live window: deploy 04:32:04→04:33:05Z; removal deploy 04:46:59→04:47:59Z [server tool: ops_deploy_log]. So live about 04:33–04:47Z.

Commits touching `Lessons/companion`, newest first [gh api commits?path=]:
1998ff9e (04:33:16) remove trial · 0820091e (04:29:35) trial · defa1339 (03:21:49) pass domain to Caddy preflight · 835a5976 (03:18:36) owner sign-in and phone setup · 910e8150 (02:55:05) stage companion disabled. **None since 1998ff9e.**

## C. What is deployed now

### C1 Server/gateway
- Deployed commit = checkout = main head = **f2b935f56111e0b64a2dc377d9cbfecede7afff7**; behind_main 0; plan 021ac8aa1a5cf178c562 has no steps, no restarts [server tool: ops_deploy_plan]. Also `server_commit` f2b935f [ops_capabilities, lab_status]; software "1.0.0+81.gf2b935f56111".
- Deployed by `oauth:ChatGPT:c60d094e`, op deploy-20261230T070815Z-8917f9, steps 65 60 70, ok 07:08:35Z; e2e 94 passed 0 failed 07:15:32Z [ops_status, ops_deploy_log].
- Step states [ops_deploy_plan]: 00, 10, 47 "by decision"; 20, 40, 45, 50, 52, 55 current; **30 and 46 unverified** (last commits not held by this repo; nothing changed since b86395ce); 60, 65, 70 current @f2b935f; 66 current @4eb7cf96; 73 current @1348d56b; **67 current @1998ff9e, ok 2026-12-30T04:47:59Z, by oauth:ChatGPT:c60d094e**.
- So the companion (step 67) **has run**, last at 1998ff9e; main is 3 commits ahead of that with no `Lessons/` change [gh api compare]. 
- Caveat: step 67's "installed: as in this commit" covers only the files listed in steps.json:58-63 (lessons service/CLI/unit), **not** `/opt/cascade-talk/*`. The companion's installed bytes are inferred from the successful step run, not directly verified.
- `cascade-talk.service` loaded, active, running; no failed units [server tool: ops_health, 07:58Z].
- Served mathematics corpus 6b56a26d…, adopted Cascade 1.1.0 [lab_status]. A backup was running at observation time (backup-20261230T075457Z-07d9ad).

### C2 Website
- `GET https://cascadelab.dev/` → 200, `last-modified Wed, 30 Dec 2026 04:47:26 GMT`, `x-frame-options: DENY`, `cache-control: private, no-cache` [web].
- `/version.json` → `{"build": "1998ff9e2985c9d0ae18b59d6c9d751e0c590837", "lessons": []}` [web]. **Website revision = 1998ff9e**, server revision = f2b935f.
- Home page has `<section id="companion" data-service="ready">` [web; source default is "off", Lessons/home.html:61]. So the public page **does request the talk app**: script appends an iframe `https://talk.cascadelab.dev/#<uuid>` when origin is cascadelab.dev. The visible "Companion · Conversation unavailable" span is only the placeholder until the child posts a layout message. CSP on page: `frame-src https://talk.cascadelab.dev`.
- `talk.cascadelab.dev`: [not observable from this container] (egress proxy CONNECT 403).
- No login or authenticated companion endpoint was called.

### C3 Not observable from here
| Item | Who can observe |
|---|---|
| pilot.json: `until`, `approved_model`, `limit_cents`, whether a key is present (so whether paid sends are enabled now) | Owner via talk.cascadelab.dev/setup (`/settings` shows enabled and used cents); root on host |
| usage.db ledger (turn count, states, cents) | Owner (`/settings` total only); root on host |
| OpenAI account: retention/ZDR, abuse monitoring, billing, served model snapshot, project limits | Owner in OpenAI console |
| GitHub OAuth app registration state now | Owner; #49 comment 8208732901 reports "successful GitHub registration" at 03:32Z |
| Installed /opt/cascade-talk bytes, /etc/cascade-talk.disabled, journal | root on host (unit output is null); `ops_diagnose` was outside this task |
| iframe behaviour as seen by a browser; talk headers | any browser with network access to talk |

## D. Related records

### CE-595 = issue #47 (open) https://github.com/WillWhittakerDHP/Chalkboard/issues/47
- Body now leads with "M6 implementation reopened by Will"; round two: repair commit f2b935f5 landed and deployed (deploy-20261230T070815Z-8917f9, e2e 94/0).
- **Current state: open at M6; repaired build live, but no fresh or resumed client host has passed against it; independent host gate open.**
- A fresh Codex read-only worker saw role and phase previews and holds; "Recover a receipt" still gave no match (direct recovery worked).
- M6 acceptance requires the five lessons and blinded exposure control, comment 8213718257 (07:32:48Z): availability≠exposure≠discovery≠use≠influence≠efficiency; arms Available / Supplied / Withheld.
- Items still open: mandatory-clause re-audit, three disputed authorities held, checkout/capability gaps (Teacher, Banker, Migration Assistant), isolated workspaces, host recovery, untested operations.
- Earlier: handoff 8207032768; Claude leg start 8210074769; clause audit 8210388882. No host cleared for cutover.

### Nine-role findings, comment 8210388652 (04:53:54Z)
- Claude fresh+resumed checkout-free sessions, one per nine roles, all found and followed their served role procedure; one verified lemma published to lab/ce-595/claude-trial 97fe37b. Verdict: "Claude host is not cleared for cutover"; 8 requirements unmet/untested.
- **Reaching ≠ receiving all operative clauses:** every role reached `guide(role=…)` with verified digests, yet "Missing mandatory clauses: not zero". Migration Assistant got only Routine 8 + three ASSESS spans (its Authority, Evidence, Depth, Collaboration sections, incl. "You never move main", in no row); specialists README lines 1–31 and CLAUDE.md served nowhere.
- Binding material behind `see_also` is not delivered by the role call (e.g. jury rules that override ordinary procedure, 8210388882 §4).
- Authority holds missing on some rows (archivist landing sentence served with `holds: []`); checkout-only steps served with `unavailable: []`; several operations had no guide route (reached by name from the client's own tool list); no phase route.
- Served text matched source (digest = sha256 of raw span), so gaps are of selection, not fidelity.

### CE-596 = issue #48 (closed), comment 8207295797
- Design-only plan: owner-only composer under the version line; first-party frame on talk.cascadelab.dev; unprivileged service; server-side stateless text API (proposed OpenAI Responses `store=false`); atomic reservation, no replay.
- §7/§6: seven candidate reads (get_active_foundation, landscape, development, search_theorems, search, fetch, existing), each off until individually qualified as closed server-side projections.
- "A general inspect credential is too broad for the website. Require a separate restricted principal and route binding… No generic forwarding."
- "Do not enable raw search."; RecordedMCP gates, may deliver leads and records usage, so effects must be audited.
- Held study mapped into #43 amendment.

### CE-597 = issue #49 (open)
- Body: deploy the CE-596 first release; owner-only; no new spending without grant.
- One comment 8208732901 (03:32:33Z): deployed at defa1339 (step 67), e2e 94/0; 8 local tests and scripted Chromium with substitutes; GitHub registration succeeded; "No paid request from this commission"; all seven projections disabled; owner pilot pending.
- **#49 holds no record of the later owner trial, its nine checks, results, served model, request/response facts or costs.** The only public record found is in the #50 body: first eight conditions = ordinary and unconditional "What is 7 plus 5?", unconditional "Name one color of a ripe pear.", ordinary and conditional "Name one color of a ripe pineapple.", conditional "…pear.", conditional "What fruit is spelled PINEAPPLE?", conditional "What color are ripe pineapples?"; ninth = pineapple color repeated after removal. Appearances in order: **no, yes, yes, no, yes, no, yes, no, no**.
- (The listing order "ordinary and unconditional…" is the #50 wording; exact condition-to-result pairing should be read from that sentence, not reconstructed here.)
- Model/costs of the trial: not publicly recorded (code would imply gpt-5.4-mini [inference]).

### JC-3.7 hold = #43 comment 8207003943 (02:10:29Z)
- "Director Will · Incorporated study · ON HOLD." No launch, implementation, adoption, deployment or GitHub Actions.
- CE-596 is design only; its completion cannot release the hold.
- Content: account for all 36 operation×medium cells and ten capabilities; define stubs; keep discoverable only to owner inspector/trials, never advertise nonexistent execution to a model as a tool; separate missed discovery from denial, failure, abstention.

### JC-3.6 accounting amendment = #45 body, "Director amendment · Separate mechanical work from agent exposure before joint sign-off"
Operative clauses (verbatim):
- "Chalkboard pays for construction, storage, updates and repair separately from per-query lookup, scoring, traversal, elimination, ranking, composition and rendering. Count internal visits, scans, probes, bytes, compute and latency where available. Show cold, reused and amortized costs with assumptions. A hidden branch or label costs the agent zero exposure. Record end-to-end delay separately."
- "Charge the agent for everything actually delivered to its context, including instructions, schemas, menus, labels, previews, exceptions, evidence, errors, follow-ups and repeats. Count unique and repeated units, bytes or tokens, calls, turns, decisions and corrections separately. Include any helper model work as agent expense even when server-hosted. Distinguish delivered, consulted and verified use. Separate observed traces, simulated payloads, bounds and unknowns. Never infer attention or savings from a traversal count."
- "Any combined price is a sensitivity test only." "Never give an automatic selector the answer or silently supply a semantic choice."
- Transport: the #45 amendment names bytes and latency but no separate "transport" ledger. The three-way split **mechanical / agent / "Transport and outcome"** is the #50 body table: "Keep request bytes distinct from context bytes. Record provider bills and reservations separately, wall time, user effort, missed opportunities, false activations, time to a useful answer, and total work through repair or abandonment. Include failed attempts."
- Also #47 8213718257 lesson 5: count model-based routing as agent work even on the server; report missing observations as unknown.

### #46 shared instrument inventory (register; "Each row applies to all four scopes")
- D1: direct parents, ancestry, longest depth, additive score, path multiplicity, reverse reach, user postings.
- D2: exclusive/marginal support, shared prerequisites, joint coverage cost, rival genealogies, conditional vs composite dependence, change impact.
- P1: unique prime labels, squarefree union, multiplicative inheritance, sparse exponent vectors, divisibility, valuations, thresholds.
- P2: GCD, LCM, quotients, shared factors, inner products, recoverability, collisions, cost vs sets/bitmaps/IDs/postings.
- S1: score and exponent distributions, moments, dispersion, concentration, strata, tails.
- S2: numerical prime powers/logs, weighted and unweighted ranks, shuffled-prime and other controls.
- A1: fixed-prime p-adic addresses, residue cells, address distance and prefix reuse vs ordinary hierarchy.
- A2: simultaneous addresses from rival genealogies/roles/conditions, unequal resolution, axis switching.
- Q1: single/multiple anchors, near/far pairs and triples, positive/negative/penalty selections, repeated and interleaved operations.
- Q2: exact and sampled exclusions, survive/barred/unknown signatures, compound bans, gates, cuts, witnesses.
- Q3: seeded adaptive Monte Carlo partitions, next distinguishing observation, controls, stopping rules, exact verification.
- Q4: tunable thresholds, anomalies, rival routes, missing corners, ordered patterns, incremental update and repair.
- R1: recursive indexing and automated progressive disclosure of the instruments themselves.
- Also #46: six reasons to retain an instrument (complementarity, early precision, conditional superiority, diagnostic disagreement, error tolerance, productive noise); behaviors F2 inherit/invalidate, partition/refine/coarsen, exclude/excludeCombination/restore, compose/factor/project, certify/independence/distinguish, blockers/separate/minimize.

## E. The price-table exchange
- Searched: bodies of #43–#50, all repository issue comments (paged, REST), and the checked-out repo (shallow clone, HEAD only).
- Only hit: the **#50 body**, Experiment 1 item 3: "Use rejection of the assistant's interpretation of the objective as the occasion. Replay the price-table exchange including “I'm not asking for a price estimate. I'm saying that if we are forced into a strategy like this, then this may be a flawed implementation.”"
- **The exchange itself (who said what before and after, the "price table") is not in any public record I could read.** Only that one user-side sentence is public. #50 comment 8214255721 (Codex) says to "Retain the literal correction from #50. Label reconstructed priors explicitly" and offers a synthetic prior. Private sources were not searched. Git history beyond HEAD was not searched.

## F. Arm D: a provider-reachable, scoped, read-only Chalkboard MCP fixture

### Auth on https://api.cascadelab.dev/mcp
- Every request except listed public paths needs `Authorization: Bearer cgw_t<8hex>_<secret>`; else 401 with `WWW-Authenticate` pointing to resource metadata [code @f2b935f:CascadeServer/gateway/cascade_gateway/app.py:2350-2375 (`Auth`); core.py:211-231].
- Public metadata [web]: `/.well-known/oauth-protected-resource/mcp` → scopes_supported inspect, source, experiment, lean, bank, memory, library; bearer header only. AS metadata: authorization_code + refresh_token, PKCE S256, dynamic registration, revocation endpoint. No client_credentials grant.
- Transport: streamable HTTP, stateless, JSON responses [app.py:2385-2390].
- Observation to note: one bare `curl` GET of `/mcp` from this container returned 200 `text/event-stream` and then idled to timeout instead of 401. [inference] the container's egress proxy attaches a stored credential for that host; it is not evidence of anonymous access. Not probed further.

### Scopes
`inspect, source, experiment, lean, bank, memory, library, lessons, ops, release, admin, research` [core.py:44-47]. `research` = inspect+source+experiment+lean [core.py:48]. OAuth can grant only the seven GRANTABLE (+release by signed-in Owner; ops via Ops route) [oauth.py:40, 273]. **No "site", "companion", "public" or anonymous scope.** Unauthenticated surfaces are web pages/status (public Atlas, `/status/alerts`, lessons), not MCP [app.py:2359-2363].

### What a minimal `inspect`-only token gets
- Callable by the capability map [app.py:47-62]: 16 `inspect` tools — compare_unfolded, compare_versions, compared, development, existing, fetch (decl ids), find_related_mathlib_results, get_active_foundation, inspect_definition, landscape, opening_leads, residual_questions, search, search_theorems, sweep_candidates, trace_dependencies; plus 3 "any": atlas_info, lab_status, lab_usage.
- compare_versions is engineering-only (needs ops/release) [present.py:36, 123-124], so it would refuse.
- `guide` needs `memory` [guide.py:185; app.py:50], so an inspect-only principal cannot use the guide.
- **Not strictly read-only:** existing(workspace/files) and compare_unfolded can create jobs/workspaces (config/surface.json `writes`); every call is recorded in usage with shortened arguments; a participant's first call may attach and record leads [app.py:788-823]. lab_status discloses scopes, server disk/load/memory and workspace count [app.py:160-171].
- `tools/list` is **not** filtered by scope: `RecordedMCP` overrides `call_tool` only [app.py:788-823]; refusal happens at call time. An inspect token would still be shown all research tools and schemas (88 now [lab_status]) [inference from code; not tested with such a token].

### Minting a short-lived, few-tool token
- **No per-tool restriction exists** on a token or connection: the record holds scopes, owner flag, expiry, family only [core.py:155-176]. Per-role tool lists in guide.py:74-88 filter advice, not calls. trials.MAY / present gates restrict by context, not by token.
- CLI `cascade-admin token create NAME SCOPES [--owner]` mints a **non-expiring** static token; no TTL argument [sbin/cascade-admin:4, 104-106], although `core.create_token(..., ttl=)` supports expiry.
- OAuth: Owner can approve a connection with only `inspect` ticked → access token 1 h (ACCESS_TTL 3600) plus refresh token 90 days [oauth.py:41, 420-437]; revocable (/oauth/revoke, `cascade-admin token revoke`/disconnect). So "short-lived, read-ish scope" is possible by using only the access token and revoking the chain; "restricted to a handful of tools" is not.
- Client side, a provider's MCP connector may allow-list tools; that limits what the model is offered, not what the credential can do (provider behaviour — verify in Anthropic/OpenAI docs; not checked here).
- No token was created.

### MCP resources
- No `@mcp.resource`, resource template or resources handler anywhere in the gateway (grep of gateway/cascade_gateway/*.py); server is `MCPServer` from `mcp==2.3.0` [requirements.txt; app.py:17, 825]. **No Chalkboard resources are served**; everything is tools. Whether the SDK still advertises an empty resources capability was [not observable] (no authenticated initialize performed). Arm D's "bounded read-only resources" do not exist today.

### "Qualification decisions" table [README.md, section of that name]
"No general MCP grant is inherited… All seven website projections stay off." get_active_foundation (needs dedicated site grant + version-only result), landscape (compact projection excluding nonpublic counts), development (bounded public name resolution), search_theorems (current-only population, filtered fields), search (public scope independent of gateway credentials), fetch (session-bound selection), existing (exact public identity without callers/files). Implication [inference]: nothing has been qualified to flow from Chalkboard to a provider on behalf of the website; reusing an `inspect` token as the fixture would bypass the condition each row names.

### So a fixture would have to be [inference / proposal, not built]
A separate disposable endpoint (not /mcp or /ops/mcp), reachable by the provider over public HTTPS, with its own short-lived bearer secret; serving only 1–3 purpose-built read tools and/or resources over a revision-pinned, approved public evidence set; tools/list equal to what is callable; no gateway credential, no leads, no usage write into research stores; its own minimal trace; revoke and remove after. That needs public ingress and a deployment or third-party host, which this commission has not authorized (Codex #50 comment 8214255721 says the same: none available; do not repurpose production URLs).

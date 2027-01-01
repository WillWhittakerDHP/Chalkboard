# Work checkpoints

The collector needs only the research socket's internal `POST /work/export` page (offset, limit up to 100, snapshot from page one). A changed registry revision invalidates pagination. The collector receives no handles, connection names, reading records, session addresses, briefs or request journal. Openings before installation have only the history still supported by the registry. Reopening creates a distinct Work ID. Deployment needs the research registry and gateway steps **65 and 60** in an authorized idle window.

Both write switches default off. Set `CASCADE_WORK_REGISTRATION=1` or `CASCADE_WORK_REPORTING=1` separately on the research service. Turning either off refuses that operation, including retries. Turning registration off also withholds addresses. The existing sealed commissions backup includes `requests/work/<commission>.json` with reports, receipts and revocable addresses. Restore that journal with the matching registry. No URLs enter registry Git. Revocation removes the live address and prevents automatic resurrection. Deletion removes the journal on the service's existing deletion path. Backup copies follow the existing sealed backup policy.

## Assignment and host contract

With an enabled switch, a new eligible commission opening issues `work` once to the commissioning connection. The handle contains `work_id`, `opening_id`, `assignment` and `expected_revision`. Its secret assignment value stays in private dispatch. Never paste it into a brief, issue, prompt for another role or public link. Pass the lead's assignment as `work_assignment` to `participant_issue` and pass only the resulting specialist handle privately to that specialist. A handle works only on the issuing OAuth family or static connection with existing memory access, inside its live assignment and opening. Labels, legacy participants, unsupported phases, independent or blind assignments, first-reading locks, trials and stopped commissions cannot report. Lost handles are never reissued by request replay. Without an eligible handle, continue ordinary work. No consent or new account is required.

On eligible MCP calls a host can supply `_meta["cascadelab.dev/work"]` with `provider` and `thread_url`. On commission open or reopen the server uses the new lead handle. On assignment the host identifies the issuing lead, never the specialist. On assignment, commission status with participant, or workspace publication include the caller's handle fields alongside the URL. For a handoff the hook uses the accepted report's identity and revision. To supersede one thread include its `predecessor` session ID. Unrelated threads stay current. Only original HTTPS addresses are accepted. No provider request tests an address. Automatic registration retries once on a transient failure and never holds up the underlying procedure beyond two one-second attempts. Check `work_update(event="context")` for the current revision and your private session list before continuing after a lost reply.

The same contract works via MCP or REST with `work_update`, the commission and participant ID, handle, event and stable request ID. Supported changes are milestone, blocked, unblocked, review_requested and handoff. Use register for a direct address and revoke with predecessor to remove it. Reference `commission` identifies this assignment's own registry record. Keep public operational summaries separate from technical evidence. No CE-594 questions or derived records belong here.

| Host | Accepted direct form (synthetic examples) | Verified host exposure |
| --- | --- | --- |
| ChatGPT | `chatgpt.com/c/<id>` | No live metadata verified |
| Codex | `chatgpt.com/codex/tasks/<id>` | No reliable original conversation URL supplied in this session |
| Claude | `claude.ai/chat/<id>` | No live metadata verified |
| Claude Code cloud | `claude.ai/code/session_<id>` | No verified mapping from the remote session environment variable |
| Other | Explicit HTTPS host and direct path, without query or fragment | Host-specific, unverified |

Local CLI IDs, MCP sessions and account names never become URLs. None of these hosts was contacted in testing. Restricted addresses are accessible only in the authenticated assignment context. Without a separately publishable destination the public page offers the canonical source and editable continuation instead. Run `python CascadeServer/tests/work_hook_test.py` with gateway requirements and PyYAML for the disposable MCP and socket replay.

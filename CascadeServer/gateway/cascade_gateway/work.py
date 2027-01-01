"""Bound operational checkpoints. Work never runs from discovery, a first reading or anonymous input."""
import asyncio
import hashlib
import json
import re

from . import core as C, research as R


def connection(principal):
    # OAuth family survives refresh. Names collide, client and MCP session IDs are not assignments.
    return hashlib.sha256(principal.connection.encode()).hexdigest() if principal.connection else None


async def update(principal, fields, *, automatic=False, planning=False):
    C.require(principal, "memory")
    handle = fields.get("assignment")
    if not isinstance(handle, str) or not re.fullmatch("[a-f0-9]{48}", handle) or not connection(principal):
        raise C.Forbidden("Work assignment unavailable")
    if fields.get("event") != "context" and (type(fields.get("expected_revision")) is not int
                                             or not fields.get("request_id")):
        raise C.GatewayError("give the revision and a stable request id")
    await R.bind(principal, fields["commission"], fields["participant_id"], "work_update")
    body = {**fields, "work_connection": connection(principal), "automatic": automatic, "planning": planning}
    return await R.call(principal, "/work/update", body, write=True)


async def checkpoint(principal, name, args, result, context):
    """Consume an opt-in host's original URL. Never inspect account pages, logs or arbitrary metadata."""
    if name not in ("commission_open", "commission_close", "commission_status", "session_brief",
                    "participant_issue", "workspace_publish", "work_update") or not context:
        return
    try:
        meta = context.request_context.meta
        if hasattr(meta, "model_dump"):
            meta = meta.model_dump()
        info = (meta or {}).get("cascadelab.dev/work")
        if not isinstance(info, dict) or not info.get("thread_url"):
            return
        planning = name in ("commission_open", "commission_close")
        if name == "commission_close" and not args.get("reopen"):
            return
        if name == "work_update" and args.get("event") != "handoff":
            return
        # participant_issue runs in the lead's thread. Never attribute it to the new specialist.
        part = "lead" if planning or name == "participant_issue" else args["participant_id"]
        out = (result.structured_content or json.loads(result.content[0].text)) if planning or name == "work_update" else {}
        issued = out.get("work") if planning else None
        origin = issued or (args if name == "work_update" else info)
        fields = {k: origin[k] for k in ("assignment", "work_id", "opening_id")}
        fields.update(commission=args["commission"], participant_id=part, event="register",
                      thread_url=info["thread_url"], provider=info["provider"], predecessor=info.get("predecessor"),
                      expected_revision=out["revision"] if name == "work_update"
                      else origin["expected_revision"])
        fields["request_id"] = "host-" + hashlib.sha256(json.dumps(fields, sort_keys=True).encode()).hexdigest()
        for attempt in range(2):
            try:
                saved = await asyncio.wait_for(update(principal, fields, automatic=True, planning=planning), timeout=1)
                # Tool results can be text-only. Keep the handle in the issuing response usable after
                # automatic registration and preserve the original handoff receipt for a retry.
                if issued or name == "work_update":
                    if issued:
                        issued["expected_revision"] = saved["revision"]
                    else:
                        out["expected_revision"] = saved["revision"]
                    result.content[0].text = json.dumps(out, ensure_ascii=False)
                return
            except (TimeoutError, OSError, R.Unavailable):
                if attempt:
                    return
    except Exception:  # a missing handle, host error or outage cannot undo the underlying operation
        return

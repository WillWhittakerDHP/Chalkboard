"""Read-only discovery. Never invoke a suggested tool, deliver leads or record the question."""
from __future__ import annotations

import asyncio
import hashlib
import json
import re
from pathlib import Path

from . import contracts, core as C, edition as ED, present, procedures, research as R, trials


ENTRY = ('Without an assignment ask guide(section="ask", need=...) for read-only orientation. '
         "For assigned work, use your commission and participant_id on every call. Read commission_status and its "
         "safeguards before work. During a first reading use only first_reading and lab_status. "
         "After interruption check the current brief and any earlier result before repeating a write. "
         "If guide is missing use lab_status(my_tools=...) for refresh instructions. Direct calls remain available. "
         "If identity, instructions or access are uncertain, pause that action and report the gap.")
LOCKED = ("Use only lab_status and first_reading with your commission and participant_id. "
          "Read the assigned statement alone. Record your own account with first_reading before other work. "
          "If the assignment or access is uncertain, pause and tell the lead.")
BOUNDARY = ("Participant IDs are supplied by the caller. The lead checks independence and the assignment. "
            "Author versus reviewer and builder versus juror are not enforced. Do not self-review, judge "
            "your own candidate or act on disputed landing or verification authority. A preview grants no permission. "
            "Holds override conflicting procedure text, including mandatory readings.")
# Independence, evidence or mandates which a list of tools cannot establish.
WITHHELD = frozenset("""
    guide commission_open commission_stop commission_amend commission_close participant_issue
    first_reading review_declaration opening_leads question_answer workspace_publish workspace_retire
    release_publish atlas_accept bank_unseal bank_draw bank_answers bank_apply bank_open bank_find bank_note
    bank_amend bank_add bank_close bank_seal bank_casebook bank_flag bank_retire bank_applications
    bank_survey lesson_invite migrate
""".split())


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def startup(brief=None):
    entry = {"text": ENTRY, "call": "guide(commission=..., participant_id=..., need=...)"}
    if brief is not None:
        entry["brief_digest"] = digest(brief)
    return entry


def register():
    base = Path(__file__).resolve().parents[1]
    path = base / "surface.json"
    if not path.exists() and not (base / "COMMIT").exists():
        path = base.parent / "config/surface.json"
    return json.loads(path.read_text(encoding="utf-8"))["tools"]


async def assignment(principal, commission, participant_id):
    # Read the service without commission_status's question absorption, delivery or usage report.
    if not R.is_commission_number(commission) or not isinstance(participant_id, str) or not participant_id:
        return None
    try:
        cid = R.canonical(commission)
        binding = await R.member(principal, cid, participant_id)
        status = await R.call(principal, "/commission/status", {"commission": cid})
        person = next((p for p in status.get("participants", ()) if p["id"] == participant_id), None)
        record = status["commission"]
        if (not person or person.get("first_reading_open") or binding.get("state") != "open"
                or person["role"] != binding.get("role") or record.get("state") != "open"
                or record["id"] != cid or not status.get("brief")
                or record.get("corpus_revision") != ED.PIN.get()):
            return None
        return record, person["role"], digest(status["brief"])
    except (C.GatewayError, OSError, KeyError, ValueError, TypeError):
        return None


def eligible(principal, role, catalog, live, scope):
    allowed = None if role == "lead" else set(catalog.get("role:" + role, {}).get("tools", ()))
    items = {}
    for name, row in register().items():
        if name not in live or name in WITHHELD or name in present.ENGINEERING_ONLY:
            continue
        if allowed is not None and name not in allowed or ED.PIN.get() and name not in trials.MAY:
            continue
        if scope(name) != "any" and not C.has(principal, scope(name)):
            continue
        if name == "inspect_experimental" and not C.has(principal, "source"):
            continue
        if sorted(live[name].parameters.get("properties", {})) != sorted(row.get("parameters", ())):
            continue
        items[name] = row
    return items


def option(name, items, live, obj, who):
    entry, tool = items[name], live[name]
    params = tool.parameters
    takes = params.get("properties", {})
    args = {k: v for k, v in who.items() if k in takes}
    required = set(params.get("required", ()))
    if name == "existing":
        required.add("name")
        args["callers"] = True
    if name == "workspace_create":
        obj = "isolated"
    if obj:
        target = next((k for k in ("name", "declaration", "query", "workspace", "module_or_path")
                       if k in required and takes[k].get("type") in ("string", None)), None)
        if target:
            args[target] = obj
    missing = sorted(required - args.keys())
    check = entry["verify"]
    path = [name, check]
    return {"template" if missing else "do": {"tool": name, "arguments": args},
            **({"supply": missing} if missing else {}),
            "tells": entry["reads"], "limits": "Check coverage and exclusions in the direct result. "
            "A match alone establishes neither equivalence nor permission to replace a declaration.",
            "contract": tool.description, "parameters": sorted(takes), "verify": check,
            "effects": contracts.effects(name, entry, arguments=None if missing else args),
            "cost": contracts.cost(name, entry, args), "path_cost": contracts.path_cost(path, items)}


def visible(key, role, phase):
    if key.startswith("role:") and role != "lead" and key != "role:" + role:
        return None
    if key.startswith(("phase:", "skill:", "start:")) and key.split(":")[1] != phase:
        return None
    if key.startswith("assess-") and role not in ("lead", "migration-assistant"):
        return None
    return True


def recovery_need(need, words):
    """Recovery is a checked procedure, not a search for a tool to repeat."""
    if words & {"draw", "draws", "compare", "comparison", "differ", "difference"}:
        return False
    if words & {"receipt", "receipts"}:
        return need.lower().lstrip().startswith("where ") or bool(
            words & {"recover", "recovery", "lost", "missing", "find", "retrieve", "restore",
                     "locate", "fetch", "get", "resend"})
    return bool(words & {"lost", "missing", "dropped", "interrupted", "disconnected", "timeout", "uncertain"}
                and words & {"connection", "reply", "response", "outcome", "return", "result", "job", "request"})


def workspace_route(text):
    """Require a request about the checkout itself, not an action inside it."""
    text = re.sub(r"\b(?:check ?outs?|work ?trees?|working cop(?:y|ies)|work ?spaces?)\b", "workspace", text)
    if "workspace" not in text.split():
        return None
    # Negation of sharing is a request for isolation. Other negation, failure
    # reports and references to existing slots must never suggest allocation.
    text = re.sub(r"\b(?:(?:no one|nobody)(?: else)? (?:is using|uses|has|works in)|without sharing|"
                  r"not shared|(?:do not|don t) have to share|(?:to|for) myself|just for me)\b", "separate", text)
    words = contracts.words(text)
    separate = {"new", "separate", "isolated", "fresh", "own", "unused", "unshared", "private", "personal",
                "clean", "independent", "dedicated"}
    modifiers = "|".join(sorted(separate))
    if re.search(rf"\b(?:list|find|resume|show|locate) "
                 rf"(?:(?:me|the|all|my|current|existing|{modifiers}) )*workspace\b", text):
        return "workspace_list"
    if words & {"t", "no", "not", "never", "cannot", "avoid", "unable", "failed", "fail", "failure",
                "error", "problem", "why", "else", "someone", "borrow", "shared", "occupied", "did", "status",
                "release", "atlas", "branch", "instead", "without", "previous", "old", "already", "back"}:
        return None
    target = rf"(?:(?:a|an|my|me|us|research|development|working|git|brand new|{modifiers}) )*workspace\b"
    create = "create|creating|make|making|allocate|request|provision|start|set up|setting up|spin up|reserve"
    request = "want|need|get|getting|obtain|give|would like|i d like|can i have|could i have|may i have"
    if (re.search(rf"\b(?:{create}) {target}", text)
            or (words & separate and re.search(rf"\b(?:{request}) {target}", text))):
        return "workspace_create"
    intent = words - {"workspace", "please", "research", "me"}
    if intent in ({"publish"}, {"publish", "changes"}):
        return "workspace_publish"
    if intent <= separate | {"want", "need", "get", "show", "see", "have", "available", "list", "current", "existing"}:
        return "workspace_list"
    return None


def asks_for_users(text, words):
    """Keep grammar here. 'What uses X?' and 'What does X use?' have opposite directions."""
    if words & {"caller", "callers", "dependents", "dependants"}:
        return True
    if re.search(r"\b(?:what|which|who)\b.*\b(?:do|does|did) (?:this|that|these|those|the|it)\b", text):
        return False
    return re.search(
        r"\b(?:users|uses|clients|usages) of\b|\breferences to\b|\b(?:downstream|reverse) (?:users|dependencies)\b"
        r"|\b(?:who|what|which)\b.*\b(?:would|will|might|could) (?:break|be affected)\b"
        r"|\bwhere\b.*\b(?:used|referenced|called|cited|applied|invoked)\b"
        r"|\b(?:who|what|which|that|anything|anyone|everything|proof|declaration|theorem|lemma|"
        r"definition|result|module) (?:else |already |directly )*"
        r"(?:uses|calls|cites|references|depends on|relies on|refers to|makes use of|is using)\b"
        r"|\b(?:proofs|declarations|theorems|lemmas|definitions|results|modules|ones) (?:already |directly )*"
        r"(?:use|call|cite|reference|depend on|rely on|refer to|make use of|(?:are )?using)\b",
        text)


def task_route(need, words):
    """Match a task before incidental context. Named and natural requests share the same gates."""
    text = " ".join(re.findall(r"[^\W_]+", need.casefold()))
    lesson = words & {"lesson", "lessons"}
    readers = words & {"reader", "readers", "student", "students"}
    audience = lesson or (readers and not words & {"case", "cases", "bank", "claim", "blind"})
    if (audience and words & {"feedback", "comments", "responses", "reactions", "suggestions"}
            or lesson and readers and words & {"think", "thought", "say", "said", "wrote", "answered"}):
        return "lesson_feedback"
    if lesson and (words & {"write", "writing", "prepare", "preparing", "draft", "drafting", "teach", "teaching",
                             "create", "creating", "make", "making", "author", "authoring", "build", "building",
                             "plan", "planning", "design", "designing", "develop", "developing", "produce", "compose"}
                   or re.search(r"\b(?:put\b.*\btogether|work on|working on|turn .+ into|new lesson)\b", text)):
        return "role:teacher"
    declaration = words & {"declaration", "declarations", "theorem", "theorems", "lemma", "lemmas",
                           "definition", "definitions"}
    if (declaration or not words & {"checkout", "workspace", "lesson", "lessons", "bank"}) \
            and asks_for_users(text, words):
        return "trace_dependencies"
    if declaration and (words & {"rename", "renaming", "move", "moving", "migrate", "migrating", "relocate"}
                        or words & {"name", "names"} and words & {"change", "changing", "new", "different"}):
        return "migrate"
    if words & {"bank", "claim", "claims"}:
        if words & {"unseal", "unsealing"}:
            return "bank_unseal"
        hide = words & {"hide", "conceal", "lock"} and (readers or words & {"blind", "away", "secret"})
        if words & {"seal", "sealing"} or hide and words & {"claim", "claims"}:
            return "bank_seal"
    if words & {"case", "cases", "family", "families"}:
        if words & {"draw", "draws"} and words & {"recover", "retrieve", "lost", "previous", "receipt"}:
            return "retrieve_draw"
        if (words & {"draw", "drawing", "sample", "sampling"}
                or words & {"get", "request", "select", "pick", "obtain"}
                and words & {"independent", "independently", "random", "randomly", "blind", "unseen"}):
            return "bank_draw"
    if ((declaration or words & {"proof", "proofs", "lean", "kernel"})
            and words & {"independent", "independently", "kernel"}
            and words & {"check", "checking", "checked", "verify", "verification", "verified", "verifying",
                         "replay", "replaying", "replayed"}):
        return "lean_verify"
    return workspace_route(text)


def procedure(key, role, phase, catalog):
    if not visible(key, role, phase) or key not in catalog:
        return None
    fragment = procedures.fragment(key)

    def filtered(row):
        return {**row, "see_also": [k for k in row.get("see_also", []) if visible(k, role, phase)]}

    return {**filtered(fragment), "mandatory": [filtered(r) for r in fragment["mandatory"]]}


def division(brief, as_of):
    """An editable engineering example for a lead to adapt locally. Issues no identity or assignment."""
    return {
        "brief_digest": brief, "as_of": as_of,
        "choices": ["change the question", "propose your own", "stay solo"],
        "lead": "Confirm permission and the exact fields in scope. Keep integration and validation.",
        "separable": "Check the order of the public fields in one disposable receipt against its contract.",
        "independence": "Use a fresh checker who did not produce it. Withhold the proposed answer and other returns.",
        "return": "Identify the brief digest, receipt revision and contract. Give the observed order and evidence, "
                  "a counterexample, or a specific gap. A partial or unreadable return leaves the check open.",
        "host": "Only the host can launch, and only within the mandate. With no launcher report zero attempts. "
                "After refusal or interruption continue separable work solo. Never count solo work as independent.",
        "resume": "Read commission_status and current permissions again. Compare brief_digest, revision and scope. "
                  "Check the original launch key and current result before retry. Reuse a complete matching result. "
                  "With an unknown launch outcome do not duplicate it. Keep changed or revoked tasks on hold.",
        "contact": "Follow section collaboration. Outside its live Claude Code peer rules go through the lead."
    }


def visitor(need):
    """Static orientation only. No register, assignment, corpus or question lookup."""
    reply = {"state": "orientation", "source": "GUIDANCE/ASK.md",
             "limits": "Read-only guidance for uncommissioned questions. Never borrow an identity. No check ran. "
                       "No permissions granted. Assigned readers must follow their safeguards."}
    words = contracts.words(need or "")
    topics = []
    if words & {"mask", "masking", "rival", "exclude", "exclusion", "independence", "dependency", "dependencies"}:
        topics.append({"source": "GUIDANCE/INDEPENDENCE.md",
                       "advice": "Separate visibility, imports and actual proof dependencies. Look for a "
                                 "delivery trace and a scoped elaboration result. For authorized checks, "
                                 "lean_check distinguishes must_not_use from must_not_import."})
    if words & {"consolidate", "consolidation", "equivalent", "duplicate", "duplicates", "merge", "reconcile"}:
        topics.append({"source": "GUIDANCE/RECONCILE.md",
                       "advice": "Check which clients require each property. Try a shared weaker foundation, "
                                 "an existing primitive or two names over one implementation. Compare imports "
                                 "and universe requirements before sacrificing either property."})
    reply["topics"] = topics
    if not topics:
        reply["next"] = "Ask about proof independence or consolidation. For other topics start at README.md."
    return reply


async def preview(principal, server, scope, *, commission, participant_id, need, object, capability,
                  role, phase, section, more, previous):
    C.require(principal, "memory")
    if section == "ask":
        if (any(v is not None for v in (commission, participant_id, object, capability, role, phase, more, previous))
                or (need is not None and (not isinstance(need, str) or len(need) > 2048))):
            return {"safeguards": LOCKED, "state": "unavailable"}
        return visitor(need)
    if commission is None or participant_id is None:
        raise C.GatewayError("Assigned guidance requires both commission and participant_id.")
    binding = await assignment(principal, commission, participant_id)
    if binding is None:
        return {"safeguards": LOCKED, "state": "unavailable"}
    record, actual, brief = binding
    for value in (need, object, capability, role, phase, section, more, previous):
        if value is not None and (not isinstance(value, str) or len(value) > 2048):
            raise C.GatewayError("Use text fields of at most 2048 characters.")
    as_of = {k: v for k, v in ED.stamp().items()
             if k in ("state", "edition", "revision", "foundation_build", "pinned", "current")}
    out = {"safeguards": BOUNDARY, "as_of": as_of, "brief_digest": brief,
           "role": actual, "phase": record.get("phase"), "options": [], "not_shown": False}
    if previous is not None and previous != brief:
        return dict(out, state="changed", next="Read commission_status again before continuing.")
    who = {"commission": record["id"], "participant_id": participant_id}
    if previous is not None:
        out["brief_unchanged"] = True
        out["resume_check"] = ("Compare edition, identity, assigned workspace, jobs and receipts independently. "
                               "Only the brief was compared. A host refusal remains binding. "
                               "If a return was lost, check commission_status for last_recorded_reading "
                               "or the operation receipt before retrying with the original request ID.")
    if sum(bool(v) for v in (role or phase, section, need, capability)) > 1:
        raise C.GatewayError("Choose one need, capability, role/phase or section.")
    try:
        catalog = procedures.catalog()
        key = (f"role:{role.lower().replace(' ', '-')}" if role else f"phase:{phase.upper()}" if phase else section)
        if key == "role:lead" and actual == "lead":
            key = "entry"
        if phase:
            if role and not visible(key, actual, record.get("phase")):
                return dict(out, state="unavailable")
            target = phase.upper()
            assigned = record.get("phase")
            if target not in ("A", "B", "C", "D", "E"):
                return dict(out, state="unavailable")
            if target != assigned:
                # An engineering rehearsal exposes the checked procedure only.
                # Never alter the assignment used by tools, eligibility or maps.
                if (assigned != "E" or not record["id"].startswith("CE-")
                        or any(record.get(f) for f in ("kind", "corpus_revision", "independent", "controlled"))):
                    return dict(out, state="unavailable")
                out["preview_only"] = "Engineering rehearsal. No assignment, phase activation or grant."
            phase_key = "entry" if target == "E" else "phase:" + target
            context = procedure(phase_key, actual, target, catalog)
            if not context:
                return dict(out, state="unavailable")
            if role and key != phase_key:
                out["phase_context"] = context
            else:
                return dict(out, state="procedure", **context)
        words = contracts.words(need or "")
        intent = task_route(need, words) if need else None
        if need and recovery_need(need, words):
            key = "recovery"
        elif intent == "role:teacher":
            key = intent
        if need and need.lower() in (actual, "my role", "my assignment"):
            key = "entry" if actual == "lead" else "role:" + actual
        if need and need.lower() in ("my phase", "phase " + str(record.get("phase")).lower()):
            key = "entry" if record["phase"] == "E" else "phase:" + record["phase"]
        if not key and not (need or capability or object):
            key = "entry" if actual == "lead" else "role:" + actual
        if (actual == "lead" and participant_id == "lead" and record.get("phase") == "E"
                and not any(record.get(flag) for flag in ("kind", "corpus_revision", "independent", "controlled"))
                and record["id"].startswith("CE-")):
            if key == "division":
                return dict(out, state="draft", division=division(brief, as_of))
            if key == "entry":
                out["optional"] = "For an editable example ask for section division. Host permission is separate."
        if key and not key.startswith("map:"):
            fragment = procedure(key, actual, record.get("phase", ""), catalog)
            if not fragment:
                return dict(out, state="unavailable", next="Check the assignment and ask the lead for missing guidance.")
            if key == "role:teacher" and not C.has(principal, "lessons"):
                fragment["unavailable"] = [*fragment["unavailable"],
                    "This connection lacks the lessons permission. Do not call lesson_feedback or lesson_invite. "
                    "Ask the lead for authorized feedback or defer that step."]
            # Surface the strictest applicable rules at the combined decision point.
            parts = [fragment, *fragment["mandatory"]]
            if context := out.get("phase_context"):
                parts.extend([context, *context["mandatory"]])
                fragment["unavailable"] = list(dict.fromkeys(fragment["unavailable"] + context["unavailable"]))
            fragment["holds"] = list(dict.fromkeys(h for part in parts for h in part["holds"]))
            return {**out, "state": "procedure", **fragment}
        live = {t.name: t for t in server._tool_manager.list_tools()}
        items = eligible(principal, actual, catalog, live, scope)
        if key and key.startswith("map:"):
            from . import maps
            readings = {k: row for k, row in catalog.items() if visible(k, actual, out["phase"])}
            layer = key[4:]
            if layer.startswith("mathematics") and as_of.get("state") != "served":
                return dict(out, state="unavailable")
            result = await asyncio.to_thread(maps.view, principal, record, who, actual, layer, object, items, readings,
                                             more, [who, actual, out["phase"], brief, as_of, layer])
            if not result:
                return dict(out, state="no match", next="Check the assignment and ask for a known section or tool.")
            if result.get("restart"):
                return dict(out, state="restart", next="Restart discovery with the current assignment and edition.")
            if "more" in result:
                out.update(not_shown=True, more=result.pop("more"))
            return dict(out, state="map", trace=result, generator=maps.VERSION)
    except (OSError, ValueError, KeyError):
        return dict(out, state="unavailable", next="Guidance is incomplete. Pause the affected action.")
    if as_of.get("state") != "served":
        return dict(out, state="unavailable", next="Check lab_status for the assignment's edition. Do not substitute another.")
    query = need or capability or "inspect_definition"
    # Explain the prerequisites without producing an executable template for
    # operations whose authority cannot be inferred from the connection.
    gates = {
        "workspace_list": ("conditions", "Read only the assigned commission. Verify the slot owner with the lead."),
        "workspace_publish": ("publication", "Verify the assigned destination, clean inputs and independent checks."),
        "workspace_create": ("conditions", "Use workspace=isolated with your issued identity, main and no branch override. Defer if full."),
        "migrate": ("corpus", "Confirm remit and workspace. Self-verification and landing remain on hold."),
        "bank_draw": ("safeguards", "Require an authorized draw and independent custody."),
        "bank_seal": ("safeguards", "Establish custody and the authorized sealed set first."),
        "bank_unseal": ("safeguards", "Require independent release authority before disclosure."),
        "lesson_feedback": ("conditions", "Confirm the lessons grant and authorized audience."),
    }
    route = intent or query.lower().strip().replace(" ", "_")
    # Only explain gaps already in the caller's remit. Never return hidden tool metadata.
    owned = catalog.get("role:" + actual, {}).get("tools", ())
    gap = None
    if route == "bank_seal" and actual == "banker":
        gap = "Never call bank_seal as Banker. Only the authorized lead seals the claim."
    elif route == "lean_verify" and actual != "lead" and "lean_check" in owned and route not in owned:
        gap = "lean_verify is outside this role's tools. Ask the lead for kernel replay. lean_check alone cannot certify it."
    elif route == "lesson_feedback" and actual in ("teacher", "lead") and not C.has(principal, "lessons"):
        gap = "lesson_feedback requires the lessons permission. Defer or ask the lead for authorized feedback."
    if gap and (not ED.PIN.get() or route in trials.MAY):
        return dict(out, state="unavailable", unavailable=[gap])
    if intent:
        query = route
    if route in gates:
        if actual != "lead" and route not in catalog.get("role:" + actual, {}).get("tools", []):
            return dict(out, state="no match")
        if (route in live and (not ED.PIN.get() or route in trials.MAY)
                and (scope(route) == "any" or C.has(principal, scope(route)))
                and route not in present.ENGINEERING_ONLY):
            section_name, condition = gates[route]
            out["prerequisites"] = {"operation": route, "section": section_name, "condition": condition,
                                    "authority": "Confirm independently. No action was taken."}
            if route not in items or not contracts.supported(items[route], items):
                return dict(out, state="conditional")
            query = route
        else:
            return dict(out, state="no match")
    if capability or intent or query in items:
        matches = [query] if query in items and contracts.supported(items[query], items) else []
    else:
        # A partial lexical hit must never bypass a prerequisite or suggest creating
        # a checkout for a question about an existing one.
        matches = [name for name in contracts.rank(query, items) if name not in gates
                   and (name != "release_workspace_create" or "release" in words)]
        if words & {"search", "find", "existing"} and words & {"theorem", "theorems", "lemma"}:
            if "search_theorems" in items and contracts.supported(items["search_theorems"], items):
                matches = ["search_theorems", *(m for m in matches if m != "search_theorems")]
    if not matches:
        return dict(out, state="no match", next="No supported match here. Try a direct name or check "
                    "lab_status and commission_status with your participant identity. Silence cannot establish absence.")
    # Stateless continuation. A digest is only a drift check. Every request re-establishes eligibility above.
    version = digest([who, brief, actual, as_of, query, object,
                      [(n, items[n], live[n].parameters, live[n].description) for n in matches]])
    start = 0
    if more is not None:
        index, _, tag = more.partition(".")
        if not index.isascii() or not index.isdigit() or len(index) > 6 or tag != version or not 0 < int(index) < len(matches):
            return dict(out, state="restart", next="Restart discovery with the current assignment and edition.")
        start = int(index)
    end = start + 3
    out["options"] = [option(n, items, live, object, who) for n in matches[start:end]]
    if intent == "trace_dependencies":
        for item in out["options"]:
            call = item.get("do") or item["template"]
            call["arguments"]["direction"] = "used_by"
    if end < len(matches):
        out.update(not_shown=True, more=f"{end}.{version}")
    return dict(out, state="preview")

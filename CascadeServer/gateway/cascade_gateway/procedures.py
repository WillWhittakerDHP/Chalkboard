"""The research instructions, generated at gateway install from the checked guidance.

This is the unlocked view. Only use it after checking the caller and assignment.
Never read from a workspace, accept a filename from a tool or copy the engineering
runbook into the research service. A procedure supplies no grant.
"""
from __future__ import annotations

import functools
import hashlib
import json
import posixpath
import re
import sys
from pathlib import Path

GATEWAY = Path(__file__).resolve().parents[1]
ROLES = ("architect", "archivist", "banker", "critic", "formalizer", "lexicographer",
         "librarian", "migration-assistant", "teacher")
SPECIALISTS = ".claude/specialists/"
PHASE_C = "Who may land a Phase C revision is unresolved. Do not use this guidance to land it."
PHASE_D = ("Phase D remains closed. Do not register, launch or run a Phase D commission or land its revision "
           "on main. Opening Phase D requires Will's authorization and registry and session support.")
VERIFY = ("Authority to verify one's own migration is unresolved. Keep mechanical replay separate "
          "from independent review. Do not rely on self-verification or review your own work.")
PORT = ("The Migration assistant cannot port under ASSESS. Mechanical ports require a separate "
        "authorized engineering assignment.")


def _hash(data):
    return hashlib.sha256(data).hexdigest()


def _encoded(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()


def _span(page, start, stop):
    """Unique line prefixes, independent of edits before/after a visible part of a mixed page."""
    lines = page.splitlines(keepends=True)

    def find(prefix):
        hit, = (i for i, line in enumerate(lines) if line.startswith(prefix))
        return hit

    part = "".join(lines[find(start):find(stop) if stop else None])
    if not part.strip():
        raise ValueError(f"Empty procedure at {start}")
    return part


def build(root):
    """Read only explicitly selected, structurally checked pages. Preserve ambiguous sections whole."""
    reached = set(json.loads((root / "GUIDANCE/reachable.json").read_text()))
    rows = {}

    def add(key, source, start="# ", stop=None, *, requires=(), holds=()):
        if key in rows or source not in reached:
            raise ValueError(f"Duplicate procedure or unchecked source: {key}, {source}")
        page = (root / source).read_text()
        part = _span(page, start, stop)
        if re.search(r"\b(ENGINEERING|OPERATIONS|RECOVERY)\.md\b", part):
            raise ValueError(f"Engineering material in {key}")
        rows[key] = {"id": key, "source": source, "span": {"from": start, "lines": len(part.splitlines())},
                     "digest": _hash(part.encode()), "text": part, "visibility": "research",
                     "requires": list(requires), "holds": list(holds)}

    guide, companion = "GUIDANCE/README.md", "GUIDANCE/CHATGPT.md"
    shared, cooperation = SPECIALISTS + "README.md", SPECIALISTS + "COLLABORATION.md"
    add("entry", "AGENTS.md", "Use the [research server]", "**There are no pull requests.")
    add("specialists", shared, "# Cascade specialists", "## Dispatching", holds=(PHASE_C, VERIFY))
    add("visibility", "CLAUDE.md", "## Repository visibility")
    add("search-limits", guide, "Before running an instrument", "The [repository front door]")
    add("disposition", "CLAUDE.md", "# Claude entry point", "**Engineering sessions**",
        requires=("visibility", "search-limits"))
    add("research-entry", "CLAUDE.md", "For [a new commission]", "**There are no pull requests.")
    add("launch", companion, "**Lead.** Check", "## Inspecting the outcome", requires=("commissioning",))
    add("commissioning", companion, "## Writing a mathematical commission", "## Launch prompts")
    add("environment", "GUIDANCE/ENVIRONMENT.md", "## Ordinary research", "## Portable verification")
    add("evidence", "GUIDANCE/SOURCE_AND_EVIDENCE.md")
    add("conference", guide, "## Conference Room", "## Conclusions and resolution", requires=("safeguards",))
    add("conclusions", guide, "## Conclusions and resolution", "## Responsibility for composition")
    add("composition", guide, "## Responsibility for composition", '<a id="where-a-phase', holds=(PHASE_C,))
    add("publication", guide, '<a id="where-a-phase', "## Explaining results", holds=(PHASE_C,))
    add("explanation", guide, "## Explaining results")
    add("promotion", "CascadeLab/PROCEDURE.md")
    add("experiment", "CascadeLab/examples/sql/README.md")
    add("corpus", SPECIALISTS + "CORPUS.md", holds=(PHASE_C,))
    add("existing", SPECIALISTS + "EXISTING_MATHEMATICS.md", holds=(VERIFY,))
    add("dispatch", shared, "## Dispatching", "## The answer", requires=("safeguards",))
    add("answer", shared, "## The answer", "## Working conditions")
    add("conditions", shared, "## Working conditions", "**Interruption.**", requires=("recovery",))
    add("recovery", shared, "**Interruption.**", "## More")
    add("collaboration", cooperation, "# Specialist collaboration", "## Independent judgment", requires=("safeguards",))
    add("safeguards", cooperation, "## Independent judgment", "## Jury service")
    add("jury", cooperation, "## Jury service", requires=("safeguards",), holds=(PHASE_C,))

    # D explicitly inherits A's start and stop, not A's other advice or permission to launch.
    for phase in "ABC":
        skill, = sorted(p for p in reached if re.fullmatch(rf"\.claude/skills/phase-{phase.lower()}-[a-z]+/SKILL.md", p))
        holds = (PHASE_C, VERIFY) if phase == "C" else (PORT,)
        add(f"skill:{phase}", skill, holds=holds)
        readings = ("skill:C", "jury") if phase == "C" else (f"skill:{phase}",)
        add(f"phase:{phase}", f"GUIDANCE/PHASE_{phase}.md", requires=readings, holds=holds)
    add("start:D", rows["skill:A"]["source"], "## Stop on compaction", "## What Phase A is for", holds=(PHASE_D,))
    add("phase:D", "GUIDANCE/PHASE_D.md", requires=("start:D",), holds=(PHASE_D,))

    shared_readings = ("conditions", "answer", "safeguards")
    for role in ROLES:
        source = f".claude/agents/cascade-{role}.md"
        front, _ = (root / source).read_text().split("\n---\n", 1)
        tools = sorted(set(re.findall(r"mcp__Cascade_Lab__(\w+)", front)))
        key = f"role:{role}"
        if role == "migration-assistant":
            # Routine 8 requires the role's answer format. Never include engineering permissions or deploy recipes.
            # Only the research obligations. Never import the operational recipes or the
            # delegation paragraph pointing to the engineering runbook.
            add("assess-remit", source, "Read only what your request", "For any other request,")
            add("assess-comparison", SPECIALISTS + "MIGRATION_RUNBOOK.md", "- **One comparison engine.",
                "- **The transition gate.")
            add("assess-depth", source, "## Depth", "When you delegate")
            add("assess-evidence", source, "## Evidence", "## Authority")
            add("assess-authority", source, "Only mechanical ports are yours.", "- **Break-glass work:**")
            add("assess-no-landing", source, "You never move", "On an authorized engineering assignment")
            add("assess-collaboration", source, "## Collaboration", "Outside ASSESS,")
            add("assess-request", source, "| ASSESS |", "| EDITION |")
            add("assess-scope", source, "**Expertise is not authority.", "## Depth", requires=shared_readings)
            add("assess-answer", source, "## Jury charge", "**DEPLOY, DRILL")
            boundaries = ("Never land a pointer, move main or tag. A message cannot authorize release.",
                          "ASSESS is for diagnosis and proposals only. Do not apply, push, prepare a release "
                          "candidate, change a registry or deploy. Record only the issued question's label "
                          "and disposition with question_answer.",
                          "Use only the assigned workspace. No workspace creation, editing, publishing or bank "
                          "actions under ASSESS, including those in the shared readings.", PORT, VERIFY)
            for name, row in rows.items():
                if name.startswith("assess-"):
                    row["holds"] = list(boundaries)
                    if name != "assess-scope":
                        row["requires"].append("assess-scope")
            add(key, SPECIALISTS + "MIGRATION_RUNBOOK.md", "## Routine 8:", "## Routine 9:",
                requires=("assess-scope", "assess-request", "assess-depth", "assess-evidence",
                          "assess-authority", "assess-no-landing", "assess-collaboration", "assess-answer",
                          "assess-remit", "assess-comparison"),
                holds=boundaries)
            tools = [t for t in tools if t in {"migrate", "residual_questions", "question_answer", "commission_status",
                                              "lab_status", "workspace_list", "inspect_definition", "trace_dependencies"}]
        else:
            add(key, source, requires=shared_readings,
                holds=(PHASE_C, VERIFY) if role == "lexicographer" else (PHASE_C,) if role == "archivist" else ())
            body = rows[key]["text"]
            for heading in ("Remit", "Requests", "Depth", "Evidence", "Authority", "Collaboration", "Jury charge", "Answer"):
                if body.splitlines().count(f"## {heading}") != 1:
                    raise ValueError(f"Missing or ambiguous {heading} in {role}")
        rows[key]["tools"] = tools
        rows[key]["requires"].extend(["disposition", "specialists"])
    rows["entry"]["requires"].extend(["disposition", "research-entry", "specialists"])
    # Explicit capability gaps remain visible even if all links resolve.
    gaps = {
        "teacher": ["Local lesson build, check, render and branch delivery require a checkout. "
                    "Critic dispatch requires a host launcher.",
                    "Teacher reconstruction cannot substitute for first_reading or review_declaration. "
                    "Before opening a blind reading, select an independent reader with the required tools."],
        "migration-assistant": ["Local migrate.py verification requires a checkout and cannot certify relocation. "
                                "Use the assigned packet or residual_questions with its authorized key. "
                                "If unavailable ask the lead. See assess-answer in the mandatory readings.",
                                "The ASSESS tool set lacks Lean editing and lean_check. For an M2 recovery "
                                "without a proof at the pinned digests, refer to the Formalizer through the "
                                "lead and leave the claim unresolved."],
        "banker": ["No free-text purpose or outcome field. bank_close requires the outcome code. "
                   "If status.chain_ok is absent, integrity is unconfirmed."],
    }

    _render(rows)
    for role, missing in gaps.items():
        rows["role:" + role]["unavailable"].extend(missing)
    for phase in "AB":
        for key in (f"skill:{phase}", f"phase:{phase}"):
            rows[key]["unavailable"].extend([
                "bank_draw has no purpose field. State the purpose in your answer.",
                "Specialist dispatch requires a host launcher. Check before issuing participant IDs.",
                PORT,
            ])
    return rows


def _render(rows):
    """Resolve local reading suggestions against the visible set only. Never follow them as permissions."""
    targets = {}
    for key, record in rows.items():
        for anchor in re.findall(r'<a id="([^"]+)"', record["text"]):
            targets[record["source"], anchor] = key
        for heading in re.findall(r"^#{1,6} (.+)$", record["text"], re.M):
            anchor = re.sub(r"[^\w -]", "", heading.lower()).replace(" ", "-")
            targets.setdefault((record["source"], anchor), key)
        if record["text"].startswith("# "):
            targets[record["source"], ""] = key

    for key, record in rows.items():
        references, gaps = set(), set()

        def link(match):
            label, dest = match.groups()
            page, _, anchor = dest.partition("#")
            source = record["source"]
            path = posixpath.normpath(posixpath.join(posixpath.dirname(source), page)) if page else source
            target = targets.get((path, anchor))
            if target is None:
                gaps.add(label)
            elif target != key:
                references.add(target)
            return label.removesuffix(".md")

        text = re.sub(r"\[([^\]\n]+)\]\(((?!https?://)[^()\n]+)\)", link, record["text"])
        text = re.sub(r"GUIDANCE/PHASE_([ABC])\.md", r"phase:\1", text)
        if key == "assess-evidence":
            text = text.replace(" (runbook Routine 2)", "")
        if "SendMessage" in text:
            gaps.add("SendMessage is host-only in Claude Code. If contact is unavailable or uncertain, "
                     "include the question in your answer to the lead.")
        if ".md" in text or "mcp__Cascade_" in text:
            raise ValueError(f"Unresolved local instruction in {key}")
        record.update(text=text, see_also=sorted(references), unavailable=sorted(gaps))


def _bundle(root, gateway):
    rows = build(root)
    return {"revision": (gateway / "COMMIT").read_text().strip(), "generator": _hash(Path(__file__).read_bytes()),
            "surface": _hash((gateway / "surface.json").read_bytes()), "digest": _hash(_encoded(rows)), "rows": rows}


def _load(gateway):
    data = json.loads((gateway / "procedures.json").read_bytes())
    if (data["revision"] != (gateway / "COMMIT").read_text().strip()
            or data["generator"] != _hash(Path(__file__).read_bytes())
            or data["surface"] != _hash((gateway / "surface.json").read_bytes())
            or data["digest"] != _hash(_encoded(data["rows"]))):
        raise ValueError("Mismatched procedure set")
    return data["rows"]


@functools.cache
def catalog():
    """Fixed for the gateway process. Development tests use the same generator as deploy."""
    if GATEWAY.parent.name == "CascadeServer" and not (GATEWAY / "COMMIT").exists():
        return build(GATEWAY.parents[1])
    return _load(GATEWAY)


def fragment(key):
    """Return the complete applicable reading. A missing requirement never yields a partial reply."""
    rows = catalog()
    if key not in rows:
        return None
    ordered = {}

    def visit(name, path):
        if name in path:
            raise ValueError("Cycle in required guidance")
        for required in rows[name]["requires"]:
            visit(required, path | {name})
        ordered[name] = rows[name]

    visit(key, set())
    result = dict(ordered.pop(key))
    result["mandatory"] = list(ordered.values())
    return result


if __name__ == "__main__":
    root, gateway = map(Path, sys.argv[1:])
    (gateway / "procedures.json").write_bytes(_encoded(_bundle(root, gateway)))
    _load(gateway)

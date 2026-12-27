# The Explorer

One subject of the corpus at a time, from a question, at `https://cascadelab.dev/atlas/explorer/`. `index.html` is the page: one file, no build
step, no libraries and no data. The gateway serves it as it serves the [Atlas](../README.md), and gives it the addresses it reads in
`<script id="atlas-config">`. Everything it shows of the mathematics comes from the served edition's `graph/` (`CascadeMemory/consolidation/graph.py` on
`main`, whose README describes the files).

**Nothing about a subject is written here.** The page has one way of composing any subject, and no code or text names one. If a subject reads badly,
its Lean or the comments in it are what to change. The sentences in the page are the interface's own: labels, what a mark means, what is missing.

## How a subject is composed

- A subject is a part of the module names, such as `Withdrawal` or `Withdrawal.Examples`. A section is a module. Sections stand after what they use, worked cases last.
- Running text is the comments and docstrings of the Lean files. A name in backticks becomes a link when it means one declaration near by. When it means none, or
  only one far away, it is marked, and Coverage lists it.
- A statement is shown when its file's text names it, it has a docstring, it is an object or an open statement, it has the form of a limit, or it lists sets outright. The others are under a fold in place.
- A module with `Examples` in its name, or whose declarations mostly have it, is a worked case.
- A theorem of the form `P S ↔ {a, b} ⊆ S ∨ c ∈ S`, over a finite listed type, gets checkboxes: the page compares the sets, and the theorem gives the answer.
- Premises are read from the printed statement, before the colon. What follows the colon stays in the statement.
- Limits, counterexamples, characterizations and the like are read from the form of a statement (`facts.py`), so some limits are missing and some entries are not limits. They are marked
  *by its form* and listed, and nowhere counted as the limits there are.
- The opening question, and anything else the Lean does not hold, is shown as missing.

## Withdrawal

Withdrawing a statement follows every recorded reference of the corpus upward (`uses.json`). *Its meaning* is affected when a statement or a definition refers to
something affected; *its proof* when only the proof does. This says what to reread. It does not say that anything is needed, or false.
Each affected statement is marked as referring to what is withdrawn itself, or only through others. A result that takes an open statement as a hypothesis does not refer to it by that:
the withdrawal lists such results by themselves, and counts one as affected only where it also refers to it. Choosing a name in the list brings its statement into view.

## Addresses

`…/explorer/e/<revision>/#s=<subject>&p=<section>&d=<declaration>&v=<reading>&w=<withdrawn, …>&q=<question>`, each part optional. A name the edition does not
have is said to be missing. With `d` alone, as the Atlas links here, the whole subject around the declaration opens at it: the first part of its module's name.

## A selection

With `{"graph": "./", "directory": "./"}` as its configuration (the Atlas takes the same) the page reads the directory it stands in and links to nothing else.
That is how a controlled population is shown. Its files say `population.masked`, and then the page counts only what they give: roles, open statements, module comments
and standings are never in them, and a stage can hold back statements, values, docstrings, uses or Lean text. The page lists what is not given, and calls none of it zero or missing from the Lean.

## Checking a change

`check.js` does in a browser what a reader does (its head says how to run it); `--masked` takes directories made by `graph.py room`. A draft in a server workspace made with `base="atlas"` is at
`/atlas/preview/<workspace>/explorer/`, and `atlas_accept` takes it.

# The Atlas

One page over the Lean corpus, open to anyone: **https://cascadelab.dev/atlas/lean/**

It draws what each declaration refers to and what refers to it, down to single references, and the same declarations in
groups that open. Both come from the edition of the corpus the server serves, adopted and developing declarations alike.

| | |
|---|---|
| The page | `Atlas/app/index.html` on this branch, `atlas`. This is the only copy: one HTML file, no build step, no libraries. It holds no mathematics. |
| The data | The served edition's declaration graph, `/atlas/lean/graph/<revision>/`, made from Lean by `CascadeMemory/consolidation/graph.py` on `main`. Only the served revision can be read. |
| The serving code | `CascadeServer/gateway/cascade_gateway/atlas.py` on `main`. |

## Reading it

The line under the title always says which revision and build is shown, what made it, how many declarations of each
standing it holds, and whether it is stale, incomplete, or approximate in telling the layers apart. **What this shows and
omits** gives the reasons, the omissions and the digests.

**Dependencies** starts from one declaration or module. What uses it stands to the left, what it uses to the right, so
every arrow runs from what refers to what it refers to. On a narrow screen the same columns stand one under the other.
Choose the direction and the number of steps; a long column is folded into groups that open in place. Choosing a line or a
name shows the reference itself: the layer it stands in, and the Lean text with the place marked. Farther away it shows one
shortest chain of references. **Inside it** draws a module's own declarations in the order they are written, with an arc
for each reference between them.

**Groups** draws the declarations as discs, by module name (developments, their parts, modules) or by computation from
the references (clusters, small clusters). Open a disc to see its members, down to declarations. Choosing a line lists every
reference behind it, read from the declarations and compared with the count on the map. The panel shows how a group's
declarations fall under each other grouping. None of the groupings is the structure of the mathematics.

Going from Dependencies to Groups shows where the declaration or module sits, and it keeps a broken ring while other groups are
opened. Dependencies then returns to it, with its direction and steps, unless another declaration or module was chosen among the
groups. Opening one is not choosing it.

| Mark | Meaning |
|---|---|
| S, solid blue | a reference in the statement |
| D, dashed orange | in a definition's value |
| P, dotted green | in a proof |
| G, thin with an open arrowhead | only in parts Lean generated for the declaration |
| I, double line | one file imports another; not a reference |
| disc with a whole edge, with a broken edge | group by module name, computed group |
| circle, square, diamond, triangle | theorem; definition; structure or inductive; open statement |
| filled, hollow | adopted, developing |

Nothing is left out silently. A capped drawing gives the true number and lists the rest in the panel. "Nothing uses it" says
whether the view is complete enough to conclude that. A file that cannot be read makes a trace incomplete, by name. An
address of a revision that is not served says so and offers the present one.

Keyboard: every control and list by Tab. On the map of groups the arrow keys move between marks, Enter selects, Space opens
or closes, `+` and `-` zoom, `0` fits. After a group, a connection or a reference is opened the focus is on its button or its title.

## Addresses

`/atlas/lean/` shows the edition served now, `/atlas/lean/e/<revision>/` that revision or none. Everything selected is after
the `#`, each value through `encodeURIComponent`. **Copy address** gives the present selection with its revision.

| | |
|---|---|
| `d=<declaration>` | its references; with `to=<declaration>`, the reference or chain between them |
| `card=<module>` | the module; `to=<module>` the references between two; `inside=1` its own, with `d=` and `to=` for one of them |
| `g=<grouping>` | `development`, `part`, `module`, `cluster` or `cluster-fine` |
| `g=…&in=<declaration>` | the group that holds it, opened. `at=<grouping or d>` selects at that level and does not open it; `to=`, `tat=` name the other end of a connection; `open=` lists the open groups, `all=1` draws them all |
| `l=sdpgi` | layers shown; `dir=uses` or `by`; `steps=1`, `2`, `3`, `5` or `all`; `fold=<grouping>` or `none` |

A group is named by a declaration in it, never by its number. Links to the Explorer carry the same revision and declaration.

## When the server has no declaration graph

The page then shows the modules of the served edition from `/atlas/lean/data/`, how many references join them, and their
statements, and says that single references, layers, clusters and tracing are not available. It takes nothing from another
edition or release.

## A selection for an independent reader

With `"directory": "<path>/"` in its configuration the page reads a view made by `graph.py room` as a plain directory. It
then asks for nothing else and shows no revision, repository, or link to the Explorer.

## Editing the page

**Claude Code**: `git worktree add ../atlas atlas`, edit `Atlas/app/index.html`, commit, `git push origin atlas`. The served
page follows within a minute; no deploy is needed.

**ChatGPT, or any client with the Cascade Lab tools**: `workspace_create(workspace="atlas-<something>", base="atlas")`,
edit `Atlas/app/index.html` with `file_edit` or `file_write`, open `https://cascadelab.dev/atlas/preview/atlas-<something>/`,
then `atlas_accept(workspace="atlas-<something>")`. If the branch moved meanwhile the draft is replayed onto it, and
conflicting edits are refused whole. Retire the workspace when done. `atlas_info` says this from inside a session.

- Read the configuration from `<script id="atlas-config">` and fetch everything else. Put no data in the page.
- Escape everything that comes from the corpus before showing it.
- Ask for files with the revision and `view` of the manifest, so that a refresh in between cannot mix two editions.
- Never show another edition's data in place of a missing file.
- Tell layers, groupings and standings apart by shape, dash or letter as well as colour.

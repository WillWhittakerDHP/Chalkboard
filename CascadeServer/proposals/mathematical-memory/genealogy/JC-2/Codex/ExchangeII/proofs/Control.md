# Independent proof control

## 1. Length of a distinguishing sequence

Let \(P_t\) group worlds that agree on the final answer for every word of length at most \(t\). The empty word gives \(P_0\) exactly \(k\) blocks. To form \(P_{t+1}\), retain two worlds together precisely when their current answers agree and every action takes them into the same \(P_t\) block as each other. This follows by splitting off the first action of each nonempty word.

Each partition refines the preceding one. An equality at any step persists forever by the recursion. Thus if a pair is first distinguished at length \(d\), all \(d\) steps from \(P_0\) to \(P_d\) strictly increase the block count. Hence \(k+d\le n\).

For sharpness put \(m=n-k\). On worlds \(0,\ldots,n-1\) use the sole action \(i\mapsto\min(i+1,n-1)\). Give worlds \(0,\ldots,m\) one answer and each remaining world a distinct new answer. Starting at 0 and 1, both answers agree for every length below \(m\). At length \(m\) the worlds are \(m,m+1\), which exist since \(k\ge2\) and have different answers. This includes \(m=0\). For \(k=1\) no pair is distinguishable.

## 2. Coarsest sufficient records

Write \(A(x)\) for the nonempty set allowed at world \(x\). Compare records by their partitions, allowing arbitrary record labels. Take \(S\) to consist of just the empty word in the static case and all finite words in the dynamic case. Actions are common total deterministic maps, and \(wx\) denotes the result of applying word \(w\) to \(x\).

Join two worlds by an undirected edge if
\[
 A(wx)\cap A(wy)\ne\varnothing \quad\text{for every }w\in S.
\]
**A coarsest sufficient record exists exactly when every connected component \(C\) satisfies**
\[
 \forall w\in S,\qquad \bigcap_{x\in C} A(wx)\ne\varnothing.
\]
When it exists, report the initial world's component.

Indeed, checking whole nonempty fibers suffices because all their subgroups inherit any common answer. Each edge can be identified by a sufficient record that merges just its endpoints and leaves all other worlds separate. A coarsest sufficient record must therefore identify entire components by transitivity of equality. Conversely, each fiber of any sufficient record is pairwise adjacent and hence contained in a component. This forces the component partition and proves the criterion. Empty worlds give the empty partition vacuously.

In the dynamic case the graph changes, but it suffices to test each **dynamic** component's common answer at the empty word. Applying any word to an edge yields equal or adjacent worlds, since every continuation can be appended to that word. Thus a component's image lies within a single component, whose common answer works for that word. The answer may vary with the word.

Static existence implies dynamic existence because every dynamic component lies inside a static one. The converse fails. Give three worlds allowed sets \(\{1\},\{1,2\},\{2\}\) and use one action swapping the first two and fixing the third. The static graph is connected without a common answer. Dynamically only the first two remain adjacent and their common answer is 1.

Even transitivity of pairwise compatibility alone is insufficient. With \(\{1,2\},\{2,3\},\{3,1\}\) and the identity action the graph is complete in both versions, yet the triple intersection is empty.

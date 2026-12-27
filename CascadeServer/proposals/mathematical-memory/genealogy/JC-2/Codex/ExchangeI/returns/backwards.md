**Descendant.** Imagine an instrument that tells an investigator exactly which distinctions in the history of an inquiry may safely be forgotten. It can certify that every possible report admits an acceptable answer, yet prove that no investigator with the proposed memory can consistently issue those answers. It can then identify the cheapest repair, which might involve remembering one bit instead of running another test.

**Earliest missing construction.** Give an answer a way to be compared with an answer to a *different* question. A list of acceptable answers for each question alone leaves this comparison undetermined.

Take questions \(q\), possible situations \(w\), answer sets \(A_q\), and acceptance relations \(w\models_q a\). For each specified common subquestion \(s\le q\), give a map \(r_{qs}:A_q\to A_s\). Require identity, composition along nested subquestions, and preservation of acceptance under restriction. A test at a history \(h\) has possible reports \(o\), each retaining a subset \(W_{ho}\subseteq W_h\). Require these subsets to cover \(W_h\). They may overlap.

**Forward derivation.** At a terminal history, the answers justified by the reports are

\[
B_h=\bigcap_{w\in W_h}\{a:w\models_{q_h}a\}.
\]

For a proposed plan, specify which pairs of terminal histories must give the same answer on which common subquestions. These are the distinctions the investigator agrees to forget. Form the set of tuples in \(\prod_h B_h\) satisfying the corresponding restriction equalities. A tuple gives an implementable answer policy if the investigator can retain the full history until issuing those restricted answers. Conversely, any such policy gives a tuple. Test choice can now minimize worst-case cost over plans with a nonempty tuple set.

The first failure occurs if one summarizes a subtree by whether it succeeds. Two successful subtrees can impose incompatible answers on a shared question. Instead retain the set of possible joint answers on all questions shared with the exterior. Combine children by matching shared answers, then project away internal answers. This recursion is exact for finite trees when every constraint crossing a subtree boundary is represented there.

**Resistance.** Let three terminal questions concern pairs \(xy,yz,zx\) of binary answers. Each permits precisely \(01,10\). Require agreement on each shared letter. Every individual answer extends across either neighboring overlap, yet a global tuple would two-color a triangle. Local extension checks miss the obstruction. More sharply, if acceptance comes from a single globally consistent assignment common to all terminal situations, this example is impossible. The framework must distinguish agreement required across different situations from agreement inherited within one situation.

**Weakening and prediction.** Permit a shared answer to depend on which of two histories occurred, at a stated memory cost. For pair questions requiring specified equal or unequal bits, consistency holds exactly when every cycle contains evenly many inequalities, by propagating a starting bit along a spanning forest. If each letter occurs twice, dropping one agreement per odd-parity cycle suffices and is necessary for disjoint cycles. Thus switching one pair from unequal to equal on the triangle should eliminate the need for extra memory without changing any local answer count or single-letter projection. That provides a direct test against theories that rank inquiries using only those local quantities.

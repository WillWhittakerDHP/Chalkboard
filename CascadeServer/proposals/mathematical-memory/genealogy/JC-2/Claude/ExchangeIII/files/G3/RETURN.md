# G3. Sayings about the record

**Setting.** `R i X` is the set of situations in which all that `i` has said is so, if `X` are the parties not at fault. A verdict is an `X` with: `i ∈ X` iff `R i X` is non-empty ("what it said can all be so"). For sayings about the outside only, there is one verdict and it is Z1's (`outside`). Proved means in `Main.lean` (43 theorems, standard axioms only).

## Strongest: speaking has a price (proved)
1. **Nobody can talk itself out of fault** (`price`, `no_self_vindication`). When a party says more, the verdicts clearing it shrink to those where its new words can also be so. No verdict against it is lost. Every new verdict is against the speaker, and its earlier words alone would have been blameless there.
2. **A settled truth, spoken, can open a question** (`truth_keeps`, `truth_opens`). Saying what holds in every verdict loses none, but may add some. A has said "B is at fault"; B is silent; the only verdict is against A. B says so. Now there are two, one against B. Stating the settled answer opened the question.
3. **A newcomer** (nobody has yet spoken of it) rules out a verdict iff, there, its words could be so just when it is at fault (`newcomer_removes_iff`). Not speaking of itself, it settles and opens nothing (`quiet`).
4. **By accusing, a newcomer settles only by accusing itself too** (`accusing_others`, `sacrifice`): "that one is at fault, and so am I". It is then at fault in every verdict; those left clear somebody else it accused. With one such speaker for each party cleared, *any* verdict on a record of accusations can be made the only one (`chorus`, `any_verdict_can_be_settled`). If "or" may be used about oneself, one faultless saying does it: "it is one of these, or I am at fault" (`settle_free`).

## When is there a verdict? (proved)
- Every record whose sayings look along `D` has exactly one verdict iff looking never goes on for ever. "Never two" already needs this for any number of parties; "never none" needs it for finitely many (`definite_iff`, `never_none_iff`).
- None: one party, "I am at fault". Two, by accusation: A and B accuse each other. A ring of accusers has a verdict iff its number is even. Verdicts on accusations never contain one another (`self_accuser`, `accuse_each_other`, `ring_iff`, `acc_antichain`).

## Orders of speaking (proved)
Each speaks once and is judged then; the unfaulted count as clear. *Opposed* sayings are those that others' faults can only help.
- Nobody is wrongly cleared, only wrongly faulted. Every timeless verdict is what some order leaves, those at fault speaking first. So **a record has a verdict iff in some order nobody is faulted who is right in hindsight** (`cleared_rightly`, `hindsight`, `every_verdict_has_an_order`).
- **Every order leaves a verdict iff each party, together with those it accuses, contains a circle**: some parties accusing nobody outside it, none accusing itself (`every_order_iff`). All three cases occur: mutual accusers (every order, against the first speaker), a chain of three (some orders), "I am at fault" (none).
- Mutual support is different: speaking in turn reaches at most one verdict, the most lenient. Two who vouch for each other have a second that no order reaches (`support_one`, `vouch`).
- If parties may speak again and be cleared, two opposed camps can reach a verdict from any state (`two_camps`). In general not: in `trap` the only verdict clears 0, and once 0 has spoken first no further speech reaches it.

## Questions that arise only here
- *Who is at fault?* with two verdicts, which no outside fact separates.
- A question with no verdict. A party's further speech can then create one only against itself.
- "How many answers has this had?" has one right answer at every moment, never settled. Any answer, even a wrong one, settles "Has anybody answered?" (`how_many`, `anybody`).

## What is known already
Verdicts on pure accusations are the kernels of a directed graph, or Dung's stable extensions. Well-foundedness is close to work on Boolean networks, `quiet` to splitting in logic programming, 2 to failure of cautious monotony. This is from memory; I have not searched for sources for the rest.

## What failed or is limited
- 1 needs others to speak only of who is at fault, not of the words used. If C has said "B never spoke", B's speech changes what C said and 1 can fail.
- "This question has no answer" is not in Lean. Read as "this record does not have exactly one verdict", it is simply false (by hand).
- "Never none" fails to be characterised for infinitely many parties; Yablo's paradox lives there; I believe it is open.
- My first guess for "every order", transitive accusation, is not necessary.

## Next problem
Without an odd ring, can speaking again always reach a verdict? Computed: true for all graphs up to 4 parties and 20,000 random ones on 5 or 6. Hand sketch: apply `two_camps` to each mutually reachable group, innermost first.
```lean
∀ (N : Type) [Finite N] (acc : N → N → Prop),
  (∀ (n : ℕ) (f : ℕ → N), Odd n → (∀ k, acc (f k) (f (k+1))) → f n ≠ f 0) →
  ∀ X, ∃ Y, Leads (accuse acc) X Y ∧ Fixed (accuse acc) Y
```

Small cases: `c.py`, `d.py`. Read: `growlib/Z1.lean` only.

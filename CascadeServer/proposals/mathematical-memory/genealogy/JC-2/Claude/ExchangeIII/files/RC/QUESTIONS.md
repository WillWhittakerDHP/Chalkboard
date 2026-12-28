# Questions (written before any proof)

Setting: finite state set S, operations a, reading r(a,s), move m(a,s); the table is known, the state is not.

1. (MOST WANTED) Acting can destroy options: it may merge states, or lead somewhere without a way back.
   Since some of my goals are not yet known, when is *no* operation ever regrettable - i.e. every goal
   (of knowledge or of control) that I could force before an operation I can still force after it?
   Is there a criterion readable from the table, on single states and pairs, or must one look at
   whole sets of possible states?
2. The same for knowledge only: when does no operation ever destroy an answerable question about the initial state?
3. If only a particular set B of initial states is possible, is safety of B decided by the pairs in B,
   by the k-element subsets for some fixed k, or by nothing smaller than B? Same answer for knowledge and control?
4. In an arbitrary device, some things can be learned "for free" (learn, then restore the situation).
   Are free facts jointly free? Is pairwise free separation enough for free identification?
5. Every two states can be told apart by some experiment. When does it follow that one adaptive
   experiment identifies the state? What in the table is to blame when it does not?
6. How long must an undoing or an identifying strategy be, in terms of |S|?

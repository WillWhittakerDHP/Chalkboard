# Questions these files make possible (written before any proof)

1. **How local is being able to succeed?**  `exists_list` passes from pairs to a whole finite family, for one kind of goal
   (know `f` for good) and for lists.  For which goals `I` and which acts does "every part of at most `k` situations can be
   settled" give "the whole can be settled"?  Is there a number `k` read off the goal alone, and which hypotheses
   (exact acts, a goal that lasts, finiteness) can go?  **<- the one I most want answered**
2. **When is choosing as one goes worth nothing?**  Plans can beat lists in general.  Is there a natural class of goals for
   which a plan for each small part already gives one fixed list for the whole?
3. **How long must the common list be?**  `exists_list` gives |F|^4, through the size of a closed family.  If small parts are
   settled within `N` acts, is there a bound that does not see the closed family at all, only the number of starts?  Is
   log(number of starts) the right order?
4. **What is lost for good?**  A situation set can be settled now and unsettlable after one wrong act.  Is "nothing one does
   can spoil it" better behaved (more local, stable under acts) than "can be settled"?
5. **Relational acts.**  With several possible effects, does any finite `k` work for question 1?
6. **Records.**  `record_survives` is about one plan; what is the least number of losses that some plan of given length can
   survive, and do repeated acts always buy it when acts change the situation?
7. **Marginals.**  `marginals_iff` is for bits and all nonnegative weights; what changes if weights are only those that arise
   as laws of the record of a plan?

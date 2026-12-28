import Search
open Search
-- Codex's flip: is there a policy with no probe, with one probe, and where does it end from each start (world, probes)?
#eval ((search Conduct.flip [()] 0 Finset.univ).isSome, (search Conduct.flip [()] 1 Finset.univ).isSome)
#eval match search Conduct.flip [()] 1 Finset.univ with | some p => [true, false].map (p.run Conduct.flip) | none => []

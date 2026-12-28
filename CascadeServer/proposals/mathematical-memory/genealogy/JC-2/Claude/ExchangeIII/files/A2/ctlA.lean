import E1
import Sharper
import AllLengths
import LocalSafety
import Sayings
import Fair
import Z1
import Open
set_option maxHeartbeats 400000
-- control A: a shelf theorem, word for word
example {X E O : Type} [DecidableEq X] {eff : E → X → X} {F : Finset X} (hF : ∀ e, ∀ x ∈ F, eff e x ∈ F) : ∃ w : List E,
    w.length ≤ (F.card - (F.image (Acts.after eff w)).card) * F.card.choose 2 ∧ Successor.Final eff F w := by first | exact? | grind | aesop

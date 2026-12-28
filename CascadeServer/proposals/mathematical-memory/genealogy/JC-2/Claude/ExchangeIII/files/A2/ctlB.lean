import E1
import Sharper
import AllLengths
import LocalSafety
import Sayings
import Fair
import Z1
import Open
set_option maxHeartbeats 400000
-- control B: the answer to P3's finite case, stated as a problem
example (G H S Y : Type) [Group G] [MulAction G H] [MulAction G S] [MulAction G Y] [Finite Y] (A : H → List S → Set Y)
  (hA : G1.MovesT G A) (E : Setoid H) (hE : G1.Inv G E) (h : ∀ n, G1.Linked G A E n) :
  ∃ f : H → List S → Y, (∀ h h', E h h' → f h = f h') ∧ (∀ (g : G) h l, f (g • h) (g • l) = g • f h l) ∧
    (∀ h l, f h l ∈ A h l) ∧ G1.Keeps A f := by first | exact? | grind | aesop

import E1
import Sharper
import AllLengths
import LocalSafety
import Sayings
import Fair
import Z1
import Open
set_option maxHeartbeats 400000
example : Paused.P3 := by unfold Paused.P3; intros; first | exact? | grind | aesop
example : ¬ Paused.P3 := by unfold Paused.P3; first | exact? | grind | aesop

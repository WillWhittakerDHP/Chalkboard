import E1
import Sharper
import AllLengths
import LocalSafety
import Sayings
import Fair
import Z1
import Open
set_option maxHeartbeats 400000
example : Paused.P4 := by unfold Paused.P4; intros; first | exact? | grind | aesop
example : ¬ Paused.P4 := by unfold Paused.P4; first | exact? | grind | aesop

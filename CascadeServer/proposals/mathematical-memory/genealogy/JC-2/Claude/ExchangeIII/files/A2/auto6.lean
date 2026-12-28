import E1
import Sharper
import AllLengths
import LocalSafety
import Sayings
import Fair
import Z1
import Open
set_option maxHeartbeats 400000
example : Paused.P6 := by unfold Paused.P6; intros; first | exact? | grind | aesop
example : ¬ Paused.P6 := by unfold Paused.P6; first | exact? | grind | aesop

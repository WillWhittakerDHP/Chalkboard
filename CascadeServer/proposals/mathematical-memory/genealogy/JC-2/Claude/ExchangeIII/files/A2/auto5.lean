import E1
import Sharper
import AllLengths
import LocalSafety
import Sayings
import Fair
import Z1
import Open
set_option maxHeartbeats 400000
example : Paused.P5 := by unfold Paused.P5; intros; first | exact? | grind | aesop
example : ¬ Paused.P5 := by unfold Paused.P5; first | exact? | grind | aesop

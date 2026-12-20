import IntervalCertificates.JointShortLevel18

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

def layer19 : Rows := ![
  [],
  [![0,0,0,131068,0,0,124,0,0],
   ![0,0,0,524286,0,0,126,0,0]],
  [![0,0,0,131068,0,0,124,0,0],
   ![0,0,0,524286,0,0,126,0,0]],
  [],
  [![524284,0,0,0,252,0,0,0,0],
   ![1048572,0,0,0,252,0,0,0,0]]]

def exits19 : Stops := ![[],
  [
   ([5,3,1,6,3,1,6,3,1,6,3,1,6,3,1],[6,3,1],[4,0])],
  [
   ([5,3,1,6,3,1,6,3,1,6,3,1,6,3,1,4,0],[6,3,1],[])],
  [],
  [
   ([5,3,1,6,3,1,6,3,1,6,3],[1,6,3],[1,6,6,3,0,6]),
   ([5,3,1,6,3,1,6,3,1,6,3,1,6,3],[1,6,3],[0,6,6]),
   ([5,3,1,6,3,1,6,3,1,6,3,1,6,3],[1,6,3],[1,6,6])]]

theorem stops19 : applied 19 true exits19 := by decide +kernel

theorem step19 : ∀ s d, test 18 true layer18 layer19 exits19 s d = true := by
  decide +kernel


end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short

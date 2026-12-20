import IntervalCertificates.JointShortLevel16

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

def layer17 : Rows := ![
  [],
  [],
  [],
  [![0,0,65532,0,0,0,0,124,0],
   ![0,0,131068,0,0,0,0,124,0],
   ![0,0,131070,0,0,0,0,126,0],
   ![0,0,262142,0,0,0,0,126,0],
   ![0,32762,32760,0,0,120,0,0,2],
   ![0,131070,131068,0,0,124,0,0,2],
   ![2,32760,32760,0,2,120,0,0,0],
   ![2,131068,131068,0,2,124,0,0,0],
   ![32760,32760,32760,0,120,120,0,0,0],
   ![131068,131068,131068,0,124,124,0,0,0]],
  [![131068,0,0,0,124,0,0,0,0]]]

def exits17 : Stops := ![[],
  [],
  [],
  [],
  [
   ([0,5,3,1,6,3,1,6,3,1,6,3],[1,6,3],[1,6,6])]]

theorem stops17 : applied 17 true exits17 := by decide +kernel

theorem step17 : ∀ s d, test 16 true layer16 layer17 exits17 s d = true := by
  decide +kernel


end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short

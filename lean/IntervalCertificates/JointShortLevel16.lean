import IntervalCertificates.JointShortLevel15

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

def layer16 : Rows := ![
  [],
  [![0,0,0,16380,0,0,60,0,0],
   ![0,0,0,65534,0,0,62,0,0]],
  [![0,0,0,16380,0,0,60,0,0],
   ![0,0,0,65534,0,0,62,0,0]],
  [],
  [![65532,0,0,0,124,0,0,0,0],
   ![131068,0,0,0,124,0,0,0,0]]]

def exits16 : Stops := ![[],
  [
   ([5,3,1,6,3,1,6,3,1,6,3,1,4,0],[],[])],
  [
   ([5,3,1,6,3,1,6,3,1,6,3,1,4,0],[],[])],
  [],
  [
   ([5,3,1,6,3,1,6,3,1,6,3,0,6,6],[],[]),
   ([5,3,1,6,3,1,6,3,1,6,3,1,6,6],[],[]),
   ([5,3,1,6,3,1,6,3,1,6,6,3,0,6],[],[])]]

theorem stops16 : applied 16 false exits16 := by decide +kernel

theorem step16 : ∀ s d, test 15 false layer15 layer16 exits16 s d = true := by
  decide +kernel


end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short

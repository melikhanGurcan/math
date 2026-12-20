import IntervalCertificates.JointShortLevel9

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 16000000

def layer10 : Rows := ![
  [],
  [![0,0,0,252,0,0,12,0,0],
   ![0,0,0,1022,0,0,14,0,0]],
  [![0,0,0,252,0,0,12,0,0],
   ![0,0,0,1022,0,0,14,0,0],
   ![124,124,124,124,28,0,12,0,0]],
  [],
  [![1020,0,0,0,28,0,0,0,0],
   ![2044,0,0,0,28,0,0,0,0]]]

def exits10 : Stops := ![[],
  [
   ([0,0,1,6,3,1,5,0],[],[]),
   ([0,0,1,6,3,1,6,1],[],[]),
   ([0,0,5,3,1,5,5,0],[],[]),
   ([0,5,3,1,5,6,3,0],[],[]),
   ([5,3,1,6,3,1,4,0],[],[])],
  [
   ([0,0,1,6,3,1,5,0],[],[]),
   ([0,0,1,6,3,1,6,1],[],[]),
   ([0,0,5,3,1,4,0,4],[],[]),
   ([0,0,5,3,1,4,0,5],[],[]),
   ([0,0,5,3,1,5,5,0],[],[]),
   ([0,5,3,1,5,6,3,0],[],[]),
   ([5,3,1,6,3,1,4,0],[],[])],
  [],
  [
   ([0,0,1,5,1,4,0,6],[],[]),
   ([0,0,1,6,6,3,0,6],[],[]),
   ([0,0,5,3,1,6,0,6],[],[]),
   ([0,3,1,6,3,1,6,6],[],[]),
   ([0,3,1,6,6,3,0,6],[],[]),
   ([5,3,1,6,3,1,6,6],[],[]),
   ([5,3,1,6,6,3,0,6],[],[])]]

theorem stops10 : applied 10 false exits10 := by decide +kernel

theorem step10 : ∀ s d, test 9 false layer9 layer10 exits10 s d = true := by
  decide +kernel


end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short

import IntervalCertificates.JointTerminalRows

/- Candidate rows indexed by the live suffix filter. Each row has
   nine natural-number masks. A set bit i stands for count i. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def tab0 : Rows := ![
  [(fun _ => 0)],
  [(fun _ => 0)],
  [(fun _ => 0)],
  [(fun _ => 0)],
  [(fun _ => 0)]]

def tab1 : Rows := ![
  [(fun _ => 0)],
  [(fun _ => 0),
   ![2,0,0,0,2,0,0,0,0]],
  [(fun _ => 0),
   ![2,0,0,0,2,0,0,0,0]],
  [(fun _ => 0),
   ![2,0,0,0,2,0,0,0,0]],
  [(fun _ => 0),
   ![2,0,0,0,2,0,0,0,0]]]

theorem step1 : ∀ s d, test 0 false tab0 tab1 s d = true := by
  decide +kernel

def tab2 : Rows := ![
  [],
  [![0,0,2,0,0,0,0,2,0],
   ![0,0,6,0,0,0,0,2,0],
   ![0,2,0,0,0,0,0,0,2],
   ![0,6,2,0,0,0,0,2,2],
   ![2,0,0,0,2,0,0,0,0],
   ![2,4,2,0,2,0,0,2,0]],
  [![0,0,2,0,0,0,0,2,0],
   ![0,0,6,0,0,0,0,2,0],
   ![0,2,0,0,0,0,0,0,2],
   ![0,6,2,0,0,0,0,2,2],
   ![2,0,0,0,2,0,0,0,0],
   ![2,4,2,0,2,0,0,2,0]],
  [![0,0,2,0,0,0,0,2,0],
   ![0,0,6,0,0,0,0,2,0],
   ![0,2,0,0,0,0,0,0,2],
   ![0,6,2,0,0,0,0,2,2],
   ![2,0,0,0,2,0,0,0,0],
   ![2,4,2,0,2,0,0,2,0]],
  [![2,0,0,0,2,0,0,0,0]]]

theorem step2 : ∀ s d, test 1 false tab1 tab2 s d = true := by
  decide +kernel

def tab3 : Rows := ![
  [],
  [![0,0,0,6,0,0,2,0,0],
   ![0,0,0,14,0,0,2,0,0],
   ![0,0,2,6,0,0,2,2,0],
   ![0,0,2,14,0,0,2,2,0],
   ![0,0,6,0,0,0,0,2,0],
   ![0,0,6,14,0,0,2,2,0],
   ![0,6,2,0,0,0,0,2,2],
   ![2,4,2,0,2,0,0,2,0]],
  [![0,0,0,6,0,0,2,0,0],
   ![0,0,0,14,0,0,2,0,0],
   ![0,0,2,6,0,0,2,2,0],
   ![0,0,2,14,0,0,2,2,0],
   ![0,0,6,0,0,0,0,2,0],
   ![0,0,6,14,0,0,2,2,0],
   ![0,6,2,0,0,0,0,2,2],
   ![0,6,4,6,0,0,2,0,2],
   ![0,14,12,14,0,0,2,0,2],
   ![0,14,14,14,0,0,2,2,2],
   ![2,4,2,0,2,0,0,2,0],
   ![2,4,4,6,2,0,2,0,0],
   ![2,12,12,14,2,0,2,0,0],
   ![2,12,14,14,2,0,2,2,0]],
  [![0,0,6,0,0,0,0,2,0],
   ![0,6,2,0,0,0,0,2,2],
   ![2,4,2,0,2,0,0,2,0]],
  []]

theorem step3 : ∀ s d, test 2 false tab2 tab3 s d = true := by
  decide +kernel

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal

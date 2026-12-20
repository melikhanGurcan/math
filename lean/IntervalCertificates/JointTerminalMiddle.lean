import IntervalCertificates.JointTerminalStart

/- Candidate rows indexed by the live suffix filter. Each row has
   nine natural-number masks. A set bit i stands for count i. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def tab4 : Rows := ![
  [],
  [![0,0,0,14,0,0,2,0,0],
   ![0,0,2,14,0,0,2,2,0],
   ![0,0,6,14,0,0,2,2,0]],
  [![0,0,0,14,0,0,2,0,0],
   ![0,0,2,14,0,0,2,2,0],
   ![0,0,6,14,0,0,2,2,0],
   ![0,14,12,14,0,0,2,0,2],
   ![0,14,14,14,0,0,2,2,2],
   ![2,12,12,14,2,0,2,0,0],
   ![2,12,14,14,2,0,2,2,0],
   ![12,12,12,14,4,0,2,0,0],
   ![12,12,14,14,4,0,2,2,0]],
  [],
  [![12,0,0,0,4,0,0,0,0],
   ![28,0,0,0,4,0,0,0,0]]]

theorem step4 : ∀ s d, test 3 false tab3 tab4 s d = true := by
  decide +kernel

def tab5 : Rows := ![
  [],
  [],
  [],
  [![0,0,28,0,0,0,0,4,0],
   ![0,0,30,0,0,0,0,6,0],
   ![0,0,62,0,0,0,0,6,0],
   ![0,30,28,0,0,4,0,0,2],
   ![0,30,28,0,0,4,0,4,2],
   ![0,30,30,0,0,4,0,2,2],
   ![2,28,28,0,2,4,0,0,0],
   ![2,28,28,0,2,4,0,4,0],
   ![2,28,30,0,2,4,0,2,0],
   ![28,28,28,0,4,4,0,0,0],
   ![28,28,30,0,4,4,0,2,0]],
  [![28,0,0,0,4,0,0,0,0]]]

theorem step5 : ∀ s d, test 4 false tab4 tab5 s d = true := by
  decide +kernel

def tab6 : Rows := ![
  [],
  [![0,0,0,62,0,0,6,0,0],
   ![0,0,0,126,0,0,6,0,0],
   ![0,0,2,60,0,0,4,2,0],
   ![0,0,2,62,0,0,6,2,0],
   ![0,0,28,62,0,0,6,4,0]],
  [![0,0,0,62,0,0,6,0,0],
   ![0,0,0,126,0,0,6,0,0],
   ![0,0,2,60,0,0,4,2,0],
   ![0,0,2,62,0,0,6,2,0],
   ![0,0,28,62,0,0,6,4,0]],
  [![0,0,62,0,0,0,0,6,0]],
  []]

theorem step6 : ∀ s d, test 5 false tab5 tab6 s d = true := by
  decide +kernel

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal

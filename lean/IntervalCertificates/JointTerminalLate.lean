import IntervalCertificates.JointTerminalMiddle

/- Candidate rows indexed by the live suffix filter. Each row has
   nine natural-number masks. A set bit i stands for count i. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def tab7 : Rows := ![
  [],
  [![0,0,0,126,0,0,6,0,0]],
  [![0,0,0,126,0,0,6,0,0]],
  [],
  [![124,0,0,0,12,0,0,0,0],
   ![252,0,0,0,12,0,0,0,0]]]

theorem step7 : ∀ s d, test 6 false tab6 tab7 s d = true := by
  decide +kernel

def tab8 : Rows := ![
  [],
  [],
  [],
  [![0,0,252,0,0,0,0,12,0],
   ![0,0,254,0,0,0,0,14,0],
   ![0,0,510,0,0,0,0,14,0],
   ![0,254,252,0,0,12,0,0,2],
   ![2,252,252,0,2,12,0,0,0],
   ![252,252,252,0,12,12,0,0,0]],
  [![252,0,0,0,12,0,0,0,0]]]

theorem step8 : ∀ s d, test 7 false tab7 tab8 s d = true := by
  decide +kernel

def tab9 : Rows := ![
  [],
  [![0,0,0,510,0,0,14,0,0],
   ![0,0,0,1022,0,0,14,0,0],
   ![0,0,2,508,0,0,12,2,0],
   ![0,0,2,510,0,0,14,2,0],
   ![0,0,252,510,0,0,14,12,0]],
  [![0,0,0,510,0,0,14,0,0],
   ![0,0,0,1022,0,0,14,0,0],
   ![0,0,2,508,0,0,12,2,0],
   ![0,0,2,510,0,0,14,2,0],
   ![0,0,252,510,0,0,14,12,0]],
  [![0,0,510,0,0,0,0,14,0]],
  []]

theorem step9 : ∀ s d, test 8 false tab8 tab9 s d = true := by
  decide +kernel

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal

import IntervalCertificates.JointTerminalLate

/- Candidate rows indexed by the live suffix filter. Each row has
   nine natural-number masks. A set bit i stands for count i. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def tab10 : Rows := ![
  [],
  [![0,0,0,1022,0,0,14,0,0]],
  [![0,0,0,1022,0,0,14,0,0]],
  [],
  [![1020,0,0,0,28,0,0,0,0],
   ![2044,0,0,0,28,0,0,0,0]]]

theorem step10 : ∀ s d, test 9 true tab9 tab10 s d = true := by
  decide +kernel

def tab11 : Rows := ![
  [],
  [],
  [],
  [![0,0,2044,0,0,0,0,28,0],
   ![0,0,2046,0,0,0,0,30,0],
   ![0,0,4094,0,0,0,0,30,0],
   ![0,2046,2044,0,0,28,0,0,2],
   ![2,2044,2044,0,2,28,0,0,0],
   ![2044,2044,2044,0,28,28,0,0,0]],
  [![2044,0,0,0,28,0,0,0,0]]]

theorem step11 : ∀ s d, test 10 true tab10 tab11 s d = true := by
  decide +kernel

def tab12 : Rows := ![
  [],
  [![0,0,0,4094,0,0,30,0,0],
   ![0,0,0,8190,0,0,30,0,0],
   ![0,0,2,4092,0,0,28,2,0],
   ![0,0,2,4094,0,0,30,2,0],
   ![0,0,2044,4094,0,0,30,28,0]],
  [![0,0,0,4094,0,0,30,0,0],
   ![0,0,0,8190,0,0,30,0,0],
   ![0,0,2,4092,0,0,28,2,0],
   ![0,0,2,4094,0,0,30,2,0],
   ![0,0,2044,4094,0,0,30,28,0]],
  [![0,0,4094,0,0,0,0,30,0]],
  []]

theorem step12 : ∀ s d, test 11 true tab11 tab12 s d = true := by
  decide +kernel

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal

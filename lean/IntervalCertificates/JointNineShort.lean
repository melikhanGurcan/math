import IntervalCertificates.JointNine
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Third
open FiniteMasks Small

def sizes (tables : List Table) : List ℕ := tables.map fun a => (scan a 3).length

set_option maxRecDepth 8500
set_option maxHeartbeats 10000000

theorem free_sizes : sizes [a1,a2,a3,a4,a5,a6,a7] = [1,4,7,14,20,24,34] := by
  decide +kernel

theorem fixed_sizes : sizes [b1,b2,b3,b4,b5,b6,b7] = [2,5,11,16,23,29,34] := by
  decide +kernel

theorem short_sizes : (scan a2 3).toFinset = {(1,1),(3,3),(7,3),(7,7)} := by
  decide +kernel

theorem seven_free : (scan a7 3).toFinset = (eight.erase (510,14)).toFinset := by
  decide +kernel

theorem seven_fixed : (scan b7 3).toFinset = (scan a7 3).toFinset := by
  decide +kernel

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Third

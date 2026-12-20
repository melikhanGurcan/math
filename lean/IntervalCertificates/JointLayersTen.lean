import IntervalCertificates.JointLayersIndex

/- A lower-bound certificate for the last two lengths before stability.
   The selector gives a seven-step row and the next three digits. In
   the eleven-step case the last digit is supplied separately. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
open FiniteMasks Third

def row10 (a : Table) (w : ℕ) : Mask :=
  let x := unpack a (w / 343 % a.n)
  rise (rise (rise x (digit (w/49))) (digit (w/7))) (digit w)

def key10 (a : Table) (w : ℕ) := Third.emit (row10 a w)
def key11 (a : Table) (w : ℕ) := Third.emit (rise (row10 a (w/7)) (digit w))

variable {a : Table} {u : Key} {z : Bool}

theorem extend_row {m : ℕ} {x : Mask} (h : reached z m (decode x)) (d : Letter) :
    reached z (m+1) (decode (rise x d)) := by
  rw [rise_eq,step_eq]
  exact (reached_step ..).mpr ⟨_,_,h,rfl⟩

theorem row10_ok (h : exactLayer z 7 a) (pos : 0 < a.n) (w : ℕ) :
    reached z 10 (decode (row10 a w)) := by
  have base : reached z 7 (decode (unpack a (w / 343 % a.n))) :=
    (h _).mpr ⟨_, Nat.mod_lt _ pos, rfl⟩
  exact extend_row (extend_row (extend_row base _) _) _

theorem realize10 (h : exactLayer z 7 a) (pos : 0 < a.n) {ws : List ℕ}
    (e : u ∈ ws.map (key10 a)) :
    accepts z 10 (readKey u).1 (readKey u).2 := by
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp e
  exact ⟨_,row10_ok h pos w,output_iff.mp rfl⟩

theorem realize11 (h : exactLayer z 7 a) (pos : 0 < a.n) {v : ℕ}
    (e : key11 a v = u) :
    accepts z 11 (readKey u).1 (readKey u).2 := by
  subst u
  exact ⟨_,extend_row (row10_ok h pos (v/7)) (digit v),output_iff.mp rfl⟩

def tenA : List ℕ :=
  [0,1,13,22,9,3093,3089,160,69,267,
   77,72,65,15784,15780,13740,13743,13736,16813,7895,
   3382,7891,1532,545,510,461,659,590,469,506,
   464,457,59345,52865,15791,52851,15787,66891,42538,17102,
   3130,3247,2764,1917,3746,3403,2031,51381,2184,1962,
   1841,165675,156451,59352,141289,59348,145781,67180,16850,16967,
   15938,8049,21239,17123,10263,154967,8548,8205,6833,410957,
   165682,363210,165678,367702,66928,67045,59499,42692,67201,52795,
   409473,45249,42848,29814,455820,460312,367991,165829,145935,156381,
   148835,146091,105960,460601,367856,410887,370413,368012,243160,460466,
   463366,460622,420834]

def elevenA : ℕ := 3004310

def tenB : List ℕ :=
  [0,1,13,22,9,3093,3089,160,69,267,
   77,72,65,15784,15780,13740,13743,13736,16813,7895,
   3382,7891,1532,545,510,461,659,590,469,506,
   464,457,59345,52865,15791,52851,15787,66891,42538,17102,
   3130,3247,2764,1917,3746,3403,2031,51381,2184,1962,
   1841,168419,156451,59352,141289,59348,145781,67180,16850,16967,
   15938,8049,21239,17123,10263,154967,8548,8205,6833,367053,
   168426,347775,168422,352267,66928,67045,59499,42692,67201,52795,
   365569,45249,42848,29814,775839,780331,352556,168573,145935,156381,
   148835,146091,105960,780620,352421,366983,355321,352577,291866,780485,
   783385,780641,690432]

def elevenB : ℕ := 5268453

def baseKeys := persistent.take 103

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem ten_both : tenA.map (key10 a7) = baseKeys ∧ tenB.map (key10 b7) = baseKeys := by
  decide +kernel

theorem eleven_both : key11 a7 elevenA = (4094,30) ∧ key11 b7 elevenB = (4094,30) := by
  decide +kernel

theorem increments : persistent = baseKeys ++ [(4094,30),(8190,30)] := by
  decide +kernel

theorem ten_present (z : Bool) (e : u ∈ baseKeys) :
    accepts z 10 (readKey u).1 (readKey u).2 := by
  cases z
  · rw [← ten_both.1] at e
    exact realize10 a7_exact (by decide) e
  rw [← ten_both.2] at e
  exact realize10 b7_exact (by decide) e

theorem eleven_present (z : Bool) :
    accepts z 11 (readKey (4094,30)).1 (readKey (4094,30)).2 := by
  cases z
  · exact realize11 a7_exact (by decide) eleven_both.1
  exact realize11 b7_exact (by decide) eleven_both.2

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four

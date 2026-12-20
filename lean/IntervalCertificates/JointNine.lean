import IntervalCertificates.JointSmallLengths
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Third
open FiniteMasks

/- Compute a terminal key from an existing seven-letter table and a suffix
   of zero, one or two letters. The row and the suffix are separate
   evidence. No new table of reachable states is assumed. -/
def rise (x : Mask) (d : Letter) : Mask :=
  ![![0, 0, x 0,
      ((((x 0 <<< 1) ||| x 1) ||| (x 1 <<< 1)) ||| x 2), 0, 0,
      (((((x 4 <<< 1) ||| x 5) ||| x 7) ||| x 8) ||| (x 8 <<< 1)), x 4, 0],
    ![0, 0, x 0,
      (((((2 ||| (x 0 <<< 1)) ||| x 1) ||| (x 1 <<< 1)) ||| x 2) ||| (x 2 <<< 1)), 0, 0,
      (((2 ||| x 5) ||| x 7) ||| x 8), x 4, 0],
    ![0, 0, x 0,
      ((((((2 ||| (x 0 <<< 1)) ||| x 1) ||| (x 1 <<< 1)) ||| x 2) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), 0, 0,
      ((((2 ||| x 5) ||| (x 6 <<< 1)) ||| x 7) ||| x 8), x 4, 0],
    ![0, 0, ((2 ||| x 0) ||| (x 0 <<< 1)),
      ((((x 1 ||| (x 1 <<< 1)) ||| x 2) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), 0, 0,
      (((x 5 ||| (x 6 <<< 1)) ||| x 7) ||| x 8), (2 ||| x 4), 0],
    ![0, ((((2 ||| (x 0 <<< 1)) ||| (x 1 <<< 1)) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), (((x 0 ||| (x 1 <<< 1)) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)),
      ((((x 1 ||| (x 1 <<< 1)) ||| x 2) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), 0, (((x 6 <<< 1) ||| (x 7 <<< 1)) ||| (x 8 <<< 1)),
      (((x 5 ||| (x 6 <<< 1)) ||| x 7) ||| x 8), x 4, 2],
    ![2, ((((x 0 <<< 1) ||| (x 1 <<< 1)) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), (((x 0 ||| (x 1 <<< 1)) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)),
      ((((x 1 ||| (x 1 <<< 1)) ||| x 2) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), 2, (((x 6 <<< 1) ||| (x 7 <<< 1)) ||| (x 8 <<< 1)),
      (((x 5 ||| (x 6 <<< 1)) ||| x 7) ||| x 8), x 4, 0],
    ![((((x 0 <<< 1) ||| (x 1 <<< 1)) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), ((((x 0 <<< 1) ||| (x 1 <<< 1)) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), (((x 0 ||| (x 1 <<< 1)) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)),
      ((((x 1 ||| (x 1 <<< 1)) ||| x 2) ||| (x 2 <<< 1)) ||| (x 3 <<< 1)), ((((x 4 <<< 1) ||| (x 6 <<< 1)) ||| (x 7 <<< 1)) ||| (x 8 <<< 1)), (((x 6 <<< 1) ||| (x 7 <<< 1)) ||| (x 8 <<< 1)),
      (((x 5 ||| (x 6 <<< 1)) ||| x 7) ||| x 8), x 4, 0]] d

theorem rise_eq (x : Mask) (d : Letter) : rise x d = step x d := by
  funext i
  fin_cases d <;> fin_cases i <;> rfl

def unpack (a : Table) (i : ℕ) : Mask := fun j => (a.col j >>> (8*i)) % 256

def emit (x : Mask) : Key :=
  (x 0 ||| x 1 ||| x 2 ||| x 3, x 4 ||| x 6 ||| x 7 ||| x 8)

def digit (n : ℕ) : Letter := ⟨n%7, Nat.mod_lt n (by decide)⟩


def signed (a : Table) (both : Bool) (w : ℕ) : Key :=
  let x := rise (unpack a (w/49 % a.n)) (digit (w/7))
  emit (if both then rise x (digit w) else x)

def outputs (a : Table) (both : Bool) (w : List ℕ) : List Key :=
  w.map (signed a both)


noncomputable def last (a : Table) (i d e : ℕ) : Key :=
  let x := a.row i
  let y := if d < 7 then step x (idx 7 (by decide) d) else x
  pack (if e < 7 then step y (idx 7 (by decide) e) else y)

def inside (u : Key) (keys : List Key) : Bool := decide (16 ≤ u.2) || decide (u ∈ keys)
noncomputable def safe (a : Table) (s t : List Key) (i : ℕ) : Bool :=
  atAll 7 fun d => inside (last a i d 7) s &&
    atAll 7 fun e => inside (last a i d e) t

set_option maxRecDepth 6000
set_option maxHeartbeats 12000000

def eight : List Key :=
  [(0,0),(2,2),(4,4),(6,2),(6,6),(8,8),(10,10),(12,4),
   (12,12),(14,2),(14,6),(14,10),(14,14),(24,8),(26,10),(28,4),
   (28,12),(30,6),(30,10),(30,14),(56,8),(58,10),(60,12),(62,6),
   (62,10),(62,14),(122,10),(124,12),(126,6),(126,10),(126,14),(252,12),
   (254,10),(254,14),(510,14)]

def nine : List Key :=
  [(0,0),(2,2),(4,4),(6,2),(6,6),(8,8),(10,10),(12,4),
   (12,12),(14,2),(14,6),(14,10),(14,14),(24,8),(26,10),(28,4),
   (28,12),(30,6),(30,10),(30,14),(56,8),(58,10),(60,12),(62,6),
   (62,10),(62,14),(122,10),(124,12),(126,6),(126,10),(126,14),(252,12),
   (254,10),(254,14),(510,14),(1022,14)]

def free8 : List ℕ :=
  [0,7,91,105,63,7343,7315,532,287,742,
   343,308,259,22141,7553,3031,1463,2114,1680,1029,
   58499,22351,7539,8337,7700,4907,58709,22337,23527,22498,
   18235,58695,58856,35924,61306]

def free9 : List ℕ :=
  [0,1,13,22,9,1966,1962,111,69,218,
   77,72,65,8189,2255,748,349,463,394,273,
   23379,8478,2120,2423,2276,1149,23668,8343,9577,8499,
   6098,23533,23689,20847,52550,65780]

def fixed8 : List ℕ :=
  [0,7,91,105,63,7343,7315,532,287,742,
   343,308,259,22141,7553,3031,1463,2114,1680,1029,
   52227,22351,7539,8337,7700,4907,52437,22337,23919,22498,
   18235,52423,52584,46998,107513]

def fixed9 : List ℕ :=
  [0,1,13,22,9,1966,1962,111,69,218,
   77,72,65,8189,2255,748,349,463,394,273,
   23771,8478,2120,2423,2276,1149,24060,8343,9577,8499,
   6098,23925,24081,20847,50345,111497]

theorem positive8 : outputs a7 false free8 = eight ∧ outputs b7 false fixed8 = eight := by
  decide +kernel

theorem positive9 : outputs a7 true free9 = nine ∧ outputs b7 true fixed9 = nine := by
  decide +kernel

theorem caps : (∀ u ∈ nine, u.2 < 16) ∧ (∀ u ∈ eight, u.2 < 16) := by
  decide +kernel

theorem distinct : nine.toFinset.card = 36 ∧ eight.toFinset.card = 35 := by
  decide +kernel

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Third

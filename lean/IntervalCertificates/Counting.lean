import Mathlib.Tactic.Ring

/- Closed forms for the cost and multiplicity recurrence on three states.
   The reduction from shortest normalized certificates to these words is
   given in the accompanying written proof. -/
namespace IntervalCertificates.Pentagons

/-- An entry gives a best cost and the number of ways to attain that cost. -/
abbrev Entry := ℕ × ℕ
abbrev Scores := Entry × Entry × Entry

def choose (x y : Entry) : Entry :=
  if x.1 < y.1 then x
  else if y.1 < x.1 then y
  else (x.1, x.2+y.2)

def appendCost (c : ℕ) (x : Entry) : Entry := (x.1+c,x.2)

def best (s : Scores) := choose s.1 (choose s.2.1 s.2.2)

/-- Entry order is A, B, C. B cannot be reached directly from A. -/
def advance (s : Scores) : Scores :=
  (appendCost 2 (best s),
   choose (appendCost 2 s.2.1) (appendCost 1 s.2.2),
   choose (appendCost 2 s.1) (appendCost 3 (choose s.2.1 s.2.2)))

noncomputable def scores : ℕ → Scores
  | 0 => ((1,1),(1,1),(2,1))
  | m+1 => advance (scores m)

def zeroState (q : ℕ) : Scores :=
  ((5*q+1,1),(5*q+1,2*q+1),(5*q+2,(q+1)*(2*q+1)))

def oneState (q : ℕ) : Scores :=
  ((5*q+3,2*q+2),(5*q+3,(q+2)*(2*q+1)),(5*q+3,1))

def twoState (q : ℕ) : Scores :=
  ((5*q+5,(q+1)*(2*q+5)),(5*q+4,1),(5*q+5,2*q+2))

private theorem first (q : ℕ) : advance (zeroState q) = oneState q := by
  simp [advance,zeroState,oneState,appendCost,choose,best]
  repeat' apply And.intro
  all_goals ring

private theorem second (q : ℕ) : advance (oneState q) = twoState q := by
  simp [advance,oneState,twoState,appendCost,choose,best]
  all_goals ring

private theorem third (q : ℕ) : advance (twoState q) = zeroState (q+1) := by
  simp [advance,twoState,zeroState,appendCost,choose,best]
  repeat' apply And.intro
  all_goals ring

theorem scoreCycle (q : ℕ) : scores (3*q) = zeroState q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.mul_succ,scores,scores,scores,ih,first,second,third]

theorem wordCounts (q : ℕ) :
    best (scores (3*q)) = (5*q+1,2*q+2) ∧
    best (scores (3*q+1)) = (5*q+3,(q+1)*(2*q+5)) ∧
    best (scores (3*q+2)) = (5*q+4,1) := by
  have h1 : scores (3*q+1) = oneState q := by rw [scores,scoreCycle,first]
  have h2 : scores (3*q+2) = twoState q := by rw [scores,h1,second]
  rw [scoreCycle,h1,h2]
  simp [best,zeroState,oneState,twoState,choose]
  repeat' apply And.intro
  all_goals ring

end IntervalCertificates.Pentagons

#print axioms IntervalCertificates.Pentagons.wordCounts

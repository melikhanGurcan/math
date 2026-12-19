import IntervalCertificates.LocalCells

/- Six hidden states and their four visible pair labels. State order is
   absent, A alone, A > B > 0, A = B > 0, B > A > 0, B alone. -/
namespace IntervalCertificates.Pentagons.Automaton

/-- The bit for the extra row is read on the edge, before the pair label. -/
def label (p : Fin 6) : Fin 4 := ![0,1,3,3,3,2] p

/-- Bit q in a mask records whether state q is permitted next. -/
def mask (k : Fin 7) (p : Fin 6) (b : Bool) : ℕ :=
  if b then
    ![![0,48,48,0,0,0],
      ![32,16,16,32,0,0],
      ![16,16,16,16,48,48],
      ![8,8,16,16,48,48],
      ![4,4,28,28,60,60],
      ![2,4,28,28,60,60],
      ![0,6,30,30,62,62]] k p
  else ![1,8,16,32,0,0] p

def stepB (k : Fin 7) (p : Fin 6) (b : Bool) (q : Fin 6) : Bool :=
  (mask k p b).testBit q.val

noncomputable section

def classify (a b : ℝ) : Fin 6 :=
  if 0 < a then
    if 0 < b then
      if b < a then 2 else if a < b then 4 else 3
    else 1
  else if 0 < b then 5 else 0

def digit (t : ℝ) : Fin 7 :=
  if t < -1 then 0 else if -1 < t then
    if t < 0 then 2 else if 0 < t then
      if t < 1 then 4 else if 1 < t then 6 else 5
    else 3
  else 1

def slope (k : Fin 7) : ℝ := ![-2,-1,(-1/2),0,1/2,1,2] k
def left (p : Fin 6) : ℝ := ![0,1,2,1,1,0] p
def right (p : Fin 6) : ℝ := ![0,0,1,1,2,1] p

/-- One local transition on fixed representatives, with a freely chosen
    nonnegative additional weight whose positivity is observed. -/
def step (k : Fin 7) (p : Fin 6) (b : Bool) (q : Fin 6) : Prop :=
  ∃ c d e : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ (b = true ↔ 0 < e) ∧
    classify c d = q ∧ LinkAt (slope k) (left p) (right p) c d e

variable {m : ℕ}

def Path (w : Fin m → Fin 7) (p : Fin (m+1) → Fin 6) (b : Fin m → Bool) : Prop :=
  ∀ i, stepB (w i) (p i.castSucc) (b i) (p i.succ) = true

def readRows (p : Fin (m+1) → Fin 6) (b : Fin m → Bool) : Finset (Row m) := by
  classical
  exact Finset.univ.filter (Sum.elim (fun i => label (p i) = 1 ∨ label (p i) = 3)
    (Sum.elim (fun i => label (p i) = 2 ∨ label (p i) = 3) (fun i => b i = true)))

end
end IntervalCertificates.Pentagons.Automaton

import IntervalCertificates.JointNineExact

/- A paid path with at most one free step yields a live prefix of
   weight at least r-1 at each depth r ≥ 2. To pass from finite to
   arbitrary depths we insert repeated bits in a flat row. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section

def high (r : ℕ) (s : FilterId) (x : Record) : Prop :=
  r < 2 ∨ ∃ i, i.val < 4 ∧ available s i ∧ ∃ c, x i c ∧ r ≤ c + 1

theorem sides : ∀ (d : Letter) (i j : Index) (b : Bool),
    link d i j b → (i.val < 4 ↔ j.val < 4) := by decide +kernel

variable {x y : Record} {i j : Index} {r e n : ℕ} {d : Letter} {s : FilterId}

theorem high_back (h : high (r+1) s (advance x d)) : high r (prev d s) x := by
  by_cases a : r < 2
  · exact Or.inl a
  rcases h with b | ⟨j,hj,v,c,hc,p⟩
  · omega
  rcases hc with ⟨_,u⟩ | ⟨i,b,m,l,g,t⟩
  · omega
  refine Or.inr ⟨i,(sides d i j b l).mpr hj,incoming d s i j b v l,m,g,?_⟩
  cases b <;> simp at t <;> omega

/-- Repeat bit 3, using three inserted positions in the first projection
    for each inserted position in the second projection. -/
def squeeze (a c : ℕ) : ℕ := if c < 3 then c else max 3 (c-a)

def extra (e : ℕ) (i : Index) : ℕ := if i.val < 4 then 3*e else e

def stretch (e : ℕ) (x : Record) : Record := fun i c => x i (squeeze (extra e i) c)

def flat (x : Record) : Prop := ∀ i, x i 2 ↔ x i 3

theorem stretch_zero (x : Record) : stretch 0 x = x := by
  funext i c
  have u : squeeze (extra 0 i) c = c := by unfold squeeze extra; split_ifs <;> omega
  exact congrArg (x i) u

theorem stretch_next (e : ℕ) (x : Record) : stretch e (stretch 1 x) = stretch (e+1) x := by
  funext i c
  apply congrArg (x i)
  unfold extra squeeze
  split_ifs <;> omega

theorem shift_count (h : e = 0 ∨ flat x) (i : Index) (c : ℕ) (b : Bool) :
    x i (squeeze (extra e i) c) ↔ x i (squeeze (extra e i) (c+b.toNat) - b.toNat) := by
  have alt : squeeze (extra e i) c = squeeze (extra e i) (c+b.toNat) - b.toNat ∨
      (e ≠ 0 ∧ squeeze (extra e i) c = 3 ∧
        squeeze (extra e i) (c+b.toNat) - b.toNat = 2) := by
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;>
      unfold squeeze extra <;> split_ifs <;> omega
  rcases alt with p|⟨a,p,q⟩
  · rw [p]
  rw [p,q]
  exact ((h.resolve_left a) i).symm

theorem commute (d : Letter) (h : e = 0 ∨ flat x) :
    advance (stretch e x) d = stretch e (advance x d) := by
  funext j n
  apply propext
  simp only [stretch,advance]
  have sameSide (i : Index) (b : Bool) (l : link d i j b) : extra e i = extra e j := by
    simp only [extra,sides _ _ _ _ l]
  apply or_congr
  · apply and_congr_right
    intro _
    unfold squeeze
    split <;> omega
  constructor
  · rintro ⟨i,b,c,l,v,rfl⟩
    refine ⟨i,b,_,l, (shift_count h i c b).mp v,?_⟩
    rw [sameSide i b l]
    cases b <;> simp [squeeze]
    split_ifs <;> omega
  · rintro ⟨i,b,c,l,v,t⟩
    rw [← sameSide i b l] at t
    have le : b.toNat ≤ n := by unfold squeeze at t; split at t <;> omega
    refine ⟨i,b,n-b.toNat,l,(shift_count h i _ b).mpr ?_,by omega⟩
    rwa [Nat.sub_add_cancel le,t,Nat.add_sub_cancel]

theorem high_reduce (h : high (r+3*e) s x) (a : agree s (stretch e y) x) :
    high r s y := by
  rcases h with t | ⟨i,hi,v,c,b,p⟩
  · exact Or.inl (by omega)
  rw [← a i v] at b
  refine Or.inr ⟨i,hi,v,_,b,?_⟩
  simp only [extra,if_pos hi,squeeze]
  split <;> omega

theorem bound_reduce (large : e = 0 ∨ 6 ≤ r) (h : bound s x (r+3*e))
    (a : agree s (stretch e y) x) : bound s y r := by
  intro i hi v c p
  by_cases small : c < 3
  · have q := h i hi v c
    rw [← a i v] at q
    simp only [stretch,squeeze,if_pos small] at q
    specialize q p
    omega
  have q := h i hi v (c+e)
  rw [← a i v] at q
  have eq : squeeze (extra e i) (c+e) = c := by
    unfold squeeze extra
    split_ifs <;> omega
  simp only [stretch,eq] at q
  specialize q p
  omega

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal

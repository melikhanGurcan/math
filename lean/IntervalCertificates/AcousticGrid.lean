import IntervalCertificates.Certificate

/- Integral strips in two parameters. A half grid preserves the
   constraints met by any one assignment. A quarter grid preserves
   the two truth values at every integer level, even on boundaries. -/
namespace IntervalCertificates.Acoustic.Grid
noncomputable section
set_option maxHeartbeats 2400000

def Keeps (x y : ℝ) : Prop :=
  ∀ n : ℤ, (x ≤ n → y ≤ n) ∧ (↑n ≤ x → ↑n ≤ y)

def Strips (x y u v : ℝ) : Prop :=
  Keeps x u ∧ Keeps y v ∧ Keeps (x+y) (u+v) ∧ Keeps (x-y) (u-v)

/-- The two relevant interior levels suffice in this range. -/
private theorem levels {x y : ℝ} (lo : -1 ≤ y) (hi : y ≤ 2)
    (xl : -1 < x) (xh : x < 2)
    (h : (x ≤ 0 → y ≤ 0) ∧ (0 ≤ x → 0 ≤ y) ∧
         (x ≤ 1 → y ≤ 1) ∧ (1 ≤ x → 1 ≤ y)) : Keeps x y := by
  intro i
  rcases h with ⟨a,b,c,d⟩
  have w : i ≤ -1 ∨ i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  rcases w with e|rfl|rfl|e
  · have r : (i:ℝ) ≤ -1 := by exact_mod_cast e
    constructor <;> intro <;> linarith
  · simpa using And.intro a b
  · simpa using And.intro c d
  · have r : (2:ℝ) ≤ i := by exact_mod_cast e
    constructor <;> intro <;> linarith

private theorem within {x y u v : ℝ}
    (x0 : 0 ≤ x) (x1 : x < 1) (y0 : 0 ≤ y) (y1 : y < 1)
    (u0 : 0 ≤ u) (u1 : u < 1) (v0 : 0 ≤ v) (v1 : v < 1)
    (h : (x ≤ 0 → u ≤ 0) ∧ (y ≤ 0 → v ≤ 0) ∧
         (x ≤ y → u ≤ v) ∧ (y ≤ x → v ≤ u) ∧
         (x+y ≤ 1 → u+v ≤ 1) ∧ (1 ≤ x+y → 1 ≤ u+v)) :
    Strips x y u v := by
  rcases h with ⟨a,b,c,d,e,f⟩
  refine ⟨levels ?_ ?_ ?_ ?_ ⟨a,fun _ => u0,fun _ => u1.le,?_⟩,
          levels ?_ ?_ ?_ ?_ ⟨b,fun _ => v0,fun _ => v1.le,?_⟩,
          levels ?_ ?_ ?_ ?_ ⟨?_,?_,e,f⟩,
          levels ?_ ?_ ?_ ?_ ⟨?_,?_,?_,?_⟩⟩
  all_goals try linarith
  all_goals intro k
  all_goals first
    | linarith
    | linarith [a (by linarith), b (by linarith)]
    | linarith [c (by linarith)]
    | linarith [d (by linarith)]

def Aligned (x y u v : ℝ) : Prop := Strips x y u v ∧ Strips u v x y

private theorem halfCell {x y : ℝ} (x0 : 0 ≤ x) (x1 : x < 1)
    (y0 : 0 ≤ y) (y1 : y < 1) :
    ∃ i j : ℤ, Strips x y (i/2) (j/2) := by
  rcases x0.eq_or_lt with ex|ex <;> rcases y0.eq_or_lt with ey|ey
  · refine ⟨0,0,within x0 x1 y0 y1 ?_ ?_ ?_ ?_ ?_⟩
    all_goals norm_num <;> linarith
  · refine ⟨0,1,within x0 x1 y0 y1 ?_ ?_ ?_ ?_ ?_⟩
    all_goals norm_num [← ex] <;> first | linarith | (constructor <;> linarith)
  · refine ⟨1,0,within x0 x1 y0 y1 ?_ ?_ ?_ ?_ ?_⟩
    all_goals norm_num [← ey] <;> first | linarith | (constructor <;> linarith)
  · refine ⟨1,1,within x0 x1 y0 y1 ?_ ?_ ?_ ?_ ?_⟩
    all_goals norm_num <;> first | linarith | (constructor <;> linarith)

private theorem quarterCell {x y : ℝ} (x0 : 0 ≤ x) (x1 : x < 1)
    (y0 : 0 ≤ y) (y1 : y < 1) :
    ∃ i j : ℤ, Aligned x y (i/4) (j/4) := by
  have pick (i j : ℤ) (hi : 0 ≤ (i:ℝ)/4) (hi' : (i:ℝ)/4 < 1)
      (hj : 0 ≤ (j:ℝ)/4) (hj' : (j:ℝ)/4 < 1)
      (a : x ≤ 0 ↔ (i:ℝ)/4 ≤ 0) (b : y ≤ 0 ↔ (j:ℝ)/4 ≤ 0)
      (c : x ≤ y ↔ (i:ℝ)/4 ≤ (j:ℝ)/4) (d : y ≤ x ↔ (j:ℝ)/4 ≤ (i:ℝ)/4)
      (e : x+y ≤ 1 ↔ (i:ℝ)/4+j/4 ≤ 1) (f : 1 ≤ x+y ↔ 1 ≤ (i:ℝ)/4+j/4) :
      ∃ i j : ℤ, Aligned x y (i/4) (j/4) :=
    ⟨i,j,within x0 x1 y0 y1 hi hi' hj hj' ⟨a.mp,b.mp,c.mp,d.mp,e.mp,f.mp⟩,
      within hi hi' hj hj' x0 x1 y0 y1 ⟨a.mpr,b.mpr,c.mpr,d.mpr,e.mpr,f.mpr⟩⟩
  rcases x0.eq_or_lt with ex|ex <;> rcases y0.eq_or_lt with ey|ey
  · apply pick 0 0 <;> norm_num <;> linarith
  · apply pick 0 2 <;> norm_num <;> linarith
  · apply pick 2 0 <;> norm_num <;> linarith
  · rcases lt_trichotomy x y with h|h|h <;> rcases lt_trichotomy (x+y) 1 with g|g|g
    · apply pick 1 2 <;> norm_num <;> linarith
    · apply pick 1 3 <;> norm_num <;> linarith
    · apply pick 2 3 <;> norm_num <;> linarith
    · apply pick 1 1 <;> norm_num <;> linarith
    · apply pick 2 2 <;> norm_num <;> linarith
    · apply pick 3 3 <;> norm_num <;> linarith
    · apply pick 2 1 <;> norm_num <;> linarith
    · apply pick 3 1 <;> norm_num <;> linarith
    · apply pick 3 2 <;> norm_num <;> linarith


private theorem translate {x u : ℝ} (h : Keeps x u) (a : ℤ) :
    Keeps (a+x) (a+u) := by
  intro i
  have e := h (i-a)
  push_cast at e
  exact ⟨fun k => by linarith [e.1 (by linarith)],fun k => by linarith [e.2 (by linarith)]⟩

private theorem lift {x y u v : ℝ} (h : Strips x y u v) (a b : ℤ) :
    Strips (a+x) (b+y) (a+u) (b+v) := by
  refine ⟨translate h.1 a,translate h.2.1 b,?_,?_⟩
  · have z := translate h.2.2.1 (a+b)
    push_cast at z
    rw [add_add_add_comm (a:ℝ) x b y,add_add_add_comm (a:ℝ) u b v]
    exact z
  · have z := translate h.2.2.2 (a-b)
    push_cast at z
    rw [show (a:ℝ)+x-(b+y) = (a-b:ℝ)+(x-y) by ring,
        show (a:ℝ)+u-(b+v) = (a-b:ℝ)+(u-v) by ring]
    exact z

/-- Integer boxes may be degenerate. The floor is found within the box. -/
def Bounded (x : ℝ) := ∃ a b : ℤ, a ≤ x ∧ x ≤ b

private theorem locate {x : ℝ} (h : Bounded x) :
    ∃ (a : ℤ) (t : ℝ), 0 ≤ t ∧ t < 1 ∧ x = a + t := by
  obtain ⟨a,b,l,g⟩ := h
  have aux (n : ℕ) (b : ℤ) (hi : x ≤ b) (len : b-a ≤ (n:ℤ)) :
      ∃ j : ℤ, (j:ℝ) ≤ x ∧ x < j+1 := by
    induction n generalizing b with
    | zero =>
      have le : b ≤ a := by omega
      have : (b:ℝ) ≤ a := by exact_mod_cast le
      exact ⟨a,l,by linarith⟩
    | succ n ih =>
      by_cases k : x ≤ (b:ℝ)-1
      · exact ih (b-1) (by push_cast; exact k) (by omega)
      · by_cases r : x = b
        · exact ⟨b,by linarith,by linarith⟩
        · exact ⟨b-1,by push_cast; linarith,by push_cast; linarith [lt_of_le_of_ne hi r]⟩
  obtain ⟨j,hj,jh⟩ := aux (b-a).toNat b g (by omega)
  exact ⟨j,x-j,by linarith,by linarith,by ring⟩

theorem halfGrid {x y : ℝ} (hx : Bounded x) (hy : Bounded y) :
    ∃ i j : ℤ, Strips x y (i/2) (j/2) := by
  obtain ⟨a,t,h,k,rfl⟩ := locate hx
  obtain ⟨b,s,g,f,rfl⟩ := locate hy
  obtain ⟨i,j,d⟩ := halfCell h k g f
  refine ⟨2*a+i,2*b+j,?_⟩
  push_cast
  rw [show (2*a+i:ℝ)/2 = a+i/2 by ring,show (2*b+j:ℝ)/2 = b+j/2 by ring]
  exact lift d a b

theorem quarterGrid {x y : ℝ} (hx : Bounded x) (hy : Bounded y) :
    ∃ i j : ℤ, Aligned x y (i/4) (j/4) := by
  obtain ⟨a,t,h,k,rfl⟩ := locate hx
  obtain ⟨b,s,g,f,rfl⟩ := locate hy
  obtain ⟨i,j,d,e⟩ := quarterCell h k g f
  refine ⟨4*a+i,4*b+j,?_⟩
  push_cast
  rw [show (4*a+i:ℝ)/4 = a+i/4 by ring,show (4*b+j:ℝ)/4 = b+j/4 by ring]
  exact ⟨lift d a b,lift e a b⟩

end
end IntervalCertificates.Acoustic.Grid

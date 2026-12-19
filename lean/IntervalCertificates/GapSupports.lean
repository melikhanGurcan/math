import IntervalCertificates.GapShape

/-! Every nonempty subset of three distinguished labels determines
one feasible support. The correspondence preserves and reflects inclusion. -/
namespace IntervalCertificates.Pentagons.Gap
noncomputable section
open Finset
set_option maxHeartbeats 600000

/-- A label can occur exactly when at least one of the listed
coordinates (A₃, B₃, A₇ in this order) is positive. -/
def owners : Row 7 → Finset (Fin 3) :=
  Sum.elim ![{0,1},{0,1},∅,{0},{0,1},{0,1},∅,{2}]
    (Sum.elim ![∅,{0,1},{0,1},{1},∅,{0,1},{0,1},{0,1}]
      ![∅,∅,{0,1},{0,1},∅,∅,{0,1,2}])

def encode (s : Finset (Fin 3)) : Finset (Row 7) :=
  univ.filter fun r => ∃ i ∈ owners r, i ∈ s

def readLabels (S : Finset (Row 7)) : Finset (Fin 3) :=
  univ.filter fun i => (![A 3,B 3,A 7] : Fin 3 → Row 7) i ∈ S

theorem readEncode (s : Finset (Fin 3)) : readLabels (encode s) = s := by
  ext i
  simp only [readLabels,encode,mem_filter,mem_univ,true_and]
  fin_cases i
  · change (∃ j ∈ ({0} : Finset (Fin 3)), j ∈ s) ↔ 0 ∈ s
    simp
  · change (∃ j ∈ ({1} : Finset (Fin 3)), j ∈ s) ↔ 1 ∈ s
    simp
  · change (∃ j ∈ ({2} : Finset (Fin 3)), j ∈ s) ↔ 2 ∈ s
    simp

theorem encodeOrder {s t : Finset (Fin 3)} : encode s ⊆ encode t ↔ s ⊆ t := by
  constructor
  · intro h
    rw [← readEncode s,← readEncode t]
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hr).2⟩
  · intro h r hr
    obtain ⟨i,hi,hj⟩ := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_univ _,i,hi,h hj⟩

theorem encodeInjective : Function.Injective encode :=
  Function.LeftInverse.injective readEncode

private theorem profileRows {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 < x+2*y+z)
    {s : Finset (Fin 3)} (a : 0 ∈ s ↔ 0 < x) (b : 1 ∈ s ↔ 0 < y) (c : 2 ∈ s ↔ 0 < z) :
    rows (profile x y z) = encode s := by
  have pos : 0 < x ∨ 0 < y ∨ 0 < z := by
    by_cases p : 0 < x
    · exact Or.inl p
    by_cases q : 0 < y
    · exact Or.inr (Or.inl q)
    exact Or.inr (Or.inr (by linarith))
  ext r
  rcases r with i|i|i <;> fin_cases i <;>
    norm_num [rows,profile,Sum.elim,encode,owners,a,b,c,hf,pos]
  all_goals
    constructor
    · intro h
      exact or_iff_not_imp_left.mpr fun hn => by linarith
    · rintro (h|h) <;> linarith


private theorem realization (s : Finset (Fin 3)) (h : s.Nonempty) :
    ∃ u, NormalAt slopes u ∧ rows u = encode s := by
  let b : Fin 3 → ℝ := fun i => if i ∈ s then 1 else 0
  have n (i) : 0 ≤ b i := by dsimp [b]; split <;> norm_num
  have a (i) : i ∈ s ↔ 0 < b i := by by_cases e : i ∈ s <;> simp [b,e]
  have f : 0 < b 0 + 2*b 1 + b 2 := by
    obtain ⟨i,hi⟩ := h
    have hh := (a i).mp hi
    fin_cases i
    · change 0 < b 0 at hh
      linarith [n 1,n 2]
    · change 0 < b 1 at hh
      linarith [n 0,n 2]
    · change 0 < b 2 at hh
      linarith [n 0,n 1]
  obtain ⟨u,hu,hr⟩ := normalizeRaw _ (profileNonneg (n 0) (n 1) (n 2))
    (profileBalanced _ _ _) ⟨E 6,f⟩
  exact ⟨u,hu,hr.trans (profileRows (n 0) (n 1) f (a 0) (a 1) (a 2))⟩

theorem normalSupportIff (S : Finset (Row 7)) :
    (∃ u, NormalAt slopes u ∧ rows u = S) ↔
    ∃ s : Finset (Fin 3), s.Nonempty ∧ encode s = S := by
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨x,y,z,hx,hy,hz,h,rfl⟩ := (triangle u).mp h
    let s := univ.filter fun i => (![x,y,z] : Fin 3 → ℝ) i > 0
    have a : 0 ∈ s ↔ 0 < x := by simp [s]
    have b : 1 ∈ s ↔ 0 < y := by simp [s]
    have c : 2 ∈ s ↔ 0 < z := by simp [s]
    refine ⟨s,?_,(profileRows hx hy (by linarith) a b c).symm⟩
    by_cases p : 0 < x
    · exact ⟨0,a.mpr p⟩
    by_cases q : 0 < y
    · exact ⟨1,b.mpr q⟩
    exact ⟨2,c.mpr (by linarith)⟩
  · rintro ⟨s,h,rfl⟩
    exact realization s h

theorem minimalSupportIff (S : Finset (Row 7)) :
    (∃ u, IrredAt slopes u ∧ rows u = S) ↔
    ∃ i : Fin 3, encode {i} = S := by
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨s,⟨i,hi⟩,e⟩ := (normalSupportIff _).mp ⟨u,h.1,rfl⟩
    have sub : encode {i} ⊆ rows u := by
      rw [← e]
      exact encodeOrder.mpr (singleton_subset_iff.mpr hi)
    obtain ⟨v,hv,r⟩ := realization {i} (singleton_nonempty i)
    have g := h.2 v hv (r.symm ▸ sub)
    exact ⟨i,Subset.antisymm sub (r ▸ g)⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨u,hu,e⟩ := realization {i} (singleton_nonempty i)
    refine ⟨u,⟨hu,?_⟩,e⟩
    intro v hv h
    obtain ⟨s,⟨j,hj⟩,g⟩ := (normalSupportIff _).mp ⟨v,hv,rfl⟩
    rw [e,← g] at h ⊢
    have hj' := mem_singleton.mp (encodeOrder.mp h hj)
    subst j
    exact encodeOrder.mpr (singleton_subset_iff.mpr hj)
end
end IntervalCertificates.Pentagons.Gap

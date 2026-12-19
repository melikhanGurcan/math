import IntervalCertificates.GapConditions

/-! Explicit witnesses for every possible extra-row count. A minimal
sub-support retaining the designated row preserves the count. -/
namespace IntervalCertificates.Pentagons.Gap
noncomputable section
open Finset

variable {t : Fin 7 → ℝ}

private def draw (a y s z w e d f : ℝ) : Weights 7 :=
  Sum.elim ![a,a/2,0,0,s,s/2,0,z]
    (Sum.elim ![0,a/2,a,y,0,s/2,s,w] ![0,0,e,d,0,0,f])

private theorem drawBalanced {a y s z w e d f : ℝ}
    (ha : a = (1+t 2)*e) (hy : y = a+e)
    (hd : (t 3-1)*d = 3*y) (hs : s = y+d)
    (hf : (1+t 6)*f = s+2*z) (hw : w = s+f-z) :
    BalancedAt t (draw a y s z w e d f) := by
  intro i
  fin_cases i
  · change LinkAt (t 0) a 0 (a/2) (a/2) 0
    constructor <;> ring
  · change LinkAt (t 1) (a/2) (a/2) 0 a 0
    constructor <;> ring
  · change LinkAt (t 2) 0 a 0 y e
    constructor <;> linarith only [ha,hy]
  · change LinkAt (t 3) 0 y s 0 d
    constructor <;> linarith only [hd,hs]
  · change LinkAt (t 4) s 0 (s/2) (s/2) 0
    constructor <;> ring
  · change LinkAt (t 5) (s/2) (s/2) 0 s 0
    constructor <;> ring
  · change LinkAt (t 6) 0 s z w f
    constructor <;> linarith only [hf,hw]

private theorem drawNonneg {a y s z w e d f : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (hz : 0 ≤ z) (hw : 0 ≤ w) (he : 0 ≤ e) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    ∀ r, 0 ≤ draw a y s z w e d f r := by
  rintro (i|i|i) <;> fin_cases i <;> norm_num [draw,Sum.elim] <;> linarith

private theorem keep {w : Weights 7} (hw : ∀ r, 0 ≤ w r) (h : BalancedAt t w)
    (i : Fin 7) (p : 0 < w (E i)) :
    ∃ u, IrredAt t u ∧ i ∈ extras (rows u) ∧ rows u ⊆ rows w := by
  obtain ⟨v,hv,r⟩ := normalizeRaw w hw h ⟨E i,p⟩
  have onRow : E i ∈ rows v := r.symm ▸ mem_filter.mpr ⟨mem_univ _,p⟩
  obtain ⟨u,hu,mem,sub⟩ := irreducibleContainingAt hv onRow
  exact ⟨u,hu,mem_filter.mpr ⟨mem_univ _,mem⟩,r ▸ sub⟩

private theorem oneWitness (g : guarded t) (hr : -1 ≤ t 6) (hr' : t 6 ≤ 1) :
    ∃ u, IrredAt t u ∧ extras (rows u) = {6} := by
  let w := draw 0 0 0 (1+t 6) (1-t 6) 0 0 2
  have hw : ∀ r, 0 ≤ w r := drawNonneg (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have h : BalancedAt t w := by
    apply drawBalanced <;> ring
  obtain ⟨u,hu,_,sub⟩ := keep hw h 6 (show (0:ℝ) < 2 by norm_num)
  have off : (3:Fin 7) ∉ extras (rows u) := by
    intro bad
    have positive := (mem_filter.mp (sub (mem_filter.mp bad).2)).2
    exact lt_irrefl (0:ℝ) positive
  refine ⟨u,hu,?_⟩
  rcases patterns g hu.1 with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
  · exact e
  · exact False.elim (off (e.symm ▸ (by decide : (3:Fin 7) ∈ ({3,6}:Finset (Fin 7)))))
  · exact False.elim (off (e.symm ▸ (by decide : (3:Fin 7) ∈ ({2,3,6}:Finset (Fin 7)))))

private theorem twoWitness (g : guarded t) (hq : t 3 = 1) (hr : -1 < t 6) :
    ∃ u, IrredAt t u ∧ extras (rows u) = {3,6} := by
  have hp : 0 < 1 + t 6 := by linarith
  let f := (1+t 6)⁻¹
  have hf : 0 < f := inv_pos.mpr hp
  let w := draw 0 0 1 0 (1+f) 0 1 f
  have hw : ∀ r, 0 ≤ w r := drawNonneg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) hf.le
  have h : BalancedAt t w := by
    apply drawBalanced <;> simp [hq,f,mul_inv_cancel₀ hp.ne']
  obtain ⟨u,hu,mem,_⟩ := keep hw h 3 (show (0:ℝ) < 1 from zero_lt_one)
  refine ⟨u,hu,?_⟩
  rcases patterns g hu.1 with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,_,bad,_⟩
  · rw [e] at mem
    exact False.elim ((by decide : (3:Fin 7) ∉ ({6}:Finset (Fin 7))) mem)
  · exact e
  · exact False.elim (bad.ne' hq)

private theorem threeWitness (g : guarded t) (hp : -1 ≤ t 2) (hq : 1 < t 3)
    (hr : -1 < t 6) : ∃ u, IrredAt t u ∧ extras (rows u) = {2,3,6} := by
  let a := 1+t 2
  let y := a+1
  let d := 3*y/(t 3-1)
  let s := y+d
  let f := s/(1+t 6)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hy : 0 < y := by dsimp [y]; linarith
  have hd : 0 < d := div_pos (mul_pos (by norm_num) hy) (sub_pos.mpr hq)
  have hs : 0 < s := add_pos hy hd
  have den : 0 < 1+t 6 := by linarith
  have hf : 0 < f := div_pos hs den
  let w := draw a y s 0 (s+f) 1 d f
  have hw : ∀ r, 0 ≤ w r := drawNonneg ha hy.le hs.le le_rfl
    (add_pos hs hf).le zero_le_one hd.le hf.le
  have h : BalancedAt t w := by
    refine drawBalanced (by simp [a]) rfl ?_ rfl ?_ (by simp)
    · exact mul_div_cancel₀ _ (sub_pos.mpr hq).ne'
    · simp [f,mul_div_cancel₀ _ den.ne']
  obtain ⟨u,hu,mem,_⟩ := keep hw h 2 (show (0:ℝ) < 1 from zero_lt_one)
  refine ⟨u,hu,?_⟩
  rcases patterns g hu.1 with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
  · rw [e] at mem
    exact False.elim ((by decide : (2:Fin 7) ∉ ({6}:Finset (Fin 7))) mem)
  · rw [e] at mem
    exact False.elim ((by decide : (2:Fin 7) ∉ ({3,6}:Finset (Fin 7))) mem)
  · exact e

theorem minimalCountIff (g : guarded t) (n : ℕ) :
    n ∈ counts (IrredAt t) ↔ allowed t n := by
  constructor
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := memFamily.mp hs
    exact necessary g hu.1
  · rintro (⟨rfl,a,b⟩ | ⟨rfl,a,b⟩ | ⟨rfl,a,b,c⟩)
    · obtain ⟨u,hu,e⟩ := oneWitness g a b
      exact mem_image.mpr ⟨_,memFamily.mpr ⟨u,hu,rfl⟩,by rw [e]; decide⟩
    · obtain ⟨u,hu,e⟩ := twoWitness g a b
      exact mem_image.mpr ⟨_,memFamily.mpr ⟨u,hu,rfl⟩,by rw [e]; decide⟩
    · obtain ⟨u,hu,e⟩ := threeWitness g a b c
      exact mem_image.mpr ⟨_,memFamily.mpr ⟨u,hu,rfl⟩,by rw [e]; decide⟩

theorem countIff (g : guarded t) (n : ℕ) :
    n ∈ counts (NormalAt t) ↔ allowed t n := by
  constructor
  · intro h
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := memFamily.mp hs
    exact necessary g hu
  · intro h
    obtain ⟨S,hs,e⟩ := mem_image.mp ((minimalCountIff g n).mpr h)
    obtain ⟨u,hu,rfl⟩ := memFamily.mp hs
    exact mem_image.mpr ⟨_,memFamily.mpr ⟨u,hu.1,rfl⟩,e⟩

theorem projectionEquality (g : guarded t) :
    counts (NormalAt t) = counts (IrredAt t) := by
  ext n
  rw [countIff g,minimalCountIff g]

theorem gapIff (g : guarded t) :
    counts (NormalAt t) = {1,3} ↔ -1 ≤ t 2 ∧ 1 < t 3 ∧ -1 < t 6 ∧ t 6 ≤ 1 := by
  constructor
  · intro h
    have a := (countIff g 1).mp (by rw [h]; decide)
    have b := (countIff g 3).mp (by rw [h]; decide)
    simp [allowed] at a b
    exact ⟨b.1,b.2.1,b.2.2,a.2⟩
  · rintro ⟨hp,hq,hr,hr'⟩
    ext n
    rw [countIff g]
    simp [allowed,hp,hq,hr,hr',hr.le,hq.ne']
end
end IntervalCertificates.Pentagons.Gap

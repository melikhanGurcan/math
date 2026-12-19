import IntervalCertificates.Deletions
import IntervalCertificates.Cover
import IntervalCertificates.Lift

/- Complete characterization and fractional packing of improving row deletions. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

/-- A surviving set meeting every indicated cut supports a normalized vector. -/
theorem survivingCertificate {S : Finset (Row m)} (h : Covers S) :
    ∃ u : Weights m, Normal u ∧ rows u ⊆ S := by
  obtain ⟨w,hw,hf⟩ := coverWord S h
  obtain ⟨u,hu,hr⟩ := liftWord w hw
  exact ⟨u,hu,hr.symm ▸ hf⟩

/-- If no indicated cut was removed, every remaining feasible radius is
    at least one. The origin attains one for every deletion. -/
theorem noCutBound {D : Finset (Row m)}
    (h : ¬ ∃ F, Cut m F ∧ F ⊆ D) {x : Point m} {ρ : ℝ} (hp : Primal D x ρ) :
    1 ≤ ρ := by
  have hc : Covers (univ \ D) := by
    intro F hF
    by_contra hn
    apply h
    refine ⟨F,hF,?_⟩
    intro r hr
    by_contra hd
    exact hn ⟨r,hr,mem_sdiff.mpr ⟨mem_univ _,hd⟩⟩
  obtain ⟨u,hu,hs⟩ := survivingCertificate hc
  refine remainingBound hu ?_ hp
  intro r hr
  exact le_antisymm (le_of_not_gt fun hpos =>
    (mem_sdiff.mp (hs (mem_filter.mpr ⟨mem_univ _,hpos⟩))).2 hr) (hu.1 _)

/-- All improving deletions, including nonminimal ones, are the supersets
    of the listed pairs and triples. -/
theorem improvesIff (hm : 0 < m) (D : Finset (Row m)) :
    Improves D ↔ ∃ F, Cut m F ∧ F ⊆ D := by
  constructor
  · rintro ⟨x,ρ,hx,hr⟩
    by_contra h
    exact hr.not_ge (noCutBound h hx)
  · rintro ⟨F,hF,hsub⟩
    obtain ⟨x,hx⟩ := cutZero hm hF
    exact ⟨x,0,⟨le_rfl,fun r hr => hx.2 r (fun hf => hr (hsub hf))⟩,zero_lt_one⟩

theorem zeroIffImproves (hm : 0 < m) (D : Finset (Row m)) :
    (∃ x, Primal D x 0) ↔ Improves D := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,0,hx,zero_lt_one⟩
  · intro hp
    obtain ⟨F,hF,hsub⟩ := (improvesIff hm D).mp hp
    obtain ⟨x,hx⟩ := cutZero hm hF
    exact ⟨x,le_rfl,fun r hr => hx.2 r (fun hf => hr (hsub hf))⟩

private theorem cutShape {D : Finset (Row m)} (h : Cut m D) :
    (D.card = 2 ∧ ∃ r ∈ D, ∀ i, r ≠ E i) ∨
    (D.card = 3 ∧ ∀ r ∈ D, ∃ i, r = E i) := by
  cases h with
  | vertical i =>
    left
    exact ⟨by simp [A,B],A i,by simp,by simp [A,E]⟩
  | across i =>
    left
    exact ⟨by simp [A,B],A i.succ,by simp,by simp [A,E]⟩
  | near i =>
    left
    exact ⟨by simp [A,E],A i.castSucc,by simp,by simp [A,E]⟩
  | far i =>
    left
    exact ⟨by simp [B,E],B i.succ,by simp,by simp [B,E]⟩
  | triple i j k h g =>
    right
    have hij : i ≠ j := by omega
    have hjk : j ≠ k := by omega
    have hik : i ≠ k := by omega
    refine ⟨by simp [E,hij,hjk,hik],?_⟩
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem cutAntichain {F D : Finset (Row m)}
    (hf : Cut m F) (hd : Cut m D) (h : F ⊆ D) : F = D := by
  apply eq_of_subset_of_card_le h
  rcases cutShape hf with ⟨h2,r,hr,he⟩ | ⟨h3,_⟩
  · rcases cutShape hd with ⟨h2',_⟩ | ⟨_,he'⟩
    · omega
    obtain ⟨i,hi⟩ := he' r (h hr)
    exact (he i hi).elim
  · rcases cutShape hd with ⟨h2,_⟩ | ⟨h3',_⟩ <;> omega

def MinimalImprovement (D : Finset (Row m)) : Prop :=
  Improves D ∧ ∀ F ⊆ D, Improves F → F = D

theorem minimalImprovement (hm : 0 < m) (D : Finset (Row m)) :
    MinimalImprovement D ↔ Cut m D := by
  constructor
  · rintro ⟨hi,hmin⟩
    obtain ⟨F,hF,hsub⟩ := (improvesIff hm D).mp hi
    exact (hmin F hsub (cutImproves hm hF)) ▸ hF
  · intro hd
    refine ⟨cutImproves hm hd,?_⟩
    intro F hsub hi
    obtain ⟨G,hG,hgf⟩ := (improvesIff hm F).mp hi
    have heq := cutAntichain hG hd (Subset.trans hgf hsub)
    exact Subset.antisymm hsub (heq ▸ hgf)


/-- Weighted packing over all improving deletions, allowing any finite family. -/
def improvesPacked (m : ℕ) (p : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (D : I → Finset (Row m)) (w : I → ℝ),
    (∀ i, Improves (D i)) ∧ (∀ i, 0 ≤ w i) ∧
    (∀ v : Row m, (∑ i, if v ∈ D i then w i else 0) ≤ 1) ∧ (∑ i, w i) = p

/-- Replacing every deletion by one cut it contains preserves the total
    weight and can only lower the row loads. -/
theorem packedIff (hm : 0 < m) (p : ℝ) : improvesPacked m p ↔ packed m p := by
  constructor
  · rintro ⟨I,inst,D,w,hd,hw,cap,tot⟩
    have existsF (i : I) := (improvesIff hm (D i)).mp (hd i)
    let F (i : I) := Classical.choose (existsF i)
    have hf (i : I) : Cut m (F i) ∧ F i ⊆ D i := Classical.choose_spec (existsF i)
    refine ⟨I,inst,F,w,fun i => (hf i).1,hw,?_,tot⟩
    intro v
    apply le_trans _ (cap v)
    apply sum_le_sum
    intro i _
    by_cases h : v ∈ F i
    · simp [h,(hf i).2 h]
    rw [if_neg h]
    split
    · exact hw i
    exact le_rfl
  · rintro ⟨I,inst,D,w,hd,hw,cap,tot⟩
    exact ⟨I,inst,D,w,fun i => cutImproves hm (hd i),hw,cap,tot⟩

theorem exactImprovingPacking (hm : 0 < m) :
    improvesPacked m ((3*(m : ℝ)+2)/2) ∧
    ∀ p, improvesPacked m p → p ≤ (3*(m : ℝ)+2)/2 := by
  exact ⟨(packedIff hm _).mpr (exactFractional m).1,
    fun p h => (exactFractional m).2 p ((packedIff hm p).mp h)⟩

/-- Pair the coefficient matrix with a vector supported on just one block. -/
private theorem testBlock (u : Weights m) (i : Fin m) (z : ℝ × ℝ)
    (h : ∀ x : Point m, (∑ r, u r * rowValue x r) = 0) :
    (∑ r, u r * blockValue i z r) = 0 := by
  let x : Point m := fun j => if j = i then z else (0,0)
  have he (r : Row m) : rowValue x r = blockValue i z r := by
    unfold rowValue
    rw [sum_eq_single i]
    · simp [x]
    · intro j _ hne
      simp [x,hne,blockValue]
    · simp
  simpa only [he] using h x

/-- The local links are exactly cancellation of the explicit primal matrix
    on every real point. This equivalence does not need positivity. -/
theorem balancedIff (u : Weights m) :
    Balanced u ↔ ∀ x : Point m, (∑ r, u r * rowValue x r) = 0 := by
  refine ⟨balancedValue u,?_⟩
  intro h i
  have hx := testBlock u i (1,0) h
  have hy := testBlock u i (0,1) h
  have ind (v : Row m) (t : ℝ) :
      (∑ r, u r * (if r = v then t else 0)) = u v * t := by simp [mul_ite]
  simp only [blockValue,mul_add,sum_add_distrib,ind] at hx hy
  constructor <;> linarith only [hx,hy]

theorem normalIff (u : Weights m) :
    Normal u ↔ (∀ r, 0 ≤ u r) ∧
      (∀ x : Point m, (∑ r, u r * rowValue x r) = 0) ∧ (∑ r, u r) = 1 := by
  rw [Normal,balancedIff]

end
end IntervalCertificates.Pentagons

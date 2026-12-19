import IntervalCertificates.HiddenResidual

namespace IntervalCertificates.Acoustic.Hidden
open Finset Budget
noncomputable section
variable {I : Type} [DecidableEq I]

namespace Residual
variable {t : I → ℝ} {ε : ℝ} {s : Finset I} {d h : ℕ}

/-- Mixed losses require a single deletion set working against all
    separated packs, not a new deletion for each pack. -/
def Test (t : I → ℝ) (ε : ℝ) (s : Finset I) (d h : ℕ) :=
  ∃ b : Finset I, b.card ≤ d ∧ ∀ p ⊆ s \ b, Apart t ε p → p.card ≤ h

theorem deleteIff (nonneg : 0 ≤ ε) : Can t ε s d h ↔ Test t ε s d h := by
  constructor
  · rintro ⟨b,c,u,v,a⟩
    refine ⟨b,u,(dual nonneg _ h).mp ⟨∅,c,by simp,v,?_⟩⟩
    intro i hi
    obtain ⟨e,n⟩ := mem_sdiff.mp hi
    exact Or.inr ((a i e).resolve_left n)
  rintro ⟨b,u,ok⟩
  obtain ⟨a,c,ha,v,hc⟩ := (dual nonneg _ h).mpr ok
  have eq : a = ∅ := card_eq_zero.mp (by omega)
  refine ⟨b,c,u,v,?_⟩
  intro i hi
  by_cases e : i ∈ b
  · exact Or.inl e
  exact Or.inr ((hc i (mem_sdiff.mpr ⟨hi,e⟩)).resolve_left (by simp [eq]))

end Residual

/-- Required visible windows, an independent budget of lost paths,
    and a budget of extra windows with unrestricted real centres. -/
structure View where
  centres : Finset ℝ
  radius : ℝ
  nonneg : 0 ≤ radius
  drops : ℕ
  extra : ℕ

namespace View
variable (v : View)

def Seen (t : I → ℝ) (i : I) := ∃ x ∈ v.centres, |t i - x| ≤ v.radius

def outside (t : I → ℝ) (s : Finset I) := by
  classical
  exact s.filter fun i => ¬v.Seen t i

def Hits (t : I → ℝ) (s : Finset I) :=
  ∀ x ∈ v.centres, ∃ i ∈ s, |t i - x| ≤ v.radius

def Observed (t : I → ℝ) (s : Finset I) :=
  ∃ (b : Finset I) (c : Finset ℝ), b.card ≤ v.drops ∧ c.card ≤ v.extra ∧
    v.Hits t (s \ b) ∧
    ∀ i ∈ s \ b, v.Seen t i ∨ ∃ x ∈ c, |t i - x| ≤ v.radius

def Checked (t : I → ℝ) (s : Finset I) :=
  v.Hits t s ∧ Residual.Test t v.radius (v.outside t s) v.drops v.extra

theorem observedIff (t : I → ℝ) (s : Finset I) :
    v.Observed t s ↔ v.Checked t s := by
  classical
  unfold Checked
  rw [← Residual.deleteIff v.nonneg]
  constructor
  · rintro ⟨b,c,u,k,h,hc⟩
    refine ⟨?_,b,c,u,k,?_⟩
    · intro x hx
      obtain ⟨i,hi,r⟩ := h x hx
      exact ⟨i,(mem_sdiff.mp hi).1,r⟩
    intro i hi
    obtain ⟨e,n⟩ := mem_filter.mp hi
    by_cases a : i ∈ b
    · exact Or.inl a
    exact Or.inr ((hc i (mem_sdiff.mpr ⟨e,a⟩)).resolve_left n)
  rintro ⟨h,b,c,u,k,hc⟩
  refine ⟨b ∩ v.outside t s,c,(card_le_card (inter_subset_left ..)).trans u,k,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,r⟩ := h x hx
    exact ⟨i,mem_sdiff.mpr ⟨hi,fun a => (mem_filter.mp (mem_inter.mp a).2).2
      ⟨x,hx,r⟩⟩,r⟩
  intro i hi
  obtain ⟨e,n⟩ := mem_sdiff.mp hi
  by_cases z : v.Seen t i
  · exact Or.inl z
  have a : i ∈ v.outside t s := mem_filter.mpr ⟨e,z⟩
  exact Or.inr ((hc i a).resolve_left (fun b => n (mem_inter.mpr ⟨b,a⟩)))

end View

def paths (s : Finset I) := s ×ˢ (univ : Finset Bool)

def arrival (pos : I → ℝ) (W c : ℝ) (e : I → ℝ) (y : Bool) (p : I × Bool) :=
  (if p.2 then e p.1 + W - pos p.1 else e p.1 + pos p.1) - receiver y + c * receiver y

def Continuous (v : Bool → View) (pos : I → ℝ) (lo hi : ℝ) (q : ℕ) :=
  ∃ (W c : ℝ) (e : I → ℝ) (s : Finset I), s.card = q ∧ lo ≤ W ∧ W ≤ hi ∧ |c| ≤ 2 ∧
    ∀ y, (v y).Observed (arrival pos W c e y) (paths s)

/-- Eliminate arbitrary latent centres while keeping all emissions and
    both common parameters shared across the observations. -/
theorem continuousIff (v : Bool → View) (pos : I → ℝ) (lo hi : ℝ) (q : ℕ) :
    Continuous v pos lo hi q ↔
    ∃ (W c : ℝ) (e : I → ℝ) (s : Finset I), s.card = q ∧ lo ≤ W ∧ W ≤ hi ∧ |c| ≤ 2 ∧
      ∀ y, (v y).Checked (arrival pos W c e y) (paths s) := by
  simp only [Continuous, View.observedIff]

end
end IntervalCertificates.Acoustic.Hidden

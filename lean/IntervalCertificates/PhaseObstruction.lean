import IntervalCertificates.PhasePatterns

namespace IntervalCertificates.Acoustic.Phase
open Finset
noncomputable section

variable {I : Type} {Q : ℝ → ℤ}

def hits (Q : ℝ → ℤ) (a b u : ℝ) : Finset (Fin 10) :=
  univ.filter fun k => inc Q (phasePoint u (firstIndex k)) a =
    inc Q (phasePoint u (lastIndex k)) b

theorem threeHits {a b u : ℝ} (p : Profile Q a u) (q : Profile Q b u)
    (hard : Hard Q a b) : (hits Q a b u).card ≤ 3 := by
  obtain ⟨w,x,e,f⟩ := p
  obtain ⟨v,y,g,k⟩ := q
  let d := lo Q b - lo Q a
  have eq : hits Q a b u = probes w v d := by
    ext i
    simp only [hits,probes,mem_filter,mem_univ,true_and,f,k]
    dsimp [d]
    omega
  rw [eq]
  apply fewProbes
  · intro a b
    have := e a
    have := g b
    dsimp [d]
    omega
  · unfold Hard at hard
    dsimp [d]
    omega

/-- With a mandatory origin and a quota of two, an adaptive zero span
    and fixed worst span at least two require four or more alternatives. -/
theorem fourNecessary (h : Nearest Q) (S : Finset I) (p q : I → ℝ)
    (cover : ∀ s t, ∃ i ∈ S, inc Q s (p i) = inc Q t (q i))
    (hard : ∀ i ∈ S, Hard Q (p i) (q i)) : 4 ≤ S.card := by
  classical
  obtain ⟨a,ha,fa⟩ := patternFamily h S p
  obtain ⟨b,hb,fb⟩ := patternFamily h S q
  let u := min a b / 2
  have pos : 0 < u := by dsimp [u]; exact half_pos (lt_min ha hb)
  have l : u < a := by dsimp [u]; linarith [min_le_left a b]
  have r : u < b := by dsimp [u]; linarith [min_le_right a b]
  let f := fun i => hits Q (p i) (q i) u
  have eq : S.biUnion f = univ := by
    refine eq_univ_of_forall ?_
    intro j
    obtain ⟨i,hi,y⟩ := cover (phasePoint u (firstIndex j)) (phasePoint u (lastIndex j))
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,y⟩⟩
  have x : (S.biUnion f).card ≤ ∑ i ∈ S, (f i).card := card_biUnion_le
  have y : (∑ i ∈ S, (f i).card) ≤ ∑ _i ∈ S, 3 :=
    sum_le_sum fun i hi => threeHits (fa _ pos l i hi) (fb _ pos r i hi) (hard i hi)
  rw [eq,card_univ,Fintype.card_fin] at x
  simp only [sum_const,smul_eq_mul] at y
  omega

end
end IntervalCertificates.Acoustic.Phase

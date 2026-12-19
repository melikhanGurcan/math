import IntervalCertificates.PeakBoundary

/- Real witnesses for both groups and the exceptional mixed cases. -/
namespace IntervalCertificates.Acoustic.Peak
noncomputable section

variable {u v : Label → ℝ} {S : Finset Site} {i : Site} {W t : ℝ}

def emission (i : Site) (t : ℝ) := (mark (direct i) : ℝ) + t - pos i

theorem place (a : |t - u (direct i)| ≤ 1) (b : |t + W - target i - u (echo i)| ≤ 1)
    (d : |t - v (direct i)| ≤ 1) (f : |t + W - target i - v (echo i)| ≤ 1) :
    Timed u v W 0 i (direct i) (echo i) (direct i) (echo i) (emission i t) := by
  have g : (mark (echo i) : ℝ) - mark (direct i) + 2*pos i = target i := by
    exact_mod_cast (siteGeometry i).2.2
  have a := abs_le.mp a
  have b := abs_le.mp b
  have d := abs_le.mp d
  have f := abs_le.mp f
  unfold Timed Arrival.Fits emission
  refine ⟨?_,?_,?_,?_⟩ <;> apply abs_le.mpr <;> constructor <;> linarith

theorem pureGroup (hu : ∀ j, |u j| ≤ 1) (hv : ∀ j, |v j| ≤ 1)
    (h : Full S direct echo) (w : ℤ) (lo : 418 ≤ w) (hi : w ≤ 430)
    (same : ∀ i ∈ S, target i = w) : Admits u v S.card := by
  refine ⟨S,w,0,direct,echo,direct,echo,fun i => emission i 0,
    rfl,by exact_mod_cast lo,by exact_mod_cast hi,by norm_num,by norm_num,?_,h,h⟩
  intro i x
  apply place
  · simpa using hu (direct i)
  · simpa [same i x] using hu (echo i)
  · simpa using hv (direct i)
  · simpa [same i x] using hv (echo i)

theorem three (hu : ∀ j, |u j| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    Admits u v 3 := by
  let S : Finset Site := {0,1,2}
  rw [show (3 : ℕ) = S.card by decide +revert]
  exact pureGroup hu hv (by unfold Full; decide +revert) 420 (by decide) (by decide)
    (by decide +revert)

theorem five (hu : ∀ j, |u j| ≤ 1) (hv : ∀ j, |v j| ≤ 1) :
    Admits u v 5 := by
  let S : Finset Site := {3,4,5,6,7}
  rw [show (5 : ℕ) = S.card by decide +revert]
  exact pureGroup hu hv (by unfold Full; decide +revert) 428 (by decide) (by decide)
    (by decide +revert)

def Extreme (u : Label → ℝ) (i : Site) :=
  (i < 3 ∧ u (direct i) = -1 ∧ u (echo i) = 1) ∨
  (¬i < 3 ∧ u (direct i) = 1 ∧ u (echo i) = -1)

theorem mixedGroup (h : Full S direct echo) (n : S.card = 4)
    (p : ∀ i ∈ S, Extreme u i) : Admits u u 4 := by
  refine ⟨S,424,0,direct,echo,direct,echo,
    fun i => emission i (if i < 3 then -2 else 2),
    n,by norm_num,by norm_num,by norm_num,by norm_num,?_,h,h⟩
  intro i x
  rcases p i x with ⟨g,a,b⟩|⟨g,a,b⟩ <;>
    apply place <;> norm_num [target,g,a,b]

theorem four (p : Boundary u v) : Admits u v 4 := by
  obtain ⟨s,t,hs,ht,hst,rfl,rfl⟩ := p
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · refine mixedGroup (S := {1,2,3,4}) (by unfold Full; decide) (by decide) ?_
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨by decide,rfl,rfl⟩
    · exact Or.inl ⟨by decide,rfl,rfl⟩
    · exact Or.inr ⟨by decide,rfl,rfl⟩
    · exact Or.inr ⟨by decide,rfl,rfl⟩
  · refine mixedGroup (S := {1,3,6,7}) (by unfold Full; decide) (by decide) ?_
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨by decide,rfl,rfl⟩
    · exact Or.inr ⟨by decide,rfl,rfl⟩
    · exact Or.inr ⟨by decide,rfl,rfl⟩
    · exact Or.inr ⟨by decide,rfl,rfl⟩
  · refine mixedGroup (S := {2,3,4,5}) (by unfold Full; decide) (by decide) ?_
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨by decide,rfl,rfl⟩
    · exact Or.inr ⟨by decide,rfl,rfl⟩
    · exact Or.inr ⟨by decide,rfl,rfl⟩
    · exact Or.inr ⟨by decide,rfl,rfl⟩
  · norm_num at hst

/-- Exact simultaneous classification on the closed twelve-dimensional
    perturbation cube. Only three pairs of vectors can fill the gap. -/
theorem exactCounts (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) (k : ℕ) :
    Admits u v k ↔ k = 3 ∨ k = 5 ∨ k = 4 ∧ Boundary u v := by
  constructor
  · rintro ⟨S,W,c,a,b,d,f,e,rfl,lo,hi,_,_,h,g,_⟩
    rcases necessary hu hv lo hi h g with z|z|⟨z,p,_⟩
    · exact Or.inl z
    · exact Or.inr (Or.inl z)
    · exact Or.inr (Or.inr ⟨z,p⟩)
  · rintro (rfl|rfl|⟨rfl,p⟩)
    · exact three hu hv
    · exact five hu hv
    · exact four p

theorem strictCounts (hu : ∀ i, |u i| < 1) (hv : ∀ i, |v i| < 1) (k : ℕ) :
    Admits u v k ↔ k = 3 ∨ k = 5 := by
  have h : ¬Boundary u v := by
    rintro ⟨s,t,_,_,_,rfl,_⟩
    have := hu 0
    norm_num at this
  simp [exactCounts (fun i => (hu i).le) (fun i => (hv i).le),h]

theorem nominalCounts (k : ℕ) :
    Admits (fun _ => 0) (fun _ => 0) k ↔ k = 3 ∨ k = 5 :=
  strictCounts (by intro; norm_num) (by intro; norm_num) k

theorem exampleCounts (k : ℕ) :
    Admits ![1,-1,-1,1,-1,1] ![1,-1,-1,1,-1,1] k ↔
      k = 3 ∨ k = 4 ∨ k = 5 := by
  have h : ∀ i : Label, |(![1,-1,-1,1,-1,1] i : ℝ)| ≤ 1 := by
    intro i; fin_cases i <;> norm_num
  have p : Boundary ![1,-1,-1,1,-1,1] ![1,-1,-1,1,-1,1] :=
    ⟨1,1,Or.inl rfl,Or.inl rfl,Or.inl rfl,rfl,rfl⟩
  simp only [exactCounts h h,p,and_true]
  omega

end
end IntervalCertificates.Acoustic.Peak

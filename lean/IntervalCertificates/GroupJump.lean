import IntervalCertificates.GroupSchedule

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget

variable {n g : ℕ}

/-- One group already suffices with n-1 sites. -/
theorem starJump (hn : 2 ≤ n) :
    Realized n n (n-1) (n-2) 0 1 (fun q => q = n-1) := by
  have h := forest (n := n) (t := n) (k := n-1) le_rfl (by omega) (by omega)
  rw [show n-(n-1) = 1 by omega] at h
  refine ⟨fun _ => ⟨n-1,n,1⟩, fun _ _ => h,by simp,?_⟩
  intro q
  simp only [Counts,Fits,Admitted]
  constructor
  · rintro ⟨i,hi,hq⟩
    omega
  intro e
  exact ⟨0,by omega,by omega⟩

/-- At the larger cap n, each group can contain at most one site.
    Two sites in one group would admit the forbidden count n. -/
theorem jumpLower (hn : 2 ≤ n)
    (ok : Realized n n n (n-2) 0 g (fun q => q = n-1)) : n ≤ g := by
  obtain ⟨a,gr,total,eq⟩ := ok
  have unit (i : ℕ) (hi : i < g) : (a i).m ≤ 1 := by
    by_contra bad
    obtain ⟨f,T,sz,_,_,v,_,_⟩ := gr i hi
    have sub : f 0 ⊆ (range (a i).m).biUnion f := by
      intro x hx
      exact mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),hx⟩
    have num := card_le_card sub
    rw [v,sz 0 (by omega)] at num
    have yes : Fits n n (n-2) 0 (a i) n := by
      unfold Fits Admitted
      dsimp
      omega
    have := (eq n).mp ⟨i,hi,yes⟩
    omega
  calc
    n = ∑ i ∈ range g, (a i).m := total.symm
    _ ≤ ∑ _i ∈ range g, 1 := sum_le_sum fun i hi => unit i (mem_range.mp hi)
    _ = g := by simp

theorem jumpUpper (hn : 2 ≤ n) :
    Realized n n n (n-2) 0 n (fun q => q = n-1) := by
  have h : Graph n ⟨1,2,1⟩ :=
    forest (t := 2) (k := 1) hn (by decide) (by decide)
  refine ⟨fun _ => ⟨1,2,1⟩, fun _ _ => h,by simp,?_⟩
  intro q
  simp only [Counts,Fits,Admitted]
  constructor
  · rintro ⟨i,hi,hq⟩
    omega
  intro e
  exact ⟨0,by omega,by omega⟩

/-- Sharp one-site jump in the actual schedule model, for every
    prescribed admissible perturbation. No extremal graph hypotheses. -/
theorem jump (hn : 2 ≤ n) {sh : Bool → Fin n → ℝ} (small : ∀ y i, |sh y i| < 1) :
    let run := fun M g => PhysicalAt n n M g (fun _ => n-2) (fun _ => 0)
        (fun q => q = n-1) sh
    run (n-1) 1 ∧ run n n ∧ ∀ g, run n g → n ≤ g := by
  have key (M g : ℕ) (hg : 0 < g) :
      PhysicalAt n n M g (fun _ => n-2) (fun _ => 0) (fun q => q = n-1) sh ↔
      Realized n n M (n-2) 0 g (fun q => q = n-1) := by
    rw [transfer hn le_rfl hg small]
    simp [cap]
  refine ⟨(key _ _ (by decide)).mpr (starJump hn), (key _ _ (by omega)).mpr (jumpUpper hn),?_⟩
  intro g ok
  have hg : 0 < g := by
    obtain ⟨_,s,_⟩ := ok
    exact s.hg
  exact jumpLower hn ((key _ _ hg).mp ok)

end IntervalCertificates.Acoustic.Capacity

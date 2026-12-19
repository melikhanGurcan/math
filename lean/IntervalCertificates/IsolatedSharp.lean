import IntervalCertificates.IsolatedGraphs

namespace IntervalCertificates.Acoustic.Isolated
open Finset Budget

def Realizes (n N M D F : ℕ) (K : ℕ → Prop) :=
  ∃ (g : ℕ) (a : ℕ → Group), 0 < g ∧
    (∀ i < g, Graph n (a i)) ∧
    (∑ i ∈ range g, (a i).m) = M ∧
    ∀ q, Counts g N M D F a q ↔ K q

def Spike (N D F r q : ℕ) :=
  ∃ i < r, q = D+(N-F-D+1)/2+2*i

variable {n N M D F r : ℕ}

theorem onePoint {k : ℕ}
    (enough : N-F-D ≤ 2*k) (lt : k < N-F-D) (hi : D+k ≤ M) (q : ℕ) :
    Fits N M D F ⟨k,N-F-D,N-F-D-k⟩ q ↔ q = D+k := by
  unfold Fits Admitted
  dsimp
  omega

theorem graphSpikes (multi : 2 ≤ r) (space : Enough n N M D F r) :
    Realizes n N M D F (Spike N D F r) := by
  let t := N-F-D
  let c := (t+1)/2
  let used := ∑ i ∈ range r, (c+2*i)
  let a := fun (i : ℕ) => if i < r then
    Group.mk (c+2*i) t (t-(c+2*i)) else Group.mk 1 2 1
  obtain ⟨hn,cap,high,lim⟩ := space
  change t ≤ n at hn
  change 4*r ≤ t+2 at cap
  change D+c+2*r ≤ M+2 at high
  have tight : used + r = r * (c+r) := mass r c
  change r*(c+r) ≤ M+r at lim
  have room : used ≤ M := by omega
  have jpos (i) (hi : i < r) : c+2*i < t := by unfold c; omega
  have jlow (i) : t ≤ 2*(c+2*i) := by unfold c; omega
  refine ⟨r + (M-used),a,by omega,?_,?_,?_⟩
  · intro i _
    unfold a
    by_cases h : i < r
    · rw [if_pos h]
      exact forest hn (jpos i h) (jlow i)
    rw [if_neg h]
    exact forest (t := 2) (k := 1) (by omega) (by omega) (by omega)
  · rw [sum_range_add]
    have eq : (∑ i ∈ range r, (a i).m) = used := by
      apply sum_congr rfl
      intro i hi
      simp only [a,if_pos (mem_range.mp hi)]
    have free : (∑ i ∈ range (M-used), (a (r+i)).m) = M-used := by
      simp [a]
    omega
  · intro q
    constructor
    · rintro ⟨i,_,h⟩
      by_cases hi : i < r
      · refine ⟨i,hi,?_⟩
        simp only [a,if_pos hi] at h
        have eq := (onePoint (N := N) (D := D) (F := F) (M := M)
          (jlow i) (jpos i hi) (by omega) q).mp h
        exact eq.trans (Nat.add_assoc D c (2*i)).symm
      simp only [a,if_neg hi,Fits,Admitted] at h
      unfold t at cap
      omega
    · rintro ⟨i,hi,eq⟩
      refine ⟨i,by omega,?_⟩
      simp only [a,if_pos hi]
      exact (onePoint (N := N) (D := D) (F := F) (M := M)
        (jlow i) (jpos i hi) (by omega) q).mpr (eq.trans (Nat.add_assoc D c (2*i)))

/-- Exact resource criterion with a fixed number of sites and an
    unrestricted number of groups. The attaining counts are all isolated. -/
theorem resourceIff (multi : 2 ≤ r) :
    (∃ K f, Realizes n N M D F K ∧ Ends K r f) ↔ Enough n N M D F r := by
  constructor
  · rintro ⟨K,f,⟨g,a,_,v,m,eq⟩,e⟩
    have id : Counts g N M D F a = K := funext fun q => propext (eq q)
    rw [← id] at e
    exact necessary e (fun i h => graphValid (v i h)) multi m
  intro h
  refine ⟨Spike N D F r,fun i => D+(N-F-D+1)/2+2*i,graphSpikes multi h,?_,?_⟩
  · intro i hi
    refine ⟨⟨i,hi,rfl⟩,?_⟩
    rintro ⟨j,_,eq⟩
    have x : 2*i+1 = 2*j := Nat.add_left_cancel ((Nat.add_assoc (D+(N-F-D+1)/2) (2*i) 1).symm.trans eq)
    omega
  intro i j h _
  dsimp
  omega

/-- Simultaneous minimum of window and site counts. Every successful
    model meets both inequalities even if many extra windows are used. -/
theorem jointLower (multi : 2 ≤ r) (h : Enough n N M D F r) :
    F+D+4*r ≤ N+2 ∧ max (r*(3*r-2)) (D+4*r-3) ≤ M := by
  obtain ⟨_,cap,hi,lim⟩ := h
  have a : 3*r-2+1 ≤ (N-F-D+1)/2+r := by omega
  have := (Nat.mul_le_mul_left r a).trans lim
  rw [Nat.mul_add,Nat.mul_one] at this
  omega

theorem jointAttained (multi : 2 ≤ r) (D F : ℕ) :
    Realizes (4*r-2) (F+D+4*r-2) (max (r*(3*r-2)) (D+4*r-3)) D F
      (Spike (F+D+4*r-2) D F r) := by
  apply graphSpikes multi
  unfold Enough
  dsimp
  refine ⟨by omega,by omega,by omega,?_⟩
  rw [show (F+D+4*r-2-F-D+1)/2+r = 3*r-2+1 by omega, Nat.mul_add,Nat.mul_one]
  omega

end IntervalCertificates.Acoustic.Isolated

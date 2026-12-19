import IntervalCertificates.Collision

/-! Local slope restrictions can erase arbitrarily long prefixes.
The incoming pair at a cut carries the total mass of the initial pair
and all preceding extra rows. -/
namespace IntervalCertificates.Pentagons
noncomputable section
variable {m : ℕ} {s t : Fin m → ℝ} {u : Weights m}

def pairMass (u : Weights m) (j : Fin (m+1)) : ℝ := u (A j) + u (B j)

theorem pairMassStep (hu : NormalAt s u) (i : Fin m) :
    pairMass u i.succ = pairMass u i.castSucc + u (E i) := by
  unfold pairMass
  linarith only [(hu.2.1 i).1]

theorem pairMassMono (hu : NormalAt s u) {i j : Fin (m+1)} (h : i ≤ j) :
    pairMass u i ≤ pairMass u j := by
  suffices ∀ n : ℕ, ∀ hn : n < m+1, i.val ≤ n → pairMass u i ≤ pairMass u ⟨n,hn⟩ by
    exact this j.val j.isLt h
  intro n
  induction n with
  | zero =>
    intro hn hi
    have eq : i = ⟨0,hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
    rw [eq]
  | succ n ih =>
    intro hn hi
    rcases hi.eq_or_lt with eq | lt
    · have eq' : i = ⟨n+1,hn⟩ := Fin.ext eq
      rw [eq']
    · let k : Fin m := ⟨n,by omega⟩
      change pairMass u i ≤ pairMass u k.succ
      rw [pairMassStep hu]
      exact le_add_of_le_of_nonneg (ih k.castSucc.isLt (by omega)) (hu.1 (E k))

theorem vanishedPrefix (hu : NormalAt s u) {j : Fin (m+1)} (hz : pairMass u j = 0) :
    (∀ k, k ≤ j → u (A k) = 0 ∧ u (B k) = 0) ∧
    (∀ i : Fin m, i.succ ≤ j → u (E i) = 0) := by
  constructor
  · intro k hk
    have h := (pairMassMono hu hk).trans_eq hz
    unfold pairMass at h
    constructor <;> linarith only [h,hu.1 (A k),hu.1 (B k)]
  · intro i hi
    have h := (pairMassMono hu hi).trans_eq hz
    rw [pairMassStep hu] at h
    unfold pairMass at h
    linarith only [h,hu.1 (A i.castSucc),hu.1 (B i.castSucc),hu.1 (E i)]

variable {i j k : Fin m}

/-- A first slope below 1 prevents a nonzero output whose second entry vanishes. -/
theorem firstBarrier (ij : i.succ = j.castSucc) (jk : j.succ = k.castSucc)
    (hi : s i < 1) (hj : s j ≤ 0) (hk : s k ≤ -1) (hu : NormalAt s u) :
    pairMass u j.castSucc = 0 := by
  have z := (adjacentZeros jk hj hk hu).1
  have h := hu.2.1 i
  rw [ij] at h
  have e : (1-s i) * u (E i) ≤ 0 := by
    linarith only [z,h.1,h.2,hu.1 (A i.castSucc),hu.1 (B i.castSucc)]
  have he := le_antisymm (le_of_not_gt (fun x => e.not_gt (mul_pos (sub_pos.mpr hi) x)))
    (hu.1 (E i))
  have n := h.2
  rw [he,mul_zero] at n
  unfold pairMass
  linarith only [z,n,hu.1 (B i.castSucc),hu.1 (A j.castSucc)]

/-- A strictly negative middle slope also rules out a fresh start there. -/
theorem prefixBarrier (ij : i.succ = j.castSucc) (jk : j.succ = k.castSucc)
    (hi : s i < 1) (hj : s j < 0) (hk : s k ≤ -1) (hu : NormalAt s u) :
    pairMass u k.castSucc = 0 := by
  rw [← jk,pairMassStep hu,firstBarrier ij jk hi hj.le hk hu,
    blockedZero (i:=j) (Or.inl ⟨hj,k,jk,hk⟩) hu,add_zero]

/-- Keep a suffix starting at k and replace the preceding slopes subject
    only to the two left inequalities of the barrier. Every feasible
    normalized vector is preserved in both directions. -/
theorem prefixCollision (ij : i.succ = j.castSucc) (jk : j.succ = k.castSucc)
    (hi : s i < 1) (hj : s j < 0) (hk : s k ≤ -1)
    (gi : t i < 1) (gj : t j < 0) (eq : ∀ n, k ≤ n → s n = t n) :
    (∀ u, NormalAt s u ↔ NormalAt t u) ∧ SameSupports s t := by
  have gk : t k ≤ -1 := by rw [← eq k le_rfl]; exact hk
  have cut (n : Fin m) (ne : s n ≠ t n) : n.succ ≤ k.castSucc := by
    have hn : n < k := lt_of_not_ge (fun h => ne (eq n h))
    exact Nat.succ_le_of_lt hn
  have h : ∀ u, NormalAt s u ↔ NormalAt t u := fun u =>
    ⟨normalInclusionIff.mpr (fun n ne _ hu =>
      (vanishedPrefix hu (prefixBarrier ij jk hi hj hk hu)).2 n (cut n ne)) u,
     normalInclusionIff.mpr (fun n ne _ hu =>
      (vanishedPrefix hu (prefixBarrier ij jk gi gj gk hu)).2 n (cut n ne.symm)) u⟩
  exact ⟨h,fun _ => exists_congr fun u => and_congr_left' (h u)⟩
/-- Uniform two-row candidate at a last block. -/
def terminalVector (k : Fin m) : Weights m := fun r =>
  (if r = B k.succ then 1/2 else 0) + (if r = E k then 1/2 else 0)

private theorem castNotTerminal (last : k.val+1 = m) (n : Fin m) :
    n.castSucc ≠ k.succ := by
  intro h
  have e : n.val = k.val + 1 := congrArg Fin.val h
  omega

theorem terminalWitness (last : k.val+1 = m) (hk : s k = -1) :
    NormalAt s (terminalVector k) := by
  refine ⟨?_,?_,?_⟩
  · intro r
    unfold terminalVector
    split <;> split <;> norm_num
  · intro n
    have c := castNotTerminal last n
    by_cases e : n = k
    · subst n
      constructor <;> simp [terminalVector,A,B,E,c,hk]
    · have e' : n.succ ≠ k.succ := fun h => e (Fin.succ_injective m h)
      constructor <;> simp [terminalVector,A,B,E,c,e,e']
  · simp [terminalVector,Finset.sum_add_distrib]
    norm_num

private theorem terminalShape (last : k.val+1 = m) (hu : NormalAt s u)
    (hz : pairMass u k.castSucc = 0) (hk : s k ≤ -1) :
    s k = -1 ∧ u = terminalVector k := by
  obtain ⟨before,extras⟩ := vanishedPrefix hu hz
  have a := (before _ le_rfl).1
  have b := (before _ le_rfl).2
  have f := hu.2.1 k
  have ineq := mul_nonpos_of_nonpos_of_nonneg (show 1+s k ≤ 0 by linarith) (hu.1 (E k))
  have z : u (A k.succ) = 0 := by linarith only [a,b,f.1,f.2,ineq,hu.1 (A k.succ)]
  have eq : u (B k.succ) = u (E k) := by linarith only [a,b,f.1,z]
  have shaped : ∀ r, u r =
      (if r = B k.succ then u (E k) else 0) + (if r = E k then u (E k) else 0) := by
    rintro (n|n|n)
    · by_cases e : n = k.succ
      · subst n
        simpa [A,B,E] using z
      have ne : n.val ≠ k.val+1 := fun h => e (Fin.ext h)
      have small : n ≤ k.castSucc := show n.val ≤ k.val by omega
      simpa [A,B,E] using (before n small).1
    · by_cases e : n = k.succ
      · subst n
        simpa [B,E] using eq
      have ne : n.val ≠ k.val+1 := fun h => e (Fin.ext h)
      have small : n ≤ k.castSucc := show n.val ≤ k.val by omega
      simpa [B,E,e] using (before n small).2
    · by_cases e : n = k
      · subst n
        simp [B,E]
      have ne : n.val ≠ k.val := fun h => e (Fin.ext h)
      have small : n.succ ≤ k.castSucc := show n.val+1 ≤ k.val by omega
      simpa [B,E,e] using extras n small
  have mass : u (E k) + u (E k) = 1 := by
    have h := (Finset.sum_congr (s₁:=Finset.univ) rfl (fun r _ => shaped r)).symm.trans hu.2.2
    simpa [Finset.sum_add_distrib] using h
  have half : u (E k) = 1/2 := by linarith
  constructor
  · have g := f.2
    rw [eq,half] at g
    linarith only [g,b,z]
  · funext r
    rw [shaped r,half]
    rfl

/-- At the end this same barrier either leaves one certificate or rules
    out every normalized certificate, depending on equality at the last cut. -/
theorem terminalBarrier (ij : i.succ = j.castSucc) (jk : j.succ = k.castSucc)
    (last : k.val+1 = m) (hi : s i < 1) (hj : s j < 0) (hk : s k ≤ -1) :
    NormalAt s u ↔ s k = -1 ∧ u = terminalVector k := by
  constructor
  · intro hu
    exact terminalShape last hu (prefixBarrier ij jk hi hj hk hu) hk
  · rintro ⟨e,rfl⟩
    exact terminalWitness last e

end
end IntervalCertificates.Pentagons

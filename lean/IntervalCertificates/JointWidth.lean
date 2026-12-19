import IntervalCertificates.JointBound

/- Even the largest support can only activate extra rows in the last
   three times the maximum minimal count. -/
namespace IntervalCertificates.Pentagons.Projection.Joint
open Automaton Prescribed Finset
noncomputable section
variable {m k : ℕ} {w : Prescribed.Word m} {z : Bool}

theorem paidEdge : ∀ a i j, stepB a i true j = true → j ≠ 0 := by decide +kernel

theorem afterPayment {p b} (h : Good w z p b) (i : Fin m) (e : b i = true) :
    m ≤ i.val + 3 * cost b := by
  induction m generalizing z with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    have t : Good (fun i : Fin m => w i.succ) false
        (fun i : Fin (m+1) => p i.succ) (fun i : Fin m => b i.succ) :=
      ⟨fun i => h.1 i.succ,h.2.1,by simp⟩
    rw [splitCost]
    cases i using Fin.cases with
    | zero =>
      have a := h.1 0
      rw [e] at a
      have nz := paidEdge _ _ _ a
      have l : route (fun i : Fin m => w i.succ) (p (Fin.succ 0))
          (cost (fun i : Fin m => b i.succ)) :=
        ⟨_,_,t.1,t.2.1,rfl,rfl⟩
      have := budget l nz
      have := capCredit (p (Fin.succ 0))
      simp only [e,Bool.toNat_true,Fin.val_zero]
      omega
    | succ i =>
      have := ih t i e
      rw [Fin.val_succ]
      omega

theorem finalSegment (cap : Cap w z k) {p b} (h : Good w z p b) (i : Fin m)
    (e : b i = true) : m ≤ i.val + 3*k := by
  have v : E i ∈ readRows p b := by simp [readRows,E,e]
  obtain ⟨q,c,g,y,s⟩ := retain h v
  have x : c i = true := by simpa [readRows,E] using y
  have l := afterPayment g i x
  have := cap _ s
  omega

theorem width (cap : Cap w z k) {n : ℕ} (h : spectrum w z false n) : n ≤ 3*k := by
  obtain ⟨p,b,g,rfl,_⟩ := h
  rw [← card_range (3*k)]
  apply card_le_card_of_injOn (fun i : Fin m => m - (i.val + 1))
  · intro i hi
    have e := finalSegment cap g i (mem_filter.mp hi).2
    exact mem_range.mpr (by dsimp; omega)
  · intro i _ j _ eq
    change m - (i.val + 1) = m - (j.val + 1) at eq
    exact Fin.ext (by omega)

theorem realWidth {t : Fin m → ℝ} (cap : ∀ j, counts (IrredAt t) j → j ≤ k)
    {n : ℕ} (h : counts (NormalAt t) n) : n ≤ 3*k := by
  rw [← ordinary] at h
  rw [← minimal] at cap
  exact width cap h

end
end IntervalCertificates.Pentagons.Projection.Joint

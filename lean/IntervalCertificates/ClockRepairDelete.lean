import IntervalCertificates.ClockRepairRadius

/- A necessary deletion for every strictly cheaper fit. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
open Finset
variable {I : Type} {A B : Finset I} {a b s w : I → ℝ} {L U r d t : ℝ}

theorem inherited (h : line A a b s w L U d t) (sub : A ⊆ B) :
    line B a b s w L U d t := by
  rcases h with z | ⟨i,hi,j,hj,k⟩ | ⟨i,hi,j,hj,k,hk,rest⟩
  · exact Or.inl z
  · exact Or.inr (Or.inl ⟨i,sub hi,j,sub hj,k⟩)
  · exact Or.inr (Or.inr ⟨i,sub hi,j,sub hj,k,sub hk,rest⟩)

theorem smallLine (h : line A a b s w L U d t) (hd : 0 < d) :
    ∃ C ⊆ A, C.Nonempty ∧ C.card ≤ 3 ∧ line C a b s w L U d t := by
  classical
  rcases h with ⟨e,_⟩ | ⟨i,hi,j,hj,k⟩ | ⟨i,hi,j,hj,k,hk,rest⟩
  · exact (hd.ne e.symm).elim
  · refine ⟨{i,j},by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption,⟨i,by simp⟩,?_,Or.inr (Or.inl ⟨i,by simp,j,by simp,k⟩)⟩
    have h1 := card_insert_le i ({j} : Finset I)
    rw [card_singleton] at h1
    exact h1.trans (by decide)
  · refine ⟨{i,j,k},by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl|rfl|rfl <;> assumption,⟨i,by simp⟩,?_,
      Or.inr (Or.inr ⟨i,by simp,j,by simp,k,by simp,rest⟩)⟩
    have h1 := card_insert_le i ({j,k} : Finset I)
    have h2 := card_insert_le j ({k} : Finset I)
    rw [card_singleton] at h2
    exact h1.trans (Nat.succ_le_succ h2)

/-- One support works simultaneously at every nonnegative radius that
    violates its row. At a positive optimum this covers all cheaper fits. -/
theorem blockers (lu : L ≤ U) (h : line A a b s w L U d t) (hd : 0 < d) :
    ∃ C ⊆ A, C.Nonempty ∧ C.card ≤ 3 ∧ ∀ B : Finset I, ∀ r,
      t*r < d → restored B a b s w L U r → ∃ i ∈ C, i ∉ B := by
  obtain ⟨C,sub,ne,size,row⟩ := smallLine h hd
  refine ⟨C,sub,ne,size,?_⟩
  intro B r below fit
  by_contra! keep
  have all : C ⊆ B := fun i hi => keep i hi
  exact below.not_ge ((weighted lu).mp fit d t (inherited row all))

theorem restrictFit (h : restored A a b s w L U r) (sub : B ⊆ A) :
    restored B a b s w L U r := by
  obtain ⟨hr,c,z,hc,cu,ok⟩ := h
  exact ⟨hr,c,z,hc,cu,fun i hi => ok i (sub hi)⟩

/-- A complete branching rule for a bounded number of row deletions. -/
theorem branch [DecidableEq I] (lu : L ≤ U) (hw : ∀ i ∈ A, 0 ≤ w i) (hr : 0 ≤ r)
    (bad : ¬ restored A a b s w L U r) :
    ∃ C ⊆ A, C.Nonempty ∧ C.card ≤ 3 ∧ ∀ m : ℕ,
      (∃ B ⊆ A, (A \ B).card ≤ m+1 ∧ restored B a b s w L U r) ↔
      ∃ i ∈ C, ∃ B ⊆ A.erase i, (A.erase i \ B).card ≤ m ∧ restored B a b s w L U r := by
  rw [weighted lu] at bad
  push_neg at bad
  obtain ⟨d,t,h,below⟩ := bad
  obtain ⟨C,sub,ne,size,cut⟩ := blockers lu h ((mul_nonneg (positiveRates hw h) hr).trans_lt below)
  refine ⟨C,sub,ne,size,fun m => ?_⟩
  have step : ∀ i ∈ C, ∀ B : Finset I, i ∉ B →
      (A \ B).card = (A.erase i \ B).card + 1 := by
    intro i hi B miss
    have absent : i ∉ A.erase i \ B := fun h' => (notMem_erase i A) (mem_sdiff.mp h').1
    have eq : A \ B = insert i (A.erase i \ B) := by
      ext j
      by_cases e : j = i
      · subst j
        simp [sub hi,miss]
      · simp [e]
    rw [eq,card_insert_of_notMem absent]
  constructor
  · rintro ⟨B,hB,n,ok⟩
    obtain ⟨i,hi,miss⟩ := cut B r below ok
    rw [step i hi B miss] at n
    exact ⟨i,hi,B,fun j hj => mem_erase.mpr ⟨fun e => miss (e ▸ hj),hB hj⟩,
      Nat.le_of_succ_le_succ n,ok⟩
  · rintro ⟨i,hi,B,hB,n,ok⟩
    have miss : i ∉ B := fun h' => notMem_erase i A (hB h')
    exact ⟨B,hB.trans (erase_subset _ _),by rw [step i hi B miss]; exact Nat.succ_le_succ n,ok⟩

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair

import IntervalCertificates.JointLayersPrefix
import IntervalCertificates.JointLayersMiddle
import IntervalCertificates.JointLayersLate
import IntervalCertificates.JointLayersEnd
import IntervalCertificates.JointLayersLength

/- Connect the checked certificate to the unrestricted real-input
   predicate, the fixed start and the union over all positive lengths. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
open FiniteMasks
noncomputable section
open scoped Classical
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

theorem ten_checked : ∀ s, correct 13 10 s (tab10 s) := by
  apply level10
  apply level9
  apply level8
  apply level7
  apply level6
  apply level5
  apply level4
  apply level3
  apply level2
  apply level1
  exact start 13

theorem terminal : correct 13 12 2 (tab12 2) := by
  apply level12_2
  intro d
  have choices : ∀ d, prev d 2 = 1 ∨ prev d 2 = 3 := by decide +kernel
  rcases choices d with h|h <;> rw [h]
  · exact level11_1 (fun _ => ten_checked _)
  exact level11_3 (fun _ => ten_checked _)

theorem outputs : checkedOutputs := by
  intro v
  exact output_spec (k:=4) terminal valid_all covered_all

theorem table : keys 4 = persistent.toFinset :=
  keys_eq (k:=4) terminal valid_all covered_all

theorem key_count : (keys 4).card = 105 :=
  Layers.count (k:=4) terminal valid_all covered_all unique

theorem totals :
    (recurring 4).card = 105 ∧ (spectrum 4).card = 109 ∧ (Small.catalogue 4).card = 109 := by
  have same : Small.catalogue 4 = spectrum 4 := by
    ext p
    exact Small.all_lengths.trans (mem_spectrum (by decide)).symm
  rw [same,count_recurring,count_spectrum (by decide : 2 ≤ 4),key_count]
  decide

variable {n : ℕ} {p : Target} {u : Key}

theorem membership (z : Bool) (large : 10 ≤ n) :
    u ∈ keep n ↔ capped 4 (readKey u) ∧ accepts z n (readKey u).1 (readKey u).2 :=
  width_filter outputs table z large

def targets (n : ℕ) := (keep n).toFinset.image readKey

theorem at_length (z : Bool) (large : 10 ≤ n) :
    p ∈ targets n ↔ capped 4 p ∧ accepts z n p.1 p.2 := by
  rw [targets,Finset.mem_image]
  constructor
  · rintro ⟨v,h,rfl⟩
    exact (membership z large).mp (List.mem_toFinset.mp h)
  rintro ⟨c,h⟩
  obtain ⟨v,_,e⟩ := persistent_target (p:=p) table large c h
  refine ⟨v,List.mem_toFinset.mpr ((membership z large).mpr ?_),e⟩
  rw [e]
  exact ⟨c,h⟩

theorem real_targets (large : 10 ≤ n) :
    p ∈ targets n ↔ capped 4 p ∧ PairAt n p.1 p.2 := by
  rw [at_length false large, realIff bridgeVerified]

theorem sizes (large : 10 ≤ n) :
    (targets n).card = if n = 10 then 103 else if n = 11 then 104 else 105 := by
  have nd : (keep n).Nodup := unique.filter _
  rw [targets,Finset.card_image_of_injective _ read_inj,List.toFinset_card_of_nodup nd]
  split
  · next h => subst n; exact initial_counts.1
  split
  · next h => subst n; exact initial_counts.2.1
  rw [keep_complete outputs (by omega)]
  exact initial_counts.2.2

theorem last_iff (z : Bool) :
    accepts z n (readKey (8190,30)).1 (readKey (8190,30)).2 ↔ 12 ≤ n := by
  constructor
  · intro h
    have b := max_width (u:=(8190,30)) h
    by_contra e
    have t := b.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n+1 ≤ 12))
    exact (by decide : ¬ (8190:ℕ) < 2^12) t
  intro h
  have a := (at_twelve outputs z extremal).2
  exact extend_start (p:=readKey (8190,30)) (by decide : 7 ≤ 12) h a

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four

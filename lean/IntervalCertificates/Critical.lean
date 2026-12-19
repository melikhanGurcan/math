import IntervalCertificates.Essential

/- A word is irredundant exactly when each double coordinate participates
   in an unpaid transition. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {m : ℕ} {w : Word m}

private theorem removable (i : Fin (m+1)) (hc : w i = .c)
    (l : ¬ leftA w i) (r : ¬ rightB w i) (hw : Legal w) :
    Covers ((footprint w).erase (A i)) := by
  intro D h
  by_cases ha : A i ∈ D
  · cases h with
    | vertical j =>
      simp [A,B] at ha
      subst i
      exact ⟨B j,by simp,by simp [footprint,A,B,usesSecond,hc]⟩
    | across j =>
      simp [A,B] at ha
      subst i
      have hn : w j.castSucc ≠ .a := fun e => l ⟨j,rfl,e⟩
      exact ⟨B j.castSucc,by simp,by simp [footprint,A,B,usesSecond,hn]⟩
    | near j =>
      simp [A,E] at ha
      subst i
      have hn : w j.succ ≠ .b := fun e => r ⟨j,rfl,e⟩
      exact ⟨E j,by simp,by simp [footprint,A,E,usesExtra,paid,hc,hn]⟩
    | far _ => simp [A,B,E] at ha
    | triple _ _ _ _ _ => simp [A,E] at ha
  · obtain ⟨x,hx,hs⟩ := footprintCovers w hw D h
    exact ⟨x,hx,mem_erase.mpr ⟨fun e => ha (e ▸ hx),hs⟩⟩

private theorem necessary (hw : Legal w) (h : MinimalCover (footprint w)) :
    Essential w := by
  intro i hc
  by_contra bad
  have cov := removable i hc (fun a => bad (.inl a)) (fun b => bad (.inr b)) hw
  have hsub := h.2 _ cov (erase_subset _ _)
  have hin : A i ∈ footprint w := by simp [footprint,A,usesFirst,hc]
  exact (mem_erase.mp (hsub hin)).1 rfl

variable {T : Finset (Row m)} (ht : Covers T) (sub : T ⊆ footprint w)
include ht sub

private theorem forceLeft {x y : Row m} (cut : Cut m {x,y}) (out : y ∉ footprint w) :
    x ∈ T := by
  have h : x ∈ T ∨ y ∈ T := by simpa using ht _ cut
  exact h.resolve_right (fun hy => out (sub hy))

private theorem forceRight {x y : Row m} (cut : Cut m {x,y}) (out : x ∉ footprint w) :
    y ∈ T := by
  rw [pair_comm] at cut
  exact forceLeft ht sub cut out

/-- Each of the two positive coordinates has a cut where it is indispensable. -/
private theorem bothNeeded (h : Essential w) (i : Fin (m+1)) (hc : w i = .c) :
    A i ∈ T ∧ B i ∈ T := by
  rcases h i hc with ⟨j,rfl,ha⟩|⟨j,rfl,hb⟩
  · have e : E j ∉ footprint w := by simp [footprint,E,usesExtra,paid,ha,hc]
    exact ⟨forceRight ht sub (Cut.across j) (by simp [footprint,B,usesSecond,ha]),
      forceLeft ht sub (Cut.far j) e⟩
  · have e : E j ∉ footprint w := by simp [footprint,E,usesExtra,paid,hb,hc]
    exact ⟨forceLeft ht sub (Cut.near j) e,
      forceLeft ht sub (Cut.across j) (by simp [footprint,A,usesFirst,hb])⟩

/-- The only paid step for which both adjacent endpoints survive is C to C.
    It is flanked by two unpaid steps, making the middle E row indispensable. -/
private theorem middleNeeded (h : Essential w) (j : Fin m)
    (hl : w j.castSucc = .c) (hr : w j.succ = .c) : E j ∈ T := by
  have l : ¬ rightB w j.castSucc := by
    rintro ⟨i,eq,he⟩
    have id := Fin.castSucc_injective _ eq
    subst i
    simp [hr] at he
  have r : ¬ leftA w j.succ := by
    rintro ⟨i,eq,he⟩
    have id := Fin.succ_injective _ eq
    subst i
    simp [hl] at he
  obtain ⟨i,hi,ha⟩ := (h _ hl).resolve_right l
  obtain ⟨k,hk,hb⟩ := (h _ hr).resolve_left r
  have e : E i ∉ T := fun t => (show E i ∉ footprint w by
    simp [footprint,E,usesExtra,paid,ha,hi,hl]) (sub t)
  have f : E k ∉ T := fun t => (show E k ∉ footprint w by
    simp [footprint,E,usesExtra,paid,hb,hk,hr]) (sub t)
  have tr := ht _ (Cut.triple i j k (congrArg Fin.val hi) (congrArg Fin.val hk.symm))
  simpa [e,f] using tr

private theorem paidNeeded (hw : Legal w) (h : Essential w) (j : Fin m)
    (hp : paid (w j.castSucc) (w j.succ)) : E j ∈ T := by
  by_cases b : w j.castSucc = .b
  · exact forceRight ht sub (Cut.near j) (by simp [footprint,A,usesFirst,b])
  by_cases a : w j.succ = .a
  · exact forceRight ht sub (Cut.far j) (by simp [footprint,B,usesSecond,a])
  have ok := hw j
  cases hl : w j.castSucc <;> cases hr : w j.succ <;>
    simp [hl,hr,paid] at ok hp b a
  exact middleNeeded ht sub h j hl hr

omit ht sub in
/-- Minimality under inclusion is equivalent to the local condition
    that C has a preceding A or a following B. -/
theorem minimalIffEssential (w : Word m) (hw : Legal w) :
    MinimalCover (footprint w) ↔ Essential w := by
  refine ⟨necessary hw, fun h => ⟨footprintCovers w hw,?_⟩⟩
  intro T ht sub x hx
  have use := (mem_filter.mp hx).2
  rcases x with i|i|i
  · change w i ≠ .b at use
    cases e : w i with
    | a => exact forceLeft ht sub (Cut.vertical i) (by simp [footprint,B,usesSecond,e])
    | b => exact False.elim (use e)
    | c => exact (bothNeeded ht sub h i e).1
  · change w i ≠ .a at use
    cases e : w i with
    | a => exact False.elim (use e)
    | b => exact forceRight ht sub (Cut.vertical i) (by simp [footprint,A,usesFirst,e])
    | c => exact (bothNeeded ht sub h i e).2
  · exact paidNeeded ht sub hw h i use

end
end IntervalCertificates.Pentagons

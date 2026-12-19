import IntervalCertificates.Words

/- A support that meets every pair and triple contains the footprint of a legal
   word. Conversely, every legal word meets each such set. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {m : ℕ}

/-- Each cut is met by every legal transition sequence. -/
theorem footprintCovers (w : Word m) (hw : Legal w) : Covers (footprint w) := by
  intro D h
  cases h with
  | vertical i =>
    simp [footprint, A, B, usesFirst,usesSecond]
    cases w i <;> simp
  | across i =>
    have hh := hw i
    simp [footprint, A, B, usesFirst,usesSecond]
    by_cases ha : w i.castSucc = .a
    · exact Or.inr (fun hb => hh ⟨ha,hb⟩)
    · exact Or.inl ha
  | near i =>
    simp [footprint, A, E, usesFirst,usesExtra]
    by_cases hb : w i.castSucc = .b
    · exact Or.inr (by simp [paid,hb])
    · exact Or.inl hb
  | far i =>
    simp [footprint, B, E, usesSecond,usesExtra]
    by_cases ha : w i.succ = .a
    · exact Or.inr (by simp [paid,ha])
    · exact Or.inl ha
  | triple i j k h g =>
    have hj : i.succ = j.castSucc := Fin.ext h
    have hk : j.succ = k.castSucc := Fin.ext g
    simp [footprint, E, usesExtra, hj, hk]
    by_cases e : paid (w j.castSucc) (w k.castSucc)
    · exact Or.inr (Or.inl e)
    · unfold paid at e
      rcases not_not.mp e with h'|h'
      · exact Or.inl (by simp [paid,h'.1])
      · exact Or.inr (Or.inr (by simp [paid,h'.2]))

namespace Cover

variable (S : Finset (Row m))

private def incoming (p : Fin (m+1)) : Prop :=
  ∃ i : Fin m, i.succ = p ∧ E i ∉ S

/-- For a missing E row, prefer A to C unless a missing E immediately
    precedes it or the next A row is unavailable. -/
private def forward (i : Fin m) : Prop :=
  ¬ incoming S i.castSucc ∧ A i.succ ∈ S

private def needA (p : Fin (m+1)) : Prop :=
  B p ∉ S ∨ ∃ i : Fin m, i.castSucc = p ∧ E i ∉ S ∧ forward S i

private def needB (p : Fin (m+1)) : Prop :=
  A p ∉ S ∨ ∃ i : Fin m, i.succ = p ∧ E i ∉ S ∧ ¬ forward S i

private def pick (p : Fin (m+1)) : Letter := by
  classical
  exact if needA S p then .a else if needB S p then .b else .c

variable {S} (h : Covers S)
include h

private theorem hit (x y : Row m) (hc : Cut m {x,y}) : x ∈ S ∨ y ∈ S := by
  simpa using h _ hc

private theorem leftMem (i : Fin m) (e : E i ∉ S) : A i.castSucc ∈ S :=
  (hit h _ _ (Cut.near i)).resolve_right e

private theorem rightMem (i : Fin m) (e : E i ∉ S) : B i.succ ∈ S :=
  (hit h _ _ (Cut.far i)).resolve_right e

/-- In two consecutive missing E positions, the first step is necessarily A to C. -/
private theorem first (j i : Fin m) (adj : j.succ = i.castSucc)
    (ej : E j ∉ S) (ei : E i ∉ S) : forward S j := by
  refine ⟨?_, adj.symm ▸ leftMem h i ei⟩
  rintro ⟨k,hk,ek⟩
  have d := h _ (Cut.triple k j i (congrArg Fin.val hk) (congrArg Fin.val adj))
  simp [ek,ej,ei] at d

private theorem memA (p : Fin (m+1)) (a : needA S p) : A p ∈ S := by
  rcases a with ab | ⟨i,rfl,ei,_⟩
  · exact (hit h _ _ (Cut.vertical p)).resolve_right ab
  · exact leftMem h i ei

private theorem transition (i : Fin m) (ei : E i ∉ S) :
    (pick S i.castSucc = .a ∧ pick S i.succ = .c) ∨
    (pick S i.castSucc = .c ∧ pick S i.succ = .b) := by
  classical
  by_cases a : forward S i
  · have l : needA S i.castSucc := Or.inr ⟨i,rfl,ei,a⟩
    have na : ¬ needA S i.succ := by
      rintro (ab | ⟨j,hj,_,f⟩)
      · exact ab (rightMem h i ei)
      · exact f.1 ⟨i,hj.symm,ei⟩
    have nb : ¬ needB S i.succ := by
      rintro (ab | ⟨j,hj,_,f⟩)
      · exact ab a.2
      · have eq : j = i := Fin.succ_injective _ hj
        exact f (eq.symm ▸ a)
    exact Or.inl ⟨by simp [pick,l],by simp [pick,na,nb]⟩
  · have r : needB S i.succ := Or.inr ⟨i,rfl,ei,a⟩
    have na : ¬ needA S i.castSucc := by
      rintro (ab | ⟨j,hj,_,f⟩)
      · refine a ⟨?_, (hit h _ _ (Cut.across i)).resolve_left ab⟩
        rintro ⟨j,hj,ej⟩
        exact ab (hj ▸ rightMem h j ej)
      · have eq : j = i := Fin.castSucc_injective _ hj
        exact a (eq ▸ f)
    have nb : ¬ needB S i.castSucc := by
      rintro (ab | ⟨j,hj,ej,f⟩)
      · exact ab (leftMem h i ei)
      · exact f (first h j i hj ej ei)
    have nr : ¬ needA S i.succ := by
      rintro (ab | ⟨j,hj,_,f⟩)
      · exact ab (rightMem h i ei)
      · exact f.1 ⟨i,hj.symm,ei⟩
    exact Or.inr ⟨by simp [pick,na,nb],by simp [pick,nr,r]⟩

private theorem legalPick : Legal (pick S) := by
  classical
  intro i bad
  by_cases e : E i ∈ S
  · have l : needA S i.castSucc := by
      by_contra na
      have ha := bad.1
      by_cases b : needB S i.castSucc <;> simp [pick,na,b] at ha
    have r : needB S i.succ := by
      by_contra nb
      have hb := bad.2
      by_cases a : needA S i.succ <;> simp [pick,nb,a] at hb
    rcases hit h _ _ (Cut.across i) with b | a
    · rcases l with u | ⟨j,hj,ej,_⟩
      · exact u b
      · have eq : j = i := Fin.castSucc_injective _ hj
        exact ej (eq.symm ▸ e)
    · rcases r with u | ⟨j,hj,ej,_⟩
      · exact u a
      · have eq : j = i := Fin.succ_injective _ hj
        exact ej (eq.symm ▸ e)
  · rcases transition h i e with t|t
    · exact Letter.noConfusion (bad.2.symm.trans t.2)
    · exact Letter.noConfusion (bad.1.symm.trans t.1)

private theorem subsetPick : footprint (pick S) ⊆ S := by
  classical
  intro r hr
  have hu := (mem_filter.mp hr).2
  rcases r with i|i|i
  · change pick S i ≠ .b at hu
    change A i ∈ S
    by_contra a
    have ha : ¬ needA S i := fun na => a (memA h i na)
    have hb : needB S i := Or.inl a
    exact hu (by simp [pick,ha,hb])
  · change pick S i ≠ .a at hu
    change B i ∈ S
    by_contra b
    have ha : needA S i := Or.inl b
    exact hu (by simp [pick,ha])
  · change E i ∈ S
    by_contra e
    exact hu (transition h i e)

end Cover

/-- Every hitting set of the displayed pair-and-triple system contains a word. -/
theorem coverWord (S : Finset (Row m)) (h : Covers S) :
    ∃ w : Word m, Legal w ∧ footprint w ⊆ S :=
  ⟨Cover.pick S, Cover.legalPick h, Cover.subsetPick h⟩

end
end IntervalCertificates.Pentagons

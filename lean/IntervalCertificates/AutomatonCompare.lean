import IntervalCertificates.AutomatonTrace

namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
set_option maxHeartbeats 1700000
open Finset

variable {m : ℕ} {w v : Word m}

/-- The pair of presence tests determines a pair symbol uniquely. -/
private theorem labelInjective :
    ∀ (p q : Fin 6),
    ((label p = 1 ∨ label p = 3) ↔ (label q = 1 ∨ label q = 3)) →
    ((label p = 2 ∨ label p = 3) ↔ (label q = 2 ∨ label q = 3)) →
    label p = label q := by decide

theorem readInjective {p q : Fin (m+1) → Fin 6} {b c : Fin m → Bool}
    (h : readRows p b = readRows q c) :
    (∀ i, label (p i) = label (q i)) ∧ b = c := by
  have eq (r : Row m) : r ∈ readRows p b ↔ r ∈ readRows q c := by rw [h]
  constructor
  · intro i
    apply labelInjective
    · simpa [readRows,A] using eq (A i)
    · simpa [readRows,B] using eq (B i)
  · funext i
    apply Bool.eq_iff_iff.mpr
    simpa [readRows,E] using eq (E i)

theorem readCongr {p q : Fin (m+1) → Fin 6} {b : Fin m → Bool}
    (h : ∀ i, label (p i) = label (q i)) : readRows p b = readRows q b := by
  classical
  apply filter_congr
  rintro (i | i | i) _
  · simp [h]
  · simp [h]
  · exact Iff.rfl

private theorem enterZero :
    ∀ (k : Fin 7) (p : Fin 6) (z : Bool),
      stepB k p z 0 = true ↔ p = 0 ∧ z = false := by decide

private theorem transportZero {p : Fin (m+1) → Fin 6} {b : Fin m → Bool}
    (h : Path w p b) (hl : p (Fin.last m) = 0) (v : Word m) : Path v p b := by
  have z (i : Fin (m+1)) : p i = 0 := by
    induction i using Fin.reverseInduction with
    | last => exact hl
    | cast i ih =>
      have k := h i
      rw [ih] at k
      exact ((enterZero _ _ _).mp k).1
  intro i
  have k := h i
  rw [z i.succ] at k ⊢
  exact (enterZero _ _ _).mpr ((enterZero _ _ _).mp k)

def inhabited (U : Sub) : Prop := ∃ q, U q

def equal (C : Comparison) : Prop :=
  ∀ r s, C r s → (inhabited r ↔ inhabited s)

def family (w : Word m) : Finset (Row m) → Prop := accepts w

private theorem transferObservation (he : family w = family v)
    {o : Fin (m+1) → Fin 4} {b : Fin m → Bool} (h : inhabited (reach w o b)) :
    inhabited (reach v o b) := by
  obtain ⟨_,p,hp,ho,rfl⟩ := h
  by_cases hz : p (Fin.last m) = 0
  · exact ⟨_,p,transportZero hp hz v,ho,rfl⟩
  have hr : family w (readRows p b) := ⟨p,b,hp,hz,rfl⟩
  rw [he] at hr
  obtain ⟨q,c,hq,_,eq⟩ := hr
  obtain ⟨i,rfl⟩ := readInjective eq
  exact ⟨_,q,hq,fun j => (i j).trans (ho j),rfl⟩

private theorem acceptTransfer
    (he : ∀ o b, inhabited (reach w o b) → inhabited (reach v o b))
    {S : Finset (Row m)} (hs : family w S) : family v S := by
  obtain ⟨p,b,hp,hn,rfl⟩ := hs
  obtain ⟨_,q,hq,ho,rfl⟩ :=
    he (fun i => label (p i)) b ⟨_,p,hp,fun _ => rfl,rfl⟩
  have hz : q (Fin.last m) ≠ 0 := by
    intro eq
    have h := ho (Fin.last m)
    rw [eq] at h
    exact hn ((show ∀ z : Fin 6, label 0 = label z → z = 0 by decide) _ h)
  exact ⟨q,b,hq,hz,readCongr ho⟩

theorem pairedCorrect : equal (paired w v) ↔ family w = family v := by
  constructor
  · intro h
    have e := fun o b => h _ _ ⟨o,b,rfl,rfl⟩
    funext S
    exact propext ⟨acceptTransfer (fun o b => (e o b).mp),acceptTransfer (fun o b => (e o b).mpr)⟩
  · rintro h _ _ ⟨o,b,rfl,rfl⟩
    exact ⟨transferObservation h,transferObservation h.symm⟩

theorem realComparison {s t : Fin m → ℝ} :
    equal (paired (digit ∘ s) (digit ∘ t)) ↔ SameSupports s t := by
  rw [pairedCorrect,sameLanguage]
  exact ⟨fun e U => iff_of_eq (congrFun e U),fun h => funext fun U => propext (h U)⟩

end
end IntervalCertificates.Pentagons.Automaton

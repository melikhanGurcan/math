import IntervalCertificates.JointPaths

namespace IntervalCertificates.Pentagons.Projection.Joint
open Automaton Prescribed Finset
noncomputable section
variable {m : ℕ} {w : Prescribed.Word m} {z : Bool} {a : Fin 7}
variable {p q : Fin (m+1) → Fin 6} {b c : Fin m → Bool}

def push (p : Fin (m+1) → Fin 6) : Fin (m+2) → Fin 6 := Fin.cons 0 p
def pad (b : Fin m → Bool) : Fin (m+1) → Bool := Fin.cons false b

theorem liftGood (a : Fin 7) (z : Bool) (h : Good w true p b) :
    Good (put a w) z (push p) (pad b) := by
  refine ⟨?_,?_,by simp [push]⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [put,push,pad] using (dormant a _).mpr (h.2.2 rfl)
    | succ i => simpa only [put,push,pad,Fin.castSucc_succ,Fin.cons_succ] using h.1 i
  · rw [push,← Fin.succ_last,Fin.cons_succ]
    exact h.2.1

def Silent (w : Prescribed.Word (m+1)) (z : Bool) :=
  ∀ p b, Good w z p b → p 0 = 0 ∧ b 0 = false

theorem stripGood (s : Silent (put a w) z) {x y} (h : Good (put a w) z x y) :
    ∃ p b, Good w true p b ∧ x = push p ∧ y = pad b := by
  obtain ⟨u,v⟩ := s _ _ h
  have e := h.1 0
  simp only [Fin.castSucc_zero,put,Fin.cons_zero,u,v] at e
  refine ⟨fun i : Fin (m+1) => x i.succ,fun i : Fin m => y i.succ,⟨fun i => ?_,
    h.2.1,fun _ => (dormant ..).mp e⟩,?_,?_⟩
  · simpa only [put,Fin.cons_succ] using h.1 i.succ
  · funext i
    cases i using Fin.cases <;> simp [push,u]
  · funext i
    cases i using Fin.cases <;> simp [pad,v]

theorem padCost (b : Fin m → Bool) : cost (pad b) = cost b := by
  rw [splitCost]
  simp [pad]

theorem inclusion : readRows (push p) (pad b) ⊆ readRows (push q) (pad c) ↔
    readRows p b ⊆ readRows q c := by
  constructor
  · intro h
    rintro (i|i|i)
    · simpa [readRows,push,A] using (@h (A i.succ))
    · simpa [readRows,push,B] using (@h (B i.succ))
    · simpa [readRows,pad,E] using (@h (E i.succ))
  · intro h
    rintro (i|i|i)
    · cases i using Fin.cases with
      | zero => simp [readRows,push]
      | succ i => simpa [readRows,push,A] using (@h (A i))
    · cases i using Fin.cases with
      | zero => simp [readRows,push]
      | succ i => simpa [readRows,push,B] using (@h (B i))
    · cases i using Fin.cases with
      | zero => simp [readRows,pad]
      | succ i => simpa [readRows,pad,E] using (@h (E i))

theorem strip (s : Silent (put a w) z) (r : Bool) :
    spectrum (put a w) z r = spectrum w true r := by
  funext n
  apply propext
  constructor
  · rintro ⟨x,y,h,e,f⟩
    obtain ⟨p,b,g,rfl,rfl⟩ := stripGood s h
    refine ⟨p,b,g,(padCost b).symm.trans e,?_⟩
    intro u q c v t
    exact inclusion.mp (f u _ _ (liftGood a z v) (inclusion.mpr t))
  · rintro ⟨p,b,h,e,f⟩
    refine ⟨_,_,liftGood a z h,(padCost b).trans e,?_⟩
    intro u x y v
    obtain ⟨q,c,g,rfl,rfl⟩ := stripGood s v
    exact fun t => inclusion.mpr (f u q c g (inclusion.mp t))

end
end IntervalCertificates.Pentagons.Projection.Joint

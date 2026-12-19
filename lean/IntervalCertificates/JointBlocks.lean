import IntervalCertificates.JointWidth

/- In a three-letter block d31 each path can discard all but one paid
   edge without changing its state sequence. -/
namespace IntervalCertificates.Pentagons.Projection.Joint
open Automaton Prescribed Finset
noncomputable section
variable {m k : ℕ} {w : Prescribed.Word m}

def block (a : Fin 7) (w : Prescribed.Word m) := put a (put 3 (put 1 w))

def Thin (w : Prescribed.Word m) (k : ℕ) :=
  ∀ p b, Path w p b → ∃ c, Path w p c ∧ cost c ≤ k ∧ ∀ i, c i = true → b i = true

theorem lastRule : ∀ i j b, stepB 1 i b j = true →
    (i = 0 ∧ ((j = 0 ∧ b = false) ∨ (j = 5 ∧ b = true))) ∨
    (i = 3 ∧ j = 5) ∨ i = 1 ∨ i = 2 := by decide +kernel

theorem middleRule : ∀ i j b, stepB 3 i b j = true →
    (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) →
    (i = 0 ∧ j = 0 ∧ b = false) ∨ (i = 0 ∧ j = 3 ∧ b = true) ∨
    (i = 1 ∧ j = 3) := by decide +kernel

theorem entryRule : ∀ a i b, stepB a i b 0 = true → b = false := by decide +kernel

theorem thinThree {a i j l r b c d} (x : stepB a i b j = true)
    (y : stepB 3 j c l = true) (u : stepB 1 l d r = true) :
    ∃ C D : Bool, stepB 3 j C l = true ∧ stepB 1 l D r = true ∧
      (C = true → c = true) ∧ (D = true → d = true) ∧
      b.toNat + (C.toNat + D.toNat) ≤ 1 := by
  have small : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by
    rcases lastRule _ _ _ u with h|h|h|h <;> omega
  rcases middleRule _ _ _ y small with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [entryRule _ _ _ x]
    exact ⟨false,d,y,u,id,id,by cases d <;> decide⟩
  · rw [entryRule _ _ _ x]
    have : r = 5 := by rcases lastRule _ _ _ u with h|h|h|h <;> omega
    subst r
    exact ⟨true,false,y,by decide,id,by simp,by decide⟩
  · have : r = 5 := by rcases lastRule _ _ _ u with h|h|h|h <;> omega
    subst r
    exact ⟨false,false,by decide,by decide,by simp,by simp,by cases b <;> decide⟩

theorem prepend {a : Fin 7} {p : Fin (m+2) → Fin 6} {b : Bool} {c : Fin m → Bool}
    (e : stepB a (p 0) b (p (Fin.succ 0)) = true)
    (h : Path w (fun i : Fin (m+1) => p i.succ) c) :
    Path (put a w) p (Fin.cons b c) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa [put] using e
  | succ i => simpa only [put,Fin.cons_succ] using h i

theorem costCons (a : Bool) (b : Fin m → Bool) :
    cost (Fin.cons a b) = a.toNat + cost b := by rw [splitCost];simp

theorem thinBlock (a : Fin 7) (h : Thin w k) : Thin (block a w) (k+1) := by
  intro p b g
  have x := g 0
  have y := g (Fin.succ 0)
  have u := g (Fin.succ (Fin.succ 0))
  simp only [block,put,Fin.cons_zero,Fin.cons_succ,Fin.castSucc_zero,Fin.castSucc_succ] at x y u
  obtain ⟨C,D,e,f,s,t,l⟩ := thinThree x y u
  obtain ⟨c,r,v,j⟩ := h (fun i => p i.succ.succ.succ)
    (fun i => b i.succ.succ.succ) (fun i => by
      simpa only [block,put,Fin.cons_succ] using g i.succ.succ.succ)
  refine ⟨Fin.cons (b 0) (Fin.cons C (Fin.cons D c)),?_,?_,?_⟩
  · exact prepend x (prepend e (prepend f r))
  · simp only [costCons]
    omega
  · intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa using s
      | succ i =>
        cases i using Fin.cases with
        | zero => simpa using t
        | succ i => simpa using j i

end
end IntervalCertificates.Pentagons.Projection.Joint

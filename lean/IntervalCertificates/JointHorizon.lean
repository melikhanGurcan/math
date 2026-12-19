import IntervalCertificates.JointStrip

/- Starting in a nonzero pair, a path can make at most two free
   transitions before it must pay again. The integer potential
   accounts for the unused free transitions at the left endpoint. -/
namespace IntervalCertificates.Pentagons.Projection.Joint
open Automaton Prescribed Finset
noncomputable section

def credit (i : Fin 6) : ℕ := ![0,2,1,1,0,0] i

theorem edgeBudget : ∀ a i b j, stepB a i b j = true → i ≠ 0 ∨ b = true →
    j ≠ 0 ∧ 1 + credit j ≤ credit i + 3*b.toNat := by
  decide +kernel

theorem capCredit : ∀ i, credit i ≤ 2 := by decide +kernel

variable {m n k : ℕ} {w : Prescribed.Word m} {z : Bool}

theorem budget {i : Fin 6} (h : route w i n) (e : i ≠ 0) :
    m ≤ credit i + 3*n := by
  induction m generalizing i n with
  | zero => omega
  | succ m ih =>
    obtain ⟨j,b,r,f,g,rfl⟩ := (openRoute ..).mp h
    obtain ⟨u,v⟩ := edgeBudget _ _ _ _ f (Or.inl e)
    have := ih g u
    omega

theorem activeHead {u : Prescribed.Word (m+1)} {p b} (g : Good u z p b)
    (e : p 0 ≠ 0 ∨ b 0 = true) : m+1 ≤ credit (p 0) + 3 * cost b := by
  have h : route (fun i : Fin m => u i.succ) (p (Fin.succ 0))
      (cost (fun i : Fin m => b i.succ)) :=
    ⟨fun i : Fin (m+1) => p i.succ, fun i : Fin m => b i.succ,
      fun i => g.1 i.succ,g.2.1,rfl,rfl⟩
  obtain ⟨a,c⟩ := edgeBudget _ _ _ _ (g.1 0) e
  have := budget h a
  rw [splitCost]
  change 1 + credit (p (Fin.succ 0)) ≤ credit (p 0) + 3*(b 0).toNat at c
  omega

theorem inheritsZero {p q : Fin (m+1) → Fin 6} {b c : Fin m → Bool}
    (s : readRows q c ⊆ readRows p b) (h : p 0 = 0) : q 0 = 0 := by
  have a := @s (A 0)
  have d := @s (B 0)
  simp [readRows,h,A,B,label] at a d
  generalize q 0 = i at *
  fin_cases i <;> simp_all

theorem retain {p b} (h : Good w z p b) {r : Row m} (e : r ∈ readRows p b) :
    ∃ q c, Good w z q c ∧ r ∈ readRows q c ∧ spectrum w z true (cost c) := by
  have f : Path (digit ∘ (slope ∘ w)) p b := by rw [realized]; exact h.1
  obtain ⟨u,a,t⟩ := supportPathIff.mpr ⟨p,b,f,h.2.1,rfl⟩
  obtain ⟨v,g,d,s⟩ := irreducibleContainingAt a (t.symm ▸ e : r ∈ rows u)
  obtain ⟨q,c,l,j,k⟩ := supportPathIff.mp ⟨v,g.1,rfl⟩
  rw [realized] at l
  rw [t,← k] at s
  have y : Good w z q c := ⟨l,j,fun z' => inheritsZero s (h.2.2 z')⟩
  refine ⟨q,c,y,k.symm ▸ d,q,c,y,rfl,?_⟩
  rintro _ x b' ⟨f',l',_⟩ sub
  rw [← realized w] at f'
  obtain ⟨v',g',s'⟩ := supportPathIff.mpr ⟨x,b',f',l',rfl⟩
  rw [k,← s'] at sub ⊢
  exact g.2 _ g' sub

def Cap (w : Prescribed.Word m) (z : Bool) (k : ℕ) :=
  ∀ n, spectrum w z true n → n ≤ k

/-- With the initial pair fixed to zero, the horizon loses the two
    credits possible in a chain with unrestricted initial pair. -/
theorem forceSilent {u : Prescribed.Word (m+1)} (h : Cap u z k)
    (long : 3*k + (if z then 0 else 2) < m+1) : Silent u z := by
  intro p b g
  have bound : ∀ q c, Good u z q c → spectrum u z true (cost c) →
      (q 0 ≠ 0 ∨ c 0 = true) → False := by
    intro q c f s e
    have l := activeHead f e
    have y := h _ s
    cases z with
    | true =>
      rw [f.2.2 rfl,show credit 0 = 0 by decide] at l
      simp only [if_true] at long
      omega
    | false =>
      have := capCredit (q 0)
      simp at long
      omega
  have missing : ∀ r, (r = A 0 ∨ r = B 0 ∨ r = E 0) → r ∉ readRows p b := by
    intro r d e
    obtain ⟨q,c,f,t,s⟩ := retain g e
    apply bound q c f s
    by_cases u : q 0 = 0
    · right
      rcases d with rfl|rfl|rfl <;> simp [A,B,E,readRows,label,u] at t
      exact t
    exact Or.inl u
  have x := missing (A 0) (Or.inl rfl)
  have y := missing (B 0) (Or.inr (Or.inl rfl))
  have e := missing (E 0) (Or.inr (Or.inr rfl))
  simp [readRows,A,B,E] at x y e
  refine ⟨?_,e⟩
  generalize p 0 = i at *
  fin_cases i <;> simp [label] at *

end
end IntervalCertificates.Pentagons.Projection.Joint

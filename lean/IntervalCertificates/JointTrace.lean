import IntervalCertificates.JointShadow

/- A smaller visible support is tracked by a competitor path.
   The first loss of an observed row is permanent. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace
open Automaton Finset
noncomputable section
variable {m : ℕ} {w : Automaton.Word m}
    {p q : Fin (m+1) → Vertex} {b c : Fin m → Bool}

/-- Read containment as a conjunction of independent tests. -/
theorem subsetIff : readRows q c ⊆ readRows p b ↔
    (∀ j, inside (q j) (p j)) ∧ (∀ i, c i = true → b i = true) := by
  constructor
  · intro e
    refine ⟨fun j => ⟨?_,?_⟩,?_⟩
    · intro h
      have := e (show Sum.inl j ∈ readRows q c by simpa [readRows] using h)
      simpa [readRows] using this
    · intro h
      have := e (show Sum.inr (Sum.inl j) ∈ readRows q c by simpa [readRows] using h)
      simpa [readRows] using this
    · intro i h
      have := e (show Sum.inr (Sum.inr i) ∈ readRows q c by simpa [readRows] using h)
      simpa [readRows] using this
  · rintro ⟨h,f⟩ (i|i|i)
    · simpa [readRows] using (h i).1
    · simpa [readRows] using (h i).2
    · simpa [readRows] using f i

theorem subsetSnoc (u v : Vertex) (a e : Bool) :
    readRows (snoc q u) (snoc c a) ⊆ readRows (snoc p v) (snoc b e) ↔
    readRows q c ⊆ readRows p b ∧ inside u v ∧ (a = true → e = true) := by
  rw [subsetIff, subsetIff]
  constructor
  · rintro ⟨h,f⟩
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_,?_⟩
    · simpa using h i.castSucc
    · simpa using f i.castSucc
    · simpa using h (Fin.last _)
    · simpa using f (Fin.last _)
  · rintro ⟨⟨h,f⟩,l,s⟩
    constructor
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using l
      | cast j => simpa using h j
    · intro i
      cases i using Fin.lastCases with
      | last => simpa using s
      | cast j => simpa using f j

theorem pathSnoc (d : Letter) (v : Vertex) (a : Bool) :
    Path (snoc w d) (snoc p v) (snoc b a) ↔
    Path w p b ∧ stepB d (p (Fin.last m)) a v = true := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [snocCast,Fin.succ_castSucc] using h i.castSucc
    · simpa only [snocCast,Fin.succ_last,snocLast] using h (Fin.last m)
  · rintro ⟨h,e⟩ i
    cases i using Fin.lastCases with
    | last => simpa only [snocCast,Fin.succ_last,snocLast] using e
    | cast j => simpa only [snocCast,Fin.succ_castSucc] using h j

theorem costSnoc (a : Bool) :
    cost (snoc b a) = cost b + a.toNat := by
  unfold cost
  simp only [card_eq_sum_ones, sum_filter]
  rw [Fin.sum_univ_castSucc]
  cases a <;> simp

def Shadow (w : Automaton.Word m) (p : Fin (m+1) → Vertex) (b : Fin m → Bool)
    (u : Vertex) (t : Bool) : Prop :=
  ∃ q c, Path w q c ∧ q (Fin.last m) = u ∧ readRows q c ⊆ readRows p b ∧
    (t = false ↔ readRows p b ⊆ readRows q c)

theorem shadowZero (w : Automaton.Word 0) (p : Fin 1 → Vertex)
    (b : Fin 0 → Bool) (u : Vertex) (t : Bool) :
    Shadow w p b u t ↔ seen (first (p 0)) u t := by
  rw [firstSeen]
  constructor
  · rintro ⟨q,c,h,rfl,f,g⟩
    refine ⟨(subsetIff.mp f).1 _,g.trans ⟨fun a => (subsetIff.mp a).1 _,?_⟩⟩
    exact fun a => subsetIff.mpr ⟨fun j => by fin_cases j; exact a,fun i => Fin.elim0 i⟩
  · rintro ⟨h,g⟩
    refine ⟨fun _ => u,b,fun i => Fin.elim0 i,rfl,?_,?_⟩
    · exact subsetIff.mpr ⟨fun j => by fin_cases j; exact h,fun i => Fin.elim0 i⟩
    exact g.trans ⟨fun a => subsetIff.mpr ⟨fun j => by fin_cases j; exact a,
      fun i => Fin.elim0 i⟩,fun a => (subsetIff.mp a).1 0⟩

theorem shadowSnoc (d : Letter) (v : Vertex) (a : Bool) (u : Vertex) (t : Bool) :
    Shadow (snoc w d) (snoc p v) (snoc b a) u t ↔
    (inside u v ∧ ∃ k l e, Shadow w p b k l ∧ (e = true → a = true) ∧
      stepB d k e u = true ∧ (t = false ↔ l = false ∧ inside v u ∧ (a = true → e = true))) := by
  classical
  constructor
  · rintro ⟨q,c,h,rfl,f,g⟩
    generalize eq : q (Fin.last _) = u at *
    have Q : snoc (init q) u = q := by rw [← eq,snocInit]
    rw [← Q,← snocInit c] at h f g
    rw [subsetSnoc] at f g
    rw [pathSnoc] at h
    let A := readRows p b ⊆ readRows (init q) (init c)
    have L : (!decide A) = false ↔ A := by simp
    exact ⟨f.2.1,_, !decide A,_,⟨init q,init c,h.1,rfl,f.1,L⟩,f.2.2,h.2,
      g.trans (and_congr_left fun _ => L.symm)⟩
  · rintro ⟨uv,k,l,e,⟨q,c,h,rfl,f,g⟩,ea,st,hg⟩
    exact ⟨snoc q u,snoc c e,(pathSnoc ..).mpr ⟨h,st⟩,snocLast ..,
      (subsetSnoc ..).mpr ⟨f,uv,ea⟩,
      hg.trans ((and_congr_left fun _ => g).trans (subsetSnoc ..).symm)⟩

theorem shadowAccepted {z : Bool} (start : z = true → p 0 = 0) :
    (∀ q c, Good w z q c → readRows q c ⊆ readRows p b → readRows p b ⊆ readRows q c) ↔
    ∀ u, Shadow w p b u true → u = 0 := by
  constructor
  · rintro h u ⟨q,c,f,rfl,i,s⟩
    by_contra e
    have zq : z = true → q 0 = 0 := by
      intro hz
      have l := (subsetIff.mp i).1 0
      rw [start hz] at l
      exact (show ∀ k, inside k 0 → k = 0 by decide +kernel) _ l
    exact (show true ≠ false by decide) (s.mpr (h q c ⟨f,e,zq⟩ i))
  · intro h q c g i
    by_contra e
    exact g.2.1 (h _ ⟨q,c,g.1,rfl,i,by simp [e]⟩)

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace

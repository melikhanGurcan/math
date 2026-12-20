import IntervalCertificates.GroupCutProfile
import IntervalCertificates.GroupCutSparse

/- Threshold certificates in the sparse partition recurrence.
   Active records are clipped scores of paths, before merging equal states.
   A table needs to dominate offers only when the residual can reach m. -/
namespace IntervalCertificates.Acoustic.Capacity.Cut
open Finset
noncomputable section
open scoped Classical

variable {V R A : Finset ℕ} {E Z P : Edges} {h j m p : ℕ}

def outside (Z : Edges) (R : Finset ℕ) := Z.card - (inside Z R).card

def Enough (E Z : Edges) (m : ℕ) (R : Finset ℕ) (h p : ℕ) :=
  ∃ P, Valid E R P ∧ cost P = h ∧ m ≤ p + (internalEdges Z P).card

theorem loadBound (proper : Proper E) (v : Valid E R P) : 2 * cost P ≤ R.card := by
  induction P using Finset.induction_on generalizing R with
  | empty => simp [cost]
  | @insert A P fresh ih =>
    have a := mem_insert_self A P
    obtain ⟨x,hx⟩ := (v.blocks A a).1
    obtain ⟨s,t⟩ := peelBlock proper v a hx
    rw [erase_insert fresh] at t
    have k := ih t
    rw [card_sdiff_of_subset s.sub] at k
    have := card_le_card s.sub
    rw [cost,sum_insert fresh]
    unfold cost at k
    omega

theorem prune (mask : E ⊆ Z) (proper : Proper Z) (w : Enough E Z m R h p) :
    2*h ≤ R.card ∧ m ≤ p + (inside Z R).card := by
  obtain ⟨P,v,rfl,b⟩ := w
  exact ⟨loadBound (fun e he => proper e (mask he)) v,
    b.trans (Nat.add_le_add_left (card_le_card (internalBounds mask v).2) _)⟩

inductive Active (E Z : Edges) (V : Finset ℕ) (j m : ℕ) : Finset ℕ → ℕ → ℕ → Prop
  | root {R h} (sub : R ⊆ V) (budget : (V \ R).card + h ≤ j)
      (size : 2*h ≤ R.card) (live : m ≤ outside Z R + (inside Z R).card) :
      Active E Z V j m R h (min m (outside Z R))
  | descend {R h p A} (atParent : Active E Z V j m R h p) (ne : R.Nonempty)
      (pick : A ∈ options E R (R.min' ne) h)
      (size : 2*(h-A.card/2) ≤ (R \ A).card)
      (live : m ≤ p + (inside Z A).card + (inside Z (R \ A)).card) :
      Active E Z V j m (R \ A) (h-A.card/2) (min m (p + (inside Z A).card))

theorem activeBounds (a : Active E Z V j m R h p) :
    Sparse V j R h ∧ 2*h ≤ R.card ∧ p ≤ m ∧ m ≤ p + (inside Z R).card := by
  induction a with
  | root s b c w => exact ⟨seed s b,c,min_le_left ..,by omega⟩
  | @descend T d q A _ ne pick c w ih =>
    obtain ⟨_,cut,l⟩ := mem_filter.mp pick
    exact ⟨sparseStep ih.1 cut.anchor (fun x hx => T.min'_le x hx) l,c,min_le_left ..,by omega⟩

theorem forwardPath (mask : E ⊆ Z) (proper : Proper Z) (a : Active E Z V j m R h p)
    (w : Enough E Z m R h p) : Active E Z V j m ∅ 0 m := by
  have pe : Proper E := fun e he => proper e (mask he)
  suffices ∀ k : ℕ, ∀ T : Finset ℕ, ∀ d q : ℕ, T.card ≤ k →
      Active E Z V j m T d q → Enough E Z m T d q → Active E Z V j m ∅ 0 m from
    this R.card R h p le_rfl a w
  intro k
  induction k with
  | zero =>
    intro T d q b u y
    obtain ⟨_,c,l,g⟩ := activeBounds u
    have t : T = ∅ := card_eq_zero.mp (by omega)
    subst T
    have ie : inside Z ∅ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨z,s⟩ := mem_filter.mp he
      obtain ⟨x,hx⟩ := proper e z
      exact notMem_empty x (s hx)
    rw [ie,card_empty] at g
    have e : d = 0 := by omega
    have f : q = m := by omega
    rwa [e,f] at u
  | succ k ih =>
    intro T d q b u y
    by_cases ne : T.Nonempty
    · obtain ⟨P,v,c,g⟩ := y
      obtain ⟨A,r,t⟩ := v.covers _ (T.min'_mem ne)
      obtain ⟨cut,z⟩ := peelBlock pe v r t
      have eq : cost P = A.card / 2 + cost (P.erase A) := by
        calc
          _ = cost (insert A (P.erase A)) := by rw [insert_erase r]
          _ = _ := sum_insert (notMem_erase _ _)
      have add := unionCount (A:=A) proper z
      rw [insert_erase r] at add
      have e : Enough E Z m (T \ A) (d-A.card/2) (min m (q+(inside Z A).card)) :=
        ⟨P.erase A,z,by omega,by omega⟩
      obtain ⟨len,alive⟩ := prune mask proper e
      have small := strictTail cut
      exact ih _ _ _ (by omega) (Active.descend u ne
        (mem_filter.mpr ⟨mem_powerset.mpr cut.sub,cut,by omega⟩) len (by omega)) e
    · exact ih T d q (by
        have t : T = ∅ := by simpa [nonempty_iff_ne_empty] using ne
        simp [t]) u y

theorem reversePath (mask : E ⊆ Z) (proper : Proper Z) (a : Active E Z V j m R h p)
    (w : Enough E Z m R h p) : m < separatorCap V E Z (j+1) := by
  induction a with
  | @root R h sub budget _ _ =>
    obtain ⟨P,v,c,g⟩ := w
    refine (separatorIff mask proper).mpr ⟨R,sub,P,v,by omega,?_⟩
    rw [(saturation mask v).2.2]
    unfold outside at g
    omega
  | @descend T d q A _ _ pick _ _ ih =>
    obtain ⟨P,v,c,g⟩ := w
    obtain ⟨_,cut,l⟩ := mem_filter.mp pick
    obtain ⟨f,y⟩ := joinBlock cut v
    apply ih
    refine ⟨insert A P,y,?_,?_⟩
    · rw [cost,sum_insert f]
      unfold cost at c
      omega
    · rw [unionCount proper v]
      omega

theorem terminalIff (mask : E ⊆ Z) (proper : Proper Z) :
    Active E Z V j m ∅ 0 m ↔ m < separatorCap V E Z (j+1) := by
  constructor
  · intro a
    exact reversePath mask proper a ⟨∅,emptyValid (fun e he => proper e (mask he)),
      by simp [cost],by omega⟩
  · intro big
    obtain ⟨R,r,P,v,c,h⟩ := (separatorIff mask proper).mp big
    rw [(saturation mask v).2.2] at h
    have w : Enough E Z m R (cost P) (min m (outside Z R)) :=
      ⟨P,v,rfl,by unfold outside; omega⟩
    obtain ⟨len,live⟩ := prune mask proper w
    exact forwardPath mask proper (Active.root r (by omega) len (by omega)) w

/-- A score relation with at most one entry for each state. Closure rules
    express the checks on proposed scores, without encoding any traversal. -/
abbrev Scores := Finset ℕ → ℕ → ℕ → Prop

structure Closed (E Z : Edges) (V : Finset ℕ) (j m : ℕ) (s : Scores) : Prop where
  bounded : ∀ R h p, s R h p →
    Sparse V j R h ∧ 2*h ≤ R.card ∧ p ≤ m ∧ m ≤ p + (inside Z R).card
  single : ∀ R h p q, s R h p → s R h q → p = q
  beginAt : ∀ R h, R ⊆ V → (V \ R).card + h ≤ j → 2*h ≤ R.card →
    m ≤ outside Z R + (inside Z R).card →
    ∃ p, s R h p ∧ min m (outside Z R) ≤ p
  move : ∀ R h p A, s R h p → ∀ ne : R.Nonempty, A ∈ options E R (R.min' ne) h →
    2*(h-A.card/2) ≤ (R \ A).card →
    m ≤ p + (inside Z A).card + (inside Z (R \ A)).card →
    ∃ q, s (R \ A) (h-A.card/2) q ∧ min m (p + (inside Z A).card) ≤ q

def peakScore (E Z : Edges) (V : Finset ℕ) (j m : ℕ) : Scores :=
  fun R h p => Active E Z V j m R h p ∧ ∀ q, Active E Z V j m R h q → q ≤ p

theorem offer {s : Scores} (c : Closed E Z V j m s) (a : Active E Z V j m R h p) :
    ∃ q, s R h q ∧ p ≤ q := by
  induction a with
  | root sub budget size live => exact c.beginAt _ _ sub budget size live
  | @descend T d u A _ ne pick size live ih =>
    obtain ⟨q,r,w⟩ := ih
    obtain ⟨v,f,l⟩ := c.move T d q A r ne pick size (by omega)
    exact ⟨v,f,by omega⟩

theorem peakExists (a : Active E Z V j m R h p) :
    ∃ q, peakScore E Z V j m R h q ∧ p ≤ q := by
  let L := (range (m+1)).filter (Active E Z V j m R h)
  have mem : ∀ z, Active E Z V j m R h z → z ∈ L :=
    fun z u => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (activeBounds u).2.2.1),u⟩
  obtain ⟨z,u,b⟩ := exists_max_image L id ⟨p,mem p a⟩
  exact ⟨z,⟨(mem_filter.mp u).2,fun q v => b q (mem q v)⟩,b p (mem p a)⟩

theorem peakClosed (E Z : Edges) (V : Finset ℕ) (j m : ℕ) :
    Closed E Z V j m (peakScore E Z V j m) := by
  refine ⟨fun _ _ _ u => activeBounds u.1,?_,?_,?_⟩
  · intro T d u v a b
    exact le_antisymm (b.2 u a.1) (a.2 v b.1)
  · intro T d sub budget size live
    exact peakExists (Active.root sub budget size live)
  · intro T d u A a ne pick size live
    exact peakExists (Active.descend a.1 ne pick size live)

theorem leastScore {s : Scores} (c : Closed E Z V j m s) (a : peakScore E Z V j m R h p) :
    ∃ q, s R h q ∧ p ≤ q := offer c a.1

theorem certificateIff (mask : E ⊆ Z) (proper : Proper Z) :
    (∃ s, Closed E Z V j m s ∧ ∀ p, ¬ s ∅ 0 p) ↔ separatorCap V E Z (j+1) ≤ m := by
  constructor
  · rintro ⟨s,c,no⟩
    apply le_of_not_gt
    intro big
    obtain ⟨q,f,_⟩ := offer c ((terminalIff mask proper).mpr big)
    exact no q f
  · intro upper
    refine ⟨peakScore E Z V j m,peakClosed E Z V j m,?_⟩
    intro p a
    obtain ⟨_,_,l,u⟩ := activeBounds a.1
    have ie : inside Z ∅ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨z,t⟩ := mem_filter.mp he
      obtain ⟨x,hx⟩ := proper e z
      exact notMem_empty x (t hx)
    rw [ie,card_empty] at u
    have eq : p = m := by omega
    exact (not_lt_of_ge upper) ((terminalIff mask proper).mp (eq ▸ a.1))

theorem exclusionIff (mask : E ⊆ Z) (sim : Simple V Z) (tb : Barriers V E Z) :
    (∃ s, Closed E Z V j m s ∧ ∀ p, ¬ s ∅ 0 p) ↔
    ¬ ∃ H, H ⊆ Z ∧ E ⊆ H ∧ (Fill.profile H).ν ≤ j ∧ m ≤ H.card := by
  rw [certificateIff mask (nonemptyEdges sim),← not_lt,matchingIff sim mask tb]
  simp only [Nat.lt_succ_iff]

end
end IntervalCertificates.Acoustic.Capacity.Cut

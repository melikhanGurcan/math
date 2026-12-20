import Init

/- Context pruning for an arbitrary two-output count machine. A completion
   records each possible added payment for each coordinate. A coordinate
   reaches only its own output channel. No finite graph is fixed here. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.ReverseCount

noncomputable section
variable {ι : Type} {k : Nat}
abbrev Costs (ι : Type) := ι → Nat → Prop

/-- Every charge attainable on the remaining input is included. -/
def uses (w : Costs ι) (i : ι) := ∃ b, w i b

def blocked (priced : ι → Prop) (k : Nat) (x : Costs ι) (i : ι) :=
  priced i ∧ ∃ n, x i n ∧ k ≤ n

/-- An overapproximation of possible sets of inputs read by completions
    suffices. A safe set avoids all coordinates causing certain overflow. -/
def retain (contexts : (ι → Prop) → Prop) (priced : ι → Prop) (k : Nat)
    (x : Costs ι) (i : ι) :=
  ∃ s, contexts s ∧ (∀ j, s j → ¬ blocked priced k x j) ∧ s i

def trim (contexts : (ι → Prop) → Prop) (small : ι → Bool)
    (priced : ι → Prop) (k : Nat) (x : Costs ι) : Costs ι := fun i n =>
  (retain contexts priced k x i ∧ x i n) ∨
  (¬ retain contexts priced k x i ∧ small i = true ∧ n = k)

def totals (small : ι → Bool) (x w : Costs ι) (channel : Bool) (n : Nat) :=
  ∃ i a b, small i = channel ∧ x i a ∧ w i b ∧ n = a+b

/-- The result is undefined if any minimal count exceeds k. -/
def gives (small : ι → Bool) (k : Nat) (x w : Costs ι) (out : Bool → Nat → Prop) :=
  (∀ n, out true n → n ≤ k) ∧ totals small x w = out

variable {contexts : (ι → Prop) → Prop} {small : ι → Bool}
  {priced : ι → Prop} {x w : Costs ι}

theorem trim_correct (covered : contexts (uses w))
    (positive : ∀ i b, priced i → w i b → small i = true ∧ 0 < b)
    (out : Bool → Nat → Prop) :
    gives small k (trim contexts small priced k x) w out ↔ gives small k x w out := by
  classical
  by_cases safe : ∀ j, uses w j → ¬ blocked priced k x j
  · have eq : totals small (trim contexts small priced k x) w = totals small x w := by
      funext channel n
      apply propext
      constructor
      · rintro ⟨i,a,b,c,r,t,e⟩
        have h : retain contexts priced k x i := ⟨uses w,covered,safe,b,t⟩
        exact ⟨i,a,b,c,(r.resolve_right fun f => f.1 h).2,t,e⟩
      · rintro ⟨i,a,b,c,r,t,e⟩
        exact ⟨i,a,b,c,Or.inl ⟨⟨uses w,covered,safe,b,t⟩,r⟩,t,e⟩
    unfold gives
    rw [eq]
  · obtain ⟨j,fail⟩ := Classical.not_forall.mp safe
    have live : uses w j := Classical.byContradiction fun h => fail fun u => False.elim (h u)
    have bad : blocked priced k x j := Classical.byContradiction fun h => fail fun _ => h
    obtain ⟨b,t⟩ := live
    obtain ⟨c,hb⟩ := positive j b bad.1 t
    have erased : ¬ retain contexts priced k x j := by
      rintro ⟨s,_,e,r⟩
      exact e j r bad
    constructor
    · rintro ⟨cap,rfl⟩
      have h := cap (k+b) ⟨j,k,b,c,Or.inr ⟨erased,c,rfl⟩,t,rfl⟩
      exact False.elim (Nat.not_lt_of_le h (Nat.lt_add_of_pos_right hb))
    · rintro ⟨cap,rfl⟩
      obtain ⟨a,ha,le⟩ := bad.2
      have h := cap (a+b) ⟨j,a,b,c,ha,t,rfl⟩
      exact False.elim (Nat.not_lt_of_le h (Nat.lt_of_le_of_lt le (Nat.lt_add_of_pos_right hb)))

end
end IntervalCertificates.Pentagons.Projection.Joint.ReverseCount

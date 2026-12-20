import IntervalCertificates.GroupMask

/- A finite branch search for the largest safe labelled family. -/
namespace IntervalCertificates.Acoustic.Capacity.Mask
open Finset Isolated Fill
noncomputable section
open scoped Classical

abbrev Priority := Finset ℕ → ℕ

/-- Branch e excludes e and installs every earlier optional edge of W.
    Equal priorities are allowed when uniqueness is unnecessary. -/
def forceBefore (r : Priority) (A W : Edges) (e : Finset ℕ) : Edges :=
  A ∪ (W \ A).filter fun f => r f < r e

variable {A H U W : Edges} {N s D F q m k g M : ℕ} {K : ℕ → Prop}
variable {e f : Finset ℕ}

theorem preserve (r : Priority) (A W : Edges) (e : Finset ℕ) :
    A ⊆ forceBefore r A W e := fun _ h => mem_union_left _ h

theorem child (r : Priority) (sub : A ⊆ U) (small : W ⊆ U) (he : e ∈ W \ A) :
    forceBefore r A W e ⊆ U.erase e := by
  intro f h
  rcases mem_union.mp h with i | j
  · exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp he).2 (eq ▸ i), sub i⟩
  obtain ⟨a,b⟩ := mem_filter.mp j
  exact mem_erase.mpr ⟨fun eq => (ne_of_lt b) (congrArg r eq),small (mem_sdiff.mp a).1⟩

theorem firstMiss (r : Priority) (bad : ¬ Safe N s D F K W)
    (keep : A ⊆ H) (sub : H ⊆ U) (ok : Safe N s D F K H) :
    ∃ e ∈ W \ A, forceBefore r A W e ⊆ H ∧ H ⊆ U.erase e := by
  obtain ⟨x,hx,out⟩ := missing bad keep ok
  obtain ⟨e,mem,least⟩ := exists_min_image ((W \ A) \ H) r ⟨x,mem_sdiff.mpr ⟨hx,out⟩⟩
  obtain ⟨he,absent⟩ := mem_sdiff.mp mem
  refine ⟨e,he,?_,fun f hf => mem_erase.mpr ⟨fun eq => absent (eq ▸ hf),sub hf⟩⟩
  intro f hf
  rcases mem_union.mp hf with ha | earlier
  · exact keep ha
  obtain ⟨hm,lt⟩ := mem_filter.mp earlier
  by_contra h
  exact (not_lt_of_ge (least f (mem_sdiff.mpr ⟨hm,h⟩))) lt

/-- An injective priority assigns each feasible extension to exactly one child. -/
theorem partition (r : Priority) (inj : Set.InjOn r ↑(W \ A))
    (bad : ¬ Safe N s D F K W) (keep : A ⊆ H) (sub : H ⊆ U)
    (ok : Safe N s D F K H) :
    ∃! e, e ∈ W \ A ∧ forceBefore r A W e ⊆ H ∧ H ⊆ U.erase e := by
  obtain ⟨e,h,fix,miss⟩ := firstMiss r bad keep sub ok
  refine ⟨e,⟨h,fix,miss⟩,?_⟩
  rintro f ⟨j,u,v⟩
  apply inj j h
  rcases lt_trichotomy (r f) (r e) with a | a | a
  · have has : f ∈ H := fix (mem_union_right _ (mem_filter.mpr ⟨j,a⟩))
    exact False.elim (notMem_erase f U (v has))
  · exact a
  have has : e ∈ H := u (mem_union_right _ (mem_filter.mpr ⟨h,a⟩))
  exact False.elim (notMem_erase e U (miss has))

theorem boundIff :
    Fill.ceiling N s D F K A U ≤ m ↔
    ∀ H, A ⊆ H → H ⊆ U → Safe N s D F K H → H.card ≤ m := by
  constructor
  · exact fun ub _ keep sub ok => (ceilingBound keep sub ok).trans ub
  intro h
  apply Finset.sup_le
  intro T ht
  obtain ⟨p,a,b⟩ := mem_filter.mp ht
  exact h T a (mem_powerset.mp p) b

theorem maskBound : Fill.ceiling N s D F K A U ≤ U.card :=
  boundIff.mpr fun _ _ sub _ => card_le_card sub

theorem full (sub : A ⊆ U) (ok : Safe N s D F K U) :
    Fill.ceiling N s D F K A U = U.card :=
  le_antisymm maskBound (ceilingBound sub (Subset.refl _) ok)

/-- Exact recurrence. An empty set of children has supremum zero,
    including when all edges of the obstruction are compulsory. -/
theorem split (r : Priority) (bad : ¬ Safe N s D F K W) :
    Fill.ceiling N s D F K A U =
      (W \ A).sup (fun e => Fill.ceiling N s D F K (forceBefore r A W e) (U.erase e)) := by
  apply le_antisymm
  · apply boundIff.mpr
    intro H keep sub ok
    obtain ⟨e,h,a,b⟩ := firstMiss r bad keep sub ok
    exact (ceilingBound a b ok).trans (le_sup
      (f := fun f => Fill.ceiling N s D F K (forceBefore r A W f) (U.erase f)) h)
  apply Finset.sup_le
  intro e _
  apply boundIff.mpr
  intro H keep sub ok
  exact ceilingBound ((preserve r A W e).trans keep) (sub.trans (erase_subset _ _)) ok

/-- A policy can depend on the installed and currently available edges.
    It only needs a conflicting subset on nodes where the permitted graph violates the target. -/
structure Policy (N s D F : ℕ) (K : ℕ → Prop) where
  pick : Edges → Edges → Edges
  rank : Edges → Edges → Priority
  valid : ∀ A U, A ⊆ U → ¬ Safe N s D F K U →
    pick A U ⊆ U ∧ ¬ Safe N s D F K (pick A U)

/-- At the depth limit the caller supplies a lower or upper estimate.
    Any such estimate is immaterial once depth exceeds the number of
    optional edges. The search does not call the powerset definition. -/
def search (p : Policy N s D F K) (stop : Edges → Edges → ℕ) :
    ℕ → Edges → Edges → ℕ :=
  Nat.rec (motive := fun _ => Edges → Edges → ℕ) stop fun _ next A U =>
    if Safe N s D F K U then U.card else
    let W := p.pick A U
    (W \ A).sup fun e =>
      next (forceBefore (p.rank A U) A W e) (U.erase e)

theorem solveExact (p : Policy N s D F K) (stop : Edges → Edges → ℕ)
    (sub : A ⊆ U) (depth : U.card - A.card < k) :
    search p stop k A U = Fill.ceiling N s D F K A U := by
  induction k generalizing A U with
  | zero => omega
  | succ k ih =>
    dsimp only [search]
    by_cases ok : Safe N s D F K U
    · rw [if_pos ok,full sub ok]
    obtain ⟨small,bad⟩ := p.valid A U sub ok
    rw [if_neg ok,split (p.rank A U) bad]
    apply sup_congr rfl
    intro e he
    apply ih (child _ sub small he)
    have upper := card_erase_of_mem (small (mem_sdiff.mp he).1)
    have lower := card_le_card (preserve (p.rank A U) A (p.pick A U) e)
    have strict : A.card < U.card :=
      card_lt_card ⟨sub,fun ba => (mem_sdiff.mp he).2 (ba (small (mem_sdiff.mp he).1))⟩
    omega

/-- For short runs, replacing unresolved leaves by zero and by the remaining
    mask size encloses the exact result. Equality certifies early termination. -/
theorem enclose (p : Policy N s D F K) (k : ℕ) (sub : A ⊆ U) :
    search p (fun _ _ => 0) k A U ≤ Fill.ceiling N s D F K A U ∧
    Fill.ceiling N s D F K A U ≤ search p (fun _ T => T.card) k A U := by
  induction k generalizing A U with
  | zero => exact ⟨Nat.zero_le _,maskBound⟩
  | succ k ih =>
    dsimp only [search]
    by_cases ok : Safe N s D F K U
    · simp only [if_pos ok,full sub ok,le_refl,and_self]
    obtain ⟨small,bad⟩ := p.valid A U sub ok
    rw [if_neg ok,if_neg ok,split (p.rank A U) bad]
    exact ⟨sup_mono_fun (fun e he => (ih (child (p.rank A U) sub small he)).1),
      sup_mono_fun (fun e he => (ih (child (p.rank A U) sub small he)).2)⟩

/-- A total default policy. More selective conflicts and priorities can
    replace it without changing the result of a full-depth search. -/
def fallback (N s D F : ℕ) (K : ℕ → Prop) : Policy N s D F K :=
  ⟨fun _ U => U,fun _ _ _ => 0,fun _ _ _ bad => ⟨Subset.refl _,bad⟩⟩

def solve (p : Policy N s D F K) (A U : Edges) : ℕ :=
  search p (fun _ _ => 0) (U.card - A.card + 1) A U

variable {E Z : ℕ → Edges}

/-- The result is the original acoustic extension predicate at the
    proposed total, with compulsory feasibility tested separately. -/
theorem globalExact (p : Policy N s D F K)
    (mask : ∀ i < g, E i ⊆ Z i)
    (size : (∑ i ∈ range g, (E i).card) = M)
    (base : ∀ q, Counts g N M D F (profile ∘ E) q ↔ K q) (more : M ≤ s) :
    Extend g N s D F K E Z ↔ (∀ i < g, Safe N s D F K (E i)) ∧
      s ≤ ∑ i ∈ range g, solve p (E i) (Z i) := by
  rw [Fill.criterion mask size base more]
  have eq : (∑ i ∈ range g, solve p (E i) (Z i)) =
      ∑ i ∈ range g, Fill.ceiling N s D F K (E i) (Z i) :=
    sum_congr rfl fun i hi => solveExact p _ (mask i (mem_range.mp hi)) (Nat.lt_succ_self _)
  rw [eq]

end
end IntervalCertificates.Acoustic.Capacity.Mask

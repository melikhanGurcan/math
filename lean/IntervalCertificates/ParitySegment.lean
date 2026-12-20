import IntervalCertificates.ParityResidual

/- Inside every nonempty balanced selection with a strictly increasing
potential there is a balanced segment of relative rank one. -/
namespace IntervalCertificates.PathParity
open Finset
open scoped Classical
noncomputable section

variable {V E : Type} {g : Network V E} {A B X F : Finset E} {I : Finset V} {s t v : V}

variable {R : Type} [LinearOrder R] {p : V → R} {e : E}

def Rising (g : Network V E) (F : Finset E) (p : V → R) :=
  ∀ e ∈ F, p (g.src e) < p (g.dst e)

theorem startEdge (h : Rising g F p) (b : Balanced g I F) (m : F.Nonempty) :
    ∃ e ∈ F, g.src e ∉ I := by
  obtain ⟨e,u,lo⟩ := exists_min_image F (fun i => p (g.src i)) m
  refine ⟨e,u,fun i => ?_⟩
  obtain ⟨f,r,z⟩ := (b _ i).mpr ⟨e,u,rfl⟩
  have t := h f r
  rw [z] at t
  exact (not_le_of_gt t) (lo f r)

theorem risingLive (h : Rising g F p) (b : Balanced g I F) (m : F.Nonempty) :
    Live g F I := by
  intro P
  let D := F.filter fun i => g.src i ∈ I → ¬ P (g.src i)
  obtain ⟨e,u,z⟩ := startEdge h b m
  have d : D.Nonempty := ⟨e,mem_filter.mpr ⟨u,fun i => (z i).elim⟩⟩
  obtain ⟨a,l,hi⟩ := exists_max_image D (fun i => p (g.src i)) d
  obtain ⟨s,v⟩ := mem_filter.mp l
  refine ⟨a,s,v,?_⟩
  intro i
  by_contra no
  obtain ⟨f,r,t⟩ := (b _ i).mp ⟨a,s,rfl⟩
  have y : f ∈ D := mem_filter.mpr ⟨r,fun _ => t.symm ▸ no⟩
  have g' := hi f y
  rw [t] at g'
  exact (not_le_of_gt (h a s)) g'

structure Segment (g : Network V E) (I : Finset V) (p : V → R) (e : E)
    (X : Finset E) : Prop where
  first : e ∈ X
  order : ∀ f ∈ X, p (g.src e) ≤ p (g.src f)
  size : X.card = (touched g I X).card + 1
  balance : ∀ v ∈ I, v ≠ g.src e → (Incident g.dst X v ↔ Incident g.src X v)

theorem attach {f : E} (h : Rising g F p) (sub : X ⊆ F) (m : e ∈ F)
    (i : g.dst e ∈ I) (j : g.src f = g.dst e) (r : Segment g I p f X) :
    Segment g I p e (insert e X) := by
  have up (a : E) (l : a ∈ X) : p (g.dst e) ≤ p (g.src a) := j ▸ r.order a l
  have z : e ∉ X := fun l => (not_le_of_gt (h e m)) (up e l)
  have no : g.dst e ∉ touched g I X := by
    intro k
    obtain ⟨a,l,t⟩ := (mem_filter.mp k).2
    have w := lt_of_le_of_lt (up a l) (h a (sub l))
    rw [t] at w
    exact (lt_irrefl _ w)
  have top (a : E → V) (v : V) :
      Incident a (insert e X) v ↔ a e = v ∨ Incident a X v := by
    simp only [Incident,exists_mem_insert]
  have add : touched g I (insert e X) = insert (g.dst e) (touched g I X) := by
    ext v
    simp only [touched,mem_filter,top,mem_insert]
    by_cases t : g.dst e = v
    · subst v; simp [i]
    simp [t,Ne.symm t]
  refine ⟨mem_insert_self ..,?_,?_,?_⟩
  · intro a l
    rcases mem_insert.mp l with rfl|l
    · exact le_rfl
    exact (h e m).le.trans (up a l)
  · rw [add,card_insert_of_notMem z,card_insert_of_notMem no,r.size]
  intro v k t
  rw [top,top,or_iff_right (Ne.symm t)]
  by_cases a : g.dst e = v
  · exact iff_of_true (.inl a) ⟨f,r.first,j.trans a⟩
  rw [or_iff_right a]
  exact r.balance v k (by rw [j];exact Ne.symm a)

theorem segmentExists (h : Rising g F p) (b : Balanced g I F) :
    ∀ e ∈ F, ∃ X ⊆ F, Segment g I p e X := by
  intro e m
  by_contra bad
  let D := F.filter fun i => ¬ ∃ X ⊆ F, Segment g I p i X
  have d : D.Nonempty := ⟨e,mem_filter.mpr ⟨m,bad⟩⟩
  obtain ⟨a,l,hi⟩ := exists_max_image D (fun i => p (g.src i)) d
  obtain ⟨s,v⟩ := mem_filter.mp l
  apply v
  by_cases i : g.dst a ∈ I
  · obtain ⟨f,r,t⟩ := (b _ i).mp ⟨a,s,rfl⟩
    have y : ∃ X ⊆ F, Segment g I p f X := by
      by_contra z
      have w := hi f (mem_filter.mpr ⟨r,z⟩)
      rw [t] at w
      exact (not_le_of_gt (h a s)) w
    obtain ⟨X,sub,x⟩ := y
    exact ⟨_,insert_subset s sub,attach h sub s i t x⟩
  have empty : touched g I {a} = ∅ := by
    ext u
    simp only [touched,mem_filter,Incident,mem_singleton,exists_eq_left,notMem_empty,iff_false]
    exact fun ⟨k,t⟩ => i (t.symm ▸ k)
  refine ⟨{a},singleton_subset_iff.mpr s,mem_singleton_self _,?_,by simp [empty],?_⟩
  · intro r t
    rw [mem_singleton.mp t]
  intro u k t
  have w : g.dst a ≠ u := fun z => i (z.symm ▸ k)
  simp [Incident,w,Ne.symm t]

theorem unitStep (h : Rising g F p) (b : Balanced g I F) (m : F.Nonempty) :
    ∃ X ⊆ F, X.Nonempty ∧ Balanced g I X ∧ rank g I X = 1 := by
  obtain ⟨e,u,z⟩ := startEdge h b m
  obtain ⟨X,sub,a⟩ := segmentExists h b e u
  refine ⟨X,sub,⟨e,a.first⟩,fun v i => a.balance v i (fun t => z (t ▸ i)),?_⟩
  rw [rank,a.size,Nat.add_sub_cancel_left]

end
end IntervalCertificates.PathParity

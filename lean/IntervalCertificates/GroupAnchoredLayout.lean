import IntervalCertificates.GroupAnchored

namespace IntervalCertificates.Acoustic.Capacity.Anchored
open Finset Isolated Budget
noncomputable section

variable {I J : Type} {n N g R : ℕ}

/-- The last R slots were reserved before fixing the timing grid. -/
def Reserved (s : Schedule I n N (g+R)) := ∀ i, (s.tag i).val < g

/-- No change to old labels, times, perturbations, positions, walls or
    tags. Every additional site has to occupy a reserved slot. -/
structure Extension (s : Schedule I n N (g+R))
    (z : Schedule (I ⊕ J) n N (g+R)) : Prop where
  times : z.t = s.t
  shifts : z.shift = s.shift
  walls : z.wall = s.wall
  pos : ∀ i, z.pos (.inl i) = s.pos i
  first : ∀ i, z.first (.inl i) = s.first i
  last : ∀ i, z.last (.inl i) = s.last i
  tag : ∀ i, z.tag (.inl i) = s.tag i
  fresh : ∀ i, g ≤ (z.tag (.inr i)).val

variable [Fintype I] [Fintype J]

/-- Every graph statistic is invariant under relabelling the sites of
    a slot by an injection onto the new slot's sites. -/
theorem sameSlot [DecidableEq J] {u v : ℕ} {a : Room I (Fin N) (Fin u)}
    {b : Room J (Fin N) (Fin v)} {i : Fin u} {j : Fin v}
    (f : I → J) (inj : Function.Injective f)
    (eq : (band a i).image f = band b j) (keep : ∀ l, Budget.edge b (f l) = Budget.edge a l) :
    statistics a i = statistics b j := by
  classical
  have labels (S : Finset I) :
      (S.image f).biUnion (Budget.edge b) = S.biUnion (Budget.edge a) := by
    ext l
    simp [mem_biUnion,keep]
  have pk (S : Finset I) : Packed (Budget.edge b) (S.image f) ↔ Packed (Budget.edge a) S := by
    unfold Packed
    rw [labels,card_image_of_injective _ inj]
  have x := maxMatching a i
  have y := maxMatching b j
  rw [← eq] at y
  have e : (matching a i).card = (matching b j).card := by
    apply le_antisymm
    · have := y.2.2 _ (image_mono _ x.1) ((pk _).mpr x.2.1)
      rwa [card_image_of_injective _ inj] at this
    let T := (band a i).filter fun l => f l ∈ matching b j
    have h : T.image f = matching b j := by
      ext l
      constructor
      · intro p
        obtain ⟨k,a',rfl⟩ := mem_image.mp p
        exact (mem_filter.mp a').2
      intro p
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (y.1 p)
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,p⟩,rfl⟩
    have := x.2.2 T (filter_subset _ _) ((pk T).mp (h.symm ▸ y.2.1))
    rwa [← h,card_image_of_injective _ inj]
  unfold statistics
  rw [← eq,labels,card_image_of_injective _ inj,e]

variable {s : Schedule I n N (g+R)} {z : Schedule (I ⊕ J) n N (g+R)}

theorem Extension.old (e : Extension s z) (j : Fin (g+R)) (hj : j.val < g) :
    statistics s.room j = statistics z.room j := by
  classical
  apply sameSlot Sum.inl Sum.inl_injective
  · ext l
    cases l with
    | inl l => simp [band,Schedule.room,e.tag]
    | inr l =>
      have ne : z.tag (.inr l) ≠ j := fun h => by
        have := e.fresh l
        rw [h] at this
        omega
      simp [band,Schedule.room,ne]
  intro l
  unfold Budget.edge
  simp [Schedule.room,e.first,e.last]

def slot (g : ℕ) (i : Fin R) : Fin (g+R) := ⟨g+i.val,by omega⟩

theorem Extension.more (e : Extension s z) (a : Reserved s) :
    (∑ j : Fin R, (statistics z.room (slot g j)).m) = Fintype.card J := by
  classical
  let tag (l : J) : Fin R := ⟨(z.tag (.inr l)).val - g,by have := e.fresh l; omega⟩
  have eq (j : Fin R) : ((univ.filter fun l => tag l = j).image Sum.inr) = band z.room (slot g j) := by
    ext l
    cases l with
    | inl l =>
      have ne : s.tag l ≠ slot g j := by
        intro h
        have := a l
        rw [h] at this
        unfold slot at this
        dsimp at this
        omega
      simp [band,Schedule.room,e.tag,ne]
    | inr l =>
      have iff : tag l = j ↔ z.tag (.inr l) = slot g j := by
        have := e.fresh l
        simp only [Fin.ext_iff,tag,slot]
        omega
      simp [band,Schedule.room,iff]
  change (∑ j : Fin R, (band z.room (slot g j)).card) = _
  simp_rw [← eq,card_image_of_injective _ Sum.inr_injective]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

/-- Build new sites from a graph schedule on R indices. Only its tags and
    endpoints are used. The combined schedule uses the original times. -/
def addSites (s : Schedule I n N (g+R)) (a : Reserved s) (b : Schedule J n N R) :
    Schedule (I ⊕ J) n N (g+R) where
  hn := s.hn
  hN := s.hN
  hg := s.hg
  t := s.t
  first := Sum.elim s.first b.first
  last := Sum.elim s.last b.last
  order := by rintro (i|j); exact s.order i; exact b.order j
  ordinary := by rintro (i|j); exact s.ordinary i; exact b.ordinary j
  tag := Sum.elim s.tag (fun i => slot g (b.tag i))
  simple := by
    rintro (i|i) (j|j) h u v
    · exact congrArg Sum.inl (s.simple i j h u v)
    · have := a i
      change s.tag i = slot g (b.tag j) at h
      rw [h] at this
      simp [slot] at this
    · have := a j
      change slot g (b.tag i) = s.tag j at h
      rw [← h] at this
      simp [slot] at this
    · change slot g (b.tag i) = slot g (b.tag j) at h
      exact congrArg Sum.inr (b.simple i j (by simpa [slot,Fin.ext_iff] using h) u v)
  shift := s.shift
  small := s.small
  gap := s.gap
  distinct := s.distinct
  late := s.late

omit [Fintype I] [Fintype J] in
theorem retained (a : Reserved s) (b : Schedule J n N R) :
    Extension s (addSites s a b) :=
  ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun i => Nat.le_add_right g (b.tag i).val⟩

theorem installed (a : Reserved s) (b : Schedule J n N R) (j : Fin R) :
    statistics b.room j = statistics (addSites s a b).room (slot g j) := by
  classical
  apply sameSlot Sum.inr Sum.inr_injective
  · ext l
    cases l with
    | inl l =>
      have ne : s.tag l ≠ slot g j := by
        intro h
        have := a l
        rw [h] at this
        simp [slot] at this
      simp [band,Schedule.room,addSites,ne]
    | inr l => simp [band,Schedule.room,addSites,slot,Fin.ext_iff]
  exact fun _ => rfl

end
end IntervalCertificates.Acoustic.Capacity.Anchored

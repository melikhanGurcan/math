import IntervalCertificates.GroupAnchoredCost

namespace IntervalCertificates.Acoustic.Capacity.Anchored
open Finset Isolated Budget
noncomputable section

variable {n N M g R h r : ℕ} {x m : ℕ → ℕ} {d f : Bool → ℕ}
    {sh : Bool → Fin N → ℝ}

/-- The first schedule is now a design variable. Once chosen it must
    be kept intact at the second stage, including its grid and shifts. -/
def Staged (n N M g R h : ℕ) (d f : Bool → ℕ) (K : ℕ → Prop)
    (sh : Bool → Fin N → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (s : Schedule I n N (g+R)),
    Fintype.card I = M ∧ Reserved s ∧ s.shift = sh ∧
      (∀ q, Budget.Feasible s.room d f q ↔ K q) ∧ Possible s d f h K

theorem slotCount {I : Type} [Fintype I] {s : Schedule I n N (g+R)} (a : Reserved s) :
    (∑ j : Fin g, (statistics s.room (Fin.castAdd R j)).m) = Fintype.card I := by
  let tag (i : I) : Fin g := ⟨(s.tag i).val,a i⟩
  have eq (j : Fin g) : band s.room (Fin.castAdd R j) = univ.filter fun i => tag i = j := by
    ext l
    simp [band,Schedule.room,tag,Fin.ext_iff]
  change (∑ j : Fin g, (band s.room (Fin.castAdd R j)).card) = _
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

/-- Exact physical two-stage design criterion, including all perturbations
    allowed by the schedule and an arbitrary split into old and new slots. -/
theorem stages (sn : n ≤ N) (small : ∀ y i, |sh y i| < 1)
    (t : Target (N-cap f-cap d) r x m) (p : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (hp : 0 < h)
    (sz : ∀ i < r, cap d+m i ≤ M) (mass : (∑ i ∈ range r, m i) ≤ M) :
    let U := spare n (N-cap f-cap d) (N-cap f-(M+h)-1)
    Staged n N M g R h d f (Desired r (cap d) x m) sh ↔
      r+rounded (M-∑ i ∈ range r, m i) U ≤ g ∧ rounded h U ≤ R := by
  intro U
  have u : 0 < U := by unfold U spare; omega
  have rc : rounded h U ≤ R ↔ h ≤ R*U := by
    have l := Capacity.ceiling (M:=h) (R:=0) (r:=0) (g:=R) u
    simpa [rounded] using l
  rw [rc,← plan t sz p hn hp mass]
  constructor
  · rintro ⟨I,ft,de,s,size,a,_,init,ok⟩
    obtain ⟨clean,free⟩ := (Anchored.exact a size init t p hn hp).mp ok
    let b (i : ℕ) := if hi : i < g then
      statistics s.room (Fin.castAdd R ⟨i,hi⟩) else ⟨0,0,0⟩
    refine ⟨⟨b,?_,?_,?_⟩,free⟩
    · intro i hi
      simp only [b,dif_pos hi]
      exact s.graphOf _
    · rw [← Fin.sum_univ_eq_sum_range]
      simp only [b,dif_pos (Fin.isLt _)]
      exact (slotCount a).trans size
    intro q
    rw [← init,original a p size]
    constructor
    · rintro ⟨i,hi,fit⟩
      simp only [b,dif_pos hi] at fit
      let j := Fin.castAdd R (⟨i,hi⟩ : Fin g)
      exact ⟨j,hi,(stableIff (s.graphOf j)).mp (clean j hi) q fit⟩
    rintro ⟨j,hj,fit⟩
    refine ⟨j.val,hj,?_⟩
    have id : Fin.castAdd R (⟨j.val,hj⟩ : Fin g) = j := rfl
    rw [show b j.val = statistics s.room j by simp only [b,dif_pos hj,id]]
    rw [interval] at fit ⊢
    omega
  rintro ⟨⟨a,graphs,total,eq⟩,free⟩
  obtain ⟨empty,eg,em,_⟩ := Construction.shortFamily (t:=0) (Nat.zero_le n)
    (Nat.zero_le (pairs 0))
  let b (i : ℕ) := if i < g then a i else empty
  have allG (i : ℕ) (_ : i < g+R) : Graph n (b i) := by
    unfold b
    split
    next hi => exact graphs i hi
    exact eg
  have grp : 0 < g+R := by
    by_contra no
    rw [show R = 0 by omega,zero_mul] at free
    omega
  obtain ⟨s,noise,st⟩ := install (p.trans hn) sn grp allG sh small
  have size : Fintype.card (Site (g+R) b) = M := by
    have fst : (∑ i ∈ range g, (b i).m) = M :=
      (sum_congr rfl fun i hi => by simp [b,mem_range.mp hi] :
        (∑ i ∈ range g, (b i).m) = ∑ i ∈ range g, (a i).m).trans total
    rw [siteTotal,sum_range_add,fst]
    simp [b,em]
  have old : Reserved s := by
    intro i
    by_contra ne
    have count := congrArg Isolated.Group.m (st (s.tag i))
    simp only [b,if_neg ne,em] at count
    have hit : i ∈ band s.room (s.tag i) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨i,hit⟩)) count
  have same (j : Fin (g+R)) (hj : j.val < g) : statistics s.room j = a j.val := by
    simp only [st,b,if_pos hj]
  have init (q : ℕ) : Budget.Feasible s.room d f q ↔ Desired r (cap d) x m q := by
    rw [original old p size]
    constructor
    · rintro ⟨j,hj,fit⟩
      rw [same j hj] at fit
      refine (eq _).mp ⟨_,hj,?_⟩
      rw [interval] at fit ⊢
      omega
    intro e
    obtain ⟨i,hi,fit⟩ := (eq _).mpr e
    obtain ⟨l,hl,_,upper⟩ := e
    let j : Fin (g+R) := ⟨i,by omega⟩
    refine ⟨j,hi,?_⟩
    rw [same j hi]
    exact interval.mpr ⟨(interval.mp fit).1,(interval.mp fit).2.1,
      upper.trans (sz l hl),(interval.mp fit).2.2.2⟩
  refine ⟨Site (g+R) b,inferInstance,inferInstance,s,size,old,noise,init,
    (Anchored.exact old size init t p hn hp).mpr ⟨?_,free⟩⟩
  intro j hj
  rw [same j hj,stableIff (graphs _ hj)]
  intro q fit
  obtain ⟨l,hl,_,upper⟩ := (eq q).mp ⟨_,hj,fit⟩
  exact interval.mpr ⟨(interval.mp fit).1,(interval.mp fit).2.1,
    upper.trans (sz l hl),(interval.mp fit).2.2.2⟩

end
end IntervalCertificates.Acoustic.Capacity.Anchored

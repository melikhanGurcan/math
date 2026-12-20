import IntervalCertificates.GroupAnchoredLayout

namespace IntervalCertificates.Acoustic.Capacity.Anchored
open Finset Isolated Budget
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] {n N g R h M r : ℕ}
    {d f : Bool → ℕ} {x m : ℕ → ℕ} {s : Schedule I n N (g+R)} {K : ℕ → Prop}

/-- Existence of an extension of the given physical layout, using only
    reserved slots. Its new sites are indexed by any finite type J. -/
def Possible (s : Schedule I n N (g+R)) (d f : Bool → ℕ) (h : ℕ) (K : ℕ → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (z : Schedule (I ⊕ J) n N (g+R)),
    Fintype.card J = h ∧ Extension s z ∧ ∀ q, Budget.Feasible z.room d f q ↔ K q

theorem original (a : Reserved s) (p : 2 ≤ N-cap f-cap d)
    (size : Fintype.card I = M) (q : ℕ) :
    Budget.Feasible s.room d f q ↔
    ∃ j : Fin (g+R), j.val < g ∧ Fits N M (cap d) (cap f) (statistics s.room j) q := by
  rw [s.exactCounts,size]
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,?_,hj⟩
    by_contra bad
    have b : band s.room j = ∅ := by
      ext i
      have ne : s.tag i ≠ j := by
        intro eq
        have := a i
        rw [eq] at this
        omega
      simp [band,Schedule.room,ne]
    simp only [b,biUnion_empty,card_empty] at hj
    unfold Admitted at hj
    dsimp at hj
    omega
  rintro ⟨j,_,h⟩
  exact ⟨j,h⟩

/-- The criterion applies to any already installed schedule with the
    stated separation and empty slots. No initial optimality is required. -/
theorem exact (a : Reserved s) (size : Fintype.card I = M)
    (init : ∀ q, Budget.Feasible s.room d f q ↔ Desired r (cap d) x m q)
    (t : Target (N-cap f-cap d) r x m) (p : 2 ≤ N-cap f-cap d)
    (hn : N-cap f-cap d ≤ n) (hp : 0 < h) :
    Possible s d f h (Desired r (cap d) x m) ↔
    (∀ j : Fin (g+R), j.val < g →
      Stable N M (cap d) (cap f) h (statistics s.room j)) ∧
    h ≤ R * spare n (N-cap f-cap d) (N-cap f-(M+h)-1) := by
  have orig (q : ℕ) := (original a p size q).symm.trans (init q)
  have sz (i : ℕ) (hi : i < r) : cap d + m i ≤ M := by
    obtain ⟨j,_,fit⟩ := (orig _).mpr ((endsDesired t (cap d)).1 i hi).1
    exact (interval.mp fit).2.2.1
  rw [← fillIff t sz p hn hp]
  constructor
  · rintro ⟨J,ft,de,z,count,e,ok⟩
    have fin (q : ℕ) := ok q
    simp_rw [Schedule.exactCounts,Fintype.card_sum,size,count] at fin
    constructor
    · intro j hj
      rw [stableIff (s.graphOf _)]
      intro q fit
      have new := fit
      rw [e.old j hj] at new
      obtain ⟨i,hi,_,upper⟩ := (fin q).mp ⟨j,new⟩
      exact interval.mpr ⟨(interval.mp fit).1,(interval.mp fit).2.1,
        upper.trans (sz i hi),(interval.mp fit).2.2.2⟩
    let b (i : ℕ) := if l : i < R then statistics z.room (slot g ⟨i,l⟩) else ⟨0,0,0⟩
    refine ⟨b,?_,?_,?_⟩
    · intro i hi
      simp only [b,dif_pos hi]
      exact z.graphOf _
    · rw [← Fin.sum_univ_eq_sum_range]
      simp only [b,dif_pos (Fin.isLt _)]
      exact (e.more a).trans count
    intro i hi q hq
    simp only [b,dif_pos hi] at hq
    exact (fin q).mp ⟨_,hq⟩
  rintro ⟨clean,b,graphs,total,ok⟩
  have rp : 0 < R := by
    by_contra bad
    rw [show R = 0 by omega] at total
    simp at total
    omega
  obtain ⟨u,_,st⟩ := install s.hn s.hN rp graphs s.shift s.small
  have count := (siteTotal b R).trans total
  let z := addSites s a u
  have e := retained a u
  refine ⟨Site R b,inferInstance,inferInstance,z,count,e,fun q => ?_⟩
  rw [z.exactCounts,Fintype.card_sum,size,count]
  change (∃ j, Fits N (M+h) (cap d) (cap f) (statistics z.room j) q) ↔ _
  constructor
  · rintro ⟨j,hj⟩
    by_cases low : j.val < g
    · rw [← e.old j low] at hj
      exact (orig q).mp ⟨j,low,(stableIff (s.graphOf j)).mp (clean j low) q hj⟩
    let i : Fin R := ⟨j.val-g,by omega⟩
    have eq : slot g i = j := Fin.ext (by simp only [slot,i]; omega)
    rw [← eq,← installed a u i,st] at hj
    exact ok _ i.isLt q hj
  intro hq
  obtain ⟨j,hj,w⟩ := (orig q).mpr hq
  refine ⟨j,?_⟩
  rw [← e.old j hj,interval]
  rw [interval] at w
  omega

end
end IntervalCertificates.Acoustic.Capacity.Anchored

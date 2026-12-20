import IntervalCertificates.GroupAnchoredSchedule

namespace IntervalCertificates.Acoustic.Capacity.Anchored
open Finset Isolated Budget

variable {n N M D F r g R h : ℕ} {x m : ℕ → ℕ}

/-- M sites in the old slots. Test these same slots with the future cap,
    allowing the extra h sites to supply single hits. -/
def Prepared (n N M D F g h : ℕ) (K : ℕ → Prop) : Prop :=
  ∃ a : ℕ → Group, (∀ i < g, Graph n (a i)) ∧
    (∑ i ∈ range g, (a i).m) = M ∧
    ∀ q, Counts g N (M+h) D F a q ↔ K q

/-- Capacity left after choosing one group per run. The future cap
    always exceeds every right endpoint. -/
theorem pay (t : Target (N-F-D) r x m) (sz : ∀ i < r, D+m i ≤ M)
    (pos : 2 ≤ N-F-D) (hn : N-F-D ≤ n) (hp : 0 < h)
    (ok : Prepared n N M D F g h (Desired r D x m)) :
    r ≤ g ∧ M ≤ (∑ i ∈ range r, m i) + (g-r)*spare n (N-F-D) (N-F-(M+h)-1) := by
  obtain ⟨a,graphs,total,eq⟩ := ok
  have ends := endsDesired t D
  rw [← show Counts g N (M+h) D F a = Desired r D x m from
    funext fun q => propext (eq q)] at ends
  have chooseOne (i : ℕ) : ∃ j, i < r → j < g ∧ (a j).m = m i := by
    by_cases hi : i < r
    · obtain ⟨j,hj,_,e⟩ := endForm ends hi
      have := sz i hi
      exact ⟨j,fun _ => ⟨hj,by omega⟩⟩
    exact ⟨0,fun b => False.elim (hi b)⟩
  choose j hj using chooseOne
  have sub : (range r).image j ⊆ range g := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact mem_range.mpr (hj i (mem_range.mp hi)).1
  have inj : Set.InjOn j ↑(range r) := by
    intro i hi l hl he
    have p := mem_range.mp hi
    have q := mem_range.mp hl
    have e := (hj i p).2
    rw [he,(hj l q).2] at e
    rcases lt_trichotomy i l with h|h|h
    · have := t.gaps _ _ h q
      have := t.ordered l q
      omega
    · exact h
    have := t.gaps _ _ h p
    have := t.ordered i p
    omega
  have card : ((range r).image j).card = r := (card_image_of_injOn inj).trans (card_range r)
  have l := card_le_card sub
  rw [card,card_range] at l
  refine ⟨l,?_⟩
  let U := spare n (N-F-D) (N-F-(M+h)-1)
  have control (i : ℕ) (hi : i < g) : (a i).m ≤ U := by
    have z := sz (r-1) (Nat.sub_lt t.nonempty (by decide))
    have big : ∀ i < r, D+m i ≤ M+h := fun i hi => (sz i hi).trans (Nat.le_add_right _ _)
    have bar : barrier N (M+h) F D r x m = min (M+h) (N-F) := by
      rw [barrier,if_neg (by omega)]
    have jk : N-F-(M+h)-1 = N-F-barrier N (M+h) F D r x m-1 := by rw [bar]; omega
    have ext := bound pos hn (show 2*(N-F-(M+h)-1) ≤ N-F-D by rw [jk]; exact barrierWidth t big)
    have cost : (a i).m ≤ M+h := by
      have l : (a i).m ≤ ∑ y ∈ range g, (a y).m :=
        single_le_sum (f := fun y => (a y).m) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
      omega
    have no : ¬Fits N (M+h) D F (a i) (barrier N (M+h) F D r x m) :=
      fun e => hole t big ((eq _).mp ⟨i,hi,e⟩)
    have gi := graphs i hi
    exact (individual gi cost jk (by omega) (by omega) (by omega) no
      (ext.narrow _ gi) (ext.wide _ gi) ext.basic ext.dominates ext.long).1
  have paid : (∑ i ∈ (range r).image j, (a i).m) = ∑ i ∈ range r, m i := by
    rw [sum_image inj]
    exact sum_congr rfl fun i hi => (hj i (mem_range.mp hi)).2
  have rest : (∑ i ∈ range g \ (range r).image j, (a i).m) ≤ (g-r)*U := by
    calc
      _ ≤ ∑ _i ∈ range g \ (range r).image j, U :=
        sum_le_sum fun i hi => control i (mem_range.mp (mem_sdiff.mp hi).1)
      _ = _ := by rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,card,card_range]
  apply le_trans total.ge
  rw [← sum_sdiff sub,paid,add_comm]
  exact Nat.add_le_add_left rest _

def rounded (x u : ℕ) := (x+u-1)/u

/-- Least number of initial slots permitting h future sites in fresh
    slots, when the initial layout itself may be chosen. -/
theorem plan (t : Target (N-F-D) r x m) (sz : ∀ i < r, D+m i ≤ M)
    (pos : 2 ≤ N-F-D) (hn : N-F-D ≤ n) (hp : 0 < h)
    (mass : (∑ i ∈ range r, m i) ≤ M) :
    Prepared n N M D F g h (Desired r D x m) ↔
      r + rounded (M-∑ i ∈ range r, m i) (spare n (N-F-D) (N-F-(M+h)-1)) ≤ g := by
  let U := spare n (N-F-D) (N-F-(M+h)-1)
  have p : 0 < U := by
    unfold U spare
    omega
  unfold rounded
  rw [Capacity.ceiling p]
  refine ⟨pay t sz pos hn hp,?_⟩
  rintro ⟨lo,hi⟩
  let S := ∑ i ∈ range r, m i
  have z := sz (r-1) (Nat.sub_lt t.nonempty (by decide))
  have big : ∀ i < r, D+m i ≤ M+h := fun i hi => (sz i hi).trans (Nat.le_add_right _ _)
  have bar : barrier N (M+h) F D r x m = min (M+h) (N-F) := by
    rw [barrier,if_neg (by omega)]
  have jk : N-F-(M+h)-1 = N-F-barrier N (M+h) F D r x m-1 := by rw [bar]; omega
  have sup := supply pos hn (show 2*(N-F-(M+h)-1) ≤ N-F-D by rw [jk]; exact barrierWidth t big)
  obtain ⟨y,hy,num⟩ := Capacity.allocate (g:=g-r) (M:=M-S)
    (f:=fun _ => 0) (h:=fun _ => U)
    (fun _ _ => Nat.zero_le _) (by simp) (by simp; unfold S; omega)
  have next (i : ℕ) : ∃ b, i < g-r → Graph n b ∧ b.m = y i ∧
      ∀ q, Fits N (M+h) D F b q → Desired r D x m q := by
    by_cases h : i < g-r
    · obtain ⟨b,c⟩ := reserve t big pos jk sup (hy i h).2
      exact ⟨b,fun _ => c⟩
    exact ⟨⟨0,0,0⟩,fun u => False.elim (h u)⟩
  choose b hb using next
  let a (i : ℕ) := if i < r then Isolated.Group.mk (m i) (N-F-D) (N-F-D-x i) else b (i-r)
  refine ⟨a,?_,?_,?_⟩
  · intro i hi
    unfold a
    split
    next h => exact crossGraph hn (t.hi i h) (t.ordered i h) (t.lo i h)
    exact (hb _ (by omega)).1
  · have paid : (∑ i ∈ range r, (a i).m) = S := by
      exact sum_congr rfl fun i hi => by simp [a,mem_range.mp hi]
    have rest : (∑ i ∈ range (g-r), (a (r+i)).m) = M-S := by
      rw [← num]
      exact sum_congr rfl fun i hi => by simpa [a] using (hb i (mem_range.mp hi)).2.1
    rw [show g = r+(g-r) by omega,sum_range_add,paid]
    have sm : S ≤ M := mass

    rw [rest]
    omega
  intro q
  constructor
  · rintro ⟨i,hi,hq⟩
    unfold a at hq
    split at hq
    next h => exact ⟨i,h,(intervalFits (t.lo i h) (t.ordered i h) (t.hi i h) (big i h)).mp hq⟩
    exact (hb _ (by omega)).2.2 q hq
  rintro ⟨i,hi,hq⟩
  refine ⟨i,by omega,?_⟩
  simp only [a,if_pos hi]
  exact (intervalFits (t.lo i hi) (t.ordered i hi) (t.hi i hi) (big i hi)).mpr hq

end IntervalCertificates.Acoustic.Capacity.Anchored

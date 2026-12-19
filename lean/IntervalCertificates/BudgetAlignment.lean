import IntervalCertificates.BudgetModel

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section
variable {I L G : Type} {z : Room I L G}
variable {W c : ℝ} {e : I → ℝ} {S : Finset I} {p : Bool → Readout I L}

theorem sameClock (hc : |c| ≤ 2) (x y : Bool) :
    |c * receiver x - c * receiver y| ≤ 2 := by
  have := abs_le.mp hc
  cases x <;> cases y <;> norm_num [receiver,abs_le] <;> constructor <;> linarith

theorem labelAgreement (sep : Separated z) (hc : |c| ≤ 2) {a b : L} {x y : Bool}
    {t : ℝ} (u : |t - receiver x + c * receiver x - centre z x a| ≤ 1)
    (v : |t - receiver y + c * receiver y - centre z y b| ≤ 1) : a = b := by
  have x₀ := abs_lt.mp (sep.noise x a)
  have y₀ := abs_lt.mp (sep.noise y b)
  have k := abs_le.mp (sameClock hc x y)
  unfold centre at u v
  have u₀ := abs_le.mp u
  have v₀ := abs_le.mp v
  by_contra h
  have : |z.t a - z.t b| < 6 := by rw [abs_lt]; constructor <;> linarith
  exact (not_lt.mpr (sep.apart a b h)) this

theorem pairAlignment (sep : Separated z) (lo : z.lo ≤ W) (hi : W ≤ z.hi)
    (timed : ∀ y, Timed z W c e S y (p y))
    {i : I} (s : i ∈ S) {y : Bool} (a : i ∈ (p y).A) (b : i ∈ (p y).E) :
    (p y).a i = z.first i ∧ (p y).b i = z.last i ∧ |W - z.wall (z.tag i)| < 4 := by
  have u := (timed y).1 i s a
  have v := (timed y).2 i s b
  have u₁ := abs_lt.mp (sep.noise y ((p y).a i))
  have v₁ := abs_lt.mp (sep.noise y ((p y).b i))
  unfold centre at u v
  have u₀ := abs_le.mp u
  have v₀ := abs_le.mp v
  have gap : |z.t ((p y).b i) - z.t ((p y).a i) - (W - 2*z.pos i)| < 4 := by
    rw [abs_lt]
    constructor <;> linarith
  have ab : (p y).a i = z.first i ∧ (p y).b i = z.last i := by
    by_contra h
    exact (not_lt.mpr (sep.other i _ _ W lo hi h)) gap
  rw [ab.1,ab.2,sep.length,abs_lt] at gap
  exact ⟨ab.1,ab.2,by rw [abs_lt]; constructor <;> linarith⟩

/-- Even if the two sites keep complete pairs at different receivers,
    the common wall forces agreement of the group annotations. -/
theorem singleGroup [Nonempty G] (sep : Separated z) (lo : z.lo ≤ W)
    (hi : W ≤ z.hi) (timed : ∀ y, Timed z W c e S y (p y)) :
    ∃ j, ∀ i ∈ S, Paired p i → z.tag i = j := by
  by_cases ex : ∃ i ∈ S, Paired p i
  · obtain ⟨i,s,y,a,b⟩ := ex
    refine ⟨z.tag i,?_⟩
    rintro k t ⟨x,d,f⟩
    have r := abs_lt.mp (pairAlignment sep lo hi timed s a b).2.2
    have v := abs_lt.mp (pairAlignment sep lo hi timed t d f).2.2
    by_contra h
    have : |z.wall (z.tag k) - z.wall (z.tag i)| < 8 := by
      rw [abs_lt]; constructor <;> linarith
    exact (not_lt.mpr (sep.grid _ _ h)) this
  obtain ⟨j⟩ := ‹Nonempty G›
  exact ⟨j,fun i s a => (ex ⟨i,s,a⟩).elim⟩

variable [DecidableEq I] [DecidableEq L]

theorem pairedMask (sep : Separated z) (lo : z.lo ≤ W) (hi : W ≤ z.hi)
    (hc : |c| ≤ 2) (timed : ∀ y, Timed z W c e S y (p y))
    {i : I} (s : i ∈ S) (h : Paired p i) (x : Bool) :
    mask (p x) i ⊆ edge z i := by
  obtain ⟨y,a,b⟩ := h
  obtain ⟨u,v,_⟩ := pairAlignment sep lo hi timed s a b
  intro l hl
  rcases (mask_iff _ _ _).mp hl with ⟨r,rfl⟩|⟨r,rfl⟩
  · have h₁ := labelAgreement sep hc ((timed x).1 i s r) ((timed y).1 i s a)
    exact mem_insert.mpr (Or.inl (h₁.trans u))
  · have h₂ := labelAgreement sep hc ((timed x).2 i s r) ((timed y).2 i s b)
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (h₂.trans v)))

end
end IntervalCertificates.Acoustic.Budget

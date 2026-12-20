import IntervalCertificates.SharedTriplePivot

/- Checking the output of a scan in increasing slope order. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine

open Finset
variable {I : Type} {A : Finset I} {a b s : I → ℝ} {L U x : ℝ} {p q i : I}

/-- A single hit test at the crossing answers the whole triple query.
    We assume first and tight on the larger family, even if that family
    turns out to be infeasible. -/
theorem atCrossing (f : first A a b s L x) (hp : p ∈ A) (hq : q ∈ A)
    (t : tight a b s p q x) (hi : i ∈ A) (lu : L ≤ U) (h : pairs A a b s L U) :
    three a b s L U p q i ↔ hit a b s i x (a p + s p*x) := by
  refine ⟨pinned f hp hq t hi,fun w =>
    ⟨x,a p + s p*x,f.1,firstInRange f lu h,?_,?_,w⟩⟩
  · exact between f hp hq t hp h le_rfl t.1.le
  exact between f hp hq t hq h t.1.le le_rfl

/-- A witness at the earliest clock whenever any witness exists. -/
theorem earliest (f : first A a b s L x) :
    feasible A a b s L U ↔ x ≤ U ∧ ∃ z, ∀ i ∈ A, hit a b s i x z := by
  constructor
  · intro w
    obtain ⟨c,z,l,u,k⟩ := w
    refine ⟨(firstNecessary f l k).trans u,?_⟩
    have w' : feasible A a b s L U := ⟨c,z,l,u,k⟩
    rcases f.2.2 with eq | ⟨p,hp,q,hq,t⟩
    · subst x
      exact atLeft f (takePairs w')
    exact ⟨a p + s p*x,fun _ hi => pinned f hp hq t hi (takeThree w' hp hq hi)⟩
  rintro ⟨hi,z,h⟩
  exact ⟨x,z,f.1,hi,h⟩

/-- Raising the clock to a violated pair's threshold is necessary. -/
theorem crossingRule {p q a b c : ℝ} (pq : p < q) :
    a + p*c ≤ b + q*c ↔ (a-b)/(q-p) ≤ c := by
  rw [div_le_iff₀ (sub_pos.mpr pq)]
  constructor <;> intro h <;> linarith

/-- At a nondecreasing sequence of query clocks, a steeper line
    can permanently remove an earlier line from the front. -/
theorem discardFront {p q a b x y : ℝ} (pq : p ≤ q) (xy : x ≤ y)
    (h : a + p*x ≤ b + q*x) : a + p*y ≤ b + q*y := by
  linarith only [h,mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr xy)]

/-- The upper envelope is unchanged on all clocks after dropping
    a middle line whose two consecutive switches are out of order. -/
theorem discardMiddle {p q r a b c : ℝ} (pq : p < q) (qr : q < r)
    (order : (b-c)/(r-q) ≤ (a-b)/(q-p)) (x : ℝ) :
    b + q*x ≤ max (a + p*x) (c + r*x) := by
  rcases le_total x ((a-b)/(q-p)) with le | le
  · have h := (le_div_iff₀ (sub_pos.mpr pq)).mp le
    exact le_max_of_le_left (by linarith only [h])
  exact le_max_of_le_right ((crossingRule qr).mpr (order.trans le))

/-- The two successive strict raises in the sharp family. Put
    a(k) = -k², b(k) = a(k)+1/2 and s(k) = k. At row j the active
    lines change from j-2 to j-1 between the old and new clocks. -/
theorem twoRaises (j : ℝ) :
    let y := 2*j-7/2
    let z := 2*j-9/4
    let t := 2*j-3/2
    let d := fun k x : ℝ => -(k*k) + k*x
    y < z ∧ z < t ∧ d (j-1) y < d (j-2) y ∧
    d j y + 1/2 < d (j-2) y ∧
    d (j-2) z = d j z + 1/2 ∧ d (j-2) z < d (j-1) z ∧
    d (j-1) t = d j t + 1/2 ∧ d j t < d (j-1) t := by
  dsimp only
  repeat' constructor
  all_goals linarith

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine

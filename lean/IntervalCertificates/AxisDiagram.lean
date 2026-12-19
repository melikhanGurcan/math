import IntervalCertificates.AxisKnots
import IntervalCertificates.AxisSamples
import IntervalCertificates.Rays

/- Closed-form optimal radius and minimum number of signed rows
   for the entire real parameter line. The equality branches matter. -/
namespace IntervalCertificates.Axis
noncomputable section
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem knot8 : sharedAt (20/3) (7/6) 4 := sharedAnchorK2

theorem knot9 : sharedAt (39/2) (91/34) 5 := sharedAnchorK4

theorem knot10 : sharedAt (64/3) (3) 5 := sharedAnchorK6

theorem knot11 : sharedAt (229/8) (19/4) 5 := sharedAnchorK8

theorem cell0 (t : ℝ) (hi : t < -45) :
    sharedAt t ((-1)*t + (-35)) 5 := by
  convert leftRay t hi using 1; ring

theorem cell1 (t : ℝ) (lo : -45 < t) (hi : t < -27) :
    sharedAt t ((-2/7)*t + (-20/7)) 5 := by
  exact sharedInterval knot0 knot1 sample1
    (by norm_num) (by norm_num) lo hi (fun t => ((-2/7)*t + (-20/7)))
    (by intro z; ring) (by norm_num)

theorem cell2 (t : ℝ) (lo : -27 < t) (hi : t < -50/3) :
    sharedAt t ((-9/35)*t + (-73/35)) 6 := by
  exact sharedInterval knot1 knot2 sample2
    (by norm_num) (by norm_num) lo hi (fun t => ((-9/35)*t + (-73/35)))
    (by intro z; ring) (by norm_num)

theorem cell3 (t : ℝ) (lo : -50/3 < t) (hi : t < -340/27) :
    sharedAt t ((-6/25)*t + (-9/5)) 6 := by
  exact sharedInterval knot2 knot3 sample3
    (by norm_num) (by norm_num) lo hi (fun t => ((-6/25)*t + (-9/5)))
    (by intro z; ring) (by norm_num)

theorem cell4 (t : ℝ) (lo : -340/27 < t) (hi : t < -21/2) :
    sharedAt t ((-3/17)*t + (-1)) 6 := by
  exact sharedInterval knot3 knot4 sample4
    (by norm_num) (by norm_num) lo hi (fun t => ((-3/17)*t + (-1)))
    (by intro z; ring) (by norm_num)

theorem cell5 (t : ℝ) (lo : -21/2 < t) (hi : t < -14/3) :
    sharedAt t ((-2/17)*t + (-13/34)) 5 := by
  exact sharedInterval knot4 knot5 sample5
    (by norm_num) (by norm_num) lo hi (fun t => ((-2/17)*t + (-13/34)))
    (by intro z; ring) (by norm_num)

theorem cell6 (t : ℝ) (lo : -14/3 < t) (hi : t < -61/15) :
    sharedAt t ((-1/12)*t + (-2/9)) 6 := by
  exact sharedInterval knot5 knot6 sample6
    (by norm_num) (by norm_num) lo hi (fun t => ((-1/12)*t + (-2/9)))
    (by intro z; ring) (by norm_num)

theorem cell7 (t : ℝ) (lo : -61/15 < t) (hi : t < -23/6) :
    sharedAt t ((0)*t + (7/60)) 6 := by
  exact sharedInterval knot6 knot7 sample7
    (by norm_num) (by norm_num) lo hi (fun t => ((0)*t + (7/60)))
    (by intro z; ring) (by norm_num)

theorem cell8 (t : ℝ) (lo : -23/6 < t) (hi : t < 20/3) :
    sharedAt t ((1/10)*t + (1/2)) 4 := by
  exact sharedInterval knot7 knot8 sharedAnchorK0
    (by norm_num) (by norm_num) lo hi (fun t => ((1/10)*t + (1/2)))
    (by intro z; ring) (by norm_num)

theorem cell9 (t : ℝ) (lo : 20/3 < t) (hi : t < 39/2) :
    sharedAt t ((2/17)*t + (13/34)) 5 := by
  exact sharedInterval knot8 knot9 sharedAnchorK3
    (by norm_num) (by norm_num) lo hi (fun t => ((2/17)*t + (13/34)))
    (by intro z; ring) (by norm_num)

theorem cell10 (t : ℝ) (lo : 39/2 < t) (hi : t < 64/3) :
    sharedAt t ((3/17)*t + (-13/17)) 6 := by
  exact sharedInterval knot9 knot10 sharedAnchor20
    (by norm_num) (by norm_num) lo hi (fun t => ((3/17)*t + (-13/17)))
    (by intro z; ring) (by norm_num)

theorem cell11 (t : ℝ) (lo : 64/3 < t) (hi : t < 229/8) :
    sharedAt t ((6/25)*t + (-53/25)) 6 := by
  exact sharedInterval knot10 knot11 sharedAnchorK7
    (by norm_num) (by norm_num) lo hi (fun t => ((6/25)*t + (-53/25)))
    (by intro z; ring) (by norm_num)

theorem cell12 (t : ℝ) (lo : 229/8 < t) (hi : t < 263/5) :
    sharedAt t ((2/7)*t + (-24/7)) 5 := by
  exact sharedInterval knot11 knot12 sharedAnchorK10
    (by norm_num) (by norm_num) lo hi (fun t => ((2/7)*t + (-24/7)))
    (by intro z; ring) (by norm_num)

theorem cell13 (t : ℝ) (lo : 263/5 < t) :
    sharedAt t ((1)*t + (-41)) 5 := by
  convert rightRay t lo using 1; ring

private def choose (t a : ℝ) (l e r : ℝ × ℕ) : ℝ × ℕ :=
  if t < a then l else if t = a then e else r

private def valid (t : ℝ) (p : ℝ × ℕ) := sharedAt t p.1 p.2

private theorem step {t a : ℝ} {l e r : ℝ × ℕ}
    (left : t < a → valid t l) (atKnot : t = a → valid t e)
    (right : a < t → valid t r) : valid t (choose t a l e r) := by
  unfold choose
  split
  · exact left ‹_›
  · split
    · exact atKnot ‹_›
    · exact right (lt_of_le_of_ne (le_of_not_gt ‹¬ t < a›) (Ne.symm ‹¬ t = a›))

/-- Each pair records optimal radius and minimum signed support.
    At each breakpoint, choose the middle pair before advancing. -/
def profile (t : ℝ) : ℝ × ℕ :=
  choose t (-45) (((-1)*t + (-35)), 5) (10, 5) (
  choose t (-27) (((-2/7)*t + (-20/7)), 5) (34/7, 5) (
  choose t (-50/3) (((-9/35)*t + (-73/35)), 6) (11/5, 6) (
  choose t (-340/27) (((-6/25)*t + (-9/5)), 6) (11/9, 6) (
  choose t (-21/2) (((-3/17)*t + (-1)), 6) (29/34, 5) (
  choose t (-14/3) (((-2/17)*t + (-13/34)), 5) (1/6, 5) (
  choose t (-61/15) (((-1/12)*t + (-2/9)), 6) (7/60, 6) (
  choose t (-23/6) (((0)*t + (7/60)), 6) (7/60, 4) (
  choose t (20/3) (((1/10)*t + (1/2)), 4) (7/6, 4) (
  choose t (39/2) (((2/17)*t + (13/34)), 5) (91/34, 5) (
  choose t (64/3) (((3/17)*t + (-13/17)), 6) (3, 5) (
  choose t (229/8) (((6/25)*t + (-53/25)), 6) (19/4, 5) (
  choose t (263/5) (((2/7)*t + (-24/7)), 5) (58/5, 5) (
    (((1)*t + (-41)), 5))))))))))))))

/-- Classification at every real shift, including all thirteen singleton cells. -/
theorem wholeLine (t : ℝ) : sharedAt t (profile t).1 (profile t).2 := by
  change valid t (profile t)
  unfold profile
  refine step (fun hi => cell0 t hi) ?_ ?_
  · intro he
    subst t
    exact knot0
  intro h0
  refine step (fun hi => cell1 t h0 hi) ?_ ?_
  · intro he
    subst t
    exact knot1
  intro h1
  refine step (fun hi => cell2 t h1 hi) ?_ ?_
  · intro he
    subst t
    exact knot2
  intro h2
  refine step (fun hi => cell3 t h2 hi) ?_ ?_
  · intro he
    subst t
    exact knot3
  intro h3
  refine step (fun hi => cell4 t h3 hi) ?_ ?_
  · intro he
    subst t
    exact knot4
  intro h4
  refine step (fun hi => cell5 t h4 hi) ?_ ?_
  · intro he
    subst t
    exact knot5
  intro h5
  refine step (fun hi => cell6 t h5 hi) ?_ ?_
  · intro he
    subst t
    exact knot6
  intro h6
  refine step (fun hi => cell7 t h6 hi) ?_ ?_
  · intro he
    subst t
    exact knot7
  intro h7
  refine step (fun hi => cell8 t h7 hi) ?_ ?_
  · intro he
    subst t
    exact knot8
  intro h8
  refine step (fun hi => cell9 t h8 hi) ?_ ?_
  · intro he
    subst t
    exact knot9
  intro h9
  refine step (fun hi => cell10 t h9 hi) ?_ ?_
  · intro he
    subst t
    exact knot10
  intro h10
  refine step (fun hi => cell11 t h10 hi) ?_ ?_
  · intro he
    subst t
    exact knot11
  intro h11
  refine step (fun hi => cell12 t h11 hi) ?_ ?_
  · intro he
    subst t
    exact knot12
  intro h12
  exact cell13 t h12

theorem classification (t r : ℝ) (k : ℕ) :
    sharedAt t r k ↔ r = (profile t).1 ∧ k = (profile t).2 := by
  constructor
  · intro h
    exact sharedUnique h (wholeLine t)
  · rintro ⟨rfl,rfl⟩
    exact wholeLine t

end
end IntervalCertificates.Axis

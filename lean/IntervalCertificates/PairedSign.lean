import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Sign preservation for two changes. Orient the scores first so that
   the requested sign of the difference of means is positive. -/
namespace IntervalCertificates.Acoustic.Paired.SignTest

/-- Counts n,m and corresponding sums v,w. -/
noncomputable def line (n m v w c r : ℝ) : ℝ :=
  (v-c*n) + r*(c*m-w)

theorem atRatio {n m : ℝ} (hn : 0 < n) (hm : 0 < m) (v w c : ℝ) :
    line n m v w c (n/m) = n*(v/n-w/m) := by
  have e : n*(v/n) = v := mul_div_cancel₀ v hn.ne'
  have f : n/m*m = n := div_mul_cancel₀ _ hm.ne'
  have q : n/m*w = n*(w/m) := by ring
  unfold line
  rw [mul_sub n, e, mul_sub, ← mul_assoc, mul_comm (n/m), mul_assoc,
      f, q]
  ring

theorem ratioBounds {a b c d n m : ℝ}
    (ha : 0 < a) (hc : 0 < c) (x : a ≤ n) (y : n ≤ b)
    (z : c ≤ m) (w : m ≤ d) :
    a/d ≤ n/m ∧ n/m ≤ b/c := by
  have hn := lt_of_lt_of_le ha x
  have hm := lt_of_lt_of_le hc z
  have hd := lt_of_lt_of_le hm w
  exact ⟨(div_le_div_iff₀ hd hm).mpr (mul_le_mul x w hm.le hn.le),
    (div_le_div_iff₀ hm hc).mpr (mul_le_mul y z hc.le (hn.le.trans y))⟩

/-- This includes equal endpoints. -/
theorem endpoints {L U r n m v w c δ : ℝ} (lo : L ≤ r) (hi : r ≤ U)
    (left : δ ≤ line n m v w c L) (right : δ ≤ line n m v w c U) :
    δ ≤ line n m v w c r := by
  unfold line at *
  rcases le_total 0 (c*m-w) with up | down
  · exact left.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right lo up))
  exact right.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hi down))

/-- With only membership of the multiplier in an interval known,
    testing both endpoints is necessary as well as sufficient. -/
theorem intervalTest {L U n m v w c δ : ℝ} (order : L ≤ U) :
    (∀ r, L ≤ r → r ≤ U → δ ≤ line n m v w c r) ↔
      δ ≤ line n m v w c L ∧ δ ≤ line n m v w c U := by
  constructor
  · intro h
    exact ⟨h L le_rfl order,h U order le_rfl⟩
  rintro ⟨left,right⟩ r lo hi
  exact endpoints lo hi left right

/-- With a fixed actual count ratio the sign test is exact for any centre. -/
theorem fixedRatio {n m v w c r : ℝ} (hn : 0 < n) (hm : 0 < m) (h : n/m = r) :
    0 < line n m v w c r ↔ w/m < v/n := by
  rw [← h,atRatio hn hm]
  constructor
  · intro pos
    by_contra bad
    exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn.le
      (sub_nonpos.mpr (le_of_not_gt bad))) pos
  intro strict
  exact mul_pos hn (sub_pos.mpr strict)

theorem margin {a b c d n m v w centre δ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (x : a ≤ n) (y : n ≤ b)
    (z : c ≤ m) (s : m ≤ d) (pos : 0 < δ)
    (left : δ ≤ line n m v w centre (a/d))
    (right : δ ≤ line n m v w centre (b/c)) :
    0 < δ/b ∧ δ/b ≤ v/n-w/m := by
  have hn := lt_of_lt_of_le ha x
  have hm := lt_of_lt_of_le hc z
  have hb := lt_of_lt_of_le hn y
  obtain ⟨lo,hi⟩ := ratioBounds ha hc x y z s
  have h := endpoints lo hi left right
  rw [atRatio hn hm] at h
  have first : δ/b ≤ δ/n :=
    (div_le_div_iff₀ hb hn).mpr (mul_le_mul_of_nonneg_left y pos.le)
  exact ⟨div_pos pos hb,first.trans ((div_le_iff₀ hn).mpr (by rwa [mul_comm n] at h))⟩

theorem separate {n m v w c r : ℝ} (u : 0 < v-c*n)
    (s : 0 < c*m-w) (hr : 0 ≤ r) : 0 < line n m v w c r :=
  add_pos_of_pos_of_nonneg u (mul_nonneg hr s.le)

/-- Necessary individual tests. Their conjunction can allow a costlier triple. -/
theorem eachJump {x y z B : ℝ} (budget : |x-y|+|y-z| ≤ B) :
    |x-y| ≤ B ∧ |y-z| ≤ B :=
  ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans budget,
   (le_add_of_nonneg_left (abs_nonneg _)).trans budget⟩

variable {ι : Type*}

/-- F i t is the additive cost on the first t observations of row i. -/
def bestPrefix (F : ι → ℕ → ℝ) (ok : ι → ι → Prop) (M : ℕ)
    (j : ι) (u : ℕ) (x : ℝ) : Prop :=
  (∀ i t, ok i j → t+M ≤ u → x ≤ F i t - F j t) ∧
  ∃ i t, ok i j ∧ t+M ≤ u ∧ x = F i t - F j t

def bestSuffix (F : ι → ℕ → ℝ) (ok : ι → ι → Prop) (N : ℕ)
    (j : ι) (u : ℕ) (z : ℝ) : Prop :=
  (∀ k, ok j k → z ≤ F k N - F k u) ∧
  ∃ k, ok j k ∧ z = F k N - F k u

/-- The sole newly admissible cut at middle end u+1 is u+1-M. -/
theorem update {F : ι → ℕ → ℝ} {ok : ι → ι → Prop} {M u : ℕ}
    {j : ι} {x v : ℝ} (h : M ≤ u) (p : bestPrefix F ok M j u x)
    (lo : ∀ i, ok i j → v ≤ F i (u+1-M))
    (hit : ∃ i, ok i j ∧ v = F i (u+1-M)) :
    bestPrefix F ok M j (u+1) (min x (v - F j (u+1-M))) := by
  constructor
  · intro i t allowed bound
    by_cases early : t+M ≤ u
    · exact (min_le_left _ _).trans (p.1 i t allowed early)
    have eq : t = u+1-M := by omega
    rw [eq]
    exact (min_le_right _ _).trans (sub_le_sub (lo i allowed) le_rfl)
  rcases le_total x (v-F j (u+1-M)) with a | b
  · obtain ⟨i,t,allowed,bound,eq⟩ := p.2
    exact ⟨i,t,allowed,by omega,(min_eq_left a).trans eq⟩
  obtain ⟨i,allowed,eq⟩ := hit
  exact ⟨i,u+1-M,allowed,by omega,by rw [min_eq_right b,eq]⟩

/-- Equality of the original and compressed lower-bound tests on the
    enlarged domain with independent consecutive transitions. -/
theorem sweep (F : ι → ℕ → ℝ) (ok : ι → ι → Prop) (M N : ℕ)
    (P S : ι → ℕ → ℝ) (δ : ℝ)
    (pref : ∀ j u, M ≤ u → u ≤ N → bestPrefix F ok M j u (P j u))
    (suff : ∀ j u, M ≤ u → u ≤ N → bestSuffix F ok N j u (S j u)) :
    (∀ i j k t u, ok i j → ok j k → t+M ≤ u → u ≤ N →
      δ ≤ (F i t - F j t) + F j u + (F k N - F k u)) ↔
    (∀ j u, M ≤ u → u ≤ N → δ ≤ P j u + F j u + S j u) := by
  constructor
  · intro lower j u h n
    obtain ⟨i,t,a,b,c⟩ := (pref j u h n).2
    obtain ⟨k,d,e⟩ := (suff j u h n).2
    rw [c,e]
    exact lower i j k t u a d b n
  intro short i j k t u a b h n
  have m : M ≤ u := by omega
  have l := (pref j u m n).1 i t a h
  have r := (suff j u m n).1 k b
  exact (short j u m n).trans (add_le_add (add_le_add l le_rfl) r)

end IntervalCertificates.Acoustic.Paired.SignTest

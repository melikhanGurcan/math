import IntervalCertificates.BudgetRuns

namespace IntervalCertificates.Acoustic.Budget
open Finset
noncomputable section

/-- A binary ruler has all positive differences distinct. -/
theorem orderedPowers {a b : ℕ} (h : a < b) : 2*(2:ℝ)^a ≤ (2:ℝ)^b := by
  rw [mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

theorem powerGap {a b : ℕ} (h : a < b) : 1 ≤ (2:ℝ)^b - (2:ℝ)^a := by
  have lo : 1 ≤ (2:ℝ)^a := one_le_pow₀ (by norm_num)
  linarith [orderedPowers h]

theorem powerPair {a b c d : ℕ} (ab : a < b) (cd : c < d)
    (ne : ¬(a = c ∧ b = d)) :
    1 ≤ |((2:ℝ)^b - 2^a) - (2^d - 2^c)| := by
  have ha : 1 ≤ (2:ℝ)^a := one_le_pow₀ (by norm_num)
  have hc : 1 ≤ (2:ℝ)^c := one_le_pow₀ (by norm_num)
  by_contra h
  have p := abs_lt.mp (lt_of_not_ge h)
  rcases lt_trichotomy b d with l|rfl|r
  · linarith [orderedPowers l,orderedPowers cd]
  · rcases lt_trichotomy a c with l|rfl|r
    · linarith [powerGap l]
    · exact ne ⟨rfl,rfl⟩
    linarith [powerGap r]
  linarith [orderedPowers r,orderedPowers ab]

def tick (g : ℕ) := 8*(g:ℝ) + 8
def increment (n g : ℕ) := tick g * (2:ℝ)^(n-1) + 3
def ruler (n g i : ℕ) : ℝ :=
  if i < n then tick g * (2:ℝ)^i else increment n g * ((i:ℝ)+1)

theorem tickPositive (g : ℕ) : 0 < tick g := by
  unfold tick
  have t : (0:ℝ) ≤ g := by exact_mod_cast Nat.zero_le g
  linarith

theorem distant {n g i j : ℕ} (hn : 2 ≤ n) (h : j = i+1) (l : n ≤ j) :
    ruler n g (n-1) - ruler n g 0 + 12 + 8*((g:ℝ)-1) + 6 <
      ruler n g j - ruler n g i := by
  have e : (j:ℝ) = (i:ℝ)+1 := by exact_mod_cast h
  have a : 0 < increment n g :=
    add_pos (mul_pos (tickPositive g) (pow_pos (by norm_num) _)) (by norm_num)
  have eq : ruler n g (n-1) - ruler n g 0 + 12 + 8*((g:ℝ)-1) + 6 =
      increment n g - 1 := by
    rw [ruler,ruler,if_pos (by omega : n-1 < n),if_pos (by omega : 0 < n)]
    unfold increment tick
    ring
  rw [eq,ruler,ruler,if_neg (not_lt.mpr l)]
  split
  · next r =>
    have t : i = n-1 := by omega
    have b : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
    have c := mul_le_mul_of_nonneg_left b a.le
    have x : tick g * (2:ℝ)^i = increment n g - 3 := by rw [t]; unfold increment; ring
    rw [x,e]
    linarith
  · rw [e]
    linarith

/-- Place one site for every graph edge. The first n times are the
    positive binary ruler. Consecutive late gaps exceed every possible lag. -/
def place {I : Type} {n N g : ℕ} (hn : 2 ≤ n) (hN : n ≤ N) (hg : 1 ≤ g)
    (start stop : I → Fin N) (group : I → Fin g)
    (lt : ∀ i, start i < stop i) (last : ∀ i, (stop i).val < n)
    (simple : ∀ i k, group i = group k → start i = start k → stop i = stop k → i = k)
    (sh : Bool → Fin N → ℝ) (small : ∀ y x, |sh y x| < 1) :
    Schedule I n N g where
  hn := hn
  hN := hN
  hg := hg
  t i := ruler n g i.val
  first := start
  last := stop
  order := lt
  ordinary := last
  tag := group
  simple := simple
  shift := sh
  small := small
  gap a b ab hb := by
    have e := mul_le_mul_of_nonneg_left (powerGap (show a.val < b.val from ab))
      (tickPositive g).le
    simp only [ruler, if_pos (show a.val < n by omega),if_pos hb]
    rw [← mul_sub]
    simpa only [mul_one] using e
  distinct a b c d ab hb cd hd ne := by
    have e := powerPair (show a.val < b.val from ab) (show c.val < d.val from cd)
      (fun h => ne ⟨Fin.ext h.1,Fin.ext h.2⟩)
    have h := mul_le_mul_of_nonneg_left e (tickPositive g).le
    simp only [ruler,if_pos (show a.val < n by omega),if_pos hb,
      if_pos (show c.val < n by omega),if_pos hd]
    rw [← mul_sub,← mul_sub,← mul_sub,abs_mul,abs_of_pos (tickPositive g)]
    simpa only [mul_one] using h
  late _ _ h l := distant hn h l

end
end IntervalCertificates.Acoustic.Budget

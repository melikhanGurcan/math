import IntervalCertificates.SharpBase

/- Concrete box radii for the original real signed matrix. Scaling all
  allowed errors by any common factor below one preserves six rows.
  At full scale a concrete perturbation has minimum exactly five. -/
namespace IntervalCertificates.Room
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def flat : E := fun _ => 1/6
def weighted : E := vec (5/14) (3/14) (3/14) (1/14) (1/14) (3/14) (3/14)
def axis : E := vec 0 0 0 (1/2) 0 0 0
def cover (c e : E) := ∀ i, |e i| ≤ c i

theorem negCover {c e : E} (h : cover c e) : cover c (-e) := by
  intro i
  simpa using h i

theorem flatSafe {e : E} (h : cover flat e) : safe e := by
  have a := abs_le.mp (h 0)
  have b := abs_le.mp (h 1)
  have c := abs_le.mp (h 2)
  have d := abs_le.mp (h 3)
  have f := abs_le.mp (h 4)
  have g := abs_le.mp (h 5)
  have j := abs_le.mp (h 6)
  simp only [flat] at a b c d f g j
  apply tubeSafe
  simp only [tube, abs_le, U,V,val]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try constructor) <;> linarith

theorem weightedSafe {e : E} (h : cover weighted e) : safe e := by
  have a := abs_le.mp (h 0)
  have b := abs_le.mp (h 1)
  have c := abs_le.mp (h 2)
  have d := abs_le.mp (h 3)
  have f := abs_le.mp (h 4)
  have g := abs_le.mp (h 5)
  have j := abs_le.mp (h 6)
  simp [weighted] at a b c d f g j
  apply tubeSafe
  simp only [tube, abs_le, U,V,val]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (try constructor) <;> linarith

def touch1 : E := vec (-1/6) (-1/6) 0 (1/6) (1/6) 0 (1/6)
def touch2 : E := vec (-5/14) (-3/14) 0 (1/14) (1/14) 0 (3/14)

theorem fiveOnFace (z : E)
    (h : tube (mix (-1/10) axis z)) (g : tube (mix (11/10) axis z)) :
    good z 5 := by
  have ident (t : ℝ) :
      mix t (mix (-1/10) axis z) (mix (11/10) axis z) =
        mix ((12*t-1)/10) axis z := by
    funext i
    simp only [mix]; ring
  have mid : mix (1/12) (mix (-1/10) axis z) (mix (11/10) axis z) = axis := by
    rw [ident]
    funext i
    norm_num [mix]
  have endpt : mix (11/12) (mix (-1/10) axis z) (mix (11/10) axis z) = z := by
    rw [ident]
    funext i
    norm_num [mix]
  rw [← endpt]
  exact transfer (tubeSafe _ h) (tubeSafe _ g) (a:=1/12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [mid]; exact axisFive)

theorem touch1Five : good touch1 5 := by
  apply fiveOnFace <;> norm_num [tube,abs_le,mix,axis,touch1,U,V,val]
theorem touch2Five : good touch2 5 := by
  apply fiveOnFace <;> norm_num [tube,abs_le,mix,axis,touch2,U,V,val]

def sharp (c : E) : Prop :=
  (∀ e, cover c e → ∀ t : ℝ, 0 ≤ t → t < 1 → good (fun i => t*e i) 6) ∧
  (∃ e, cover c e ∧ good e 5)

theorem uniformSharp : sharp flat := by
  refine ⟨fun e he => openSegment e (flatSafe (negCover he)) (flatSafe he),
    touch1, ?_, touch1Five⟩
  intro i; fin_cases i <;> norm_num [flat, touch1, vec, abs_le]

theorem weightedSharp : sharp weighted := by
  refine ⟨fun e he => openSegment e (weightedSafe (negCover he)) (weightedSafe he),
    touch2, ?_, touch2Five⟩
  intro i; fin_cases i <;> norm_num [weighted, touch2, vec, abs_le]

theorem axisSharp : sharp axis := by
  refine ⟨?_,axis,?_,axisFive⟩
  · intro e he t ht ht'
    have b := abs_le.mp (he 3)
    simp [axis] at b
    have bound : -(1/2:ℝ) < t * e 3 ∧ t * e 3 < 1/2 := by
      have l := mul_le_mul_of_nonneg_left b.1 ht
      have r := mul_le_mul_of_nonneg_left b.2 ht
      constructor <;> linarith
    have eq : (fun i => t*e i) = vec 0 0 0 (t*e 3) 0 0 0 := by
      funext i
      have h := he i
      fin_cases i <;> norm_num [axis,vec] at h ⊢ <;> simp [h] <;> exact Or.inr h
    rw [eq,good,axisEq]
    have s := sharedCell3 (20-t*e 3) (by linarith) (by linarith)
    unfold sharedAt at s
    convert s using 1
    simp [val]
    ring
  · intro i; fin_cases i <;> norm_num [axis,vec]

def six (e : E) : Prop :=
  ∃ t, exactSize (realRows sharedRows) (rhs e) (castVec sharedW) t 6

/-- For a nonnegative box factor, the six-row property holds on the entire
    closed box if and only if its factor is strictly below one. -/
theorem critical {c : E} (sc : sharp c) (r : ℝ) (hr : 0 ≤ r) :
    (∀ e : E, (∀ i, |e i| ≤ r*c i) → six e) ↔ r < 1 := by
  constructor
  · intro h
    by_contra! large
    obtain ⟨e,he,small⟩ := sc.2
    obtain ⟨s,big⟩ := h e (fun j => (he j).trans (le_mul_of_one_le_left
      ((abs_nonneg _).trans (he j)) large))
    obtain ⟨x,hx⟩ := small.1
    obtain ⟨y,hy⟩ := big.1
    have same : s = val e := le_antisymm (hy.2 _ _ hx.1) (hx.2 _ _ hy.1)
    subst s
    obtain ⟨u,hu,sz⟩ := small.2.1
    have le := big.2.2 u hu
    rw [sz] at le
    omega
  · intro small e he
    rcases hr.eq_or_lt with zero | pos
    · subst r
      have ez : e = 0 := by
        funext i
        simpa using he i
      rw [ez]
      exact ⟨_,centre⟩
    let v : E := fun i => e i / r
    have hv : cover c v := by
      intro i
      dsimp [v]
      rw [abs_div,abs_of_pos pos,div_le_iff₀ pos,mul_comm]
      exact he i
    have eq : (fun i => r*v i) = e := by
      funext i
      exact mul_div_cancel₀ _ pos.ne'
    refine ⟨val e, ?_⟩
    have h := sc.1 v hv r hr small
    rw [eq] at h
    exact h

theorem threeRadii (r : ℝ) (hr : 0 ≤ r) :
    ((∀ e : E, (∀ i, |e i| ≤ r) → six e) ↔ r < 1/6) ∧
    ((∀ e : E, (∀ i, |e i| ≤ r * vec 5 3 3 1 1 3 3 i) → six e) ↔ r < 1/14) ∧
    ((∀ e : E, (∀ i, |e i| ≤ r * vec 0 0 0 1 0 0 0 i) → six e) ↔ r < 1/2) := by
  have a := critical uniformSharp (6*r) (by linarith)
  have b := critical weightedSharp (14*r) (by linarith)
  have c := critical axisSharp (2*r) (by linarith)
  have af (i : Fin 7) : 6*r*flat i = r := by unfold flat; ring
  have bf (i : Fin 7) : 14*r*weighted i = r * vec 5 3 3 1 1 3 3 i := by
    fin_cases i <;> norm_num [weighted,vec] <;> ring
  have cf (i : Fin 7) : 2*r*axis i = r * vec 0 0 0 1 0 0 0 i := by
    fin_cases i <;> norm_num [axis,vec]
    ring
  simp only [af] at a
  simp only [bf] at b
  simp only [cf] at c
  rw [a,b,c]
  exact ⟨by constructor <;> intro <;> linarith,by constructor <;> intro <;> linarith,
    by constructor <;> intro <;> linarith⟩
end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.threeRadii
#print axioms IntervalCertificates.Room.uniformSharp
#print axioms IntervalCertificates.Room.weightedSharp
#print axioms IntervalCertificates.Room.axisSharp

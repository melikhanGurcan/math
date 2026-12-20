import IntervalCertificates.JointTerminalLoop

/- Read the two projections on the very same row. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section

def positive (p : ℕ) : Counts := fun c => 1 ≤ c ∧ c ≤ p

def intervalTest (m p : ℕ) : Bool :=
  decide (m < 2^10 ∧ p < 10) && atAll 10 fun c => m.testBit c == decide (1 ≤ c ∧ c ≤ p)

def presents (u : Mask) (p q : ℕ) : Bool :=
  intervalTest (normal u) p && intervalTest (FiniteMasks.minimal u) q

variable {u : Mask} {r p q e k m : ℕ} {x : Record} {P Q : Counts}

theorem interval_ok (h : intervalTest m p = true) (c : ℕ) :
    m.testBit c = true ↔ positive p c := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨low,lt⟩ := of_decide_eq_true a
  by_cases y : c < 10
  · rw [eq_of_beq (all_ok _ _ b c y),decide_eq_true_eq]
    rfl
  have above := low.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ c))
  rw [Nat.testBit_lt_two_pow above]
  unfold positive
  simp [show ¬ c ≤ p by omega]

theorem read_ok (h : presents u p q = true) : out (decode u) (positive p) (positive q) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨fun c => (interval_ok a c).symm.trans (normal_iff u c),
    fun c => (interval_ok b c).symm.trans (minimal_iff u c)⟩

theorem positive_scale (a c : ℕ) (h : a = 0 ∨ 3 ≤ p) :
    positive (p+a) c ↔ positive p (squeeze a c) := by
  unfold positive squeeze
  split <;> omega

theorem scaled (h : out x (positive p) (positive q)) (a : e = 0 ∨ (3 ≤ p ∧ 3 ≤ q)) :
    out (stretch e x) (positive (p+3*e)) (positive (q+e)) := by
  constructor
  · intro c
    rw [positive_scale _ _ (by omega),h.1]
    exact exists_congr fun i => and_congr_right fun v =>
      and_congr_right fun _ => by simp only [stretch,extra,if_pos v]
  intro c
  rw [positive_scale _ _ (by omega),h.2]
  exact exists_congr fun i => and_congr_right fun v =>
    and_congr_right fun _ => by simp only [stretch,extra,if_neg (not_lt.mpr v)]

theorem identify (a : out x P Q) (b : out x (positive p) (positive q)) :
    P = positive p ∧ Q = positive q :=
  ⟨funext fun c => propext ((a.1 c).trans (b.1 c).symm),
   funext fun c => propext ((a.2 c).trans (b.2 c).symm)⟩

def ends (r : ℕ) (t : Rows) :=
  (t 2).all fun u => presents u (3*r-1) r || presents u (3*r) r

theorem check_ends : ends 2 tab6 = true ∧ ends 3 tab9 = true := by decide +kernel

def terminal (k : ℕ) (P Q : Counts) : Prop :=
  (P = positive (3*k-1) ∨ P = positive (3*k)) ∧ Q = positive k

theorem read_end {t : Rows} (a : cover (3*r) e t) (b : ends r t = true)
    (reg : 2 ≤ r ∧ (e = 0 ∨ 3 ≤ r)) (ke : k = r+e)
    (large : ∃ c, P c ∧ 3*k ≤ c+1) (cap : ∀ c, Q c → c ≤ k)
    (hit : accepts true (3*k) P Q) : terminal k P Q := by
  obtain ⟨x,hx,o⟩ := hit
  have bound' := creditFilter (x:=x) (r:=3*k) [] rfl o cap
  obtain ⟨c,pc,le⟩ := large
  obtain ⟨i,hi,v,l⟩ := (o.1 c).mp pc
  have high' : high (3*k) 2 x := Or.inr ⟨i,hi,v,c,l,le⟩
  rw [show 3*k = 3*r+3*e by omega] at bound' high' hx
  obtain ⟨u,hu,g⟩ := a 2 x hx bound' high'
  have h := same (x:=x) (y:=stretch e (decode u)) (fun j w => (g j w).symm) o
  rcases (Bool.or_eq_true ..).mp (List.all_eq_true.mp b u hu) with l | l
  · have z := identify h (scaled (read_ok l) (by omega))
    rw [show 3*r-1+3*e = 3*k-1 by omega,← ke] at z
    exact ⟨Or.inl z.1,z.2⟩
  have z := identify h (scaled (read_ok l) (by omega))
  rw [show 3*r+3*e = 3*k by omega,← ke] at z
  exact ⟨Or.inr z.1,z.2⟩

theorem classify (big : 2 ≤ k) (large : ∃ c, P c ∧ 3*k ≤ c+1)
    (cap : ∀ c, Q c → c ≤ k) (hit : accepts true (3*k) P Q) : terminal k P Q := by
  by_cases h : k = 2
  · exact read_end six check_ends.1 (by decide) h large cap hit
  exact read_end (triples (k-3)) check_ends.2 (by omega) (by omega) large cap hit

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal

import IntervalCertificates.JointShort

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section

/- A word certificate has an initial string, a repeated block, and a tail.
   The two starts can use exactly the same string. -/
abbrev Recipe := List Letter × List Letter × List Letter

def run (x : Mask) (u : List Letter) : Mask := u.foldl Third.rise x

def smooth (x : Mask) (u : List Letter) : Bool :=
  List.rec (motive := fun _ => Mask → Bool)
    (fun _ => true) (fun d _ f y => repeated y && f (Third.rise y d)) u x

def build (w : Recipe) (e : ℕ) : List Letter :=
  (Nat.rec (motive := fun _ => List Letter) w.1 (fun _ x => x ++ w.2.1) e) ++ w.2.2

def root (w : Recipe) := run (Terminal.startMask true) w.1

def value (w : Recipe) := run (root w) w.2.2

def certified (r : ℕ) (loop : Bool) (w : Recipe) :=
  let x := root w
  decide (w.1.length + w.2.2.length + 2 = r) &&
    eqMask x (run (Terminal.startMask false) w.1) &&
    (!loop || (decide (w.2.1.length = 3) && smooth x w.2.1 &&
      matchesStep (run x w.2.1) x && smooth x w.2.2))

theorem run_eq (x : Mask) (u : List Letter) :
    u.foldl advance (decode x) = decode (run x u) := by
  induction u generalizing x with
  | nil => rfl
  | cons d u ih =>
    rw [List.foldl_cons,← step_eq,← Third.rise_eq,ih]
    rfl

theorem walk (x : Mask) (u : List Letter) (e : ℕ) (ok : smooth x u = true) :
    u.foldl advance (stretch e (decode x)) = stretch e (decode (run x u)) := by
  induction u generalizing x with
  | nil => rfl
  | cons d u ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp
      (show (repeated x && smooth (Third.rise x d) u) = true from ok)
    rw [List.foldl_cons,commute d (Or.inr (repeated_ok a)),← step_eq,← Third.rise_eq,ih _ b]
    rfl

variable {r e : ℕ} {loop : Bool} {w : Recipe}

theorem ready (ok : certified r loop w = true) (phase : e = 0 ∨ loop = true) :
    (build w e).length + 2 = r+3*e ∧ ∀ z, (build w e).foldl advance (initial z) =
      stretch e (decode (value w)) := by
  unfold certified at ok
  dsimp only at ok
  obtain ⟨a,t⟩ := Bool.and_eq_true _ _ |>.mp ok
  obtain ⟨l,m⟩ := Bool.and_eq_true _ _ |>.mp a
  have len := of_decide_eq_true l
  have first (z : Bool) : w.1.foldl advance (initial z) = decode (root w) := by
    rw [← Terminal.start_ok,run_eq]
    cases z
    · rw [eqMask_ok m]
    rfl
  rcases phase with rfl | hl
  · rw [show build w 0 = w.1 ++ w.2.2 from rfl, List.length_append]
    refine ⟨len,fun z => ?_⟩
    rw [List.foldl_append,first,stretch_zero,run_eq]
    rfl
  simp only [hl,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at t
  let front := Nat.rec (motive := fun _ => List Letter) w.1 (fun _ x => x ++ w.2.1)
  have mid (n : ℕ) : (front n).length = w.1.length + 3*n ∧
      ∀ z, (front n).foldl advance (initial z) = stretch n (decode (root w)) := by
    induction n with
    | zero =>
      rw [show front 0 = w.1 from rfl,stretch_zero]
      exact ⟨rfl,first⟩
    | succ n ih =>
      rw [show front (n+1) = front n ++ w.2.1 from rfl,List.length_append,ih.1,t.1.1.1]
      refine ⟨by omega,fun z => ?_⟩
      rw [List.foldl_append,ih.2,walk _ _ n t.1.1.2,matchesStep_ok t.1.2,stretch_next]
  change (front e ++ w.2.2).length + 2 = _ ∧ ∀ z, (front e ++ w.2.2).foldl _ _ = _
  rw [List.length_append,(mid e).1]
  refine ⟨by omega,fun z => ?_⟩
  rw [List.foldl_append,(mid e).2,walk _ _ e t.2]
  rfl

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short

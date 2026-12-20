import IntervalCertificates.JointShortWords

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section

/- A prefix already matched by a common shorter word never needs
   to enter a later residual table. The witness keeps both starts. -/
abbrev Rows := FilterId → List Mask
abbrev Stops := FilterId → List Recipe

def short (n : ℕ) (s : FilterId) (x : Record) : Prop :=
  ∃ w : List Letter, w.length + 2 = n ∧
    ∀ z, agree s (w.foldl advance (initial z)) x

def cover (r e : ℕ) (a : Rows) : Prop :=
  ∀ s x, reached true (r+3*e) x → bound s x (r+3*e) →
    short (r+3*e) s x ∨ ∃ u ∈ a s, agree s (stretch e (decode u)) x

def test (r : ℕ) (loop : Bool) (a t : Rows) (w : Stops) (s : FilterId) (d : Letter) :=
  (a (prev d s)).all fun u =>
    let v := Third.rise u d
    (!loop || repeated u) &&
      (!decide (affordable (r+1) s v) || (t s).any (liveEq s v) ||
       (w s).any fun b => liveEq s v (value b))

def applied (r : ℕ) (loop : Bool) (w : Stops) := ∀ s,
  (w s).all (certified r loop) = true

instance (r : ℕ) (loop : Bool) (w : Stops) : Decidable (applied r loop w) := by
  unfold applied
  infer_instance

variable {a t : Rows} {w : Stops} {loop : Bool} {s : FilterId}
  {r e : ℕ} {u v : Mask} {x : Record}

theorem eq_live (h : agree s (stretch e (decode u)) x) (ok : liveEq s u v = true) :
    agree s (stretch e (decode v)) x := by
  intro i hi
  rw [← h i hi]
  funext c
  exact congrFun (liveEq_ok ok i hi).symm _

theorem advance_rows (old : cover r e a) (flag : e = 0 ∨ (loop = true ∧ 9 ≤ r))
    (words : applied (r+1) loop w)
    (checks : ∀ s d, test r loop a t w s d = true) : cover (r+1) e t := by
  intro s y hy by'
  rw [show r+1+3*e = r+3*e+1 by omega] at hy by'
  obtain ⟨x,d,hx,rfl⟩ := (reached_step ..).mp hy
  rcases old _ _ hx (back by') with ⟨v,l,g⟩ | ⟨u,hu,cor⟩
  · refine Or.inl ⟨v ++ [d],by rw [List.length_append]; simp; omega,fun z => ?_⟩
    rw [List.foldl_concat]
    exact shift (g z)
  have z := List.all_eq_true.mp (checks s d) u hu
  dsimp only at z
  obtain ⟨first,second⟩ := Bool.and_eq_true _ _ |>.mp z
  have regular : e = 0 ∨ flat (decode u) := by
    rcases flag with l | ⟨rfl,_⟩
    · exact Or.inl l
    exact Or.inr (repeated_ok (by simpa using first))
  have eq : agree s (stretch e (decode (Third.rise u d))) (advance x d) := by
    rw [Third.rise_eq,step_eq,← commute d regular]
    exact shift cor
  rw [show r+3*e+1 = r+1+3*e by omega] at by'
  have g : decide (affordable (r+1) s (Third.rise u d)) = true :=
    decide_eq_true (affordable_iff.mpr (bound_reduce (by omega) by' eq))
  simp only [g,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true] at second
  rcases second with ⟨v,hv,m⟩ | ⟨b,hb,m⟩
  · exact Or.inr ⟨v,hv,eq_live eq m⟩
  obtain ⟨l,p⟩ := ready (e:=e) (List.all_eq_true.mp (words s) b hb) (by tauto)
  refine Or.inl ⟨_,l,fun z => ?_⟩
  rw [p]
  exact eq_live eq m

def finish (r : ℕ) (a : Rows) (w : List Recipe) :=
  (a 2).all fun u =>
    (normal u).testBit r || (normal u).testBit (r-1) ||
      w.any fun b => decide (pack u = pack (value b))

def common (r : ℕ) (P Q : Counts) := ∃ w : List Letter, w.length = r ∧
    ∀ z, out (w.foldl advance (initial z)) P Q

variable {P Q : Counts}

theorem end_rule {b : List Recipe} (h : cover r e a)
    (ok : finish r a b = true) (works : b.all (certified r loop) = true)
    (phase : e = 0 ∨ loop = true) (big : 6 ≤ r)
    (hit : accepts true (r+3*e) P Q) (bd : ∀ c, Q c → 3*c ≤ r+3*e)
    (small : ∀ c, P c → c+2 ≤ r+3*e) : common (r+3*e-2) P Q := by
  obtain ⟨x,hx,o⟩ := hit
  have cap : bound 2 x (r+3*e) := by
    intro i hi v c hc
    exact le_trans (bd c ((o.2 c).mpr ⟨i,hi,v,hc⟩)) (Nat.le_add_right ..)
  rcases h 2 x hx cap with ⟨v,l,g⟩ | ⟨u,hu,g⟩
  · exact ⟨v,by omega,fun z => same (fun i hi => (g z i hi).symm) o⟩
  have y := same (x:=x) (y:=stretch e (decode u)) (fun i hi => (g i hi).symm) o
  have p (c : ℕ) : P c ↔ (normal u).testBit (squeeze (3*e) c) = true := by
    rw [y.1,normal_iff]
    exact exists_congr fun i => and_congr_right fun hi =>
      and_congr_right fun _ => by simp only [stretch,extra,if_pos hi]
  have q (c : ℕ) : Q c ↔ (FiniteMasks.minimal u).testBit (squeeze e c) = true := by
    rw [y.2,minimal_iff]
    exact exists_congr fun i => and_congr_right fun hi =>
      and_congr_right fun _ => by simp only [stretch,extra,if_neg (not_lt.mpr hi)]
  have bad (c : ℕ) (l : r ≤ c+1) (on : (normal u).testBit c = true) : False := by
    have z : squeeze (3*e) (c+3*e) = c := by unfold squeeze;split <;> omega
    have u' := small _ ((p (c+3*e)).mpr (by rwa [z]))
    omega
  have chk := List.all_eq_true.mp ok u hu
  simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at chk
  rcases chk with (v | v) | ⟨v,hv,eq⟩
  · exact (bad r (by omega) v).elim
  · exact (bad (r-1) (by omega) v).elim
  obtain ⟨l,hit'⟩ := ready (List.all_eq_true.mp works v hv) phase
  have hp : normal u = normal (value v) := congrArg Prod.fst eq
  have hq : FiniteMasks.minimal u = FiniteMasks.minimal (value v) := congrArg Prod.snd eq
  refine ⟨_,by exact (show (build v e).length = r+3*e-2 by omega),fun z => ?_⟩
  rw [hit']
  constructor
  · intro c
    rw [p,hp,normal_iff]
    exact exists_congr fun i => and_congr_right fun hi =>
      and_congr_right fun _ => by simp only [stretch,extra,if_pos hi]
  intro c
  rw [q,hq,minimal_iff]
  exact exists_congr fun i => and_congr_right fun hi =>
    and_congr_right fun _ => by simp only [stretch,extra,if_neg (not_lt.mpr hi)]

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short

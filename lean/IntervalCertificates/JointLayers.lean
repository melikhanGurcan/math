import IntervalCertificates.JointNine

/- Certification of a projected table. Only coordinates read by the
   suffix are compared. A missing transition must supply a coordinate
   violating the necessary count inequality. Conversely every stored
   row has an incoming edge. Width and parent indices are parameters. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers
open FiniteMasks

def read (width : ℕ) (a : Table) (i : ℕ) : Mask :=
  fun j => (a.col j >>> (width*i)) % (2^width)

def emit (width : ℕ) (a : Table) (i : ℕ) : Key :=
  Third.emit (read width a i)

def column (w x i : ℕ) := (x >>> (w*i)) % (2^w)

noncomputable section

def complete (width r : ℕ) (s : FilterId) (a : Table) : Prop :=
  ∀ x, reached true r x → bound s x r →
    ∃ i, i < a.n ∧ agree s (decode (read width a i)) x

def sound (width r : ℕ) (s : FilterId) (a : Table) : Prop :=
  ∀ i, i < a.n → ∃ x, reached true r x ∧ agree s (decode (read width a i)) x

def correct (width r : ℕ) (s : FilterId) (a : Table) : Prop :=
  complete width r s a ∧ sound width r s a

def forward (w b r : ℕ) (s : FilterId) (d : Letter) (a t : Table) (p i : ℕ) : Bool :=
  let j := column b p i
  let x := Third.rise (read w a i) d
  if j < t.n then liveEq s x (read w t j)
  else
    let k := idx 9 (by decide) j
    decide (4 ≤ k.val ∧ available s k ∧ 2^((r+allowance k)/3+1) ≤ x k)

def reverse (w b : ℕ) (s : FilterId) (a : FilterId → Table) (t : Table)
    (p j : ℕ) : Bool :=
  let m := column b p j
  let d := idx 7 (by decide) m
  let src := a (prev d s)
  decide (m / 7 < src.n) &&
    liveEq s (Third.rise (read w src (m / 7)) d) (read w t j)

variable {w b r : ℕ} {s : FilterId} {a : FilterId → Table} {t : Table}

theorem advance_ok {d : Letter} {x : Record} {i : ℕ}
    (h : agree (prev d s) (decode (read w (a (prev d s)) i)) x) :
    agree s (decode (Third.rise (read w (a (prev d s)) i) d)) (advance x d) := by
  rw [Third.rise_eq,step_eq]
  exact shift h

theorem fwd {p : Letter → ℕ}
    (old : ∀ d, complete w r (prev d s) (a (prev d s)))
    (checks : ∀ d, atAll (a (prev d s)).n
      (forward w b (r+1) s d (a (prev d s)) t (p d)) = true) :
    complete w (r+1) s t := by
  intro y h lim
  obtain ⟨x,d,hx,rfl⟩ := (reached_step ..).mp h
  obtain ⟨i,hi,hg⟩ := old d x hx (back lim)
  have step := advance_ok hg
  have f := all_ok _ _ (checks d) i hi
  unfold forward at f
  dsimp only at f
  split at f
  · rename_i h'
    refine ⟨_,h',?_⟩
    intro j hj
    exact (liveEq_ok f j hj).symm.trans (step j hj)
  obtain ⟨u,v,bad⟩ := of_decide_eq_true f
  have m := lim _ u v
  exfalso
  apply Nat.not_lt.mpr bad
  apply pow_bound
  intro c hc
  have := m c ((step _ v) ▸ (show decode _ _ c from hc))
  omega

theorem rev {q : ℕ}
    (old : ∀ d, sound w r (prev d s) (a (prev d s)))
    (checks : atAll t.n (reverse w b s a t q) = true) : sound w (r+1) s t := by
  intro j hj
  have f := all_ok _ _ checks j hj
  unfold reverse at f
  dsimp only at f
  obtain ⟨u,v⟩ := (Bool.and_eq_true ..).mp f
  obtain ⟨x,hx,hg⟩ := old (idx 7 (by decide) (column b q j)) _ (of_decide_eq_true u)
  have step := advance_ok hg
  refine ⟨_,(reached_step ..).mpr ⟨_,idx 7 (by decide) (column b q j),hx,rfl⟩,?_⟩
  intro k hk
  exact (liveEq_ok v k hk).symm.trans (step k hk)

theorem next {p : Letter → ℕ} {q : ℕ}
    (old : ∀ d, correct w r (prev d s) (a (prev d s)))
    (checks : ∀ d, atAll (a (prev d s)).n
      (forward w b (r+1) s d (a (prev d s)) t (p d)) = true)
    (incoming : atAll t.n (reverse w b s a t q) = true) :
    correct w (r+1) s t :=
  ⟨fwd (fun d => (old d).1) checks, rev (fun d => (old d).2) incoming⟩

def blank : Table := ⟨1, fun _ => 0⟩

theorem start (w : ℕ) (s : FilterId) : correct w 0 s blank := by
  have z : ∀ i, decode (read w blank i) = initial true := by
    intro i
    funext j t
    simp [decode,read,blank,initial]
  constructor
  · rintro x ⟨u,h,rfl⟩ _
    have := List.length_eq_zero_iff.mp h
    subst u
    exact ⟨0,by decide,fun i _ => congrFun (z 0) i⟩
  intro i _
  exact ⟨_,⟨[],rfl,rfl⟩,fun j _ => congrFun (z i) j⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers

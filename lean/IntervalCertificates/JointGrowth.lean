import IntervalCertificates.JointSharp

/- Prefix substitution on a pair of count automata. The finite prefix
   inclusions and agreement with the original trajectory model remain
   explicit hypotheses. The updates, suffix filters and credits here
   have nine nonconstant coordinates, indexed from zero. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth
noncomputable section
abbrev Index := Fin 9
abbrev Letter := Fin 7
abbrev FilterId := Fin 5
abbrev Record := Index → ℕ → Prop
abbrev Counts := ℕ → Prop

/-- At each destination, bit 1 denotes a payment from absence.
    Bits 2+2i and 3+2i denote incoming steps from i at price zero and one. -/
def codes : Letter → Index → ℕ :=
  ![![0,0,4,120,0,0,858112,1024,0],
    ![0,0,4,250,0,0,331778,1024,0],
    ![0,0,4,762,0,0,364546,1024,0],
    ![0,0,14,752,0,0,364544,1026,0],
    ![0,682,676,752,0,688128,364544,1024,2],
    ![2,680,676,752,2,688128,364544,1024,0],
    ![680,680,676,752,690176,688128,364544,1024,0]]

def link (d : Letter) (i j : Index) (b : Bool) : Prop :=
  (codes d j).testBit (2+2*i.val+b.toNat) = true

instance (d : Letter) (i j : Index) (b : Bool) : Decidable (link d i j b) := by
  unfold link
  infer_instance

def available (s : FilterId) (j : Index) : Prop :=
  ((![0,511,479,439,17] : FilterId → ℕ) s).testBit j.val = true

instance (s : FilterId) (j : Index) : Decidable (available s j) := by
  unfold available
  infer_instance

def prev : Letter → FilterId → FilterId :=
  ![![0,3,3,4,0], ![0,3,3,4,0], ![0,1,1,4,0], ![0,1,1,4,0],
    ![0,1,1,2,0], ![0,1,1,2,0], ![0,1,1,2,2]]

def allowance : Index → ℕ := ![0,0,0,0,2,1,0,1,1]

set_option maxHeartbeats 6000000 in
theorem incoming : ∀ (d : Letter) (s : FilterId) (i j : Index) (b : Bool),
    available s j → link d i j b → available (prev d s) i := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem outgoing : ∀ (d : Letter) (s : FilterId) (i : Index),
    4 ≤ i.val → available (prev d s) i →
      ∃ j b, available s j ∧ 4 ≤ j.val ∧ link d i j b ∧
        1 + allowance j ≤ allowance i + 3*b.toNat := by decide +kernel

def advance (x : Record) (d : Letter) : Record := fun j n =>
  ((codes d j).testBit 1 = true ∧ n = 1) ∨
  ∃ i b c, link d i j b ∧ x i c ∧ n = c + b.toNat

def agree (s : FilterId) (x y : Record) : Prop := ∀ j, available s j → x j = y j

def bound (s : FilterId) (x : Record) (r : ℕ) : Prop :=
  ∀ i, 4 ≤ i.val → available s i → ∀ c, x i c → 3*c ≤ r + allowance i

variable {x y : Record} {r k m n : ℕ} {s : FilterId} {d : Letter} {P Q : Counts}

theorem shift (a : agree (prev d s) x y) : agree s (advance x d) (advance y d) := by
  intro j hj
  funext n
  apply propext
  apply or_congr_right
  constructor
  · rintro ⟨i,b,c,l,e,t⟩
    exact ⟨i,b,c,l,a i (incoming d s i j b hj l) ▸ e,t⟩
  · rintro ⟨i,b,c,l,e,t⟩
    exact ⟨i,b,c,l,(a i (incoming d s i j b hj l)).symm ▸ e,t⟩

theorem back (a : bound s (advance x d) (r+1)) : bound (prev d s) x r := by
  intro i hi h c e
  obtain ⟨j,b,u,v,l,t⟩ := outgoing d s i hi h
  have := a j v u (c+b.toNat) (Or.inr ⟨i,b,c,l,e,rfl⟩)
  omega

def filterFor (v : List Letter) : FilterId := v.foldr prev 2

def out (x : Record) (P Q : Counts) : Prop :=
  (∀ c, P c ↔ ∃ i, i.val < 4 ∧ available 2 i ∧ x i c) ∧
  (∀ c, Q c ↔ ∃ i, 4 ≤ i.val ∧ available 2 i ∧ x i c)

theorem same (a : agree 2 x y) (h : out x P Q) : out y P Q := by
  constructor
  · intro c
    rw [h.1 c]
    exact exists_congr fun i => and_congr_right fun _ =>
      and_congr_right fun h' => by rw [a i h']
  · intro c
    rw [h.2 c]
    exact exists_congr fun i => and_congr_right fun _ =>
      and_congr_right fun h' => by rw [a i h']

theorem suffix (v : List Letter) (a : agree (filterFor v) x y)
    (h : out (v.foldl advance x) P Q) : out (v.foldl advance y) P Q := by
  induction v generalizing x y with
  | nil => exact same a h
  | cons d v ih => exact ih (x:=advance x d) (y:=advance y d) (shift a) h

theorem creditFilter (v : List Letter) (e : r + v.length = 3*k)
    (h : out (v.foldl advance x) P Q) (cap : ∀ c, Q c → c ≤ k) :
    bound (filterFor v) x r := by
  induction v generalizing x r with
  | nil =>
    intro i hi hs c t
    have := cap c ((h.2 c).mpr ⟨i,hi,hs,t⟩)
    simp at e
    omega
  | cons d v ih =>
    exact back (d:=d) (s:=filterFor v) (ih (r:=r+1) (x:=advance x d)
      (by simp only [List.length_cons] at e; omega) h)

def initial (z : Bool) : Record := fun j c => z = false ∧ j.val < 7 ∧ c = 0

def reached (z : Bool) (n : ℕ) (x : Record) : Prop :=
  ∃ u : List Letter, u.length = n ∧ u.foldl advance (initial z) = x

def accepts (z : Bool) (n : ℕ) (P Q : Counts) : Prop := ∃ x, reached z n x ∧ out x P Q

/-- Both tests concern just seven or eight updates, independently of k. -/
def extension : Prop := ∀ x, reached false 7 x → reached false 8 x

def replacement : Prop := ∀ s x, reached true 7 x → bound s x 7 →
  ∃ y, reached false 7 y ∧ agree s x y

variable {z : Bool}

theorem cut (h : accepts z m P Q) (hm : 7 ≤ m) :
    ∃ x, reached z 7 x ∧ ∃ v : List Letter, 7 + v.length = m ∧
      out (v.foldl advance x) P Q := by
  obtain ⟨x,⟨u,hu,rfl⟩,o⟩ := h
  refine ⟨_,⟨u.take 7,by simp [hu,hm],rfl⟩,u.drop 7,
    by simp only [List.length_drop]; omega,?_⟩
  rw [← List.foldl_append,List.take_append_drop]
  exact o

theorem join {v : List Letter} (h : reached z r x) (len : r + v.length = m)
    (o : out (v.foldl advance x) P Q) : accepts z m P Q := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨_,⟨u++v,by rw [List.length_append,hu,len],List.foldl_append⟩,o⟩

theorem lengthen (ext : extension) (hm : 7 ≤ m) (h : accepts false m P Q) :
    accepts false (m+1) P Q := by
  obtain ⟨x,hx,v,e,o⟩ := cut h hm
  exact join (v:=v) (ext x hx) (by omega) o

theorem liftSeven (rep : replacement) (hm : 7 ≤ 3*k) (cap : ∀ c, Q c → c ≤ k)
    (h : accepts true (3*k) P Q) : accepts false (3*k) P Q := by
  obtain ⟨x,hx,v,e,o⟩ := cut h hm
  obtain ⟨y,hy,a⟩ := rep _ x hx (creditFilter v e o cap)
  exact join (v:=v) hy e (suffix v a o)

/-- Agreement between the two start modes and the original path model.
    This bridge is a hypothesis of the results below. -/
def bridge : Prop := ∀ z n P Q, accepts z n P Q ↔
  ∃ w : Prescribed.Word n, Fits w z P Q

def early : Prop := ∀ n, 1 ≤ n → n < 7 → ∀ P Q : Counts, (¬ P 0) →
  accepts false n P Q → accepts false (n+1) P Q

def little : Prop := ∀ k, 1 ≤ k → k ≤ 2 → ∀ P Q : Counts, (∀ c, Q c → c ≤ k) →
  accepts true (3*k) P Q → accepts false (3*k) P Q

theorem realIff (b : bridge) : accepts false m P Q ↔ PairAt m P Q := by
  rw [finiteAt]
  exact b ..

theorem persistence (b : bridge) (ext : extension) (small : early)
    (one : 1 ≤ m) (nz : ¬ P 0) (h : PairAt m P Q) (le : m ≤ n) : PairAt n P Q := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ t le ih =>
    apply (realIff b).mp
    by_cases e : 7 ≤ t
    · exact lengthen ext e ((realIff b).mpr ih)
    exact small t (by omega) (by omega) P Q nz ((realIff b).mpr ih)

theorem noZero (long : 3 ≤ m) (h : PairAt m P Q) : ¬ P 0 := by
  obtain ⟨w,a,_⟩ := (finiteAt ..).mp h
  rw [← a]
  rintro ⟨p,c,g,e,_⟩
  have rt : route w (p 0) (cost c) := ⟨p,c,g.1,g.2.1,rfl,rfl⟩
  by_cases z : p 0 = 0
  · have zero : ∀ j, p j = 0 := by
      intro j
      induction j using Fin.induction with
      | zero => exact z
      | succ j ih =>
        have st := g.1 j
        have off : c j = false := by
          by_contra on
          have ct : 0 < cost c := Finset.card_pos.mpr
            ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using on⟩⟩
          omega
        rw [ih,off] at st
        exact (show ∀ a i, Automaton.stepB a 0 false i = true → i = 0 by decide +kernel) _ _ st
    exact g.2.1 (zero _)
  have := budget rt z
  have := capCredit (p 0)
  omega

/-- The exact fixed-length test, conditional on the quotient correspondence
    and the four finite checks in the accompanying calculation. -/
theorem stableAtTriple (b : bridge) (ext : extension) (small : early)
    (rep : replacement) (base : little) (pos : 0 < k) (le : 3*k ≤ m)
    (cap : ∀ c, Q c → c ≤ k) :
    PairAt m P Q ↔ ∃ w : Prescribed.Word (3*k), Fits w true P Q := by
  constructor
  · intro h
    exact (stableTest cap (by omega : 3*k+3 ≤ m+3)).mp
      (persistence b ext small (by omega) (noZero (by omega) h) h (by omega))
  · intro h
    have a := (b ..).mpr h
    have y : accepts false (3*k) P Q := by
      by_cases e : 7 ≤ 3*k
      · exact liftSeven rep e cap a
      exact base k pos (by omega) P Q cap a
    have f := (realIff b).mp y
    exact persistence b ext small (by omega) (noZero (by omega) f) f le

/-- The lower bound needs no quotient correspondence or finite checks. -/
theorem cannotStartEarlier (pos : 0 < k) :
    ∃ P Q : Counts, (∀ c, Q c → c ≤ k) ∧ PairAt (3*k) P Q ∧ ∀ r, r < 3*k → ¬ PairAt r P Q := by
  obtain ⟨t,u,_,cap,_⟩ := sharpWidth pos
  refine ⟨_,_,cap,⟨t,rfl,rfl⟩,?_⟩
  rintro r lt ⟨s,e,_⟩
  rw [← e] at u
  exact (Nat.not_le.mpr lt) (Prescribed.countBound u)

/-- From the seventh layer onwards the short output checks are unnecessary. -/
theorem afterSeven (b : bridge) (ext : extension) (long : 7 ≤ m)
    (h : PairAt m P Q) (le : m ≤ n) : PairAt n P Q := by
  induction n, le using Nat.le_induction with
  | base => exact h
  | succ t le ih =>
    exact (realIff b).mp (lengthen ext (by omega) ((realIff b).mpr ih))

/-- For k at least three only the two seven-letter comparisons and the
    quotient correspondence are required. -/
theorem stableFromThree (b : bridge) (ext : extension) (rep : replacement)
    (pos : 3 ≤ k) (le : 3*k ≤ m) (cap : ∀ c, Q c → c ≤ k) :
    PairAt m P Q ↔ ∃ w : Prescribed.Word (3*k), Fits w true P Q := by
  constructor
  · intro h
    exact (stableTest cap (by omega : 3*k+3 ≤ m+3)).mp
      (afterSeven b ext (by omega) h (by omega))
  · intro h
    have a := (b ..).mpr h
    have y := liftSeven rep (by omega) cap a
    exact afterSeven b ext (by omega) ((realIff b).mp y) le

/-- A zero-free target has a positive-length realization exactly when it
    has one at the single length 3k, under the stated checks. -/
theorem singleLength (b : bridge) (ext : extension) (small : early)
    (rep : replacement) (base : little) (pos : 0 < k)
    (cap : ∀ c, Q c → c ≤ k) (nz : ¬ P 0) :
    (∃ r, 1 ≤ r ∧ PairAt r P Q) ↔ PairAt (3*k) P Q := by
  constructor
  · rintro ⟨r,hr,h⟩
    apply (stableAtTriple b ext small rep base pos le_rfl cap).mpr
    exact (stableTest cap (by omega : 3*k+3 ≤ r+3*k+3)).mp
      (persistence b ext small hr nz h (by omega))
  · exact fun h => ⟨3*k,by omega,h⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth

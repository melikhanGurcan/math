import IntervalCertificates.JointEarlyWords

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Early
open FiniteMasks Short
noncomputable section

/- A common comparison clock h gives lengths h-2 and h-3. At h=13
   the short lists can still be used in full. Later we retain only
   counts at most three below the short length. -/
def keep (h : ℕ) (s : FilterId) (x : Record) : Prop :=
  h ≤ 13 ∨ Terminal.high (h-5) s x

def front (z : Bool) (h : ℕ) (s : FilterId) (x : Record) : Prop :=
  reached z (h-3) x ∧ bound s x h ∧ keep h s x

def covered (h : ℕ) (s : FilterId) (x : Record) : Prop :=
  ∀ z, ∃ y, reached z (h-3) y ∧ agree s y x

def exitRow (h : ℕ) (s : FilterId) (x : Record) : Prop :=
  ∀ z, ∃ y, front z h s y ∧ agree s y x

inductive residual : ℕ → FilterId → Record → Prop
  | start {s x} : reached true 1 x → bound s x 3 → ¬ exitRow 3 s x → residual 3 s x
  | next {h s x d} : residual h (prev d s) x → bound s (advance x d) (h+1) →
      ¬ exitRow (h+1) s (advance x d) → residual (h+1) s (advance x d)

variable {x y : Record} {s : FilterId} {d : Letter}
  {h k m : ℕ} {P Q : Counts} {z : Bool}

theorem keeping (g : keep (h+1) s (advance x d)) : keep h (prev d s) x := by
  by_cases small : h ≤ 13
  · exact Or.inl small
  have a := g.resolve_left (by omega)
  rw [show h+1-5 = h-5+1 by omega] at a
  exact Or.inr (Terminal.high_back a)

theorem shortStep (t : 3 ≤ h) :
    front z (h+1) s y ↔ bound s y (h+1) ∧ keep (h+1) s y ∧
      ∃ x d, front z h (prev d s) x ∧ advance x d = y := by
  unfold front
  rw [show h+1-3 = h-3+1 by omega,reached_step]
  constructor
  · rintro ⟨⟨u,a,e,rfl⟩,b,c⟩
    exact ⟨b,c,u,a,⟨e,back b,keeping c⟩,rfl⟩
  rintro ⟨b,c,u,a,⟨e,_,_⟩,rfl⟩
  exact ⟨⟨u,a,e,rfl⟩,b,c⟩

theorem untrim (e : exitRow h s x) : covered h s x := by
  intro z
  obtain ⟨y,u,g⟩ := e z
  exact ⟨y,u.1,g⟩

theorem extendCover (t : 3 ≤ h) (e : covered h (prev d s) x) :
    covered (h+1) s (advance x d) := by
  intro z
  obtain ⟨y,u,g⟩ := e z
  rw [show h+1-3 = h-3+1 by omega]
  exact ⟨advance y d,(reached_step ..).mpr ⟨y,d,u,rfl⟩,shift g⟩

theorem splitRows (t : 3 ≤ h) (u : reached true (h-2) x)
    (b : bound s x h) : covered h s x ∨ residual h s x := by
  induction h, t using Nat.le_induction generalizing x s with
  | base =>
    by_cases e : exitRow 3 s x
    · exact Or.inl (untrim e)
    exact Or.inr (.start u b e)
  | succ h t ih =>
    by_cases e : exitRow (h+1) s x
    · exact Or.inl (untrim e)
    rw [show h+1-2 = h-2+1 by omega] at u
    obtain ⟨y,a,r,rfl⟩ := (reached_step ..).mp u
    rcases ih r (back b) with g|g
    · exact Or.inl (extendCover t g)
    exact Or.inr (.next g b e)

theorem origin (e : residual h s x) :
    3 ≤ h ∧ reached true (h-2) x ∧ bound s x h := by
  induction e with
  | start u b _ => exact ⟨le_rfl,u,b⟩
  | @next h s x d _ b _ ih =>
    rw [show h+1-2 = h-2+1 by omega]
    exact ⟨by omega,(reached_step ..).mpr ⟨x,d,ih.2.1,rfl⟩,b⟩

def remains (k : ℕ) (P Q : Counts) : Prop :=
  ∃ x, residual (3*k) 2 x ∧ out x P Q

def seen (z : Bool) (k : ℕ) (P Q : Counts) : Prop :=
  ∃ x, front z (3*k) 2 x ∧ out x P Q

def eligible (k : ℕ) (P Q : Counts) : Prop :=
  accepts true (3*k) P Q ∧ ∀ c, P c → c ≤ 3*k-3

theorem boundAt (cap : ∀ c, Q c → c ≤ k) (o : out x P Q) : bound 2 x (3*k) := by
  intro i u v c e
  have := cap c ((o.2 c).mpr ⟨i,u,v,e⟩)
  omega

theorem longRow (big : 4 ≤ k) (cap : ∀ c, Q c → c ≤ k)
    (a : eligible k P Q) : (∀ z, accepts z (3*k-3) P Q) ∨ remains k P Q := by
  obtain ⟨x,u,o⟩ := (Short.width true (m:=3*k-2) (by omega) le_rfl cap).mpr
    (show accepts true (3*k) P Q ∧ ∀ c, P c → c ≤ 3*k-2 from
      ⟨a.1,fun c e => by have := a.2 _ e; omega⟩)
  rcases splitRows (by omega) u (boundAt cap o) with c|r
  · left
    intro z
    obtain ⟨y,v,g⟩ := c z
    exact ⟨y,v,same (fun i p => (g i p).symm) o⟩
  exact Or.inr ⟨x,r,o⟩

theorem highRow (big : 4 ≤ k) (cap : ∀ c, Q c → c ≤ k)
    (near : ∃ c, P c ∧ 3*k ≤ c+6) (a : accepts z (3*k-3) P Q) : seen z k P Q := by
  obtain ⟨x,u,o⟩ := a
  obtain ⟨c,p,t⟩ := near
  obtain ⟨i,v,w,g⟩ := (o.1 _).mp p
  exact ⟨x,⟨u,boundAt cap o,Or.inr (Or.inr ⟨i,v,w,c,g,by omega⟩)⟩,o⟩

def exceptionSet (k : ℕ) (P Q : Counts) : Prop :=
  (P = gap (3*k-3) ∧ Q = gap k) ∨
    ∃ j, j+3 ≤ k ∧ P = body k j ∧ Q = omitted k j

theorem fitsLong (big : 4 ≤ k) (e : exceptionSet k P Q) :
    common (3*k-2) P Q ∧ eligible k P Q ∧ (∀ c, Q c → c ≤ k) ∧
      ∃ c, P c ∧ 3*k ≤ c+6 := by
  rcases e with ⟨rfl,rfl⟩ | ⟨j,hj,rfl,rfl⟩
  · exact ⟨family (by omega),⟨(gap_exact true (by omega)).mpr (by omega),
      fun _ h => h.2.2⟩,fun _ h => h.2.2,3*k-3,by unfold gap;omega,by omega⟩
  exact ⟨adjacent hj,⟨later true hj (by omega),fun _ h => by
    have := h.1.2;omega⟩,fun _ h => h.1.2,3*k-4,(top hj).1,by omega⟩

/-- The terminal language equality is a separate finite computation. -/
def comparison (z : Bool) (k : ℕ) : Prop :=
  ∀ P Q, (∀ c, Q c → c ≤ k) → (∀ c, P c → c ≤ 3*k-3) →
    (remains k P Q ∧ ¬ seen z k P Q ↔ exceptionSet k P Q)

theorem viaComparison (big : 4 ≤ k) (test : comparison z k)
    (cap : ∀ c, Q c → c ≤ k) :
    accepts z (3*k-3) P Q ↔ eligible k P Q ∧ ¬ exceptionSet k P Q := by
  constructor
  · intro a
    have e : eligible k P Q := ⟨Terminal.at_cutoff (by omega) (by omega) cap a,
      fun _ p => Terminal.length_needed a p⟩
    exact ⟨e,fun u => ((test P Q cap e.2).mpr u).2 (highRow big cap
      (fitsLong big u).2.2.2 a)⟩
  rintro ⟨e,v⟩
  rcases longRow big cap e with a|r
  · exact a z
  have g : seen z k P Q := by
    by_contra b
    exact v ((test P Q cap e.2).mp ⟨r,b⟩)
  obtain ⟨x,h,o⟩ := g
  exact ⟨x,h.1,o⟩

theorem firstLength (big : 4 ≤ k) (test : comparison z k)
    (u : exceptionSet k P Q) :
    accepts z m P Q ↔ 3*k-2 ≤ m := by
  obtain ⟨g,_,cap,c,p,t⟩ := fitsLong big u
  constructor
  · intro a
    have r := Terminal.length_needed a p
    by_contra b
    have l := Terminal.later (by omega) (by omega : m ≤ 3*k-3) a
    exact ((viaComparison big test cap).mp l).2 u
  exact fun l => Terminal.later (by omega) l (by_start z g)

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Early

import IntervalCertificates.JointTrace
import IntervalCertificates.JointShadowCheck

/- Follow any legal path, recording the endpoint and all rivals.
   No representative of a support is assumed canonical. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace
open Automaton
noncomputable section
variable {m n : ℕ} {w : Automaton.Word m}
    {p : Fin (m+1) → Vertex} {c : Fin m → Bool} {z : Bool} {i : Raw}

def scan {m : ℕ} : Automaton.Word m → (Fin (m+1) → Vertex) → (Fin m → Bool) → Raw :=
  Nat.rec (motive := fun r => Automaton.Word r → (Fin (r+1) → Vertex) →
    (Fin r → Bool) → Raw)
    (fun _ p _ => first (p 0))
    (fun r f w p c => next (f (init w) (init p) (init c))
      (w (Fin.last r)) (c (Fin.last r)) (p (Fin.last (r+1)))) m

theorem scanSnoc (d : Letter) (v : Vertex) (b : Bool) :
    scan (snoc w d) (snoc p v) (snoc c b) = next (scan w p c) d b v := by
  change next (scan (init (snoc w d)) (init (snoc p v)) (init (snoc c b)))
    (snoc w d (Fin.last m)) (snoc c b (Fin.last m)) (snoc p v (Fin.last (m+1))) = _
  rw [initSnoc, initSnoc, initSnoc, snocLast, snocLast, snocLast]

theorem scanCorrect (h : Path w p c) :
    vertex (scan w p c) = p (Fin.last m) ∧
    ∀ u t, seen (scan w p c) u t ↔ Shadow w p c u t := by
  induction m with
  | zero => exact ⟨firstVertex _,fun u t => (shadowZero w p c u t).symm⟩
  | succ m ih =>
    rw [← snocInit w, ← snocInit p, ← snocInit c] at h ⊢
    rw [pathSnoc] at h
    obtain ⟨a,r⟩ := ih h.1
    obtain ⟨_,e⟩ := h
    rw [← a] at e
    rw [scanSnoc,snocLast]
    refine ⟨vertexNext _ _ _ _ e,?_⟩
    intro u t
    rw [seenNext _ _ _ _ e,shadowSnoc]
    simp only [r]

def live (w : Automaton.Word m) (z : Bool) (i : Raw) (n : ℕ) : Prop :=
  ∃ p c, Path w p c ∧ (z = true → p 0 = 0) ∧ scan w p c = i ∧ cost c = n

theorem liveZero (w : Automaton.Word 0) :
    live w z i n ↔ (∃ v, (z = true → v = 0) ∧ first v = i) ∧ n = 0 := by
  constructor
  · rintro ⟨p,c,_,f,rfl,rfl⟩
    exact ⟨⟨_,f,rfl⟩,by simp [cost]⟩
  · rintro ⟨⟨v,h,rfl⟩,rfl⟩
    exact ⟨fun _ => v,Fin.elim0,fun j => Fin.elim0 j,h,rfl,by simp [cost]⟩

theorem startSnoc (v : Vertex) : snoc p v 0 = p 0 := snocCast p v 0

theorem liveSnoc (d : Letter) :
    live (snoc w d) z i n ↔ ∃ j b k v, live w z j k ∧ stepB d (vertex j) b v = true ∧
      next j d b v = i ∧ n = k + b.toNat := by
  constructor
  · rintro ⟨p,c,h,f,rfl,rfl⟩
    rw [← snocInit p, ← snocInit c] at h ⊢
    rw [pathSnoc] at h
    rw [scanSnoc, costSnoc]
    exact ⟨_,_,_,_,⟨init p,init c,h.1,f,rfl,rfl⟩,by
      rw [(scanCorrect h.1).1]; exact h.2,rfl,rfl⟩
  · rintro ⟨j,b,k,v,⟨p,c,h,f,rfl,rfl⟩,s,rfl,rfl⟩
    rw [(scanCorrect h).1] at s
    refine ⟨snoc p v,snoc c b,(pathSnoc ..).mpr ⟨h,s⟩,?_,scanSnoc ..,costSnoc _⟩
    rw [startSnoc]
    exact f

theorem allLive : spectrum w z false n ↔ ∃ i, live w z i n ∧ vertex i ≠ 0 := by
  constructor
  · rintro ⟨p,c,⟨h,f,g⟩,rfl,_⟩
    exact ⟨_,⟨p,c,h,g,rfl,rfl⟩,by rw [(scanCorrect h).1]; exact f⟩
  · rintro ⟨_,⟨p,c,h,g,rfl,rfl⟩,f⟩
    rw [(scanCorrect h).1] at f
    exact ⟨p,c,⟨h,f,g⟩,rfl,by simp⟩

theorem minimalLive : spectrum w z true n ↔
    ∃ i, live w z i n ∧ vertex i ≠ 0 ∧ ∀ u, seen i u true → u = 0 := by
  constructor
  · rintro ⟨p,c,⟨h,f,g⟩,rfl,a⟩
    obtain ⟨v,r⟩ := scanCorrect h
    exact ⟨_,⟨p,c,h,g,rfl,rfl⟩,by rw [v]; exact f,
      fun u e => (shadowAccepted g).mp (a rfl) u ((r u true).mp e)⟩
  · rintro ⟨_,⟨p,c,h,g,rfl,rfl⟩,f,a⟩
    obtain ⟨v,r⟩ := scanCorrect h
    rw [v] at f
    exact ⟨p,c,⟨h,f,g⟩,rfl,fun _ => (shadowAccepted g).mpr fun u e =>
      a u ((r u true).mpr e)⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace

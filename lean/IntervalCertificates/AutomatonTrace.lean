import IntervalCertificates.AutomatonPaths

/- Deterministic subset comparison. Each subset is a predicate on six
   states. The construction here keeps unreduced subsets and also keeps
   pairs of two empty subsets, which can never witness a distinction. -/
namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
open Finset
set_option maxHeartbeats 1300000

abbrev Sub := Fin 6 → Prop
abbrev Comparison := Sub → Sub → Prop
abbrev Word (m : ℕ) := Fin m → Fin 7

variable {m : ℕ} {α : Type}

def init (w : Fin (m+1) → α) : Fin m → α := fun i => w i.castSucc
def snoc (w : Fin m → α) (z : α) : Fin (m+1) → α := Fin.lastCases z w

@[simp] theorem snocLast (w : Fin m → α) (z : α) : snoc w z (Fin.last m) = z :=
  Fin.lastCases_last

@[simp] theorem snocCast (w : Fin m → α) (z : α) (i : Fin m) : snoc w z i.castSucc = w i :=
  Fin.lastCases_castSucc i

@[simp] theorem initSnoc (w : Fin m → α) (z : α) : init (snoc w z) = w := by
  funext i
  exact snocCast w z i

@[simp] theorem snocInit (w : Fin (m+1) → α) : snoc (init w) (w (Fin.last m)) = w := by
  funext i
  induction i using Fin.lastCases
  · exact snocLast _ _
  · exact snocCast _ _ _

def reach (w : Word m) (o : Fin (m+1) → Fin 4) (b : Fin m → Bool) : Sub :=
  fun q => ∃ p, Path w p b ∧ (∀ i, label (p i) = o i) ∧ p (Fin.last m) = q

def update (r : Sub) (k : Fin 7) (a : Fin 4) (b : Bool) : Sub :=
  fun q => label q = a ∧ ∃ p, r p ∧ stepB k p b q = true

theorem reachZero (w : Word 0) (o : Fin 1 → Fin 4) (b : Fin 0 → Bool) :
    reach w o b = fun q => label q = o 0 := by
  funext q
  apply propext
  constructor
  · rintro ⟨p,_,hp,rfl⟩
    exact hp 0
  · intro h
    exact ⟨fun _ => q,fun i => Fin.elim0 i,fun i => by fin_cases i; exact h,rfl⟩

theorem reachStep (w : Word (m+1)) (o : Fin (m+2) → Fin 4) (b : Fin (m+1) → Bool) :
    reach w o b = update (reach (init w) (init o) (init b))
      (w (Fin.last m)) (o (Fin.last (m+1))) (b (Fin.last m)) := by
  funext q
  apply propext
  constructor
  · rintro ⟨p,hp,hl,rfl⟩
    exact ⟨hl _,p (Fin.last m).castSucc,⟨init p,fun i => hp i.castSucc,
      fun i => hl i.castSucc,rfl⟩,hp (Fin.last m)⟩
  · rintro ⟨hq,r,⟨p,hp,hl,rfl⟩,hr⟩
    refine ⟨snoc p q,?_,?_,snocLast _ _⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        rw [snocCast,Fin.succ_last,snocLast]
        exact hr
      | cast i =>
        rw [snocCast,Fin.succ_castSucc,snocCast]
        exact hp i
    · intro i
      induction i using Fin.lastCases with
      | last => rw [snocLast]; exact hq
      | cast i => rw [snocCast]; exact hl i

def paired (w v : Word m) : Comparison :=
  fun r s => ∃ o b, reach w o b = r ∧ reach v o b = s

def start : Comparison :=
  fun r s => ∃ a, (fun q => label q = a) = r ∧ (fun q => label q = a) = s

def advance (C : Comparison) (x y : Fin 7) : Comparison :=
  fun r s => ∃ u v a b, C u v ∧ update u x a b = r ∧ update v y a b = s

theorem pairedZero (w v : Word 0) : paired w v = start := by
  funext r s
  apply propext
  constructor
  · rintro ⟨o,b,rfl,rfl⟩
    exact ⟨o 0,(reachZero _ _ _).symm,(reachZero _ _ _).symm⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨fun _ => a,fun _ => false,reachZero _ _ _,reachZero _ _ _⟩

theorem pairedStep (w v : Word (m+1)) : paired w v =
    advance (paired (init w) (init v)) (w (Fin.last m)) (v (Fin.last m)) := by
  funext r s
  apply propext
  constructor
  · rintro ⟨o,b,rfl,rfl⟩
    exact ⟨_,_,_,_,⟨init o, init b,rfl,rfl⟩,(reachStep w o b).symm,(reachStep v o b).symm⟩
  · rintro ⟨u,z,a,b,⟨os,bs,rfl,rfl⟩,rfl,rfl⟩
    refine ⟨snoc os a,snoc bs b,?_,?_⟩
    · rw [reachStep,initSnoc,initSnoc,snocLast,snocLast]
    · rw [reachStep,initSnoc,initSnoc,snocLast,snocLast]

end
end IntervalCertificates.Pentagons.Automaton

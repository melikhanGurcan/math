import IntervalCertificates.AutomatonDefs

namespace IntervalCertificates.Pentagons.Projection
open Automaton Finset
variable {m : ℕ}

def cost (b : Fin m → Bool) := (univ.filter fun i => b i = true).card

theorem splitCost (b : Fin (m+1) → Bool) :
    cost b = (b 0).toNat + cost (fun i : Fin m => b i.succ) := by
  unfold cost
  simp only [card_eq_sum_ones, sum_filter]
  rw [Fin.sum_univ_succ]
  cases e : b 0 <;> simp

def route (w : Fin m → Fin 7) (i : Fin 6) (n : ℕ) : Prop :=
  ∃ p b, Path w p b ∧ p (Fin.last m) ≠ 0 ∧ p 0 = i ∧ cost b = n

theorem zeroRoute (w : Fin 0 → Fin 7) (i : Fin 6) (n : ℕ) :
    route w i n ↔ i ≠ 0 ∧ n = 0 := by
  constructor
  · rintro ⟨p, b, _, h, rfl, rfl⟩
    exact ⟨h, by simp [cost]⟩
  · rintro ⟨h,rfl⟩
    exact ⟨fun _ => i, fun _ => false, fun j => Fin.elim0 j,h,rfl,by simp [cost]⟩

theorem openRoute (w : Fin (m+1) → Fin 7) (i : Fin 6) (n : ℕ) :
    route w i n ↔ ∃ j b k, stepB (w 0) i b j = true ∧
      route (fun r : Fin m => w r.succ) j k ∧ n = b.toNat + k := by
  constructor
  · rintro ⟨p, d, h, f, rfl, rfl⟩
    exact ⟨_, d 0, _, h 0, ⟨fun r : Fin (m+1) => p r.succ,
      fun r : Fin m => d r.succ,fun r => h r.succ,f,rfl,rfl⟩,splitCost d⟩
  · rintro ⟨j, b, k, e, ⟨p,d,h,f,rfl,rfl⟩,rfl⟩
    refine ⟨Fin.cons i p, Fin.cons b d,?_,?_,Fin.cons_zero ..,?_⟩
    · intro a
      cases a using Fin.cases with
      | zero => simpa using e
      | succ a =>
        rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
        exact h a
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact f
    · rw [splitCost, Fin.cons_zero]
      simp

end IntervalCertificates.Pentagons.Projection

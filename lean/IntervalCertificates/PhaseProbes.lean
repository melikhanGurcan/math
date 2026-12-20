import IntervalCertificates.PhaseMinimax

/- Four phases per clock. Only ten of their sixteen ordered pairs
   enter the obstruction to using fewer than four alternatives. -/
namespace IntervalCertificates.Acoustic.Phase
open Finset

def pattern (w : Fin 3) (i : Fin 4) : ℤ :=
  ![0,if w = 2 then 1 else 0,if w = 0 then 0 else 1,(w.val:ℤ)] i

def firstIndex : Fin 10 → Fin 4 := ![0,0,0,1,1,2,2,3,3,3]
def lastIndex : Fin 10 → Fin 4 := ![1,2,3,0,3,0,3,0,1,2]

def probes (w v : Fin 3) (d : ℤ) : Finset (Fin 10) :=
  univ.filter fun i => pattern w (firstIndex i) = d + pattern v (lastIndex i)

theorem inRange : ∀ w i, 0 ≤ pattern w i ∧ pattern w i ≤ 2 := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem finiteTable : ∀ (w v : Fin 3) (d : Fin 5),
    (w = 2 → v = 2 → d.val % 2 = 0) →
    (2 ≤ (w.val : ℤ) - (d.val - (2:ℤ)) ∨ 2 ≤ (d.val - (2:ℤ)) + v.val) →
      (probes w v (d.val - (2:ℤ))).card ≤ 3 := by
  decide +kernel

theorem fewProbes (w v : Fin 3) (d : ℤ)
    (even : w = 2 → v = 2 → d % 2 = 0)
    (gap : 2 ≤ (w.val : ℤ) - d ∨ 2 ≤ d + v.val) : (probes w v d).card ≤ 3 := by
  by_cases e : (probes w v d).Nonempty
  · obtain ⟨i,u⟩ := e
    have eq := (mem_filter.mp u).2
    have lo := inRange w (firstIndex i)
    have hi := inRange v (lastIndex i)
    let b : Fin 5 := ⟨(d+2).toNat,by omega⟩
    have y : (b.val:ℤ)-2 = d := by dsimp [b];omega
    have x := finiteTable w v b (fun f g => by have := even f g;omega)
    rw [y] at x
    exact x gap
  · rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    decide

end IntervalCertificates.Acoustic.Phase

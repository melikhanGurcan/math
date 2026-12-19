import IntervalCertificates.JointBlocks

namespace IntervalCertificates.Pentagons.Projection.Joint
open Automaton Prescribed Finset
noncomputable section
variable {m k : ℕ} {w : Prescribed.Word m} {z : Bool}

theorem thinCap (h : Thin w k) : Cap w z k := by
  rintro n ⟨p,b,g,rfl,e⟩
  obtain ⟨c,f,u,v⟩ := h p b g.1
  have sub : readRows p c ⊆ readRows p b := by
    rintro (i|i|i)
    · simp [readRows]
    · simp [readRows]
    · simpa [readRows] using v i
  have back := e rfl p c ⟨f,g.2⟩ sub
  refine le_trans (card_le_card ?_) u
  intro i hi
  have t : E i ∈ readRows p b := by simpa [E,readRows] using (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _,by simpa [E,readRows] using back t⟩

theorem payThree {a : Fin 7} {i : Fin 6} (e : stepB a i true 1 = true)
    (h : route w 5 m) : route (block a w) i (m+3) := by
  refine (first ..).mpr ⟨1,true,m+2,e,?_,by simp;omega⟩
  refine (first ..).mpr ⟨3,true,m+1,by decide,?_,by simp;omega⟩
  exact (first ..).mpr ⟨5,true,m,by decide,h,by simp;omega⟩

theorem repeatSix (k : ℕ) :
    ∃ w : Prescribed.Word (3*k), Thin w k ∧ route w 5 (3*k) := by
  induction k with
  | zero =>
    refine ⟨Fin.elim0,?_,(zeroRoute ..).mpr ⟨by decide,rfl⟩⟩
    exact fun p b h => ⟨b,h,by simp [cost],fun _ => id⟩
  | succ k ih =>
    obtain ⟨w,f,r⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨block 6 w,thinBlock _ f,payThree (by decide) r⟩

theorem fullWord (pos : 0 < k) :
    ∃ w : Prescribed.Word (3*k), Thin w k ∧ route w 0 (3*k) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨w,f,r⟩ := repeatSix k
    rw [Nat.mul_succ]
    exact ⟨block 5 w,thinBlock _ f,payThree (by decide) r⟩

theorem attains {t : Fin m → ℝ} (pos : 0 < k)
    (cap : ∀ n, counts (IrredAt t) n → n ≤ k)
    (full : counts (NormalAt t) (3*k)) : counts (IrredAt t) k := by
  by_contra missing
  have low : ∀ n, counts (IrredAt t) n → n ≤ k-1 := by
    intro n h
    have := cap n h
    have ne : n ≠ k := fun e => missing (e ▸ h)
    omega
  have := realWidth low full
  omega

/-- Every positive k attains the sharp factor three, on a shortest
    possible chain for a count of 3k. -/
theorem sharpWidth (pos : 0 < k) :
    ∃ t : Fin (3*k) → ℝ, counts (NormalAt t) (3*k) ∧ counts (IrredAt t) k ∧
      (∀ n, counts (IrredAt t) n → n ≤ k) ∧ (∀ n, counts (NormalAt t) n → n ≤ 3*k) := by
  obtain ⟨w,f,r⟩ := fullWord pos
  have a : counts (NormalAt (slope ∘ w)) (3*k) := by
    rw [routes,realized]
    exact ⟨0,r⟩
  have c : ∀ n, counts (IrredAt (slope ∘ w)) n → n ≤ k := by
    rw [← minimal,realized]
    exact thinCap f
  exact ⟨_,a,attains pos c a,c,fun _ h => countBound h⟩

end
end IntervalCertificates.Pentagons.Projection.Joint

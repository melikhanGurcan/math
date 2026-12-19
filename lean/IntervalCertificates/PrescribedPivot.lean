import IntervalCertificates.RealThreshold

/- A pivot is the first positive extra weight on a path starting at the
   absent state. When the pivot determines the count, an irreducible
   support with the same count can be extracted by retaining that row. -/
namespace IntervalCertificates.Pentagons.Projection.Prescribed
open Automaton Finset
noncomputable section
abbrev Word (m : ℕ) := Fin m → Fin 7
variable {m : ℕ} {w : Word m} {n : ℕ}

def put (a : Fin 7) (w : Word m) : Word (m + 1) := Fin.cons a w

theorem first (a : Fin 7) (w : Word m) (i : Fin 6) (n : ℕ) :
    route (put a w) i n ↔ ∃ j b k, stepB a i b j = true ∧
      route w j k ∧ n = b.toNat + k := by
  rw [openRoute]
  simp only [put,Fin.cons_succ,Fin.cons_zero]

def Starts (w : Word m) (r : Fin m) (n : ℕ) : Prop :=
  ∃ p b, Path w p b ∧ p (Fin.last m) ≠ 0 ∧ p 0 = 0 ∧
    (∀ i, i < r → b i = false) ∧ b r = true ∧ cost b = n

def Pivot (w : Word m) (n : ℕ) : Prop :=
  ∃ r, Starts w r n ∧ ∀ k, Starts w r k → k = n

theorem firstPivot {a : Fin 7} (take : ∃ j, stepB a 0 true j = true ∧ route w j n)
    (forced : ∀ j k, stepB a 0 true j = true → route w j k → k = n) :
    Pivot (put a w) (1+n) := by
  refine ⟨0,?_,?_⟩
  · obtain ⟨j,e,p,b,hp,hl,rfl,rfl⟩ := take
    refine ⟨Fin.cons 0 p,Fin.cons true b,?_,?_,Fin.cons_zero ..,
      fun i hi => False.elim (Fin.not_lt_zero i hi),Fin.cons_zero ..,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [put] using e
      | succ i =>
        rw [put,Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ,Fin.cons_succ,Fin.cons_succ]
        exact hp i
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact hl
    · rw [splitCost, Fin.cons_zero]
      simp
  · rintro k ⟨p,b,hp,hl,hz,_,hb,rfl⟩
    have f : stepB a 0 true (p (Fin.succ 0)) = true := by
      simpa [put,hz,hb] using hp 0
    rw [splitCost,hb]
    congr 1
    exact forced _ _ f ⟨fun i : Fin (m+1) => p i.succ,fun i : Fin m => b i.succ,
      fun i => by simpa only [put,Fin.cons_succ] using hp i.succ,hl,rfl,rfl⟩

theorem dormant (a : Fin 7) (i : Fin 6) :
    stepB a 0 false i = true ↔ i = 0 := by
  change (1 : ℕ).testBit i.val = true ↔ _
  fin_cases i <;> decide

theorem delay (a : Fin 7) (h : Pivot w n) : Pivot (put a w) n := by
  obtain ⟨r,⟨p,b,hp,hl,hz,he,hb,rfl⟩,force⟩ := h
  refine ⟨r.succ,?_,?_⟩
  · refine ⟨Fin.cons 0 p,Fin.cons false b,?_,?_,Fin.cons_zero ..,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa [put] using (dormant a _).mpr hz
      | succ i =>
        rw [put,Fin.castSucc_succ,Fin.cons_succ,Fin.cons_succ,Fin.cons_succ,Fin.cons_succ]
        exact hp i
    · rw [← Fin.succ_last,Fin.cons_succ]
      exact hl
    · intro i hi
      cases i using Fin.cases with
      | zero => exact Fin.cons_zero ..
      | succ i => exact (Fin.cons_succ ..).trans (he i ((Fin.succ_lt_succ_iff).mp hi))
    · exact (Fin.cons_succ ..).trans hb
    · rw [splitCost,Fin.cons_zero]
      simp
  · rintro k ⟨p',d,f,g,z,t,x,rfl⟩
    have u := t 0 (Fin.succ_pos r)
    have e : stepB a 0 false (p' (Fin.succ 0)) = true := by simpa [put,z,u] using f 0
    rw [splitCost,u]
    simp only [Bool.toNat_false,Nat.zero_add]
    exact force _ ⟨fun i : Fin (m+1) => p' i.succ,fun i : Fin m => d i.succ,
      fun i => by simpa only [put,Fin.cons_succ] using f i.succ,g,(dormant a _).mp e,
      fun i hi => t i.succ (Fin.succ_lt_succ_iff.mpr hi),x,rfl⟩

theorem extract {t : Fin m → ℝ} (h : Pivot (digit ∘ t) n) : counts (IrredAt t) n := by
  obtain ⟨r,⟨p,b,hp,hl,hz,he,hb,rfl⟩,force⟩ := h
  obtain ⟨u,hu,eq⟩ := supportPathIff.mpr ⟨p,b,hp,hl,rfl⟩
  have er : E r ∈ rows u := by rw [eq]; simp [E,readRows,hb]
  obtain ⟨v,hv,ev,sub⟩ := irreducibleContainingAt hu er
  obtain ⟨s,d,hs,fl,rs⟩ := supportPathIff.mp ⟨v,hv.1,rfl⟩
  rw [eq] at sub
  rw [← rs] at sub ev
  have z : s 0 = 0 := by
    have a : A 0 ∉ readRows p b := by simp [readRows,A,hz,label]
    have c : B 0 ∉ readRows p b := by simp [readRows,B,hz,label]
    have e : A 0 ∉ readRows s d := fun h => a (sub h)
    have f : B 0 ∉ readRows s d := fun h => c (sub h)
    simp [readRows,A,B] at e f
    generalize s 0 = y at *
    fin_cases y <;> simp [label] at *
  have early : ∀ i, i < r → d i = false := by
    intro i hi
    by_contra neq
    have e : E i ∈ readRows s d := by simp [readRows,E,neq]
    have := sub e
    simp [readRows,E,he i hi] at this
  have hd : d r = true := by simpa [readRows,E] using ev
  exact ⟨v,hv,(congrArg card (bitsOfRows rs.symm)).trans
    (force _ ⟨s,d,hs,fl,z,early,hd,rfl⟩)⟩

end
end IntervalCertificates.Pentagons.Projection.Prescribed

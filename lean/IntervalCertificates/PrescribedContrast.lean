import IntervalCertificates.PrescribedRange

namespace IntervalCertificates.Pentagons.Projection.Prescribed
open Automaton Finset
noncomputable section

def exampleWord : Word 2 := ![3,1]
def exampleSlopes := slope ∘ exampleWord
def sample : Fin 3 → Fin 6 := ![0,3,5]

theorem sampleWorks (b : Bool) : Path exampleWord sample ![true,b] := by
  intro i
  fin_cases i <;> cases b <;> decide

theorem bothPositions : counts (NormalAt exampleSlopes) 2 := by
  rw [routes,exampleSlopes,realized]
  exact ⟨0,sample,![true,true],sampleWorks true,by decide,rfl,by decide⟩

theorem collapsePair : ∀ i j k, stepB 3 i true j = true → stepB 1 j true k = true →
    j = 3 ∧ k = 5 := by
  decide +kernel

theorem noMinimalTwo : ¬ counts (IrredAt exampleSlopes) 2 := by
  rintro ⟨u,h,c⟩
  obtain ⟨p,b,hp,_,eq⟩ := supportPathIff.mp ⟨u,h.1,rfl⟩
  rw [exampleSlopes,realized] at hp
  have f : cost b = 2 := (congrArg card (bitsOfRows eq.symm)).symm.trans c
  have first : b 0 = true := by
    have g : ∀ d : Fin 2 → Bool, cost d = 2 → d 0 = true := by decide +kernel
    exact g b f
  have second : b 1 = true := by
    have g : ∀ d : Fin 2 → Bool, cost d = 2 → d 1 = true := by decide +kernel
    exact g b f
  have a : stepB 3 (p 0) true (p 1) = true := by simpa only [first] using (show stepB 3 (p 0) (b 0) (p 1) = true from hp 0)
  have d : stepB 1 (p 1) true (p 2) = true := by simpa only [second] using (show stepB 1 (p 1) (b 1) (p 2) = true from hp 1)
  obtain ⟨q,g⟩ := collapsePair _ _ _ a d
  have w : Path (digit ∘ exampleSlopes) sample ![true,false] := by
    rw [exampleSlopes,realized]
    exact sampleWorks false
  obtain ⟨v,hv,e⟩ := supportPathIff.mpr ⟨sample,![true,false],w,by decide,rfl⟩
  have sub : rows v ⊆ rows u := by
    rw [e,← eq]
    have g' : p ⟨2,by decide⟩ = 5 := g
    rintro (i|i|i)
    · fin_cases i <;> norm_num [readRows,sample,label,q,g']
      all_goals intro f; omega
    · fin_cases i <;> norm_num [readRows,sample,label,q,g']
      all_goals intro f; omega
    · fin_cases i <;> norm_num [readRows,first]
  have keep : E 1 ∈ rows u := by rw [← eq];simp [E,readRows,second]
  have := h.2 v hv sub keep
  rw [e] at this
  simp [E,readRows] at this

/-- The smallest length at which the two answers can differ. -/
theorem contrast : counts (NormalAt exampleSlopes) = Initial 2 ∧
    counts (IrredAt exampleSlopes) = Initial 1 := by
  have z := (shortZero exampleSlopes (by decide)).2
  have o := oneMinimal (twoGivesOne bothPositions)
  have low : ∀ i, i ≤ 1 → counts (IrredAt exampleSlopes) i := by
    intro i h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> assumption
  constructor
  · funext i
    refine propext ⟨countBound,?_⟩
    intro h
    unfold Initial at h
    by_cases k : i = 2
    · exact k.symm ▸ bothPositions
    obtain ⟨u,e,f⟩ := low i (by omega)
    exact ⟨u,e.1,f⟩
  · funext i
    refine propext ⟨?_,low i⟩
    rintro ⟨u,f,e⟩
    have le := countBound (show counts (NormalAt exampleSlopes) i from ⟨u,f.1,e⟩)
    have ne : i ≠ 2 := fun h => noMinimalTwo ⟨u,f,e.trans h⟩
    unfold Initial
    omega

theorem shorterEqual {m : ℕ} (l : m ≤ 1) (t : Fin m → ℝ) :
    counts (NormalAt t) = counts (IrredAt t) := by
  funext i
  refine propext ⟨?_,fun ⟨u,f,h⟩ => ⟨u,f.1,h⟩⟩
  intro e
  have := countBound e
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact (shortZero t (by omega)).2
  · exact oneMinimal e

end
end IntervalCertificates.Pentagons.Projection.Prescribed

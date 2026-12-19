import IntervalCertificates.MachinePairs

/- Test 0 asks whether exactly one mask is inhabited. Other tests
   allow this distinction to be detected after further input. -/
namespace IntervalCertificates.Pentagons.Automaton.Machine

structure Represents (C : Comparison) (d : Fin 25) : Prop where
  covers : ∀ r s, C r s → ∃ i j, r = decode i ∧ s = decode j
  tests : ∀ z : Fin 58, (pairSig d).testBit z.val = true ↔
    ∃ i j, C (decode i) (decode j) ∧ (signature i j).testBit z.val = true

private theorem labelLive (a : Fin 4) : inhabited (fun q => label q = a) :=
  (show ∀ a, ∃ q, label q = a by decide) a

theorem representsStart : Represents (prune start) 0 := by
  constructor
  · rintro _ _ ⟨_,_,⟨a,rfl,rfl⟩,_,rfl,rfl⟩
    exact ⟨_,_,initialCorrect a,initialCorrect a⟩
  · intro z
    rw [pairStart]
    constructor
    · rintro ⟨a,h⟩
      exact ⟨_,_,⟨_,_,⟨a,rfl,rfl⟩,.inl (labelLive a),initialCorrect a,initialCorrect a⟩,h⟩
    · rintro ⟨i,j,⟨_,_,⟨a,rfl,rfl⟩,_,hi,hj⟩,h⟩
      have ei := decodeInjective (hi.symm.trans (initialCorrect a))
      have ej := decodeInjective (hj.symm.trans (initialCorrect a))
      rw [ei,ej] at h
      exact ⟨a,h⟩

variable {C : Comparison} {d : Fin 25}

theorem Represents.accepts (hc : Represents C d) :
    equal C ↔ (pairSig d).testBit 0 = false := by
  constructor
  · intro h
    by_contra! g
    obtain ⟨i,j,k,hij⟩ := (hc.tests 0).mp (by simpa using g)
    have l := (decodeLive i).symm.trans ((h _ _ k).trans (decodeLive j))
    change (signature i j).testBit 0 = true at hij
    rw [(reverseZero i j).mpr l] at hij
    contradiction
  · intro h r s k
    obtain ⟨i,j,rfl,rfl⟩ := hc.covers r s k
    rw [decodeLive,decodeLive,← reverseZero]
    by_contra! g
    have u : (pairSig d).testBit 0 = true :=
      (hc.tests 0).mpr ⟨_,_,k,by simpa using g⟩
    rw [h] at u
    contradiction

theorem Represents.next (hc : Represents C d) (x y : Fin 7) :
    Represents (nextPair C x y) (advancePair d x y) := by
  constructor
  · rintro _ _ ⟨_,_,⟨r,s,a,b,h,rfl,rfl⟩,_,rfl,rfl⟩
    obtain ⟨i,j,rfl,rfl⟩ := hc.covers r s h
    exact ⟨_,_,visibleCorrect i x a b,visibleCorrect j y a b⟩
  · intro z
    rw [← pairStep,hc.tests]
    constructor
    · rintro ⟨i,j,h,k⟩
      obtain ⟨a,b,e⟩ := (reverseStep _ _ _ _ _).mp k
      have live : inhabited (update (decode i) x a b) ∨ inhabited (update (decode j) y a b) := by
        rw [← foldInhabited,← foldInhabited (update (decode j) y a b),
          visibleCorrect,visibleCorrect,decodeLive,decodeLive]
        by_contra! g
        rw [g.1,g.2,emptySignature] at e
        simp at e
      exact ⟨_,_,⟨_,_,⟨_,_,a,b,h,rfl,rfl⟩,live,
        visibleCorrect i x a b,visibleCorrect j y a b⟩,e⟩
    · rintro ⟨i,j,⟨_,_,⟨r,s,a,b,h,rfl,rfl⟩,_,hi,hj⟩,e⟩
      obtain ⟨u,v,rfl,rfl⟩ := hc.covers r s h
      have ei := decodeInjective (hi.symm.trans (visibleCorrect u x a b))
      have ej := decodeInjective (hj.symm.trans (visibleCorrect v y a b))
      exact ⟨_,_,h,(reverseStep _ _ _ _ _).mpr ⟨a,b, ei ▸ (ej ▸ e)⟩⟩

end IntervalCertificates.Pentagons.Automaton.Machine

import IntervalCertificates.AutomatonLex

/- Once the current label has been observed, the singleton state 5 may
   be replaced by singleton 4. It would be incorrect to merge them
   before observation since their visible labels differ. -/
namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
open scoped Classical
variable {m : ℕ} {w v : Word m}

def fold (r : Sub) : Sub :=
  if r = (fun i => i = 5) then (fun i => i = 4) else r

theorem foldInhabited (r : Sub) : inhabited (fold r) ↔ inhabited r := by
  unfold fold
  split
  · next h =>
      rw [h]
      exact ⟨fun _ => ⟨5,rfl⟩,fun _ => ⟨4,rfl⟩⟩
  · exact Iff.rfl

/-- A visible distinction now, but no distinction on future transitions. -/
theorem sameFuture :
    label 4 ≠ label 5 ∧
    ∀ (k : Fin 7) (b : Bool) (q : Fin 6), stepB k 4 b q = stepB k 5 b q := by decide

theorem foldUpdate (r : Sub) (k : Fin 7) (a : Fin 4) (b : Bool) :
    update (fold r) k a b = update r k a b := by
  unfold fold
  split
  · next h =>
      rw [h]
      funext q
      simp [update,sameFuture.2]
  · rfl

/-- Folding is applied to subsets, followed by deletion of pairs with
    neither component inhabited. -/
def prune (C : Comparison) : Comparison :=
  fun r s => ∃ u v, C u v ∧ (inhabited u ∨ inhabited v) ∧ fold u = r ∧ fold v = s

private theorem prev {r : Sub} {k : Fin 7} {a : Fin 4} {b : Bool}
    (h : inhabited (update r k a b)) : inhabited r := by
  obtain ⟨_,_,p,hp,_⟩ := h
  exact ⟨p,hp⟩

theorem pruneAdvance (C : Comparison) (x y : Fin 7) :
    prune (advance (prune C) x y) = prune (advance C x y) := by
  funext r s
  apply propext
  constructor
  · rintro ⟨_,_,⟨_,_,a,b,⟨u,v,h,_,rfl,rfl⟩,rfl,rfl⟩,k,rfl,rfl⟩
    rw [foldUpdate,foldUpdate] at k ⊢
    exact ⟨_,_,⟨u,v,a,b,h,rfl,rfl⟩,k,rfl,rfl⟩
  · rintro ⟨_,_,⟨u,v,a,b,h,rfl,rfl⟩,k,rfl,rfl⟩
    exact ⟨_,_,⟨fold u,fold v,a,b,⟨u,v,h,k.imp prev prev,rfl,rfl⟩,
      foldUpdate _ _ _ _,foldUpdate _ _ _ _⟩,k,rfl,rfl⟩

theorem pruneEqual (C : Comparison) : equal (prune C) ↔ equal C := by
  constructor
  · intro h r s e
    by_cases u : inhabited r ∨ inhabited s
    · exact (foldInhabited r).symm.trans
        ((h _ _ ⟨r,s,e,u,rfl,rfl⟩).trans (foldInhabited s))
    · exact ⟨fun hr => (u (.inl hr)).elim,fun hs => (u (.inr hs)).elim⟩
  · rintro h _ _ ⟨r,s,e,_,rfl,rfl⟩
    exact (foldInhabited r).trans ((h _ _ e).trans (foldInhabited s).symm)

def compareWords (w v : Word m) : Comparison := prune (paired w v)
def nextPair (r : Comparison) (x y : Fin 7) : Comparison := prune (advance r x y)

theorem compareZero (w v : Word 0) : compareWords w v = prune start := by
  rw [compareWords,pairedZero]

theorem compareStep (w v : Word (m+1)) :
    compareWords w v = nextPair (compareWords (init w) (init v))
      (w (Fin.last m)) (v (Fin.last m)) := by
  unfold compareWords nextPair
  rw [pruneAdvance,pairedStep]

theorem compareCorrect : equal (compareWords w v) ↔ family w = family v :=
  (pruneEqual _).trans pairedCorrect

theorem compareReal {s t : Fin m → ℝ} :
    equal (compareWords (digit ∘ s) (digit ∘ t)) ↔ SameSupports s t :=
  (pruneEqual _).trans realComparison

def candidates (w : Word m) : Comparison → Prop :=
  fun C => ∃ v, toLex v < toLex w ∧ compareWords w v = C

def nextCandidates (q : Comparison) (L : Comparison → Prop) (x : Fin 7) : Comparison → Prop :=
  fun C => (∃ y, y < x ∧ nextPair q x y = C) ∨
    ∃ r y, L r ∧ nextPair r x y = C

theorem candidatesZero (w : Word 0) : candidates w = fun _ => False := by
  funext C
  apply propext
  exact iff_false_intro fun ⟨_,⟨i,_⟩,_⟩ => Fin.elim0 i

private theorem fromEarlier (w : Word m) (C : Comparison) :
    candidates w C ↔ ∃ D, earlier w D ∧ prune D = C := by
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,⟨v,h,rfl⟩,rfl⟩
  · rintro ⟨_,⟨v,h,rfl⟩,rfl⟩
    exact ⟨v,h,rfl⟩

theorem candidatesStep (w : Word (m+1)) :
    candidates w = nextCandidates (compareWords (init w) (init w))
      (candidates (init w)) (w (Fin.last m)) := by
  funext C
  apply propext
  rw [fromEarlier,earlierStep]
  constructor
  · rintro ⟨_,⟨y,h,rfl⟩ | ⟨r,y,hr,rfl⟩,rfl⟩
    · exact .inl ⟨y,h,pruneAdvance _ _ _⟩
    · exact .inr ⟨_,y,(fromEarlier _ _).mpr ⟨_,hr,rfl⟩,pruneAdvance _ _ _⟩
  · rintro (⟨y,h,rfl⟩ | ⟨r,y,hr,rfl⟩)
    · exact ⟨_,.inl ⟨y,h,rfl⟩,(pruneAdvance _ _ _).symm⟩
    · obtain ⟨s,hs,rfl⟩ := (fromEarlier _ _).mp hr
      exact ⟨_,.inr ⟨s,y,hs,rfl⟩,(pruneAdvance _ _ _).symm⟩

def selected (w : Word m) : Prop := ∀ C, candidates w C → ¬ equal C

theorem selectedIff : selected w ↔ canonical w := by
  constructor
  · intro h C hc e
    exact h _ ((fromEarlier _ _).mpr ⟨C,hc,rfl⟩) ((pruneEqual _).mpr e)
  · intro h C hc e
    obtain ⟨D,hd,rfl⟩ := (fromEarlier _ _).mp hc
    exact h _ hd ((pruneEqual _).mp e)

end
end IntervalCertificates.Pentagons.Automaton

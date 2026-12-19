import IntervalCertificates.Words
import IntervalCertificates.Enumeration

/- Enumerate actual legal words. Project their costs only after proving
   that every word occurs once. This identifies the multiplicities in the
   numerical recurrence with the cardinalities of the original fibres. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset

variable {m : ℕ}

private def pairCost (p : Letter) : ℕ :=
  (if p ≠ .b then 1 else 0) + (if p ≠ .a then 1 else 0)

private def fee (p q : Letter) : ℕ := if paid p q then 1 else 0

private theorem expanded (w : Word m) :
    cost w = (∑ i, pairCost (w i)) + (∑ i : Fin m, fee (w i.castSucc) (w i.succ)) := by
  unfold cost footprint
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [usesFirst,usesSecond,usesExtra, pairCost, fee, sum_add_distrib, add_assoc]

private def push (p : Letter) (w : Word m) : Word (m+1) :=
  Fin.snoc (α := fun _ => Letter) w p

private def prior (w : Word (m+1)) : Word m :=
  Fin.init (α := fun _ => Letter) w

private def tip (w : Word m) := w (Fin.last m)

private theorem popPush (w : Word m) (p : Letter) : prior (push p w) = w :=
  Fin.init_snoc (α := fun _ => Letter) p w

private theorem pushPop (w : Word (m+1)) : push (tip w) (prior w) = w :=
  Fin.snoc_init_self (α := fun _ => Letter) w

private theorem injPush (p : Letter) : Function.Injective (push (m := m) p) := by
  intro u v h
  simpa only [popPush] using congrArg prior h

private theorem tipPush (w : Word m) (p : Letter) : tip (push p w) = p :=
  Fin.snoc_last (α := fun _ => Letter) p w

private theorem memPush (w : Word (m+1)) (p : Letter) (l : List (Word m)) :
    w ∈ l.map (push p) ↔ prior w ∈ l ∧ tip w = p := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact ⟨(popPush z p).symm ▸ hz,tipPush z p⟩
  · rintro ⟨hw,rfl⟩
    exact List.mem_map.mpr ⟨_, hw, pushPop w⟩

private theorem legalPrior (w : Word (m+1)) :
    Legal w ↔ Legal (prior w) ∧ ¬ (tip (prior w) = .a ∧ tip w = .b) := by
  unfold Legal
  rw [Fin.forall_fin_succ']
  simp only [prior, Fin.init, tip, Fin.succ_castSucc, Fin.succ_last]

private theorem costPush (w : Word m) (p : Letter) :
    cost (push p w) = cost w + (pairCost p + fee (tip w) p) := by
  let z := push p w
  rw [expanded, expanded, Fin.sum_univ_castSucc (fun i => pairCost (z i)),
      Fin.sum_univ_castSucc (fun i : Fin (m+1) => fee (z i.castSucc) (z i.succ))]
  simp only [z, push, tip, Fin.succ_castSucc, Fin.succ_last,
             Fin.snoc_castSucc, Fin.snoc_last]
  omega

private structure Tracks (p : Letter) (xs : List (Word m)) (ns : List ℕ) : Prop where
  distinct : xs.Nodup
  spec : ∀ w, w ∈ xs ↔ Legal w ∧ tip w = p
  values : xs.map cost = ns

variable {xs ys zs : List (Word m)} {ns ms ks : List ℕ}

private theorem separate {p q : Letter} (x : Tracks p xs ns) (y : Tracks q ys ms)
    (hpq : p ≠ q) : xs.Disjoint ys := by
  refine List.disjoint_left.mpr ?_
  intro w hw hw'
  exact hpq (((x.spec w).mp hw).2.symm.trans ((y.spec w).mp hw').2)

private theorem separateAll (x : Tracks .a xs ns) (y : Tracks .b ys ms)
    (z : Tracks .c zs ks) : (xs ++ (ys ++ zs)).Nodup := by
  refine x.distinct.append
    (y.distinct.append z.distinct (separate y z (by decide))) ?_
  refine List.disjoint_left.mpr ?_
  intro w hw h
  rcases List.mem_append.mp h with hy|hz
  · exact (List.disjoint_left.mp (separate x y (by decide))) hw hy
  · exact (List.disjoint_left.mp (separate x z (by decide))) hw hz

private theorem projected {p : Letter} (x : Tracks p xs ns) (q : Letter) :
    (xs.map (push q)).map cost = raiseCosts (pairCost q + fee p q) ns := by
  rw [← x.values]
  unfold raiseCosts
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro w hw
  simp only [Function.comp_apply, costPush, ((x.spec w).mp hw).2]

private theorem start (p : Letter) :
    Tracks (m := 0) p [fun _ => p] [pairCost p] := by
  constructor
  · simp
  · intro w
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun i => Fin.elim0 i, rfl⟩
    · rintro ⟨_, hw⟩
      funext i
      rw [show i = Fin.last 0 by apply Fin.ext; simp]
      exact hw
  · simp [expanded]

private theorem toA (x : Tracks .a xs ns) (y : Tracks .b ys ms)
    (z : Tracks .c zs ks) :
    Tracks .a ((xs ++ (ys ++ zs)).map (push .a))
      (raiseCosts 2 (ns ++ (ms ++ ks))) := by
  constructor
  · exact (separateAll x y z).map (injPush _)
  · intro w
    rw [memPush, List.mem_append, List.mem_append, x.spec, y.spec, z.spec, legalPrior]
    cases tip w <;> cases tip (prior w) <;> simp
  · rw [List.map_append, List.map_append, List.map_append, List.map_append,
        projected x, projected y, projected z]
    simp only [raiseCosts, List.map_append]
    rfl

private theorem toB (y : Tracks .b ys ms) (z : Tracks .c zs ks) :
    Tracks .b ((ys ++ zs).map (push .b))
      (raiseCosts 2 ms ++ raiseCosts 1 ks) := by
  constructor
  · exact (y.distinct.append z.distinct (separate y z (by decide))).map (injPush _)
  · intro w
    rw [memPush, List.mem_append, y.spec, z.spec, legalPrior]
    cases tip w <;> cases tip (prior w) <;> simp
  · rw [List.map_append, List.map_append, projected y, projected z]
    rfl

private theorem toC (x : Tracks .a xs ns) (y : Tracks .b ys ms)
    (z : Tracks .c zs ks) :
    Tracks .c ((xs ++ (ys ++ zs)).map (push .c))
      (raiseCosts 2 ns ++ raiseCosts 3 (ms ++ ks)) := by
  constructor
  · exact (separateAll x y z).map (injPush _)
  · intro w
    rw [memPush, List.mem_append, List.mem_append, x.spec, y.spec, z.spec, legalPrior]
    cases tip w <;> cases tip (prior w) <;> simp
  · rw [List.map_append, List.map_append, List.map_append, List.map_append,
        projected x, projected y, projected z]
    simp only [raiseCosts, List.map_append]
    rfl

private theorem labelled (m : ℕ) :
    ∃ xs ys zs : List (Word m), Tracks .a xs (enumerate m).1 ∧
      Tracks .b ys (enumerate m).2.1 ∧ Tracks .c zs (enumerate m).2.2 := by
  induction m with
  | zero => exact ⟨_, _, _, start .a, start .b, start .c⟩
  | succ m ih =>
    obtain ⟨xs, ys, zs, x, y, z⟩ := ih
    exact ⟨_, _, _, toA x y z, toB y z, toC x y z⟩

/-- The entire cost list is the projection of a list of all legal words,
    each appearing once. A repeated cost need not mean a repeated word. -/
theorem wordEnumeration (m : ℕ) :
    ∃ ws : List (Word m), ws.Nodup ∧ (∀ w, w ∈ ws ↔ Legal w) ∧
      ws.map cost = allCosts m := by
  obtain ⟨xs, ys, zs, x, y, z⟩ := labelled m
  refine ⟨_, separateAll x y z, ?_, ?_⟩
  · intro w
    rw [List.mem_append, List.mem_append, x.spec, y.spec, z.spec]
    cases tip w <;> simp
  · rw [List.map_append, List.map_append, x.values, y.values, z.values]
    rfl

/-- A count in the numerical list counts distinct legal words in the fibre
    of the support cost, including at costs other than the minimum. -/
theorem wordCard (m k : ℕ) : Nonempty (OptWord m k ≃ Fin ((allCosts m).count k)) := by
  obtain ⟨ws, nd, spec, values⟩ := wordEnumeration m
  let pred : Word m → Bool := fun w => cost w == k
  let vs := ws.filter pred
  have distinct : vs.Nodup := nd.filter pred
  have mem (w : Word m) : w ∈ vs ↔ Legal w ∧ cost w = k := by
    simp only [vs, pred, List.mem_filter, spec, beq_iff_eq]
  have size : vs.length = (allCosts m).count k := by
    rw [← values, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    rfl
  let f : Fin vs.length → OptWord m k :=
    fun i => ⟨vs.get i, (mem _).mp (vs.get_mem i)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact distinct.get_inj_iff.mp (congrArg Subtype.val h)
    · rintro ⟨w, hw⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem w).mpr hw)
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨(Equiv.ofBijective f hf).symm.trans (finCongr size)⟩

theorem finiteWords (m k : ℕ) : Finite (OptWord m k) := by
  obtain ⟨e⟩ := wordCard m k
  exact Finite.of_equiv _ e.symm

end
end IntervalCertificates.Pentagons

#print axioms IntervalCertificates.Pentagons.wordEnumeration
#print axioms IntervalCertificates.Pentagons.wordCard
#print axioms IntervalCertificates.Pentagons.finiteWords

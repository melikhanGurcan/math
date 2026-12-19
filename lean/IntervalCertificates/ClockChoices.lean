import IntervalCertificates.ClockEdges

/- Count supports in compressed coordinates. Row 23 serves only as
a redundant marker for a nonempty set of positive branches. A branch
index records both of its edge labels, whose multipliers agree. -/
namespace IntervalCertificates.Axis.DelayBox.Count.Clock
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {n : ℕ} {r d a b l h : ℝ}

abbrev Code (n : ℕ) := Labels × Finset (Fin n)

def lifted (n : ℕ) (r d a b l h : ℝ) : Finset (Code n) :=
  univ.filter (fun P => ∃ u p q x y, attains r d a b l h u p q ∧
    Flow (u 23) x y ∧ support u p q = P.1 ∧ used x = P.2)

theorem liftedIff (P : Code n) :
    P ∈ lifted n r d a b l h ↔
      P.1 ∈ family r d a b l h ∧ (23 ∈ P.1.1 ↔ P.2 ≠ ∅) := by
  simp only [lifted,family,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨u,p,q,x,y,hv,f,e,t⟩
    refine ⟨⟨u,p,q,hv,e⟩,?_⟩
    have z := (flowIff (hv.1.1 23) P.2).mp ⟨x,y,f,t⟩
    rw [← e]
    simpa only [support,mem_filter,mem_univ,true_and] using z
  · rintro ⟨⟨u,p,q,hv,e⟩,g⟩
    rw [← e] at g
    simp only [support,mem_filter,mem_univ,true_and] at g
    obtain ⟨x,y,f,t⟩ := (flowIff (hv.1.1 23) _).mpr g
    exact ⟨u,p,q,x,y,hv,f,e,t⟩

theorem marker (s : Choice) : (23 : Fin 26) ∈ (labels s).1 ↔ (0 : Fin 3) ∈ s.1 := by
  norm_num +decide [labels]

def available (n : ℕ) (A : Finset (Fin 3)) : Finset (Fin n) :=
  if 0 ∈ A then univ else ∅

abbrev Index (n : ℕ) := (Finset (Fin 3) × Finset (Fin n)) × Finset (Fin 4)

def indices (n : ℕ) (r d a b l h : ℝ) : Finset (Index n) :=
  (((active r d h).erase 0).powerset ×ˢ
    (available n (active r d h)).powerset).erase (∅,∅) ×ˢ (free r d a b l h).powerset

def choice (v : Index n) : Choice :=
  (if v.1.2 = ∅ then v.1.1 else insert 0 v.1.1, v.2)

def index (s : Choice) (T : Finset (Fin n)) : Index n := ((s.1.erase 0,T),s.2)

theorem indexOfChoice (s : Choice) (T : Finset (Fin n))
    (hs : s ∈ choices r d a b l h) (eq : 0 ∈ s.1 ↔ T ≠ ∅) :
    index s T ∈ indices n r d a b l h ∧ choice (index s T) = s := by
  obtain ⟨ne,sub,f⟩ := memChoices.mp hs
  have left : choice (index s T) = s := by
    refine Prod.ext ?_ rfl
    by_cases e : T = ∅
    · have h : 0 ∉ s.1 := fun i => eq.mp i e
      simp only [choice,index,if_pos e,erase_eq_of_notMem h]
    · simp only [choice,index,if_neg e,insert_erase (eq.mpr e)]
  refine ⟨mem_product.mpr ⟨mem_erase.mpr ⟨?_,mem_product.mpr
    ⟨mem_powerset.mpr (erase_subset_erase 0 sub),mem_powerset.mpr ?_⟩⟩,
      mem_powerset.mpr f⟩,left⟩
  · intro e
    apply ne
    have z := congrArg Prod.fst left
    rw [← z]
    simp only [choice,e,if_true]
  · change T ⊆ available n _
    by_cases e : T = ∅
    · rw [e]; exact empty_subset _
    · rw [available,if_pos (sub (eq.mpr e))]
      exact subset_univ _

theorem choiceOfIndex (v : Index n) (hv : v ∈ indices n r d a b l h) :
    choice v ∈ choices r d a b l h ∧
    (0 ∈ (choice v).1 ↔ v.1.2 ≠ ∅) ∧ index (choice v) v.1.2 = v := by
  rcases v with ⟨⟨s,t⟩,f⟩
  simp only [indices,mem_product,mem_erase,mem_powerset] at hv
  obtain ⟨⟨ne,sub,ht⟩,w⟩ := hv
  have x : 0 ∉ s := fun a => (mem_erase.mp (sub a)).1 rfl
  have y : s ⊆ active r d h := sub.trans (erase_subset ..)
  by_cases e : t = ∅
  · have z : s ≠ ∅ := fun k => ne (by rw [k,e])
    simp only [choice,index,if_pos e,memChoices,erase_eq_of_notMem x]
    exact ⟨⟨z,y,w⟩,iff_of_false x (not_not.mpr e),trivial⟩
  have z : 0 ∈ active r d h := by
    by_contra g
    rw [available,if_neg g] at ht
    exact e (Subset.antisymm ht (empty_subset _))
  simp only [choice,index,if_neg e,memChoices,erase_insert x]
  exact ⟨⟨insert_ne_empty _ _,insert_subset z y,w⟩,
    iff_of_true (mem_insert_self ..) e,trivial⟩

def encode (v : Index n) : Code n := (labels (choice v),v.1.2)

theorem liftedImage (n : ℕ) (hd : Domain r d a b l h) :
    lifted n r d a b l h = (indices n r d a b l h).image encode := by
  ext P
  rw [liftedIff,familyImage hd,mem_image,mem_image]
  constructor
  · rintro ⟨⟨s,hs,e⟩,eq⟩
    rw [← e,marker] at eq
    obtain ⟨g,j⟩ := indexOfChoice s P.2 hs eq
    refine ⟨_,g,Prod.ext ?_ rfl⟩
    exact (congrArg labels j).trans e
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hs,eq,_⟩ := choiceOfIndex v hv
    exact ⟨⟨_,hs,rfl⟩,(marker _).trans eq⟩

end
end IntervalCertificates.Axis.DelayBox.Count.Clock

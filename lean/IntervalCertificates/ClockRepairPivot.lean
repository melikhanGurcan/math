import IntervalCertificates.ClockRepairRadius

/- After all endpoint comparisons pass, a single active pair gives
   a complete separation test. Its two families of cuts are fixed
   independently of the radius at which the pair was found. -/
namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair
open Finset
noncomputable section

variable {I : Type} {A : Finset I} {a b s w : I → ℝ} {L U r x d t : ℝ} {p q i : I}

def satisfies (F : ℝ → ℝ → Prop) (r : ℝ) : Prop := ∀ d t, F d t → d ≤ t*r

def endpoints (A : Finset I) (a b s w : I → ℝ) (L U d t : ℝ) : Prop :=
  ∃ i ∈ A, ∃ j ∈ A, d = gap a b s L U i j ∧ t = w i+w j

def cuts (A : Finset I) (a b s w : I → ℝ) (p q : I) (d t : ℝ) : Prop :=
  ∃ i ∈ A,
    (s i < s p ∧ d = upper a b s i p q ∧ t = rate s w i p q) ∨
    (s q < s i ∧ d = lower a b s p q i ∧ t = rate s w p q i)

def activePair (A : Finset I) (a b s w : I → ℝ) (L r x : ℝ) (p q : I) : Prop :=
  p ∈ A ∧ q ∈ A ∧
  first A (fun i => a i-w i*r) (fun i => b i+w i*r) s L x ∧
  tight (fun i => a i-w i*r) (fun i => b i+w i*r) s p q x

theorem endpointLine (h : endpoints A a b s w L U d t) : line A a b s w L U d t :=
  Or.inr (Or.inl h)

theorem cutLine (hp : p ∈ A) (hq : q ∈ A) (pq : s p < s q)
    (h : cuts A a b s w p q d t) : line A a b s w L U d t := by
  obtain ⟨i,hi,(⟨le,u,v⟩ | ⟨le,u,v⟩)⟩ := h
  · exact Or.inr (Or.inr ⟨i,hi,p,hp,q,hq,le,pq,Or.inl u,v⟩)
  exact Or.inr (Or.inr ⟨p,hp,q,hq,i,hi,pq,le,Or.inr u,v⟩)

theorem upperExcess (h : activePair A a b s w L r x p q) (i : I) :
    upper a b s i p q - rate s w i p q*r =
      (s q-s p)*((a p-w p*r+s p*x) - (b i+w i*r+s i*x)) := by
  unfold upper rate
  linarith only [congrArg (fun y => (s p-s i)*y) h.2.2.2.2]

theorem lowerExcess (h : activePair A a b s w L r x p q) (i : I) :
    lower a b s p q i - rate s w p q i*r =
      (s q-s p)*((a i-w i*r+s i*x) - (b q+w q*r+s q*x)) := by
  unfold lower rate
  linarith only [congrArg (fun y => (s i-s q)*y) h.2.2.2.2]

theorem endpointStart (e : satisfies (endpoints A a b s w L U) r)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (le : s j ≤ s i) :
    a i-w i*r+s i*L ≤ b j+w j*r+s j*L := by
  have m := e _ _ ⟨i,hi,j,hj,rfl,rfl⟩
  simp only [gap,edge,if_neg (not_lt.mpr le)] at m
  linarith only [m]

theorem orderedHit (e : satisfies (endpoints A a b s w L U) r)
    (f : first A (fun i => a i-w i*r) (fun i => b i+w i*r) s L x)
    {i j : I} (hi : i ∈ A) (hj : j ∈ A) (le : s i ≤ s j) :
    a i-w i*r+s i*x ≤ b j+w j*r+s j*x := by
  rcases le.eq_or_lt with eq|lt
  · have m := endpointStart e hi hj eq.ge
    rw [eq] at m ⊢
    linarith only [m]
  exact f.2.1 i hi j hj lt

theorem startFit (lu : L ≤ U) (hr : 0 ≤ r)
    (e : satisfies (endpoints A a b s w L U) r)
    (f : first A (fun i => a i-w i*r) (fun i => b i+w i*r) s L L) :
    restored A a b s w L U r := by
  have hitAll : ∃ z, ∀ i ∈ A, hit (fun i => a i-w i*r) (fun i => b i+w i*r) s i L z := by
    apply common (l := fun i => a i-w i*r+s i*L) (r := fun i => b i+w i*r+s i*L)
    intro i hi j hj
    rcases lt_or_ge (s i) (s j) with lt | le
    · exact f.2.1 i hi j hj lt
    exact endpointStart e hi hj le
  obtain ⟨z,hz⟩ := hitAll
  exact ⟨hr,L,z,le_rfl,lu,hz⟩

theorem pivotPoint (e : satisfies (endpoints A a b s w L U) r)
    (h : activePair A a b s w L r x p q) (pass : satisfies (cuts A a b s w p q) r) :
    x ≤ U ∧ ∀ i ∈ A, hit (fun j => a j-w j*r) (fun j => b j+w j*r) s i x
      (a p-w p*r+s p*x) := by
  have ⟨hp,hq,f,pq,eq⟩ := h
  constructor
  · have m := e _ _ ⟨p,hp,q,hq,rfl,rfl⟩
    simp only [gap,edge,if_pos pq] at m
    by_contra! bad
    linarith only [m,eq,mul_pos (sub_pos.mpr pq) (sub_pos.mpr bad)]
  intro i hi
  constructor
  · change a i-w i*r+s i*x ≤ _
    rw [eq]
    rcases le_or_gt (s i) (s q) with le|lt
    · exact orderedHit e f hi hq le
    have m := pass _ _ ⟨i,hi,Or.inr ⟨lt,rfl,rfl⟩⟩
    by_contra! bad
    exact (sub_nonpos.mpr m).not_gt ((lowerExcess h i).symm ▸
      mul_pos (sub_pos.mpr pq) (sub_pos.mpr bad))
  rcases le_or_gt (s p) (s i) with le|lt
  · exact orderedHit e f hp hi le
  have m := pass _ _ ⟨i,hi,Or.inl ⟨lt,rfl,rfl⟩⟩
  by_contra! bad
  exact (sub_nonpos.mpr m).not_gt ((upperExcess h i).symm ▸
    mul_pos (sub_pos.mpr pq) (sub_pos.mpr bad))

theorem pivotCriterion (lu : L ≤ U) (hr : 0 ≤ r)
    (e : satisfies (endpoints A a b s w L U) r)
    (h : activePair A a b s w L r x p q) :
    restored A a b s w L U r ↔ satisfies (cuts A a b s w p q) r := by
  constructor
  · intro fit d t cut
    exact (weighted lu).mp fit d t (cutLine h.1 h.2.1 h.2.2.2.1 cut)
  intro pass
  obtain ⟨xu,hits⟩ := pivotPoint e h pass
  exact ⟨hr,x,_,h.2.2.1.1,xu,hits⟩

theorem failedPairExists (lu : L ≤ U) (hr : 0 ≤ r)
    (e : satisfies (endpoints A a b s w L U) r) (bad : ¬ restored A a b s w L U r) :
    ∃ x p q, L < x ∧ activePair A a b s w L r x p q ∧ ¬ satisfies (cuts A a b s w p q) r := by
  obtain ⟨x,f⟩ := firstExists A (fun i => a i-w i*r) (fun i => b i+w i*r) s L
  have lx : L < x := f.1.lt_of_ne (by
    intro eq
    subst x
    exact bad (startFit lu hr e f))
  rcases f.2.2 with eq | ⟨p,hp,q,hq,t⟩
  · exact (lx.ne eq.symm).elim
  have h : activePair A a b s w L r x p q := ⟨hp,hq,f,t⟩
  exact ⟨x,p,q,lx,h,bad ∘ (pivotCriterion lu hr e h).mpr⟩

end
end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock.Affine.Repair

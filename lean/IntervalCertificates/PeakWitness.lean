import IntervalCertificates.PeakCounts

/- Reconstruction at count four. Emissions at silent sites are irrelevant. -/
namespace IntervalCertificates.Acoustic.Peak
noncomputable section

def Explains (S : Finset Site) (u v : Label → ℝ) (W c : ℝ) (e : Site → ℝ) :=
  418 ≤ W ∧ W ≤ 430 ∧ -2 ≤ c ∧ c ≤ 2 ∧
  ∃ a b d f : Site → Label,
    (∀ i ∈ S, Timed u v W c i (a i) (b i) (d i) (f i) (e i)) ∧
    Full S a b ∧ Full S d f

/-- All compatible sets at count four, indexed by the two free signs. -/
def Cases (u : Label → ℝ) (S : Finset Site) :=
  (u = ![1,-1,-1,1,-1,1] ∧ (S = {1,2,3,4} ∨ S = {1,2,3,6})) ∨
  (u = ![1,-1,-1,1,-1,-1] ∧ S = {1,3,6,7}) ∨
  (u = ![1,-1,-1,-1,-1,1] ∧ S = {2,3,4,5})

def instant (i : Site) := emission i (if i < 3 then -2 else 2)

theorem instantValues :
    instant = ![300,456,636,300,336,408,432,492] := by
  funext i
  have g : ∀ j : Site, mark (direct j) + (if j < 3 then -2 else 2) - pos j =
      ![300,456,636,300,336,408,432,492] j := by decide +kernel
  have a := g i
  unfold instant emission
  split <;> rename_i q
  · rw [if_pos q] at a
    have w : (mark (direct i) : ℝ) + -2 - pos i =
        ((![300,456,636,300,336,408,432,492] i : ℤ) : ℝ) := by exact_mod_cast a
    rw [w]
    fin_cases i <;> norm_num
  · rw [if_neg q] at a
    have w : (mark (direct i) : ℝ) + 2 - pos i =
        ((![300,456,636,300,336,408,432,492] i : ℤ) : ℝ) := by exact_mod_cast a
    rw [w]
    fin_cases i <;> norm_num

variable {S : Finset Site} {u v : Label → ℝ} {i : Site} {y : ℝ}

theorem forcedTime (hu : ∀ j, |u j| ≤ 1)
    (h : Timed u v 424 0 i (direct i) (echo i) (direct i) (echo i) y)
    (p : Delay u 424 i) : y = instant i := by
  have g : (mark (echo i) : ℝ) - mark (direct i) + 2*pos i = target i := by
    exact_mod_cast (siteGeometry i).2.2
  have a := abs_le.mp h.1
  have b := abs_le.mp h.2.1
  unfold instant emission
  split
  · next t =>
    obtain ⟨x,z⟩ := (earlier hu p t).2 rfl
    have w : (target i : ℝ) = 420 := by simp [target,t]
    linarith
  · next t =>
    obtain ⟨x,z⟩ := (later hu p t).2 rfl
    have w : (target i : ℝ) = 428 := by simp [target,t]
    linarith

theorem sets (n : S.card = 4) (p : Leaves S) (q : Separated S)
    (x : 3 ∈ S) (z : 1 ∈ S ∨ 2 ∈ S)
    (r : u = ![1,-1,-1,if 1 ∈ S then 1 else -1,-1,if 2 ∈ S then 1 else -1]) :
    Cases u S := by
  obtain ⟨_,b,c,d,e⟩ := p
  obtain ⟨f,g,k⟩ := q
  have h0 : 0 ∉ S := fun a => (f a).1 x
  have same (T : Finset Site) (sub : T ⊆ S) (m : T.card = 4) : S = T :=
    (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  by_cases h1 : 1 ∈ S
  · by_cases h2 : 2 ∈ S
    · rw [if_pos h1,if_pos h2] at r
      refine Or.inl ⟨r,?_⟩
      by_cases h4 : 4 ∈ S
      · exact Or.inl (same {1,2,3,4} (by
          intro i y
          simp only [Finset.mem_insert,Finset.mem_singleton] at y
          rcases y with rfl|rfl|rfl|rfl
          · exact h1
          · exact h2
          · exact x
          · exact h4) (by decide))
      · have h6 : 6 ∈ S := by
          by_contra y
          rw [cardinality] at n
          simp [h0,h1,h2,x,h4,g h1,y,k h2] at n
        exact Or.inr (same {1,2,3,6} (by
          intro i y
          simp only [Finset.mem_insert,Finset.mem_singleton] at y
          rcases y with rfl|rfl|rfl|rfl
          · exact h1
          · exact h2
          · exact x
          · exact h6) (by decide))
    · rw [if_pos h1,if_neg h2] at r
      exact Or.inr (Or.inl ⟨r,same {1,3,6,7} (by
          intro i y
          simp only [Finset.mem_insert,Finset.mem_singleton] at y
          rcases y with rfl|rfl|rfl|rfl
          · exact h1
          · exact x
          · exact d.resolve_left h2
          · exact e.resolve_left h2)
        (by decide)⟩)
  · have h2 := z.resolve_left h1
    rw [if_neg h1,if_pos h2] at r
    exact Or.inr (Or.inr ⟨r,same {2,3,4,5} (by
          intro i y
          simp only [Finset.mem_insert,Finset.mem_singleton] at y
          rcases y with rfl|rfl|rfl|rfl
          · exact h2
          · exact x
          · exact b.resolve_left h1
          · exact c.resolve_left h1)
      (by decide)⟩)

theorem selected {W c : ℝ} {e : Site → ℝ}
    (hu : ∀ j, |u j| ≤ 1) (hv : ∀ j, |v j| ≤ 1) (n : S.card = 4)
    (h : Explains S u v W c e) :
    W = 424 ∧ c = 0 ∧ v = u ∧ Cases u S ∧ ∀ i ∈ S, e i = instant i := by
  obtain ⟨lo,hi,_,_,a,b,d,f,t,g,_⟩ := h
  have q (i) (x : i ∈ S) := assigned hu hv lo hi (t i x)
  have l (i) (x : i ∈ S) := (q i x).2.2.2.2.1
  have p : Leaves S := by
    apply incident
    intro j
    obtain ⟨i,x,r⟩ := g j
    rw [(q i x).1,(q i x).2.1] at r
    exact ⟨i,x,r⟩
  rcases necessary hu hv lo hi t g with z|z|⟨_,⟨_,_,_,_,_,_,vu⟩,rfl,rfl⟩
  · omega
  · omega
  have s := separate hu l
  rcases possibilities p s with z|z|⟨_,x,y⟩
  · omega
  · omega
  refine ⟨rfl,rfl,vu,sets n p s x y (pattern hu l p x),?_⟩
  intro i j
  have w := t i j
  obtain ⟨ha,hb,hd,hf,_⟩ := q i j
  rw [ha,hb,hd,hf] at w
  exact forcedTime hu w (l i j)

theorem caseData (p : Cases u S) :
    Full S direct echo ∧ ∀ i ∈ S, Extreme u i := by
  rcases p with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by unfold Full; decide,?_⟩ <;>
    intro i hi <;>
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi <;>
    rcases hi with rfl|rfl|rfl|rfl <;>
    first | exact Or.inl ⟨by decide,rfl,rfl⟩ | exact Or.inr ⟨by decide,rfl,rfl⟩

/-- A count-four explanation is determined by the table of active sites
    and their named instants. No constraints are placed on silent sites. -/
theorem exactFour {W c : ℝ} {e : Site → ℝ}
    (hu : ∀ j, |u j| ≤ 1) (hv : ∀ j, |v j| ≤ 1) (n : S.card = 4) :
    Explains S u v W c e ↔
      W = 424 ∧ c = 0 ∧ v = u ∧ Cases u S ∧ ∀ i ∈ S, e i = instant i := by
  refine ⟨selected hu hv n,?_⟩
  rintro ⟨rfl,rfl,rfl,p,g⟩
  obtain ⟨f,r⟩ := caseData p
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,
    direct,echo,direct,echo,?_,f,f⟩
  intro i x
  rw [g i x]
  unfold instant
  rcases r i x with ⟨z,a,b⟩|⟨z,a,b⟩ <;>
    apply place <;> norm_num [target,z,a,b]

end
end IntervalCertificates.Acoustic.Peak

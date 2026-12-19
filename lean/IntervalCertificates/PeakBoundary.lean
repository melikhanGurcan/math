import IntervalCertificates.PeakCover

/- A common reflector can place sites from both families only at
   W = 424. Then their direct and reflected shifts are forced. -/
namespace IntervalCertificates.Acoustic.Peak
noncomputable section

variable {S : Finset Site} {u v : Label → ℝ} {i : Site} {W : ℝ}

theorem earlier (hu : ∀ j, |u j| ≤ 1) (p : Delay u W i) (hi : i < 3) :
    W ≤ 424 ∧ (W = 424 → u (direct i) = -1 ∧ u (echo i) = 1) := by
  have x := (abs_le.mp (hu (direct i))).1
  have y := (abs_le.mp (hu (echo i))).2
  have t : (target i : ℝ) = 420 := by simp [target,hi]
  have q := (abs_le.mp p).2
  refine ⟨by linarith,fun e => ⟨by linarith,by linarith⟩⟩

theorem later (hu : ∀ j, |u j| ≤ 1) (p : Delay u W i) (hi : ¬i < 3) :
    424 ≤ W ∧ (W = 424 → u (direct i) = 1 ∧ u (echo i) = -1) := by
  have x := (abs_le.mp (hu (direct i))).2
  have y := (abs_le.mp (hu (echo i))).1
  have t : (target i : ℝ) = 428 := by simp [target,hi]
  have q := (abs_le.mp p).1
  refine ⟨by linarith,fun e => ⟨by linarith,by linarith⟩⟩

theorem separate (hu : ∀ j, |u j| ≤ 1) (h : ∀ i ∈ S, Delay u W i) :
    Separated S := by
  have no (a b : Site) (pa : a < 3) (pb : ¬b < 3)
      (same : direct a = direct b ∨ echo a = echo b) (sa : a ∈ S) (sb : b ∈ S) :
      False := by
    obtain ⟨p,r⟩ := earlier hu (h a sa) pa
    obtain ⟨q,s⟩ := later hu (h b sb) pb
    have e := le_antisymm p q
    rcases same with t|t
    · have f := (r e).1
      rw [t,(s e).1] at f
      norm_num at f
    · have f := (r e).2
      rw [t,(s e).2] at f
      norm_num at f
  refine ⟨fun x => ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact no 0 3 (by decide) (by decide) (Or.inl rfl) x
  · exact no 0 4 (by decide) (by decide) (Or.inl rfl) x
  · exact no 0 5 (by decide) (by decide) (Or.inl rfl) x
  · exact no 0 6 (by decide) (by decide) (Or.inl rfl) x
  · exact no 0 7 (by decide) (by decide) (Or.inl rfl) x
  · exact no 1 5 (by decide) (by decide) (Or.inr rfl)
  · exact no 2 7 (by decide) (by decide) (Or.inr rfl)

theorem mixedWall (hu : ∀ j, |u j| ≤ 1) (h : ∀ i ∈ S, Delay u W i)
    (x : 3 ∈ S) (y : 1 ∈ S ∨ 2 ∈ S) : W = 424 := by
  refine le_antisymm ?_ (later hu (h 3 x) (by decide)).1
  rcases y with y|y
  · exact (earlier hu (h 1 y) (by decide)).1
  · exact (earlier hu (h 2 y) (by decide)).1

/-- The same active sites force both perturbation vectors. -/
theorem pattern (hu : ∀ j, |u j| ≤ 1) (h : ∀ i ∈ S, Delay u 424 i)
    (p : Leaves S) (x : 3 ∈ S) :
    u = ![1,-1,-1,if 1 ∈ S then 1 else -1,-1,if 2 ∈ S then 1 else -1] := by
  obtain ⟨_,b,c,d,e⟩ := p
  funext j
  fin_cases j
  · exact ((later hu (h 3 x) (by decide)).2 rfl).1
  · exact ((later hu (h 3 x) (by decide)).2 rfl).2
  · rcases b with g|g
    · exact ((earlier hu (h 1 g) (by decide)).2 rfl).1
    · exact ((later hu (h 4 g) (by decide)).2 rfl).2
  · change u 3 = if 1 ∈ S then 1 else -1
    split
    · next g => exact ((earlier hu (h 1 g) (by decide)).2 rfl).2
    · next g => exact ((later hu (h 5 (c.resolve_left g)) (by decide)).2 rfl).2
  · rcases d with g|g
    · exact ((earlier hu (h 2 g) (by decide)).2 rfl).1
    · exact ((later hu (h 6 g) (by decide)).2 rfl).2
  · change u 5 = if 2 ∈ S then 1 else -1
    split
    · next g => exact ((earlier hu (h 2 g) (by decide)).2 rfl).2
    · next g => exact ((later hu (h 7 (e.resolve_left g)) (by decide)).2 rfl).2

theorem mixedClock {c e : ℝ} (h : Timed u v 424 c 3 0 1 0 1 e)
    (h0 : u 0 = 1) (h1 : u 1 = -1) (hv : v = u) :
    e = 300 ∧ c = 0 := by
  subst v
  have m : (mark 0 : ℝ) = 500 := by norm_num [mark]
  have n : (mark 1 : ℝ) = 524 := by norm_num [mark]
  have g : (pos 3 : ℝ) = 202 := by rw [show pos 3 = 202 by rfl]; norm_num
  obtain ⟨a,b,d,f⟩ := h
  have a := abs_le.mp a
  have b := abs_le.mp b
  have d := abs_le.mp d
  have f := abs_le.mp f
  constructor <;> linarith

/-- In particular every four-site explanation forces a unique pair of
    real parameters, even though all four label maps are initially free. -/
theorem necessary {a b d f : Site → Label} {c : ℝ} {e : Site → ℝ}
    (hu : ∀ j, |u j| ≤ 1) (hv : ∀ j, |v j| ≤ 1)
    (lo : 418 ≤ W) (hi : W ≤ 430)
    (h : ∀ i ∈ S, Timed u v W c i (a i) (b i) (d i) (f i) (e i))
    (g : Full S a b) :
    S.card = 3 ∨ S.card = 5 ∨
      S.card = 4 ∧ Boundary u v ∧ W = 424 ∧ c = 0 := by
  have q (i) (x : i ∈ S) := assigned hu hv lo hi (h i x)
  have l (i) (x : i ∈ S) := (q i x).2.2.2.2.1
  have r (i) (x : i ∈ S) := (q i x).2.2.2.2.2
  have p : Leaves S := by
    apply incident
    intro j
    obtain ⟨i,x,t⟩ := g j
    rw [(q i x).1,(q i x).2.1] at t
    exact ⟨i,x,t⟩
  rcases possibilities p (separate hu l) with z|z|⟨z,x,y⟩
  · exact Or.inl z
  · exact Or.inr (Or.inl z)
  have hw := mixedWall hu l x y
  subst W
  have pu := pattern hu l p x
  have pv := pattern hv r p x
  have vu := pv.trans pu.symm
  have t := h 3 x
  obtain ⟨ha,hb,hd,hf,_⟩ := q 3 x
  rw [ha,hb,hd,hf] at t
  have hc := mixedClock t (by rw [pu]; rfl) (by rw [pu]; rfl) vu
  refine Or.inr (Or.inr ⟨z,?_,rfl,hc.2⟩)
  refine ⟨_,_,?_,?_,?_,pu,vu⟩
  · split <;> simp
  · split <;> simp
  · rcases y with y|y <;> simp [y]

end
end IntervalCertificates.Acoustic.Peak

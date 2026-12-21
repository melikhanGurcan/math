import IntervalCertificates.PairedMeanNegative

/- The lower bound counts only distinct zero-slack shares. An interior
   zero forces the whole cell to use the corresponding constant rule. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio.Mean
open Finset
noncomputable section

variable {ι : Type*} {p e : ι → ℝ} {g k x y l u : ℝ} {aff : Bool} {n : ℕ}

def Touch (p e : ι → ℝ) (l u : ℝ) (i : ι) :=
  e i = 0 ∧ l < ratio (p i) ∧ ratio (p i) < u

theorem forcedConstant {D N : Line} {E : ℝ}
    (hc : Checked (clearCost g k x E D N) l u)
    (hx : x < 1) (hE : E = 0) (a : l < ratio x) (b : ratio x < u) :
    val N l + (k*x-g)*val D l = 0 := by
  have z : clearCost g k x E D N (ratio x) = 0 := by
    rw [clearCost,hE,devEq hx,sub_self]
    ring
  have t := checkedInteriorZero hc a b z l
  rw [clearCost,hE,mul_zero,zero_mul,zero_add,devEq hx] at t
  exact (mul_eq_zero.mp t).resolve_left
    (mul_ne_zero (sub_pos.mpr hx).ne' (sub_neg.mpr a).ne)

theorem uniqueTouch (hp : ∀ i, p i < 1) (hk : k ≠ 0) (c : Cell p e g k aff l u)
    {i j : ι} (a : Touch p e l u i) (b : Touch p e l u j) : p i = p j := by
  obtain ⟨D,N,_,pos,_,test⟩ := c
  have h := forcedConstant (test i) (hp i) a.1 a.2.1 a.2.2
  have t := forcedConstant (test j) (hp j) b.1 b.2.1 b.2.2
  have eq : k*(p i-p j)*val D l = 0 := by linarith only [h,t]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right
    pos.ne')).resolve_left hk)

theorem interiorCount (hp : ∀ i, p i < 1) (hk : k ≠ 0)
    (h : Pieces (Cell p e g k aff) l u n) :
    ∃ S : Finset ℝ, S.card < 2*n ∧ ∀ i, Touch p e l u i → p i ∈ S := by
  classical
  induction h with
  | @leaf l u _ c =>
    by_cases a : ∃ i, Touch p e l u i
    · obtain ⟨i,hi⟩ := a
      exact ⟨{p i},by simp,fun j hj => mem_singleton.mpr (uniqueTouch hp hk c hj hi)⟩
    exact ⟨∅,by simp,fun j hj => (a ⟨_,hj⟩).elim⟩
  | @join a t b m q _ _ left right =>
    obtain ⟨A,ca,ha⟩ := left
    obtain ⟨B,cb,hb⟩ := right
    refine ⟨insert (t/(1+t)) (A ∪ B),?_,fun i h => ?_⟩
    · have := card_union_le A B
      have := card_insert_le (t/(1+t)) (A ∪ B)
      omega
    rcases lt_trichotomy (ratio (p i)) t with e|e|e
    · exact mem_insert_of_mem (mem_union_left _ (ha i ⟨h.1,h.2.1,e⟩))
    · apply mem_insert.mpr
      left
      rw [← e]
      have pos : (1-p i)*(1+ratio (p i)) = 1 := by
        rw [mul_add,ratio,mul_div_cancel₀ _ (sub_pos.mpr (hp i)).ne']
        ring
      have ne : 1+ratio (p i) ≠ 0 := right_ne_zero_of_mul
        (show (1-p i)*(1+ratio (p i)) ≠ 0 from pos.symm ▸ one_ne_zero)
      apply (eq_div_iff ne).mpr
      have eq := devEq (hp i) (ratio (p i))
      unfold dev at eq
      linarith only [eq]
    exact mem_insert_of_mem (mem_union_right _ (hb i ⟨h.1,e,h.2.2⟩))

theorem negativeLower [Fintype ι] (hp : ∀ i, p i < 1)
    (hk : k ≠ 0) (tight : ∀ i, e i = 0)
    (box : ∀ i, l ≤ ratio (p i) ∧ ratio (p i) ≤ u)
    (h : Pieces (Cell p e g k aff) l u n) :
    count (univ.image p).card ≤ n := by
  classical
  obtain ⟨S,c,hs⟩ := interiorCount hp hk h
  have sub : univ.image p ⊆ insert (l/(1+l)) (insert (u/(1+u)) S) := by
    intro t m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have atSelf : p i = ratio (p i)/(1+ratio (p i)) := by
      have eq := devEq (hp i) (ratio (p i))
      unfold dev at eq
      have ne : 1+ratio (p i) ≠ 0 := by
        intro bad
        rw [bad,mul_zero] at eq
        linarith
      apply (eq_div_iff ne).mpr
      linarith
    rcases (box i).1.eq_or_lt with a|a
    · exact mem_insert.mpr (.inl (by rw [a]; exact atSelf))
    apply mem_insert_of_mem
    rcases (box i).2.eq_or_lt with b|b
    · exact mem_insert.mpr (.inl (by rw [← b]; exact atSelf))
    exact mem_insert_of_mem (hs i ⟨tight i,a,b⟩)
  have := card_le_card sub
  have := card_insert_le (l/(1+l)) (insert (u/(1+u)) S)
  have := card_insert_le (u/(1+u)) S
  have := atLeastOne h
  unfold count
  omega

theorem negativeSharp [Fintype ι] (hp : ∀ i, p i < 1) (hk : k < 0)
    (lo : ∃ i, p i = x) (hi : ∃ i, p i = y)
    (bounds : ∀ i, x ≤ p i ∧ p i ≤ y) (g : ℝ) (aff : Bool) :
    let P := Cell p (fun _ => 0) g k aff
    let K := (univ.image p).card
    Pieces P (ratio x) (ratio y) (count K) ∧
      ∀ n, Pieces P (ratio x) (ratio y) n → count K ≤ n := by
  have hx : x < 1 := by rw [← lo.choose_spec]; exact hp _
  have hy : y < 1 := by rw [← hi.choose_spec]; exact hp _
  exact ⟨negativeUpper (fun _ => le_rfl) hk.le hy lo hi bounds,
    fun _ cert => negativeLower hp hk.ne (fun _ => rfl) (fun i =>
      ⟨(ratioOrder hx (hp i)).mpr (bounds i).1,
      (ratioOrder (hp i) hy).mpr (bounds i).2⟩) cert⟩

end
end IntervalCertificates.Acoustic.Paired.Ratio.Mean

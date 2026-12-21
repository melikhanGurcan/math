import IntervalCertificates.PairedMeanPositive

/- Every second distinct share serves as a pivot. Covers allow repeated
   shares, rows with arbitrary nonnegative slack, and singleton ranges. -/
namespace IntervalCertificates.Acoustic.Paired.Ratio.Mean
open Finset
noncomputable section

variable {ι : Type*} {p e : ι → ℝ} {g k x y a : ℝ} {aff : Bool}

theorem constAt (hx : x < 1) (g k a t E : ℝ) :
    (1-x)*clearCost g k t E unitLine ⟨g-k*a,0⟩ (ratio x) =
    E+(-k)*(x-t)*(a-t) := by
  rw [unitCost,atShare hx]
  unfold err val
  dsimp
  ring

theorem bridgeCell (hx : x < 1) (hy : y < 1)
    (left : ∀ i, 0 ≤ e i+(-k)*(x-p i)*(a-p i))
    (right : ∀ i, 0 ≤ e i+(-k)*(y-p i)*(a-p i)) :
    Cell p e g k aff (ratio x) (ratio y) := by
  refine ⟨unitLine,⟨g-k*a,0⟩,fun _ => rfl,by simp [unitLine,val],
    by simp [unitLine,val],fun i => ?_⟩
  apply affineCheck (e i - p i * (k*p i-k*a)) (e i + (1-p i)*(k*p i-k*a))
  · intro r
    rw [unitCost]
    unfold cost dev val
    dsimp
    ring
  · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hx)
    rw [constAt hx]
    exact left i
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hy)
  rw [constAt hy]
  exact right i

theorem negativePiece (he : ∀ i, 0 ≤ e i) (hk : k ≤ 0) (hy : y < 1)
    (xa : x ≤ a) (ay : a ≤ y) (gap : ∀ i, p i ≤ x ∨ p i = a ∨ y ≤ p i) :
    Pieces (Cell p e g k aff) (ratio x) (ratio y) 1 := by
  have hx := (xa.trans ay).trans_lt hy
  have ok (z : ℝ) (l : x ≤ z) (u : z ≤ y) (i : ι) :
      0 ≤ e i+(-k)*(z-p i)*(a-p i) := by
    rw [mul_assoc]
    apply add_nonneg (he i) (mul_nonneg (neg_nonneg.mpr hk) _)
    rcases gap i with h|h|h
    · exact mul_nonneg (sub_nonneg.mpr (h.trans l)) (sub_nonneg.mpr (h.trans xa))
    · simp [h]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (u.trans h))
      (sub_nonpos.mpr (ay.trans h))
  exact .leaf ((ratioOrder hx hy).mpr (xa.trans ay))
    (bridgeCell hx hy (ok x le_rfl (xa.trans ay)) (ok y (xa.trans ay) le_rfl))

def count (K : ℕ) := max 1 (K/2)

theorem suffixCover (P : ℝ → ℝ → Prop) (T : Finset ℝ)
    (piece : ∀ {x a y}, x ∈ T → a ∈ T → y ∈ T → x ≤ a → a ≤ y →
      (∀ t ∈ T, t ≤ x ∨ t = a ∨ y ≤ t) → Pieces P (ratio x) (ratio y) 1)
    (S : Finset ℝ) (sub : S ⊆ T) (x : ℝ) (first : x ∈ S) (last : y ∈ S)
    (bounds : ∀ t ∈ S, x ≤ t ∧ t ≤ y) (rest : ∀ t ∈ T, t ≤ x ∨ t ∈ S) :
    Pieces P (ratio x) (ratio y) (count S.card) := by
  classical
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    have c := card_erase_add_one first
    have ord := (bounds y last).1
    by_cases ha : (S.erase x).Nonempty
    · obtain ⟨a,ma,small⟩ := exists_min_image _ id ha
      have ⟨xa,ay⟩ := bounds a (mem_erase.mp ma).2
      have c' := card_erase_add_one ma
      let U := (S.erase x).erase a
      have cells (i) (mi : i ∈ T) : i ≤ x ∨ i = a ∨ i ∈ U := by
        rcases le_or_gt i x with h|h
        · exact .inl h
        have m := mem_erase.mpr ⟨h.ne',(rest i mi).resolve_left h.not_ge⟩
        by_cases eq : i = a
        · exact .inr (.inl eq)
        exact .inr (.inr (mem_erase.mpr ⟨eq,m⟩))
      by_cases hz : U.Nonempty
      · obtain ⟨z,mz,sm⟩ := exists_min_image _ id hz
        have smaller : U ⊂ S := (erase_ssubset ma).trans (erase_ssubset first)
        have az : a ≤ z := small z (mem_erase.mp mz).2
        have zy := (bounds z (smaller.1 mz)).2
        have lead : Pieces P (ratio x) (ratio z) 1 := by
          apply piece (sub first) (sub (mem_erase.mp ma).2) (sub (smaller.1 mz)) xa az
          exact fun i mi => (cells i mi).imp_right (fun q => q.imp_right (sm _))
        by_cases eq : z = y
        · have card : U.card = 1 := by
            have h : U = {z} := by
              ext t
              rw [mem_singleton]
              exact ⟨fun m => le_antisymm (by rw [eq]; exact (bounds t (smaller.1 m)).2)
                (sm t m),fun e => e.symm ▸ mz⟩
            rw [h,card_singleton]
          change U.card + 1 = _ at c'
          rw [eq] at lead
          rw [show count S.card = 1 by unfold count; omega]
          exact lead
        have my : y ∈ U := mem_erase.mpr ⟨(az.trans_lt (lt_of_le_of_ne zy eq)).ne',
          mem_erase.mpr ⟨((xa.trans az).trans_lt (lt_of_le_of_ne zy eq)).ne',last⟩⟩
        have suffix := ih _ smaller (smaller.1.trans sub) z mz my
          (fun t m => ⟨sm t m,(bounds t (smaller.1 m)).2⟩) (fun i mi => by
            rcases cells i mi with h|h|h
            · exact .inl (h.trans (xa.trans az))
            · exact .inl (h.trans_le az)
            exact .inr h)
        have n := one_lt_card.mpr ⟨z,mz,y,my,eq⟩
        change U.card + 1 = _ at c'
        rw [show count S.card = 1 + count U.card by unfold count; omega]
        exact .join lead suffix
      have card : U.card = 0 := by rw [not_nonempty_iff_eq_empty.mp hz,card_empty]
      change U.card + 1 = _ at c'
      rw [show count S.card = 1 by unfold count; omega]
      apply piece (sub first) (sub (mem_erase.mp ma).2) (sub last) xa ay
      exact fun i mi => (cells i mi).imp_right (fun q => q.imp_right (fun m => (hz ⟨_,m⟩).elim))
    have card : (S.erase x).card = 0 := by rw [not_nonempty_iff_eq_empty.mp ha,card_empty]
    rw [show count S.card = 1 by unfold count; omega]
    apply piece (sub first) (sub first) (sub last) (le_refl x) ord
    intro i mi
    left
    by_contra! h
    exact ha ⟨_,mem_erase.mpr ⟨h.ne',(rest i mi).resolve_left h.not_ge⟩⟩


theorem negativeUpper [Fintype ι] (he : ∀ i, 0 ≤ e i) (hk : k ≤ 0)
    (hy : y < 1) (lo : ∃ i, p i = x) (hi : ∃ i, p i = y)
    (bounds : ∀ i, x ≤ p i ∧ p i ≤ y) :
    Pieces (Cell p e g k aff) (ratio x) (ratio y) (count (univ.image p).card) := by
  apply suffixCover _ (univ.image p) _ _ (Subset.refl _)
  · exact mem_image.mpr ⟨lo.choose,mem_univ _,lo.choose_spec⟩
  · exact mem_image.mpr ⟨hi.choose,mem_univ _,hi.choose_spec⟩
  · intro t mt
    obtain ⟨i,_,rfl⟩ := mem_image.mp mt
    exact bounds i
  · exact fun _ mt => .inr mt
  intro a b c _ _ mc ab bc gap
  obtain ⟨i,_,rfl⟩ := mem_image.mp mc
  exact negativePiece he hk ((bounds i).2.trans_lt hy) ab bc
    (fun j => gap _ (mem_image_of_mem p (mem_univ j)))

end
end IntervalCertificates.Acoustic.Paired.Ratio.Mean

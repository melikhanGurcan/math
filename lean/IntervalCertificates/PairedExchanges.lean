import IntervalCertificates.GroupChord

/- A cell is a score-frequency table for paired measurements.
   The move acts only at the level of two classes of fixed sizes. -/
namespace IntervalCertificates.Acoustic.Paired

structure Cell where
  pos : ℕ
  flat : ℕ
  neg : ℕ

def size (a : Cell) := a.pos + a.flat + a.neg
def total (a : Cell) : ℤ := (a.pos : ℤ) - a.neg
def takes (a b : Cell) (t : ℕ) :=
  b.pos ≤ a.pos ∧ b.flat ≤ a.flat ∧ b.neg ≤ a.neg ∧ size b = t
def best (a : Cell) (t : ℕ) : ℤ := (min t a.pos : ℕ) - (↑(t-(a.pos+a.flat)) : ℤ)
def top (a : Cell) (t : ℕ) : Cell :=
  ⟨min t a.pos, min (t-a.pos) a.flat,t-(a.pos+a.flat)⟩
def flip (a : Cell) : Cell := ⟨a.neg,a.flat,a.pos⟩

theorem exchangeMax (a b : Cell) (t : ℕ) (h : takes a b t) :
    total b ≤ best a t := by
  unfold takes size at h
  unfold total best
  omega

theorem attainable (a : Cell) (t : ℕ) (h : t ≤ size a) :
    takes a (top a t) t ∧ total (top a t) = best a t := by
  refine ⟨?_,rfl⟩
  unfold size at h
  simp only [takes,top,size]
  omega

theorem reflected (a b : Cell) (t : ℕ) :
    takes (flip a) (flip b) t ↔ takes a b t := by
  simp only [takes,flip,size]
  omega

def margin (a b : Cell) : ℤ := total a * size b - total b * size a
def after (a b x y : Cell) : ℤ :=
  (total a - total x + total y) * size b -
  (total b - total y + total x) * size a

theorem drop (a b x y : Cell) :
    after a b x y = margin a b - (size a + (size b : ℤ)) * (total x - total y) := by
  unfold after margin
  ring

/-- Exactly t class-label exchanges suffice to erase a positive contrast
    precisely when the largest available reduction covers the margin. -/
theorem exchangeIff (a b : Cell) (t : ℕ) (ha : t ≤ size a) (hb : t ≤ size b) :
    (∃ x y, takes a x t ∧ takes b y t ∧ after a b x y ≤ 0) ↔
      margin a b ≤ (size a + (size b : ℤ)) * (best a t + best (flip b) t) := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    rw [drop] at h
    have u := exchangeMax a x t hx
    have v := exchangeMax _ _ _ ((reflected b y t).mpr hy)
    have e : total (flip y) = -total y := by simp [total,flip]
    rw [e] at v
    exact (sub_nonpos.mp h).trans
      (mul_le_mul_of_nonneg_left (by omega) (by omega))
  obtain ⟨hx,ux⟩ := attainable a t ha
  have hb' : t ≤ size (flip b) := by simp only [size,flip] at *;omega
  obtain ⟨hy,uy⟩ := attainable (flip b) t hb'
  intro h
  refine ⟨_,flip (top (flip b) t),hx,?_,?_⟩
  · exact (reflected (flip b) _ _).mpr hy
  rw [drop,ux]
  have e (z : Cell) : total (flip z) = -total z := by simp [total,flip]
  rw [e,sub_neg_eq_add,uy]
  exact sub_nonpos.mpr h

end IntervalCertificates.Acoustic.Paired

import IntervalCertificates.HiddenContinuous

namespace IntervalCertificates.Acoustic.Hidden
open Finset Budget
noncomputable section
variable {I L G : Type} [DecidableEq I] [DecidableEq L]
variable {z : Room I L G} {d : Report L} {q : ℕ}

def free (z : Room I L G) (d : Report L) (y : Bool) : View where
  centres := (d.shown y).image (centre z y)
  radius := 1
  nonneg := zero_le_one
  drops := 0
  extra := d.budget y

/-- Forgetting the location restrictions always preserves a witness.
    This statement does not use separation. -/
theorem relax (w : Feasible d z q) :
    Continuous (free z d) z.pos z.lo z.hi q := by
  obtain ⟨W,c,e,s,p,hq,lo,hi,hc,ok⟩ := w
  refine ⟨W,c,e,s,hq,lo,hi,hc,?_⟩
  intro y
  obtain ⟨tm,a,b,v,_,cost⟩ := ok y
  let u := s.biUnion (mask (p y))
  refine ⟨∅,(u \ d.shown y).image (centre z y),by simp [free],
    card_image_le.trans cost,?_,?_⟩
  · intro x hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    obtain ⟨i,h,k⟩ := mem_biUnion.mp (v hl)
    rcases (mask_iff _ _ _).mp k with ⟨t,rfl⟩|⟨t,rfl⟩
    · exact ⟨(i,false),by simp [paths,h],tm.1 i h t⟩
    · exact ⟨(i,true),by simp [paths,h],tm.2 i h t⟩
  rintro ⟨i,r⟩ h
  have hs := (mem_product.mp (mem_sdiff.mp h).1).1
  let l := if r then (p y).b i else (p y).a i
  have time : |arrival z.pos W c e y (i,r) - centre z y l| ≤ 1 := by
    cases r
    · exact tm.1 i hs (a hs)
    · exact tm.2 i hs (b hs)
  by_cases shown : l ∈ d.shown y
  · exact Or.inl ⟨_,mem_image_of_mem _ shown,time⟩
  have hu : l ∈ u := by
    refine mem_biUnion.mpr ⟨i,hs,(mask_iff _ _ _).mpr ?_⟩
    cases r
    · exact Or.inl ⟨a hs,rfl⟩
    · exact Or.inr ⟨b hs,rfl⟩
  exact Or.inr ⟨_,mem_image_of_mem _ (mem_sdiff.mpr ⟨hu,shown⟩),time⟩

omit [DecidableEq L] in
theorem single (i : I) (l : L) (sh : ∀ y, d.shown y = {l})
    (budget : ∀ y, 1 ≤ d.budget y) (room : z.lo ≤ z.hi)
    (noise : ∀ y, |z.shift y l| < 1) :
    Continuous (free z d) z.pos z.lo z.hi 1 := by
  let e : I → ℝ := fun k => z.t l - z.pos k
  refine ⟨z.lo,0,e,{i},card_singleton _,le_rfl,room,by norm_num,?_⟩
  intro y
  let t := arrival z.pos z.lo 0 e y
  have direct : |t (i,false) - centre z y l| ≤ 1 := by
    simp only [t,arrival,e,centre,Bool.false_eq_true,if_false]
    have h := abs_lt.mp (noise y)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨∅,{t (i,true)},by simp [free],by rw [card_singleton]; exact budget y,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    rw [sh,mem_singleton] at ha
    rw [ha]
    exact ⟨(i,false),by simp [paths],direct⟩
  rintro ⟨j,r⟩ h
  have eq : j = i := mem_singleton.mp (mem_product.mp (mem_sdiff.mp h).1).1
  subst j
  cases r
  · exact Or.inl ⟨_,mem_image_of_mem _ (by rw [sh]; exact mem_singleton_self l),direct⟩
  · exact Or.inr ⟨_,mem_singleton_self _,by change |t (i,true) - t (i,true)| ≤ 1; simp⟩

variable [Fintype I] [DecidableEq G] [Nonempty G]

/-- Even one isolated displayed label can separate the two models. -/
theorem strict (sep : Separated z) (i : I) (l : L) (sh : ∀ y, d.shown y = {l})
    (budget : ∀ y, 1 ≤ d.budget y) (isolated : ∀ k, l ∉ edge z k) :
    Continuous (free z d) z.pos z.lo z.hi 1 ∧ ∀ q, ¬ Feasible d z q := by
  have h := sep.interior (z.tag i)
  refine ⟨single i l sh budget (h.1.trans h.2) (fun y => sep.noise y l),?_⟩
  intro q w
  obtain ⟨_,s,_,_,p⟩ := project sep w
  have v := (p false).1
  rw [sh] at v
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp (v (mem_singleton_self l))
  exact isolated k hk

end
end IntervalCertificates.Acoustic.Hidden

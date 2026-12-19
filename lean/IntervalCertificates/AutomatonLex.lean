import IntervalCertificates.AutomatonCompare
import Mathlib.Order.PiLex

/- Mark the lexicographically first word of each support family. The
   comparison set of earlier words is updated without storing those words.
   The proof uses the full comparison states, before finite minimization. -/
namespace IntervalCertificates.Pentagons.Automaton
noncomputable section
open Finset
variable {m : ℕ} {w v : Word m}

private theorem lexLast (v w : Word (m+1)) :
    toLex v < toLex w ↔
    init v = init w ∧ v (Fin.last m) < w (Fin.last m) ∨ toLex (init v) < toLex (init w) := by
  constructor
  · rintro ⟨i,h,k⟩
    induction i using Fin.lastCases with
    | last => exact .inl ⟨funext fun j => h j.castSucc (Fin.castSucc_lt_last j),k⟩
    | cast i => exact .inr ⟨i,fun j e => h j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr e),k⟩
  · rintro (⟨e,h⟩ | ⟨i,g,h⟩)
    · refine ⟨Fin.last m,?_,h⟩
      intro j
      induction j using Fin.lastCases with
      | last => exact fun r => (lt_irrefl _ r).elim
      | cast j => exact fun _ => congrFun e j
    · refine ⟨i.castSucc,?_,h⟩
      intro j
      induction j using Fin.lastCases with
      | last => exact fun r => ((Fin.castSucc_lt_last i).not_gt r).elim
      | cast j => exact fun r => g j (Fin.castSucc_lt_castSucc_iff.mp r)

def earlier (w : Word m) : Comparison → Prop :=
  fun C => ∃ v, toLex v < toLex w ∧ paired w v = C

def extend (q : Comparison) (L : Comparison → Prop) (x : Fin 7) : Comparison → Prop :=
  fun C => (∃ y, y < x ∧ advance q x y = C) ∨
    ∃ r y, L r ∧ advance r x y = C

theorem earlierZero (w : Word 0) : earlier w = fun _ => False := by
  funext C
  apply propext
  exact iff_false_intro fun ⟨_,⟨i,_⟩,_⟩ => Fin.elim0 i

theorem earlierStep (w : Word (m+1)) :
    earlier w = extend (paired (init w) (init w)) (earlier (init w)) (w (Fin.last m)) := by
  funext C
  apply propext
  constructor
  · rintro ⟨v,h,rfl⟩
    rcases (lexLast v w).mp h with ⟨e,k⟩ | k
    · exact .inl ⟨_,k,by rw [pairedStep w v,e]⟩
    · exact .inr ⟨_,_,⟨_,k,rfl⟩,(pairedStep w v).symm⟩
  · rintro (⟨y,h,rfl⟩ | ⟨r,y,⟨v,h,rfl⟩,rfl⟩)
    · refine ⟨snoc (init w) y,(lexLast _ _).mpr (.inl ⟨initSnoc _ _,?_⟩),?_⟩
      · rwa [snocLast]
      · rw [pairedStep,initSnoc,snocLast]
    · refine ⟨snoc v y,(lexLast _ _).mpr (.inr ?_),?_⟩
      · rwa [initSnoc]
      · rw [pairedStep,initSnoc,snocLast]

def canonical (w : Word m) : Prop :=
  ∀ C, earlier w C → ¬ equal C

theorem canonicalIff : canonical w ↔
    ∀ v, family v = family w → toLex w ≤ toLex v := by
  constructor
  · intro h v e
    exact le_of_not_gt fun a => h _ ⟨_,a,rfl⟩ (pairedCorrect.mpr e.symm)
  · rintro h _ ⟨v,a,rfl⟩ eq
    exact (h v (pairedCorrect.mp eq).symm).not_gt a

theorem uniqueWord (w : Word m) :
    ∃! v, canonical v ∧ family v = family w := by
  classical
  let T := univ.filter fun v => family v = family w
  have nonempty : T.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨v,hv,least⟩ := T.exists_min_image toLex nonempty
  have e := (mem_filter.mp hv).2
  have c : canonical v := canonicalIff.mpr fun y k =>
    least y (mem_filter.mpr ⟨mem_univ _,k.trans e⟩)
  refine ⟨v,⟨c,e⟩,?_⟩
  rintro y ⟨hy,ey⟩
  exact toLex.injective (le_antisymm (canonicalIff.mp hy v (e.trans ey.symm))
    (canonicalIff.mp c y (ey.trans e.symm)))

def supportsOf (t : Fin m → ℝ) : Finset (Row m) → Prop :=
  fun S => ∃ u, NormalAt t u ∧ rows u = S

theorem realFamily (t : Fin m → ℝ) : family (digit ∘ t) = supportsOf t :=
  funext fun _ => propext supportPathIff.symm

/-- Exactly the families arising from real slopes have a unique canonical
    representative. This includes the empty family when it can arise. -/
theorem canonicalReal (R : Finset (Row m) → Prop) :
    (∃ t, supportsOf t = R) ↔ ∃! w, canonical w ∧ family w = R := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [← realFamily]
    exact uniqueWord _
  · rintro ⟨w,⟨_,rfl⟩,_⟩
    exact ⟨slope ∘ w,by rw [← realFamily,realized]⟩

end
end IntervalCertificates.Pentagons.Automaton

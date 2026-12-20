import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- A single centre and a single common time shift. Each index in A
   has a fixed acceptance interval. Each index in B has an acceptance
   interval translated by the same amount. Endpoints are inclusive. -/

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock
open Finset

variable {I J : Type} {A : Finset I} {B : Finset J} {a b : I → ℝ} {d e : J → ℝ}
    {L U : ℝ}

def jointTime (A : Finset I) (B : Finset J) (a b : I → ℝ) (d e : J → ℝ) (L U : ℝ) :=
  ∃ c z : ℝ, L ≤ c ∧ c ≤ U ∧ (∀ i ∈ A, a i ≤ z ∧ z ≤ b i) ∧
    (∀ j ∈ B, d j + c ≤ z ∧ z ≤ e j + c)

def tests (A : Finset I) (B : Finset J) (a b : I → ℝ) (d e : J → ℝ) (L U : ℝ) :=
  L ≤ U ∧ (∀ i ∈ A, ∀ k ∈ A, a i ≤ b k) ∧ (∀ j ∈ B, ∀ k ∈ B, d j ≤ e k) ∧
    (∀ i ∈ A, ∀ j ∈ B, a i ≤ e j + U ∧ d j + L ≤ b i)

theorem common {P : Type} {T : Finset P} {l r : P → ℝ}
    (ok : ∀ i ∈ T, ∀ k ∈ T, l i ≤ r k) : ∃ z, ∀ i ∈ T, l i ≤ z ∧ z ≤ r i := by
  by_cases h : T.Nonempty
  · obtain ⟨p,hp,top⟩ := exists_max_image T l h
    exact ⟨l p,fun i hi => ⟨top i hi,ok p hp i hi⟩⟩
  exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩

/-- All pair tests suffice even though a different shift may witness
    each pair. A single global shift and a single centre then exist. -/
theorem twoSlopes : jointTime A B a b d e L U ↔ tests A B a b d e L U := by
  constructor
  · rintro ⟨c,z,lo,hi,s,t⟩
    refine ⟨lo.trans hi,fun i hi' k hk => (s i hi').1.trans (s k hk).2,?_,?_⟩
    · intro j hj k hk
      exact le_of_add_le_add_right ((t j hj).1.trans (t k hk).2)
    intro i hi' j hj
    exact ⟨((s i hi').1.trans (t j hj).2).trans (add_le_add_left hi _),
      (add_le_add_left lo (d j)).trans ((t j hj).1.trans (s i hi').2)⟩
  rintro ⟨bounds,f,g,h⟩
  by_cases left : A.Nonempty
  · by_cases right : B.Nonempty
    · obtain ⟨i,hi,top⟩ := exists_max_image A a left
      obtain ⟨j,hj,big⟩ := exists_max_image B d right
      obtain ⟨k,hk,bot⟩ := exists_min_image B e right
      let c := max L (a i - e k)
      have lo : L ≤ c := le_max_left _ _
      have rise : a i - e k ≤ c := le_max_right _ _
      have hi' : c ≤ U := max_le bounds (by linarith [(h i hi k hk).1])
      refine ⟨c,max (a i) (d j + c),lo,hi',?_,?_⟩
      · intro u hu
        have cap : c ≤ b u - d j := by
          apply max_le
          · linarith [(h u hu j hj).2]
          linarith [f i hi u hu,g j hj k hk]
        exact ⟨le_max_of_le_left (top u hu),max_le (f i hi u hu) (by linarith)⟩
      intro v hv
      exact ⟨le_max_of_le_right (by linarith [big v hv]),
        max_le (by linarith [bot v hv]) (by linarith [g j hj v hv])⟩
    obtain ⟨z,hz⟩ := common f
    exact ⟨L,z,le_rfl,bounds,hz,fun j hj => (right ⟨j,hj⟩).elim⟩
  obtain ⟨z,hz⟩ := common g
  exact ⟨L,z+L,le_rfl,bounds,fun i hi => (left ⟨i,hi⟩).elim,
    fun j hj => ⟨by linarith [(hz j hj).1],by linarith [(hz j hj).2]⟩⟩

/-- A budget of m hits can be tested using just finite subsets and
    the pair inequalities. The two index types need not be disjoint. -/
theorem subsetTest (m : ℕ) :
    (∃ S ⊆ A, ∃ T ⊆ B, m ≤ S.card + T.card ∧ jointTime S T a b d e L U) ↔
    (∃ S ⊆ A, ∃ T ⊆ B, m ≤ S.card + T.card ∧ tests S T a b d e L U) := by
  simp only [twoSlopes]

/-- If at least one interval is requested, preserve every requested
    hit with a centre at one of just |A|+|B| lower endpoints. In the
    translated group use a lower endpoint or the left edge of the band. -/
theorem endpoints (req : A.Nonempty ∨ B.Nonempty)
    (ok : jointTime A B a b d e L U) :
    ∃ z t : ℝ, ((∃ i ∈ A, z = a i) ∨ ∃ j ∈ B, z = d j + L) ∧
      (t = z - U ∨ ∃ j ∈ B, t = d j) ∧ L ≤ z - t ∧ z - t ≤ U ∧
      (∀ i ∈ A, a i ≤ z ∧ z ≤ b i) ∧ (∀ j ∈ B, d j ≤ t ∧ t ≤ e j) := by
  obtain ⟨c,y,lo,hi,f,g⟩ := ok
  by_cases left : A.Nonempty
  · obtain ⟨i,hi',top⟩ := exists_max_image A a left
    by_cases right : B.Nonempty
    · obtain ⟨j,hj,big⟩ := exists_max_image B d right
      let z := max (a i) (d j + L)
      let t := max (d j) (z - U)
      have first : a i ≤ z := le_max_left _ _
      have second : d j + L ≤ z := le_max_right _ _
      have upper : z ≤ y := max_le (f i hi').1 (by linarith [(g j hj).1])
      have below : t ≤ y - c := max_le (by linarith [(g j hj).1]) (by linarith)
      have extra : t ≤ z - L := max_le (by linarith) (by linarith)
      have early : z - U ≤ t := le_max_right _ _
      have late : d j ≤ t := le_max_left _ _
      refine ⟨z,t,?_,?_,by linarith,by linarith,?_,?_⟩
      · rcases le_total (d j + L) (a i) with h|h
        · exact Or.inl ⟨i,hi',max_eq_left h⟩
        exact Or.inr ⟨j,hj,max_eq_right h⟩
      · rcases le_total (d j) (z-U) with h|h
        · exact Or.inl (max_eq_right h)
        exact Or.inr ⟨j,hj,max_eq_left h⟩
      · exact fun k hk => ⟨(top k hk).trans first,upper.trans (f k hk).2⟩
      exact fun k hk => ⟨(big k hk).trans late,by linarith [(g k hk).2]⟩
    refine ⟨a i,a i - U,Or.inl ⟨i,hi',rfl⟩,Or.inl rfl,by linarith,by linarith,?_,?_⟩
    · exact fun k hk => ⟨top k hk,(f i hi').1.trans (f k hk).2⟩
    exact fun k hk => (right ⟨k,hk⟩).elim
  obtain ⟨j,hj,big⟩ := exists_max_image B d (req.resolve_left left)
  refine ⟨d j + L,d j,Or.inr ⟨j,hj,rfl⟩,Or.inr ⟨j,hj,rfl⟩,
    by linarith,by linarith,fun k hk => (left ⟨k,hk⟩).elim,?_⟩
  exact fun k hk => ⟨big k hk,by linarith [(g j hj).1,(g k hk).2]⟩

def quarter (t z : ℝ) := |z-t| ≤ 1/4

/-- At three distinct slopes 0, 1 and -1 all pairs can agree
    within the same clock box, while the triple cannot. -/
theorem threeSlopes :
    (∃ c z : ℝ, 0 ≤ c ∧ c ≤ 2 ∧ quarter 0 z ∧ quarter c z) ∧
    (∃ c z : ℝ, 0 ≤ c ∧ c ≤ 2 ∧ quarter 0 z ∧ quarter (2-c) z) ∧
    (∃ c z : ℝ, 0 ≤ c ∧ c ≤ 2 ∧ quarter c z ∧ quarter (2-c) z) ∧
    ¬ ∃ c z : ℝ, 0 ≤ c ∧ c ≤ 2 ∧ quarter 0 z ∧ quarter c z ∧ quarter (2-c) z := by
  refine ⟨⟨0,0,by norm_num [quarter]⟩,⟨2,0,by norm_num [quarter]⟩,
    ⟨1,1,by norm_num [quarter]⟩,?_⟩
  rintro ⟨c,z,_,_,u,v,w⟩
  simp only [quarter,abs_le] at u v w
  linarith

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Clock

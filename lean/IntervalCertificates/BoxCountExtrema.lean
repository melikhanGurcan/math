import IntervalCertificates.BoxCount

/-! Exact equality loci of the largest and second-largest support counts. -/
namespace IntervalCertificates.Axis.DelayBox.Count
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {r d a b l h : ℝ}

private theorem freeThree (hl : 0 ≤ l) (hh : 0 < h) :
    (free r d a b l h).card = 3 ↔ d = center r 0 + 10 ∧ a = 0 ∧ b = 0 := by
  have sub : free r d a b l h ⊆ {0,1,2} := threePairs hl hh
  have m : ({0,1,2} : Finset (Fin 4)).card = 3 := by decide
  constructor
  · intro e
    have t := eq_of_subset_of_card_le sub (m.trans e.symm).le
    have f : center r 0 + 10 - d = 0 :=
      (mem_filter.mp (show 0 ∈ free r d a b l h by rw [t]; decide)).2
    exact ⟨(sub_eq_zero.mp f).symm,
      (mem_filter.mp (show 1 ∈ free r d a b l h by rw [t]; decide)).2,
      (mem_filter.mp (show 2 ∈ free r d a b l h by rw [t]; decide)).2⟩
  · rintro ⟨e,f,g⟩
    suffices free r d a b l h = {0,1,2} from this ▸ m
    apply Subset.antisymm sub
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact sub_eq_zero.mpr e.symm
    · exact f
    · exact g

theorem maximumIff (hd : Domain r d a b l h) :
    (family r d a b l h).card = 56 ↔
      r = 388/591 ∧ d = 12*r ∧ h = 2*r ∧ a = 0 ∧ b = 0 := by
  rw [(classification hd).2.1,tripleIff]
  have c : center r 0 = 118/27 - 89*r/9 := rfl
  constructor
  · rintro ⟨⟨x,y⟩,f⟩
    obtain ⟨e,t,s⟩ := (freeThree hd.hl (show 0 < h by linarith only [hd.lo,y])).mp f
    exact ⟨by linarith only [x,e,c],x,y,t,s⟩
  · rintro ⟨q,x,y,t,s⟩
    exact ⟨⟨x,y⟩,(freeThree hd.hl (show 0 < h by linarith only [hd.lo,y])).mpr
      ⟨by linarith only [q,x,c],t,s⟩⟩

private theorem freeFour :
    (free r d a b l h).card = 4 ↔ d = center r 0 + 10 ∧ a = 0 ∧ b = 0 ∧ h+l = 0 := by
  have m := card_eq_iff_eq_univ (free r d a b l h)
  rw [Fintype.card_fin] at m
  rw [m]
  constructor
  · intro e
    have t (i : Fin 4) : i ∈ free r d a b l h := by rw [e]; exact mem_univ _
    have f : center r 0 + 10 - d = 0 := (mem_filter.mp (t 0)).2
    exact ⟨(sub_eq_zero.mp f).symm,(mem_filter.mp (t 1)).2,
      (mem_filter.mp (t 2)).2,(mem_filter.mp (t 3)).2⟩
  · rintro ⟨e,f,g,z⟩
    apply eq_univ_of_forall
    intro i
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    fin_cases i
    · exact sub_eq_zero.mpr e.symm
    · exact f
    · exact g
    · exact z

private theorem twoActive (hr : 0 < r) (hz : h = 0) :
    (active r d h).card = 2 ↔ d = 3*r := by
  have v : (3*d-3*h-2*r)/7 ≤ excess r d h :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have sub : active r d h ⊆ {0,1} := by
    intro i hi
    fin_cases i
    · decide
    · decide
    · have w : excess r d h = (3*d-8*r)/7 := (mem_filter.mp hi).2
      linarith
  have m : ({0,1} : Finset (Fin 3)).card = 2 := by decide
  constructor
  · intro e
    have t := eq_of_subset_of_card_le sub (m.trans e.symm).le
    have f : excess r d h = d/3 :=
      (mem_filter.mp (show 0 ∈ active r d h by rw [t]; decide)).2
    have g : excess r d h = (3*d-3*h-2*r)/7 :=
      (mem_filter.mp (show 1 ∈ active r d h by rw [t]; decide)).2
    linarith
  · intro e
    have f : (3*d-3*h-2*r)/7 = d/3 := by linarith
    have g : (3*d-8*r)/7 ≤ d/3 := by linarith
    have t : excess r d h = d/3 := by rw [excess,f,max_eq_left g,max_self]
    suffices active r d h = {0,1} from this ▸ m
    apply Subset.antisymm sub
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact t
    · exact t.trans f.symm

theorem secondIff (hd : Domain r d a b l h) :
    (family r d a b l h).card = 48 ↔
      r = 97/87 ∧ d = 3*r ∧ h = 0 ∧ a = 0 ∧ b = 0 ∧ l = 0 := by
  rw [(classification hd).2.2,freeFour]
  have c : center r 0 = 118/27 - 89*r/9 := rfl
  have hr : 0 < r := by linarith only [hd.lo]
  constructor
  · rintro ⟨f,e,x,y,z⟩
    have hz : h = 0 := by linarith only [hd.hh,hd.hl,z]
    have t := (twoActive hr hz).mp f
    exact ⟨by linarith only [e,t,c],t,hz,x,y,by linarith only [z,hz]⟩
  · rintro ⟨q,t,hz,x,y,z⟩
    exact ⟨(twoActive hr hz).mpr t,by linarith only [q,t,c],x,y,by linarith only [hz,z]⟩

/-- The maximum is attained along the entire half-line of lower widths. -/
theorem maximumAttained (hl : 0 ≤ l) :
    Domain (388/591) (12*(388/591)) 0 0 l (2*(388/591)) ∧
    (family (388/591) (12*(388/591)) 0 0 l (2*(388/591))).card = 56 := by
  have hd : Domain (388/591) (12*(388/591)) 0 0 l (2*(388/591)) := by
    constructor <;> norm_num [center]
    exact hl
  exact ⟨hd,(maximumIff hd).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem secondAttained :
    Domain (97/87) (3*(97/87)) 0 0 0 0 ∧
    (family (97/87) (3*(97/87)) 0 0 0 0).card = 48 := by
  have hd : Domain (97/87) (3*(97/87)) 0 0 0 0 := by constructor <;> norm_num [center]
  exact ⟨hd,(secondIff hd).mpr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end
end IntervalCertificates.Axis.DelayBox.Count

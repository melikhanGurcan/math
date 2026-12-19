import IntervalCertificates.BoxCountExtrema

/-! Every numerical possibility left by the support bound is attained
in the original real system. All witnesses use rational parameters. -/
namespace IntervalCertificates.Axis.DelayBox.Count
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private theorem third (a b c : ℝ) : ![a,b,c] 2 = c := rfl
private theorem thirdFour (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
private theorem lastFour (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl

private theorem witness {r d a b l h : ℝ} {n : ℕ}
    (hd : Domain r d a b l h)
    (hm : (2^(active r d h).card - 1) * 2^(free r d a b l h).card = n) :
    ∃ r d a b l h, Domain r d a b l h ∧ (family r d a b l h).card = n :=
  ⟨r,d,a,b,l,h,hd,(supportCount hd).trans hm⟩

/-- Complete spectrum, counting all attaining supports and keeping upper
and lower sides distinct even at zero widths. -/
theorem spectrum (n : ℕ) :
    (∃ r d a b l h, Domain r d a b l h ∧ (family r d a b l h).card = n) ↔
    n ∈ ({1,2,3,4,6,7,8,12,14,16,24,28,48,56} : Finset ℕ) := by
  constructor
  · rintro ⟨r,d,a,b,l,h,m,rfl⟩
    exact (classification m).1
  intro e
  simp only [mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply witness (r:=1/2) (d:=1) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=1/2) (d:=509/54) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=1/2) (d:=3/2) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=1/2) (d:=509/54) (a:=0) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=97/87) (d:=3*(97/87)) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=1/2) (d:=6) (a:=1) (b:=1) (l:=1) (h:=1)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=1/2) (d:=509/54) (a:=0) (b:=0) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=97/87) (d:=3*(97/87)) (a:=0) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=388/591) (d:=12*(388/591)) (a:=1) (b:=1) (l:=1) (h:=2*(388/591))
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=1/2) (d:=509/54) (a:=0) (b:=0) (l:=0) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=97/87) (d:=3*(97/87)) (a:=0) (b:=0) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · apply witness (r:=388/591) (d:=12*(388/591)) (a:=0) (b:=1) (l:=1) (h:=2*(388/591))
    · constructor <;> norm_num [center]
    · rw [active,free,card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,third,thirdFour,lastFour]
  · exact ⟨_,_,_,_,_,_,secondAttained⟩
  · exact ⟨_,_,_,_,_,_,maximumAttained (le_refl 0)⟩

end
end IntervalCertificates.Axis.DelayBox.Count

import IntervalCertificates.ClockCount

/- Rational witnesses for the entire set of exponent pairs. They work
for every positive number of parallel paths, with no dependence on n. -/
namespace IntervalCertificates.Axis.DelayBox.Count.Clock
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

variable {n : ℕ} {r d a b l h : ℝ}

private theorem v3 (a b c : ℝ) : ![a,b,c] 2 = c := rfl
private theorem v4 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
private theorem w4 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl

def Occurs (n : ℕ) (v : ℕ × ℕ) : Prop :=
  ∃ r d a b l h, Domain r d a b l h ∧
    (exponent n (active r d h),(free r d a b l h).card) = v

private theorem witness {v : ℕ × ℕ}
    (hd : Domain r d a b l h)
    (eq : (exponent n (active r d h),(free r d a b l h).card) = v) :
    Occurs n v := ⟨r,d,a,b,l,h,hd,eq⟩

private theorem oneWitness {m : ℕ} (g : m < 5) : Occurs n (1,m) := by
  have t : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl
  · apply witness (r:=1/2) (d:=2) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=1/2) (d:=509/54) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=1/2) (d:=509/54) (a:=0) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=1/2) (d:=509/54) (a:=0) (b:=0) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=1/2) (d:=509/54) (a:=0) (b:=0) (l:=0) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]

private theorem pairWitness {m : ℕ} (g : m < 4) : Occurs n (2,m) := by
  have t : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases t with rfl|rfl|rfl|rfl
  · apply witness (r:=1/2) (d:=7) (a:=1) (b:=1) (l:=1) (h:=1)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=1/2) (d:=509/54) (a:=1) (b:=1) (l:=1) (h:=1)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=1/2) (d:=509/54) (a:=0) (b:=1) (l:=1) (h:=1)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=1/2) (d:=509/54) (a:=0) (b:=0) (l:=1) (h:=1)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]

private theorem initialWitness {m : ℕ} (g : m < 5) : Occurs n (n,m) := by
  have t : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl
  · apply witness (r:=1/2) (d:=1) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=7/6) (d:=17/6) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=7/6) (d:=17/6) (a:=0) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=7/6) (d:=17/6) (a:=0) (b:=0) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=7/6) (d:=17/6) (a:=0) (b:=0) (l:=0) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]

private theorem jointWitness {m : ℕ} (g : m < 5) : Occurs n (n+1,m) := by
  have t : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases t with rfl|rfl|rfl|rfl|rfl
  · apply witness (r:=1/2) (d:=3/2) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=97/87) (d:=97/29) (a:=1) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=97/87) (d:=97/29) (a:=0) (b:=1) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=97/87) (d:=97/29) (a:=0) (b:=0) (l:=1) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=97/87) (d:=97/29) (a:=0) (b:=0) (l:=0) (h:=0)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]

private theorem tripleWitness {m : ℕ} (g : m < 4) : Occurs n (n+2,m) := by
  have t : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases t with rfl|rfl|rfl|rfl
  · apply witness (r:=1/2) (d:=6) (a:=1) (b:=1) (l:=1) (h:=1)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=388/591) (d:=1552/197) (a:=1) (b:=1) (l:=1) (h:=776/591)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=388/591) (d:=1552/197) (a:=0) (b:=1) (l:=1) (h:=776/591)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]
  · apply witness (r:=388/591) (d:=1552/197) (a:=0) (b:=0) (l:=1) (h:=776/591)
    · constructor <;> norm_num [center]
    · unfold exponent active free
      rw [card_filter,card_filter]
      simp only [Fin.sum_univ_succ]
      norm_num [excess,center,max_def,v3,v4,w4]

theorem profilesExact (v : ℕ × ℕ) : Occurs n v ↔ v ∈ profiles n := by
  constructor
  · rintro ⟨_,_,_,_,_,_,hd,rfl⟩
    exact profile n hd
  rcases v with ⟨k,m⟩
  simp only [profiles,mem_union,mem_product,mem_singleton,mem_range]
  rintro ((((⟨rfl,g⟩|⟨rfl,g⟩)|⟨rfl,g⟩)|⟨rfl,g⟩)|⟨rfl,g⟩)
  · exact oneWitness g
  · exact pairWitness g
  · exact initialWitness g
  · exact jointWitness g
  · exact tripleWitness g

def Possible (n k : ℕ) : Prop :=
  ∃ r d a b l h, Domain r d a b l h ∧ (lifted n r d a b l h).card = k

theorem spectrum (n k : ℕ) :
    Possible n k ↔ k ∈ (profiles n).image value := by
  constructor
  · rintro ⟨_,_,_,_,_,_,hd,rfl⟩
    exact attainedProfile n hd
  intro e
  obtain ⟨v,hv,rfl⟩ := mem_image.mp e
  obtain ⟨r,d,a,b,l,h,hd,rfl⟩ := (profilesExact _).mpr hv
  exact ⟨r,d,a,b,l,h,hd,count n hd⟩

theorem twoSpectrum (k : ℕ) :
    Possible 2 k ↔
      k ∈ ({1,2,3,4,6,7,8,12,14,15,16,24,28,30,48,56,60,112,120} : Finset ℕ) := by
  rw [spectrum]
  have e : (profiles 2).image value =
      ({1,2,3,4,6,7,8,12,14,15,16,24,28,30,48,56,60,112,120} : Finset ℕ) := by
    decide +kernel
  rw [e]

end
end IntervalCertificates.Axis.DelayBox.Count.Clock

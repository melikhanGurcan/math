import IntervalCertificates.Face

/- Parameterization of every normalized attaining multiplier that vanishes
   outside {0,7,12,15,19,20,24}. No bound on the errors is needed for
   this algebraic characterization. -/
namespace IntervalCertificates.Room
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def seven (u : Fin 26 → ℝ) : Prop :=
  ∀ i : Fin 26, i ∉ ({0,7,12,15,19,20,24} : Finset (Fin 26)) → u i = 0

def place (a b c d f k g : ℝ) : Fin 26 → ℝ :=
  ![a,0,0,0,0,0,0,b,0,0,0,0,c,0,0,d,0,0,0,f,k,0,0,0,g,0]

def combo (a g : ℝ) : Fin 26 → ℝ :=
  place a a (2*a+3*g) (a+3*g) (3*a+4*g) (a+3*g) g

theorem sevenPlace (u : Fin 26 → ℝ) (h : seven u) :
    u = place (u 0) (u 7) (u 12) (u 15) (u 19) (u 20) (u 24) := by
  funext i
  fin_cases i <;> first | rfl | exact h _ (by decide)

theorem comboSeven (a g : ℝ) : seven (combo a g) := by
  intro i hi
  fin_cases i <;> first | rfl | exact False.elim (hi (by decide))

theorem sevenCancel (a b c d f k g : ℝ)
    (hc : Cancels (realRows sharedRows) (place a b c d f k g)) :
    b = a ∧ c = 2*a+3*g ∧ d = a+3*g ∧ f = 3*a+4*g ∧ k = a+3*g := by
  have h0 := hc.2 0
  have h1 := hc.2 1
  have h3 := hc.2 ⟨3, by decide⟩
  have h4 := hc.2 ⟨4, by decide⟩
  have h5 := hc.2 ⟨5, by decide⟩
  norm_num [Fin.sum_univ_succ,place,realRows,castVec,sharedRows] at h0 h1 h3 h4 h5
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem sevenCombo (u : Fin 26 → ℝ) (h : seven u) (hc : Cancels (realRows sharedRows) u) :
    u = combo (u 0) (u 24) := by
  have h0 := sevenPlace u h
  rw [h0] at hc
  obtain ⟨eb,ec,ed,ef,ek⟩ := sevenCancel _ _ _ _ _ _ _ hc
  rw [eb,ec,ed,ef,ek] at h0
  exact h0

theorem comboCancels (a g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g) :
    Cancels (realRows sharedRows) (combo a g) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [combo,place] <;> linarith
  · intro j
    fin_cases j <;> norm_num [Fin.sum_univ_succ,combo,place,realRows,castVec,sharedRows] <;> ring

theorem comboWeight (a g : ℝ) : dot (combo a g) (castVec sharedW) = 17*a + 34*g := by
  norm_num [dot,Fin.sum_univ_succ,combo,place,castVec,sharedW]
  ring

theorem comboScore (e : E) (a g : ℝ) :
    -dot (combo a g) (rhs e) = (17*a+34*g)*val e - g*slack e := by
  norm_num [dot,Fin.sum_univ_succ,combo,place,rhs,val,slack]
  ring

theorem comboDual (e : E) (a g : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hn : 17*a+34*g = 1) (hz : g*slack e = 0) :
    matchingDual (realRows sharedRows) (rhs e) (castVec sharedW) (val e) (combo a g) := by
  refine ⟨comboCancels a g ha hg, (comboWeight a g).trans hn, ?_⟩
  rw [comboScore, hn, hz, one_mul, sub_zero]

theorem sevenDual (e : E) (u : Fin 26 → ℝ) (h : seven u) :
    matchingDual (realRows sharedRows) (rhs e) (castVec sharedW) (val e) u ↔
    ∃ a g : ℝ, 0 ≤ a ∧ 0 ≤ g ∧ 17*a+34*g=1 ∧ g*slack e=0 ∧ u = combo a g := by
  constructor
  · rintro ⟨hc,hn,hv⟩
    have hu := sevenCombo u h hc
    rw [hu,comboWeight] at hn
    rw [hu,comboScore,hn,one_mul] at hv
    exact ⟨u 0,u 24,hc.1 0,hc.1 24,hn,by linarith,hu⟩
  · rintro ⟨a,g,ha,hg,hn,hz,rfl⟩
    exact comboDual e a g ha hg hn hz

theorem sevenUnique (e : E) (u : Fin 26 → ℝ) (h : seven u) (hp : 0 < slack e) :
    matchingDual (realRows sharedRows) (rhs e) (castVec sharedW) (val e) u ↔
    u = combo (1/17) 0 := by
  constructor
  · intro d
    obtain ⟨a,g,_,_,hn,hz,hu⟩ := (sevenDual e u h).mp d
    have hg := (mul_eq_zero.mp hz).resolve_right hp.ne'
    have ha : a = 1/17 := by linarith
    rw [hu,ha,hg]
  · intro hu
    rw [hu]
    exact comboDual e _ _ (by norm_num) le_rfl (by norm_num) (zero_mul _)

theorem comboInj (a g b k : ℝ) (h : combo a g = combo b k) : a = b ∧ g = k :=
  ⟨congrFun h 0,congrFun h 24⟩

theorem twoOnFace (e : E) (hz : slack e = 0) :
    matchingDual (realRows sharedRows) (rhs e) (castVec sharedW) (val e) (combo (1/17) 0) ∧
    matchingDual (realRows sharedRows) (rhs e) (castVec sharedW) (val e) (combo 0 (1/34)) ∧
    combo (1/17) 0 ≠ combo 0 (1/34) := by
  refine ⟨comboDual e _ _ (by norm_num) le_rfl (by norm_num) (zero_mul _),
    comboDual e _ _ le_rfl (by norm_num) (by norm_num) (by rw [hz,mul_zero]), ?_⟩
  intro h
  have h' := (comboInj _ _ _ _ h).1
  norm_num at h'

end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.sevenDual
#print axioms IntervalCertificates.Room.sevenUnique
#print axioms IntervalCertificates.Room.twoOnFace

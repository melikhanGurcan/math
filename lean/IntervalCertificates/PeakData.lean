import IntervalCertificates.Arrival

/- Six arrival windows, eight distinct candidate sites and two independent
   vectors of centre perturbations. No assignment of labels is assumed. -/
namespace IntervalCertificates.Acoustic.Peak
noncomputable section

abbrev Label := Fin 6
abbrev Site := Fin 8
def mark : Label → ℤ := ![500,524,596,740,788,908]
def pos : Site → ℤ := ![198,138,150,202,166,94,70,10]
def direct : Site → Label := ![0,2,4,0,0,0,0,0]
def echo : Site → Label := ![1,3,5,1,2,3,4,5]
def target (i : Site) : ℤ := if i < 3 then 420 else 428

/-- Occupancy at one receiver. Repeated hits are allowed. -/
def Full (S : Finset Site) (a b : Site → Label) :=
  ∀ j : Label, ∃ i ∈ S, a i = j ∨ b i = j

def Timed (u v : Label → ℝ) (W c : ℝ) (i : Site) (a b d f : Label) (e : ℝ) :=
  Arrival.Fits W c (pos i) 1 (mark a + u a) (mark b + u b)
    (mark d - 1 + v d) (mark f - 1 + v f) e

/-- At most one pulse per site, with a free, real-valued emission time.
    All pulses share the reflector and the relative clock offset. -/
def Admits (u v : Label → ℝ) (k : ℕ) :=
  ∃ (S : Finset Site) (W c : ℝ) (a b d f : Site → Label) (e : Site → ℝ),
    S.card = k ∧ 418 ≤ W ∧ W ≤ 430 ∧ -2 ≤ c ∧ c ≤ 2 ∧
    (∀ i ∈ S, Timed u v W c i (a i) (b i) (d i) (f i) (e i)) ∧
    Full S a b ∧ Full S d f

/-- The three patterns that can permit four sites. -/
def Boundary (u v : Label → ℝ) :=
  ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ (s = 1 ∨ t = 1) ∧
    u = ![1,-1,-1,s,-1,t] ∧ v = u

theorem distinctSites : Function.Injective pos := by
  intro i j
  exact (show ∀ i j : Site, pos i = pos j → i = j by decide +kernel) i j

theorem siteGeometry : ∀ i : Site, 1 < pos i ∧ 2 < 418 - 2*pos i ∧
    mark (echo i) - mark (direct i) + 2*pos i = target i := by decide +kernel

theorem lagTable : ∀ (i : Site) (a b : Label),
    414 ≤ mark b - mark a + 2*pos i → mark b - mark a + 2*pos i ≤ 434 →
    a = direct i ∧ b = echo i := by
  decide +kernel

variable {u v : Label → ℝ} {W c e : ℝ} {i : Site} {a b d f : Label}

/-- The same lag calculation works for either clock. -/
theorem identify (hu : ∀ j, |u j| ≤ 1) (lo : 418 ≤ W) (hi : W ≤ 430)
    (lag : |W - ((mark b : ℝ) + u b - (mark a + u a) + 2*pos i)| ≤ 2) :
    a = direct i ∧ b = echo i ∧
    |W - ((target i : ℝ) + u (echo i) - u (direct i))| ≤ 2 := by
  have l := abs_le.mp lag
  have la := abs_le.mp (hu a)
  have lb := abs_le.mp (hu b)
  have small : (414 : ℝ) ≤ (mark b : ℝ) - mark a + 2*pos i := by linarith
  have large : (mark b : ℝ) - mark a + 2*pos i ≤ 434 := by linarith
  obtain ⟨rfl,rfl⟩ := lagTable i a b (by exact_mod_cast small) (by exact_mod_cast large)
  have g : (mark (echo i) : ℝ) - mark (direct i) + 2*pos i = target i := by
    exact_mod_cast (siteGeometry i).2.2
  exact ⟨rfl,rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩

def Delay (u : Label → ℝ) (W : ℝ) (i : Site) :=
  |W - ((target i : ℝ) + u (echo i) - u (direct i))| ≤ 2

theorem assigned (hu : ∀ j, |u j| ≤ 1) (hv : ∀ j, |v j| ≤ 1)
    (lo : 418 ≤ W) (hi : W ≤ 430) (h : Timed u v W c i a b d f e) :
    a = direct i ∧ b = echo i ∧ d = direct i ∧ f = echo i ∧
    Delay u W i ∧ Delay v W i := by
  obtain ⟨ha,hb,hd,hf⟩ := h
  have ha := abs_le.mp ha
  have hb := abs_le.mp hb
  have hd := abs_le.mp hd
  have hf := abs_le.mp hf
  obtain ⟨a',b',l⟩ := identify (i := i) (a := a) (b := b) hu lo hi
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  obtain ⟨d',f',r⟩ := identify (i := i) (a := d) (b := f) hv lo hi
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact ⟨a',b',d',f',l,r⟩

end
end IntervalCertificates.Acoustic.Peak

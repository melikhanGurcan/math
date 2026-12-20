import IntervalCertificates.GroupRestrictedSearch
import IntervalCertificates.GroupFixedEnvelopeSharp

namespace IntervalCertificates.Acoustic.Capacity
open Finset Isolated Budget
variable {n t a h z : ℕ}

/-- Largest positive increment guaranteed within a group budget, or zero
    if no positive increment can be guaranteed. Subtractions truncate. -/
def headroom (n t a z : ℕ) : ℕ :=
  let pay := (z-1)*baseRoom t
  let used := a*fullRoom n t
  max (pay+(t+1)/2-used) ((pay+t-1-roomCutoff n t-used)/2)

theorem budgetIff (ht : 2 ≤ t) (hn : t ≤ n) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hz : 1 ≤ z) : stepEnvelope n t a h ≤ z ↔ h ≤ headroom n t a z := by
  have p : t-1 ≤ baseRoom t := le_max_left ..
  have cash : a*fullRoom n t+h ≤ firstEnd n t h+(z-1)*baseRoom t ↔
      h ≤ headroom n t a z := by
    have low : t-1 ≤ a*fullRoom n t :=
      (show t-1 ≤ n-1 by omega).trans ((fullRoomBase ht hn).1.trans
        (Nat.le_mul_of_pos_left _ ha))
    unfold firstEnd headroom
    dsimp only
    omega
  rw [stepFormula ht hn ha hh, ceiling (by omega : 0 < baseRoom t), and_iff_right hz]
  exact cash

/-- Every admissible pair of designs can be reoptimized within z groups
    at the second total whenever its initial minimum is a. -/
def Covers (n t a h z : ℕ) : Prop :=
  ∀ {N M r : ℕ} {x m : ℕ → ℕ} {d f : Bool → ℕ} {sh : Bool → Fin N → ℝ},
    n ≤ N → (∀ y i, |sh y i| < 1) → t = N-cap f-cap d →
    Target t r x m → (∀ i < r, cap d + m i ≤ M) → (∑ i ∈ range r, m i) ≤ M →
    let K := Desired r (cap d) x m
    IsLeast {g | PhysicalAt n N M g d f K sh} a →
    ∃ b ≤ z, PhysicalAt n N (M+h) b d f K sh

theorem coversIff (ht : 2 ≤ t) (hn : t ≤ n) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hz : 1 ≤ z) : Covers n t a h z ↔ h ≤ headroom n t a z := by
  rw [← budgetIff ht hn ha hh hz]
  constructor
  · intro cover
    obtain ⟨y,⟨lo,hi⟩,width,cert⟩ := stepAttained ht hn ha hh
    let M := a*fullRoom n t
    let D := M-y
    let N := D+t
    let d := fun _ : Bool => D
    let f := fun _ : Bool => 0
    let sh := fun (_ : Bool) (_ : Fin N) => (0 : ℝ)
    have small : ∀ s i, |sh s i| < 1 := by simp [sh]
    obtain ⟨first,last⟩ := cert sh small
    have dc : cap d = D := min_self _
    have fc : cap f = 0 := min_self _
    have big : n-1 ≤ M := (fullRoomBase ht hn).1.trans (Nat.le_mul_of_pos_left _ ha)
    have T : Target t 1 (fun _ => (t+1)/2) (fun _ => y) :=
      ⟨by decide,fun _ _ => by omega,fun _ _ => lo,fun _ _ => hi,by intros; omega⟩
    have sz : ∀ _ : ℕ, cap d + y ≤ M := by unfold D at dc; intros; omega
    have enough : (∑ _i ∈ range 1, y) ≤ M := by rw [sum_range_one];omega
    have div : t = N-cap f-cap d := by unfold N;omega
    have v := cover (M:=M) (sh:=sh) width small div T (fun i _ => sz i) enough
    rw [dc] at v
    obtain ⟨b,bz,feas⟩ := v first
    exact (last.2 feas).trans bz
  intro limit N M r x m d f sh width small eq tar size pay K first
  subst t
  obtain ⟨a',b,_,first',last,bound⟩ := stepSchedule width small tar size ht hn pay hh
  have e : a' = a := first'.unique first
  subst a'
  exact ⟨b,bound.trans limit,last.1⟩

end IntervalCertificates.Acoustic.Capacity

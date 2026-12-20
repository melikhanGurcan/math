import IntervalCertificates.JointLayersTen
import IntervalCertificates.JointNineExact

/- From length ten on, the largest count in the first projection is
   the only additional restriction on a persistent pair at cap four. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four
open FiniteMasks

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

variable {m n : ℕ} {u : Key} {z : Bool} {p : Target}

theorem extend_start (large : 7 ≤ m) (le : m ≤ n)
    (h : accepts z m p.1 p.2) : accepts z n p.1 p.2 := by
  cases z
  · exact (realIff bridgeVerified).mpr
      (afterSeven bridgeVerified extensionVerified large ((realIff bridgeVerified).mp h) le)
  obtain ⟨w,f⟩ := (bridgeVerified ..).mp h
  have more := extendFixed f (n-m)
  rw [Nat.add_sub_of_le le] at more
  exact (bridgeVerified ..).mpr more

theorem persistent_target (index : keys 4 = persistent.toFinset) (large : 10 ≤ n)
    (cap : capped 4 p) (h : accepts z n p.1 p.2) :
    ∃ v ∈ persistent.toFinset, readKey v = p := by
  rw [← index,key_iff]
  refine ⟨cap,(bridgeVerified ..).mpr ?_⟩
  cases z
  · have real := (realIff bridgeVerified).mp h
    have full := (singleVerified (k:=4) (by decide) cap (noZero (by omega) real)).mp
      ⟨n, by omega, real⟩
    exact (stableVerified (k:=4) (by decide) le_rfl cap).mp full
  obtain ⟨w,f⟩ := (bridgeVerified ..).mp h
  exact (stableTest (k:=4) cap (by omega : 3*4+3 ≤ n+5)).mp
    (afterSeven bridgeVerified extensionVerified (by omega : 7 ≤ n+3) (unrestricted f) (by omega))

theorem max_width (h : accepts z n (readKey u).1 (readKey u).2) : u.1 < 2^(n+1) := by
  obtain ⟨x,hx,o⟩ := h
  apply pow_bound
  intro c hc
  obtain ⟨j,_,_,e⟩ := (o.1 c).mp hc
  exact Third.length_bound hx j c e

def checkedOutputs : Prop := ∀ v, v ∈ persistent ↔
    capped 4 (readKey v) ∧ accepts true 12 (readKey v).1 (readKey v).2

theorem at_twelve (checked : checkedOutputs) (z : Bool) (h : u ∈ persistent) :
    capped 4 (readKey u) ∧ accepts z 12 (readKey u).1 (readKey u).2 := by
  obtain ⟨cap,hit⟩ := (checked u).mp h
  refine ⟨cap,?_⟩
  cases z
  · exact liftSeven replacementVerified (by decide : 7 ≤ 3*4) cap hit
  exact hit

def keep (n : ℕ) : List Key := persistent.filter fun v => decide (v.1 < 2^(n+1))

theorem width_filter (checked : checkedOutputs) (index : keys 4 = persistent.toFinset) (z : Bool) (large : 10 ≤ n) :
    u ∈ keep n ↔ capped 4 (readKey u) ∧ accepts z n (readKey u).1 (readKey u).2 := by
  rw [keep,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨cap,hit⟩ := at_twelve checked z p
    refine ⟨cap,?_⟩
    rw [increments,List.mem_append,List.mem_cons,List.mem_singleton] at p
    rcases p with a | rfl | rfl
    · exact extend_start (p:=readKey u) (by decide : 7 ≤ 10) large (ten_present z a)
    · have le : 11 ≤ n := by
        by_contra bad
        have : n = 10 := by omega
        subst n
        exact (by decide : ¬ (4094:ℕ) < 2^(10+1)) h
      exact extend_start (p:=readKey (4094,30)) (by decide : 7 ≤ 11) le (eleven_present z)
    · have le : 12 ≤ n := by
        by_contra bad
        have low := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n+1 ≤ 12))
        exact (by decide : ¬ (8190:ℕ) < 2^12) low
      exact extend_start (p:=readKey (8190,30)) (by decide : 7 ≤ 12) le hit
  rintro ⟨c,h⟩
  obtain ⟨v,hv,e⟩ := persistent_target (p:=readKey u) index large c h
  rw [List.mem_toFinset] at hv
  exact ⟨read_inj e ▸ hv, max_width h⟩

theorem keep_complete (checked : checkedOutputs) (le : 12 ≤ n) :
    keep n = persistent := by
  apply List.filter_eq_self.mpr
  intro v hv
  exact decide_eq_true (lt_of_lt_of_le (max_width (u:=v) (at_twelve checked true hv).2)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem initial_counts : (keep 10).length = 103 ∧ (keep 11).length = 104 ∧
    persistent.length = 105 := by decide +kernel

theorem onset {r : ℕ} : stableBeyond 4 r ↔ 12 ≤ r := onsetIff

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Layers.Four

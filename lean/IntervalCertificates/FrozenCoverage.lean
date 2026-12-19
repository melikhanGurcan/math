import IntervalCertificates.PartialCoverage

namespace IntervalCertificates.Acoustic
open Finset
variable {I B Z : Type} [DecidableEq B]

/-- A branch fixes damaged sites, their surviving hits, and all
    shared parameters. Silent optional sites cost nothing. -/
structure Branch (I B : Type) where
  required : ℕ
  available : Finset I
  fixedHits : Bool → Finset B
  mask : Bool → I → Finset B
  quota : Bool → ℕ

namespace Branch
variable (z : Branch I B)

def Works (k : ℕ) : Prop := ∃ s ⊆ z.available,
  k = z.required + s.card ∧
  ∀ y, z.quota y ≤ (z.fixedHits y ∪ s.biUnion (z.mask y)).card

def Envelope (k : ℕ) : Prop :=
  z.required ≤ k ∧ k ≤ z.required + z.available.card ∧
  ∀ y, z.quota y ≤ (z.fixedHits y ∪ z.available.biUnion (z.mask y)).card ∧
    z.quota y ≤ (z.fixedHits y).card + 2*(k-z.required)

theorem more (s t : Finset I) (h : s ⊆ t) (y : Bool) :
    z.fixedHits y ∪ s.biUnion (z.mask y) ⊆ z.fixedHits y ∪ t.biUnion (z.mask y) := by
  intro x hx
  rcases mem_union.mp hx with a|a
  · exact mem_union_left _ a
  obtain ⟨i,hi,e⟩ := mem_biUnion.mp a
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,h hi,e⟩)

theorem fill {k n : ℕ} (w : z.Works k) (a : k ≤ n)
    (b : n ≤ z.required + z.available.card) : z.Works n := by
  obtain ⟨s,hs,rfl,h⟩ := w
  obtain ⟨t,st,tu,e⟩ := exists_subsuperset_card_eq hs
    (show s.card ≤ n - z.required by omega) (show n-z.required ≤ z.available.card by omega)
  exact ⟨t,tu,by omega,fun y => (h y).trans (card_le_card (z.more _ _ st y))⟩

theorem sound (two : ∀ y, ∀ i ∈ z.available, (z.mask y i).card ≤ 2)
    {k : ℕ} (w : z.Works k) : z.Envelope k := by
  obtain ⟨s,hs,rfl,h⟩ := w
  refine ⟨by omega,Nat.add_le_add_left (card_le_card hs) _,fun y =>
    ⟨(h y).trans (card_le_card (z.more _ _ hs y)),?_⟩⟩
  have l := (h y).trans (card_union_le ..)
  have := twoSlots (z.mask y) s fun i hi => two y i (hs hi)
  omega

/-- A checked witness also covers the rest of its branch interval.
    It is safe to omit every unresolved branch whose entire envelope
    is already inside this certified union. -/
theorem stop (family : Z → Branch I B)
    (two : ∀ z y, ∀ i ∈ (family z).available, ((family z).mask y i).card ≤ 2)
    (known : ℕ → Prop)
    (witness : ∀ n, known n → ∃ z k, (family z).Works k ∧
      k ≤ n ∧ n ≤ (family z).required + (family z).available.card)
    (done : Z → Prop)
    (finished : ∀ z, done z → ∀ n, (family z).Works n → known n)
    (closed : ∀ z, ¬done z → ∀ n, (family z).Envelope n → known n) (n : ℕ) :
    known n ↔ ∃ z, (family z).Works n := by
  constructor
  · intro h
    obtain ⟨i,k,e,a,b⟩ := witness n h
    exact ⟨i,(family i).fill e a b⟩
  · rintro ⟨i,e⟩
    by_cases h : done i
    · exact finished i h n e
    exact closed i h n ((family i).sound (two i) e)
end Branch
end IntervalCertificates.Acoustic

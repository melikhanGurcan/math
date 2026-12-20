import IntervalCertificates.JointCount

/- Evaluate an exact layer. The input rows are already certified, in
   both directions, by the finite-layer construction. The scan itself
   is executable. The equality tests below use kernel reduction. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Small
open FiniteMasks

def entry (a : Table) (i : ℕ) : Key :=
  let f := fun j => (a.col j >>> (8*i)) % (2^8)
  (f 0 ||| f 1 ||| f 2 ||| f 3, f 4 ||| f 6 ||| f 7 ||| f 8)

def gather (a : Table) (k : ℕ) (rows : List ℕ) : List Key :=
  rows.foldr (fun i seen =>
    let u := entry a i
    if u.2 < 2^(k+1) ∧ u ∉ seen then u :: seen else seen) []

def scan (a : Table) (k : ℕ) : List Key := gather a k (List.range a.n)

variable {a : Table} {k : ℕ} {z : Bool} {u : Key}

theorem entry_eq (a : Table) (i : ℕ) : entry a i = pack (a.row i) := rfl

theorem gather_spec (l : List ℕ) :
    u ∈ gather a k l ↔ u.2 < 2^(k+1) ∧ ∃ i ∈ l, entry a i = u := by
  induction l with
  | nil => simp [gather]
  | cons j l ih =>
    change u ∈ (if (entry a j).2 < 2^(k+1) ∧ entry a j ∉ gather a k l
      then entry a j :: gather a k l else gather a k l) ↔ _
    by_cases eq : u = entry a j
    · subst u
      by_cases h : entry a j ∈ gather a k l
      · simp [h,(ih.mp h).1]
      by_cases b : (entry a j).2 < 2^(k+1) <;> simp [h,b]
    · split <;> simp only [List.mem_cons,eq,false_or,ih] <;> grind

theorem gather_unique (a : Table) (k : ℕ) (l : List ℕ) :
    (gather a k l).Nodup := by
  induction l with
  | nil => simp [gather]
  | cons j l ih =>
    change (if (entry a j).2 < 2^(k+1) ∧ entry a j ∉ gather a k l
      then entry a j :: gather a k l else gather a k l).Nodup
    split
    · next h => exact List.nodup_cons.mpr ⟨h.2,ih⟩
    · exact ih

theorem cap_iff : capped k (readKey u) ↔ u.2 < 2^(k+1) := by
  constructor
  · exact fun h => pow_bound h
  intro small c hc
  by_contra big
  have upper := small.trans_le (Nat.pow_le_pow_right (by decide) (show k+1 ≤ c by omega))
  exact Bool.noConfusion ((show u.2.testBit c = true from hc).symm.trans
    (Nat.testBit_lt_two_pow upper))

theorem scan_spec {r : ℕ} (exactRows : exactLayer z r a) :
    u ∈ scan a k ↔ capped k (readKey u) ∧
      accepts z r (readKey u).1 (readKey u).2 := by
  rw [scan,gather_spec,cap_iff]
  apply and_congr_right
  intro _
  simp only [List.mem_range,entry_eq]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,(exactRows _).mpr ⟨i,hi,rfl⟩,output_iff.mp rfl⟩
  · rintro ⟨x,h,o⟩
    obtain ⟨i,hi,rfl⟩ := (exactRows _).mp h
    exact ⟨i,hi,read_inj (output_iff.mpr o)⟩

/-- Both initializations compute the mathematical keys at the stable length. -/
theorem scan_keys (pos : 0 < k) (exactRows : exactLayer z (3*k) a) :
    (scan a k).toFinset = keys k := by
  ext u
  rw [List.mem_toFinset,scan_spec exactRows]
  have e : u ∈ keys k ↔ ∃ v ∈ keys k, readKey v = readKey u := by
    constructor
    · exact fun h => ⟨u,h,rfl⟩
    · rintro ⟨v,h,eq⟩
      exact read_inj eq ▸ h
  rw [e,key_iff]
  apply and_congr_right
  intro cap
  cases z with
  | true => exact Iff.rfl
  | false =>
    exact (realIff bridgeVerified).trans ((stableVerified pos le_rfl cap).trans
      (bridgeVerified true (3*k) _ _).symm)

theorem scan_length (pos : 0 < k) (exactRows : exactLayer z (3*k) a) :
    (scan a k).length = (keys k).card := by
  rw [← scan_keys pos exactRows]
  exact (List.toFinset_card_of_nodup (gather_unique ..)).symm

def first : Finset Key := {(0,0),(2,2),(6,2),(14,2)}
def second : Finset Key :=
  {(0,0),(2,2),(4,4),(6,2),(6,6),(12,4),(14,2),(14,6),(28,4),(30,6),(62,6),(126,6)}

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

theorem test_zero : (scan a3 0).toFinset = {(0,0)} ∧
    (scan b3 0).toFinset = {(0,0)} := by
  decide +kernel

theorem test_one : (scan a3 1).toFinset = first ∧ (scan b3 1).toFinset = first := by
  decide +kernel

theorem test_two : (scan a6 2).toFinset = second ∧ (scan b6 2).toFinset = second := by
  decide +kernel

theorem keys_one : keys 1 = first :=
  (scan_keys (k:=1) (by decide) a3_exact).symm.trans test_one.1

theorem keys_two : keys 2 = second :=
  (scan_keys (k:=2) (by decide) b6_exact).symm.trans test_two.2

/-- Apply the actual cap at the first stable length, even at cap zero. -/
noncomputable def persistentKeys (k : ℕ) :=
  (keys (max 1 k)).filter fun v => v.2 < 2^(k+1)

def extras (k : ℕ) : ℕ := if k = 0 then 1 else if k = 1 then 3 else 4

def tally (a : Table) (k : ℕ) : ℕ := (scan a k).length + extras k

theorem scan_persistent (exactRows : exactLayer z (3 * max 1 k) a) :
    (scan a k).toFinset = persistentKeys k := by
  have hi : 0 < max 1 k := by omega
  ext v
  rw [persistentKeys, Finset.mem_filter, ← scan_keys hi exactRows,
    List.mem_toFinset, List.mem_toFinset, scan_spec exactRows, scan_spec exactRows,
    ← cap_iff]
  constructor
  · rintro ⟨hk,ha⟩
    exact ⟨⟨fun i h => (hk i h).trans (le_max_right ..), ha⟩, hk⟩
  · exact fun h => ⟨h.2,h.1.2⟩

theorem summary_keys :
    persistentKeys 0 = {(0,0)} ∧ persistentKeys 1 = first ∧ persistentKeys 2 = second := by
  change ((keys 1).filter fun v => v.2 < 2) = _ ∧
    ((keys 1).filter fun v => v.2 < 4) = _ ∧ ((keys 2).filter fun v => v.2 < 8) = _
  rw [keys_one,keys_two]
  decide +kernel

noncomputable section
open scoped Classical

def tails (k : ℕ) : Finset Target := (persistentKeys k).image readKey

def brief (k : ℕ) : Finset Target :=
  (shortIndices.filter fun v => v.2 ≤ k).image intervals

def catalogue (k : ℕ) := tails k ∪ brief k

variable {p : Target}

theorem tails_iff :
    p ∈ tails k ↔ capped k p ∧ PairAt (3 * max 1 k) p.1 p.2 := by
  have pos : 0 < max 1 k := by omega
  rw [tails, persistentKeys, Finset.mem_image]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨hv,cap⟩ := Finset.mem_filter.mp h
    have m : readKey v ∈ recurring (max 1 k) :=
      Finset.mem_image.mpr ⟨v,hv,rfl⟩
    exact ⟨cap_iff.mpr cap,((mem_recurring pos).mp m).2⟩
  · rintro ⟨cap,h⟩
    have m : p ∈ recurring (max 1 k) :=
      (mem_recurring pos).mpr ⟨fun i hi => (cap i hi).trans (le_max_right ..),h⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp m
    exact ⟨v,Finset.mem_filter.mpr ⟨hv,cap_iff.mp cap⟩,rfl⟩

theorem brief_iff : p ∈ brief k ↔ capped k p ∧ p ∈ short := by
  rw [brief,Finset.mem_image,short,Finset.mem_image]
  constructor
  · rintro ⟨v,h,rfl⟩
    obtain ⟨hv,b⟩ := Finset.mem_filter.mp h
    exact ⟨fun i hi => (show i ≤ v.2 from hi).trans b, v, hv, rfl⟩
  · rintro ⟨cap,v,hv,rfl⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hv,cap v.2 le_rfl⟩,rfl⟩

theorem all_lengths :
    p ∈ catalogue k ↔ capped k p ∧ ∃ r, 1 ≤ r ∧ PairAt r p.1 p.2 := by
  rw [catalogue, Finset.mem_union, tails_iff, brief_iff]
  constructor
  · rintro (⟨cap,h⟩ | ⟨cap,h⟩)
    · exact ⟨cap,_,by omega,h⟩
    exact ⟨cap,(zeroTargets (short_facts h).1).mpr (mem_short.mp h)⟩
  · rintro ⟨cap,h⟩
    by_cases hz : p.1 0
    · exact Or.inr ⟨cap,mem_short.mpr ((zeroTargets hz).mp h)⟩
    exact Or.inl ⟨cap,(singleVerified (k:=max 1 k) (by omega)
      (fun i hi => (cap i hi).trans (le_max_right ..)) hz).mp h⟩

theorem brief_card (k : ℕ) : (brief k).card = extras k := by
  rw [brief, Finset.card_image_of_injective _ intervals_inj]
  match k with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | k+2 =>
    have h : (shortIndices.filter fun v => v.2 ≤ k+2) = shortIndices := by
      apply Finset.filter_true_of_mem
      intro v hv
      have b : ∀ w ∈ shortIndices, w.2 ≤ 2 := by decide +kernel
      exact le_trans (b v hv) (by omega)
    rw [h,extras,if_neg (by omega),if_neg (by omega)]
    decide +kernel

theorem exact_total (k : ℕ) :
    (catalogue k).card = (persistentKeys k).card + extras k := by
  have d : Disjoint (tails k) (brief k) := by
    apply Finset.disjoint_left.mpr
    intro p h b
    exact noZero (by omega : 3 ≤ 3 * max 1 k) (tails_iff.mp h).2
      (short_facts (brief_iff.mp b).2).1
  rw [catalogue, Finset.card_union_of_disjoint d, tails,
    Finset.card_image_of_injective _ read_inj, brief_card]

theorem verified_tally (exactRows : exactLayer z (3 * max 1 k) a) :
    tally a k = (catalogue k).card := by
  rw [tally,exact_total,← scan_persistent exactRows,scan,
    List.toFinset_card_of_nodup (gather_unique ..)]

theorem counts :
    (catalogue 0).card = 2 ∧ (catalogue 1).card = 7 ∧ (catalogue 2).card = 16 := by
  rw [exact_total,exact_total,exact_total, summary_keys.1,summary_keys.2.1,summary_keys.2.2]
  decide +kernel

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Small

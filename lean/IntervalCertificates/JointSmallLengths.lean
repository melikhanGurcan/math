import IntervalCertificates.JointSmall

/- Exact fixed-length spectra at small caps. The set, not just its
   cardinality, can be read from a table of depth at most six. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Small.Lengths
open FiniteMasks

def layer (n : ℕ) : Table :=
  if n = 1 then a1 else if n = 2 then a2 else if n = 3 then a3 else
  if n = 4 then a4 else if n = 5 then a5 else a6

variable {n k : ℕ} {p : Target}

theorem exact_layer (pos : 1 ≤ n) : exactLayer false (min n 6) (layer n) := by
  by_cases h : n < 6
  · rw [min_eq_left h.le]
    have small : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases small with rfl|rfl|rfl|rfl|rfl
    · exact a1_exact
    · exact a2_exact
    · exact a3_exact
    · exact a4_exact
    · exact a5_exact
  rw [min_eq_right (by omega),layer,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact a6_exact

def size (k n : ℕ) : ℕ := (scan (layer n) k).length

def series (k : ℕ) := [size k 1, size k 2, size k 3, size k 4, size k 5, size k 6]

noncomputable section
open scoped Classical

def outcomes (k n : ℕ) : Finset Target :=
  (scan (layer n) k).toFinset.image readKey

theorem fixed_length (pos : 1 ≤ n) (low : k ≤ 2) :
    p ∈ outcomes k n ↔ capped k p ∧ PairAt n p.1 p.2 := by
  have shift (c : capped k p) : PairAt (min n 6) p.1 p.2 ↔ PairAt n p.1 p.2 := by
    by_cases e : n ≤ 6
    · rw [min_eq_left e]
    rw [min_eq_right (by omega)]
    have stable := (onsetIff (k:=k) (n:=6)).mpr (by omega)
    exact stable 6 n (by decide) pos le_rfl (by omega) p.1 p.2 c
  rw [outcomes,Finset.mem_image]
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨c,t⟩ := (scan_spec (exact_layer pos)).mp (List.mem_toFinset.mp h)
    exact ⟨c,(shift c).mp ((realIff bridgeVerified).mp t)⟩
  · rintro ⟨c,t⟩
    obtain ⟨x,h,o⟩ := (realIff bridgeVerified).mpr ((shift c).mpr t)
    obtain ⟨i,hi,rfl⟩ := (exact_layer pos _).mp h
    let u := pack ((layer n).row i)
    have eu : readKey u = p := output_iff.mpr o
    refine ⟨u,List.mem_toFinset.mpr ((scan_spec (exact_layer pos)).mpr ?_),eu⟩
    rw [eu]
    exact ⟨c,_,(exact_layer pos _).mpr ⟨i,hi,rfl⟩,o⟩

theorem size_eq (k n : ℕ) : (outcomes k n).card = size k n := by
  rw [outcomes,Finset.card_image_of_injective _ read_inj,size,scan,
    List.toFinset_card_of_nodup (gather_unique ..)]

theorem beyond (h : 6 ≤ n) : size k n = size k 6 := by
  have e : layer n = a6 := by simp [layer, show n ≠ 1 by omega,
    show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega]
  rw [size,e]
  rfl

set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

theorem fixed_counts : series 0 = [0,1,1,1,1,1] ∧ series 1 = [1,3,4,4,4,4] ∧
    series 2 = [1,4,6,10,11,12] := by
  decide +kernel

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Small.Lengths

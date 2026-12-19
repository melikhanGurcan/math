import IntervalCertificates.Geometry

/- A sharp interval in a simultaneous two-centre direction.
   An alternative witness uses the free third coordinate. -/
namespace IntervalCertificates.Room
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def moved (t : ℝ) : Fin 6 → ℝ :=
  ![-10,-234/17,(170*t-1860)/177,5,62/17,137/17]

theorem inward (t : ℝ) (lo : -168/17 < t) (hi : t < 540/17) :
    region (together t) := by
  refine ⟨moved t, ⟨?_,?_⟩,?_⟩
  · norm_num [val,together]
  · intro i
    fin_cases i <;> norm_num [realRows,castVec,sharedRows,sharedW,moved,rhs,dot,
      Fin.sum_univ_succ,val,together] <;> linarith
  · intro i h
    fin_cases i <;> first | (exfalso; exact h (by decide)) |
      (norm_num [realRows,castVec,sharedRows,sharedW,moved,rhs,dot,
        Fin.sum_univ_succ,val,together] <;> linarith)

theorem outward (t : ℝ) (h : region (together t)) :
    -168/17 < t ∧ t < 540/17 := by
  obtain ⟨x, hx, hs⟩ := h
  have a := hx.2 ⟨0,by decide⟩
  have b := hx.2 ⟨7,by decide⟩
  have c := hx.2 ⟨12,by decide⟩
  have d := hx.2 ⟨15,by decide⟩
  have f := hx.2 ⟨19,by decide⟩
  have g := hx.2 ⟨20,by decide⟩
  have lo := hs ⟨4,by decide⟩ (by decide)
  have hi := hs ⟨5,by decide⟩ (by decide)
  have r := hx.2 ⟨16,by decide⟩
  have s := hx.2 ⟨23,by decide⟩
  norm_num [realRows,castVec,sharedRows,sharedW,rhs,dot,Fin.sum_univ_succ,val,together]
    at a b c d f g lo hi r s
  constructor <;> linarith

theorem exactSlice (t : ℝ) :
    region (together t) ↔ -168/17 < t ∧ t < 540/17 :=
  ⟨outward t, fun h => inward t h.1 h.2⟩

theorem sliceUnique (t : ℝ) (lo : -168/17 < t) (hi : t < 540/17) :
    ∃! u, attains (together t) u :=
  (uniqueIff _ (inward t lo hi)).mpr (by norm_num [slack,together])
end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.exactSlice
#print axioms IntervalCertificates.Room.sliceUnique

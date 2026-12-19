import IntervalCertificates.Geometry
import IntervalCertificates.Sizes

namespace IntervalCertificates.Room
open scoped Classical
noncomputable section

theorem fullMinimum (e : E) (h : region e) :
    good e (if slack e = 0 then 5 else 6) := by
  refine ⟨(regionValue e h).1, ?_, ?_⟩
  · split
    · rename_i hz
      exact ⟨_,(twoOnFace e hz).2.1,massFive⟩
    · exact ⟨_,comboDual e (1/17) 0 (by norm_num) le_rfl (by norm_num) (zero_mul _),massSix⟩
  · intro u du
    obtain ⟨a,g,ha,hg,n,q,rfl⟩ := (allMultipliers e h u).mp du
    rcases ha.eq_or_lt with h0 | ha'
    · have hg' : g = 1/34 := by linarith
      have hz : slack e = 0 := (mul_eq_zero.mp q).resolve_left (by linarith)
      rw [← h0,hg',massFive,if_pos hz]
    rcases hg.eq_or_lt with g0 | hg'
    · have ha0 : a = 1/17 := by linarith
      rw [← g0,ha0,massSix]
      split <;> decide
    rw [massSeven _ _ ha' hg']
    split <;> decide

theorem interiorMass (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    rowMass (segment t) = 7 :=
  massSeven _ _ (by linarith) (by linarith)

theorem boxedGeometry (e : E) (h : cover flat e ∨ cover weighted e ∨ cover axis e) :
    ((∃! u, attains e u) ↔ 0 < slack e) ∧
    (slack e = 0 → ∀ u, attains e u ↔ ∃! t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u = segment t) :=
  ⟨uniqueIff e (fromBand e (boxes h)),boundaryIff e (fromBand e (boxes h))⟩

end
end IntervalCertificates.Room
#print axioms IntervalCertificates.Room.fullMinimum
#print axioms IntervalCertificates.Room.interiorMass
#print axioms IntervalCertificates.Room.boxedGeometry

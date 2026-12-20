import IntervalCertificates.JointBridgePath

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth
noncomputable section

/-- Both count automata describe exactly the pairs of support spectra
    of all words, including the empty word and the absent-start mode. -/
theorem bridgeVerified : bridge := by
  intro z n P Q
  constructor
  · rintro ⟨x,⟨u,rfl,rfl⟩,o⟩
    obtain ⟨w,e⟩ := Trace.everyList u z
    exact ⟨w,Trace.outputs.mp (by rw [e];exact o)⟩
  · rintro ⟨w,h⟩
    exact ⟨_,Trace.packedReached w,Trace.outputs.mpr h⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth

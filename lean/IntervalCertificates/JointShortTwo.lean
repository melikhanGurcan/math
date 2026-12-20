import IntervalCertificates.JointShortGap

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section
set_option maxHeartbeats 3000000
/- The unrestricted start at cap two needs a separate example.
   The fixed start at length three behaves differently. -/

def pair2 := readKey (4,4)

theorem small_test :
    pack (run (Terminal.startMask false) [0,0,1,6]) = (4,4) ∧
    pack (run (Terminal.startMask true) [0,1,6]) = (4,4) ∧
    ∀ a b c : Letter, pack (run (Terminal.startMask false) [a,b,c]) ≠ (4,4) := by
  decide +kernel

theorem pair2_cap : ∀ c, pair2.2 c → c ≤ 2 := by
  apply Small.cap_iff.mpr
  decide

theorem pair2_width : ∀ c, pair2.1 c → c ≤ 3 := by
  intro c t
  have u := pair2_cap c t
  omega

theorem at_four : accepts false 4 pair2.1 pair2.2 := by
  refine ⟨_,⟨[0,0,1,6],rfl,rfl⟩,?_⟩
  rw [← Terminal.start_ok,run_eq]
  exact (output_iff (p:=pair2)).mp (congrArg readKey small_test.1)

theorem when_fixed : accepts true 3 pair2.1 pair2.2 := by
  refine ⟨_,⟨[0,1,6],rfl,rfl⟩,?_⟩
  rw [← Terminal.start_ok,run_eq]
  exact (output_iff (p:=pair2)).mp (congrArg readKey small_test.2.1)

theorem not_three : ¬ accepts false 3 pair2.1 pair2.2 := by
  rintro ⟨_,⟨w,l,rfl⟩,o⟩
  have shape : ∃ a b c, w = [a,b,c] := by
    rcases w with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ <;> simp at l
    subst t
    exact ⟨a,b,c,rfl⟩
  obtain ⟨a,b,c,rfl⟩ := shape
  rw [← Terminal.start_ok,run_eq] at o
  exact small_test.2.2 a b c (read_inj (output_iff (p:=pair2) |>.mpr o))

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short

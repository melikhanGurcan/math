import IntervalCertificates.JointTerminalWitness

/- Exact classification by the largest all-support count. Lower counts
   are left unconstrained by this theorem outside the two terminal widths. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal
open FiniteMasks
noncomputable section

variable {m n k r : ℕ} {z : Bool} {P Q : Counts}

theorem length_needed (h : accepts z m P Q) (p : P r) : r ≤ m := by
  obtain ⟨x,hx,o⟩ := h
  obtain ⟨i,_,_,e⟩ := (o.1 r).mp p
  exact Third.length_bound hx i r e

theorem at_cutoff (pos : 0 < k) (long : 3 ≤ m)
    (cap : ∀ c, Q c → c ≤ k) (h : accepts z m P Q) :
    accepts true (3*k) P Q := by
  apply (bridgeVerified ..).mpr
  cases z
  · have real := (realIff bridgeVerified).mp h
    exact (stableVerified pos le_rfl cap).mp
      ((singleVerified pos cap (noZero long real)).mp ⟨m,by omega,real⟩)
  obtain ⟨w,f⟩ := (bridgeVerified ..).mp h
  obtain ⟨u,g⟩ := extendFixed f (3*k)
  exact fixedSuffix g cap (by omega)

theorem later (long : 3 ≤ m) (le : m ≤ n) (h : accepts z m P Q) :
    accepts z n P Q := by
  cases z
  · have real := (realIff bridgeVerified).mp h
    exact (realIff bridgeVerified).mpr
      (persistenceVerified (by omega) (noZero long real) real le)
  obtain ⟨w,f⟩ := (bridgeVerified ..).mp h
  have more := extendFixed f (n-m)
  rw [Nat.add_sub_of_le le] at more
  exact (bridgeVerified ..).mpr more

theorem permitted (big : 2 ≤ k) (large : ∃ c, P c ∧ 3*k ≤ c+1)
    (cap : ∀ c, Q c → c ≤ k) (h : accepts z m P Q) :
    ((P = positive (3*k-1) ∧ 3*k-1 ≤ m) ∨ (P = positive (3*k) ∧ 3*k ≤ m)) ∧
    Q = positive k := by
  have long : 3 ≤ m := by
    obtain ⟨c,hc,l⟩ := large
    have := length_needed h hc
    omega
  obtain ⟨e,eq⟩ := classify big large cap (at_cutoff (by omega) long cap h)
  refine ⟨?_,eq⟩
  rcases e with f|f
  · exact Or.inl ⟨f,length_needed h (by rw [f]; unfold positive; omega)⟩
  exact Or.inr ⟨f,length_needed h (by rw [f]; unfold positive; omega)⟩

theorem both_starts (z : Bool) (big : 2 ≤ k) :
    (accepts z m P Q ∧ (∀ c, Q c → c ≤ k) ∧ (∃ c, P c ∧ 3*k ≤ c+1)) ↔
    ((P = positive (3*k-1) ∧ 3*k-1 ≤ m) ∨ (P = positive (3*k) ∧ 3*k ≤ m)) ∧
    Q = positive k := by
  constructor
  · exact fun ⟨h,c,l⟩ => permitted big l c h
  rintro ⟨(⟨rfl,le⟩|⟨rfl,le⟩),rfl⟩
  · refine ⟨later (by omega) le (attain z false big),fun _ h => h.2,3*k-1,?_,by omega⟩
    unfold positive
    omega
  have h := attain z true big
  rw [show 3*k-1 + true.toNat = 3*k by simp; omega] at h
  refine ⟨later (by omega) le h,fun _ g => g.2,3*k,?_,by omega⟩
  unfold positive
  omega

/-- Real slopes of any prescribed length. -/
theorem real_widths (big : 2 ≤ k) :
    (PairAt m P Q ∧ (∀ c, Q c → c ≤ k) ∧ (∃ c, P c ∧ 3*k ≤ c+1)) ↔
    ((P = positive (3*k-1) ∧ 3*k-1 ≤ m) ∨ (P = positive (3*k) ∧ 3*k ≤ m)) ∧
    Q = positive k := by
  rw [← realIff bridgeVerified]
  exact both_starts false big

theorem word_widths (z : Bool) (big : 2 ≤ k) :
    ((∃ w : Prescribed.Word m, Fits w z P Q) ∧
      (∀ c, Q c → c ≤ k) ∧ (∃ c, P c ∧ 3*k ≤ c+1)) ↔
    ((P = positive (3*k-1) ∧ 3*k-1 ≤ m) ∨ (P = positive (3*k) ∧ 3*k ≤ m)) ∧
    Q = positive k := by
  rw [← bridgeVerified]
  exact both_starts z big

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Terminal

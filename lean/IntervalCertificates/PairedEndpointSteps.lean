import IntervalCertificates.PairedEndpointUpper

namespace IntervalCertificates.Acoustic.Paired.Ratio.Endpoint
open Finset
noncomputable section

/- From one contact to the next, two tangent pieces or one fraction.
   The starting point may be the left endpoint one. -/

variable {T : Finset ℝ} {c i j x : ℝ}

theorem tangentFloor (ok : c ≤ 1) (a : 1 ≤ i) (b : i < 2) (h : i ≤ x) :
    c ≤ val (tangent i) x := by
  have d := afterContact b a h
  rw [tangentOne] at d
  exact ok.trans (a.trans (h.trans d))

theorem finalStep (ok : c ≤ 1) (a : 1 ≤ i) (b : i < 2)
    (last : ∀ t ∈ T, t ≤ i) : Cell c T true i 2 :=
  tangentCell b a b.le (.inl le_rfl) (fun t m => .inl (last t m))
    (fun t m => atContact b ((last t m).trans_lt b))
    (fun t m => afterContact b (last t m) b.le)
    (tangentFloor ok a b le_rfl) (tangentFloor ok a b b.le)

theorem nextStep (valid : Interior T) (ok : c ≤ 1)
    (a : 1 ≤ i) (o : i ≤ j) (b : j < 2)
    (between : ∀ t ∈ T, t ≤ i ∨ j ≤ t) :
    Pieces (Cell c T true) i j 2 ∧ Pieces (Cell c T false) i j 1 := by
  have lo := o.trans_lt b
  obtain ⟨x,h,k,e⟩ := lineMeet o (atContact lo b) (atContact b lo)
  have dom : Dominates T i x := by
    intro t m
    rcases between t m with lt|gt
    · exact afterContact lo lt h
    rw [e]
    exact beforeContact (valid t m).2 gt k
  have floor := tangentFloor ok a lo h
  have left : Cell c T true i x :=
    tangentCell lo a h (.inl le_rfl) (fun t m => (between t m).imp_right (k.trans ·))
      (fun t m => atContact lo (valid t m).2) dom (tangentFloor ok a lo le_rfl) floor
  have right : Cell c T true x j :=
    tangentCell b (a.trans h) k (.inr le_rfl) (fun t m => (between t m).imp_left (·.trans h))
      (fun t m => (dom t m).trans e.le) (fun t m => atContact b (valid t m).2)
      (floor.trans e.le) (tangentFloor ok (a.trans o) b le_rfl)
  exact ⟨.join (i := 1) (j := 1) (.leaf h left) (.leaf k right),
    .leaf o (fractionCell valid ok a o b between)⟩

theorem firstStep (valid : Interior T) (first : i ∈ T)
    (small : ∀ t ∈ T, i ≤ t) (low : c ≤ threshold i) :
    Pieces (Cell c T true) 1 i 1 := by
  obtain ⟨a,b⟩ := valid _ first
  have ok := low.trans (belowOne a b).le
  have start : Dominates T i 1 :=
    fun t m => beforeContact (valid t m).2 (small t m) a.le
  exact .leaf a.le (tangentCell b le_rfl a.le (.inr le_rfl)
    (fun t m => .inr (small t m)) start (fun t m => atContact b (valid t m).2)
    low (tangentFloor ok a.le b le_rfl))

end
end IntervalCertificates.Acoustic.Paired.Ratio.Endpoint

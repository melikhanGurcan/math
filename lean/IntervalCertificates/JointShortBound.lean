import IntervalCertificates.JointShortShadow

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short
open FiniteMasks
noncomputable section

def viable (r : ℕ) (s : FilterId) (u : Mask) :=
  decide (∃ i : Index, i.val < 4 ∧ available s i ∧ (u i).testBit r = true) &&
  decide (affordable (r+3) s u)

def shadowTest (r : ℕ) (b : Bool) (a t : Rows) (s : FilterId) (d : Letter) :=
  (a (prev d s)).all fun u =>
    let v := Third.rise u d
    !viable (r+1) s v || (t s).any (compare (r+1) 0 b s v)

variable {a t : Rows} {r e : ℕ} {s : FilterId} {x : Record} {d : Letter}
  {z b : Bool} {u : Mask}

theorem viable_ok (positive : 1 ≤ r)
    (lo : low r e s (decode u) x)
    (hi : trial e s (decode u) x) (hx : full (r+3*e) s x)
    (hb : bound s x (r+3*e+3)) : viable r s u = true := by
  apply (Bool.and_eq_true ..).mpr
  constructor
  · rcases hx with h | ⟨i,ip,v,g⟩
    · omega
    exact decide_eq_true ⟨i,ip,v,(lo i ip v).2 g⟩
  apply decide_eq_true
  apply affordable_iff.mpr
  intro i ip v c g
  by_cases l : c < 2
  · omega
  have := hb i ip v _ (hi i ip v c g (Or.inr (by omega)))
  omega

theorem progress (old : shadows r e a) (phase : e = 0 ∨ b = true)
    (ok : ∀ t' d', shadowTest r b a t t' d' = true) : shadows (r+1) e t := by
  intro z s y hy bd hf
  rw [show r+1+3*e = r+3*e+1 by omega] at hy bd hf
  obtain ⟨x,d,hx,rfl⟩ := (reached_step ..).mp hy
  rw [show r+3*e+1+3 = r+3*e+3+1 by omega] at bd
  obtain ⟨u,hu,lo,hi⟩ := old z _ _ hx (back bd) (full_back hx hf)
  have l : low (r+1) e s (decode (Third.rise u d)) (advance x d) := by
    rw [Third.rise_eq,step_eq]
    exact next_low hx lo
  have h : trial e s (decode (Third.rise u d)) (advance x d) := by
    rw [Third.rise_eq,step_eq]
    exact next_lower hi
  rw [show r+3*e+1 = r+1+3*e by omega] at hf
  rw [show r+3*e+3+1 = r+1+3*e+3 by omega] at bd
  have good := viable_ok (by omega) l h hf bd
  have f := List.all_eq_true.mp (ok s d) u hu
  simp only [good,Bool.not_true,Bool.false_or,List.any_eq_true] at f
  obtain ⟨v,hv,eq⟩ := f
  exact ⟨v,hv,compare_ok l h phase eq⟩

theorem reenter (old : shadows 9 e a)
    (ok : ∀ s, (a s).all (fun u => (t s).any (compare 6 1 true s u)) = true) :
    shadows 6 (e+1) t := by
  intro z s x hx bd hf
  rw [show 6+3*(e+1) = 9+3*e by omega] at hx bd hf
  obtain ⟨u,hu,l,h⟩ := old z s x hx bd hf
  obtain ⟨v,hv,g⟩ := List.any_eq_true.mp (List.all_eq_true.mp (ok s) u hu)
  have h' : trial e s (decode u) x := fun j hj v c q _ => h j hj v c q
  exact ⟨v,hv,compare_ok l h' (Or.inr rfl) g⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Short

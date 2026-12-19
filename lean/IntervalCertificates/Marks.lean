import IntervalCertificates.Total

namespace IntervalCertificates.Pentagons
noncomputable section

/-- Coefficient of degree k after adjoining one marked occurrence. -/
noncomputable def shiftMark (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => f k

/-- States at block m and degree k, in the order A, B, C with a preceding A,
    and C still requiring a following B. Only covered C to B adds a mark. -/
noncomputable def markedStages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => fun k => if k = 0 then (1,1,0,1) else (0,0,0,0)
  | m+1 => fun k =>
    let (a,b,c,z) := markedStages m k
    (a+(b+c), (b+z)+shiftMark (fun j => (markedStages m j).2.2.1) k, a, b+c)

/-- Accept the first three states. -/
def markedTotal (m k : ℕ) : ℕ :=
  (markedStages m k).1 + ((markedStages m k).2.1 + (markedStages m k).2.2.1)

end
end IntervalCertificates.Pentagons

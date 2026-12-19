import IntervalCertificates.AcousticGrid

/- A single assignment of four labels. The centres a,b at receiver zero
   and d,f at receiver one are recorded in the respective clock readings,
   in direct, reflected order. -/
namespace IntervalCertificates.Acoustic.Arrival
noncomputable section

/-- Four closed timing tests for one emission time. -/
def Fits (W c x ε a b d f e : ℝ) : Prop :=
  |e+x-a| ≤ ε ∧ |e+W-x-b| ≤ ε ∧ |e+x-1+c-d| ≤ ε ∧ |e+W-x-1+c-f| ≤ ε

/-- Six pairwise comparisons in four parameter directions. -/
def Bands (W c x ε a b d f : ℝ) : Prop :=
  |W - (b-a+2*x)| ≤ 2*ε ∧ |W - (f-d+2*x)| ≤ 2*ε ∧
  |c - (d-a+1)| ≤ 2*ε ∧ |c - (f-b+1)| ≤ 2*ε ∧
  |W+c - (f-a+2*x+1)| ≤ 2*ε ∧ |W-c - (b-d+2*x-1)| ≤ 2*ε

end
end IntervalCertificates.Acoustic.Arrival

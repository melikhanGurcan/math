import IntervalCertificates.Perturbation

namespace IntervalCertificates.Pentagons
noncomputable section
variable {m : ℕ}

/-- Agreement of the two strict comparisons with a cut includes equality at it. -/
def SameSide (k x y : ℝ) : Prop := (x < k ↔ y < k) ∧ (k < x ↔ k < y)

/-- Seven cells when the middle cut matters, five otherwise. -/
def SameCell (inner : Prop) (x y : ℝ) : Prop :=
  SameSide (-1) x y ∧ SameSide 1 x y ∧ (inner → SameSide 0 x y)

def PairCell (inner : Prop) (a b a' b' : ℝ) : Prop :=
  (0 < a ↔ 0 < a') ∧ (0 < b ↔ 0 < b') ∧
  (inner → (a < b ↔ a' < b') ∧ (b < a ↔ b' < a'))

def SamePartition (s t : Fin m → ℝ) : Prop :=
  ∀ i, SameCell (i.val + 1 < m) (s i) (t i)

def SameSupports (s t : Fin m → ℝ) : Prop :=
  ∀ S, (∃ u, NormalAt s u ∧ rows u = S) ↔ (∃ v, NormalAt t v ∧ rows v = S)

theorem sideSymm {k x y : ℝ} (h : SameSide k x y) : SameSide k y x := ⟨h.1.symm,h.2.symm⟩
theorem cellSymm {I : Prop} {x y : ℝ} (h : SameCell I x y) : SameCell I y x :=
  ⟨sideSymm h.1,sideSymm h.2.1,fun z => sideSymm (h.2.2 z)⟩
theorem cellRefl (I : Prop) (x : ℝ) : SameCell I x x :=
  ⟨⟨Iff.rfl,Iff.rfl⟩,⟨Iff.rfl,Iff.rfl⟩,fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩
end
end IntervalCertificates.Pentagons

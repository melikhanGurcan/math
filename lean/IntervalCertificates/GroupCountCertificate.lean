import IntervalCertificates.GroupCountProject

/- Transport the doubled perfect-matching certificate to the interval
   formula. Charge only original edges, using the lexicographic prices.
   One tight certificate works under all singleton budgets. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated
noncomputable section

variable {V J : Finset ℕ} {H E T K P : Edges} {N F : ℕ} {y : ℕ → ℤ} {z : Finset ℕ → ℤ}

def liftedPrice (V : Finset ℕ) (E H : Edges) (e : Finset ℕ) : ℤ :=
  if e ∈ H then (edgePrice V E e : ℤ) else 0

theorem originalSum (V : Finset ℕ) (E H K : Edges) :
    (∑ e ∈ K, liftedPrice V E H e) = (totalPrice V E (K ∩ H) : ℤ) := by
  have eq : K.filter (fun e => e ∈ H) = K ∩ H := by ext; simp
  unfold liftedPrice totalPrice
  rw [← sum_filter (fun e => e ∈ H) (fun e => (edgePrice V E e : ℤ)),eq,Nat.cast_sum]

theorem certifiedSeed (sim : Simple V H) (dis : Disjoint J V)
    (size : J.card = V.card - 2 * required N F H)
    (prices : Prices (V ∪ J) (augmented V J H) (liftedPrice V E H) y P z)
    (perfect : Perfect (V ∪ J) (augmented V J H) K)
    (tight : (∑ i ∈ V ∪ J, y i) + (∑ A ∈ P, z A) = 2 * (∑ e ∈ K, liftedPrice V E H e)) :
    Preferred N F E H (K ∩ H) := by
  obtain ⟨T,f,h,p,eq⟩ := (perfectIff sim dis size).mp perfect
  have sub := (seedIff.mp h).1
  have seed : K ∩ H ∈ seeds N F H := by
    rw [eq,originalOnly sim dis sub]
    exact h
  apply pricePreferred sim seed
  intro M m
  obtain ⟨g,a⟩ := pairingExists sim size m
  have cover := (perfectIff sim dis size).mpr ⟨M,g,m,a,rfl⟩
  have opt := (doubledOptimal (augmentedSimple sim dis) prices perfect tight).2 _ cover
  rw [originalSum,originalSum,originalOnly sim dis (seedIff.mp m).1] at opt
  exact Int.ofNat_le.mp opt

theorem certifiedLower (sim : Simple V H) (low : E ⊆ H) (dis : Disjoint J V)
    (size : J.card = V.card - 2 * required N F H)
    (prices : Prices (V ∪ J) (augmented V J H) (liftedPrice V E H) y P z)
    (perfect : Perfect (V ∪ J) (augmented V J H) K)
    (tight : (∑ i ∈ V ∪ J, y i) + (∑ A ∈ P, z A) = 2 * (∑ e ∈ K, liftedPrice V E H e)) :
    ∀ s D, Fits N s D F (profile H) s →
      lowerSize N s D F E H = max (s-D) (quotaCost (N-F-D) (E ∪ (K ∩ H))) ∧
      ∃ L, E ∪ (K ∩ H) ⊆ L ∧ L ⊆ H ∧ Same N s D F L H ∧
        L.card = lowerSize N s D F E H ∧
        ∀ B, E ⊆ B → B ⊆ H → Same N s D F B H → L.card ≤ B.card := by
  intro s D hit
  have opt := certifiedSeed sim dis size prices perfect tight
  have eq := preferredOptimal sim opt D
  have hi := lowerSizeBound sim low (Subset.refl _) hit (fun _ => Iff.rfl)
  obtain ⟨L,l,u,c,a⟩ := lowerWithSeed sim low hit opt.1 eq le_rfl hi
  exact ⟨by rw [lowerSize,eq],L,l,u,a,c,
    fun _ b h t => c.le.trans (lowerSizeBound sim b h hit t)⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge

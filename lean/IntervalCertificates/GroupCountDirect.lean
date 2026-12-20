import IntervalCertificates.GroupCountCertificate

/- Graph-level transport for the binary prices. Original optional edges
   cost one. A dummy pair costs one exactly when its dummy is not free
   and its original label is outside the compulsory support. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated
noncomputable section
open scoped Classical

variable {V J G : Finset ℕ} {H E T K P : Edges} {N D F : ℕ}
variable {f : ℕ → ℕ} {y : ℕ → ℤ} {z : Finset ℕ → ℤ}

def binaryPrice (E H : Edges) (G e : Finset ℕ) : ℤ :=
  if e ∈ H then (if e ∉ E then 1 else 0)
  else if Disjoint e G ∧ Disjoint e (verts E) then 1 else 0

theorem dummyUnit (sim : Simple V H) (low : E ⊆ H) (dis : Disjoint J V)
    (free : G ⊆ J) {i x : ℕ} (hi : i ∈ J) (hx : x ∈ V) :
    binaryPrice E H G {i,x} = if i ∉ G ∧ x ∈ V \ verts E then 1 else 0 := by
  have outside : ({i,x} : Finset ℕ) ∉ H := fun h =>
    disjoint_left.mp dis hi ((sim _ h).1 (mem_insert_self _ _))
  have a : x ∉ G := fun g => disjoint_left.mp dis (free g) hx
  have b : i ∉ verts E :=
    fun h => disjoint_left.mp dis hi (labelsInside sim (labelsMono low h))
  have eq : Disjoint ({i,x} : Finset ℕ) G ∧ Disjoint ({i,x} : Finset ℕ) (verts E) ↔
      i ∉ G ∧ x ∈ V \ verts E := by
    rw [disjoint_left,disjoint_left]
    constructor
    · rintro ⟨u,v⟩
      exact ⟨u (mem_insert_self _ _),mem_sdiff.mpr
        ⟨hx,v (mem_insert_of_mem (mem_singleton_self _))⟩⟩
    · rintro ⟨h,k⟩
      refine ⟨?_,?_⟩
      · intro u r
        rcases mem_insert.mp r with rfl | t
        · exact h
        exact (mem_singleton.mp t).symm ▸ a
      · intro u r
        rcases mem_insert.mp r with rfl | t
        · exact b
        exact (mem_singleton.mp t).symm ▸ (mem_sdiff.mp k).2
  simp only [binaryPrice,if_neg outside,eq]

theorem binarySum (sim : Simple V H) (low : E ⊆ H) (dis : Disjoint J V)
    (free : G ⊆ J) (sub : T ⊆ H) (p : Pairing J (V \ verts T) f) :
    (∑ e ∈ lifted J T f, binaryPrice E H G e) = (dummyPrice V J G E T f : ℤ) := by
  have sep : Disjoint T (dummyEdges J f) := by
    apply disjoint_left.mpr
    intro e m h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact disjoint_left.mp dis hi ((sim _ (sub m)).1 (mem_insert_self _ _))
  have inj : Set.InjOn (fun i => ({i,f i} : Finset ℕ)) ↑J := by
    intro i hi j hj h
    change ({i,f i} : Finset ℕ) = {j,f j} at h
    have pos : i ∈ ({j,f j} : Finset ℕ) := by rw [← h]; exact mem_insert_self _ _
    rcases mem_insert.mp pos with a | b
    · exact a
    exact (disjoint_left.mp dis hi ((mem_singleton.mp b).symm ▸ (mem_sdiff.mp (p.maps hj)).1)).elim
  have left : (∑ e ∈ T, binaryPrice E H G e) = ((T \ E).card : ℤ) := by
    have base : T.filter (fun e => e ∉ E) = T \ E := by ext; simp
    rw [← base,← sum_boole]
    exact sum_congr rfl fun e he => by rw [binaryPrice,if_pos (sub he)]
  have right : (∑ e ∈ dummyEdges J f, binaryPrice E H G e) =
      (charged J G (V \ verts E) f : ℤ) := by
    have eq : (J \ G).filter (fun i => f i ∈ V \ verts E) =
        J.filter (fun i => i ∉ G ∧ f i ∈ V \ verts E) := by
      ext
      simp only [mem_filter,mem_sdiff,and_assoc]
    rw [dummyEdges,sum_image inj,charged,eq,← sum_boole]
    exact sum_congr rfl fun i hi => dummyUnit sim low dis free hi (mem_sdiff.mp (p.maps hi)).1
  rw [lifted,sum_union sep,left,right,dummyPrice,Nat.cast_add]

/-- A checked equality of primal and dual prices simultaneously certifies
    the minimum and the projected seed contained in the displayed graph. -/
theorem certifiedBinary (sim : Simple V H) (low : E ⊆ H) (dis : Disjoint J V)
    (quota : N-F-D ≤ V.card) (sizes : DummySizes V J G N D F H)
    (prices : Prices (V ∪ J) (augmented V J H) (binaryPrice E H G) y P z)
    (perfect : Perfect (V ∪ J) (augmented V J H) K)
    (tight : (∑ i ∈ V ∪ J, y i) + (∑ A ∈ P, z A) = 2 * (∑ e ∈ K, binaryPrice E H G e)) :
    K ∩ H ∈ seeds N F H ∧
    seedCost N D F E H = quotaCost (N-F-D) (E ∪ (K ∩ H)) ∧
    (seedCost N D F E H : ℤ) = E.card + ∑ e ∈ K, binaryPrice E H G e := by
  obtain ⟨T,g,t,p,k⟩ := (perfectIff sim dis sizes.total).mp perfect
  obtain ⟨M,l,m,q,best,_⟩ := dummyMinimum sim low quota sizes
  have valid := (perfectIff sim dis sizes.total).mpr ⟨M,l,m,q,rfl⟩
  have opt := (doubledOptimal (augmentedSimple sim dis) prices perfect tight).2 _ valid
  have sub := (seedIff.mp t).1
  have eq : K ∩ H = T := by rw [k,originalOnly sim dis sub]
  have value : (∑ e ∈ K, binaryPrice E H G e) = (dummyPrice V J G E T g : ℤ) := by
    rw [k,binarySum sim low dis sizes.free sub p]
  rw [value,binarySum sim low dis sizes.free (seedIff.mp m).1 q] at opt
  have le := Int.ofNat_le.mp opt
  have a := seedBound t D E
  have b := dummyBound sim low quota sizes t p
  rw [eq,value]
  exact ⟨t,by omega,by omega⟩

end
end IntervalCertificates.Acoustic.Capacity.Berge

import IntervalCertificates.GroupWeightOffer

/- The k charged dummy vertices are distinguished before solving
   a perfect matching. A charged edge pays for one existing label. -/

namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V J G : Finset ℕ} {H T K : Edges} {r k : ℕ} {f : ℕ → ℕ}

def incidencePrice (V G : Finset ℕ) (H : Edges)
    (w : Finset ℕ → ℤ) (c : ℕ → ℤ) (e : Finset ℕ) : ℤ :=
  if e ∈ H then w e else if Disjoint e G then 0 else ∑ x ∈ e ∩ V, c x

theorem incidenceDummy (sim : Simple V H) (dis : Disjoint J V) (paid : G ⊆ J)
    {i x : ℕ} (hi : i ∈ J) (hx : x ∈ V) (w : Finset ℕ → ℤ) (c : ℕ → ℤ) :
    incidencePrice V G H w c {i,x} = if i ∈ G then c x else 0 := by
  have outside : ({i,x} : Finset ℕ) ∉ H := fun h =>
    disjoint_left.mp dis hi ((sim _ h).1 (mem_insert_self _ _))
  have a : x ∉ G := fun g => disjoint_left.mp dis (paid g) hx
  have b : i ∉ V := disjoint_left.mp dis hi
  have one : ({i,x} : Finset ℕ) ∩ V = {x} := by
    ext j
    simp only [mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_left (fun u => b (u ▸ h.2)),
      fun h => ⟨Or.inr h,h.symm ▸ hx⟩⟩
  have sep : Disjoint ({i,x} : Finset ℕ) G ↔ i ∉ G := by
    rw [disjoint_left]
    constructor
    · intro h
      exact h (mem_insert_self ..)
    · intro h u m
      rcases mem_insert.mp m with rfl | v
      · exact h
      exact (mem_singleton.mp v).symm ▸ a
  by_cases h : i ∈ G <;> simp [incidencePrice,outside,one,sep,h]

theorem incidenceSum (sim : Simple V H) (dis : Disjoint J V) (paid : G ⊆ J)
    (sub : T ⊆ H) (pair : Pairing J (V \ verts T) f)
    (w : Finset ℕ → ℤ) (c : ℕ → ℤ) :
    weight (incidencePrice V G H w c) (lifted J T f) =
      weight w T + ∑ x ∈ G.image f, c x := by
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
    exact (disjoint_left.mp dis hi ((mem_singleton.mp b).symm ▸ (mem_sdiff.mp (pair.maps hj)).1)).elim
  have left : (∑ e ∈ T, incidencePrice V G H w c e) = ∑ e ∈ T, w e :=
    sum_congr rfl fun e h => by rw [incidencePrice,if_pos (sub h)]
  have right : (∑ e ∈ dummyEdges J f, incidencePrice V G H w c e) = ∑ x ∈ G.image f, c x := by
    have inj' : Set.InjOn f ↑G := pair.inj.mono (fun _ h => paid h)
    have use : J.filter (fun i => i ∈ G) = G := by
      ext i
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨paid h,h⟩⟩
    rw [dummyEdges,sum_image inj,sum_image inj']
    calc
      _ = ∑ i ∈ J, if i ∈ G then c (f i) else 0 :=
        sum_congr rfl fun i h => incidenceDummy sim dis paid h (mem_sdiff.mp (pair.maps h)).1 w c
      _ = _ := by rw [← sum_filter (fun i => i ∈ G) (fun i => c (f i)),use]
  rw [weight,lifted,sum_union sep,left,right,weight]

theorem projectCount (sim : Simple V H) (dis : Disjoint J V)
    (size : 2*r + J.card = V.card)
    (perf : Perfect (V ∪ J) (augmented V J H) K) :
    ∃ T f, T ⊆ H ∧ Packed id T ∧ T.card = r ∧
      Pairing J (V \ verts T) f ∧ K = lifted J T f := by
  obtain ⟨g,u⟩ := dummyFunction sim dis perf
  obtain ⟨eq,p⟩ := projected sim dis perf u
  have simple : Simple (V ∪ J) K := fun e h => augmentedSimple sim dis e (perf.sub h)
  have packed := packedSubfamily simple perf.pack (show K ∩ H ⊆ K from inter_subset_left)
  refine ⟨K ∩ H,g,inter_subset_right,packed,?_,p,eq⟩
  have sub := (labelsMono (show K ∩ H ⊆ H from inter_subset_right)).trans (labelsInside sim)
  have eqn := card_sdiff_add_card_eq_card sub
  rw [← p.onto,card_image_of_injOn p.inj] at eqn
  change (verts (K ∩ H)).card = 2 * (K ∩ H).card at packed
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge

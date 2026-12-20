import IntervalCertificates.GroupCutProfile
import IntervalCertificates.GroupSwitch

/- Exchange between maximum matchings. We move a missed vertex through
   alternating pairs by increasing the overlap of the two matchings. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge
open Finset Cut Budget
noncomputable section

variable {V : Finset ℕ} {H T N : Edges} {x y z v w : ℕ}

def rank (H : Edges) := (Fill.profile H).ν

structure Top (H T : Edges) : Prop where
  sub : T ⊆ H
  size : T.card = rank H
  cov : (verts T).card = 2 * rank H

theorem topExists (H : Edges) : ∃ T, Top H T :=
  ⟨_,⟨(maxPairs id H).choose_spec.1,rfl,(maxPairs id H).choose_spec.2.1⟩⟩

theorem upper (h : T ⊆ H) (p : Packed id T) : T.card ≤ rank H :=
  (maxPairs id H).choose_spec.2.2 T h p

theorem packed (a : Top H T) : Packed id T := by
  change (verts T).card = _
  rw [a.cov,a.size]

theorem netOf (sim : Simple V H) : Net H (rank H) := by
  obtain ⟨T,a⟩ := topExists H
  refine ⟨fun e h => (sim e h).2,?_,T,a.sub,a.size,a.cov⟩
  intro S s
  obtain ⟨B,b,p,h⟩ := extractPacking id S (fun e he => (sim e (s he)).2.le)
  exact h.trans (Nat.add_le_add_left (upper (b.trans s) p) _)

theorem edgeOf (net : Net H (rank H)) (a : Top H T) (hy : y ∈ verts T) :
    ∃ v, ({v,y} : Finset ℕ) ∈ T := by
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hy
  obtain ⟨u,v,_,rfl⟩ := card_eq_two.mp (net.two _ (a.sub he))
  simp only [id_eq,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨v,revEdge he⟩
  · exact ⟨u,he⟩

theorem changeEdge (net : Net H (rank H)) (a : Top H T)
    (vt : ({v,y} : Finset ℕ) ∈ T) (miss : w ∉ verts T)
    (vw : ({v,w} : Finset ℕ) ∈ H) :
    Top H (swap T v y w) ∧ y ∉ verts (swap T v y w) ∧
      ∀ x, x ≠ w → x ∉ verts T → x ∉ verts (swap T v y w) := by
  obtain ⟨s,l,h,e⟩ := net.exchange a.sub a.size a.cov vt miss vw
  have ne : y ≠ w := fun eq => miss (eq ▸ (nodes vt).2)
  refine ⟨⟨s,l,h⟩,?_,?_⟩
  · rw [e]
    simp [ne]
  intro x out mx
  rw [e]
  simp [out,mx]

/-- For an exposed y, a maximum matching missing distinct x and z can
    be changed to one missing y and still missing at least one of x,z.
    Edges common to the two input matchings survive. -/
theorem exchange (net : Net H (rank H)) (a : Top H T)
    (mx : x ∉ verts T) (mz : z ∉ verts T) (ne : x ≠ z)
    (b : Top H N) (my : y ∉ verts N) :
    ∃ M, Top H M ∧ y ∉ verts M ∧ (x ∉ verts M ∨ z ∉ verts M) ∧ T ∩ N ⊆ M := by
  suffices ∀ k : ℕ, ∀ L : Edges, ∀ u : ℕ, (T \ L).card ≤ k → Top H L → u ∉ verts L →
      ∃ M, Top H M ∧ u ∉ verts M ∧ (x ∉ verts M ∨ z ∉ verts M) ∧ T ∩ L ⊆ M from
    this (T \ N).card N y le_rfl b my
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro L u small l mu
    by_cases covered : u ∈ verts T
    case neg => exact ⟨T,a,covered,Or.inl mx,inter_subset_left⟩
    obtain ⟨c,cu⟩ := edgeOf net a covered
    have cL : c ∈ verts L := by
      by_contra out
      exact net.independent l.sub l.size l.cov out mu (a.sub cu)
    obtain ⟨w,wc⟩ := edgeOf net l cL
    have cw := revEdge wc
    have cuL : ({c,u} : Finset ℕ) ∉ L := fun r => mu (nodes r).2
    have cwT : ({c,w} : Finset ℕ) ∉ T := by
      intro p
      have out : ({c,w} : Finset ℕ) ≠ {c,u} := fun eq => cuL (eq ▸ cw)
      exact (net.erase a.sub a.size a.cov cu).1 (nodes (mem_erase.mpr ⟨out,p⟩)).1
    let J := swap L c w u
    have keep : T ∩ L ⊆ T ∩ J := by
      intro e he
      obtain ⟨r,s⟩ := mem_inter.mp he
      exact mem_inter.mpr ⟨r,mem_insert_of_mem (mem_erase.mpr
        ⟨fun eq => cwT (eq ▸ r),s⟩)⟩
    have next : T \ J ⊂ T \ L := by
      refine ⟨?_,?_⟩
      · intro e he
        obtain ⟨r,s⟩ := mem_sdiff.mp he
        exact mem_sdiff.mpr ⟨r,fun g => s (mem_inter.mp (keep (mem_inter.mpr ⟨r,g⟩))).2⟩
      · intro back
        exact (mem_sdiff.mp (back (mem_sdiff.mpr ⟨cu,cuL⟩))).2 (mem_insert_self _ _)
    have less := lt_of_lt_of_le (card_lt_card next) small
    obtain ⟨j,mw,_⟩ := changeEdge net l cw mu (a.sub cu)
    obtain ⟨M,m,r,t,g⟩ := ih _ less J w le_rfl j mw
    have p := g (mem_inter.mpr ⟨cu,mem_insert_self _ _⟩)
    have restore : ∀ Q, Top H Q → w ∉ verts Q → ({c,u} : Finset ℕ) ∈ Q →
        T ∩ L ⊆ Q → (x ∉ verts Q ∨ z ∉ verts Q) →
        (w ∈ verts T ∨ Q = T) →
        ∃ Y, Top H Y ∧ u ∉ verts Y ∧ (x ∉ verts Y ∨ z ∉ verts Y) ∧ T ∩ L ⊆ Y := by
      intro Q q out e fixed lost choose
      obtain ⟨y,h,save⟩ := changeEdge net q e out (l.sub cw)
      refine ⟨_,y,h,?_,?_⟩
      · rcases choose with h | rfl
        · exact lost.imp (save x (fun eq => mx (eq.symm ▸ h)))
            (save z (fun eq => mz (eq.symm ▸ h)))
        · by_cases eq : x = w
          · exact Or.inr (save z (fun f => ne (eq.trans f.symm)) mz)
          · exact Or.inl (save x eq mx)
      · intro e he
        exact mem_insert_of_mem (mem_erase.mpr
          ⟨fun eq => cuL (eq ▸ (mem_inter.mp he).2),fixed he⟩)
    by_cases h : w ∈ verts T
    · exact restore M m r p (keep.trans g) t (Or.inl h)
    exact restore T a h cu inter_subset_left (Or.inl mx) (Or.inr rfl)

end
end IntervalCertificates.Acoustic.Capacity.Berge

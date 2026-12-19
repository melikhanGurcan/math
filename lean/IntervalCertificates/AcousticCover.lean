import IntervalCertificates.Certificate

/- A signature fixes the common parameters. Each site may be silent
   or select one allowed footprint, with no cross-site coupling left.
   The type B contains precisely the observed labels. -/
namespace IntervalCertificates.Acoustic
noncomputable section
open Finset
variable {I B : Type} [Fintype I]

def usable (F : I → Finset (Finset B)) : Finset I :=
  univ.filter fun i => (F i).Nonempty

def Covers (F : I → Finset (Finset B)) (S : Finset I) : Prop :=
  ∃ f : I → Finset B, (∀ i ∈ S, f i ∈ F i) ∧ ∀ b, ∃ i ∈ S, b ∈ f i

def HasCount (F : I → Finset (Finset B)) (k : ℕ) : Prop :=
  ∃ S, Covers F S ∧ S.card = k

variable {F : I → Finset (Finset B)} {S T : Finset I} {k n : ℕ}

theorem allowed (h : Covers F S) : S ⊆ usable F := by
  obtain ⟨f,e,_⟩ := h
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,f i,e i hi⟩

variable [DecidableEq I]

/-- New sites can be added with any allowed footprint. -/
theorem extendCover (h : Covers F S) (hs : S ⊆ T) (ht : T ⊆ usable F) :
    Covers F T := by
  classical
  obtain ⟨f,e,g⟩ := h
  have a (i : I) (hi : i ∈ T) : (F i).Nonempty := (mem_filter.mp (ht hi)).2
  let u (i : I) := if i ∈ S then f i else
    if h : i ∈ T then (a i h).choose else ∅
  refine ⟨u,?_,?_⟩
  · intro i hi
    by_cases s : i ∈ S
    · simpa only [u,if_pos s] using e i s
    · simpa only [u,if_neg s,dif_pos hi] using (a i hi).choose_spec
  · intro b
    obtain ⟨i,hi,hb⟩ := g b
    exact ⟨i,hs hi,by simpa only [u,if_pos hi] using hb⟩

theorem interpolate (h : HasCount F k) (lo : k ≤ n) (hi : n ≤ (usable F).card) :
    HasCount F n := by
  obtain ⟨s,hs,rfl⟩ := h
  obtain ⟨t,st,tu,e⟩ := exists_subsuperset_card_eq (allowed hs) lo hi
  exact ⟨_,extendCover hs st tu,e⟩

theorem interval (h : ∃ n, HasCount F n) :
    ∃ r, ∀ k, HasCount F k ↔ r ≤ k ∧ k ≤ (usable F).card := by
  classical
  refine ⟨Nat.find h,fun k => ⟨?_,fun e => interpolate (Nat.find_spec h) e.1 e.2⟩⟩
  intro e
  refine ⟨Nat.find_min' h e,?_⟩
  obtain ⟨s,h',rfl⟩ := e
  exact card_le_card (allowed h')

variable [Fintype B] [DecidableEq B]

omit [Fintype I] [DecidableEq I] in
theorem capacity {d : ℕ} (size : ∀ i, ∀ t ∈ F i, t.card ≤ d)
    (h : HasCount F k) : Fintype.card B ≤ k*d := by
  obtain ⟨s,⟨f,hf,g⟩,rfl⟩ := h
  have u : univ ⊆ s.biUnion f := by
    intro b _
    exact mem_biUnion.mpr (g b)
  calc
    Fintype.card B = (univ : Finset B).card := card_univ.symm
    _ ≤ _ := card_le_card u
    _ ≤ ∑ i ∈ s, (f i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ s, d := sum_le_sum fun i hi => size i _ (hf i hi)
    _ = s.card * d := by simp

omit [Fintype I] in
/-- One footprint covers at least two labels. Choose one more site per
    remaining label, always retaining the original assignments. -/
theorem reduceCover (pos : 0 < Fintype.card B)
    (size : ∀ i, ∀ t ∈ F i, 2 ≤ t.card) (h : HasCount F k) :
    ∃ n, HasCount F n ∧ n < Fintype.card B := by
  classical
  obtain ⟨s,⟨f,hf,g⟩,rfl⟩ := h
  obtain ⟨b⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨i,hi,_⟩ := g b
  choose z hz using g
  let u := (univ : Finset B) \ f i
  let t := insert i (u.image z)
  have st : t ⊆ s := by
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact (hz a).1
  refine ⟨t.card,⟨t,⟨f,fun j hj => hf _ (st hj),?_⟩,rfl⟩,?_⟩
  · intro a
    by_cases ha : a ∈ f i
    · exact ⟨i,mem_insert_self ..,ha⟩
    · exact ⟨z a,mem_insert_of_mem (mem_image_of_mem z
        (show a ∈ u from mem_sdiff.mpr ⟨mem_univ _,ha⟩)),(hz a).2⟩
  · have hu : u.card = Fintype.card B - (f i).card := by
      rw [show u = univ \ f i from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    have ha : t.card ≤ u.card + 1 :=
      (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)
    have := size i _ (hf i hi)
    have := card_le_univ (f i)
    omega

end
end IntervalCertificates.Acoustic

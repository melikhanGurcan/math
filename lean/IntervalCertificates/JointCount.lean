import IntervalCertificates.JointTriple

/- Correctness of the finite counting recurrence. The projection at a step
   depends on the live filter at its destination. The resulting finite sets
   remove duplicate records and duplicate outputs separately. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting
open FiniteMasks
noncomputable section

def erase (s : FilterId) (x : Mask) : Mask :=
  fun i => if available s i then x i else 0

def affordable (r : ℕ) (s : FilterId) (x : Mask) : Prop :=
  ∀ i : Index, 4 ≤ i.val → available s i → x i < 2^((r + allowance i)/3+1)

instance (r : ℕ) (s : FilterId) (x : Mask) : Decidable (affordable r s x) := by
  unfold affordable
  infer_instance

def rows : ℕ → FilterId → Finset Mask :=
  Nat.rec (motive := fun _ => FilterId → Finset Mask)
    (fun _ => {fun _ => 0})
    (fun r prior s =>
      ((Finset.univ : Finset Letter).biUnion fun d =>
        (prior (prev d s)).image fun x => erase s (step x d)).filter (affordable (r+1) s))

variable {r k : ℕ} {s : FilterId} {x : Mask} {a : Record}

theorem affordable_iff : affordable r s x ↔ bound s (decode x) r := by
  constructor
  · intro h i hi u c q
    have b := h i hi u
    have le : c ≤ (r + allowance i)/3 := by
      by_contra e
      have lt := b.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (show
          (r + allowance i)/3+1 ≤ c by omega))
      exact Bool.noConfusion (q.symm.trans (Nat.testBit_lt_two_pow lt))
    omega
  · intro h i hi u
    apply pow_bound
    intro c hc
    have := h i hi u c hc
    omega

theorem transition {d : Letter} (h : agree (prev d s) (decode x) a) :
    agree s (decode (erase s (step x d))) (advance a d) := by
  intro i hi
  have e := shift (d:=d) h i hi
  rw [← step_eq] at e
  rw [← e]
  funext c
  simp only [decode,erase,if_pos hi]

theorem rows_sound (h : x ∈ rows r s) :
    ∃ a, reached true r a ∧ agree s (decode x) a := by
  induction r generalizing s x with
  | zero =>
    change x ∈ ({fun _ => 0} : Finset Mask) at h
    rw [Finset.mem_singleton] at h
    subst x
    refine ⟨initial true,⟨[],rfl,rfl⟩,?_⟩
    intro i _
    funext c
    simp [decode,initial]
  | succ r ih =>
    change x ∈ ((Finset.univ : Finset Letter).biUnion fun d =>
      (rows r (prev d s)).image fun y => erase s (step y d)).filter (affordable (r+1) s) at h
    rw [Finset.mem_filter] at h
    obtain ⟨d,_,hy⟩ := Finset.mem_biUnion.mp h.1
    obtain ⟨y,hyr,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨a,reach,h⟩ := ih hyr
    exact ⟨advance a d,(reached_step ..).mpr ⟨a,d,reach,rfl⟩,transition (d:=d) h⟩

theorem rows_complete (h : reached true r a) (b : bound s a r) :
    ∃ x ∈ rows r s, agree s (decode x) a := by
  induction r generalizing s a with
  | zero =>
    obtain ⟨u,hu,rfl⟩ := h
    have eu := List.length_eq_zero_iff.mp hu
    subst u
    refine ⟨fun _ => 0,Finset.mem_singleton_self _,?_⟩
    intro i _
    funext c
    simp [decode,initial]
  | succ r ih =>
    obtain ⟨a,d,ha,rfl⟩ := (reached_step ..).mp h
    obtain ⟨y,hy,hg⟩ := ih ha (back (s:=s) (d:=d) b)
    have ht := transition (s:=s) (d:=d) hg
    refine ⟨_,?_,ht⟩
    change erase s (step y d) ∈ ((Finset.univ : Finset Letter).biUnion fun d =>
      (rows r (prev d s)).image fun y => erase s (step y d)).filter (affordable (r+1) s)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨y,hy,rfl⟩⟩,affordable_iff.mpr ?_⟩
    intro i hi use c hc
    exact b i hi use c ((ht i use) ▸ hc)

abbrev Key := ℕ × ℕ
abbrev Target := Counts × Counts

def pack (x : Mask) : Key := (normal x, FiniteMasks.minimal x)

def readKey (u : Key) : Target :=
  (fun c => u.1.testBit c = true, fun c => u.2.testBit c = true)

def keys (k : ℕ) : Finset Key := (rows (3*k) 2).image pack

def capped (k : ℕ) (p : Target) := ∀ c, p.2 c → c ≤ k

theorem read_inj : Function.Injective readKey := by
  intro a b e
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun (congrArg Prod.fst e) i))
  · apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun (congrArg Prod.snd e) i))

theorem output_iff {p : Target} :
    readKey (pack x) = p ↔ out (decode x) p.1 p.2 := by
  constructor
  · rintro rfl
    exact ⟨normal_iff x,minimal_iff x⟩
  · intro o
    apply Prod.ext
    · funext c
      exact propext ((normal_iff x c).trans (o.1 c).symm)
    · funext c
      exact propext ((minimal_iff x c).trans (o.2 c).symm)

theorem key_iff {p : Target} :
    (∃ u ∈ keys k, readKey u = p) ↔
      capped k p ∧ accepts true (3*k) p.1 p.2 := by
  constructor
  · rintro ⟨u,hu,hp⟩
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨a,ha,hg⟩ := rows_sound hx
    have o := output_iff.mp hp
    refine ⟨?_,a,ha,same hg o⟩
    intro c hc
    obtain ⟨i,hi,u,v⟩ := (o.2 c).mp hc
    have small : allowance i ≤ 2 := by fin_cases i <;> decide
    have b : bound 2 (decode x) (3*k) := by
      cases h : 3*k with
      | zero =>
        rw [h] at hx
        change x ∈ ({fun _ => 0} : Finset Mask) at hx
        rw [Finset.mem_singleton] at hx
        subst x
        intro j _ _ n e
        simp [decode] at e
      | succ r =>
        rw [h] at hx
        change x ∈ ((Finset.univ : Finset Letter).biUnion fun d =>
          (rows r (prev d 2)).image fun y => erase 2 (step y d)).filter (affordable (r+1) 2) at hx
        rw [Finset.mem_filter] at hx
        exact affordable_iff.mp hx.2
    have := b i hi u c v
    omega
  · rintro ⟨cap,a,ha,ho⟩
    have b : bound 2 a (3*k) := by
      intro i hi u c v
      have := cap c ((ho.2 c).mpr ⟨i,hi,u,v⟩)
      omega
    obtain ⟨x,hx,hg⟩ := rows_complete ha b
    exact ⟨pack x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
      output_iff.mpr (same (fun j hj => (hg j hj).symm) ho)⟩


open scoped Classical

def recurring (k : ℕ) : Finset Target := (keys k).image readKey

theorem mem_recurring {p : Target} (pos : 0 < k) :
    p ∈ recurring k ↔ capped k p ∧ PairAt (3*k) p.1 p.2 := by
  rw [recurring,Finset.mem_image,key_iff]
  apply and_congr_right
  intro cap
  exact (bridgeVerified true (3*k) p.1 p.2).trans
    (stableVerified pos le_rfl cap).symm

theorem count_recurring (k : ℕ) : (recurring k).card = (keys k).card :=
  Finset.card_image_of_injective _ read_inj

def shortIndices : Finset Key := {(0,0), (1,1), (2,1), (2,2)}

def intervals (u : Key) : Target := (segment u.1,segment u.2)

theorem segment_inj : Function.Injective segment := by
  intro a b h
  exact Nat.le_antisymm (show segment b a from h ▸ (show segment a a from le_rfl))
    (show segment a b from h.symm ▸ (show segment b b from le_rfl))

theorem intervals_inj : Function.Injective intervals := by
  intro a b e
  exact Prod.ext (segment_inj (congrArg Prod.fst e)) (segment_inj (congrArg Prod.snd e))

def short : Finset Target := shortIndices.image intervals

theorem mem_short {p : Target} : p ∈ short ↔ exceptions p.1 p.2 := by
  simp only [short,Finset.mem_image,shortIndices,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨u,h,rfl⟩
    rcases h with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
  · rcases p with ⟨P,Q⟩
    change exceptions P Q → _
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨(0,0),by simp,rfl⟩
    · exact ⟨(1,1),by simp,rfl⟩
    · exact ⟨(2,1),by simp,rfl⟩
    · exact ⟨(2,2),by simp,rfl⟩

theorem short_facts {p : Target} (h : p ∈ short) : p.1 0 ∧ capped 2 p := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
  refine ⟨Nat.zero_le _,fun c hc => le_trans (show c ≤ u.2 from hc) ?_⟩
  exact (show ∀ v ∈ shortIndices, v.2 ≤ 2 by decide +kernel) _ hu

theorem count_short : short.card = 4 := by
  rw [short,Finset.card_image_of_injective _ intervals_inj]
  decide +kernel

def spectrum (k : ℕ) : Finset Target := recurring k ∪ short

theorem mem_spectrum {p : Target} (big : 2 ≤ k) :
    p ∈ spectrum k ↔ capped k p ∧ ∃ m, 1 ≤ m ∧ PairAt m p.1 p.2 := by
  have pos : 0 < k := by omega
  rw [spectrum,Finset.mem_union,mem_recurring pos]
  constructor
  · rintro (⟨cap,h⟩|e)
    · exact ⟨cap,3*k,by omega,h⟩
    · obtain ⟨z,h⟩ := short_facts e
      exact ⟨fun c hc => le_trans (h c hc) big,(zeroTargets z).mpr (mem_short.mp e)⟩
  · rintro ⟨cap,h⟩
    by_cases z : p.1 0
    · exact Or.inr (mem_short.mpr ((zeroTargets z).mp h))
    · exact Or.inl ⟨cap,(singleVerified pos cap z).mp h⟩

theorem count_spectrum (big : 2 ≤ k) : (spectrum k).card = (keys k).card + 4 := by
  have sep : Disjoint (recurring k) short := by
    apply Finset.disjoint_left.mpr
    intro p h e
    exact noZero (by omega : 3 ≤ 3*k) ((mem_recurring (by omega)).mp h).2 (short_facts e).1
  rw [spectrum,Finset.card_union_of_disjoint sep,count_recurring,count_short]

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting

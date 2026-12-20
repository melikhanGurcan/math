import IntervalCertificates.GroupHigh
import IntervalCertificates.GroupNoHigh

namespace IntervalCertificates.Acoustic.Capacity
open Finset
variable {E T : Edges} {j n : ℕ}

/-- Every strong contact can meet all exposed vertices. Every other
    contact meets at most one. -/
theorem Best.exposedCost (o : Best E j T) (hn : (verts E).card ≤ n) :
    (∑ x ∈ verts T, ((nbr E x) \ verts T).card) ≤
      (strong E T).card * (n-2*j) + ((contact E T).card - (strong E T).card) := by
  let cost := fun x => ((nbr E x) \ verts T).card
  have up (x : ℕ) : cost x ≤ n-2*j := by
    have sub : verts T ⊆ verts E := biUnion_subset_biUnion_of_subset_left id o.sub
    have s : nbr E x \ verts T ⊆ verts E \ verts T :=
      fun _ h => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
    have b := card_le_card s
    rw [card_sdiff_of_subset sub,o.cov] at b
    exact b.trans (Nat.sub_le_sub_right hn _)
  have eq : (∑ x ∈ verts T, cost x) = ∑ x ∈ contact E T, cost x := by
    symm
    refine sum_subset (contactSub ..) ?_
    intro x h k
    exact Nat.eq_zero_of_not_pos (fun u => k (mem_filter.mpr ⟨h,u⟩))
  have weak (x : ℕ) (h : x ∈ contact E T \ strong E T) : cost x ≤ 1 := by
    exact le_of_not_gt (fun u => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨contactSub E T (mem_sdiff.mp h).1,u⟩))
  have w := sum_le_sum weak
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (strongSub ..)] at w
  have b : (∑ x ∈ strong E T, cost x) ≤ (strong E T).card * (n-2*j) := by
    exact (sum_le_sum fun x _ => up x).trans (by simp)
  change (∑ x ∈ verts T, cost x) ≤ _
  rw [eq,← sum_sdiff (strongSub ..),add_comm]
  exact Nat.add_le_add b w

/-- Remove the mates of all strong contacts before charging the
    remaining edges. Both degree inequalities apply to the same
    largest degree among the removed vertices. -/
theorem Best.heavy (o : Best E j T) (hn : (verts E).card ≤ n)
    (pos : (strong E T).Nonempty) :
    E.card ≤ max (n-1+pairs (2*j-1)) (j*(n-j)+pairs j) := by
  obtain ⟨p,hp,inj⟩ := o.partner
  let P := (strong E T).image p
  let s := (strong E T).card
  let r := (contact E T).card - s
  have ss : strong E T ⊆ verts T := filter_subset ..
  have cp : P.card = s := card_image_of_injOn (inj.mono ss)
  have sp : P ⊆ verts T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (nodes (hp x (ss hx))).2
  have w : verts T ⊆ verts E := biUnion_subset_biUnion_of_subset_left id o.sub
  have nj := (card_le_card w).trans hn
  rw [o.cov] at nj
  have edge := edgeCost o.toNet _ _ sp w (fun _ h _ l =>
    o.toNet.independent o.sub o.size o.cov (mem_sdiff.mp h).2 (mem_sdiff.mp l).2)
  rw [cp,o.cov] at edge
  obtain ⟨x,hx,maximum⟩ := exists_max_image (strong E T) (fun i => deg E (p i)) pos
  let d := deg E (p x)
  have cost : (∑ y ∈ P, deg E y) ≤ s*d := by
    calc
      _ ≤ ∑ _i ∈ P, d := by
        apply sum_le_sum
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact maximum z hz
      _ = s*d := by rw [sum_const,smul_eq_mul,cp]
  have cross : (∑ y ∈ verts T \ P, ((nbr E y) \ verts T).card) ≤ s*(n-2*j)+r :=
    (sum_le_sum_of_subset sdiff_subset).trans (o.exposedCost hn)
  have p1 : 0 < s := card_pos.mpr pos
  have charge := edge.trans (Nat.add_le_add (Nat.add_le_add_left cost _) cross)
  rw [← add_assoc] at charge
  have slim := o.strongSize hp inj
  have small := card_le_card (strongSub E T)
  have lo := o.lowDegree hx (hp x (ss hx))
  have hi := o.highDegree hp inj hx
  change s + (contact E T).card ≤ 2*j at slim
  change s ≤ (contact E T).card at small
  change 2*d ≤ (contact E T).card+s at lo
  change d+(contact E T).card ≤ 2*j at hi
  have rs : r+s = (contact E T).card := Nat.sub_add_cancel small
  exact charge.trans (chord nj p1 (by omega) (by omega) (by omega) (by omega))

theorem Net.sparse (o : Net E j) (hn : (verts E).card ≤ n)
    (big : 2*j+2 ≤ (verts E).card) :
    E.card ≤ max (n-1+pairs (2*j-1)) (j*(n-j)+pairs j) := by
  obtain ⟨T,b⟩ := o.best
  by_cases h : (strong E T).Nonempty
  · exact b.heavy hn h
  apply le_max_of_le_left
  exact noHeavy b hn big (fun x hx => le_of_not_gt fun u => h ⟨x,mem_filter.mpr ⟨hx,u⟩⟩)

end IntervalCertificates.Acoustic.Capacity

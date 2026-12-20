import IntervalCertificates.GroupGapCover

/- Closed formulas for the primal costs on the graph itself. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {m j : ℕ} {L : Edges}

def charge (m : ℕ) (e : Finset ℕ) : ℝ :=
  if e = link m then (m : ℝ) + 3 else if e ∈ fixed m then 0 else 2

def cost (m : ℕ) := weight (charge m)
def menu (m : ℕ) := options (fixed m) (whole m) (m+1) (2*m+3)

theorem fixed_cost (m : ℕ) (e : Finset ℕ) (h : e ∈ fixed m) :
    charge m e = 0 := by
  have ne : e ≠ link m := fun eq => no_link m (mem_union_left _ (eq ▸ h))
  simp [charge,ne,h]

theorem extra_cost (pos : 0 < m) (e : Finset ℕ) (h : e ∈ extras m) :
    charge m e = 2 := by
  have ne : e ≠ link m := fun eq => no_link m (mem_union_right _ (eq ▸ h))
  have out : e ∉ fixed m := fun q => disjoint_left.mp (separate pos) q h
  simp [charge,ne,out]

theorem costs (pos : 0 < m) :
    cost m (left m) = (m : ℝ) + 3 ∧ cost m (right m) = 2*(m : ℝ) + 4 := by
  have no : link m ∉ fixed m := fun h => no_link m (mem_union_left _ h)
  have z : weight (charge m) (fixed m) = 0 := sum_eq_zero (fixed_cost m)
  have top : charge m (link m) = (m : ℝ)+3 := if_pos rfl
  have two : weight (charge m) (extras m) = 2*(m : ℝ)+4 := by
    unfold weight
    rw [sum_congr rfl (extra_cost pos), sum_const,nsmul_eq_mul,(sizes pos).2.1]
    push_cast
    linarith
  unfold weight at z two
  unfold cost weight left right
  rw [sum_insert no,top,z,add_zero,sum_union (separate pos),z,two,zero_add]
  exact ⟨rfl,rfl⟩

theorem augmented (pos : 0 < m) (lo : left m ⊆ L) (hi : L ⊆ whole m) :
    cost m L = 2*(L.card : ℝ) - m - 1 := by
  have rest (e) (g : e ∈ L \ left m) : charge m e = 2 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp g
    have u := (mem_insert.mp (hi a)).resolve_left (fun eq => b (mem_insert.mpr (Or.inl eq)))
    exact extra_cost pos _ ((mem_union.mp u).resolve_left fun q => b (mem_insert_of_mem q))
  have z : weight (charge m) (L \ left m) = ((L \ left m).card : ℝ)*2 := by
    unfold weight
    rw [sum_congr rfl rest, sum_const,nsmul_eq_mul]
  have c := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card lo)
  rw [(sizes pos).2.2.1] at c
  push_cast at c
  have p := (costs pos).1
  unfold cost weight at p ⊢
  unfold weight at z
  rw [←sum_sdiff (f:=charge m) lo,z,p]
  linarith

theorem exact_minimum (pos : 0 < m) (low : m+2 ≤ j) (high : j ≤ 2*m+3) :
    (∃ L ∈ menu m, j ≤ L.card ∧ cost m L = min (2*(j : ℝ) - m - 1) (2*m+4)) ∧
    ∀ L ∈ menu m, j ≤ L.card → min (2*(j : ℝ) - m - 1) (2*m+4) ≤ cost m L := by
  obtain ⟨_,_,a,b,c⟩ := sizes pos
  have x := left_ok m
  have y := right_ok m
  have yc := (costs pos).2
  constructor
  · rcases le_total (2*(j : ℝ) - m - 1) (2*m+4) with l | l
    · obtain ⟨L,h,u,eq⟩ := exists_subsuperset_card_eq x.2.1
        (by omega : (left m).card ≤ j) (by omega)
      exact ⟨L,mem_options.mpr (grow x h u),eq.ge,by
        rw [augmented pos h u,eq,min_eq_left l]⟩
    exact ⟨right m,mem_options.mpr y,by omega,by rw [yc,min_eq_right l]⟩
  intro L h v
  have ok := mem_options.mp h
  rcases choice pos ok with g | rfl
  · apply le_trans (min_le_left _ _)
    rw [augmented pos g ok.2.1]
    have := (Nat.cast_le (α:=ℝ)).mpr v
    linarith
  rw [yc]
  exact min_le_right _ _

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal.Odd

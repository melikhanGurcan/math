import IntervalCertificates.GroupGapEnvelope

/- A missing optimum at every intermediate cardinality forces each
   edge added by the higher endpoint to be essential in that endpoint. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H X Y L : Edges} {r t : ℕ}
  {w : Finset ℕ → ℝ} {a : ℝ}

def options (E H : Edges) (r t : ℕ) : Finset Edges :=
  H.powerset.filter (BaseAdmissible E H r t)

theorem mem_options : L ∈ options E H r t ↔ BaseAdmissible E H r t L := by
  exact ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨mem_powerset.mpr h.2.1,h⟩⟩

theorem grow (ok : BaseAdmissible E H r t X) (low : X ⊆ L) (high : L ⊆ H) :
    BaseAdmissible E H r t L :=
  ⟨ok.1.trans low,high,ok.2.2.1.trans (rankMono low),
    ok.2.2.2.trans (card_le_card (labelsMono low))⟩

theorem transfer (left : Best (options E H r t) card (weight w) a X)
    (right : Best (options E H r t) card (weight w) a Y)
    {e : Finset ℕ} (new : e ∈ Y \ X)
    (keep : BaseAdmissible E H r t (Y.erase e)) :
    Best (options E H r t) card (weight w) a (insert e X) := by
  obtain ⟨yes,no⟩ := mem_sdiff.mp new
  have ok := mem_options.mp left.1
  have high := (mem_options.mp right.1).2.1
  have mem := mem_options.mpr (grow ok (subset_insert e X) (insert_subset (high yes) ok.2.1))
  have comp := right.2 _ (mem_options.mpr keep)
  have improve : reduced card (weight w) a (insert e X) ≤ reduced card (weight w) a X := by
    have eq : Y.card = (Y.erase e).card + 1 := by
      rw [card_erase_of_mem yes]
      have := card_pos.mpr ⟨e,yes⟩
      omega
    unfold reduced weight at comp ⊢
    rw [eq, Nat.cast_add, Nat.cast_one,← add_sum_erase Y w yes] at comp
    rw [card_insert_of_notMem no, Nat.cast_add, Nat.cast_one,sum_insert no]
    linarith
  exact ⟨mem,fun L h => improve.trans (left.2 L h)⟩

/-- Every admissible subgraph of the upper optimizer must keep
    all newly acquired edges. -/
def Essential (E H : Edges) (r t : ℕ) (X Y : Edges) : Prop :=
  ∀ L ⊆ Y, BaseAdmissible E H r t L → Y \ X ⊆ L

theorem necessary (left : Best (options E H r t) card (weight w) a X)
    (right : Best (options E H r t) card (weight w) a Y)
    (gap : X.card + 2 ≤ Y.card)
    (adj : ∀ Z, Best (options E H r t) card (weight w) a Z → X.card < Z.card → Y.card ≤ Z.card) :
    Essential E H r t X Y := by
  intro L sub ok e h
  obtain ⟨yes,no⟩ := mem_sdiff.mp h
  by_contra miss
  have keep := grow ok (show L ⊆ Y.erase e from fun _ g =>
    mem_erase.mpr ⟨fun eq => miss (eq ▸ g),sub g⟩)
      ((erase_subset _ _).trans (mem_options.mp right.1).2.1)
  have impossible := adj _ (transfer left right h keep)
    (by rw [card_insert_of_notMem no]; omega)
  rw [card_insert_of_notMem no] at impossible
  omega

theorem strict_cross (left : BaseAdmissible E H r t X)
    (ess : Essential E H r t X Y) (gap : X.card < Y.card) :
    ¬ X ⊆ Y := by
  intro inc
  obtain ⟨e,h,k⟩ := not_subset.mp (show ¬ Y ⊆ X from
    fun s => (not_lt_of_ge (card_le_card s)) gap)
  exact k (ess X inc left (mem_sdiff.mpr ⟨h,k⟩))

theorem new_core (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (left : BaseAdmissible E H r t X) (right : BaseAdmissible E H r t Y)
    (ess : Essential E H r t X Y) :
    (Y \ X).card ≤ r + (t-2*r) := by
  have hi := rankMono right.2.1
  obtain ⟨C,sub,core⟩ := extractCore (V:=V) (fun e h => sim _ (right.2.1 h))
    right.2.2.1 right.2.2.2 (by omega)
  have u := union_subset right.1 sub
  have v := core.labels.trans (card_le_card (labelsMono (subset_union_right (s₁:=E) (s₂:=C))))
  have keep := ess _ u ⟨subset_union_left,u.trans right.2.1,
    core.matched.trans (rankMono subset_union_right),by omega⟩
  have all : Y \ X ⊆ C := by
    intro e h
    exact (mem_union.mp (keep h)).resolve_left fun m => (mem_sdiff.mp h).2 (left.1 m)
  exact (card_le_card all).trans core.size.le

theorem difference (X Y : Edges) :
    (Y \ X).card + X.card = (X \ Y).card + Y.card := by
  rw [card_sdiff_add_card,card_sdiff_add_card,union_comm]

theorem active_jump (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (left : BaseAdmissible E H r t X) (right : BaseAdmissible E H r t Y)
    (ess : Essential E H r t X Y) (gap : X.card < Y.card) :
    Y.card + 1 ≤ X.card + (r + (t-2*r)) := by
  have less := strict_cross left ess gap
  have s := card_sdiff_add_card_inter Y X
  have lt : (Y ∩ X).card < X.card :=
    card_lt_card ⟨inter_subset_right,fun h => less (h.trans inter_subset_left)⟩
  have := new_core sim safe left right ess
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal

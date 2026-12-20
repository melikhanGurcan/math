import IntervalCertificates.GroupGapRank

/- Consecutive strict gaps for the same masks, incidence, rank and costs. -/
namespace IntervalCertificates.Acoustic.Capacity.Berge.Cardinal
open Finset Cut Fill Isolated Budget
noncomputable section
open scoped Classical

variable {V : Finset ℕ} {E H : Edges} {r t j m : ℕ} {w : Finset ℕ → ℝ}

def Run (E H : Edges) (r t : ℕ) (w : Finset ℕ → ℝ) (j m : ℕ) : Prop :=
  ∀ h, j ≤ h → h < j+m → StrictFloor (options E H r t) card (weight w) h

theorem limits (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (pos : 0 < m) (gaps : Run E H r t w j m) :
    m+2 ≤ r + (t-2*r) ∧ m+1 ≤ r ∧ m+2 + (r + (t-2*r)) ≤ H.card ∧
      2*m+3 ≤ V.card ∧ 2*m+4 ≤ H.card := by
  obtain ⟨a,p,X,Y,x,y,l,h,adj⟩ := adjacent (gaps j le_rfl (by omega))
  have left := mem_options.mp x.1
  have right := mem_options.mp y.1
  have tail : j+m ≤ Y.card := by
    by_contra low
    exact best_exact y p.le (gaps Y.card h.le (lt_of_not_ge low))
  have gap : X.card + 2 ≤ Y.card := by omega
  have ess := necessary x y gap adj
  have bound := active_jump sim safe left right ess (by omega)
  have rankBound : Y.card ≤ X.card + r := by
    rcases safe with v | v
    · omega
    exact top_jump sim v left right ess
  have small := rankMono left.2.1
  obtain ⟨C,sub,core⟩ := extractCore (V:=V) (fun e he => sim _ (left.2.1 he))
    left.2.2.1 left.2.2.2 (by omega)
  have cs := core.size
  have xs := card_le_card sub
  have ys : Y.card < H.card := card_lt_card ⟨right.2.1,
    fun q => strict_cross left ess (by omega) (left.2.1.trans q)⟩
  have labels := core.labels.trans
    (card_le_card ((labelsMono (sub.trans left.2.1)).trans (labelsInside sim)))
  omega

theorem shortCore (sim : Simple V H) (safe : t - 2*r ≤ 1 ∨ rank H ≤ r)
    (small : r + (t-2*r) ≤ 2 ∨ r ≤ 1 ∨ V.card ≤ 4 ∨ H.card ≤ 5) :
    ¬ StrictFloor (options E H r t) card (weight w) j := by
  intro bad
  have only : Run E H r t w j 1 := by
    intro h lo hi
    rwa [show h = j by omega]
  have := limits sim safe (by decide : 0 < 1) only
  omega

end
end IntervalCertificates.Acoustic.Capacity.Berge.Cardinal

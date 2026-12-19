import IntervalCertificates.Essential

/- The cost spectrum of essential words. A letter C costs one extra row
   and saves one row on each side where it participates in a free step. -/
namespace IntervalCertificates.Pentagons
noncomputable section
open Finset
variable {m : ℕ}

def mark (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

/-- Positions carrying C, preceded by A and followed by B. -/
def acbCount (w : Word m) :=
  ∑ i, mark (w i = .c ∧ leftA w i ∧ rightB w i)

private def pairSize (p : Letter) : ℕ :=
  (if p ≠ .b then 1 else 0) + (if p ≠ .a then 1 else 0)

private def charge (p q : Letter) : ℕ := if paid p q then 1 else 0

private theorem splitCost (w : Word m) :
    cost w = (∑ i, pairSize (w i)) + ∑ i : Fin m, charge (w i.castSucc) (w i.succ) := by
  unfold cost footprint
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [usesFirst,usesSecond,usesExtra, pairSize, charge, sum_add_distrib, add_assoc]

private theorem position (w : Word m) (he : Essential w) (i : Fin (m+1)) :
    pairSize (w i) + mark (w i = .c ∧ leftA w i ∧ rightB w i) =
    1 + mark (w i = .c ∧ leftA w i) + mark (w i = .c ∧ rightB w i) := by
  cases hw : w i with
  | a | b => simp [pairSize,mark]
  | c =>
    have hc := he i hw
    by_cases ha : leftA w i <;> by_cases hb : rightB w i <;>
      simp [pairSize, mark, ha, hb] at hc ⊢

private theorem transitionCharge (p q : Letter) :
    charge p q + mark (q = .c ∧ p = .a) + mark (p = .c ∧ q = .b) = 1 := by
  cases p <;> cases q <;> simp [charge, paid, mark]

private theorem countLeft (w : Word m) :
    ∑ i, mark (w i = .c ∧ leftA w i) =
    ∑ i : Fin m, mark (w i.succ = .c ∧ w i.castSucc = .a) := by
  rw [Fin.sum_univ_succ]
  have h0 : ¬ leftA w 0 := by simp [leftA]
  have hi (i : Fin m) : leftA w i.succ ↔ w i.castSucc = .a := by simp [leftA]
  simp only [h0, hi, and_false, show mark False = 0 by simp [mark],zero_add]

private theorem countRight (w : Word m) :
    ∑ i, mark (w i = .c ∧ rightB w i) =
    ∑ i : Fin m, mark (w i.castSucc = .c ∧ w i.succ = .b) := by
  rw [Fin.sum_univ_castSucc]
  have h0 : ¬ rightB w (Fin.last m) := by simp [rightB,Fin.castSucc_ne_last]
  have hi (i : Fin m) : rightB w i.castSucc ↔ w i.succ = .b := by simp [rightB]
  simp only [h0, hi, and_false, show mark False = 0 by simp [mark],add_zero]

/-- The loss relative to the maximum size equals the number of ACB triples. -/
theorem sizeByTriples (w : Word m) (he : Essential w) :
    cost w + acbCount w = 2*m+1 := by
  have hp := sum_congr (s₁ := univ) rfl (fun i _ => position w he i)
  have hq := sum_congr (s₁ := univ) rfl (fun (i : Fin m) _ => transitionCharge (w i.castSucc) (w i.succ))
  simp only [sum_add_distrib, countLeft, countRight, sum_const, card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at hp hq
  rw [splitCost,acbCount]
  omega

theorem essentialUpper (w : Word m) (he : Essential w) : cost w ≤ 2*m+1 := by
  have := sizeByTriples w he
  omega


private def prefixLetter (p : Letter) (w : Word m) : Word (m+1) :=
  Fin.cons (α := fun _ => Letter) p w

private theorem prefixLegal {w : Word m} (hw : Legal w)
    {p : Letter} (hp : ¬ (p = .a ∧ w 0 = .b)) : Legal (prefixLetter p w) := by
  unfold Legal
  rw [Fin.forall_fin_succ]
  simpa only [prefixLetter, Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero,
    Fin.cons_succ] using And.intro hp hw

private theorem prefixEssential {w : Word m} (hw : Essential w)
    {p : Letter} (hp : p = .c → w 0 = .b) : Essential (prefixLetter p w) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    intro hc
    exact Or.inr ⟨0,rfl,hp hc⟩
  | succ j =>
    intro hc
    have hj : w j = .c := by simpa only [prefixLetter, Fin.cons_succ] using hc
    rcases hw j hj with ⟨k,rfl,hk⟩|⟨k,rfl,hk⟩
    · exact Or.inl ⟨k.succ,rfl,by simpa only [prefixLetter, Fin.castSucc_succ, Fin.cons_succ]⟩
    · exact Or.inr ⟨k.succ,Fin.castSucc_succ k,by simpa only [prefixLetter, Fin.cons_succ]⟩

private theorem prefixCost (p : Letter) (w : Word m) :
    cost (prefixLetter p w) = pairSize p + charge p (w 0) + cost w := by
  let z := prefixLetter p w
  rw [splitCost, splitCost, Fin.sum_univ_succ (fun i => pairSize (z i)),
    Fin.sum_univ_succ (fun i : Fin (m+1) => charge (z i.castSucc) (z i.succ))]
  simp only [z,prefixLetter, Fin.castSucc_zero, Fin.castSucc_succ,
    Fin.cons_zero, Fin.cons_succ]
  omega

private def acbWord (w : Word m) : Word (m+3) :=
  prefixLetter .a (prefixLetter .c (prefixLetter .b w))

private theorem acbLegal {w : Word m} (hw : Legal w) : Legal (acbWord w) :=
  prefixLegal (prefixLegal (prefixLegal hw (by simp)) (by simp))
    (by simp [prefixLetter])

private theorem acbEssential {w : Word m} (hw : Essential w) :
    Essential (acbWord w) :=
  prefixEssential (prefixEssential (prefixEssential hw (by simp)) (by simp [prefixLetter]))
    (by simp)

private theorem acbCost (w : Word m) : cost (acbWord w) = cost w + 5 := by
  unfold acbWord
  rw [prefixCost, prefixCost, prefixCost]
  simp [prefixLetter,pairSize,charge,paid]
  omega


private theorem tripleLast :
    ∃ w : Word 2, Legal w ∧ Essential w ∧ cost w = 4 := by
  let b : Word 0 := fun _ => .b
  have hb : Legal b := fun i => Fin.elim0 i
  have he : Essential b := by simp [Essential,b]
  refine ⟨prefixLetter .a (prefixLetter .c b),
    prefixLegal (prefixLegal hb (by simp)) (by simp [prefixLetter]),
    prefixEssential (prefixEssential he (fun _ => rfl)) (by simp),?_⟩
  rw [prefixCost,prefixCost]
  have h : cost b = 1 := by
    rw [splitCost]
    simp [b,pairSize]
  rw [h]
  simp [prefixLetter,b,pairSize,charge,paid]

/-- Concatenate k copies of ACB and fill unused positions with A. -/
theorem realizeSize {m k : ℕ} (hk : 3*k ≤ m+1) :
    ∃ w : Word m, Legal w ∧ Essential w ∧ cost w = 2*m+1-k := by
  induction k generalizing m with
  | zero =>
    let w : Word m := fun _ => .a
    have he : Essential w := by simp [Essential,w]
    refine ⟨w,by simp [Legal,w],he,?_⟩
    have h : acbCount w = 0 := by simp [acbCount,mark,w]
    simpa [h] using sizeByTriples w he
  | succ k ih =>
    by_cases h : m = 2
    · have hk0 : k = 0 := by omega
      subst m k
      exact tripleLast
    obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
    obtain ⟨w,hw,he,hc⟩ := ih (m := n) (by omega)
    exact ⟨acbWord w,acbLegal hw,acbEssential he,by rw [acbCost,hc]; omega⟩

/-- Every integer between the two extremal costs occurs. -/
theorem essentialSizes (m s : ℕ) :
    (∃ w : Word m, Legal w ∧ Essential w ∧ cost w = s) ↔
      (5*m+4)/3 ≤ s ∧ s ≤ 2*m+1 := by
  constructor
  · rintro ⟨w,hw,he,rfl⟩
    obtain ⟨u,hu,hf⟩ := liftWord w hw
    exact ⟨by unfold cost; rw [← hf]; exact normalLower hu, essentialUpper w he⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨w,hw,he,hc⟩ := realizeSize (m := m) (k := 2*m+1-s) (by omega)
    exact ⟨w,hw,he,by omega⟩

end
end IntervalCertificates.Pentagons

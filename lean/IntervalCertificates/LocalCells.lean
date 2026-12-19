import IntervalCertificates.Mixture
import IntervalCertificates.CellChain

namespace IntervalCertificates.Pentagons
noncomputable section

private theorem originCell {I : Prop} {a b a' b' : ℝ}
    (hp : PairCell True a b a' b') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (h : 0 < a+b) (h' : 0 < a'+b') :
    SameCell I (-2*b/(a+b)) (-2*b'/(a'+b')) := by
  obtain ⟨hab,hba⟩ := hp.2.2 trivial
  unfold SameCell SameSide
  simp only [div_lt_iff₀ h,div_lt_iff₀ h',lt_div_iff₀ h,lt_div_iff₀ h']
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,fun _ => ⟨?_,?_⟩⟩
  · exact Iff.trans (b := a < b) (by constructor <;> intro <;> linarith)
      (hab.trans (by constructor <;> intro <;> linarith))
  · exact Iff.trans (b := b < a) (by constructor <;> intro <;> linarith)
      (hba.trans (by constructor <;> intro <;> linarith))
  · constructor <;> intro <;> linarith
  · constructor <;> intro <;> linarith
  · exact Iff.trans (b := 0 < b) (by constructor <;> intro <;> linarith)
      (hp.2.1.trans (by constructor <;> intro <;> linarith))
  · constructor <;> intro <;> linarith

private theorem readRatio {p v c d : ℝ} (h : 0 < p) (hs : c+d=p) (hv : c-d=v) :
    (v/p < -1 ↔ c < 0) ∧ (-1 < v/p ↔ 0 < c) ∧
    (v/p < 1 ↔ 0 < d) ∧ (1 < v/p ↔ d < 0) ∧
    (v/p < 0 ↔ c < d) ∧ (0 < v/p ↔ d < c) := by
  simp only [div_lt_iff₀ h,lt_div_iff₀ h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> intro <;> linarith

private theorem liftRatio {I : Prop} {t t' a b a' b' c d e e' : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hl : LinkAt t a b c d e)
    (h : 0 < a+b+e) (h' : 0 < a'+b'+e')
    (hz : SameCell I ((-2*b+e*t)/(a+b+e)) ((-2*b'+e'*t')/(a'+b'+e'))) :
    ∃ c' d' : ℝ, 0 ≤ c' ∧ 0 ≤ d' ∧ PairCell I c d c' d' ∧ LinkAt t' a' b' c' d' e' := by
  let c' := (a'+b'+e'+(-2*b'+e'*t'))/2
  let d' := (a'+b'+e'-(-2*b'+e'*t'))/2
  obtain ⟨hn,hn'⟩ := hl
  obtain ⟨f,g,j,k,l,n⟩ := readRatio (c:=c) (d:=d) (v:=-2*b+e*t) h (by linarith) (by linarith)
  obtain ⟨f',g',j',k',l',n'⟩ := readRatio (c:=c') (d:=d') (v:=-2*b'+e'*t') h'
    (by unfold c' d'; ring) (by unfold c' d'; ring)
  refine ⟨c',d',le_of_not_gt (fun u => hc.not_gt (f.mp (hz.1.1.mpr (f'.mpr u)))),
    le_of_not_gt (fun u => hd.not_gt (k.mp (hz.2.1.2.mpr (k'.mpr u)))),
    ⟨g.symm.trans (hz.1.2.trans g'),j.symm.trans (hz.2.1.1.trans j'),
      fun i => ⟨l.symm.trans ((hz.2.2 i).1.trans l'),n.symm.trans ((hz.2.2 i).2.trans n')⟩⟩,?_⟩
  constructor <;> unfold c' d' <;> ring

theorem localTransfer : TransferLaw := by
  intro I t t' a b a' b' c d e ht hp ha hb ha' hb' hc hd he hl
  have finish : ∀ e' : ℝ, 0 ≤ e' → (0 < e ↔ 0 < e') → 0 < a+b+e → 0 < a'+b'+e' →
      SameCell I ((-2*b+e*t)/(a+b+e)) ((-2*b'+e'*t')/(a'+b'+e')) →
      ∃ c' d' e' : ℝ, 0 ≤ c' ∧ 0 ≤ d' ∧ 0 ≤ e' ∧ (0 < e ↔ 0 < e') ∧
        PairCell I c d c' d' ∧ LinkAt t' a' b' c' d' e' := by
    intro e' hn hi h h' hz
    obtain ⟨c',d',u,v,w,z⟩ := liftRatio hc hd hl h h' hz
    exact ⟨c',d',e',u,v,hn,hi,w,z⟩
  by_cases h : 0 < a+b
  · have h' : 0 < a'+b' := by
      by_cases u : 0 < a
      · exact add_pos_of_pos_of_nonneg (hp.1.mp u) hb'
      · exact add_pos_of_nonneg_of_pos ha' (hp.2.1.mp (by linarith))
    have hx := originCell (I:=I) hp hb hb' h h'
    rcases he.eq_or_lt with rfl | he
    · exact finish 0 le_rfl Iff.rfl (by linarith) (by linarith) (by simpa using hx)
    obtain ⟨e',he',hz⟩ := mixtureTransfer hx ht h he h'
    rw [show (a+b)*(-2*b/(a+b)) = -2*b by rw [mul_comm,div_mul_cancel₀ _ h.ne'],
      show (a'+b')*(-2*b'/(a'+b')) = -2*b' by rw [mul_comm,div_mul_cancel₀ _ h'.ne']] at hz
    exact finish e' he'.le (iff_of_true he he') (add_pos h he) (add_pos h' he') hz
  · have za : a = 0 := by linarith
    have zb : b = 0 := by linarith
    have za' : a' = 0 := le_antisymm (le_of_not_gt (fun u => (hp.1.mpr u).ne za.symm)) ha'
    have zb' : b' = 0 := le_antisymm (le_of_not_gt (fun u => (hp.2.1.mpr u).ne zb.symm)) hb'
    rcases he.eq_or_lt with rfl | he
    · have hs := hl.1
      have zc : c = 0 := by linarith
      have zd : d = 0 := by linarith
      exact ⟨0,0,0,le_rfl,le_rfl,le_rfl,Iff.rfl,by simp [PairCell,zc,zd],by constructor <;> simp [za',zb']⟩
    · apply finish e he.le Iff.rfl (by linarith) (by linarith)
      simpa [za,zb,za',zb',mul_div_cancel_left₀ _ he.ne'] using ht

theorem cellSuffices {m : ℕ} {s t : Fin m → ℝ} (h : SamePartition s t) :
    SameSupports s t := chainTransport localTransfer h
end
end IntervalCertificates.Pentagons

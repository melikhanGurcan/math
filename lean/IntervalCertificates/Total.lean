import IntervalCertificates.Essential

/- Count legal words whose every C has an A on its left or a B on
   its right. Prefixes can have a single pending obligation at the end. -/
namespace IntervalCertificates.Pentagons
noncomputable section

namespace Recognizer

variable {m : ℕ}
def push (p : Letter) (w : Word m) : Word (m+1) :=
  Fin.snoc (α := fun _ => Letter) w p

def prior (w : Word (m+1)) : Word m :=
  Fin.init (α := fun _ => Letter) w

def tip (w : Word m) := w (Fin.last m)

theorem popPush (w : Word m) (p : Letter) : prior (push p w) = w :=
  Fin.init_snoc (α := fun _ => Letter) p w

theorem pushPop (w : Word (m+1)) : push (tip w) (prior w) = w :=
  Fin.snoc_init_self (α := fun _ => Letter) w

theorem injPush (p : Letter) : Function.Injective (push (m := m) p) := by
  intro u v h
  simpa only [popPush] using congrArg prior h

theorem tipPush (w : Word m) (p : Letter) : tip (push p w) = p :=
  Fin.snoc_last (α := fun _ => Letter) p w

theorem memPush (w : Word (m+1)) (p : Letter) (l : List (Word m)) :
    w ∈ l.map (push p) ↔ prior w ∈ l ∧ tip w = p := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact ⟨(popPush z p).symm ▸ hz,tipPush z p⟩
  · rintro ⟨hw,rfl⟩
    exact List.mem_map.mpr ⟨_, hw, pushPop w⟩

theorem legalPrior (w : Word (m+1)) :
    Legal w ↔ Legal (prior w) ∧ ¬ (tip (prior w) = .a ∧ tip w = .b) := by
  unfold Legal
  rw [Fin.forall_fin_succ']
  simp only [prior, Fin.init, tip, Fin.succ_castSucc, Fin.succ_last]

def settled (w : Word m) : Prop := Legal w ∧ Essential w

def ready (w : Word m) : Prop := Legal w ∧
  ∀ i, w i = .c → leftA w i ∨ rightB w i ∨ i = Fin.last m

theorem leftCast (w : Word (m+1)) (i : Fin (m+1)) :
    leftA w i.castSucc ↔ leftA (prior w) i := by
  unfold leftA
  rw [Fin.exists_fin_succ']
  simp only [Fin.succ_castSucc, Fin.castSucc_inj, Fin.succ_last, prior, Fin.init,
    Ne.symm (Fin.castSucc_ne_last i), false_and, or_false]

theorem rightCast (w : Word (m+1)) (i : Fin (m+1)) :
    rightB w i.castSucc ↔ rightB (prior w) i ∨ (i = Fin.last m ∧ tip w = .b) := by
  unfold rightB
  rw [Fin.exists_fin_succ']
  simp only [Fin.succ_castSucc, Fin.castSucc_inj, Fin.succ_last, prior, Fin.init, tip]
  rw [show (Fin.last m = i) ↔ i = Fin.last m from eq_comm]

theorem leftLast (w : Word (m+1)) :
    leftA w (Fin.last (m+1)) ↔ tip (prior w) = .a := by
  unfold leftA
  rw [Fin.exists_fin_succ']
  simp only [Fin.succ_castSucc, Fin.castSucc_ne_last, Fin.succ_last, prior, Fin.init,
    tip, false_and, exists_false, false_or, true_and]

theorem rightLast (w : Word m) : ¬rightB w (Fin.last m) := by
  rintro ⟨j,h,_⟩
  exact Fin.castSucc_ne_last j h

theorem settledIff (w : Word m) :
    settled w ↔ ready w ∧ (tip w = .c → leftA w (Fin.last m)) := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨⟨h,?_⟩,fun p => (g _ p).resolve_right (rightLast w)⟩
    intro i hi
    exact (g i hi).imp_right Or.inl
  · rintro ⟨⟨h,g⟩,f⟩
    refine ⟨h,?_⟩
    intro i hi
    rcases g i hi with p|p|rfl
    · exact Or.inl p
    · exact Or.inr p
    · exact Or.inl (f hi)

theorem readyPrior (w : Word (m+1)) :
    ready w ↔ ¬ (tip (prior w) = .a ∧ tip w = .b) ∧
      (settled (prior w) ∨ (ready (prior w) ∧ tip w = .b)) := by
  have hp : ready w ↔ Legal w ∧
      ∀ i, prior w i = .c → leftA (prior w) i ∨ rightB (prior w) i ∨
        i = Fin.last m ∧ tip w = .b := by
    unfold ready
    rw [Fin.forall_fin_succ']
    simp only [leftCast, rightCast, Fin.castSucc_ne_last, or_false, or_true,
      imp_true_iff, and_true]
    rfl
  rw [hp, legalPrior]
  by_cases h : tip w = .b
  · simp only [h, and_true, settledIff (prior w)]
    unfold ready
    tauto
  · simp only [h, and_false, or_false, settled]
    unfold Essential
    tauto
def x (w : Word m) := settled w ∧ tip w = .a
def y (w : Word m) := settled w ∧ tip w ≠ .a
def z (w : Word m) := ready w ∧ ¬settled w

theorem oneStep (w : Word (m+1)) :
    (x w ↔ (x (prior w) ∨ y (prior w)) ∧ tip w = .a) ∧
    (y w ↔ (x (prior w) ∧ tip w = .c) ∨
      ((y (prior w) ∨ z (prior w)) ∧ tip w = .b)) ∧
    (z w ↔ y (prior w) ∧ tip w = .c) := by
  have hr := settledIff (prior w)
  unfold x y z
  rw [settledIff w, leftLast, readyPrior]
  cases tip w <;> cases h : tip (prior w) <;> simp [h] at hr ⊢ <;> tauto
def Counted (P : Word m → Prop) (n : ℕ) : Prop :=
  ∃ l : List (Word m), l.Nodup ∧ (∀ w, w ∈ l ↔ P w) ∧ l.length = n

theorem congrCount {P Q : Word m → Prop} {n : ℕ}
    (h : Counted P n) (he : ∀ w, P w ↔ Q w) : Counted Q n := by
  obtain ⟨l,hd,hs,hn⟩ := h
  exact ⟨l,hd,fun w => (hs w).trans (he w),hn⟩

theorem join {P Q : Word m → Prop} {n k : ℕ}
    (h : Counted P n) (g : Counted Q k)
    (dis : ∀ w, P w → Q w → False) :
    Counted (fun w => P w ∨ Q w) (n+k) := by
  obtain ⟨l,hd,hs,hn⟩ := h
  obtain ⟨r,gd,gs,gk⟩ := g
  have hdj : l.Disjoint r :=
    List.disjoint_left.mpr (fun {w} hw gw => dis w ((hs w).mp hw) ((gs w).mp gw))
  refine ⟨l ++ r,hd.append gd hdj,?_,by rw [List.length_append,hn,gk]⟩
  intro w
  rw [List.mem_append,hs,gs]

theorem extend {P : Word m → Prop} {n : ℕ}
    (h : Counted P n) (p : Letter) :
    Counted (m := m+1) (fun w => P (prior w) ∧ tip w = p) n := by
  obtain ⟨l,hd,hs,hn⟩ := h
  refine ⟨l.map (push p),hd.map (injPush p),?_,by rw [List.length_map,hn]⟩
  intro w
  rw [memPush,hs]

theorem singleton {P : Word 0 → Prop} (p : Letter)
    (hs : ∀ w, P w ↔ tip w = p) : Counted P 1 := by
  refine ⟨[fun _ => p], by simp, ?_, rfl⟩
  intro w
  rw [List.mem_singleton,hs]
  constructor
  · rintro rfl
    rfl
  · intro hw
    funext i
    rw [show i = Fin.last 0 by apply Fin.ext; simp]
    exact hw

theorem startCounts : Counted (m := 0) x 1 ∧ Counted (m := 0) y 1 ∧
    Counted (m := 0) z 1 := by
  have ready0 (w : Word 0) : ready w := by
    refine ⟨fun i => Fin.elim0 i,?_⟩
    intro i _
    exact Or.inr (Or.inr (by apply Fin.ext; simp))
  have state0 (w : Word 0) : settled w ↔ tip w ≠ .c := by
    rw [settledIff]
    simp [ready0,leftA]
  refine ⟨singleton .a ?_, singleton .b ?_, singleton .c ?_⟩
  · intro w
    unfold x
    rw [state0]
    cases tip w <;> simp
  · intro w
    unfold y
    rw [state0]
    cases tip w <;> simp
  · intro w
    unfold z
    simp only [ready0,state0]
    simp

theorem nextCounts {i j k : ℕ}
    (hx : Counted (m := m) x i) (hy : Counted (m := m) y j)
    (hz : Counted (m := m) z k) :
    Counted (m := m+1) x (i+j) ∧ Counted (m := m+1) y (i+(j+k)) ∧
      Counted (m := m+1) z j := by
  have hxy := join hx hy (fun _ a b => b.2 a.2)
  have hyz := join hy hz (fun _ b c => c.2 b.1)
  have hmix := join (extend hx .c) (extend hyz .b) (by
    intro w hc hb
    have : Letter.c = Letter.b := hc.2.symm.trans hb.2
    cases this)
  exact ⟨congrCount (extend hxy .a) (fun w => (oneStep w).1.symm),
    congrCount hmix (fun w => (oneStep w).2.1.symm),
    congrCount (extend hy .c) (fun w => (oneStep w).2.2.symm)⟩

/-- The three states are settled A, settled non-A and pending C. -/
noncomputable def stages : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,1,1)
  | m+1 =>
    let (i,j,k) := stages m
    (i+j,i+(j+k),j)

theorem tracks (m : ℕ) :
    Counted (m := m) x (stages m).1 ∧
    Counted (m := m) y (stages m).2.1 ∧
    Counted (m := m) z (stages m).2.2 := by
  induction m with
  | zero => exact startCounts
  | succ m ih => exact nextCounts ih.1 ih.2.1 ih.2.2

theorem fromCount {P : Word m → Prop} {n : ℕ} (h : Counted P n) :
    Nonempty ({w : Word m // P w} ≃ Fin n) := by
  obtain ⟨ws, hd, spec, rfl⟩ := h
  let f : Fin ws.length → {w : Word m // P w} :=
    fun i => ⟨ws.get i, (spec _).mp (ws.get_mem i)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact hd.get_inj_iff.mp (congrArg Subtype.val h)
    · rintro ⟨w, hw⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((spec w).mpr hw)
      exact ⟨i, Subtype.ext hi⟩
  exact ⟨(Equiv.ofBijective f hf).symm⟩

end Recognizer
open Recognizer

/-- Number of legal essential words on the m+1 shared pairs of m blocks. -/
def total (m : ℕ) : ℕ := (stages m).1 + (stages m).2.1

theorem essentialCount (m : ℕ) :
    Nonempty ({w : Word m // Legal w ∧ Essential w} ≃ Fin (total m)) := by
  obtain ⟨hx,hy,_⟩ := tracks m
  have h := Recognizer.join hx hy (fun _ a b => b.2 a.2)
  apply fromCount
  refine congrCount h ?_
  intro w
  change x w ∨ y w ↔ settled w
  unfold x y
  by_cases h : tip w = .a <;> simp [h]

theorem totalInitial : total 0 = 2 ∧ total 1 = 5 ∧ total 2 = 11 := by
  exact ⟨rfl,rfl,rfl⟩

theorem totalRecurrence (m : ℕ) :
    total (m+3) + total m = 2 * total (m+2) + total (m+1) := by
  simp only [total, stages]
  ring

/-- Index by number of letters, including the empty word. -/
noncomputable def wordTotal : ℕ → ℕ
  | 0 => 1
  | m+1 => total m

theorem wordTotalInitial :
    wordTotal 0 = 1 ∧ wordTotal 1 = 2 ∧ wordTotal 2 = 5 := by
  exact ⟨rfl,rfl,rfl⟩

theorem wordTotalRecurrence (n : ℕ) :
    wordTotal (n+3) + wordTotal n = 2 * wordTotal (n+2) + wordTotal (n+1) := by
  cases n with
  | zero => rfl
  | succ m => exact totalRecurrence m

end
end IntervalCertificates.Pentagons

#print axioms IntervalCertificates.Pentagons.essentialCount
#print axioms IntervalCertificates.Pentagons.totalInitial
#print axioms IntervalCertificates.Pentagons.totalRecurrence
#print axioms IntervalCertificates.Pentagons.wordTotalInitial
#print axioms IntervalCertificates.Pentagons.wordTotalRecurrence


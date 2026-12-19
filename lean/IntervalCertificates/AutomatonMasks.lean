import IntervalCertificates.AutomatonCount

/- Seven subsets suffice for a single observed prefix, after the permitted
   singleton replacement. The paired test uses pairs of these subsets. -/
namespace IntervalCertificates.Pentagons.Automaton
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def bits (n : ℕ) (q : Fin 6) : Bool := n.testBit q.val
def code (i : Fin 7) : ℕ := ![0,1,2,4,8,16,28] i
def decode (i : Fin 7) : Sub := fun q => bits (code i) q = true

/-- Union of successors before observing the next pair's label. -/
def joined (i : Fin 7) (k : Fin 7) (b : Bool) : ℕ :=
  if b then
    ![![0,0,0,0,0,0,0],
      ![0,32,16,8,4,2,0],
      ![48,16,16,8,4,4,6],
      ![48,16,16,16,28,28,30],
      ![0,32,16,16,28,28,30],
      ![0,0,48,48,60,60,62],
      ![48,48,48,48,60,60,62]] i k
  else ![0,1,8,16,32,0,48] i

private theorem joinedBits :
    ∀ i k b q, (∃ p, bits (code i) p = true ∧ stepB k p b q = true) ↔
      bits (joined i k b) q = true := by decide

private def plain (j : Fin 8) : ℕ := ![0,1,2,4,8,16,28,32] j

private theorem visible :
    ∀ i k b a, ∃ j, ∀ q, (label q = a ∧ bits (joined i k b) q = true) ↔
      bits (plain j) q = true := by decide

private theorem initial :
    ∀ a, ∃ j, ∀ q, label q = a ↔ bits (plain j) q = true := by decide

private theorem singleFive : (fun q => bits (plain 7) q = true) = (fun q => q = 5) := by
  funext q
  exact propext ((show ∀ q, bits (plain 7) q = true ↔ q = 5 by decide) q)

private theorem folded (j : Fin 8) :
    ∃ i, fold (fun q => bits (plain j) q = true) = decode i := by
  have low : ∀ k : Fin 7, plain k.castSucc = code k := by decide
  have diff : ∀ k, ∃ q, ¬ (bits (code k) q = true ↔ q = 5) := by decide
  induction j using Fin.lastCases with
  | last =>
    refine ⟨5,?_⟩
    change fold (fun q => bits (plain 7) q = true) = _
    rw [singleFive,fold,if_pos rfl]
    exact funext fun q => propext ((show ∀ q, q = 4 ↔ bits (code 5) q = true by decide) q)
  | cast k =>
    refine ⟨k,?_⟩
    rw [low,fold,if_neg]
    · rfl
    · intro h
      obtain ⟨q,hq⟩ := diff k
      exact hq (iff_of_eq (congrFun h q))

theorem closedMasks (i : Fin 7) (k : Fin 7) (a : Fin 4) (b : Bool) :
    ∃ j, fold (update (decode i) k a b) = decode j := by
  obtain ⟨j,hj⟩ := visible i k b a
  have eq : update (decode i) k a b = (fun q => bits (plain j) q = true) := by
    funext q
    apply propext
    unfold update decode
    rw [joinedBits]
    exact hj q
  rw [eq]
  exact folded j

theorem prefixMasks {m : ℕ} (w : Word m) (o : Fin (m+1) → Fin 4) (b : Fin m → Bool) :
    ∃ j, fold (reach w o b) = decode j := by
  induction m with
  | zero =>
    rw [reachZero]
    obtain ⟨j,hj⟩ := initial (o 0)
    have eq : (fun q => label q = o 0) = (fun q => bits (plain j) q = true) :=
      funext fun q => propext (hj q)
    rw [eq]
    exact folded j
  | succ m ih =>
    obtain ⟨i,hi⟩ := ih (init w) (init o) (init b)
    rw [reachStep, ← foldUpdate,hi]
    exact closedMasks _ _ _ _

theorem pairMasks {m : ℕ} {w v : Word m} {r s : Sub} (h : compareWords w v r s) :
    ∃ i j, r = decode i ∧ s = decode j ∧ (inhabited r ∨ inhabited s) := by
  obtain ⟨_,_,⟨o,b,rfl,rfl⟩,hl,rfl,rfl⟩ := h
  obtain ⟨i,hi⟩ := prefixMasks w o b
  obtain ⟨j,hj⟩ := prefixMasks v o b
  exact ⟨i,j,hi,hj,hl.imp (foldInhabited _).mpr (foldInhabited _).mpr⟩

end IntervalCertificates.Pentagons.Automaton

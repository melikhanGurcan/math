import IntervalCertificates.MachinePairs

/- An intermediate state consists of a diagonal comparison and
   the classes occupied by all lexicographically earlier words.
   Lists need not be sorted or duplicate-free. -/
namespace IntervalCertificates.Pentagons.Automaton.Machine
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


def diagonal : Fin 54 → Fin 25 :=
  ![0,1,1,1,0,0,8,8,1,1,0,0,8,8,1,1,0,1,0,0,1,1,1,18,8,8,1,1,0,0,18,8,8,1,1,0,1,0,0,1,1,1,8,1,1,0,0,1,1,0,0,0,1,1]

def occupied : Fin 54 → List (Fin 25) :=
  ![[],[],[2],[3, 5],[6],[6, 7],[],[9],[13, 14],[5, 13, 14],[6, 15],[6, 7, 15],[8, 9, 10, 11],[9, 10, 11],[2, 3, 4, 13, 14],[3, 4, 5, 13, 14],[6, 7, 15, 16],[2, 3, 4, 5, 13, 14],[6, 7, 15, 16, 17],[6, 7, 15, 17],[3, 4, 13],[2, 3, 4, 13],[3, 4, 5, 13],[],[22],[9, 22],[13, 14, 23],[5, 13, 14, 23],[6, 15, 24],[6, 7, 15, 24],[18, 19, 20, 21],[8, 9, 10, 11, 22],[9, 10, 11, 22],[2, 3, 4, 13, 14, 23],[3, 4, 5, 13, 14, 23],[6, 7, 15, 16, 24],[2, 3, 4, 5, 13, 14, 23],[6, 7, 15, 16, 17, 24],[6, 7, 15, 17, 24],[3, 4, 13, 23],[2, 3, 4, 13, 23],[3, 4, 5, 13, 23],[8, 9, 10, 11, 12, 22],[1, 2, 3, 4, 5, 13, 14, 23],[1, 3, 4, 5, 13, 14, 23],[0, 6, 7, 15, 16, 24],[0, 6, 7, 15, 24],[2, 3, 4, 5, 13, 23],[1, 2, 3, 4, 13, 23],[6, 15, 16, 24],[0, 6, 7, 15, 16, 17, 24],[0, 6, 7, 15, 17, 24],[1, 2, 3, 4, 5, 13, 23],[1, 3, 4, 5, 13, 23]]

def reduce : Fin 54 → Fin 10 :=
  ![0,1,2,3,4,4,5,2,3,3,4,4,6,2,7,3,8,7,2,2,8,2,3,9,2,2,3,3,4,4,6,6,2,7,3,8,7,2,2,8,2,3,6,6,6,6,6,7,6,8,6,6,6,6]

def shift (d : Fin 54) (x : Fin 7) : Fin 54 :=
  ⟨(((![347943477377,766804783558,773349495564,1325286347597,773469066580,773469066580,2023389500951,2031024998366,2651681327136,2651681327136,2031144569383,2031144569383,3210163955678,2031024998366,2651681327071,2651681327136,2031146142248,2651681327071,2031146142768,2031146142768,2031024998432,2031024998367,2651681327136,2092108977687,2046057383902,2031024998366,2651681327136,2651681327136,2031144569383,2031144569383,2110652327902,3210163955678,2031024998366,2651681327071,2651681327136,2031146142248,2651681327071,2031146142768,2031146142768,2031024998432,2031024998367,2651681327136,3559113271262,3559113271263,3559113271263,3210317351984,3210317614128,2651681327071,3210163955679,2031146142248,3210317351984,3210317351984,3559113271263,3559113271263] : Fin 54 → ℕ) d >>> (6 * x.val)) % 64) % 54, by omega⟩

def runLetter (d : Fin 54) (x : Fin 7) : List (Fin 25) :=
  ((List.finRange 7).filter (fun y => y < x)).map (advancePair (diagonal d) x) ++
    (occupied d).flatMap (fun q => (List.finRange 7).map (advancePair q x))

def flags (s : List (Fin 25)) : ℕ :=
  s.foldr (fun i acc => 2^i.val ||| acc) 0

private theorem consFlags (i : Fin 25) (s : List (Fin 25)) :
    flags (i :: s) = 2^i.val ||| flags s := rfl

theorem memFlags (s : List (Fin 25)) (i : Fin 25) :
    (flags s).testBit i.val = true ↔ i ∈ s := by
  induction s with
  | nil => simp [flags]
  | cons a s ih =>
    simp only [consFlags,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,ih,List.mem_cons,Fin.val_inj]
    rw [eq_comm (a := a)]

def score (d : Fin 54) : ℕ :=
  if (occupied d).all (fun q => (pairSig q).testBit 0) then 1 else 0

theorem scoreCheck : ∀ d, score d = Language.accepting (reduce d) := by decide +kernel

theorem moveCheck : ∀ (d : Fin 54) (x : Fin 7),
    advancePair (diagonal d) x x = diagonal (shift d x) ∧
    flags (runLetter d x) = flags (occupied (shift d x)) ∧
    reduce (shift d x) = Language.transition (reduce d) x := by decide +kernel

theorem occupiedShift (d : Fin 54) (x : Fin 7) (i : Fin 25) :
    i ∈ occupied (shift d x) ↔ (∃ y, y < x ∧ advancePair (diagonal d) x y = i) ∨
      ∃ q, q ∈ occupied d ∧ ∃ y, advancePair q x y = i := by
  rw [← memFlags,← (moveCheck d x).2.1,memFlags]
  simp [runLetter]

end IntervalCertificates.Pentagons.Automaton.Machine

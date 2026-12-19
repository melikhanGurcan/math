import IntervalCertificates.MachineMask

/- A square tile lets the kernel verify an entire inverse-image equation
   with one equality of naturals. Row z selects the input bit p(z).
   Only the selected coordinates matter. -/
namespace IntervalCertificates.Pentagons.Automaton.Machine

def tile (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n acc => acc ||| ((f n % 2^58) <<< (58*n)))

private theorem tileNext (f : ℕ → ℕ) (n : ℕ) :
    tile f (n+1) = tile f n ||| ((f n % 2^58) <<< (58*n)) := rfl

theorem tileBit (f : ℕ → ℕ) (n i j : ℕ) (hj : j < 58) :
    (tile f n).testBit (58*i+j) = (decide (i<n) && (f i).testBit j) := by
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [tileNext,Nat.testBit_or,ih,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    rcases lt_trichotomy i n with h | rfl | h
    · simp [show ¬(58*i+j ≥ 58*n) by omega,h,h.trans (Nat.lt_succ_self n)]
    · simp [show 58*i+j - 58*i = j by omega,hj]
    · simp [show ¬(58*i+j - 58*n < 58) by omega,show ¬(i<n) by omega,show ¬(i<n+1) by omega]

def rows (x : ℕ) := tile (fun _ => x) 58
def cols (x : ℕ) := tile (fun j => if x.testBit j then 2^58-1 else 0) 58
def pointer (p : Fin 58 → Fin 58) := tile (fun j => 2^(p ⟨j%58, by omega⟩).val) 58

theorem rowsBit (x : ℕ) (z j : Fin 58) :
    (rows x).testBit (58*z.val+j.val) = x.testBit j.val := by
  rw [rows,tileBit _ _ _ _ j.isLt]
  simp [z.isLt]

theorem colsBit (x : ℕ) (z j : Fin 58) :
    (cols x).testBit (58*z.val+j.val) = x.testBit z.val := by
  rw [cols,tileBit _ _ _ _ j.isLt]
  by_cases h : x.testBit z.val
  · rw [if_pos h, Nat.testBit_two_pow_sub_one]; simp [z.isLt,j.isLt,h]
  · simp [h]

theorem pointerBit (p : Fin 58 → Fin 58) (z : Fin 58) :
    (pointer p).testBit (58*z.val+(p z).val) = true := by
  rw [pointer,tileBit _ _ _ _ (p z).isLt]
  simp [z.isLt,Nat.mod_eq_of_lt z.isLt]

theorem selectedBits {p : Fin 58 → Fin 58} {x y : ℕ}
    (h : rows x &&& pointer p = y &&& pointer p) (z : Fin 58) :
    x.testBit (p z).val = y.testBit (58*z.val+(p z).val) := by
  have e := congrArg (fun n : ℕ => n.testBit (58*z.val+(p z).val)) h
  simpa only [Nat.testBit_and,rowsBit,pointerBit,Bool.and_true] using e

def combine (f : Fin 4 → Bool → ℕ) : ℕ :=
  f 0 false ||| f 1 false ||| f 2 false ||| f 3 false |||
  f 0 true ||| f 1 true ||| f 2 true ||| f 3 true

theorem combinedBit (f : Fin 4 → Bool → ℕ) (z j : Fin 58) :
    (combine (fun a b => cols (f a b))).testBit (58*z.val+j.val) = true ↔
      ∃ a b, (f a b).testBit z.val = true := by
  simp only [combine,Nat.testBit_or,colsBit,Bool.or_eq_true]
  constructor
  · rintro (((((((h|h)|h)|h)|h)|h)|h)|h)
    · exact ⟨0,false,h⟩
    · exact ⟨1,false,h⟩
    · exact ⟨2,false,h⟩
    · exact ⟨3,false,h⟩
    · exact ⟨0,true,h⟩
    · exact ⟨1,true,h⟩
    · exact ⟨2,true,h⟩
    · exact ⟨3,true,h⟩
  · rintro ⟨a,b,h⟩
    fin_cases a <;> cases b <;> simp_all

end IntervalCertificates.Pentagons.Automaton.Machine

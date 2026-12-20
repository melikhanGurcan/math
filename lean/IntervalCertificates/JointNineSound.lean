import IntervalCertificates.JointNine

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Third
open FiniteMasks

variable {a : Table} {z : Bool} {u : Key} {n : ℕ}

theorem signed_ok (pos : 0 < a.n) (h : exactLayer z 7 a) (b : Bool) (i : ℕ) :
    accepts z (if b then 9 else 8) (readKey (signed a b i)).1 (readKey (signed a b i)).2 := by
  have r : reached z 7 (decode (unpack a (i / 49 % a.n))) :=
    (h _).mpr ⟨_,Nat.mod_lt _ pos,rfl⟩
  have one : reached z 8 (decode (rise (unpack a (i / 49 % a.n)) (digit (i/7)))) := by
    rw [rise_eq,step_eq]
    exact (reached_step ..).mpr ⟨_,_,r,rfl⟩
  cases b
  · exact ⟨_,one,output_iff.mp rfl⟩
  have two : reached z 9 (decode (rise (rise (unpack a (i / 49 % a.n))
      (digit (i/7))) (digit i))) := by
    rw [rise_eq,step_eq]
    exact (reached_step ..).mpr ⟨_,_,one,rfl⟩
  exact ⟨_,two,output_iff.mp rfl⟩

theorem found {b : Bool} {w : List ℕ} (h : exactLayer z 7 a) (pos : 0 < a.n)
    (e : u ∈ outputs a b w) :
    accepts z (if b then 9 else 8) (readKey u).1 (readKey u).2 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
  exact signed_ok pos h b i

theorem realize9 (z : Bool) (e : u ∈ nine) :
    accepts z 9 (readKey u).1 (readKey u).2 := by
  cases z
  · rw [← positive9.1] at e
    exact found a7_exact (by decide) e
  · rw [← positive9.2] at e
    exact found b7_exact (by decide) e

theorem realize8 (z : Bool) (e : u ∈ eight) :
    accepts z 8 (readKey u).1 (readKey u).2 := by
  cases z
  · rw [← positive8.1] at e
    exact found a7_exact (by decide) e
  · rw [← positive8.2] at e
    exact found b7_exact (by decide) e

theorem index_ok {s : FilterId} {w : ℕ}
    (checks : atAll 2317 (checkFilter a7 b7 s w) = true)
    {x : Record} (r : reached true 7 x) (cap : bound s x 7) :
    ∃ i, i < 2317 ∧ field w 12 i < 1351 ∧
      agree s x (decode (a7.row (field w 12 i))) := by
  obtain ⟨i,l,rfl⟩ := (b7_exact _).mp r
  have f := all_ok _ _ checks i l
  unfold checkFilter at f
  dsimp only at f
  split at f
  · rename_i h
    exact ⟨i,l,h,liveEq_ok f⟩
  obtain ⟨a',b',bad⟩ := of_decide_eq_true f
  have t := cap _ a' b'
  exfalso
  apply Nat.not_lt.mpr bad
  apply pow_bound
  intro c q
  have := t c q
  omega

theorem acceptCapped {p : Target} (h : accepts true 9 p.1 p.2)
    (c : capped 3 p) :
    ∃ x d e, reached true 7 x ∧ bound (prev d (prev e 2)) x 7 ∧
    out (advance (advance x d) e) p.1 p.2 := by
  obtain ⟨y,h,t⟩ := h
  obtain ⟨a,e,r,rfl⟩ := (reached_step true 8 _).mp h
  obtain ⟨x,d,r7,rfl⟩ := (reached_step true 7 _).mp r
  exact ⟨x,d,e,r7,creditFilter [d,e] (k:=3) (r:=7) (x:=x) rfl t c,t⟩

theorem inList {i : ℕ} {d e : Letter}
    (h : out (advance (advance (decode (a7.row i)) d) e) (readKey u).1 (readKey u).2)
    (c : capped 3 (readKey u)) (ok : inside (last a7 i d.val e.val) nine = true) :
    u ∈ nine := by
  have same : last a7 i d.val e.val = u := by
    unfold last
    simp only [if_pos d.isLt,if_pos e.isLt,idx_val]
    apply read_inj
    apply output_iff.mpr
    rwa [step_eq,step_eq]
  rw [same,inside,Bool.or_eq_true] at ok
  rcases ok with bad | yes
  · exact False.elim ((Nat.not_le_of_lt (Small.cap_iff.mp c)) (of_decide_eq_true bad))
  exact of_decide_eq_true yes

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Third

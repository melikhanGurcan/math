import IntervalCertificates.JointNineSound
import IntervalCertificates.JointNineCover

namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Third
open FiniteMasks

variable {u : Key} {x : Record} {s : FilterId} {p : Target} {d e : Letter}

theorem filtered {w bits : ℕ}
    (live : atAll 2317 (checkFilter a7 b7 s w) = true)
    (cover : atAll 2317 (listed w bits) = true)
    (testedAll : atAll 1351 (tested s bits) = true)
    (r : reached true 7 x) (credit : bound s x 7) (tag : prev d (prev e 2) = s)
    (h : out (advance (advance x d) e) (readKey u).1 (readKey u).2)
    (c : capped 3 (readKey u)) : u ∈ nine := by
  obtain ⟨i,hi,j,agree⟩ := index_ok live r credit
  have covered := all_ok _ _ cover i hi
  rw [listed,Bool.or_eq_true] at covered
  have yes := covered.resolve_left (fun t => j.not_ge (of_decide_eq_true t))
  have pass := all_ok _ _ testedAll _ j
  rw [tested,yes,Bool.or_eq_true] at pass
  have one := all_ok _ _ (pass.resolve_left (by decide)) d.val d.isLt
  have two := all_ok _ _ one e.val e.isLt
  dsimp only at two
  rw [idx_val,idx_val,tag,Bool.or_eq_true] at two
  have insideNow := two.resolve_left (fun t => (of_decide_eq_true t) rfl)
  rw [← tag] at agree
  have along := shift (d:=e) (s:=2) (shift (d:=d) agree)
  exact inList (i:=field w 12 i) (d:=d) (e:=e) (same along h) c insideNow

theorem upper (c : capped 3 (readKey u))
    (h : accepts true 9 (readKey u).1 (readKey u).2) : u ∈ nine := by
  obtain ⟨x,d,e,r,b,o⟩ := acceptCapped (p:=readKey u) h c
  have cases' : ∀ d e, prev d (prev e 2) = 1 ∨ prev d (prev e 2) = 2 ∨
      prev d (prev e 2) = 3 ∨ prev d (prev e 2) = 4 := by decide +kernel
  rcases cases' d e with t | t | t | t <;> rw [t] at b
  · exact filtered live1 cover1 test1 r b t o c
  · exact filtered live2 cover2 test2 r b t o c
  · exact filtered live3 cover3 test3 r b t o c
  · exact filtered live4 cover4 test4 r b t o c

theorem key_fixed : u ∈ nine ↔
    capped 3 (readKey u) ∧ accepts true 9 (readKey u).1 (readKey u).2 :=
  ⟨fun h => ⟨Small.cap_iff.mpr (caps.1 u h),realize9 true h⟩,fun h => upper h.1 h.2⟩

theorem key_for (k : ℕ) (v : Key) :
    v ∈ keys k ↔ capped k (readKey v) ∧ accepts true (3*k) (readKey v).1 (readKey v).2 := by
  rw [← key_iff]
  constructor
  · exact fun h => ⟨v,h,rfl⟩
  rintro ⟨w,h,t⟩
  exact read_inj t ▸ h

theorem exact_keys : keys 3 = nine.toFinset := by
  apply Finset.ext
  intro v
  rw [List.mem_toFinset,key_fixed]
  exact key_for 3 v

theorem key_free : u ∈ nine ↔
    capped 3 (readKey u) ∧ accepts false 9 (readKey u).1 (readKey u).2 := by
  rw [key_fixed]
  apply and_congr_right
  intro c
  exact (bridgeVerified true 9 _ _).trans ((stableVerified (k:=3) (m:=9)
    (by decide) (by decide) c).symm.trans (realIff bridgeVerified).symm)

theorem counts : (recurring 3).card = 36 ∧ (spectrum 3).card = 40 ∧
    (Small.catalogue 3).card = 40 := by
  have same : Small.catalogue 3 = spectrum 3 := by
    ext p
    exact Small.all_lengths.trans (mem_spectrum (by decide)).symm
  rw [same,count_recurring,count_spectrum (by decide : 2 ≤ 3),exact_keys,distinct.1]
  decide

theorem length_bound {z : Bool} {m : ℕ} (h : reached z m x) (i : Index) (t : ℕ) :
    x i t → t ≤ m := by
  induction m generalizing x i t with
  | zero =>
    obtain ⟨w,hw,rfl⟩ := h
    have := List.length_eq_zero_iff.mp hw
    subst w
    exact fun b => b.2.2.le
  | succ m ih =>
    obtain ⟨x,d,old,rfl⟩ := (reached_step ..).mp h
    rintro (⟨_,rfl⟩ | ⟨j,b,c,_,hc,rfl⟩)
    · omega
    have aux := ih old j c hc
    have small : b.toNat ≤ 1 := by cases b <;> decide
    exact Nat.add_le_add aux small

theorem extra (z : Bool) (h : accepts z 8 (readKey u).1 (readKey u).2) :
    accepts z 9 (readKey u).1 (readKey u).2 := by
  cases z
  · exact lengthen extensionVerified (by decide) h
  obtain ⟨x,⟨w,hw,rfl⟩,o⟩ := h
  have e : advance (initial true) 0 = initial true := by
    have m : ∀ i, (codes 0 i).testBit 1 = false := by decide +kernel
    funext i t
    simp [initial,advance,m]
  exact ⟨_,⟨0::w,by simp [hw],by rw [List.foldl_cons,e]⟩,o⟩

theorem eight_iff (z : Bool) : u ∈ eight ↔
    capped 3 (readKey u) ∧ accepts z 8 (readKey u).1 (readKey u).2 := by
  refine ⟨fun h => ⟨Small.cap_iff.mpr (caps.2 u h),realize8 z h⟩,?_⟩
  rintro ⟨c,t⟩
  have h : u ∈ nine := by
    have v := extra z t
    cases z
    · exact key_free.mpr ⟨c,v⟩
    exact key_fixed.mpr ⟨c,v⟩
  have e : nine = eight ++ [(1022,14)] := by decide +kernel
  rw [e,List.mem_append,List.mem_singleton] at h
  rcases h with h | rfl
  · exact h
  obtain ⟨x,h,o⟩ := t
  obtain ⟨i,_,_,hi⟩ := (o.1 9).mp (show (1022:ℕ).testBit 9 = true by decide +kernel)
  have := length_bound h i 9 hi
  omega

end IntervalCertificates.Pentagons.Projection.Joint.Growth.Counting.Third

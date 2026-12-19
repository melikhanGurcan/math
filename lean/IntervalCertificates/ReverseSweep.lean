import IntervalCertificates.OpeningStep
import IntervalCertificates.ReverseCosts

/- A shortest path is described by six relative lower bounds and a
   common additive cost. The last state need only retain one witness. -/
namespace IntervalCertificates.Pentagons.Projection
open Automaton
variable {m : ℕ} {w : Fin m → Fin 7} {q : Fin 16} {c : ℕ}

structure Summary (w : Fin m → Fin 7) (q : Fin 16) (c : ℕ) : Prop where
  lower : ∀ i n, route w i n → offset q i < 3 ∧ c + offset q i ≤ n
  reach : ∀ i, cert q i → route w i (c + offset q i)

theorem emptySummary (w : Fin 0 → Fin 7) : Summary w 1 0 := by
  constructor
  · intro i n h
    obtain ⟨hi,rfl⟩ := (zeroRoute w i n).mp h
    exact ⟨(terminal i).1.mpr hi, by simp [(terminal i).2 hi]⟩
  · intro i h
    have hi := (terminal i).1.mp h.1
    exact (zeroRoute _ _ _).mpr ⟨hi,by simp [(terminal i).2 hi]⟩

def Least (P : ℕ → Prop) (c : ℕ) : Prop :=
  P c ∧ ∀ k, P k → c ≤ k

theorem Summary.least (h : Summary w q c) :
    Least (fun k => ∃ i, route w i k) c := by
  obtain ⟨i,hi,z⟩ := basePoint q
  have r := h.reach i hi
  rw [z, Nat.add_zero] at r
  refine ⟨⟨i,r⟩,?_⟩
  rintro k ⟨j,hj⟩
  exact le_trans (Nat.le_add_right ..) (h.lower j k hj).2

theorem update {u : Fin (m+1) → Fin 7}
    (h : Summary (fun i : Fin m => u i.succ) q c) (v : valid q (u 0)) :
    Summary u (go q (u 0)) (c + fee q) := by
  constructor
  · intro i n e
    obtain ⟨j,b,k,hb,hj,rfl⟩ := (openRoute u i n).mp e
    obtain ⟨s,f⟩ := h.lower j k hj
    obtain ⟨_,d,r⟩ := lowerStep q _ _ _ _ hb s
    exact ⟨d,by omega⟩
  · intro i e
    obtain ⟨j,b,hb,hj,r⟩ := attainStep q _ _ v e
    exact (openRoute u i _).mpr ⟨j,b,_,hb,h.reach j hj,by omega⟩

theorem extend (h : Summary w q c) {a : Fin 7} (v : valid q a) :
    Summary (Fin.cons a w) (go q a) (c + fee q) := by
  apply update
  · simpa only [Fin.cons_succ] using h
  · exact v

theorem chooseMax (v : Fin 16 → ℕ) (q : Fin 16) :
    ∃ a, valid q a ∧ v (go q a) + fee q = advance v q := by
  have z := (advanceLe v q _).mp le_rfl
  by_cases h : advance v q = 0
  · have t : valid q 6 := Or.inr (by decide)
    exact ⟨6, t, le_antisymm (z _ t) (h ▸ Nat.zero_le _)⟩
  by_contra no
  have u : advance v q ≤ advance v q - 1 := by
    apply (advanceLe ..).mpr
    intro a ha
    have ne : v (go q a) + fee q ≠ advance v q := fun e => no ⟨a,ha,e⟩
    have := z a ha
    omega
  omega

/-- The invariant quantifies over all as yet unprocessed prefix lengths. -/
theorem potential (w : Fin m → Fin 7) (i : Fin 6) (k : ℕ) (e : route w i k) :
    ∃ q c, Summary w q c ∧ ∀ n, c + values n q ≤ values (m+n) 1 := by
  induction m generalizing i k with
  | zero => exact ⟨1,0,emptySummary w,fun n => by simp⟩
  | succ m ih =>
    obtain ⟨j,b,d,t,f,_⟩ := (openRoute w i k).mp e
    obtain ⟨q,c,h,y⟩ := ih _ j d f
    have v := (lowerStep q _ _ _ _ t (h.lower j d f).1).1
    refine ⟨_,_,update h v,fun n => ?_⟩
    have hle := (advanceLe (values n) q _).mp le_rfl (w 0) v
    have hh := y (n+1)
    rw [next, show m + (n+1) = m+1+n by omega] at hh
    omega

theorem prolong (h : Summary w q c) (n : ℕ) :
    ∃ (u : Fin (m+n) → Fin 7) (r : Fin 16), Summary u r (c + values n q) := by
  induction n generalizing m q c with
  | zero => exact ⟨w,q,h⟩
  | succ n ih =>
    obtain ⟨a,v,e⟩ := chooseMax (values n) q
    obtain ⟨u,r,d⟩ := ih (extend h v)
    rw [next, ← e, show c+(values n (go q a)+fee q) = c+fee q+values n (go q a) by omega,
      show m + (n + 1) = (m+1)+n by omega]
    exact ⟨u,r,d⟩

theorem sharpPathBound (m : ℕ) :
    (∀ w : Fin m → Fin 7, (∃ i k, route w i k) →
      ∃ c, Least (fun k => ∃ i, route w i k) c ∧ c ≤ values m 1) ∧
    (∃ w : Fin m → Fin 7, Least (fun k => ∃ i, route w i k) (values m 1)) := by
  constructor
  · rintro w ⟨i,k,e⟩
    obtain ⟨q,c,h,y⟩ := potential w i k e
    exact ⟨c,h.least,le_trans (Nat.le_add_right ..) (y 0)⟩
  · have h := prolong (emptySummary Fin.elim0) m
    rw [zero_add, zero_add] at h
    obtain ⟨w,_,hw⟩ := h
    exact ⟨w,hw.least⟩

end IntervalCertificates.Pentagons.Projection

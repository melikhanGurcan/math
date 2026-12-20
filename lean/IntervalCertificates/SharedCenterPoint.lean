import IntervalCertificates.SharedCenter

namespace IntervalCertificates.Acoustic.Hidden.Residual.Shared.Point

/-- Columns are distinct times. Zero columns may be included. -/
def histogram (s : List ℕ) (n w : ℕ) :=
  s.sum = n ∧ (∀ x ∈ s, x ≤ w) ∧ w ∈ s

def possible (n w x : ℕ) := x ≤ w ∧ (x = w ∨ x ≤ n - w)

theorem atColumn {s : List ℕ} {n w x : ℕ} (good : histogram s n w)
    (hx : x ∈ s) : possible n w x := by
  obtain ⟨eq,le,has⟩ := good
  refine ⟨le x hx,?_⟩
  by_cases e : x = w
  · exact Or.inl e
  right
  have pair (l : List ℕ) (u : x ∈ l) (v : w ∈ l) : x + w ≤ l.sum := by
    induction l with
    | nil => simp at u
    | cons z zs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp u with xx|xx
      · rcases List.mem_cons.mp v with ww|ww
        · exact (e (xx.trans ww.symm)).elim
        have ge : w ≤ zs.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) w ww
        omega
      rcases List.mem_cons.mp v with ww|ww
      · have ge : x ≤ zs.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) x xx
        omega
      have h := ih xx ww
      omega
  have := pair s hx has
  omega

theorem realize {n w x : ℕ} (fit : w ≤ n) (nz : 0 < n → 0 < w) (ok : possible n w x) :
    ∃ l, histogram (x :: l) n w := by
  have ones (i : ℕ) : (List.replicate i 1 : List ℕ).sum = i := by
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,ih,Nat.add_comm]
  have small (i : ℕ) (hi : i ≤ n) (z : ℕ) (hz : z ∈ List.replicate i 1) : z ≤ w := by
    obtain ⟨pos,rfl⟩ := List.mem_replicate.mp hz
    exact nz (by omega)
  obtain ⟨le,e|e⟩ := ok
  · refine ⟨List.replicate (n-x) 1,?_,?_,List.mem_cons.mpr (Or.inl e.symm)⟩
    · rw [List.sum_cons,ones];omega
    intro z hz
    rcases List.mem_cons.mp hz with h|h
    · omega
    exact small _ (by omega) _ h
  refine ⟨w :: List.replicate (n-x-w) 1,?_,?_,by simp⟩
  · rw [List.sum_cons,List.sum_cons,ones];omega
  intro z hz
  rcases List.mem_cons.mp hz with h|h
  · omega
  rcases List.mem_cons.mp h with u|u
  · omega
  exact small _ (by omega) _ u

def attainable (n m a b c : ℕ) :=
  ∃ s : List (ℕ × ℕ), histogram (s.map Prod.fst) n a ∧
    histogram (s.map Prod.snd) m b ∧
    (∀ z ∈ s, z.1 + z.2 ≤ c) ∧ ∃ z ∈ s, z.1 + z.2 = c

theorem paired {n m a b c : ℕ} (fit : a ≤ n) (fit' : b ≤ m)
    (nz : 0 < n → 0 < a) (nz' : 0 < m → 0 < b) :
    attainable n m a b c ↔ a ≤ c ∧ b ≤ c ∧
    ∃ x y, possible n a x ∧ possible m b y ∧ x+y = c := by
  constructor
  · rintro ⟨s,h,g,le,z,hz,e⟩
    obtain ⟨u,hu,eu⟩ := List.mem_map.mp h.2.2
    obtain ⟨v,hv,ev⟩ := List.mem_map.mp g.2.2
    have := le u hu
    have := le v hv
    exact ⟨by omega,by omega,z.1,z.2,atColumn h (List.mem_map_of_mem hz),
      atColumn g (List.mem_map_of_mem hz),e⟩
  rintro ⟨ha,hb,x,y,hx,hy,eq⟩
  obtain ⟨l,hs⟩ := realize fit nz hx
  obtain ⟨r,gs⟩ := realize fit' nz' hy
  let s := (x,y) :: (l.map fun i => (i,0)) ++ (r.map fun j => (0,j))
  have zeros (u : List ℕ) : (u.map fun _ => (0 : ℕ)).sum = 0 := by
    simp
  have left : s.map Prod.fst = x :: (l ++ r.map (fun _ => 0)) := by
    simp [s,Function.comp_def]
  have right : s.map Prod.snd = y :: ((l.map fun _ => 0) ++ r) := by
    simp [s,Function.comp_def]
  have lsub : ∀ z ∈ l, z ≤ a := fun z hz => hs.2.1 z (by simp [hz])
  have rsub : ∀ z ∈ r, z ≤ b := fun z hz => gs.2.1 z (by simp [hz])
  refine ⟨s,?_,?_,?_,(x,y),by simp [s],eq⟩
  · rw [left]
    refine ⟨?_,?_,?_⟩
    · simpa [zeros] using hs.1
    · intro z hz
      simp only [List.mem_cons,List.mem_append,List.mem_map] at hz
      rcases hz with h|h|⟨i,_,h⟩
      · exact h ▸ hx.1
      · exact lsub _ h
      omega
    have h := hs.2.2
    simp only [List.mem_cons,List.mem_append] at h ⊢
    exact h.imp_right Or.inl
  · rw [right]
    refine ⟨?_,?_,?_⟩
    · simpa [zeros] using gs.1
    · intro z hz
      simp only [List.mem_cons,List.mem_append,List.mem_map] at hz
      rcases hz with h|⟨i,_,h⟩|h
      · exact h ▸ hy.1
      · omega
      exact rsub _ h
    have h := gs.2.2
    simp only [List.mem_cons,List.mem_append] at h ⊢
    exact h.imp_right Or.inr
  intro z hz
  simp only [s,List.cons_append,List.mem_cons,List.mem_append,List.mem_map] at hz
  rcases hz with rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact eq.le
  · exact (Nat.add_zero i).le.trans ((lsub i hi).trans ha)
  exact (Nat.zero_add i).le.trans ((rsub i hi).trans hb)

theorem onePoint {n m a b c : ℕ} (fit : a ≤ n) (fit' : b ≤ m) (ord : a ≤ b)
    (nz : 0 < n → 0 < a) (nz' : 0 < m → 0 < b) :
    attainable n m a b c ↔
      c = a+b ∨ (b ≤ c ∧ c ≤ max (b + min a (n-a)) (a + min b (m-b))) := by
  rw [paired fit fit' nz nz']
  unfold possible
  constructor
  · rintro ⟨_,_,x,y,h,g,e⟩
    omega
  rintro (e|⟨lo,hi⟩)
  · exact ⟨by omega,by omega,a,b,by omega⟩
  refine ⟨by omega,lo,?_⟩
  by_cases u : c ≤ b + min a (n-a)
  · exact ⟨c-b,b,by omega⟩
  exact ⟨a,c-a,by omega⟩

end IntervalCertificates.Acoustic.Hidden.Residual.Shared.Point

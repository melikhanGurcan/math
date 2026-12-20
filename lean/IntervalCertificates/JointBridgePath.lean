import IntervalCertificates.JointTracePath
import IntervalCertificates.JointReduction

/- Exact quotient correspondence at every length, without truncating
   the count spectra. The proof treats both start modes uniformly. -/
namespace IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace
noncomputable section
open Automaton
variable {m n : ℕ} {w : Automaton.Word m} {z : Bool} {P Q : Counts}

/-- Keep each coordinate as a predicate, not a truncated count mask. -/
def packed (w : Automaton.Word m) (z : Bool) : Record :=
  fun j n => ∃ i, live w z i n ∧ tagged i j

theorem absentCount : live w z 0 n ↔ n = 0 := by
  induction m generalizing n with
  | zero =>
    rw [liveZero]
    exact ⟨And.right,fun e => ⟨⟨0,fun _ => rfl,rfl⟩,e⟩⟩
  | succ m ih =>
    rw [← snocInit w,liveSnoc]
    constructor
    · rintro ⟨j,b,k,v,h,e,g,f⟩
      obtain ⟨rfl,rfl⟩ := (absentNext _ _ _ _ e).mp g
      rw [f,ih.mp h]
      rfl
    · intro e
      exact ⟨0,false,0,0,ih.mpr rfl,absentLoop _,
        (absentNext _ _ _ _ (absentLoop _)).mpr ⟨rfl,rfl⟩,e⟩

theorem packedZero (w : Automaton.Word 0) : packed w z = initial z := by
  funext j n
  apply propext
  constructor
  · rintro ⟨i,h,t⟩
    obtain ⟨⟨v,e,rfl⟩,rfl⟩ := (liveZero w).mp h
    exact ⟨((startRefinement z j).mp ⟨v,e,t⟩).1,
      ((startRefinement z j).mp ⟨v,e,t⟩).2,rfl⟩
  · rintro ⟨e,s,rfl⟩
    obtain ⟨v,f,t⟩ := (startRefinement z j).mpr ⟨e,s⟩
    exact ⟨_,(liveZero w).mpr ⟨⟨v,f,rfl⟩,rfl⟩,t⟩

theorem packedSnoc (d : Letter) : packed (snoc w d) z = Growth.advance (packed w z) d := by
  funext j n
  apply propext
  constructor
  · rintro ⟨i,h,t⟩
    obtain ⟨l,b,k,v,f,e,rfl,rfl⟩ := (liveSnoc d).mp h
    rcases (tagNext l d b j).mp ⟨v,e,t⟩ with ⟨rfl,g,rfl⟩|⟨u,r,s⟩
    · exact Or.inl ⟨g,by rw [absentCount.mp f];rfl⟩
    · exact Or.inr ⟨u,b,k,s,⟨l,f,r⟩,rfl⟩
  · rintro (⟨g,rfl⟩|⟨u,b,k,s,⟨l,f,r⟩,rfl⟩)
    · obtain ⟨v,e,t⟩ := (tagNext 0 d true j).mpr (Or.inl ⟨rfl,g,rfl⟩)
      exact ⟨_,(liveSnoc d).mpr ⟨0,true,0,v,absentCount.mpr rfl,e,rfl,rfl⟩,t⟩
    · obtain ⟨v,e,t⟩ := (tagNext l d b j).mpr (Or.inr ⟨u,r,s⟩)
      exact ⟨_,(liveSnoc d).mpr ⟨l,b,k,v,f,e,rfl,rfl⟩,t⟩

theorem outputs : out (packed w z) P Q ↔ Fits w z P Q := by
  have a : ∀ c, spectrum w z false c ↔
      ∃ j, j.val < 4 ∧ available 2 j ∧ packed w z j c := by
    intro c
    rw [allLive]
    constructor
    · rintro ⟨i,h,e⟩
      obtain ⟨j,g,f,t⟩ := (allOutput i).mp e
      exact ⟨j,g,f,i,h,t⟩
    · rintro ⟨j,g,f,i,h,t⟩
      exact ⟨i,h,(allOutput i).mpr ⟨j,g,f,t⟩⟩
  have b : ∀ c, spectrum w z true c ↔
      ∃ j, 4 ≤ j.val ∧ available 2 j ∧ packed w z j c := by
    intro c
    rw [minimalLive]
    constructor
    · rintro ⟨i,h,e⟩
      obtain ⟨j,g,f,t⟩ := (minimalOutput i).mp e
      exact ⟨j,g,f,i,h,t⟩
    · rintro ⟨j,g,f,i,h,t⟩
      exact ⟨i,h,(minimalOutput i).mpr ⟨j,g,f,t⟩⟩
  constructor
  · rintro ⟨f,g⟩
    exact ⟨funext fun c => propext ((a c).trans (f c).symm),
       funext fun c => propext ((b c).trans (g c).symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨a,b⟩

theorem packedReached (w : Automaton.Word m) : reached z m (packed w z) := by
  induction m with
  | zero => exact ⟨[],rfl,(packedZero w).symm⟩
  | succ m ih =>
    obtain ⟨u,f,g⟩ := ih (init w)
    refine ⟨u ++ [w (Fin.last m)],by simp [f],?_⟩
    rw [List.foldl_append,g,List.foldl_cons,List.foldl_nil,← packedSnoc,snocInit]

theorem everyList (u : List Letter) (z : Bool) :
    ∃ w : Automaton.Word u.length, packed w z = u.foldl Growth.advance (initial z) := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨Fin.elim0,packedZero _⟩
  | append_singleton u d ih =>
    obtain ⟨w,e⟩ := ih
    rw [List.length_append,List.length_singleton]
    exact ⟨snoc w d,by rw [packedSnoc,e,List.foldl_append];rfl⟩

end
end IntervalCertificates.Pentagons.Projection.Joint.Growth.Trace

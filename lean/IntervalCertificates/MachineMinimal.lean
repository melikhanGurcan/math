import IntervalCertificates.MachineRefinement

/- Access words and distinguishing continuations. Matching only the
   listed experiments already forces a state lower bound. -/
namespace IntervalCertificates.Pentagons.Automaton.Machine
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private theorem sizeBound {n : ℕ} {α β γ : Type} [Fintype γ]
    (access : Fin n → List α) (tests : List (List α)) (observe : List α → β)
    (h : Function.Injective (fun i => tests.map (fun u => observe (access i ++ u))))
    (q : γ) (step : γ → α → γ) (output : γ → β)
    (e : ∀ i, ∀ u ∈ tests, output ((access i ++ u).foldl step q) = observe (access i ++ u)) :
    n ≤ Fintype.card γ := by
  have g : Function.Injective (fun i => (access i).foldl step q) := by
    intro i j eq
    apply h
    apply List.map_congr_left
    intro u hu
    rw [← e i u hu,← e j u hu,List.foldl_append,List.foldl_append]
    exact congrArg (fun t => output (u.foldl step t)) eq
  simpa using Fintype.card_le_of_injective _ g

def pairAnswer (w : List (Fin 7 × Fin 7)) : Bool :=
  ! (pairSig (w.foldl (fun d xy => advancePair d xy.1 xy.2) 0)).testBit 0

def lexicalAnswer (w : List (Fin 7)) : ℕ :=
  Language.accepting (w.foldl Language.transition 0)

def pairAccess : Fin 25 → List (Fin 7 × Fin 7) :=
  ![[],[(0,0)],[(0,1)],[(0,3)],[(0,5)],[(2,3)],[(5,0)],[(5,6)],[(0,0),(0,0)],[(0,0),(0,1)],[(0,0),(0,3)],[(0,0),(0,5)],[(0,0),(2,3)],[(0,0),(3,0)],[(0,0),(3,2)],[(0,0),(5,0)],[(0,1),(5,5)],[(2,3),(5,5)],[(0,0),(0,0),(0,0)],[(0,0),(0,0),(0,1)],[(0,0),(0,0),(0,3)],[(0,0),(0,0),(0,5)],[(0,0),(0,0),(1,0)],[(0,0),(0,0),(3,0)],[(0,0),(0,0),(5,0)]]

def pairTests : List (List (Fin 7 × Fin 7)) :=
  [[(0,0),(0,6),(0,0)],[(0,0),(6,0),(0,0)],[],[(0,0),(0,0)],[(0,0),(0,0),(0,6)],[(0,6),(0,0),(0,0)],[(0,0)],[(6,0),(0,0),(0,0)],[(0,0),(0,0),(6,0)]]

private def pairObs : Fin 25 → List Bool :=
  ![[false,false,true,true,false,false,true,false,false],[false,false,true,true,true,false,true,false,true],[false,false,false,true,true,false,true,false,true],[false,false,false,true,true,false,false,false,true],[false,false,false,false,false,false,false,false,true],[false,false,true,true,true,false,false,false,true],[false,false,false,false,true,false,false,false,false],[false,false,false,false,false,false,false,false,false],[true,true,true,true,true,false,true,false,true],[true,true,false,true,true,false,true,false,true],[false,true,false,true,true,false,false,false,true],[false,true,false,false,false,false,false,false,true],[false,true,true,true,true,false,false,false,true],[true,false,false,true,true,false,false,false,true],[true,false,true,true,true,false,false,false,true],[true,false,false,false,true,false,false,false,false],[false,false,false,true,false,false,false,false,false],[false,false,false,true,false,false,true,false,false],[true,true,true,true,true,true,true,true,true],[true,true,false,true,true,false,true,true,true],[false,true,false,true,true,false,false,true,true],[false,true,false,false,false,false,false,true,true],[true,true,false,true,true,true,true,false,true],[true,false,false,true,true,true,false,false,true],[true,false,false,false,true,true,false,false,false]]

theorem pairLengths :
    (∀ i, (pairAccess i).length ≤ 3) ∧
      pairTests.length = 9 ∧ (pairTests.all fun u => u.length ≤ 3) = true :=
  by decide +kernel

private theorem pairEval :
    ∀ i, pairTests.map (fun u => pairAnswer (pairAccess i ++ u)) = pairObs i :=
  by decide +kernel

private theorem pairUnique :
    ∀ i j, pairObs i = pairObs j → i = j := by decide +kernel

/-- A lower bound from 25 access words and 9 suffixes, each of length at most three. -/
theorem pairMinimal {γ : Type} [Fintype γ]
    (q : γ) (step : γ → (Fin 7 × Fin 7) → γ) (output : γ → Bool)
    (e : ∀ i, ∀ u ∈ pairTests, output ((pairAccess i ++ u).foldl step q) =
      pairAnswer (pairAccess i ++ u)) :
    25 ≤ Fintype.card γ := by
  refine sizeBound pairAccess pairTests pairAnswer ?_ q step output e
  intro i j h
  exact pairUnique i j ((pairEval i).symm.trans (h.trans (pairEval j)))

def lexicalAccess : Fin 10 → List (Fin 7) :=
  ![[],[0],[1],[3],[5],[0,0],[1,0],[1,3],[1,5],[0,0,0]]

def lexicalTests : List (List (Fin 7)) :=
  [[0,0],[0,6],[6,0],[0,0,0],[2],[0,0,6]]

private def lexicalObs : Fin 10 → List ℕ :=
  ![[1,1,1,1,1,1],[1,1,1,1,1,0],[0,0,1,0,1,0],[0,1,0,0,1,0],[1,1,1,0,1,1],[1,0,1,1,1,0],[0,0,0,0,0,0],[0,0,0,0,1,0],[0,1,1,0,1,0],[1,0,0,1,1,0]]

theorem lexicalLengths :
    (∀ i, (lexicalAccess i).length ≤ 3) ∧
      lexicalTests.length = 6 ∧ (lexicalTests.all fun u => u.length ≤ 3) = true :=
  by decide +kernel

private theorem lexicalEval :
    ∀ i, lexicalTests.map (fun u => lexicalAnswer (lexicalAccess i ++ u)) = lexicalObs i :=
  by decide +kernel

private theorem lexicalUnique :
    ∀ i j, lexicalObs i = lexicalObs j → i = j := by decide +kernel

/-- A lower bound from 10 access words and 6 suffixes, each of length at most three. -/
theorem lexicalMinimal {γ : Type} [Fintype γ]
    (q : γ) (step : γ → (Fin 7) → γ) (output : γ → ℕ)
    (e : ∀ i, ∀ u ∈ lexicalTests, output ((lexicalAccess i ++ u).foldl step q) =
      lexicalAnswer (lexicalAccess i ++ u)) :
    10 ≤ Fintype.card γ := by
  refine sizeBound lexicalAccess lexicalTests lexicalAnswer ?_ q step output e
  intro i j h
  exact lexicalUnique i j ((lexicalEval i).symm.trans (h.trans (lexicalEval j)))

end IntervalCertificates.Pentagons.Automaton.Machine

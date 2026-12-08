import FastBFT.SevenF.Agreement
import FastBFT.SevenF.Visibility

/-!
# Safety — `n ≥ 7f+1`

"Given Invariants 1 and 2 are proven, safety follows the same proof as
Theorem `safety`" (`7f+1-upper-bound-proofs.tex`) — this file
is `FastBFT.Safety` verbatim, restated for `FastBFT.SevenF.Protocol`
(the execution algorithm, and hence `ExecutionAxioms`, is unchanged
between the two protocols; only the replica protocol's recovery path
differs). See `FastBFT.Safety`'s module doc comment for the scope
boundary and the paper-text discrepancy this axiomatization sidesteps.
-/

namespace FastBFT.SevenF

variable (P : Protocol)

/-- See `FastBFT.DepEdge`. -/
def DepEdge (id id' : P.Id) : Prop :=
  ∃ x D, Commit P id (x, D) ∧ id' ∈ D

/-- See `FastBFT.DepPath`. -/
def DepPath (id id' : P.Id) : Prop :=
  Relation.TransGen (DepEdge P) id id'

/-- See `FastBFT.ExecutionAxioms`. -/
structure ExecutionAxioms (P : Protocol) : Prop where
  executes_commit :
    ∀ {r id val}, P.executes r id val → Commit P id val
  execBefore_total :
    ∀ {r id id' val val'}, r ∈ P.correct → id ≠ id' →
      P.executes r id val → P.executes r id' val' →
      P.execBefore r id id' ∨ P.execBefore r id' id
  execBefore_asymm :
    ∀ {r id id'}, P.execBefore r id id' → ¬ P.execBefore r id' id
  /-- A replica executes instances in a sequence, so its order is transitive. -/
  execBefore_trans :
    ∀ {r id id' id''}, r ∈ P.correct → P.execBefore r id id' → P.execBefore r id' id'' →
      P.execBefore r id id''
  exec_topological :
    ∀ {id id' : P.Id}, DepPath P id id' → ¬ DepPath P id' id →
      ∀ {r val val'}, r ∈ P.correct →
        P.executes r id val → P.executes r id' val' → P.execBefore r id' id
  exec_rank :
    ∀ {id id' : P.Id}, DepPath P id id' → DepPath P id' id →
      ∀ {r val val'}, r ∈ P.correct →
        P.executes r id val → P.executes r id' val' → (P.execBefore r id id' ↔ id < id')

/-- **Theorem (Safety).** -/
theorem safety (hvrp : VoteRequiresValidPropose P) (hexec : ExecutionAxioms P)
    {id id' : P.Id} {x y : P.Payload} {D D' : Set P.Id}
    (hidne : id ≠ id') (hconf : P.pconflicts x y)
    {r1 r2 : P.Replica} (hr1 : r1 ∈ P.correct) (hr2 : r2 ∈ P.correct)
    (h1x : P.executes r1 id (x, D)) (h1y : P.executes r1 id' (y, D'))
    (h2x : P.executes r2 id (x, D)) (h2y : P.executes r2 id' (y, D')) :
    P.execBefore r1 id id' ↔ P.execBefore r2 id id' := by
  have hc1 : Commit P id (x, D) := hexec.executes_commit h1x
  have hc2 : Commit P id' (y, D') := hexec.executes_commit h1y
  rcases invariant_2 P hvrp hidne hconf hc1 hc2 with h | h
  · have hp' : DepPath P id' id := Relation.TransGen.single ⟨y, D', hc2, h⟩
    by_cases hp : DepPath P id id'
    · have e1 := hexec.exec_rank hp hp' hr1 h1x h1y
      have e2 := hexec.exec_rank hp hp' hr2 h2x h2y
      rw [e1, e2]
    · have e1 : P.execBefore r1 id id' := hexec.exec_topological hp' hp hr1 h1y h1x
      have e2 : P.execBefore r2 id id' := hexec.exec_topological hp' hp hr2 h2y h2x
      simp [e1, e2]
  · have hp : DepPath P id id' := Relation.TransGen.single ⟨x, D, hc1, h⟩
    by_cases hp' : DepPath P id' id
    · have e1 := hexec.exec_rank hp hp' hr1 h1x h1y
      have e2 := hexec.exec_rank hp hp' hr2 h2x h2y
      rw [e1, e2]
    · have e1 : P.execBefore r1 id' id := hexec.exec_topological hp hp' hr1 h1x h1y
      have e2 : P.execBefore r2 id' id := hexec.exec_topological hp hp' hr2 h2x h2y
      have hne1 : ¬ P.execBefore r1 id id' := fun h => hexec.execBefore_asymm h e1
      have hne2 : ¬ P.execBefore r2 id id' := fun h => hexec.execBefore_asymm h e2
      simp [hne1, hne2]

end FastBFT.SevenF

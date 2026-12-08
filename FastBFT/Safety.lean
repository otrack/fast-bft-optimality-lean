import FastBFT.Agreement
import FastBFT.Visibility

/-!
# Safety

This file proves **Theorem `safety`** (`5f+1-upper-bound-proofs.tex`): correct replicas execute conflicting commands in the same
order.

The paper derives this from Invariants 1–2 together with two lemmas
about Algorithm `execute-committed` (`background.tex`)'s
SCC/topological-order execution strategy: `execute-differ-iter`
and `execute-same-iter`. Both lemmas — and the
theorem itself — are stated about a *single* replica's own execution
order relative to the (replica-independent, by Invariant 1) committed
dependency graph; no cross-replica content is smuggled into them, so
axiomatizing this graph-algorithmic layer (rather than formalizing
Tarjan's SCC algorithm and topological sort from scratch, a
self-contained undertaking unrelated to the Byzantine-fault-tolerance
combinatorics this development is otherwise about) is a deliberate,
disclosed scope boundary — analogous to, but distinct in kind from,
the `Protocol` axioms themselves (which *are* about the adversarial,
message-passing part of the system).

**A discrepancy in the paper, now fixed there.** Lemma
`execute-same-iter` states its conclusion as "there is a path from
`id` to `id'`", but the proof of Theorem `safety` used to invoke it as
"there is a path from `id'` to `id`" (the reverse; the proof now uses
one direction throughout). Independently of the wording,
`ExecutionAxioms` below states the mathematically-correct,
verified content directly, re-derived from first principles against
the actual semantics of a dependency set (`D` is the set of instances
that must execute *before* the one that lists them, `background.tex`,
"[the dependencies are] the set of ... commands ... that this
operation needs to be ordered after"): if `id` (transitively) depends
on `id'` and *not* vice versa (different SCCs), `id'` executes first
for *every* correct replica (`exec_topological`); if they mutually
depend on each other (same SCC), execution order is by identifier rank
— a fixed, replica-independent total order — for *every* correct
replica (`exec_rank`). Combined with `Invariant 2`, giving a
dependency edge between any two committed conflicting instances, this
suffices to derive `Theorem safety` without ever needing to model `G`,
its strongly connected components, or a topological sort explicitly.
-/

namespace FastBFT

variable (P : Protocol)

/-- Direct dependency edge: instance `id` was committed with a
dependency set containing `id'` — `id` must be ordered (and hence, by
the execution algorithm, executed) after `id'`. -/
def DepEdge (id id' : P.Id) : Prop :=
  ∃ x D, Commit P id (x, D) ∧ id' ∈ D

/-- Transitive dependency: `id` (transitively) depends on `id'`. -/
def DepPath (id id' : P.Id) : Prop :=
  Relation.TransGen (DepEdge P) id id'

/-- The structural facts about Algorithm `execute-committed`'s
SCC/topological-order execution strategy needed for `Theorem safety`,
each about a *single* correct replica's own execution — see the module
doc comment for why this is a sound, non-circular axiomatization. -/
structure ExecutionAxioms (P : Protocol) : Prop where
  /-- A replica only ever executes a committed value (`executes`
  implies `Commit`), matching Algorithm `execute-committed` operating
  solely on committed instances. -/
  executes_commit :
    ∀ {r id val}, P.executes r id val → Commit P id val
  /-- Any correct replica that executes two distinct committed
  instances orders them one way or the other (a real execution is a
  sequence, so any two of its elements are comparable). -/
  execBefore_total :
    ∀ {r id id' val val'}, r ∈ P.correct → id ≠ id' →
      P.executes r id val → P.executes r id' val' →
      P.execBefore r id id' ∨ P.execBefore r id' id
  /-- No replica executes two instances in both relative orders. -/
  execBefore_asymm :
    ∀ {r id id'}, P.execBefore r id id' → ¬ P.execBefore r id' id
  /-- A replica executes instances in a sequence, so its order is transitive. -/
  execBefore_trans :
    ∀ {r id id' id''}, r ∈ P.correct → P.execBefore r id id' → P.execBefore r id' id'' →
      P.execBefore r id id''
  /-- If `id` depends (transitively) on `id'` and *not* vice versa
  (different strongly connected components of the dependency graph),
  every correct replica that executes both executes `id'` first —
  the topological-order part of Algorithm `execute-committed`. -/
  exec_topological :
    ∀ {id id' : P.Id}, DepPath P id id' → ¬ DepPath P id' id →
      ∀ {r val val'}, r ∈ P.correct →
        P.executes r id val → P.executes r id' val' → P.execBefore r id' id
  /-- If `id` and `id'` mutually (transitively) depend on each other
  (same strongly connected component), every correct replica that
  executes both orders them by identifier rank — the "increasing rank
  order" part of Algorithm `execute-committed`. -/
  exec_rank :
    ∀ {id id' : P.Id}, DepPath P id id' → DepPath P id' id →
      ∀ {r val val'}, r ∈ P.correct →
        P.executes r id val → P.executes r id' val' → (P.execBefore r id id' ↔ id < id')

/-- **Theorem (Safety).** Correct replicas execute conflicting commands
in the same order: if two correct replicas each execute both the
command committed at `id` and the command committed at `id'`, and
these commands conflict, they agree on which executed first. -/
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
  · -- `id ∈ D'`: a direct edge `id' → id`, hence `DepPath id' id`.
    have hp' : DepPath P id' id := Relation.TransGen.single ⟨y, D', hc2, h⟩
    by_cases hp : DepPath P id id'
    · -- mutual (same SCC): both replicas order by rank.
      have e1 := hexec.exec_rank hp hp' hr1 h1x h1y
      have e2 := hexec.exec_rank hp hp' hr2 h2x h2y
      rw [e1, e2]
    · -- not mutual: `id'` executes before `id`, forced for everyone.
      have e1 : P.execBefore r1 id id' := hexec.exec_topological hp' hp hr1 h1y h1x
      have e2 : P.execBefore r2 id id' := hexec.exec_topological hp' hp hr2 h2y h2x
      simp [e1, e2]
  · -- `id' ∈ D`: a direct edge `id → id'`, hence `DepPath id id'`.
    have hp : DepPath P id id' := Relation.TransGen.single ⟨x, D, hc1, h⟩
    by_cases hp' : DepPath P id' id
    · have e1 := hexec.exec_rank hp hp' hr1 h1x h1y
      have e2 := hexec.exec_rank hp hp' hr2 h2x h2y
      rw [e1, e2]
    · have e1 : P.execBefore r1 id' id := hexec.exec_topological hp hp' hr1 h1x h1y
      have e2 : P.execBefore r2 id' id := hexec.exec_topological hp hp' hr2 h2x h2y
      have hne1 : ¬ P.execBefore r1 id id' := fun h => hexec.execBefore_asymm h e1
      have hne2 : ¬ P.execBefore r2 id id' := fun h => hexec.execBefore_asymm h e2
      simp [hne1, hne2]

end FastBFT

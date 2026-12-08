import FastBFT

/-!
# Satisfiability witnesses (scratch file — not part of the library)

An axiomatic formalization is only meaningful if its hypothesis sets are
*consistent*: if `LowerBound.Protocol` (resp. `Protocol`) had no
instances, every theorem about it would be vacuously true and would
prove nothing.

This file constructs explicit instances, each over an explicit `System`:

1. a `FastBFT.LowerBound.Protocol` whose execution satisfies its whole
   specification (`Trace.WeakFastBFTSMR`) non-vacuously;
2. a `FastBFT.Protocol` in which Invariant 2's and `safety`'s
   hypotheses are genuinely satisfiable, and (2b) one in which the fast
   path fails and the recovery path commits through a genuine
   `ValidPropose`;
3. a timed `FastBFT.Protocol` in which Definition 3's premises hold, so
   `optimal_execution_latency` is not vacuous, and in which every
   hypothesis of `fast_bft_smr` holds, so Definition 4 is derived
   end to end;
4. an `Automaton` of the lower bound's operational model.
-/

open FastBFT

-- The `Protocol` field proofs below use `x`, `y` as ordinary variable
-- names for command payloads; silence the constructor-name linter.
set_option linter.constructorNameAsVariable false

/-! ## 1. The lower bound's `Protocol` -/

/-- The payload conflict relation of `lbProtocol`, hoisted to top level:
inside a `where` structure instance the projection does not reduce. -/
def lbC (a b : Bool) : Prop := a ≠ b

/-- The system of `lbProtocol`: five replicas, `f = 1`, a single
identifier `()`, and payloads `true` and `false`, which conflict. -/
@[reducible] def lbSystem : System where
  Replica := Fin 5
  f := 1
  Id := Unit
  Payload := Bool
  pconflicts := lbC
  pconflicts_symm := fun h => Ne.symm h

/-- The trace of the (single) execution of `lbProtocol`: replica `0` is
Byzantine, a correct client submits the single command `((), true)` at
time `0`, and every replica executes it at time `2`. Only `((), true)` is
ever executed, so every replica executes it before `((), false)` (never
executed), and orders nothing else. -/
@[reducible] def lbTrace : Trace lbSystem where
  correct r := (r : Fin 5) ≠ 0
  correctClient _ := True
  submittedAt x t := x.2 = true ∧ t = 0
  executesAt _ x k := x.2 = true ∧ k = 2
  execBefore _ c d := c.2 = true ∧ d.2 = false

/-- A concrete unknown protocol at `n = 5 = 5f`, `f = 1`, with a single
execution whose trace is `lbTrace`. Commands are `((), b)`: a single
identifier, and payloads `true` and `false`, which conflict.

Every property of the specification is then satisfied
*simultaneously and non-trivially* — e.g. `opt_solo_latency` really does
return an execution of the submitted command at time `2`. Hence
`Protocol`'s axioms are consistent, and `fast_lower_bound` is not
vacuous: since `n = 5f` here, it says that the adversary cannot realize
the executions of the proof against `lbProtocol`
(`lbProtocol_not_realizable`). -/
@[reducible] def lbProtocol : LowerBound.Protocol where
  toSystem := lbSystem
  Execution := Unit
  Byz _ := ({0} : Finset (Fin 5))
  gst _ := 0
  Δ := 1
  Δ_pos := Nat.one_pos
  trace _ := lbTrace
  trace_correct _ r := by simp
  sequential _ :=
    { executed := fun h => ⟨2, h.1, rfl⟩
      of_never := by
        intro r c d k hc hd
        refine ⟨hc.1, ?_⟩
        rcases d with ⟨_, _ | _⟩
        · rfl
        · exact (hd 2 ⟨rfl, rfl⟩).elim
      of_lt := by
        intro r c d k1 k2 h1 h2 hlt
        have := h1.2; have := h2.2; omega
      le := by
        intro r c d k1 k2 h _ h2
        exact absurd (h.2.symm.trans h2.1) (by decide)
      total := by
        intro r c d k1 k2 _ h1 h2 hne
        exact (hne (Prod.ext (Subsingleton.elim _ _) (h1.1.trans h2.1.symm))).elim }
  hn3f1 := by show 3 * 1 + 1 ≤ Fintype.card (Fin 5); norm_num
  smr _ :=
    -- Safety: the only edge is `true → false`, so there is no cycle: a
    -- cycle's first edge leaves `c = true`, its last edge enters
    -- `c = false`.
    { safety := Trace.Safety.pairwise <| by
        intro c h
        obtain ⟨d, ⟨_, _, ⟨hc, -⟩, _⟩, -⟩ := Relation.TransGen.head'_iff.mp h
        obtain ⟨e, -, ⟨_, _, ⟨-, hc'⟩, _⟩⟩ := Relation.TransGen.tail'_iff.mp h
        exact absurd (hc.symm.trans hc') (by decide)
      liveness_relay := by
        intro _ r x k _ h r' _
        exact ⟨2, h.1, rfl⟩
      liveness_submit := by
        intro _ x t _ hxt r _
        exact ⟨x, 2, rfl, hxt.1, rfl⟩
      no_creation := by
        intro r x k _ h
        exact ⟨0, h.1, rfl⟩
      opt_solo_latency := by
        intro x t _ _ hsub _ r _
        obtain ⟨hx, rfl⟩ := hsub
        exact ⟨2, le_refl _, hx, rfl⟩ }
  Step := Unit
  step _ _ _ := ()
  determinism_steps := by
    intro σ σ' r k _ _ _ x k' _
    exact Iff.rfl
  determinism_order_steps := by
    intro σ σ' r k _ _ _ c d k1 k2 _ _ _ _
    exact Iff.rfl

/-- Optimal solo execution latency is not vacuous in `lbProtocol`: a
correct client submits `((), true)` at time `0`, nothing else is
submitted, and a correct replica executes it at time `2`. -/
theorem lbProtocol_optSoloLatency_nonvacuous :
    lbProtocol.submittedAt () ((), true) 0 ∧
    (∀ z t, lbProtocol.submittedAt () z t → z = ((), true)) ∧
    lbProtocol.executesAt () (1 : Fin 5) ((), true) 2 ∧
    (1 : Fin 5) ∉ lbProtocol.Byz () := by
  refine ⟨⟨rfl, rfl⟩, fun z _ h => Prod.ext (Subsingleton.elim _ _) h.1, ⟨rfl, rfl⟩, ?_⟩
  show (1 : Fin 5) ∉ ({0} : Finset (Fin 5))
  decide

/-- The lower bound applied to `lbProtocol` (`n = 5 = 5f`): the
executions of the proof are not all realizable there. (`lbProtocol` has
a single execution, so World 1's `E` and World 3's `A`, which are
distinct parts, cannot both be its Byzantine set.) -/
theorem lbProtocol_not_realizable : ¬ lbProtocol.Realizable := fun h => by
  have := LowerBound.fast_lower_bound lbProtocol h (x := ((), true)) (y := ((), false))
    ⟨by decide, show lbC true false from fun h => Bool.noConfusion h⟩
    (show true ≠ false by decide)
  exact absurd this (by show ¬ (6 ≤ Fintype.card (Fin 5)); simp)

/-! ## 2. The `n ≥ 5f+1` protocol -/

namespace Witness5F

/-- Two conflicting payloads `x`, `y`, plus the protocol-internal `noop`. -/
inductive Cmd where
  | noop | x | y
  deriving DecidableEq

/-- Instance identifiers: `0` and `1`, ranked by `Fin 2`'s order. -/
abbrev Inst := Fin 2

/-- The conflict relation: `x` and `y` conflict with each other, and
nothing conflicts with itself or with `noop`. Hoisted to top level for
the same reason as `lbC`: inside the `where` block the projection
`conflicts x y` does not reduce, which makes the `Protocol` side
conditions hard to discharge. -/
def wC (a b : Cmd) : Prop := (a = .x ∧ b = .y) ∨ (a = .y ∧ b = .x)

/-- Instance `0` commits command `x` and depends on instance `1`. -/
def D0 : Set Inst := {1}

/-- Instance `1` commits command `y` and depends on instance `0`. -/
def D1 : Set Inst := {0}

/-- Every correct replica fast-voted (and committed, and executed) the
same value for each of the two instances. This ignores the replica, so
the `n - f = 9`-sized commit certificates are unconstrained. -/
def isCommit (v : Cmd × Set Inst) (id : Inst) : Prop :=
  (v = (.x, D0) ∧ id = 0) ∨ (v = (.y, D1) ∧ id = 1)

/-- Each correct replica received exactly the `Req` matching the command
it fast-voted for. -/
def wReq (id : Inst) (c : Cmd) : Prop :=
  (id = 0 ∧ c = .x) ∨ (id = 1 ∧ c = .y)

/-- Every correct replica executes instance `0` before instance `1`. -/
def wEB (id id' : Inst) : Prop := id = 0 ∧ id' = 1

/-- `Cmd.x` and `Cmd.y` are distinct commands. -/
theorem x_ne_y : Cmd.x ≠ Cmd.y := fun h => Cmd.noConfusion h

/-- The two committed values are distinct, in both directions. Spelled
out with explicit pair types so the `Eq` metavariables are never guessed. -/
theorem vals_ne : ¬ ((.x, D0) : Val Cmd Inst) = (.y, D1) ∧
    ¬ ((.y, D1) : Val Cmd Inst) = (.x, D0) :=
  ⟨fun h => x_ne_y (Prod.mk.inj h).1, fun h => x_ne_y (Prod.mk.inj h).1.symm⟩

/-- A concrete execution at `n = 11 = 5·2+1`, `f = 2`, in which the two
instances `0` and `1` commit the conflicting commands `x` and `y` with
*mutually crossing* dependency sets (`1 ∈ D0`, `0 ∈ D1`).

This is the shape of execution the safety proof is about: two conflicting
commits, in two distinct instances, in the *same* strongly connected
component of the dependency graph — so it is the `exec_rank` branch of
`safety` that fires, not the `exec_topological` one.

The `voteSent`/`sentStatus`/`statusFV`/`statusVote`/`validateOkSent`/
`waitEntry` relations are all `False`: no replica entered view 2 in this
execution, so the whole slow-commit branch of `safety` is vacuous. That
is exactly why `VoteRequiresValidPropose` is stated as a *separate*
hypothesis of the library rather than a `Protocol` field, and why it is
vacuous in this model (`hvrp_vacuous` below) — so this witness does
**not** discharge the honest slow-commit half of the safety argument. -/
def P : Protocol where
  Replica := Fin 11
  Id := Inst
  Payload := Cmd
  correctClient _ := True
  noop := .noop
  pconflicts := wC
  pconflicts_symm := by
    intro a b h
    simp only [wC] at h ⊢
    exact h.elim (fun h₁ => Or.inr ⟨h₁.2, h₁.1⟩) (fun h₂ => Or.inl ⟨h₂.2, h₂.1⟩)
  noop_not_conflicts := by
    intro c h
    simp [wC] at h
  f := 2
  hnf := by show 5 * 2 + 1 ≤ Fintype.card (Fin 11); simp
  correct := Finset.univ
  hcorrect := by
    show Fintype.card (Fin 11) - 2 ≤ (Finset.univ : Finset (Fin 11)).card; simp
  fastVoteSent _ id val := isCommit val id
  voteSent _ _ _ _ := False
  sentStatus _ _ _ := False
  statusFV _ _ _ _ := False
  statusVote _ _ _ _ _ := False
  validateOkSent _ _ _ _ := False
  waitEntry _ _ _ _ _ _ := False
  executes _ id val := isCommit val id
  execBefore _ id id' := wEB id id'
  reqReceived _ id c := wReq id c
  committedLocally _ id val := isCommit val id
  fastVoteSent_ne_noop := by
    intro r id D h
    simp only [isCommit] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  fastvote_requested := by
    intro r id x D _ h
    simp only [isCommit, wReq] at h ⊢
    rcases h with ⟨h, hid⟩ | ⟨h, hid⟩ <;> obtain ⟨rfl, -⟩ := Prod.mk.inj h <;> simp [hid]
  fastvote_cmd_unique := by
    intro r id x D hfx r' y hreq
    simp only [isCommit, wReq] at hfx hreq
    rcases hfx with ⟨⟨rfl, rfl⟩, hid⟩ | ⟨⟨rfl, rfl⟩, hid⟩
    · rcases hreq with ⟨-, hy⟩ | ⟨hid', hy⟩
      · exact hy.symm
      · exact absurd (hid.symm.trans hid') (by decide)
    · rcases hreq with ⟨hid', hy⟩ | ⟨-, hy⟩
      · exact absurd (hid.symm.trans hid') (by decide)
      · exact hy.symm
  fastvote_unique_per_replica := by
    intro r id x x' _ hx hx'
    simp only [isCommit] at hx hx'
    -- Note the `id` hypotheses are needed: the two mismatch cases are
    -- discharged by `id = 0` vs `id = 1`, not by a `Cmd` inequality.
    rcases hx with ⟨hx, hid⟩ | ⟨hx, hid⟩ <;> rcases hx' with ⟨hx', hid'⟩ | ⟨hx', hid'⟩
    · exact hx.trans hx'.symm
    · exact absurd (hid'.symm.trans hid) (by decide)
    · exact absurd (hid'.symm.trans hid) (by decide)
    · exact hx.trans hx'.symm
  vote_unique_per_replica := by
    intro r id v x x' _ h
    exact h.elim
  fastvote_conflict_dep := by
    intro r id id' x D y D' _ hidne _ hx hy
    simp only [isCommit] at hx hy
    rcases hx with ⟨⟨rfl, rfl⟩, hid⟩ | ⟨⟨rfl, rfl⟩, hid⟩
    · rcases hy with ⟨⟨rfl, rfl⟩, hid'⟩ | ⟨⟨rfl, rfl⟩, hid'⟩
      · exact absurd (hid'.trans hid.symm) (Ne.symm hidne)
      · exact Or.inl hid
    · rcases hy with ⟨⟨rfl, rfl⟩, hid'⟩ | ⟨⟨rfl, rfl⟩, hid'⟩
      · exact Or.inr hid'
      · exact absurd (hid'.trans hid.symm) (Ne.symm hidne)
  statusFV_unique_content := by
    intro r id v x x' h
    exact h.elim
  statusVote_unique_content := by
    intro r id v vv vv' x x' h
    exact h.elim
  statusFV_truthful := by
    intro r id v x _ hs _
    exact hs.elim
  statusVote_truthful := by
    intro r id v vv x _ hs _
    exact hs.elim
  statusFV_sound := by
    intro r id v x _ h
    exact h.elim
  statusVote_sound := by
    intro r id v vv x _ h
    exact h.elim
  statusVote_view_lt := by
    intro r id v vv x h
    exact h.elim
  waitEntry_or_dep_conflict := by
    intro r id v x D id' y D' _ h
    exact h.elim

/-! ### Non-vacuity results for `P` -/

/-- Both instances really carry `n - f`-sized commit certificates: any
9 of the 11 replicas fast-voted the same value, and all 11 are correct.
This is the concrete content of `Commit`. -/
theorem commit_x0 : Commit P (0 : Inst) (.x, D0) :=
  Or.inl ⟨(Finset.univ : Finset P.Replica),
    ⟨by show (9:ℕ) ≤ Fintype.card (Fin 11); norm_num [Fintype.card_fin],
     fun _ _ => Or.inl ⟨rfl, rfl⟩⟩⟩

theorem commit_y1 : Commit P (1 : Inst) (.y, D1) :=
  Or.inl ⟨(Finset.univ : Finset P.Replica),
    ⟨by show (9:ℕ) ≤ Fintype.card (Fin 11); norm_num [Fintype.card_fin],
     fun _ _ => Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Both correct replicas really do execute both conflicting commands —
so the hypotheses of `Invariant 2` and of `Theorem safety` are met with
*both* `Commit`s non-empty, rather than being vacuously true. -/
theorem executes_both (r : P.Replica) :
    P.executes r (0 : Inst) (.x, D0) ∧ P.executes r (1 : Inst) (.y, D1) :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

theorem executes_commit_x0 (_r : P.Replica) : Commit P (0 : Inst) (.x, D0) :=
  commit_x0

/-- The dependency sets genuinely cross (`1 ∈ D0`, `0 ∈ D1`), so
`Invariant 2`'s conclusion has real content here: this is the "same SCC"
case that routes `safety` through `exec_rank`. -/
theorem dep_sets_cross : (1 : Inst) ∈ D0 ∧ (0 : Inst) ∈ D1 :=
  ⟨rfl, rfl⟩

/-- Both instances are mutually (transitively) dependent, i.e. in the
same strongly connected component. `exec_topological` is therefore
vacuous in `P` and `exec_rank` is the branch `safety` takes. -/
theorem mutual_dep :
    DepPath P (0 : Inst) (1 : Inst) ∧ DepPath P (1 : Inst) (0 : Inst) :=
  ⟨Relation.TransGen.single ⟨.x, D0, commit_x0, rfl⟩,
   Relation.TransGen.single ⟨.y, D1, commit_y1, rfl⟩⟩

/-- The dependency graph of `P` is complete: the two edges `0 → 1` and
`1 → 0` form a cycle, so *every* pair of instances is joined by a
`DepPath` (including `0 → 0` and `1 → 1`, by going round the cycle).
Consequently `¬ DepPath P id id'` is *unsatisfiable* in this witness —
which is why `exec_topological` holds, and why `safety` always takes
the `exec_rank` (same-SCC) branch here. -/
theorem depPath_total : ∀ a b : Inst, DepPath P a b
  | 0, 0 => mutual_dep.1.trans_left mutual_dep.2.to_reflTransGen
  | 0, 1 => mutual_dep.1
  | 1, 0 => mutual_dep.2
  | 1, 1 => mutual_dep.2.trans_left mutual_dep.1.to_reflTransGen

/-- ... hence `¬ DepPath P id' id` is contradictory. -/
theorem no_acyclic_pair : ∀ a b : Inst, ¬ DepPath P a b → False :=
  fun _ _ h => h (depPath_total _ _)

/-- `Invariant 2` is satisfiable and non-vacuous: the hypotheses really
hold, and the conclusion really is one of the two crossing edges. -/
theorem inv2_applies (hvrp : VoteRequiresValidPropose P) :
    (0 : Inst) ∈ D1 ∨ (1 : Inst) ∈ D0 :=
  invariant_2 P hvrp (by decide : (0 : Inst) ≠ (1 : Inst))
    (Or.inl ⟨rfl, rfl⟩ : P.pconflicts .x .y) commit_x0 commit_y1

/-- `x` and `y` really do conflict in `P`, so `inv2_applies` above is
applied to a genuine conflict and not to a vacuous one. -/
theorem conflict_real : P.pconflicts .x .y := Or.inl ⟨rfl, rfl⟩

/-- `VoteRequiresValidPropose` holds in `P` **vacuously**, because
`P.voteSent` is `False` (no view-2 phase ever happened). Recorded here
so the vacuity is documented rather than hidden. -/
theorem hvrp_vacuous : VoteRequiresValidPropose P := by
  intro r id v x _ h
  exact h.elim

/-- All five `ExecutionAxioms` hold for `P`, and `exec_rank` is
non-vacuous: `0` is ranked before `1`, which is exactly what the
`↔` in `safety` then transfers between the two replicas. -/
theorem execution_axioms : ExecutionAxioms P where
  executes_commit := by
    intro r id val h
    simp only [P, isCommit] at h
    rcases h with ⟨hval, hid⟩ | ⟨hval, hid⟩
    · rw [hid, hval]
      exact commit_x0
    · rw [hid, hval]
      exact commit_y1
  execBefore_total := by
    intro r id id' val val' _ hne _ _
    show wEB id id' ∨ wEB id' id
    have h : ∀ (a b : Inst), a ≠ b → (a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1) := by decide
    simpa [wEB] using h id id' hne
  execBefore_asymm := by
    intro r id id' h
    show ¬ wEB id' id
    have hh : ∀ (a b : Inst), (a = 0 ∧ b = 1) → ¬ (b = 0 ∧ a = 1) := by decide
    simpa [wEB] using hh id id' h
  execBefore_trans := by
    intro r i j k _ h h'
    exact absurd (h.2.symm.trans h'.1) (by decide)
  exec_topological := by
    intro id id' _ hn _ _ _ _ _ _
    -- In `P` every pair of instances is mutually dependent, so `hn`
    -- is always contradictory: the `exec_topological` branch of
    -- `safety` is unreachable in this witness.
    exact (no_acyclic_pair id' id hn).elim
  exec_rank := by
    intro id id' _ _ _ _ _ _ _ _
    show wEB id id' ↔ id < id'
    have h : ∀ (a b : Inst), (a = 0 ∧ b = 1) ↔ a < b := by decide
    exact h id id'

/-- The bottom line for the `n ≥ 5f+1` layer: `Invariant 2` and
`Theorem safety` are not vacuously true — their hypotheses are jointly
satisfiable in `P`, and `safety` genuinely concludes agreement between
two correct replicas about execution order. -/
theorem safety_nonvacuous (r1 r2 : Fin 11)
    (h1x : P.executes r1 (0 : Inst) (.x, D0))
    (h1y : P.executes r1 (1 : Inst) (.y, D1))
    (h2x : P.executes r2 (0 : Inst) (.x, D0))
    (h2y : P.executes r2 (1 : Inst) (.y, D1)) :
    P.execBefore r1 (0 : Inst) (1 : Inst) ↔ P.execBefore r2 (0 : Inst) (1 : Inst) := by
  refine safety P hvrp_vacuous execution_axioms
    (by decide : (0 : Inst) ≠ (1 : Inst)) (conflict_real)
    (Finset.mem_univ r1) (Finset.mem_univ r2) h1x h1y h2x h2y

end Witness5F

/-! ## 2b. The recovery path

`Witness5F.P` never enters view `1`, so `VoteRequiresValidPropose`
holds there vacuously. Here the fast path fails and the recovery path
commits: `n = 6`, `f = 1`, only replicas `0`–`3` fast-vote `(x, ∅)` for
instance `0` (four votes, one short of `n - f = 5`). Every replica
enters view `1`, its status reports what it fast-voted, the coordinator
sees the `n - 3f = 3` fast-vote threshold, validates (no conflict), and
proposes `(x, ∅)`, and every replica votes for it in view `1`. So
`VoteRequiresValidPropose` holds through a genuine `ValidPropose`, the
only commit is a slow one, and the slow-commit branches of
`valid_propose_implies_fast_votes` and of `commit_requested` fire. -/

namespace WitnessRecovery

open Witness5F (Cmd wC)

/-- The value voted and committed for instance `0`. -/
def vx : Val Cmd (Fin 1) := (.x, ∅)

/-- Replicas `0`–`3`: the fast voters. -/
def FV : Finset (Fin 6) := Finset.univ.filter (fun r => r.val < 4)

/-- Replicas `0`–`4`: the status quorum and the validation quorum. -/
def S5 : Finset (Fin 6) := Finset.univ.filter (fun r => r.val < 5)

def P : Protocol where
  Replica := Fin 6
  Id := Fin 1
  Payload := Cmd
  correctClient _ := True
  noop := .noop
  pconflicts := wC
  pconflicts_symm := by
    intro a b h
    simp only [wC] at h ⊢
    exact h.elim (fun h₁ => Or.inr ⟨h₁.2, h₁.1⟩) (fun h₂ => Or.inl ⟨h₂.2, h₂.1⟩)
  noop_not_conflicts := by
    intro c h
    simp [wC] at h
  f := 1
  hnf := by show 5 * 1 + 1 ≤ Fintype.card (Fin 6); simp
  correct := Finset.univ
  hcorrect := by
    show Fintype.card (Fin 6) - 1 ≤ (Finset.univ : Finset (Fin 6)).card; simp
  fastVoteSent r _ v := v = vx ∧ r.val < 4
  voteSent _ _ v val := v = 1 ∧ val = vx
  sentStatus _ _ v := v = 1
  statusFV r _ v val := v = 1 ∧ val = vx ∧ r.val < 4
  statusVote _ _ _ _ _ := False
  validateOkSent _ _ v val := v = 1 ∧ val = vx
  waitEntry _ _ _ _ _ _ := False
  executes _ _ v := v = vx
  execBefore _ _ _ := False
  reqReceived _ _ c := c = .x
  committedLocally _ _ v := v = vx
  fastVoteSent_ne_noop := by
    intro r id D h
    exact Cmd.noConfusion (congrArg Prod.fst h.1)
  fastvote_cmd_unique := by
    intro r id x D h r' y hy
    exact (congrArg Prod.fst h.1).trans hy.symm
  fastvote_requested := by
    intro r id x D _ h
    exact congrArg Prod.fst h.1
  fastvote_unique_per_replica := by
    intro r id x x' _ hx hx'
    exact hx.1.trans hx'.1.symm
  vote_unique_per_replica := by
    intro r id v x x' _ h h'
    exact h.2.trans h'.2.symm
  fastvote_conflict_dep := by
    intro r id id' x D y D' _ hidne
    exact absurd (Subsingleton.elim (α := Fin 1) id id') hidne
  statusFV_unique_content := by
    intro r id v x x' h h'
    exact h.2.1.trans h'.2.1.symm
  statusVote_unique_content := by
    intro r id v vv vv' x x' h
    exact h.elim
  statusFV_truthful := by
    intro r id v x _ hs hfv
    exact ⟨hs, hfv.1, hfv.2⟩
  statusVote_truthful := by
    intro r id v vv x _ hs hv hlt
    have : vv = 1 := hv.1
    have : v = 1 := hs
    omega
  statusFV_sound := by
    intro r id v x _ h
    exact ⟨h.2.1, h.2.2⟩
  statusVote_sound := by
    intro r id v vv x _ h
    exact h.elim
  statusVote_view_lt := by
    intro r id v vv x h
    exact h.elim
  waitEntry_or_dep_conflict := by
    intro r id v x D id' y D' _ _ hlt
    exact absurd hlt (by simp [Subsingleton.elim (α := Fin 1) id' id])

/-- The coordinator's proposal in view `1` is valid: no prior vote, a
fast-vote threshold for `(x, ∅)` among the status quorum `S5`, and no
conflict revealed by the validation quorum `S5`. -/
theorem validPropose (id : Fin 1) : ValidPropose P id 1 vx := by
  refine ⟨S5, by decide, fun _ _ => rfl, Or.inr (Or.inl ⟨?_, .x, ∅, ?_, S5, by decide,
    fun _ _ => ⟨rfl, rfl⟩, Or.inl ⟨?_, rfl⟩⟩)⟩
  · rintro ⟨val, T, -, hT, hrel⟩
    have hpos : 0 < T.card := by change 6 - 3 * 1 ≤ T.card at hT; omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    obtain ⟨_, h⟩ := hrel q hq
    exact h
  · refine ⟨FV, ?_, by show 6 - 3 * 1 ≤ FV.card; decide, fun r hr => ⟨rfl, rfl, ?_⟩⟩
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hr).2; omega⟩
    · exact (Finset.mem_filter.mp hr).2
  · rintro ⟨id', _, _, hlt, _⟩
    have h : (id' : Fin 1).val < (id : Fin 1).val := hlt
    have := (id : Fin 1).isLt
    omega

theorem hvrp : VoteRequiresValidPropose P := by
  rintro r id v val - ⟨rfl, rfl⟩
  exact validPropose id

/-- The fast path failed: no `n - f` fast votes exist for any value. -/
theorem no_fast_commit (id : Fin 1) (val : Val Cmd (Fin 1)) :
    ¬ ∃ S : Finset P.Replica, QuorumOf (P.n - P.f) (fun r => P.fastVoteSent r id val) S := by
  rintro ⟨S, hS, hrel⟩
  have hsub : S ⊆ FV := fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrel r hr).2⟩
  have h1 : S.card ≤ 4 := (Finset.card_le_card hsub).trans (by decide)
  change 6 - 1 ≤ S.card at hS
  omega

/-- …but the recovery path commits `(x, ∅)`, by `n - f` votes in view `1`. -/
theorem slow_commit (id : Fin 1) : Commit P id vx :=
  Or.inr ⟨1, Finset.univ, by show 6 - 1 ≤ (Finset.univ : Finset (Fin 6)).card; simp,
    fun _ _ => ⟨rfl, rfl⟩⟩

/-- The slow-commit branch of the library's lemmas is exercised: from the
view-`1` proposal, `valid_propose_implies_fast_votes` recovers
`n - 3f` fast-vote evidence, and `commit_requested` finds the request. -/
theorem recovery_nonvacuous (id : Fin 1) :
    (¬ ∃ S : Finset P.Replica, QuorumOf (P.n - P.f) (fun r => P.fastVoteSent r id vx) S) ∧
    Commit P id vx ∧
    (∃ (T : Finset P.Replica) (dep : P.Replica → Set P.Id),
      P.n - 3 * P.f ≤ T.card ∧ ∀ r ∈ T, FVEvidence P id (.x, dep r) r) ∧
    (∃ r, r ∈ P.correct ∧ P.reqReceived r id .x) := by
  refine ⟨no_fast_commit id vx, slow_commit id, ?_,
    commit_requested P hvrp (fun h => Cmd.noConfusion h) (slow_commit id)⟩
  obtain ⟨T, dep, hT, hev, -⟩ :=
    valid_propose_implies_fast_votes P hvrp 1 (fun h => Cmd.noConfusion h) (validPropose id)
  exact ⟨T, dep, hT, hev⟩

end WitnessRecovery

/-! ## 3. The timed fast path (Optimal Execution Latency) -/

namespace WitnessLatency

open Witness5F (Cmd wC)

/-- The value every replica fast-votes, commits and executes: command
`x` with no dependencies. -/
def vx : Val Cmd (Fin 1) := (.x, ∅)

/-- `x` does not conflict with itself. -/
theorem not_wC_x_x : ¬ wC .x .x := by simp [wC]

/-- A one-replica (`n = 1`, `f = 0`) instance of the `5f+1` protocol in
which instance `0` carries command `x`, fast-voted, committed and
executed by the replica. Commands `x` and `y` conflict, but `y` is never
submitted, so `x` is conflict-free. -/
def P : Protocol where
  Replica := Fin 1
  Id := Fin 1
  Payload := Cmd
  correctClient c := c.2 = .x
  noop := .noop
  pconflicts := wC
  pconflicts_symm := by
    intro a b h
    simp only [wC] at h ⊢
    exact h.elim (fun h₁ => Or.inr ⟨h₁.2, h₁.1⟩) (fun h₂ => Or.inl ⟨h₂.2, h₂.1⟩)
  noop_not_conflicts := by
    intro c h
    simp [wC] at h
  f := 0
  hnf := by show 5 * 0 + 1 ≤ Fintype.card (Fin 1); simp
  correct := Finset.univ
  hcorrect := by
    show Fintype.card (Fin 1) - 0 ≤ (Finset.univ : Finset (Fin 1)).card; simp
  fastVoteSent _ _ v := v = vx
  voteSent _ _ _ _ := False
  sentStatus _ _ _ := False
  statusFV _ _ _ _ := False
  statusVote _ _ _ _ _ := False
  validateOkSent _ _ _ _ := False
  waitEntry _ _ _ _ _ _ := False
  executes _ _ v := v = vx
  execBefore _ _ _ := False
  reqReceived _ _ c := c = .x
  committedLocally _ _ v := v = vx
  fastVoteSent_ne_noop := by
    intro r id D h
    exact Cmd.noConfusion (congrArg Prod.fst h)
  fastvote_cmd_unique := by
    intro r id x D h r' y hy
    exact (congrArg Prod.fst h).trans hy.symm
  fastvote_requested := by
    intro r id x D _ h
    exact congrArg Prod.fst h
  fastvote_unique_per_replica := by
    intro r id x x' _ hx hx'
    exact hx.trans hx'.symm
  vote_unique_per_replica := by
    intro r id v x x' _ h
    exact h.elim
  fastvote_conflict_dep := by
    intro r id id' x D y D' _ hidne
    exact absurd (Subsingleton.elim id id') hidne
  statusFV_unique_content := by
    intro r id v x x' h
    exact h.elim
  statusVote_unique_content := by
    intro r id v vv vv' x x' h
    exact h.elim
  statusFV_truthful := by
    intro r id v x _ hs _
    exact hs.elim
  statusVote_truthful := by
    intro r id v vv x _ hs _
    exact hs.elim
  statusFV_sound := by
    intro r id v x _ h
    exact h.elim
  statusVote_sound := by
    intro r id v vv x _ h
    exact h.elim
  statusVote_view_lt := by
    intro r id v vv x h
    exact h.elim
  waitEntry_or_dep_conflict := by
    intro r id v x D id' y D' _ h
    exact h.elim

/-- The timed run: `Δ = 1`, GST `= 0`; the correct client issues
`⟨Req,0,x⟩` at time `0`; the replica receives it and fast-votes at time
`1`, receives its own vote and commits at time `2`, and executes at
time `2`. Recovery is never entered. -/
def T : TimedProtocol P where
  Δ := 1
  gst := 0
  reqSentAt _ c s := c = .x ∧ s = 0
  knownAt _ _ c τ := c = .x ∧ 1 ≤ τ
  fastVoteAt _ _ v τ := v = vx ∧ τ = 1
  fvRecvAt _ _ _ v τ := v = vx ∧ 2 ≤ τ
  inRecoveryAt _ _ _ := False
  commitAt _ _ v τ := v = vx ∧ 2 ≤ τ
  executeAt _ _ v τ := v = vx ∧ τ = 2
  knownAt_received := fun h => h.1
  executeAt_executes := fun h => h.1
  executes_timed := by
    intro r id v _ h
    exact ⟨2, h, rfl⟩
  reqSent_unique := by
    intro id c c' s s' h h'
    exact ⟨h.1.trans h'.1.symm, h.2.trans h'.2.symm⟩
  known_after_sent := by
    intro r id c τ h
    exact ⟨0, by have := h.2; omega, h.1, rfl⟩
  known_mono := by
    intro r id c τ τ' h hle
    exact ⟨h.1, le_trans h.2 hle⟩
  client_delivery := by
    intro c id s r _ h _
    exact ⟨h.1, by have := h.2; show 1 ≤ max s 0 + 1; omega⟩
  received_known := by
    intro r id c h
    exact ⟨1, h, le_rfl⟩
  req_ne_noop := by
    intro id s h
    exact Cmd.noConfusion h.1
  fastVote_delivery := by
    intro s id v τ r τ' _ h _ _ hle
    exact ⟨h.1, by have := h.2; show 2 ≤ τ'; change τ + 1 ≤ τ' at hle; omega⟩
  fastVote_of_known := by
    intro r id c τ _ h _
    obtain ⟨rfl, hτ⟩ := h
    exact ⟨1, hτ, ∅, rfl, rfl⟩
  fastVote_deps := by
    intro r id c D τ _ h
    obtain ⟨hv, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
    refine ⟨⟨rfl, le_refl 1⟩, fun id' => ?_⟩
    constructor
    · intro hmem; exact absurd hmem (Set.notMem_empty _)
    · rintro ⟨y, ⟨rfl, -⟩, hconf⟩
      exact absurd hconf not_wC_x_x
  recovery_late := by
    intro r id τ _ h
    exact h.elim
  fast_commit := by
    intro r id v τ _ h
    obtain ⟨S, hS, hrecv⟩ := h
    have hpos : 0 < S.card := by change 1 - 0 ≤ S.card at hS; omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    exact hrecv s hs
  known_of_commit := by
    intro r id c D τ _ h _
    obtain ⟨hv, hτ⟩ := h
    obtain ⟨rfl, -⟩ := Prod.mk.inj hv
    exact ⟨rfl, by omega⟩
  execute_ready := by
    intro r id v τ _ h _
    exact ⟨2, h.2, h.1, rfl⟩
  executed_committed := by
    intro r id v τ h
    exact ⟨h.1, h.2.ge⟩
  execute_once := by
    intro r id v v' τ τ' _ h h'
    exact h.2.trans h'.2.symm

/-- The command `(0, x)`: instance `0`, payload `x`. -/
def cx : P.toBase.Cmd := ((0 : Fin 1), .x)

/-- Definition 3 is not vacuous in `T`: the premises really hold (a
correct client submits the conflict-free command `(0, x)` at time `0`,
after GST), and `optimal_execution_latency` returns an execution of it
by time `2 = 0 + 2Δ`. -/
theorem optLatency_nonvacuous :
    T.trace.correctClient cx ∧ T.trace.submittedAt cx 0 ∧
    T.trace.ConflictFree cx ∧
    ∃ τ ≤ 0 + 2 * T.Δ, T.trace.executesAt ((0 : Fin 1) : P.Replica) cx τ := by
  have hsub : T.trace.submittedAt cx 0 := ⟨rfl, rfl⟩
  have hcf : T.trace.ConflictFree cx := by
    intro c' t' hsub' _ hconf
    obtain ⟨-, hc⟩ := hconf
    obtain ⟨h2, -⟩ := hsub'
    change wC Cmd.x c'.2 at hc
    rw [h2] at hc
    exact not_wC_x_x hc
  exact ⟨rfl, hsub, hcf,
    optimal_execution_latency P T cx 0 (Nat.zero_le _) rfl hsub hcf ((0 : Fin 1) : P.Replica)
      (Finset.mem_univ _)⟩

/-! ### The whole of Definition 4, end to end

Every hypothesis of `FastBFT.fast_bft_smr` holds in `P`, so the
theorem applies, and its conclusion (`FastBFTSMR`) is about a
trace in which the command `(0, x)` is submitted and executed. -/

/-- The only commit of `P`. -/
theorem commit_vx (id : Fin 1) : Commit P id vx :=
  Or.inl ⟨(Finset.univ : Finset (Fin 1)),
    by show 1 - 0 ≤ (Finset.univ : Finset (Fin 1)).card; simp, fun _ _ => rfl⟩

/-- Every commit of `P` is `vx`, so it has no dependencies. -/
theorem commit_eq {id : Fin 1} {val : Val Cmd (Fin 1)} (h : Commit P id val) : val = vx := by
  rcases h with ⟨S, hS, hrel⟩ | ⟨v, S, hS, hrel⟩ <;>
  · have hpos : 0 < S.card := by change 1 - 0 ≤ S.card at hS; omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    first | exact hrel q hq | exact (hrel q hq).elim

theorem no_depEdge (a b : Fin 1) : ¬ DepEdge P a b := by
  rintro ⟨x, D, hC, hb⟩
  have := commit_eq hC
  obtain ⟨-, rfl⟩ := Prod.mk.inj this
  exact hb

theorem no_depPath (a b : Fin 1) : ¬ DepPath P a b := by
  intro h
  induction h with
  | single h => exact no_depEdge _ _ h
  | tail _ h _ => exact no_depEdge _ _ h

theorem hvrp : VoteRequiresValidPropose P := by
  intro r id v val _ h
  exact h.elim

theorem execution_axioms : ExecutionAxioms P where
  executes_commit := by
    intro r id val h
    rw [show val = vx from h]
    exact commit_vx id
  execBefore_total := by
    intro r id id' _ _ _ hne
    exact absurd (Subsingleton.elim (α := Fin 1) id id') hne
  execBefore_asymm := fun h => h.elim
  execBefore_trans := fun _ h _ => h.elim
  exec_topological := fun h => (no_depPath _ _ h).elim
  exec_rank := fun h => (no_depPath _ _ h).elim

instance : WellFoundedLT P.Id := inferInstanceAs (WellFoundedLT (Fin 1))

/-- Every view is good, and no coordinator ever waits. -/
def V : Views P where
  good _ _ := True
  blocks _ _ _ := False

theorem liveness_axioms : LivenessAxioms P V where
  committedLocally_commit := by
    intro r id val h
    rw [show val = vx from h]
    exact commit_vx id
  commit_propagates := fun _ h _ _ => h
  advance := fun _ _ v₀ => ⟨v₀, le_rfl, trivial⟩
  view_progress := fun _ _ _ hNC => hNC vx (0 : Fin 1) (Finset.mem_univ _) rfl
  blocks_lower := fun h => h.elim
  blocks_requested := fun h => h.elim
  finite_committed := (Set.finite_univ (α := Fin 1)).subset (fun _ _ => trivial)
  unblock := fun _ => ⟨0, fun _ _ h => h⟩

theorem resubmission_axioms : ResubmissionAxioms P where
  resubmission := ⟨fun _ => 0, fun _ _ hC => absurd (congrArg Prod.fst (commit_eq hC))
    (fun h => Cmd.noConfusion h)⟩
  forward_deps := by
    intro r id x D _ h _ id' hid'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (show (x, D) = vx from h)
    exact hid'.elim
  executes_of_all_deps_committed := fun _ h _ => h

/-- **Definition 4 holds for `T`**, by `fast_bft_smr`. -/
theorem spec_holds : T.trace.FastBFTSMR T.Δ T.gst :=
  fast_bft_smr P hvrp execution_axioms liveness_axioms resubmission_axioms T

/-- …and it is not vacuous: `(0, x)` is submitted by a correct client and
executed by the replica. -/
theorem spec_nonvacuous :
    T.trace.FastBFTSMR T.Δ T.gst ∧ T.trace.correctClient cx ∧ T.trace.submittedAt cx 0 ∧
      ∃ τ, T.trace.executesAt ((0 : Fin 1) : P.Replica) cx τ :=
  ⟨spec_holds, rfl, ⟨rfl, rfl⟩, 2, fun h => Cmd.noConfusion h, ∅, rfl, rfl⟩

end WitnessLatency

/-! ## 4. The operational model of the lower bound

`fast_lower_bound_exec` assumes `hspec`: every admissible run of
the automaton satisfies (weak) Fast BFT SMR. If no automaton met
`hspec`, that theorem would be vacuous. `echo` meets it, with `n = 1`
and `f = 0` (so `n ≥ 5f+1`, as the theorem says it must): the single
replica executes each request when it is delivered. -/

namespace WitnessExec

open FastBFT.LowerBound.Exec

/-- One replica, `f = 0`, payloads `true` and `false`, which conflict. -/
@[reducible] def echoSystem : System where
  Replica := Fin 1
  f := 0
  Id := Unit
  Payload := Bool
  pconflicts := lbC
  pconflicts_symm := fun h => Ne.symm h

/-- Executes the requests delivered at each time, sends nothing. -/
@[reducible] def echo : Automaton where
  toSystem := echoSystem
  State := Unit
  Msg := Unit
  init _ := ()
  trans _ _ _ _ _ := ()
  send _ _ _ _ _ _ := []
  exec _ _ _ _ reqs := reqs
  Δ := 1
  Δ_pos := Nat.one_pos
  hn3f1 := by simp

variable (σ : Run echo)

/-- A command delivered at `k` is first executed by `k`. -/
theorem executes_of_req {r : Fin 1} {c : echo.Cmd} {k : ℕ} (hr : r ∉ σ.byz)
    (h : c ∈ σ.reqAt r k) : ∃ k' ≤ k, σ.executesAt r c k' := by
  classical
  have hex : ∃ j, c ∈ σ.reqAt r j := ⟨k, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, hr, Nat.find_spec hex,
    fun j hj => Nat.find_min hex hj⟩

/-- A single replica's execution order is a strict order on distinct
commands. -/
theorem execBefore_trans {r : Fin 1} {c d e : echo.Cmd}
    (h1 : σ.execBefore r c d) (h2 : σ.execBefore r d e) (hcd : c ≠ d) :
    σ.execBefore r c e ∧ c ≠ e := by
  obtain ⟨k1, hc, -⟩ := id h1
  obtain ⟨k2, hd, -⟩ := id h2
  have e1 := (σ.execBefore_iff hc hd).mp h1
  by_cases hex : ∃ k3, σ.executesAt r e k3
  · obtain ⟨k3, he⟩ := hex
    have e2 := (σ.execBefore_iff hd he).mp h2
    have hne : c ≠ e := by
      intro hce
      subst hce
      obtain rfl := σ.executesAt_unique he hc
      rcases e1 with h | ⟨rfl, h⟩ <;> rcases e2 with h' | ⟨h'', h'⟩
      · omega
      · omega
      · omega
      · exact hcd (pos_inj hc.2.1 (le_antisymm h h'))
    refine ⟨(σ.execBefore_iff hc he).mpr ?_, hne⟩
    rcases e1 with h | ⟨rfl, h⟩ <;> rcases e2 with h' | ⟨rfl, h'⟩
    · exact Or.inl (by omega)
    · exact Or.inl h
    · exact Or.inl h'
    · exact Or.inr ⟨rfl, h.trans h'⟩
  · push Not at hex
    exact ⟨σ.sequential.of_never hc hex, fun h => hex k1 (h ▸ hc)⟩

theorem safety : σ.trace.Safety := by
  intro c h
  have key : ∀ {a b}, Relation.TransGen σ.trace.Order a b → σ.execBefore 0 a b ∧ a ≠ b := by
    intro a b hab
    induction hab with
    | single h =>
      obtain ⟨r, -, hr, hconf⟩ := h
      rw [Subsingleton.elim r 0] at hr
      exact ⟨hr, hconf.1⟩
    | tail _ h ih =>
      obtain ⟨r, -, hr, -⟩ := h
      rw [Subsingleton.elim r 0] at hr
      exact execBefore_trans σ ih.1 hr ih.2
  exact (key h).2 rfl

/-- **`echo` meets `hspec`.** -/
theorem spec (σ : Run echo) (hσ : Admissible σ) : σ.trace.WeakFastBFTSMR echo.Δ σ.gst where
  safety := (safety σ).pairwise
  liveness_relay _ r c τ _ h r' _ := ⟨τ, by rw [Subsingleton.elim r' r]; exact h⟩
  liveness_submit _ c t hcc hs r hr := by
    obtain ⟨k, -, -, hk⟩ := hσ.req_sync c t hcc hs r hr
    obtain ⟨k', -, h⟩ := executes_of_req σ hr hk
    exact ⟨c, k', rfl, h⟩
  no_creation r c τ _ h := by
    obtain ⟨t, -, ht⟩ := hσ.req_valid r τ c h.2.1
    exact ⟨t, ht⟩
  opt_solo_latency x t hg hcc hs _ r hr := by
    obtain ⟨k, -, hk, hmem⟩ := hσ.req_sync x t hcc hs r hr
    obtain ⟨k', hk', h⟩ := executes_of_req σ hr hmem
    refine ⟨k', ?_, h⟩
    have : max t σ.gst = t := max_eq_left hg
    omega

/-- `echo` has an admissible run in which it executes a command: the
model is not vacuous either. -/
theorem echo_nonvacuous :
    Admissible (soloRun (∅ : Finset (Fin 1)) ((), true) : Run echo) ∧
    (soloRun (∅ : Finset (Fin 1)) ((), true) : Run echo).executesAt 0 ((), true) 1 := by
  refine ⟨soloRun.admissible _ _ (by simp), by simp [soloRun], by simp [Run.execList, soloRun], ?_⟩
  intro j hj
  obtain rfl : j = 0 := by omega
  simp [Run.execList, soloRun]

/-- The lower bound applies to `echo`, whose `hspec` holds: `n = 1 ≥ 5·0+1`. -/
theorem echo_bound : 5 * echo.f + 1 ≤ echo.n :=
  fast_lower_bound_exec echo spec (x := ((), true)) (y := ((), false))
    ⟨by decide, show lbC true false from fun h => Bool.noConfusion h⟩ (by decide)

end WitnessExec

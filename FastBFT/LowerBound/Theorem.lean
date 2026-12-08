import FastBFT.LowerBound.Contradiction

/-!
# The lower bound: `n ≥ 5f+1`

> **Theorem (Fast BFT lower bound, `thm:leaderless-lower-bound`).**
> Any deterministic Fast BFT SMR protocol requires `n ≥ 5f+1`
> replicas.

`fast_lower_bound` below states this for every `Protocol`: a
deterministic protocol whose executions satisfy
`Trace.WeakFastBFTSMR`, which the paper's Fast BFT SMR
implies (`Trace.FastBFTSMR.weak`, `FastBFT.Model`). It does so
under two hypotheses that the paper leaves implicit:

* `M.Realizable`: the adversary can realize the executions the paper
  constructs (Worlds 1–5). This abstract form assumes their existence;
  `Exec.realizable` proves it by the paper's construction, for any
  protocol given as a state machine (`Exec.fast_lower_bound_exec`).
* two conflicting commands `x`, `y` with distinct payloads ("Fix two
  valid conflicting commands `x` and `y`"). Without conflicting
  commands, no ordering is ever needed and the bound fails.

To check the statement, a reader needs `FastBFT.Model` (the system,
traces, properties and specifications), `Protocol` (the unknown
protocol), `Setup` (the fixed data) and the five `World*Data`
structures (what `Realizable` asserts). The proofs are
checked by Lean.
-/

namespace FastBFT.LowerBound

/-- **The adversary can realize the executions of the proof.** For
every choice of the fixed data (`Setup`: partition `A`–`E` into parts of
size `≤ f`, replicas `a ∈ A`, `b ∈ B`, `c ∈ C`, commands `x`, `y`), there
are executions

* `run_1`, `run_5` (`World1Data`, `World5Data`): timely, `E`
  (resp. `D`) Byzantine, `x` (resp. `y`) the only command submitted;
* `run_3` (`World3Data`): `A` Byzantine, `x` and `y` both submitted (the
  paper's schedule: `B ∪ D` receive `x` first, `C ∪ E` receive `y`
  first);

and, for these, executions

* `run_2` (`World2Data`): `C` Byzantine, `a` cannot distinguish it from
  `run_1` through time `2Δ`, nor `b` from `run_3` through round `R`
  (the round of `b`'s first execution of `x` or `y` in `run_3`);
* `run_4` (`World4Data`): symmetrically, `B` Byzantine, `a` vs `run_5`,
  `c` vs `run_3` through round `S`.

The paper constructs `run_2` (resp. `run_4`) by having the Byzantine
`C` (resp. `B`) equivocate: toward `A` as in `run_1` (resp. `run_5`),
toward the others as in `run_3`.

`run_1`, `run_3`, `run_5` are existentially quantified (the adversary
chooses them, as the paper does); `run_2`, `run_4` must exist for the
chosen ones. When `n ≥ 5f+1` there is no `Setup`, and `Realizable` holds
trivially: its content is the case `n ≤ 5f`. -/
def Protocol.Realizable (M : Protocol) : Prop :=
  ∀ F : Setup M, ∃ (W1 : World1Data F) (W5 : World5Data F) (W3 : World3Data F),
    (∀ R, M.FirstExec W3.run3 F.b F.x (M.payload F.y) R →
      Nonempty (World2Data (F := F) W1.run1 W3.run3 R)) ∧
    (∀ S, M.FirstExec W3.run3 F.c F.y (M.payload F.x) S →
      Nonempty (World4Data (F := F) W5.run5 W3.run3 S))

/-- **Theorem (Fast BFT lower bound).** A deterministic protocol
satisfying (weak) Fast BFT SMR, over a state machine with two
conflicting commands, in which the adversary can realize the executions
of the proof, has `n ≥ 5f+1` replicas. -/
theorem fast_lower_bound (M : Protocol) (hM : M.Realizable)
    {x y : M.Cmd} (hxy : M.conflicts x y) (hpxy : M.payload x ≠ M.payload y) :
    5 * M.f + 1 ≤ M.n := by
  by_contra h
  obtain ⟨F⟩ := Setup.exists_setup M (by omega) hxy hpxy
  obtain ⟨W1, W5, W3, h2, h4⟩ := hM F
  obtain ⟨R, hR⟩ := W3.exists_R
  obtain ⟨S, hS⟩ := W3.exists_S
  obtain ⟨W2⟩ := h2 R hR
  obtain ⟨W4⟩ := h4 S hS
  exact worlds_contradiction W1 W5 W3 R hR S hS W2 W4

end FastBFT.LowerBound

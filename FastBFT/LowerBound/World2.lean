import FastBFT.LowerBound.World3

/-!
# World 2

"World 2 (`run_2`). In `run_2`, replicas in `C` are Byzantine … The
Byzantine replicas in `C` equivocate as follows. Toward replicas in
`A`, they behave exactly as the correct replicas in `C` behave in
`run_1` through time `2Δ` … Toward replicas outside `A`, they behave
exactly as the correct replicas in `C` behave in `run_3` through time
`RΔ` … Since replica `a` executes `x` before `y` in `run_2`, by
liveness and safety, replica `b` must also execute both commands in
the same order in `run_2`. Since replica `b` has identical timed
histories in `run_2` and `run_3` through `RΔ`, replica `b` must execute
`x` in round `R` in `run_2`. Since replica `b` did not execute `y`
before round `R` in `run_2`, it did not do so in `run_3` either.
Therefore, `b` executes `x` before `y` in `run_3`."

Commands are `(id, payload)` pairs, and Liveness only guarantees that a
correct client's *payload* is executed, possibly in a resubmitted
command. The argument therefore tracks the command `x` itself (which `a`
executes by time `2Δ`, by optimal latency in `run_1`) against *every*
command with `y`'s payload: by Liveness (relay), any such command `b`
executes, `a` executes too, after time `2Δ`; by Safety, `b` then
executes `x` before it (`World2Data.x_before_payload_y`). So `b`'s first
execution of `x` or of a `y`-payload command, in round `R`, is of `x`,
and `b` executes `x` before every `y`-payload command it executes up to
the end of round `R`.

Indistinguishability is stated as the paper states it: `a` through the
*time* `2Δ` (`Agree`), `b` through the *round* `R`, i.e. with the same
steps `K^{b}_{run_2} = K^{b}_{run_3}` for `K ≤ R` (`SameSteps`).

As for the other worlds, `run_2`'s existence — including the two
indistinguishability facts the paper argues in prose ("the first/second
indistinguishability holds because…") — is described by `World2Data` and
asserted by `Protocol.Realizable`; everything else in this file (the
whole chain down to "`b` executes `x` before `y` in `run_3`") is derived
from the specification and determinism of `Protocol`. `World2Data` is
parametrized directly by the raw `run1`/`run3` executions (rather than
by `World1Data`/`World3Data` themselves), with the facts
`b_x_before_y_in_run3` needs about them (`W1.a_executes_x`,
`W3.exists_R`, etc.) passed in explicitly. The
paper's "both commands are submitted in `run_2`" is not needed: only
Liveness (relay) is used here.
-/

namespace FastBFT.LowerBound

variable {M : Protocol} {F : Setup M}

/-- World 2: `run_2` exists, with `C` Byzantine, and — the two facts the
paper's "indistinguishability" paragraphs establish — `a` cannot
distinguish it from `run1` through time `2Δ`, and (for the given `R`,
`b`'s first-execution round in `run3`) `b` takes the same steps as in
`run3` in rounds `1, …, R`. -/
structure World2Data (run1 run3 : M.Execution) (R : ℕ) where
  run2 : M.Execution
  hByz : M.Byz run2 = F.C
  /-- Finitely many commands are submitted (the premise of Liveness). -/
  hFin : M.FinitelySubmitted run2
  hAgreeA : M.Agree run2 run1 F.a (2 * M.Δ)
  hAgreeB : M.SameSteps run2 run3 F.b R

variable {run1 run3 : M.Execution} {R : ℕ} (W2 : World2Data (F := F) run1 run3 R)

theorem World2Data.a_correct : F.a ∉ M.Byz W2.run2 := by
  rw [W2.hByz]; exact fun h => (Finset.disjoint_left.mp F.disjAC F.ha) h

theorem World2Data.b_correct : F.b ∉ M.Byz W2.run2 := by
  rw [W2.hByz]; exact fun h => (Finset.disjoint_left.mp F.disjBC F.hb) h

/-- In `run_2`, `b` executes `x` before any command with `y`'s payload:
`a` executes `x` by time `2Δ` and every `y`-payload command after time
`2Δ` (as in `run_1`); `b` executes both and, by Safety, cannot order them
the other way. -/
theorem World2Data.x_before_payload_y
    (hAx1 : ∃ k ≤ 2 * M.Δ, M.executesAt run1 F.a F.x k)
    (hAny1 : ∀ k, ¬ M.execsPayload run1 F.a (M.payload F.y) k)
    {c k} (hc : M.payload c = M.payload F.y) (hbc : M.executesAt W2.run2 F.b c k) :
    ∃ bx ≤ k, M.executesAt W2.run2 F.b F.x bx ∧ M.execBefore W2.run2 F.b F.x c := by
  -- `a` executes `x` at some time `kx ≤ 2` in `run_2` (transferred from `run1`).
  obtain ⟨kx, hkx, hAx1⟩ := hAx1
  have hAx2 : M.executesAt W2.run2 F.a F.x kx := (M.determinism W2.hAgreeA hkx).mpr hAx1
  -- By Liveness (relay), `a` executes `c` too, necessarily after time `2Δ`.
  obtain ⟨k0, hk0⟩ := M.relay W2.hFin W2.b_correct hbc W2.a_correct
  have hk0gt : 2 * M.Δ < k0 := by
    by_contra hle; push Not at hle
    exact hAny1 k0 ((M.execsPayload_iff W2.hAgreeA hle).mp ⟨c, hc, hk0⟩)
  have haxc : M.execBefore W2.run2 F.a F.x c := M.execBefore_of_lt hAx2 hk0 (by omega)
  -- and `b` executes `x`.
  obtain ⟨bx, hbx⟩ := M.relay W2.hFin W2.a_correct hAx2 W2.b_correct
  have hconf := F.conflicts_x_of_payload_y hc
  -- `b` orders `x` and `c`; by Safety, as `a` does.
  have hbxc : M.execBefore W2.run2 F.b F.x c := by
    rcases M.execBefore_total W2.b_correct hbx hbc hconf.1 with h | h
    · exact h
    · exact (M.order_agree W2.a_correct W2.b_correct hconf hAx2 hk0 hbx hbc haxc h).elim
  exact ⟨bx, M.execBefore_le hbxc hbx hbc, hbx, hbxc⟩

/-- **Conclusion of World 2**, given the facts about `run1`/`run3` it
needs: `a` executes `x` by time `2Δ` and never executes a `y`-payload
command in `run1` (`World1Data`); `R` is `b`'s first round of executing
`x` or a `y`-payload command in `run3` (`World3Data`). Conclusion: in
`run_3`, `b` executes `x` in round `R`, before every `y`-payload command
it executes. -/
theorem World2Data.b_x_before_y_in_run3 (W2 : World2Data (F := F) run1 run3 R)
    (hAx1 : ∃ k ≤ 2 * M.Δ, M.executesAt run1 F.a F.x k)
    (hAny1 : ∀ k, ¬ M.execsPayload run1 F.a (M.payload F.y) k)
    (hR : M.FirstExec run3 F.b F.x (M.payload F.y) R) :
    ∃ bx, M.InRound bx R ∧ M.executesAt run3 F.b F.x bx ∧
      ∀ c k, M.payload c = M.payload F.y → M.executesAt run3 F.b c k →
        M.execBefore run3 F.b F.x c := by
  -- Transfer `R`'s defining property from `run3` to `run_2`.
  obtain ⟨⟨k, hkR, hR1⟩, hRmin⟩ := M.firstExec_transfer W2.hAgreeB hR
  -- `b` executes `x` in round `R` in `run_2`: if `b` executes a
  -- `y`-payload command there, it executes `x` no later, and not before
  -- round `R`.
  obtain ⟨bx, hbxR, hbx⟩ : ∃ bx, M.InRound bx R ∧ M.executesAt W2.run2 F.b F.x bx := by
    rcases hR1 with h | ⟨c, hc, h⟩
    · exact ⟨k, hkR, h⟩
    · obtain ⟨bx, hbx, hx, -⟩ := W2.x_before_payload_y hAx1 hAny1 hc h
      refine ⟨bx, ⟨?_, lt_of_le_of_lt hbx hkR.2⟩, hx⟩
      by_contra hlt
      exact (hRmin bx (by omega)).1 hx
  -- Through round `R`, that is, through time `RΔ - 1`, `b` cannot tell
  -- `run_2` from `run_3`.
  have hend : bx ≤ R * M.Δ - 1 := by have := hbxR.2; omega
  have hag := W2.hAgreeB.agree (k := R * M.Δ - 1) (by have := hbxR.2; omega)
  have hbx3 : M.executesAt run3 F.b F.x bx := (M.determinism hag hend).mp hbx
  refine ⟨bx, hbxR, hbx3, fun c k hc hck => ?_⟩
  rcases le_or_gt k (R * M.Δ - 1) with hle | hlt
  · -- Through round `R`, `b`'s order is the same as in `run_2`.
    have hck2 : M.executesAt W2.run2 F.b c k := (M.determinism hag hle).mpr hck
    obtain ⟨-, -, -, hbefore⟩ := W2.x_before_payload_y hAx1 hAny1 hc hck2
    exact (M.determinism_order hag hend hle hbx hck2).mp hbefore
  · -- After round `R`, `c` comes after `x`.
    exact M.execBefore_of_lt hbx3 hck (by omega)

end FastBFT.LowerBound

import FastBFT.LowerBound.World2

/-!
# World 4

"World 4 (`run_4`). The construction is symmetric to `run_2`. The
Byzantine replicas in `B` equivocate as follows. Toward replicas in
`A`, they behave exactly as the correct replicas in `B` behave in
`run_5` through time `2Δ` … Toward replicas outside `A`, they behave
exactly as the correct replicas in `B` behave in `run_3` through time
`SΔ` … Replica `a` executes `y` before `x` in `run_4`. By liveness and
safety, replica `c` must also execute both commands in this order in
`run_4`. Since `c` has identical timed histories in `run_4` and `run_3`
through `SΔ`, it must execute `y` in round `S` in `run_4`. Since `c`
did not execute `x` before round `S` in `run_4`, it did not do so in
`run_3` either. Therefore, `c` executes `y` before `x` in `run_3`."

Exactly `World2Data.b_x_before_y_in_run3`, with `B ↔ C`, `b ↔ c`,
`x ↔ y`, `run1 ↔ run5`, `R ↔ S` swapped throughout.
-/

namespace FastBFT.LowerBound

variable {M : Protocol} {F : Setup M}

/-- World 4: `run_4` exists, with `B` Byzantine, `a` unable to
distinguish it from `run5` through time `2Δ`, and (for `S`, `c`'s
first-execution round in `run3`) `c` taking the same steps as in `run3`
in rounds `1, …, S`. -/
structure World4Data (run5 run3 : M.Execution) (S : ℕ) where
  run4 : M.Execution
  hByz : M.Byz run4 = F.B
  /-- Finitely many commands are submitted (the premise of Liveness). -/
  hFin : M.FinitelySubmitted run4
  hAgreeA : M.Agree run4 run5 F.a (2 * M.Δ)
  hAgreeC : M.SameSteps run4 run3 F.c S

variable {run5 run3 : M.Execution} {S : ℕ} (W4 : World4Data (F := F) run5 run3 S)

theorem World4Data.a_correct : F.a ∉ M.Byz W4.run4 := by
  rw [W4.hByz]; exact Finset.disjoint_left.mp F.disjAB F.ha
theorem World4Data.c_correct : F.c ∉ M.Byz W4.run4 := by
  rw [W4.hByz]; exact Finset.disjoint_right.mp F.disjBC F.hc

/-- In `run_4`, `c` executes `y` before any command with `x`'s payload. -/
theorem World4Data.y_before_payload_x
    (hAy5 : ∃ k ≤ 2 * M.Δ, M.executesAt run5 F.a F.y k)
    (hAnx5 : ∀ k, ¬ M.execsPayload run5 F.a (M.payload F.x) k)
    {c k} (hc : M.payload c = M.payload F.x) (hcc : M.executesAt W4.run4 F.c c k) :
    ∃ cy ≤ k, M.executesAt W4.run4 F.c F.y cy ∧ M.execBefore W4.run4 F.c F.y c := by
  obtain ⟨ky, hky, hAy5⟩ := hAy5
  have hAy4 : M.executesAt W4.run4 F.a F.y ky := (M.determinism W4.hAgreeA hky).mpr hAy5
  obtain ⟨k0, hk0⟩ := M.relay W4.hFin W4.c_correct hcc W4.a_correct
  have hk0gt : 2 * M.Δ < k0 := by
    by_contra hle; push Not at hle
    exact hAnx5 k0 ((M.execsPayload_iff W4.hAgreeA hle).mp ⟨c, hc, hk0⟩)
  have hayc : M.execBefore W4.run4 F.a F.y c := M.execBefore_of_lt hAy4 hk0 (by omega)
  obtain ⟨cy, hcy⟩ := M.relay W4.hFin W4.a_correct hAy4 W4.c_correct
  have hconf := F.conflicts_y_of_payload_x hc
  have hcyc : M.execBefore W4.run4 F.c F.y c := by
    rcases M.execBefore_total W4.c_correct hcy hcc hconf.1 with h | h
    · exact h
    · exact (M.order_agree W4.a_correct W4.c_correct hconf hAy4 hk0 hcy hcc hayc h).elim
  exact ⟨cy, M.execBefore_le hcyc hcy hcc, hcy, hcyc⟩

/-- **Conclusion of World 4**: in `run_3`, `c` executes `y` in round
`S`, before every `x`-payload command it executes. -/
theorem World4Data.c_y_before_x_in_run3 (W4 : World4Data (F := F) run5 run3 S)
    (hAy5 : ∃ k ≤ 2 * M.Δ, M.executesAt run5 F.a F.y k)
    (hAnx5 : ∀ k, ¬ M.execsPayload run5 F.a (M.payload F.x) k)
    (hS : M.FirstExec run3 F.c F.y (M.payload F.x) S) :
    ∃ cy, M.InRound cy S ∧ M.executesAt run3 F.c F.y cy ∧
      ∀ c k, M.payload c = M.payload F.x → M.executesAt run3 F.c c k →
        M.execBefore run3 F.c F.y c := by
  obtain ⟨⟨k, hkS, hS1⟩, hSmin⟩ := M.firstExec_transfer W4.hAgreeC hS
  obtain ⟨cy, hcyS, hcy⟩ : ∃ cy, M.InRound cy S ∧ M.executesAt W4.run4 F.c F.y cy := by
    rcases hS1 with h | ⟨c, hc, h⟩
    · exact ⟨k, hkS, h⟩
    · obtain ⟨cy, hcy, hy, -⟩ := W4.y_before_payload_x hAy5 hAnx5 hc h
      refine ⟨cy, ⟨?_, lt_of_le_of_lt hcy hkS.2⟩, hy⟩
      by_contra hlt
      exact (hSmin cy (by omega)).1 hy
  have hend : cy ≤ S * M.Δ - 1 := by have := hcyS.2; omega
  have hag := W4.hAgreeC.agree (k := S * M.Δ - 1) (by have := hcyS.2; omega)
  have hcy3 : M.executesAt run3 F.c F.y cy := (M.determinism hag hend).mp hcy
  refine ⟨cy, hcyS, hcy3, fun c k hc hck => ?_⟩
  rcases le_or_gt k (S * M.Δ - 1) with hle | hlt
  · have hck4 : M.executesAt W4.run4 F.c c k := (M.determinism hag hle).mpr hck
    obtain ⟨-, -, -, hbefore⟩ := W4.y_before_payload_x hAy5 hAnx5 hc hck4
    exact (M.determinism_order hag hend hle hcy hck4).mp hbefore
  · exact M.execBefore_of_lt hcy3 hck (by omega)

end FastBFT.LowerBound

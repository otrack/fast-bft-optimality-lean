import FastBFT.LowerBound.World4

/-!
# The contradiction in `run_3`

"We have established that in `run_3` replica `b` executes `x` before
`y`, while replica `c` executes `y` before `x`. Since both replicas are
correct, `run_3` violates the Safety property of BFT SMR, a
contradiction." This file assembles Worlds 1–5 (`World1Data` through
`World4Data`) into that contradiction (`worlds_contradiction`): the
cycle `x <_b y <_c x` in the *same* execution `run_3` contradicts Safety
(`Protocol.order_agree`).

The headline theorem, `fast_lower_bound` (`Theorem.lean`), derives
`n ≥ 5f+1` from it.
-/

namespace FastBFT.LowerBound

variable {M : Protocol} {F : Setup M}

/-- **The contradiction.** Given a `Setup` (the partition and fixed
replicas/commands) and the five worlds of `5f+1-lower-bound.tex`,
`False`. -/
theorem worlds_contradiction
    (W1 : World1Data F) (W5 : World5Data F) (W3 : World3Data F)
    (R : ℕ) (hRprop : M.FirstExec W3.run3 F.b F.x (M.payload F.y) R)
    (S : ℕ) (hSprop : M.FirstExec W3.run3 F.c F.y (M.payload F.x) S)
    (W2 : World2Data (F := F) W1.run1 W3.run3 R)
    (W4 : World4Data (F := F) W5.run5 W3.run3 S) :
    False := by
  -- World 2's conclusion: in `run_3`, `b` executes `x` before every
  -- `y`-payload command it executes.
  obtain ⟨_, -, hbx, hbxy⟩ := W2.b_x_before_y_in_run3 W1.a_executes_x W1.a_not_executes_y hRprop
  -- World 4's conclusion: in `run_3`, `c` executes `y` before every
  -- `x`-payload command it executes.
  obtain ⟨_, -, hcy, hcyx⟩ := W4.c_y_before_x_in_run3 W5.a_executes_y W5.a_not_executes_x hSprop
  -- By Liveness (relay), `b` also executes `y` and `c` also executes `x`.
  obtain ⟨ky, hby⟩ := M.relay W3.hFin W3.c_correct hcy W3.b_correct
  obtain ⟨kx, hcx⟩ := M.relay W3.hFin W3.b_correct hbx W3.c_correct
  -- `b` executes `x` before `y`, but `c` executes `y` before `x`: a
  -- cycle in the correct replicas' execution order, violating Safety.
  exact M.order_agree W3.b_correct W3.c_correct F.hxy hbx hby hcx hcy
    (hbxy F.y ky rfl hby) (hcyx F.x kx rfl hcx)

end FastBFT.LowerBound

import FastBFT.LowerBound.Setup

/-!
# World 1 and World 5

"World 1 (`run_1`). This execution is timely. Replicas in `E` are
Byzantine … a correct client `cl_x` submits the valid command `x` at
time `0` and no other command is submitted. Every replica in
`A∪B∪C∪D` receives `x` at exactly time `Δ` … Therefore, by optimal
execution latency, every correct replica in `A∪B∪C∪D` executes `x` by
time `2Δ`. In particular, replica `a` executes `x` by time `2Δ`."
World 5 is symmetric (`D` Byzantine, command `y`, `A∪B∪C∪E`).

The *existence* of an execution realizing a stated Byzantine
set/message-delivery pattern is a fact about the adversary/scheduler
(any partially-synchronous BFT execution model lets the adversary
realize any admissible failure-and-timing pattern), not about the
unknown protocol. So each world's existence is described by a structure
(`World1Data`/`World5Data`, matching the paper's own prose
construction), asserted by `Protocol.Realizable` (`Theorem.lean`), and
its *consequences* are derived as checked content: by optimal solo
latency (`Protocol.solo_latency`), `a` executes `x` (resp. `y`) by time
`2Δ`; by External Validity (`Protocol.validity`), it never executes a
command with the other payload. Worlds 2–4 follow the same pattern.
-/

namespace FastBFT.LowerBound

variable {M : Protocol} (F : Setup M)

/-- World 1: `run_1` exists, with `E` Byzantine and GST `= 0` (the
execution is timely), in which a correct client submits `x` in time `0`
and no other command is ever submitted. (The paper also states when
replicas receive `x`; Optimal Execution Latency is measured from the
submission, so that is not needed here.) -/
structure World1Data where
  run1 : M.Execution
  hByz : M.Byz run1 = F.E
  hGST : M.gst run1 = 0
  hClientX : M.correctClient run1 F.x
  hSubX : M.submittedAt run1 F.x 0
  hOnlyX : ∀ z t, M.submittedAt run1 z t → z = F.x

/-- World 5: `run_5` exists, with `D` Byzantine and GST `= 0`, in which a
correct client submits `y` in time `0` and no other command is ever
submitted. -/
structure World5Data where
  run5 : M.Execution
  hByz : M.Byz run5 = F.D
  hGST : M.gst run5 = 0
  hClientY : M.correctClient run5 F.y
  hSubY : M.submittedAt run5 F.y 0
  hOnlyY : ∀ z t, M.submittedAt run5 z t → z = F.y

variable {F}

/-- `a` is correct (not Byzantine) in `run_1` (`E` is Byzantine there,
and `a ∈ A` is disjoint from `E`). -/
theorem World1Data.a_correct (W1 : World1Data F) : F.a ∉ M.Byz W1.run1 := by
  rw [W1.hByz]; exact F.a_not_mem_E

/-- Consequence of Optimal (solo) Execution Latency: `a` executes `x` by
time `2Δ` in `run_1`. -/
theorem World1Data.a_executes_x (W1 : World1Data F) :
    ∃ k ≤ 2 * M.Δ, M.executesAt W1.run1 F.a F.x k := by
  obtain ⟨k, hk, h⟩ := M.solo_latency (by rw [W1.hGST])
    W1.hClientX W1.hSubX W1.hOnlyX W1.a_correct
  exact ⟨k, by omega, h⟩

/-- `a` is correct in `run_5` (`D` is Byzantine there). -/
theorem World5Data.a_correct (W5 : World5Data F) : F.a ∉ M.Byz W5.run5 := by
  rw [W5.hByz]; exact F.a_not_mem_D

/-- Consequence of Optimal (solo) Execution Latency: `a` executes `y` by
time `2Δ` in `run_5`. -/
theorem World5Data.a_executes_y (W5 : World5Data F) :
    ∃ k ≤ 2 * M.Δ, M.executesAt W5.run5 F.a F.y k := by
  obtain ⟨k, hk, h⟩ := M.solo_latency (by rw [W5.hGST])
    W5.hClientY W5.hSubY W5.hOnlyY W5.a_correct
  exact ⟨k, by omega, h⟩

/-- Since `run_1` only ever submits `x` (`hOnlyX`), external validity
rules out `a` ever executing a command with `y`'s payload there — used
later (World 2) to pin `a`'s execution order. -/
theorem World1Data.a_not_executes_y (W1 : World1Data F) :
    ∀ k, ¬ M.execsPayload W1.run1 F.a (M.payload F.y) k := by
  rintro k ⟨c, hc, hexec⟩
  obtain ⟨t, hsub⟩ := M.validity W1.a_correct hexec
  obtain rfl := W1.hOnlyX c t hsub
  exact F.hpxy hc

/-- Symmetrically for `run_5`: `a` never executes a command with `x`'s
payload there. -/
theorem World5Data.a_not_executes_x (W5 : World5Data F) :
    ∀ k, ¬ M.execsPayload W5.run5 F.a (M.payload F.x) k := by
  rintro k ⟨c, hc, hexec⟩
  obtain ⟨t, hsub⟩ := M.validity W5.a_correct hexec
  obtain rfl := W5.hOnlyY c t hsub
  exact F.hpxy hc.symm

end FastBFT.LowerBound

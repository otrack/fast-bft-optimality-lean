import FastBFT.LowerBound.World1World5

/-!
# World 3

"World 3 (`run_3`). Replicas in `A` are Byzantine … Commands `x` and
`y` are submitted … The adversary delays messages from clients so that
replicas in `B ∪ D` receive `x` at time `Δ` and `y` at time `2Δ`.
Conversely, replicas in `C ∪ E` receive `y` at time `Δ` and `x` at time
`2Δ` … by liveness, all correct replicas eventually execute both `x`
and `y`. Let `R` (respectively `S`) be the first round at which
replica `b` (resp., `c`) executes a command, either `x` or `y`."

Liveness only guarantees that `b` executes *some* command with `y`'s
payload (possibly a resubmission of `y`), so `R` is the first round in
which `b` executes `x` or a command with `y`'s payload; symmetrically for
`c`, with `y` and `x`'s payload (`Protocol.FirstExec`).

`run_3`'s existence (Byzantine set, submitted commands) is, as for
Worlds 1 and 5, a fact about the adversary/scheduler, described by
`World3Data` and asserted by `Protocol.Realizable`. Liveness then gives
that `b` eventually executes a command with `y`'s payload, so the round
of `b`'s *first* execution of `x` or of such a command, `R`, exists — a
derivation (`exists_first_round`, `Protocol.inRound_div`), not a further
hypothesis. (The paper writes
`R ≤ S` "without loss of generality"; we do not need that WLOG here,
since Worlds 2 and 4 below are symmetric in `b`/`c` and `R`/`S`
already, each only ever referring to its own time.)
-/

namespace FastBFT.LowerBound

variable {M : Protocol} {F : Setup M}

/-- Given a nonempty set of times satisfying `P`, the *first* one:
`P` holds there, and nowhere earlier. -/
theorem exists_first_round {P : ℕ → Prop} (h : ∃ k, P k) :
    ∃ R, P R ∧ ∀ k < R, ¬ P k := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun k hk => Nat.find_min h hk⟩

/-- World 3: `run_3` exists, with `A` Byzantine and both `x` and `y`
submitted by correct clients.

The paper's schedule (`B ∪ D` receive `x` then `y` at times `Δ`, `2Δ`;
`C ∪ E` receive `y` then `x`) is not a field: the proof only uses it
through Worlds 2 and 4, whose indistinguishability facts (`Agree`) it
justifies. It is how the adversary builds the `run_3` that `Realizable`
asserts to exist; for runs of an automaton, the paper's formula for
`run_3`'s first two rounds is `Exec.run3_steps_round_1` and
`Exec.run3_steps_round_2`. -/
structure World3Data (F : Setup M) where
  run3 : M.Execution
  hByz : M.Byz run3 = F.A
  /-- Finitely many commands are submitted (the premise of Liveness). -/
  hFin : M.FinitelySubmitted run3
  hSubX : M.submitted run3 F.x
  hSubY : M.submitted run3 F.y

variable (W3 : World3Data F)

theorem World3Data.b_correct : F.b ∉ M.Byz W3.run3 := by rw [W3.hByz]; exact F.b_not_mem_A
theorem World3Data.c_correct : F.c ∉ M.Byz W3.run3 := by rw [W3.hByz]; exact F.c_not_mem_A

/-- By Liveness (submission), `b` eventually executes some command with
`y`'s payload. -/
theorem World3Data.b_execs_y : ∃ k, M.execsPayload W3.run3 F.b (M.payload F.y) k := by
  obtain ⟨y', k, hy', h⟩ := M.submit W3.hFin W3.hSubY W3.b_correct
  exact ⟨k, y', hy', h⟩

/-- By Liveness (submission), `c` eventually executes some command with
`x`'s payload. -/
theorem World3Data.c_execs_x : ∃ k, M.execsPayload W3.run3 F.c (M.payload F.x) k := by
  obtain ⟨x', k, hx', h⟩ := M.submit W3.hFin W3.hSubX W3.c_correct
  exact ⟨k, x', hx', h⟩

/-- The round of a first time is a first round: if `k₀` is the first
time at which `P` holds, then `P` holds in round `k₀ / Δ + 1` and at no
time before it. -/
theorem exists_first_round_of_time {P : ℕ → Prop} (h : ∃ k, P k) :
    ∃ R, (∃ k, M.InRound k R ∧ P k) ∧ ∀ k < (R - 1) * M.Δ, ¬ P k := by
  obtain ⟨k₀, hk₀, hmin⟩ := exists_first_round h
  have hR := M.inRound_div k₀
  exact ⟨k₀ / M.Δ + 1, ⟨k₀, hR, hk₀⟩, fun k hk => hmin k (lt_of_lt_of_le hk hR.1)⟩

/-- `R`: the first round in which `b` executes `x` or a command with
`y`'s payload in `run_3`. -/
theorem World3Data.exists_R : ∃ R, M.FirstExec W3.run3 F.b F.x (M.payload F.y) R := by
  obtain ⟨R, hR, hRmin⟩ :=
    exists_first_round_of_time (M := M) (P := fun k => M.executesAt W3.run3 F.b F.x k ∨
      M.execsPayload W3.run3 F.b (M.payload F.y) k)
      (W3.b_execs_y.imp (fun _ h => Or.inr h))
  exact ⟨R, hR, fun k hk => not_or.mp (hRmin k hk)⟩

/-- `S`: the first round in which `c` executes `y` or a command with
`x`'s payload in `run_3`. -/
theorem World3Data.exists_S : ∃ S, M.FirstExec W3.run3 F.c F.y (M.payload F.x) S := by
  obtain ⟨S, hS, hSmin⟩ :=
    exists_first_round_of_time (M := M) (P := fun k => M.executesAt W3.run3 F.c F.y k ∨
      M.execsPayload W3.run3 F.c (M.payload F.x) k)
      (W3.c_execs_x.imp (fun _ h => Or.inr h))
  exact ⟨S, hS, fun k hk => not_or.mp (hSmin k hk)⟩

end FastBFT.LowerBound

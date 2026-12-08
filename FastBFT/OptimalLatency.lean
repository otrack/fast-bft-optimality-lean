import FastBFT.Protocol
import FastBFT.FastPath

/-!
# Optimal Execution Latency for the `n ≥ 5f+1` protocol

**Theorem `optimistic-execution-latency`** (`5f+1-upper-bound-proofs.tex`,
§Optimal Execution Latency): after GST, a correct client's conflict-free
command submitted at `t` is executed by every correct replica by
`t + 2Δ` — Definition 3, exactly as stated in `FastBFT.Model`.

The proof is the generic fast-path argument `FastPath.Timing.optLatency`,
applied to the untimed observables of a `Protocol` (`Protocol.toBase`).
A `TimedProtocol P` is the timing information of the same execution `P`
describes (see `FastBFT.FastPath` for its fields).
-/

namespace FastBFT

/-- The untimed observables of `P` that the fast path uses. -/
def Protocol.toBase (P : Protocol) : FastPath.Base where
  toSystem := P.toSystem
  noop := P.noop
  noop_not_conflicts := P.noop_not_conflicts
  correct := P.correct
  hcorrect := P.hcorrect
  correctClient := P.correctClient
  fastVoteSent := P.fastVoteSent
  reqReceived := P.reqReceived
  committedLocally := P.committedLocally
  executes := P.executes
  execBefore := P.execBefore

/-- Timing information for the execution described by `P`. -/
abbrev TimedProtocol (P : Protocol) := FastPath.Timing P.toBase

/-- **Theorem (Optimal Execution Latency)** for the `n ≥ 5f+1` protocol. -/
theorem optimal_execution_latency (P : Protocol) (T : TimedProtocol P) :
    T.trace.OptLatency T.Δ T.gst :=
  T.optLatency

/-- **External validity, at most once** (Theorem `external-validity`,
second part): a correct replica executes each command at most once (the
`executed` guard of Algorithm `execute-committed`). -/
theorem at_most_once (P : Protocol) (T : TimedProtocol P) : T.trace.AtMostOnce :=
  T.atMostOnce

end FastBFT

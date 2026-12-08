import FastBFT.SevenF.Protocol
import FastBFT.FastPath

/-!
# Optimal Execution Latency for the `n ≥ 7f+1` protocol

"Optimal execution latency follows the same proof as Theorem
`optimistic-execution-latency`" (`7f+1-upper-bound-proofs.tex`): the
`7f+1` protocol only changes the recovery path, so its fast path is the
one formalized in `FastBFT.FastPath`, and the proof is literally the same
term as for the `5f+1` protocol (`FastBFT.optimal_execution_latency`).
-/

namespace FastBFT.SevenF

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

/-- **Theorem (Optimal Execution Latency)** for the `n ≥ 7f+1` protocol. -/
theorem optimal_execution_latency (P : Protocol) (T : TimedProtocol P) :
    T.trace.OptLatency T.Δ T.gst :=
  T.optLatency

/-- **External validity, at most once** (Theorem `external-validity`,
second part): a correct replica executes each command at most once (the
`executed` guard of Algorithm `execute-committed`). -/
theorem at_most_once (P : Protocol) (T : TimedProtocol P) : T.trace.AtMostOnce :=
  T.atMostOnce

end FastBFT.SevenF

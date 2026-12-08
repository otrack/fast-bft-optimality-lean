import FastBFT.LivenessFull
import FastBFT.OptimalLatency
import FastBFT.TraceSpec

/-!
# The `n ≥ 5f+1` protocol satisfies Definition 4

**Theorem `fast_bft_smr`**: under the hypotheses of the safety and
liveness theorems, the trace of every timed execution of the protocol
satisfies `Trace.FastBFTSMR` (`FastBFT.Model`), the specification
the lower bound is stated against. The instance-level theorems of this
development discharge `FastPath.Guarantees`; `FastBFT.TraceSpec` does
the rest.
-/

namespace FastBFT

variable (P : Protocol) [WellFoundedLT P.Id] {V : Views P}

/-- The instance-level guarantees of the protocol. -/
theorem guarantees (hvrp : VoteRequiresValidPropose P) (hexec : ExecutionAxioms P)
    (hlive : LivenessAxioms P V) (hresub : ResubmissionAxioms P) :
    FastPath.Guarantees P.toBase where
  exec_agree h h' := invariant_1 P hvrp (hexec.executes_commit h) (hexec.executes_commit h')
  order_agree hid hconf hr1 hr2 h1x h1y h2x h2y :=
    safety P hvrp hexec hid hconf hr1 hr2 h1x h1y h2x h2y
  order_trans hr h h' := hexec.execBefore_trans hr h h'
  order_irrefl h := hexec.execBefore_asymm h h
  relay hne hex _ hr' := liveness_executed P hvrp hlive hresub hexec hne hex hr'
  submit hcc hr hreq hne := liveness P hvrp hlive hresub hexec hne (Or.inr ⟨_, _, hr, hcc, hreq⟩)
  requested _ hex hne := commit_requested P hvrp hne (hexec.executes_commit hex)

/-- **Theorem (Fast BFT SMR)** for the `n ≥ 5f+1` protocol. -/
theorem fast_bft_smr (hvrp : VoteRequiresValidPropose P) (hexec : ExecutionAxioms P)
    (hlive : LivenessAxioms P V) (hresub : ResubmissionAxioms P) (T : TimedProtocol P) :
    T.trace.FastBFTSMR T.Δ T.gst :=
  T.fastBFTSMR (guarantees P hvrp hexec hlive hresub)

end FastBFT

import FastBFT.SevenF.LivenessFull
import FastBFT.SevenF.OptimalLatency
import FastBFT.TraceSpec

/-!
# The `n ≥ 7f+1` protocol satisfies Definition 4

The counterpart of `FastBFT.Specification`: the trace of every timed
execution satisfies `Trace.FastBFTSMR`.
-/

namespace FastBFT.SevenF

variable (P : Protocol) {good : P.Id → ℕ → Prop}

/-- The instance-level guarantees of the protocol. -/
theorem guarantees (hvrp : VoteRequiresValidPropose P) (hexec : ExecutionAxioms P)
    (hlive : LivenessAxioms P good) (hextra : LivenessExtraAxioms P) :
    FastPath.Guarantees P.toBase where
  exec_agree h h' := invariant_1 P hvrp (hexec.executes_commit h) (hexec.executes_commit h')
  order_agree hid hconf hr1 hr2 h1x h1y h2x h2y :=
    safety P hvrp hexec hid hconf hr1 hr2 h1x h1y h2x h2y
  order_trans hr h h' := hexec.execBefore_trans hr h h'
  order_irrefl h := hexec.execBefore_asymm h h
  relay _ hex _ hr' := executes_everywhere P hvrp hlive hextra (hexec.executes_commit hex) hr'
  submit _ hr hreq _ := liveness P hvrp hlive hextra hexec (Or.inr ⟨_, _, hr, hreq⟩)
  requested _ hex _ := by
    have hC := hexec.executes_commit hex
    obtain ⟨r0, x0, hr0, hreq⟩ := commit_implies_requested P hvrp hC
    exact ⟨r0, hr0, (commit_cmd_eq P hvrp hC hreq) ▸ hreq⟩

/-- **Theorem (Fast BFT SMR)** for the `n ≥ 7f+1` protocol. -/
theorem fast_bft_smr (hvrp : VoteRequiresValidPropose P) (hexec : ExecutionAxioms P)
    (hlive : LivenessAxioms P good) (hextra : LivenessExtraAxioms P) (T : TimedProtocol P) :
    T.trace.FastBFTSMR T.Δ T.gst :=
  T.fastBFTSMR (guarantees P hvrp hexec hlive hextra)

end FastBFT.SevenF

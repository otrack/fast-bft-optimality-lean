import FastBFT

/-!
# Axiom audit

Scratch file (not part of the `FastBFT` library) that runs `#print axioms`
on every top-level theorem, to confirm the whole development rests on
nothing but Lean's three standard axioms.
-/

section FastBFT
open FastBFT

-- Quorum combinatorics
#print axioms FastBFT.card_inter_ge_of_subset
#print axioms FastBFT.card_inter_ge
#print axioms FastBFT.card_inter_ge_three
#print axioms FastBFT.nonempty_of_card_pos
#print axioms FastBFT.FVEvidence_of_correct

-- Quorum-uniqueness lemmas (paper L25/L37/L50/L70)
#print axioms FastBFT.status_fastvote_unique
#print axioms FastBFT.status_vote_unique
#print axioms FastBFT.fast_vote_unique
#print axioms FastBFT.fast_vote_dependency

-- Induction on the view (paper L99, L164)
#print axioms FastBFT.valid_propose_implies_fast_votes
#print axioms FastBFT.fast_commit_propose_uniqueness

-- Invariant 1 / Agreement (paper L269-L353)
#print axioms FastBFT.vote_unique
#print axioms FastBFT.voted_value_preserved
#print axioms FastBFT.commit_cert_match
#print axioms FastBFT.fast_commit_cert_match
#print axioms FastBFT.invariant_1

-- Invariant 2 / Visibility (paper L388-L543)
#print axioms FastBFT.ne_noop_of_conflicts
#print axioms FastBFT.valid_propose_of_slow_commit
#print axioms FastBFT.fast_vote_conflict_propose
#print axioms FastBFT.vote_conflict_propose
#print axioms FastBFT.invariant_2

-- Theorem safety (paper L607)
#print axioms FastBFT.safety

-- Liveness (paper L766, L820, L878)
#print axioms FastBFT.someone_commits
#print axioms FastBFT.invariant3
#print axioms FastBFT.commit_dep
#print axioms FastBFT.commit_noop_progress
#print axioms FastBFT.commit_noop_deps
#print axioms FastBFT.commit_fastVoted
#print axioms FastBFT.commit_requested
#print axioms FastBFT.commit_payload
#print axioms FastBFT.bounded_retries
#print axioms FastBFT.edge_requested
#print axioms FastBFT.transitive_deps_committed
#print axioms FastBFT.executes_everywhere
#print axioms FastBFT.liveness_executed
#print axioms FastBFT.liveness

-- Optimal execution latency (paper Thm optimistic-execution-latency)
#print axioms FastBFT.System.conflicts_symm
#print axioms FastBFT.Trace.optSoloLatency_of_optLatency
#print axioms FastBFT.Trace.Safety.not_opposite
#print axioms FastBFT.Trace.Safety.pairwise
#print axioms FastBFT.FastPath.Timing.optLatency
#print axioms FastBFT.FastPath.Timing.atMostOnce
#print axioms FastBFT.at_most_once
#print axioms FastBFT.SevenF.at_most_once
#print axioms FastBFT.optimal_execution_latency

-- Definition 4 (Fast BFT SMR), end to end
#print axioms FastBFT.FastPath.Timing.safety
#print axioms FastBFT.FastPath.Timing.livenessRelay
#print axioms FastBFT.FastPath.Timing.livenessSubmit
#print axioms FastBFT.FastPath.Timing.noCreation
#print axioms FastBFT.FastPath.Timing.extValidity
#print axioms FastBFT.FastPath.Timing.fastBFTSMR
#print axioms FastBFT.guarantees
#print axioms FastBFT.fast_bft_smr

end FastBFT

section SevenF
open FastBFT.SevenF

#print axioms FastBFT.SevenF.FVEvidence_of_correct
#print axioms FastBFT.SevenF.status_fastvote_unique
#print axioms FastBFT.SevenF.status_vote_unique
#print axioms FastBFT.SevenF.fast_vote_unique
#print axioms FastBFT.SevenF.fast_vote_dependency
#print axioms FastBFT.SevenF.valid_propose_implies_fast_votes
#print axioms FastBFT.SevenF.fast_commit_propose_uniqueness
#print axioms FastBFT.SevenF.vote_unique
#print axioms FastBFT.SevenF.voted_value_preserved
#print axioms FastBFT.SevenF.commit_cert_match
#print axioms FastBFT.SevenF.fast_commit_cert_match
#print axioms FastBFT.SevenF.invariant_1
#print axioms FastBFT.SevenF.ne_noop_of_conflicts
#print axioms FastBFT.SevenF.valid_propose_of_slow_commit
#print axioms FastBFT.SevenF.fast_vote_conflict_propose
#print axioms FastBFT.SevenF.vote_conflict_propose
#print axioms FastBFT.SevenF.invariant_2
#print axioms FastBFT.SevenF.safety
#print axioms FastBFT.SevenF.invariant3
#print axioms FastBFT.SevenF.commit_dep
#print axioms FastBFT.SevenF.valid_propose_ne_noop
#print axioms FastBFT.SevenF.commit_cmd_eq
#print axioms FastBFT.SevenF.commit_implies_requested
#print axioms FastBFT.SevenF.edge_requested
#print axioms FastBFT.SevenF.transitive_deps_committed
#print axioms FastBFT.SevenF.executes_everywhere
#print axioms FastBFT.SevenF.liveness
#print axioms FastBFT.SevenF.optimal_execution_latency
#print axioms FastBFT.SevenF.guarantees
#print axioms FastBFT.SevenF.fast_bft_smr

end SevenF

section LowerBound
open FastBFT.LowerBound

#print axioms FastBFT.Trace.FastBFTSMR.weak
#print axioms FastBFT.LowerBound.Protocol.order_agree
#print axioms FastBFT.LowerBound.Protocol.sameSteps_iff
#print axioms FastBFT.LowerBound.Protocol.sameSteps_iff_agree
#print axioms FastBFT.LowerBound.Protocol.firstExec_transfer
#print axioms FastBFT.LowerBound.Exec.toProtocol_agree
#print axioms FastBFT.LowerBound.Exec.steps_round_1
#print axioms FastBFT.LowerBound.Exec.run3_steps_round_1
#print axioms FastBFT.LowerBound.Exec.run3_steps_round_2
#print axioms FastBFT.LowerBound.exists_five_way_partition
#print axioms FastBFT.LowerBound.Setup.exists_setup
#print axioms FastBFT.LowerBound.World1Data.a_executes_x
#print axioms FastBFT.LowerBound.World1Data.a_not_executes_y
#print axioms FastBFT.LowerBound.World5Data.a_executes_y
#print axioms FastBFT.LowerBound.World5Data.a_not_executes_x
#print axioms FastBFT.LowerBound.exists_first_round
#print axioms FastBFT.LowerBound.World3Data.exists_R
#print axioms FastBFT.LowerBound.World3Data.exists_S
#print axioms FastBFT.LowerBound.World2Data.b_x_before_y_in_run3
#print axioms FastBFT.LowerBound.World4Data.c_y_before_x_in_run3
#print axioms FastBFT.LowerBound.worlds_contradiction
#print axioms FastBFT.LowerBound.fast_lower_bound
-- Operational model of executions: `Realizable` discharged
#print axioms FastBFT.LowerBound.Exec.Run.inbox_eq
#print axioms FastBFT.LowerBound.Exec.Run.sequential
#print axioms FastBFT.LowerBound.Exec.Run.state_eq_of_agree
#print axioms FastBFT.LowerBound.Exec.Run.execBefore_iff_of_agree
#print axioms FastBFT.LowerBound.Exec.Automaton.toProtocol
#print axioms FastBFT.LowerBound.Exec.soloRun.admissible
#print axioms FastBFT.LowerBound.Exec.splitRun.admissible
#print axioms FastBFT.LowerBound.Exec.midRun.admissible
#print axioms FastBFT.LowerBound.Exec.midRun.agree_outer
#print axioms FastBFT.LowerBound.Exec.midRun.agree_inner
#print axioms FastBFT.LowerBound.Exec.realizable
#print axioms FastBFT.LowerBound.Exec.fast_lower_bound_exec

end LowerBound

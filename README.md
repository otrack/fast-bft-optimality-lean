# Optimality and Trade-offs in Fast BFT SMR: Lean formalization

A Lean 4 + Mathlib formalization of the results of the paper
*Optimality and Trade-offs in Fast BFT SMR* (DISC 2026):
[DISC proceedings (LIPIcs, vol. 397, article 6)](https://doi.org/10.4230/LIPIcs.DISC.2026.6)
· [extended version on arXiv](https://arxiv.org/abs/2608.19629).

| Paper (arXiv numbering) | Lean theorem |
|---|---|
| Theorem 7: any deterministic Fast BFT SMR protocol needs `n ≥ 5f+1` | `FastBFT.LowerBound.Exec.fast_lower_bound_exec` |
| Algorithms 1 and 2 implement Fast BFT SMR with `n ≥ 5f+1` | `FastBFT.fast_bft_smr` |
| Algorithm 3 implements Fast BFT SMR with `n ≥ 7f+1` | `FastBFT.SevenF.fast_bft_smr` |

All are proved with no `sorry` and no axiom beyond Lean's standard ones.

## Companion document

[`doc/lean-vs-paper.pdf`](doc/lean-vs-paper.pdf) is written for readers of
the paper and does not assume any knowledge of Lean. It explains what each
theorem states, what it assumes, and how it relates to the paper: the
statements are on page 2, every hypothesis is in Appendix A, and
Appendix C maps each result of the paper to its Lean declaration.

## Organization

| Path | Content |
|---|---|
| `FastBFT/Model.lean` | Shared by all three results: system, traces, and Definitions 1–4 (Safety, Liveness, External Validity, optimal execution latency, Fast BFT SMR). |
| `FastBFT/` | The `n ≥ 5f+1` protocol (Appendix B): |
| ↳ `Protocol.lean`, `Propose.lean` | the protocol as hypotheses on one execution; commits and valid proposals; |
| ↳ `QuorumBasics.lean`, `QuorumLemmas.lean`, `Induction.lean`, `FastCommitUniqueness.lean` | quorum lemmas (Lemmas 8–11), Lemmas 13 and 15; |
| ↳ `Agreement.lean`, `Visibility.lean`, `Safety.lean` | Invariants 1 and 2, Theorem 25 (Safety); |
| ↳ `Liveness.lean`, `LivenessFull.lean` | Invariant 3, Theorem 39 (Liveness); |
| ↳ `FastPath.lean`, `OptimalLatency.lean` | the timed fast path, Theorem 40 (optimal execution latency); |
| ↳ `TraceSpec.lean`, `Specification.lean` | from the execution to its trace; the main theorem `fast_bft_smr`. |
| `FastBFT/SevenF/` | The `n ≥ 7f+1` protocol (Appendix C), with the same structure. |
| `FastBFT/LowerBound/` | Theorem 7 (Section 6): |
| ↳ `Protocol.lean`, `Setup.lean`, `Partition.lean`, `World*.lean`, `Contradiction.lean`, `Theorem.lean` | the proof, for a protocol given by its executions; |
| ↳ `Exec/` | protocols as state machines, the five executions of the proof, and the main theorem `fast_lower_bound_exec`. |
| `Audit.lean` | Prints the axioms of the main declarations. |
| `Consistency.lean` | Example instances: the hypotheses of each theorem are not contradictory. |
| `doc/` | The companion document. |

Docstrings cite the paper's results by their LaTeX label (for instance
Lemma `bounded-retries`); Appendix C of the companion gives their arXiv
numbers.

## Checking the proof

With `elan` installed, at the root of the repository:

```
make verify   # reject sorry, build, audit axioms, check Consistency.lean
```

Toolchain: Lean `v4.33.1` (`lean-toolchain`), Mathlib `v4.33.1`
(`lakefile.toml`). On its first run, `make verify` fetches Mathlib's
compiled cache.

The companion builds with `latexmk -xelatex lean-vs-paper.tex` in `doc/`.
It reads the paper's numbers from the paper's LaTeX build in `../arxiv`,
which must be compiled first.

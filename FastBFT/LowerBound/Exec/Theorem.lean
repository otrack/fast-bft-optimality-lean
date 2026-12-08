import FastBFT.LowerBound.Exec.Runs
import FastBFT.LowerBound.Theorem

/-!
# The lower bound, without `Realizable`

`Protocol.Realizable` (`FastBFT.LowerBound.Theorem`) assumed that the
adversary can build the five worlds of `5f+1-lower-bound.tex`. For an
`Automaton`, this file *builds* them as admissible runs (`Exec.Runs`),
which proves `Realizable` (`realizable`). The headline theorem
`fast_lower_bound_exec` therefore has no hypothesis on the
adversary:

> Every deterministic protocol (`Automaton`) whose admissible runs all
> satisfy (weak) Fast BFT SMR, over a state machine with two
> conflicting commands with distinct payloads, has `n ≥ 5f+1`.

The worlds, for a `Setup` (parts `A`–`E`, each of size `≤ f`):

| World | Run | Byzantine |
|---|---|---|
| 1 | `soloRun E x` | `E` |
| 5 | `soloRun D y` | `D` |
| 3 | `splitRun A (B ∪ D) x y` | `A` |
| 2 | `midRun A C E x y run3 (R * Δ)` | `C` |
| 4 | `midRun A B D y x run3 (S * Δ)` | `B` |

`R` and `S` are rounds; `midRun` keeps `b` (resp. `c`) unable to tell
World 2 (resp. 4) from World 3 through the time `RΔ` (resp. `SΔ`), so
through round `R` (resp. `S`).

The paper's formula for World 3,
`σ'₃ = submit(x)·submit(y)·K¹_{B∪C∪D∪E}·K¹_A·K²_{B∪D,σ₁}·K²_{C∪E,σ₅}`,
is `run3_steps_round_1` and `run3_steps_round_2`.

Each is admissible because its Byzantine part has at most `f`
replicas (`Setup.cardA`, …). This is where `f`, and so `n ≤ 5f`, enters
the proof.
-/

namespace FastBFT.LowerBound.Exec

variable {M : Automaton}
  {hspec : ∀ σ : Run M, Admissible σ → σ.trace.WeakFastBFTSMR M.Δ σ.gst}
  (F : Setup (M.toProtocol hspec))

/-- Each replica is in one of the five parts. -/
theorem mem_parts (r : M.Replica) : r ∈ F.A ∨ r ∈ F.B ∨ r ∈ F.C ∨ r ∈ F.D ∨ r ∈ F.E := by
  have h : r ∈ F.A ∪ F.B ∪ F.C ∪ F.D ∪ F.E := F.hUnion ▸ Finset.mem_univ r
  simp only [Finset.mem_union] at h
  tauto

/-- World 3. -/
def run3 : Run M := splitRun F.A (F.B ∪ F.D) F.x F.y

/-- What World 2 needs of World 3. -/
theorem hyp2 : MidHyp F.A F.C F.E F.x F.y (run3 F) where
  disjAP := F.disjAC
  disjAL := F.disjAE
  disjPL := F.disjCE
  byz := rfl
  start := splitRun.start _ _ _ _
  delay _ _ _ := rfl
  byzOut _ _ _ _ := rfl
  req_mem _ _ _ hc := splitRun.req_mem _ _ _ _ hc
  req r k hA hC := by
    by_cases hE : r ∈ F.E
    · have hB : r ∉ F.B := fun h => Finset.disjoint_left.mp F.disjBE h hE
      have hD : r ∉ F.D := fun h => Finset.disjoint_left.mp F.disjDE h hE
      simp [run3, splitRun, hE, hB, hD]
    · have hBD : r ∈ F.B ∨ r ∈ F.D := by have := mem_parts F r; tauto
      simp [run3, splitRun, hE, hBD]

/-- What World 4 needs of World 3 (`B ↔ C`, `D ↔ E`, `x ↔ y`). -/
theorem hyp4 : MidHyp F.A F.B F.D F.y F.x (run3 F) where
  disjAP := F.disjAB
  disjAL := F.disjAD
  disjPL := F.disjBD
  byz := rfl
  start := splitRun.start _ _ _ _
  delay _ _ _ := rfl
  byzOut _ _ _ _ := rfl
  req_mem _ _ _ hc := (splitRun.req_mem _ _ _ _ hc).imp_right Or.symm
  req r k hA hB := by
    by_cases hD : r ∈ F.D
    · simp [run3, splitRun, hD]
    · simp [run3, splitRun, hB, hD]

/-- World 1: `E` Byzantine, `x` alone. -/
def W1 : World1Data F where
  run1 := ⟨soloRun F.E F.x, soloRun.admissible _ _ F.cardE⟩
  hByz := rfl
  hGST := rfl
  hClientX := trivial
  hSubX := ⟨rfl, rfl⟩
  hOnlyX _ _ h := h.1

/-- World 5: `D` Byzantine, `y` alone. -/
def W5 : World5Data F where
  run5 := ⟨soloRun F.D F.y, soloRun.admissible _ _ F.cardD⟩
  hByz := rfl
  hGST := rfl
  hClientY := trivial
  hSubY := ⟨rfl, rfl⟩
  hOnlyY _ _ h := h.1

/-- World 3: `A` Byzantine, `x` and `y` split. -/
def W3 : World3Data F where
  run3 := ⟨run3 F, splitRun.admissible _ _ _ _ F.cardA⟩
  hByz := rfl
  hFin := splitRun.finite _ _ _ _
  hSubX := ⟨trivial, 0, Or.inl rfl, rfl⟩
  hSubY := ⟨trivial, 0, Or.inr rfl, rfl⟩

/-- World 2: `C` Byzantine and equivocating. `a` cannot tell it from
World 1 through time `2Δ`, nor `b` from World 3 through round `R`. -/
def W2 (R : ℕ) : World2Data (F := F) (W1 F).run1 (W3 F).run3 R where
  run2 := ⟨midRun F.A F.C F.E F.x F.y (run3 F) (R * M.Δ),
    midRun.admissible (hyp2 F) F.cardC⟩
  hByz := rfl
  hFin := midRun.finite _ _ _ _ _ _ _
  hAgreeA := toProtocol_agree.mpr (midRun.agree_outer (hyp2 F) F.ha)
  hAgreeB := Protocol.Agree.sameSteps
    (toProtocol_agree.mpr (midRun.agree_inner (hyp2 F) F.b_not_mem_A F.b_not_mem_C))
    (Nat.le_succ _)

/-- World 4: `B` Byzantine and equivocating. `a` cannot tell it from
World 5 through time `2Δ`, nor `c` from World 3 through round `S`. -/
def W4 (S : ℕ) : World4Data (F := F) (W5 F).run5 (W3 F).run3 S where
  run4 := ⟨midRun F.A F.B F.D F.y F.x (run3 F) (S * M.Δ),
    midRun.admissible (hyp4 F) F.cardB⟩
  hByz := rfl
  hFin := midRun.finite _ _ _ _ _ _ _
  hAgreeA := toProtocol_agree.mpr (midRun.agree_outer (hyp4 F) F.ha)
  hAgreeC := Protocol.Agree.sameSteps
    (toProtocol_agree.mpr (midRun.agree_inner (hyp4 F) F.c_not_mem_A F.c_not_mem_B))
    (Nat.le_succ _)

/-! ## The paper's formulas, as equalities of steps

The paper writes each world as a sequence of rounds of steps
(`K^R_σ`, `Protocol.steps`). For an automaton, a step is what a replica
receives at a tick, so these are equalities of deliveries. -/

/-- "In a timely execution, because the protocol is deterministic, the
steps of replicas `R` during the first round are always the same": in
every world, `K¹_R` is the same. -/
theorem steps_round_1 {σ σ' : (M.toProtocol hspec).Execution}
    (h : σ.1.Start) (h' : σ'.1.Start) (R : Finset M.Replica) :
    (M.toProtocol hspec).steps σ R 1 = (M.toProtocol hspec).steps σ' R 1 := by
  funext r i
  show (σ.1.inbox r ((1 - 1) * M.Δ + i), σ.1.reqAt r ((1 - 1) * M.Δ + i)) =
    (σ'.1.inbox r ((1 - 1) * M.Δ + i), σ'.1.reqAt r ((1 - 1) * M.Δ + i))
  have hi : (1 - 1) * M.Δ + (i : ℕ) < M.Δ := by simp
  rw [h.req_early _ _ hi, h'.req_early _ _ hi]
  congr 1
  funext s
  rw [h.inbox_early hi, h'.inbox_early hi]

/-- World 3, first round: `K¹` of `run_3` is that of `run_1` and of
`run_5`. -/
theorem run3_steps_round_1 (R : Finset M.Replica) :
    (M.toProtocol hspec).steps (W3 F).run3 R 1 = (M.toProtocol hspec).steps (W1 F).run1 R 1 ∧
    (M.toProtocol hspec).steps (W3 F).run3 R 1 = (M.toProtocol hspec).steps (W5 F).run5 R 1 :=
  ⟨steps_round_1 (splitRun.start _ _ _ _) (soloRun.start _ _) R,
    steps_round_1 (splitRun.start _ _ _ _) (soloRun.start _ _) R⟩

/-- World 3, second round: "these two sets of replicas take the exact
same first steps in `run_3` as the ones they do during the first two
rounds of `run_1` and `run_5`, respectively":
`K²_{B∪D, run_3} = K²_{B∪D, run_1}` and `K²_{C∪E, run_3} = K²_{C∪E, run_5}`. -/
theorem run3_steps_round_2 :
    (M.toProtocol hspec).steps (W3 F).run3 (F.B ∪ F.D) 2 =
      (M.toProtocol hspec).steps (W1 F).run1 (F.B ∪ F.D) 2 ∧
    (M.toProtocol hspec).steps (W3 F).run3 (F.C ∪ F.E) 2 =
      (M.toProtocol hspec).steps (W5 F).run5 (F.C ∪ F.E) 2 := by
  have h3 : (run3 F).Start := splitRun.start _ _ _ _
  have hΔ := M.Δ_pos
  constructor
  · funext ⟨r, hr⟩ i
    have h1 := soloRun.start (M := M) F.E F.x
    show ((run3 F).inbox r ((2 - 1) * M.Δ + i), (run3 F).reqAt r ((2 - 1) * M.Δ + i)) =
      ((soloRun F.E F.x).inbox r ((2 - 1) * M.Δ + i),
        (soloRun F.E F.x).reqAt r ((2 - 1) * M.Δ + i))
    have hk : (2 - 1) * M.Δ + (i : ℕ) = M.Δ + i := by simp
    have hi : (i : ℕ) < M.Δ := i.2
    rw [hk]
    congr 1
    · funext s
      rw [h3.inbox_first (by omega) (by omega), h1.inbox_first (by omega) (by omega)]
    · simp only [run3, splitRun, soloRun, if_pos hr]
      split_ifs <;> first | rfl | omega
  · funext ⟨r, hr⟩ i
    have h5 := soloRun.start (M := M) F.D F.y
    have hr' : r ∉ F.B ∪ F.D := by
      intro h
      simp only [Finset.mem_union] at hr h
      rcases hr with hC | hE <;> rcases h with hB | hD
      · exact Finset.disjoint_left.mp F.disjBC hB hC
      · exact Finset.disjoint_left.mp F.disjCD hC hD
      · exact Finset.disjoint_left.mp F.disjBE hB hE
      · exact Finset.disjoint_left.mp F.disjDE hD hE
    show ((run3 F).inbox r ((2 - 1) * M.Δ + i), (run3 F).reqAt r ((2 - 1) * M.Δ + i)) =
      ((soloRun F.D F.y).inbox r ((2 - 1) * M.Δ + i),
        (soloRun F.D F.y).reqAt r ((2 - 1) * M.Δ + i))
    have hk : (2 - 1) * M.Δ + (i : ℕ) = M.Δ + i := by simp
    have hi : (i : ℕ) < M.Δ := i.2
    rw [hk]
    congr 1
    · funext s
      rw [h3.inbox_first (by omega) (by omega), h5.inbox_first (by omega) (by omega)]
    · simp only [run3, splitRun, soloRun, if_neg hr']
      split_ifs <;> first | rfl | omega

/-- **The adversary can realize the worlds**, for every automaton. -/
theorem realizable (M : Automaton)
    (hspec : ∀ σ : Run M, Admissible σ → σ.trace.WeakFastBFTSMR M.Δ σ.gst) :
    (M.toProtocol hspec).Realizable :=
  fun F => ⟨W1 F, W5 F, W3 F, fun R _ => ⟨W2 F R⟩, fun S _ => ⟨W4 F S⟩⟩

/-- **Theorem (Fast BFT lower bound).** A deterministic protocol
whose admissible runs all satisfy (weak) Fast BFT SMR, over a
state machine with two conflicting commands with distinct payloads, has
`n ≥ 5f+1` replicas. -/
theorem fast_lower_bound_exec (M : Automaton)
    (hspec : ∀ σ : Run M, Admissible σ → σ.trace.WeakFastBFTSMR M.Δ σ.gst)
    {x y : M.Cmd} (hxy : M.conflicts x y) (hpxy : x.payload ≠ y.payload) :
    5 * M.f + 1 ≤ M.n :=
  fast_lower_bound (M.toProtocol hspec) (realizable M hspec) hxy hpxy

end FastBFT.LowerBound.Exec

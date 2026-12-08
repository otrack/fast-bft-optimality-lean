import FastBFT.LowerBound.Exec.Model

/-!
# Every automaton is a `LowerBound.Protocol`

Take an `Automaton` whose admissible runs all satisfy
`Trace.WeakFastBFTSMR`. `Automaton.toProtocol` turns it into a
`FastBFT.LowerBound.Protocol`, so that the world reasoning of
`World1World5.lean`…`Contradiction.lean` applies to it unchanged:

* its executions are the admissible runs;
* a step (the primitive `Protocol.step`) is what the replica receives at
  that tick: messages, per sender, and requests. So `Protocol.Agree` is
  `Run.Agree` (`toProtocol_agree`), and the paper's `K^R_σ` is what the
  replicas of `R` receive in round `K`;
* `determinism_steps` and `determinism_order_steps` are *proved*. A
  correct replica's state is a function of what it received
  (`Run.state_eq_of_agree`).
-/

namespace FastBFT.LowerBound.Exec

variable {M : Automaton}

namespace Run

/-- **Same timed local history.** `r` is correct in `σ` and `σ'`, and
receives the same messages (per sender) and the same requests at every
time `≤ k`. -/
def Agree (σ σ' : Run M) (r : M.Replica) (k : ℕ) : Prop :=
  r ∉ σ.byz ∧ r ∉ σ'.byz ∧ ∀ j ≤ k, σ.inbox r j = σ'.inbox r j ∧ σ.reqAt r j = σ'.reqAt r j

variable {σ σ' : Run M} {r : M.Replica} {k : ℕ}

/-- **Determinism.** The same history through `k` gives the same state
through `k + 1`. -/
theorem state_eq_of_agree (h : Agree σ σ' r k) : ∀ j ≤ k + 1, σ.state r j = σ'.state r j := by
  intro j hj
  induction j with
  | zero => rw [σ.state_zero, σ'.state_zero]
  | succ j ih =>
    obtain ⟨hin, hreq⟩ := h.2.2 j (by omega)
    rw [σ.state_succ, σ'.state_succ, ih (by omega), hin, hreq]

theorem execList_eq_of_agree (h : Agree σ σ' r k) : ∀ j ≤ k, σ.execList r j = σ'.execList r j := by
  intro j hj
  obtain ⟨hin, hreq⟩ := h.2.2 j hj
  simp only [execList, state_eq_of_agree h j (by omega), hin, hreq]

theorem executesAt_iff_of_agree (h : Agree σ σ' r k) {c : M.Cmd} {j : ℕ} (hj : j ≤ k) :
    σ.executesAt r c j ↔ σ'.executesAt r c j := by
  have hl : ∀ i ≤ j, σ.execList r i = σ'.execList r i :=
    fun i hi => execList_eq_of_agree h i (by omega)
  simp only [executesAt]
  constructor
  · rintro ⟨-, hc, hmin⟩
    exact ⟨h.2.1, (hl j le_rfl) ▸ hc, fun i hi => (hl i hi.le) ▸ hmin i hi⟩
  · rintro ⟨-, hc, hmin⟩
    exact ⟨h.1, (hl j le_rfl).symm ▸ hc, fun i hi => (hl i hi.le).symm ▸ hmin i hi⟩

/-- `c <_r d`, for two executed commands, compares their first execution
times, then their positions. -/
theorem execBefore_iff (σ : Run M) {c d : M.Cmd} {k₁ k₂ : ℕ}
    (hc : σ.executesAt r c k₁) (hd : σ.executesAt r d k₂) :
    σ.execBefore r c d ↔
      k₁ < k₂ ∨ (k₁ = k₂ ∧ pos (σ.execList r k₁) c ≤ pos (σ.execList r k₁) d) := by
  constructor
  · rintro ⟨k, hk, hall⟩
    rw [← σ.executesAt_unique hk hc]
    exact hall k₂ hd
  · intro h
    exact ⟨k₁, hc, fun k' hk' => by rw [σ.executesAt_unique hk' hd]; exact h⟩

theorem execBefore_iff_of_agree (h : Agree σ σ' r k) {c d : M.Cmd} {k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ k) (hk₂ : k₂ ≤ k) (hc : σ.executesAt r c k₁) (hd : σ.executesAt r d k₂) :
    σ.execBefore r c d ↔ σ'.execBefore r c d := by
  rw [σ.execBefore_iff hc hd,
    σ'.execBefore_iff ((executesAt_iff_of_agree h hk₁).mp hc)
      ((executesAt_iff_of_agree h hk₂).mp hd),
    execList_eq_of_agree h k₁ hk₁]

end Run

/-- **An automaton, as an unknown protocol of the lower bound.** Its
executions are the admissible runs. `hspec` is the assumption on the
protocol: every admissible run satisfies (weak) Fast BFT SMR. -/
@[reducible] def Automaton.toProtocol (M : Automaton)
    (hspec : ∀ σ : Run M, Admissible σ → σ.trace.WeakFastBFTSMR M.Δ σ.gst) :
    Protocol where
  toSystem := M.toSystem
  Execution := {σ : Run M // Admissible σ}
  Byz σ := σ.1.byz
  gst σ := σ.1.gst
  Δ := M.Δ
  Δ_pos := M.Δ_pos
  trace σ := σ.1.trace
  trace_correct _ _ := Iff.rfl
  sequential σ := σ.1.sequential
  hn3f1 := M.hn3f1
  smr σ := hspec σ.1 σ.2
  Step := (M.Replica → List M.Msg) × List M.Cmd
  step σ r k := (σ.1.inbox r k, σ.1.reqAt r k)
  determinism_steps hr hr' h _ _ hk :=
    Run.executesAt_iff_of_agree ⟨hr, hr', fun j hj => Prod.ext_iff.mp (h j hj)⟩ hk
  determinism_order_steps hr hr' h _ _ _ _ hk₁ hk₂ hc hd :=
    Run.execBefore_iff_of_agree ⟨hr, hr', fun j hj => Prod.ext_iff.mp (h j hj)⟩ hk₁ hk₂ hc hd

/-- For an automaton, `Protocol.Agree` is `Run.Agree`. -/
theorem toProtocol_agree {M : Automaton}
    {hspec : ∀ σ : Run M, Admissible σ → σ.trace.WeakFastBFTSMR M.Δ σ.gst}
    {σ σ' : (M.toProtocol hspec).Execution} {r : M.Replica} {k : ℕ} :
    (M.toProtocol hspec).Agree σ σ' r k ↔ Run.Agree σ.1 σ'.1 r k :=
  and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun _ _ => Prod.ext_iff

end FastBFT.LowerBound.Exec

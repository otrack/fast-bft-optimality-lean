import FastBFT.LowerBound.Exec.Instance

/-!
# The runs of the lower-bound proof, generically

The five worlds of `5f+1-lower-bound.tex` are built from three generic
runs. `Δ` is the automaton's delay bound, in ticks (`Automaton.Δ`), and
the schedule is the paper's: the *first round* is the ticks `[0, Δ)`,
client requests arrive at `Δ` or `2Δ`, and a message sent at tick `j`
arrives at `j + Δ` unless the adversary delays it until after GST.

* `soloRun L z` (Worlds 1 and 5): `L` is Byzantine, correct during the
  first round and then silent. `z` is the only command, delivered to
  everyone at `Δ`. Synchronous from time `0`.
* `splitRun A Q x y` (World 3): `A` is Byzantine, correct during the
  first round and then silent. Replicas in `Q` receive `x` at `Δ` and
  `y` at `2Δ`; the others `y` at `Δ` and `x` at `2Δ`.
* `midRun A P L x y σi H` (Worlds 2 and 4): `P` is Byzantine and
  equivocates. Toward `A` it replays its correct behaviour of
  `soloRun L x` (through `2Δ`); toward the others, that of `σi`
  (World 3, through `max H 2Δ`). Messages sent after the first round
  from `A` to the others, and from `L` to `A`, arrive after GST.

The two indistinguishability facts of the paper are proved here:
`midRun.agree_outer` (`a` cannot tell `midRun` from `soloRun` through
`2Δ`) and `midRun.agree_inner` (a correct replica outside `A` cannot
tell `midRun` from `σi` through `H`).

In every world, nothing is delivered before `Δ`, so during the first
round every replica runs on the empty history, and what arrives in
`[Δ, 2Δ)` is the same in every world (`Run.Start`). This is the paper's
"in a timely execution, because the protocol is deterministic, the
steps of replicas during the first round are always the same".
-/

namespace FastBFT.LowerBound.Exec

variable {M : Automaton}

/-! ## Simulated histories -/

/-- The empty history. -/
def SimHist.empty : SimHist M := ⟨fun _ _ => [], fun _ => []⟩

/-- A state depends only on the history before it. -/
theorem SimHist.state_congr {q : M.Replica} {H H' : SimHist M} {k : ℕ}
    (h : ∀ i < k, H.msgs i = H'.msgs i ∧ H.reqs i = H'.reqs i) :
    H.state q k = H'.state q k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h n (by omega)
    show M.trans q n (H.state q n) (H.msgs n) (H.reqs n) =
      M.trans q n (H'.state q n) (H'.msgs n) (H'.reqs n)
    rw [ih (fun i hi => h i (by omega)), h1, h2]

/-- What is sent at `j` depends only on the history through `j`. -/
theorem SimHist.send_congr {q r : M.Replica} {H H' : SimHist M} {j : ℕ}
    (h : ∀ i ≤ j, H.msgs i = H'.msgs i ∧ H.reqs i = H'.reqs i) :
    H.send q j r = H'.send q j r := by
  obtain ⟨h1, h2⟩ := h j le_rfl
  show M.send q j (H.state q j) (H.msgs j) (H.reqs j) r =
    M.send q j (H'.state q j) (H'.msgs j) (H'.reqs j) r
  rw [SimHist.state_congr (fun i hi => h i hi.le), h1, h2]

/-- What `q` sends to `r` at tick `j`, having received nothing. -/
def emptySend (q r : M.Replica) (j : ℕ) : List M.Msg := SimHist.empty.send q j r

/-- `H` claims nothing. -/
theorem possesses_empty (σ : Run M) (q : M.Replica) (j : ℕ) :
    σ.Possesses q SimHist.empty j :=
  ⟨fun _ _ _ _ hm => absurd hm List.not_mem_nil, fun _ _ _ hc => absurd hc List.not_mem_nil⟩

/-! ## Computing deliveries -/

section flatMap

variable {α : Type} {P : ℕ → Prop} [DecidablePred P] {f : ℕ → List α}

theorem flatMap_range_none {k : ℕ} (h : ∀ j < k, ¬ P j) :
    (List.range k).flatMap (fun j => if P j then f j else []) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro j hj
  rw [if_neg (h j (List.mem_range.mp hj))]

theorem flatMap_range_single {k j₀ : ℕ} (hj₀ : j₀ < k) (h : ∀ j < k, j ≠ j₀ → ¬ P j) :
    (List.range k).flatMap (fun j => if P j then f j else []) = if P j₀ then f j₀ else [] := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₀ with hlt | rfl
    · rw [ih hlt (fun j hj hne => h j (by omega) hne), if_neg (h n (by omega) (by omega)),
        List.append_nil]
    · rw [flatMap_range_none (fun j hj => h j (by omega) (by omega)), List.nil_append]

end flatMap

namespace Run

variable (σ : Run M)

theorem inbox_byz {r k s} (hs : s ∈ σ.byz) : σ.inbox r k s = σ.byzOut s r k := by
  rw [inbox_eq, if_pos hs]

theorem inbox_none {r k s} (hs : s ∉ σ.byz) (h : ∀ j < k, σ.delay s r j ≠ k) :
    σ.inbox r k s = [] := by
  rw [inbox_eq, if_neg hs]
  exact flatMap_range_none h

theorem inbox_single {r k s j₀} (hs : s ∉ σ.byz) (hj₀ : j₀ < k) (hd : σ.delay s r j₀ = k)
    (h : ∀ j < k, j ≠ j₀ → σ.delay s r j ≠ k) : σ.inbox r k s = σ.out s r j₀ := by
  rw [inbox_eq, if_neg hs, flatMap_range_single hj₀ h, if_pos hd]

/-- A correct sender whose messages take exactly `Δ`. -/
theorem inbox_exact {r k s} (hs : s ∉ σ.byz) (h : ∀ j < k, σ.delay s r j = j + M.Δ) :
    σ.inbox r k s = if M.Δ ≤ k then σ.out s r (k - M.Δ) else [] := by
  have hΔ := M.Δ_pos
  split_ifs with hk
  · exact σ.inbox_single hs (j₀ := k - M.Δ) (by omega) (by rw [h _ (by omega)]; omega)
      (fun j hj hne => by rw [h j hj]; omega)
  · exact σ.inbox_none hs (fun j hj => by rw [h j hj]; omega)

variable {σ}

/-- A state is a function of what was received before. -/
theorem state_eq_of_hist {σ' : Run M} {r : M.Replica} {k : ℕ}
    (h : ∀ j < k, σ.inbox r j = σ'.inbox r j ∧ σ.reqAt r j = σ'.reqAt r j) :
    σ.state r k = σ'.state r k := by
  induction k with
  | zero => rw [σ.state_zero, σ'.state_zero]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := h n (by omega)
    rw [σ.state_succ, σ'.state_succ, ih (fun j hj => h j (by omega)), h1, h2]

/-- What a replica sends is a function of what it received. -/
theorem out_eq_of_hist {σ' : Run M} {s r : M.Replica} {k : ℕ}
    (h : ∀ j ≤ k, σ.inbox s j = σ'.inbox s j ∧ σ.reqAt s j = σ'.reqAt s j) :
    σ.out s r k = σ'.out s r k := by
  obtain ⟨h1, h2⟩ := h k le_rfl
  simp only [out, state_eq_of_hist (fun j hj => h j hj.le), h1, h2]

/-! ## A common start

In every world, nothing is delivered before `Δ`, messages sent in the
first round take exactly `Δ`, no message takes less than `Δ`, and
Byzantine replicas behave correctly in the first round. -/

/-- The common start of the worlds. -/
structure Start (σ : Run M) : Prop where
  byz_early : ∀ q r k, k < M.Δ → σ.byzOut q r k = []
  req_early : ∀ r k, k < M.Δ → σ.reqAt r k = []
  delay_ge : ∀ s r j, s ∉ σ.byz → j + M.Δ ≤ σ.delay s r j
  delay_early : ∀ s r j, s ∉ σ.byz → j < M.Δ → σ.delay s r j = j + M.Δ
  byz_first : ∀ q r k, q ∈ σ.byz → M.Δ ≤ k → k < 2 * M.Δ →
    σ.byzOut q r k = emptySend q r (k - M.Δ)

/-- Nothing is delivered before `Δ`. -/
theorem Start.inbox_early (h : σ.Start) {r k} (hk : k < M.Δ) (s : M.Replica) :
    σ.inbox r k s = [] := by
  by_cases hs : s ∈ σ.byz
  · rw [σ.inbox_byz hs, h.byz_early s r k hk]
  · exact σ.inbox_none hs (fun j _ hd => by have := h.delay_ge s r j hs; omega)

/-- During the first round, a replica sends what it sends on the empty
history. -/
theorem Start.out_early (h : σ.Start) {s r j} (hj : j < M.Δ) :
    σ.out s r j = emptySend s r j := by
  rw [← σ.hist_send]
  exact SimHist.send_congr (fun i hi =>
    ⟨funext fun t => h.inbox_early (r := s) (by omega) t, h.req_early s i (by omega)⟩)

/-- What arrives in `[Δ, 2Δ)` is the first round's messages. -/
theorem Start.inbox_first (h : σ.Start) {r k} (hk1 : M.Δ ≤ k) (hk2 : k < 2 * M.Δ)
    (s : M.Replica) : σ.inbox r k s = emptySend s r (k - M.Δ) := by
  have hΔ := M.Δ_pos
  by_cases hs : s ∈ σ.byz
  · rw [σ.inbox_byz hs, h.byz_first s r k hs hk1 hk2]
  · have hj : ∀ j < k, j ≠ k - M.Δ → σ.delay s r j ≠ k := by
      intro j _ hne hd
      rcases Nat.lt_or_ge j M.Δ with hj' | hj'
      · rw [h.delay_early s r j hs hj'] at hd
        omega
      · have := h.delay_ge s r j hs
        omega
    rw [σ.inbox_single hs (j₀ := k - M.Δ) (by omega)
        (by rw [h.delay_early s r _ hs (by omega)]; omega) hj, h.out_early (by omega)]

end Run

/-! ## Worlds 1 and 5 -/

/-- `soloRun L z`: `L` Byzantine (correct in the first round, then
silent), `z` the only command, submitted at `0` and delivered at `Δ`,
`GST = 0`. -/
def soloRun (L : Finset M.Replica) (z : M.Cmd) : Run M where
  byz := L
  gst := 0
  submittedAt c t := c = z ∧ t = 0
  correctClient _ := True
  reqAt _ k := if k = M.Δ then [z] else []
  delay _ _ j := j + M.Δ
  byzOut q r k := if M.Δ ≤ k ∧ k < 2 * M.Δ then emptySend q r (k - M.Δ) else []

namespace soloRun

variable (L : Finset M.Replica) (z : M.Cmd)

theorem start : (soloRun L z).Start where
  byz_early q r k hk := if_neg (by omega)
  req_early r k hk := if_neg (by omega)
  delay_ge _ _ _ _ := le_rfl
  delay_early _ _ _ _ _ := rfl
  byz_first q r k _ h1 h2 := if_pos ⟨h1, h2⟩

theorem admissible (hL : L.card ≤ M.f) : Admissible (soloRun L z) where
  byz_card := hL
  sync _ _ j _ _ := ⟨by have := M.Δ_pos; show j < j + M.Δ; omega,
    by show j + M.Δ ≤ max j 0 + M.Δ; simp⟩
  req_valid r k c h := by
    simp only [soloRun] at h ⊢
    split_ifs at h with hk
    · exact ⟨0, by have := M.Δ_pos; omega, List.mem_singleton.mp h, rfl⟩
    · exact absurd h List.not_mem_nil
  req_sync c t _ h r _ := by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨M.Δ, M.Δ_pos, by show M.Δ ≤ max 0 0 + M.Δ; simp, by simp [soloRun]⟩
  byz_sim q _ r k hne := by
    simp only [soloRun] at hne ⊢
    split_ifs at hne ⊢ with hk
    · exact ⟨k - M.Δ, by have := M.Δ_pos; omega, SimHist.empty, possesses_empty _ q _,
        List.Sublist.refl _⟩
    · exact absurd rfl hne

end soloRun

/-! ## World 3 -/

/-- `splitRun A Q x y`: `A` Byzantine (correct in the first round, then
silent); replicas in `Q` receive `x` at `Δ` and `y` at `2Δ`, the others
`y` at `Δ` and `x` at `2Δ`; `GST = Δ`. -/
def splitRun (A Q : Finset M.Replica) (x y : M.Cmd) : Run M where
  byz := A
  gst := M.Δ
  submittedAt c t := (c = x ∨ c = y) ∧ t = 0
  correctClient _ := True
  reqAt r k :=
    if r ∈ Q then (if k = M.Δ then [x] else if k = 2 * M.Δ then [y] else [])
    else (if k = M.Δ then [y] else if k = 2 * M.Δ then [x] else [])
  delay _ _ j := j + M.Δ
  byzOut q r k := if M.Δ ≤ k ∧ k < 2 * M.Δ then emptySend q r (k - M.Δ) else []

namespace splitRun

variable (A Q : Finset M.Replica) (x y : M.Cmd)

theorem start : (splitRun A Q x y).Start where
  byz_early q r k hk := if_neg (by omega)
  req_early r k hk := by
    simp only [splitRun]
    split_ifs <;> first | rfl | omega
  delay_ge _ _ _ _ := le_rfl
  delay_early _ _ _ _ _ := rfl
  byz_first q r k _ h1 h2 := if_pos ⟨h1, h2⟩

/-- Requests arrive at `Δ` or later, and are `x` or `y`. -/
theorem req_mem {r k c} (h : c ∈ (splitRun A Q x y).reqAt r k) :
    M.Δ ≤ k ∧ (c = x ∨ c = y) := by
  simp only [splitRun] at h
  split_ifs at h <;> simp at h <;> exact ⟨by omega, by tauto⟩

theorem admissible (hA : A.card ≤ M.f) : Admissible (splitRun A Q x y) where
  byz_card := hA
  sync _ _ j _ _ := ⟨by have := M.Δ_pos; show j < j + M.Δ; omega,
    by show j + M.Δ ≤ max j M.Δ + M.Δ; have := le_max_left j M.Δ; omega⟩
  req_valid r k c h := by
    obtain ⟨hk, hc⟩ := req_mem A Q x y h
    exact ⟨0, by have := M.Δ_pos; omega, hc, rfl⟩
  req_sync c t _ h r _ := by
    obtain ⟨hc, rfl⟩ := h
    have hΔ := M.Δ_pos
    have hb : ∀ k ≤ 2 * M.Δ, k ≤ max 0 (splitRun A Q x y).gst + M.Δ := fun k hk => by
      show k ≤ max 0 M.Δ + M.Δ
      rw [Nat.zero_max]
      omega
    have h2 : 2 * M.Δ ≠ M.Δ := by omega
    by_cases hr : r ∈ Q <;> rcases hc with rfl | rfl
    · exact ⟨M.Δ, hΔ, hb _ (by omega), by simp [splitRun, hr]⟩
    · exact ⟨2 * M.Δ, by omega, hb _ le_rfl, by simp [splitRun, hr, h2]⟩
    · exact ⟨2 * M.Δ, by omega, hb _ le_rfl, by simp [splitRun, hr, h2]⟩
    · exact ⟨M.Δ, hΔ, hb _ (by omega), by simp [splitRun, hr]⟩
  byz_sim q _ r k hne := by
    simp only [splitRun] at hne ⊢
    split_ifs at hne ⊢ with hk
    · exact ⟨k - M.Δ, by have := M.Δ_pos; omega, SimHist.empty, possesses_empty _ q _,
        List.Sublist.refl _⟩
    · exact absurd rfl hne

end splitRun

theorem splitRun.finite (A Q : Finset M.Replica) (x y : M.Cmd) :
    (splitRun A Q x y).trace.FinitelySubmitted :=
  (Set.toFinite ({x, y} : Set M.Cmd)).subset (by
    rintro c ⟨t, hc, -⟩
    rcases hc with rfl | rfl <;> simp)

/-! ## Worlds 2 and 4 -/

/-- `midRun A P L x y σi H` (World 2, and World 4 with the roles
swapped). `P` is Byzantine. With `T = max H 2Δ` and `GST = T + 1`:

* requests: `A` receives `x` at `Δ` and `y` at `T + 2`; `P` both at `Δ`;
  `L` `y` at `Δ` and `x` at `2Δ`; the others `x` at `Δ` and `y` at `2Δ`;
* messages sent after the first round (at a tick `≥ Δ`) from `A` to the
  others, and from `L` to `A`, arrive at `T + 2` or later; all others
  take exactly `Δ`;
* `P` replays, toward `A`, its messages of `soloRun L x` through `2Δ`
  and, toward the others, its messages of `σi` through `T`. It is silent
  afterwards. -/
def midRun (A P L : Finset M.Replica) (x y : M.Cmd) (σi : Run M) (H : ℕ) : Run M where
  byz := P
  gst := max H (2 * M.Δ) + 1
  submittedAt c t := (c = x ∨ c = y) ∧ t = 0
  correctClient _ := True
  reqAt r k :=
    if r ∈ A then (if k = M.Δ then [x] else if k = max H (2 * M.Δ) + 2 then [y] else [])
    else if r ∈ P then (if k = M.Δ then [x, y] else [])
    else if r ∈ L then (if k = M.Δ then [y] else if k = 2 * M.Δ then [x] else [])
    else (if k = M.Δ then [x] else if k = 2 * M.Δ then [y] else [])
  delay s r j :=
    if M.Δ ≤ j ∧ ((s ∈ A ∧ r ∉ A) ∨ (s ∈ L ∧ r ∈ A)) then
      max (max H (2 * M.Δ) + 2) (j + M.Δ)
    else j + M.Δ
  byzOut q r k :=
    if r ∈ A then (if M.Δ ≤ k ∧ k ≤ 2 * M.Δ then (soloRun L x).out q r (k - M.Δ) else [])
    else (if M.Δ ≤ k ∧ k ≤ max H (2 * M.Δ) then σi.out q r (k - M.Δ) else [])

/-- What `midRun` needs of the World-3 run `σi`. -/
structure MidHyp (A P L : Finset M.Replica) (x y : M.Cmd) (σi : Run M) : Prop where
  disjAP : Disjoint A P
  disjAL : Disjoint A L
  disjPL : Disjoint P L
  byz : σi.byz = A
  start : σi.Start
  delay : ∀ s r j, σi.delay s r j = j + M.Δ
  byzOut : ∀ q r k, q ∈ A →
    σi.byzOut q r k = if M.Δ ≤ k ∧ k < 2 * M.Δ then emptySend q r (k - M.Δ) else []
  req_mem : ∀ r k c, c ∈ σi.reqAt r k → M.Δ ≤ k ∧ (c = x ∨ c = y)
  /-- Outside `A ∪ P`, the requests are those of `midRun`. -/
  req : ∀ r k, r ∉ A → r ∉ P → σi.reqAt r k =
    if r ∈ L then (if k = M.Δ then [y] else if k = 2 * M.Δ then [x] else [])
    else (if k = M.Δ then [x] else if k = 2 * M.Δ then [y] else [])

namespace midRun

variable {A P L : Finset M.Replica} {x y : M.Cmd} {σi : Run M} {H : ℕ}

theorem req_out (h : MidHyp A P L x y σi) {r k} (hA : r ∉ A) (hP : r ∉ P) :
    (midRun A P L x y σi H).reqAt r k = σi.reqAt r k := by
  rw [h.req r k hA hP]
  simp [midRun, hA, hP]

theorem start (h : MidHyp A P L x y σi) : (midRun A P L x y σi H).Start where
  byz_early q r k hk := by
    simp only [midRun]
    split_ifs <;> first | rfl | omega
  req_early r k hk := by
    have := le_max_right H (2 * M.Δ)
    simp only [midRun]
    split_ifs <;> first | rfl | omega
  delay_ge s r j _ := by
    simp only [midRun]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  delay_early s r j _ hj := by
    simp only [midRun]
    rw [if_neg (fun h' => by have := h'.1; omega)]
  byz_first q r k _ h1 h2 := by
    have hT := le_max_right H (2 * M.Δ)
    by_cases hr : r ∈ A
    · show (if r ∈ A then (if M.Δ ≤ k ∧ k ≤ 2 * M.Δ then (soloRun L x).out q r (k - M.Δ)
          else []) else _) = _
      rw [if_pos hr, if_pos ⟨h1, by omega⟩]
      exact (soloRun.start L x).out_early (by omega)
    · show (if r ∈ A then _ else (if M.Δ ≤ k ∧ k ≤ max H (2 * M.Δ) then
          σi.out q r (k - M.Δ) else [])) = _
      rw [if_neg hr, if_pos ⟨h1, by omega⟩]
      exact h.start.out_early (by omega)

/-- **Second indistinguishability.** Through `max H 2Δ`, replicas outside
`A` receive the same messages in `midRun` and in `σi`. -/
theorem inbox_inner (h : MidHyp A P L x y σi) :
    ∀ k ≤ max H (2 * M.Δ), ∀ r, r ∉ A → ∀ s,
      (midRun A P L x y σi H).inbox r k s = σi.inbox r k s := by
  have hiA : ∀ {s}, s ∉ A → s ∉ σi.byz := fun hs => by rw [h.byz]; exact hs
  have hΔ := M.Δ_pos
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk r hr s
  rcases Nat.lt_or_ge k M.Δ with hk1 | hk1
  · rw [(start h).inbox_early hk1, h.start.inbox_early hk1]
  rcases Nat.lt_or_ge k (2 * M.Δ) with hk2 | hk2
  · rw [(start h).inbox_first hk1 hk2, h.start.inbox_first hk1 hk2]
  by_cases hsA : s ∈ A
  · have hsP : s ∉ P := Finset.disjoint_left.mp h.disjAP hsA
    rw [Run.inbox_none _ (s := s) hsP, Run.inbox_byz _ (by rw [h.byz]; exact hsA),
      h.byzOut s r k hsA, if_neg (by omega)]
    intro j hj
    simp only [midRun]
    split_ifs with hc
    · have := le_max_left (max H (2 * M.Δ) + 2) (j + M.Δ)
      omega
    · have : ¬ M.Δ ≤ j := fun h1 => hc ⟨h1, Or.inl ⟨hsA, hr⟩⟩
      omega
  · by_cases hsP : s ∈ P
    · rw [Run.inbox_byz _ hsP, Run.inbox_exact _ (hiA hsA) (fun j _ => h.delay s r j),
        if_pos hk1]
      show (if r ∈ A then _ else (if M.Δ ≤ k ∧ k ≤ max H (2 * M.Δ) then
          σi.out s r (k - M.Δ) else [])) = _
      rw [if_neg hr, if_pos ⟨hk1, hk⟩]
    · rw [Run.inbox_exact _ (s := s) hsP, Run.inbox_exact _ (hiA hsA) (fun j _ => h.delay s r j),
        if_pos hk1, if_pos hk1]
      · apply Run.out_eq_of_hist
        intro j hj
        exact ⟨funext (ih j (by omega) (by omega) s hsA), req_out h hsA hsP⟩
      · intro j _
        simp only [midRun]
        rw [if_neg]
        rintro ⟨-, ⟨hs, -⟩ | ⟨-, hr'⟩⟩
        · exact hsA hs
        · exact hr hr'

/-- `w`, outside `A ∪ P`, cannot tell `midRun` from `σi` through `H`. -/
theorem agree_inner (h : MidHyp A P L x y σi) {w} (hwA : w ∉ A) (hwP : w ∉ P) :
    Run.Agree (midRun A P L x y σi H) σi w H :=
  ⟨hwP, by rw [h.byz]; exact hwA, fun j hj =>
    ⟨funext (inbox_inner h j (le_trans hj (le_max_left _ _)) w hwA), req_out h hwA hwP⟩⟩

/-- **First indistinguishability.** `a ∈ A` cannot tell `midRun` from
`soloRun L x` through `2Δ`. -/
theorem agree_outer (h : MidHyp A P L x y σi) {a} (ha : a ∈ A) :
    Run.Agree (midRun A P L x y σi H) (soloRun L x) a (2 * M.Δ) := by
  have haP : a ∉ P := Finset.disjoint_left.mp h.disjAP ha
  have haL : a ∉ L := Finset.disjoint_left.mp h.disjAL ha
  have hso := soloRun.start (M := M) L x
  have hΔ := M.Δ_pos
  have hT := le_max_right H (2 * M.Δ)
  refine ⟨haP, haL, fun j hj => ⟨?_, ?_⟩⟩
  · funext s
    rcases Nat.lt_or_ge j M.Δ with h1 | h1
    · rw [(start h).inbox_early h1, hso.inbox_early h1]
    rcases Nat.lt_or_ge j (2 * M.Δ) with h2 | h2
    · rw [(start h).inbox_first h1 h2, hso.inbox_first h1 h2]
    obtain rfl : j = 2 * M.Δ := by omega
    by_cases hsL : s ∈ L
    · have hsP : s ∉ P := Finset.disjoint_right.mp h.disjPL hsL
      rw [Run.inbox_none _ (s := s) hsP, Run.inbox_byz _ (show s ∈ (soloRun L x).byz from hsL)]
      · show [] = if M.Δ ≤ 2 * M.Δ ∧ 2 * M.Δ < 2 * M.Δ then _ else []
        rw [if_neg (by omega)]
      · intro j hj
        simp only [midRun]
        split_ifs with hc
        · have := le_max_left (max H (2 * M.Δ) + 2) (j + M.Δ)
          omega
        · have : ¬ M.Δ ≤ j := fun h1 => hc ⟨h1, Or.inr ⟨hsL, ha⟩⟩
          omega
    · have hsL' : s ∉ (soloRun L x).byz := hsL
      by_cases hsP : s ∈ P
      · rw [Run.inbox_byz _ hsP, Run.inbox_exact _ hsL' (fun _ _ => rfl), if_pos h1]
        show (if a ∈ A then (if M.Δ ≤ 2 * M.Δ ∧ 2 * M.Δ ≤ 2 * M.Δ then
            (soloRun L x).out s a (2 * M.Δ - M.Δ) else []) else _) = _
        rw [if_pos ha, if_pos ⟨h1, le_rfl⟩]
      · rw [Run.inbox_exact _ (s := s) hsP, Run.inbox_exact _ hsL' (fun _ _ => rfl),
          if_pos h1, if_pos h1]
        · apply Run.out_eq_of_hist
          intro i hi
          refine ⟨?_, ?_⟩
          · funext t
            rcases Nat.lt_or_ge i M.Δ with hi1 | hi1
            · rw [(start h).inbox_early hi1, hso.inbox_early hi1]
            · rw [(start h).inbox_first hi1 (by omega), hso.inbox_first hi1 (by omega)]
          · rcases Nat.lt_or_ge i M.Δ with hi1 | hi1
            · rw [(start h).req_early s i hi1, hso.req_early s i hi1]
            · obtain rfl : i = M.Δ := by omega
              by_cases hsA : s ∈ A <;> simp [midRun, soloRun, hsA, hsP, hsL]
        · intro i _
          simp only [midRun]
          rw [if_neg]
          rintro ⟨-, ⟨-, hr⟩ | ⟨hs, -⟩⟩
          · exact hr ha
          · exact hsL hs
  · rcases Nat.lt_or_ge j M.Δ with h1 | h1
    · rw [(start h).req_early a j h1, hso.req_early a j h1]
    · simp only [midRun, soloRun, if_pos ha]
      split_ifs <;> first | rfl | omega

/-- Requests of `midRun` arrive at `Δ` or later, and are `x` or `y`. -/
theorem req_mem {r k c} (hc : c ∈ (midRun A P L x y σi H).reqAt r k) :
    M.Δ ≤ k ∧ (c = x ∨ c = y) := by
  have := le_max_right H (2 * M.Δ)
  simp only [midRun] at hc
  split_ifs at hc <;> simp at hc <;> exact ⟨by omega, by tauto⟩

theorem admissible (h : MidHyp A P L x y σi) (hP : P.card ≤ M.f) :
    Admissible (midRun A P L x y σi H) where
  byz_card := hP
  sync s r j _ _ := by
    have hΔ := M.Δ_pos
    simp only [midRun]
    split_ifs
    · refine ⟨by have := le_max_right (max H (2 * M.Δ) + 2) (j + M.Δ); omega, max_le ?_ ?_⟩
      · have := le_max_right j (max H (2 * M.Δ) + 1)
        omega
      · have := le_max_left j (max H (2 * M.Δ) + 1)
        omega
    · exact ⟨by omega, by have := le_max_left j (max H (2 * M.Δ) + 1); omega⟩
  req_valid r k c hc := by
    obtain ⟨hk, hc⟩ := req_mem hc
    exact ⟨0, by have := M.Δ_pos; omega, hc, rfl⟩
  req_sync c t _ hct r hr := by
    obtain ⟨hc, rfl⟩ := hct
    have hT : 2 * M.Δ ≤ max H (2 * M.Δ) := le_max_right _ _
    have hΔ := M.Δ_pos
    have hb : ∀ k, k ≤ max H (2 * M.Δ) + 2 →
        k ≤ max 0 (midRun A P L x y σi H).gst + M.Δ := by
      intro k hk
      show k ≤ max 0 (max H (2 * M.Δ) + 1) + M.Δ
      rw [Nat.zero_max]
      omega
    have hrP : r ∉ P := hr
    have h2 : 2 * M.Δ ≠ M.Δ := by omega
    have hT2 : max H (2 * M.Δ) + 2 ≠ M.Δ := by omega
    by_cases hrA : r ∈ A
    · rcases hc with rfl | rfl
      · exact ⟨M.Δ, hΔ, hb _ (by omega), by simp [midRun, hrA]⟩
      · exact ⟨max H (2 * M.Δ) + 2, by omega, hb _ le_rfl, by simp [midRun, hrA, hT2]⟩
    · by_cases hrL : r ∈ L <;> rcases hc with rfl | rfl
      · exact ⟨2 * M.Δ, by omega, hb _ (by omega), by simp [midRun, hrA, hrP, hrL, h2]⟩
      · exact ⟨M.Δ, hΔ, hb _ (by omega), by simp [midRun, hrA, hrP, hrL]⟩
      · exact ⟨M.Δ, hΔ, hb _ (by omega), by simp [midRun, hrA, hrP, hrL]⟩
      · exact ⟨2 * M.Δ, by omega, hb _ (by omega), by simp [midRun, hrA, hrP, hrL, h2]⟩
  byz_sim q hq r k hne := by
    have hqP : q ∈ P := hq
    have hqA : q ∉ A := Finset.disjoint_right.mp h.disjAP hqP
    have hso := soloRun.start (M := M) L x
    have hΔ := M.Δ_pos
    by_cases hrA : r ∈ A
    · have hk : M.Δ ≤ k ∧ k ≤ 2 * M.Δ := by
        by_contra hk
        apply hne
        simp only [midRun, if_pos hrA, if_neg hk]
      refine ⟨k - M.Δ, by omega, (soloRun L x).hist q, ⟨?_, ?_⟩, ?_⟩
      · intro i hi s m hm
        change m ∈ (soloRun L x).inbox q i s at hm
        rcases Nat.lt_or_ge i M.Δ with hi1 | hi1
        · rw [hso.inbox_early hi1] at hm
          exact absurd hm List.not_mem_nil
        · refine ⟨i, le_rfl, ?_⟩
          rw [hso.inbox_first hi1 (by omega)] at hm
          rw [(start h).inbox_first hi1 (by omega)]
          exact hm
      · intro i hi c hc
        change c ∈ (soloRun L x).reqAt q i at hc
        simp only [soloRun] at hc
        split_ifs at hc with hi1
        · rw [List.mem_singleton] at hc
          subst hc
          exact ⟨M.Δ, by omega, by simp [midRun, hqA, hqP]⟩
        · exact absurd hc List.not_mem_nil
      · rw [Run.hist_send]
        simp only [midRun, if_pos hrA, if_pos hk]
        exact List.Sublist.refl _
    · have hk : M.Δ ≤ k ∧ k ≤ max H (2 * M.Δ) := by
        by_contra hk
        apply hne
        simp only [midRun, if_neg hrA, if_neg hk]
      refine ⟨k - M.Δ, by omega, σi.hist q, ⟨?_, ?_⟩, ?_⟩
      · intro i hi s m hm
        change m ∈ σi.inbox q i s at hm
        exact ⟨i, le_rfl, by rw [inbox_inner h i (by omega) q hqA s]; exact hm⟩
      · intro i hi c hc
        change c ∈ σi.reqAt q i at hc
        obtain ⟨hi1, hc'⟩ := h.req_mem q i c hc
        exact ⟨M.Δ, hi1, by simpa [midRun, hqA, hqP] using hc'⟩
      · rw [Run.hist_send]
        simp only [midRun, if_neg hrA, if_pos hk]
        exact List.Sublist.refl _

theorem finite (A P L : Finset M.Replica) (x y : M.Cmd) (σi : Run M) (H : ℕ) :
    (midRun A P L x y σi H).trace.FinitelySubmitted :=
  (Set.toFinite ({x, y} : Set M.Cmd)).subset (by
    rintro c ⟨t, hc, -⟩
    rcases hc with rfl | rfl <;> simp)

end midRun

end FastBFT.LowerBound.Exec

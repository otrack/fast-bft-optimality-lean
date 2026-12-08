import FastBFT.Liveness

/-!
# Liveness, completed — Theorem `liveness`

This file finishes §Liveness: Lemma `commit-noop-progress` (derived by
reusing the `ValidPropose`/`Blocked` machinery from Safety), Lemma
`bounded-retries` (derived from a hypothesis on correct clients), and,
with the remaining hypotheses `ResubmissionAxioms`, **Theorem
`liveness`** itself, the paper's top-level result.

## Lemma `commit-noop-progress`, derived

If a correct replica commits `noop` for instance `id` (necessarily via
the slow path: fast votes never carry `noop`, `fastVoteSent_ne_noop`),
tracing the justifying `Propose` back through `ValidPropose`'s cases
(exactly as in `Induction.lean`/`FastCommitUniqueness.lean`) shows the
`FastThresh` branch's *not-blocked* alternative is impossible — a
correct reporter's fast vote can't carry `noop` either, so by
`fastvote_cmd_unique` it must equal the client's real command `c`,
contradicting the branch requiring it to equal `noop`. The `Blocked`
alternative is therefore forced, and its witness is exactly Lemma
`commit-noop-progress`'s conclusion. `UnionThresh` is ruled out the
same way (its witnessing quorum would have to consist of `noop` fast
votes, which don't exist), and `VoteThresh` reduces to an earlier view
by the usual induction.

## What remains assumed (`ResubmissionAxioms`)

* `resubmission` — the "Resubmission" paragraph of the protocol: if the
  instance of a correct client's request commits `noop`, the client
  submits the same payload again, in a request issued later, which
  reaches a correct replica.
* `forward_deps` — lines `p1-forward-commit-req`–`p1-forward-commit-req-end`
  and eventual reliable delivery: the requests of a non-`noop` commit's
  dependencies reach a correct replica.
* `executes_of_all_deps_committed` — Algorithm `execute-committed`
  executes an instance once all its transitive dependencies are
  committed.

Derived here rather than assumed: a committed non-`noop` payload was
requested from a correct replica for that instance (`commit_requested`)
and is the payload of every request for it (`commit_payload`), a
committed `noop` has no dependencies (`commit_noop_deps`), Lemma
`bounded-trans-deps`, "applying Lemma `commit-dep` recursively"
(`transitive_deps_committed`), and Lemma `bounded-retries`
(`bounded_retries`), by the paper's argument from `resubmission`,
Invariants 1 and 3, and Lemma `finite-committed-instances`.
-/

namespace FastBFT

variable (P : Protocol)

/-- **Lemma `commit-noop-progress`.** -/
theorem commit_noop_progress (hvrp : VoteRequiresValidPropose P) {V : Views P}
    (hlive : LivenessAxioms P V)
    {id : P.Id} {c : P.Payload} {r0 : P.Replica} (hreq : P.reqReceived r0 id c)
    {r : P.Replica} {D : Set P.Id} (_hr : r ∈ P.correct)
    (hc : P.committedLocally r id (P.noop, D)) :
    ∃ (d : P.Payload) (id' : P.Id) (D' : Set P.Id),
      id' ≠ id ∧ P.pconflicts d c ∧ Commit P id' (d, D') := by
  have hCommit : Commit P id (P.noop, D) := hlive.committedLocally_commit hc
  rcases hCommit with ⟨Q, hQcard, hQrel⟩ | ⟨v, Q, hQcard, hQrel⟩
  · -- Fast commit of `noop`: impossible, fast votes never carry `noop`.
    have hf := P.hnf
    have hpos : 0 < Q.card := by omega
    obtain ⟨q, hq⟩ := nonempty_of_card_pos hpos
    exact absurd (hQrel q hq) (P.fastVoteSent_ne_noop)
  · -- Slow commit: get a correct voter, reduce to `ValidPropose`, induct on the view.
    have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
    have hf0 := P.hnf
    have hc0 := P.hcorrect
    have hpos0 : 0 < (Q ∩ P.correct).card := by omega
    obtain ⟨q0, hq0⟩ := nonempty_of_card_pos hpos0
    obtain ⟨hq0Q, hq0C⟩ := Finset.mem_inter.mp hq0
    have hvoted0 : P.voteSent q0 id v (P.noop, D) := hQrel q0 hq0Q
    have hvp0 : ValidPropose P id v (P.noop, D) := hvrp hq0C hvoted0
    clear hQcard hQrel hcap hf0 hc0 hpos0 hq0 hq0Q hq0C hvoted0 hc
    induction v using Nat.strong_induction_on generalizing D with
    | _ v ih =>
      obtain ⟨S, hScard, hSstatus, hcase⟩ := hvp0
      rcases hcase with
        hvt | ⟨_hnvt, x', D'', hft, V, _hVcard, _hVrel, hcase2⟩ | ⟨_hnvt, _hnft, hut⟩
      · -- Case A: reduces to an earlier valid proposal for the same
        -- `(noop,D)`, via a correct reporter.
        obtain ⟨T, _hTS, hTcard, hTrel⟩ := hvt
        have hcap := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
        have hf := P.hnf
        have hcorr := P.hcorrect
        have hpos : 0 < (T ∩ P.correct).card := by omega
        obtain ⟨r', hr'⟩ := nonempty_of_card_pos hpos
        obtain ⟨hr'T, hr'C⟩ := Finset.mem_inter.mp hr'
        obtain ⟨vv, hvv⟩ := hTrel r' hr'T
        have hvvlt : vv < v := P.statusVote_view_lt hvv
        have hvoted : P.voteSent r' id vv (P.noop, D) := P.statusVote_sound hr'C hvv
        have hvp' : ValidPropose P id vv (P.noop, D) := hvrp hr'C hvoted
        exact ih vv hvvlt hvp'
      · -- Case B: a correct `FastThresh` reporter's fast vote can't
        -- carry `noop`, so by `fastvote_cmd_unique` it equals `c` —
        -- ruling out the not-`Blocked` alternative (which needs it to
        -- equal `noop`) and pinning the `Blocked` witness's conflicting
        -- command to `c`.
        obtain ⟨T, _hTS, hTcard, hTrel⟩ := hft
        have hcap := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
        have hf := P.hnf
        have hcorr := P.hcorrect
        have hpos : 0 < (T ∩ P.correct).card := by omega
        obtain ⟨r', hr'⟩ := nonempty_of_card_pos hpos
        obtain ⟨hr'T, hr'C⟩ := Finset.mem_inter.mp hr'
        have hfv : P.fastVoteSent r' id (x', D'') := P.statusFV_sound hr'C (hTrel r' hr'T)
        rcases hcase2 with ⟨_hnb, heq⟩ | ⟨hb, heq⟩
        · -- not blocked: `val = (x',D'')`, but `val = (noop,D)`, so
          -- `x' = noop`, contradicting `hfv` directly.
          injection heq with hxeq _
          rw [← hxeq] at hfv
          exact absurd hfv (P.fastVoteSent_ne_noop)
        · -- blocked: pin the blocking command to `c` via
          -- `fastvote_cmd_unique`.
          have hx'eq : x' = c := P.fastvote_cmd_unique hfv hreq
          injection heq with _ hDeq
          obtain ⟨id₁, y, D₁, hid₁lt, hconf, _hidnD₁, _hid₁nD'', _hwait, hcommit⟩ := hb
          refine ⟨y, id₁, D₁, (ne_of_lt hid₁lt), ?_, hcommit⟩
          rw [hx'eq] at hconf
          exact P.pconflicts_symm hconf
      · -- Case C: impossible, the union quorum's fast votes can't
        -- carry `noop`.
        obtain ⟨F, dep, hFcard, hFrel, _hDeq⟩ := hut
        have hf := P.hnf
        have hpos : 0 < F.card := by omega
        obtain ⟨r', hr'⟩ := nonempty_of_card_pos hpos
        exact absurd (hFrel r' hr') (P.fastVoteSent_ne_noop)

/-- A committed `noop` has no dependencies: the coordinator proposes
`(noop, ∅)` (line `p2-propose-noop-conflict`). -/
theorem commit_noop_deps (hvrp : VoteRequiresValidPropose P) {id : P.Id} {D : Set P.Id}
    (hC : Commit P id (P.noop, D)) : D = ∅ := by
  rcases hC with ⟨Q, hQcard, hQrel⟩ | ⟨v, Q, hQcard, hQrel⟩
  · have hf := P.hnf
    have hpos : 0 < Q.card := by omega
    obtain ⟨q, hq⟩ := nonempty_of_card_pos hpos
    exact absurd (hQrel q hq) (P.fastVoteSent_ne_noop)
  · have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
    have hf0 := P.hnf
    have hc0 := P.hcorrect
    have hpos0 : 0 < (Q ∩ P.correct).card := by omega
    obtain ⟨q0, hq0⟩ := nonempty_of_card_pos hpos0
    obtain ⟨hq0Q, hq0C⟩ := Finset.mem_inter.mp hq0
    have hvp0 : ValidPropose P id v (P.noop, D) := hvrp hq0C (hQrel q0 hq0Q)
    clear hQcard hQrel hcap hf0 hc0 hpos0 hq0 hq0Q hq0C
    induction v using Nat.strong_induction_on generalizing D with
    | _ v ih =>
      obtain ⟨S, hScard, hSstatus, hcase⟩ := hvp0
      rcases hcase with
        hvt | ⟨_hnvt, x', D'', hft, V, _hVcard, _hVrel, hcase2⟩ | ⟨_hnvt, _hnft, hut⟩
      · obtain ⟨T, _hTS, hTcard, hTrel⟩ := hvt
        have hcap := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
        have hf := P.hnf
        have hcorr := P.hcorrect
        have hpos : 0 < (T ∩ P.correct).card := by omega
        obtain ⟨r', hr'⟩ := nonempty_of_card_pos hpos
        obtain ⟨hr'T, hr'C⟩ := Finset.mem_inter.mp hr'
        obtain ⟨vv, hvv⟩ := hTrel r' hr'T
        exact ih vv (P.statusVote_view_lt hvv) (hvrp hr'C (P.statusVote_sound hr'C hvv))
      · obtain ⟨T, _hTS, hTcard, hTrel⟩ := hft
        have hcap := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
        have hf := P.hnf
        have hcorr := P.hcorrect
        have hpos : 0 < (T ∩ P.correct).card := by omega
        obtain ⟨r', hr'⟩ := nonempty_of_card_pos hpos
        obtain ⟨hr'T, hr'C⟩ := Finset.mem_inter.mp hr'
        have hfv : P.fastVoteSent r' id (x', D'') := P.statusFV_sound hr'C (hTrel r' hr'T)
        rcases hcase2 with ⟨_hnb, heq⟩ | ⟨_hb, heq⟩
        · injection heq with hxeq _
          rw [← hxeq] at hfv
          exact absurd hfv (P.fastVoteSent_ne_noop)
        · injection heq with _ hDeq
      · obtain ⟨F, dep, hFcard, hFrel, _hDeq⟩ := hut
        have hf := P.hnf
        have hpos : 0 < F.card := by omega
        obtain ⟨r', hr'⟩ := nonempty_of_card_pos hpos
        exact absurd (hFrel r' hr') (P.fastVoteSent_ne_noop)

/-- A committed non-`noop` payload was fast-voted by a correct replica,
for that very instance (`valid-propose-implies-fast-votes` on the slow
path). -/
theorem commit_fastVoted (hvrp : VoteRequiresValidPropose P) {id : P.Id} {x : P.Payload}
    {D : Set P.Id} (hx : x ≠ P.noop) (hC : Commit P id (x, D)) :
    ∃ r D', r ∈ P.correct ∧ P.fastVoteSent r id (x, D') := by
  have hf := P.hnf
  have hc := P.hcorrect
  rcases hC with ⟨Q, hQcard, hQrel⟩ | ⟨v, Q, hQcard, hQrel⟩
  · have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
    have hpos : 0 < (Q ∩ P.correct).card := by omega
    obtain ⟨q, hq⟩ := nonempty_of_card_pos hpos
    obtain ⟨hqQ, hqC⟩ := Finset.mem_inter.mp hq
    exact ⟨q, D, hqC, hQrel q hqQ⟩
  · have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
    have hpos : 0 < (Q ∩ P.correct).card := by omega
    obtain ⟨q, hq⟩ := nonempty_of_card_pos hpos
    obtain ⟨hqQ, hqC⟩ := Finset.mem_inter.mp hq
    have hvp : ValidPropose P id v (x, D) := hvrp hqC (hQrel q hqQ)
    obtain ⟨T, dep, hTcard, hTev, -⟩ := valid_propose_implies_fast_votes P hvrp v hx hvp
    have hcap' := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
    have hpos' : 0 < (T ∩ P.correct).card := by omega
    obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos'
    obtain ⟨hrT, hrC⟩ := Finset.mem_inter.mp hr
    exact ⟨r, dep r, hrC, FVEvidence_of_correct hrC (hTev r hrT)⟩

/-- A committed non-`noop` payload was requested from a correct replica,
for that very instance: some correct replica fast-voted for it, and
correct replicas only fast-vote for requests they received. -/
theorem commit_requested (hvrp : VoteRequiresValidPropose P) {id : P.Id} {x : P.Payload}
    {D : Set P.Id} (hx : x ≠ P.noop) (hC : Commit P id (x, D)) :
    ∃ r, r ∈ P.correct ∧ P.reqReceived r id x := by
  obtain ⟨r, D', hr, hfv⟩ := commit_fastVoted P hvrp hx hC
  exact ⟨r, hr, P.fastvote_requested hr hfv⟩

/-- A committed non-`noop` payload is the payload of every request for
that instance: an identifier is valid for one payload only (`model.tex`,
`VerifyId`). -/
theorem commit_payload (hvrp : VoteRequiresValidPropose P) {id : P.Id} {x : P.Payload}
    {D : Set P.Id} (hx : x ≠ P.noop) (hC : Commit P id (x, D))
    {r' : P.Replica} {c : P.Payload} (hreq : P.reqReceived r' id c) : x = c := by
  obtain ⟨r, D', -, hfv⟩ := commit_fastVoted P hvrp hx hC
  exact P.fastvote_cmd_unique hfv hreq

/-- What liveness still assumes (see the module doc comment). -/
structure ResubmissionAxioms (P : Protocol) : Prop where
  /-- **A correct client resubmits** (`5f+1-upper-bound.tex`,
  "Resubmission"; proof of Lemma `bounded-retries`). If the instance of a
  correct client's request for `c` commits `noop`, the client submits `c`
  again, in a new request issued later, which reaches a correct replica.
  `issued id` is the time at which the request with identifier `id` is
  issued. -/
  resubmission :
    ∃ issued : P.Id → ℕ, ∀ {id c D}, P.correctClient (id, c) →
      (∃ r, r ∈ P.correct ∧ P.reqReceived r id c) → Commit P id (P.noop, D) →
      ∃ id', P.correctClient (id', c) ∧ (∃ r, r ∈ P.correct ∧ P.reqReceived r id' c) ∧
        issued id < issued id'
  /-- Lines `p1-forward-commit-req`–`p1-forward-commit-req-end`: the
  requests of a non-`noop` commit's dependencies reach a correct replica. -/
  forward_deps :
    ∀ {r id x D}, r ∈ P.correct → P.committedLocally r id (x, D) → x ≠ P.noop →
      ∀ id' ∈ D, CorrectlyRequested P id'
  /-- Algorithm `execute-committed` executes an instance once all its
  transitive dependencies are committed. -/
  executes_of_all_deps_committed :
    ∀ {r id x D}, r ∈ P.correct → P.committedLocally r id (x, D) →
      (∀ {id'}, DepPath P id id' → ∃ val, P.committedLocally r id' val) →
      P.executes r id (x, D)

variable [WellFoundedLT P.Id] {V : Views P} (hvrp : VoteRequiresValidPropose P)
  (hlive : LivenessAxioms P V) (hresub : ResubmissionAxioms P)
include hvrp hlive hresub

/-- A dependency of a correctly-requested instance is correctly requested. -/
theorem edge_requested {a b : P.Id} (hCR : CorrectlyRequested P a) (he : DepEdge P a b) :
    CorrectlyRequested P b := by
  obtain ⟨x, D, hC, hb⟩ := he
  by_cases hx : x = P.noop
  · subst hx
    rw [commit_noop_deps P hvrp hC] at hb
    exact absurd hb (Set.notMem_empty b)
  · obtain ⟨r, _, hr, _⟩ := id hCR
    obtain ⟨val, hval⟩ := invariant3 P hlive hCR hr
    have hval' : val = (x, D) := (invariant_1 P hvrp hC (hlive.committedLocally_commit hval)).symm
    rw [hval'] at hval
    exact hresub.forward_deps hr hval hx b hb

/-- **Lemma `bounded-trans-deps`.** Every transitive dependency of a
correctly-requested instance is eventually committed by every correct
replica. -/
theorem transitive_deps_committed {id id' : P.Id} (hCR : CorrectlyRequested P id)
    (hp : DepPath P id id') :
    ∀ {r'}, r' ∈ P.correct → ∃ val, P.committedLocally r' id' val := by
  have hCR' : CorrectlyRequested P id' := by
    induction hp with
    | single he => exact edge_requested P hvrp hlive hresub hCR he
    | tail _ he ih => exact edge_requested P hvrp hlive hresub ih he
  intro r' hr'
  exact invariant3 P hlive hCR' hr'

/-- A correctly-requested instance committing `(c, D)` is executed with
`(c, D)` by every correct replica. -/
theorem executes_everywhere {id : P.Id} {c : P.Payload} {D : Set P.Id}
    (hCR : CorrectlyRequested P id) (hC : Commit P id (c, D)) :
    ∀ {r''}, r'' ∈ P.correct → P.executes r'' id (c, D) := by
  intro r'' hr''
  have hcommitted : ∀ {id'}, DepPath P id id' → ∃ val, P.committedLocally r'' id' val :=
    fun hp => transitive_deps_committed P hvrp hlive hresub hCR hp hr''
  have hcl : P.committedLocally r'' id (c, D) := by
    obtain ⟨val, hval⟩ := invariant3 P hlive hCR hr''
    have := invariant_1 P hvrp hC (hlive.committedLocally_commit hval)
    rwa [← this] at hval
  exact hresub.executes_of_all_deps_committed hr'' hcl hcommitted

/-- **Liveness, relay form.** If any replica (even Byzantine: execution
implies a commit certificate) executes `c ≠ noop` in
instance `id`, every correct replica executes it in `id`. -/
theorem liveness_executed (hexec : ExecutionAxioms P) {r : P.Replica} {id : P.Id}
    {c : P.Payload} {D : Set P.Id} (hcne : c ≠ P.noop)
    (hex : P.executes r id (c, D)) :
    ∀ {r''}, r'' ∈ P.correct → P.executes r'' id (c, D) := by
  have hC := hexec.executes_commit hex
  obtain ⟨r0, hr0, hreq⟩ := commit_requested P hvrp hcne hC
  intro r'' hr''
  exact executes_everywhere P hvrp hlive hresub ⟨r0, c, hr0, hreq⟩ hC hr''

/-- **Lemma `bounded-retries`.** Every command submitted by a correct
client is eventually committed in some instance, requested from a correct
replica. The paper's proof: the client's instance is committed
(Invariant 3), with `c` or `noop` (Invariant 1); after `noop`, the client
resubmits, later; if `c` were never committed, the client's requests would
form an infinite sequence of distinct committed instances, contradicting
Lemma `finite-committed-instances`. -/
theorem bounded_retries {r : P.Replica} {id : P.Id} {c : P.Payload} (hr : r ∈ P.correct)
    (hcc : P.correctClient (id, c)) (hreq : P.reqReceived r id c) :
    ∃ id' D', CorrectlyRequested P id' ∧ Commit P id' (c, D') := by
  classical
  by_contra H
  obtain ⟨issued, hresub'⟩ := hresub.resubmission
  -- The requests for `c` of a correct client that reach a correct replica.
  obtain ⟨Q, hQ⟩ : ∃ Q : P.Id → Prop, ∀ i,
      Q i ↔ P.correctClient (i, c) ∧ ∃ r, r ∈ P.correct ∧ P.reqReceived r i c :=
    ⟨_, fun _ => Iff.rfl⟩
  -- Each one is committed, with `noop`, so the client resubmits, later.
  have step : ∀ i, Q i → ¬ NeverCommitted P i ∧ ∃ i', Q i' ∧ issued i < issued i' := by
    intro i hi
    obtain ⟨hcci, ri, hri, hreqi⟩ := (hQ i).mp hi
    have hCR : CorrectlyRequested P i := ⟨ri, c, hri, hreqi⟩
    have hcom := someone_commits hlive hCR
    refine ⟨hcom, ?_⟩
    simp only [NeverCommitted, not_forall, not_not] at hcom
    obtain ⟨⟨x, D⟩, r1, -, hc1⟩ := hcom
    have hC := hlive.committedLocally_commit hc1
    by_cases hx : x = P.noop
    · rw [hx] at hC
      obtain ⟨i', h1, h2, h3⟩ := hresub' hcci ⟨ri, hri, hreqi⟩ hC
      exact ⟨i', (hQ i').mpr ⟨h1, h2⟩, h3⟩
    · rw [commit_payload P hvrp hx hC hreqi] at hC
      exact absurd ⟨i, D, hCR, hC⟩ H
  -- The client's successive requests: infinitely many committed instances.
  choose g hgQ hlt using fun i (hi : Q i) => (step i hi).2
  obtain ⟨f, hf⟩ : ∃ f : ℕ → {i // Q i}, StrictMono (fun n => issued (f n).1) :=
    ⟨fun n => (fun p : {i // Q i} => (⟨g p.1 p.2, hgQ p.1 p.2⟩ : {i // Q i}))^[n]
        ⟨id, (hQ id).mpr ⟨hcc, r, hr, hreq⟩⟩,
      strictMono_nat_of_lt_succ fun n => by
        simp only [Function.iterate_succ_apply']
        exact hlt _ _⟩
  have hinj : Function.Injective (fun n => (f n).1) :=
    fun a b h => hf.injective (congrArg issued h)
  exact Set.infinite_range_of_injective hinj
    (hlive.finite_committed.subset (by rintro _ ⟨n, rfl⟩; exact (step (f n).1 (f n).2).1))

/-- **Theorem `liveness`.** If a correct replica executes command `c`,
or a correct replica receives a request for `c` issued by a correct
client, then every correct replica eventually executes `c`. -/
theorem liveness (hexec : ExecutionAxioms P)
    {c : P.Payload} (hcne : c ≠ P.noop)
    (hsubmitted :
      (∃ r id D, r ∈ P.correct ∧ P.executes r id (c, D)) ∨
      (∃ r id, r ∈ P.correct ∧ P.correctClient (id, c) ∧ P.reqReceived r id c)) :
    ∃ id D, ∀ {r''}, r'' ∈ P.correct → P.executes r'' id (c, D) := by
  rcases hsubmitted with ⟨r, id, D, hr, hexr⟩ | ⟨r, id, hr, hcc, hreq⟩
  · exact ⟨id, D, liveness_executed P hvrp hlive hresub hexec hcne hexr⟩
  · obtain ⟨id', D', hCR', hC'⟩ := bounded_retries P hvrp hlive hresub hr hcc hreq
    exact ⟨id', D', executes_everywhere P hvrp hlive hresub hCR' hC'⟩

end FastBFT

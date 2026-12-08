import FastBFT.SevenF.Liveness

/-!
# Liveness, completed — Theorem `liveness` — `n ≥ 7f+1`

`noop` is only ever produced by the `n ≥ 5f+1` protocol's validation
phase (line `p2-propose-noop-conflict`) to resolve a detected
conflicting commit; since this protocol has no validation phase at
all, `noop` is **never** validly proposed here. This is a genuine
simplification over `FastBFT.LivenessFull`, which needed a whole
`ResubmissionAxioms` scope boundary (Lemmas `bounded-retries`/
`bounded-trans-deps`) precisely to handle the case where an instance
commits `noop` and the client must resubmit. Here, `valid_propose_ne_noop`
derives outright that this can never happen (by the same induction
pattern as `FastBFT.LivenessFull`'s `commit_noop_progress`, but simpler:
there is no `Blocked` branch to divert into, so *every* branch is
immediately impossible), and `commit_cmd_eq` then gives directly what
the paper's own proof of Theorem `sevenf-liveness` asserts by "valid
requests bind `id` to its unique command `c`, the committed value is
`(c,D)`" — no resubmission-chain machinery is needed at all.
-/

namespace FastBFT.SevenF

variable (P : Protocol)

/-- `noop` is never validly proposed by this protocol. -/
theorem valid_propose_ne_noop (hvrp : VoteRequiresValidPropose P) :
    ∀ v, ∀ {id : P.Id} {D : Set P.Id}, ¬ ValidPropose P id v (P.noop, D) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro id D hvp
    obtain ⟨S, hScard, hSstatus, hcase⟩ := hvp
    rcases hcase with hvt | ⟨_hnvt, hft⟩ | ⟨_hnvt, _hnft, hut⟩
    · obtain ⟨T, _hTS, hTcard, hTrel⟩ := hvt
      have hcap := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
      have hf := P.hnf
      have hcorr := P.hcorrect
      have hpos : 0 < (T ∩ P.correct).card := by omega
      obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
      obtain ⟨hrT, hrC⟩ := Finset.mem_inter.mp hr
      obtain ⟨vv, hvv⟩ := hTrel r hrT
      have hvvlt : vv < v := P.statusVote_view_lt hvv
      have hvoted : P.voteSent r id vv (P.noop, D) := P.statusVote_sound hrC hvv
      exact ih vv hvvlt (hvrp hrC hvoted)
    · obtain ⟨T, _hTS, hTcard, hTrel⟩ := hft
      have hcap := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
      have hf := P.hnf
      have hcorr := P.hcorrect
      have hpos : 0 < (T ∩ P.correct).card := by omega
      obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
      obtain ⟨hrT, hrC⟩ := Finset.mem_inter.mp hr
      exact absurd (P.statusFV_sound hrC (hTrel r hrT)) (P.fastVoteSent_ne_noop)
    · obtain ⟨F, dep, hFcard, hFrel, _hDeq⟩ := hut
      have hf := P.hnf
      have hpos : 0 < F.card := by omega
      obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos
      exact absurd (hFrel r hr) (P.fastVoteSent_ne_noop)

/-- Whatever value gets committed for `id` carries the command a
correct replica actually received a request for — "commands are
unique and identifiers are collision-resistant" (`model.tex`; proof
of Theorem `sevenf-liveness`). -/
theorem commit_cmd_eq (hvrp : VoteRequiresValidPropose P)
    {id : P.Id} {x : P.Payload} {D : Set P.Id} (hCommit : Commit P id (x, D))
    {r0 : P.Replica} {c : P.Payload} (hreq : P.reqReceived r0 id c) :
    x = c := by
  rcases hCommit with ⟨Q, hQcard, hQrel⟩ | ⟨v, Q, hQcard, hQrel⟩
  · have hf := P.hnf
    have hpos : 0 < Q.card := by omega
    obtain ⟨q, hq⟩ := nonempty_of_card_pos hpos
    exact P.fastvote_cmd_unique (hQrel q hq) hreq
  · have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
    have hf := P.hnf
    have hc := P.hcorrect
    have hpos : 0 < (Q ∩ P.correct).card := by omega
    obtain ⟨q0, hq0⟩ := nonempty_of_card_pos hpos
    obtain ⟨hq0Q, hq0C⟩ := Finset.mem_inter.mp hq0
    have hvoted0 : P.voteSent q0 id v (x, D) := hQrel q0 hq0Q
    have hvp0 : ValidPropose P id v (x, D) := hvrp hq0C hvoted0
    have hxne : x ≠ P.noop := fun hx => valid_propose_ne_noop P hvrp v (hx ▸ hvp0)
    obtain ⟨T, dep, hTcard, hTrel, _hTexcl⟩ := valid_propose_implies_fast_votes P hvrp v hxne hvp0
    have hcap2 := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
    have hTc := hTcard
    have hpos2 : 0 < (T ∩ P.correct).card := by omega
    obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos2
    obtain ⟨hrT, hrC⟩ := Finset.mem_inter.mp hr
    have hfv : P.fastVoteSent r id (x, dep r) := FVEvidence_of_correct hrC (hTrel r hrT)
    exact P.fastvote_cmd_unique hfv hreq

/-- A commit implies some correct replica received the request for that
instance: a correct replica fast-voted for it, directly or by
`valid-propose-implies-fast-votes`, and correct replicas fast-vote only
for requests they received. -/
theorem commit_implies_requested (hvrp : VoteRequiresValidPropose P)
    {id : P.Id} {x : P.Payload} {D : Set P.Id} (hC : Commit P id (x, D)) :
    CorrectlyRequested P id := by
  have hf := P.hnf
  have hc := P.hcorrect
  rcases hC with ⟨Q, hQcard, hQrel⟩ | ⟨v, Q, hQcard, hQrel⟩
  · have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
    have hpos : 0 < (Q ∩ P.correct).card := by omega
    obtain ⟨q, hq⟩ := nonempty_of_card_pos hpos
    obtain ⟨hqQ, hqC⟩ := Finset.mem_inter.mp hq
    exact ⟨q, x, hqC, P.fastvote_requested hqC (hQrel q hqQ)⟩
  · have hcap := card_inter_ge (α := P.Replica) P.n P.hn Q P.correct
    have hpos : 0 < (Q ∩ P.correct).card := by omega
    obtain ⟨q0, hq0⟩ := nonempty_of_card_pos hpos
    obtain ⟨hq0Q, hq0C⟩ := Finset.mem_inter.mp hq0
    have hvp0 : ValidPropose P id v (x, D) := hvrp hq0C (hQrel q0 hq0Q)
    have hxne : x ≠ P.noop := fun hx => valid_propose_ne_noop P hvrp v (hx ▸ hvp0)
    obtain ⟨T, dep, hTcard, hTrel, -⟩ := valid_propose_implies_fast_votes P hvrp v hxne hvp0
    have hcap2 := card_inter_ge (α := P.Replica) P.n P.hn T P.correct
    have hpos2 : 0 < (T ∩ P.correct).card := by omega
    obtain ⟨r, hr⟩ := nonempty_of_card_pos hpos2
    obtain ⟨hrT, hrC⟩ := Finset.mem_inter.mp hr
    exact ⟨r, x, hrC, P.fastvote_requested hrC (FVEvidence_of_correct hrC (hTrel r hrT))⟩

/-- What liveness still assumes, besides `LivenessAxioms`. -/
structure LivenessExtraAxioms (P : Protocol) : Prop where
  /-- Lines `p1-forward-commit-req`–`p1-forward-commit-req-end` and
  reliable delivery: the requests of a commit's dependencies reach a
  correct replica. -/
  forward_deps :
    ∀ {r id x D}, r ∈ P.correct → P.committedLocally r id (x, D) →
      ∀ id' ∈ D, CorrectlyRequested P id'
  /-- Algorithm `execute-committed` executes an instance once all its
  transitive dependencies are committed. -/
  executes_of_all_deps_committed :
    ∀ {r id x D}, r ∈ P.correct → P.committedLocally r id (x, D) →
      (∀ {id'}, DepPath P id id' → ∃ val, P.committedLocally r id' val) →
      P.executes r id (x, D)

variable {good : P.Id → ℕ → Prop} (hvrp : VoteRequiresValidPropose P)
  (hlive : LivenessAxioms P good) (hextra : LivenessExtraAxioms P)
include hvrp hlive hextra

/-- A dependency of a correctly-requested instance is correctly requested. -/
theorem edge_requested {a b : P.Id} (hCR : CorrectlyRequested P a) (he : DepEdge P a b) :
    CorrectlyRequested P b := by
  obtain ⟨x, D, hC, hb⟩ := he
  obtain ⟨r, _, hr, _⟩ := id hCR
  obtain ⟨val, hval⟩ := invariant3 hlive hCR hr
  have hval' : val = (x, D) := (invariant_1 P hvrp hC (hlive.committedLocally_commit hval)).symm
  rw [hval'] at hval
  exact hextra.forward_deps hr hval b hb

/-- "Applying Lemma `sevenf-liveness-finite-blocking` recursively": every
transitive dependency of a correctly-requested instance is eventually
committed by every correct replica. -/
theorem transitive_deps_committed {id id' : P.Id} (hCR : CorrectlyRequested P id)
    (hp : DepPath P id id') :
    ∀ {r'}, r' ∈ P.correct → ∃ val, P.committedLocally r' id' val := by
  have hCR' : CorrectlyRequested P id' := by
    induction hp with
    | single he => exact edge_requested P hvrp hlive hextra hCR he
    | tail _ he ih => exact edge_requested P hvrp hlive hextra ih he
  intro r' hr'
  exact invariant3 hlive hCR' hr'

/-- A committed instance is executed with its value by every correct replica. -/
theorem executes_everywhere {id : P.Id} {c : P.Payload} {D : Set P.Id}
    (hC : Commit P id (c, D)) :
    ∀ {r''}, r'' ∈ P.correct → P.executes r'' id (c, D) := by
  intro r'' hr''
  have hCR := commit_implies_requested P hvrp hC
  have hcommitted : ∀ {id'}, DepPath P id id' → ∃ val, P.committedLocally r'' id' val :=
    fun hp => transitive_deps_committed P hvrp hlive hextra hCR hp hr''
  have hcl : P.committedLocally r'' id (c, D) := by
    obtain ⟨val, hval⟩ := invariant3 hlive hCR hr''
    have := invariant_1 P hvrp hC (hlive.committedLocally_commit hval)
    rwa [← this] at hval
  exact hextra.executes_of_all_deps_committed hr'' hcl hcommitted

/-- **Theorem `liveness`.** If some replica executes `c` in `id`, every
correct replica executes it in `id`; if a correct replica receives a
request `(id, c)`, every correct replica executes `c` in `id`. -/
theorem liveness (hexec : ExecutionAxioms P) {c : P.Payload}
    (hsubmitted :
      (∃ r id D, P.executes r id (c, D)) ∨
      (∃ r id, r ∈ P.correct ∧ P.reqReceived r id c)) :
    ∃ id D, ∀ {r''}, r'' ∈ P.correct → P.executes r'' id (c, D) := by
  rcases hsubmitted with ⟨r, id, D, hexr⟩ | ⟨r, id, hr, hreq⟩
  · exact ⟨id, D, executes_everywhere P hvrp hlive hextra (hexec.executes_commit hexr)⟩
  · obtain ⟨val, hval⟩ := invariant3 hlive ⟨r, c, hr, hreq⟩ hr
    obtain ⟨x, D⟩ := val
    have hCx : Commit P id (x, D) := hlive.committedLocally_commit hval
    rw [commit_cmd_eq P hvrp hCx hreq] at hCx
    exact ⟨id, D, executes_everywhere P hvrp hlive hextra hCx⟩

end FastBFT.SevenF

import Mathlib

/-!
# Generic quorum-intersection facts

This file collects the purely combinatorial facts that underlie every
"two quorums of replicas must share a correct replica" argument in the
paper's safety proofs (e.g. Lemma `fast-vote-unique`,
Lemma `fast-vote-dependency`, Lemma `status-fastvote-unique`, ...).

The recurring pattern in the paper is:

  * `Q` and `R` are two subsets of an `n`-element universe, each of size
    at least some threshold;
  * hence `|Q ∩ R| ≥ |Q| + |R| - n` (or, when both are subsets of a
    common quorum `S`, `|Q ∩ R| ≥ |Q| + |R| - |S|`);
  * since at most `f` replicas are faulty, if this lower bound exceeds
    `f`, some *correct* replica lies in `Q ∩ R`.

We prove this once, generically, and reuse it everywhere.
-/

namespace FastBFT

variable {α : Type*} [DecidableEq α]

/-- If `Q` and `R` are subsets of a common finite set `S`, the size of
their intersection is at least `|Q| + |R| - |S|`. This is the
inclusion-exclusion bound used implicitly throughout the paper's
"two quorums intersect" arguments. -/
theorem card_inter_ge_of_subset (S Q R : Finset α) (hQ : Q ⊆ S) (hR : R ⊆ S) :
    S.card + (Q ∩ R).card ≥ Q.card + R.card := by
  have hUS : Q ∪ R ⊆ S := Finset.union_subset hQ hR
  have hcard := Finset.card_union_add_card_inter Q R
  have hUcard : (Q ∪ R).card ≤ S.card := Finset.card_le_card hUS
  omega

/-- Specialization of `card_inter_ge_of_subset` to the ambient universe:
if `Q` and `R` are subsets of a `Fintype` `α` with `Fintype.card α = n`,
then `|Q ∩ R| ≥ |Q| + |R| - n`. -/
theorem card_inter_ge [Fintype α] (n : ℕ) (hn : Fintype.card α = n) (Q R : Finset α) :
    n + (Q ∩ R).card ≥ Q.card + R.card := by
  have := card_inter_ge_of_subset (Finset.univ) Q R (Finset.subset_univ Q) (Finset.subset_univ R)
  simpa [Finset.card_univ, hn] using this

/-- Three-way version: if `Q`, `R`, `C` are subsets of a `Fintype` `α`
with `Fintype.card α = n`, then `|Q ∩ R ∩ C| ≥ |Q| + |R| + |C| - 2 * n`.
This is obtained by applying the pairwise bound twice
(`Q ∩ R` against `C`), and is exactly the shape needed to intersect two
`(n-f)`-quorums with the `(n-f)`-sized set of correct replicas, landing
at the `n - 3f` threshold used throughout the paper. -/
theorem card_inter_ge_three [Fintype α] (n : ℕ) (hn : Fintype.card α = n)
    (Q R C : Finset α) :
    2 * n + (Q ∩ R ∩ C).card ≥ Q.card + R.card + C.card := by
  have h1 := card_inter_ge (α := α) n hn Q R
  have h2 := card_inter_ge (α := α) n hn (Q ∩ R) C
  have : (Q ∩ R ∩ C).card = ((Q ∩ R) ∩ C).card := by rw [Finset.inter_assoc]
  omega

omit [DecidableEq α] in
/-- From `0 < S.card` extract a witness element of a `Finset`. Used
throughout to turn a positive lower bound on the size of a quorum
intersection into an actual replica to reason about. -/
theorem nonempty_of_card_pos {S : Finset α} (h : 0 < S.card) : ∃ r, r ∈ S :=
  Finset.card_pos.mp h

end FastBFT

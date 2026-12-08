import FastBFT.LowerBound.Protocol

/-!
# The five-way partition

"Since `3f+1 ≤ n ≤ 5f`, partition the replicas into disjoint sets
`A, B, C, D, E` such that `|A|, |B|, |C|, |D|, |E| ≤ f`." A pure
combinatorial fact about the replicas when `n ≤ 5f`, using nothing of
the protocol but the cited `n ≥ 3f+1` (for the nonemptiness of `A`, `B`,
`C`): repeatedly peel off a subset of size `min f (remaining count)`;
four of the five bounds are then immediate
(`min f _ ≤ f`), and the last (`E`, whatever remains after four
greedy extractions) follows from `n ≤ 5f` by plain arithmetic.
-/

namespace FastBFT.LowerBound

variable (M : Protocol)

private theorem disj_of_subset_sdiff {X Y Z : Finset M.Replica} (h : Y ⊆ X \ Z) :
    Disjoint Z Y :=
  Finset.disjoint_left.mpr fun _r hrZ hrY => (Finset.mem_sdiff.mp (h hrY)).2 hrZ

/-- The five-way partition, as a single packaged existence fact: it
exists when `n ≤ 5f` (and conversely, five parts of size `≤ f` covering
the replicas force `n ≤ 5f`). -/
theorem exists_five_way_partition (hn5f : M.n ≤ 5 * M.f) :
    ∃ A B C D E : Finset M.Replica,
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint A E ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint B E ∧
      Disjoint C D ∧ Disjoint C E ∧ Disjoint D E ∧
      A ∪ B ∪ C ∪ D ∪ E = Finset.univ ∧
      A.card ≤ M.f ∧ B.card ≤ M.f ∧ C.card ≤ M.f ∧ D.card ≤ M.f ∧ E.card ≤ M.f ∧
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty := by
  classical
  have hn3f1 := M.hn3f1
  let U : Finset M.Replica := Finset.univ
  obtain ⟨A, hAU, hAcard⟩ :=
    Finset.exists_subset_card_eq (s := U) (n := min M.f U.card) (min_le_right M.f U.card)
  let R1 : Finset M.Replica := U \ A
  obtain ⟨B, hBR1, hBcard⟩ :=
    Finset.exists_subset_card_eq (s := R1) (n := min M.f R1.card) (min_le_right M.f R1.card)
  let R2 : Finset M.Replica := R1 \ B
  obtain ⟨C, hCR2, hCcard⟩ :=
    Finset.exists_subset_card_eq (s := R2) (n := min M.f R2.card) (min_le_right M.f R2.card)
  let R3 : Finset M.Replica := R2 \ C
  obtain ⟨D, hDR3, hDcard⟩ :=
    Finset.exists_subset_card_eq (s := R3) (n := min M.f R3.card) (min_le_right M.f R3.card)
  let E : Finset M.Replica := R3 \ D
  have hBU : B ⊆ U := hBR1.trans (Finset.sdiff_subset)
  have hCR1 : C ⊆ R1 := hCR2.trans (Finset.sdiff_subset)
  have hCU : C ⊆ U := hCR1.trans (Finset.sdiff_subset)
  have hDR2 : D ⊆ R2 := hDR3.trans (Finset.sdiff_subset)
  have hDR1 : D ⊆ R1 := hDR2.trans (Finset.sdiff_subset)
  have hDU : D ⊆ U := hDR1.trans (Finset.sdiff_subset)
  have hER3 : E ⊆ R3 := Finset.sdiff_subset
  have hER2 : E ⊆ R2 := hER3.trans (Finset.sdiff_subset)
  have hER1 : E ⊆ R1 := hER2.trans (Finset.sdiff_subset)
  have hEU : E ⊆ U := hER1.trans (Finset.sdiff_subset)
  refine ⟨A, B, C, D, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact disj_of_subset_sdiff M hBR1
  · exact disj_of_subset_sdiff M hCR1
  · exact disj_of_subset_sdiff M hDR1
  · exact disj_of_subset_sdiff M hER1
  · exact disj_of_subset_sdiff M hCR2
  · exact disj_of_subset_sdiff M hDR2
  · exact disj_of_subset_sdiff M hER2
  · exact disj_of_subset_sdiff M hDR3
  · exact disj_of_subset_sdiff M hER3
  · exact disj_of_subset_sdiff M (Finset.Subset.refl E)
  · -- Union: unfold each greedy step via `s ∪ (t \ s) = t` for `s ⊆ t`.
    have h1 : A ∪ R1 = U := Finset.union_sdiff_of_subset hAU
    have h2 : B ∪ R2 = R1 := Finset.union_sdiff_of_subset hBR1
    have h3 : C ∪ R3 = R2 := Finset.union_sdiff_of_subset hCR2
    have h4 : D ∪ E = R3 := Finset.union_sdiff_of_subset hDR3
    show A ∪ B ∪ C ∪ D ∪ E = U
    rw [Finset.union_assoc, Finset.union_assoc, Finset.union_assoc, h4, h3, h2, h1]
  · exact hAcard ▸ min_le_left M.f U.card
  · exact hBcard ▸ min_le_left M.f R1.card
  · exact hCcard ▸ min_le_left M.f R2.card
  · exact hDcard ▸ min_le_left M.f R3.card
  · have hR1card : R1.card = U.card - A.card := Finset.card_sdiff_of_subset hAU
    have hR2card : R2.card = R1.card - B.card := Finset.card_sdiff_of_subset hBR1
    have hR3card : R3.card = R2.card - C.card := Finset.card_sdiff_of_subset hCR2
    have hEcard : E.card = R3.card - D.card := Finset.card_sdiff_of_subset hDR3
    have hUcard : U.card = M.n := Finset.card_univ
    omega
  · have hUcard : U.card = M.n := Finset.card_univ
    exact Finset.card_pos.mp (by omega)
  · have hR1card : R1.card = U.card - A.card := Finset.card_sdiff_of_subset hAU
    have hUcard : U.card = M.n := Finset.card_univ
    exact Finset.card_pos.mp (by omega)
  · have hR1card : R1.card = U.card - A.card := Finset.card_sdiff_of_subset hAU
    have hR2card : R2.card = R1.card - B.card := Finset.card_sdiff_of_subset hBR1
    have hUcard : U.card = M.n := Finset.card_univ
    exact Finset.card_pos.mp (by omega)

end FastBFT.LowerBound

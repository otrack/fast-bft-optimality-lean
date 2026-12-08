import FastBFT.LowerBound.Partition

/-!
# Fixed data for the lower-bound proof

"Fix two valid conflicting commands `x` and `y` … partition the
replicas into disjoint sets `A, B, C, D, E` … Fix replicas `a ∈ A`,
`b ∈ B`, and `c ∈ C`." This file bundles that fixed data into a single
structure, `Setup`, threaded through the rest of the proof; one exists
whenever `n ≤ 5f` (`exists_setup`, from `exists_five_way_partition`).

`x` and `y` are commands (`System.Cmd`, pairs `(id, payload)`) whose payloads are
distinct and conflict. Distinctness of the payloads is needed because
Liveness only guarantees that *some* command with a given payload is
executed: with a single payload, executing one command could serve as
"executing" both. Any state machine with two different conflicting
operations (e.g. two writes of different values to the same key) has
such commands.
-/

namespace FastBFT.LowerBound

/-- The partition and designated replicas/commands fixed for the
whole proof. A `Setup` is named `F` (for "fixed data") throughout, as
the paper uses `S` for `c`'s first execution round. -/
structure Setup (M : Protocol) where
  A : Finset M.Replica
  B : Finset M.Replica
  C : Finset M.Replica
  D : Finset M.Replica
  E : Finset M.Replica
  disjAB : Disjoint A B
  disjAC : Disjoint A C
  disjAD : Disjoint A D
  disjAE : Disjoint A E
  disjBC : Disjoint B C
  disjBD : Disjoint B D
  disjBE : Disjoint B E
  disjCD : Disjoint C D
  disjCE : Disjoint C E
  disjDE : Disjoint D E
  hUnion : A ∪ B ∪ C ∪ D ∪ E = Finset.univ
  cardA : A.card ≤ M.f
  cardB : B.card ≤ M.f
  cardC : C.card ≤ M.f
  cardD : D.card ≤ M.f
  cardE : E.card ≤ M.f
  a : M.Replica
  ha : a ∈ A
  b : M.Replica
  hb : b ∈ B
  c : M.Replica
  hc : c ∈ C
  x : M.Cmd
  y : M.Cmd
  hxy : M.conflicts x y
  hpxy : M.payload x ≠ M.payload y

namespace Setup

variable {M : Protocol} (F : Setup M)

theorem a_not_mem_E : F.a ∉ F.E := fun h => (Finset.disjoint_left.mp F.disjAE F.ha) h
theorem a_not_mem_D : F.a ∉ F.D := fun h => (Finset.disjoint_left.mp F.disjAD F.ha) h
theorem b_not_mem_A : F.b ∉ F.A := fun h => (Finset.disjoint_left.mp F.disjAB h) F.hb
theorem b_not_mem_C : F.b ∉ F.C := fun h => (Finset.disjoint_left.mp F.disjBC F.hb) h
theorem c_not_mem_A : F.c ∉ F.A := fun h => (Finset.disjoint_left.mp F.disjAC h) F.hc
theorem c_not_mem_B : F.c ∉ F.B := fun h => (Finset.disjoint_left.mp F.disjBC h) F.hc

/-- A command with `y`'s payload conflicts with `x` (it differs from `x`,
whose payload is different). -/
theorem conflicts_x_of_payload_y {c : M.Cmd} (hc : M.payload c = M.payload F.y) :
    M.conflicts F.x c :=
  ⟨fun h => F.hpxy (by rw [h]; exact hc), by show M.pconflicts (M.payload F.x) (M.payload c); rw [hc]; exact F.hxy.2⟩

/-- A command with `x`'s payload conflicts with `y`. -/
theorem conflicts_y_of_payload_x {c : M.Cmd} (hc : M.payload c = M.payload F.x) :
    M.conflicts F.y c :=
  ⟨fun h => F.hpxy (by rw [h]; exact hc.symm), by
    show M.pconflicts (M.payload F.y) (M.payload c); rw [hc]; exact M.pconflicts_symm F.hxy.2⟩

/-- When `n ≤ 5f`, construct a `Setup` from `exists_five_way_partition`, two fixed
conflicting commands, and a choice of `a ∈ A`, `b ∈ B`, `c ∈ C`
witnessing their nonemptiness. -/
theorem exists_setup (M : Protocol) (hn5f : M.n ≤ 5 * M.f)
    {x y : M.Cmd} (hxy : M.conflicts x y) (hpxy : M.payload x ≠ M.payload y) :
    Nonempty (Setup M) := by
  obtain ⟨A, B, C, D, E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, hAne, hBne, hCne⟩ := exists_five_way_partition M hn5f
  obtain ⟨a, ha⟩ := hAne
  obtain ⟨b, hb⟩ := hBne
  obtain ⟨c, hc⟩ := hCne
  exact ⟨⟨A, B, C, D, E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    h12, h13, h14, h15, h16, a, ha, b, hb, c, hc, x, y, hxy, hpxy⟩⟩

end Setup

end FastBFT.LowerBound

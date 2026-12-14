import OMAStatements.S_mo_467292

-- Credit: @bigdegenenergy

namespace OMA.R_mo_467292_R1

open OMA.S_mo_467292 (suSix)

/-- A nonzero infinitesimal inner symmetry cannot preserve two disjoint Cartans.
This obstruction does not require either orthogonality or spanning. -/
def H1 : Prop :=
  ∀ A B : LieSubalgebra ℝ suSix,
    A.IsCartanSubalgebra → B.IsCartanSubalgebra →
    Disjoint A.toSubmodule B.toSubmodule →
    ∀ X : suSix,
      (∀ a ∈ A, ⁅X, a⁆ ∈ A) → (∀ b ∈ B, ⁅X, b⁆ ∈ B) → X = 0

/-- The open case: seven Killing-orthogonal Cartans whose distinct pairs have
trivial infinitesimal inner stabilizers cannot form an internal direct sum. -/
def H2 : Prop :=
  ∀ C : Fin 7 → LieSubalgebra ℝ suSix,
    (∀ i, (C i).IsCartanSubalgebra) →
    (∀ i j, i ≠ j → ∀ a ∈ C i, ∀ b ∈ C j, killingForm ℝ suSix a b = 0) →
    (∀ i j, i ≠ j → ∀ X : suSix,
      (∀ a ∈ C i, ⁅X, a⁆ ∈ C i) → (∀ b ∈ C j, ⁅X, b⁆ ∈ C j) → X = 0) →
    ¬ DirectSum.IsInternal (fun i => (C i).toSubmodule)

/-- An internal sum supplies disjointness, so the pair obstruction puts any proposed
orthogonal decomposition in the open case. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_467292.main := by
  intro h1 h2 C hC
  have hcartan := hC.1
  have hindep := hC.2.2.submodule_iSupIndep
  refine h2 C hcartan hC.2.1 ?_ hC.2.2
  intro i j hij X hXi hXj
  exact h1 (C i) (C j) (hcartan i) (hcartan j)
    (hindep.pairwiseDisjoint hij) X hXi hXj

/-- Self-normalization puts the infinitesimal symmetry in both Cartans. -/
private lemma pair_stabilizer_trivial : H1 := by
  intro A B hA hB hdis X hXA hXB
  have hxA : X ∈ A.normalizer := (A.mem_normalizer_iff X).2 hXA
  have hxB : X ∈ B.normalizer := (B.mem_normalizer_iff X).2 hXB
  rw [hA.self_normalizing] at hxA
  rw [hB.self_normalizing] at hxB
  have hx : X ∈ A.toSubmodule ⊓ B.toSubmodule := ⟨hxA, hxB⟩
  rw [hdis.eq_bot] at hx
  simpa using hx

end OMA.R_mo_467292_R1

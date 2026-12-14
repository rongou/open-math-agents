import Mathlib

namespace OMA.S_mo_222823

/-- Standard symplectic form `J = [[0, I], [-I, 0]]` on `ℂ^{2n}`. -/
def sympForm (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- The compact symplectic group `Sp(n) = U(2n) ∩ Sp(2n, ℂ)`. -/
def compactSp (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) where
  carrier := {M | M.1.transpose * sympForm n * M.1 = sympForm n}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    change (A.1 * B.1).transpose * sympForm n * (A.1 * B.1) = sympForm n
    calc (A.1 * B.1).transpose * sympForm n * (A.1 * B.1)
        = B.1.transpose * (A.1.transpose * sympForm n * A.1) * B.1 := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = B.1.transpose * sympForm n * B.1 := by rw [hA]
      _ = sympForm n := hB
  inv_mem' := by
    intro A hA
    change (A⁻¹.1).transpose * sympForm n * A⁻¹.1 = sympForm n
    have h1 : A.1 * A⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
    calc (A⁻¹.1).transpose * sympForm n * A⁻¹.1
        = (A⁻¹.1).transpose * (A.1.transpose * sympForm n * A.1) * A⁻¹.1 := by rw [hA]
      _ = (A.1 * A⁻¹.1).transpose * sympForm n * (A.1 * A⁻¹.1) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = sympForm n := by rw [h1]; simp

/-- Block-diagonal embedding `A ↦ diag(A, conj A)` of `U(n)` into `Sp(n)`. -/
noncomputable def embedU (n : ℕ) : Matrix.unitaryGroup (Fin n) ℂ →* compactSp n where
  toFun A :=
    ⟨⟨Matrix.fromBlocks A.1 0 0 (A.1.map (starRingEnd ℂ)), by
      rw [Matrix.mem_unitaryGroup_iff']
      change (Matrix.fromBlocks A.1 0 0 (A.1.map (starRingEnd ℂ))).conjTranspose *
        Matrix.fromBlocks A.1 0 0 (A.1.map (starRingEnd ℂ)) = 1
      rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
      have hA : A.1.conjTranspose * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp A.2
      have hAc : (A.1.map (starRingEnd ℂ)).conjTranspose * (A.1.map (starRingEnd ℂ)) = 1 := by
        have hct : (A.1.map (starRingEnd ℂ)).conjTranspose = A.1.conjTranspose.map (starRingEnd ℂ) := by
          ext i j; simp [Matrix.conjTranspose_apply]
        rw [hct, ← Matrix.map_mul, hA,
          Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
      simp [hA, hAc, Matrix.fromBlocks_one]⟩, by
      change (Matrix.fromBlocks A.1 0 0 (A.1.map (starRingEnd ℂ))).transpose * sympForm n *
        Matrix.fromBlocks A.1 0 0 (A.1.map (starRingEnd ℂ)) = sympForm n
      have hA : A.1.conjTranspose * A.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp A.2
      have h1 : (A.1.map (starRingEnd ℂ)).transpose * A.1 = 1 := by
        simpa [Matrix.conjTranspose, Matrix.transpose_map] using hA
      have h2 : A.1.transpose * (A.1.map (starRingEnd ℂ)) = 1 := by
        have := congrArg (Matrix.map · (starRingEnd ℂ)) h1
        simpa [Matrix.map_mul, Matrix.transpose_map, Matrix.map_map, Function.comp_def,
          Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)] using this
      simp [sympForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h1, h2]⟩
  map_one' := by
    ext : 2
    simp [Matrix.fromBlocks_one, Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)]
  map_mul' A B := by
    ext : 2
    simp [Matrix.fromBlocks_multiply, Matrix.map_mul]

/-- The subgroup `U(n)` inside `Sp(n)`. -/
noncomputable def subgroupU (n : ℕ) : Subgroup (compactSp n) :=
  (embedU n).range

/-- The subgroup `SU(n)` inside `Sp(n)` (image of unitary matrices of determinant 1). -/
noncomputable def subgroupSU (n : ℕ) : Subgroup (compactSp n) :=
  (MonoidHom.ker (Matrix.detMonoidHom.comp (Submonoid.subtype (Matrix.unitaryGroup (Fin n) ℂ)))).map
    (embedU n)

/-- For every `n ≥ 1`, `SU(n) ≤ U(n) ≤ Sp(n)`, and the canonical projection
`Sp(n)/SU(n) → Sp(n)/U(n)` onto the Hermitian symmetric space `Sp(n)/U(n)` is surjective
with every fiber in bijection with the circle group `U(1)`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ hle : subgroupSU n ≤ subgroupU n,
        let π : compactSp n ⧸ subgroupSU n → compactSp n ⧸ subgroupU n :=
          Quotient.map' id (fun _ _ h =>
            (QuotientGroup.leftRel_apply).mpr (hle ((QuotientGroup.leftRel_apply).mp h)))
        Function.Surjective π ∧
        ∀ y : compactSp n ⧸ subgroupU n, Nonempty ({x // π x = y} ≃ Circle) := by
  sorry

end OMA.S_mo_222823

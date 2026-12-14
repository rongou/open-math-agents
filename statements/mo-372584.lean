import Mathlib.Algebra.Lie.Classical

namespace OMA.S_mo_372584

section WeightAndLevi

variable {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
  [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]

def weightSpace (h : LieSubalgebra K l) (M : Type*)
    [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
    (μ : h → K) : Submodule K M where
  carrier := {v : M | ∀ x : h, ⁅(x : l), v⁆ = μ x • v}
  add_mem' {u v} hu hv x := by
    change ⁅(x : l), u + v⁆ = μ x • (u + v)
    rw [lie_add, hu x, hv x, smul_add]
  zero_mem' x := by
    change ⁅(x : l), (0 : M)⁆ = μ x • (0 : M)
    rw [lie_zero, smul_zero]
  smul_mem' c {v} hv x := by
    change ⁅(x : l), c • v⁆ = μ x • (c • v)
    rw [lie_smul, hv x, smul_comm]

end WeightAndLevi

section ConcreteSL3Levi

abbrev sl3Q := LieAlgebra.SpecialLinear.sl (Fin 3) ℚ

def leviSL3 : LieSubalgebra ℚ sl3Q where
  carrier := {X : sl3Q | X.1 0 2 = 0 ∧ X.1 1 2 = 0 ∧ X.1 2 0 = 0 ∧ X.1 2 1 = 0}
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      change (X.1 + Y.1) _ _ = 0 <;>
      simp [hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2]
  zero_mem' := ⟨rfl, rfl, rfl, rfl⟩
  smul_mem' c {X} hX := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      change (c • X.1) _ _ = 0 <;>
      simp [hX.1, hX.2.1, hX.2.2.1, hX.2.2.2]
  lie_mem' {X Y} hX hY := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      change (X.1 * Y.1 - Y.1 * X.1) _ _ = 0 <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three,
        hX.1, hX.2.1, hX.2.2.1, hX.2.2.2, hY.1, hY.2.1, hY.2.2.1, hY.2.2.2]

def cartanLevi : LieSubalgebra ℚ leviSL3 where
  carrier := {X : leviSL3 | X.1.1 0 1 = 0 ∧ X.1.1 1 0 = 0}
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_⟩ <;>
      change (X.1.1 + Y.1.1) _ _ = 0 <;>
      simp [hX.1, hX.2, hY.1, hY.2]
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {X} hX := by
    refine ⟨?_, ?_⟩ <;>
      change (c • X.1.1) _ _ = 0 <;>
      simp [hX.1, hX.2]
  lie_mem' {X Y} hX hY := by
    have hXl := X.2
    have hYl := Y.2
    refine ⟨?_, ?_⟩ <;>
      change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) _ _ = 0 <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, hX.1, hX.2, hY.1, hY.2,
        hXl.1, hXl.2.1, hXl.2.2.1, hXl.2.2.2, hYl.1, hYl.2.1, hYl.2.2.1, hYl.2.2.2]

def sl2IdealLevi : LieIdeal ℚ leviSL3 where
  carrier := {X : leviSL3 | X.1.1 2 2 = 0}
  add_mem' {X Y} hX hY := by
    have hX' : X.1.1 2 2 = 0 := hX
    have hY' : Y.1.1 2 2 = 0 := hY
    change (X.1.1 + Y.1.1) 2 2 = 0
    simp [hX', hY']
  zero_mem' := rfl
  smul_mem' c {X} hX := by
    have hX' : X.1.1 2 2 = 0 := hX
    change (c • X.1.1) 2 2 = 0
    simp [hX']
  lie_mem {X Y} _ := by
    have hXl := X.2
    have hYl := Y.2
    change (X.1.1 * Y.1.1 - Y.1.1 * X.1.1) 2 2 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_three,
      hXl.1, hXl.2.1, hXl.2.2.1, hXl.2.2.2, hYl.1, hYl.2.1, hYl.2.2.1, hYl.2.2.2]
    ring

end ConcreteSL3Levi

theorem main :
    (∀ {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
        [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]
        (h : LieSubalgebra K l) (gI : LieIdeal K l)
        (_hlevi : h.toSubmodule ⊔ gI.toSubmodule = ⊤),
        (∀ (lam : h → K) (v : M), v ∈ weightSpace h M lam →
          ∃ N : LieSubmodule K l M,
            v ∈ N ∧
            N.toSubmodule = (LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M)).toSubmodule) ∧
        ((⨆ μ : h → K, weightSpace h M μ) = ⊤ →
          iSupIndep (weightSpace h M) ∧
          ∀ N : Submodule K M, (∀ x : h, ∀ w ∈ N, ⁅(x : l), w⁆ ∈ N) →
            N = ⨆ μ : h → K, N ⊓ weightSpace h M μ) ∧
        ((⨆ μ : h → K, weightSpace h M μ) = ⊤ →
          (∀ (μ : h → K) (v : M), v ∈ weightSpace h M μ →
            Module.Finite K (LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M))) →
          ∀ u : M, ∃ N' : LieSubmodule K l M, Module.Finite K N' ∧ u ∈ N')) ∧
    (∀ {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
        [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M],
        (∀ u : M, ∃ N' : LieSubmodule K l M, Module.Finite K N' ∧ u ∈ N') →
        (∀ N : LieSubmodule K l M, Module.Finite K N →
          ∀ U : LieSubmodule K l M, U ≤ N →
            ∃ W : LieSubmodule K l M, W ≤ N ∧ U ⊓ W = ⊥ ∧ U ⊔ W = N) →
        ∃ T : Set (LieSubmodule K l M),
          (∀ S ∈ T, IsAtom S ∧ Module.Finite K S) ∧
          iSupIndep (fun S : T => (S : LieSubmodule K l M)) ∧
          (⨆ S : T, (S : LieSubmodule K l M)) = ⊤) ∧
    (cartanLevi.toSubmodule ⊔ sl2IdealLevi.toSubmodule = ⊤ ∧
      sl2IdealLevi ≠ ⊤ ∧ cartanLevi ≠ ⊤) := by
  sorry

end OMA.S_mo_372584

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.S_mo_247677

/--
MathOverflow 247677: Roots and reflecting hyperplanes of complex reflection groups
(`G(m, p, n)` and the first exceptional Shephard group `G₄`).

Formalizes explicit complex reflections, their orders, and their reflecting
hyperplanes:
1. (Infinite family `G(m, p, n)`, monomial transposition reflections) For any
   `n : ℕ`, distinct `i j : Fin n`, and `ζ : ℂ` with `ζ ≠ 0`, the linear map
   `s : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)` swapping coordinate `i` with `ζ * x j`
   and coordinate `j` with `ζ⁻¹ * x i` satisfies `s ∘ₗ s = id` (order 2) and
   fixes the hyperplane `{x | x i = ζ * x j}` pointwise (`s x = x ↔ x i = ζ * x j`).
2. (Infinite family `G(m, p, n)`, diagonal reflections) For any `n : ℕ`,
   `i : Fin n`, and `r`-th root of unity `η : ℂ` (`η ^ r = 1`, `η ≠ 1`), the
   diagonal map `t` scaling coordinate `i` by `η` satisfies `t ^ r = 1` and
   fixes the hyperplane `{x | x i = 0}` pointwise (`t x = x ↔ x i = 0`).
3. (Exceptional Shephard group `G₄` in `GL₂(ℂ)`) For any primitive cube root of
   unity `ω : ℂ` (`ω ^ 2 + ω + 1 = 0`), the two explicit matrices
   `s = diag(1, ω)` and `t = (1/3) * [[2ω+1, 1-ω], [2(1-ω), ω+2]]` satisfy
   `s ^ 3 = 1`, `t ^ 3 = 1`, `s ≠ 1`, `t ≠ 1`, the braid relation `s * t * s = t * s * t`,
   and have exact 1-dimensional reflecting hyperplanes `{v | v 1 = 0}` and
   `{v | v 1 = 2 * v 0}` respectively.

Credit: @yhay81
-/
theorem main :
    (∀ (n : ℕ) (i j : Fin n), i ≠ j → ∀ (ζ : ℂ), ζ ≠ 0 →
      let s : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
        { toFun := fun x k => if k = i then ζ * x j else if k = j then ζ⁻¹ * x i else x k
          map_add' := fun x y => by
            ext k
            simp only [Pi.add_apply]
            split_ifs <;> simp [mul_add]
          map_smul' := fun c x => by
            ext k
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp [mul_left_comm] }
      s.comp s = LinearMap.id ∧
      (∀ x : Fin n → ℂ, s x = x ↔ x i = ζ * x j)) ∧
    (∀ (n : ℕ) (i : Fin n) (r : ℕ) (η : ℂ), η ^ r = 1 → η ≠ 1 →
      let t : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
        { toFun := fun x k => if k = i then η * x i else x k
          map_add' := fun x y => by
            ext k
            simp only [Pi.add_apply]
            split_ifs <;> simp [mul_add]
          map_smul' := fun c x => by
            ext k
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> simp [mul_left_comm] }
      (t ^ r = 1) ∧
      (∀ x : Fin n → ℂ, t x = x ↔ x i = 0)) ∧
    (∀ (ω : ℂ), ω ^ 2 + ω + 1 = 0 →
      let s : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, ω]]
      let t : Matrix (Fin 2) (Fin 2) ℂ :=
        ![![(2 * ω + 1) / 3, (1 - ω) / 3], ![2 * (1 - ω) / 3, (ω + 2) / 3]]
      s ^ 3 = 1 ∧ t ^ 3 = 1 ∧ s ≠ 1 ∧ t ≠ 1 ∧
      s * t * s = t * s * t ∧
      (∀ v : Fin 2 → ℂ, s.mulVec v = v ↔ v 1 = 0) ∧
      (∀ v : Fin 2 → ℂ, t.mulVec v = v ↔ v 1 = 2 * v 0)) := by
  sorry

end OMA.S_mo_247677

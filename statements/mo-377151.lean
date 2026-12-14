import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bigness and self-intersection of the positive part of Zariski decomposition

Source: https://mathoverflow.net/questions/377151
Credit: @yhay81

The question asks why, on a smooth projective surface `X`, if `D = P_D + N_D`
is the Zariski decomposition of a big `ℝ`-divisor `D` (where `P_D` is nef,
`N_D = ∑ a_i C_i` is effective with negative-definite Gram matrix `(C_i · C_j)`
and `P_D · C_i = 0`), then `P_D` is itself big.

We formalize both arguments from the question and comments:
1. **Cone characterization (maximality of `P_D`):** In a real vector space `V`
   with an effective cone `Eff` (closed under addition), nef cone `Nef`, ample
   cone `Amp ⊆ Nef`, and `Big = {D | ∃ A ∈ Amp, ∃ E ∈ Eff, D = A + E}`, if
   `D ∈ Big` and `P_D` is the maximal nef divisor with `D - P_D ∈ Eff` (i.e.,
   for every `P ∈ Nef` with `D - P ∈ Eff`, we have `P_D - P ∈ Eff`), then
   `P_D ∈ Big`. Moreover, `Big + Eff ⊆ Big`.
2. **Intersection-form monotonicity:** Given a symmetric bilinear intersection
   form `I : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`, if `D = P_D + ∑ i, a_i • C_i` with
   `∀ i, I P_D (C_i) = 0` and negative-definite Gram matrix
   (`∀ v ≠ 0, ∑ i, ∑ j, v i * v j * I (C_i) (C_j) < 0`), then
   `I D D ≤ I P_D P_D`, with strict inequality whenever `a ≠ 0`.
-/

namespace OMA.S_mo_377151

theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V]
      (Eff Nef Amp : Set V),
      (∀ x ∈ Eff, ∀ y ∈ Eff, x + y ∈ Eff) →
      Amp ⊆ Nef →
      let Big : Set V := {D : V | ∃ A ∈ Amp, ∃ E ∈ Eff, D = A + E}
      (∀ D ∈ Big, ∀ E ∈ Eff, D + E ∈ Big) ∧
      (∀ D ∈ Big, ∀ P_D : V,
        (∀ P ∈ Nef, D - P ∈ Eff → P_D - P ∈ Eff) →
        P_D ∈ Big)) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V]
      (I : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
      (_hSym : ∀ x y : V, I x y = I y x)
      (r : ℕ) (C : Fin r → V) (a : Fin r → ℝ) (P_D : V)
      (_hOrth : ∀ i : Fin r, I P_D (C i) = 0)
      (_hNegDef : ∀ v : Fin r → ℝ, v ≠ 0 →
        ∑ i : Fin r, ∑ j : Fin r, v i * v j * I (C i) (C j) < 0),
      let D : V := P_D + ∑ i : Fin r, a i • C i
      I D D ≤ I P_D P_D ∧ (a ≠ 0 → I D D < I P_D P_D)) := by
  sorry

end OMA.S_mo_377151

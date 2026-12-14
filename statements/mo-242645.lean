import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Ring.Subring.Defs

/-! # Normalizer of the Iwahori subgroup in PGL_n(K) (maximal compact vs. parahoric)
Source: https://mathoverflow.net/questions/242645
Credit: @yhay81

The question asks when maximal compact subgroups of a reductive group over a non-archimedean
field coincide with maximal parahoric subgroups. As Answer 2 explains, when G is not simply
connected — specifically for PGL_n(K) (n ≥ 2) — the normalizer of the Iwahori subgroup I
is strictly larger than I (a maximal compact subgroup that is not parahoric): it is generated
by I together with the explicit cyclic shift element Π defined by Π(e_j) = e_{j-1} (j ≥ 1)
and Π(e_0) = ϖ e_{n-1}, where ϖ is a uniformizer of the valuation ring O ⊂ K.
We formalize this exact construction for any field K, subring O ⊂ K, nonzero non-unit
ϖ ∈ O (ϖ⁻¹ ∉ O), and n ≥ 2:
(1) Π is invertible in GL_n(K);
(2) Π^n = ϖ · I_n (so Π has finite order n modulo scalars K^× · I_n, i.e. in PGL_n(K));
(3) Π normalizes the Iwahori subgroup I (matrices A ∈ GL_n(K) such that A, A⁻¹ have entries
    in O and strictly lower-triangular entries in ϖ · O);
(4) no nonzero scalar multiple c · Π lies in I (so Π generates a nontrivial extension of I
    in PGL_n(K)).
-/
namespace OMA.S_mo_242645

theorem main :
    ∀ (K : Type) [Field K] (O : Subring K) (ϖ : K),
      ϖ ∈ O → ϖ ≠ 0 → ϖ⁻¹ ∉ O →
      ∀ (n : ℕ), 2 ≤ n →
      let isIwahori : Matrix (Fin n) (Fin n) K → Prop := fun A =>
        (∀ i j : Fin n, A i j ∈ O) ∧
        (∀ i j : Fin n, j < i → ∃ r ∈ O, A i j = ϖ * r)
      let Iwahori : Set (Matrix.GeneralLinearGroup (Fin n) K) :=
        {A | isIwahori A.1 ∧ isIwahori A⁻¹.1}
      ∃ Pi : Matrix.GeneralLinearGroup (Fin n) K,
        Pi.1 ^ n = ϖ • (1 : Matrix (Fin n) (Fin n) K) ∧
        (∀ A ∈ Iwahori, Pi * A * Pi⁻¹ ∈ Iwahori) ∧
        (∀ c : K, ∀ A ∈ Iwahori, c • Pi.1 ≠ A.1) := by
  sorry

end OMA.S_mo_242645

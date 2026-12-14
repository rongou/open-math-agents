import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Data.Int.Interval

/-!
# Counterexample to Intrinsic Characterization of Perfect Complexes (MO-416488)

Let `X` be a smooth proper variety over a field `k`. While every perfect complex `F`
on `X` has perfect `RHom_X(F, F)` over `k`, the converse fails for quasicoherent
complexes `F` (Bhargav Bhatt's counterexample): take an elliptic curve `E`, a
non-torsion degree-zero line bundle `L`, its total space `Y = Spec_E(⊕_{n≥0} L^{-n})`
embedded as an open subvariety `j : Y ↪ X` of a smooth projective surface `X`,
and `F := j_* O_Y`.

We formalize:
1. **Chart non-coherence & adjunction**: For any nontrivial commutative ring `R`,
   under the `R[u]`-algebra structure `toLaurent : R[u] →+* R[u, u⁻¹]`, the
   localization `R[u, u⁻¹]` is not finitely generated as an `R[u]`-module, and
   every `R[u]`-linear endomorphism of `R[u, u⁻¹]` is uniquely multiplication by
   an element of `R[u, u⁻¹]`.
2. **Global cohomology finiteness on `Y`**: If `H(n, q)` models `H^q(E, L^{⊗ n})`
   with `H(0, q)` finite-dimensional and vanishing for `q ≥ 2`, and `H(-n, q) = 0`
   for all `n ≥ 1`, then `⨁_{n : ℕ} H(-n, q) ≃ₗ[k] H(0, q)`, so total cohomology
   is finite-dimensional in every degree and vanishes for `q ≥ 2`.
3. **Forward direction for bounded perfect `k`-complexes**: A bounded complex of
   finite-dimensional `k`-vector spaces has finite-dimensional `Hom` in every
   degree, vanishing outside a bounded range.
4. **Explicit counterexample refuting the converse** over every field `k`.
-/

namespace OMA.S_mo_416488

open Polynomial LaurentPolynomial DirectSum

universe u

/-- The `R[X]`-algebra structure on `R[T;T⁻¹]` induced by `Polynomial.toLaurent`. -/
noncomputable abbrev polyLaurentAlgebra (R : Type*) [CommRing R] : Algebra R[X] R[T;T⁻¹] :=
  (Polynomial.toLaurent : R[X] →+* R[T;T⁻¹]).toAlgebra

/-- The degree-`m` endomorphism space `∏_{i ∈ [a, b]} Hom_k(P i, P (i + m))` of a
bounded cochain complex `P` supported in `[a, b]`. -/
abbrev BoundedComplexHom (k : Type*) [Field k] (a b : ℤ)
    (P : ℤ → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)] (m : ℤ) : Type _ :=
  ∀ i : Finset.Icc a b, P i.1 →ₗ[k] P (i.1 + m)

theorem main :
    -- 1. Chart non-finiteness and endomorphism adjunction for R[u, u⁻¹] over R[u]
    (∀ (R : Type*) [CommRing R] [Nontrivial R],
      letI : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
      ¬ Module.Finite R[X] R[T;T⁻¹] ∧
      (∀ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹], ∃! c : R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c) ∧
      (∀ c : R[T;T⁻¹], ∃ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c)) ∧
    -- 2. Global cohomology finiteness of ⊕_{n ≥ 0} H^q(E, L^{-n}) when L is non-torsion degree 0
    (∀ (k : Type*) [Field k] (H : ℤ → ℕ → Type*)
      [∀ n q, AddCommGroup (H n q)] [∀ n q, Module k (H n q)],
      (∀ q, FiniteDimensional k (H 0 q)) →
      (∀ q, 2 ≤ q → Subsingleton (H 0 q)) →
      (∀ n : ℕ, 1 ≤ n → ∀ q, Subsingleton (H (-(n : ℤ)) q)) →
      ∀ q : ℕ,
        Nonempty ((⨁ n : ℕ, H (-(n : ℤ)) q) ≃ₗ[k] H 0 q) ∧
        FiniteDimensional k (⨁ n : ℕ, H (-(n : ℤ)) q) ∧
        (2 ≤ q → Subsingleton (⨁ n : ℕ, H (-(n : ℤ)) q))) ∧
    -- 3. Forward direction: bounded complexes of finite-dimensional k-spaces have bounded fin-dim Hom
    (∀ (k : Type*) [Field k] (a b : ℤ)
      (P : ℤ → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)],
      (∀ i, FiniteDimensional k (P i)) →
      (∀ i, i ∉ Finset.Icc a b → Subsingleton (P i)) →
      ∀ m : ℤ,
        FiniteDimensional k (BoundedComplexHom k a b P m) ∧
        (b - a < m → Subsingleton (BoundedComplexHom k a b P m)) ∧
        (m < a - b → Subsingleton (BoundedComplexHom k a b P m))) ∧
    -- 4. Explicit counterexample over every field k
    (∀ (k : Type u) [Field k],
      let R := k[X]
      letI : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
      ∃ (H : ℤ → ℕ → Type u)
        (_ : ∀ n q, AddCommGroup (H n q)) (_ : ∀ n q, Module k (H n q)),
          (∀ q, FiniteDimensional k (⨁ n : ℕ, H (-(n : ℤ)) q)) ∧
          (∀ q, 2 ≤ q → Subsingleton (⨁ n : ℕ, H (-(n : ℤ)) q)) ∧
          (∀ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹], ∃! c : R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c) ∧
          ¬ Module.Finite R[X] R[T;T⁻¹]) := by
  sorry

end OMA.S_mo_416488

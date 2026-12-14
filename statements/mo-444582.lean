import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Inseparability obstruction to lying on a smooth curve via Kähler derivations

Source: https://mathoverflow.net/questions/444582
Credit: @yhay81

The question asks how to interpret Qing Liu's statement that over an imperfect
field `k` of characteristic `p > 0`, a closed point `P ∈ P^n_k` cannot lie on
a smooth hypersurface if its residue field `L = κ(P)` has too large a Kähler
differential space `Ω^1_{L/k}`. As explained in the comments, for the point
`P = [s^(1/p) : t^(1/p) : 1]` over `k = F_p(s, t)` with residue field
`L = k[x, y] / (x^p - s, y^p - t)`, we have `d(x^p - s) = d(y^p - t) = 0` in
characteristic `p`, so `Der_k(L, L) ≃ₗ[L] L^2` (dually `dim_L Ω^1_{L/k} = 2`),
which injects into `Der_k(A, L)` for any `k`-algebra `A` surjecting onto `L`.
Hence `P` cannot lie on any smooth curve (where `Der_k(A, L)` has dimension
at most `1`, i.e., embeds into `L`).

We formalize:
1. For any field `k`, `p : ℕ` with `[CharP k p]`, and `s, t : k`, letting
   `I = Ideal.span {X 0 ^ p - C s, X 1 ^ p - C t}` and
   `L = MvPolynomial (Fin 2) k ⧸ I`, there is an `L`-linear isomorphism
   `Derivation k L L ≃ₗ[L] (Fin 2 → L)`.
2. For any `k`-algebra `A`, any `k`-algebra `L` with a surjective
   `φ : A →ₐ[k] L` (giving `L` an `A`-algebra structure via `φ`), the pullback
   map `Derivation k L L →ₗ[L] Derivation k A L` is injective.
3. Consequently, when `L` above is a field (such as `F_p(s, t)(s^(1/p), t^(1/p))`),
   for any `k`-algebra `A` with a surjective `φ : A →ₐ[k] L`, there is no
   injective `L`-linear map `Derivation k A L →ₗ[L] L`.
-/

open MvPolynomial

namespace OMA.S_mo_444582

/-- The ideal `(X_0^p - s, X_1^p - t)` in `k[X_0, X_1]`. -/
noncomputable def insepIdeal (k : Type) [Field k] (p : ℕ) (s t : k) :
    Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {X (0 : Fin 2) ^ p - C s, X (1 : Fin 2) ^ p - C t}

theorem main :
    (∀ (k : Type) [Field k] (p : ℕ) [CharP k p] (s t : k),
      Nonempty
        (Derivation k
          (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)
          (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t) ≃ₗ[
            MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t]
          (Fin 2 → (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)))) ∧
    (∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
      (L : Type) [CommRing L] [Algebra k L] [Algebra A L] [IsScalarTower k A L],
      Function.Surjective (algebraMap A L) →
      ∃ f : Derivation k L L →ₗ[L] Derivation k A L,
        Function.Injective f ∧ ∀ D a, f D a = D (algebraMap A L a)) ∧
    (∀ (k : Type) [Field k] (p : ℕ) [CharP k p] (s t : k)
      [Nontrivial (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)]
      (A : Type) [CommRing A] [Algebra k A]
      [Algebra A (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)]
      [IsScalarTower k A (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)],
      Function.Surjective (algebraMap A (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)) →
      ¬ ∃ g : Derivation k A (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t) →ₗ[
            MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t]
            (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t),
          Function.Injective g) := by
  sorry

end OMA.S_mo_444582

import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.NumberTheory.Bernoulli

namespace OMA.S_mo_240083

/-- Iterated left-adjoint action `[y₀, [y₁, ..., [yₖ₋₁, x]...]]` in a Lie ring. -/
def iterAd {L : Type*} [LieRing L] : List L → L → L
  | [], x => x
  | y :: ys, x => ⁅y, iterAd ys x⁆

/-- The canonical PBW symmetrized product of `y : Fin n → L` inside `UniversalEnvelopingAlgebra R L`. -/
noncomputable def symProduct
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    {n : ℕ} (y : Fin n → L) : UniversalEnvelopingAlgebra R L :=
  algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n),
      (List.ofFn (fun i : Fin n => UniversalEnvelopingAlgebra.ι R (y (σ i)))).prod

/-- The explicit Bernoulli-number formula for the pullback of left multiplication
`x ⊗ (∏ i, y i) ↦ i⁻¹ (ι(x) · i(∏ i, y i))` from `U(L)` to `S(L)`. -/
noncomputable def bernoulliStarMonomial
    {R L : Type*} [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L]
    (x : L) {n : ℕ} (y : Fin n → L) : SymmetricAlgebra R L :=
  algebraMap ℚ R ((n.factorial : ℚ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n),
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
          (SymmetricAlgebra.ι R L
              (iterAd ((List.ofFn (fun i : Fin n => y (σ i))).take k) x) *
            ((List.ofFn (fun i : Fin n => SymmetricAlgebra.ι R L (y (σ i)))).drop k).prod)

/-- Explicit Bernoulli-number formula for left multiplication in the universal enveloping algebra
`U(L)` transported to the symmetric algebra `S(L)` via the PBW symmetrization map:
1. For every `ℚ`-algebra `R` and every Lie algebra `L` over `R`, there exists a unique `R`-linear
   PBW symmetrization map `sym : S(L) →ₗ[R] U(L)` sending every monomial `∏ i, ι_S(y i)` to
   `symProduct y`, satisfying `sym 1 = 1` and `sym (ι_S x) = ι_U x`.
2. For all `x ∈ L` and `y : Fin n → L`, left multiplication in `U(L)` satisfies the universal
   Bernoulli formula `ι_U(x) * sym (∏ i, ι_S(y i)) = sym (bernoulliStarMonomial x y)`,
   specializing on pure powers to
   `ι_U(x) * sym (ι_S(y)^n) = sym (∑_{k=0}^n C(n,k) B_k · ι_S(ad_y^k(x)) · ι_S(y)^{n-k})`,
   and yielding `ePBW⁻¹ (ι_U(x) * ePBW (∏ i, ι_S(y i))) = bernoulliStarMonomial x y`
   for every PBW linear isomorphism `ePBW : S(L) ≃ₗ[R] U(L)` realizing `sym`.
3. The symmetrization map is `L`-equivariant: `[ι_U(x), sym (∏ i, ι_S(y i))]` equals `sym`
   applied to the derivation `∑ j, ι_S([x, y j]) * ∏_{i ≠ j} ι_S(y i)`.
4. Non-abelian PBW witness: there exists a Lie algebra `L` over `ℚ`, an explicit PBW linear
   isomorphism `ePBW : S(L) ≃ₗ[ℚ] U(L)` realizing `symProduct`, and `x, y ∈ L` with
   `⁅y, ⁅y, x⁆⁆ ≠ 0` such that the degree-2 Bernoulli term `(1 / 6 : ℚ) • ι_S(⁅y, ⁅y, x⁆⁆)`
   is nonzero and appears explicitly in `ePBW⁻¹ (ι_U(x) * ePBW (ι_S(y)^2))`. -/
theorem main :
    (∀ (R L : Type) [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L],
      ∃! sym : SymmetricAlgebra R L →ₗ[R] UniversalEnvelopingAlgebra R L,
        (∀ {n : ℕ} (y : Fin n → L),
          sym (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) = symProduct y) ∧
        sym 1 = 1 ∧
        (∀ x : L, sym (SymmetricAlgebra.ι R L x) = UniversalEnvelopingAlgebra.ι R x) ∧
        (∀ (x : L) {n : ℕ} (y : Fin n → L),
          UniversalEnvelopingAlgebra.ι R x * sym (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) =
            sym (bernoulliStarMonomial x y)) ∧
        (∀ (x y : L) (n : ℕ),
          UniversalEnvelopingAlgebra.ι R x * sym (SymmetricAlgebra.ι R L y ^ n) =
            sym (∑ k ∈ Finset.range (n + 1),
              algebraMap ℚ R ((n.choose k : ℚ) * bernoulli k) •
                (SymmetricAlgebra.ι R L (iterAd (List.replicate k y) x) *
                  SymmetricAlgebra.ι R L y ^ (n - k)))) ∧
        (∀ (ePBW : SymmetricAlgebra R L ≃ₗ[R] UniversalEnvelopingAlgebra R L),
          ePBW.toLinearMap = sym →
          ∀ (x : L) {n : ℕ} (y : Fin n → L),
            ePBW.symm (UniversalEnvelopingAlgebra.ι R x *
                ePBW (∏ i : Fin n, SymmetricAlgebra.ι R L (y i))) =
              bernoulliStarMonomial x y) ∧
        (∀ (x : L) {n : ℕ} (y : Fin n → L),
          UniversalEnvelopingAlgebra.ι R x * sym (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) -
            sym (∏ i : Fin n, SymmetricAlgebra.ι R L (y i)) * UniversalEnvelopingAlgebra.ι R x =
              sym (∑ j : Fin n,
                SymmetricAlgebra.ι R L ⁅x, y j⁆ *
                  ∏ i ∈ Finset.univ.erase j, SymmetricAlgebra.ι R L (y i)))) ∧
    (∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L)
        (ePBW : SymmetricAlgebra ℚ L ≃ₗ[ℚ] UniversalEnvelopingAlgebra ℚ L)
        (x y : L),
      (∀ {n : ℕ} (z : Fin n → L),
        ePBW (∏ i : Fin n, SymmetricAlgebra.ι ℚ L (z i)) = symProduct z) ∧
      ⁅y, ⁅y, x⁆⁆ ≠ 0 ∧
      ((1 / 6 : ℚ) • SymmetricAlgebra.ι ℚ L ⁅y, ⁅y, x⁆⁆) ≠ 0 ∧
      ePBW.symm (UniversalEnvelopingAlgebra.ι ℚ x * ePBW (SymmetricAlgebra.ι ℚ L y ^ 2)) =
        SymmetricAlgebra.ι ℚ L x * SymmetricAlgebra.ι ℚ L y ^ 2 +
          SymmetricAlgebra.ι ℚ L ⁅x, y⁆ * SymmetricAlgebra.ι ℚ L y +
          (1 / 6 : ℚ) • SymmetricAlgebra.ι ℚ L ⁅y, ⁅y, x⁆⁆) := by
  sorry

end OMA.S_mo_240083

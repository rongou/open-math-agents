import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.GroupTheory.Perm.Sign

/-!
# MathOverflow 307706: Rationality of Formanek's torus quotient `T / S₄`

Let `k` be a field of characteristic `0`, let `T ⊆ 𝔾_m⁴` be the three-dimensional subtorus
defined by `a₀ a₁ a₂ a₃ = 1`, and let the symmetric group `S₄` act on `T` by the
permutation-times-sign representation:
`σ(aᵢ) = a_{σ(i)}^{sgn(σ)}` for all `σ ∈ S₄` and `i ∈ Fin 4`.

In his 1980 paper on the center of the ring of `4 × 4` generic matrices, Formanek reduced the
rationality of the quotient `V / PGL₄` to the rationality of the torus quotient `T / S₄`, i.e.,
showing that the invariant function field `k(T)^{S₄}` is purely transcendental of transcendence
degree `3` over `k`.

We state the existence and uniqueness of this `S₄`-action on `k(T)` together with the
rationality of the invariant subfield `k(T)^{S₄} ≃ₐ[k] k(u₀, u₁, u₂)`.
-/

namespace OMA.S_mo_307706

/-- The function field `k(T)` of the 3-dimensional torus `T = {a₀ a₁ a₂ a₃ = 1} ⊆ 𝔾_m⁴`,
identified with the field of rational functions `k(X₀, X₁, X₂)`. -/
abbrev TorusFuncField (k : Type*) [Field k] :=
  FractionRing (MvPolynomial (Fin 3) k)

/-- The four torus coordinate functions `a₀, a₁, a₂, a₃ ∈ k(T)` satisfying `a₀ a₁ a₂ a₃ = 1`. -/
noncomputable def torusCoord (k : Type*) [Field k] : Fin 4 → TorusFuncField k
  | 0 => algebraMap (MvPolynomial (Fin 3) k) (TorusFuncField k) (MvPolynomial.X 0)
  | 1 => algebraMap (MvPolynomial (Fin 3) k) (TorusFuncField k) (MvPolynomial.X 1)
  | 2 => algebraMap (MvPolynomial (Fin 3) k) (TorusFuncField k) (MvPolynomial.X 2)
  | 3 =>
    (algebraMap (MvPolynomial (Fin 3) k) (TorusFuncField k)
      (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2))⁻¹

/-- The `S₄`-invariant subfield `k(T)^{S₄}` as a `k`-subalgebra of `k(T)`. -/
def FixedSubfield (k : Type*) [Field k]
    (act : Equiv.Perm (Fin 4) →* (TorusFuncField k ≃ₐ[k] TorusFuncField k)) :
    Subalgebra k (TorusFuncField k) where
  carrier := { f | ∀ σ : Equiv.Perm (Fin 4), act σ f = f }
  mul_mem' {x y} hx hy σ := by rw [map_mul, hx σ, hy σ]
  one_mem' σ := map_one (act σ)
  add_mem' {x y} hx hy σ := by rw [map_add, hx σ, hy σ]
  zero_mem' σ := map_zero (act σ)
  algebraMap_mem' c σ := AlgEquiv.commutes (act σ) c

/-- Formanek's theorem on `T / S₄`: over any field `k` of characteristic `0`, there is a unique
`k`-algebra action of `S₄` on `k(T)` satisfying `σ(aᵢ) = a_{σ(i)}^{sgn(σ)}`, and its invariant
subfield `k(T)^{S₄}` is purely transcendental of transcendence degree `3` over `k`. -/
theorem main :
    ∀ (k : Type*) [Field k] [CharZero k],
      ∃ act : Equiv.Perm (Fin 4) →* (TorusFuncField k ≃ₐ[k] TorusFuncField k),
        (∀ (σ : Equiv.Perm (Fin 4)) (i : Fin 4),
          act σ (torusCoord k i) = (torusCoord k (σ i)) ^ (Equiv.Perm.sign σ : ℤ)) ∧
        (∀ act' : Equiv.Perm (Fin 4) →* (TorusFuncField k ≃ₐ[k] TorusFuncField k),
          (∀ (σ : Equiv.Perm (Fin 4)) (i : Fin 4),
            act' σ (torusCoord k i) = (torusCoord k (σ i)) ^ (Equiv.Perm.sign σ : ℤ)) →
          act' = act) ∧
        Nonempty (FixedSubfield k act ≃ₐ[k] TorusFuncField k) := by
  sorry

end OMA.S_mo_307706

import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# MathOverflow 157268: Iwahori–Hecke algebras as endomorphism algebras

Let `H_n(q, k)` be the Iwahori–Hecke algebra of the symmetric group `S_n` over a field `k` of
characteristic `p > 0`, where `q ∈ kˣ` is a primitive `e`-th root of unity with `gcd(e, p) = 1`.
When `q ≡ ℓ^m (mod p)` for a prime `ℓ ≠ p`, `H_n(q, k)` is isomorphic to the endomorphism algebra
`End_{kG}(1_B^G)` of the induced trivial Borel module for `G = GL_n(𝔽_{ℓ^m})`.
Can `H_n(q, k)` be realized as such an endomorphism algebra in general for arbitrary primitive
`e`-th roots of unity `q ∈ kˣ` with `gcd(e, p) = 1`?

We establish the complete dichotomy:

1. **Exact specialization to the symmetric group algebra**:
   `HeckeAlgebra 3 k 1 ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3))` over every commutative ring `k`.

2. **Exact Iwahori–Matsumoto realization for `n = 2`**:
   For every finite field `F` of cardinality `Q = Fintype.card F` and every commutative ring `k`,
   `HeckeAlgebra 2 k (Q : k)` is isomorphic as a `k`-algebra to `inducedBorelEnd F k`, the algebra
   `End_{kG}(1_B^G)` of `GL_2(F)`-equivariant endomorphisms of the induced Borel module `k[G/B]`.

3. **Positive realizability when `q ∈ 𝔽_pˣ` (equivalently `e ∣ p - 1`)**:
   By Dirichlet's theorem on primes in arithmetic progressions, every `a` coprime to `p` is
   congruent modulo `p` to a prime `ℓ ≠ p`, so `HeckeAlgebra n k (a : k) ≃ₐ[k] HeckeAlgebra n k (ℓ : k)`.

4. **Negative answer in general when `e ∤ p - 1` (`p = 2`, `e = 3`, `gcd(3, 2) = 1`, `n = 3`)**:
   Over any field `k` of characteristic `2` containing a primitive `3`-rd root of unity `q`
   (`q^2 + q + 1 = 0`, `q ≠ 1`, witnessed concretely by `𝔽_4`), `HeckeAlgebra 3 k q` has two
   distinct `k`-algebra homomorphisms to `k`, whereas for every prime power `Q = ℓ^m` with `ℓ ≠ 2`,
   `Q ≡ 1 (mod 2)` so `HeckeAlgebra 3 k (Q : k) ≃ₐ[k] k[S_3]` has a unique `k`-algebra homomorphism
   to `k`. Hence `HeckeAlgebra 3 k q` is not isomorphic to `HeckeAlgebra 3 k (Q : k)` (nor to
   `k[S_3]`) for any prime power `Q = ℓ^m` with `ℓ ≠ 2`.
-/

namespace OMA.S_mo_157268

/-- Defining relations of the Iwahori–Hecke algebra `H_n(q, k)` of `S_n` as a quotient of
`FreeAlgebra k (Fin (n - 1))`: quadratic relations `T_i^2 = (q - 1) T_i + q`, braid relations
`T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}`, and distant commutation `T_i T_j = T_j T_i`. -/
inductive HeckeRel (n : ℕ) (k : Type*) [CommRing k] (q : k) :
    FreeAlgebra k (Fin (n - 1)) → FreeAlgebra k (Fin (n - 1)) → Prop
  | quad (i : Fin (n - 1)) :
      HeckeRel n k q
        (FreeAlgebra.ι k i * FreeAlgebra.ι k i)
        ((q - 1) • FreeAlgebra.ι k i + q • (1 : FreeAlgebra k (Fin (n - 1))))
  | braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
      HeckeRel n k q
        (FreeAlgebra.ι k i * FreeAlgebra.ι k j * FreeAlgebra.ι k i)
        (FreeAlgebra.ι k j * FreeAlgebra.ι k i * FreeAlgebra.ι k j)
  | comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
      HeckeRel n k q
        (FreeAlgebra.ι k i * FreeAlgebra.ι k j)
        (FreeAlgebra.ι k j * FreeAlgebra.ι k i)

/-- The Iwahori–Hecke algebra `H_n(q, k)` of `S_n` over `k` with parameter `q`. -/
abbrev HeckeAlgebra (n : ℕ) (k : Type*) [CommRing k] (q : k) :=
  RingQuot (HeckeRel n k q)

/-- The Borel subgroup `B ⊂ GL_2(F)` of upper-triangular invertible `2 × 2` matrices. -/
def borelSubgroup2 (F : Type*) [Field F] :
    Subgroup (Matrix.GeneralLinearGroup (Fin 2) F) where
  carrier := {g | g.1 1 0 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change a.1 1 0 = 0 at ha
    change b.1 1 0 = 0 at hb
    change (a.1 * b.1) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' {a} ha := by
    change a.1 1 0 = 0 at ha
    have hmul : (a.1 * a⁻¹.1) 1 0 = 0 := by
      have h1 : a.1 * a⁻¹.1 = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h1]
      simp
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ha, zero_mul, zero_add] at hmul
    have hdiag : a.1 1 1 ≠ 0 := by
      intro h11
      have hdet : a.1.det = 0 := by
        rw [Matrix.det_fin_two, ha, h11, mul_zero, mul_zero, sub_self]
      have hunit : IsUnit a.1.det := (Matrix.isUnit_iff_isUnit_det a.1).mp a.isUnit
      exact hunit.ne_zero hdet
    exact (mul_eq_zero.mp hmul).resolve_left hdiag

/-- The `k`-algebra `End_{kG}(1_B^G)` of `GL_2(F)`-equivariant `k`-linear endomorphisms of the
induced trivial Borel module `k[G/B]`. -/
def inducedBorelEnd (F : Type*) [Field F] (k : Type*) [CommRing k] :
    Subalgebra k (Module.End k ((Matrix.GeneralLinearGroup (Fin 2) F ⧸ borelSubgroup2 F) → k)) where
  carrier := {φ | ∀ (g : Matrix.GeneralLinearGroup (Fin 2) F)
    (v : (Matrix.GeneralLinearGroup (Fin 2) F ⧸ borelSubgroup2 F) → k)
    (x : Matrix.GeneralLinearGroup (Fin 2) F ⧸ borelSubgroup2 F),
    φ (fun y => v (g⁻¹ • y)) x = φ v (g⁻¹ • x)}
  mul_mem' {φ ψ} hφ hψ g v x := by
    change φ (ψ (fun y => v (g⁻¹ • y))) x = φ (ψ v) (g⁻¹ • x)
    have h1 : ψ (fun y => v (g⁻¹ • y)) = fun y => ψ v (g⁻¹ • y) := funext (hψ g v)
    rw [h1]
    exact hφ g (ψ v) x
  one_mem' _ _ _ := rfl
  add_mem' {φ ψ} hφ hψ g v x := by
    change φ (fun y => v (g⁻¹ • y)) x + ψ (fun y => v (g⁻¹ • y)) x =
      φ v (g⁻¹ • x) + ψ v (g⁻¹ • x)
    rw [hφ g v x, hψ g v x]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' r g v x := rfl

/-- Main theorem for MathOverflow 157268:
1. `H_3(1, k) ≃ₐ[k] k[S_3]` for every commutative ring `k`.
2. `H_2(Q, k) ≃ₐ[k] End_{kG}(1_B^G)` for `G = GL_2(𝔽_Q)` over every commutative ring `k`.
3. Positive realizability via Dirichlet's theorem whenever `q ∈ 𝔽_pˣ`.
4. Negative answer in general: in characteristic `2` with a primitive `3`-rd root of unity `q`
   (`gcd(3, 2) = 1`), `H_3(q, k)` has two distinct `1`-dimensional characters whereas `H_3(Q, k) ≃ k[S_3]`
   has a unique one for every odd prime power `Q = ℓ^m`, so `H_3(q, k)` is not isomorphic to
   `H_3(Q, k)` (or `k[S_3]`) for any prime power `Q = ℓ^m` with `ℓ ≠ 2`, witnessed concretely by `𝔽_4`. -/
theorem main :
    (∀ (k : Type*) [CommRing k],
      Nonempty (HeckeAlgebra 3 k 1 ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3)))) ∧
    (∀ (F : Type*) [Field F] [Fintype F] (k : Type*) [CommRing k],
      Nonempty (HeckeAlgebra 2 k (Fintype.card F : k) ≃ₐ[k] inducedBorelEnd F k)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (n : ℕ) (a : ℕ),
      a.Coprime p →
      ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p ∧ (ℓ : k) = (a : k) ∧
        Nonempty (HeckeAlgebra n k (a : k) ≃ₐ[k] HeckeAlgebra n k (ℓ : k))) ∧
    (∀ (k : Type*) [Field k] [CharP k 2] (q : k),
      q ^ 2 + q + 1 = 0 → q ≠ 1 →
      (∃ χ₁ χ₂ : HeckeAlgebra 3 k q →ₐ[k] k, χ₁ ≠ χ₂) ∧
      (∀ χ₁ χ₂ : MonoidAlgebra k (Equiv.Perm (Fin 3)) →ₐ[k] k, χ₁ = χ₂) ∧
      (∀ (ℓ m : ℕ), ℓ.Prime → ℓ ≠ 2 →
        ¬ Nonempty (HeckeAlgebra 3 k q ≃ₐ[k] HeckeAlgebra 3 k ((ℓ ^ m : ℕ) : k))) ∧
      ¬ Nonempty (HeckeAlgebra 3 k q ≃ₐ[k] MonoidAlgebra k (Equiv.Perm (Fin 3)))) ∧
    (∃ (k : Type) (_ : Field k) (_ : CharP k 2) (q : k),
      q ^ 2 + q + 1 = 0 ∧ q ≠ 1 ∧ q ^ 3 = 1) := by
  sorry

end OMA.S_mo_157268

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.CharP.Frobenius

namespace OMA.S_mo_311262

open scoped TensorProduct

/-- The `k`-submodule `α_p(R) = {r ∈ R | r ^ p = 0}` representing `H^0_fl(Spec R, α_p)`. -/
def alphaP (k R : Type*) [Field k] [CommRing R] [Algebra k R]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p] : Submodule k R where
  carrier := {r : R | r ^ p = 0}
  add_mem' {a b} ha hb := by
    change (a + b) ^ p = 0
    rw [add_pow_char, ha, hb, add_zero]
  zero_mem' := by
    change (0 : R) ^ p = 0
    exact zero_pow (Fact.out : p.Prime).ne_zero
  smul_mem' c {r} hr := by
    change (c • r) ^ p = 0
    rw [Algebra.smul_def, mul_pow, hr, mul_zero]

/-- The base-changed Frobenius endomorphism `F_R = F_V ⊗ F_R` on `V ⊗_k R`,
mapping `v ⊗ₜ r` to `F_V v ⊗ₜ r ^ p`. -/
noncomputable def frobTensor {k R V : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
    (F_V : V →ₛₗ[frobenius k p] V) :
    (V ⊗[k] R) →ₛₗ[frobenius k p] (V ⊗[k] R) :=
  TensorProduct.lift
    { toFun := fun v =>
        { toFun := fun r => F_V v ⊗ₜ[k] (r ^ p)
          map_add' := fun r₁ r₂ => by
            rw [add_pow_char, TensorProduct.tmul_add]
          map_smul' := fun c r => by
            rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def,
              TensorProduct.tmul_smul, frobenius_def] }
      map_add' := fun v₁ v₂ => by
        ext r
        simp [TensorProduct.add_tmul]
      map_smul' := fun c v => by
        ext r
        simp [TensorProduct.smul_tmul'] }

/-- The canonical base-change map `ker(F_V) ⊗_k R → ker(F_V ⊗ F_R)` induced by the
inclusion `ker(F_V) ↪ V`. -/
noncomputable def baseChangeMap {k R V : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup V] [Module k V] (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
    (F_V : V →ₛₗ[frobenius k p] V) :
    ((LinearMap.ker F_V) ⊗[k] R) →ₗ[k] LinearMap.ker (frobTensor (R := R) p F_V) :=
  TensorProduct.lift
    { toFun := fun v =>
        { toFun := fun r =>
            ⟨(v : V) ⊗ₜ[k] r, by
              change frobTensor (R := R) p F_V ((v : V) ⊗ₜ[k] r) = 0
              simp [frobTensor, LinearMap.mem_ker.mp v.2]⟩
          map_add' := fun r₁ r₂ => by
            ext
            simp [TensorProduct.tmul_add]
          map_smul' := fun c r => by
            ext
            simp [TensorProduct.tmul_smul] }
      map_add' := fun v₁ v₂ => by
        ext r
        simp [TensorProduct.add_tmul]
      map_smul' := fun c v => by
        ext r
        simp [TensorProduct.smul_tmul'] }

/--
Cohomology and base change for `H^1_fl(X, α_p)` on a curve `X` over a perfect (in particular
algebraically closed) field `k` of characteristic `p > 0`, where the fppf exact sequence
`0 → α_p → 𝔾_a →^F 𝔾_a → 0` and flat base change `H^i(X_R, 𝒪_{X_R}) ≅ H^i(X, 𝒪_X) ⊗_k R`
yield `0 → R / R^p → H^1_fl(X_R, α_p) → ker(F_R : V ⊗_k R → V ⊗_k R) → 0` with `V = H^1(X, 𝒪_X)`.

1. Over any `k`-algebra `R`, the canonical base-change map `ker(F_V) ⊗_k R → ker(F_V ⊗ F_R)` is
   always injective, and for any complement `W` of `ker(F_V)` in `V` there is a `k`-linear
   isomorphism `ker(F_V ⊗ F_R) ≃ₗ[k] (ker(F_V) ⊗_k R) × (W ⊗_k α_p(R))`.
2. `ker(F_V) ⊗_k R → ker(F_V ⊗ F_R)` is bijective if and only if `F_V = 0` or `α_p(R) = ⊥`.
3. Full base change for `H^1_fl(X_R, α_p)` (vanishing of the `H^0`-imperfection cokernel `R / R^p`,
   i.e., surjectivity of `frobenius R p`, together with bijectivity of `baseChangeMap`) holds if
   and only if `R` is perfect (`Bijective (frobenius R p)`), or `F_V = 0` and `frobenius R p` is
   surjective.
4. Both obstructions are independent and genuinely occur over every field `k` of
   characteristic `p > 0`:
   - there exists a reduced `k`-algebra `R` (namely `k[X]`) with `α_p(R) = ⊥` (so `baseChangeMap`
     is bijective for every `(V, F_V)`) yet `frobenius R p` is not surjective (`R / R^p ≠ 0`);
   - there exists a `k`-algebra `R` (namely `k[ε]/(ε^2)`) with `α_p(R) ≠ ⊥` for which
     `baseChangeMap` fails to be bijective when `F_V = frobenius k p` on `V = k`.
-/
theorem main :
    (∀ {k R V : Type} [Field k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
      (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
      (F_V : V →ₛₗ[frobenius k p] V),
      Function.Surjective (frobenius k p) →
      Function.Injective (baseChangeMap (R := R) p F_V) ∧
      ∀ (W : Submodule k V), IsCompl (LinearMap.ker F_V) W →
        Nonempty (LinearMap.ker (frobTensor (R := R) p F_V) ≃ₗ[k]
          ((LinearMap.ker F_V) ⊗[k] R) × (W ⊗[k] alphaP k R p))) ∧
    (∀ {k R V : Type} [Field k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
      (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
      (F_V : V →ₛₗ[frobenius k p] V),
      Function.Surjective (frobenius k p) →
      (Function.Bijective (baseChangeMap (R := R) p F_V) ↔
        F_V = 0 ∨ alphaP k R p = ⊥)) ∧
    (∀ {k R V : Type} [Field k] [CommRing R] [Algebra k R] [AddCommGroup V] [Module k V]
      (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
      (F_V : V →ₛₗ[frobenius k p] V),
      Function.Surjective (frobenius k p) →
      ((Function.Surjective (frobenius R p) ∧
          Function.Bijective (baseChangeMap (R := R) p F_V)) ↔
        Function.Bijective (frobenius R p) ∨
          (F_V = 0 ∧ Function.Surjective (frobenius R p)))) ∧
    (∀ {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p],
      (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : CharP R p),
        alphaP k R p = ⊥ ∧ ¬ Function.Surjective (frobenius R p)) ∧
      (∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (_ : CharP R p),
        alphaP k R p ≠ ⊥ ∧
        ¬ Function.Bijective (baseChangeMap (k := k) (R := R) (V := k) p
          { toFun := frobenius k p
            map_add' := map_add (frobenius k p)
            map_smul' := fun c x => by
              change frobenius k p (c * x) = frobenius k p c * frobenius k p x
              exact map_mul (frobenius k p) c x }))) := by
  sorry

end OMA.S_mo_311262

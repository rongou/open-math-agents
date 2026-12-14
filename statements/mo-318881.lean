import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.DualNumber

/-!
# Upper and Lower Bounds for Embedding Submodules of Projective Modules (mo-318881)

Let `A` be a `K`-algebra over a field `K` and let `M` be a finite-dimensional
torsionless `A`-module (a submodule of a projective or free `A`-module `A^I`).
This file formalizes:
1. Universal embedding upper bounds: if `M` embeds `A`-linearly into `I → A`,
   then for any essential `A`-submodule `S ≤ M` (in particular, the socle of `M`),
   `M` embeds `A`-linearly into `Fin (Module.finrank K (S.restrictScalars K)) → A`;
   in particular, every finite-dimensional submodule `M` of a projective `A`-module `P`
   embeds into `Fin (Module.finrank K (M.restrictScalars K)) → A`.
2. Universal socle-annihilator lower bound: for any subset `J ⊆ A`, any
   `A`-linear embedding `M ↪ (Fin n → A)` forces
   `Module.finrank K M[J] ≤ n * Module.finrank K A[J]`.
3. Sharpness and unboundedness without torsionless-finiteness: for the
   4-dimensional commutative `K`-algebra `A = DualNumber (DualNumber K) ≅ K[x,y]/(x^2,y^2)`,
   for every `m ≥ 1` there exists an indecomposable `A`-submodule `M ≤ (Fin m → A)`
   of `K`-dimension `2 * m + 1` which admits no `A`-linear embedding into
   `Fin n → A` for any `n < m`.
-/

namespace OMA.S_mo_318881

theorem main :
    -- (1) Universal embedding upper bounds (essential submodule / socle bound and
    -- full dimension bound).
    (∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
        (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
        [Module.Finite K M] (I : Type) (ι : M →ₗ[A] (I → A)),
        Function.Injective ι →
        (∀ S : Submodule A M,
          (∀ N : Submodule A M, N ≠ ⊥ → N ⊓ S ≠ ⊥) →
          ∃ f : M →ₗ[A] (Fin (Module.finrank K (S.restrictScalars K)) → A),
            Function.Injective f) ∧
        (∃ f : M →ₗ[A] (Fin (Module.finrank K M) → A), Function.Injective f)) ∧
    -- (1') Direct corollary for any submodule of a projective A-module (direct summand of A^I).
    (∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
        (P : Type) [AddCommGroup P] [Module A P] [Module K P] [IsScalarTower K A P]
        (I : Type) (p : (I → A) →ₗ[A] P) (s : P →ₗ[A] (I → A)),
        p.comp s = LinearMap.id →
        ∀ (M : Submodule A P) [Module.Finite K (M.restrictScalars K)],
          ∃ f : M →ₗ[A] (Fin (Module.finrank K (M.restrictScalars K)) → A),
            Function.Injective f) ∧
    -- (2) Universal lower bound via J-annihilators (in particular, socle dimension).
    (∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
        (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
        [Module.Finite K M] (J : Set A) (n : ℕ) (f : M →ₗ[A] (Fin n → A)),
        Function.Injective f →
        let annM : Submodule K M :=
          { carrier := {x : M | ∀ a ∈ J, a • x = 0}
            add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
            zero_mem' := fun a _ => smul_zero a
            smul_mem' := fun c x hx a ha => by
              rw [← algebraMap_smul A c x, ← mul_smul, ← Algebra.commutes, mul_smul,
                hx a ha, smul_zero] }
        let annA : Submodule K A :=
          { carrier := {r : A | ∀ a ∈ J, a * r = 0}
            add_mem' := fun hx hy a ha => by rw [mul_add, hx a ha, hy a ha, add_zero]
            zero_mem' := fun a _ => mul_zero a
            smul_mem' := fun c r hr a ha => by
              rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc,
                hr a ha, mul_zero] }
        Module.finrank K annM ≤ n * Module.finrank K annA) ∧
    -- (3) Sharpness and unboundedness for the 4-dimensional algebra A = K[x,y]/(x^2,y^2):
    -- for every m ≥ 1, there is an indecomposable submodule M ≤ A^m that does not embed in A^n (n < m).
    (∀ (K : Type) [Field K],
        let A := DualNumber (DualNumber K)
        Module.finrank K A = 4 ∧
        ∀ m : ℕ, 1 ≤ m →
          ∃ (M : Submodule A (Fin m → A)) (M_K : Submodule K (Fin m → A)),
            (M_K : Set (Fin m → A)) = (M : Set (Fin m → A)) ∧
            Module.finrank K M_K = 2 * m + 1 ∧
            (∀ e : M →ₗ[A] M, e.comp e = e → e = 0 ∨ e = LinearMap.id) ∧
            (∀ n : ℕ, n < m → ¬ ∃ f : M →ₗ[A] (Fin n → A), Function.Injective f)) := by
  sorry

end OMA.S_mo_318881

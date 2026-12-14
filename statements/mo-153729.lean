import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_153729

/--
MathOverflow 153729: Resolution of a parabolic Verma module `M_I(λ)` in BGG
category `O` by inducing the BGG resolution of `L_I(λ)` from the Levi/parabolic
subalgebra, and the resulting character identity
`ch M_I(λ) = ∑_{w ∈ W_I} (-1)^{l(w)} ch M(w · λ)`.

Formalizes both algebraic pillars validating OP's argument:
1. (Exactness of free-module induction `U ⊗_R (-)`) For any ring `R`, any index
   set `ι` (a basis of `U(g)` as a free right `U(p)`-module by PBW), and any
   `R`-linear maps `f : A →ₗ[R] B` and `g : B →ₗ[R] C`, applying
   `Finsupp.mapRange.linearMap` (direct sum of `ι`-many copies) preserves
   injectivity, surjectivity, and exactness (`ker g = range f`).
2. (Euler-Poincaré alternating dimension identity along a finite exact resolution)
   For any field `k`, any `n : ℕ`, and any exact sequence
   `0 → V_n → ... → V_0 --ε--> M → 0` of finite-dimensional `k`-vector spaces
   (applied to each weight space),
   `(Module.finrank k M : ℤ) = ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.1 * (Module.finrank k (V j) : ℤ)`.

Credit: @yhay81
-/
theorem main :
    (∀ (R : Type*) [Ring R] (ι : Type*)
      (A B C : Type*)
      [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C]
      (f : A →ₗ[R] B) (g : B →ₗ[R] C),
      (Function.Injective f → Function.Injective (Finsupp.mapRange.linearMap (α := ι) f)) ∧
      (Function.Surjective g → Function.Surjective (Finsupp.mapRange.linearMap (α := ι) g)) ∧
      (LinearMap.ker g = LinearMap.range f →
        LinearMap.ker (Finsupp.mapRange.linearMap (α := ι) g) =
          LinearMap.range (Finsupp.mapRange.linearMap (α := ι) f))) ∧
    (∀ (k : Type*) [Field k] (n : ℕ)
      (V : Fin (n + 1) → Type*)
      [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] [∀ j, FiniteDimensional k (V j)]
      (M : Type*) [AddCommGroup M] [Module k M] [FiniteDimensional k M]
      (d : ∀ j : Fin n, V j.succ →ₗ[k] V j.castSucc)
      (ε : V 0 →ₗ[k] M),
      Function.Surjective ε →
      (∀ h0 : n = 0, Function.Injective ε) →
      (∀ (j : Fin n), j.1 + 1 = n → Function.Injective (d j)) →
      (∀ (hpos : 0 < n), LinearMap.ker ε = LinearMap.range (d ⟨0, hpos⟩)) →
      (∀ (j : Fin n) (hj : j.1 + 1 < n),
        LinearMap.ker (d j) = LinearMap.range (d ⟨j.1 + 1, hj⟩)) →
      (Module.finrank k M : ℤ) =
        ∑ j : Fin (n + 1), (-1 : ℤ) ^ j.1 * (Module.finrank k (V j) : ℤ)) := by
  sorry

end OMA.S_mo_153729

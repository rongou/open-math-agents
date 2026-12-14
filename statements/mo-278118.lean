import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Indecomposability of standard flag subspaces under the upper triangular Borel subgroup
Source: https://mathoverflow.net/questions/278118
Credit: @yhay81

Proving the claim in MO 278118 that for the upper triangular Borel subgroup $B \le \mathrm{GL}_n(K)$
acting on $V_{\mathrm{std}} = K^n$, every subspace $V_m = \{v \in K^n : v_i = 0 \text{ for } i \ge m\}$
($1 \le m \le n$) in the standard flag $0 \subset V_1 \subset \dots \subset V_n = K^n$ is:
1. $B$-invariant;
2. such that every nonzero $B$-invariant subspace $W \le V_m$ contains the first basis vector $e_0$;
3. indecomposable as a $B$-representation: if $V_m = W_1 \oplus W_2$ with $W_1, W_2$
   $B$-invariant, then $W_1 = 0$ or $W_2 = 0$.
-/
namespace OMA.S_mo_278118

def isBorel {K : Type} [Field K] {n : ℕ} (g : Matrix (Fin n) (Fin n) K) : Prop :=
  IsUnit g.det ∧ ∀ i j : Fin n, j < i → g i j = 0

def stdFlag (K : Type) [Field K] (n m : ℕ) : Submodule K (Fin n → K) where
  carrier := {v | ∀ i : Fin n, m ≤ i.val → v i = 0}
  add_mem' {u v} hu hv i hi := by simp [hu i hi, hv i hi]
  zero_mem' i _ := rfl
  smul_mem' c {v} hv i hi := by simp [hv i hi]

theorem main :
    ∀ (K : Type) [Field K] (n m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n),
      (∀ (g : Matrix (Fin n) (Fin n) K), isBorel g →
        ∀ v ∈ stdFlag K n m, g.mulVec v ∈ stdFlag K n m) ∧
      (∀ (W : Submodule K (Fin n → K)),
        W ≤ stdFlag K n m →
        (∀ g, isBorel g → ∀ w ∈ W, g.mulVec w ∈ W) →
        W ≠ ⊥ →
        Pi.single (⟨0, by omega⟩ : Fin n) (1 : K) ∈ W) ∧
      (∀ (W₁ W₂ : Submodule K (Fin n → K)),
        W₁ ≤ stdFlag K n m → W₂ ≤ stdFlag K n m →
        (∀ g, isBorel g → ∀ w ∈ W₁, g.mulVec w ∈ W₁) →
        (∀ g, isBorel g → ∀ w ∈ W₂, g.mulVec w ∈ W₂) →
        W₁ ⊔ W₂ = stdFlag K n m →
        W₁ ⊓ W₂ = ⊥ →
        W₁ = ⊥ ∨ W₂ = ⊥) := by
  sorry

end OMA.S_mo_278118

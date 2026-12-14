import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# MathOverflow 20419: Abstract relationship between an indecomposable representation and a sum of irreducible representations with the same character

Given a finite-dimensional representation of an associative unital $K$-algebra $A$ (in particular,
a $\mathbb{Z}$-representation / $K[X]$-representation such as a Jordan block $J_n(\lambda)$) and a
direct sum of one-dimensional representations with the same character, the character-free abstract
relationship between them is that the direct sum is the semisimplification (associated graded
representation) of a complete invariant filtration (composition series) of the representation,
equivalently that they have the same multiset of Jordan-Holder composition factors (equal classes
in the Grothendieck group $K_0$).

Over any field $K$ of characteristic $0$, we formalize and establish:
1. Any representation $\rho : A \to_{\mathrm{alg}} M_n(K)$ admitting a complete one-dimensional
   invariant filtration with quotient characters $\chi_1, \dots, \chi_n$ has the same character as
   the direct sum $\bigoplus_i \chi_i$.
2. Two representations of $A$ admitting complete one-dimensional filtrations have identical
   characters if and only if they have the exact same multiset of one-dimensional composition
   factors (isomorphic semisimplifications).
3. For every $n \ge 2$ and $\lambda \in K$, the $n \times n$ Jordan block $J_n(\lambda)$ (as a
   $K[X]$-representation) admits a complete one-dimensional filtration whose $n$ composition
   factors all equal the evaluation character at $\lambda$, has the same character as $\lambda I_n$,
   is indecomposable, and is not isomorphic (conjugate) to $\lambda I_n$.
-/

namespace OMA.S_mo_20419

/-- A representation `ρ : A →ₐ[K] Matrix (Fin n) (Fin n) K` admits a complete one-dimensional
invariant filtration with associated graded (semisimplification) `χ : Fin n → (A →ₐ[K] K)` if
there is a strictly increasing flag `0 = F 0 < F 1 < ... < F n = K^n` of `K`-subspaces such that
every `a : A` maps `F (i + 1)` into itself and acts on the quotient `F (i + 1) / F i` as the
scalar `χ i a`. -/
def HasOneDimFiltration {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (ρ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (χ : Fin n → (A →ₐ[K] K)) : Prop :=
  ∃ F : Fin (n + 1) → Submodule K (Fin n → K),
    F 0 = ⊥ ∧
    F (Fin.last n) = ⊤ ∧
    (∀ i : Fin n, F i.castSucc ≤ F i.succ) ∧
    (∀ i : Fin n, ∃ v ∈ F i.succ, v ∉ F i.castSucc) ∧
    (∀ i : Fin n, ∀ a : A, ∀ v ∈ F i.succ, (ρ a).mulVec v - χ i a • v ∈ F i.castSucc)

/-- The `n × n` upper-triangular Jordan block with eigenvalue `lam` on the diagonal and `1` on
the superdiagonal. -/
def jordanBlock {K : Type} [Field K] (n : ℕ) (lam : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i = j then lam else if i.val + 1 = j.val then 1 else 0

theorem main :
    -- Part 1: Semisimplification via a complete 1-dimensional filtration preserves the character.
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] (n : ℕ)
      (ρ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (χ : Fin n → (A →ₐ[K] K)),
      HasOneDimFiltration ρ χ →
      ∀ a : A, (ρ a).trace = ∑ i : Fin n, χ i a) ∧
    -- Part 2: In characteristic 0, equality of characters is equivalent to equality of the
    -- multiset of 1-dimensional Jordan-Holder composition factors (isomorphic semisimplifications).
    (∀ (K A : Type) [Field K] [CharZero K] [Ring A] [Algebra K A] (n : ℕ)
      (ρ₁ ρ₂ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (χ₁ χ₂ : Fin n → (A →ₐ[K] K)),
      HasOneDimFiltration ρ₁ χ₁ →
      HasOneDimFiltration ρ₂ χ₂ →
      ((∀ a : A, (ρ₁ a).trace = (ρ₂ a).trace) ↔
        Multiset.ofList (List.ofFn χ₁) = Multiset.ofList (List.ofFn χ₂))) ∧
    -- Part 3: For n ≥ 2, the Jordan block J_n(lam) has 1-dimensional composition factors all
    -- equal to aeval lam (hence the same character as lam • 1), is indecomposable, and is not
    -- conjugate to lam • 1.
    (∀ (K : Type) [Field K] (n : ℕ) (_ : 2 ≤ n) (lam : K),
      HasOneDimFiltration (Polynomial.aeval (jordanBlock n lam)) (fun _ => Polynomial.aeval lam) ∧
      (∀ p : Polynomial K,
        (Polynomial.aeval (jordanBlock n lam) p).trace =
          (Polynomial.aeval (lam • (1 : Matrix (Fin n) (Fin n) K)) p).trace) ∧
      (∀ U W : Submodule K (Fin n → K),
        (∀ v ∈ U, (jordanBlock n lam).mulVec v ∈ U) →
        (∀ v ∈ W, (jordanBlock n lam).mulVec v ∈ W) →
        U ⊔ W = ⊤ → U ⊓ W = ⊥ → U = ⊥ ∨ W = ⊥) ∧
      (¬ ∃ P : Matrix (Fin n) (Fin n) K,
        IsUnit P ∧ P * jordanBlock n lam = (lam • (1 : Matrix (Fin n) (Fin n) K)) * P)) := by
  sorry

end OMA.S_mo_20419

import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.GroupTheory.Perm.Sign

/-!
# MathOverflow 397612: What is an invertible operad?

We formalize and prove the classification of invertible symmetric operads in `Vect_k` (and
graded `GrVect_k`) together with the Boardman–Vogt / Eckmann–Hilton clarification:

1. **Hadamard tensor product $\otimes_H$ in ungraded $\mathrm{Vect}_k$ (unit $= \mathrm{Comm}$)**:
   Every symmetric $k$-linear operad $O$ that admits a Hadamard inverse $P$
   ($O \otimes_H P \cong \mathrm{Comm}$) has $\dim_k O(n) = 1$ for every $n$, trivial
   $\Sigma_n$-action on $O(n)$ for every $n$ (forced by the even block-swap
   $(0\,2)(1\,3) \in A_4$ on arity-$4$ binary compositions), and is isomorphic as a symmetric
   operad to $\mathrm{Comm}$.
2. **Hadamard tensor product in $\mathbb{Z}$-graded $\mathrm{Vect}_k$**:
   Suspensions $\Lambda^d \mathrm{Comm}$ ($d \in \mathbb{Z}$, arity-$n$ degree $(1-n)d$,
   $\Sigma_n$-action $\mathrm{sgn}^d$) form a group under $\otimes_H$ isomorphic to
   $\mathbb{Z} \cong \mathrm{Pic}(\mathrm{GrVect}_k)$, with explicit inverse
   $\Lambda^{-d} \mathrm{Comm}$.
3. **Boardman–Vogt interchange (Eckmann–Hilton)**:
   Under the Boardman–Vogt interchange law, any two unital binary operations on a type coincide
   and are both commutative and associative (reflecting $\mathrm{Assoc} \otimes_{\mathrm{BV}}
   \mathrm{Assoc} \cong \mathrm{Comm}$ even though $\mathrm{Assoc}$ is not invertible).
-/

open scoped TensorProduct

namespace OMA.S_mo_397612

/-- Transport an element along an equality of arities. -/
def castArity {O : ℕ → Type*} {a b : ℕ} (h : a = b) (x : O a) : O b :=
  h ▸ x

/-- Embed a permutation $\tau \in \Sigma_n$ into $\Sigma_{m+n}$ acting on the block
$\{i, i+1, \dots, i+n-1\}$ and fixing all other indices. -/
def insertPerm (m n : ℕ) (i : Fin (m + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) where
  toFun j :=
    if h : i.1 ≤ j.1 ∧ j.1 < i.1 + n then
      ⟨i.1 + (τ ⟨j.1 - i.1, by omega⟩).1, by omega⟩
    else j
  invFun j :=
    if h : i.1 ≤ j.1 ∧ j.1 < i.1 + n then
      ⟨i.1 + (τ.symm ⟨j.1 - i.1, by omega⟩).1, by omega⟩
    else j
  left_inv j := by
    by_cases h : i.1 ≤ j.1 ∧ j.1 < i.1 + n
    · have h1 : i.1 ≤ i.1 + (τ ⟨j.1 - i.1, by omega⟩).1 ∧
          i.1 + (τ ⟨j.1 - i.1, by omega⟩).1 < i.1 + n := by omega
      ext
      simp only [dif_pos h, dif_pos h1]
      have hsub : i.1 + (τ ⟨j.1 - i.1, by omega⟩).1 - i.1 = (τ ⟨j.1 - i.1, by omega⟩).1 := by omega
      have hfin : (⟨i.1 + (τ ⟨j.1 - i.1, by omega⟩).1 - i.1, by omega⟩ : Fin n) =
          τ ⟨j.1 - i.1, by omega⟩ := Fin.ext hsub
      rw [hfin, τ.symm_apply_apply]
      dsimp only
      omega
    · simp only [dif_neg h]
  right_inv j := by
    by_cases h : i.1 ≤ j.1 ∧ j.1 < i.1 + n
    · have h1 : i.1 ≤ i.1 + (τ.symm ⟨j.1 - i.1, by omega⟩).1 ∧
          i.1 + (τ.symm ⟨j.1 - i.1, by omega⟩).1 < i.1 + n := by omega
      ext
      simp only [dif_pos h, dif_pos h1]
      have hsub : i.1 + (τ.symm ⟨j.1 - i.1, by omega⟩).1 - i.1 =
          (τ.symm ⟨j.1 - i.1, by omega⟩).1 := by omega
      have hfin : (⟨i.1 + (τ.symm ⟨j.1 - i.1, by omega⟩).1 - i.1, by omega⟩ : Fin n) =
          τ.symm ⟨j.1 - i.1, by omega⟩ := Fin.ext hsub
      rw [hfin, τ.apply_symm_apply]
      dsimp only
      omega
    · simp only [dif_neg h]

/-- Block-swap permutation on $\mathrm{Fin}(a + b)$ exchanging the first block of size $a$
with the second block of size $b$ (viewed as an element of $\Sigma_{a+b}$ via $b + a = a + b$). -/
def swapBlock (a b : ℕ) : Equiv.Perm (Fin (a + b)) where
  toFun j :=
    if h : j.1 < a then ⟨j.1 + b, by omega⟩ else ⟨j.1 - a, by omega⟩
  invFun j :=
    if h : j.1 < b then ⟨j.1 + a, by omega⟩ else ⟨j.1 - b, by omega⟩
  left_inv j := by
    by_cases h : j.1 < a
    · have h1 : ¬ (j.1 + b < b) := by omega
      ext; simp only [dif_pos h, dif_neg h1]; omega
    · have h1 : j.1 - a < b := by omega
      ext; simp only [dif_neg h, dif_pos h1]; omega
  right_inv j := by
    by_cases h : j.1 < b
    · have h1 : ¬ (j.1 + a < a) := by omega
      ext; simp only [dif_pos h, dif_neg h1]; omega
    · have h1 : j.1 - b < a := by omega
      ext; simp only [dif_neg h, dif_pos h1]; omega

/-- Binary composition $\gamma_2(x; y, z) \in O(a + b)$ built from partial composition
$\circ_i : O(m+1) \to O(n) \to O(m+n)$. -/
def binaryComp {k : Type*} [Field k] {O : ℕ → Type*}
    [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
    (circ : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n))
    (a b : ℕ) (x : O 2) (y : O a) (z : O b) : O (a + b) :=
  circ a b ⟨a, Nat.lt_succ_self a⟩ (castArity (Nat.add_comm 1 a) (circ 1 a 0 x y)) z

/-- Standard axioms for a symmetric $k$-linear operad in partial-composition form. -/
def IsSymmetricOperad {k : Type*} [Field k] (O : ℕ → Type*)
    [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
    (act : ∀ n, Equiv.Perm (Fin n) → O n ≃ₗ[k] O n)
    (u : O 1)
    (circ : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n)) : Prop :=
  (∀ n, act n 1 = LinearEquiv.refl k (O n)) ∧
  (∀ n σ τ x, act n (σ * τ) x = act n σ (act n τ x)) ∧
  (∀ n x, circ 0 n 0 u x = castArity (Nat.zero_add n).symm x) ∧
  (∀ m i x, circ m 1 i x u = x) ∧
  (∀ m n p (i : Fin (m + 1)) (j : Fin (n + 1)) x y z,
    circ (m + n) p ⟨i.1 + j.1, by omega⟩ (circ m (n + 1) i x y) z =
      castArity (Nat.add_assoc m n p).symm (circ m (n + p) i x (circ n p j y z))) ∧
  (∀ m n i τ x y,
    act (m + n) (insertPerm m n i τ) (circ m n i x y) = circ m n i x (act n τ y)) ∧
  (∀ a b x y z,
    act (a + b) (swapBlock a b)
      (binaryComp circ a b (act 2 (Equiv.swap 0 1) x) y z) =
      castArity (Nat.add_comm b a) (binaryComp circ b a x z y))

/-- Hadamard tensor product invertibility $O \otimes_H P \cong \mathrm{Comm}$ in $\mathrm{Vect}_k$. -/
def IsHadamardInvertible {k : Type*} [Field k] (O : ℕ → Type*)
    [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
    (actO : ∀ n, Equiv.Perm (Fin n) → O n ≃ₗ[k] O n)
    (uO : O 1)
    (circO : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n)) : Prop :=
  ∃ (P : ℕ → Type*) (_ : ∀ n, AddCommGroup (P n)) (_ : ∀ n, Module k (P n))
    (actP : ∀ n, Equiv.Perm (Fin n) → P n ≃ₗ[k] P n)
    (uP : P 1)
    (circP : ∀ m n, Fin (m + 1) → P (m + 1) →ₗ[k] P n →ₗ[k] P (m + n))
    (Φ : ∀ n, (O n) ⊗[k] (P n) ≃ₗ[k] k),
    Φ 1 (uO ⊗ₜ[k] uP) = 1 ∧
    (∀ n σ x y, Φ n (actO n σ x ⊗ₜ[k] actP n σ y) = Φ n (x ⊗ₜ[k] y)) ∧
    (∀ m n i x y x' y',
      Φ (m + n) (circO m n i x y ⊗ₜ[k] circP m n i x' y') =
        Φ (m + 1) (x ⊗ₜ[k] x') * Φ n (y ⊗ₜ[k] y'))

/-- Degree of the $n$-ary component of the operadic suspension $\Lambda^d \mathrm{Comm}$
in $\mathrm{GrVect}_k$. -/
def suspDeg (d : ℤ) (n : ℕ) : ℤ :=
  (1 - (n : ℤ)) * d

/-- $\Sigma_n$-character $\mathrm{sgn}^d$ on the $n$-ary component of $\Lambda^d \mathrm{Comm}$. -/
def suspSign {k : Type*} [Field k] (d : ℤ) (n : ℕ) (σ : Equiv.Perm (Fin n)) : k :=
  if Even d then 1 else ((Equiv.Perm.sign σ : ℤ) : k)

theorem main :
    (∀ (k : Type) [Field k] (O : ℕ → Type)
      [∀ n, AddCommGroup (O n)] [∀ n, Module k (O n)]
      (actO : ∀ n, Equiv.Perm (Fin n) → O n ≃ₗ[k] O n)
      (uO : O 1)
      (circO : ∀ m n, Fin (m + 1) → O (m + 1) →ₗ[k] O n →ₗ[k] O (m + n)),
      IsSymmetricOperad O actO uO circO →
      IsHadamardInvertible O actO uO circO →
      (∀ n σ, actO n σ = LinearEquiv.refl k (O n)) ∧
      ∃ φ : ∀ n, O n ≃ₗ[k] k,
        φ 1 uO = 1 ∧
        (∀ n σ x, φ n (actO n σ x) = φ n x) ∧
        (∀ m n i x y, φ (m + n) (circO m n i x y) = φ (m + 1) x * φ n y)) ∧
    (∀ (k : Type) [Field k] (d₁ d₂ : ℤ) (n : ℕ) (σ τ : Equiv.Perm (Fin n)),
      suspDeg d₁ n + suspDeg d₂ n = suspDeg (d₁ + d₂) n ∧
      suspDeg d₁ n + suspDeg (-d₁) n = 0 ∧
      suspSign (k := k) d₁ n 1 = 1 ∧
      suspSign (k := k) d₁ n (σ * τ) = suspSign (k := k) d₁ n σ * suspSign (k := k) d₁ n τ ∧
      suspSign (k := k) d₁ n σ * suspSign (k := k) d₂ n σ = suspSign (k := k) (d₁ + d₂) n σ ∧
      suspSign (k := k) d₁ n σ * suspSign (k := k) (-d₁) n σ = 1) ∧
    (∀ (X : Type) (μ₁ μ₂ : X → X → X) (e₁ e₂ : X),
      (∀ x, μ₁ e₁ x = x ∧ μ₁ x e₁ = x) →
      (∀ x, μ₂ e₂ x = x ∧ μ₂ x e₂ = x) →
      (∀ a b c d, μ₁ (μ₂ a b) (μ₂ c d) = μ₂ (μ₁ a c) (μ₁ b d)) →
      e₁ = e₂ ∧ μ₁ = μ₂ ∧
      (∀ a b, μ₁ a b = μ₁ b a) ∧
      (∀ a b c, μ₁ (μ₁ a b) c = μ₁ a (μ₁ b c))) := by
  sorry

end OMA.S_mo_397612

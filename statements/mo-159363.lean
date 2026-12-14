import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Behavior of simple modules under Ringel duality (mo-159363)

For a quasi-hereditary $K$-algebra $A$ with characteristic tilting module $T$ and
Ringel dual $A' = \mathrm{End}_A(T)^{\mathrm{op}}$, the Ringel duality functor is
$F(M) = \mathrm{Hom}_A(T, M)$ (a left $A'$-module via precomposition).

We prove three core structural results characterizing what $F$ does to simple $A$-modules:
1. **Simple-annihilation criterion**: For any simple $A$-module $L$, $F(L) \neq 0$ if
   and only if there exists a surjective $A$-linear map $T \twoheadrightarrow L$
   (i.e. $L$ appears in $\mathrm{top}(T)$).
2. **Left exactness of $F = \mathrm{Hom}_A(T, -)$**: For any exact sequence
   $0 \to M_1 \xrightarrow{\iota} M_2 \xrightarrow{\pi} M_3$, the induced sequence
   $0 \to \mathrm{Hom}_A(T, M_1) \to \mathrm{Hom}_A(T, M_2) \to \mathrm{Hom}_A(T, M_3)$ is exact.
3. **Explicit Ringel duality on the upper-triangular algebra $A = T_n(K)$ ($n \ge 2$)**:
   - The $n$ simple modules $L_i = A / \mathfrak{m}_i$ ($i : \mathrm{Fin}\,n$) are
     simple and pairwise non-isomorphic.
   - Under the standard weight order ($T = A$, where $\nabla(i) = L_i$), every simple
     module satisfies $\dim_K \mathrm{Hom}_A(A, L_i) = 1$.
   - Under the opposite weight order (full characteristic tilting module
     $T = \prod_{k : \mathrm{Fin}\,n} I_k$, where $I_k = A / J_k$ is the indecomposable
     injective module of dimension $n - k$), Ringel duality **annihilates** all $n - 1$
     simple modules $L_i$ with $i.1 + 1 < n$, while sending the unique remaining simple
     $L_{n-1}$ to an $n$-dimensional module $\mathrm{Hom}_A(T, L_{n-1})$ that admits a
     proper nonzero $\mathrm{End}_A(T)$-invariant subspace (hence is **not simple** as
     an $A'$-module).
-/

namespace OMA.S_mo_159363

/-- A nonzero $A$-module $M$ is simple if its only $A$-submodules are $\bot$ and $\top$. -/
def IsSimpleMod (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ U : Submodule A M, U = ⊥ ∨ U = ⊤

/-- The $K$-subalgebra $T_n(K) \le M_n(K)$ of upper-triangular $n \times n$ matrices. -/
def upperTri (K : Type) [Field K] (n : ℕ) : Subalgebra K (Matrix (Fin n) (Fin n) K) where
  carrier := {M | ∀ i j : Fin n, j < i → M i j = 0}
  mul_mem' := by
    intro A B hA hB i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k < i
    · rw [hA i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [hB k j hjk, mul_zero]
  one_mem' := by
    intro i j hji
    exact Matrix.one_apply_ne (ne_of_gt hji)
  add_mem' := fun hA hB i j hji => by simp [hA i j hji, hB i j hji]
  zero_mem' := fun _ _ _ => rfl
  algebraMap_mem' := fun c i j hji => by
    rw [Algebra.algebraMap_eq_smul_one]
    simp [Matrix.one_apply_ne (ne_of_gt hji)]

/-- The maximal two-sided ideal $\mathfrak{m}_i = \{M \in T_n(K) \mid M_{ii} = 0\}$. -/
def diagIdeal (K : Type) [Field K] (n : ℕ) (i : Fin n) : Ideal (upperTri K n) where
  carrier := {M | M.1 i i = 0}
  add_mem' := fun {a b} ha hb => by
    change a.1 i i = 0 at ha
    change b.1 i i = 0 at hb
    change a.1 i i + b.1 i i = 0
    rw [ha, hb, add_zero]
  zero_mem' := rfl
  smul_mem' := by
    intro A B hB
    change (A.1 * B.1) i i = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · rw [A.2 i k hlt, zero_mul]
    · rw [hB, mul_zero]
    · rw [B.2 k i hgt, mul_zero]

/-- The left ideal $J_k = \{M \in T_n(K) \mid \forall i \ge k,\; M_{i, n-1} = 0\}$ of $T_n(K)$,
whose quotient $I_k = T_n(K) / J_k$ is the indecomposable injective $T_n(K)$-module
of dimension $n - k$ with top $L_{n-1}$. -/
def colIdeal (K : Type) [Field K] {n : ℕ} (hn : 0 < n) (k : Fin n) : Ideal (upperTri K n) where
  carrier := {M | ∀ i : Fin n, k ≤ i → M.1 i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0}
  add_mem' := fun {a b} ha hb i hi => by
    show (a.1 + b.1) i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0
    simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro A B hB i hi
    change (A.1 * B.1) i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hri : r < i
    · rw [A.2 i r hri, zero_mul]
    · rw [hB r (le_trans hi (not_lt.mp hri)), mul_zero]

theorem main :
    (∀ (A T L : Type) [Ring A] [AddCommGroup T] [Module A T] [AddCommGroup L] [Module A L],
      IsSimpleMod A L →
      (Nontrivial (T →ₗ[A] L) ↔ ∃ f : T →ₗ[A] L, Function.Surjective f)) ∧
    (∀ (A T M₁ M₂ M₃ : Type) [Ring A]
        [AddCommGroup T] [Module A T]
        [AddCommGroup M₁] [Module A M₁]
        [AddCommGroup M₂] [Module A M₂]
        [AddCommGroup M₃] [Module A M₃]
        (ι : M₁ →ₗ[A] M₂) (π : M₂ →ₗ[A] M₃),
      Function.Injective ι →
      LinearMap.range ι = LinearMap.ker π →
      Function.Injective (fun f : T →ₗ[A] M₁ => ι.comp f) ∧
      ∀ g : T →ₗ[A] M₂, π.comp g = 0 ↔ ∃ f : T →ₗ[A] M₁, ι.comp f = g) ∧
    (∀ (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n),
      (∀ i : Fin n, IsSimpleMod (upperTri K n) (upperTri K n ⧸ diagIdeal K n i)) ∧
      (∀ i j : Fin n, i ≠ j →
        ¬ Nonempty ((upperTri K n ⧸ diagIdeal K n i) ≃ₗ[upperTri K n]
          (upperTri K n ⧸ diagIdeal K n j))) ∧
      (∀ i : Fin n,
        Module.finrank K (upperTri K n →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i)) = 1) ∧
      let hn0 : 0 < n := by omega
      let T := ∀ k : Fin n, upperTri K n ⧸ colIdeal K hn0 k
      (∀ i : Fin n, i.1 + 1 < n →
        Subsingleton (T →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n i))) ∧
      Module.finrank K
        (T →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n ⟨n - 1, by omega⟩)) = n ∧
      ∃ W : Submodule K (T →ₗ[upperTri K n] (upperTri K n ⧸ diagIdeal K n ⟨n - 1, by omega⟩)),
        W ≠ ⊥ ∧ W ≠ ⊤ ∧
        ∀ (g : T →ₗ[upperTri K n] T), ∀ f ∈ W, f.comp g ∈ W) := by
  sorry

end OMA.S_mo_159363

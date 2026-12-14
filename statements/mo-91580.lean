import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Spherical building of an algebraic group (mo-91580)

We formalize the apartment structure of the spherical building $X$ of the
general linear group $\mathrm{GL}_n(K)$ over a field $K$.

For a split maximal torus $T = \mathrm{diag}(K^\times, \dots, K^\times) \le \mathrm{GL}_n(K)$,
the standard apartment $\Sigma(T)$ consists of all proper nonzero subspaces $U \subset K^n$
whose parabolic stabilizer $P_U = \{g \in \mathrm{GL}_n(K) \mid g(U) = U\}$ contains $T$.

We prove four core structural theorems characterizing apartments of $X$:
1. **Standard apartment $\Sigma(T)$**: When $|K| \ge 3$, a proper nonzero subspace $U \subset K^n$
   satisfies $T \le P_U$ if and only if $U$ is a coordinate subspace
   $\bigoplus_{i \in I} K e_i$ for a unique nonempty proper subset $I \subset \mathrm{Fin}\,n$;
   for $n \ge 1$, the apartment has exactly $2^n - 2$ vertices.
2. **Conjugate apartments $\Sigma(g T g^{-1})$**: For any $g \in \mathrm{GL}_n(K)$,
   $g T g^{-1} \le P_U$ if and only if $T \le P_{g^{-1}(U)}$, identifying the apartments
   of $X$ with frames $\{g(e_i)\}_{i < n}$ of $K^n$.
3. **Chambers and the Weyl group $S_n$**: When $|K| \ge 3$, the chambers (complete flags)
   lying in $\Sigma(T)$ are in canonical bijection with the Weyl group $S_n = \mathrm{Perm}(\mathrm{Fin}\,n)$.
4. **Building apartment axiom**: Over any field $K$, any two chambers (complete flags)
   $U, V$ of $X$ lie in a common apartment $\Sigma(g T g^{-1})$.
-/

namespace OMA.S_mo_91580

/-- The split maximal diagonal torus $T \le \mathrm{GL}_n(K)$. -/
def diagTorus (K : Type) [Field K] (n : ℕ) :
    Subgroup ((Fin n → K) ≃ₗ[K] (Fin n → K)) where
  carrier := {g | ∃ d : Fin n → Kˣ, ∀ (v : Fin n → K) (i : Fin n), g v i = d i * v i}
  mul_mem' := by
    rintro a b ⟨da, ha⟩ ⟨db, hb⟩
    refine ⟨fun i => da i * db i, fun v i => ?_⟩
    change a (b v) i = _
    rw [ha, hb, Units.val_mul, mul_assoc]
  one_mem' := ⟨fun _ => 1, fun v i => by simp⟩
  inv_mem' := by
    rintro a ⟨da, ha⟩
    refine ⟨fun i => (da i)⁻¹, fun v i => ?_⟩
    have h := ha (a.symm v) i
    rw [a.apply_symm_apply] at h
    calc a.symm v i = ((da i)⁻¹ : Kˣ) * ((da i : K) * a.symm v i) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = ((da i)⁻¹ : Kˣ) * v i := by rw [← h]

/-- The parabolic stabilizer $P_U = \{g \in \mathrm{GL}_n(K) \mid g(U) = U\}$ of a subspace $U$. -/
def stabSubspace {K : Type} [Field K] {n : ℕ} (U : Submodule K (Fin n → K)) :
    Subgroup ((Fin n → K) ≃ₗ[K] (Fin n → K)) where
  carrier := {g | U.map g.toLinearMap = U}
  mul_mem' := by
    intro a b ha hb
    change U.map (a.toLinearMap.comp b.toLinearMap) = U
    rw [Submodule.map_comp, hb, ha]
  one_mem' := by
    change U.map LinearMap.id = U
    simp
  inv_mem' := by
    intro a ha
    change U.map a.symm.toLinearMap = U
    calc U.map a.symm.toLinearMap = (U.map a.toLinearMap).map a.symm.toLinearMap := by rw [ha]
      _ = U.map (a.symm.toLinearMap.comp a.toLinearMap) := by rw [← Submodule.map_comp]
      _ = U.map LinearMap.id := by
          congr 1
          ext v i
          simp
      _ = U := by simp

/-- The coordinate subspace $\bigoplus_{i \in I} K e_i \subseteq K^n$. -/
def coordSubspace (K : Type) [Field K] {n : ℕ} (I : Finset (Fin n)) :
    Submodule K (Fin n → K) where
  carrier := {v | ∀ i, i ∉ I → v i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hv i hi => by simp [hv i hi]

/-- A complete flag (chamber) in $K^n$: a chain $0 = U_0 \subset U_1 \subset \dots \subset U_n = K^n$
with $\dim_K U_k = k$. -/
def IsCompleteFlag {K : Type} [Field K] {n : ℕ}
    (U : Fin (n + 1) → Submodule K (Fin n → K)) : Prop :=
  Monotone U ∧ ∀ k : Fin (n + 1), Module.finrank K (U k) = k.1

theorem main :
    (∀ (K : Type) [Field K], (∃ c : K, c ≠ 0 ∧ c ≠ 1) → ∀ (n : ℕ),
      (∀ U : Submodule K (Fin n → K), U ≠ ⊥ → U ≠ ⊤ →
        (diagTorus K n ≤ stabSubspace U ↔
          ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧ U = coordSubspace K I)) ∧
      Function.Injective (coordSubspace K (n := n)) ∧
      (1 ≤ n →
        ((Finset.univ : Finset (Finset (Fin n))).filter
          (fun I => I.Nonempty ∧ I ≠ Finset.univ)).card = 2 ^ n - 2)) ∧
    (∀ (K : Type) [Field K] (n : ℕ) (g : (Fin n → K) ≃ₗ[K] (Fin n → K))
        (U : Submodule K (Fin n → K)),
      Subgroup.map (MulAut.conj g).toMonoidHom (diagTorus K n) ≤ stabSubspace U ↔
        diagTorus K n ≤ stabSubspace (U.comap g.toLinearMap)) ∧
    (∀ (K : Type) [Field K], (∃ c : K, c ≠ 0 ∧ c ≠ 1) → ∀ (n : ℕ)
        (U : Fin (n + 1) → Submodule K (Fin n → K)),
      IsCompleteFlag U →
      ((∀ k : Fin (n + 1), diagTorus K n ≤ stabSubspace (U k)) ↔
        ∃! σ : Equiv.Perm (Fin n), ∀ k : Fin (n + 1),
          U k = coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1)))) ∧
    (∀ (K : Type) [Field K] (n : ℕ)
        (U V : Fin (n + 1) → Submodule K (Fin n → K)),
      IsCompleteFlag U → IsCompleteFlag V →
      ∃ (g : (Fin n → K) ≃ₗ[K] (Fin n → K)) (σ : Equiv.Perm (Fin n)),
        ∀ k : Fin (n + 1),
          U k = (coordSubspace K (Finset.univ.filter (fun i : Fin n => i.1 < k.1))).map g.toLinearMap ∧
          V k = (coordSubspace K (Finset.univ.filter (fun i : Fin n => (σ.symm i).1 < k.1))).map g.toLinearMap) := by
  sorry

end OMA.S_mo_91580

import Mathlib

namespace OMA.S_mo_263064

/-- A countable inverse system (tower) of `R`-modules `⋯ → A_{n+1} → A_n → ⋯ → A_0`. -/
structure ModuleTower (R : Type) [Ring R] where
  obj : ℕ → Type
  addCommGroup : ∀ n, AddCommGroup (obj n)
  module : ∀ n, Module R (obj n)
  transition : ∀ n, @LinearMap R R _ _ (RingHom.id R) (obj (n + 1)) (obj n)
    (addCommGroup (n + 1)).toAddCommMonoid (addCommGroup n).toAddCommMonoid
    (module (n + 1)) (module n)

instance instAddCommGroup {R : Type} [Ring R] (T : ModuleTower R) (n : ℕ) :
    AddCommGroup (T.obj n) :=
  T.addCommGroup n

instance instModule {R : Type} [Ring R] (T : ModuleTower R) (n : ℕ) :
    Module R (T.obj n) :=
  T.module n

/-- The `k`-step transition map `T.obj (n + k) →ₗ[R] T.obj n`. -/
def iterMap {R : Type} [Ring R] (T : ModuleTower R) (n : ℕ) :
    (k : ℕ) → T.obj (n + k) →ₗ[R] T.obj n
  | 0 => LinearMap.id
  | k + 1 => (iterMap T n k).comp (T.transition (n + k))

/-- The mapping-telescope differential `δ : ∏_n A_n →ₗ[R] ∏_n A_n`,
`(δ x)_n = x_n - t_n(x_{n+1})`. -/
def telescopeDiff {R : Type} [Ring R] (T : ModuleTower R) :
    (∀ n, T.obj n) →ₗ[R] (∀ n, T.obj n) where
  toFun x n := x n - T.transition n (x (n + 1))
  map_add' x y := by
    funext n
    simp [map_add, sub_add_sub_comm]
  map_smul' r x := by
    funext n
    simp [map_smul, smul_sub]

/-- The Mittag-Leffler condition for a tower of `R`-modules: for each `n`, the descending
chain of images `im(A_{n+k} → A_n)` stabilizes for `k ≥ N`. -/
def MittagLeffler {R : Type} [Ring R] (T : ModuleTower R) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    LinearMap.range (iterMap T n k) = LinearMap.range (iterMap T n N)

/-- Mapping-telescope representation of `Rlim` / `holim` for a tower of `R`-modules:
the kernel of `telescopeDiff T` is the inverse limit `lim_n A_n`, and under the
Mittag-Leffler condition `telescopeDiff T` is surjective (i.e. `lim^1 A_n = 0`). -/
theorem main :
    ∀ (R : Type) [Ring R] (T : ModuleTower R),
      (∀ x : ∀ n, T.obj n,
        x ∈ LinearMap.ker (telescopeDiff T) ↔ ∀ n, T.transition n (x (n + 1)) = x n) ∧
      (MittagLeffler T → Function.Surjective (telescopeDiff T)) := by
  sorry

end OMA.S_mo_263064

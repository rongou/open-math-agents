import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Ring.Pi

/-!
# Modules over ∏_{n ∈ ℤ} ℤ versus ℤ-graded modules

Source: https://mathoverflow.net/questions/497333
Credit: @yhay81

The question asks what `B U_m` classifies in solid geometry and how
`U_m`-equivariant solid modules compare to `ℤ`-graded modules (`G_m`-actions).
As explained in Peter Scholze's comments, a `U_m`-action on a solid abelian
group `M` is equivalent to a module structure over the product ring
`R = ∏_{n ∈ ℤ} ℤ`. Any `R`-module `M` has canonical summands `M_n = e_n • M`
(where `e_n` is the `n`-th coordinate idempotent), an injective map
`⨁_{n ∈ ℤ} M_n → M` which is an isomorphism iff `M` is `ℤ`-graded (every
element is a finite sum of homogeneous components), and a canonical map
`M → ∏_{n ∈ ℤ} M_n` extending the inclusion `⨁ M_n ↪ ∏ M_n`; moreover, for
`M = R = ∏_{n ∈ ℤ} ℤ` itself, `⨁ M_n → M` is strictly not surjective.

We formalize all four properties for `ProdInt := ℤ → ℤ` and any
`ProdInt`-module `M`.
-/

open scoped DirectSum

namespace OMA.S_mo_497333

/-- The product ring `∏_{n ∈ ℤ} ℤ`. -/
abbrev ProdInt : Type := ℤ → ℤ

/-- The `n`-th coordinate idempotent in `∏_{n ∈ ℤ} ℤ`. -/
def coordIdem (n : ℤ) : ProdInt := fun k => if k = n then 1 else 0

/-- The `n`-th weight summand `M_n = {m ∈ M | e_n • m = m}` of a `ProdInt`-module `M`. -/
def weightSummand (M : Type) [AddCommGroup M] [Module ProdInt M] (n : ℤ) :
    Submodule ProdInt M where
  carrier := {m : M | coordIdem n • m = m}
  add_mem' {a b} ha hb := by
    change coordIdem n • (a + b) = a + b
    rw [smul_add, ha, hb]
  zero_mem' := smul_zero _
  smul_mem' r {a} ha := by
    change coordIdem n • (r • a) = r • a
    rw [smul_comm, ha]

/-- The canonical `ProdInt`-linear map `⨁_{n ∈ ℤ} M_n → M`. -/
noncomputable def sumMap (M : Type) [AddCommGroup M] [Module ProdInt M] :
    (⨁ n : ℤ, weightSummand M n) →ₗ[ProdInt] M :=
  DirectSum.toModule ProdInt ℤ M (fun n => (weightSummand M n).subtype)

/-- The canonical projection `M → ∏_{n ∈ ℤ} M_n` sending `m ↦ (e_n • m)_n`. -/
def projMap (M : Type) [AddCommGroup M] [Module ProdInt M] :
    M →ₗ[ProdInt] (∀ n : ℤ, weightSummand M n) where
  toFun m n :=
    ⟨coordIdem n • m, by
      change coordIdem n • (coordIdem n • m) = coordIdem n • m
      rw [smul_smul]
      have hidem : coordIdem n * coordIdem n = coordIdem n := by
        funext k
        simp only [Pi.mul_apply, coordIdem]
        split_ifs <;> simp
      rw [hidem]⟩
  map_add' a b := by
    ext n
    exact smul_add (coordIdem n) a b
  map_smul' r a := by
    ext n
    change coordIdem n • (r • a) = r n • (coordIdem n • a)
    have hmul : coordIdem n * r = r n • coordIdem n := by
      funext k
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, coordIdem]
      split_ifs with h
      · subst h; simp
      · simp
    rw [smul_smul, hmul, smul_assoc]

theorem main :
    (∀ (M : Type) [AddCommGroup M] [Module ProdInt M],
      Function.Injective (sumMap M) ∧
      (∀ (x : ⨁ n : ℤ, weightSummand M n) (n : ℤ),
        projMap M (sumMap M x) n = x n) ∧
      (Function.Bijective (sumMap M) ↔
        ∀ m : M, ∃ s : Finset ℤ, m = ∑ n ∈ s, coordIdem n • m)) ∧
    ¬ Function.Surjective (sumMap ProdInt) := by
  sorry

end OMA.S_mo_497333

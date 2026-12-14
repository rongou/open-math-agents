import Mathlib

/-!
# Depth, codepth and dominant dimension of a finite dimensional algebra

Source: https://mathoverflow.net/questions/466999

**Question.** Let `A` be a finite dimensional algebra over a field `K` and let
`0 → A → I⁰ → I¹ → ⋯` be a minimal injective coresolution of the regular module. The dominant
dimension `domdim A` is the smallest `n` such that `Iⁿ` is not projective, or infinite if there is
no such `n`. The grade of a simple module `S` is `inf {i ≥ 0 | Ext^i_A(S, A) ≠ 0}` and its cograde
is `inf {i ≥ 0 | Ext^i_A(D(A), S) ≠ 0}`, where `D(A) = Hom_K(A, K)`. The depth of `A` is the
maximum of the grades of the simple modules and the codepth of `A` is the maximum of their
cogrades. Assume that `A` has positive dominant dimension and that `domdim A = depth A`. Do we
automatically have `codepth A = domdim A`?

The post has no answer. `main` states the positive answer; a disproof is a finite dimensional
algebra with `0 < domdim A = depth A` and `codepth A ≠ domdim A`.

Formalization.
* `A` is a finite dimensional algebra over a field `K`; modules are left modules, objects of
  `ModuleCat A`, and `Ext` is Mathlib's `Abelian.Ext` in `ModuleCat A`, so `Ext^0` is `Hom`.
* `DomDimGE A n M` says that there is an exact sequence `0 → M → Q₀ → ⋯ → Q_{n-1}` with every
  `Qᵢ` projective and injective, built from cokernels one step at a time. Since a minimal
  injective coresolution is a direct summand of every injective coresolution, this holds for
  `M = A` exactly when `I⁰, …, I^{n-1}` are projective, that is when `domdim A ≥ n`. So
  `domDim A`, the supremum in `ℕ∞` of the `n` with `DomDimGE A n A`, is the dominant
  dimension, equal to `⊤` when it is infinite.
* `DualA K A` is `D(A) = Hom_K(A, K)` with the left `A`-module structure `(a • f)(x) = f (x * a)`
  coming from the right regular module.
* The grade and cograde are infima in `ℕ∞` (so `⊤` when every `Ext` group vanishes), and the
  depth and codepth are suprema of these over all simple left `A`-modules.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_466999

open CategoryTheory

/-- There is an exact sequence `0 → M → Q₀ → ⋯ → Q_{n-1}` with all `Qᵢ` projective and
injective. -/
def DomDimGE (A : Type) [Ring A] : ℕ → ModuleCat.{0} A → Prop
  | 0, _ => True
  | n + 1, M => ∃ (Q : ModuleCat.{0} A) (f : M ⟶ Q), Module.Projective A Q ∧ Module.Injective A Q ∧
      Function.Injective f.hom ∧ DomDimGE A n (ModuleCat.of A (Q ⧸ LinearMap.range f.hom))

/-- The dominant dimension of `A`, in `ℕ∞`. -/
noncomputable def domDim (A : Type) [Ring A] : ℕ∞ :=
  ⨆ (n : ℕ) (_ : DomDimGE A n (ModuleCat.of A A)), (n : ℕ∞)

/-- `D(A) = Hom_K(A, K)`. -/
def DualA (K A : Type) [Field K] [Ring A] [Algebra K A] : Type :=
  A →ₗ[K] K

noncomputable instance (K A : Type) [Field K] [Ring A] [Algebra K A] :
    AddCommGroup (DualA K A) :=
  inferInstanceAs (AddCommGroup (A →ₗ[K] K))

/-- An element of `D(A)` as a `K`-linear map `A → K`. -/
def DualA.toLin {K A : Type} [Field K] [Ring A] [Algebra K A] (f : DualA K A) : A →ₗ[K] K :=
  f

/-- The left `A`-module structure on `D(A)`: `(a • f)(x) = f (x * a)`. -/
noncomputable instance (K A : Type) [Field K] [Ring A] [Algebra K A] : Module A (DualA K A) where
  smul a f := LinearMap.comp f.toLin (LinearMap.mulRight K a)
  one_smul f := LinearMap.ext fun x => show f.toLin (x * 1) = f.toLin x from
    congrArg f.toLin (mul_one x)
  mul_smul a b f := LinearMap.ext fun x => show f.toLin (x * (a * b)) = f.toLin (x * a * b) from
    congrArg f.toLin (mul_assoc x a b).symm
  smul_zero _ := LinearMap.ext fun _ => rfl
  smul_add _ _ _ := LinearMap.ext fun _ => rfl
  add_smul a b f := LinearMap.ext fun x =>
    show f.toLin (x * (a + b)) = f.toLin (x * a) + f.toLin (x * b) from
      (congrArg f.toLin (mul_add x a b)).trans (map_add f.toLin _ _)
  zero_smul f := LinearMap.ext fun x => show f.toLin (x * 0) = 0 from
    (congrArg f.toLin (mul_zero x)).trans (map_zero f.toLin)

/-- The grade `inf {i | Ext^i(S, A) ≠ 0}` of a module `S`. -/
noncomputable def grade (A : Type) [Ring A] (S : ModuleCat.{0} A) : ℕ∞ :=
  ⨅ (i : ℕ) (_ : Nontrivial (Abelian.Ext.{0} S (ModuleCat.of A A) i)), (i : ℕ∞)

/-- The cograde `inf {i | Ext^i(D(A), S) ≠ 0}` of a module `S`. -/
noncomputable def cograde (K A : Type) [Field K] [Ring A] [Algebra K A] (S : ModuleCat.{0} A) :
    ℕ∞ :=
  ⨅ (i : ℕ) (_ : Nontrivial (Abelian.Ext.{0} (ModuleCat.of A (DualA K A)) S i)), (i : ℕ∞)

/-- The depth of `A`: the maximum of the grades of the simple modules. -/
noncomputable def depth (A : Type) [Ring A] : ℕ∞ :=
  ⨆ (S : ModuleCat.{0} A) (_ : IsSimpleModule A S), grade A S

/-- The codepth of `A`: the maximum of the cogrades of the simple modules. -/
noncomputable def codepth (K A : Type) [Field K] [Ring A] [Algebra K A] : ℕ∞ :=
  ⨆ (S : ModuleCat.{0} A) (_ : IsSimpleModule A S), cograde K A S

/-- If a finite dimensional algebra has positive dominant dimension equal to its depth, then its
codepth equals its dominant dimension. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A],
      0 < domDim A → domDim A = depth A → codepth K A = domDim A := by
  sorry

end OMA.S_mo_466999

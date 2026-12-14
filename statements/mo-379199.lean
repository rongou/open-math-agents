import Mathlib

/-!
# Symmetric algebras and Hochschild (co)homology

Source: https://mathoverflow.net/questions/379199

A finite-dimensional algebra `A` over a field `K` is symmetric when `A ≅ Hom_K(A, K)` as
`A`-bimodules. If `A` is symmetric then `HH^n(A) ≅ HH_n(A)` as `K`-vector spaces for every `n`.
The source asks for the converse, for algebras that may be assumed connected if needed:

**Question.** When all terms of Hochschild cohomology and homology are isomorphic for a
finite-dimensional algebra `A`, is `A` symmetric? Is this at least true when `A` is a Frobenius
algebra?

The asker notes that the isomorphism in degree `0` alone does not suffice and gives a
self-injective, non-symmetric counterexample for that. The question has no answers. `main`
states the affirmative answer to the first question for connected algebras; a disproof is a
connected finite-dimensional algebra with `HH^n(A) ≅ HH_n(A)` for all `n` that is not symmetric.

Formalization. Bimodules over `A` are modules over the enveloping algebra
`A ⊗[K] Aᵐᵒᵖ`. `diagBimodule K A` is `A` with `a ⊗ b` acting by `x ↦ a * x * b`
(`instModuleTensorProductMop`), and `dualBimodule K A` is `D A = Module.Dual K A` with
`(a • φ • b) x = φ (b * x * a)`. Since `K` is a field, `A` is `K`-projective and
`HH^n(A, M) = Ext^n_{A ⊗ Aᵐᵒᵖ}(A, M)`, computed with Mathlib's `Ext` in the module category of
the enveloping algebra, a `K`-vector space through `Linear K`. Hochschild homology enters through
the standard duality `D HH_n(A) ≅ Ext^n_{A ⊗ Aᵐᵒᵖ}(A, D A)` (Hom-tensor adjunction applied to a
projective resolution of `A`, using that `D` is exact). As `HH_n(A)` is finite-dimensional,
`HH^n(A) ≅ HH_n(A)` holds if and only if `Ext^n(A, A) ≅ Ext^n(A, D A)` as `K`-vector spaces.
Symmetry is an isomorphism `diagBimodule K A ≅ dualBimodule K A` of bimodules. Connectedness is
the absence of central idempotents other than `0` and `1` in the nonzero algebra `A`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_379199

open CategoryTheory MulOpposite TensorProduct

def DualBimodule (K A : Type) [Field K] [Ring A] [Algebra K A] : Type :=
  Module.Dual K A

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

instance : AddCommGroup (DualBimodule K A) :=
  inferInstanceAs (AddCommGroup (Module.Dual K A))

instance : Module K (DualBimodule K A) :=
  inferInstanceAs (Module K (Module.Dual K A))

def DualBimodule.ofDual (φ : Module.Dual K A) : DualBimodule K A := φ

def DualBimodule.toDual (φ : DualBimodule K A) : Module.Dual K A := φ

instance : Module A (DualBimodule K A) where
  smul a φ := DualBimodule.ofDual (φ.toDual ∘ₗ LinearMap.mulRight K a)
  one_smul φ := by
    change φ.toDual ∘ₗ LinearMap.mulRight K 1 = φ.toDual
    ext x
    simp
  mul_smul a b φ := by
    change φ.toDual ∘ₗ LinearMap.mulRight K (a * b) =
      (φ.toDual ∘ₗ LinearMap.mulRight K b) ∘ₗ LinearMap.mulRight K a
    ext x
    simp [mul_assoc]
  smul_zero a := by
    change (0 : Module.Dual K A) ∘ₗ LinearMap.mulRight K a = 0
    ext x
    simp
  smul_add a φ ψ := by
    change (φ.toDual + ψ.toDual) ∘ₗ LinearMap.mulRight K a =
      φ.toDual ∘ₗ LinearMap.mulRight K a + ψ.toDual ∘ₗ LinearMap.mulRight K a
    ext x
    simp
  add_smul a b φ := by
    change φ.toDual ∘ₗ LinearMap.mulRight K (a + b) =
      φ.toDual ∘ₗ LinearMap.mulRight K a + φ.toDual ∘ₗ LinearMap.mulRight K b
    ext x
    simp [mul_add]
  zero_smul φ := by
    change φ.toDual ∘ₗ LinearMap.mulRight K 0 = 0
    ext x
    simp

instance : Module Aᵐᵒᵖ (DualBimodule K A) where
  smul b φ := DualBimodule.ofDual (φ.toDual ∘ₗ LinearMap.mulLeft K b.unop)
  one_smul φ := by
    change φ.toDual ∘ₗ LinearMap.mulLeft K (1 : Aᵐᵒᵖ).unop = φ.toDual
    ext x
    simp
  mul_smul a b φ := by
    change φ.toDual ∘ₗ LinearMap.mulLeft K (a * b).unop =
      (φ.toDual ∘ₗ LinearMap.mulLeft K b.unop) ∘ₗ LinearMap.mulLeft K a.unop
    ext x
    simp
  smul_zero a := by
    change (0 : Module.Dual K A) ∘ₗ LinearMap.mulLeft K a.unop = 0
    ext x
    simp
  smul_add a φ ψ := by
    change (φ.toDual + ψ.toDual) ∘ₗ LinearMap.mulLeft K a.unop =
      φ.toDual ∘ₗ LinearMap.mulLeft K a.unop + ψ.toDual ∘ₗ LinearMap.mulLeft K a.unop
    ext x
    simp
  add_smul a b φ := by
    change φ.toDual ∘ₗ LinearMap.mulLeft K (a + b).unop =
      φ.toDual ∘ₗ LinearMap.mulLeft K a.unop + φ.toDual ∘ₗ LinearMap.mulLeft K b.unop
    ext x
    simp [add_mul]
  zero_smul φ := by
    change φ.toDual ∘ₗ LinearMap.mulLeft K (0 : Aᵐᵒᵖ).unop = 0
    ext x
    simp

instance : IsScalarTower K A (DualBimodule K A) where
  smul_assoc c a φ := by
    change φ.toDual ∘ₗ LinearMap.mulRight K (c • a) = c • (φ.toDual ∘ₗ LinearMap.mulRight K a)
    ext x
    simp

instance : IsScalarTower K Aᵐᵒᵖ (DualBimodule K A) where
  smul_assoc c a φ := by
    change φ.toDual ∘ₗ LinearMap.mulLeft K (c • a).unop =
      c • (φ.toDual ∘ₗ LinearMap.mulLeft K a.unop)
    ext x
    simp

instance : SMulCommClass A Aᵐᵒᵖ (DualBimodule K A) where
  smul_comm a b φ := by
    change (φ.toDual ∘ₗ LinearMap.mulLeft K b.unop) ∘ₗ LinearMap.mulRight K a =
      (φ.toDual ∘ₗ LinearMap.mulRight K a) ∘ₗ LinearMap.mulLeft K b.unop
    ext x
    simp [mul_assoc]

noncomputable instance : Module (A ⊗[K] Aᵐᵒᵖ) (DualBimodule K A) :=
  TensorProduct.Algebra.module

variable (K A) in
noncomputable def diagBimodule : ModuleCat.{0} (A ⊗[K] Aᵐᵒᵖ) :=
  letI : Module (A ⊗[K] Aᵐᵒᵖ) A := instModuleTensorProductMop K A
  ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) A

variable (K A) in
noncomputable def dualBimodule : ModuleCat.{0} (A ⊗[K] Aᵐᵒᵖ) :=
  ModuleCat.of (A ⊗[K] Aᵐᵒᵖ) (DualBimodule K A)

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] [Nontrivial A],
      (∀ e ∈ Subalgebra.center K A, IsIdempotentElem e → e = 0 ∨ e = 1) →
      (∀ n : ℕ, Nonempty (Abelian.Ext (diagBimodule K A) (diagBimodule K A) n ≃ₗ[K]
        Abelian.Ext (diagBimodule K A) (dualBimodule K A) n)) →
      Nonempty (diagBimodule K A ≅ dualBimodule K A) := by
  sorry

end OMA.S_mo_379199

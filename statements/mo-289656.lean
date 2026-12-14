import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Bimodule
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Torsionlessness of a cosyzygy of an Auslander–Reiten middle term

[MathOverflow question 289656](https://mathoverflow.net/questions/289656) by Mare.
Credit @deepqntm.

This states the final question. Suppose that the middle and end terms of
every almost split sequence starting in an indecomposable projective module
are $n$-torsionfree for a fixed $n\geq 1$. For a middle term $X$ of such a
sequence, does $\operatorname{Ext}^1_A(D(A),\tau(\Omega^{-(n-1)}X))$ vanish?
The other Ext group in the question already vanishes by dimension shifting.

The statement uses the equivalent transpose definition of torsionfreeness,
by finite-dimensional duality with the Ext groups in the post. The transpose
may be taken from any finite projective presentation since projective summands
of the transpose do not affect positive Ext. Cosyzygies use injective envelopes.
-/

namespace OMA.S_mo_289656

open CategoryTheory CategoryTheory.Limits

universe u v

variable {A : Type u} [Ring A]

/-- The dual into the regular module is a right module by multiplication on values. -/
def rightDual (M : ModuleCat.{u} A) : ModuleCat.{u} Aᵐᵒᵖ :=
  ModuleCat.of Aᵐᵒᵖ (M →ₗ[A] A)

/-- The dual of a presentation map, given by precomposition. -/
def rightDualMap {M N : ModuleCat.{u} A} (f : M ⟶ N) : rightDual N ⟶ rightDual M :=
  ModuleCat.ofHom
    { toFun := fun g : N →ₗ[A] A => g.comp f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Positive Ext into the right regular module vanishes through degree `n`. -/
def IsNTorsionfree (n : ℕ) (M : ModuleCat.{u} A) : Prop :=
  ∃ (P₁ P₀ : ModuleCat.{u} A) (f : P₁ ⟶ P₀) (g : P₀ ⟶ M) (h : f ≫ g = 0),
    Module.Finite A P₁ ∧ Module.Finite A P₀ ∧ Projective P₁ ∧ Projective P₀ ∧
      Epi g ∧ (ShortComplex.mk f g h).Exact ∧
      ∀ i : ℕ, 0 < i → i ≤ n →
        Subsingleton (Abelian.Ext.{u} (cokernel (rightDualMap f)) (ModuleCat.of Aᵐᵒᵖ A) i)

/-- An almost split sequence in the category of finitely generated modules. -/
def IsAlmostSplit (S : ShortComplex (ModuleCat.{u} A)) : Prop :=
  Module.Finite A S.X₁ ∧ Module.Finite A S.X₂ ∧ Module.Finite A S.X₃ ∧ S.ShortExact ∧
    ¬ IsSplitMono S.f ∧ ¬ IsSplitEpi S.g ∧
    (∀ M : ModuleCat.{u} A, Module.Finite A M → ∀ f : S.X₁ ⟶ M,
      ¬ IsSplitMono f → ∃ k : S.X₂ ⟶ M, S.f ≫ k = f) ∧
    (∀ M : ModuleCat.{u} A, Module.Finite A M → ∀ g : M ⟶ S.X₃,
      ¬ IsSplitEpi g → ∃ k : M ⟶ S.X₂, k ≫ S.g = g)

/-- Take successive cokernels of essential embeddings into injectives. -/
def IsCosyzygy : ℕ → ModuleCat.{u} A → ModuleCat.{u} A → Prop
  | 0, M, N => Nonempty (M ≅ N)
  | n + 1, M, N =>
    ∃ (I Q : ModuleCat.{u} A) (f : M ⟶ I) (g : I ⟶ Q) (h : f ≫ g = 0),
      Module.Finite A I ∧ Injective I ∧ (ShortComplex.mk f g h).ShortExact ∧
        (∀ T : ModuleCat.{u} A, ∀ k : I ⟶ T, Mono (f ≫ k) → Mono k) ∧
        IsCosyzygy n Q N

/-- Under the source's hypothesis the specified cosyzygy is torsionless. -/
theorem main :
    ∀ (K : Type v) [Field K] (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A]
      (n : ℕ), 0 < n →
      (∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
        IsNTorsionfree n S.X₂ ∧ IsNTorsionfree n S.X₃) →
      ∀ S : ShortComplex (ModuleCat.{u} A), Projective S.X₁ → IsAlmostSplit S →
        ∀ Q : ModuleCat.{u} A, IsCosyzygy (n - 1) S.X₂ Q → IsNTorsionfree 1 Q := by
  sorry

end OMA.S_mo_289656

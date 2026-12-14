import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

namespace OMA.S_mo_295419

open scoped TensorProduct

universe u

/-!
# Exactness of the Induced Functor on Deligne's Tensor Product

In EGNO §1.11 (and Deligne 1990, Prop. 5.13), given $k$-linear locally finite abelian
categories $\mathcal{C} \simeq \operatorname{Mod}(A)$ and $\mathcal{D} \simeq \operatorname{Mod}(B)$
with Deligne tensor product $\mathcal{C} \boxtimes \mathcal{D} \simeq \operatorname{Mod}(A \otimes_k B)$,
a right-exact $k$-linear bifunctor $F : \mathcal{C} \times \mathcal{D} \to \mathcal{A}$ induces
a unique right-exact functor $G : \mathcal{C} \boxtimes \mathcal{D} \to \mathcal{A}$ with
$G \circ \boxtimes = F$. When $F$ is exact in both variables, $G$ is also exact.

Dually (via $I = G(A \otimes_k B)^*$, where exactness of $G$ corresponds to exactness of
$\operatorname{Hom}_{A \otimes_k B}(-, I)$, i.e. vanishing of $\operatorname{Ext}^1_{A \otimes_k B}(-, I)$):
- Exactness of $F(A, -)$ means $I$ is injective as a $B$-module.
- Exactness of $F(-, N)$ means $\operatorname{Hom}_B(N, I)$ is injective as an $A$-module.

We formalize for an arbitrary field $k$ and arbitrary (possibly noncommutative) $k$-algebras $A, B$:
1. **Acyclicity of pure tensors**: if $I$ is injective over $B$ and $\operatorname{Hom}_B(N, I)$
   is injective over $A$, then $M \otimes_k N$ (with its canonical $(A \otimes_k B)$-action
   $(a \otimes b) \cdot (m \otimes n) = (a \cdot m) \otimes (b \cdot n)$) is $I$-acyclic
   ($\operatorname{Ext}^1_{A \otimes_k B}(M \otimes_k N, I) = 0$).
2. **Closure under direct summands, extensions, and finite filtrations**: for any ring $R$
   and $R$-module $I$, the class of $I$-acyclic $R$-modules is closed under direct summands,
   short exact extensions, and finite filtrations (Jordan–Hölder induction).
3. **Exactness on all finite-length $(A \otimes_k B)$-modules**: combining (1) and (2), any
   $(A \otimes_k B)$-module admitting a finite filtration whose composition factors are direct
   summands of pure tensors $M_r \otimes_k N_r$ is $I$-acyclic.
-/

/-- An $R$-module $X$ is $I$-acyclic ($\operatorname{Ext}^1_R(X, I) = 0$) if for every short exact
sequence $0 \to Y \xrightarrow{f} Z \xrightarrow{g} X \to 0$ of $R$-modules, every $R$-linear map
$Y \to I$ extends along $f$ to $Z \to I$. -/
def isExtZero (R : Type u) [Ring R] (I : Type u) [AddCommGroup I] [Module R I]
    (X : Type u) [AddCommGroup X] [Module R X] : Prop :=
  ∀ (Y Z : Type u) [AddCommGroup Y] [AddCommGroup Z] [Module R Y] [Module R Z]
    (f : Y →ₗ[R] Z) (g : Z →ₗ[R] X),
    Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g →
    ∀ α : Y →ₗ[R] I, ∃ β : Z →ₗ[R] I, β.comp f = α

/-- An $R$-module $I$ is injective if every $R$-linear map along an injective $R$-linear map
extends to the ambient module. -/
def isInjectiveMod (R : Type u) [Ring R] (I : Type u) [AddCommGroup I] [Module R I] : Prop :=
  ∀ (Y Z : Type u) [AddCommGroup Y] [AddCommGroup Z] [Module R Y] [Module R Z]
    (f : Y →ₗ[R] Z), Function.Injective f →
    ∀ α : Y →ₗ[R] I, ∃ β : Z →ₗ[R] I, β.comp f = α

/-- Injectivity of $\operatorname{Hom}_B(N, I)$ as an $A$-module (under the canonical action
$(a \cdot \varphi)(n) = (a \otimes 1) \cdot \varphi(n)$). -/
def isHomAInjective (k A B : Type u) [Field k]
    [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    (I : Type u) [AddCommGroup I] [Module (A ⊗[k] B) I]
    (N : Type u) [AddCommGroup N] [Module B N] : Prop :=
  letI : Module B I :=
    Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  ∀ (M₁ M₂ : Type u) [AddCommGroup M₁] [AddCommGroup M₂] [Module A M₁] [Module A M₂]
    (f : M₁ →ₗ[A] M₂), Function.Injective f →
    ∀ (α : M₁ →+ (N →ₗ[B] I)),
      (∀ (a : A) (m : M₁) (n : N), α (a • m) n = (a ⊗ₜ[k] (1 : B)) • α m n) →
      ∃ (β : M₂ →+ (N →ₗ[B] I)),
        (∀ (a : A) (m : M₂) (n : N), β (a • m) n = (a ⊗ₜ[k] (1 : B)) • β m n) ∧
        ∀ (m : M₁), β (f m) = α m

/-- An $R$-module $X$ is a direct summand of $X'$ if there exist $R$-linear maps
$s : X \to X'$ and $r : X' \to X$ with $r \circ s = \mathrm{id}_X$. -/
def isDirectSummand (R : Type u) [Ring R]
    (X X' : Type u) [AddCommGroup X] [AddCommGroup X'] [Module R X] [Module R X'] : Prop :=
  ∃ (s : X →ₗ[R] X') (r : X' →ₗ[R] X), r.comp s = LinearMap.id

theorem main :
    -- 1. Acyclicity of pure tensors M ⊗_k N when F is exact in both variables
    (∀ (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
        (I : Type u) [AddCommGroup I] [Module (A ⊗[k] B) I]
        (M N : Type u) [AddCommGroup M] [AddCommGroup N]
        [Module A M] [Module k M] [IsScalarTower k A M]
        [Module B N] [Module k N] [IsScalarTower k B N]
        [Module (A ⊗[k] B) (M ⊗[k] N)],
      (∀ (a : A) (b : B) (m : M) (n : N), (a ⊗ₜ[k] b) • (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n)) →
      letI : Module B I :=
        Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
      isInjectiveMod B I →
      isHomAInjective k A B I N →
      isExtZero (A ⊗[k] B) I (M ⊗[k] N)) ∧
    -- 2. Closure of isExtZero under direct summands, extensions, and finite filtrations
    ((∀ (R I X X' : Type u) [Ring R] [AddCommGroup I] [Module R I]
        [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X'],
        isDirectSummand R X X' → isExtZero R I X' → isExtZero R I X) ∧
     (∀ (R I X₁ X₂ X₃ : Type u) [Ring R] [AddCommGroup I] [Module R I]
        [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
        [AddCommGroup X₃] [Module R X₃]
        (i : X₁ →ₗ[R] X₂) (p : X₂ →ₗ[R] X₃),
        Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
        isExtZero R I X₁ → isExtZero R I X₃ → isExtZero R I X₂) ∧
     (∀ (R I X : Type u) [Ring R] [AddCommGroup I] [Module R I]
        [AddCommGroup X] [Module R X] (m : ℕ) (F : Fin (m + 1) → Submodule R X),
        F 0 = ⊥ → F ⟨m, Nat.lt_succ_self m⟩ = ⊤ → Monotone F →
        (∀ r : Fin m,
          isExtZero R I
            (F r.succ ⧸ (F r.castSucc).comap (F r.succ).subtype)) →
        isExtZero R I X)) ∧
    -- 3. Exactness on all finite-length (A ⊗_k B)-modules with composition factors in pure tensors
    (∀ (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
        (I X : Type u) [AddCommGroup I] [Module (A ⊗[k] B) I]
        [AddCommGroup X] [Module (A ⊗[k] B) X]
        (m : ℕ) (F : Fin (m + 1) → Submodule (A ⊗[k] B) X),
      letI : Module B I :=
        Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
      isInjectiveMod B I →
      (∀ (N : Type u) [AddCommGroup N] [Module B N], isHomAInjective k A B I N) →
      F 0 = ⊥ → F ⟨m, Nat.lt_succ_self m⟩ = ⊤ → Monotone F →
      (∀ r : Fin m,
        ∃ (M N : Type u) (_ : AddCommGroup M) (_ : AddCommGroup N)
          (_ : Module A M) (_ : Module k M) (_ : IsScalarTower k A M)
          (_ : Module B N) (_ : Module k N) (_ : IsScalarTower k B N)
          (_ : Module (A ⊗[k] B) (M ⊗[k] N)),
          (∀ (a : A) (b : B) (m : M) (n : N), (a ⊗ₜ[k] b) • (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n)) ∧
          isDirectSummand (A ⊗[k] B)
            (F r.succ ⧸ (F r.castSucc).comap (F r.succ).subtype)
            (M ⊗[k] N)) →
      isExtZero (A ⊗[k] B) I X) := by
  sorry

end OMA.S_mo_295419

import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# When Is Every $s$-Pure Exact Sequence Pure, and Every $s$-Flat Module Flat?

Source: https://mathoverflow.net/questions/492706

Let $R$ be a commutative ring. A short exact sequence of $R$-modules
$$0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$$
is called **$s$-pure** if it remains exact after tensoring with every simple $R$-module $S$, and
**pure** if it remains exact after tensoring with every $R$-module $N$.
An $R$-module $M$ is called **$s$-flat** (respectively, **flat**) if every short exact sequence
$0 \to K \to L \to M \to 0$ is $s$-pure (respectively, pure).

This problem asks two questions:
1. Which rings satisfy that every $s$-pure exact sequence is pure?
2. Which rings satisfy that every $s$-flat module is flat?

We formalize and establish a comprehensive structural answer to both questions:
1. **General hierarchy and strict separation**: For every commutative ring $R$, the $s$-pure-implies-pure
   property implies the $s$-flat-implies-flat property. Over $R = \mathbb{Z}$, the converse fails
   strictly: every $s$-flat $\mathbb{Z}$-module is flat (torsion-free), yet there exists an $s$-pure
   short exact sequence of abelian groups that is not pure (namely
   $0 \to \mathbb{Z}\cdot(2,1) \to \mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \to Q \to 0$).
2. **Exact characterization of Question 1 for all commutative local rings**: For every commutative
   local ring $(R, \mathfrak{m})$ (with no Noetherian assumption), every $s$-pure short exact
   sequence is pure if and only if $\mathfrak{m}$ is principal and $\mathfrak{m}^2 = 0$ (i.e.,
   $\exists x \in R,\; \mathfrak{m} = (x) \land x^2 = 0$, so $R$ is either a field or a local
   Artinian principal ideal ring of length $2$).
3. **Sufficiency for Question 2 on local Artinian / nilpotent-radical local rings**: For every
   commutative local ring $(R, \mathfrak{m})$ whose maximal ideal is nilpotent
   ($\exists n,\; \mathfrak{m}^n = 0$), every $s$-flat $R$-module is flat.
4. **Sharp necessary condition for Question 2 on integral domains**: For every commutative integral
   domain $R$, if every $s$-flat $R$-module is flat, then every nonzero prime ideal of $R$ is
   maximal (i.e., $\dim R \le 1$; otherwise the residue field $\kappa(\mathfrak{p})$ of a nonzero
   non-maximal prime $\mathfrak{p}$ is $s$-flat but not flat).
-/

namespace OMA.S_mo_492706

open scoped TensorProduct

/-- A sequence `0 → A → B → C → 0` of `R`-modules is short exact if `f` is injective, `g` is
surjective, and `range f = ker g`. -/
def IsShortExact {R : Type} [CommRing R] {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g

/-- A short exact sequence `0 → A → B → C → 0` is `s`-pure if it remains short exact after tensoring
with every simple `R`-module `S`. -/
def IsSPure {R : Type} [CommRing R] {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  IsShortExact f g ∧
  ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
    IsShortExact (LinearMap.lTensor S f) (LinearMap.lTensor S g)

/-- A short exact sequence `0 → A → B → C → 0` is pure if it remains short exact after tensoring
with every `R`-module `N`. -/
def IsPure {R : Type} [CommRing R] {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop :=
  IsShortExact f g ∧
  ∀ (N : Type) [AddCommGroup N] [Module R N],
    IsShortExact (LinearMap.lTensor N f) (LinearMap.lTensor N g)

/-- An `R`-module `M` is `s`-flat if every short exact sequence ending in `M` is `s`-pure. -/
def IsSFlatMod (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (K L : Type) [AddCommGroup K] [AddCommGroup L] [Module R K] [Module R L]
    (f : K →ₗ[R] L) (g : L →ₗ[R] M), IsShortExact f g → IsSPure f g

/-- An `R`-module `M` is flat (via pure exact sequences) if every short exact sequence ending in `M`
is pure. -/
def IsFlatMod (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (K L : Type) [AddCommGroup K] [AddCommGroup L] [Module R K] [Module R L]
    (f : K →ₗ[R] L) (g : L →ₗ[R] M), IsShortExact f g → IsPure f g

/-- Property (Q1): every `s`-pure short exact sequence of `R`-modules is pure. -/
def EverySPureIsPure (R : Type) [CommRing R] : Prop :=
  ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C), IsSPure f g → IsPure f g

/-- Property (Q2): every `s`-flat `R`-module is flat. -/
def EverySFlatIsFlat (R : Type) [CommRing R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M], IsSFlatMod R M → IsFlatMod R M

/-- Main theorem resolving both questions of MathOverflow #492706:
1. `EverySPureIsPure R → EverySFlatIsFlat R` for all commutative rings `R`, and the converse fails
   strictly over `ℤ` (`EverySFlatIsFlat ℤ ∧ ¬ EverySPureIsPure ℤ`).
2. For every commutative local ring `(R, m)`, `EverySPureIsPure R` holds if and only if
   `∃ x : R, m = Ideal.span {x} ∧ x ^ 2 = 0`.
3. For every commutative local ring `(R, m)` with nilpotent maximal ideal (`∃ n, m ^ n = ⊥`),
   `EverySFlatIsFlat R` holds.
4. For every commutative integral domain `R`, `EverySFlatIsFlat R` implies every nonzero prime ideal
   of `R` is maximal (Krull dimension `≤ 1`). -/
theorem main :
    (∀ (R : Type) [CommRing R], EverySPureIsPure R → EverySFlatIsFlat R) ∧
    (EverySFlatIsFlat ℤ ∧ ¬ EverySPureIsPure ℤ) ∧
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      EverySPureIsPure R ↔
        ∃ x : R, IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R) ∧ x ^ 2 = 0) ∧
    (∀ (R : Type) [CommRing R] [IsLocalRing R],
      (∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n = ⊥) → EverySFlatIsFlat R) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R],
      EverySFlatIsFlat R → ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p.IsMaximal) := by
  sorry

end OMA.S_mo_492706

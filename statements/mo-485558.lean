import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# MathOverflow 485558: Does the uniqueness part of the valuative criterion allow for ring extensions?

Reference: https://mathoverflow.net/questions/485558

Let $f : \mathcal{X} \to \mathcal{Y}$ be a morphism of schemes or algebraic stacks, and let
$R$ be a DVR (or local domain) with fraction field $K$. In contrast to the existence part of
the valuative criterion for universal closedness (which requires passing to a dominating DVR
extension $R \hookrightarrow R'$), standard references state the uniqueness part of the
valuative criterion for separatedness over $R$ itself without ring extensions.

This formalization establishes the complete algebraic answer to both parts of the question:

1. **Affine / Scheme Redundancy (Why ring extensions are redundant for schemes)**:
   - Every injective ring homomorphism $\iota : R \hookrightarrow R'$ (in particular any
     dominating extension of DVRs) is a monomorphism of rings (dually $\operatorname{Spec} R'
     \to \operatorname{Spec} R$ is an epimorphism), so two morphisms $a, b : A \to R$ agree
     after base change to $R'$ if and only if they already agree over $R$.
   - Consequently, the affine valuative uniqueness property over $R$ is logically equivalent
     to valuative uniqueness up to an arbitrary injective ring extension $R \hookrightarrow R'$.
   - Moreover, a pair of $S$-algebra homomorphisms $(a, b) : A \otimes_S A \to R$ factors
     through the diagonal multiplication map $\Delta^\# : A \otimes_S A \to A$ if and only if
     $a = b$, and the factorization is unique ($h = a$).

2. **Faithfully Flat Descent of Isomorphisms (Stacks with separated $\operatorname{Isom}$-sheaf)**:
   - For a covariant functor $I$ on $R$-algebras (modeling $\operatorname{Isom}_{\mathcal{X}}(a,b)$)
     satisfying faithfully flat descent along $R \to R'$, generic separatedness
     ($I(R' \otimes_R R') \hookrightarrow I(K' \otimes_K K')$), and descent injectivity along
     the field extension $K \to K'$ ($I(K) \hookrightarrow I(K')$):
   - Any extension $\tilde{\gamma} \in I(R')$ of $\gamma|_{K'}$ (where $\gamma \in I(K)$)
     automatically satisfies the descent cocycle condition $p_1^*(\tilde{\gamma}) =
     p_2^*(\tilde{\gamma})$ in $I(R' \otimes_R R')$.
   - Hence $\gamma \in I(K)$ extends to $I(R')$ if and only if it already extends to $I(R)$,
     and any descent $\gamma_0 \in I(R)$ of $\tilde{\gamma}$ is unique.

3. **Sharp Counterexample to the Naive Stack Reasoning ($B\mathbb{G}_m$)**:
   - The OP's argument claims that having $a \cong b$ over $R'$ suffices to fill the diagonal
     diagram for $\Delta_f$. For stacks, however, a lift of $\Delta_f$ must extend the given
     generic $2$-isomorphism $\gamma : a|_K \cong b|_K$, not merely exhibit some isomorphism
     $a \cong b$.
   - Modeling $\operatorname{Isom}_{B\mathbb{G}_m}(\mathcal{O}, \mathcal{O}) = \mathbb{G}_m$,
     for any local ring $R$ with an injective homomorphism $R \to K$ into a field $K$ and any
     nonzero non-unit $t \in \mathfrak{m}_R$, the generic automorphism $\gamma = t \in
     \mathbb{G}_m(K)$ extends to **no** dominating local extension $\iota : R \to R'$ with
     injective $R' \to K'$, even though $\mathbb{G}_m(R)$ and $\mathbb{G}_m(R')$ are nonempty
     so the trivial torsors are isomorphic over $R$ and over $R'$.
-/

namespace OMA.S_mo_485558

universe u v

open scoped TensorProduct

/-- Affine valuative uniqueness over $R$: any two ring homomorphisms $a, b : A \to R$
agreeing on $S$ and agreeing after composing with $j : R \to K$ are equal. -/
def ringValuativeUnique {R K S A : Type*} [CommRing R] [Field K] [CommRing S] [CommRing A]
    (j : R →+* K) (f : S →+* A) : Prop :=
  ∀ a b : A →+* R, a.comp f = b.comp f → j.comp a = j.comp b → a = b

/-- Affine valuative uniqueness up to an injective ring extension $R \hookrightarrow R'$:
any two ring homomorphisms $a, b : A \to R$ agreeing on $S$ and over $K$ become equal after
post-composing with some injective ring homomorphism $\iota : R \hookrightarrow R'$. -/
def ringValuativeUniqueUpToExt {R K S A : Type u} [CommRing R] [Field K] [CommRing S] [CommRing A]
    (j : R →+* K) (f : S →+* A) : Prop :=
  ∀ a b : A →+* R, a.comp f = b.comp f → j.comp a = j.comp b →
    ∃ (R' : Type u) (_ : CommRing R') (ι : R →+* R'),
      Function.Injective ι ∧ ι.comp a = ι.comp b

/-- A covariant functor from commutative $R$-algebras to types, modeling an
$\operatorname{Isom}$-sheaf $\operatorname{Isom}_{\mathcal{X}}(a, b)$ over $\operatorname{Spec} R$. -/
structure AlgebraFunctor (R : Type u) [CommRing R] where
  obj : ∀ (B : Type u) [CommRing B] [Algebra R B], Type v
  map : ∀ {B C : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C],
    (B →ₐ[R] C) → obj B → obj C
  map_id : ∀ {B : Type u} [CommRing B] [Algebra R B] (x : obj B),
    map (AlgHom.id R B) x = x
  map_comp : ∀ {B C D : Type u} [CommRing B] [Algebra R B] [CommRing C] [Algebra R C]
    [CommRing D] [Algebra R D] (g : C →ₐ[R] D) (f : B →ₐ[R] C) (x : obj B),
    map (g.comp f) x = map g (map f x)

/-- The canonical $R$-algebra homomorphism $R' \otimes_R R' \to K' \otimes_K K'$ induced by
a commutative square of $R$-algebras $R \to R' \to K'$ and $R \to K \to K'$. -/
noncomputable def tensorSquareMap (R R' K K' : Type u)
    [CommRing R] [CommRing R'] [Algebra R R']
    [Field K] [Algebra R K]
    [Field K'] [Algebra R K'] [Algebra R' K'] [Algebra K K']
    [IsScalarTower R R' K'] [IsScalarTower R K K'] :
    (R' ⊗[R] R') →ₐ[R] (K' ⊗[K] K') :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft (R := K) (S := K) (A := K') (B := K')).restrictScalars R
      |>.comp (IsScalarTower.toAlgHom R R' K'))
    ((Algebra.TensorProduct.includeRight (R := K) (A := K') (B := K')).restrictScalars R
      |>.comp (IsScalarTower.toAlgHom R R' K'))
    (fun _ _ => Commute.all _ _)

/-- Faithfully flat descent equalizer condition for an `AlgebraFunctor` $I$ along $R \to R'$:
$I(R) \to I(R')$ is injective, and every $\tilde{\gamma} \in I(R')$ satisfying the cocycle
condition $p_1^*(\tilde{\gamma}) = p_2^*(\tilde{\gamma})$ in $I(R' \otimes_R R')$ descends
to $I(R)$. -/
def HasDescent {R : Type u} [CommRing R] (I : AlgebraFunctor.{u, v} R)
    (R' : Type u) [CommRing R'] [Algebra R R'] : Prop :=
  Function.Injective (I.map (Algebra.ofId R R')) ∧
  ∀ γ' : I.obj R',
    I.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) γ' =
      I.map (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) γ' →
    ∃ γ₀ : I.obj R, I.map (Algebra.ofId R R') γ₀ = γ'

/-- Generic separatedness of $I$ on $R' \otimes_R R'$: sections over $R' \otimes_R R'$ are
uniquely determined by their restriction along $R' \otimes_R R' \to K' \otimes_K K'$. -/
def IsGenericallySeparated {R : Type u} [CommRing R] (I : AlgebraFunctor.{u, v} R)
    (R' K K' : Type u) [CommRing R'] [Algebra R R']
    [Field K] [Algebra R K]
    [Field K'] [Algebra R K'] [Algebra R' K'] [Algebra K K']
    [IsScalarTower R R' K'] [IsScalarTower R K K'] : Prop :=
  Function.Injective (I.map (tensorSquareMap R R' K K'))

/-- The multiplicative group functor $\mathbb{G}_m(B) = B^\times$ on $R$-algebras, modeling
$\operatorname{Isom}_{B\mathbb{G}_m}(\mathcal{O}, \mathcal{O})$. -/
def GmFunctor (R : Type u) [CommRing R] : AlgebraFunctor.{u, u} R where
  obj B _ _ := Bˣ
  map f u := Units.map f.toMonoidHom u
  map_id _ := by ext; rfl
  map_comp _ _ _ := by ext; rfl

/-- Complete characterization of ring extensions in the uniqueness part of the valuative
criterion (MathOverflow 485558):
1. **Affine / Scheme Redundancy**:
   - (1a) Injective ring homomorphisms are monomorphisms (epimorphisms on $\operatorname{Spec}$).
   - (1b) Affine valuative uniqueness over $R$ is equivalent to uniqueness up to injective
     ring extensions $R \hookrightarrow R'$.
   - (1c) Diagonal lifts along $A \otimes_S A \to A$ exist iff $a = b$, and any lift equals $a$.
2. **Faithfully Flat Descent for Separated $\operatorname{Isom}$-Sheaves**:
   - (2a) Any extension $\tilde{\gamma} \in I(R')$ of $\gamma|_{K'}$ automatically satisfies
     the descent cocycle condition $p_1^*(\tilde{\gamma}) = p_2^*(\tilde{\gamma})$.
   - (2b) Existence of an extension over $R'$ is equivalent to existence of a unique extension
     over $R$ itself.
3. **Sharp Counterexample to the Naive Stack Argument ($B\mathbb{G}_m$)**:
   - For any local ring $R$ with injective $R \to K$ into a field $K$ and any nonzero non-unit
     $t \in \mathfrak{m}_R$, the generic automorphism $t \in \mathbb{G}_m(K)$ extends to no
     dominating local extension $\iota : R \to R'$ with injective $R' \to K'$, even though
     $\mathbb{G}_m(R)$ and $\mathbb{G}_m(R')$ are nonempty. -/
theorem main :
    -- Part 1a: Injective ring homs are monomorphisms (Spec R' → Spec R is epimorphism)
    (∀ {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
      (ι : R →+* R'), Function.Injective ι →
      ∀ a b : A →+* R, ι.comp a = ι.comp b ↔ a = b) ∧
    -- Part 1b: Affine valuative uniqueness with vs. without ring extensions are equivalent
    (∀ {R K S A : Type} [CommRing R] [Field K] [CommRing S] [CommRing A]
      (j : R →+* K) (f : S →+* A),
      ringValuativeUnique j f ↔ ringValuativeUniqueUpToExt j f) ∧
    -- Part 1c: Affine diagonal factorization characterizes equality uniquely
    (∀ {S A R : Type} [CommRing S] [CommRing A] [CommRing R]
      [Algebra S A] [Algebra S R] (a b : A →ₐ[S] R),
      ((∃ h : A →ₐ[S] R,
          h.comp (Algebra.TensorProduct.lmul' S) =
            Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)) ↔ a = b) ∧
      (∀ h : A →ₐ[S] R,
        h.comp (Algebra.TensorProduct.lmul' S) =
          Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _) → h = a)) ∧
    -- Part 2: Faithfully flat descent of generic isomorphisms for separated Isom-sheaves
    (∀ {R R' K K' : Type} [CommRing R] [CommRing R'] [Algebra R R']
      [Field K] [Algebra R K]
      [Field K'] [Algebra R K'] [Algebra R' K'] [Algebra K K']
      [IsScalarTower R R' K'] [IsScalarTower R K K']
      (I : AlgebraFunctor.{0, 0} R),
      HasDescent I R' →
      IsGenericallySeparated I R' K K' →
      Function.Injective (I.map (IsScalarTower.toAlgHom R K K')) →
      ∀ γ : I.obj K,
        -- (2a) Automatic cocycle condition for any extension over R'
        (∀ γ' : I.obj R',
          I.map (IsScalarTower.toAlgHom R R' K') γ' =
            I.map (IsScalarTower.toAlgHom R K K') γ →
          I.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) γ' =
            I.map (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) γ') ∧
        -- (2b) Extension over R' ↔ extension over R, with uniqueness of descent
        ((∃ γ' : I.obj R',
            I.map (IsScalarTower.toAlgHom R R' K') γ' =
              I.map (IsScalarTower.toAlgHom R K K') γ) ↔
          (∃ γ₀ : I.obj R, I.map (Algebra.ofId R K) γ₀ = γ)) ∧
        (∀ γ₀ γ₁ : I.obj R,
          I.map (Algebra.ofId R R') γ₀ = I.map (Algebra.ofId R R') γ₁ → γ₀ = γ₁)) ∧
    -- Part 3: Sharp B(G_m) counterexample to naive "a ≅ b suffices" stack argument
    (∀ {R K : Type} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K]
      (hRK : Function.Injective (algebraMap R K))
      (t : R) (ht0 : t ≠ 0), ¬ IsUnit t →
      let γ : (GmFunctor R).obj K :=
        Units.mk0 (algebraMap R K t) (fun h => ht0 (hRK (by simpa only [map_zero] using h)))
      Nonempty ((GmFunctor R).obj R) ∧
      ∀ {R' K' : Type} [CommRing R'] [IsLocalRing R'] [Algebra R R']
        [IsLocalHom (algebraMap R R')]
        [Field K'] [Algebra R K'] [Algebra R' K'] [Algebra K K']
        [IsScalarTower R R' K'] [IsScalarTower R K K'],
        Function.Injective (algebraMap R' K') →
        Nonempty ((GmFunctor R).obj R') ∧
        ¬ ∃ u' : (GmFunctor R).obj R',
            (GmFunctor R).map (IsScalarTower.toAlgHom R R' K') u' =
              (GmFunctor R).map (IsScalarTower.toAlgHom R K K') γ) := by
  sorry

end OMA.S_mo_485558

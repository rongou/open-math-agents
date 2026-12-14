import Mathlib.Topology.Constructible
import Mathlib.Topology.NoetherianSpace
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Complex.Basic

/-!
# Grothendieck group of constructible sets

Formalization of MathOverflow 319170:
Let $K_0(X)$ be the Grothendieck group of locally closed subsets of a Noetherian
topological space $X$ modulo the scissors relations $[V] = [V \cap F] + [V \setminus F]$
for closed $F \subseteq X$ (in particular $[Y] = [Z] + [Y \setminus Z]$ for closed
$Z \subseteq Y$). We formalize:

1. Every constructible set $C \subseteq X$ admits a finite disjoint decomposition
   $C = \bigsqcup_{i=1}^m (Y_i \setminus Z_i)$ with $Z_i \subseteq Y_i$ closed, and
   $[C] := \sum_i ([Y_i] - [Z_i]) \in K_0(X)$ is well-defined (independent of the
   decomposition) and finitely additive on disjoint constructible sets.
2. Any scissors-additive invariant $\chi$ on locally closed sets (such as compactly
   supported Euler characteristic $\chi_c$) descends uniquely to a group homomorphism
   $\phi : K_0(X) \to_+ G$. For any scissors-additive extension $\tilde\chi$ on
   constructible sets, $\tilde\chi(C) = \phi([C]) = \sum_i \tilde\chi(Y_i \setminus Z_i)
   = \sum_i (\tilde\chi(Y_i) - \tilde\chi(Z_i))$, and such an extension is unique.
3. Concrete algebraic-geometric witness on the complex affine plane
   $\mathbb{A}^2_{\mathbb{C}} = \mathrm{Spec}(\mathbb{C}[x, y])$:
   $C = D(x) \cup \{\mathfrak{m}_{0,0}\}$ is constructible, is NOT locally closed
   (hence not a locally closed subvariety), satisfies
   $[C] = [\mathbb{A}^2_{\mathbb{C}}] - [V(x)] + [\{\mathfrak{m}_{0,0}\}]$ in
   $K_0(\mathbb{A}^2_{\mathbb{C}})$, and obeys
   $\tilde\chi(C) = \phi([C]) = \tilde\chi(D(x)) + \tilde\chi(\{\mathfrak{m}_{0,0}\})$.
-/

namespace OMA.S_mo_319170

/-- Locally closed subsets of a topological space `X`. -/
abbrev LocallyClosedSet (X : Type*) [TopologicalSpace X] :=
  {V : Set X // IsLocallyClosed V}

/-- Constructible subsets of a topological space `X` (Mathlib `Topology.IsConstructible`). -/
abbrev ConstructibleSet (X : Type*) [TopologicalSpace X] :=
  {C : Set X // Topology.IsConstructible C}

/-- The subgroup of scissors relations `[V] - [V ∩ F] - [V \ F]` in the free abelian group
on locally closed subsets of `X`, where `F` ranges over closed subsets of `X`. -/
def scissorsRel (X : Type*) [TopologicalSpace X] :
    AddSubgroup (FreeAbelianGroup (LocallyClosedSet X)) :=
  AddSubgroup.closure
    {g | ∃ (V : LocallyClosedSet X) (F : Set X) (hF : IsClosed F),
      g = FreeAbelianGroup.of V
        - FreeAbelianGroup.of ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
        - FreeAbelianGroup.of ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩}

/-- The Grothendieck group `K_0(X)` of locally closed subsets of `X` modulo scissors relations. -/
abbrev GrothendieckGroup (X : Type*) [TopologicalSpace X] :=
  FreeAbelianGroup (LocallyClosedSet X) ⧸ scissorsRel X

/-- The canonical class `[V] ∈ K_0(X)` of a locally closed subset `V ⊆ X`. -/
noncomputable def classOf {X : Type*} [TopologicalSpace X] (V : LocallyClosedSet X) :
    GrothendieckGroup X :=
  QuotientAddGroup.mk (FreeAbelianGroup.of V)

/-- The origin maximal ideal `(x, y) = ker(eval 0)` in `PrimeSpectrum (MvPolynomial (Fin 2) ℂ)`. -/
noncomputable def affineOrigin : PrimeSpectrum (MvPolynomial (Fin 2) ℂ) :=
  ⟨RingHom.ker (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ))),
    RingHom.ker_isPrime (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℂ)))⟩

/-- The classic constructible non-locally-closed subset `D(x) ∪ {(0, 0)}` of the complex
affine plane `Spec(ℂ[x, y])`. -/
def puncturedLineUnionOrigin : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) :=
  (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1 ∪
    {affineOrigin}

/-- Main theorem for MathOverflow 319170:
Grothendieck group of constructible sets, well-definedness of `[C] ∈ K_0(X)`,
exact equality `χ_c(C) = φ([C]) = ∑ χ_c(V_i)` for every constructible set and
every finite disjoint locally closed decomposition, uniqueness of the extension,
and the concrete non-locally-closed witness `D(x) ∪ {(0,0)}` in `Spec(ℂ[x, y])`. -/
theorem main :
    -- (1) Existence of a well-defined, finitely additive class map `[C] ∈ K_0(X)` on all
    -- constructible sets of any Noetherian space `X`, agreeing with `∑ ([Y_i] - [Z_i])`
    -- on every finite disjoint locally closed decomposition `C = ⨆ (Y_i \ Z_i)`
    (∀ (X : Type*) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X],
      (∀ C : ConstructibleSet X,
        ∃ (m : ℕ) (Y Z : Fin m → Set X),
          (∀ i, IsClosed (Y i)) ∧ (∀ i, IsClosed (Z i)) ∧ (∀ i, Z i ⊆ Y i) ∧
          Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) ∧
          C.1 = ⋃ i, (Y i \ Z i)) ∧
      ∃! classC : ConstructibleSet X → GrothendieckGroup X,
        (∀ (C : ConstructibleSet X) (m : ℕ) (Y Z : Fin m → Set X)
            (hY : ∀ i, IsClosed (Y i)) (hZ : ∀ i, IsClosed (Z i)),
            (∀ i, Z i ⊆ Y i) →
            Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) →
            C.1 = ⋃ i, (Y i \ Z i) →
            classC C = ∑ i : Fin m,
              (classOf ⟨Y i, (hY i).isLocallyClosed⟩ - classOf ⟨Z i, (hZ i).isLocallyClosed⟩)) ∧
        (∀ V : LocallyClosedSet X,
          ∃ hVc : Topology.IsConstructible V.1, classC ⟨V.1, hVc⟩ = classOf V) ∧
        (∀ C₁ C₂ : ConstructibleSet X, Disjoint C₁.1 C₂.1 →
          classC ⟨C₁.1 ∪ C₂.1, C₁.2.union C₂.2⟩ = classC C₁ + classC C₂)) ∧
    -- (2) Universal property of `K_0(X)` and direct answer `χ_c(C) = φ([C]) = ∑ χ_c(V_i)`:
    -- every scissors-additive invariant on locally closed sets descends uniquely to
    -- `φ : K_0(X) →+ G`, extends uniquely to a scissors-additive invariant on constructible
    -- sets, and agrees with `φ([C]) = ∑ χ(Y_i \ Z_i) = ∑ (χ(Y_i) - χ(Z_i))`
    (∀ (X : Type*) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X]
       (G : Type*) [AddCommGroup G]
       (χ : LocallyClosedSet X → G),
      (∀ (V : LocallyClosedSet X) (F : Set X) (hF : IsClosed F),
        χ V = χ ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
            + χ ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩) →
      (∃! φ : GrothendieckGroup X →+ G, ∀ V : LocallyClosedSet X, φ (classOf V) = χ V) ∧
      (∀ (φ : GrothendieckGroup X →+ G), (∀ V : LocallyClosedSet X, φ (classOf V) = χ V) →
        ∃! χ_ext : ConstructibleSet X → G,
          (∀ (V : LocallyClosedSet X) (hVc : Topology.IsConstructible V.1),
            χ_ext ⟨V.1, hVc⟩ = χ V) ∧
          (∀ (C : ConstructibleSet X) (F : Set X) (hF : IsClosed F),
            ∃ (hCF : Topology.IsConstructible (C.1 ∩ F))
              (hCdF : Topology.IsConstructible (C.1 \ F)),
              χ_ext C = χ_ext ⟨C.1 ∩ F, hCF⟩ + χ_ext ⟨C.1 \ F, hCdF⟩) ∧
          (∀ (C : ConstructibleSet X) (m : ℕ) (Y Z : Fin m → Set X)
              (hY : ∀ i, IsClosed (Y i)) (hZ : ∀ i, IsClosed (Z i)),
              (∀ i, Z i ⊆ Y i) →
              Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun i => Y i \ Z i) →
              C.1 = ⋃ i, (Y i \ Z i) →
              χ_ext C =
                ∑ i : Fin m, χ ⟨Y i \ Z i, (hY i).isLocallyClosed.inter
                  (hZ i).isOpen_compl.isLocallyClosed⟩ ∧
              χ_ext C =
                φ (∑ i : Fin m,
                  (classOf ⟨Y i, (hY i).isLocallyClosed⟩
                    - classOf ⟨Z i, (hZ i).isLocallyClosed⟩))))) ∧
    -- (3) Concrete algebraic-geometric witness on `A^2_ℂ = Spec(ℂ[x, y])`:
    -- `C = D(x) ∪ {(0, 0)}` is constructible, NOT locally closed, and for every
    -- scissors-additive `ℤ`-valued Euler characteristic `χ` (with induced `φ : K_0 →+ ℤ`),
    -- `χ_ext(C) = φ([A^2] - [V(x)] + [{0}]) = χ(D(x)) + χ({0})`
    (Topology.IsConstructible puncturedLineUnionOrigin ∧
     ¬ IsLocallyClosed puncturedLineUnionOrigin ∧
     ∀ (χ : LocallyClosedSet (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) → ℤ),
       (∀ (V : LocallyClosedSet (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)))
          (F : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ))) (hF : IsClosed F),
         χ V = χ ⟨V.1 ∩ F, V.2.inter hF.isLocallyClosed⟩
             + χ ⟨V.1 \ F, V.2.inter hF.isOpen_compl.isLocallyClosed⟩) →
       ∃ (φ : GrothendieckGroup (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) →+ ℤ)
         (hD : IsLocallyClosed
           (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1)
         (hV : IsLocallyClosed (PrimeSpectrum.zeroLocus
           ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ))))
         (hO : IsLocallyClosed ({affineOrigin} : Set (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)))),
         (∀ V, φ (classOf V) = χ V) ∧
         φ (classOf ⟨Set.univ, isOpen_univ.isLocallyClosed⟩
            - classOf ⟨PrimeSpectrum.zeroLocus
                ({MvPolynomial.X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℂ)), hV⟩
            + classOf ⟨{affineOrigin}, hO⟩) =
           χ ⟨(PrimeSpectrum.basicOpen
             (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℂ)).1, hD⟩ +
           χ ⟨{affineOrigin}, hO⟩) := by
  sorry

end OMA.S_mo_319170

import OMAStatements.S_mo_99144
import Mathlib.Topology.JacobsonSpace

/-!
# Special-case reduction of MO 99144: homogeneous vs. non-homogeneous smooth rational threefolds

-- Credit: @bigdegenenergy

Gromov (1989) observed that uniform rationality holds for homogeneous rational varieties, while
leaving uniform rationality of general smooth rational complex threefolds open (see also
Bogomolov–Böhning 2014). We split MO 99144 at the level of closed points into:
- `H1`: smooth rational complex threefolds whose `ℂ`-automorphism group acts transitively on
  `closedPoints X` (covering `ℙ³`, smooth quadrics `Q³`, flag threefolds `SL₃/B`, `ℙ² × ℙ¹`,
  `(ℙ¹)³`, `𝔸³`, `SL₂`, etc.);
- `H2`: the complementary open remainder of smooth rational complex threefolds whose
  `ℂ`-automorphism group does not act transitively on `closedPoints X`.

To deduce the full scheme-theoretic statement (quantifying over all points `x : X`, not only
closed points) from `H1` and `H2`, we prove that any smooth scheme `X` over `Spec ℂ` is a
Jacobson space, so `closure {x}` contains a closed point `y ∈ closedPoints X`, and any open
`𝔸³_ℂ`-chart containing `y` automatically contains `x`.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.R_mo_99144_R1

lemma exists_closedPoint_mem_closure_of_smooth
    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℂ)) (hf : Smooth f) (x : X) :
    ∃ y ∈ closedPoints X, y ∈ closure ({x} : Set X) := by
  have : Smooth f := hf
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hne : (closure ({x} : Set X)).Nonempty :=
    ⟨x, subset_closure (Set.mem_singleton x)⟩
  obtain ⟨y, hy_cl, hy_cp⟩ :=
    nonempty_inter_closedPoints hne isClosed_closure.isLocallyClosed
  exact ⟨y, hy_cp, hy_cl⟩

lemma mem_range_of_mem_closure
    {U X : Scheme.{0}} (i : U ⟶ X) (hi : IsOpenImmersion i) {x y : X}
    (hy_cl : y ∈ closure ({x} : Set X)) (hy_range : y ∈ Set.range i) :
    x ∈ Set.range i := by
  obtain ⟨_, hx_range, rfl⟩ :=
    mem_closure_iff.mp hy_cl (Set.range i) hi.base_open.isOpen_range hy_range
  exact hx_range

/-- Special case (Gromov): uniform rationality at closed points for smooth rational complex
threefolds whose `ℂ`-automorphism group acts transitively on closed points. -/
def H1 : Prop :=
  let S := Spec (CommRingCat.of ℂ)
  ∀ (X : Scheme) (f : X ⟶ S),
    IsIntegral X → IsSeparated f → Smooth f → QuasiCompact f →
    (∀ y₁ ∈ closedPoints X, ∀ y₂ ∈ closedPoints X,
      ∃ φ : X ≅ X, φ.hom ≫ f = f ∧ φ.hom y₁ = y₂) →
    (∃ (U : Scheme) (i : U ⟶ X) (j : U ⟶ AffineSpace (Fin 3) S),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
      i ≫ f = j ≫ (AffineSpace (Fin 3) S ↘ S)) →
    ∀ y ∈ closedPoints X,
      ∃ (U : Scheme) (i : U ⟶ X) (j : U ⟶ AffineSpace (Fin 3) S),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ y ∈ Set.range i ∧
        i ≫ f = j ≫ (AffineSpace (Fin 3) S ↘ S)

/-- Open remainder: uniform rationality at closed points for smooth rational complex threefolds
whose `ℂ`-automorphism group does not act transitively on closed points. -/
def H2 : Prop :=
  let S := Spec (CommRingCat.of ℂ)
  ∀ (X : Scheme) (f : X ⟶ S),
    IsIntegral X → IsSeparated f → Smooth f → QuasiCompact f →
    ¬ (∀ y₁ ∈ closedPoints X, ∀ y₂ ∈ closedPoints X,
      ∃ φ : X ≅ X, φ.hom ≫ f = f ∧ φ.hom y₁ = y₂) →
    (∃ (U : Scheme) (i : U ⟶ X) (j : U ⟶ AffineSpace (Fin 3) S),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
      i ≫ f = j ≫ (AffineSpace (Fin 3) S ↘ S)) →
    ∀ y ∈ closedPoints X,
      ∃ (U : Scheme) (i : U ⟶ X) (j : U ⟶ AffineSpace (Fin 3) S),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ y ∈ Set.range i ∧
        i ≫ f = j ≫ (AffineSpace (Fin 3) S ↘ S)

theorem main : H1 → H2 → type_of% @OMA.S_mo_99144.main := by
  intro h1 h2 S X f hInt hSep hSmooth hQC hRat x
  obtain ⟨y, hy_cp, hy_cl⟩ := exists_closedPoint_mem_closure_of_smooth X f hSmooth x
  by_cases hAut : ∀ y₁ ∈ closedPoints X, ∀ y₂ ∈ closedPoints X,
      ∃ φ : X ≅ X, φ.hom ≫ f = f ∧ φ.hom y₁ = y₂
  · obtain ⟨U, i, j, hi, hj, hy_range, hcomm⟩ :=
      h1 X f hInt hSep hSmooth hQC hAut hRat y hy_cp
    exact ⟨U, i, j, hi, hj, mem_range_of_mem_closure i hi hy_cl hy_range, hcomm⟩
  · obtain ⟨U, i, j, hi, hj, hy_range, hcomm⟩ :=
      h2 X f hInt hSep hSmooth hQC hAut hRat y hy_cp
    exact ⟨U, i, j, hi, hj, mem_range_of_mem_closure i hi hy_cl hy_range, hcomm⟩

end OMA.R_mo_99144_R1

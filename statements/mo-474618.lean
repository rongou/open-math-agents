import Mathlib

/-!
# Sheaf cohomology of non-paracompact manifolds (e.g. the long line)

Source: https://mathoverflow.net/questions/474618, asked by Z. M.
Credit: @evnsnclr

The first question asks whether all positive-degree sheaf cohomology groups of
the sheaf of continuous real-valued functions vanish on every non-paracompact
Hausdorff manifold.

The first question specifies non-paracompact Hausdorff manifolds and continuous
real-valued functions. We use the convention of a finite-dimensional topological
manifold without boundary, consistent with the long line example. Charts are
modelled on Euclidean space of an arbitrary finite dimension. The coefficients
are an abelian sheaf on the site of open subsets, with pointwise addition and
restriction. The universe lift of the real numbers preserves their topology and
addition. Higher cohomology means degree strictly greater than zero, and a
cohomology group vanishes when its underlying type is a subsingleton.

Not stated here: The cohomological dimension and local-system questions are
separate parts. The request for references and the fallback request for a
long-line calculation are outside the selected general vanishing question.

As a finite control, for each ordered two-open cover of a discrete space of
size zero through four, we checked that overlap sections taking values in
{-1, 0, 1} are recovered by the restriction difference from a zero extension
on the first open and the zero section on the second (781 cases). Lean checked
that finite spaces are paracompact. It also checked that the sections are the
continuous maps on each open, that the restriction evaluates by inclusion,
and that degree zero is additively equivalent to the sections on the whole space.
-/

namespace OMA.S_mo_474618

open CategoryTheory TopologicalSpace

universe u

/-- Continuous real-valued functions, with pointwise addition and restriction. -/
def continuousRealSheaf (X : TopCat.{u}) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := by
  let R := TopCommRingCat.of (ULift.{u} ℝ)
  let F : X.Presheaf AddCommGrpCat.{u} :=
    X.presheafToTopCommRing R ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  refine ⟨F, (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) F).2 ?_⟩
  exact (X.sheafToTop (TopCat.of (ULift.{u} ℝ))).2

instance (X : TopCat.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  hasExt_of_enoughInjectives _

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
      ¬ ParacompactSpace M → ∀ q : ℕ, 0 < q →
        Subsingleton ((continuousRealSheaf (TopCat.of M)).H q : Type u) := by
  sorry

end OMA.S_mo_474618

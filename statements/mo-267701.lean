import Mathlib

/-! # MathOverflow 267701: sheaf propagation is open in the zero section

Claim formalized: if `(x, 0)` is not in `SS(F)`, then `F` propagates at `(y, 0)` for all `y`
near `x`.

Reading taken, following the definitions in the question literally:
* `X` is a smooth, Hausdorff, second countable, boundaryless manifold of dimension `n`;
  `F` is a sheaf of abelian groups on `X`.
* `H^j(U, F)` is sheaf cohomology, written as `Ext^j` from the sheafified free abelian
  presheaf on the open set `U` to `F`.
* `F` propagates at `(x, p)` if for every `C^1` function `φ` on an open neighbourhood `W` of `x`
  with `φ x = 0` and `dφ(x) = p`, and every `j`, the restriction map from the colimit of
  `H^j(U, F)` to the colimit of `H^j(U ∩ {φ < 0}, F)` (over open neighbourhoods `U` of `x`)
  is bijective. The neighbourhoods are taken inside `W` (a cofinal family). Bijectivity of the
  map of filtered colimits is spelled out on representatives.
* `U ∩ {φ < 0}` is written as `U` intersected with the interior of `{φ < 0}`. This is the set
  itself when `U ≤ W`, because `φ` is continuous on `W`.
* `SS(F)` is the closure, in the total space of the cotangent bundle, of the set of `(x, p)`
  at which propagation fails, exactly as the question defines it.
-/

namespace OMA.S_mo_267701

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff Topology

instance hasExtSheaf (X : Type) [TopologicalSpace X] :
    HasExt.{1} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) := by
  first
    | exact HasExt.standard _
    | exact HasExt.standard

instance trivialFiberTopologicalAddGroup (X : Type) (x : X) :
    IsTopologicalAddGroup (Bundle.Trivial X ℝ x) := by
  first
    | infer_instance
    | exact inferInstanceAs (IsTopologicalAddGroup ℝ)

instance trivialFiberContinuousSMul (X : Type) (x : X) :
    ContinuousSMul ℝ (Bundle.Trivial X ℝ x) := by
  first
    | infer_instance
    | exact inferInstanceAs (ContinuousSMul ℝ ℝ)

noncomputable def freeSheaf (X : Type) [TopologicalSpace X] :
    Opens X ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}

/-- The cohomology group `H^j(U, F)`. -/
abbrev Cohom {X : Type} [TopologicalSpace X]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (U : Opens X) (j : ℕ) :
    Type 1 :=
  Abelian.Ext ((freeSheaf X).obj U) F j

/-- Restriction of cohomology classes from `U` to a smaller open `V`. -/
noncomputable def res {X : Type} [TopologicalSpace X]
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} {j : ℕ} {U V : Opens X}
    (h : V ≤ U) (a : Cohom F U j) : Cohom F V j :=
  (Abelian.Ext.mk₀ ((freeSheaf X).map (homOfLE h))).comp a (zero_add j)

/-- The open set `U ∩ {φ < 0}`. -/
abbrev belowPart {X : Type} [TopologicalSpace X] (φ : X → ℝ) (U : Opens X) : Opens X :=
  U ⊓ (⟨interior {z | φ z < 0}, isOpen_interior⟩ : Opens X)

/-- The total space of the cotangent bundle. -/
abbrev TStar (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] : Type :=
  Bundle.TotalSpace (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (fun x : X => TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial X ℝ x)

/-- `F` propagates at the point `x` in the codirection `p`. -/
def Propagates (n : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (x : X)
    (p : TangentSpace (𝓡 n) x →L[ℝ] Bundle.Trivial X ℝ x) : Prop :=
  ∀ (W : Opens X) (φ : X → ℝ), x ∈ W → ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 φ (W : Set X) →
    φ x = 0 →
    (∀ v : TangentSpace (𝓡 n) x,
      (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) φ x v) = (show ℝ from p v)) →
    ∀ (j : ℕ) (U : Opens X), x ∈ U → U ≤ W →
      (∀ b : Cohom F (belowPart φ U) j,
        ∃ V : Opens X, x ∈ V ∧ ∃ h : V ≤ U, ∃ a : Cohom F V j,
          res (show belowPart φ V ≤ V from inf_le_left) a =
            res (show belowPart φ V ≤ belowPart φ U from inf_le_inf h le_rfl) b) ∧
      (∀ a : Cohom F U j,
        (∃ V : Opens X, x ∈ V ∧ ∃ h : V ≤ U,
          res (show belowPart φ V ≤ U from le_trans inf_le_left h) a = 0) →
        ∃ V : Opens X, x ∈ V ∧ ∃ h : V ≤ U, res h a = 0)

/-- The micro-support: closure of the set of covectors at which propagation fails. -/
def microSupport (n : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) : Set (TStar n X) :=
  closure {q : TStar n X | ¬ Propagates n F q.proj q.snd}

theorem main : ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) (x : X),
    (⟨x, 0⟩ : TStar n X) ∉ microSupport n F →
    ∀ᶠ y in 𝓝 x, Propagates n F y 0 := by
  sorry

end OMA.S_mo_267701

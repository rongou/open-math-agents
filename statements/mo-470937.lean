import Mathlib

/-!
# Hodge numbers of a complement

Source: https://mathoverflow.net/questions/470937, asked by cll.
Credit: @evnsnclr

For a closed analytic subvariety of complex codimension d in a smooth compact complex
variety, does restriction on the sheaf cohomology of holomorphic j-forms give an
isomorphism in degree i whenever i + j ≤ 2d − 2?

The opening sentence describes a smooth compact complex variety and an analytic
subvariety. We use a compact Hausdorff complex manifold and a closed analytic
subset with its reduced structure. Its dimension is the maximum of the Krull
dimensions of its local rings, so d is the ambient dimension minus that maximum.
Here d is finite, as in the displayed bound in the question. The edit explicitly
discusses d ≥ 2 after dismissing d = 1, so we use d ≥ 2. The displayed map
with coefficients in Ωʲ uses analytic sheaf cohomology, with i the cohomological
degree and j the form degree. We compute both groups on the opens site of X,
using X and its open complement as the two objects.

Not stated here: The question also asks about an unspecified alternative range.
The ordinary cohomology comparison and the extension of global holomorphic
forms in the edit serve as context.

Controls: Enumerating the codimension-two range includes (i,j) = (1,0).
For the point at infinity in each factor of the product of two Riemann spheres,
the product of affine coordinates on the overlap of the two opens covering its
complement gives a Mayer–Vietoris class. In reciprocal coordinates z,w near the
point, its representative is 1/(zw). Numerical quadrature with 64 samples on
each circle of radius 0.1 gave a normalized double contour integral of 1 for
this representative and 0 to floating-point precision for w/z − z/w, a
difference of sections on the two opens. Cauchy's theorem gives zero for every
such difference. A class extending across the point would be locally zero
around it, by local surjectivity of epimorphisms of sheaves.
-/

namespace OMA.S_mo_470937

open CategoryTheory Opposite Filter TopologicalSpace
open scoped Manifold ContDiff Topology

abbrev Model (n : ℕ) := Fin n → ℂ

variable {n : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Model n) X]

/-- The reduced local ring, realized by restricting ambient holomorphic germs to the subset. -/
def analyticLocalRing (S : Set (Model n)) (z : Model n) :
    Subring (Germ (𝓝[S] z) ℂ) where
  carrier := {g | ∃ f : Model n → ℂ, AnalyticAt ℂ f z ∧ ↑f = g}
  zero_mem' := ⟨0, analyticAt_const, rfl⟩
  one_mem' := ⟨1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

def IsAnalyticSubset (Y : Set X) : Prop :=
  IsClosed Y ∧ ∀ x ∈ Y,
    let e := chartAt (Model n) x
    ∃ (V : Set (Model n)) (k : ℕ) (f : Fin k → Model n → ℂ),
      IsOpen V ∧ e x ∈ V ∧ V ⊆ e.target ∧
        (∀ a, AnalyticOnNhd ℂ (f a) V) ∧
        ∀ z ∈ V, e.symm z ∈ Y ↔ ∀ a, f a z = 0

noncomputable def localDimension (Y : Set X) (x : X) : WithBot (WithTop ℕ) :=
  let e := chartAt (Model n) x
  ringKrullDim (analyticLocalRing (e '' (Y ∩ e.source)) (e x))

def HasCodimension (Y : Set X) (d : ℕ) : Prop :=
  d ≤ n ∧
    (∀ x ∈ Y, localDimension (n := n) Y x ≤ ((n - d : ℕ) : WithBot (WithTop ℕ))) ∧
    ∃ x ∈ Y, localDimension (n := n) Y x = ((n - d : ℕ) : WithBot (WithTop ℕ))

abbrev Form (n j : ℕ) := (Model n) [⋀^Fin j]→L[ℂ] ℂ

noncomputable def formInChart (j : ℕ) (x y : X) :
    Form n j →L[ℂ] Form n j :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM
    (mfderiv 𝓘(ℂ, Model n) 𝓘(ℂ, Model n)
      (chartAt (Model n) x).symm (chartAt (Model n) x y))

def HolomorphicForm (j : ℕ) {U : Opens X} (s : U → Form n j) : Prop :=
  ∀ x : U, ∃ (V : Opens X) (_hx : x.1 ∈ V) (hVU : V ≤ U)
      (g : Model n → Form n j),
    (V : Set X) ⊆ (chartAt (Model n) x.1).source ∧
    AnalyticAt ℂ g (chartAt (Model n) x.1 x.1) ∧
    ∀ y : V, g (chartAt (Model n) x.1 y.1) =
      formInChart j x.1 y.1 (s ⟨y.1, hVU y.2⟩)

def holomorphicFormPredicate (j : ℕ) :
    TopCat.LocalPredicate (fun _ : TopCat.of X ↦ Form n j) where
  pred := HolomorphicForm j
  res := by
    intro U W i s hs x
    obtain ⟨V, hx, hVW, g, hchart, hg, heq⟩ := hs ⟨x.1, i.le x.2⟩
    refine ⟨V ⊓ U, ⟨hx, x.2⟩, inf_le_right, g, ?_, hg, ?_⟩
    · exact fun _ hy ↦ hchart hy.1
    · exact fun y ↦ heq ⟨y.1, y.2.1⟩
  locality := by
    intro W s hs x
    obtain ⟨U, hx, i, hU⟩ := hs x
    obtain ⟨V, hxV, hVU, g, hchart, hg, heq⟩ := hU ⟨x.1, hx⟩
    exact ⟨V, hxV, hVU.trans i.le, g, hchart, hg, heq⟩

def holomorphicFormSections (j : ℕ) (U : Opens X) :
    AddSubgroup (U → Form n j) where
  carrier := {s | HolomorphicForm j s}
  zero_mem' := by
    intro x
    let V : Opens X := ⟨(chartAt (Model n) x.1).source, (chartAt (Model n) x.1).open_source⟩
    refine ⟨V ⊓ U, ⟨mem_chart_source (Model n) x.1, x.2⟩, inf_le_right,
      0, fun _ hy ↦ hy.1, analyticAt_const, ?_⟩
    intro y
    simp
  add_mem' := by
    intro s t hs ht x
    obtain ⟨V, hxV, hVU, f, hV, hf, hf_eq⟩ := hs x
    obtain ⟨W, hxW, hWU, g, hW, hg, hg_eq⟩ := ht x
    refine ⟨V ⊓ W, ⟨hxV, hxW⟩, inf_le_left.trans hVU,
      f + g, fun _ hy ↦ hV hy.1, hf.add hg, ?_⟩
    intro y
    simpa only [Pi.add_apply, map_add] using
      congrArg₂ (· + ·) (hf_eq ⟨y.1, y.2.1⟩) (hg_eq ⟨y.1, y.2.2⟩)
  neg_mem' := by
    intro s hs x
    obtain ⟨V, hx, hVU, f, hV, hf, heq⟩ := hs x
    refine ⟨V, hx, hVU, -f, hV, hf.neg, ?_⟩
    intro y
    simpa only [Pi.neg_apply, map_neg] using congrArg Neg.neg (heq y)

noncomputable def holomorphicFormPresheaf (j : ℕ) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of X) where
  obj U := AddCommGrpCat.of (holomorphicFormSections j U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun := fun s ↦
        (TopCat.subpresheafToTypes (holomorphicFormPredicate (n := n) j).toPrelocalPredicate).map i s
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  map_id := fun _ ↦ rfl
  map_comp := fun _ _ ↦ rfl

noncomputable def holomorphicForms (j : ℕ) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of X) where
  obj := holomorphicFormPresheaf j
  property := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)]
    exact (TopCat.subsheafToTypes (holomorphicFormPredicate (n := n) j)).property

instance : HasExt.{1} (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) :=
  hasExt_of_enoughInjectives _

noncomputable def hodgeRestriction (i j : ℕ) (U : Opens X) :
    (holomorphicForms (n := n) j).H' i (⊤ : Opens X) ⟶ (holomorphicForms (n := n) j).H' i U :=
  ((holomorphicForms (n := n) j).cohomologyPresheaf i).map
    (homOfLE (le_top : U ≤ ⊤)).op

theorem main :
    ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (Model n) X] [IsManifold 𝓘(ℂ, Model n) ω X]
    (Y : Set X) (hY : IsAnalyticSubset (n := n) Y) (d i j : ℕ), 2 ≤ d →
    HasCodimension (n := n) Y d → i + j ≤ 2 * d - 2 →
    Function.Bijective (hodgeRestriction (n := n) i j ⟨Yᶜ, hY.1.isOpen_compl⟩) := by
  sorry

end OMA.S_mo_470937

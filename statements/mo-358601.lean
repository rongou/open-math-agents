import Mathlib

/-!
# Detecting weak equivalence on free loop space homology

Source: https://mathoverflow.net/questions/358601
Asked by Simon Henry.
Credit: @evnsnclr

Does a continuous map of unpointed CW complexes have to be a weak homotopy
equivalence if it induces integral homology isomorphisms on the original
spaces and on their free loop spaces?

The opening sentence specifies unpointed CW complexes. We use Hausdorff
spaces with a CW structure on the whole space, and quantify over every
source basepoint only when testing the positive homotopy groups. The
conclusion also tests the induced map of path components. The two
occurrences of integer coefficients and the notation H_* in the first
paragraph specify ordinary integral singular homology in every
nonnegative degree. The notation X^{S¹} for the free loop space means
continuous maps from the unit circle in ℂ, with the compact-open topology.
The induced map on loops is postcomposition with f. Source and target
are taken in an arbitrary common universe, allowing either to be lifted.
The integer coefficient module is lifted to that universe.

Not stated here: the second paragraph asks about the additional test
using every finite CW complex K. The edit discusses classifying spaces
and wedges of circles as examples of the two questions. This statement
covers the first question named in the title.

Control. For all 60 maps between discrete spaces of sizes zero through
three, checked numerically that the degree-zero homology matrix is
invertible exactly when the map of path components is bijective. Evaluation
identifies the free loop space with the original discrete space.
For the finitary permutation shift in the Arlin–Christensen construction
cited in the question, also compared the shift with conjugation by the
cycle (0 1 … n) on all 873 permutations of {0, …, n − 1} for 1 ≤ n ≤ 6.
-/

namespace OMA.S_mo_358601

open AlgebraicTopology CategoryTheory Topology
open scoped Topology.Homotopy

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def IntegralHomologyEquivalence (f : C(X, Y)) : Prop :=
  ∀ n : ℕ,
    IsIso
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f))

noncomputable def freeLoopMap (f : C(X, Y)) : C(C(Circle, X), C(Circle, Y)) :=
  ⟨f.comp, ContinuousMap.continuous_postcomp f⟩

def pathComponentMap (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (f x))
    (fun {x y} (p : Path x y) => ZerothHomotopy.sound (p.map f.continuous))

def postcomposeBasedLoop (n : ℕ) (x : X) (f : C(X, Y))
    (p : Ω^ (Fin n) X x) : Ω^ (Fin n) Y (f x) :=
  ⟨f.comp p.val, fun t ht => congrArg f (p.property t ht)⟩

def homotopyGroupMap (n : ℕ) (x : X) (f : C(X, Y)) :
    π_ n X x → π_ n Y (f x) :=
  Quotient.map (postcomposeBasedLoop n x f)
    (fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f)

def IsWeakHomotopyEquivalence (f : C(X, Y)) : Prop :=
  Function.Bijective (pathComponentMap f) ∧
    ∀ (x : X) (n : ℕ), Function.Bijective (homotopyGroupMap (n + 1) x f)

theorem main :
    ∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
      [T2Space X] [T2Space Y]
      [CWComplex (Set.univ : Set X)] [CWComplex (Set.univ : Set Y)]
      (f : C(X, Y)),
      IntegralHomologyEquivalence f →
        IntegralHomologyEquivalence (freeLoopMap f) →
          IsWeakHomotopyEquivalence f := by
  sorry

end OMA.S_mo_358601

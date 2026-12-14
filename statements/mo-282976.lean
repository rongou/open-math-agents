import Mathlib

/-!
# $\pi_0$ in arbitrary category of simplicial objects

Source: https://mathoverflow.net/questions/282976
Credit: @pankajarm

What is stated: Q1, case (1), for the algebraic category of R-modules: if f : X -> Y is a
weak equivalence of simplicial R-modules, then the induced map on
pi_0 = coeq(d_0, d_1 : X_1 -> X_0) is an isomorphism (the map g below is the unique map
compatible with f_0 and the coequalizer projections, and it is an isomorphism).
Reading choices: weak equivalences of simplicial modules are the standard (Quillen) ones,
i.e. maps inducing isomorphisms on all homotopy groups, equivalently quasi-isomorphisms of
the alternating face map (Moore) complexes; this is the hypothesis used. pi_0 is the
coequalizer of the two face maps X_1 -> X_0, as in the question (simplicial modules are
fibrant). R is any ring in Type.
Asks left out: case (2) (model category C), other algebraic categories, and Q2 on fiber
sequences.
How it is settled: proved (yes), by identifying the coequalizer with degree-0 homology of the
alternating face map complex, in the proof file.
-/

namespace OMA.S_mo_282976

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

theorem main : ∀ (R : Type) [Ring R] (X Y : SimplicialObject (ModuleCat.{0} R)) (f : X ⟶ Y),
    QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{0} R)).map f) →
    ∃ g : coequalizer (X.δ (0 : Fin 2)) (X.δ (1 : Fin 2)) ⟶
        coequalizer (Y.δ (0 : Fin 2)) (Y.δ (1 : Fin 2)),
      coequalizer.π _ _ ≫ g = f.app (op ⦋0⦌) ≫ coequalizer.π _ _ ∧ IsIso g := by sorry

end OMA.S_mo_282976

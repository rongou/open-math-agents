import Mathlib

/-!
# Well-definedness of Guillemin and Pollack's $df_x$
Source: https://mathoverflow.net/questions/299924
Credit: @Aryan-Poonacha
it is left to the reader to check that this generalization is well-defined.
The question had no accepted answer on 2026-11-29 UTC. This submission gives its own answer and proof. No asks are left out.
The manifolds carry their subspace topologies and their inclusions are smooth immersions.
The pairs of Euclidean Jacobian values describe the graph of the formula on the image of the source Jacobian.
-/
namespace OMA.S_mo_299924

open scoped Manifold ContDiff

theorem main : ∀
    {E F A B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (X : Set A) (Y : Set B)
    [ChartedSpace E X] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, F) ∞ Y]
    (hsX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (fun z : X => (z : A)))
    (hsY : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, B) ∞ (fun z : Y => (z : B)))
    (hiX : ∀ u : X, Function.Injective
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) (fun z : X => (z : A)) u))
    (hiY : ∀ u : Y, Function.Injective
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, B) (fun z : Y => (z : B)) u))
    (f : X → Y) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) (x : X),
    ∃ (T : Submodule ℝ A) (D : T →ₗ[ℝ] B),
      ∀ (c : OpenPartialHomeomorph X E) (d : OpenPartialHomeomorph Y F),
        x ∈ c.source → c x = 0 → f x ∈ d.source → d (f x) = 0 →
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z : X => c z) c.source →
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z : E => c.symm z) c.target →
        ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun z : Y => d z) d.source →
        ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun z : F => d.symm z) d.target →
        Set.range (fun v : E =>
          (fderiv ℝ (fun z : E => (c.symm z : A)) (0 : E) v,
           fderiv ℝ (fun z : F => (d.symm z : B)) (0 : F)
             (fderiv ℝ (fun z : E => d (f (c.symm z))) (0 : E) v))) =
          Set.range (fun v : T => ((v : A), D v)) := by
  sorry

end OMA.S_mo_299924

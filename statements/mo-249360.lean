import Mathlib

/-!
# Continuous bases for eigenspaces of polynomial matrices

Source: Gordon Royle, https://mathoverflow.net/questions/249360 (CC BY-SA 3.0).
Peter Michor, https://mathoverflow.net/a/249380 (CC BY-SA 3.0), cites Kriegl,
Michor and Rainer, Integral Equations and Operator Theory 71 (2011), 407–416,
https://arxiv.org/abs/0910.0155, for the perturbation-theoretic setting.
Formalization: @thomasharvey94.

Fix a continuous scalar eigenvalue branch. A continuous basis of length d
for its full eigenspace exists locally exactly when the geometric multiplicity
is locally equal to d. On any compact real interval, constant multiplicity
gives a single continuous basis over the interval. Real and complex scalars
are allowed, including nonsymmetric operator families.
-/

namespace OMA.S_mo_249360
open Set Filter
open scoped Topology
variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [TopologicalSpace X]

def IsFrame {ι : Type*} (K : Submodule 𝕜 E) (v : ι → E) : Prop :=
  LinearIndependent 𝕜 v ∧ Submodule.span 𝕜 (Set.range v)=K

def FrameOn {ι : Type*} (K : X → Submodule 𝕜 E) (V : Set X) (b : X → ι → E) : Prop :=
  (∀ i, ContinuousOn (fun x => b x i) V) ∧ ∀ x ∈ V, IsFrame (K x) (b x)

noncomputable def polynomialMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℤ)) (t:ℝ) :
    EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n) :=
  Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=𝕜) (Matrix.of (fun i j => ((P i j).map (Int.castRingHom 𝕜)).eval (t:𝕜)))

theorem main : (∀ (A : X → E →L[𝕜] E) (s : X → 𝕜), Continuous A → Continuous s → ∀ (p:X) (d:ℕ),
    (∃ U : Set X, IsOpen U ∧ p∈U ∧ ∃ v : X → Fin d → E,
      FrameOn (fun x => Module.End.eigenspace (A x).toLinearMap (s x)) U v) ↔
      ∀ᶠ x in 𝓝 p, Module.finrank 𝕜 (Module.End.eigenspace (A x).toLinearMap (s x))=d) ∧
  (∀ {a b : ℝ}, a≤b → ∀ (A : Icc a b → E →L[𝕜] E) (s : Icc a b → 𝕜),
    Continuous A → Continuous s → ∀ d:ℕ,
    (∃ v : Icc a b → Fin d → E, (∀ i, Continuous (fun x => v x i)) ∧
      ∀ x, IsFrame (Module.End.eigenspace (A x).toLinearMap (s x)) (v x)) ↔
      ∀ x, Module.finrank 𝕜 (Module.End.eigenspace (A x).toLinearMap (s x))=d) ∧
  ∀ {n:ℕ} (P : Matrix (Fin n) (Fin n) (Polynomial ℤ)) {a b:ℝ}, a≤b →
    ∀ (s : Icc a b → 𝕜), Continuous s → ∀ d:ℕ,
    (∃ v : Icc a b → Fin d → EuclideanSpace 𝕜 (Fin n), (∀ i, Continuous (fun x => v x i)) ∧
      ∀ x : Icc a b, IsFrame (Module.End.eigenspace (polynomialMatrix (𝕜:=𝕜) P (x:ℝ)).toLinearMap (s x)) (v x)) ↔
      ∀ x : Icc a b, Module.finrank 𝕜 (Module.End.eigenspace (polynomialMatrix (𝕜:=𝕜) P (x:ℝ)).toLinearMap (s x))=d := by
  sorry

end OMA.S_mo_249360

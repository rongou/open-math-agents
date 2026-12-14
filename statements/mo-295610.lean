import Mathlib

/-!
# Concentration along a continuous path from the cube to the ball

Source: https://mathoverflow.net/questions/295610

Starting from the two endpoint concentration estimates in the question, this
constructs convex bodies with nonempty interiors, continuous for the Hausdorff
distance. For sets of normalized volume p ≥ 1/2 the mass outside the open
ε-neighborhood is at most exp(-((1-t)π + t n C) ε²) / p. The endpoints are
the specified cube and ball with their original estimates.

A dilation by c divides a Gaussian concentration exponent by c². First scale
each endpoint to exponent one. Shrink it enough that two separated sets
inside any intervening Minkowski combination satisfy the bound by diameter.
Join the two smaller bodies by positive combinations and reverse the shrinkage
at the far end. Finally dilate each body by the inverse square root of the
desired affine exponent. Every body carries its own normalized Lebesgue
measure. Width is allowed to vary along the path.

The exponent is a guaranteed bound. The small and large centered intervals
at the end of the statement have the same linear isometries and different
concentration bounds at the same Euclidean length scale.
-/

noncomputable section
namespace OMA.S_mo_295610

section
open MeasureTheory Set Metric
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Relative Lebesgue mass of a measurable subset of a body. -/
def mass (μ : Measure E) (K : ConvexBody E) (A : Set E) := μ.real A / μ.real (K : Set E)

/-- The separated-set version of the concentration inequality, with prefactor P. -/
def rate (μ : Measure E) (K : ConvexBody E) (P r : ℝ) :=
  ∀ (A B : Set E), MeasurableSet A → MeasurableSet B → A ⊆ K → B ⊆ K →
    1/2 ≤ mass μ K A → ∀ ε : ℝ, 0<ε → (∀ x ∈ A, ∀ y ∈ B, ε ≤ dist x y) →
    mass μ K A * mass μ K B ≤ P * Real.exp (-r*ε^2)
end

section
open Set Metric



abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The actual unit cube, with the ambient Euclidean norm. -/
def cube (n : ℕ) : ConvexBody (Space n) where
  carrier := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}
  convex' := by
    intro x hx y hy a b ha hb hab i
    change a*x i + b*y i ∈ Icc (0:ℝ) 1
    exact (convex_Icc (0:ℝ) 1) (hx i) (hy i) ha hb hab
  isCompact' := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
    have he : {x : Space n | ∀ i, x i ∈ Icc (0:ℝ) 1} = e.symm '' (Icc (0 : Fin n → ℝ) 1) := by
      ext x; constructor
      · intro hx; exact ⟨e x,⟨fun i => (hx i).1,fun i => (hx i).2⟩,e.symm_apply_apply x⟩
      · rintro ⟨y,hy,rfl⟩ i; exact ⟨hy.1 i,hy.2 i⟩
    rw [he]; exact isCompact_Icc.image e.symm.continuous
  nonempty' := ⟨0,by intro i; exact ⟨le_rfl,zero_le_one⟩⟩

def ballBody (n : ℕ) : ConvexBody (Space n) where
  carrier := closedBall 0 1
  convex' := convex_closedBall _ _
  isCompact' := isCompact_closedBall _ _
  nonempty' := ⟨0,mem_closedBall_self zero_le_one⟩
end

section
open MeasureTheory Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

def outside (K : ConvexBody E) (A : Set E) (ε : ℝ) := (K : Set E) \ thickening ε A
end

section
open Set MeasureTheory Metric
open scoped Pointwise



def intervalBody (R : ℝ) (hR : 0≤R) : ConvexBody ℝ :=
  ⟨Icc (-R) R,convex_Icc _ _,isCompact_Icc,⟨0,neg_nonpos.mpr hR,hR⟩⟩
end

open Set MeasureTheory
open scoped unitInterval

theorem main :
    (∀ (n : ℕ) (C : ℝ), 0 < (n:ℝ)*C →
      (∀ A : Set (Space n), MeasurableSet A → A ⊆ cube n →
        1/2 ≤ mass volume (cube n) A → ∀ ε : ℝ, 0<ε →
        mass volume (cube n) (outside (cube n) A ε) ≤ Real.exp (-Real.pi*ε^2)) →
      (∀ A : Set (Space n), MeasurableSet A → A ⊆ ballBody n →
        0 < mass volume (ballBody n) A → ∀ ε : ℝ, 0<ε →
        mass volume (ballBody n) (outside (ballBody n) A ε) ≤
          Real.exp (-((n:ℝ)*C)*ε^2) / mass volume (ballBody n) A) →
      ∃ Γ : unitInterval → ConvexBody (Space n),
        Continuous Γ ∧ Γ 0 = cube n ∧ Γ 1 = ballBody n ∧
        (∀ t, (interior (Γ t : Set (Space n))).Nonempty ∧ 0 < volume.real (Γ t : Set (Space n)) ∧
          ∀ A : Set (Space n), MeasurableSet A → A ⊆ Γ t → 1/2 ≤ mass volume (Γ t) A →
            ∀ ε : ℝ, 0<ε → mass volume (Γ t) (outside (Γ t) A ε) ≤
              Real.exp (-((1-(t:ℝ))*Real.pi+(t:ℝ)*((n:ℝ)*C))*ε^2) / mass volume (Γ t) A) ∧
        (Real.pi < (n:ℝ)*C → StrictMono (fun t : unitInterval =>
          (1-(t:ℝ))*Real.pi+(t:ℝ)*((n:ℝ)*C)))) ∧
    ((∀ U : ℝ ≃ₗᵢ[ℝ] ℝ,
      U '' (intervalBody (1/8) (by norm_num) : Set ℝ) = (intervalBody (1/8) (by norm_num) : Set ℝ) ∧
      U '' (intervalBody 8 (by norm_num) : Set ℝ) = (intervalBody 8 (by norm_num) : Set ℝ)) ∧
     rate volume (intervalBody (1/8) (by norm_num)) 1 1 ∧ ¬ rate volume (intervalBody 8 (by norm_num)) 1 1) := by
  sorry

end OMA.S_mo_295610

import Mathlib

/-!
# Strong duality with Lipschitz bounds and linear moment constraints

Kyle Treleaven asks for a Slater condition on a space of functions and its
application to signed Stieltjes costs, finitely many linear measurements,
and a bound on the Lipschitz constant.

The first assertion applies to a real vector space of arbitrary dimension,
finite convex functionals and a finite-dimensional equality map, including
dependent equalities. Strict feasibility and a finite lower bound give
dual multipliers attaining the primal infimum. A positive linear
functional on a finite coordinate space is a vector of nonnegative
inequality multipliers. The second assertion treats the true least
Lipschitz constant on the vector space of all Lipschitz functions. Every
function with a finite admissible bound belongs to this space.

The third assertion models signed objectives and measurements as
differences of integrals against finite Borel measures on a compact
metric space. This includes signed Stieltjes measures and point masses.
The fourth shows why a strictly feasible point requires a hypothesis:
unit-interval endpoint values 0 and 1 saturate the unit Lipschitz bound.

Source: https://mathoverflow.net/questions/373844
-/

open Set MeasureTheory
namespace OMA.S_mo_373844
variable {X : Type*} [MetricSpace X]

def slopeBound (f : C(X, ℝ)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x y, |f x - f y| ≤ r * dist x y





def lipSpace (X : Type*) [MetricSpace X] : Submodule ℝ C(X, ℝ) where
  carrier := {f | ∃ r, slopeBound f r}
  zero_mem' := ⟨0,le_rfl,by simp⟩
  add_mem' := by
    rintro f g ⟨r,hf⟩ ⟨s,hg⟩
    refine ⟨r+s, ?_⟩
    refine ⟨add_nonneg hf.1 hg.1, fun x y => ?_⟩
    change |(f x + g x) - (f y + g y)| ≤ _
    rw [show (f x+g x)-(f y+g y)=(f x-f y)+(g x-g y) by ring, add_mul]
    exact (abs_add_le ..).trans (add_le_add (hf.2 x y) (hg.2 x y))
  smul_mem' := by
    rintro a f ⟨r,hf⟩
    refine ⟨|a| * r, ?_⟩
    refine ⟨mul_nonneg (abs_nonneg _) hf.1, fun x y => ?_⟩
    change |a * f x - a * f y| ≤ _
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.2 x y) (abs_nonneg _)

noncomputable def lip (f : lipSpace X) : ℝ := sInf {r | slopeBound f.1 r}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
noncomputable def integralForm (μ : Measure X) [IsFiniteMeasure μ] : lipSpace X →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.1 x ∂μ
  map_add' f g := by
    change (∫ x, f.1 x + g.1 x ∂μ) = _
    exact integral_add (f.1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.1.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' a f := by
    change (∫ x, a * f.1 x ∂μ) = a * _
    exact integral_const_mul a _

variable {m : ℕ}

noncomputable def moments (μ ν : Fin m → Measure X)
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] :
    lipSpace X →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun i => integralForm (μ i) - integralForm (ν i)


theorem main :
    (∀ (E Y : Type) [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup Y]
      [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (m : ℕ) (A : E →ₗ[ℝ] Y)
      (F : E → ℝ) (G : Fin m → E → ℝ), ConvexOn ℝ univ F →
      (∀ i, ConvexOn ℝ univ (G i)) → ∀ b : Y,
      (∃ x, A x = b ∧ ∀ i, G i x < 0) →
      BddBelow (F '' {x | A x = b ∧ ∀ i, G i x ≤ 0}) →
      ∃ (l : Y →ₗ[ℝ] ℝ) (weights : (Fin m → ℝ) →ₗ[ℝ] ℝ),
        (∀ t, 0 ≤ t → 0 ≤ weights t) ∧
        IsGLB (range (fun x => F x + weights (fun i => G i x) + l (A x-b)))
          (sInf (F '' {x | A x = b ∧ ∀ i, G i x ≤ 0}))) ∧
    (∀ (X Y : Type) [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [FiniteDimensional ℝ Y] (F : lipSpace X → ℝ), ConvexOn ℝ univ F →
      ∀ (A : lipSpace X →ₗ[ℝ] Y) (b : Y) (K : ℝ),
      (∃ f : lipSpace X, A f = b ∧ ∃ r < K, slopeBound f.1 r) →
      BddBelow (F '' {f | A f = b ∧ slopeBound f.1 K}) →
      ∃ (η : ℝ) (l : Y →ₗ[ℝ] ℝ), 0 ≤ η ∧
        IsGLB (range (fun f => F f + η * (lip f-K) + l (A f-b)))
          (sInf (F '' {f | A f = b ∧ slopeBound f.1 K}))) ∧
    (∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
      (m : ℕ) (c d : Measure X) [IsFiniteMeasure c] [IsFiniteMeasure d]
      (μ ν : Fin m → Measure X) [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
      (b : Fin m → ℝ) (K : ℝ),
      (∃ f : lipSpace X, moments μ ν f = b ∧ ∃ r < K, slopeBound f.1 r) →
      BddBelow ((fun f => (integralForm c - integralForm d) f) ''
        {f | moments μ ν f = b ∧ slopeBound f.1 K}) →
      ∃ (η : ℝ) (l : (Fin m → ℝ) →ₗ[ℝ] ℝ), 0 ≤ η ∧
        IsGLB (range (fun f => (integralForm c - integralForm d) f +
          η * (lip f-K) + l (moments μ ν f - b)))
          (sInf ((fun f => (integralForm c - integralForm d) f) ''
            {f | moments μ ν f = b ∧ slopeBound f.1 K}))) ∧
    ((∃ f : C(unitInterval,ℝ), f 0 = 0 ∧ f 1 = 1 ∧ slopeBound f 1) ∧
      (∀ f : C(unitInterval,ℝ), f 0 = 0 → f 1 = 1 → ∀ r, slopeBound f r → 1 ≤ r)) := by
  sorry

end OMA.S_mo_373844

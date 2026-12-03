import OMAStatements.S_mo_424812
import Mathlib.MeasureTheory.Function.L2Space

-- Reduction mo-424812.R1 of Do Szego Kernel in one variable by fixing another variable in a $C^{\infty}$ bounded domain is Bounded?
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_424812_R1

open OMA.S_mo_424812 MeasureTheory
open scoped ComplexConjugate

private lemma continuousPairing {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (k : Lp ℂ 2 μ) : Continuous (fun v : Lp ℂ 2 μ => ∫ x, v x * conj (k x) ∂μ) := by
  have he : (fun v : Lp ℂ 2 μ => ∫ x, v x * conj (k x) ∂μ) =
      (innerSL ℂ k : Lp ℂ 2 μ → ℂ) := by
    funext v
    rw [innerSL_apply_apply, L2.inner_def]
    congr 1
  rw [he]
  exact (innerSL ℂ k).continuous

private lemma toLpPairing {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) (k : Lp ℂ 2 μ) :
    (∫ x, hf.toLp f x * conj (k x) ∂μ) = ∫ x, f x * conj (k x) ∂μ := by
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- A Hardy-space evaluation vector has an essentially bounded boundary trace. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Ω : Set (Space n), smoothDomain Ω →
    ∀ w ∈ Ω, ∀ v : Lp ℂ 2 (surface Ω), evaluatesAt Ω w v →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂(surface Ω), ‖v x‖ ≤ C

/-- A surface Poisson density for a fixed interior point has mass one.
Here only its L² class, its L¹ norm and its reproduction of the test
functions are needed. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ Ω : Set (Space n), smoothDomain Ω →
    ∀ z ∈ Ω, ∃ d : Lp ℂ 2 (surface Ω),
      Integrable (fun x => ‖d x‖) (surface Ω) ∧
      (∫ x, ‖d x‖ ∂(surface Ω)) ≤ 1 ∧
      ∀ f : Space n → ℂ, testFunction Ω f →
        (∫ x, f x * conj (d x) ∂(surface Ω)) = f z

theorem main : H1 → H2 → type_of% @OMA.S_mo_424812.main := by
  intro hTrace hPoisson n hn Ω hΩ k hk w hw
  obtain ⟨C, hC, hae⟩ := hTrace n hn Ω hΩ w hw (k w) (hk w hw)
  refine ⟨C, ?_⟩
  intro z hz
  obtain ⟨d, hInt, hMass, hReproduces⟩ := hPoisson n hn Ω hΩ z hz
  have heq : (∫ x, k w x * conj (k z x) ∂(surface Ω)) =
      ∫ x, k w x * conj (d x) ∂(surface Ω) := by
    have hclosed : IsClosed {u : Lp ℂ 2 (surface Ω) |
        (∫ x, u x * conj (k z x) ∂(surface Ω)) =
          ∫ x, u x * conj (d x) ∂(surface Ω)} :=
      isClosed_eq (continuousPairing (k z)) (continuousPairing d)
    apply closure_minimal ?_ hclosed (hk w hw).1
    rintro _ ⟨f, htest, hf, rfl⟩
    change (∫ x, hf.toLp f x * conj (k z x) ∂(surface Ω)) =
      ∫ x, hf.toLp f x * conj (d x) ∂(surface Ω)
    rw [toLpPairing hf (k z), toLpPairing hf d, (hk z hz).2 f htest, hReproduces f htest]
  rw [heq]
  have hi : Integrable (fun x => k w x * conj (d x)) (surface Ω) := by
    simpa using (L2.integrable_inner (𝕜 := ℂ) d (k w))
  calc
    ‖∫ x, k w x * conj (d x) ∂(surface Ω)‖ ≤
        ∫ x, ‖k w x * conj (d x)‖ ∂(surface Ω) := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖d x‖ ∂(surface Ω) := by
      apply integral_mono_ae hi.norm (hInt.const_mul C)
      filter_upwards [hae] with x hx
      simpa only [norm_mul, Complex.norm_conj] using
        mul_le_mul_of_nonneg_right hx (norm_nonneg (d x))
    _ = C * (∫ x, ‖d x‖ ∂(surface Ω)) := integral_const_mul C _
    _ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hMass hC

end OMA.R_mo_424812_R1

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Capacity limit for the Poisson problem with a shrinking Dirichlet hole

Source: https://mathoverflow.net/questions/499024
Cross-post: https://math.stackexchange.com/questions/5089312
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The source gives both the mixed boundary value problem and its energy
minimization formulation. We use that variational formulation with
zero extension through the hole, and take the convergence in L² on the
fixed outer domain. The capacity uses the Dirichlet-energy normalization.
-/

namespace OMA.S_mo_499024

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A bounded open set with smooth boundary, given locally by a regular sublevel set. -/
def smoothBoundedDomain {n : ℕ} (U : Set (Space n)) : Prop :=
  IsOpen U ∧ IsCompact (closure U) ∧
    ∀ p ∈ frontier U, ∃ (V : Set (Space n)) (φ : Space n → ℝ),
      IsOpen V ∧ p ∈ V ∧ ContDiffOn ℝ ∞ φ V ∧
        φ p = 0 ∧ fderiv ℝ φ p ≠ 0 ∧ U ∩ V = {x ∈ V | φ x < 0}

/-- The closed Dirichlet hole at scale `ε`. -/
def scaledHole {n : ℕ} (ε : ℝ) (hole : Set (Space n)) : Set (Space n) :=
  (fun x => ε • x) '' closure hole

/-- The Newtonian capacity, with the energy `∫ |∇φ|²`. -/
def capacity {n : ℕ} (K : Set (Space n)) : ℝ :=
  sInf {r | ∃ φ : Space n → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ x ∈ K, 1 ≤ φ x) ∧
    r = ∫ x, ‖fderiv ℝ φ x‖ ^ 2}

/-- An H¹ function on the fixed domain and its weak gradient, with zero
values almost everywhere on the closed hole. -/
def admissible {n : ℕ} (Ω K : Set (Space n)) (u : Space n → ℝ)
    (g : Space n → Space n) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
    (u =ᵐ[volume.restrict K] fun _ => 0) ∧
    ∀ φ : Space n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ i : Fin n,
        (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
          -(∫ x in Ω, (g x i) * φ x)

def energy {n : ℕ} (Ω : Set (Space n)) (ε : ℝ)
    (u : Space n → ℝ) (g : Space n → Space n) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in Ω, ‖g x‖ ^ 2) -
    ε ^ (n - 2) * (∫ x in Ω, u x)

/-- Minimization with freely varying outer trace gives the homogeneous
Neumann condition on the outer boundary. -/
def isPoissonSolution {n : ℕ} (Ω hole : Set (Space n)) (ε : ℝ)
    (u : Space n → ℝ) (g : Space n → Space n) : Prop :=
  admissible Ω (scaledHole ε hole) u g ∧
    ∀ (v : Space n → ℝ) (h : Space n → Space n),
      admissible Ω (scaledHole ε hole) v h → energy Ω ε u g ≤ energy Ω ε v h

theorem main :
    ∀ (n : ℕ), 2 < n → ∀ (Ω hole : Set (Space n)),
      smoothBoundedDomain Ω → smoothBoundedDomain hole → 0 ∈ Ω → 0 ∈ hole →
      ∀ (w : ℝ → Space n → ℝ) (g : ℝ → Space n → Space n),
        (∀ᶠ ε in 𝓝[Ioi (0 : ℝ)] 0,
          scaledHole ε hole ⊆ Ω ∧ isPoissonSolution Ω hole ε (w ε) (g ε)) →
        Tendsto
          (fun ε => lpNorm (fun x => w ε x - (volume Ω).toReal / capacity (closure hole))
            2 (volume.restrict Ω))
          (𝓝[Ioi (0 : ℝ)] 0) (𝓝 0) := by
  sorry

end

end OMA.S_mo_499024

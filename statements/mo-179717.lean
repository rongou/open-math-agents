import Mathlib

/-!
# High-density hop count in continuum first-passage percolation

Source: https://mathoverflow.net/questions/179717

Question 2 asks whether the asymptotic number of edges per unit Euclidean
distance in a minimum-delay path tends to two as the intensity of the planar
Poisson process tends to infinity. We adjoin the origin as a root, condition
on its component being unbounded, and use independent edge delays with a
positive smooth density at zero from the right.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_179717

open MeasureTheory ProbabilityTheory

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Vertex := Option ℕ

/-- Count the Poisson points in a set. -/
noncomputable def countPoints (X : ℕ → Plane) (B : Set Plane) : ℕ :=
  {i | X i ∈ B}.ncard

/-- The counting laws of a simple homogeneous planar Poisson point process. -/
def IsPoissonProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : ℝ) (X : Ω → ℕ → Plane) : Prop :=
  Measurable X ∧
  (∀ᵐ ω ∂P, Function.Injective (X ω) ∧ (∀ i, X ω i ≠ 0) ∧
    ∀ R : ℕ, {i | X ω i ∈ Metric.closedBall 0 (R : ℝ)}.Finite) ∧
  (∀ (B : Set Plane), MeasurableSet B → Bornology.IsBounded B → ∀ k : ℕ,
    let m := ρ * (volume B).toReal
    P {ω | countPoints (X ω) B = k} =
      ENNReal.ofReal (Real.exp (-m) * m ^ k / (k.factorial : ℝ))) ∧
  ∀ (n : ℕ) (B : Fin n → Set Plane),
    (∀ i, MeasurableSet (B i) ∧ Bornology.IsBounded (B i)) →
    (Pairwise fun i j => Disjoint (B i) (B j)) →
    iIndepFun (fun i ω => countPoints (X ω) (B i)) P

/-- The root has index `none`. -/
def location (X : ℕ → Plane) : Vertex → Plane
  | none => 0
  | some i => X i

/-- A simple path from the root to vertex `v` with `n` edges of length less than one. -/
def IsPath (X : ℕ → Plane) (v : Vertex) (n : ℕ) (p : Fin (n + 1) → Vertex) : Prop :=
  p 0 = none ∧ p (Fin.last n) = v ∧ Function.Injective p ∧
    ∀ i : Fin n, dist (location X (p i.castSucc)) (location X (p i.succ)) < 1

/-- Sum of the unordered edge delays along a path. -/
def pathDelay (D : Sym2 Vertex → ℝ) {n : ℕ} (p : Fin (n + 1) → Vertex) : ℝ :=
  ∑ i : Fin n, D s(p i.castSucc, p i.succ)

/-- The root component contains vertices at arbitrarily large Euclidean distances. -/
def rootUnbounded (X : ℕ → Plane) : Prop :=
  ∀ R : ℝ, ∃ i : ℕ, R ≤ ‖X i‖ ∧ ∃ n p, IsPath X (some i) n p

/-- Every length of a minimum-delay path gives the same asymptotic hop rate. -/
def HasHopRate (X : ℕ → Plane) (D : Sym2 Vertex → ℝ) (c : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ i : ℕ, R ≤ ‖X i‖ →
    (∃ n p, IsPath X (some i) n p) →
    (∃ n p, IsPath X (some i) n p ∧
      ∀ m q, IsPath X (some i) m q → pathDelay D p ≤ pathDelay D q) ∧
    ∀ n p, IsPath X (some i) n p →
      (∀ m q, IsPath X (some i) m q → pathDelay D p ≤ pathDelay D q) →
      |(n : ℝ) / ‖X i‖ - c| < ε

/-- The conditional almost-sure hop rates approach two at high intensity. -/
theorem main :
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∃ f : ℝ → ℝ, ContDiffOn ℝ ⊤ f (Set.Ici 0) ∧ 0 < f 0 ∧
        ν = (volume.restrict (Set.Ioi 0)).withDensity (fun t => ENNReal.ofReal (f t))) →
      ∀ ε > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∀ ρ ≥ ρ₀,
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : Ω → ℕ → Plane) (D : Sym2 Vertex → Ω → ℝ),
          IsPoissonProcess P ρ X →
          (∀ e, Measurable (D e) ∧ P.map (D e) = ν) →
          iIndepFun D P →
          IndepFun X (fun ω e => D e ω) P →
          P {ω | rootUnbounded (X ω)} ≠ 0 →
          ∃ c : ℝ, |c - 2| < ε ∧
            ∀ᵐ ω ∂P.restrict {ω | rootUnbounded (X ω)},
              HasHopRate (X ω) (fun e => D e ω) c := by
  sorry

end OMA.S_mo_179717

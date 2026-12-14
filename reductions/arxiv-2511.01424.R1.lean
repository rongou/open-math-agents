import OMAStatements.S_arxiv_2511_01424

/-!
# Reduction of arxiv-2511.01424 (capacity derivative formula in critical percolation)

The target bundles three statements about critical finite-range bond percolation in dimension
d > 6, under the assumed sharp two-point asymptotic |z|^{2-d}:

* H1: the capacity ratio P(z hits A) / P(0 ↔ z) converges as z → ∞ for every finite A
  (existence of the percolation capacity of A);
* H2: the conditional two-point function P(0 ↔ z | 0 ↔ w) converges as w → ∞ for every z
  (existence of the incipient infinite cluster two-point function);
* H3: the derivative formula itself, stated for *any* limit functions with these convergence
  properties: (cap A + cap B - cap (A ∪ (z + B))) / τ_IIC(z) → cap A · cap B.

H1 and H2 are the existence statements (Asselah–Schapira–Sousi prove the analogue for random
walk capacity; for percolation they are separate inputs), and H3 is the asymptotic identity,
which is the heart of the conjecture. The main theorem chooses the limits from H1 and H2 and
applies H3.
-/

namespace OMA.R_arxiv_2511_01424_R1

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2511_01424
open scoped BigOperators Topology

/-- Existence of the percolation capacity: at criticality, with the sharp two-point asymptotic,
the hitting-probability ratio converges for every finite set. -/
def H1 : Prop :=
  ∀ (d : ℕ), 6 < d → ∀ (radius : ℝ), 1 ≤ radius →
    ∀ (p : UnitInterval), (p : ℝ) = criticalParameter d radius →
      (∃ a : ℝ, 0 < a ∧
        Tendsto (fun z => twoPoint radius p z * euclideanNorm z ^ ((d : ℝ) - 2))
          (atInfinity d) (𝓝 a)) →
      ∀ A : Finset (Lattice d), ∃ c : ℝ,
        Tendsto (capacityRatio radius p A) (atInfinity d) (𝓝 c)

/-- Existence of the incipient infinite cluster two-point function as a limit of
conditional two-point functions. -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 < d → ∀ (radius : ℝ), 1 ≤ radius →
    ∀ (p : UnitInterval), (p : ℝ) = criticalParameter d radius →
      (∃ a : ℝ, 0 < a ∧
        Tendsto (fun z => twoPoint radius p z * euclideanNorm z ^ ((d : ℝ) - 2))
          (atInfinity d) (𝓝 a)) →
      ∀ z : Lattice d, ∃ t : ℝ,
        Tendsto (conditionalTwoPoint radius p z) (atInfinity d) (𝓝 t)

/-- The derivative formula, for any functions that are the limits of the capacity ratios
and of the conditional two-point functions. -/
def H3 : Prop :=
  ∀ (d : ℕ), 6 < d → ∀ (radius : ℝ), 1 ≤ radius →
    ∀ (p : UnitInterval), (p : ℝ) = criticalParameter d radius →
      (∃ a : ℝ, 0 < a ∧
        Tendsto (fun z => twoPoint radius p z * euclideanNorm z ^ ((d : ℝ) - 2))
          (atInfinity d) (𝓝 a)) →
      ∀ (pCapacity : Finset (Lattice d) → ℝ) (incipientTwoPoint : Lattice d → ℝ),
        (∀ A, Tendsto (capacityRatio radius p A) (atInfinity d) (𝓝 (pCapacity A))) →
        (∀ z, Tendsto (conditionalTwoPoint radius p z)
          (atInfinity d) (𝓝 (incipientTwoPoint z))) →
        ∀ A B : Finset (Lattice d),
          Tendsto
            (fun z => (pCapacity A + pCapacity B -
                pCapacity (A ∪ B.image (fun b => z + b))) / incipientTwoPoint z)
            (atInfinity d) (𝓝 (pCapacity A * pCapacity B))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2511_01424.main := by
  intro h1 h2 h3 d hd radius hr p hp ha
  choose cap hcap using h1 d hd radius hr p hp ha
  choose iic hiic using h2 d hd radius hr p hp ha
  exact ⟨cap, iic, hcap, hiic, h3 d hd radius hr p hp ha cap iic hcap hiic⟩

end OMA.R_arxiv_2511_01424_R1

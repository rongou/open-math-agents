import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Quantitative Approach to Existence of Minimal-Mass Blowup Solutions to NLS

Source: https://mathoverflow.net/questions/263198 (question body: the deduction that any monotone
nondecreasing, left-continuous function `A : [0, ∞) → [0, ∞]` finite for small `m` admits a
critical mass `0 < m_0 ≤ ∞` such that `A(m) < ∞` for `m < m_0` and `A(m) = ∞` for `m ≥ m_0`).
Credit: @yhay81

We state this general deduction for an arbitrary function `A : NNReal → ENNReal` that is monotone,
left-continuous (`∀ x, Filter.Tendsto A (nhdsWithin x (Set.Iio x)) (nhds (A x))`), and finite at
some `ε > 0`. This claim is false (left-continuity allows `A(m_0) < ∞` while `A(m) = ∞` for all
`m > m_0`, e.g., `A(m) = 0` for `m ≤ 1` and `∞` for `m > 1`) and is refuted via `OMA.disproof`.

Not stated here: the mass-critical defocusing NLS equation or Dodson's theorem `m_0 = +∞`.
-/

namespace OMA.S_mo_263198

theorem main :
    ∀ (A : NNReal → ENNReal),
      Monotone A →
      (∀ x : NNReal, Filter.Tendsto A (nhdsWithin x (Set.Iio x)) (nhds (A x))) →
      (∃ ε : NNReal, 0 < ε ∧ A ε < ⊤) →
      ∃ m₀ : ENNReal, 0 < m₀ ∧
        (∀ m : NNReal, (m : ENNReal) < m₀ → A m < ⊤) ∧
        (∀ m : NNReal, m₀ ≤ (m : ENNReal) → A m = ⊤) := by
  sorry

end OMA.S_mo_263198

import OMAStatements.S_mo_314887
import Mathlib

/-!
# Reduction of `mo-314887`: Normality of `ℝ^ω` in the box topology

-- Credit: @bigdegenenergy

We decompose Munkres's question (*Topology*, p. 205) of whether `ℝ^ω` equipped with the box
topology is a normal space into two cardinal regimes determined by Cantor's inequality `ℵ₁ ≤ 𝔠`:

* `H1` (Continuum Hypothesis, `𝔠 = ℵ₁`): Mary Ellen Rudin's classical 1972 theorem
  (*Fund. Math.* 73, 179–186; reproved via nabla products by Kenneth Kunen, *Trans. Amer. Math.
  Soc.* 240 (1978), 307–316) that `□ℝ^ω` is normal when `𝔠 = ℵ₁`.
* `H2` (Complementary open regime, `ℵ₂ ≤ 𝔠`): whether `□ℝ^ω` is normal when the continuum is at
  least `ℵ₂`, which remains open in ZFC.

Combining `H1` and `H2` yields `main` via Cantor's theorem (`ℵ₀ < 𝔠`, hence `ℵ₁ ≤ 𝔠`) and the
successor identity `Order.succ (ℵ_ 1) = ℵ_ 2`.
-/

namespace OMA.R_mo_314887_R1

/-- Mary Ellen Rudin's theorem (1972): under the Continuum Hypothesis (`𝔠 = ℵ₁`), `ℝ^ω` equipped
with the box topology is a normal space. -/
def H1 : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph 1 →
    @NormalSpace (ℕ → ℝ) OMA.S_mo_314887.boxTopology

/-- Complementary open case (`ℵ₂ ≤ 𝔠`): if the continuum is at least `ℵ₂`, `ℝ^ω` equipped with
the box topology is a normal space. -/
def H2 : Prop :=
  Cardinal.aleph 2 ≤ Cardinal.continuum.{0} →
    @NormalSpace (ℕ → ℝ) OMA.S_mo_314887.boxTopology

/-- By Cantor's theorem (`ℵ₁ ≤ 𝔠`) and `Order.succ (ℵ_ 1) = ℵ_ 2`, either the Continuum
Hypothesis `𝔠 = ℵ₁` holds or `ℵ₂ ≤ 𝔠`. -/
lemma continuum_eq_aleph_one_or_aleph_two_le :
    Cardinal.continuum.{0} = Cardinal.aleph 1 ∨
      Cardinal.aleph 2 ≤ Cardinal.continuum.{0} := by
  have h1 : Cardinal.aleph 1 ≤ Cardinal.continuum.{0} := Cardinal.aleph_one_le_continuum
  rcases eq_or_lt_of_le h1 with h_eq | h_lt
  · exact Or.inl h_eq.symm
  · right
    have hsucc : Order.succ (Cardinal.aleph (1 : Ordinal.{0})) ≤ Cardinal.continuum.{0} :=
      Order.succ_le_of_lt h_lt
    have haleph : Order.succ (Cardinal.aleph (1 : Ordinal.{0})) = Cardinal.aleph 2 := by
      rw [Cardinal.succ_aleph, one_add_one_eq_two]
    rwa [haleph] at hsucc

theorem main : H1 → H2 → type_of% @OMA.S_mo_314887.main := by
  intro hCH hNonCH
  rcases continuum_eq_aleph_one_or_aleph_two_le with h_eq | h_ge
  · exact hCH h_eq
  · exact hNonCH h_ge

end OMA.R_mo_314887_R1

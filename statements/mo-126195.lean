import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.Subadditive

/-!
# Basic properties and existence of stable commutator length `scl(g)`

Source: https://mathoverflow.net/questions/126195 (question body and second comment defining
commutator length `cl(g)` and stable commutator length `scl(g) = lim cl(g^n) / n`).
Credit: @yhay81

For a group `G`, an element `g : G` is a product of `k` commutators (`IsProdComm k g`) if
there exists a list `l : List (G × G)` of length `k` whose commutators `x * y * x⁻¹ * y⁻¹`
multiply to `g`. The commutator length `commLen g` is `sInf {k : ℕ | IsProdComm k g}`.

We prove for every group `G` and every `g, h : G` in the derived subgroup (products of
commutators):
1. Subadditivity: `commLen (g * h) ≤ commLen g + commLen h`.
2. Inversion invariance: `commLen g⁻¹ = commLen g`.
3. Conjugacy invariance: `∀ x : G, commLen (x * g * x⁻¹) = commLen g`.
4. Existence of stable commutator length:
   `Filter.Tendsto (fun n : ℕ => (commLen (g ^ n) : ℝ) / n) Filter.atTop (nhds (sInf ((fun n : ℕ => (commLen (g ^ n) : ℝ) / n) '' Set.Ici 1)))`.

Not stated here: the lower bound `scl(g) ≥ 1/2` for nontrivial elements of the derived
subgroup of a free group and its derivation from Comerford–Edmunds.
-/

namespace OMA.S_mo_126195

/-- `g` is a product of `k` commutators `x * y * x⁻¹ * y⁻¹` in `G`. -/
def IsProdComm {G : Type} [Group G] (k : ℕ) (g : G) : Prop :=
  ∃ l : List (G × G), l.length = k ∧ (l.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = g

/-- The commutator length `cl(g)` of `g : G`. -/
noncomputable def commLen {G : Type} [Group G] (g : G) : ℕ :=
  sInf {k : ℕ | IsProdComm k g}

theorem main :
    ∀ (G : Type) [Group G] (g h : G),
      (∃ k, IsProdComm k g) → (∃ k, IsProdComm k h) →
      commLen (g * h) ≤ commLen g + commLen h ∧
      commLen g⁻¹ = commLen g ∧
      (∀ x : G, commLen (x * g * x⁻¹) = commLen g) ∧
      Filter.Tendsto (fun n : ℕ => (commLen (g ^ n) : ℝ) / n) Filter.atTop
        (nhds (sInf ((fun n : ℕ => (commLen (g ^ n) : ℝ) / n) '' Set.Ici 1))) := by
  sorry

end OMA.S_mo_126195

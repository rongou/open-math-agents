-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«210»
import Mathlib

/-!
# Reduction of the even Green–Tao bound (Erdős 210, `variants.green_tao`)

The target is `∀ᶠ n, n ≤ 2 * f n`; by the upstream theorem `Erdos210.green_tao_iff` (proved, no
sorry) this is exactly the configuration form
`∃ N ≥ 3, ∀ s, N ≤ s.card → ¬ Collinear s → s.card ≤ 2 * #ordinaryLines s`.

Following Green and Tao, *On sets defining few ordinary lines*, Discrete Comput. Geom. 50 (2013)
409–468, arXiv:1208.4714, the bound is split into two strictly weaker statements; write
`OnCubic(s, C)` for: all but at most `C` points of `s` lie on the zero set of a *non-zero*
polynomial of degree at most three.

* `H1` is Green–Tao, Theorem 1.4 (weak structure theorem), affine real form: a non-collinear
  configuration with at most `s.card / 2` ordinary lines satisfies `OnCubic(s, C)` with
  `C ≤ s.card / 4`. (The paper states it in the projective plane; it notes that a generic
  projective transformation moves a finite point set into the affine plane without changing the
  number of ordinary lines, so the affine form is the same statement. The polynomial is required
  to be non-zero, otherwise `C = 0` would make the hypothesis vacuous.)
* `H2` is the counting half of Green–Tao §7 under that structural hypothesis: any non-collinear
  configuration satisfying `OnCubic(s, C)` with `C ≤ s.card / 4` has at least half as many
  ordinary lines as points. (On a cubic curve, secants are governed by the group law; over the
  reals the finite pseudo-groups are tiny, so a large set on a cubic has many ordinary lines —
  this is exactly what the §7 case analysis computes.)

Neither hypothesis mentions the target, the other hypothesis, or the extremal function `f`.
Because the exceptional count in both is bounded by `s.card / 4` — and not by unrelated
existential constants — `main` needs no alignment of constants and is proved outright. What is
left open is therefore exactly the structure theorem plus the §7 case analysis.
-/

open Finset Filter EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace OMA.R_Erdos210_erdos_210_variants_green_tao_R2

/-- Green–Tao, Theorem 1.4 (weak structure theorem), affine real form: a non-collinear
configuration with at most `s.card / 2` ordinary lines lies, up to `C ≤ s.card / 4` points, on the
zero set of a non-zero polynomial of degree at most three. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) → 2 * (ordinaryLines s).card ≤ s.card →
    ∃ (C : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ), C ≤ s.card / 4 ∧
      ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧
          c₆ = 0 ∧ c₇ = 0 ∧ c₈ = 0 ∧ c₉ = 0) ∧
      (s.filter (fun z => ¬ (c₀ + c₁ * (z 0) + c₂ * (z 1) + c₃ * (z 0) ^ 2 +
          c₄ * (z 0) * (z 1) + c₅ * (z 1) ^ 2 + c₆ * (z 0) ^ 3 +
          c₇ * (z 0) ^ 2 * (z 1) + c₈ * (z 0) * (z 1) ^ 2 + c₉ * (z 1) ^ 3 = 0))).card
        ≤ C

/-- Green–Tao §7, counting half, under the structural hypothesis. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ s : Finset ℝ², N ≤ s.card →
    ¬ Collinear ℝ (s : Set ℝ²) →
    (∃ (C : ℕ) (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : ℝ), C ≤ s.card / 4 ∧
      ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 ∧
          c₆ = 0 ∧ c₇ = 0 ∧ c₈ = 0 ∧ c₉ = 0) ∧
      (s.filter (fun z => ¬ (c₀ + c₁ * (z 0) + c₂ * (z 1) + c₃ * (z 0) ^ 2 +
          c₄ * (z 0) * (z 1) + c₅ * (z 1) ^ 2 + c₆ * (z 0) ^ 3 +
          c₇ * (z 0) ^ 2 * (z 1) + c₈ * (z 0) * (z 1) ^ 2 + c₉ * (z 1) ^ 3 = 0))).card
        ≤ C) →
    s.card ≤ 2 * (ordinaryLines s).card

theorem main : H1 → H2 → type_of% @Erdos210.erdos_210.variants.green_tao := by
  rintro ⟨N₁, hstruct⟩ ⟨N₂, hcount⟩
  apply Erdos210.green_tao_iff.mpr
  refine ⟨max (max N₁ N₂) 3, by omega, ?_⟩
  intro s hs hcol
  by_contra! hlt
  have hfew : 2 * (ordinaryLines s).card ≤ s.card := by omega
  obtain ⟨C, c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hC, hnz, hoff⟩ :=
    hstruct s (by omega) hcol hfew
  have hge := hcount s (by omega) hcol ⟨C, c₀, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, hC, hnz, hoff⟩
  omega

end OMA.R_Erdos210_erdos_210_variants_green_tao_R2

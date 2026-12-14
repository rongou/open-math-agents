import OMAReductions.R_arxiv_1909_09275_R1_H2_R1

-- Reduction arxiv-1909.09275.R1.H2.R1.H1.R1 of step arxiv-1909.09275.R1.H2.R1.H1
-- Credit: @m66se
-- Source: Adelstein and Fong, Closed geodesics on doubled polygons, arXiv:1909.09275,
-- Section 3, proof of Proposition 3.3 (the doubled equilateral triangle).

/-!
The proof of Proposition 3.3 has two independent ingredients, split here as `H1` and `H2`.

* `H1` (local): a geodesic arc that meets the boundary at two consecutive times `t₁ < t₂` does not
  minimise across both meetings. Just before `t₁` and just after `t₂` the arc is on the same sheet,
  and the Euclidean chord there is strictly shorter than the broken path, because the path is
  reflected at `γ t₁`. So for every `δ > 0`, some arc covering `[t₁, t₂]` and at most `δ` longer
  has a shortcut. This is the paper's remark that "a geodesic on a doubled polygon will never
  minimize on an open segment that contains multiple edge points".
* `H2` (global, period four): if all consecutive boundary meetings of a primitive closed geodesic are
  at least `T / 5` apart, the geodesic still has a shortcut on an arc of length at most `T / 5`.
  Such a geodesic meets the boundary at most five times per period, so it has period four: it is
  one of the two-perpendicular-feet curves in the paper's Figure 7, whose minimising index is at
  least six.

`main` splits on whether two consecutive boundary meetings are less than `T / 5` apart. If they
are, it applies `H1` with `δ = T / 5 - (t₂ - t₁)`; otherwise it applies `H2`.
-/

namespace OMA.R_arxiv_1909_09275_R1_H2_R1_H1_R1

open OMA.S_arxiv_1909_09275

/-- On the doubled triangle, a unit-speed local geodesic that meets the boundary at `t₁ < t₂`,
staying off it in between, has a shortcut on some arc that covers `[t₁, t₂]` and is at most `δ`
longer, for every `δ > 0`. -/
def H1 : Prop :=
  ∀ (γ : ℝ → Pt 3) (r : ℝ), 0 < r →
    (∀ s t : ℝ, |s - t| ≤ r → D 3 (γ s) (γ t) = |s - t|) →
    ∀ t₁ t₂ : ℝ, t₁ < t₂ → ((γ t₁).1 : ℂ) ∈ bdry 3 → ((γ t₂).1 : ℂ) ∈ bdry 3 →
      (∀ t : ℝ, t₁ < t → t < t₂ → ((γ t).1 : ℂ) ∉ bdry 3) →
      ∀ δ : ℝ, 0 < δ →
        ∃ a b : ℝ, a ≤ t₁ ∧ t₂ ≤ b ∧ b - a ≤ t₂ - t₁ + δ ∧ D 3 (γ b) (γ a) < b - a

/-- A primitive closed geodesic on the doubled triangle whose consecutive boundary meetings are
all at least `T / 5` apart still has a shortcut on some arc of length at most `T / 5`. -/
def H2 : Prop :=
  ∀ (γ : ℝ → Pt 3) (T : ℝ), 0 < T →
    (∀ t, D 3 (γ (t + T)) (γ t) = 0) →
    (∀ u : ℝ, 0 < u → (∀ t, D 3 (γ (t + u)) (γ t) = 0) → T ≤ u) →
    (∃ r : ℝ, 0 < r ∧ ∀ s t : ℝ, |s - t| ≤ r → D 3 (γ s) (γ t) = |s - t|) →
    (∀ t₁ t₂ : ℝ, t₁ < t₂ → ((γ t₁).1 : ℂ) ∈ bdry 3 → ((γ t₂).1 : ℂ) ∈ bdry 3 →
      (∀ t : ℝ, t₁ < t → t < t₂ → ((γ t).1 : ℂ) ∉ bdry 3) → T / 5 ≤ t₂ - t₁) →
    ∃ t d : ℝ, 0 < d ∧ d ≤ T / 5 ∧ D 3 (γ (t + d)) (γ t) < d

theorem main : H1 → H2 → OMA.R_arxiv_1909_09275_R1_H2_R1.H1 := by
  intro h1 h2 γ T hT hper hleast hloc
  by_cases hgap : ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ t₂ - t₁ < T / 5 ∧ ((γ t₁).1 : ℂ) ∈ bdry 3 ∧
      ((γ t₂).1 : ℂ) ∈ bdry 3 ∧ ∀ t : ℝ, t₁ < t → t < t₂ → ((γ t).1 : ℂ) ∉ bdry 3
  · obtain ⟨t₁, t₂, h12, hshort, hb₁, hb₂, hfree⟩ := hgap
    obtain ⟨r, hr, hloc'⟩ := hloc
    obtain ⟨a, b, ha, hb, hab, hD⟩ :=
      h1 γ r hr hloc' t₁ t₂ h12 hb₁ hb₂ hfree (T / 5 - (t₂ - t₁)) (by linarith)
    refine ⟨a, b - a, by linarith, by linarith, ?_⟩
    have hba : a + (b - a) = b := by ring
    rw [hba]
    exact hD
  · refine h2 γ T hT hper hleast hloc ?_
    intro t₁ t₂ h12 hb₁ hb₂ hfree
    by_contra hlt
    exact hgap ⟨t₁, t₂, h12, not_le.mp hlt, hb₁, hb₂, hfree⟩

end OMA.R_arxiv_1909_09275_R1_H2_R1_H1_R1

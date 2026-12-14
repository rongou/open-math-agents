import OMAStatements.S_arxiv_2404_18333
import Mathlib.MeasureTheory.Function.LpSpace.Basic

-- Reduction arxiv-2404.18333.R1 of $H^2$-regularity for stationary and non-stationary Bingham problems with perfect slip boundary condition
-- Credit: @MBimrose
-- Each H is an independent statement; proving all four closes the problem.
--
-- Honest additive split of `OMA.S_arxiv_2404_18333.main` into four strictly weaker steps.
-- The paper's Thm 3.1 / Cor. 3.1 assume `g ∈ H¹_0(Ω)` non-negative, which for
-- constant `g` means `g = 0`; the Lean target allows any constant `g ≥ 0`. The paper's
-- introduction calls `g = const.` "an open problem", so no split can derive the whole target from
-- paper-proved statements: H2 is the open step, and it is strictly weaker than the target because
-- it speaks about the *regularised* problem only, never about a solution of (2.1).
--
-- H1 = the paper's actual theorem for constant `g = 0` (Thm 3.1 / Cor 3.1). Paper-proved, never
--      formalised: a self-contained formalization target.
-- H2 = the ε-uniform `H²` a priori estimate for the regularised problem at constant `g > 0`.
--      This is the step that carries the missing `g|_Γ = 0` hypothesis: at `g = 0` the paper
--      proves it (Lemmas 3.2 + 3.4), at `g > 0` it is exactly where Remark 3.5(ii) breaks down.
-- H3 = convergence of the regularised solutions to the given solution of (2.1) (Prop. 2.2(ii)).
-- H4 = the compactness/passage lemma of Cor. 3.1: a strong `L²` limit of gradients whose weak
--      partials have a uniform `L²` bound again has weak partials in that ball. Pure functional
--      analysis (Banach–Alaoglu for `L²`).
--
-- `main` below is PROVED from H1–H4 (no `sorry`), so this is a real reduction, not a restatement.

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.R_arxiv_2404_18333_R1

open OMA.S_arxiv_2404_18333

/-- `1/(n+1) ∈ (0,1]`. -/
lemma one_div_succ_mem {n : ℕ} : 0 < (1 : ℝ) / ((n : ℝ) + 1) ∧ (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith

/-- **H1 — Fukao–Kashiwabara Thm 3.1 / Cor 3.1 for constant `g = 0`.** The weak velocity of a
solution of the stationary variational inequality (2.1) with zero yield stress has an `L²` weak
gradient, i.e. lies in `H²` up to the boundary. Proved in the paper, in no prover. -/
def H1 : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (f u : Field d) (D : Gradient d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω 0 f u D →
      ∀ i j k : Fin d, ∃ w : Space d → ℝ,
        MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w

/-- **H2 — the ε-uniform `H²` a priori estimate for the regularised problem at constant `g > 0`.**
The regularised equation (2.4) is written out in full (its stress is
`∇u / √(|∇u|² + ε²)`); this statement never mentions a solution of (2.1), so it is strictly weaker
than the target, and the limit passage is H3 + H4. -/
def H2 : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 < g → ∀ (f : Field d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 → ∀ (u : Field d) (D : Gradient d),
        (IsH1WithGradient Ω u D ∧ HasZeroDivergenceAndNormalTrace Ω u ∧
          ∀ (v : Field d) (Dv : Gradient d),
            IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
            (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, D x i j * Dv x i j) +
              (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, D x i j * Dv x i j) /
                Real.sqrt ((frobeniusNorm (D x)) ^ 2 + ε ^ 2)))
              = ∫ x in Ω, ∑ i : Fin d, f x i * v x i) →
          (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (D x i j) ^ 2) ≤ C ^ 2 ∧
          ∀ i j k : Fin d, ∃ w : Space d → ℝ,
            MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w ∧
              (∫ x in Ω, (w x) ^ 2) ≤ C ^ 2

/-- **H3 — convergence of the regularised solutions** (paper Prop. 2.2(ii)): along
`ε_n = 1/(n+1)` the solutions of the regularised equation (2.4) converge to the given solution of
(2.1) strongly in `H¹`. -/
def H3 : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ Ω : Set (Space d), IsC31Domain Ω →
    ∀ (g : ℝ), 0 ≤ g → ∀ (f u : Field d) (D : Gradient d),
      (∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) →
      SolvesStationaryInequality Ω g f u D →
      ∃ (uε : ℕ → Field d) (Dε : ℕ → Gradient d),
        (∀ n : ℕ,
          IsH1WithGradient Ω (uε n) (Dε n) ∧ HasZeroDivergenceAndNormalTrace Ω (uε n) ∧
            ∀ (v : Field d) (Dv : Gradient d),
              IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
              (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, Dε n x i j * Dv x i j) +
                (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, Dε n x i j * Dv x i j) /
                  Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)))
                = ∫ x in Ω, ∑ i : Fin d, f x i * v x i) ∧
        Tendsto (fun n => ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dε n x i j - D x i j) ^ 2)
          atTop (𝓝 0)

/-- **H4 — compactness / passage to the limit** (the argument of Cor. 3.1): if gradients `Dn → D`
strongly in `L²(Ω)` and each `Dn` has weak `k`-partials with a uniform `L²` bound `C²`, then `D` has
weak `k`-partials in the same ball. Pure functional analysis. -/
def H4 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (k : Fin d) (D : Gradient d) (Dn : ℕ → Gradient d) (C : ℝ),
    (∀ (n : ℕ) (i j : Fin d), ∃ w : Space d → ℝ,
      MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => Dn n x i j) w ∧
        (∫ x in Ω, (w x) ^ 2) ≤ C ^ 2) →
    Tendsto (fun n => ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dn n x i j - D x i j) ^ 2)
      atTop (𝓝 0) →
    ∀ i j : Fin d, ∃ w : Space d → ℝ,
      MemLp w 2 (volume.restrict Ω) ∧ IsWeakPartial Ω k (fun x => D x i j) w ∧
        (∫ x in Ω, (w x) ^ 2) ≤ C ^ 2

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2404_18333.main := by
  intro h1 h2 h3 h4 d hd Ω hΩ g hg f u D hf h
  rcases lt_or_eq_of_le hg with hpos | hzero
  · obtain ⟨C, _hCnn, hest⟩ := h2 d hd Ω hΩ g hpos f hf
    obtain ⟨uε, Dε, hsol, hconv⟩ := h3 d hd Ω hΩ g hpos.le f u D hf h
    intro i j k
    have hb : ∀ (n : ℕ) (i j : Fin d), ∃ w : Space d → ℝ,
        MemLp w 2 (volume.restrict Ω) ∧
          IsWeakPartial Ω k (fun x => Dε n x i j) w ∧ (∫ x in Ω, (w x) ^ 2) ≤ C ^ 2 := by
      intro n i j
      obtain ⟨hε0, hε1⟩ := one_div_succ_mem (n := n)
      exact (hest (1 / ((n : ℝ) + 1)) hε0 hε1 (uε n) (Dε n) (hsol n)).2 i j k
    obtain ⟨w, hw1, hw2, _⟩ := h4 d Ω k D Dε C hb hconv i j
    exact ⟨w, hw1, hw2⟩
  · rw [← hzero] at h
    exact h1 d hd Ω hΩ f u D hf h

end OMA.R_arxiv_2404_18333_R1

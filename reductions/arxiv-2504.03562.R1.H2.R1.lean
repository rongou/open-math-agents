-- Credit: @MBimrose
import OMAReductions.R_arxiv_2504_03562_R1

/-!
# Splitting the regularity step `arxiv-2504.03562.R1.H2`

The merged reduction `reductions/arxiv-2504.03562.R1.lean` asks the target
`OMA.S_arxiv_2504_03562.main` from two hypotheses, and its second one

  `H2`: for every `s ≥ 0` there is `C > 0` such that *every* ∂̄-Neumann solution `u` of a
  datum `f` with `sobolevBound Ω s f B` satisfies `sobolevBound Ω s u (C * B)`

is the conclusion itself made conditional on the solution. This file splits that step
into the two halves that are actually proved separately in the literature and in the
repo, and derives `R1.H2` from them:

* `H1` — **the same-level basic (coercivity) estimate**: for every real `s ≥ 0` there is
  `C > 0` with `‖u‖_s² ≤ C (‖∂̄u‖_s² + ‖∂̄*u‖_s²)` on graph data. This is an inequality
  about the form domain; it mentions no solution and no Neumann inverse, so it cannot be
  the conclusion. Its `s = 0` case is Hörmander's published estimate (L. Hörmander,
  "L² estimates and existence theorems for the ∂̄ operator", Acta Math. **113** (1965),
  89–152, §2.1, quoted as eq. (6) in §2.1 of Straube's survey, arXiv:2504.03562v2);
  the case `s > 0` is the open analytic content of the conjecture.
* `H2` — **the regularisation/transfer step**: the level-`s` basic estimate implies the
  level-`s` bound for every Neumann solution of such a datum, with the same quotient
  constant. It carries no geometry: it is mollification of the form-domain solution plus
  weak lower semicontinuity of the `H^s` quotient norm. At `s = 0` this is
  machine-checked, sorry-free, in `proofs/arxiv-2504.03562.lean` §7.2
  (`bound_transfer_zero`, on top of the level-`0` energy identity proved there).

Neither hypothesis restates `R1.H2`: `H1` is an a priori inequality at the level of
forms, and `H2` is proved at `s = 0`; the gap is exactly `H1` for `s > 0`, which is where
the open problem lives (the literature proves it for `0 ≤ s < DF(Ω)/2`, so under index
one for `s < 1/2`: Berndtsson–Charpentier, Math. Z. **235** (2000), 1–10).
-/

namespace OMA.R_arxiv_2504_03562_R1_H2_R1

open Set MeasureTheory
open OMA.S_arxiv_2504_03562
open scoped Topology ContDiff

variable {n : ℕ}

/-- The `H^s` quotient (restriction) norm of a form, as an infimum over admissible ambient
Bessel-potential extensions, exactly as in `proofs/arxiv-2504.03562.lean`. -/
private noncomputable def sobolevConst (Ω : Set (E n)) (s : ℝ) (u : Form n) : ℝ :=
  sInf {B : ℝ | 0 ≤ B ∧ sobolevBound Ω s u B}

/-- `H1`: the same-level basic (coercivity) estimate for all real levels `s ≥ 0`, at the
form degrees `1 ≤ q ≤ n` for which Kohn's estimate is stated, and with the geometric
hypotheses of the target (`Ω` open, connected, bounded, pseudoconvex, DF index one).

Both restrictions are needed, and both were found by reviewers of the first two versions
of this file:

* **boundedness**: on the unbounded domain `Ω = ℂ` take `q = 1 = n`, `s = 0` and a
  top-degree form `u` with `∂̄u = 0`; scaling `u` (a compactly supported bump) by `R`
  multiplies `‖u‖₀²` by `R²` while `∂̄*u` stays fixed, so no constant `C` works — the
  estimate is false on unbounded domains, which is why the target itself assumes
  `Bornology.IsBounded Ω`;
* **the degree range** `1 ≤ q ≤ n`: at `q = 0` a nonzero constant `u` has `∂̄u = 0` and
  `∂̄*u = 0` (no Neumann condition at degree `0`) with `sobolevConst Ω 0 u > 0`, and for
  `q > n` the graph hypotheses are vacuous.

These are the hypotheses under which Hörmander's degree-`1..n` level-`0` estimate is a
published theorem; with them, `H1` is exactly "the basic estimate at every level", which
the literature has only for `0 ≤ s < DF(Ω)/2` (so, under index one, `s < 1/2`).

The estimate is asserted only where it is meaningful, i.e. for graph data whose three
forms are *known* to lie in `H^s` (`∃ B, sobolevBound Ω s · B`). Without those hypotheses
`H1` is FALSE, as a third reviewer showed: in the unit disc with `n = q = 1`, `s = 1`, take
a compactly supported Lipschitz top-degree form `u` with a gradient jump; then `u ∈ H¹`,
`∂̄u = 0`, and `∂̄*u ∈ L²∖H¹`, so `sobolevBound Ω 1 (∂̄*u) B` fails for every `B` and the
infimum `sobolevConst Ω 1 (∂̄*u) = sInf ∅ = 0` while `sobolevConst Ω 1 u > 0`. That is the
same junk-`sInf ∅ = 0` convention that makes `HasEnergyIdentity` false as stated; the
honest way to state a level-`s` estimate is on the `H^s` part of the form domain. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (Ω : Set (E n)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    pseudoconvex Ω → dfIndexOne Ω →
    ∀ s : ℝ, 0 ≤ s →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (u du au : Form n), 1 ≤ q → q ≤ n →
        dbarGraph Ω q u du →
        adjointGraph Ω q u au →
        (∃ Bu : ℝ, sobolevBound Ω s u Bu) →
        (∃ Bd : ℝ, sobolevBound Ω s du Bd) →
        (∃ Ba : ℝ, sobolevBound Ω s au Ba) →
        sobolevConst Ω s u ^ 2 ≤ C * (sobolevConst Ω s du ^ 2 + sobolevConst Ω s au ^ 2)

/-- `H2`: the regularisation/transfer step — a level-`s` basic estimate at form degree `q`
(in the honest `H^s`-domain form above, quantified over graph data rather than solutions)
gives the level-`s` bound for every `q`-Neumann solution, with a multiplicative constant.
This is machine-checked at `s = 0` in `proofs/arxiv-2504.03562.lean` §7.2
(`bound_transfer_zero`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (Ω : Set (E n)), ∀ (q : ℕ), 1 ≤ q → q ≤ n → ∀ s : ℝ, 0 ≤ s →
    (∃ C : ℝ, 0 < C ∧ ∀ (u du au : Form n), dbarGraph Ω q u du →
      adjointGraph Ω q u au →
      (∃ Bu : ℝ, sobolevBound Ω s u Bu) →
      (∃ Bd : ℝ, sobolevBound Ω s du Bd) →
      (∃ Ba : ℝ, sobolevBound Ω s au Ba) →
      sobolevConst Ω s u ^ 2 ≤ C * (sobolevConst Ω s du ^ 2 + sobolevConst Ω s au ^ 2)) →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Form n) (B : ℝ), squareIntegrableForm Ω q f → 0 < B →
      sobolevBound Ω s f B → ∀ u : Form n, neumannSolution Ω q f u → sobolevBound Ω s u (C * B)

/-- The regularity step of the merged reduction, from the basic estimate and the transfer. -/
theorem main : H1 → H2 → OMA.R_arxiv_2504_03562_R1.H2 := by
  intro h1 h2 n hn Ω hO hc hb hp hdf q hq1 hqn s hs
  obtain ⟨C, hC, hCb⟩ := h1 n hn Ω hO hc hb hp hdf s hs
  exact h2 n hn Ω q hq1 hqn s hs
    ⟨C, hC, fun u du au hd ha hBu hBd hBa => hCb q u du au hq1 hqn hd ha hBu hBd hBa⟩

end OMA.R_arxiv_2504_03562_R1_H2_R1

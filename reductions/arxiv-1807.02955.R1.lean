import OMAStatements.S_arxiv_1807_02955

/-!
# Reduction R1 for arxiv-1807.02955 (irrationality measure of pi equals 2)

Credit: @bigdegenenergy

Write `L := limsup_{n → ∞} |cos n| ^ (n ^ 2)`. The sequence takes values in `[0, 1]`, so `L` is a
real number in `[0, 1]`.

* H1 is the theorem proved in the paper: if `L ≠ 1` then `μ(π) = 2`. It can be proved now.
  - Lower bound: Dirichlet approximation and `irrational_pi` give infinitely many `p / q` with
    `0 < |π - p / q| < 1 / q ^ 2`. So every `μ ≤ 2` is in the exponent set, and `sSup ≥ 2`.
  - Upper bound: suppose some `μ > 2` had infinitely many solutions. Then `q → ∞` along them and
    `|cos p| = cos |qπ - p| ≥ 1 - q ^ (2 - 2μ) / 2`. Also `p ≈ πq`, so
    `|cos |p||^(p^2) ≥ exp(-C q^(4 - 2μ)) → 1`. That gives `L = 1`, a contradiction.
    So the set is bounded above by `2`, and `sSup = 2`.
* H2 is the open remainder: the case `L = 1`.

Combination: split on whether `L = 1`.
-/

namespace OMA.R_arxiv_1807_02955_R1

/-- H1 (provable special case, the paper's theorem): `limsup |cos n|^(n^2) ≠ 1 → μ(π) = 2`. -/
def H1 : Prop :=
  Filter.limsup (fun n : ℕ => |Real.cos (n : ℝ)| ^ (n ^ 2)) Filter.atTop ≠ 1 →
    OMA.S_arxiv_1807_02955.irrationalityMeasure Real.pi = 2

/-- H2 (open remainder): the case `limsup |cos n|^(n^2) = 1`. -/
def H2 : Prop :=
  Filter.limsup (fun n : ℕ => |Real.cos (n : ℝ)| ^ (n ^ 2)) Filter.atTop = 1 →
    OMA.S_arxiv_1807_02955.irrationalityMeasure Real.pi = 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_02955.main := by
  intro h1 h2
  by_cases h : Filter.limsup (fun n : ℕ => |Real.cos (n : ℝ)| ^ (n ^ 2)) Filter.atTop = 1
  · exact h2 h
  · exact h1 h

end OMA.R_arxiv_1807_02955_R1

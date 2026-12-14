import OMAStatements.S_arxiv_2208_00577

/-!
Reduction R1 for arxiv-2208.00577, the conjectured symmetric-string formula for the rational
q,t-Catalan polynomial.
Credit: @bigdegenenergy.

The target is split by the value of `s`:
* H1 is the two-row case `s = 2`, which can be proved now. Coprimality makes `r = 2m+1`.
  The Dyck paths are `x = (a, r - a)` with `0 ≤ a ≤ m`, and for them `area = m - a`,
  `degree = 0` and `dinv = a`. The only maximal path has `a = m`, so both sides equal
  `∑_{k=0}^{m} q^k t^{m-k}`.
* H2 is the open remainder, `s ≥ 3`.
Every `s ≥ 2` is either `2` or at least `3`, so H1 and H2 together give the target.
-/

namespace OMA.R_arxiv_2208_00577_R1

/-- The case s = 2 (proof planned). -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → Nat.Coprime r 2 →
    (∑ x ∈ OMA.S_arxiv_2208_00577.paths r 2,
        OMA.S_arxiv_2208_00577.qtMonomial
          (OMA.S_arxiv_2208_00577.area x) (OMA.S_arxiv_2208_00577.dinv x)) =
      ∑ x ∈ OMA.S_arxiv_2208_00577.maximalPaths r 2,
        OMA.S_arxiv_2208_00577.symString
          (OMA.S_arxiv_2208_00577.area x) (OMA.S_arxiv_2208_00577.dinv x)

/-- The open remainder, s ≥ 3. -/
def H2 : Prop :=
  ∀ r s : ℕ, 1 ≤ r → 3 ≤ s → Nat.Coprime r s →
    (∑ x ∈ OMA.S_arxiv_2208_00577.paths r s,
        OMA.S_arxiv_2208_00577.qtMonomial
          (OMA.S_arxiv_2208_00577.area x) (OMA.S_arxiv_2208_00577.dinv x)) =
      ∑ x ∈ OMA.S_arxiv_2208_00577.maximalPaths r s,
        OMA.S_arxiv_2208_00577.symString
          (OMA.S_arxiv_2208_00577.area x) (OMA.S_arxiv_2208_00577.dinv x)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2208_00577.main := by
  intro h1 h2 r s hr hs hcop
  rcases (show s = 2 ∨ 3 ≤ s by omega) with rfl | h3
  · exact h1 r hr hcop
  · exact h2 r s hr h3 hcop

end OMA.R_arxiv_2208_00577_R1

import OMAStatements.S_arxiv_2007_03664

/-!
# Reduction arxiv-2007.03664.R1 of Conjecture 1.2 for `f₀` and `f₁`

The pinned statement is the conjunction of Conjecture 1.2 of Wang's paper (arXiv:2007.03664) for
the two fifth-order mock theta functions of Ramanujan:
`ParityType f₀ (3/4)` and `ParityType f₁ (3/4)`.

Each conjunct is a separate limit statement about a different sequence of coefficients:
`f₀` uses the exponents `k²` and `f₁` the exponents `k² + k`, and the two sequences are not
pointwise equal, so neither parity-type statement follows from the other — the reduction states
them as two hypotheses and takes the target to be their conjunction.

Why splitting is the right first move here: `ParityType c a` is a
`Filter.Tendsto`-of-a-ratio statement, so a proof has two independent halves to supply for each
function — the arithmetic of "which coefficients are even" and the analytic count of those `n`
up to `N` — and the two functions have different coefficient sequences but the same shape of
count, so the counting argument, once written for one of them, should transfer. Doing them
separately keeps the arithmetic side of `f₀` (exponents `k²`) from being entangled with that of
`f₁` (exponents `k² + k`).

Note for whoever attacks a half: evenness is stated as `∃ m : ℤ, c n = 2 * m`, i.e. it is the
residue of the rational coefficient mod 2, and nothing in the repository yet says that `mockCoeff`
has integer coefficients. An integrability lemma (`(mockCoeff e N : ℚ)` has denominator `1`, so
parity may be read off the numerator) is the first thing a proof of either half is likely to need,
and it is shared by both halves.

Credit: @theopavlove
-/

namespace OMA.R_arxiv_2007_03664_R1

/-- Conjecture 1.2 for `f₀`: its coefficients are even with density `3/4`. -/
def H1 : Prop :=
  OMA.S_arxiv_2007_03664.ParityType OMA.S_arxiv_2007_03664.f0 (3 / 4)

/-- Conjecture 1.2 for `f₁`: its coefficients are even with density `3/4`. -/
def H2 : Prop :=
  OMA.S_arxiv_2007_03664.ParityType OMA.S_arxiv_2007_03664.f1 (3 / 4)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_03664.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2007_03664_R1

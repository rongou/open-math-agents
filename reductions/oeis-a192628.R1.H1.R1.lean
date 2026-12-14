import OMAReductions.R_oeis_a192628_R1

-- Reduction oeis-a192628.R1.H1.R1 of step oeis-a192628.R1.H1
-- Source: https://oeis.org/A192628

/-!
# Cooper–Riasanovsky structure of `1/Sigma(q) mod 2` split into elementary and CR parts

Reduces `OMA.R_oeis_a192628_R1.H1` (support of `1/Sigma` over `GF(2)`) to three clean pieces.
Write `F = Sigma⁻¹` and `O = ∑_{n odd} q^{n²}`. Over `GF(2)` one has `Sigma + Sigma² = O`
(`sigma k` is odd iff `k` is a square or twice a square), hence `F = 1 + O·F²` and
`F = ∑_{j ≥ 0} O^(2^j - 1) = 1 + O + O³ + O⁷ + O¹⁵ + ⋯`. Consequently:

* `H1`: `F` has only the constant term at even exponents, only odd squares `≡ 1 (mod 8)` at
  exponents `≡ 1 (mod 4)`, and nothing at `≡ 5 (mod 8)`;
* `H2`: at exponents `≡ 3 (mod 8)` only `O³` contributes, and an odd number of ordered triples of
  odd squares forces a repeated entry, i.e. `k = 2a² + b²`;
* `H3`: (Cooper–Riasanovsky key step) no exponent `≡ 15 (mod 16)` occurs, equivalently
  `ψ_even · ψ_odd = x ψ(x²) ψ(x⁸)` over `GF(2)` for `ψ(x) = ∑ x^(m(m+1)/2)`.

All three were checked against `Sigma⁻¹` over `GF(2)` for every exponent below `3·10⁶`.
-/

namespace OMA.R_oeis_a192628_R1_H1_R1

/-- Even exponents only at `0`; exponents `≡ 1 (mod 4)` are odd squares `≡ 1 (mod 8)`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ∈ OMA.S_oeis_a192628.S →
    k = 0 ∨ (k % 8 = 1 ∧ IsSquare k) ∨ k % 4 = 3

/-- Exponents `≡ 3 (mod 8)` are of the form `2a² + b²`. -/
def H2 : Prop :=
  ∀ k : ℕ, k ∈ OMA.S_oeis_a192628.S → k % 8 = 3 → ∃ a b : ℕ, k = 2 * a ^ 2 + b ^ 2

/-- Cooper–Riasanovsky: no exponent `≡ 15 (mod 16)` occurs. -/
def H3 : Prop :=
  ∀ k : ℕ, k ∈ OMA.S_oeis_a192628.S → k % 16 ≠ 15

theorem main : H1 → H2 → H3 → OMA.R_oeis_a192628_R1.H1 := by
  intro h1 h2 h3 k hk
  have hk1 := h1 k hk
  have hk3 := h3 k hk
  rcases hk1 with h0 | hsq | hmod
  · exact Or.inl h0
  · exact Or.inr (Or.inl hsq)
  · right
    right
    by_cases h8 : k % 8 = 3
    · exact Or.inl ⟨h8, h2 k hk h8⟩
    · right
      omega

end OMA.R_oeis_a192628_R1_H1_R1

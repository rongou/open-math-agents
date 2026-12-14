import Mathlib

/-!
# Each decimal digit has frequency 1/10 in the concatenation of the powers of two

Source: https://mathoverflow.net/questions/460699
Credit: @ymontenegro

Question (MathOverflow 460699, 2023): "Do we currently have any tools that would let us draw
nontrivial conclusions about the statistical properties of the sequence obtained by concatenating
the decimal expansions of the successive powers of two (https://oeis.org/A000455)? … do we know
(for instance) that asymptotically each decimal digit occurs 1/10 of the time?" The only answer, with
score −2, does not settle it.

Formalization notes:
- `main` states the concrete property asked about: in A000455 (the digits of `2^0, 2^1, 2^2, …`
  written most significant digit first and concatenated), each digit `d ∈ {0, …, 9}` has
  asymptotic frequency `1/10` among the first `N` digits.
- The first `N` digits are taken from the concatenation of `2^0, …, 2^N`, which has at least
  `N + 1` digits.
- The side question, whether A000455 disagrees with the digits of `π` infinitely often, is not
  formalized here.
-/

namespace OMA.S_mo_460699

open Filter Topology

/-- The first `N` terms of A000455: the decimal digits of `2^0, 2^1, …` concatenated. -/
def prefixA000455 (N : ℕ) : List ℕ :=
  ((List.range (N + 1)).flatMap fun n => (Nat.digits 10 (2 ^ n)).reverse).take N

theorem main : ∀ d < 10,
    Tendsto (fun N : ℕ => ((prefixA000455 N).count d : ℝ) / N) atTop (𝓝 (1 / 10)) := by
  sorry

end OMA.S_mo_460699

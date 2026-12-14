import Mathlib

namespace OMA.S_mo_371570

open scoped BigOperators

/-- The factor z(ν) in the relative character formula. -/
def profileFactor (ν : List ℕ) : ℚ :=
  (ν.prod : ℚ) * ∏ a ∈ ν.toFinset, ((ν.count a).factorial : ℚ)

/-- The coefficient of x^r in ∏ (1 - x^a) / (1 - x), over the parts a of ν.
For a partition ν of d and r < d this is the hook character at ν times
the same hook character at the full cycle (d). -/
def hookCharacterProduct : List ℕ → ℕ → ℚ
  | [], _ => 1
  | a :: ν, r =>
      hookCharacterProduct ν r - (if a ≤ r then hookCharacterProduct ν (r - a) else 0)

/-- The coefficient of z^(k+1) in 1 / (exp(z/2) - exp(-z/2)).
Here m = k+2 and the coefficient is that of z^m after multiplying the
Laurent series by z. The identity
z / (exp(z/2) - exp(-z/2)) = 2 * ((z/2) / (exp(z/2) - 1)) - z / (exp(z) - 1)
expresses it using Bernoulli numbers. -/
def vacuumCoefficient (k : ℕ) : ℚ :=
  let m := k + 2
  (2 * (1 / 2 : ℚ) ^ m - 1) * bernoulli m / (m.factorial : ℚ)

/-- The coefficient contributed by the occupied positions of the hook
(d-r, 1^r) after subtracting the vacuum. Its only added position is
d-r-1/2 and its only removed position is -r-1/2. -/
def hookCoefficient (d r k : ℕ) : ℚ :=
  (((d : ℚ) - r - 1 / 2) ^ (k + 1) - (-(r : ℚ) - 1 / 2) ^ (k + 1)) /
    ((k + 1).factorial : ℚ)

/-- The stationary disconnected relative invariant with profiles (d) and ν
from Okounkov–Pandharipande (3.1). The full cycle character restricts the
sum to hooks, and z((d)) = d. -/
def disconnectedGW (d : ℕ) (ν ks : List ℕ) : ℚ :=
  (∑ r ∈ Finset.range d,
    hookCharacterProduct ν r *
      (ks.map fun k => hookCoefficient d r k + vacuumCoefficient k).prod) /
    ((d : ℚ) * profileFactor ν)

/-- The stationary connected relative invariant with profiles (d) and ν.
The single part over 0 forces a unique positive-degree component. By
§0.5.2, a degree-zero connected component contributes only with one
stationary marking, and then contributes the vacuum coefficient.
Thus the exponential relation (4.2) removes the vacuum at each marking,
by subset inclusion-exclusion on the labelled markings. -/
def connectedGW (d : ℕ) (ν ks : List ℕ) : ℚ :=
  (∑ r ∈ Finset.range d,
    hookCharacterProduct ν r * (ks.map (hookCoefficient d r)).prod) /
    ((d : ℚ) * profileFactor ν)

/--
GGT, https://mathoverflow.net/questions/371570

Do the connected and disconnected stationary relative Gromov–Witten
invariants of the complex projective line agree when the profile over 0
is the single part d? The sentence asking about μ = [d] gives the
one-part profile, hence d > 0. The sentence introducing (3.1) specifies
that ν is a partition of d and is the profile over infinity. A list of
positive parts with sum d represents ν. The formulas are invariant
under reordering its parts.

The product of τ_{k_i}(ω) in the question gives a list of labelled
stationary insertions with nonnegative indices k_i, as in (3.1). The
sentence defining genus g as a positive integer gives g > 0 and the
condition ∑ k_i = 2g - 2 + ℓ(μ) + ℓ(ν), with ℓ(μ) = 1. The
hypothesis below writes this condition with 2 added to both sides.

Both invariants use the conventions of the cited arXiv paper
https://arxiv.org/pdf/math/0204305, including the degree-zero components
in (3.1) and the connected extraction (4.2). The hook character product
comes from the full cycle case of Murnaghan–Nakayama and the exterior
powers of the standard representation of the symmetric group.

Exact rational controls at genus one compared the disconnected sum
with (3.1) using explicit character values and the connected sum with
Theorem 2 for one insertion. The disconnected and connected values
are 247/5760 and 1/24 for d = 1, ν = [1], and τ₂, and 3367/11520
and 7/24 for d = 2, ν = [2], and τ₂. The value 247/5760 differs from
the disconnected value reported in the question. Troost independently
computes the two degree-one contributions in §4.4 of
https://arxiv.org/html/2602.12786v1#S4.SS4. For d = 2,
ν = [1, 1], and τ₃, both values are 5/48. For d = 2, ν = [2], and
insertions τ₀ and τ₂, the values are 158249/276480 and 7/12, checked
against (3.1) and the connected divisor equation, respectively.

Not stated here: the request for tables or references and the request
for a worked use of Theorem 3, which are requests for exposition.
-/
theorem main :
    ∀ (d g : ℕ) (ν ks : List ℕ),
      0 < d → 0 < g →
      (∀ a ∈ ν, 0 < a) → ν.sum = d →
      ks.sum + 2 = 2 * g + 1 + ν.length →
      connectedGW d ν ks = disconnectedGW d ν ks := by
  sorry

end OMA.S_mo_371570

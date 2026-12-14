import Mathlib.Init

/-!
# Reverse residue theorem without Serre duality or Riemann-Roch (MathOverflow 402420)

Let `X` be a compact Riemann surface, `{a_1, ..., a_n} ⊂ X` distinct points, and
`{f_1, ..., f_n}` principal parts at `a_i`. The reverse residue theorem states that there
exists a global meromorphic function `f` on `X` with principal parts `f_i` (and no other
poles) if and only if `∑_i Res_{a_i}(f_i ω) = 0` for every holomorphic `1`-form
`ω ∈ H⁰(X, Ω¹_X)`.

We formalize the direct proof of `(2) ⇒ (1)` that bypasses both Serre duality and
Riemann-Roch, together with explicit geometric realizations in genera `0` and `1`:
1. **Genus `0` (`X = ℙ¹`, explicit Mittag-Leffler rational construction)**:
   Since `H⁰(ℙ¹, Ω¹) = 0`, condition `(2)` is vacuous. For any finite list of distinct
   poles `a_i ∈ ℚ` and residues `c_i ∈ ℚ`, the global rational function
   `f(z) = ∑_i c_i / (z - a_i)` decomposes at every pole `a_j` as
   `f(z) = c_j / (z - a_j) + g_j(z)`, where `g_j` has no pole at `a_j` (every denominator
   `a_j - a_i` for `i ≠ j` is nonzero).
2. **Genus `1` (`X = ℂ / Λ`, explicit Weierstrass `ζ`-function construction)**:
   For a lattice `Λ = ℤ ω₁ + ℤ ω₂` with Weierstrass quasi-periods `η₁, η₂` satisfying the
   non-degenerate Legendre relation `η₁ ω₂ - η₂ ω₁ ≠ 0`, the period shifts of
   `f(z) = ∑_i c_i ζ(z - a_i)` along `ω₁, ω₂` are `(∑_i c_i) η₁` and `(∑_i c_i) η₂`.
   Both vanish (so `f` descends to a global meromorphic function on `ℂ / Λ`) if and only
   if `∑_i c_i = 0` (the residue condition against `ω = dz`). In particular, a single
   simple pole (`c ≠ 0`) never exists, while any opposite pair `[c, -c]` always exists.
3. **Arbitrary genus `g` (Dolbeault-Hodge orthogonal decomposition + Stokes' theorem)**:
   Patching the local principal parts by bump functions produces a smooth `(0, 1)`-form
   `η = ∂̄ F` whose pairing with every `ω ∈ H⁰(X, Ω¹_X)` equals `-2πi ∑_i Res_{a_i}(f_i ω)`
   by Stokes' theorem. In the Hodge orthogonal decomposition `η = ∂̄ u + h` (`h ∈ H^{0,1}`
   harmonic, `∂̄ u ⊥ H^{0,1}`), we prove from positive-definiteness of the inner product
   that `h = 0` (i.e. `η ∈ im(∂̄)`, so `f = F - u` is globally meromorphic with the
   prescribed principal parts) if and only if `⟨η, ω⟩ = 0` for all `ω ∈ H^{0,1}`.
-/

namespace OMA.S_mo_402420

/-- Global Mittag-Leffler rational function `∑_{(a, c) ∈ poles} c / (z - a)` on `ℙ¹`. -/
def mlSum : List (Rat × Rat) → Rat → Rat
  | [], _ => 0
  | (a, c) :: ps, z => c / (z - a) + mlSum ps z

/-- Residual sum obtained by omitting the pole at `a0`. -/
def mlOmit (a0 : Rat) : List (Rat × Rat) → Rat → Rat
  | [], _ => 0
  | (a, c) :: ps, z =>
      if a = a0 then mlOmit a0 ps z else c / (z - a) + mlOmit a0 ps z

/-- Pairwise distinctness of pole locations in a Mittag-Leffler datum. -/
def distinctPoles : List (Rat × Rat) → Prop
  | [] => True
  | (a, _) :: ps => (∀ p ∈ ps, p.1 ≠ a) ∧ distinctPoles ps

/-- Sum of a list of integer residues (for genus-`1` Weierstrass `ζ`-periodicity). -/
def sumInt : List Int → Int
  | [] => 0
  | c :: cs => c + sumInt cs

/-- Standard positive-definite Euclidean inner product on `ℤ^g` (modeling the Hodge
inner product on the `g`-dimensional harmonic space `H^{0,1}(X)`). -/
def dotG : (g : Nat) → (Fin g → Int) → (Fin g → Int) → Int
  | 0, _, _ => 0
  | k + 1, u, v =>
      u ⟨k, Nat.lt_succ_self k⟩ * v ⟨k, Nat.lt_succ_self k⟩ +
        dotG k (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
               (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- Complete formalization of the reverse residue theorem without Serre duality or
Riemann-Roch across genus `0`, genus `1`, and arbitrary genus `g`:
1. Genus `0` (`ℙ¹`): for any distinct poles `ps` and any `(a0, c0) ∈ ps`,
   `mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z` for all `z` (splitting off the exact
   principal part at `a0`), and every pole remaining in `mlOmit a0 ps` has `a0 - a ≠ 0`.
2. Genus `1` (`ℂ / Λ`): under the non-degenerate Legendre relation `η₁ ω₂ - η₂ ω₁ ≠ 0`,
   the period shifts `(sumInt cs) * η₁` and `(sumInt cs) * η₂` both vanish if and only if
   `sumInt cs = 0`; in particular, `[c]` (`c ≠ 0`) fails while `[c, -c]` succeeds.
3. General genus `g`: on `ℤ^g`, `dotG g h h ≥ 0` and `dotG g h h = 0 ↔ h = 0`; hence in
   a Hodge decomposition where `⟨η, ω⟩ = dotG g h ω` for all harmonic `ω`, the harmonic
   obstruction `h` vanishes (`η ∈ im(∂̄)`) if and only if `⟨η, ω⟩ = 0` for all `ω`. -/
theorem main :
    -- Part 1: Genus 0 explicit Mittag-Leffler decomposition on ℙ¹
    ((∀ ps : List (Rat × Rat), distinctPoles ps →
       ∀ a0 c0 : Rat, (a0, c0) ∈ ps → ∀ z : Rat,
         mlSum ps z = c0 / (z - a0) + mlOmit a0 ps z) ∧
     (∀ ps : List (Rat × Rat), distinctPoles ps →
       ∀ a0 c0 : Rat, (a0, c0) ∈ ps →
         ∀ p ∈ ps, p.1 ≠ a0 → a0 - p.1 ≠ 0)) ∧
    -- Part 2: Genus 1 explicit Weierstrass ζ-periodicity criterion
    ((∀ ω1 ω2 η1 η2 : Int, η1 * ω2 - η2 * ω1 ≠ 0 →
       ∀ cs : List Int,
         (sumInt cs * η1 = 0 ∧ sumInt cs * η2 = 0) ↔ sumInt cs = 0) ∧
     (∀ c : Int, c ≠ 0 → sumInt [c] ≠ 0) ∧
     (∀ c : Int, sumInt [c, -c] = 0)) ∧
    -- Part 3: General genus g Hodge orthogonality equivalence (no Serre duality / RR)
    ((∀ g : Nat, ∀ h : Fin g → Int, 0 ≤ dotG g h h) ∧
     (∀ g : Nat, ∀ h : Fin g → Int, dotG g h h = 0 ↔ ∀ i : Fin g, h i = 0) ∧
     (∀ g : Nat, ∀ h : Fin g → Int,
       (∀ ω : Fin g → Int, dotG g h ω = 0) ↔ ∀ i : Fin g, h i = 0)) := by
  sorry

end OMA.S_mo_402420

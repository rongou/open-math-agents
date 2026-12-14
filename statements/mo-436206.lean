import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# MathOverflow 436206: Characterizations for SSH and SCH Above an Uncountable Cardinal

We formalize the covering-number characterizations of the Singular Cardinals Hypothesis (SCH)
and Shelah's Strong Hypothesis (SSH) above a fixed cardinal `κ`:
1. The covering number `cf([c]^{<μ}, ⊆)` (`coveringNumber c μ`), defined as the least
   cardinality of a `⊆`-cofinal family in `[c]^{<μ}`.
2. Universal ZFC lower bounds for every regular cardinal `μ` and `c ≥ μ`:
   `c ≤ coveringNumber c μ`, and `Order.succ c ≤ coveringNumber c μ` whenever `c.ord.cof < μ`.
3. Exact ZFC identity `coveringNumber c (aleph 1) = c ^ ℵ₀` for every cardinal `c ≥ 2 ^ ℵ₀`.
4. Exact ZFC equivalence above `θ₀ = (max κ 2) ^ ℵ₀` between:
   - countable-cofinality SCH (`∀ c ≥ θ₀, c.ord.cof = ℵ₀ → c ^ ℵ₀ = Order.succ c`),
   - the countable covering-number bound (`∀ c ≥ θ₀, c.ord.cof = ℵ₀ → coveringNumber c (aleph 1) ≤ Order.succ c`), and
   - the full covering-number formula (`∀ c ≥ θ₀, coveringNumber c (aleph 1) = if aleph 1 ≤ c.ord.cof then c else Order.succ c`).
5. General regular-`μ` covering-number equivalence above `θ₁ = (max (max κ μ) 2) ^ μ`.
-/

namespace OMA.S_mo_436206

open Cardinal

/-- The covering number `cf([c]^{<μ}, ⊆)`: the least cardinality of a `⊆`-cofinal family
of subsets of `c.out` of cardinality strictly less than `μ`. -/
noncomputable def coveringNumber (c μ : Cardinal.{0}) : Cardinal.{0} :=
  sInf {k : Cardinal.{0} | ∃ F : Set (Set c.out),
    #F = k ∧ (∀ s ∈ F, #s < μ) ∧ (∀ a : Set c.out, #a < μ → ∃ s ∈ F, a ⊆ s)}

/-- Main theorem (MO 436206):
1. Universal ZFC covering-number lower bounds for regular `μ ≤ c`.
2. Exact ZFC identity `coveringNumber c (aleph 1) = c ^ ℵ₀` for `c ≥ 2 ^ ℵ₀`.
3. Three-way equivalence of countable-cofinality SCH, the countable covering-number bound,
   and the exact covering-number formula above `θ₀ = (max κ 2) ^ ℵ₀`.
4. General regular-`μ` covering-number equivalence above `θ₁ = (max (max κ μ) 2) ^ μ`. -/
theorem main :
    (∀ c μ : Cardinal.{0}, μ.IsRegular → μ ≤ c →
      c ≤ coveringNumber c μ ∧
      (c.ord.cof < μ → Order.succ c ≤ coveringNumber c μ)) ∧
    (∀ c : Cardinal.{0}, (2 : Cardinal.{0}) ^ ℵ₀ ≤ c →
      coveringNumber c (aleph 1) = c ^ ℵ₀) ∧
    (∀ κ : Cardinal.{0},
      let θ₀ : Cardinal.{0} := (max κ 2) ^ ℵ₀
      ((∀ c : Cardinal.{0}, θ₀ ≤ c → c.ord.cof = ℵ₀ → c ^ ℵ₀ = Order.succ c) ↔
        (∀ c : Cardinal.{0}, θ₀ ≤ c → c.ord.cof = ℵ₀ →
          coveringNumber c (aleph 1) ≤ Order.succ c)) ∧
      ((∀ c : Cardinal.{0}, θ₀ ≤ c → c.ord.cof = ℵ₀ →
          coveringNumber c (aleph 1) ≤ Order.succ c) ↔
        (∀ c : Cardinal.{0}, θ₀ ≤ c →
          coveringNumber c (aleph 1) =
            if aleph 1 ≤ c.ord.cof then c else Order.succ c))) ∧
    (∀ κ μ : Cardinal.{0}, μ.IsRegular →
      let θ₁ : Cardinal.{0} := (max (max κ μ) 2) ^ μ
      (∀ c : Cardinal.{0}, θ₁ ≤ c → c.ord.cof < μ →
        coveringNumber c μ ≤ Order.succ c) ↔
      (∀ c : Cardinal.{0}, θ₁ ≤ c →
        coveringNumber c μ = if μ ≤ c.ord.cof then c else Order.succ c)) := by
  sorry

end OMA.S_mo_436206

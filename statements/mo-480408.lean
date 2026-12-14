import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval

/-!
# Gaps in sumsets and difference sets (mo-480408)

This file formalizes structural obstructions and sharp multi-scale constructions
for both parts of the additive combinatorics question on large gaps in
`3S - 3S` and in signed subset sums `S_Y = [-N, N] ∩ {∑_{y ∈ Y} a_y y : a_y ∈ {-1, 0, 1}}`:

1. **Part (a) — Structural obstructions on `S` from a gap in `3S - 3S`**:
   - For nonempty `S`, `S - S ⊆ 3S - 3S`, and `3S - 3S` is symmetric around `0`.
   - **Progression obstruction**: if `3S - 3S` avoids an interval `[g, g + L - 1]`
     (`g ≥ 1`, `L ≥ 1`), then `S` cannot contain an arithmetic progression of
     step `1 ≤ d ≤ L` and length `r` with `g + L - 1 ≤ 3 * (r - 1) * d`.
   - **Cardinality / density bound**: if `S ⊆ [1, N]` and `3S - 3S` avoids
     `[g, g + L - 1]` (`g ≥ 1`, `L ≥ 1`), then `2 * S.card ≤ N + g`, and if some
     `s ∈ S` satisfies `s + g + L - 1 ≤ N` then `S.card + L ≤ N`.

2. **Part (a) — Scale-lifting (block-union) construction**:
   - For any block size `B ≥ 1`, any finite set `S'`, and any `m₀ ∉ 3S' - 3S'`,
     the lifted union of length-`B` intervals `blowupSet B S'` at scale `7B` has
     cardinality `B * S'.card`, while `3S - 3S` completely avoids the interval
     `[7 B m₀ - 4 B - 2, 7 B m₀ + 4 B + 2]` of length `8 B + 5`.
   - In particular, taking `S' = {7 j | 0 ≤ j < K}` (`K ≥ 1`) gives a concrete
     set `S ⊆ [1, 49 B K]` of size `B * K` whose `3S - 3S` has a gap of length
     `8 B + 5` inside `[1, 49 B K]`.

3. **Part (b) — Greedy jump obstruction for signed subset sums `S_Y`**:
   - For any list `ys : List ℤ` of positive integers with `ys.Nodup` (or any
     finite list of positive integers) satisfying the greedy gap condition
     `ys[i] ≤ 2 * (sum of earlier elements) + L` (`L ≥ 1`), every interval
     `[g, g + L - 1] ⊆ [-ys.sum, ys.sum]` intersects the signed subset sums of `ys`.
   - **Corollary for `S_Y`**: if `signedSums Y` avoids an interval
     `[g, g + L - 1]` with `g ≥ 1` and `L ≥ 1`, then the sum of all elements of
     `Y` in `(0, L]` is strictly less than `g + L - 1`.

4. **Part (b) — Sharp multi-scale construction**:
   - For any finite set `Y₁` of positive integers with sum `T = ∑ y ∈ Y₁, y`,
     any `L ≥ 1`, and any finite set `Y₂` of multiples of `D = 2 T + L + 1`,
     the signed subset sums `signedSums (Y₁ ∪ Y₂)` completely avoid the gap
     `[T + 1, T + L]` of length `L`.
-/

namespace OMA.S_mo_480408

/-- The 3-fold difference set `3S - 3S = {a₁ + a₂ + a₃ - (a₄ + a₅ + a₆) | aᵢ ∈ S}`. -/
def threeDiff (S : Finset ℤ) : Set ℤ :=
  { z : ℤ | ∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ a₃ ∈ S, ∃ a₄ ∈ S, ∃ a₅ ∈ S, ∃ a₆ ∈ S,
      z = a₁ + a₂ + a₃ - (a₄ + a₅ + a₆) }

/-- The signed subset sums `{∑ y ∈ Y, a y * y | ∀ y ∈ Y, a y ∈ {-1, 0, 1}}`. -/
def signedSums (Y : Finset ℤ) : Set ℤ :=
  { z : ℤ | ∃ a : ℤ → ℤ, (∀ y ∈ Y, a y = -1 ∨ a y = 0 ∨ a y = 1) ∧
      z = ∑ y ∈ Y, a y * y }

/-- The scale-`7B` block blow-up `⋃_{k ∈ S'} {7 B k + r | 1 ≤ r ≤ B}`. -/
def blowupSet (B : ℕ) (S' : Finset ℤ) : Finset ℤ :=
  S'.biUnion fun k => (Finset.Icc (1 : ℤ) (B : ℤ)).image fun r => 7 * (B : ℤ) * k + r

theorem main :
    -- (1a) Monotonicity (S - S ⊆ 3S - 3S for nonempty S) and symmetry of 3S - 3S.
    (∀ S : Finset ℤ,
        (S.Nonempty → ∀ a ∈ S, ∀ b ∈ S, a - b ∈ threeDiff S) ∧
        (∀ z : ℤ, z ∈ threeDiff S ↔ -z ∈ threeDiff S)) ∧
    -- (1b) Arithmetic progression obstruction from a gap in 3S - 3S.
    (∀ (S : Finset ℤ) (g L : ℤ), 1 ≤ g → 1 ≤ L →
        (∀ x : ℤ, g ≤ x → x ≤ g + L - 1 → x ∉ threeDiff S) →
        ∀ (a d : ℤ) (r : ℕ), 1 ≤ d → d ≤ L →
          (∀ j : ℕ, j < r → a + (j : ℤ) * d ∈ S) →
          g + L - 1 ≤ 3 * ((r : ℤ) - 1) * d → False) ∧
    -- (1c) Density / cardinality bounds for S ⊆ [1, N] when 3S - 3S avoids [g, g + L - 1].
    (∀ (S : Finset ℤ) (N : ℕ) (g L : ℤ), 1 ≤ g → 1 ≤ L →
        (∀ s ∈ S, 1 ≤ s ∧ s ≤ (N : ℤ)) →
        (∀ x : ℤ, g ≤ x → x ≤ g + L - 1 → x ∉ threeDiff S) →
        (2 * (S.card : ℤ) ≤ (N : ℤ) + g) ∧
        (∀ s ∈ S, s + g + L - 1 ≤ (N : ℤ) → (S.card : ℤ) + L ≤ (N : ℤ))) ∧
    -- (2a) General scale-lifting construction for part (a).
    (∀ (B : ℕ) (S' : Finset ℤ) (m₀ : ℤ), 1 ≤ B → m₀ ∉ threeDiff S' →
        (blowupSet B S').card = B * S'.card ∧
        ∀ x : ℤ, 7 * (B : ℤ) * m₀ - 4 * (B : ℤ) - 2 ≤ x →
          x ≤ 7 * (B : ℤ) * m₀ + 4 * (B : ℤ) + 2 →
          x ∉ threeDiff (blowupSet B S')) ∧
    -- (2b) Concrete thick instantiation inside [1, 49 B K] with gap of length 8B + 5.
    (∀ (B K : ℕ), 1 ≤ B → 1 ≤ K →
        ∃ S : Finset ℤ,
          (∀ s ∈ S, 1 ≤ s ∧ s ≤ 49 * (B : ℤ) * (K : ℤ)) ∧
          S.card = B * K ∧
          ∀ x : ℤ, 3 * (B : ℤ) - 2 ≤ x → x ≤ 11 * (B : ℤ) + 2 → x ∉ threeDiff S) ∧
    -- (3a) Greedy coverage theorem for signed subset sums: if every step obeys
    --      y_k ≤ 2 * (sum of earlier elements) + L, then no gap of length L exists in [-T, T].
    (∀ (ys : List ℤ) (L : ℤ), 1 ≤ L →
        (∀ y ∈ ys, 0 < y) →
        (∀ (i : ℕ) (hi : i < ys.length),
          ys[i] ≤ 2 * (ys.take i).sum + L) →
        ∀ g : ℤ, -ys.sum ≤ g → g + L - 1 ≤ ys.sum →
          ∃ x : ℤ, g ≤ x ∧ x ≤ g + L - 1 ∧
            ∃ cs : List ℤ, cs.length = ys.length ∧
              (∀ c ∈ cs, c = -1 ∨ c = 0 ∨ c = 1) ∧
              x = (List.zipWith (· * ·) cs ys).sum) ∧
    -- (3b) Structural obstruction for part (b): if signedSums Y avoids [g, g + L - 1]
    --      (g ≥ 1, L ≥ 1), then the sum of elements of Y in (0, L] is < g + L - 1.
    (∀ (Y : Finset ℤ) (g L : ℤ), 1 ≤ g → 1 ≤ L →
        (∀ x : ℤ, g ≤ x → x ≤ g + L - 1 → x ∉ signedSums Y) →
        ∑ y ∈ Y.filter (fun y => 0 < y ∧ y ≤ L), y < g + L - 1) ∧
    -- (4) Sharp multi-scale construction for part (b): Y = Y₁ ∪ Y₂ where every y ∈ Y₂
    --     is a multiple of 2T + L + 1 produces a gap [T + 1, T + L] in signedSums Y.
    (∀ (Y₁ Y₂ : Finset ℤ) (L : ℤ), 1 ≤ L →
        (∀ y ∈ Y₁, 0 ≤ y) →
        (let T := ∑ y ∈ Y₁, y
         ∀ y ∈ Y₂, (2 * T + L + 1) ∣ y) →
        let T := ∑ y ∈ Y₁, y
        ∀ x : ℤ, T + 1 ≤ x → x ≤ T + L → x ∉ signedSums (Y₁ ∪ Y₂)) := by
  sorry

end OMA.S_mo_480408

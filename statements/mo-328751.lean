import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Discrepancy of the Halton Set

This file formalizes the mathematical content of MathOverflow question 328751
(Discrepancy of the Halton set):

1. Sequence-set equivalence for Halton prefixes: for every dimension `s >= 1` and
   bases `bases i >= 2`, the Halton sequence `haltonSeq s bases` takes values in
   `[0, 1)^s` and is injective (no repeated points), while the Niederreiter star
   discrepancy `starDiscrepancy` of any `N`-point configuration is invariant under
   all permutations of its points.
2. General-`N` star discrepancy bound for the 1D Halton (van der Corput) prefix:
   for every base `b >= 2` and `N >= 1`,
   `starDiscrepancy <= digitSum b N / N`, where `digitSum b N <= (b - 1) * m`
   whenever `N < b ^ m`.
3. Exact star discrepancy at powers of the base: for `N = b ^ k`, the `N`-point
   1D Halton prefix has star discrepancy exactly `1 / b ^ k`.
4. Fixed-`N` 1D Hammersley (uniform) point set: for every `N >= 1`, the set
   `{n / N : 0 <= n < N}` has star discrepancy exactly `1 / N` without any
   logarithmic factor.
5. Exact `(0, k, 2)`-net equipartition of the 2D Hammersley set: for every `b >= 2`,
   `k >= 0`, `r <= k`, `a < b ^ r`, and `c < b ^ (k - r)`, every elementary `b`-adic
   rectangle `[a / b^r, (a+1) / b^r) x [c / b^(k-r), (c+1) / b^(k-r))` of area
   `1 / b^k` contains exactly one point of `hammersley2D b (b ^ k)`.
-/

namespace OMA.S_mo_328751

/-- The base-`b` radical-inverse (van der Corput) map `phi_b : N -> [0, 1)`. -/
noncomputable def radicalInverse (b : ℕ) (n : ℕ) : ℝ :=
  if _ : 2 ≤ b then
    if n = 0 then 0
    else ((n % b : ℕ) : ℝ) / (b : ℝ) + radicalInverse b (n / b) / (b : ℝ)
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

/-- Sum of base-`b` digits of a natural number `n`. -/
def digitSum (b : ℕ) (n : ℕ) : ℕ :=
  if _ : 2 ≤ b then
    if n = 0 then 0
    else n % b + digitSum b (n / b)
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

/-- The `s`-dimensional Halton sequence with coordinate bases `bases`. -/
noncomputable def haltonSeq (s : ℕ) (bases : Fin s → ℕ) (n : ℕ) : Fin s → ℝ :=
  fun i => radicalInverse (bases i) n

/-- The `N`-point 2-dimensional Hammersley set in base `b`. -/
noncomputable def hammersley2D (b N : ℕ) (n : Fin N) : Fin 2 → ℝ :=
  fun i => if i = 0 then (n.val : ℝ) / (N : ℝ) else radicalInverse b n.val

/-- Number of points of `pts` lying in the anchored box `prod_i [0, u_i)`. -/
noncomputable def boxCount {s N : ℕ} (pts : Fin N → Fin s → ℝ) (u : Fin s → ℝ) : ℕ :=
  letI := Classical.decPred (fun n : Fin N => ∀ i : Fin s, pts n i < u i)
  (Finset.univ.filter (fun n : Fin N => ∀ i : Fin s, pts n i < u i)).card

/-- The Niederreiter star discrepancy `D_N^*(pts)` of an `N`-point configuration in `[0, 1]^s`. -/
noncomputable def starDiscrepancy {s N : ℕ} (pts : Fin N → Fin s → ℝ) : ℝ :=
  sSup { d : ℝ | ∃ u : Fin s → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
    d = |(boxCount pts u : ℝ) / (N : ℝ) - ∏ i : Fin s, u i| }

/-- Main theorem on the discrepancy of the Halton sequence, Halton prefixes as sets,
and the Hammersley point set. -/
theorem main :
    (∀ (s : ℕ) (bases : Fin s → ℕ), 1 ≤ s → (∀ i, 2 ≤ bases i) →
      (∀ n i, 0 ≤ haltonSeq s bases n i ∧ haltonSeq s bases n i < 1) ∧
      Function.Injective (haltonSeq s bases)) ∧
    (∀ (s N : ℕ) (pts : Fin N → Fin s → ℝ) (σ : Equiv.Perm (Fin N)),
      starDiscrepancy (pts ∘ σ) = starDiscrepancy pts) ∧
    (∀ (b N : ℕ), 2 ≤ b → 1 ≤ N →
      starDiscrepancy (fun n : Fin N => haltonSeq 1 (fun _ => b) n.val) ≤
        (digitSum b N : ℝ) / (N : ℝ) ∧
      ∀ m : ℕ, N < b ^ m → digitSum b N ≤ (b - 1) * m) ∧
    (∀ (b k : ℕ), 2 ≤ b →
      starDiscrepancy (fun n : Fin (b ^ k) => haltonSeq 1 (fun _ => b) n.val) =
        1 / ((b ^ k : ℕ) : ℝ)) ∧
    (∀ (N : ℕ), 1 ≤ N →
      starDiscrepancy (fun n : Fin N => fun _ : Fin 1 => (n.val : ℝ) / (N : ℝ)) =
        1 / (N : ℝ)) ∧
    (∀ (b k r a c : ℕ), 2 ≤ b → r ≤ k → a < b ^ r → c < b ^ (k - r) →
      ∃! n : Fin (b ^ k),
        (a : ℝ) / ((b ^ r : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 0 ∧
        hammersley2D b (b ^ k) n 0 < ((a + 1 : ℕ) : ℝ) / ((b ^ r : ℕ) : ℝ) ∧
        (c : ℝ) / ((b ^ (k - r) : ℕ) : ℝ) ≤ hammersley2D b (b ^ k) n 1 ∧
        hammersley2D b (b ^ k) n 1 < ((c + 1 : ℕ) : ℝ) / ((b ^ (k - r) : ℕ) : ℝ)) := by
  sorry

end OMA.S_mo_328751

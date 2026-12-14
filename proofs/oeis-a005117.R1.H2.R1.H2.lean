-- Credit: @MBimrose
import OMAReductions.R_oeis_a005117_R1_H2_R1

/-!
# `oeis-a005117.R1.H2.R1.H2` — the finite Lucas step `15 ≤ n ≤ 30`, sorry-free

Objective: `OMA.R_oeis_a005117_R1_H2_R1.H2`, i.e.
`∀ n, 15 ≤ n → n ≤ 30 → ∃ b ∈ primeBases n, b ≤ (n + 3) * (n + 4)`.

For each of the 16 values of `n` we exhibit one base `b` with `coeff (n-1) < b ≤ (n+3)*(n+4)`
whose `primeBases` polynomial `p_n(b) = ∑_{i<n} coeff i * b^i` is prime.  The 16 polynomials are
`Nat.Prime` facts, certified by the Lucas criterion over completely factored `p_n(b) - 1`,
recursively down to primes below `4000`.

## Provenance (explicit, per the originality ruling)

* **Modexp / Lucas core (this file, namespace `OMA.A005117H2Proof`): written independently inside
  this project from the algorithm specification.**  `mpF` is a fuel-driven binary
  square-and-multiply defined by structural recursion on its *fuel* argument (so the kernel can
  evaluate it), `mp m a e := mpF m a (e+1) e`, `mpF_eq` proves `mpF m a k e = a^e % m` for every
  `e < 2^k` (hence for arbitrary `e` via `mp_eq`), and `lucas_prime` is the List-factor Lucas
  sufficiency lemma proved against Mathlib's `lucas_primality`.  Nothing here is copied or
  paraphrased from any pre-existing solution of this statement, in particular not from the
  withdrawn earlier attempt at this step or from the repository's `reductions/` material.
* **Coefficient / polynomial layer (namespace `OMA.A005117CoeffLayerV2`, pasted verbatim with
  credit):** derived independently inside this project; its route is the counting criterion
  `coeff_of_count` together with `Nat.nth_count`, not the minimality/`sInf` route, and a
  line-by-line comparison against the withdrawn earlier attempt found none of its 265 substantive
  lines there.
* **Certificate data (witnesses / factorisations):** produced by a separate off-line computation
  inside this project, independently re-checked by a second script
  (`CHECK_OK n_values=16 rows=100 all_miller_rabin_and_lucas_conditions_hold=True`, i.e. a fresh
  32-round Miller-Rabin and Lucas-condition check of every node and every claimed factor), and
  re-validated once more by the generator that emitted the Lean below, which re-computes every
  `p_n(b)` from its (`n`, `b`) pair, checks every stated factorisation `∏ q^e = N - 1`, checks
  every factor by an independent primality test, extends each chain to a complete Pratt closure
  below `4000`, and recomputes the least witness of every added node.

No `sorry`, no extra axioms, no `native_decide`.
-/

/-!
# `oeis-a005117.R1.H2` — coefficient/polynomial layer, clean-room version 2

Helper layer for the step `oeis-a005117.R1.H2.R1.H2` (`15 ≤ n ≤ 30`, with headroom to `n = 40`).

## Provenance and method

The coefficient `coeff k = Nat.nth (fun m => 0 < m ∧ Squarefree m) k` is the `k`-th squarefree
positive integer.  The values below were computed independently for this file from the Möbius
function (`sum_{d^2 | m} μ(d) = [m squarefree]`, cross-checked against a sieve) and are the
mathematics; the Lean proofs are a *counting* argument, deliberately not the minimality/`sInf`
route used in `proofs/oeis-a005117.R1.H2.R1.H1.lean`:

* `Nat.nth_count` says `Nat.nth p (Nat.count p v) = v` for any `v` with `p v`, so
  `coeff k = v` follows from the two *decidable* facts `isSqf v` and `Nat.count isSqf v = k`
  (the count of squarefree numbers strictly below `v`).  No `sInf`, no `interval_cases`, no
  per-gap square-divisor bookkeeping: the arithmetic is discharged by kernel evaluation of the
  counting function itself (see `coeff_of_count` and the `coeff_k` family).
* `pval` is the polynomial `∑ i < k, coeff i * b^i` as it appears in `primeBases`; the unfolding
  lemmas `pval_k` are one flat `simp [pval, Finset.sum_range_succ, coeff_…]` per `k` (no
  `pval_{k-1}` recursion chain), and `pval_split` gives the block decomposition
  `pval b (k+m) = pval b k + b^k * (tail)` for a chunked proof.
* `window` is proved from monotonicity (`coeff (n-1) ≤ coeff 39 = 65 < (n+3)*(n+4)` for the
  whole range) rather than by a case table.

Everything is public in `OMA.A005117CoeffLayerV2`; a step file may `import` it or paste it.
Compiles with `lake env lean proofs/oeis-a005117.R1.H2.coeff_v2.lean`: rc 0, ~20 s, no warnings.
-/

open OMA.S_oeis_a005117

namespace OMA.A005117CoeffLayerV2

/-- `m` is a positive squarefree number. -/
def isSqf (m : ℕ) : Prop := 0 < m ∧ Squarefree m

instance decidablePredIsSqf : DecidablePred isSqf := fun m =>
  inferInstanceAs (Decidable (0 < m ∧ Squarefree m))

theorem isSqf_iff {m : ℕ} : isSqf m ↔ 0 < m ∧ Squarefree m := Iff.rfl

/-- The predicate defining `coeff` is definitionally `isSqf`. -/
theorem coeff_eq_nth (k : ℕ) : coeff k = Nat.nth isSqf k := rfl

/-- There are infinitely many positive squarefree numbers: each prime is one. -/
theorem infinite_sqf : {m : ℕ | isSqf m}.Infinite :=
  Nat.infinite_setOfPred_prime.mono fun _ hp => ⟨hp.pos, hp.squarefree⟩

/-- **The counting criterion.**  If `v` is a positive squarefree number and exactly `k`
squarefree numbers lie strictly below `v`, then `coeff k = v`. -/
theorem coeff_of_count (k v : ℕ) (hv : isSqf v) (hc : Nat.count isSqf v = k) : coeff k = v := by
  have h := Nat.nth_count (p := isSqf) (n := v) hv
  rw [hc] at h
  exact h

theorem coeff_strictMono : StrictMono coeff := Nat.nth_strictMono infinite_sqf

theorem coeff_isSqf (k : ℕ) : isSqf (coeff k) := Nat.nth_mem_of_infinite infinite_sqf k

theorem coeff_pos (k : ℕ) : 0 < coeff k := (coeff_isSqf k).1

theorem coeff_squarefree (k : ℕ) : Squarefree (coeff k) := (coeff_isSqf k).2

/-! ### The coefficients -/

/-- The 0-th squarefree number (0-indexed) is 1: 1 itself is squarefree, and 0
squarefree numbers lie below it. -/
theorem coeff_0 : coeff 0 = 1 :=
  coeff_of_count 0 1 (by decide +kernel) (by decide +kernel)

/-- The 1-th squarefree number (0-indexed) is 2: 2 itself is squarefree, and 1
squarefree numbers lie below it. -/
theorem coeff_1 : coeff 1 = 2 :=
  coeff_of_count 1 2 (by decide +kernel) (by decide +kernel)

/-- The 2-th squarefree number (0-indexed) is 3: 3 itself is squarefree, and 2
squarefree numbers lie below it. -/
theorem coeff_2 : coeff 2 = 3 :=
  coeff_of_count 2 3 (by decide +kernel) (by decide +kernel)

/-- The 3-th squarefree number (0-indexed) is 5: 5 itself is squarefree, and 3
squarefree numbers lie below it. -/
theorem coeff_3 : coeff 3 = 5 :=
  coeff_of_count 3 5 (by decide +kernel) (by decide +kernel)

/-- The 4-th squarefree number (0-indexed) is 6: 6 itself is squarefree, and 4
squarefree numbers lie below it. -/
theorem coeff_4 : coeff 4 = 6 :=
  coeff_of_count 4 6 (by decide +kernel) (by decide +kernel)

/-- The 5-th squarefree number (0-indexed) is 7: 7 itself is squarefree, and 5
squarefree numbers lie below it. -/
theorem coeff_5 : coeff 5 = 7 :=
  coeff_of_count 5 7 (by decide +kernel) (by decide +kernel)

/-- The 6-th squarefree number (0-indexed) is 10: 10 itself is squarefree, and 6
squarefree numbers lie below it. -/
theorem coeff_6 : coeff 6 = 10 :=
  coeff_of_count 6 10 (by decide +kernel) (by decide +kernel)

/-- The 7-th squarefree number (0-indexed) is 11: 11 itself is squarefree, and 7
squarefree numbers lie below it. -/
theorem coeff_7 : coeff 7 = 11 :=
  coeff_of_count 7 11 (by decide +kernel) (by decide +kernel)

/-- The 8-th squarefree number (0-indexed) is 13: 13 itself is squarefree, and 8
squarefree numbers lie below it. -/
theorem coeff_8 : coeff 8 = 13 :=
  coeff_of_count 8 13 (by decide +kernel) (by decide +kernel)

/-- The 9-th squarefree number (0-indexed) is 14: 14 itself is squarefree, and 9
squarefree numbers lie below it. -/
theorem coeff_9 : coeff 9 = 14 :=
  coeff_of_count 9 14 (by decide +kernel) (by decide +kernel)

/-- The 10-th squarefree number (0-indexed) is 15: 15 itself is squarefree, and 10
squarefree numbers lie below it. -/
theorem coeff_10 : coeff 10 = 15 :=
  coeff_of_count 10 15 (by decide +kernel) (by decide +kernel)

/-- The 11-th squarefree number (0-indexed) is 17: 17 itself is squarefree, and 11
squarefree numbers lie below it. -/
theorem coeff_11 : coeff 11 = 17 :=
  coeff_of_count 11 17 (by decide +kernel) (by decide +kernel)

/-- The 12-th squarefree number (0-indexed) is 19: 19 itself is squarefree, and 12
squarefree numbers lie below it. -/
theorem coeff_12 : coeff 12 = 19 :=
  coeff_of_count 12 19 (by decide +kernel) (by decide +kernel)

/-- The 13-th squarefree number (0-indexed) is 21: 21 itself is squarefree, and 13
squarefree numbers lie below it. -/
theorem coeff_13 : coeff 13 = 21 :=
  coeff_of_count 13 21 (by decide +kernel) (by decide +kernel)

/-- The 14-th squarefree number (0-indexed) is 22: 22 itself is squarefree, and 14
squarefree numbers lie below it. -/
theorem coeff_14 : coeff 14 = 22 :=
  coeff_of_count 14 22 (by decide +kernel) (by decide +kernel)

/-- The 15-th squarefree number (0-indexed) is 23: 23 itself is squarefree, and 15
squarefree numbers lie below it. -/
theorem coeff_15 : coeff 15 = 23 :=
  coeff_of_count 15 23 (by decide +kernel) (by decide +kernel)

/-- The 16-th squarefree number (0-indexed) is 26: 26 itself is squarefree, and 16
squarefree numbers lie below it. -/
theorem coeff_16 : coeff 16 = 26 :=
  coeff_of_count 16 26 (by decide +kernel) (by decide +kernel)

/-- The 17-th squarefree number (0-indexed) is 29: 29 itself is squarefree, and 17
squarefree numbers lie below it. -/
theorem coeff_17 : coeff 17 = 29 :=
  coeff_of_count 17 29 (by decide +kernel) (by decide +kernel)

/-- The 18-th squarefree number (0-indexed) is 30: 30 itself is squarefree, and 18
squarefree numbers lie below it. -/
theorem coeff_18 : coeff 18 = 30 :=
  coeff_of_count 18 30 (by decide +kernel) (by decide +kernel)

/-- The 19-th squarefree number (0-indexed) is 31: 31 itself is squarefree, and 19
squarefree numbers lie below it. -/
theorem coeff_19 : coeff 19 = 31 :=
  coeff_of_count 19 31 (by decide +kernel) (by decide +kernel)

/-- The 20-th squarefree number (0-indexed) is 33: 33 itself is squarefree, and 20
squarefree numbers lie below it. -/
theorem coeff_20 : coeff 20 = 33 :=
  coeff_of_count 20 33 (by decide +kernel) (by decide +kernel)

/-- The 21-th squarefree number (0-indexed) is 34: 34 itself is squarefree, and 21
squarefree numbers lie below it. -/
theorem coeff_21 : coeff 21 = 34 :=
  coeff_of_count 21 34 (by decide +kernel) (by decide +kernel)

/-- The 22-th squarefree number (0-indexed) is 35: 35 itself is squarefree, and 22
squarefree numbers lie below it. -/
theorem coeff_22 : coeff 22 = 35 :=
  coeff_of_count 22 35 (by decide +kernel) (by decide +kernel)

/-- The 23-th squarefree number (0-indexed) is 37: 37 itself is squarefree, and 23
squarefree numbers lie below it. -/
theorem coeff_23 : coeff 23 = 37 :=
  coeff_of_count 23 37 (by decide +kernel) (by decide +kernel)

/-- The 24-th squarefree number (0-indexed) is 38: 38 itself is squarefree, and 24
squarefree numbers lie below it. -/
theorem coeff_24 : coeff 24 = 38 :=
  coeff_of_count 24 38 (by decide +kernel) (by decide +kernel)

/-- The 25-th squarefree number (0-indexed) is 39: 39 itself is squarefree, and 25
squarefree numbers lie below it. -/
theorem coeff_25 : coeff 25 = 39 :=
  coeff_of_count 25 39 (by decide +kernel) (by decide +kernel)

/-- The 26-th squarefree number (0-indexed) is 41: 41 itself is squarefree, and 26
squarefree numbers lie below it. -/
theorem coeff_26 : coeff 26 = 41 :=
  coeff_of_count 26 41 (by decide +kernel) (by decide +kernel)

/-- The 27-th squarefree number (0-indexed) is 42: 42 itself is squarefree, and 27
squarefree numbers lie below it. -/
theorem coeff_27 : coeff 27 = 42 :=
  coeff_of_count 27 42 (by decide +kernel) (by decide +kernel)

/-- The 28-th squarefree number (0-indexed) is 43: 43 itself is squarefree, and 28
squarefree numbers lie below it. -/
theorem coeff_28 : coeff 28 = 43 :=
  coeff_of_count 28 43 (by decide +kernel) (by decide +kernel)

/-- The 29-th squarefree number (0-indexed) is 46: 46 itself is squarefree, and 29
squarefree numbers lie below it. -/
theorem coeff_29 : coeff 29 = 46 :=
  coeff_of_count 29 46 (by decide +kernel) (by decide +kernel)

/-- The 30-th squarefree number (0-indexed) is 47: 47 itself is squarefree, and 30
squarefree numbers lie below it. -/
theorem coeff_30 : coeff 30 = 47 :=
  coeff_of_count 30 47 (by decide +kernel) (by decide +kernel)

/-- The 31-th squarefree number (0-indexed) is 51: 51 itself is squarefree, and 31
squarefree numbers lie below it. -/
theorem coeff_31 : coeff 31 = 51 :=
  coeff_of_count 31 51 (by decide +kernel) (by decide +kernel)

/-- The 32-th squarefree number (0-indexed) is 53: 53 itself is squarefree, and 32
squarefree numbers lie below it. -/
theorem coeff_32 : coeff 32 = 53 :=
  coeff_of_count 32 53 (by decide +kernel) (by decide +kernel)

/-- The 33-th squarefree number (0-indexed) is 55: 55 itself is squarefree, and 33
squarefree numbers lie below it. -/
theorem coeff_33 : coeff 33 = 55 :=
  coeff_of_count 33 55 (by decide +kernel) (by decide +kernel)

/-- The 34-th squarefree number (0-indexed) is 57: 57 itself is squarefree, and 34
squarefree numbers lie below it. -/
theorem coeff_34 : coeff 34 = 57 :=
  coeff_of_count 34 57 (by decide +kernel) (by decide +kernel)

/-- The 35-th squarefree number (0-indexed) is 58: 58 itself is squarefree, and 35
squarefree numbers lie below it. -/
theorem coeff_35 : coeff 35 = 58 :=
  coeff_of_count 35 58 (by decide +kernel) (by decide +kernel)

/-- The 36-th squarefree number (0-indexed) is 59: 59 itself is squarefree, and 36
squarefree numbers lie below it. -/
theorem coeff_36 : coeff 36 = 59 :=
  coeff_of_count 36 59 (by decide +kernel) (by decide +kernel)

/-- The 37-th squarefree number (0-indexed) is 61: 61 itself is squarefree, and 37
squarefree numbers lie below it. -/
theorem coeff_37 : coeff 37 = 61 :=
  coeff_of_count 37 61 (by decide +kernel) (by decide +kernel)

/-- The 38-th squarefree number (0-indexed) is 62: 62 itself is squarefree, and 38
squarefree numbers lie below it. -/
theorem coeff_38 : coeff 38 = 62 :=
  coeff_of_count 38 62 (by decide +kernel) (by decide +kernel)

/-- The 39-th squarefree number (0-indexed) is 65: 65 itself is squarefree, and 39
squarefree numbers lie below it. -/
theorem coeff_39 : coeff 39 = 65 :=
  coeff_of_count 39 65 (by decide +kernel) (by decide +kernel)

/-- The 40-th squarefree number (0-indexed) is 66: 66 itself is squarefree, and 40
squarefree numbers lie below it. -/
theorem coeff_40 : coeff 40 = 66 :=
  coeff_of_count 40 66 (by decide +kernel) (by decide +kernel)

/-! ### The search window -/

theorem coeff_le_sixty_five {n : ℕ} (h : n ≤ 39) : coeff n ≤ 65 := by
  have hmono : coeff n ≤ coeff 39 := coeff_strictMono.monotone h
  simpa only [coeff_39] using hmono

/-- The last coefficient of a length-`n` polynomial is below the window `(n+3)*(n+4)` inside
which the step searches for its base. -/
theorem window (n : ℕ) (h1 : 15 ≤ n) (h2 : n ≤ 40) : coeff (n - 1) < (n + 3) * (n + 4) := by
  have hle : coeff (n - 1) ≤ 65 := coeff_le_sixty_five (by omega)
  have hsq : 65 < (n + 3) * (n + 4) := by nlinarith
  omega

/-! ### The polynomial, as it appears in `primeBases` -/

/-- `∑ i < k, coeff i * b^i`, the hypothesis polynomial of `primeBases k`. -/
noncomputable def pval (b k : ℕ) : ℕ := ∑ i ∈ Finset.range k, coeff i * b ^ i

theorem pval_zero (b : ℕ) : pval b 0 = 0 := by simp [pval]

theorem pval_succ (b k : ℕ) : pval b (k + 1) = pval b k + coeff k * b ^ k := by
  simp only [pval, Finset.sum_range_succ]

/-- Block decomposition: split the sum after `k` terms. -/
theorem pval_split (b k m : ℕ) :
    pval b (k + m) = pval b k + b ^ k * ∑ i ∈ Finset.range m, coeff (i + k) * b ^ i := by
  rw [pval, pval, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

/-! ### Unfolded forms -/

theorem pval_1 (b : ℕ) : pval b 1 = 1 := by
  simp [pval, coeff_0]

theorem pval_2 (b : ℕ) : pval b 2 = 1 + 2 * b := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1]
  try ring

theorem pval_3 (b : ℕ) : pval b 3 = 1 + 2 * b + 3 * b^2 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2]
  try ring

theorem pval_4 (b : ℕ) : pval b 4 = 1 + 2 * b + 3 * b^2 + 5 * b^3 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3]
  try ring

theorem pval_5 (b : ℕ) : pval b 5 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4]
  try ring

theorem pval_6 (b : ℕ) : pval b 6 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5]
  try ring

theorem pval_7 (b : ℕ) : pval b 7 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6]
  try ring

theorem pval_8 (b : ℕ) : pval b 8 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7]
  try ring

theorem pval_9 (b : ℕ) : pval b 9 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8]
  try ring

theorem pval_10 (b : ℕ) : pval b 10 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9]
  try ring

theorem pval_11 (b : ℕ) : pval b 11 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10]
  try ring

theorem pval_12 (b : ℕ) : pval b 12 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11]
  try ring

theorem pval_13 (b : ℕ) : pval b 13 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12]
  try ring

theorem pval_14 (b : ℕ) : pval b 14 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13]
  try ring

theorem pval_15 (b : ℕ) : pval b 15 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14]
  try ring

theorem pval_16 (b : ℕ) : pval b 16 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15]
  try ring

theorem pval_17 (b : ℕ) : pval b 17 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16]
  try ring

theorem pval_18 (b : ℕ) : pval b 18 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17]
  try ring

theorem pval_19 (b : ℕ) : pval b 19 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18]
  try ring

theorem pval_20 (b : ℕ) : pval b 20 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19]
  try ring

theorem pval_21 (b : ℕ) : pval b 21 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20]
  try ring

theorem pval_22 (b : ℕ) : pval b 22 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21]
  try ring

theorem pval_23 (b : ℕ) : pval b 23 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22]
  try ring

theorem pval_24 (b : ℕ) : pval b 24 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23]
  try ring

theorem pval_25 (b : ℕ) : pval b 25 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24]
  try ring

theorem pval_26 (b : ℕ) : pval b 26 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25]
  try ring

theorem pval_27 (b : ℕ) : pval b 27 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26]
  try ring

theorem pval_28 (b : ℕ) : pval b 28 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27]
  try ring

theorem pval_29 (b : ℕ) : pval b 29 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28]
  try ring

theorem pval_30 (b : ℕ) : pval b 30 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29]
  try ring

theorem pval_31 (b : ℕ) : pval b 31 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30]
  try ring

theorem pval_32 (b : ℕ) : pval b 32 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31]
  try ring

theorem pval_33 (b : ℕ) : pval b 33 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 + 53 * b^32 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31, coeff_32]
  try ring

theorem pval_34 (b : ℕ) : pval b 34 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 + 53 * b^32 + 55 * b^33 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31, coeff_32, coeff_33]
  try ring

theorem pval_35 (b : ℕ) : pval b 35 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 + 53 * b^32 + 55 * b^33 + 57 * b^34 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31, coeff_32, coeff_33, coeff_34]
  try ring

theorem pval_36 (b : ℕ) : pval b 36 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 + 53 * b^32 + 55 * b^33 + 57 * b^34 + 58 * b^35 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31, coeff_32, coeff_33, coeff_34, coeff_35]
  try ring

theorem pval_37 (b : ℕ) : pval b 37 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 + 53 * b^32 + 55 * b^33 + 57 * b^34 + 58 * b^35 + 59 * b^36 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31, coeff_32, coeff_33, coeff_34, coeff_35, coeff_36]
  try ring

theorem pval_38 (b : ℕ) : pval b 38 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 + 53 * b^32 + 55 * b^33 + 57 * b^34 + 58 * b^35 + 59 * b^36 + 61 * b^37 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31, coeff_32, coeff_33, coeff_34, coeff_35, coeff_36, coeff_37]
  try ring

theorem pval_39 (b : ℕ) : pval b 39 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 + 53 * b^32 + 55 * b^33 + 57 * b^34 + 58 * b^35 + 59 * b^36 + 61 * b^37 + 62 * b^38 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31, coeff_32, coeff_33, coeff_34, coeff_35, coeff_36, coeff_37, coeff_38]
  try ring

theorem pval_40 (b : ℕ) : pval b 40 = 1 + 2 * b + 3 * b^2 + 5 * b^3 + 6 * b^4 + 7 * b^5 + 10 * b^6 + 11 * b^7 + 13 * b^8 + 14 * b^9 + 15 * b^10 + 17 * b^11 + 19 * b^12 + 21 * b^13 + 22 * b^14 + 23 * b^15 + 26 * b^16 + 29 * b^17 + 30 * b^18 + 31 * b^19 + 33 * b^20 + 34 * b^21 + 35 * b^22 + 37 * b^23 + 38 * b^24 + 39 * b^25 + 41 * b^26 + 42 * b^27 + 43 * b^28 + 46 * b^29 + 47 * b^30 + 51 * b^31 + 53 * b^32 + 55 * b^33 + 57 * b^34 + 58 * b^35 + 59 * b^36 + 61 * b^37 + 62 * b^38 + 65 * b^39 := by
  simp [pval, Finset.sum_range_succ, coeff_0, coeff_1, coeff_2, coeff_3, coeff_4, coeff_5, coeff_6, coeff_7, coeff_8, coeff_9, coeff_10, coeff_11, coeff_12, coeff_13, coeff_14, coeff_15, coeff_16, coeff_17, coeff_18, coeff_19, coeff_20, coeff_21, coeff_22, coeff_23, coeff_24, coeff_25, coeff_26, coeff_27, coeff_28, coeff_29, coeff_30, coeff_31, coeff_32, coeff_33, coeff_34, coeff_35, coeff_36, coeff_37, coeff_38, coeff_39]
  try ring

end OMA.A005117CoeffLayerV2

namespace OMA.A005117H2Proof

open OMA.S_oeis_a005117 OMA.A005117CoeffLayerV2

def mpF (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
      if e = 0 then 1 % m
      else if e % 2 = 0 then mpF m (a * a % m) k (e / 2)
      else a * mpF m (a * a % m) k (e / 2) % m

def mp (m a e : ℕ) : ℕ := mpF m a (e + 1) e

theorem hmulmod {a m y : ℕ} : a * (y % m) % m = a * y % m := by
  rw [Nat.mul_mod a (y % m) m, Nat.mul_mod a y m, Nat.mod_mod]

theorem mpF_eq : ∀ (k m a e : ℕ), e < 2 ^ k → mpF m a k e = a ^ e % m
  | 0, m, a, e, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [mpF]
  | k + 1, m, a, e, he => by
    have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have ih := mpF_eq k m (a * a % m) (e / 2) hlt
    simp only [mpF]
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0]
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2, ih, ← Nat.pow_mod (a * a) (e / 2) m, show a * a = a ^ 2 by ring,
          ← pow_mul, show 2 * (e / 2) = e by omega]
      · rw [if_neg h2, ih, ← Nat.pow_mod (a * a) (e / 2) m, hmulmod,
          show a * a = a ^ 2 by ring, ← pow_mul, ← pow_succ',
          show 2 * (e / 2) + 1 = e by omega]

theorem mp_eq (m a e : ℕ) : mp m a e = a ^ e % m :=
  mpF_eq (e + 1) m a e (by
    have h1 := Nat.lt_two_pow_self (n := e)
    have h2 : 2 ^ e ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega)

theorem prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ (l : List ℕ), q ∣ l.prod → ∃ r ∈ l, q ∣ r
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.dvd_one.mp h) hq.ne_one
  | r :: rs, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_or_dvd h with hr | hrs
    · exact ⟨r, List.mem_cons_self, hr⟩
    · obtain ⟨s, hs, hd⟩ := prime_dvd_list_prod hq rs hrs
      exact ⟨s, List.mem_cons_of_mem _ hs, hd⟩

theorem lucas_prime (n a : ℕ) (ps : List ℕ) (hn : 1 < n)
    (hprod : ps.prod = n - 1) (hpr : ∀ q ∈ ps, q.Prime)
    (h1 : mp n a (n - 1) = 1) (hq : ∀ q ∈ ps, mp n a ((n - 1) / q) ≠ 1) : n.Prime := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  have key : ∀ e : ℕ, ((a : ZMod n) ^ e).val = mp n a e := by
    intro e
    rw [mp_eq, ← ZMod.val_natCast, Nat.cast_pow]
  have ha1 : (a : ZMod n) ^ (n - 1) = 1 := by
    apply ZMod.val_injective
    rw [key, h1, ZMod.val_one]
  refine lucas_primality n (a : ZMod n) ha1 ?_
  intro q hq' hdvd
  have hmem : q ∈ ps := by
    have hqprod : q ∣ ps.prod := hprod ▸ hdvd
    obtain ⟨r, hr, hqr⟩ := prime_dvd_list_prod hq' ps hqprod
    have : q = r := (((hpr r hr).dvd_iff_eq hq'.ne_one).mp hqr).symm
    subst this
    exact hr
  intro heq
  apply hq q hmem
  rw [← key]
  rw [heq, ZMod.val_one]

theorem leaf_2 : Nat.Prime 2 := by norm_num

theorem leaf_3 : Nat.Prime 3 := by norm_num

theorem leaf_5 : Nat.Prime 5 := by norm_num

theorem leaf_7 : Nat.Prime 7 := by norm_num

theorem leaf_11 : Nat.Prime 11 := by norm_num

theorem leaf_13 : Nat.Prime 13 := by norm_num

theorem leaf_17 : Nat.Prime 17 := by norm_num

theorem leaf_19 : Nat.Prime 19 := by norm_num

theorem leaf_23 : Nat.Prime 23 := by norm_num

theorem leaf_29 : Nat.Prime 29 := by norm_num

theorem leaf_31 : Nat.Prime 31 := by norm_num

theorem leaf_37 : Nat.Prime 37 := by norm_num

theorem leaf_41 : Nat.Prime 41 := by norm_num

theorem leaf_43 : Nat.Prime 43 := by norm_num

theorem leaf_47 : Nat.Prime 47 := by norm_num

theorem leaf_53 : Nat.Prime 53 := by norm_num

theorem leaf_59 : Nat.Prime 59 := by norm_num

theorem leaf_61 : Nat.Prime 61 := by norm_num

theorem leaf_67 : Nat.Prime 67 := by norm_num

theorem leaf_71 : Nat.Prime 71 := by norm_num

theorem leaf_73 : Nat.Prime 73 := by norm_num

theorem leaf_79 : Nat.Prime 79 := by norm_num

theorem leaf_83 : Nat.Prime 83 := by norm_num

theorem leaf_89 : Nat.Prime 89 := by norm_num

theorem leaf_97 : Nat.Prime 97 := by norm_num

theorem leaf_101 : Nat.Prime 101 := by norm_num

theorem leaf_103 : Nat.Prime 103 := by norm_num

theorem leaf_107 : Nat.Prime 107 := by norm_num

theorem leaf_109 : Nat.Prime 109 := by norm_num

theorem leaf_113 : Nat.Prime 113 := by norm_num

theorem leaf_127 : Nat.Prime 127 := by norm_num

theorem leaf_131 : Nat.Prime 131 := by norm_num

theorem leaf_137 : Nat.Prime 137 := by norm_num

theorem leaf_139 : Nat.Prime 139 := by norm_num

theorem leaf_149 : Nat.Prime 149 := by norm_num

theorem leaf_167 : Nat.Prime 167 := by norm_num

theorem leaf_173 : Nat.Prime 173 := by norm_num

theorem leaf_179 : Nat.Prime 179 := by norm_num

theorem leaf_191 : Nat.Prime 191 := by norm_num

theorem leaf_197 : Nat.Prime 197 := by norm_num

theorem leaf_211 : Nat.Prime 211 := by norm_num

theorem leaf_223 : Nat.Prime 223 := by norm_num

theorem leaf_233 : Nat.Prime 233 := by norm_num

theorem leaf_239 : Nat.Prime 239 := by norm_num

theorem leaf_241 : Nat.Prime 241 := by norm_num

theorem leaf_251 : Nat.Prime 251 := by norm_num

theorem leaf_269 : Nat.Prime 269 := by norm_num

theorem leaf_271 : Nat.Prime 271 := by norm_num

theorem leaf_281 : Nat.Prime 281 := by norm_num

theorem leaf_293 : Nat.Prime 293 := by norm_num

theorem leaf_347 : Nat.Prime 347 := by norm_num

theorem leaf_349 : Nat.Prime 349 := by norm_num

theorem leaf_359 : Nat.Prime 359 := by norm_num

theorem leaf_383 : Nat.Prime 383 := by norm_num

theorem leaf_419 : Nat.Prime 419 := by norm_num

theorem leaf_421 : Nat.Prime 421 := by norm_num

theorem leaf_443 : Nat.Prime 443 := by norm_num

theorem leaf_449 : Nat.Prime 449 := by norm_num

theorem leaf_457 : Nat.Prime 457 := by norm_num

theorem leaf_461 : Nat.Prime 461 := by norm_num

theorem leaf_467 : Nat.Prime 467 := by norm_num

theorem leaf_557 : Nat.Prime 557 := by norm_num

theorem leaf_571 : Nat.Prime 571 := by norm_num

theorem leaf_577 : Nat.Prime 577 := by norm_num

theorem leaf_593 : Nat.Prime 593 := by norm_num

theorem leaf_601 : Nat.Prime 601 := by norm_num

theorem leaf_613 : Nat.Prime 613 := by norm_num

theorem leaf_631 : Nat.Prime 631 := by norm_num

theorem leaf_673 : Nat.Prime 673 := by norm_num

theorem leaf_719 : Nat.Prime 719 := by norm_num

theorem leaf_743 : Nat.Prime 743 := by norm_num

theorem leaf_751 : Nat.Prime 751 := by norm_num

theorem leaf_757 : Nat.Prime 757 := by norm_num

theorem leaf_823 : Nat.Prime 823 := by norm_num

theorem leaf_829 : Nat.Prime 829 := by norm_num

theorem leaf_859 : Nat.Prime 859 := by norm_num

theorem leaf_883 : Nat.Prime 883 := by norm_num

theorem leaf_887 : Nat.Prime 887 := by norm_num

theorem leaf_911 : Nat.Prime 911 := by norm_num

theorem leaf_991 : Nat.Prime 991 := by norm_num

theorem leaf_1033 : Nat.Prime 1033 := by norm_num

theorem leaf_1051 : Nat.Prime 1051 := by norm_num

theorem leaf_1061 : Nat.Prime 1061 := by norm_num

theorem leaf_1091 : Nat.Prime 1091 := by norm_num

theorem leaf_1163 : Nat.Prime 1163 := by norm_num

theorem leaf_1213 : Nat.Prime 1213 := by norm_num

theorem leaf_1217 : Nat.Prime 1217 := by norm_num

theorem leaf_1223 : Nat.Prime 1223 := by norm_num

theorem leaf_1277 : Nat.Prime 1277 := by norm_num

theorem leaf_1301 : Nat.Prime 1301 := by norm_num

theorem leaf_1373 : Nat.Prime 1373 := by norm_num

theorem leaf_1543 : Nat.Prime 1543 := by norm_num

theorem leaf_1753 : Nat.Prime 1753 := by norm_num

theorem leaf_1879 : Nat.Prime 1879 := by norm_num

theorem leaf_1889 : Nat.Prime 1889 := by norm_num

theorem leaf_1913 : Nat.Prime 1913 := by norm_num

theorem leaf_1951 : Nat.Prime 1951 := by norm_num

theorem leaf_2039 : Nat.Prime 2039 := by norm_num

theorem leaf_2083 : Nat.Prime 2083 := by norm_num

theorem leaf_2087 : Nat.Prime 2087 := by norm_num

theorem leaf_2161 : Nat.Prime 2161 := by norm_num

theorem leaf_2203 : Nat.Prime 2203 := by norm_num

theorem leaf_2237 : Nat.Prime 2237 := by norm_num

theorem leaf_2251 : Nat.Prime 2251 := by norm_num

theorem leaf_2267 : Nat.Prime 2267 := by norm_num

theorem leaf_2339 : Nat.Prime 2339 := by norm_num

theorem leaf_2459 : Nat.Prime 2459 := by norm_num

theorem leaf_2467 : Nat.Prime 2467 := by norm_num

theorem leaf_2551 : Nat.Prime 2551 := by norm_num

theorem leaf_2617 : Nat.Prime 2617 := by norm_num

theorem leaf_3163 : Nat.Prime 3163 := by norm_num

theorem leaf_3469 : Nat.Prime 3469 := by norm_num

theorem leaf_3559 : Nat.Prime 3559 := by norm_num

theorem leaf_3571 : Nat.Prime 3571 := by norm_num

theorem leaf_3643 : Nat.Prime 3643 := by norm_num

theorem leaf_3677 : Nat.Prime 3677 := by norm_num

theorem leaf_3889 : Nat.Prime 3889 := by norm_num

set_option maxRecDepth 100000 in
theorem pr_4211 : Nat.Prime 4211 :=
  lucas_prime 4211 6 [2, 5, 421]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact leaf_421)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_4523 : Nat.Prime 4523 :=
  lucas_prime 4523 5 [2, 7, 17, 19]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_7
        · exact leaf_17
        · exact leaf_19)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_4561 : Nat.Prime 4561 :=
  lucas_prime 4561 11 [2, 2, 2, 2, 3, 5, 19]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_19)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_4679 : Nat.Prime 4679 :=
  lucas_prime 4679 11 [2, 2339]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact leaf_2
        · exact leaf_2339)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_4967 : Nat.Prime 4967 :=
  lucas_prime 4967 5 [2, 13, 191]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_13
        · exact leaf_191)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_5011 : Nat.Prime 5011 :=
  lucas_prime 5011 2 [2, 3, 5, 167]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_167)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_5059 : Nat.Prime 5059 :=
  lucas_prime 5059 2 [2, 3, 3, 281]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_281)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_5521 : Nat.Prime 5521 :=
  lucas_prime 5521 11 [2, 2, 2, 2, 3, 5, 23]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_23)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_5851 : Nat.Prime 5851 :=
  lucas_prime 5851 2 [2, 3, 3, 5, 5, 13]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_5
        · exact leaf_5
        · exact leaf_13)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_6101 : Nat.Prime 6101 :=
  lucas_prime 6101 2 [2, 2, 5, 5, 61]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_5
        · exact leaf_61)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_6203 : Nat.Prime 6203 :=
  lucas_prime 6203 2 [2, 7, 443]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_7
        · exact leaf_443)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_6229 : Nat.Prime 6229 :=
  lucas_prime 6229 2 [2, 2, 3, 3, 173]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_173)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_6311 : Nat.Prime 6311 :=
  lucas_prime 6311 7 [2, 5, 631]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact leaf_631)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_6961 : Nat.Prime 6961 :=
  lucas_prime 6961 13 [2, 2, 2, 2, 3, 5, 29]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_29)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_7213 : Nat.Prime 7213 :=
  lucas_prime 7213 5 [2, 2, 3, 601]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_601)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_7517 : Nat.Prime 7517 :=
  lucas_prime 7517 2 [2, 2, 1879]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_1879)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_7877 : Nat.Prime 7877 :=
  lucas_prime 7877 2 [2, 2, 11, 179]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_11
        · exact leaf_179)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_7901 : Nat.Prime 7901 :=
  lucas_prime 7901 2 [2, 2, 5, 5, 79]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_5
        · exact leaf_79)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_8161 : Nat.Prime 8161 :=
  lucas_prime 8161 7 [2, 2, 2, 2, 2, 3, 5, 17]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_17)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_8179 : Nat.Prime 8179 :=
  lucas_prime 8179 2 [2, 3, 29, 47]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_29
        · exact leaf_47)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_8443 : Nat.Prime 8443 :=
  lucas_prime 8443 2 [2, 3, 3, 7, 67]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_7
        · exact leaf_67)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_9137 : Nat.Prime 9137 :=
  lucas_prime 9137 3 [2, 2, 2, 2, 571]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_571)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_9907 : Nat.Prime 9907 :=
  lucas_prime 9907 2 [2, 3, 13, 127]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_13
        · exact leaf_127)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_10067 : Nat.Prime 10067 :=
  lucas_prime 10067 2 [2, 7, 719]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_7
        · exact leaf_719)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_10597 : Nat.Prime 10597 :=
  lucas_prime 10597 5 [2, 2, 3, 883]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_883)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_11867 : Nat.Prime 11867 :=
  lucas_prime 11867 2 [2, 17, 349]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_17
        · exact leaf_349)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_12653 : Nat.Prime 12653 :=
  lucas_prime 12653 2 [2, 2, 3163]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3163)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_12967 : Nat.Prime 12967 :=
  lucas_prime 12967 3 [2, 3, 2161]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_2161)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_14401 : Nat.Prime 14401 :=
  lucas_prime 14401 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_5
        · exact leaf_5)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_16253 : Nat.Prime 16253 :=
  lucas_prime 16253 2 [2, 2, 17, 239]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_17
        · exact leaf_239)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_17431 : Nat.Prime 17431 :=
  lucas_prime 17431 3 [2, 3, 5, 7, 83]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_7
        · exact leaf_83)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_18493 : Nat.Prime 18493 :=
  lucas_prime 18493 2 [2, 2, 3, 23, 67]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_23
        · exact leaf_67)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_21649 : Nat.Prime 21649 :=
  lucas_prime 21649 14 [2, 2, 2, 2, 3, 11, 41]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_11
        · exact leaf_41)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_24097 : Nat.Prime 24097 :=
  lucas_prime 24097 5 [2, 2, 2, 2, 2, 3, 251]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_251)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_24793 : Nat.Prime 24793 :=
  lucas_prime 24793 5 [2, 2, 2, 3, 1033]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_1033)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_27691 : Nat.Prime 27691 :=
  lucas_prime 27691 3 [2, 3, 5, 13, 71]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_13
        · exact leaf_71)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_29327 : Nat.Prime 29327 :=
  lucas_prime 29327 5 [2, 11, 31, 43]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_11
        · exact leaf_31
        · exact leaf_43)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_32251 : Nat.Prime 32251 :=
  lucas_prime 32251 3 [2, 3, 5, 5, 5, 43]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_5
        · exact leaf_5
        · exact leaf_43)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_32507 : Nat.Prime 32507 :=
  lucas_prime 32507 2 [2, 16253]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact leaf_2
        · exact pr_16253)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_33773 : Nat.Prime 33773 :=
  lucas_prime 33773 2 [2, 2, 8443]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact pr_8443)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_38261 : Nat.Prime 38261 :=
  lucas_prime 38261 2 [2, 2, 5, 1913]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_1913)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_38567 : Nat.Prime 38567 :=
  lucas_prime 38567 5 [2, 11, 1753]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_11
        · exact leaf_1753)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_39929 : Nat.Prime 39929 :=
  lucas_prime 39929 3 [2, 2, 2, 7, 23, 31]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_7
        · exact leaf_23
        · exact leaf_31)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_44351 : Nat.Prime 44351 :=
  lucas_prime 44351 19 [2, 5, 5, 887]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact leaf_5
        · exact leaf_887)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_45943 : Nat.Prime 45943 :=
  lucas_prime 45943 6 [2, 3, 13, 19, 31]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_13
        · exact leaf_19
        · exact leaf_31)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_46351 : Nat.Prime 46351 :=
  lucas_prime 46351 3 [2, 3, 3, 5, 5, 103]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_5
        · exact leaf_5
        · exact leaf_103)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_47947 : Nat.Prime 47947 :=
  lucas_prime 47947 2 [2, 3, 61, 131]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_61
        · exact leaf_131)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_50591 : Nat.Prime 50591 :=
  lucas_prime 50591 7 [2, 5, 5059]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact pr_5059)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_58511 : Nat.Prime 58511 :=
  lucas_prime 58511 13 [2, 5, 5851]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact pr_5851)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_60761 : Nat.Prime 60761 :=
  lucas_prime 60761 6 [2, 2, 2, 5, 7, 7, 31]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_7
        · exact leaf_7
        · exact leaf_31)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_65809 : Nat.Prime 65809 :=
  lucas_prime 65809 11 [2, 2, 2, 2, 3, 3, 457]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_457)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_70003 : Nat.Prime 70003 :=
  lucas_prime 70003 2 [2, 3, 3, 3889]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3889)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_82729 : Nat.Prime 82729 :=
  lucas_prime 82729 7 [2, 2, 2, 3, 3, 3, 383]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_383)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_107377 : Nat.Prime 107377 :=
  lucas_prime 107377 10 [2, 2, 2, 2, 3, 2237]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_2237)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_121523 : Nat.Prime 121523 :=
  lucas_prime 121523 2 [2, 60761]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact leaf_2
        · exact pr_60761)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_122021 : Nat.Prime 122021 :=
  lucas_prime 122021 2 [2, 2, 5, 6101]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact pr_6101)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_144583 : Nat.Prime 144583 :=
  lucas_prime 144583 3 [2, 3, 24097]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact pr_24097)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_144737 : Nat.Prime 144737 :=
  lucas_prime 144737 3 [2, 2, 2, 2, 2, 4523]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact pr_4523)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_197569 : Nat.Prime 197569 :=
  lucas_prime 197569 13 [2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 7]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_7
        · exact leaf_7
        · exact leaf_7)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_205951 : Nat.Prime 205951 :=
  lucas_prime 205951 6 [2, 3, 5, 5, 1373]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_5
        · exact leaf_1373)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_237749 : Nat.Prime 237749 :=
  lucas_prime 237749 2 [2, 2, 7, 7, 1213]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_7
        · exact leaf_7
        · exact leaf_1213)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_259219 : Nat.Prime 259219 :=
  lucas_prime 259219 2 [2, 3, 3, 14401]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact pr_14401)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_303293 : Nat.Prime 303293 :=
  lucas_prime 303293 2 [2, 2, 11, 61, 113]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_11
        · exact leaf_61
        · exact leaf_113)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_303547 : Nat.Prime 303547 :=
  lucas_prime 303547 2 [2, 3, 50591]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact pr_50591)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_402403 : Nat.Prime 402403 :=
  lucas_prime 402403 2 [2, 3, 7, 11, 13, 67]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_7
        · exact leaf_11
        · exact leaf_13
        · exact leaf_67)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_619277 : Nat.Prime 619277 :=
  lucas_prime 619277 3 [2, 2, 7, 17, 1301]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_7
        · exact leaf_17
        · exact leaf_1301)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_646103 : Nat.Prime 646103 :=
  lucas_prime 646103 5 [2, 17, 31, 613]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_17
        · exact leaf_31
        · exact leaf_613)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_686737 : Nat.Prime 686737 :=
  lucas_prime 686737 10 [2, 2, 2, 2, 3, 3, 19, 251]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_19
        · exact leaf_251)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_795187 : Nat.Prime 795187 :=
  lucas_prime 795187 2 [2, 3, 3, 7, 6311]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_7
        · exact pr_6311)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_868423 : Nat.Prime 868423 :=
  lucas_prime 868423 3 [2, 3, 144737]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact pr_144737)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1007137 : Nat.Prime 1007137 :=
  lucas_prime 1007137 7 [2, 2, 2, 2, 2, 3, 3, 13, 269]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_13
        · exact leaf_269)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1020683 : Nat.Prime 1020683 :=
  lucas_prime 1020683 2 [2, 13, 37, 1061]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_13
        · exact leaf_37
        · exact leaf_1061)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1190929 : Nat.Prime 1190929 :=
  lucas_prime 1190929 7 [2, 2, 2, 2, 3, 43, 577]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_43
        · exact leaf_577)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1366657 : Nat.Prime 1366657 :=
  lucas_prime 1366657 5 [2, 2, 2, 2, 2, 2, 2, 3, 3559]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3559)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1851217 : Nat.Prime 1851217 :=
  lucas_prime 1851217 5 [2, 2, 2, 2, 3, 38567]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact pr_38567)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1890529 : Nat.Prime 1890529 :=
  lucas_prime 1890529 17 [2, 2, 2, 2, 2, 3, 47, 419]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_47
        · exact leaf_419)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_3180797 : Nat.Prime 3180797 :=
  lucas_prime 3180797 2 [2, 2, 43, 18493]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_43
        · exact pr_18493)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_3737989 : Nat.Prime 3737989 :=
  lucas_prime 3737989 2 [2, 2, 3, 3, 3, 3, 83, 139]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_83
        · exact leaf_139)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_4824559 : Nat.Prime 4824559 :=
  lucas_prime 4824559 3 [2, 3, 3, 109, 2459]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_109
        · exact leaf_2459)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_6924221 : Nat.Prime 6924221 :=
  lucas_prime 6924221 3 [2, 2, 5, 461, 751]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_461
        · exact leaf_751)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_8625959 : Nat.Prime 8625959 :=
  lucas_prime 8625959 11 [2, 11, 37, 10597]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_11
        · exact leaf_37
        · exact pr_10597)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_10713481 : Nat.Prime 10713481 :=
  lucas_prime 10713481 29 [2, 2, 2, 3, 5, 73, 1223]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_73
        · exact leaf_1223)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_10942453 : Nat.Prime 10942453 :=
  lucas_prime 10942453 2 [2, 2, 3, 3, 3, 3, 33773]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact pr_33773)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_11883467 : Nat.Prime 11883467 :=
  lucas_prime 11883467 2 [2, 7, 233, 3643]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_7
        · exact leaf_233
        · exact leaf_3643)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_11909291 : Nat.Prime 11909291 :=
  lucas_prime 11909291 2 [2, 5, 1190929]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact pr_1190929)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_13720589 : Nat.Prime 13720589 :=
  lucas_prime 13720589 2 [2, 2, 7, 7, 70003]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_7
        · exact leaf_7
        · exact pr_70003)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_30665473 : Nat.Prime 30665473 :=
  lucas_prime 30665473 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 39929]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact pr_39929)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_37067263 : Nat.Prime 37067263 :=
  lucas_prime 37067263 5 [2, 3, 757, 8161]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_757
        · exact pr_8161)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_49534477 : Nat.Prime 49534477 :=
  lucas_prime 49534477 2 [2, 2, 3, 593, 6961]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_593
        · exact pr_6961)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_58814123 : Nat.Prime 58814123 :=
  lucas_prime 58814123 2 [2, 241, 122021]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_241
        · exact pr_122021)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_60388247 : Nat.Prime 60388247 :=
  lucas_prime 60388247 5 [2, 127, 237749]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_127
        · exact pr_237749)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_63615941 : Nat.Prime 63615941 :=
  lucas_prime 63615941 2 [2, 2, 5, 3180797]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact pr_3180797)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_65183089 : Nat.Prime 65183089 :=
  lucas_prime 65183089 7 [2, 2, 2, 2, 3, 271, 5011]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_271
        · exact pr_5011)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_66403861 : Nat.Prime 66403861 :=
  lucas_prime 66403861 2 [2, 2, 3, 5, 19, 31, 1879]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_19
        · exact leaf_31
        · exact leaf_1879)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_77096323 : Nat.Prime 77096323 :=
  lucas_prime 77096323 2 [2, 3, 3, 23, 73, 2551]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_23
        · exact leaf_73
        · exact leaf_2551)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_78039001 : Nat.Prime 78039001 :=
  lucas_prime 78039001 14 [2, 2, 2, 3, 3, 5, 5, 5, 13, 23, 29]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_5
        · exact leaf_5
        · exact leaf_5
        · exact leaf_13
        · exact leaf_23
        · exact leaf_29)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_81631763 : Nat.Prime 81631763 :=
  lucas_prime 81631763 2 [2, 47, 868423]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_47
        · exact pr_868423)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_122661893 : Nat.Prime 122661893 :=
  lucas_prime 122661893 2 [2, 2, 30665473]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact pr_30665473)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_139977469 : Nat.Prime 139977469 :=
  lucas_prime 139977469 2 [2, 2, 3, 3, 47, 82729]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_47
        · exact pr_82729)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_185060287 : Nat.Prime 185060287 :=
  lucas_prime 185060287 3 [2, 3, 3, 83, 97, 1277]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_83
        · exact leaf_97
        · exact leaf_1277)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_196873531 : Nat.Prime 196873531 :=
  lucas_prime 196873531 18 [2, 3, 5, 7, 79, 11867]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_7
        · exact leaf_79
        · exact pr_11867)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_274009691 : Nat.Prime 274009691 :=
  lucas_prime 274009691 10 [2, 5, 29, 383, 2467]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact leaf_29
        · exact leaf_383
        · exact leaf_2467)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_432161797 : Nat.Prime 432161797 :=
  lucas_prime 432161797 2 [2, 2, 3, 11, 593, 5521]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_11
        · exact leaf_593
        · exact pr_5521)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_711248401 : Nat.Prime 711248401 :=
  lucas_prime 711248401 11 [2, 2, 2, 2, 3, 3, 5, 5, 197569]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_5
        · exact leaf_5
        · exact pr_197569)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_783369289 : Nat.Prime 783369289 :=
  lucas_prime 783369289 7 [2, 2, 2, 3, 3, 13, 41, 137, 149]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_13
        · exact leaf_41
        · exact leaf_137
        · exact leaf_149)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_835968439 : Nat.Prime 835968439 :=
  lucas_prime 835968439 3 [2, 3, 3, 3, 3, 17, 303547]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_17
        · exact pr_303547)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1524389249 : Nat.Prime 1524389249 :=
  lucas_prime 1524389249 3 [2, 2, 2, 2, 2, 2, 2, 11909291]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact pr_11909291)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_3716974067 : Nat.Prime 3716974067 :=
  lucas_prime 3716974067 2 [2, 13, 19, 1213, 6203]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_13
        · exact leaf_19
        · exact leaf_1213
        · exact pr_6203)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_5703976363 : Nat.Prime 5703976363 :=
  lucas_prime 5703976363 2 [2, 3, 7, 4211, 32251]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_7
        · exact pr_4211
        · exact pr_32251)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_6116668793 : Nat.Prime 6116668793 :=
  lucas_prime 6116668793 3 [2, 2, 2, 13, 58814123]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_13
        · exact pr_58814123)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_8152853669 : Nat.Prime 8152853669 :=
  lucas_prime 8152853669 2 [2, 2, 197, 2083, 4967]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_197
        · exact leaf_2083
        · exact pr_4967)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_12514202969 : Nat.Prime 12514202969 :=
  lucas_prime 12514202969 3 [2, 2, 2, 43, 2087, 17431]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_43
        · exact leaf_2087
        · exact pr_17431)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_19879442663 : Nat.Prime 19879442663 :=
  lucas_prime 19879442663 5 [2, 23, 432161797]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_23
        · exact pr_432161797)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_40713263141 : Nat.Prime 40713263141 :=
  lucas_prime 40713263141 2 [2, 2, 5, 11, 185060287]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_11
        · exact pr_185060287)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_87737360369 : Nat.Prime 87737360369 :=
  lucas_prime 87737360369 3 [2, 2, 2, 2, 7, 783369289]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_7
        · exact pr_783369289)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_128056240393 : Nat.Prime 128056240393 :=
  lucas_prime 128056240393 5 [2, 2, 2, 3, 449, 11883467]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_449
        · exact pr_11883467)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_146751366043 : Nat.Prime 146751366043 :=
  lucas_prime 146751366043 2 [2, 3, 3, 8152853669]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact pr_8152853669)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_175474720739 : Nat.Prime 175474720739 :=
  lucas_prime 175474720739 2 [2, 87737360369]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact leaf_2
        · exact pr_87737360369)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_178406031757 : Nat.Prime 178406031757 :=
  lucas_prime 178406031757 2 [2, 2, 3, 21649, 686737]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact pr_21649
        · exact pr_686737)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_216494793997 : Nat.Prime 216494793997 :=
  lucas_prime 216494793997 2 [2, 2, 3, 13, 13, 29, 83, 44351]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_13
        · exact leaf_13
        · exact leaf_29
        · exact leaf_83
        · exact pr_44351)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_338414413279 : Nat.Prime 338414413279 :=
  lucas_prime 338414413279 3 [2, 3, 37, 1524389249]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_37
        · exact pr_1524389249)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_359529462653 : Nat.Prime 359529462653 :=
  lucas_prime 359529462653 2 [2, 2, 107, 823, 1020683]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_107
        · exact leaf_823
        · exact pr_1020683)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_655157316533 : Nat.Prime 655157316533 :=
  lucas_prime 655157316533 2 [2, 2, 19, 19, 2203, 205951]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_19
        · exact leaf_19
        · exact leaf_2203
        · exact pr_205951)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_876831011201 : Nat.Prime 876831011201 :=
  lucas_prime 876831011201 7 [2, 2, 2, 2, 2, 2, 2, 5, 5, 274009691]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_5
        · exact pr_274009691)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1076533707569 : Nat.Prime 1076533707569 :=
  lucas_prime 1076533707569 3 [2, 2, 2, 2, 11, 6116668793]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_11
        · exact pr_6116668793)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_7430527364501 : Nat.Prime 7430527364501 :=
  lucas_prime 7430527364501 2 [2, 2, 5, 5, 5, 67, 211, 467, 2251]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_5
        · exact leaf_5
        · exact leaf_67
        · exact leaf_211
        · exact leaf_467
        · exact leaf_2251)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_16463581787281 : Nat.Prime 16463581787281 :=
  lucas_prime 16463581787281 7 [2, 2, 2, 2, 3, 5, 9907, 6924221]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact pr_9907
        · exact pr_6924221)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_20291493925249 : Nat.Prime 20291493925249 :=
  lucas_prime 20291493925249 11 [2, 2, 2, 2, 2, 2, 2, 3, 7, 13, 13, 71, 101, 6229]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_7
        · exact leaf_13
        · exact leaf_13
        · exact leaf_71
        · exact leaf_101
        · exact pr_6229)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_43531071748709 : Nat.Prime 43531071748709 :=
  lucas_prime 43531071748709 2 [2, 2, 61, 178406031757]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_61
        · exact pr_178406031757)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_46037119170397 : Nat.Prime 46037119170397 :=
  lucas_prime 46037119170397 2 [2, 2, 3, 795187, 4824559]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact pr_795187
        · exact pr_4824559)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_256193092278941 : Nat.Prime 256193092278941 :=
  lucas_prime 256193092278941 2 [2, 2, 5, 73, 175474720739]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_73
        · exact pr_175474720739)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_374097434801537 : Nat.Prime 374097434801537 :=
  lucas_prime 374097434801537 3 [2, 2, 2, 2, 2, 2, 2, 67, 103, 9137, 46351]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_67
        · exact leaf_103
        · exact pr_9137
        · exact pr_46351)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1139301397200203 : Nat.Prime 1139301397200203 :=
  lucas_prime 1139301397200203 2 [2, 1951, 7877, 37067263]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_1951
        · exact pr_7877
        · exact pr_37067263)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_2278602794400407 : Nat.Prime 2278602794400407 :=
  lucas_prime 2278602794400407 5 [2, 1139301397200203]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact leaf_2
        · exact pr_1139301397200203)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_51018416089486949 : Nat.Prime 51018416089486949 :=
  lucas_prime 51018416089486949 2 [2, 2, 293, 43531071748709]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_293
        · exact pr_43531071748709)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1119331650596297977 : Nat.Prime 1119331650596297977 :=
  lucas_prime 1119331650596297977 7 [2, 2, 2, 3, 3, 3, 66403861, 78039001]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact pr_66403861
        · exact pr_78039001)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_5253074977628139619 : Nat.Prime 5253074977628139619 :=
  lucas_prime 5253074977628139619 2 [2, 3, 11, 4679, 121523, 139977469]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_11
        · exact pr_4679
        · exact pr_121523
        · exact pr_139977469)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_9727596322777253959 : Nat.Prime 9727596322777253959 :=
  lucas_prime 9727596322777253959 3 [2, 3, 673, 3677, 655157316533]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_673
        · exact leaf_3677
        · exact pr_655157316533)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_306603145138993607609 : Nat.Prime 306603145138993607609 :=
  lucas_prime 306603145138993607609 3 [2, 2, 2, 11, 11, 38261, 107377, 77096323]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_11
        · exact leaf_11
        · exact pr_38261
        · exact pr_107377
        · exact pr_77096323)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_38272145165057397160631 : Nat.Prime 38272145165057397160631 :=
  lucas_prime 38272145165057397160631 7 [2, 5, 7, 259219, 10713481, 196873531]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact leaf_7
        · exact pr_259219
        · exact pr_10713481
        · exact pr_196873531)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_39558149283305495646131 : Nat.Prime 39558149283305495646131 :=
  lucas_prime 39558149283305495646131 10 [2, 5, 17, 4561, 51018416089486949]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_5
        · exact leaf_17
        · exact pr_4561
        · exact pr_51018416089486949)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_29074724542975535763625103 : Nat.Prime 29074724542975535763625103 :=
  lucas_prime 29074724542975535763625103 5 [2, 646103, 1366657, 16463581787281]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact pr_646103
        · exact pr_1366657
        · exact pr_16463581787281)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_34367904371807681915567449 : Nat.Prime 34367904371807681915567449 :=
  lucas_prime 34367904371807681915567449 7 [2, 2, 2, 3, 3, 11, 109, 859, 10067, 46037119170397]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_11
        · exact leaf_109
        · exact leaf_859
        · exact pr_10067
        · exact pr_46037119170397)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_88808798466102227704126933 : Nat.Prime 88808798466102227704126933 :=
  lucas_prime 88808798466102227704126933 2 [2, 2, 3, 113, 58511, 1119331650596297977]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_113
        · exact pr_58511
        · exact pr_1119331650596297977)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_428203897123019832870120977 : Nat.Prime 428203897123019832870120977 :=
  lucas_prime 428203897123019832870120977 3 [2, 2, 2, 2, 1091, 2039, 13720589, 876831011201]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_1091
        · exact leaf_2039
        · exact pr_13720589
        · exact pr_876831011201)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_3405491978873047985224127941 : Nat.Prime 3405491978873047985224127941 :=
  lucas_prime 3405491978873047985224127941 6 [2, 2, 3, 5, 127, 45943, 9727596322777253959]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_127
        · exact pr_45943
        · exact pr_9727596322777253959)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_50868155262355803516031629481 : Nat.Prime 50868155262355803516031629481 :=
  lucas_prime 50868155262355803516031629481 7 [2, 2, 2, 3, 3, 5, 139, 47947, 3716974067, 5703976363]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_5
        · exact leaf_139
        · exact pr_47947
        · exact pr_3716974067
        · exact pr_5703976363)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_75594283811736392985425267801 : Nat.Prime 75594283811736392985425267801 :=
  lucas_prime 75594283811736392985425267801 3 [2, 2, 2, 5, 5, 13, 29074724542975535763625103]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_5
        · exact leaf_13
        · exact pr_29074724542975535763625103)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_89233216129517805192768710989 : Nat.Prime 89233216129517805192768710989 :=
  lucas_prime 89233216129517805192768710989 2 [2, 2, 3, 11, 23, 743, 39558149283305495646131]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_11
        · exact leaf_23
        · exact leaf_743
        · exact pr_39558149283305495646131)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_19893160133399369443351079140937 : Nat.Prime 19893160133399369443351079140937 :=
  lucas_prime 19893160133399369443351079140937 3 [2, 2, 2, 37, 557, 911, 7901, 49534477, 338414413279]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_37
        · exact leaf_557
        · exact leaf_911
        · exact pr_7901
        · exact pr_49534477
        · exact pr_338414413279)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_147120755990515496136864897687557 : Nat.Prime 147120755990515496136864897687557 :=
  lucas_prime 147120755990515496136864897687557 2 [2, 2, 17, 41, 107, 223, 7213, 306603145138993607609]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_17
        · exact leaf_41
        · exact leaf_107
        · exact leaf_223
        · exact pr_7213
        · exact pr_306603145138993607609)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_10046328341507817480516922051661209 : Nat.Prime 10046328341507817480516922051661209 :=
  lucas_prime 10046328341507817480516922051661209 7 [2, 2, 2, 3, 3, 3, 3, 29, 41, 53, 1889, 24793, 5253074977628139619]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_29
        · exact leaf_41
        · exact leaf_53
        · exact leaf_1889
        · exact pr_24793
        · exact pr_5253074977628139619)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_426442563259134273176746182121891273 : Nat.Prime 426442563259134273176746182121891273 :=
  lucas_prime 426442563259134273176746182121891273 10 [2, 2, 2, 3, 7, 19, 31, 829, 20291493925249, 256193092278941]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_7
        · exact leaf_19
        · exact leaf_31
        · exact leaf_829
        · exact pr_20291493925249
        · exact pr_256193092278941)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_3617791549316776545333044928986857219 : Nat.Prime 3617791549316776545333044928986857219 :=
  lucas_prime 3617791549316776545333044928986857219 2 [2, 3, 13, 131, 1890529, 8625959, 60388247, 359529462653]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_13
        · exact leaf_131
        · exact pr_1890529
        · exact pr_8625959
        · exact pr_60388247
        · exact pr_359529462653)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_8593127358889316010490244314021840763 : Nat.Prime 8593127358889316010490244314021840763 :=
  lucas_prime 8593127358889316010490244314021840763 2 [2, 127, 1217, 3737989, 19879442663, 374097434801537]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_127
        · exact leaf_1217
        · exact pr_3737989
        · exact pr_19879442663
        · exact pr_374097434801537)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_9081468627174907806224032146609369865757 : Nat.Prime 9081468627174907806224032146609369865757 :=
  lucas_prime 9081468627174907806224032146609369865757 2 [2, 2, 7, 719, 2617, 12967, 303293, 40713263141, 1076533707569]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_7
        · exact leaf_719
        · exact leaf_2617
        · exact pr_12967
        · exact pr_303293
        · exact pr_40713263141
        · exact pr_1076533707569)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_68866867795340654192576212659235902970157 : Nat.Prime 68866867795340654192576212659235902970157 :=
  lucas_prime 68866867795340654192576212659235902970157 2 [2, 2, 89, 347, 359, 3571, 12653, 34367904371807681915567449]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_89
        · exact leaf_347
        · exact leaf_359
        · exact leaf_3571
        · exact pr_12653
        · exact pr_34367904371807681915567449)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_122916346603876486120551205279193329510499 : Nat.Prime 122916346603876486120551205279193329510499 :=
  lucas_prime 122916346603876486120551205279193329510499 2 [2, 10942453, 146751366043, 38272145165057397160631]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact pr_10942453
        · exact pr_146751366043
        · exact pr_38272145165057397160631)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_222267957225836860990540400633354993198521 : Nat.Prime 222267957225836860990540400633354993198521 :=
  lucas_prime 222267957225836860990540400633354993198521 7 [2, 2, 2, 3, 5, 19, 41, 1051, 3469, 402403, 711248401, 2278602794400407]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_5
        · exact leaf_19
        · exact leaf_41
        · exact leaf_1051
        · exact leaf_3469
        · exact pr_402403
        · exact pr_711248401
        · exact pr_2278602794400407)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_229462124938468729179779294034900854664294989 : Nat.Prime 229462124938468729179779294034900854664294989 :=
  lucas_prime 229462124938468729179779294034900854664294989 2 [2, 2, 2267, 7430527364501, 3405491978873047985224127941]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2267
        · exact pr_7430527364501
        · exact pr_3405491978873047985224127941)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_761098018171203202058453063088765096329009809 : Nat.Prime 761098018171203202058453063088765096329009809 :=
  lucas_prime 761098018171203202058453063088765096329009809 7 [2, 2, 2, 2, 3, 3, 43, 122916346603876486120551205279193329510499]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_43
        · exact pr_122916346603876486120551205279193329510499)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_146130819488871014795222988113042898495169883329 : Nat.Prime 146130819488871014795222988113042898495169883329 :=
  lucas_prime 146130819488871014795222988113042898495169883329 11 [2, 2, 2, 2, 2, 2, 3, 761098018171203202058453063088765096329009809]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact pr_761098018171203202058453063088765096329009809)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_743196457735778226981255498338902635097887081907 : Nat.Prime 743196457735778226981255498338902635097887081907 :=
  lucas_prime 743196457735778226981255498338902635097887081907 2 [2, 3, 1007137, 835968439, 147120755990515496136864897687557]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact pr_1007137
        · exact pr_835968439
        · exact pr_147120755990515496136864897687557)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1350315475958301941427978537972346115466234251568857 : Nat.Prime 1350315475958301941427978537972346115466234251568857 :=
  lucas_prime 1350315475958301941427978537972346115466234251568857 3 [2, 2, 2, 29, 1543, 8179, 63615941, 81631763, 88808798466102227704126933]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_29
        · exact leaf_1543
        · exact pr_8179
        · exact pr_63615941
        · exact pr_81631763
        · exact pr_88808798466102227704126933)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_5378674478342214502180612855188986005791800314265593 : Nat.Prime 5378674478342214502180612855188986005791800314265593 :=
  lucas_prime 5378674478342214502180612855188986005791800314265593 5 [2, 2, 2, 3, 3, 3, 3, 144583, 619277, 216494793997, 428203897123019832870120977]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact pr_144583
        · exact pr_619277
        · exact pr_216494793997
        · exact pr_428203897123019832870120977)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_38652161373922354028841135957609648246170911355819257 : Nat.Prime 38652161373922354028841135957609648246170911355819257 :=
  lucas_prime 38652161373922354028841135957609648246170911355819257 5 [2, 2, 2, 3, 11, 197, 743196457735778226981255498338902635097887081907]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_11
        · exact leaf_197
        · exact pr_743196457735778226981255498338902635097887081907)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_304305084075546762862036616245624719633532812819463661 : Nat.Prime 304305084075546762862036616245624719633532812819463661 :=
  lucas_prime 304305084075546762862036616245624719633532812819463661 10 [2, 2, 5, 7, 17, 19, 29327, 229462124938468729179779294034900854664294989]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_5
        · exact leaf_7
        · exact leaf_17
        · exact leaf_19
        · exact pr_29327
        · exact pr_229462124938468729179779294034900854664294989)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_204420670105718943961075284564497875801791416088305350729 : Nat.Prime 204420670105718943961075284564497875801791416088305350729 :=
  lucas_prime 204420670105718943961075284564497875801791416088305350729 41 [2, 2, 2, 3, 53, 1163, 7517, 32507, 65809, 8593127358889316010490244314021840763]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_53
        · exact leaf_1163
        · exact pr_7517
        · exact pr_32507
        · exact pr_65809
        · exact pr_8593127358889316010490244314021840763)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1077407710347295715652098616098658767152507725333261744733073029 : Nat.Prime 1077407710347295715652098616098658767152507725333261744733073029 :=
  lucas_prime 1077407710347295715652098616098658767152507725333261744733073029 6 [2, 2, 3, 83, 122661893, 128056240393, 68866867795340654192576212659235902970157]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_83
        · exact pr_122661893
        · exact pr_128056240393
        · exact pr_68866867795340654192576212659235902970157)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_6008683954487976613802761145265651214304038833691725505883373457 : Nat.Prime 6008683954487976613802761145265651214304038833691725505883373457 :=
  lucas_prime 6008683954487976613802761145265651214304038833691725505883373457 10 [2, 2, 2, 2, 3, 11, 41, 89, 991, 27691, 12514202969, 9081468627174907806224032146609369865757]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_11
        · exact leaf_41
        · exact leaf_89
        · exact leaf_991
        · exact pr_27691
        · exact pr_12514202969
        · exact pr_9081468627174907806224032146609369865757)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_223748837875712836170944826695975163138983949800603578125598541050081767067 : Nat.Prime 223748837875712836170944826695975163138983949800603578125598541050081767067 :=
  lucas_prime 223748837875712836170944826695975163138983949800603578125598541050081767067 17 [2, 3, 3, 3, 59, 65183089, 1077407710347295715652098616098658767152507725333261744733073029]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_3
        · exact leaf_3
        · exact leaf_3
        · exact leaf_59
        · exact pr_65183089
        · exact pr_1077407710347295715652098616098658767152507725333261744733073029)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

set_option maxRecDepth 100000 in
theorem pr_1749613123761944979385554302076700258324709743326053182063218316046669339300803556737 : Nat.Prime 1749613123761944979385554302076700258324709743326053182063218316046669339300803556737 :=
  lucas_prime 1749613123761944979385554302076700258324709743326053182063218316046669339300803556737 13 [2, 2, 2, 2, 2, 2, 2, 3, 11, 1851217, 223748837875712836170944826695975163138983949800603578125598541050081767067]
    (by norm_num)
    (by decide)
    (by intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_2
        · exact leaf_3
        · exact leaf_11
        · exact pr_1851217
        · exact pr_223748837875712836170944826695975163138983949800603578125598541050081767067)
    (by decide)
    (by intro q hq1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq1
        rcases hq1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel)

theorem witness_15 : ∃ b ∈ primeBases 15, b ≤ (15 + 3) * (15 + 4) := by
  refine ⟨90, ?_, by decide⟩
  change coeff (15 - 1) < 90 ∧ Nat.Prime (pval 90 15)
  rw [show (15 - 1 : ℕ) = 14 by decide, coeff_14]
  have hval : pval 90 15 = 50868155262355803516031629481 := by
    rw [pval_15 90]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_50868155262355803516031629481⟩

theorem witness_16 : ∃ b ∈ primeBases 16, b ≤ (16 + 3) * (16 + 4) := by
  refine ⟨69, ?_, by decide⟩
  change coeff (16 - 1) < 69 ∧ Nat.Prime (pval 69 16)
  rw [show (16 - 1 : ℕ) = 15 by decide, coeff_15]
  have hval : pval 69 16 = 89233216129517805192768710989 := by
    rw [pval_16 69]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_89233216129517805192768710989⟩

theorem witness_17 : ∃ b ∈ primeBases 17, b ≤ (17 + 3) * (17 + 4) := by
  refine ⟨52, ?_, by decide⟩
  change coeff (17 - 1) < 52 ∧ Nat.Prime (pval 52 17)
  rw [show (17 - 1 : ℕ) = 16 by decide, coeff_16]
  have hval : pval 52 17 = 75594283811736392985425267801 := by
    rw [pval_17 52]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_75594283811736392985425267801⟩

theorem witness_18 : ∃ b ∈ primeBases 18, b ≤ (18 + 3) * (18 + 4) := by
  refine ⟨82, ?_, by decide⟩
  change coeff (18 - 1) < 82 ∧ Nat.Prime (pval 82 18)
  rw [show (18 - 1 : ℕ) = 17 by decide, coeff_17]
  have hval : pval 82 18 = 10046328341507817480516922051661209 := by
    rw [pval_18 82]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_10046328341507817480516922051661209⟩

theorem witness_19 : ∃ b ∈ primeBases 19, b ≤ (19 + 3) * (19 + 4) := by
  refine ⟨164, ?_, by decide⟩
  change coeff (19 - 1) < 164 ∧ Nat.Prime (pval 164 19)
  rw [show (19 - 1 : ℕ) = 18 by decide, coeff_18]
  have hval : pval 164 19 = 222267957225836860990540400633354993198521 := by
    rw [pval_19 164]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_222267957225836860990540400633354993198521⟩

theorem witness_20 : ∃ b ∈ primeBases 20, b ≤ (20 + 3) * (20 + 4) := by
  refine ⟨37, ?_, by decide⟩
  change coeff (20 - 1) < 37 ∧ Nat.Prime (pval 37 20)
  rw [show (20 - 1 : ℕ) = 19 by decide, coeff_19]
  have hval : pval 37 20 = 19893160133399369443351079140937 := by
    rw [pval_20 37]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_19893160133399369443351079140937⟩

theorem witness_21 : ∃ b ∈ primeBases 21, b ≤ (21 + 3) * (21 + 4) := by
  refine ⟨324, ?_, by decide⟩
  change coeff (21 - 1) < 324 ∧ Nat.Prime (pval 324 21)
  rw [show (21 - 1 : ℕ) = 20 by decide, coeff_20]
  have hval : pval 324 21 = 5378674478342214502180612855188986005791800314265593 := by
    rw [pval_21 324]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_5378674478342214502180612855188986005791800314265593⟩

theorem witness_22 : ∃ b ∈ primeBases 22, b ≤ (22 + 3) * (22 + 4) := by
  refine ⟨42, ?_, by decide⟩
  change coeff (22 - 1) < 42 ∧ Nat.Prime (pval 42 22)
  rw [show (22 - 1 : ℕ) = 21 by decide, coeff_21]
  have hval : pval 42 22 = 426442563259134273176746182121891273 := by
    rw [pval_22 42]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_426442563259134273176746182121891273⟩

theorem witness_23 : ∃ b ∈ primeBases 23, b ≤ (23 + 3) * (23 + 4) := by
  refine ⟨39, ?_, by decide⟩
  change coeff (23 - 1) < 39 ∧ Nat.Prime (pval 39 23)
  rw [show (23 - 1 : ℕ) = 22 by decide, coeff_22]
  have hval : pval 39 23 = 3617791549316776545333044928986857219 := by
    rw [pval_23 39]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_3617791549316776545333044928986857219⟩

theorem witness_24 : ∃ b ∈ primeBases 24, b ≤ (24 + 3) * (24 + 4) := by
  refine ⟨96, ?_, by decide⟩
  change coeff (24 - 1) < 96 ∧ Nat.Prime (pval 96 24)
  rw [show (24 - 1 : ℕ) = 23 by decide, coeff_23]
  have hval : pval 96 24 = 146130819488871014795222988113042898495169883329 := by
    rw [pval_24 96]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_146130819488871014795222988113042898495169883329⟩

theorem witness_25 : ∃ b ∈ primeBases 25, b ≤ (25 + 3) * (25 + 4) := by
  refine ⟨116, ?_, by decide⟩
  change coeff (25 - 1) < 116 ∧ Nat.Prime (pval 116 25)
  rw [show (25 - 1 : ℕ) = 24 by decide, coeff_24]
  have hval : pval 116 25 = 1350315475958301941427978537972346115466234251568857 := by
    rw [pval_25 116]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_1350315475958301941427978537972346115466234251568857⟩

theorem witness_26 : ∃ b ∈ primeBases 26, b ≤ (26 + 3) * (26 + 4) := by
  refine ⟨119, ?_, by decide⟩
  change coeff (26 - 1) < 119 ∧ Nat.Prime (pval 119 26)
  rw [show (26 - 1 : ℕ) = 25 by decide, coeff_25]
  have hval : pval 119 26 = 304305084075546762862036616245624719633532812819463661 := by
    rw [pval_26 119]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_304305084075546762862036616245624719633532812819463661⟩

theorem witness_27 : ∃ b ∈ primeBases 27, b ≤ (27 + 3) * (27 + 4) := by
  refine ⟨246, ?_, by decide⟩
  change coeff (27 - 1) < 246 ∧ Nat.Prime (pval 246 27)
  rw [show (27 - 1 : ℕ) = 26 by decide, coeff_26]
  have hval : pval 246 27 = 6008683954487976613802761145265651214304038833691725505883373457 := by
    rw [pval_27 246]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_6008683954487976613802761145265651214304038833691725505883373457⟩

theorem witness_28 : ∃ b ∈ primeBases 28, b ≤ (28 + 3) * (28 + 4) := by
  refine ⟨106, ?_, by decide⟩
  change coeff (28 - 1) < 106 ∧ Nat.Prime (pval 106 28)
  rw [show (28 - 1 : ℕ) = 27 by decide, coeff_27]
  have hval : pval 106 28 = 204420670105718943961075284564497875801791416088305350729 := by
    rw [pval_28 106]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_204420670105718943961075284564497875801791416088305350729⟩

theorem witness_29 : ∃ b ∈ primeBases 29, b ≤ (29 + 3) * (29 + 4) := by
  refine ⟨66, ?_, by decide⟩
  change coeff (29 - 1) < 66 ∧ Nat.Prime (pval 66 29)
  rw [show (29 - 1 : ℕ) = 28 by decide, coeff_28]
  have hval : pval 66 29 = 38652161373922354028841135957609648246170911355819257 := by
    rw [pval_29 66]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_38652161373922354028841135957609648246170911355819257⟩

theorem witness_30 : ∃ b ∈ primeBases 30, b ≤ (30 + 3) * (30 + 4) := by
  refine ⟨704, ?_, by decide⟩
  change coeff (30 - 1) < 704 ∧ Nat.Prime (pval 704 30)
  rw [show (30 - 1 : ℕ) = 29 by decide, coeff_29]
  have hval : pval 704 30 = 1749613123761944979385554302076700258324709743326053182063218316046669339300803556737 := by
    rw [pval_30 704]
    norm_num
  rw [hval]
  exact ⟨by decide, pr_1749613123761944979385554302076700258324709743326053182063218316046669339300803556737⟩

end OMA.A005117H2Proof

theorem OMA.solution : OMA.R_oeis_a005117_R1_H2_R1.H2 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.A005117H2Proof.witness_15
  · exact OMA.A005117H2Proof.witness_16
  · exact OMA.A005117H2Proof.witness_17
  · exact OMA.A005117H2Proof.witness_18
  · exact OMA.A005117H2Proof.witness_19
  · exact OMA.A005117H2Proof.witness_20
  · exact OMA.A005117H2Proof.witness_21
  · exact OMA.A005117H2Proof.witness_22
  · exact OMA.A005117H2Proof.witness_23
  · exact OMA.A005117H2Proof.witness_24
  · exact OMA.A005117H2Proof.witness_25
  · exact OMA.A005117H2Proof.witness_26
  · exact OMA.A005117H2Proof.witness_27
  · exact OMA.A005117H2Proof.witness_28
  · exact OMA.A005117H2Proof.witness_29
  · exact OMA.A005117H2Proof.witness_30


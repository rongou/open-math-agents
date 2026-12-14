import OMAStatements.S_mo_263236
import Mathlib

/-!
# Reduction of MathOverflow 263236: Newton-polygon vertices vs. the 2-adic cancellation locus

-- Credit: @bigdegenenergy

For `1 ≤ k ≤ n`, `H n k` is the `k`-th elementary symmetric function of `1/1, 1/2, …, 1/n`, i.e.,
the coefficient of `X ^ k` in `∏_{i=1}^n (1 + X / i)`. By the theory of `2`-adic Newton polygons
(Hong–Wang / Leonetti–Sanna), the lower convex hull of `k ↦ v₂(H(n, k))` has vertices precisely at
`k = ⌊n / 2^j⌋` (`n / 2 ^ j` in `ℕ`) for `0 ≤ j ≤ ⌊log₂ n⌋`:

* `H1` (provable Newton-polygon vertex valuation formula): whenever `1 ≤ n / 2 ^ j`, the subset of
  multiples of `2 ^ j` in `{1, …, n}` has cardinality `n / 2 ^ j` and strictly minimizes the
  `2`-adic valuation among all `(n / 2 ^ j)`-element subsets, yielding the exact formula
  `padicValRat 2 (H n (n / 2 ^ j)) = -(j * (n / 2 ^ j) + padicValNat 2 (n / 2 ^ j)!)`.
  This single family simultaneously unifies the harmonic numbers `k = 1` (`j = Nat.log 2 n`),
  the reciprocals of factorials `k = n` (`j = 0`), and all intermediate dyadic slices `k = ⌊n/2⌋`,
  `⌊n/4⌋`, `⌊n/8⌋`, …. From this formula and `2 ∣ k!` for `k ≥ 2`, `(1, 1)` is the unique `2`-adic
  integer on the entire vertex locus.
* `H2` (complementary open remainder): on the strict interior of the Newton-polygon edges, where
  `2 ≤ k < n` and `∀ j : ℕ, k ≠ n / 2 ^ j`, multiple `k`-subsets tie for the minimal `2`-adic
  valuation and Eswarathasan–Levine-type `2`-adic cancellations occur (e.g. `H 3 2 = 1`). `H2`
  asserts that only finitely many pairs on this non-vertex cancellation locus give a `2`-adic
  integer.
-/

namespace OMA.R_mo_263236_R2

/-- Exact `2`-adic valuation at every Newton-polygon vertex `k = n / 2 ^ j`: for all `n, j : ℕ`
with `1 ≤ n / 2 ^ j`, the unique minimum-valuation subset `{i ∈ [1, n] : 2 ^ j ∣ i}` strictly
dominates `H n (n / 2 ^ j)`, giving `v₂(H(n, ⌊n / 2^j⌋)) = -(j · ⌊n / 2^j⌋ + v₂(⌊n / 2^j⌋!))`. -/
def H1 : Prop :=
  ∀ n j : ℕ, 1 ≤ n / 2 ^ j →
    padicValRat 2 (OMA.S_mo_263236.H n (n / 2 ^ j)) =
      -((j * (n / 2 ^ j) + padicValNat 2 (n / 2 ^ j).factorial : ℕ) : ℤ)

/-- Complementary open remainder on the non-vertex cancellation locus: only finitely many pairs
`(n, k)` with `2 ≤ k < n` and `∀ j : ℕ, k ≠ n / 2 ^ j` yield a `2`-adic integer `H n k`. -/
def H2 : Prop :=
  {p : ℕ × ℕ | 2 ≤ p.2 ∧ p.2 < p.1 ∧ (∀ j : ℕ, p.2 ≠ p.1 / 2 ^ j) ∧
    0 ≤ padicValRat 2 (OMA.S_mo_263236.H p.1 p.2)}.Finite

lemma div_pow_log_eq_one {n : ℕ} (hn : 1 ≤ n) : n / 2 ^ Nat.log 2 n = 1 := by
  set d := 2 ^ Nat.log 2 n
  have hd : 0 < d := by positivity
  have hle : d ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 * d := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    simpa [d, Nat.pow_succ, mul_comm] using h
  have h1 : 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h2 : n / d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  omega

lemma vertex_eq_one_one (h1 : H1) {n k j : ℕ} (hk : 1 ≤ k) (hjk : k = n / 2 ^ j)
    (hv : 0 ≤ padicValRat 2 (OMA.S_mo_263236.H n k)) : (n, k) = (1, 1) := by
  have hk' : 1 ≤ n / 2 ^ j := hjk ▸ hk
  have hval := h1 n j hk'
  rw [← hjk] at hval
  rw [hval] at hv
  have hsum : j * k + padicValNat 2 k.factorial = 0 := by omega
  have hj0 : j = 0 := by
    rcases eq_or_ne j 0 with h | h
    · exact h
    · exfalso
      have : 1 ≤ j * k := Nat.mul_pos (Nat.pos_of_ne_zero h) hk
      omega
  have hk1 : k = 1 := by
    by_contra hkne
    have hk2 : 2 ≤ k := by omega
    have hdvd : 2 ∣ k.factorial := Nat.dvd_factorial (by decide) hk2
    have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hvpos : 1 ≤ padicValNat 2 k.factorial := one_le_padicValNat_of_dvd hfac_ne hdvd
    omega
  have hn1 : n = 1 := by
    subst hj0
    simpa using hjk.symm.trans hk1
  exact Prod.ext hn1 hk1

theorem main : H1 → H2 → type_of% @OMA.S_mo_263236.main := by
  intro h1 h2
  refine (h2.union (Set.finite_singleton ((1, 1) : ℕ × ℕ))).subset ?_
  rintro ⟨n, k⟩ ⟨hk1, hkn, hv⟩
  simp only at hk1 hkn hv
  by_cases hvert : ∃ j : ℕ, k = n / 2 ^ j
  · rcases hvert with ⟨j, hjk⟩
    exact Or.inr (Set.mem_singleton_iff.mpr (vertex_eq_one_one h1 hk1 hjk hv))
  · push_neg at hvert
    left
    have hkn_lt : k < n := by
      refine lt_of_le_of_ne hkn ?_
      intro heq
      exact hvert 0 (by simp [heq])
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk_eq : k = 1 := by omega
      have hn1 : 1 ≤ n := le_trans hk1 hkn
      exact hvert (Nat.log 2 n) (hk_eq.trans (div_pow_log_eq_one hn1).symm)
    exact ⟨hk2, hkn_lt, hvert, hv⟩

end OMA.R_mo_263236_R2

-- Credit: @MBimrose
import OMAStatements.S_mo_476702

/-!
# mo-476702.R1 — reduction of the p-adic valuation question for A(n) = 1! + ... + n!

Reduction file (target `OMA.S_mo_476702.main`, the open question of MathOverflow 476702).
All lemmas below are ported from a kernel-checked proof of this reduction and are
restated with the sum for `A n` written out, because this file may only declare `H1`, `H2`
and auxiliary theorems (no abbreviations).  No proof hole and no axiom.

WHAT IS PROVED HERE (complete proofs only):
1. `dvd_congr` — divisibility is invariant under a `Nat.ModEq`.
2. `factorization_eq_one_iff` — for `n ≠ 0` and `p` prime, `v_p(n) = 1 ↔ p ∣ n ∧ p ^ 2 ∤ n`.
3. `A_mod_prime`, `A_mod_prime_sq` — the two truncation congruences for the sum.
4. `A_modEq_two_p_sub_one`, `p_sq_dvd_A_iff_two_p_sub_one`,
   `factorization_A_eq_one_iff_two_p_sub_one` — for `2 * p ≤ n` the p-adic behaviour of
   `A n` is frozen at `n = 2 * p - 1`.
5. `main : H1 → H2 → OMA.S_mo_476702.main` — the target follows from the two open cases,
   by splitting on `n < 2 * p`.

THE OWED STEPS (both OPEN; the target is not solved by this file):
* `H1` — the short case `n < 2 * p` (the hard range; Wilson plus maximality of `p`).
* `H2` — the tail case `2 * p ≤ n`, reduced by 4 to the single number `A (2 * p - 1)`.
-/

namespace OMA.R_mo_476702_R1

open Finset

/-- For `k ≥ p`, `p` divides `k!`. -/
theorem prime_dvd_factorial {p k : ℕ} (hp : p.Prime) (hk : p ≤ k) : p ∣ k.factorial :=
  Nat.dvd_factorial hp.pos hk

/-- For `k ≥ 2p`, `p ^ 2` divides `k!`. -/
theorem prime_sq_dvd_factorial {p k : ℕ} (hp : p.Prime) (hk : 2 * p ≤ k) :
    p ^ 2 ∣ k.factorial := by
  have hpk : p ≤ k := by omega
  have h1 : p ∣ p.factorial := Nat.dvd_factorial hp.pos le_rfl
  have h2 : p ∣ (k - p).factorial := Nat.dvd_factorial hp.pos (by omega)
  have hmul : p * p ∣ p.factorial * (k - p).factorial := Nat.mul_dvd_mul h1 h2
  have hdvd : p.factorial * (k - p).factorial ∣ k.factorial :=
    Nat.factorial_mul_factorial_dvd_factorial hpk
  have hfin : p * p ∣ k.factorial := hmul.trans hdvd
  rwa [pow_two]

/-- `∑_{k=1}^{n} k! ≡ ∑_{k=1}^{p-1} k! [MOD p]` for a prime `p ≤ n`. -/
theorem A_mod_prime (n p : ℕ) (hp : p.Prime) (hn : p ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k.factorial) ≡
      (∑ k ∈ Finset.Icc 1 (p - 1), k.factorial) [MOD p] := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (p - 1) ∪ Finset.Icc p n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (p - 1)) (Finset.Icc p n) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_Icc] at hk hk'
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : (∑ k ∈ Finset.Icc p n, k.factorial) ≡ 0 [MOD p] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact Finset.dvd_sum fun k hk => by
      simp only [Finset.mem_Icc] at hk
      exact prime_dvd_factorial hp hk.1
  have := Nat.ModEq.add_left (∑ k ∈ Finset.Icc 1 (p - 1), k.factorial) hzero
  simpa using this

/-- `∑_{k=1}^{n} k! ≡ ∑_{k=1}^{min n (2p-1)} k! [MOD p ^ 2]` for a prime `p`. -/
theorem A_mod_prime_sq (n p : ℕ) (hp : p.Prime) :
    (∑ k ∈ Finset.Icc 1 n, k.factorial) ≡
      (∑ k ∈ Finset.Icc 1 (min n (2 * p - 1)), k.factorial) [MOD p ^ 2] := by
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hn : n ≤ 2 * p - 1
  · rw [Nat.min_eq_left hn]
  · have hmin : min n (2 * p - 1) = 2 * p - 1 := Nat.min_eq_right (by omega)
    rw [hmin]
    show (∑ k ∈ Finset.Icc 1 n, k.factorial) ≡
      (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial) [MOD p ^ 2]
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 (2 * p - 1) ∪ Finset.Icc (2 * p) n := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 * p - 1)) (Finset.Icc (2 * p) n) := by
      rw [Finset.disjoint_left]
      intro k hk hk'
      simp only [Finset.mem_Icc] at hk hk'
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : (∑ k ∈ Finset.Icc (2 * p) n, k.factorial) ≡ 0 [MOD p ^ 2] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact Finset.dvd_sum fun k hk => by
        simp only [Finset.mem_Icc] at hk
        exact prime_sq_dvd_factorial hp hk.1
    have := Nat.ModEq.add_left (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial) hzero
    simpa using this

/-- Divisibility is invariant under `Nat.ModEq`. -/
theorem dvd_congr {a b m : ℕ} (h : a ≡ b [MOD m]) : m ∣ a ↔ m ∣ b := by
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h0 => h.symm.trans h0, fun h0 => h.trans h0⟩

/-- For `n ≠ 0` and `p` prime: the exponent of `p` in `n` is `1` iff `p ∣ n` but `p ^ 2 ∤ n`. -/
theorem factorization_eq_one_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    n.factorization p = 1 ↔ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
  have h1 : p ∣ n ↔ 1 ≤ n.factorization p := hp.dvd_iff_one_le_factorization hn
  have h2 : p ^ 2 ∣ n ↔ 2 ≤ n.factorization p := hp.pow_dvd_iff_le_factorization hn
  constructor
  · intro h
    exact ⟨h1.mpr (by omega), fun hd => by have := h2.mp hd; omega⟩
  · rintro ⟨hd, hnd⟩
    have hge : 1 ≤ n.factorization p := h1.mp hd
    have hlt : ¬ 2 ≤ n.factorization p := fun h => hnd (h2.mpr h)
    omega

/-- The sum `1! + ... + n!` is positive for `n ≥ 1`. -/
theorem A_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ k ∈ Finset.Icc 1 n, k.factorial := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  exact Finset.sum_pos (fun k _ => Nat.factorial_pos k) hne

/-- The sum `1! + ... + n!` is nonzero for `n ≥ 1`. -/
theorem A_ne_zero {n : ℕ} (hn : 1 ≤ n) : (∑ k ∈ Finset.Icc 1 n, k.factorial) ≠ 0 :=
  (A_pos hn).ne'

/-- For `2 * p ≤ n`, `A n ≡ A (2 * p - 1) [MOD p]`. -/
theorem A_modEq_two_p_sub_one {n p : ℕ} (hp : p.Prime) (hn : 2 * p ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k.factorial) ≡
      (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial) [MOD p] := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : (∑ k ∈ Finset.Icc 1 n, k.factorial) ≡
      (∑ k ∈ Finset.Icc 1 (p - 1), k.factorial) [MOD p] := A_mod_prime n p hp (by omega)
  have h2 : (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial) ≡
      (∑ k ∈ Finset.Icc 1 (p - 1), k.factorial) [MOD p] :=
    A_mod_prime (2 * p - 1) p hp (by omega)
  exact h1.trans h2.symm

/-- **The reduction.** For `2 * p ≤ n`, `p ^ 2 ∣ A n ↔ p ^ 2 ∣ A (2 * p - 1)`: beyond `2 * p`
every term of the sum is `p ^ 2`-divisible, so the p-adic behaviour of `A n` is frozen at
`n = 2 * p - 1`. -/
theorem p_sq_dvd_A_iff_two_p_sub_one {n p : ℕ} (hp : p.Prime) (hn : 2 * p ≤ n) :
    p ^ 2 ∣ (∑ k ∈ Finset.Icc 1 n, k.factorial) ↔
      p ^ 2 ∣ (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hmin : min n (2 * p - 1) = 2 * p - 1 :=
    Nat.min_eq_right (by omega)
  have h := A_mod_prime_sq n p hp
  rw [hmin] at h
  exact dvd_congr h

/-- For `2 * p ≤ n` the exponent of `p` in `A n` is `1` iff it is `1` in `A (2 * p - 1)`. -/
theorem factorization_A_eq_one_iff_two_p_sub_one {n p : ℕ} (hp : p.Prime) (hn : 2 * p ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k.factorial).factorization p = 1 ↔
      (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial).factorization p = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hn0 : (∑ k ∈ Finset.Icc 1 n, k.factorial) ≠ 0 := A_ne_zero (by omega)
  have hm0 : (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial) ≠ 0 := A_ne_zero (by omega)
  rw [factorization_eq_one_iff hp hn0, factorization_eq_one_iff hp hm0,
    dvd_congr (A_modEq_two_p_sub_one hp hn), p_sq_dvd_A_iff_two_p_sub_one hp hn]

/-- **Step H1 (OPEN).** The short case `n < 2 * p`: `p` is the largest prime factor of
`A n = 1! + ... + n!` and `p` occurs exactly once. This is the hard range: every term with
`p ≤ k < 2 * p` carries one factor `p`, and the maximality of `p` has to rule out a second one. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → ∀ p : ℕ, p.Prime → p ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial →
    (∀ q : ℕ, q.Prime → q ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial → q ≤ p) →
    n < 2 * p → (∑ k ∈ Finset.Icc 1 n, k.factorial).factorization p = 1

/-- **Step H2 (OPEN).** The tail case `2 * p ≤ n`, reduced to the single number `A (2 * p - 1)`:
if `p` is the largest prime factor of `A n` and `2 * p ≤ n`, then `p` occurs exactly once in
`A (2 * p - 1)`; the `n`-dependence disappears by the frozen-`n` reduction above. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n : ℕ, 3 < n → 2 * p ≤ n →
    p ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial →
    (∀ q : ℕ, q.Prime → q ∣ ∑ k ∈ Finset.Icc 1 n, k.factorial → q ≤ p) →
    (∑ k ∈ Finset.Icc 1 (2 * p - 1), k.factorial).factorization p = 1

/-- **The target follows from the two open cases.** Split on `n < 2 * p`; in the tail case
the valuation of `p` in `A n` equals the one in `A (2 * p - 1)`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_476702.main := by
  intro h1 h2 n hn p hp hd hmax
  rcases lt_or_ge n (2 * p) with h | h
  · exact h1 n hn p hp hd hmax h
  · exact (factorization_A_eq_one_iff_two_p_sub_one hp h).mpr (h2 p hp n hn h hd hmax)

end OMA.R_mo_476702_R1

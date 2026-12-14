/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Sudharsan Rajendiran (upstream commit 83a2a46e445b0208daca593643b3bd75412f927c).
Proof from @PythonProgrammer77 (PR #191456, commit e15242715113bf9cd3df49b687c8d708776a1742).
Source: https://github.com/lefttosolve2/open-math-agents/blob/e15242715113bf9cd3df49b687c8d708776a1742/proofs/oeis-a221471.lean
Changes: added source attribution and normalized line endings, and resolved eight style-linter warnings (unnecessary `<;>` focus, an unused `push_cast`, a `simpa`->`simp`, and an unreachable `decide`).
-/

import OMAStatements.S_oeis_a221471

/-!
# Squares that are differences of two Lucas numbers

Colin Barker's 2013 recurrence, closed form and generating function in OEIS A221471
follow by classifying every opposite-parity solution and using the same-parity theorem.
For i>j of opposite parity the triples (i,j,m) are (3,2,1), (5,0,3), (5,4,2),
(8,5,6), (11,2,14) and (17,12,57).

A modular sieve puts the indices in sixteen signed residue classes modulo 55440.
Relative to each representative, a shift by 55440 times a power of two changes the
Lucas terms by phases of order two, four or eight modulo selected Lucas divisors.
Quadratic reciprocity reduces the obstruction in each phase to a character at a fixed
modulus. The proof checks the full cycles of the Lucas and Fibonacci residue pairs.
Every solution lifts only to the same representative, so its indices equal that pair.

The opposite-parity descent and its Lean implementation are by @PythonProgrammer77.
The same-parity classification of Şiar and Keskin, and the enumeration and series
lemmas below, use code from @vick33 in upstream reduction 167554, @jh005479-sudo in
reduction 154934, and the factorization observations of @perturbedmuffin.
The statement was formalized by Sudharsan Rajendiran. The Jacobi evaluator is
adapted with attribution from the pinned Mathlib.

Sources: https://oeis.org/A221471 and https://doi.org/10.18514/MMN.2021.2852
Upstream reductions: https://github.com/lefttosolve2/open-math-agents/pull/167554
and https://github.com/lefttosolve2/open-math-agents/pull/154934
-/


namespace OMA.A221471
open S_oeis_a221471
open scoped goldenRatio

theorem lucas_pos (n : ℕ) : 0 < L n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [L]; omega

theorem lucas_binet (n : ℕ) : (L n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [L]
  | one => simp [L, Real.goldenRatio_add_goldenConj]
  | more n h0 h1 =>
    rw [L, Int.cast_add, h1, h0]
    simp only [pow_add, pow_one, Real.goldenRatio_sq, Real.goldenConj_sq]
    ring

theorem lucas_trace (m t : ℕ) : L (m + 2 * t) + (-1 : ℤ) ^ t * L m = L t * L (m + t) := by
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, lucas_binet, lucas_binet, lucas_binet, ← hprod]
  rw [show 2 * t = t + t by omega]
  simp only [pow_add]
  ring

theorem lucas_double (t : ℕ) : L (2 * t) = L t ^ 2 - 2 * (-1 : ℤ) ^ t := by
  have h := lucas_trace 0 t
  norm_num [L] at h
  nlinarith

private theorem trace_shift (Q : ℕ → ℤ) (t : ℕ)
    (trace : ∀ n : ℕ, Q (n + 2 * t) + (-1 : ℤ) ^ t * Q n = L t * Q (n + t))
    (m u : ℕ) :
    Q (m + 2 * t * u) ≡ (-((-1 : ℤ) ^ t)) ^ u * Q m [ZMOD L t] := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hstep (n : ℕ) : Q (n + 2 * t) ≡ -((-1 : ℤ) ^ t) * Q n [ZMOD L t] := by
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-Q (n + t), ?_⟩
      linear_combination -(trace n)
    rw [show m + 2 * t * (u + 1) = (m + 2 * t * u) + 2 * t by ring, pow_succ']
    refine (hstep (m + 2 * t * u)).trans ?_
    simpa only [mul_assoc] using Int.ModEq.mul (Int.ModEq.refl (n := L t) (-((-1 : ℤ) ^ t))) ih

theorem lucas_shift (m t u : ℕ) :
    L (m + 2 * t * u) ≡ (-((-1 : ℤ) ^ t)) ^ u * L m [ZMOD L t] :=
  trace_shift L t (fun n => lucas_trace n t) m u

private theorem lucas_double_modfour {t : ℕ} (ht : Even t) (hmod : L t % 4 = 3) :
    L (2 * t) % 4 = 3 := by
  have h : L t ≡ 3 [ZMOD 4] := by simpa [Int.ModEq] using hmod
  have he := (h.pow 2).sub (Int.ModEq.refl (n := 4) 2)
  have hd : L (2 * t) = L t ^ 2 - 2 := by rw [lucas_double, ht.neg_one_pow, mul_one]
  rw [← hd] at he
  simpa [Int.ModEq] using he

/-- Factor a positive multiple of four with odd quotient and index modulus 3 mod 4. -/
theorem lucas_shift_decomposition (s : ℕ) (hs : 0 < s) :
    ∃ t u : ℕ, 2 ≤ t ∧ Even t ∧ L t % 4 = 3 ∧ Odd u ∧ 4 * s = 2 * t * u := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hodd : Odd s
    · exact ⟨2, s, by decide, by decide, by decide, hodd, by ring⟩
    have hs2 : s = 2 * (s / 2) := by
      rw [Nat.odd_iff] at hodd
      omega
    obtain ⟨t, u, ht, he, hm, hu, htu⟩ := ih (s / 2) (by omega) (by omega)
    refine ⟨2 * t, u, by omega, ⟨t, by ring⟩, lucas_double_modfour he hm, hu, ?_⟩
    calc
      4 * s = 2 * (4 * (s / 2)) := by omega
      _ = 2 * (2 * t * u) := by rw [htu]
      _ = 2 * (2 * t) * u := by ring

/-- The negative of a unit square cannot be a square modulo a number congruent to 3 mod 4. -/
theorem neg_sq_not_sq {M : ℕ} (hM : M % 4 = 3) {a x : ℤ} (hc : a.gcd (M : ℤ) = 1) :
    ¬ x ^ 2 ≡ -(a ^ 2) [ZMOD (M : ℤ)] := by
  intro h
  have ho : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hM)
  have he : jacobiSym (x ^ 2) M = jacobiSym (-(a ^ 2)) M := jacobiSym.mod_left' h
  rw [jacobiSym.pow_left, ← neg_one_mul, jacobiSym.mul_left,
    jacobiSym.sq_one' hc, mul_one, jacobiSym.at_neg_one ho,
    ZMod.χ₄_nat_three_mod_four hM] at he
  nlinarith [sq_nonneg (jacobiSym x M)]

private theorem square_modfour (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  have h0 := Int.emod_nonneg x (by decide : (4 : ℤ) ≠ 0)
  have h4 := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 4)
  interval_cases (x % 4) <;> decide

private theorem no_sq_eq_lucas_even {t : ℕ} {x : ℤ} (h : L (2 * t) = x ^ 2) : False := by
  have h2 : (2 * (-1 : ℤ) ^ t) % 4 = 2 := by
    rcases Nat.even_or_odd t with he | ho
    · rw [he.neg_one_pow]; decide
    · rw [ho.neg_one_pow]; decide
  have hs := congrArg (fun z : ℤ => z % 4) ((lucas_double t).symm.trans h)
  change (L t ^ 2 - 2 * (-1 : ℤ) ^ t) % 4 = x ^ 2 % 4 at hs
  rw [Int.sub_emod, h2] at hs
  rcases square_modfour (L t) with hz | hz <;> rw [hz] at hs <;> norm_num at hs <;>
    rcases square_modfour x with hx | hx <;> omega

private theorem gcd_lucas_two {t : ℕ} (h : L t % 4 = 3) :
    (2 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  apply (Int.gcd_natCast_natCast 2 _).trans
  apply Nat.Coprime.gcd_eq_one
  apply Nat.coprime_two_left.mpr
  rw [Nat.odd_iff]
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hm : (L t).toNat % 4 = 3 := by
    exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact h)
  omega

/-- Cohn's classification of squares in the Lucas sequence. -/
theorem lucas_square_iff (n : ℕ) : (∃ x : ℤ, L n = x ^ 2) ↔ n = 1 ∨ n = 3 := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hn : Even n
    · obtain ⟨t, ht⟩ := hn
      rw [show n = 2 * t by omega] at hx
      exact (no_sq_eq_lucas_even hx).elim
    by_contra hb
    let b := n % 4
    have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
    have hbase : b = 1 ∨ b = 3 := by dsimp [b]; omega
    let s := n / 4
    have hns : n = b + 4 * s := by dsimp [b, s]; omega
    have hs : 0 < s := by omega
    obtain ⟨t, u, _, hte, hmod, huo, htu⟩ := lucas_shift_decomposition s hs
    have hh := lucas_shift b t u
    rw [hte.neg_one_pow, huo.neg_one_pow, neg_one_mul, ← htu, ← hns, hx] at hh
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    have hm : (L t).toNat % 4 = 3 := by
      exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact hmod)
    rw [← hcast] at hh
    rcases hbase with h1 | h3
    · rw [h1] at hh
      exact neg_sq_not_sq hm (a := 1) (by simp) (by simpa [L] using hh)
    · rw [h3] at hh
      exact neg_sq_not_sq hm (a := 2) (gcd_lucas_two hmod) (by norm_num [L] at hh ⊢; exact hh)
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

private theorem lucas_period (M : ℤ) (P : ℕ)
    (h0 : L P ≡ L 0 [ZMOD M]) (h1 : L (P + 1) ≡ L 1 [ZMOD M]) (n : ℕ) :
    L (n + P) ≡ L n [ZMOD M] := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [zero_add] using h0
  | one => simpa only [add_comm 1 P] using h1
  | more n h0 h1 =>
    rw [show n + 2 + P = (n + P) + 2 by omega, L, L,
      show n + P + 1 = n + 1 + P by omega]
    exact h1.add h0

private theorem lucas_period_reduce (M : ℤ) {P : ℕ}
    (h0 : L P ≡ L 0 [ZMOD M]) (h1 : L (P + 1) ≡ L 1 [ZMOD M]) (n : ℕ) :
    L n ≡ L (n % P) [ZMOD M] := by
  let m := n % P
  have per (a k : ℕ) : L (a + k * P) ≡ L a [ZMOD M] := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [show a + (k + 1) * P = (a + k * P) + P by ring]
      exact (lucas_period M P h0 h1 _).trans h
  have h := per m (n / P)
  rwa [show m + n / P * P = n by dsimp [m]; rw [mul_comm]; exact Nat.mod_add_div n P] at h

private theorem lucas_mod_three {t : ℕ} (ht : 4 ∣ t) : L t % 3 ≠ 0 := by
  have hm := lucas_period_reduce (P := 8) 3 (by decide) (by decide) t
  change L t % 3 = L (t % 8) % 3 at hm
  obtain ⟨k, hk⟩ := ht
  have hcases : t % 8 = 0 ∨ t % 8 = 4 := by omega
  rcases hcases with h | h <;> rw [h] at hm <;> norm_num [L] at hm <;> omega

private theorem lucas_mod_eight_odd {t : ℕ} (ht : Odd t) :
    L t % 8 ≠ 0 ∧ L t % 8 ≠ 2 := by
  have hm := lucas_period_reduce (P := 12) 8 (by decide) (by decide) t
  change L t % 8 = L (t % 12) % 8 at hm
  have hs := Nat.odd_iff.mp ht
  have hp : t % 12 < 12 := Nat.mod_lt _ (by decide)
  interval_cases h : t % 12 <;> norm_num [L] at hm <;> omega

private theorem two_sq_mod8 (x : ℤ) : (2 * x ^ 2) % 8 = 0 ∨ (2 * x ^ 2) % 8 = 2 := by
  rcases square_modfour x with hz | ho
  · have hm : x ^ 2 ≡ 0 [ZMOD 4] := by simpa [Int.ModEq] using hz
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
    left
    have e : 2 * x ^ 2 = 8 * (-k) := by linarith
    simp [e]
  · have hm : x ^ 2 ≡ 1 [ZMOD 4] := by simpa [Int.ModEq] using ho
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm
    right
    have e : 2 * x ^ 2 = 2 + 8 * (-k) := by linarith
    rw [e]
    omega

private theorem lucas_shift_even_odd (m t u : ℕ) (ht : Even t) (hu : Odd u) :
    L (m + 2 * t * u) ≡ -L m [ZMOD L t] := by
  simpa only [ht.neg_one_pow, hu.neg_one_pow, neg_one_mul] using lucas_shift m t u

private theorem lucas_shift_decomposition_eight (s : ℕ) (hs : 0 < s) :
    ∃ t u : ℕ, 4 ∣ t ∧ Even t ∧ L t % 4 = 3 ∧ Odd u ∧ 8 * s = 2 * t * u := by
  obtain ⟨v, u, _, hv, hm, hu, htu⟩ := lucas_shift_decomposition s hs
  have hv4 : 4 ∣ 2 * v := by
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, by omega⟩
  refine ⟨2 * v, u, hv4, ⟨v, by ring⟩, lucas_double_modfour hv hm, hu, ?_⟩
  calc
    8 * s = 2 * (4 * s) := by ring
    _ = 2 * (2 * v * u) := congrArg (2 * ·) htu
    _ = 2 * (2 * v) * u := by ring

private theorem lucas_nat_mod_four {t : ℕ} (ht : L t % 4 = 3) : (L t).toNat % 4 = 3 := by
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  exact_mod_cast (show (((L t).toNat % 4 : ℕ) : ℤ) = 3 by rw [Int.natCast_mod, hcast]; exact ht)

private theorem lucas_gcd_six {t : ℕ} (ht : 4 ∣ t) (hm : L t % 4 = 3) :
    (6 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  change ((6 : ℕ) : ℤ).gcd ((L t).toNat : ℤ) = 1
  rw [Int.gcd_natCast_natCast]
  apply Nat.Coprime.gcd_eq_one
  have h2 : (2 : ℕ).Coprime (L t).toNat :=
    Nat.coprime_two_left.mpr <| Nat.odd_iff.mpr <| Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hm)
  have h3 : (3 : ℕ).Coprime (L t).toNat := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero]
    intro h
    apply lucas_mod_three ht
    have e := congrArg (fun x : ℕ => (x : ℤ)) h
    simpa [Int.natCast_mod, hcast] using e
  exact h2.mul_left h3

private theorem double_lucas_neg_six_obstruction {n t : ℕ} {x : ℤ}
    (ht : 4 ∣ t) (hm : L t % 4 = 3) (hn : L n ≡ -L 6 [ZMOD L t])
    (hx : L n = 2 * x ^ 2) : False := by
  have hh := hn.mul_left 2
  rw [hx] at hh
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have h : (2 * x) ^ 2 ≡ -((6 : ℤ) ^ 2) [ZMOD ((L t).toNat : ℤ)] := by
    rw [hcast, show (2 * x) ^ 2 = 2 * (2 * x ^ 2) by ring]
    norm_num [L] at hh ⊢
    exact hh
  exact neg_sq_not_sq (lucas_nat_mod_four hm) (lucas_gcd_six ht hm) h

/-- Cohn's classification of Lucas numbers equal to twice a square. -/
theorem lucas_twice_square_iff (n : ℕ) : (∃ x : ℤ, L n = 2 * x ^ 2) ↔ n = 0 ∨ n = 6 := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases hn : Odd n
    · obtain ⟨h0, h2⟩ := lucas_mod_eight_odd hn
      rw [hx] at h0 h2
      exact ((two_sq_mod8 x).elim h0 h2).elim
    by_contra hb
    have hpos : 0 < n := by omega
    have hne : n ≠ 6 := by omega
    have he : n % 2 = 0 := by rw [Nat.odd_iff] at hn; omega
    by_cases h4 : n % 4 = 0
    · let s := n / 4
      have hns : n = 4 * s := by dsimp [s]; omega
      obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
      have hh := (lucas_shift_even_odd 0 t u hte huo).mul_left 2
      rw [zero_add, ← htu, ← hns, hx] at hh
      have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have h : (2 * x) ^ 2 ≡ -((2 : ℤ) ^ 2) [ZMOD ((L t).toNat : ℤ)] := by
        rw [hcast, show (2 * x) ^ 2 = 2 * (2 * x ^ 2) by ring]
        norm_num [L] at hh ⊢
        exact hh
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (gcd_lucas_two hm) h
    rcases (show n % 8 = 2 ∨ n % 8 = 6 by omega) with hn2 | hn6
    · let s := (n + 6) / 8
      have hns : n + 6 = 8 * s := by dsimp [s]; omega
      obtain ⟨t, u, ht, hte, hm, huo, htu⟩ := lucas_shift_decomposition_eight s (by omega)
      have hP : L (n + 6) ≡ -L 0 [ZMOD L t] := by
        rw [hns, htu, ← zero_add (2 * t * u)]
        exact lucas_shift_even_odd 0 t u hte huo
      have hP6 : L (n + 12) ≡ -L 6 [ZMOD L t] := by
        rw [show n + 12 = 6 + (n + 6) by omega, hns, htu]
        exact lucas_shift_even_odd 6 t u hte huo
      have hnL : L n = L 6 * L (n + 6) - L (n + 12) := by
        have h := lucas_trace n 6
        norm_num at h
        linarith
      have hnMod := (hP.mul_left (L 6)).sub hP6
      rw [← hnL, show L 6 * -L 0 - -L 6 = -L 6 by norm_num [L]] at hnMod
      exact double_lucas_neg_six_obstruction ht hm hnMod hx
    · let s := (n - 6) / 8
      have hns : n = 6 + 8 * s := by dsimp [s]; omega
      obtain ⟨t, u, ht, hte, hm, huo, htu⟩ := lucas_shift_decomposition_eight s (by omega)
      have hnMod : L n ≡ -L 6 [ZMOD L t] := by
        rw [hns, htu]
        exact lucas_shift_even_odd 6 t u hte huo
      exact double_lucas_neg_six_obstruction ht hm hnMod hx
  · rintro (rfl | rfl)
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩

theorem lucas_difference_odd_half_gap (m t : ℕ) (ht : Odd t) :
    L (m + 2 * t) - L m = L t * L (m + t) := by
  have h := lucas_trace m t
  rw [ht.neg_one_pow, neg_one_mul] at h
  linarith

theorem lucas_difference_even_half_gap (m t : ℕ) (ht : Even t) :
    L (m + 2 * t) - L m = 5 * (Nat.fib t : ℤ) * (Nat.fib (m + t) : ℤ) := by
  have hprod : φ ^ t * ψ ^ t = (1 : ℝ) := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, ht.neg_one_pow]
  have hsqrt : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, lucas_binet, Real.coe_fib_eq, Real.coe_fib_eq]
  rw [show 2*t = t+t by omega]
  simp only [pow_add]
  field_simp
  linear_combination
    ((φ ^ m + ψ ^ m) * (Real.sqrt 5)^2) * hprod +
    (φ ^ m * φ ^ t * φ ^ t + ψ ^ m * ψ ^ t * ψ ^ t -
      (φ ^ m + ψ ^ m) * φ ^ t * ψ ^ t) * hsqrt

theorem fib_trace (m t : ℕ) :
    (Nat.fib (m + 2 * t) : ℤ) + (-1 : ℤ) ^ t * (Nat.fib m : ℤ) =
      L t * (Nat.fib (m + t) : ℤ) := by
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [Real.coe_fib_eq, Real.coe_fib_eq, Real.coe_fib_eq, lucas_binet, ← hprod]
  rw [show 2*t = t+t by omega]
  simp only [pow_add, div_eq_mul_inv]
  ring

theorem fib_lucas_double (t : ℕ) : (Nat.fib (2 * t) : ℤ) = L t * (Nat.fib t : ℤ) := by
  simpa using fib_trace 0 t

theorem fib_lucas_pell (t : ℕ) :
    L t ^ 2 - 5 * (Nat.fib t : ℤ) ^ 2 = 4 * (-1 : ℤ) ^ t := by
  have hsqrt : (Real.sqrt 5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : φ ^ t * ψ ^ t = (-1 : ℝ) ^ t := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [lucas_binet, Real.coe_fib_eq, ← hprod]
  field_simp
  linear_combination (φ ^ t - ψ ^ t) ^ 2 * hsqrt

theorem lucas_fib_gcd_le_two (t : ℕ) : (L t).toNat.gcd (Nat.fib t) ≤ 2 := by
  let g := (L t).toNat.gcd (Nat.fib t)
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hL : (g : ℤ) ∣ L t := hcast ▸ Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hF : (g : ℤ) ∣ (Nat.fib t : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hd : (g : ℤ) ^ 2 ∣ 4 * (-1 : ℤ) ^ t := by
    rw [← fib_lucas_pell]
    have hL2 : (g : ℤ)^2 ∣ L t ^ 2 := by simpa only [pow_two] using mul_dvd_mul hL hL
    have hF2 : (g : ℤ)^2 ∣ (Nat.fib t : ℤ)^2 := by simpa only [pow_two] using mul_dvd_mul hF hF
    exact hL2.sub (dvd_mul_of_dvd_right hF2 _)
  have h4 : (g : ℤ) ^ 2 ∣ 4 := by
    rcases Nat.even_or_odd t with he | ho
    · simpa only [he.neg_one_pow, mul_one] using hd
    · simpa only [ho.neg_one_pow, mul_neg, mul_one, dvd_neg] using hd
  have h4' : g ^ 2 ∣ (4 : ℕ) := by exact_mod_cast h4
  have hle : g ^ 2 ≤ 4 := Nat.le_of_dvd (by decide) h4'
  by_contra! hgt
  have h : (3 : ℕ) ^ 2 ≤ g ^ 2 := Nat.pow_le_pow_left (by omega) _
  omega

/-- A square product is a common gcd times two square factors. -/
theorem square_product_split {a b x : ℕ} (ha : 0 < a) (h : a * b = x ^ 2) :
    ∃ r s : ℕ, a = a.gcd b * r ^ 2 ∧ b = a.gcd b * s ^ 2 := by
  let d := a.gcd b
  let a' := a / d
  let b' := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have ha' : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hd2 : d ^ 2 ∣ x ^ 2 := by
    use a' * b'
    rw [← h, ← ha', ← hb']
    ring
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide)).mp hd2
  have hprod : a' * b' = y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      d ^ 2 * (a' * b') = (d * a') * (d * b') := by ring
      _ = x ^ 2 := by rw [ha', hb', h]
      _ = d ^ 2 * y ^ 2 := by rw [hy, mul_pow]
  have hcp : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hd
  have hunit : IsUnit (gcd a' b') := by
    change IsUnit (a'.gcd b')
    rw [hcp.gcd_eq_one]
    exact isUnit_one
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow hunit hprod
  have hunit' : IsUnit (gcd b' a') := by simpa only [gcd_comm] using hunit
  have hprod' : b' * a' = y ^ 2 := by rwa [mul_comm]
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow hunit' hprod'
  exact ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩

private theorem fib_shift_even_odd (m t u : ℕ) (ht : Even t) (hu : Odd u) :
    (Nat.fib (m + 2 * t * u) : ℤ) ≡ -(Nat.fib m : ℤ) [ZMOD L t] := by
  simpa only [ht.neg_one_pow, hu.neg_one_pow, neg_one_mul] using
    trace_shift (fun n => (Nat.fib n : ℤ)) t (fun n => fib_trace n t) m u

private theorem fib_not_square_odd {n : ℕ} {x : ℕ} (hn : Odd n) (h1 : n ≠ 1)
    (hx : Nat.fib n = x ^ 2) : False := by
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  by_cases hn4 : n % 4 = 1
  · let s := n / 4
    have hns : n = 1 + 4 * s := by dsimp [s]; omega
    obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
    have h := fib_shift_even_odd 1 t u hte huo
    rw [← htu, ← hns, hx] at h
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at h
    exact neg_sq_not_sq (lucas_nat_mod_four hm) (a := 1) (by simp) (by simpa using h)
  let s := (n + 1) / 4
  have hns : n + 1 = 4 * s := by dsimp [s]; omega
  obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
  have h0 := fib_shift_even_odd 0 t u hte huo
  have h1 := fib_shift_even_odd 1 t u hte huo
  rw [zero_add, ← htu, ← hns] at h0
  rw [← htu, ← hns, show 1 + (n + 1) = n + 2 by omega] at h1
  have h := h1.sub h0
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hf : (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) = Nat.fib n := by
    rw [Nat.fib_add_two, Nat.cast_add, add_sub_cancel_right]
  rw [hf, hx, ← hcast] at h
  exact neg_sq_not_sq (lucas_nat_mod_four hm) (a := 1) (by simp) (by simpa using h)

private theorem eight_not_square_nat (x : ℕ) : (8 : ℕ) ≠ x ^ 2 := by
  intro h
  by_cases h3 : x < 3
  · interval_cases x <;> norm_num at h
  have hl : (3 : ℕ) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) _
  omega

/-- Cohn's classification of squares in the Fibonacci sequence. -/
theorem fib_square_iff (n : ℕ) :
    (∃ x : ℕ, Nat.fib n = x ^ 2) ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 12 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨t, ht⟩ := hn
      have hnt : n = 2 * t := by omega
      by_cases ht0 : t = 0
      · exact Or.inl (by omega)
      let a := (L t).toNat
      let b := Nat.fib t
      have hcast : (a : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have ha : 0 < a := by
        have h := lucas_pos t
        exact_mod_cast (show (0 : ℤ) < (a : ℤ) by rwa [hcast])
      have hab : a * b = x ^ 2 := by
        have h := fib_lucas_double t
        rw [← hnt, hx, ← hcast] at h
        exact_mod_cast h.symm
      have hg0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
      have hg2 : a.gcd b ≤ 2 := lucas_fib_gcd_le_two t
      obtain ⟨r, _, hr, _⟩ := square_product_split ha hab
      by_cases hg1 : a.gcd b = 1
      · have ht13 := (lucas_square_iff t).mp ⟨r, by
          have hr' := congrArg (fun z : ℕ => (z : ℤ)) hr
          simpa [hg1, hcast] using hr'⟩
        rcases ht13 with ht1 | ht3
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · have hn6 : n = 6 := by omega
          rw [hn6] at hx
          exact (eight_not_square_nat x hx).elim
      have hg : a.gcd b = 2 := by omega
      have ht06 := (lucas_twice_square_iff t).mp ⟨r, by
        have hr' := congrArg (fun z : ℕ => (z : ℤ)) hr
        simpa [hg, hcast] using hr'⟩
      exact Or.inr (Or.inr (Or.inr (by omega)))
    by_cases h1 : n = 1
    · exact Or.inr (Or.inl h1)
    exact (fib_not_square_odd hn h1 hx).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨12, by decide⟩

private theorem lucas_five_not_dvd (t : ℕ) : ¬ (5 : ℤ) ∣ L t := by
  rintro ⟨k, hk⟩
  have he := fib_lucas_pell t
  rw [hk] at he
  have hd : (5 : ℤ) ∣ 4 * (-1 : ℤ)^t := by
    refine ⟨5*k^2 - (Nat.fib t : ℤ)^2, ?_⟩
    linear_combination -he
  rcases Nat.even_or_odd t with ht | ht
  · rw [ht.neg_one_pow, mul_one] at hd
    norm_num at hd
  · rw [ht.neg_one_pow, mul_neg, mul_one, dvd_neg] at hd
    norm_num at hd

private theorem lucas_gcd_five {t : ℕ} : (5 : ℤ).gcd ((L t).toNat : ℤ) = 1 := by
  change ((5 : ℕ) : ℤ).gcd ((L t).toNat : ℤ) = 1
  rw [Int.gcd_natCast_natCast]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.prime_five.coprime_iff_not_dvd.mpr
  intro hd
  have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  exact lucas_five_not_dvd t (hcast ▸ Int.natCast_dvd_natCast.mpr hd)

private theorem fib_five_sq_odd {n : ℕ} {x : ℕ} (hn : Odd n) (h5 : n ≠ 5)
    (hx : Nat.fib n = 5 * x ^ 2) : False := by
  have hodd : n % 2 = 1 := Nat.odd_iff.mp hn
  have hn1 : n ≠ 1 := by
    intro he
    rw [he] at hx
    have d : 5 ∣ Nat.fib 1 := ⟨x^2, hx⟩
    norm_num at d
  have obstruct {t : ℕ} (hm : L t % 4 = 3)
      (hf : (Nat.fib n : ℤ) ≡ -(Nat.fib 5 : ℤ) [ZMOD L t]) : False := by
    have h := hf.mul_left 5
    rw [hx] at h
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at h
    apply neg_sq_not_sq (lucas_nat_mod_four hm) lucas_gcd_five (x := 5 * (x : ℤ))
    norm_num [mul_pow, Nat.fib] at h ⊢
    convert h using 1
    ring
  by_cases hn4 : n % 4 = 1
  · let s := (n - 5) / 4
    have hns : n = 5 + 4 * s := by dsimp [s]; omega
    obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
    have h := fib_shift_even_odd 5 t u hte huo
    rw [← htu, ← hns] at h
    exact obstruct hm h
  let s := (n + 5) / 4
  have hns : n + 5 = 4 * s := by dsimp [s]; omega
  obtain ⟨t, u, _, hte, hm, huo, htu⟩ := lucas_shift_decomposition s (by omega)
  have hP := fib_shift_even_odd 0 t u hte huo
  have hP5 := fib_shift_even_odd 5 t u hte huo
  rw [zero_add, ← htu, ← hns] at hP
  rw [← htu, ← hns, show 5 + (n + 5) = n + 10 by omega] at hP5
  have hnF : (Nat.fib n : ℤ) =
      (Nat.fib (n + 10) : ℤ) - L 5 * (Nat.fib (n + 5) : ℤ) := by
    have h := fib_trace n 5
    norm_num at h
    linarith
  have hnMod := hP5.sub (hP.mul_left (L 5))
  rw [← hnF, show -(Nat.fib 5 : ℤ) - L 5 * -(Nat.fib 0 : ℤ) = -(Nat.fib 5 : ℤ) by simp] at hnMod
  exact obstruct hm hnMod

private theorem prime_weighted_square_coprime {p a b x : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hc : a.Coprime b) (he : p * (a * b) = x ^ 2) :
    (∃ r s : ℕ, a = p * r ^ 2 ∧ b = s ^ 2) ∨
      (∃ r s : ℕ, a = r ^ 2 ∧ b = p * s ^ 2) := by
  have hx : p ∣ x := hp.dvd_of_dvd_pow (he ▸ dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := hx
  have hab : a * b = p * y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * (a * b) = x ^ 2 := he
      _ = p * (p * y ^ 2) := by rw [hy]; ring
  have hpa : p ∣ a * b := hab ▸ dvd_mul_right _ _
  rcases hp.dvd_mul.mp hpa with h | h
  · obtain ⟨w, hw⟩ := h
    have hwb : w * b = y ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, ← hw, hab]
    have hwpos : 0 < w := by by_contra! hz; simp [show w = 0 by omega] at hw; omega
    have hcp : w.Coprime b := hc.coprime_dvd_left ⟨p, by simpa [mul_comm] using hw⟩
    obtain ⟨r, s, hr, hs⟩ := square_product_split hwpos hwb
    rw [hcp.gcd_eq_one, one_mul] at hr hs
    exact Or.inl ⟨r, s, hw.trans (congrArg (p * ·) hr), hs⟩
  · obtain ⟨w, hw⟩ := h
    have haw : a * w = y ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← hab, hw]
      ring
    have hcp : a.Coprime w := hc.coprime_dvd_right ⟨p, by simpa [mul_comm] using hw⟩
    obtain ⟨r, s, hr, hs⟩ := square_product_split ha haw
    rw [hcp.gcd_eq_one, one_mul] at hr hs
    exact Or.inr ⟨r, s, hr, hw.trans (congrArg (p * ·) hs)⟩

theorem prime_weighted_square_split {p a b x : ℕ} (hp : p.Prime)
    (ha : 0 < a) (he : p * (a * b) = x ^ 2) :
    (∃ r s : ℕ, a = a.gcd b * (p * r ^ 2) ∧ b = a.gcd b * s ^ 2) ∨
      (∃ r s : ℕ, a = a.gcd b * r ^ 2 ∧ b = a.gcd b * (p * s ^ 2)) := by
  let d := a.gcd b
  let a' := a / d
  let b' := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have ha' : d * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb' : d * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hd2 : d ^ 2 ∣ x ^ 2 := by
    use p * (a' * b')
    rw [← he, ← ha', ← hb']
    ring
  obtain ⟨y, hy⟩ := (Nat.pow_dvd_pow_iff (by decide)).mp hd2
  have hprod : p * (a' * b') = y ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 2)
    calc
      d ^ 2 * (p * (a' * b')) = p * ((d * a') * (d * b')) := by ring
      _ = x ^ 2 := by rw [ha', hb', he]
      _ = d ^ 2 * y ^ 2 := by rw [hy, mul_pow]
  have hcp : a'.Coprime b' := Nat.coprime_div_gcd_div_gcd hd
  have hap : 0 < a' := by
    by_contra! h
    have hz : a' = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, mul_zero] at ha'
    omega
  rcases prime_weighted_square_coprime hp hap hcp hprod with ⟨r, s, hr, hs⟩ | ⟨r, s, hr, hs⟩
  · exact Or.inl ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩
  · exact Or.inr ⟨r, s, by simpa only [hr] using ha'.symm, by simpa only [hs] using hb'.symm⟩

theorem fib_five_square_iff (n : ℕ) :
    (∃ x : ℕ, Nat.fib n = 5 * x ^ 2) ↔ n = 0 ∨ n = 5 := by
  constructor
  · rintro ⟨x, hx⟩
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨t, ht⟩ := hn
      have hnt : n = 2 * t := by omega
      by_cases ht0 : t = 0
      · exact Or.inl (by omega)
      let a := (L t).toNat
      let b := Nat.fib t
      have hcast : (a : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have ha : 0 < a := by
        exact_mod_cast (show (0 : ℤ) < (a : ℤ) by rw [hcast]; exact lucas_pos t)
      have hab : a * b = 5 * x ^ 2 := by
        have h := fib_lucas_double t
        rw [← hnt, hx, ← hcast] at h
        exact_mod_cast h.symm
      have hweighted : 5 * (a * b) = (5 * x)^2 := by rw [hab]; ring
      have hn5 : 5 ∣ Nat.fib n := ⟨x^2, hx⟩
      rcases prime_weighted_square_split Nat.prime_five ha hweighted with
        ⟨r, _, hr, _⟩ | ⟨r, _, hr, _⟩
      · have hd : 5 ∣ a := ⟨a.gcd b * r ^ 2, hr.trans (by ring)⟩
        exact (lucas_five_not_dvd t (hcast ▸ Int.natCast_dvd_natCast.mpr hd)).elim
      have hg0 : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
      have hg2 : a.gcd b ≤ 2 := lucas_fib_gcd_le_two t
      have hrt : t = 1 ∨ t = 3 ∨ t = 6 := by
        by_cases hg1 : a.gcd b = 1
        · have e := (lucas_square_iff t).mp ⟨r, by
            have hh := congrArg (fun z : ℕ => (z : ℤ)) hr
            simpa [hg1, hcast] using hh⟩
          tauto
        have hg1 : a.gcd b = 2 := by omega
        have e := (lucas_twice_square_iff t).mp ⟨r, by
          have hh := congrArg (fun z : ℕ => (z : ℤ)) hr
          simpa [hg1, hcast] using hh⟩
        omega
      rcases hrt with rfl | rfl | rfl <;> rw [hnt] at hn5 <;>
        norm_num [Nat.fib] at hn5
    by_cases h5 : n = 5
    · exact Or.inr h5
    exact (fib_five_sq_odd hn h5 hx).elim
  · rintro (rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩

private theorem lucasNat_pos (n : ℕ) : 0 < (L n).toNat := by
  exact_mod_cast (show (0 : ℤ) < ((L n).toNat : ℤ) by
    rw [Int.toNat_of_nonneg (lucas_pos n).le]
    exact lucas_pos n)

private theorem lucasNat_fib_double (n : ℕ) :
    Nat.fib (2*n) = (L n).toNat * Nat.fib n := by
  have h := fib_lucas_double n
  rw [← Int.toNat_of_nonneg (lucas_pos n).le] at h
  exact_mod_cast h

private theorem lucas_common_divides_fib {i j D : ℕ} (hi : D ∣ (L i).toNat)
    (hj : D ∣ (L j).toNat) : D ∣ Nat.fib (2 * i.gcd j) := by
  rw [← Nat.gcd_mul_left, Nat.fib_gcd, lucasNat_fib_double, lucasNat_fib_double]
  exact Nat.dvd_gcd (hi.trans (dvd_mul_right _ _)) (hj.trans (dvd_mul_right _ _))

theorem lucas_gcd_odd_even {i j : ℕ} (hi : Odd i) (hj : Even j) :
    (L i).toNat.gcd (L j).toNat ≤ 2 := by
  let d := i.gcd j
  let D := (L i).toNat.gcd (L j).toNat
  have hD : D ∣ Nat.fib (2*d) :=
    lucas_common_divides_fib (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hodd : Odd d := by
    rw [Nat.odd_iff]
    by_contra! h
    have h2d : 2 ∣ d := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    exact (Nat.not_even_iff_odd.mpr hi) (even_iff_two_dvd.mpr (h2d.trans (Nat.gcd_dvd_left _ _)))
  have hcp : (2 : ℕ).Coprime d := Nat.coprime_two_left.mpr hodd
  have hdj : 2*d ∣ j :=
    hcp.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hj) (Nat.gcd_dvd_right _ _)
  have hf : D ∣ Nat.fib j := hD.trans (Nat.fib_dvd _ _ hdj)
  have hg : D ∣ (L j).toNat.gcd (Nat.fib j) := Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hf
  exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lucasNat_pos j)) hg).trans
    (lucas_fib_gcd_le_two j)

private theorem lucas_mod_two (t : ℕ) : L t % 2 = 0 ↔ 3 ∣ t := by
  have hm := lucas_period_reduce (P := 3) 2 (by decide) (by decide) t
  change L t % 2 = L (t % 3) % 2 at hm
  rw [Nat.dvd_iff_mod_eq_zero]
  have hb : t % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases ht : t % 3 <;> norm_num [L] at hm ⊢ <;> omega

private theorem lucas_even_at_odd_mod8 {t : ℕ} (hodd : Odd t) (hdiv : 3 ∣ t) :
    L t % 8 = 4 := by
  have hm := lucas_period_reduce (P := 12) 8 (by decide) (by decide) t
  change L t % 8 = L (t % 12) % 8 at hm
  have ho := Nat.odd_iff.mp hodd
  have ht := Nat.dvd_iff_mod_eq_zero.mp hdiv
  have hv : t % 12 = 3 ∨ t % 12 = 9 := by omega
  rcases hv with h | h <;> rw [h] at hm <;> norm_num [L] at hm <;> omega

private theorem lucas_odd_mul_dvd (d r : ℕ) (hr : Odd r) : (L d).toNat ∣ (L (d*r)).toNat := by
  obtain ⟨k, hk⟩ := hr
  have h := lucas_shift d d k
  rw [show d + 2*d*k = d*r by rw [hk]; ring] at h
  have hz : (-((-1 : ℤ)^d))^k * L d ≡ 0 [ZMOD L d] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have hdv := Int.modEq_zero_iff_dvd.mp (h.trans hz)
  rw [← Int.toNat_of_nonneg (lucas_pos d).le, ← Int.toNat_of_nonneg (lucas_pos (d*r)).le] at hdv
  exact_mod_cast hdv

theorem lucas_gcd_both_odd {i j : ℕ} (hi : Odd i) (hj : Odd j) :
    (L i).toNat.gcd (L j).toNat = (L (i.gcd j)).toNat := by
  let d := i.gcd j
  let D := (L i).toNat.gcd (L j).toNat
  obtain ⟨ri, hri⟩ : d ∣ i := Nat.gcd_dvd_left _ _
  obtain ⟨rj, hrj⟩ : d ∣ j := Nat.gcd_dvd_right _ _
  have hriOdd : Odd ri := (Nat.odd_mul.mp (hri ▸ hi)).2
  have hrjOdd : Odd rj := (Nat.odd_mul.mp (hrj ▸ hj)).2
  have hdOdd : Odd d := (Nat.odd_mul.mp (hri ▸ hi)).1
  have hdiv : (L d).toNat ∣ D := Nat.dvd_gcd
    (by simpa only [← hri] using lucas_odd_mul_dvd d ri hriOdd)
    (by simpa only [← hrj] using lucas_odd_mul_dvd d rj hrjOdd)
  obtain ⟨k, hk⟩ := hdiv
  have hD : D ∣ Nat.fib (2*d) :=
    lucas_common_divides_fib (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rw [hk, lucasNat_fib_double] at hD
  have hkf : k ∣ Nat.fib d := Nat.dvd_of_mul_dvd_mul_left (lucasNat_pos d) hD
  have hkD : k ∣ D := hk ▸ dvd_mul_left _ _
  have hki : k ∣ (L i).toNat := hkD.trans (Nat.gcd_dvd_left _ _)
  have hkj : k ∣ (L j).toNat := hkD.trans (Nat.gcd_dvd_right _ _)
  have hf : k ∣ Nat.fib i := hkf.trans (Nat.fib_dvd _ _ ⟨ri, hri⟩)
  have hk2 : k ≤ 2 :=
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (lucasNat_pos i)) (Nat.dvd_gcd hki hf)).trans
      (lucas_fib_gcd_le_two i)
  have hDpos : 0 < D := Nat.gcd_pos_of_pos_left _ (lucasNat_pos i)
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; omega
  have hk1 : k = 1 := by
    by_contra hb
    have hk2' : k = 2 := by omega
    rw [hk2'] at hki hkj hk
    have hd3 : 3 ∣ d := by
      apply Nat.dvd_gcd
      · apply (lucas_mod_two _).mp
        have h : (2 : ℤ) ∣ L i := by
          rw [← Int.toNat_of_nonneg (lucas_pos i).le]
          exact_mod_cast hki
        exact Int.dvd_iff_emod_eq_zero.mp h
      · apply (lucas_mod_two _).mp
        have h : (2 : ℤ) ∣ L j := by
          rw [← Int.toNat_of_nonneg (lucas_pos j).le]
          exact_mod_cast hkj
        exact Int.dvd_iff_emod_eq_zero.mp h
    have hdi : 3 ∣ i := hd3.trans ⟨ri,hri⟩
    have he := lucas_even_at_odd_mod8 hi hdi
    have hd8 := lucas_even_at_odd_mod8 hdOdd hd3
    have h4 : 4 ∣ (L d).toNat := by
      have hh : (4 : ℤ) ∣ L d := by
        apply Int.dvd_iff_emod_eq_zero.mpr
        omega
      rw [← Int.toNat_of_nonneg (lucas_pos d).le] at hh
      exact_mod_cast hh
    have h8 : 8 ∣ D := by
      obtain ⟨l, hl⟩ := h4
      exact ⟨l, by rw [hk, hl]; ring⟩
    have hi8 : 8 ∣ (L i).toNat := h8.trans (Nat.gcd_dvd_left _ _)
    have hI : (8 : ℤ) ∣ L i := by
      rw [← Int.toNat_of_nonneg (lucas_pos i).le]
      exact_mod_cast hi8
    exact (by omega : ¬ L i % 8 = 0) (Int.dvd_iff_emod_eq_zero.mp hI)
  simpa only [hk1, mul_one] using hk

private theorem lucas_shift_index_coprime {d t : ℕ}
    (hd : Odd d) (ht : Even t) (hmod : L t % 4 = 3) : (L t).gcd (L d) = 1 := by
  let g := (L d).toNat.gcd (L t).toNat
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ (lucasNat_pos d)
  have hle : g ≤ 2 := lucas_gcd_odd_even hd ht
  have hgo : g ≠ 2 := by
    intro he
    have hg : g ∣ (L t).toNat := Nat.gcd_dvd_right _ _
    rw [he, Nat.dvd_iff_mod_eq_zero] at hg
    have ho := Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hmod)
    omega
  have he : g = 1 := by omega
  rw [← Int.toNat_of_nonneg (lucas_pos t).le, ← Int.toNat_of_nonneg (lucas_pos d).le,
    Int.gcd_comm, Int.gcd_natCast_natCast]
  exact he

private theorem lucas_triple_odd {d : ℕ} (hd : Odd d) :
    L (3*d) = L d * (L d ^ 2 + 3) := by
  have htrace := lucas_trace d d
  rw [show d+2*d=3*d by omega, show d+d=2*d by omega,
    hd.neg_one_pow, neg_one_mul, lucas_double, hd.neg_one_pow] at htrace
  linear_combination htrace

private theorem lucas_mod16_at_odd_three {d : ℕ} (hd : d % 12 = 3 ∨ d % 12 = 9) :
    L d % 16 = if d % 12 = 3 then 4 else 12 := by
  have hm := lucas_period_reduce (P := 24) 16 (by decide) (by decide) d
  change L d % 16 = L (d % 24) % 16 at hm
  have hb : d % 24 < 24 := Nat.mod_lt _ (by decide)
  interval_cases h : d % 24 <;> norm_num [L] at hm <;> split <;> omega

private theorem square_mod16 (z : ℤ) :
    z^2 % 16 = 0 ∨ z^2 % 16 = 1 ∨ z^2 % 16 = 4 ∨ z^2 % 16 = 9 := by
  rw [pow_two, Int.mul_emod]
  have h0 := Int.emod_nonneg z (by decide : (16 : ℤ) ≠ 0)
  have h16 := Int.emod_lt_of_pos z (by decide : (0 : ℤ) < 16)
  interval_cases (z % 16) <;> decide

private theorem lucas_even_base_ratio_not_three {d r : ℕ} {x : ℤ}
    (hd : Odd d) (he : L d % 2 = 0) (hr : r % 4 = 3)
    (hx : L (d*r) = L d*x^2) : False := by
  have ht := Nat.dvd_iff_mod_eq_zero.mp ((lucas_mod_two d).mp he)
  have ho := Nat.odd_iff.mp hd
  have hc : d % 12 = 3 ∨ d % 12 = 9 := by omega
  have hrc : r % 12 = 3 ∨ r % 12 = 7 ∨ r % 12 = 11 := by omega
  have hd3 : d % 12 = 3 → d*r % 12 = 9 := by
    intro h
    rw [Nat.mul_mod, h]
    rcases hrc with h | h | h <;> rw [h]
  have hd9 : d % 12 = 9 → d*r % 12 = 3 := by
    intro h
    rw [Nat.mul_mod, h]
    rcases hrc with h | h | h <;> rw [h]
  have hm := congrArg (fun z : ℤ => z % 16) hx
  change L (d*r) % 16 = (L d*x^2) % 16 at hm
  rw [Int.mul_emod] at hm
  rcases hc with h3 | h9
  · have hc3 := lucas_mod16_at_odd_three (Or.inl h3)
    have hc9 := lucas_mod16_at_odd_three (Or.inr (hd3 h3))
    rw [if_pos h3] at hc3
    rw [if_neg (by omega)] at hc9
    rw [hc3, hc9] at hm
    rcases square_mod16 x with h | h | h | h <;> rw [h] at hm <;> norm_num at hm
  · have hc9 := lucas_mod16_at_odd_three (Or.inr h9)
    have hc3 := lucas_mod16_at_odd_three (Or.inl (hd9 h9))
    rw [if_neg (by omega)] at hc9
    rw [if_pos (hd9 h9)] at hc3
    rw [hc9, hc3] at hm
    rcases square_mod16 x with h | h | h | h <;> rw [h] at hm <;> norm_num at hm

private theorem shift_decompose_powtwo (s : ℕ) (hs : 0 < s) :
    ∃ k u : ℕ, Odd u ∧ 4*s = 2*2^(k+1)*u := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hodd : Odd s
    · exact ⟨0, s, hodd, by ring⟩
    have hs2 : s = 2*(s/2) := by rw [Nat.odd_iff] at hodd; omega
    obtain ⟨k, u, hu, h⟩ := ih (s/2) (by omega) (by omega)
    refine ⟨k+1, u, hu, ?_⟩
    calc
      4*s = 2*(4*(s/2)) := by omega
      _ = 2*(2*2^(k+1)*u) := congrArg (2*·) h
      _ = _ := by rw [pow_succ]; ring

private theorem odd_square_plus_three {P : ℤ} (hP : P % 2 = 1) :
    ∃ B : ℕ, Odd B ∧ P^2 + 3 = 4 * (B : ℤ) := by
  have h8 : (P^2 + 3) % 8 = 4 := by
    rw [Int.add_emod, pow_two, Int.mul_emod]
    have h0 := Int.emod_nonneg P (by decide : (8 : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos P (by decide : (0 : ℤ) < 8)
    interval_cases h : P % 8 <;> norm_num <;> omega
  let B := ((P^2+3)/4).toNat
  have hBcast : (B : ℤ) = (P^2+3)/4 := Int.toNat_of_nonneg (by positivity)
  have hP4 : P^2+3 = 4*(B:ℤ) := by rw [hBcast]; omega
  have hBo : B % 2 = 1 := by
    have he : (B : ℤ) % 2 = 1 := by rw [hBcast]; omega
    exact_mod_cast (show ((B%2 : ℕ) : ℤ) = 1 by rw [Int.natCast_mod]; exact he)
  exact ⟨B, Nat.odd_iff.mpr hBo, hP4⟩

private theorem lucas_scaled_powtwo_mod {d B : ℕ} (hd : Odd d) (hP : L d % 2 = 1)
    (hB : L d ^ 2 + 3 = 4 * (B : ℤ)) (k : ℕ) :
    L (d*2^(k+1)) % 4 = 3 ∧ L (d*2^(k+1)) ≡ -1 [ZMOD (B : ℤ)] := by
  induction k with
  | zero =>
    have hd2 : L (d*2^(0+1)) = L d ^ 2 + 2 := by
      rw [show d*2^(0+1) = 2*d by ring, lucas_double, hd.neg_one_pow]
      ring
    rw [hd2]
    constructor
    · have hsq := square_modfour (L d)
      have he : L d ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hP]; decide
      omega
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨-4, ?_⟩
      linear_combination -hB
  | succ k ih =>
    let t := d*2^(k+1)
    have he : Even t := by
      have hh : t = (d*2^k)+(d*2^k) := by dsimp [t]; rw [pow_succ]; ring
      exact ⟨d*2^k, hh⟩
    rw [show d*2^(k+1+1) = 2*t by dsimp [t]; rw [pow_succ]; ring]
    refine ⟨lucas_double_modfour he ih.1, ?_⟩
    rw [lucas_double, he.neg_one_pow, mul_one]
    have hh := (ih.2.pow 2).sub (Int.ModEq.refl (n := (B:ℤ)) 2)
    norm_num at hh
    exact hh

private theorem lucas_jacobi_four_factor {d t B : ℕ}
    (hB : Odd B) (hB4 : L d^2 + 3 = 4 * (B : ℤ))
    (hM4 : L t % 4 = 3) (hMneg : L t ≡ -1 [ZMOD (B : ℤ)]) :
    jacobiSym (L d ^ 2 + 3) (L t).toNat = 1 := by
  let M := (L t).toNat
  have hMcast : (M : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  have hMc : M % 4 = 3 := lucas_nat_mod_four hM4
  have hMo : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hMc)
  have hMB : jacobiSym (M : ℤ) B = jacobiSym (-1) B := by
    rw [hMcast]
    exact jacobiSym.mod_left' hMneg
  have hJ : jacobiSym (B : ℤ) M = 1 := by
    have ho := Nat.odd_iff.mp hB
    by_cases h1 : B % 4 = 1
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hMo, hMB,
        jacobiSym.at_neg_one hB, ZMod.χ₄_nat_one_mod_four h1]
    have h3 : B % 4 = 3 := by omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hMc, hMB,
      jacobiSym.at_neg_one hB, ZMod.χ₄_nat_three_mod_four h3, neg_neg]
  have h4 : jacobiSym 4 M = 1 := by
    have h := jacobiSym.sq_one' (gcd_lucas_two hM4)
    norm_num at h
    exact h
  rw [hB4, jacobiSym.mul_left]
  change jacobiSym 4 M * jacobiSym (B : ℤ) M = 1
  rw [h4, hJ, mul_one]

private theorem lucas_three_shift_obstruction {d r : ℕ} {x : ℤ}
    (hd : Odd d) (hr : r % 4 = 3) (hr3 : 3 < r)
    (hP : L d % 2 = 1) (hx : L (d*r) = L d*x^2) : False := by
  obtain ⟨B, hBo, hB⟩ := odd_square_plus_three hP
  let s := (r-3)/4
  have hrs : r = 3+4*s := by dsimp [s]; omega
  obtain ⟨k, u, hu, hku⟩ := shift_decompose_powtwo s (by omega)
  let t := d*2^(k+1)
  have htEven : Even t := by
    have hh : t = d*2^k + d*2^k := by dsimp [t]; rw [pow_succ]; ring
    exact ⟨d*2^k, hh⟩
  have ht := lucas_scaled_powtwo_mod hd hP hB k
  change L t % 4 = 3 ∧ L t ≡ -1 [ZMOD (B : ℤ)] at ht
  have hmod := lucas_shift_even_odd (3*d) t u htEven hu
  have he : d*r = 3*d + 2*t*u := by
    rw [hrs, hku]
    dsimp [t]
    ring
  rw [← he, hx, lucas_triple_odd hd, neg_mul_eq_mul_neg] at hmod
  have hc := Int.ModEq.cancel_left_div_gcd (lucas_pos t) hmod
  rw [lucas_shift_index_coprime hd htEven ht.1, Int.natCast_one, Int.ediv_one] at hc
  let M := (L t).toNat
  have hMcast : (M : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
  rw [← hMcast] at hc
  have hJ := jacobiSym.mod_left' hc
  have hM4 := lucas_nat_mod_four ht.1
  have hMo : Odd M := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hM4)
  have hJL := lucas_jacobi_four_factor hBo hB ht.1 ht.2
  rw [jacobiSym.pow_left, ← neg_one_mul, jacobiSym.mul_left,
    jacobiSym.at_neg_one hMo, ZMod.χ₄_nat_three_mod_four hM4, hJL, mul_one] at hJ
  nlinarith [sq_nonneg (jacobiSym x M)]

private theorem lucas_ge_three {d : ℕ} (hd : 2 ≤ d) : 3 ≤ L d := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk, add_comm 2 k]
  clear hk hd d
  induction k with
  | zero => decide
  | succ k ih =>
    rw [L, show k+1+1 = k+2 by omega]
    have hpos := lucas_pos (k+1)
    omega

/-- A square quotient of two Lucas numbers with odd index and odd index quotient. -/
theorem lucas_odd_square_ratio {d r : ℕ} (hd : Odd d) (hr : Odd r) {x : ℤ}
    (hx : L (d*r) = L d * x^2) : r = 1 ∨ (d = 1 ∧ r = 3) := by
  by_cases hr1 : r = 1
  · exact Or.inl hr1
  have hrOdd := Nat.odd_iff.mp hr
  by_cases hr4 : r % 4 = 1
  · let s := r/4
    have hrs : r = 1 + 4*s := by dsimp [s]; omega
    obtain ⟨k, u, hu, hku⟩ := shift_decompose_powtwo s (by omega)
    let t := 2^(k+1)
    have htEven : Even t := by
      have h : t = 2^k+2^k := by dsimp [t]; rw [pow_succ]; ring
      exact ⟨2^k, h⟩
    have ht4 : L t % 4 = 3 := by
      have hh := (lucas_scaled_powtwo_mod (d := 1) (B := 1)
        (by decide) (by decide) (by decide) k).1
      simpa only [one_mul] using hh
    let u' := d*u
    have hOdd : Odd u' := hd.mul hu
    have he : d*r = d+2*t*u' := by
      rw [hrs,hku]
      dsimp [t,u']
      ring
    have h := lucas_shift_even_odd d t u' htEven hOdd
    rw [← he, hx, show -L d = L d * (-1) by ring] at h
    have hcancel := Int.ModEq.cancel_left_div_gcd (lucas_pos t) h
    rw [lucas_shift_index_coprime hd htEven ht4, Int.natCast_one, Int.ediv_one] at hcancel
    have hcast : ((L t).toNat : ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at hcancel
    exact (neg_sq_not_sq (lucas_nat_mod_four ht4) (a := 1) (by simp)
      (by simpa using hcancel)).elim
  have hr3 : r % 4 = 3 := by omega
  by_cases hr3' : r = 3
  · subst r
    rw [show d*3 = 3*d by ring, lucas_triple_odd hd] at hx
    have hpos := lucas_pos d
    have hs : L d^2+3 = x^2 := mul_left_cancel₀ hpos.ne' hx
    have hd1 : d = 1 := by
      by_contra hn
      have hd2 : 2 ≤ d := by have := Nat.odd_iff.mp hd; omega
      have h3 := lucas_ge_three hd2
      have hxabs : x.natAbs ^ 2 = (L d).toNat ^ 2 + 3 := by
        have hcast := Int.toNat_of_nonneg hpos.le
        exact_mod_cast (show ((x.natAbs:ℤ)^2) = ((L d).toNat:ℤ)^2 + 3 by
          rw [hcast, Int.natCast_natAbs, sq_abs]
          exact hs.symm)
      have hl : 3 ≤ (L d).toNat := by
        exact_mod_cast (show (3:ℤ) ≤ ((L d).toNat:ℤ) by rwa [Int.toNat_of_nonneg hpos.le])
      by_cases hle : x.natAbs ≤ (L d).toNat
      · have ht := Nat.pow_le_pow_left hle 2
        omega
      · have ht := Nat.pow_le_pow_left (show (L d).toNat+1 ≤ x.natAbs by omega) 2
        nlinarith
    exact Or.inr ⟨hd1,rfl⟩
  by_cases hP : L d % 2 = 1
  · exact (lucas_three_shift_obstruction hd hr3 (by omega) hP hx).elim
  exact (lucas_even_base_ratio_not_three hd (by omega) hr3 hx).elim

private theorem lucasNat_to_int_square {i d w : ℕ}
    (h : (L i).toNat = (L d).toNat * w^2) : L i = L d * (w : ℤ)^2 := by
  have hh := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at hh
  rwa [Int.toNat_of_nonneg (lucas_pos i).le, Int.toNat_of_nonneg (lucas_pos d).le] at hh

/-- All square Lucas differences with an odd half-gap. -/
theorem lucas_difference_odd_half_gap_square_iff (m t : ℕ) (ht : Odd t) :
    (∃ x : ℤ, L (m+2*t) - L m = x^2) ↔ m = 0 ∨ (m = 2 ∧ t = 1) := by
  constructor
  · rintro ⟨x, hx⟩
    rw [lucas_difference_odd_half_gap m t ht] at hx
    let a := (L t).toNat
    let b := (L (m+t)).toNat
    have hprod : a*b = x.natAbs^2 := by
      have hA : (a:ℤ) = L t := Int.toNat_of_nonneg (lucas_pos t).le
      have hB : (b:ℤ) = L (m+t) := Int.toNat_of_nonneg (lucas_pos (m+t)).le
      exact_mod_cast (show (a:ℤ)*(b:ℤ) = (x.natAbs:ℤ)^2 by
        rw [hA, hB, Int.natCast_natAbs, sq_abs]
        exact hx)
    obtain ⟨y,z,hy,hz⟩ := square_product_split (lucasNat_pos t) hprod
    rcases Nat.even_or_odd (m+t) with he | ho
    · have h2 : a.gcd b ≤ 2 := lucas_gcd_odd_even ht he
      have hpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ (lucasNat_pos t)
      by_cases hg1 : a.gcd b = 1
      · rw [hg1, one_mul] at hz
        have hz' := (lucas_square_iff (m+t)).mp ⟨z, by
          have hh := congrArg (fun v : ℕ => (v : ℤ)) hz
          simpa [b, Int.toNat_of_nonneg (lucas_pos (m+t)).le] using hh⟩
        have hmod := Nat.even_iff.mp he
        omega
      have hg2 : a.gcd b = 2 := by omega
      rw [hg2] at hy
      have hy' := (lucas_twice_square_iff t).mp ⟨y, by
        have hh := congrArg (fun v : ℕ => (v : ℤ)) hy
        simpa [a, Int.toNat_of_nonneg (lucas_pos t).le] using hh⟩
      have hmod := Nat.odd_iff.mp ht
      omega
    let d := t.gcd (m+t)
    have hg : a.gcd b = (L d).toNat := lucas_gcd_both_odd ht ho
    rw [hg] at hy hz
    obtain ⟨r, hr⟩ : d ∣ t := Nat.gcd_dvd_left _ _
    obtain ⟨s, hs⟩ : d ∣ m+t := Nat.gcd_dvd_right _ _
    have hodd1 := Nat.odd_mul.mp (hr ▸ ht)
    have hodd2 := Nat.odd_mul.mp (hs ▸ ho)
    have hy' : L (d*r) = L d * (y:ℤ)^2 := by
      rw [← hr]
      exact lucasNat_to_int_square hy
    have hz' : L (d*s) = L d * (z:ℤ)^2 := by
      rw [← hs]
      exact lucasNat_to_int_square hz
    rcases lucas_odd_square_ratio hodd1.1 hodd1.2 hy' with h1 | ⟨hd1,h3⟩ <;>
      rcases lucas_odd_square_ratio hodd2.1 hodd2.2 hz' with h2 | ⟨hd2,h4⟩
    · rw [h1, mul_one] at hr
      rw [h2, mul_one] at hs
      exact Or.inl (by omega)
    · rw [h1, mul_one, hd2] at hr
      rw [h4, hd2] at hs
      exact Or.inr ⟨by omega, hr⟩
    · rw [h3, hd1] at hr
      rw [h2, mul_one, hd1] at hs
      omega
    · rw [h3, hd1] at hr
      rw [h4, hd1] at hs
      exact Or.inl (by omega)
  · rintro (rfl | ⟨rfl,rfl⟩)
    · refine ⟨L t, ?_⟩
      rw [zero_add, lucas_double, ht.neg_one_pow]
      norm_num [L]
    · exact ⟨2, by decide⟩

private theorem lucas_fib_shift_six (n : ℕ) :
    L (n+6) = 9*L n+20*(Nat.fib n:ℤ) ∧
    (Nat.fib (n+6):ℤ) = 4*L n+9*(Nat.fib n:ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 =>
    have hL : L (n+2+6) = L (n+1+6)+L (n+6) := by
      rw [show n+2+6=n+6+2 by omega, L, show n+6+1=n+1+6 by omega]
    have hF : (Nat.fib (n+2+6):ℤ) = (Nat.fib (n+1+6):ℤ)+(Nat.fib (n+6):ℤ) := by
      rw [show n+2+6=n+6+2 by omega, Nat.fib_add_two, Nat.cast_add,
        show n+6+1=n+1+6 by omega, add_comm]
    constructor
    · rw [hL, h1.1, h0.1, L, Nat.fib_add_two, Nat.cast_add]
      ring
    · rw [hF, h1.2, h0.2, L, Nat.fib_add_two, Nat.cast_add]
      ring

/-- Positive norm-minus-one solutions arise from odd powers of 2 + √5. -/
theorem pell_five_negative (v : ℕ) (u : ℤ) (hu : 0 < u)
    (h : u^2 - 5*(v:ℤ)^2 = -1) :
    ∃ z : ℕ, Odd z ∧ 2*u = L (3*z) ∧ 2*(v:ℤ) = (Nat.fib (3*z):ℤ) := by
  induction v using Nat.strong_induction_on generalizing u with
  | h v ih =>
    by_cases h5 : 5 ≤ v
    · have h5i : (5:ℤ) ≤ (v:ℤ) := by exact_mod_cast h5
      have hv2 : (5:ℤ)^2 ≤ (v:ℤ)^2 := sq_le_sq' (by omega) h5i
      have hu2 : 2*(v:ℤ) < u := by
        by_contra! hle
        have hsq : u^2 ≤ (2*(v:ℤ))^2 := sq_le_sq' (by omega) hle
        nlinarith
      let k := 9*u-20*(v:ℤ)
      let w := 9*(v:ℤ)-4*u
      have hk : 0 < k := by
        dsimp [k]
        by_contra! hle
        have haux : 9*u ≤ 20*(v:ℤ) := by omega
        have hsq : (9*u)^2 ≤ (20*(v:ℤ))^2 := sq_le_sq' (by omega) haux
        nlinarith
      have hw : 0 < w := by
        dsimp [w]
        by_contra! hle
        have haux : 9*(v:ℤ) ≤ 4*u := by omega
        have hsq : (9*(v:ℤ))^2 ≤ (4*u)^2 := sq_le_sq' (by omega) haux
        nlinarith
      have hwv : w < (v:ℤ) := by dsimp [w]; omega
      have hwcast : (w.toNat:ℤ) = w := Int.toNat_of_nonneg hw.le
      have hwn : w.toNat < v := by
        exact_mod_cast (show (w.toNat:ℤ) < (v:ℤ) by rwa [hwcast])
      have hnorm : k^2 - 5*(w.toNat:ℤ)^2 = -1 := by
        rw [hwcast]
        dsimp [k,w]
        linear_combination h
      obtain ⟨z, hz, hkL, hwF⟩ := ih w.toNat hwn k hk hnorm
      rw [hwcast] at hwF
      have hshift := lucas_fib_shift_six (3*z)
      have hi : 3*(z+2) = 3*z+6 := by omega
      have hu' : 9*k+20*w=u := by dsimp [k,w]; ring
      have hv' : 4*k+9*w=(v:ℤ) := by dsimp [k,w]; ring
      refine ⟨z+2, hz.add_even (by decide), ?_, ?_⟩
      · rw [hi, hshift.1, ← hkL, ← hwF]
        linarith
      · rw [hi, hshift.2, ← hkL, ← hwF]
        linarith
    have hv4 : (v:ℤ) ≤ 4 := by exact_mod_cast (show v ≤ 4 by omega)
    have hU9 : u ≤ 9 := by
      by_contra! hh
      have hU : (10:ℤ)^2 ≤ u^2 := sq_le_sq' (by omega) (by omega)
      have hV : (v:ℤ)^2 ≤ (4:ℤ)^2 := sq_le_sq' (by omega) hv4
      nlinarith
    interval_cases v <;> interval_cases u <;> norm_num at h
    exact ⟨1,by decide,by decide,by decide⟩

private theorem fib_three_odd_shift {z : ℕ} (hodd : Odd z) (hz : 3 < z) :
    ∃ t : ℕ, L t % 4 = 3 ∧ (Nat.fib (3*z):ℤ) ≡ -2 [ZMOD L t] := by
  have ho := Nat.odd_iff.mp hodd
  by_cases h4 : z % 4 = 1
  · let s := (3*z-3)/4
    have hs : 3*z = 3+4*s := by dsimp [s]; omega
    obtain ⟨t,u,_,he,hm,hu,htu⟩ := lucas_shift_decomposition s (by omega)
    refine ⟨t,hm,?_⟩
    rw [hs,htu]
    simpa [Nat.fib] using fib_shift_even_odd 3 t u he hu
  let s := (3*z+3)/4
  have hs : 3*z+3 = 4*s := by dsimp [s]; omega
  obtain ⟨t,u,_,he,hm,hu,htu⟩ := lucas_shift_decomposition s (by omega)
  have hP : (Nat.fib (3*z+3):ℤ) ≡ 0 [ZMOD L t] := by
    rw [hs,htu,← zero_add (2*t*u)]
    simpa using fib_shift_even_odd 0 t u he hu
  have hP3 : (Nat.fib (3*z+6):ℤ) ≡ -2 [ZMOD L t] := by
    rw [show 3*z+6=3+(3*z+3) by omega,hs,htu]
    simpa [Nat.fib] using fib_shift_even_odd 3 t u he hu
  have h := fib_trace (3*z) 3
  norm_num at h
  have hh : (Nat.fib (3*z):ℤ) =
      (Nat.fib (3*z+6):ℤ)-L 3*(Nat.fib (3*z+3):ℤ) := by linarith
  refine ⟨t,hm,?_⟩
  rw [hh]
  simpa using hP3.sub (hP.mul_left (L 3))

private theorem lucas_gcd_four {t : ℕ} (hmod : L t % 4 = 3) :
    (4:ℤ).gcd ((L t).toNat:ℤ) = 1 := by
  change ((4:ℕ):ℤ).gcd ((L t).toNat:ℤ) = 1
  rw [Int.gcd_natCast_natCast, show (4:ℕ)=2^2 by decide]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.pow_left
  exact Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three (lucas_nat_mod_four hmod)))

/-- The nontrivial factor in multiplication of the index by five cannot be a square. -/
theorem lucas_fifth_factor_not_square {k : ℕ} (hk : 1 < k) {x : ℕ}
    (h : L k^4 - 3*(-1:ℤ)^k*L k^2 + 1 = 5*(x:ℤ)^2) : False := by
  let e := (-1:ℤ)^k
  let P := L k
  let F := (Nat.fib k:ℤ)
  change P^4 - 3*e*P^2 + 1 = 5*(x:ℤ)^2 at h
  have hP : 3 ≤ P := lucas_ge_three hk
  have hF : 1 ≤ F := by
    change 1 ≤ (Nat.fib k : ℤ)
    exact_mod_cast (show 1 ≤ Nat.fib k from Nat.fib_pos.mpr (by omega))
  have he : e = 1 ∨ e = -1 := by
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  have he2 : e^2 = 1 := by rcases he with h | h <;> rw [h] <;> decide
  have hX : 0 < (x:ℤ) := by
    by_contra! hx
    have h0 : (x:ℤ) = 0 := by omega
    rw [h0] at h
    have hb : (9:ℤ) ≤ P^2 := by
      have hh := sq_le_sq' (a:=3) (b:=P) (by omega) hP
      norm_num at hh
      exact hh
    rcases he with hh | hh <;> rw [hh] at h <;>
      nlinarith only [h,hb,sq_nonneg (P^2-6)]
  let v := (2*F^2+e).toNat
  have hv : (v:ℤ)=2*F^2+e := by
    apply Int.toNat_of_nonneg
    rcases he with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg (F-1)]
  have hpell : P^2 - 5*F^2 = 4*e := fib_lucas_pell k
  have hPv : 5*(v:ℤ) = 2*P^2-3*e := by rw [hv]; linarith
  have hsquare : (2*P^2-3*e)^2 = 20*(x:ℤ)^2+5 := by
    linear_combination 4*h+9*he2
  have hnorm : (2*(x:ℤ))^2-5*(v:ℤ)^2 = -1 := by
    nlinarith [congrArg (fun z : ℤ => z^2) hPv, hsquare]
  obtain ⟨z,hz,_,hvz⟩ := pell_five_negative v (2*(x:ℤ)) (by omega) hnorm
  have hFz : 4*P^2 = 5*(Nat.fib (3*z):ℤ)+6*e := by linarith
  by_cases h3 : 3 < z
  · obtain ⟨t,hm,ht⟩ := fib_three_odd_shift hz h3
    have hs := (ht.mul_left 5).add (Int.ModEq.refl (n:=L t) (6*e))
    rw [← hFz, show 4*P^2=(2*P)^2 by ring] at hs
    have hcast : ((L t).toNat:ℤ)=L t := Int.toNat_of_nonneg (lucas_pos t).le
    rw [← hcast] at hs
    rcases he with h | h
    · rw [h] at hs
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (gcd_lucas_two hm) (by norm_num at hs ⊢; exact hs)
    · rw [h] at hs
      exact neg_sq_not_sq (lucas_nat_mod_four hm) (lucas_gcd_four hm) (by norm_num at hs ⊢; exact hs)
  have ho := Nat.odd_iff.mp hz
  have hzc : z=1 ∨ z=3 := by omega
  rcases hzc with rfl | rfl
  · have hF3 : (Nat.fib (3*1):ℤ)=2 := by decide
    rw [hF3] at hFz
    rcases he with h | h <;> rw [h] at hFz <;> nlinarith [sq_nonneg (P-3)]
  · have hF9 : (Nat.fib (3*3):ℤ)=34 := by decide
    rw [hF9] at hFz
    by_cases h6 : P≤6
    · have hs : P^2 ≤ (6:ℤ)^2 := sq_le_sq' (by omega) h6
      rcases he with h | h <;> rw [h] at hFz <;> nlinarith
    · have hs : (7:ℤ)^2 ≤ P^2 := sq_le_sq' (by omega) (by omega)
      rcases he with h | h <;> rw [h] at hFz <;> nlinarith

private theorem fib_fifth_polynomial (n : ℕ) :
    (Nat.fib (5*n):ℤ) =
      (Nat.fib n:ℤ) * (L n^4 - 3*(-1:ℤ)^n*L n^2 + 1) := by
  let e := (-1:ℤ)^n
  let P := L n
  let F := (Nat.fib n:ℤ)
  have he : e^2 = 1 := by
    rcases Nat.even_or_odd n with h | h <;> dsimp [e] <;> rw [h.neg_one_pow] <;> decide
  have h2 : (Nat.fib (2*n):ℤ) = P*F := fib_lucas_double n
  have h3 : (Nat.fib (3*n):ℤ) = (P^2-e)*F := by
    have h := fib_trace n n
    rw [show n+2*n=3*n by ring, show n+n=2*n by ring, h2] at h
    change (Nat.fib (3*n):ℤ)+e*F = P*(P*F) at h
    linear_combination h
  have h4 : (Nat.fib (4*n):ℤ) = P*(P^2-2*e)*F := by
    have h := fib_trace (2*n) n
    rw [show 2*n+2*n=4*n by ring, show 2*n+n=3*n by ring,h2,h3] at h
    change (Nat.fib (4*n):ℤ)+e*(P*F) = P*((P^2-e)*F) at h
    linear_combination h
  have h5 := fib_trace (3*n) n
  rw [show 3*n+2*n=5*n by ring, show 3*n+n=4*n by ring,h3,h4] at h5
  change (Nat.fib (5*n):ℤ)+e*((P^2-e)*F) = P*(P*(P^2-2*e)*F) at h5
  change (Nat.fib (5*n):ℤ) = F*(P^4-3*e*P^2+1)
  linear_combination h5 + F*he

private theorem fib_fifth_factor (n : ℕ) :
    ∃ G : ℕ, Nat.fib (5*n) = 5*(Nat.fib n*G) ∧ G%5=1 ∧
      (G:ℤ) ≡ 1 [ZMOD (Nat.fib n:ℤ)] ∧
      L n^4 - 3*(-1:ℤ)^n*L n^2 + 1 = 5*(G:ℤ) := by
  let e := (-1:ℤ)^n
  let P := L n
  let F := (Nat.fib n:ℤ)
  let A := 5*F^4+5*e*F^2+1
  have he : e=1 ∨ e= -1 := by
    rcases Nat.even_or_odd n with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have he2 : e^2=1 := by rcases he with h | h <;> rw [h] <;> decide
  have hA : 0 ≤ A := by
    by_cases hn : n=0
    · subst n
      decide
    have hF : 1 ≤ F := by
      change 1 ≤ (Nat.fib n:ℤ)
      exact_mod_cast (show 1≤Nat.fib n from Nat.fib_pos.mpr (by omega))
    have hF2 : 1 ≤ F^2 := by nlinarith [sq_nonneg (F-1)]
    have hb : 0 ≤ F^2+e := by rcases he with h | h <;> omega
    have hfactor : A=5*F^2*(F^2+e)+1 := by dsimp [A]; ring
    rw [hfactor]
    positivity
  let G := A.toNat
  have hG : (G:ℤ)=A := Int.toNat_of_nonneg hA
  have hpell : P^2-5*F^2=4*e := fib_lucas_pell n
  have hP : P^4 - 3*e*P^2 + 1 = 5*(G:ℤ) := by
    rw [hG]
    change P^4 - 3*e*P^2 + 1 = 5*(5*F^4+5*e*F^2+1)
    linear_combination (P^2+5*F^2+e)*hpell + 4*he2
  refine ⟨G, ?_, ?_, ?_, hP⟩
  · have h := fib_fifth_polynomial n
    change (Nat.fib (5*n):ℤ) = F*(P^4-3*e*P^2+1) at h
    rw [hP] at h
    exact_mod_cast (show (Nat.fib (5*n):ℤ)=5*((Nat.fib n:ℤ)*(G:ℤ)) by
      change (Nat.fib (5*n):ℤ)=5*(F*(G:ℤ))
      linear_combination h)
  · have hs : (G:ℤ) % 5 = 1 := by
      rw [hG]
      have hfactor : A=5*(F^4+e*F^2)+1 := by dsimp [A]; ring
      rw [hfactor]
      omega
    exact_mod_cast (show ((G%5 : ℕ) : ℤ)=1 by rw [Int.natCast_mod]; exact hs)
  · change (G:ℤ) ≡ 1 [ZMOD F]
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(5*F^3+5*e*F), ?_⟩
    rw [hG]
    dsimp [A]
    ring

private theorem five_dvd_fib_iff (n : ℕ) : 5 ∣ Nat.fib n ↔ 5 ∣ n := by
  constructor
  · intro hn
    let d := (5:ℕ).gcd n
    have hd : Nat.fib d = 5 := by
      change Nat.fib ((5:ℕ).gcd n) = 5
      rw [Nat.fib_gcd, show Nat.fib 5=5 by decide, Nat.gcd_eq_left_iff_dvd.mpr hn]
    have hdl : d ≤ 5 := Nat.gcd_le_left n (by decide)
    have he : d=5 := by
      interval_cases d <;> norm_num [Nat.fib] at hd
      rfl
    rw [← he]
    exact Nat.gcd_dvd_right _ _
  · intro hn
    have h := Nat.fib_dvd _ _ hn
    rwa [show Nat.fib 5=5 by decide] at h

private theorem fib_v5 (n : ℕ) (hn : 0<n) : (Nat.fib n).factorization 5 = n.factorization 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : 5 ∣ n
    · obtain ⟨k,hk⟩ := hp
      have hk0 : 0<k := by omega
      have hkn : k<n := by omega
      have hfk : Nat.fib k ≠ 0 := (Nat.fib_pos.mpr hk0).ne'
      obtain ⟨G,hG,hG5,_,_⟩ := fib_fifth_factor k
      have hG0 : G ≠ 0 := by omega
      have hGv : G.factorization 5=0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.dvd_iff_mod_eq_zero]
        omega
      have hp0 : (5:ℕ) ≠ 0 := by decide
      rw [hk,hG,Nat.factorization_mul hp0 (Nat.mul_ne_zero hfk hG0),
        Nat.factorization_mul hfk hG0,Nat.factorization_mul hp0 hk0.ne',
        Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,hGv,add_zero,ih k hkn hk0]
    · rw [Nat.factorization_eq_zero_of_not_dvd hp,
        Nat.factorization_eq_zero_of_not_dvd (mt (five_dvd_fib_iff n).mp hp)]

private theorem fib_factor_coprime {k G : ℕ} (hm : (G:ℤ) ≡ 1 [ZMOD (Nat.fib k:ℤ)]) :
    (Nat.fib k).Coprime G := by
  change (Nat.fib k).gcd G=1
  let d := (Nat.fib k).gcd G
  have hdF : (d:ℤ) ∣ (Nat.fib k:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hdG : (d:ℤ) ∣ (G:ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have h0 := (hdF.trans hm.dvd).add hdG
  have h1 : (d:ℤ) ∣ (1:ℤ) := by simpa using h0
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (show (d:ℤ) ∣ ((1:ℕ):ℤ) from h1))

/-- The factor five in a square Fibonacci quotient forces the indices 1 and 5. -/
theorem fib_weighted_five_ratio {n d x : ℕ} (hn : 0<n) (hd : 0<d) (hdn : d∣n)
    (hx : Nat.fib n = 5 * (Nat.fib d*x^2)) : n=5 ∧ d=1 := by
  obtain ⟨r, hr⟩ := hdn
  have hr0 : r≠0 := by intro h; rw [h,mul_zero] at hr; omega
  have hfd : Nat.fib d ≠ 0 := (Nat.fib_pos.mpr hd).ne'
  have hx0 : x≠0 := by
    intro h
    rw [h] at hx
    have hfn := Nat.fib_pos.mpr hn
    norm_num at hx
    omega
  have h5r : 5∣r := by
    by_contra hf
    have hrv : r.factorization 5=0 := Nat.factorization_eq_zero_of_not_dvd hf
    have hp0 : (5:ℕ) ≠ 0 := by decide
    have hv := fib_v5 n hn
    rw [hx,Nat.factorization_mul hp0 (Nat.mul_ne_zero hfd (pow_ne_zero _ hx0)),
      Nat.factorization_mul hfd (pow_ne_zero _ hx0),
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.add_apply,Finsupp.smul_apply,
      fib_v5 d hd] at hv
    have hnv : n.factorization 5=d.factorization 5 := by
      rw [hr,Nat.factorization_mul hd.ne' hr0,Finsupp.add_apply,hrv,add_zero]
    rw [hnv,Nat.prime_five.factorization_self] at hv
    omega
  obtain ⟨s, hs⟩ := h5r
  let k := d*s
  have hnK : n=5*k := by rw [hr,hs]; dsimp [k]; ring
  have hk : 0<k := by omega
  obtain ⟨G,hG,_,hGmod,hGP⟩ := fib_fifth_factor k
  obtain ⟨q,hq⟩ := Nat.fib_dvd d k (show d∣k from ⟨s,rfl⟩)
  have hProd : Nat.fib d * (q*G) = Nat.fib d * x^2 := by
    have h := hx
    rw [hnK,hG,hq] at h
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    simpa only [mul_assoc] using h
  have hProd' : q*G=x^2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hfd) hProd
  have hcp : q.Coprime G :=
    (fib_factor_coprime hGmod).coprime_dvd_left ⟨Nat.fib d,by simpa only [mul_comm] using hq⟩
  have hunit : IsUnit (gcd G q) := by
    change IsUnit (G.gcd q)
    rw [hcp.symm.gcd_eq_one]
    exact isUnit_one
  have hProd'' : G*q=x^2 := by rwa [mul_comm]
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow hunit hProd''
  have hy' : (G:ℤ)=(y:ℤ)^2 := by exact_mod_cast hy
  rw [hy'] at hGP
  have hk1 : k=1 := by
    by_contra hb
    exact lucas_fifth_factor_not_square (by omega) hGP
  have hdd : d∣k := ⟨s,rfl⟩
  exact ⟨by omega,Nat.dvd_one.mp (hk1 ▸ hdd)⟩

private theorem fib_five_product_even {t r : ℕ} (ht : Even t) (ht0 : 0<t)
    (htr : t≤r) {x : ℕ} (hx : 5 * (Nat.fib t*Nat.fib r) = x^2) :
    t=2 ∧ r=5 := by
  let d := t.gcd r
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ ht0
  have hr0 : 0<r := ht0.trans_le htr
  have htd : d∣t := Nat.gcd_dvd_left _ _
  have hrd : d∣r := Nat.gcd_dvd_right _ _
  rcases prime_weighted_square_split Nat.prime_five (Nat.fib_pos.mpr ht0) hx with
    ⟨y,z,hy,hz⟩ | ⟨y,z,hy,hz⟩
  · rw [← Nat.fib_gcd] at hy
    change Nat.fib t = Nat.fib d*(5*y^2) at hy
    have he : Nat.fib t = 5*(Nat.fib d*y^2) := hy.trans (by ring)
    have h5 := (fib_weighted_five_ratio ht0 hd htd he).1
    have hmod := Nat.even_iff.mp ht
    omega
  rw [← Nat.fib_gcd] at hy hz
  change Nat.fib t = Nat.fib d*y^2 at hy
  change Nat.fib r = Nat.fib d*(5*z^2) at hz
  have he : Nat.fib r = 5*(Nat.fib d*z^2) := hz.trans (by ring)
  obtain ⟨hr5,hd1⟩ := fib_weighted_five_ratio hr0 hd hrd he
  rw [hd1,Nat.fib_one,one_mul] at hy
  have hclass := (fib_square_iff t).mp ⟨y,hy⟩
  have hmod := Nat.even_iff.mp ht
  exact ⟨by omega,hr5⟩

/-- All square Lucas differences with a nonzero even half-gap. -/
theorem lucas_difference_even_half_gap_square_iff (m t : ℕ)
    (ht : Even t) (ht0 : 0<t) :
    (∃ x : ℤ, L (m+2*t)-L m=x^2) ↔ m=3 ∧ t=2 := by
  constructor
  · rintro ⟨x,hx⟩
    rw [lucas_difference_even_half_gap m t ht] at hx
    have hNat : 5*(Nat.fib t*Nat.fib (m+t))=x.natAbs^2 := by
      exact_mod_cast (show 5*((Nat.fib t:ℤ)*(Nat.fib (m+t):ℤ))=(x.natAbs:ℤ)^2 by
        rw [Int.natCast_natAbs,sq_abs,← mul_assoc]
        exact hx)
    obtain ⟨ht2,hr5⟩ := fib_five_product_even ht ht0 (by omega) hNat
    exact ⟨by omega,ht2⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨5,by decide⟩

/-- Şiar–Keskin's same-parity classification for nonnegative roots and distinct indices. -/
theorem lucas_difference_same_parity {i j m : ℕ} (hji : j < i) (hpar : i % 2 = j % 2)
    (hm : (m:ℤ)^2=L i-L j) :
    (i=4 ∧ j=2 ∧ m=2) ∨ (i=7 ∧ j=3 ∧ m=5) ∨
      ∃ t : ℕ, Odd t ∧ i=2*t ∧ j=0 ∧ (m:ℤ)=L t := by
  let t := (i-j)/2
  have hi : i=j+2*t := by dsimp [t]; omega
  have ht0 : 0<t := by omega
  have he : L (j+2*t)-L j=(m:ℤ)^2 := hi ▸ hm.symm
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨hj,ht2⟩ := (lucas_difference_even_half_gap_square_iff j t ht ht0).mp ⟨_,he⟩
    have hi7 : i=7 := by omega
    rw [hi7,hj,show L 7-L 3=(5:ℤ)^2 by decide] at hm
    have h := (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤5)).mp hm
    exact Or.inr (Or.inl ⟨hi7,hj,by exact_mod_cast h⟩)
  rcases (lucas_difference_odd_half_gap_square_iff j t ht).mp ⟨_,he⟩ with hj | ⟨hj,ht1⟩
  · have hi2 : i=2*t := by omega
    rw [hi2,hj,lucas_double,ht.neg_one_pow] at hm
    have hsq : (m:ℤ)^2=L t^2 := by norm_num [L] at hm ⊢; exact hm
    exact Or.inr (Or.inr ⟨t,ht,hi2,hj,(sq_eq_sq₀ (by positivity) (lucas_pos t).le).mp hsq⟩)
  · have hi4 : i=4 := by omega
    rw [hi4,hj,show L 4-L 2=(2:ℤ)^2 by decide] at hm
    have h := (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤2)).mp hm
    exact Or.inl ⟨hi4,hj,by exact_mod_cast h⟩

/-- The gap-one square differences have upper index 3 or 5. -/
theorem lucas_difference_gap_one {j m : ℕ} (hm : (m:ℤ)^2=L (j+1)-L j) :
    (j=2 ∧ m=1) ∨ (j=4 ∧ m=2) := by
  rcases j with _ | j
  · norm_num [L] at hm
    nlinarith
  have h : (m:ℤ)^2=L j := by
    change (m:ℤ)^2=L (j+2)-L (j+1) at hm
    rw [L,add_sub_cancel_left] at hm
    exact hm
  rcases (lucas_square_iff j).mp ⟨_,h.symm⟩ with rfl | rfl
  · left
    refine ⟨rfl,?_⟩
    have h1 : (m:ℤ)^2=(1:ℤ)^2 := h.trans (by decide)
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤1)).mp h1
  · right
    refine ⟨rfl,?_⟩
    have h2 : (m:ℤ)^2=(2:ℤ)^2 := h.trans (by decide)
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤2)).mp h2

/-- The gap-three square difference is L 8 - L 5. -/
theorem lucas_difference_gap_three {j m : ℕ} (hm : (m:ℤ)^2=L (j+3)-L j) :
    j=5 ∧ m=6 := by
  have h : (m:ℤ)^2=2*L (j+1) := by
    rw [show j+3=(j+1)+2 by omega,L,L] at hm
    linarith
  have hd : (2:ℕ) ∣ m := by
    apply Nat.prime_two.dvd_of_dvd_pow
    have hz : (2:ℤ) ∣ (m:ℤ)^2 := ⟨L (j+1),h⟩
    exact_mod_cast hz
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.cast_mul] at h
  have hkL : L (j+1)=2*(k:ℤ)^2 := by push_cast at h; nlinarith
  have hj := (lucas_twice_square_iff (j+1)).mp ⟨k,hkL⟩
  have hje : j=5 := by omega
  rw [hje,show L (5+1)=(18:ℤ) by decide] at hkL
  have hsq : (k:ℤ)^2=(3:ℤ)^2 := by linarith
  have hk3 : k=3 := by
    exact_mod_cast (sq_eq_sq₀ (by positivity) (by decide : (0:ℤ)≤3)).mp hsq
  exact ⟨hje,by omega⟩

end OMA.A221471

namespace LucasDifferences
open OMA.S_oeis_a221471
open scoped goldenRatio

theorem closed (n : ℕ) : (L n : ℝ) = φ^n + ψ^n :=
  OMA.A221471.lucas_binet n

theorem product_identity (r d : ℕ) :
    L (r+2*d) = L (r+d)*L d - (-1:ℤ)^d*L r := by
  have h := OMA.A221471.lucas_trace r d
  linear_combination h

theorem twice (k : ℕ) : L (2*k) = L k ^ 2 - 2 * (-1:ℤ)^k :=
  OMA.A221471.lucas_double k

theorem positive (n : ℕ) : 0 < L n :=
  OMA.A221471.lucas_pos n

theorem increasing : StrictMono (fun n => L (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  change L (n+1) < L (n+2)
  rw [L]; have := positive n; omega

theorem monotone {i j : ℕ} (hi : 1 ≤ i) (hij : i≤j) : L i ≤ L j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  exact increasing.monotone (by omega : a≤b)

theorem twice_le (r : ℕ) (hr : 2≤r) : 2*L r ≤ L (r+2) := by
  have h := monotone (i:=r) (j:=r+1) (by omega) (by omega)
  rw [L]; omega

theorem three_halves (r : ℕ) (hr : 3≤r) : 3*L r ≤ 2*L (r+1) := by
  obtain ⟨t,rfl⟩ : ∃ t, r=t+2 := ⟨r-2,by omega⟩
  have h := monotone (i:=t) (j:=t+1) (by omega) (by omega)
  change 3*L (t+2) ≤ 2*L ((t+1)+2)
  change 3*(L (t+1)+L t) ≤ 2*((L (t+1)+L t)+L (t+1))
  omega

theorem sign_cases (k : ℕ) : (-1:ℤ)^k=1 ∨ (-1:ℤ)^k= -1 := by
  rcases Nat.even_or_odd k with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem square_gap {x b : ℤ} (hx : 0≤x) (hb : 1≤b)
    (lo : -(2*b-1)<x^2-b^2) (hi : x^2-b^2<2*b-1) : x=b := by
  rcases lt_trichotomy x b with h|h|h
  · have g : x^2 ≤ (b-1)^2 := sq_le_sq' (by omega) (by omega)
    nlinarith
  · exact h
  · have g : (b+1)^2 ≤ x^2 := sq_le_sq' (by omega) (by omega)
    nlinarith

theorem small_index {k j m : ℕ} (hk : 6≤k) (hj : j≤k)
    (hs : (m:ℤ)^2=L (2*k)-L j) : (m:ℤ)=L k ∧ j=0 := by
  have base := monotone (i:=6) (j:=k) (by decide) hk
  have minA : 18≤L k := by simpa only [show L 6=18 by decide] using base
  have hjk : L j ≤ L k := by
    by_cases h : j=0
    · subst j; change 2≤L k; omega
    · exact monotone (by omega) hj
  have p := positive j
  rw [twice] at hs
  have near : (m:ℤ)=L k := by
    apply square_gap (by positivity) (by omega)
    all_goals rcases sign_cases k with h|h <;> rw [h] at hs <;> linarith
  refine ⟨near,?_⟩
  rw [near] at hs
  have val : L j=2 := by rcases sign_cases k with h|h <;> rw [h] at hs <;> linarith
  by_contra h
  have hj2 : 2≤j := by
    by_contra! hj1
    have hjone : j=1 := by omega
    subst j; contradiction
  have lim := monotone (i:=2) (j:=j) (by decide) hj2
  change 3≤L j at lim
  omega

/-- The error in the Lucas product identity is too large for equality and
too small to reach either adjacent square. All comparisons are integral. -/
theorem no_offset_square {a d e m s t : ℤ} (hm : 0 ≤ m) (hd : 0<d)
    (large : d^2+2*d+10 ≤ e) (ratio : 3*e≤2*a)
    (signS : s=1 ∨ s= -1) (signT : t=1 ∨ t= -1)
    (eq : m^2=a^2-2*t-(a*d-s*e)) : False := by
  have disc : (2*m)^2-(2*a-d)^2=4*s*e-8*t-d^2 := by nlinarith
  have bound : 2*m=2*a-d := by
    apply square_gap (by omega) (by nlinarith [sq_nonneg d])
    all_goals rcases signS with rfl|rfl <;> rcases signT with rfl|rfl <;> nlinarith [sq_nonneg d]
  rw [bound,sub_self] at disc
  rcases signS with rfl|rfl <;> rcases signT with rfl|rfl <;> nlinarith [sq_nonneg d]

theorem middle_index {k d m : ℕ} (hd : 1≤d) (hk : 3*d+6≤k) :
    (m:ℤ)^2 ≠ L (2*k)-L (k+d) := by
  let r := k-d
  have rk : r+d=k := by dsimp [r]; omega
  have rbig : 2*d+6≤r := by dsimp [r]; omega
  have ld := positive d
  have le1 := monotone hd (j:=2*d) (by omega)
  have ld2 := twice d
  have p2 : 3 ≤ L (2*d) := by
    have h := monotone (i:=2) (j:=2*d) (by decide) (by omega)
    exact h
  have g1 := twice_le (2*d) (by omega)
  have g2 := twice_le (2*d+2) (by omega)
  have g3 := twice_le (2*d+4) (by omega)
  have g4 := monotone (i:=2*d+6) (j:=r) (by omega) rbig
  have large : L d^2+2*L d+10 ≤ L r := by
    rcases sign_cases d with h|h <;> rw [h] at ld2 <;> linarith
  have ratio := three_halves r (by omega)
  have le2 := monotone (i:=r+1) (j:=k) (by omega) (by omega)
  have add := product_identity r d
  rw [show r+2*d=k+d by omega,rk] at add
  intro eq
  rw [twice,add] at eq
  exact no_offset_square (by positivity) ld large (by omega) (sign_cases d) (sign_cases k) eq

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem odd_witness (t : ℕ) : L (2*t+1)^2=L (2*(2*t+1))-L 0 := by
  have odd : Odd (2*t+1) := ⟨t,by omega⟩
  rw [twice,odd.neg_one_pow]
  change _ = _ - 2
  ring

theorem in_sector {i j m k : ℕ} (hi : i=2*k) (hk : 6≤k)
    (bound : 3*j+6 ≤ 4*k) (eq : (m:ℤ)^2=L i-L j) :
    ∃ t : ℕ, (m:ℤ)=L (2*t+1) := by
  subst i
  by_cases hj : j≤k
  · obtain ⟨hm,rfl⟩ := small_index hk hj eq
    rcases Nat.even_or_odd k with even|⟨t,ht⟩
    · rw [hm,twice,even.neg_one_pow] at eq
      change _ = _ - 2 at eq
      linarith
    · exact ⟨t,by rwa [← ht]⟩
  · let d := j-k
    have hd : 1≤d := by dsimp [d]; omega
    have kd : 3*d+6≤k := by dsimp [d]; omega
    have off : j=k+d := by dsimp [d]; omega
    exact False.elim (middle_index hd kd (off ▸ eq))

theorem expected_witness {m : ℕ}
    (h : m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)) :
    ∃ i j : ℕ, (m:ℤ)^2=L i-L j := by
  rcases h with mem|⟨t,h⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,0,by decide⟩
    · exact ⟨4,2,by decide⟩
    · exact ⟨5,0,by decide⟩
    · exact ⟨7,3,by decide⟩
    · exact ⟨8,5,by decide⟩
    · exact ⟨11,2,by decide⟩
    · exact ⟨17,12,by decide⟩
  · exact ⟨2*(2*t+1),0,by rw [h,odd_witness]⟩

theorem enumerate (upper : ∀ m : ℕ, (∃ i j : ℕ, (m:ℤ)^2=L i-L j) →
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1)) :
    ∀ n, a (n+1) = if n<12 then [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0
      else (L (2*(n-12)+11)).toNat := by
  let f (n : ℕ) : ℕ := if n<12 then [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0
    else (L (2*(n-12)+11)).toNat
  have tail (n : ℕ) (h : 12≤n) : (f n:ℤ)=L (2*(n-12)+11) := by
    simp [f,show ¬n<12 by omega,Int.toNat_of_nonneg (positive _).le]
  have mono : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    by_cases hn : n<12
    · interval_cases n <;> decide
    · have h := increasing (a:=2*(n-12)+10) (b:=2*(n+1-12)+10) (by omega)
      change L (2*(n-12)+11)<L (2*(n+1-12)+11) at h
      rw [← tail n (by omega),← tail (n+1) (by omega)] at h
      exact_mod_cast h
  let p (m : ℕ) := ∃ i j : ℕ, (m:ℤ)^2=L i-L j
  have onto (m : ℕ) (mem : p m) : ∃ n, f n=m := by
    rcases upper m mem with mem|⟨t,h⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts [⟨0,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩,⟨5,rfl⟩,⟨6,rfl⟩,⟨8,rfl⟩,⟨10,rfl⟩]
    · by_cases ht : t<5
      · interval_cases t <;> norm_num [L] at h
        exacts [⟨1,by change 1=m; omega⟩,⟨4,by change 4=m; omega⟩,⟨7,by change 11=m; omega⟩,⟨9,by change 29=m; omega⟩,⟨11,by change 76=m; omega⟩]
      · refine ⟨t+7,?_⟩
        have id := tail (t+7) (by omega)
        rw [show 2*(t+7-12)+11=2*t+1 by omega,←h] at id
        exact_mod_cast id
  have into (n : ℕ) : p (f n) := by
    by_cases hn : n<12
    · interval_cases n
      exacts [⟨0,0,by decide⟩,⟨0,1,by decide⟩,⟨4,2,by decide⟩,⟨5,0,by decide⟩,
        ⟨6,0,by decide⟩,⟨7,3,by decide⟩,⟨8,5,by decide⟩,⟨10,0,by decide⟩,
        ⟨11,2,by decide⟩,⟨14,0,by decide⟩,⟨17,12,by decide⟩,⟨18,0,by decide⟩]
    · apply expected_witness
      exact Or.inr ⟨n-12+5,by rw [tail n (by omega),show 2*(n-12+5)+1=2*(n-12)+11 by omega]⟩
  have inf : (Set.ofPred p).Infinite := by
    apply (Set.infinite_range_of_injective mono.injective).mono
    rintro m ⟨n,rfl⟩
    exact into n
  intro n
  change Nat.nth p n=f n
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=p) f _ (fun _ _ => into _) (mono.strictMonoOn _) (fun hf => (inf hf).elim)
  intro m hm
  obtain ⟨n,hn⟩ := onto m hm
  exact ⟨n,fun hf => (inf hf).elim,hn⟩

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem step_four (j : ℕ) : L (j+4)=3*L (j+2)-L j := by
  change (L (j+2)+L (j+1))+L (j+2) = 3*L (j+2)-L j
  change ((L (j+1)+L j)+L (j+1))+(L (j+1)+L j) = 3*(L (j+1)+L j)-L j
  ring

open PowerSeries in
theorem from_enumeration (value : ∀ n : ℕ, a (n+1) = if n<12 then
    [0,1,2,3,4,5,6,11,14,29,57,76].getD n 0 else (L (2*(n-12)+11)).toNat) :
    type_of% @OMA.S_oeis_a221471.main := by
  have tail (t : ℕ) : (a (t+13):ℤ)=L (2*t+11) := by
    rw [show t+13=(t+12)+1 by omega,value,if_neg (by omega),
      show t+12-12=t by omega,Int.toNat_of_nonneg (positive _).le]
  have av (n : ℕ) (h : 1≤n) : a n = if n-1<12 then
      [0,1,2,3,4,5,6,11,14,29,57,76].getD (n-1) 0 else (L (2*(n-1-12)+11)).toNat := by
    simpa only [Nat.sub_add_cancel h] using value (n-1)
  have recur (n : ℕ) (hn : 13<n) : (a n:ℤ)=3*a (n-1)-a (n-2) := by
    by_cases h : n=14
    · subst n
      norm_num [av 14 (by decide),av 13 (by decide),av 12 (by decide),L]
    · obtain ⟨t,rfl⟩ : ∃ t,n=t+15 := ⟨n-15,by omega⟩
      rw [show t+15=(t+2)+13 by omega,show t+2+13-1=(t+1)+13 by omega,
        show t+2+13-2=t+13 by omega,tail,tail,tail]
      rw [show 2*(t+2)+11=(2*t+11)+4 by omega,show 2*(t+1)+11=(2*t+11)+2 by omega]
      exact step_four _
  refine ⟨recur,?_,?_⟩
  · intro n hn
    obtain ⟨t,rfl⟩ : ∃ t,n=t+13 := ⟨n-13,by omega⟩
    rw [tail,show 2*(t+13-8)+1=2*t+11 by omega]
  · let F : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (a n:ℚ)
    change F*(X^2-3*X+1) = _
    rw [show F*(X^2-3*X+1)=F*X^2-C (3:ℚ)*(F*X)+F by simp only [map_ofNat]; ring]
    rw [show X ^ 2 * (28 * X ^ 11 - 66 * X ^ 10 - 16 * X ^ 9 - 2 * X ^ 8 - 13 * X ^ 7 - 2 * X ^ 6 -
        5 * X ^ 5 - 4 * X ^ 4 - 3 * X ^ 3 - 2 * X ^ 2 - X + 1) =
        (C (28:ℚ) * X^13) + (C (-66:ℚ) * X^12) + (C (-16:ℚ) * X^11) + (C (-2:ℚ) * X^10) + (C (-13:ℚ) * X^9) + (C (-2:ℚ) * X^8) + (C (-5:ℚ) * X^7) + (C (-4:ℚ) * X^6) + (C (-3:ℚ) * X^5) + (C (-2:ℚ) * X^4) + (C (-1:ℚ) * X^3) + (C (1:ℚ) * X^2) by simp only [map_ofNat,map_neg,map_one]; ring]
    ext n
    have one := coeff_mul_X_pow' F 1 n
    simp only [pow_one] at one
    simp only [map_add,map_sub,coeff_C_mul_X_pow]
    simp only [coeff_C_mul,coeff_mul_X_pow',one,
      F,coeff_mk]
    by_cases hn : n≤13
    · interval_cases n <;> norm_num [av, L,Int.toNat]
    · have eq := recur n (by omega)
      simp only [if_pos (show 2≤n by omega),if_pos (show 1≤n by omega),
        if_neg (show n-2≠0 by omega),if_neg (show n-1≠0 by omega),if_neg (show n≠0 by omega)]
      simp only [if_neg (show n≠2 by omega), if_neg (show n≠3 by omega), if_neg (show n≠4 by omega), if_neg (show n≠5 by omega), if_neg (show n≠6 by omega), if_neg (show n≠7 by omega), if_neg (show n≠8 by omega), if_neg (show n≠9 by omega), if_neg (show n≠10 by omega), if_neg (show n≠11 by omega), if_neg (show n≠12 by omega), if_neg (show n≠13 by omega),add_zero]
      exact_mod_cast (show (a (n-2):ℤ)-3*a (n-1)+a n=0 by linarith)

end LucasDifferences

namespace LucasDifferences
open OMA.S_oeis_a221471

theorem small_initial {i j m : ℕ} (hi : i<18) (eq : (m:ℤ)^2=L i-L j) :
    m ∈ ([0,2,3,5,6,14,57] : List ℕ) ∨ ∃ t : ℕ, (m:ℤ)=L (2*t+1) := by
  have bound : L i≤L 17 := by
    by_cases z : i=0
    · subst i; decide
    · exact monotone (by omega) (by omega)
  have hj : j<18 := by
    by_contra! h
    have gt := increasing (a:=16) (b:=j-1) (by omega)
    change L 17 < L (j-1+1) at gt
    rw [show j-1+1=j by omega] at gt
    nlinarith [sq_nonneg (m:ℤ)]
  have hm60 : m<60 := by
    change L i≤3571 at bound
    have pos:=positive j
    by_contra! h
    have ge : (60:ℤ) ≤ m := by exact_mod_cast h
    nlinarith [sq_le_sq' (show -(m:ℤ)≤60 by omega) ge]
  let tbl : List ℤ := [2,1,3,4,7,11,18,29,47,76,123,199,322,521,843,1364,2207,3571]
  have vals : ∀ n : Fin 18, L n.val=tbl.getD n.val 0 := by decide
  have table : ∀ k l : Fin 18, ∀ u : Fin 60, (u.val:ℤ)^2=tbl.getD k.val 0-tbl.getD l.val 0 →
      u.val ∈ ([0,1,2,3,4,5,6,11,14,29,57] : List ℕ) := by decide
  rw [vals ⟨i,hi⟩,vals ⟨j,hj⟩] at eq
  have hm := table ⟨i,hi⟩ ⟨j,hj⟩ ⟨m,hm60⟩ eq
  change m ∈ ([0,1,2,3,4,5,6,11,14,29,57] : List ℕ) at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Or.inl (by decide) | exact Or.inr ⟨0,by decide⟩ |
    exact Or.inr ⟨1,by decide⟩ | exact Or.inr ⟨2,by decide⟩ | exact Or.inr ⟨3,by decide⟩

end LucasDifferences


/-! Modular and Pell-norm restrictions on opposite-parity Lucas differences. -/

namespace OMA.A221471
open S_oeis_a221471
open scoped goldenRatio

/-- A return to the initial two residues makes the Lucas sequence periodic
modulo the indicated modulus. -/
theorem lucas_mod_period (p : ℤ) (period : ℕ)
    (h0 : L period ≡ L 0 [ZMOD p]) (h1 : L (period+1) ≡ L 1 [ZMOD p]) :
    ∀ n : ℕ, L (period+n) ≡ L n [ZMOD p] := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => exact h1
  | more n h0 h1 =>
    rw [show period+(n+2)=(period+n)+2 by omega,L,L]
    exact h1.add h0

theorem lucas_reduce_modulus (p : ℤ) {period : ℕ} (hperiod : 0 < period)
    (h0 : L period ≡ L 0 [ZMOD p]) (h1 : L (period+1) ≡ L 1 [ZMOD p]) (n : ℕ) :
    L n ≡ L (n % period) [ZMOD p] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < period
    · simp [Nat.mod_eq_of_lt hn]
    · have he : period + (n-period) = n := by omega
      have hh := lucas_mod_period p period h0 h1 (n-period)
      rw [he] at hh
      have hn' : (n-period)%period = n%period := by
        simpa [Nat.add_mod] using (congrArg (fun a => a%period) he)
      exact hh.trans (hn' ▸ ih (n-period) (by omega))

/-- Each modular return of the Lucas sequence supplies an exact necessary
square condition for a candidate difference of Lucas numbers. -/
theorem lucas_square_modulus {i j : ℕ} {m p : ℤ} {period : ℕ}
    (hperiod : 0 < period) (h0 : L period ≡ L 0 [ZMOD p])
    (h1 : L (period+1) ≡ L 1 [ZMOD p]) (hm : m^2=L i-L j) :
    (m%p)^2 ≡ L (i%period)-L (j%period) [ZMOD p] := by
  have he : m%p ≡ m [ZMOD p] := by simp [Int.ModEq]
  have h := (lucas_reduce_modulus p hperiod h0 h1 i).sub
    (lucas_reduce_modulus p hperiod h0 h1 j)
  rw [← hm] at h
  exact (he.pow 2).trans h

end OMA.A221471

namespace LucasDescent
open OMA.S_oeis_a221471 OMA.A221471

def quickL (n : ℕ) : ℤ :=
  let p := Nat.fastFibAux n
  2*(p.2:ℤ)-p.1

theorem quickL_eq (n : ℕ) : quickL n = L n := by
  simp only [quickL,Nat.fastFibAux_eq]
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    change 2*(Nat.fib ((n+1)+2):ℤ)-(Nat.fib (n+2):ℤ)=L (n+1)+L n
    rw [Nat.fib_add_two (n:=n+1)]
    push_cast
    change 2*(Nat.fib (n+2):ℤ)-(Nat.fib (n+1):ℤ)=L (n+1) at h₁
    have hf : (Nat.fib (n+2):ℤ)=(Nat.fib n:ℤ)+(Nat.fib (n+1):ℤ) := by exact_mod_cast Nat.fib_add_two (n:=n)
    linarith

structure Probe where
  modulus : ℕ
  period : ℕ
  mask : ℕ
deriving Inhabited

def Probe.valid (p : Probe) (T : ℕ) : Bool :=
  decide (0<p.modulus ∧ 0<p.period ∧ p.period∣T) &&
  decide (quickL p.period ≡ 2 [ZMOD (p.modulus:ℤ)]) &&
  decide (quickL (p.period+1) ≡ 1 [ZMOD (p.modulus:ℤ)]) &&
  (List.range p.modulus).all fun x => p.mask.testBit (x*x%p.modulus)

def Probe.test (p : Probe) (i j : ℕ) : Bool :=
  p.mask.testBit (((quickL (i%p.period)-quickL (j%p.period))%(p.modulus:ℤ)).toNat)

theorem Probe.necessary {p : Probe} {T i j : ℕ} {m : ℤ}
    (ok : p.valid T=true) (eq : m^2=L i-L j) : p.test (i%T) (j%T)=true := by
  simp only [Probe.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hp,hP,hT⟩,h₀⟩,h₁⟩,hm⟩ := ok
  have h := lucas_square_modulus hP (by simpa only [quickL_eq,show L 0=2 by rfl] using h₀)
    (by simpa only [quickL_eq,show L 1=1 by rfl] using h₁) eq
  let x := (m%(p.modulus:ℤ)).toNat
  have hx : (x:ℤ)=m%(p.modulus:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have lt : x<p.modulus := by
    have hu := Int.emod_lt_of_pos m (show (0:ℤ)<p.modulus by omega)
    omega
  have bit := List.all_eq_true.mp hm x (List.mem_range.mpr lt)
  have hh : x*x%p.modulus = ((L (i%p.period)-L (j%p.period))%(p.modulus:ℤ)).toNat := by
    change (m%(p.modulus:ℤ))^2%(p.modulus:ℤ) = _ at h
    rw [← hx] at h
    rw [← h,pow_two,←Int.natCast_mul,←Int.natCast_emod,Int.toNat_natCast]
  rw [hh] at bit
  simpa only [Probe.test,quickL_eq,Nat.mod_mod_of_dvd _ hT] using bit

def validStage (P k : ℕ) (prev next : List (ℕ×ℕ)) (ps : List Probe) : Bool :=
  ps.all (fun p => p.valid (P*k)) &&
    prev.all (fun z => (List.range k).all fun a => (List.range k).all fun b =>
      let i := z.1+P*a
      let j := z.2+P*b
      decide (i%2=j%2) || !(ps.all fun p => p.test i j) || next.contains (i,j))

theorem stage_sound {P k i j : ℕ} {m : ℤ} {prev next : List (ℕ×ℕ)} {ps : List Probe}
    (hk : 0<k) (even : 2∣P*k) (base : (i%P,j%P)∈prev)
    (ok : validStage P k prev next ps=true) (hp : i%2≠j%2) (eq : m^2=L i-L j) :
    (i%(P*k),j%(P*k))∈next := by
  simp only [validStage,Bool.and_eq_true] at ok
  obtain ⟨pv,h⟩ := ok
  have hi := List.all_eq_true.mp h _ base
  have hbj := List.all_eq_true.mp hi _ (List.mem_range.mpr (Nat.mod_lt (i/P) hk))
  have z := List.all_eq_true.mp hbj _ (List.mem_range.mpr (Nat.mod_lt (j/P) hk))
  dsimp only at z
  rw [←Nat.mod_mul,←Nat.mod_mul] at z
  have hp' : (i%(P*k))%2 ≠ (j%(P*k))%2 := by simpa only [Nat.mod_mod_of_dvd _ even] using hp
  have tests : (ps.all fun p => p.test (i%(P*k)) (j%(P*k))) = true := by
    apply List.all_eq_true.mpr
    exact fun p h => Probe.necessary (List.all_eq_true.mp pv p h) eq
  simpa [hp',tests,List.contains_iff_mem] using z

end LucasDescent

namespace LucasDescent
open OMA.S_oeis_a221471
def base1 : List (ℕ×ℕ) := [(0,0)]
def base12 : List (ℕ×ℕ) := [(0,1), (2,11), (3,2), (3,10), (4,5), (5,0), (5,4), (5,8), (8,5), (10,11), (11,2), (11,10)]
def filters12 : List Probe := [
  ⟨8,12,0x13⟩,
  ⟨5,4,0x13⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage12 : validStage 1 12 base1 base12 filters12=true := by decide +kernel
def base24 : List (ℕ×ℕ) := [(0,1), (2,23), (3,2), (3,10), (3,14), (3,22), (4,17), (5,0), (5,4), (5,12), (5,20), (8,5), (11,2), (11,22), (16,5), (17,12), (20,17), (22,23)]
def filters24 : List Probe := [
  ⟨9,24,0x93⟩,
  ⟨16,24,0x213⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage24 : validStage 12 2 base12 base24 filters24=true := by decide +kernel
def base48 : List (ℕ×ℕ) := [(0,1), (2,47), (3,2), (3,14), (3,34), (3,46), (4,41), (5,0), (5,4), (5,44), (8,5), (11,2), (11,46), (17,12), (17,36), (27,2), (27,14), (27,34), (27,46), (40,5), (44,41), (46,47)]
def filters48 : List Probe := [
  ⟨23,48,0x5335f⟩,
  ⟨32,48,0x2030213⟩,
  ⟨7,16,0x17⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage48 : validStage 24 2 base24 base48 filters48=true := by decide +kernel
def base144 : List (ℕ×ℕ) := [(0,1), (2,143), (3,2), (3,142), (4,137), (5,0), (5,4), (5,140), (8,5), (11,2), (11,46), (11,98), (11,142), (17,12), (17,36), (17,60), (17,84), (17,108), (17,132), (44,137), (46,47), (46,95), (48,1), (50,47), (51,62), (51,82), (52,89), (56,53), (59,50), (59,94), (75,2), (75,142), (88,53), (92,89), (94,47), (96,1), (98,47), (98,95), (100,137), (101,44), (101,100), (123,62), (123,82), (136,5), (140,137), (142,143)]
def filters144 : List Probe := [
  ⟨19,18,0x30af3⟩,
  ⟨107,72,0x27816ea9821633397be6a897e1b⟩,
  ⟨17,36,0x1a317⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage144 : validStage 48 3 base48 base144 filters144=true := by decide +kernel
def base720 : List (ℕ×ℕ) := [(0,1), (2,719), (3,2), (3,718), (4,713), (5,0), (5,4), (5,716), (8,5), (11,2), (11,718), (17,12), (17,708), (712,5), (716,713), (718,719)]
def filters720 : List Probe := [
  ⟨41,40,0x1b382b50737⟩,
  ⟨541,90,0x175267de4e15711a690ef22343f3a49f19f7ec4c529fce872a8146d19f2db506a0b00341582b6d3e62d8a055385cfe528c8dfbe63e4973f0b113dc259623aa1c9ef992bb⟩,
  ⟨11,10,0x23b⟩,
  ⟨241,240,0x1fba6a35a231798f24257c4cba0e12fd21c174c8fa9093c67a3116b15977f⟩,
  ⟨181,90,0x1717e2151bcfb266b4947840878a4b59937cf62a11fa3b⟩,
  ⟨61,60,0x1713e6940a59f23b⟩,
  ⟨31,30,0x121d47b7⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage720 : validStage 144 5 base144 base720 filters720=true := by decide +kernel
def base5040 : List (ℕ×ℕ) := [(0,1), (2,5039), (3,2), (3,5038), (4,5033), (5,0), (5,4), (5,5036), (8,5), (11,2), (11,5038), (17,12), (17,5028), (5032,5), (5036,5033), (5038,5039)]
def filters5040 : List Probe := [
  ⟨911,70,0x112460c742911b13a211d9256478a031edd494257a7d64d2768606f90dc004f07adf6b335c72158332f8d2ee32830e6097f28d17d5578bad714a2e1554174eb016f98f3eb388b4e0b33e57b1c5332904a1f0dffc4f609f9e91b4d941a15bd6d44873fae1d95b6477ba372776bd1cf9db77f⟩,
  ⟨631,630,0x131f12ba16089f9d4678018593aec7b2716c3a8041178472c25a9cecb16fda4d2b537ca11f9dd1557446077ac1352b4da40972c8c6a5bcb1de177dfea3c971b21c8a365e7fe19d4606ef97a2b70737⟩,
  ⟨503,1008,0x421580736c4156a4b28a1640777399d25da0dc59d123c31503a7f6e1a93c7b21c36a78901a3f573c3b7465c4fa45b4663111fd97aeb2da957dc931fe57bdf⟩,
  ⟨167,336,0x425492235d61d181f63b23907e7479453bb6d5bdf⟩,
  ⟨1009,126,0x1ffaeb37a73938aa64ec3a482b537235e0d6f6c12a71c215637d9929bc203dcfa503c8a6f8a6c11d2665fd4e943418cde068af9e1b09771e3b8125502ace93ff25cd502a920771e3ba4361e7d4581ecc60b0a5cafe9992e20d947d944f0297cef010f65266fb1aa10e39520dbdac1eb13b2b504970dc9954727397b35d7ff⟩,
  ⟨83,168,0x26873a80b1372fea31e9b⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage5040 : validStage 720 7 base720 base5040 filters5040=true := by decide +kernel
def base55440 : List (ℕ×ℕ) := [(0,1), (2,55439), (3,2), (3,55438), (4,55433), (5,0), (5,4), (5,55436), (8,5), (11,2), (11,55438), (17,12), (17,55428), (55432,5), (55436,55433), (55438,55439)]
def filters55440 : List Probe := [
  ⟨5281,528,0x1fbf6abcb3777ac23c7cf8a8be63d1757fc1ee83bf1222122eb5a57ed90dad88baab841ab6b2052a2fed5c2065751d6126f769db21cdebf28e1846da779f46062f32732f10c54b3639b72c7514c8723563aef69d9f806001b5dce8985a89a01834a3bca9a75acb39201f838ee77ab86607a44a15c0a38b30f8ff5ba8d1e545f136a96c35f93d67ad1842c59cd32928f07a5a39ed36c1e88d5d97c344a9256d88f17f22a3e9f64e9e1afb1015e501111f3d9e8e93b7524e45da67521e20111a0478d6602e2f93674b60a8da76c72c2f4870551bee406e53a2f5acee377e54f0b515af31c4d73019dac417342a063d3d53ea46eea8de2b2657980fb0dc859efc196da33308b6d12cdebe586bddb0bf32881e14c523d48e0a93c86862083217e810ee749e316f4ea69d2cb2c45ef352439d8b9f49efd07dc0c2624820ccb7ce4202e859ffb96037613fa61efde197f21bb01a77fe685d0109cfb4cc1049190c0ef82fde4be746e7092b3de88d34d2e595cbda31e4b9dc205fa1304118584f2541c4af128ca1e04533f436ef5869f5ecd22db4433316da60fde684ec37c067a99351ec55dd895f2af2f18150b3a08d6e6033ac8e33d6a2b43ca9fbb1dcd6bd1729d809df62a8384bd0d38db96c541b4b9b27d1d019ac7881622011e12b996e89c92bb725c5e6f3e222029ea0237d61e5c9be5f1513fa3c46da92548b0fa6eac45e0db2de7169783c52532ce68d0862d79af27eb0da55b23e8a9e2c576bfc7c3347140ea148978198757b9dc707e012734d6b9654f714b060164568645ceeb6001807e6e5bdd71ab1384ca2b8d3b671b34a8c23d33933d1818be7b96d8861c53f5ece136e5bbd921ae2ba9810eadfd1528135b56087557446d6c26dfa96b5d1211123f705de0ffaba2f19f4547cf8f10d7bbb34f55bf7f⟩,
  ⟨991,198,0x131b439a354b83c90a7235ded10eb08255893f490a23e7e9f25744ec8b549008622790c60ebf3093509c5d1bad3efd87aa0c627f6170fdb481cf6761d655559479190c7ed240f17901b9cfaa1e40834a2745c6f536f3028f9cf61bb9eff6d52ec8dd15b068183baf6d036e55bef28f748453b1af6c3e2d53a63d2737⟩,
  ⟨2311,2310,0x131b029a154997cd163331d6d63aa1a357291a0a4a07e278f33c5ed98d13d81f236e1c86028c45d9218d157fe8186b90ae1e4ab567a8f387c5f2534ee6c147fb484a2df916a0912c0019d0f03026a7924d4785e216727afba99042853d9a82509cfd13ed74cc9e322d3bdcc5fb5f943ee426aa4c234f21e9bd6de013742bfb9a71c534894ce3efd7077d885592161df555504797b655ee411f140838cd6ed35c71a6202bd137f84942687b0d3bcdaa9bd883d605205cc4234bb386ccd1483740c6f5bea6435ebdf66a20a1b197b85e1d4db61a9bf3f0f467ffcb76fa97604baded201d7c988d35b05c1e30ea1952ad878af629e7e801574e7b645dcebf9ec7893b07e4374e6485c330e1b81fadafa76b153a7aa394947333974c166d57a6bf2737⟩,
  ⟨89,44,0x1b3c3b902a6b59502770f37⟩,
  ⟨9901,66,0x1716e21c1a9fb16fa0dcf01486e60855dbf8256957fbb668eb0d0b5ff8ab7764349515ba9b761df236141084971f19f90dc6ed36ac82211555f8c9d356574f6e8678f676a3608499b1c3460bb464138ed75eb77ff6e9aa28e753e453e5f014b6bd313e4d5d66c758cc7dae8adfe2f367762005b869a42696365b361639121d48ba1a10a8061b565d9bc25fadeb2da4e4d2b46f923a0fa990c27f1e2aa2d5ac192306704dd207544116584df4c89b99a94f1626c10f7b33d51f6503fee728930cc13387e7841f2d3325265f0c6a4371e96d2a1130884ca9d865454b9847c74a13121bceeafe3195fb1db49f6bda19f30bd61b61d6960ab75bc5b6f6dff43729a981cae0cbb2b8c9affa1af196664b3071a5942acf7054dd750986cc318e7d5b3827dcc62f0950b79f818bfc55ddf4e7a87e9f0152f51ec899cb9d37349c7aa1b28a93ea0f57fb7921638fbf07772a3ff7a75e24ab283002796cbce085a1a0dcf37c06b31b9e0c3aa2ed560197c7c07632b4465a36fe81504c4f129df8e3c3e9287fe696c4ab004f44ae3ba016c87682878f63ce5e3547b87a0d8b7b9246b51cf3486298cfe3a7d6e8bdea683d99b074ab1e272a763885e0bf6e556e123dcfa693f7dee0c07c0c4d9d100f97f5f2644597a431c63ca0021dc471cea0f502d6adc0230be4d35aa5370db75bb9ddc60224907e61961d17186450563a975788b588b1ebf57c991bac2cd4c6c8d5ad7ca1c84150dae49d57a0b25a0f0b2dd6c3fe43b5cf74a72acd8c394216ff777875665266edb4fe09383ec2b0a80a5466709290bfda00602d6a5e9956f9e232e88211b005fee4a8d1446f6670617446681f01cdba5018f103eae723c94767a40979b8a4f139d5f023c602976ce03e05988ba18399bd88a2c549dfe803621045d311e7daa65e95ad018016ff425243998a94054350df07241fcb6dd99299ab87bbbfda10a70c6cd5394bbceb709ff0daed343c1693417aae49d6c2a084e14fad6ac4d8cacd0d76264fabf5e3446b447aba571a8289863a2e1a619f82491018eee776bb6c3b2956b2c9f43100ed5ad02bc15ce388ee10014f18e3097a688993ebfa7c022e6c8c0f80c1defbf2597cef121daa9dbf41e8471b95391e354b83666f0595ef45daf971fcc65184b3ce2b589277b46c178778ab1e9cf1bc78505b84da01771d48bc803548da59ff8525f0f1c7ee523c8c82a05fdb16988b531b80f8fa601aadd1570c1e7633580fb3cec1616841cf4da790030535491eb97bff153bb83f7c71a127b7fabc15f2545361578e4b3b2e74e644de2bd2a03e5f8579cbeeea8ff4607e7b42a43d18cef90736af9c630cd8642baeca83bcd50a69638334999a63d617fd64c75374c1d4e065653b0bfedbdb68f6bb541a5ae1b61af433e616f5be4b6e37ea631fd5dcf6123214b8f88674a8a986e54c844322152da5e3b0958c3e9929332d3e0879f87320cc324539dff029be2af337bc20d91a3ca5667644cbec869a208ab812ec839831260d6ad1551e3f90c2657c17127d8b52c9c96d35ed7e90f66e9ab6180542161744ae12271a1b369b1a5909658768011bb9b3d1fed45d6f8cc6b8d9aeac9f232f5b4a03e9f289f2b9c51565dbffbb5ebadc72098b7418b0e3664841b15b9bc7985dbcba9ab2e4c7eaaa21104d5b2dd8ec27e63e3a48420a1b13ee1bb6576a2a4b09bbb547feb42c35c59b77faa5a907f6ea8419d84a03cec17da37e560e11da3b⟩,
  ⟨307,88,0x348e2f17f215b9d410f2ac9920290c9eb8fb11a7720e286cf6bfb66cab0f7d46257b0170b8ed3⟩,
  ⟨881,176,0x1b3d2f9823bf1e41356a3ef95eb58159289de2207ab7ba19dba73cde50599b4862425e8ab0207111ab376cba2e301e0b8e7b61e96e82ceb5cd05da5e1b79c741e031d174dbb3562238103545e909184b666829ecf3976e6177b578111ee4526a06b5ea7df15ab209e3f71067d2f37⟩]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem stage55440 : validStage 5040 11 base5040 base55440 filters55440=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem base_sieve {i j : ℕ} {m : ℤ} (hp : i%2≠j%2) (eq : m^2=L i-L j) : (i%55440,j%55440)∈base55440 := by
  have h1 : (i%1,j%1)∈base1 := by simp [base1]; omega
  have h12 := stage_sound (by decide) (by decide) h1 stage12 hp eq
  have h24 := stage_sound (by decide) (by decide) h12 stage24 hp eq
  have h48 := stage_sound (by decide) (by decide) h24 stage48 hp eq
  have h144 := stage_sound (by decide) (by decide) h48 stage144 hp eq
  have h720 := stage_sound (by decide) (by decide) h144 stage720 hp eq
  have h5040 := stage_sound (by decide) (by decide) h720 stage5040 hp eq
  have h55440 := stage_sound (by decide) (by decide) h5040 stage55440 hp eq
  exact h55440
end LucasDescent

namespace LucasDescent
open OMA.S_oeis_a221471 OMA.A221471

abbrev F (n : ℕ) : ℤ := Nat.fib n

def score (c f : ℤ) (n : ℕ) : ℤ := c*L n+5*f*F n

structure Anchor where
  pos : ℕ
  neg : ℕ
  luc : ℤ
  fib : ℤ
deriving DecidableEq

def Anchor.valid (s : Anchor) : Bool :=
  decide (2*L s.pos=score s.luc s.fib s.neg ∧
    2*L (s.pos+1)=score s.luc s.fib (s.neg+1))

theorem score_add_two (c f : ℤ) (n : ℕ) :
    score c f (n+2)=score c f (n+1)+score c f n := by
  simp only [score,F,Nat.fib_add_two,Int.natCast_add]
  rw [show L (n+2)=L (n+1)+L n by rfl]
  ring

theorem Anchor.shift {s : Anchor} (hv : s.valid=true) (n : ℕ) :
    2*L (s.pos+n)=score s.luc s.fib (s.neg+n) := by
  have h := of_decide_eq_true hv
  induction n using Nat.twoStepInduction with
  | zero => exact h.1
  | one => exact h.2
  | more n h0 h1 =>
    rw [show s.pos+(n+2)=(s.pos+n)+2 by omega,
      show s.neg+(n+2)=(s.neg+n)+2 by omega,score_add_two,L,mul_add,h0]
    simpa only [Nat.add_assoc] using congrArg (fun x : ℤ => x + score s.luc s.fib (s.neg+n)) h1

theorem score_shift (c f : ℤ) {w D : ℕ} (hw : Even w) (hd : (D:ℤ)∣L w) (n k : ℕ) :
    score c f (n+2*w*k) ≡ (-1:ℤ)^k * score c f n [ZMOD (D:ℤ)] := by
  have step (a : ℕ) : score c f (a+2*w) ≡ -score c f a [ZMOD (D:ℤ)] := by
    have hl := lucas_trace a w
    have hf := fib_trace a w
    rw [hw.neg_one_pow,one_mul] at hl hf
    have hs : score c f (a+2*w) = L w * score c f (a+w)-score c f a := by
      unfold score F
      linear_combination c*hl+5*f*hf
    rw [hs]
    have hz : L w ≡ 0 [ZMOD (D:ℤ)] := Int.modEq_zero_iff_dvd.mpr hd
    simpa using (hz.mul_right (score c f (a+w))).sub (Int.ModEq.refl (n:=(D:ℤ)) (score c f a))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+2*w*(k+1)=(n+2*w*k)+2*w by ring,pow_succ]
    convert (step (n+2*w*k)).trans ih.neg using 1; ring

def phaseA (c : ℤ) (k : ℕ) : ℤ :=
  if k%4=0 then c else if k%4=2 then -c else 0

def phaseB (f : ℤ) (k : ℕ) : ℤ :=
  if k%4=1 then f else if k%4=3 then -f else 0

def paritySign (k : ℕ) : ℤ := if k%2=0 then 1 else -1

theorem minus_one_pow (k : ℕ) : (-1:ℤ)^k=paritySign k := by
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow]; simp [paritySign,Nat.even_iff.mp h]
  · rw [h.neg_one_pow]; simp [paritySign,Nat.odd_iff.mp h]

theorem phase_two (c f : ℤ) {t D : ℕ} (ht : Even t) (hd : (D:ℤ)∣L t) (k : ℕ) :
    score c f (2*t*k) ≡ 2*(paritySign k*c) [ZMOD (D:ℤ)] := by
  have h := score_shift c f ht hd 0 k
  have h₀ : score c f 0=2*c := by simp [score,F,L]; ring
  rw [zero_add,h₀,minus_one_pow] at h
  convert h using 1; ring

theorem phase_four (c f : ℤ) {t D : ℕ} (hd : (D:ℤ)∣L (2*t)) (k : ℕ) :
    score c f (2*t*k) ≡ 2*phaseA c k + 5*L t*F t*phaseB f k [ZMOD (D:ℤ)] := by
  let g := 2*t
  have hg : Even g := ⟨t,by dsimp [g]; omega⟩
  have z : L g ≡ 0 [ZMOD (D:ℤ)] := Int.modEq_zero_iff_dvd.mpr hd
  have h₀ : score c f 0=2*c := by simp [score,F,L]; ring
  have h₁ : score c f g ≡ 5*L t*F t*f [ZMOD (D:ℤ)] := by
    have h := (z.mul_left c).add (Int.ModEq.refl (n:=(D:ℤ)) (5*f*F g))
    change c*L g+5*f*F g ≡ _ [ZMOD (D:ℤ)]
    convert h using 1
    dsimp [g,F]; rw [fib_lucas_double]; ring
  have per := score_shift c f hg hd (g*(k%4)) (2*(k/4))
  rw [show g*(k%4)+2*g*(2*(k/4))=g*k by
    have h := Nat.mod_add_div k 4
    calc
      _=g*(k%4+4*(k/4)) := by ring
      _=g*k := by rw [h], minus_one_pow] at per
  simp [paritySign] at per
  apply per.trans
  unfold phaseA phaseB
  have hr := Nat.mod_lt k (by decide : 0<4)
  generalize k%4=r at hr ⊢
  interval_cases r
  · simp [h₀]
  · simpa using h₁
  · have h := score_shift c f hg hd 0 1
    simpa [h₀,mul_comm g 2] using h
  · have h := score_shift c f hg hd g 1
    have E : g+2*g=g*3 := by ring
    simp only [mul_one,pow_one,neg_one_mul,E] at h
    simpa using h.trans h₁.neg

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym

/- Evaluation and its proof are adapted from Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol.
Copyright (c) 2022 Michael Stoll. Released under the Apache 2.0 license.
Authors: Michael Stoll, Thomas Zhu, Mario Carneiro. -/

def evalJAux (a b : ℕ) (flip : Bool) (ha0 : a > 0) : ℤ :=
  if ha4 : a % 4 = 0 then
    evalJAux (a / 4) b flip
      (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha4)) (by decide))
  else if ha2 : a % 2 = 0 then
    evalJAux (a / 2) b (xor (b % 8 = 3 ∨ b % 8 = 5) flip)
      (Nat.div_pos (Nat.le_of_dvd ha0 (Nat.dvd_of_mod_eq_zero ha2)) (by decide))
  else if ha1 : a = 1 then
    if flip then -1 else 1
  else if hba : b % a = 0 then
    0
  else
    evalJAux (b % a) a (xor (a % 4 = 3 ∧ b % 4 = 3) flip) (Nat.pos_of_ne_zero hba)
termination_by a
decreasing_by
  · exact a.div_lt_self ha0 (by decide)
  · exact a.div_lt_self ha0 (by decide)
  · exact b.mod_lt ha0

private theorem evalJAux.eq_jacobiSym {a b : ℕ} {flip : Bool} {ha0 : a > 0}
    (hb2 : b % 2 = 1) (hb1 : b > 1) :
    evalJAux a b flip ha0 = if flip then -J(a | b) else J(a | b) := by
  induction a using Nat.strongRecOn generalizing b flip with | ind a IH =>
  unfold evalJAux
  split <;> rename_i ha4
  · rw [IH (a / 4) (a.div_lt_self ha0 (by decide)) hb2 hb1]
    simp only [Int.natCast_ediv, Nat.cast_ofNat, div_four_left (a := a) (mod_cast ha4) hb2]
  split <;> rename_i ha2
  · rw [IH (a / 2) (a.div_lt_self ha0 (by decide)) hb2 hb1]
    simp only [Int.natCast_ediv, Nat.cast_ofNat, ← even_odd (a := a) (mod_cast ha2) hb2]
    by_cases h : b % 8 = 3 ∨ b % 8 = 5 <;> simp [h]; cases flip <;> simp
  split <;> rename_i ha1
  · subst ha1; simp
  split <;> rename_i hba
  · suffices J(a | b) = 0 by simp [this]
    refine eq_zero_iff.mpr ⟨fun h ↦ absurd (h ▸ hb1) (by decide), ?_⟩
    rwa [Int.gcd_natCast_natCast, Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hba)]
  rw [IH (b % a) (b.mod_lt ha0) (Nat.mod_two_ne_zero.mp ha2) (lt_of_le_of_ne ha0 (Ne.symm ha1))]
  simp only [Int.natCast_mod, ← mod_left]
  rw [← quadratic_reciprocity_if (Nat.mod_two_ne_zero.mp ha2) hb2]
  by_cases h : a % 4 = 3 ∧ b % 4 = 3 <;> simp [h]; cases flip <;> simp

/-- Computes `J(a | b)` by reducing `b` to odd by repeated division and then using
`evalJAux`. -/
def evalJ (a : ℤ) (b : ℕ) : ℤ :=
  if hb0 : b = 0 then
    1
  else if _ : b % 2 = 0 then
    if a % 2 = 0 then
      0
    else
      have : b / 2 < b := b.div_lt_self (Nat.pos_of_ne_zero hb0) one_lt_two
      evalJ a (b / 2)
  else if b = 1 then
    1
  else if hab : a % b = 0 then
    0
  else
    evalJAux (a % b).natAbs b false (Int.natAbs_pos.mpr hab)

theorem evalJ.eq : jacobiSym = evalJ := by
  ext a b
  induction b using Nat.strongRecOn with | ind b IH =>
  unfold evalJ
  split_ifs with hb0 hb2 ha2 hb1 hab
  · rw [hb0, zero_right]
  · refine eq_zero_iff.mpr ⟨hb0, ne_of_gt ?_⟩
    refine Nat.le_of_dvd (Int.gcd_pos_iff.mpr (mod_cast .inr hb0)) ?_
    refine Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero ha2)) ?_
    exact Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero (mod_cast hb2))
  · dsimp only
    rw [← IH (b / 2) (b.div_lt_self (Nat.pos_of_ne_zero hb0) one_lt_two)]
    obtain ⟨b, rfl⟩ := Nat.dvd_of_mod_eq_zero hb2
    rw [mul_right' a (by decide) fun h ↦ hb0 (mul_eq_zero_of_right 2 h),
      b.mul_div_cancel_left (by decide), mod_left a 2, Nat.cast_ofNat,
      Int.emod_two_ne_zero.mp ha2, one_left, one_mul]
  · rw [hb1, one_right]
  · rw [mod_left, hab, zero_left (lt_of_le_of_ne (Nat.pos_of_ne_zero hb0) (Ne.symm hb1))]
  · rw [evalJAux.eq_jacobiSym, if_neg Bool.false_ne_true, mod_left a b,
      Int.natAbs_of_nonneg (a.emod_nonneg (mod_cast hb0))]
    · exact Nat.mod_two_ne_zero.mp hb2
    · exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hb0) (Ne.symm hb1)


/-- Reduce the denominator at the full period of the fixed quadratic character. -/
def atResidue (a : ℤ) (r : ℕ) : ℤ := evalJ a (r % (4*a.natAbs))

theorem residue_eq (a : ℤ) {n r : ℕ} (ho : Odd n)
    (con : n % (4*a.natAbs) = r % (4*a.natAbs)) :
    J(a | n) = atResidue a r := by
  rw [mod_right a ho,con,atResidue,←evalJ.eq]

def qrValue (sg : ℤ) (v dr wr : ℕ) (c s : ℤ) : ℤ :=
  atResidue sg dr * (atResidue 2 dr)^v *
      (if wr%4=3 ∧ dr%4=3 then -1 else 1) * atResidue c wr * atResidue s wr

theorem qr_value {x sg c s : ℤ} {v d w dr wr : ℕ}
    (hd : Odd d) (hw : Odd w) (factorization : x=sg*2^v*(w:ℤ))
    (hs : c*(d:ℤ) ≡ s [ZMOD (w:ℤ)])
    (cd : J(sg | d) = atResidue sg dr) (td : J(2 | d) = atResidue 2 dr)
    (cw : J(c | w) = atResidue c wr) (sw : J(s | w) = atResidue s wr)
    (cn : atResidue c wr ≠ 0)
    (d4 : d%4=dr%4) (w4 : w%4=wr%4) :
    J(x | d)=qrValue sg v dr wr c s := by
  have s1 := jacobiSym.mod_left' hs
  rw [jacobiSym.mul_left] at s1
  have gcd : c.gcd w = 1 := by
    by_contra h
    exact cn (cw.symm.trans (jacobiSym.eq_zero_iff.mpr ⟨by have := Nat.odd_iff.mp hw; omega,h⟩))
  have si := jacobiSym.sq_one gcd
  have small : J((d:ℤ) | w) = atResidue c wr * atResidue s wr := by
    rw [←cw,←sw,←s1,←mul_assoc,←sq,si,one_mul]
  have recipro := (jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hw) (Nat.odd_iff.mp hd)).symm
  rw [factorization,jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,cd,td,recipro,small,w4,d4]
  unfold qrValue
  split <;> ring

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

structure UV where
  l : ℤ
  f : ℤ
deriving DecidableEq

def state (M u : ℕ) : ℕ → UV
  | 0 => ⟨quickL (8*u) % M, (Nat.fastFib (8*u):ℤ) % M⟩
  | n+1 =>
    let x := state M u n
    ⟨(x.l*x.l-2)%M,(x.l*x.f)%M⟩

def index (u n : ℕ) : ℕ := 2^n*(8*u)

theorem index_even (u n : ℕ) : Even (index u n) := by
  exact ⟨2^n*(4*u), by unfold index; ring⟩

theorem state_correct (M u n : ℕ) :
    L (index u n) ≡ (state M u n).l [ZMOD (M:ℤ)] ∧
    F (index u n) ≡ (state M u n).f [ZMOD (M:ℤ)] := by
  induction n with
  | zero => simp [state,index,quickL_eq,Nat.fastFib_eq,F,Int.ModEq]
  | succ n ih =>
    rw [show index u (n+1)=2*index u n by unfold index; rw [pow_succ]; ring]
    rcases ih with ⟨hl,hf⟩
    rw [lucas_double,(index_even u n).neg_one_pow,mul_one]
    change _ ∧ (Nat.fib (2*index u n):ℤ) ≡ _ [ZMOD (M:ℤ)]
    rw [fib_lucas_double]
    constructor
    · simpa only [state,sq,Int.ModEq,Int.emod_emod] using (hl.mul hl).sub (Int.ModEq.refl (n:=(M:ℤ)) 2)
    · simpa only [state,F,Int.ModEq,Int.emod_emod] using hl.mul hf

def splitTwos : ℕ → ℕ → ℕ × ℕ
  | 0,r => (0,r)
  | k+1,r => if r%2=1 then (0,r) else
    let (v,w) := splitTwos k (r/2)
    (v+1,w)

/-- Evaluate the character of a signed linear expression by quadratic reciprocity. -/
def localVal (M : ℕ) (sg r : ℤ) (dr : ℕ) (c s : ℤ) : Option ℤ :=
  let z := ((sg*r) % M).toNat
  let vw := splitTwos 10 z
  let t := 2^vw.1
  let block := M/t
  if z=t*vw.2 ∧ M=t*block ∧ vw.2%2=1 ∧ 4∣block ∧
      4*c.natAbs∣block ∧ 4*s.natAbs∣block ∧ atResidue c vw.2≠0
  then some (qrValue sg vw.1 dr vw.2 c s) else none

theorem right_from_eight {a : ℤ} {d dr : ℕ} (hd : Odd d)
    (p : 4*a.natAbs∣8) (he : d%8=dr%8) : J(a|d)=atResidue a dr := by
  apply residue_eq a hd
  rw [←Nat.mod_mod_of_dvd d p,he,Nat.mod_mod_of_dvd _ p]

theorem localVal_sound {M d dr z : ℕ} {x sg r c s out : ℤ}
    (sgn : sg=1 ∨ sg= -1) (factor : x=sg*(z:ℤ))
    (hx : x ≡ r [ZMOD (M:ℤ)]) (hd : Odd d) (hd8 : d%8=dr%8)
    (rel : c*(d:ℤ) ≡ s [ZMOD x]) (ok : localVal M sg r dr c s=some out) :
    J(x|d)=out := by
  let zr := ((sg*r) % M).toNat
  let v := (splitTwos 10 zr).1
  let w := (splitTwos 10 zr).2
  let t := 2^v
  let B := M/t
  change (if zr=t*w ∧ M=t*B ∧ w%2=1 ∧ 4∣B ∧ 4*c.natAbs∣B ∧ 4*s.natAbs∣B ∧ atResidue c w≠0
    then some (qrValue sg v dr w c s) else none) = some out at ok
  split at ok <;> rename_i checks
  · obtain ⟨hzr,hm,hw,h4,hc,hs,hn⟩ := checks
    obtain rfl := Option.some.inj ok
    have signx : sg*x=(z:ℤ) := by rw [factor]; rcases sgn with rfl|rfl <;> ring
    have hz := hx.mul_left sg
    rw [signx] at hz
    have post : z%M = zr := by
      change (z:ℤ) % (M:ℤ) = (sg*r) % (M:ℤ) at hz
      simpa only [zr,← Int.natCast_emod,Int.toNat_natCast] using congrArg Int.toNat hz
    let W := w + B*(z/M)
    have hz' : z=t*W := by
      calc
        z = z%M+M*(z/M) := (Nat.mod_add_div z M).symm
        _ = t*w+(t*B)*(z/M) := by rw [post,hzr]; nth_rw 1 [hm]
        _ = t*W := by dsimp [W]; ring
    have re {a : ℕ} (ha : a∣B) : W%a=w%a := by
      change (w+B*(z/M))%a=w%a
      obtain ⟨y,hy⟩ := ha
      rw [hy,Nat.mul_assoc,Nat.add_mul_mod_self_left]
    have h2 := re (dvd_trans (by decide : 2∣4) h4)
    have hW : Odd W := Nat.odd_iff.mpr (h2.trans hw)
    have xf : x=sg*2^v*(W:ℤ) := by
      calc
        x = sg*((t*W:ℕ):ℤ) := by rw [←hz',factor]
        _ = _ := by dsimp [t]; ring
    have dw : (W:ℤ) ∣ x := by rw [xf]; exact dvd_mul_left _ _
    apply qr_value hd hW xf (Int.ModEq.of_dvd dw rel)
    · apply right_from_eight hd _ hd8
      rcases sgn with rfl|rfl <;> decide
    · exact right_from_eight hd (by decide) hd8
    · exact residue_eq c hW (re hc)
    · exact residue_eq s hW (re hs)
    · exact hn
    · rw [←Nat.mod_mod_of_dvd d (by decide : 4∣8),hd8,Nat.mod_mod_of_dvd _ (by decide : 4∣8)]
    · exact re h4
  · contradiction

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

structure DenView where
  e : ℕ
  dr : ℕ
  block : ℕ
deriving DecidableEq

def denominator (M : ℕ) (r : ℤ) : DenView :=
  let z := (r%M).toNat
  let e := if z%2=0 then 2 else 1
  ⟨e,z/e,M/e⟩

def DenView.valid (b : DenView) (M : ℕ) (r : ℤ) : Bool :=
  decide ((b.e=1 ∨ b.e=2) ∧ (r%M).toNat=b.e*b.dr ∧
    M=b.e*b.block ∧ b.dr%2=1 ∧ 8∣b.block)

theorem DenView.exists_actual {b : DenView} {M : ℕ} {x r : ℤ}
    (hn : 0≤x) (hx : x ≡ r [ZMOD (M:ℤ)]) (ok : b.valid M r=true) :
    ∃ d : ℕ, x=(b.e:ℤ)*d ∧ Odd d ∧
      ∀ k:ℕ, k∣b.block → d%k=b.dr%k := by
  obtain ⟨_,hz,hm,hw,h8⟩ := of_decide_eq_true ok
  let a := x.toNat
  have ha : (a:ℤ)=x := Int.toNat_of_nonneg hn
  have hr : a%M=b.e*b.dr := by
    rw [←hz]
    have hh : (a:ℤ)%(M:ℤ)=r%(M:ℤ) := by rw [ha]; exact hx
    simpa only [←Int.natCast_emod,Int.toNat_natCast] using congrArg Int.toNat hh
  let d := b.dr+b.block*(a/M)
  have h : a=b.e*d := by
    calc
      _ = a%M+M*(a/M) := (Nat.mod_add_div a M).symm
      _ = b.e*b.dr+(b.e*b.block)*(a/M) := by rw [hr]; nth_rw 1 [hm]
      _ = _ := by dsimp [d]; ring
  have divs {k : ℕ} (hdiv : k∣b.block) : d%k=b.dr%k := by
    obtain ⟨y,he⟩ := hdiv
    simp only [d,he,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  refine ⟨d,?_,Nat.odd_iff.mpr ((divs (dvd_trans (by decide : 2∣8) h8)).trans hw),fun _ hh => divs hh⟩
  rw [←ha]; exact_mod_cast h

theorem cancel_double {d : ℕ} (ho : Odd d) {x y : ℤ}
    (h : 2*x ≡ 2*y [ZMOD (d:ℤ)]) : x ≡ y [ZMOD (d:ℤ)] := by
  have g : (d:ℤ).gcd 2=1 := by
    change d.gcd 2=1
    exact (Nat.coprime_two_left.mpr ho).symm
  have hh := Int.ModEq.cancel_left_div_gcd (show (0:ℤ)<d by have := Nat.odd_iff.mp ho; omega) h
  simpa only [g,Nat.cast_one,Int.ediv_one] using hh

theorem no_negative_square {m theta : ℤ} {d : ℕ} (h : m^2 ≡ theta [ZMOD (d:ℤ)])
    (neg : J(theta|d)= -1) : False := by
  have eq := jacobiSym.mod_left' h
  rw [jacobiSym.pow_left,neg] at eq
  nlinarith only [eq,sq_nonneg J(m|d)]

theorem two_nonnegative_bounds {U V : ℤ} (p : U^2-5*V^2=4) (hu : 0<U) (hv : 21≤V) :
    0≤U-2*V ∧ 0≤9*V-4*U := by
  constructor
  · by_contra! h
    have hh := sq_le_sq' (show -(2*V)≤U by omega) (show U≤2*V by omega)
    nlinarith only [hh,p,sq_nonneg V]
  · by_contra! h
    have hh := sq_le_sq' (show -(4*U)≤9*V by omega) (show 9*V≤4*U by omega)
    nlinarith only [hh,p,mul_nonneg (show 0≤V-21 by omega) (show 0≤V+21 by omega)]

def coefficientSign (A B : ℤ) : ℤ :=
  if A-2*B < 0 ∨ 4*A-9*B < 0 then -1 else 1

theorem sign_valid {U V A B sg : ℤ} (lo : 0≤U-2*V) (hi : 0≤9*V-4*U)
    (l : 0 ≤ sg * (A-2*B)) (r : 0 ≤ sg * (4*A-9*B)) : 0 ≤ sg * (A*V-B*U) := by
  nlinarith only [mul_nonneg l hi,mul_nonneg r lo]

theorem fib_character_even {d n : ℕ} (hd : Odd d) (ds : d%8=1) (hn : 0<n)
    (even : Even n) (rel : 2*(d:ℤ)=5*(n:ℤ)^2+2) : J((n:ℤ)|d)=1 := by
  obtain ⟨v,w,hw,fac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
  have two : J(2|d)=1 := by
    rw [jacobiSym.mod_right 2 hd]
    change J(2|d%8)=1
    rw [ds,jacobiSym.one_right]
  have hmod : (d:ℤ) ≡ 1 [ZMOD (w:ℤ)] := by
    obtain ⟨k,hk⟩ := even
    have hk' : (n:ℤ)=2*(k:ℤ) := by exact_mod_cast (show n=2*k by omega)
    have hf : (n:ℤ)=(2:ℤ)^v*(w:ℤ) := by exact_mod_cast fac
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-5*(k:ℤ)*2^v,?_⟩
    nlinarith only [rel,show (n:ℤ)^2=(2*(k:ℤ))*((2:ℤ)^v*(w:ℤ)) by rw [←hk',←hf,sq]]
  have recip := jacobiSym.quadratic_reciprocity_one_mod_four' hw (by omega : d%4=1)
  rw [jacobiSym.mod_left' hmod,jacobiSym.one_left] at recip
  rw [fac, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.pow_left,two,one_pow,recip,mul_one]

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

def checkTwo (M : ℕ) (c : ℤ) (z : UV) : Bool :=
  let b := denominator M z.l
  b.valid M z.l && decide (4*c.natAbs ∣ b.block ∧ atResidue c b.dr = -1)

theorem checkTwo_sound {M : ℕ} {c U : ℤ} {z : UV} (hu : 0≤U)
    (hl : U ≡ z.l [ZMOD (M:ℤ)]) (ok : checkTwo M c z=true) :
    ∃ d : ℕ, (d:ℤ)∣U ∧ Odd d ∧ J(c|d)= -1 := by
  let b := denominator M z.l
  change (b.valid M z.l && decide _) =true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨vb,hc,neg⟩
  obtain ⟨d,eq,ho,hmod⟩ := DenView.exists_actual hu hl vb
  exact ⟨d,eq ▸ dvd_mul_left _ _,ho,(residue_eq c ho (hmod _ hc)).trans neg⟩

def valV (M : ℕ) (z : UV) (b : DenView) : Option ℤ :=
  if b.e=1 then localVal M 1 z.f b.dr 1 2 else
  if z.f%2=0 ∧ b.dr%8=1 then some 1 else none

def checkFour (M : ℕ) (A B : ℤ) (z : UV) : Bool :=
  let r := z.l*z.l-2
  let b := denominator M r
  let sg := coefficientSign A B
  let c := (b.e:ℤ)*(A*A-5*B*B)
  let s := 2*(A*A+5*B*B)
  b.valid M r && decide (0 ≤ sg * (A-2*B) ∧ 0 ≤ sg * (4*A-9*B)) &&
    match localVal M sg (A*z.f-B*z.l) b.dr c s, valV M z b with
    | some x, some y => decide (x*y= -1)
    | _,_ => false

theorem checkFour_sound {M n : ℕ} {A B U : ℤ} {z : UV} (hu : 0<U) (hn : 21≤n)
    (pell : U^2-5*(n:ℤ)^2=4)
    (hl : U ≡ z.l [ZMOD (M:ℤ)]) (hf : (n:ℤ) ≡ z.f [ZMOD (M:ℤ)])
    (ok : checkFour M A B z=true) :
    ∃ d : ℕ, (d:ℤ)∣U^2-2 ∧ Odd d ∧ J(A*(n:ℤ)-B*U|d)*J((n:ℤ)|d)= -1 := by
  let r := z.l*z.l-2
  let b := denominator M r
  let sg := coefficientSign A B
  let c := (b.e:ℤ)*(A*A-5*B*B)
  let s := 2*(A*A+5*B*B)
  let K := A*(n:ℤ)-B*U
  change (b.valid M r && decide (0 ≤ sg * (A-2*B) ∧ 0 ≤ sg * (4*A-9*B)) && _) =true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with ⟨⟨vb,ls,rs⟩,vals⟩
  have hR : U^2-2 ≡ r [ZMOD (M:ℤ)] := by simpa only [r,sq] using (hl.mul hl).sub (Int.ModEq.refl (n:=(M:ℤ)) 2)
  have up : 0≤U^2-2 := by nlinarith only [pell,sq_nonneg (n:ℤ)]
  obtain ⟨d,he,hd,mods⟩ := DenView.exists_actual up hR vb
  obtain ⟨et,_,hm,_,h8⟩ := of_decide_eq_true vb
  have md8 := mods 8 h8
  have dm : 2 ∣ M := hm ▸ dvd_mul_of_dvd_right (dvd_trans (by decide : 2∣8) h8) b.e
  have relV : (b.e:ℤ)*d=5*(n:ℤ)^2+2 := by linarith only [he,pell]
  have relK : c*(d:ℤ) ≡ s [ZMOD K] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-5*(A*(n:ℤ)+B*U),?_⟩
    dsimp [c,s,K]
    linear_combination (A*A-5*B*B)*he - A*A*pell
  have ⟨lob,hib⟩ := two_nonnegative_bounds pell hu (by exact_mod_cast hn)
  have sign : sg=1 ∨ sg= -1 := by dsimp [sg,coefficientSign]; split <;> simp
  have nonneg := sign_valid lob hib ls rs
  have fk : K=sg*((sg*K).toNat:ℤ) := by
    rw [Int.toNat_of_nonneg nonneg]; rcases sign with h|h <;> rw [h] <;> ring
  have kmod : K ≡ A*z.f-B*z.l [ZMOD (M:ℤ)] := (hf.mul_left A).sub (hl.mul_left B)
  cases ck : localVal M sg (A*z.f-B*z.l) b.dr c s with
  | none => change (match localVal M sg (A*z.f-B*z.l) b.dr c s, valV M z b with
                    | some x,some y => decide (x*y= -1) | _,_ => false)=true at vals
            simp [ck] at vals
  | some x =>
    have hx := localVal_sound sign fk kmod hd md8 relK ck
    cases cv : valV M z b with
    | none =>
      change (match localVal M sg (A*z.f-B*z.l) b.dr c s, valV M z b with
              | some x,some y => decide (x*y= -1) | _,_ => false)=true at vals
      simp [ck,cv] at vals
    | some y =>
      have hy : J((n:ℤ)|d)=y := by
        unfold valV at cv
        split at cv <;> rename_i em
        · rw [em,Nat.cast_one,one_mul] at relV
          have vrel : (1:ℤ)*d ≡ 2 [ZMOD (n:ℤ)] := by
            rw [one_mul,relV]; apply Int.modEq_iff_dvd.mpr
            exact ⟨-5*(n:ℤ), by ring⟩
          exact localVal_sound (Or.inl rfl) (one_mul _).symm hf hd md8 vrel cv
        · split at cv <;> rename_i evenish
          · obtain rfl := Option.some.inj cv
            have e2 : b.e=2 := et.resolve_left em
            rw [e2] at relV
            have z2 := Int.ModEq.of_dvd (by exact_mod_cast dm : (2:ℤ)∣(M:ℤ)) hf
            have even : Even n := by
              apply Nat.even_iff.mpr
              change (n:ℤ)%2=z.f%2 at z2
              have h2 : (n:ℤ)%2=0 := Eq.trans z2 evenish.1
              omega
            exact fib_character_even hd (md8.trans evenish.2) (by omega) even relV
          · contradiction
      refine ⟨d,he ▸ dvd_mul_left _ _,hd,?_⟩
      change J(K|d)*J((n:ℤ)|d)= -1
      rw [hx,hy]
      change (match localVal M sg (A*z.f-B*z.l) b.dr c s, valV M z b with
              | some x,some y => decide (x*y= -1) | _,_ => false)=true at vals
      simpa [ck,cv] using vals

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

def eighthHigh (k : ℕ) : Bool := decide (k%8=1 ∨ k%8=5)
def eighthSign (k : ℕ) : ℤ := if k%8=1 ∨ k%8=3 then -1 else 1
def eighthIndex (k t : ℕ) : ℕ := if eighthHigh k then 2*t+1 else 2*t-1

theorem lucas_plus (n : ℕ) : 2*L (n+1)=L n+5*F n := by
  have h := Anchor.shift (s:=⟨1,0,1,1⟩) (by decide) n
  simpa [score,Nat.add_comm 1] using h

theorem lucas_minus (n : ℕ) (hn : 0<n) : 2*L (n-1)=5*F n-L n := by
  have h := Anchor.shift (s:=⟨0,1,-1,1⟩) (by decide) (n-1)
  change 2*L (0+(n-1)) = -1*L (1+(n-1))+5*1*F (1+(n-1)) at h
  rw [zero_add,show 1+(n-1)=n by omega] at h
  linarith only [h]

theorem quad_trace {t : ℕ} (ht : Even t) : L (4*t)=(L t^2-2)^2-2 := by
  rw [show 4*t=2*(2*t) by ring,lucas_double,lucas_double,
    (show Even (2*t) from ⟨t,by omega⟩).neg_one_pow,ht.neg_one_pow]
  ring

theorem neighbors {t : ℕ} (ht : 0<t) :
    L (4*t)-3=L (2*t-1)*L (2*t+1) := by
  have h := lucas_trace 2 (2*t-1)
  have od : Odd (2*t-1) := ⟨t-1,by omega⟩
  rw [show 2+2*(2*t-1)=4*t by omega,show 2+(2*t-1)=2*t+1 by omega,od.neg_one_pow,
    show L 2=3 by decide] at h
  linarith only [h]

def checkEight (M k : ℕ) (z : UV) : Bool :=
  let w := z.l*z.l-2
  let rr := w*w-2
  let b := denominator M rr
  let raw := 5*z.l*z.f + (if eighthHigh k then w else -w)
  b.valid M rr && decide (raw=2*(raw/2)) &&
    match localVal M 1 (raw/2) b.dr b.e 3 with
    | some y => decide (atResidue (eighthSign k) b.dr*y= -1)
    | none => false

theorem checkEight_sound {M k t : ℕ} {z : UV} (ht : Even t) (hp : 0<t)
    (hl : L t ≡ z.l [ZMOD (2*(M:ℤ))]) (hf : F t ≡ z.f [ZMOD (2*(M:ℤ))])
    (ok : checkEight M k z=true) :
    ∃ d : ℕ, (d:ℤ)∣L (4*t) ∧ Odd d ∧ J(eighthSign k*L (eighthIndex k t)|d) = -1 := by
  let w := z.l*z.l-2
  let rr := w*w-2
  let b := denominator M rr
  let raw := 5*z.l*z.f+(if eighthHigh k then w else -w)
  let W := L (eighthIndex k t)
  change ((b.valid M rr && decide (raw=2*(raw/2))) && _) =true at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨vb,ev⟩,vr⟩ := ok
  have hW : L (2*t) ≡ w [ZMOD (2*(M:ℤ))] := by
    rw [lucas_double,ht.neg_one_pow,mul_one]
    simpa only [sq,w] using (hl.mul hl).sub (Int.ModEq.refl (n:=2*(M:ℤ)) 2)
  have hR : L (4*t) ≡ rr [ZMOD (M:ℤ)] := by
    have h := (hW.mul hW).sub (Int.ModEq.refl (n:=2*(M:ℤ)) 2)
    rw [show 4*t=2*(2*t) by ring,lucas_double,(show Even (2*t) from ⟨t,by omega⟩).neg_one_pow,mul_one,sq]
    exact Int.ModEq.of_dvd (dvd_mul_left _ _) h
  obtain ⟨d,he,hd,mods⟩ := DenView.exists_actual (lucas_pos _).le hR vb
  obtain ⟨_,_,_,_,h8⟩ := of_decide_eq_true vb
  have hd8 := mods 8 h8
  have fn : F (2*t) ≡ z.l*z.f [ZMOD (2*(M:ℤ))] := by
    change (Nat.fib (2*t):ℤ) ≡ _ [ZMOD _]
    rw [fib_lucas_double]; exact hl.mul hf
  have h2 : 2*W ≡ raw [ZMOD (2*(M:ℤ))] := by
    dsimp [W,eighthIndex,raw]
    split
    · rw [lucas_plus]
      convert hW.add (fn.mul_left 5) using 1; ring
    · rw [lucas_minus _ (by omega)]
      convert (fn.mul_left 5).sub hW using 1; ring
  have wr : W ≡ raw/2 [ZMOD (M:ℤ)] := Int.ModEq.mul_left_cancel' (by decide : (2:ℤ)≠0) (ev ▸ h2)
  have rel : (b.e:ℤ)*d ≡ 3 [ZMOD W] := by
    rw [←he]
    apply Int.modEq_iff_dvd.mpr
    have h := neighbors hp
    dsimp [W,eighthIndex]
    split
    · exact ⟨-L (2*t-1), by linarith only [h]⟩
    · exact ⟨-L (2*t+1), by linarith only [h]⟩
  cases cv : localVal M 1 (raw/2) b.dr b.e 3 with
  | none =>
    change (match localVal M 1 (raw/2) b.dr b.e 3 with
      | some y => decide (atResidue (eighthSign k) b.dr*y= -1) | none => false)=true at vr
    simp [cv] at vr
  | some y =>
    have fac : W=1*(W.toNat:ℤ) := by rw [one_mul,Int.toNat_of_nonneg (lucas_pos _).le]
    have sy := localVal_sound (Or.inl rfl) fac wr hd hd8 rel cv
    have ss : J(eighthSign k|d)=atResidue (eighthSign k) b.dr := by
      apply right_from_eight hd _ hd8
      unfold eighthSign; split <;> decide
    refine ⟨d,he ▸ dvd_mul_left _ _,hd,?_⟩
    change J(eighthSign k*W|d)= -1
    rw [jacobiSym.mul_left,ss,sy]
    change (match localVal M 1 (raw/2) b.dr b.e 3 with
      | some y => decide (atResidue (eighthSign k) b.dr*y= -1) | none => false)=true at vr
    simpa [cv] using vr

end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

abbrev Q : ℕ := 3465
def twist (q : ℕ) (b : ℤ) : ℤ := if q%4=1 then b else -b

inductive Row where
  | two (c : ℤ)
  | four (a b : ℤ)
  | eight (k : ℕ)
deriving DecidableEq

def Row.modulus : Row → ℕ → ℕ
  | .eight _,m => 2*m
  | _,m => m

def Row.test (row : Row) (m u : ℕ) (z : UV) : Bool :=
  match row with
  | .two c => checkTwo m c z
  | .four a b => checkFour m a (twist (Q/u) b) z
  | .eight k => checkEight m (k*(Q/u)) z

def Row.claim (row : Row) (u n d : ℕ) : Prop :=
  let t := index u n
  match row with
  | .two c => (d:ℤ)∣L t ∧ J(c|d)= -1
  | .four a b => (d:ℤ)∣L (2*t) ∧
      J(a*F t-twist (Q/u) b*L t|d)*J(F t|d)= -1
  | .eight k => (d:ℤ)∣L (4*t) ∧
      J(eighthSign (k*(Q/u))*L (eighthIndex (k*(Q/u)) t)|d)= -1

def Row.proved (row : Row) : Prop := ∀ n : ℕ,
  ∃ u d : ℕ, 0<u ∧ u∣Q ∧ (Q/u)%2=1 ∧ Odd d ∧ row.claim u n d

structure Cert where
  row : Row
  mod : ℕ
  start : ℕ
  period : ℕ
  us : List ℕ

def Cert.states (c : Cert) (n : ℕ) : List (ℕ × UV) :=
  c.us.map fun u => (u,state (c.row.modulus c.mod) u n)

def Cert.pass (c : Cert) (s : List (ℕ × UV)) : Bool :=
  s.any fun p => c.row.test c.mod p.1 p.2

def Cert.valid (c : Cert) : Bool :=
  decide (0<c.period) && c.us.all (fun u => decide (0<u ∧ u∣Q ∧ (Q/u)%2=1)) &&
    decide (c.states (c.start+c.period)=c.states c.start) &&
    (List.range (c.start+c.period)).all (fun n => c.pass (c.states n))

theorem Cert.next (c : Cert) (n : ℕ) : c.states (n+1) =
    (c.states n).map (fun p =>
      let M := c.row.modulus c.mod
      (p.1,⟨(p.2.l*p.2.l-2)%M,p.2.l*p.2.f%M⟩)) := by
  simp [Cert.states,List.map_map,Function.comp_def,state]

theorem repeat_forever {α : Type} (s : ℕ→α) (next : α→α) (step : ∀ n,s (n+1)=next (s n))
    {pre per : ℕ} (hp : 0<per) (cycle : s (pre+per)=s pre)
    {good : α→Prop} (initial : ∀ n, n<pre+per → good (s n)) (n : ℕ) : good (s n) := by
  have same (k : ℕ) : s ((pre+per)+k)=s (pre+k) := by
    induction k with
    | zero => simpa using cycle
    | succ k ih => simp only [←Nat.add_assoc,step,ih]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<pre+per
    · exact initial _ small
    · have h1 : (pre+per)+(n-(pre+per))=n := by omega
      have h2 : pre+(n-(pre+per))=n-per := by omega
      have eq := same (n-(pre+per))
      rw [h1,h2] at eq
      rw [eq]; exact ih _ (by omega)

theorem Cert.sound {c : Cert} (ok : c.valid=true) : c.row.proved := by
  simp only [Cert.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨per,us⟩,cycle⟩,passes⟩ := ok
  intro n
  have hn := repeat_forever c.states _ c.next per cycle
    (good:=fun s => c.pass s=true)
    (fun m hm => List.all_eq_true.mp passes m (List.mem_range.mpr hm)) n
  obtain ⟨p,hp,ht⟩ := List.any_eq_true.mp hn
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hup,dv,od⟩ := of_decide_eq_true (List.all_eq_true.mp us _ hu)
  let t := index u n
  have hpos : 8≤t := by
    dsimp [t,index]; have := Nat.one_le_two_pow (n:=n)
    nlinarith only [Nat.mul_le_mul (show 1≤2^n from this) (show 8≤8*u by omega)]
  have step := state_correct (c.row.modulus c.mod) u n
  change c.row.test c.mod u (state (c.row.modulus c.mod) u n)=true at ht
  cases hc : c.row with
  | two v =>
    rw [hc] at step ht
    obtain ⟨d,dv',hd,z⟩ := checkTwo_sound (lucas_pos t).le step.1 ht
    exact ⟨u,d,hup,dv,od,hd,dv',z⟩
  | four a b =>
    rw [hc] at step ht
    have fmin : 21≤Nat.fib t := Nat.fib_mono hpos
    have hpell := fib_lucas_pell t
    rw [(index_even u n).neg_one_pow,mul_one] at hpell
    obtain ⟨d,dv',hd,z⟩ := checkFour_sound (lucas_pos t) fmin hpell step.1 step.2 ht
    have he : L (2*t)=L t^2-2 := by rw [lucas_double,(index_even u n).neg_one_pow,mul_one]
    exact ⟨u,d,hup,dv,od,hd,he.symm ▸ dv',z⟩
  | eight k =>
    rw [hc] at step ht
    have x := step.1
    have y := step.2
    change L t ≡ _ [ZMOD ((2*c.mod:ℕ):ℤ)] at x
    change F t ≡ _ [ZMOD ((2*c.mod:ℕ):ℤ)] at y
    push_cast at x y
    obtain ⟨d,dv',hd,z⟩ := checkEight_sound (index_even u n) (show 0<t by omega) x y ht
    exact ⟨u,d,hup,dv,od,hd,dv',z⟩

end LucasDescent

namespace LucasDescent
def certificate_two_m3893 : Cert := ⟨.two (-3893),62288,0,18,[3, 7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m3893_checked : certificate_two_m3893.valid=true := by decide +kernel
def certificate_two_m3249 : Cert := ⟨.two (-3249),51984,0,18,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m3249_checked : certificate_two_m3249.valid=true := by decide +kernel
def certificate_two_m202 : Cert := ⟨.two (-202),1616,0,4,[5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m202_checked : certificate_two_m202.valid=true := by decide +kernel
def certificate_two_m196 : Cert := ⟨.two (-196),1568,1,6,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m196_checked : certificate_two_m196.valid=true := by decide +kernel
def certificate_two_m58 : Cert := ⟨.two (-58),464,0,6,[1, 3, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m58_checked : certificate_two_m58.valid=true := by decide +kernel
def certificate_two_m36 : Cert := ⟨.two (-36),288,1,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m36_checked : certificate_two_m36.valid=true := by decide +kernel
def certificate_two_m22 : Cert := ⟨.two (-22),176,0,2,[5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m22_checked : certificate_two_m22.valid=true := by decide +kernel
def certificate_two_m18 : Cert := ⟨.two (-18),144,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m18_checked : certificate_two_m18.valid=true := by decide +kernel
def certificate_two_m13 : Cert := ⟨.two (-13),208,0,6,[1, 3, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m13_checked : certificate_two_m13.valid=true := by decide +kernel
def certificate_two_m9 : Cert := ⟨.two (-9),144,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m9_checked : certificate_two_m9.valid=true := by decide +kernel
def certificate_two_m4 : Cert := ⟨.two (-4),32,1,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m4_checked : certificate_two_m4.valid=true := by decide +kernel
def certificate_two_m3 : Cert := ⟨.two (-3),48,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m3_checked : certificate_two_m3.valid=true := by decide +kernel
def certificate_two_m2 : Cert := ⟨.two (-2),16,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m2_checked : certificate_two_m2.valid=true := by decide +kernel
def certificate_two_m1 : Cert := ⟨.two (-1),16,0,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_m1_checked : certificate_two_m1.valid=true := by decide +kernel
def certificate_two_7 : Cert := ⟨.two 7,112,1,2,[1, 3]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_7_checked : certificate_two_7.valid=true := by decide +kernel
def certificate_two_13 : Cert := ⟨.two 13,208,0,2,[7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_13_checked : certificate_two_13.valid=true := by decide +kernel
def certificate_two_22 : Cert := ⟨.two 22,176,0,4,[1, 3]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_22_checked : certificate_two_22.valid=true := by decide +kernel
def certificate_two_58 : Cert := ⟨.two 58,464,0,2,[7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_58_checked : certificate_two_58.valid=true := by decide +kernel
def certificate_two_202 : Cert := ⟨.two 202,1616,0,4,[15]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_202_checked : certificate_two_202.valid=true := by decide +kernel
def certificate_two_3893 : Cert := ⟨.two 3893,62288,0,18,[1, 15]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_two_3893_checked : certificate_two_3893.valid=true := by decide +kernel
def certificate_four_m11_m3 : Cert := ⟨.four (-11) (-3),25837568,10,6,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m11_m3_checked : certificate_four_m11_m3.valid=true := by decide +kernel
def certificate_four_m11_3 : Cert := ⟨.four (-11) 3,25837568,9,6,[3, 9]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m11_3_checked : certificate_four_m11_3.valid=true := by decide +kernel
def certificate_four_m3_m2 : Cert := ⟨.four (-3) (-2),2613248,8,12,[3, 9]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m3_m2_checked : certificate_four_m3_m2.valid=true := by decide +kernel
def certificate_four_m3_m1 : Cert := ⟨.four (-3) (-1),114688,10,2,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m3_m1_checked : certificate_four_m3_m1.valid=true := by decide +kernel
def certificate_four_m3_1 : Cert := ⟨.four (-3) 1,114688,10,2,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m3_1_checked : certificate_four_m3_1.valid=true := by decide +kernel
def certificate_four_m3_2 : Cert := ⟨.four (-3) 2,2613248,8,12,[9, 15]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_m3_2_checked : certificate_four_m3_2.valid=true := by decide +kernel
def certificate_four_2_m1 : Cert := ⟨.four 2 (-1),73728,9,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_2_m1_checked : certificate_four_2_m1.valid=true := by decide +kernel
def certificate_four_2_1 : Cert := ⟨.four 2 1,73728,9,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_2_1_checked : certificate_four_2_1.valid=true := by decide +kernel
def certificate_four_3_m2 : Cert := ⟨.four 3 (-2),2613248,8,12,[9, 15]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_3_m2_checked : certificate_four_3_m2.valid=true := by decide +kernel
def certificate_four_3_m1 : Cert := ⟨.four 3 (-1),114688,10,2,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_3_m1_checked : certificate_four_3_m1.valid=true := by decide +kernel
def certificate_four_3_1 : Cert := ⟨.four 3 1,114688,10,2,[1, 5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_3_1_checked : certificate_four_3_1.valid=true := by decide +kernel
def certificate_four_3_2 : Cert := ⟨.four 3 2,2613248,8,12,[3, 9]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_3_2_checked : certificate_four_3_2.valid=true := by decide +kernel
def certificate_four_11_m3 : Cert := ⟨.four 11 (-3),25837568,10,6,[7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_11_m3_checked : certificate_four_11_m3.valid=true := by decide +kernel
def certificate_four_11_3 : Cert := ⟨.four 11 3,25837568,10,6,[7]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_four_11_3_checked : certificate_four_11_3.valid=true := by decide +kernel
def certificate_eight_1 : Cert := ⟨.eight 1,768,5,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_eight_1_checked : certificate_eight_1.valid=true := by decide +kernel
def certificate_eight_3 : Cert := ⟨.eight 3,768,5,2,[5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_eight_3_checked : certificate_eight_3.valid=true := by decide +kernel
def certificate_eight_5 : Cert := ⟨.eight 5,768,5,2,[5]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_eight_5_checked : certificate_eight_5.valid=true := by decide +kernel
def certificate_eight_7 : Cert := ⟨.eight 7,768,5,2,[1]⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem certificate_eight_7_checked : certificate_eight_7.valid=true := by decide +kernel
def knownRows : List Row := [.two (-3893),
  .two (-3249),
  .two (-202),
  .two (-196),
  .two (-58),
  .two (-36),
  .two (-22),
  .two (-18),
  .two (-13),
  .two (-9),
  .two (-4),
  .two (-3),
  .two (-2),
  .two (-1),
  .two 7,
  .two 13,
  .two 22,
  .two 58,
  .two 202,
  .two 3893,
  .four (-11) (-3),
  .four (-11) 3,
  .four (-3) (-2),
  .four (-3) (-1),
  .four (-3) 1,
  .four (-3) 2,
  .four 2 (-1),
  .four 2 1,
  .four 3 (-2),
  .four 3 (-1),
  .four 3 1,
  .four 3 2,
  .four 11 (-3),
  .four 11 3,
  .eight 1,
  .eight 3,
  .eight 5,
  .eight 7]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem knownRows_sound {r : Row} (hr : r∈knownRows) : r.proved := by
  simp only [knownRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Cert.sound certificate_two_m3893_checked
  · exact Cert.sound certificate_two_m3249_checked
  · exact Cert.sound certificate_two_m202_checked
  · exact Cert.sound certificate_two_m196_checked
  · exact Cert.sound certificate_two_m58_checked
  · exact Cert.sound certificate_two_m36_checked
  · exact Cert.sound certificate_two_m22_checked
  · exact Cert.sound certificate_two_m18_checked
  · exact Cert.sound certificate_two_m13_checked
  · exact Cert.sound certificate_two_m9_checked
  · exact Cert.sound certificate_two_m4_checked
  · exact Cert.sound certificate_two_m3_checked
  · exact Cert.sound certificate_two_m2_checked
  · exact Cert.sound certificate_two_m1_checked
  · exact Cert.sound certificate_two_7_checked
  · exact Cert.sound certificate_two_13_checked
  · exact Cert.sound certificate_two_22_checked
  · exact Cert.sound certificate_two_58_checked
  · exact Cert.sound certificate_two_202_checked
  · exact Cert.sound certificate_two_3893_checked
  · exact Cert.sound certificate_four_m11_m3_checked
  · exact Cert.sound certificate_four_m11_3_checked
  · exact Cert.sound certificate_four_m3_m2_checked
  · exact Cert.sound certificate_four_m3_m1_checked
  · exact Cert.sound certificate_four_m3_1_checked
  · exact Cert.sound certificate_four_m3_2_checked
  · exact Cert.sound certificate_four_2_m1_checked
  · exact Cert.sound certificate_four_2_1_checked
  · exact Cert.sound certificate_four_3_m2_checked
  · exact Cert.sound certificate_four_3_m1_checked
  · exact Cert.sound certificate_four_3_1_checked
  · exact Cert.sound certificate_four_3_2_checked
  · exact Cert.sound certificate_four_11_m3_checked
  · exact Cert.sound certificate_four_11_3_checked
  · exact Cert.sound certificate_eight_1_checked
  · exact Cert.sound certificate_eight_3_checked
  · exact Cert.sound certificate_eight_5_checked
  · exact Cert.sound certificate_eight_7_checked
end LucasDescent

namespace LucasDescent
open OMA.S_oeis_a221471
def signedAnchors : List (Anchor×Anchor) := [(⟨0,0,2,0⟩,⟨1,0,1,1⟩),
  (⟨2,0,3,1⟩,⟨0,1,-1,1⟩),
  (⟨3,0,4,2⟩,⟨2,0,3,1⟩),
  (⟨3,0,4,2⟩,⟨0,2,3,-1⟩),
  (⟨4,0,7,3⟩,⟨0,7,-29,13⟩),
  (⟨5,0,11,5⟩,⟨0,0,2,0⟩),
  (⟨5,0,11,5⟩,⟨4,0,7,3⟩),
  (⟨5,0,11,5⟩,⟨0,4,7,-3⟩),
  (⟨8,0,47,21⟩,⟨5,0,11,5⟩),
  (⟨11,0,199,89⟩,⟨2,0,3,1⟩),
  (⟨11,0,199,89⟩,⟨0,2,3,-1⟩),
  (⟨17,0,3571,1597⟩,⟨12,0,322,144⟩),
  (⟨17,0,3571,1597⟩,⟨0,12,322,-144⟩),
  (⟨0,8,47,-21⟩,⟨5,0,11,5⟩),
  (⟨0,4,7,-3⟩,⟨0,7,-29,13⟩),
  (⟨0,2,3,-1⟩,⟨0,1,-1,1⟩)]

def Covers (p : Anchor×Anchor) (a b : ℕ) : Prop :=
  Row.two (paritySign a*p.1.luc-paritySign b*p.2.luc) ∈ knownRows ∨
  Row.four (phaseA p.1.luc a-phaseA p.2.luc b) (phaseB p.1.fib a-phaseB p.2.fib b) ∈ knownRows ∨
  (p.1.luc=2 ∧ p.1.fib=0 ∧ p.2.luc=1 ∧ p.2.fib=1 ∧
    a%4=2 ∧ b%2=1 ∧ Row.eight b∈knownRows)

instance (p : Anchor×Anchor) (a b : ℕ) : Decidable (Covers p a b) := by
  unfold Covers; infer_instance

def anchorFacts (p : Anchor×Anchor) : Prop :=
  p.1.valid=true ∧ p.2.valid=true ∧ p.1.pos≤17 ∧
    ∀ a b : Fin 8, (a.val%2≠0 ∨ b.val%2≠0) → Covers p a.val b.val

instance (p : Anchor×Anchor) : Decidable (anchorFacts p) := by
  unfold anchorFacts; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem anchor_facts {p : Anchor×Anchor} (h : p∈signedAnchors) : anchorFacts p := by
  have checked : signedAnchors.all (fun p => decide (anchorFacts p))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked p h)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 12000000 in
theorem initial_anchor {i j : ℕ} {m : ℤ} (par : i%2≠j%2) (eq : m^2=L i-L j) :
    ∃ p ∈ signedAnchors, p.1.pos ≤ i ∧ p.2.pos ≤ j ∧
      55440 ∣ (i-p.1.pos+p.1.neg) ∧ 55440 ∣ (j-p.2.pos+p.2.neg) := by
  have h := base_sieve par eq
  simp only [base55440,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · refine ⟨(⟨0,0,2,0⟩,⟨1,0,1,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨2,0,3,1⟩,⟨0,1,-1,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨3,0,4,2⟩,⟨2,0,3,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨3,0,4,2⟩,⟨0,2,3,-1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨4,0,7,3⟩,⟨0,7,-29,13⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨5,0,11,5⟩,⟨0,0,2,0⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨5,0,11,5⟩,⟨4,0,7,3⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨5,0,11,5⟩,⟨0,4,7,-3⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨8,0,47,21⟩,⟨5,0,11,5⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨11,0,199,89⟩,⟨2,0,3,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨11,0,199,89⟩,⟨0,2,3,-1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨17,0,3571,1597⟩,⟨12,0,322,144⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨17,0,3571,1597⟩,⟨0,12,322,-144⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨0,8,47,-21⟩,⟨5,0,11,5⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨0,4,7,-3⟩,⟨0,7,-29,13⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
  · refine ⟨(⟨0,2,3,-1⟩,⟨0,1,-1,1⟩),by decide,?_,?_,?_,?_⟩
    all_goals first | exact Nat.dvd_of_mod_eq_zero (by dsimp; omega) | (dsimp; omega)
end LucasDescent

namespace LucasDescent
open NumberTheorySymbols jacobiSym OMA.S_oeis_a221471 OMA.A221471

def level (n : ℕ) : ℕ := 55440 * 2^n

theorem level_factor {u n : ℕ} (h : u∣Q) : level n=2*index u n*(Q/u) := by
  have fq : u*(Q/u)=Q := Nat.mul_div_cancel' h
  calc
    level n = 16*2^n*Q := by dsimp [level,Q]; ring
    _ = 16*2^n*(u*(Q/u)) := by rw [fq]
    _ = _ := by unfold index; ring

theorem sign_product {q : ℕ} (ho : q%2=1) (a : ℕ) :
    paritySign (a*q)=paritySign a := by simp [paritySign,Nat.mul_mod,ho]

theorem phase_product (x : ℤ) {q : ℕ} (ho : q%2=1) (a : ℕ) :
    phaseA x (a*q)=phaseA x a ∧ phaseB x (a*q)=twist q (phaseB x a) := by
  have p : q%4=1 ∨ q%4=3 := by omega
  have ha := Nat.mod_lt a (by decide : 0<4)
  unfold phaseA phaseB twist
  rw [Nat.mul_mod]
  generalize a%4=r at ha ⊢
  interval_cases r <;> rcases p with h|h <;> simp [h]

theorem twist_sub (q : ℕ) (a b : ℤ) : twist q a-twist q b=twist q (a-b) := by
  unfold twist; split <;> ring

theorem exclude_two {c f e g m : ℤ} {n a b : ℕ}
    (eq : 2*m^2 = score c f (level n*a)-score e g (level n*b))
    (hr : (Row.two (paritySign a*c-paritySign b*e)).proved) : False := by
  obtain ⟨u,d,_,div,od,hodd,dv,neg⟩ := hr n
  let t := index u n
  have ht := index_even u n
  have p := (phase_two c f ht dv (a*(Q/u))).sub (phase_two e g ht dv (b*(Q/u)))
  rw [sign_product od,sign_product od] at p
  rw [show 2*t*(a*(Q/u))=level n*a by rw [level_factor div]; dsimp [t]; ring,
      show 2*t*(b*(Q/u))=level n*b by rw [level_factor div]; dsimp [t]; ring,←eq,←mul_sub] at p
  exact no_negative_square (cancel_double hodd p) neg

theorem exclude_four {c f e g m : ℤ} {n a b : ℕ}
    (eq : 2*m^2 = score c f (level n*a)-score e g (level n*b))
    (hr : (Row.four (phaseA c a-phaseA e b) (phaseB f a-phaseB g b)).proved) : False := by
  obtain ⟨u,d,_,div,od,hodd,dv,neg⟩ := hr n
  let t := index u n
  let U := L t
  let V := F t
  let A := phaseA c a-phaseA e b
  let B := twist (Q/u) (phaseB f a-phaseB g b)
  change J(A*V-B*U|d)*J(V|d)= -1 at neg
  have pa := phase_four c f dv (a*(Q/u))
  have pb := phase_four e g dv (b*(Q/u))
  rw [(phase_product c od a).1,(phase_product f od a).2,
      show 2*t*(a*(Q/u))=level n*a by rw [level_factor div]; dsimp [t]; ring] at pa
  rw [(phase_product e od b).1,(phase_product g od b).2,
      show 2*t*(b*(Q/u))=level n*b by rw [level_factor div]; dsimp [t]; ring] at pb
  have p := pa.sub pb
  rw [←eq] at p
  have p0 : 2*m^2 ≡ 2*A+5*U*V*B [ZMOD (d:ℤ)] := by
    convert p using 1
    dsimp only [A,B,U,V,t]
    rw [←twist_sub]; ring
  have ht := index_even u n
  have pell := fib_lucas_pell t
  rw [ht.neg_one_pow,mul_one] at pell
  have hdouble := lucas_double t
  rw [ht.neg_one_pow,mul_one] at hdouble
  have hh : 5*V^2+2=L (2*t) := by dsimp [V,F]; linarith only [pell,hdouble]
  have zz : 5*V^2 ≡ -2 [ZMOD (d:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -2-5*V^2= -L (2*t) by linarith only [hh]]
    exact dvd_neg.mpr dv
  have pf := p0.mul_right V
  rw [show (2*A+5*U*V*B)*V=(2*A)*V+(5*V^2)*(U*B) by ring] at pf
  have hcon := pf.trans ((Int.ModEq.refl (n:=(d:ℤ)) ((2*A)*V)).add (zz.mul_right (U*B)))
  have con : 2*(V*m^2) ≡ 2*(A*V-B*U) [ZMOD (d:ℤ)] := by convert hcon using 1 <;> ring
  have h := jacobiSym.mod_left' (cancel_double hodd con)
  rw [jacobiSym.mul_left,jacobiSym.pow_left] at h
  rw [←h] at neg
  nlinarith only [neg,sq_nonneg (J(V|d)*J(m|d))]

theorem lum_shift {w d : ℕ} (hw : Even w) (dv : (d:ℤ)∣L w) (n k : ℕ) :
    L (n+2*w*k) ≡ paritySign k*L n [ZMOD (d:ℤ)] := by
  have h := lucas_shift n w k
  rw [hw.neg_one_pow,minus_one_pow] at h
  exact Int.ModEq.of_dvd dv h

theorem eighth_upper {t d a : ℕ} (dv : (d:ℤ)∣L (4*t)) (ha : a%4=2) :
    L (2*t*a) ≡ 0 [ZMOD (d:ℤ)] := by
  have h := lum_shift (show Even (4*t) from ⟨2*t,by omega⟩) dv (4*t) (a/4)
  have he : 4*t+2*(4*t)*(a/4)=2*t*a := by
    have hh := Nat.mod_add_div a 4
    rw [ha] at hh
    calc
      _=2*t*(2+4*(a/4)) := by ring
      _=_ := by rw [hh]
  rw [he] at h
  have z : L (4*t) ≡ 0 [ZMOD (d:ℤ)] := Int.modEq_zero_iff_dvd.mpr dv
  simpa using h.trans (z.mul_left (paritySign (a/4)))

theorem eighth_lower {t d k : ℕ} (ht : 0<t) (dv : (d:ℤ)∣L (4*t)) (hk : k%2=1) :
    -L (1+2*t*k) ≡ eighthSign k*L (eighthIndex k t) [ZMOD (d:ℤ)] := by
  have h := lum_shift (show Even (4*t) from ⟨2*t,by omega⟩) dv (1+2*t*(k%4)) (k/4)
  rw [show 1+2*t*(k%4)+2*(4*t)*(k/4)=1+2*t*k by
    calc
      _=1+2*t*(k%4+4*(k/4)) := by ring
      _=_ := by rw [Nat.mod_add_div]] at h
  have od : Odd (2*t+1) := ⟨t,by omega⟩
  have tr := lucas_trace (2*t-1) (2*t+1)
  rw [show 2*t-1+2*(2*t+1)=1+2*t*3 by omega,
    show 2*t-1+(2*t+1)=4*t by omega,od.neg_one_pow] at tr
  have reflect : L (1+2*t*3) ≡ L (2*t-1) [ZMOD (d:ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show L (2*t-1)-L (1+2*t*3)=-(L (2*t+1)*L (4*t)) by linarith only [tr]]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right dv _)
  have hr : k%8=1 ∨ k%8=3 ∨ k%8=5 ∨ k%8=7 := by omega
  rcases hr with q|q|q|q
  all_goals
    first | have r : k%4=1 := by omega | have r : k%4=3 := by omega
    first | have s : k/4%2=0 := by omega | have s : k/4%2=1 := by omega
    rw [r] at h
    simp only [paritySign,s,if_true,if_false,one_ne_zero,one_mul,neg_one_mul,mul_one] at h
    simp [eighthSign,eighthIndex,eighthHigh,q]
    have hn := h.neg
    try simp only [neg_neg] at hn
    first | simpa [Nat.add_comm 1] using hn
          | simpa using hn.trans reflect.neg
          | simpa using hn.trans reflect

theorem exclude_eight {m : ℤ} {n a b : ℕ} (ha : a%4=2) (hb : b%2=1)
    (eq : m^2=L (level n*a)-L (1+level n*b))
    (hr : (Row.eight (b%8)).proved) : False := by
  obtain ⟨u,d,hup,div,od,hodd,dv,neg⟩ := hr n
  let t := index u n
  let q := Q/u
  have hu' : 0<t := by dsimp [t,index]; positivity
  have aq : (a*q)%4=2 := by
    have h : q%4=1 ∨ q%4=3 := by change q%2=1 at od; omega
    rw [Nat.mul_mod,ha]; rcases h with h|h <;> rw [h]
  have bq : (b*q)%2=1 := by rw [Nat.mul_mod,hb,show q%2=1 from od]
  have upper := eighth_upper dv aq
  have lower := eighth_lower hu' dv bq
  have eA : level n*a=2*t*(a*q) := by rw [level_factor div]; dsimp [q,t]; ring
  have eB : level n*b=2*t*(b*q) := by rw [level_factor div]; dsimp [q,t]; ring
  rw [eA,eB] at eq
  have hbig := upper.sub (Int.ModEq.refl (n:=(d:ℤ)) (L (1+2*t*(b*q))))
  rw [←eq,zero_sub] at hbig
  have con := hbig.trans lower
  have mod8 : (b*q)%8=((b%8)*q)%8 := by simp [Nat.mul_mod]
  have signs : eighthSign (b*q)=eighthSign ((b%8)*q) := by simp only [eighthSign,mod8]
  have inds : eighthIndex (b*q) t=eighthIndex ((b%8)*q) t := by
    unfold eighthIndex eighthHigh; rw [mod8]
  rw [signs,inds] at con
  exact no_negative_square con neg

end LucasDescent

namespace LucasDescent
open OMA.S_oeis_a221471

theorem even_lifts {p : Anchor×Anchor} (hp : p∈signedAnchors) {n a b : ℕ} {m : ℤ}
    (eq : 2*m^2=score p.1.luc p.1.fib (level n*a)-score p.2.luc p.2.fib (level n*b)) :
    a%2=0 ∧ b%2=0 := by
  by_contra h
  have ha : (a%8)%2=a%2 := Nat.mod_mod_of_dvd _ (by decide)
  have hb : (b%8)%2=b%2 := Nat.mod_mod_of_dvd _ (by decide)
  have ha4 : (a%8)%4=a%4 := Nat.mod_mod_of_dvd _ (by decide)
  have hb4 : (b%8)%4=b%4 := Nat.mod_mod_of_dvd _ (by decide)
  have hc := (anchor_facts hp).2.2.2 ⟨a%8,Nat.mod_lt _ (by decide)⟩
    ⟨b%8,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  change Covers p (a%8) (b%8) at hc
  unfold Covers at hc
  rcases hc with htwo|hfour|⟨c1,f1,c2,f2,ap,bp,height⟩
  · apply exclude_two eq
    apply knownRows_sound
    simpa only [paritySign,ha,hb] using htwo
  · apply exclude_four eq
    apply knownRows_sound
    simpa only [phaseA,phaseB,ha4,hb4] using hfour
  · have le := lucas_plus (level n*b)
    have actual : m^2=L (level n*a)-L (1+level n*b) := by
      rw [c1,f1,c2,f2] at eq
      simp only [score,mul_zero,zero_mul,add_zero,one_mul,mul_one] at eq
      rw [Nat.add_comm 1]; linarith only [eq,le]
    exact exclude_eight (ha4 ▸ ap) (hb ▸ bp) actual (knownRows_sound height)

theorem opposite_small {i j : ℕ} {m : ℤ} (par : i%2≠j%2) (hm : m^2=L i-L j) : i≤17 := by
  obtain ⟨p,hp,hi,hj,dx,dy⟩ := initial_anchor par hm
  let X := i-p.1.pos+p.1.neg
  let Y := j-p.2.pos+p.2.neg
  have ⟨ok1,ok2,bound,_⟩ := anchor_facts hp
  have hu := Anchor.shift ok1 (i-p.1.pos)
  have hv := Anchor.shift ok2 (j-p.2.pos)
  rw [show p.1.pos+(i-p.1.pos)=i by omega,show p.1.neg+(i-p.1.pos)=X by dsimp [X]; omega] at hu
  rw [show p.2.pos+(j-p.2.pos)=j by omega,show p.2.neg+(j-p.2.pos)=Y by dsimp [Y]; omega] at hv
  have eq : 2*m^2=score p.1.luc p.1.fib X-score p.2.luc p.2.fib Y := by linarith only [hm,hu,hv]
  have tower (n : ℕ) : level n ∣ X ∧ level n ∣ Y := by
    induction n with
    | zero => simpa only [level,pow_zero,mul_one] using And.intro dx dy
    | succ n ih =>
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
      rw [ha,hb] at eq
      obtain ⟨aa,bb⟩ := even_lifts hp eq
      have va := Nat.dvd_of_mod_eq_zero aa
      have vb := Nat.dvd_of_mod_eq_zero bb
      obtain ⟨a',hea⟩ := va
      obtain ⟨b',heb⟩ := vb
      rw [ha,hb,hea,heb]
      exact ⟨⟨a',by unfold level; rw [pow_succ]; ring⟩,⟨b',by unfold level; rw [pow_succ]; ring⟩⟩
  have zero : X=0 := by
    by_contra hn
    have lo := Nat.le_of_dvd (by omega : 0<X) (tower X).1
    have big : X<2^X := Nat.lt_two_pow_self
    unfold level at lo
    omega
  dsimp [X] at zero
  omega

end LucasDescent

/-- The complete Lucas-square-difference classification, followed by the registered
enumeration, linear recurrence and formal generating-function identity. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a221471.main := by
  open OMA.S_oeis_a221471 LucasDifferences in
    apply from_enumeration
    apply enumerate
    rintro m ⟨i,j,eq⟩
    by_cases hi : i<18
    · exact small_initial hi eq
    by_cases m0 : m=0
    · subst m; exact Or.inl (by simp)
    have hji : j < i := by
      by_contra! h
      have hl := monotone (show 1 ≤ i by omega) h
      have hn : (0:ℤ)<(m:ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero m0)
      have hsq := pow_pos hn 2
      linarith
    by_cases par : i%2=j%2
    · rcases OMA.A221471.lucas_difference_same_parity hji par eq with h|h|⟨t,ht,_,_,hm⟩
      · exact Or.inl (by simp [h.2.2])
      · exact Or.inl (by simp [h.2.2])
      · obtain ⟨u,hu⟩ := ht
        exact Or.inr ⟨u,by simpa only [hu] using hm⟩
    · have := LucasDescent.opposite_small par eq
      omega

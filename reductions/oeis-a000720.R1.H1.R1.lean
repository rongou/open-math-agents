import OMAReductions.R_oeis_a000720_R1

/-!
# Finite-box (`x + y ≤ 180000`) and parity/boundary reduction for `oeis-a000720.R1.H1`

Strengthens `OMA.R_oeis_a000720_R1.H1` (`216 < x ≤ y ≤ x^2`, `8000 < x + y`, `Nat.Prime (x + y)`,
`Nat.Prime (x + 1) ∨ Nat.Prime y ∨ y ≤ x + 1`) in three ways:

1. **Unconditional finite-box certificate up to `180000` (`box_bound_180k`)**:
   Certifies `Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y` for ALL
   `2 ≤ x, y` with `x + y ≤ 180000` (raising the threshold `22.5x` from `8000` to `180000`) via a
   masked Sieve of Eratosthenes up to `p_16383 = 180503`, a 14-level binary-tree bitmask
   reconstruction (`2^14 = 16384` primes), and 20-bit SWAR parallel lane checks across all
   `1 ≤ m ≤ n` with `m + n ≤ 16383`.
2. **Automatic `x`-floor elevation (`424 ≤ x` / `90000 ≤ x`)**:
   Combined with `y ≤ x^2`, `180000 < x + y` forces `424 ≤ x` (since `423 + 423^2 = 179352`),
   and on the near-diagonal `y = x + 1` forces `90000 ≤ x`.
3. **Disjoint parity-resolved boundary split (`H1`, `H2`, `H3`)**:
   * `H1`: 1-variable near-diagonal `(x, x + 1)` with `90000 ≤ x` and `Nat.Prime (2 * x + 1)`.
   * `H2`: Off-diagonal prime `x + 1` with `424 ≤ x`, `x + 1 < y ≤ x^2`, `180000 < x + y`,
     `x % 2 = 0`, `y % 2 = 1`, `Nat.Prime (x + 1)`, `Nat.Prime (x + y)`.
   * `H3`: Off-diagonal composite `x + 1` and prime `y` with `424 ≤ x`, `x + 1 < y ≤ x^2`,
     `180000 < x + y`, `x % 2 = 0`, `y % 2 = 1`, `¬ Nat.Prime (x + 1)`, `Nat.Prime y`,
     `Nat.Prime (x + y)`.
-/

namespace OMA.R_oeis_a000720_R1_H1_R1

-- 1. Masked Bitmask Sieve of Eratosthenes lemmas (up to p_16383 = 180503)

private lemma box_mq_above {q : ℕ} (hq : 0 < q) :
    ∀ r j : ℕ, (q <<< r) ≤ j →
      (Nat.rec (motive := fun _ => ℕ) 1 (fun k m => m ||| (m <<< (q <<< k))) r).testBit j = false := by
  intro r
  induction r with
  | zero =>
    intro j hj
    simp only [Nat.shiftLeft_zero] at hj
    rcases j with _ | j
    · omega
    · exact Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (by omega))
  | succ r ih =>
    intro j hj
    set m := Nat.rec (motive := fun _ => ℕ) 1 (fun k m => m ||| (m <<< (q <<< k))) r
    change (m ||| (m <<< (q <<< r))).testBit j = false
    rw [Nat.testBit_lor, Bool.or_eq_false_iff]
    have hL : (q <<< (r + 1)) = 2 * (q <<< r) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
    have hj1 : (q <<< r) ≤ j := by omega
    have hj2 : (q <<< r) ≤ j - (q <<< r) := by omega
    refine ⟨ih j hj1, ?_⟩
    rw [Nat.testBit_shiftLeft]
    simp only [Bool.and_eq_false_imp]
    intro _
    exact ih (j - (q <<< r)) hj2

private lemma box_mq_below {q : ℕ} (hq : 0 < q) :
    ∀ r j : ℕ, j < (q <<< r) →
      ((Nat.rec (motive := fun _ => ℕ) 1 (fun k m => m ||| (m <<< (q <<< k))) r).testBit j = true ↔
        q ∣ j) := by
  intro r
  induction r with
  | zero =>
    intro j hj
    simp only [Nat.shiftLeft_zero] at hj
    change (1 : ℕ).testBit j = true ↔ q ∣ j
    rcases j with _ | j
    · simp
    · rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow (by omega))]
      simp only [Bool.false_eq_true, false_iff]
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
  | succ r ih =>
    intro j hj
    set m := Nat.rec (motive := fun _ => ℕ) 1 (fun k m => m ||| (m <<< (q <<< k))) r
    change (m ||| (m <<< (q <<< r))).testBit j = true ↔ q ∣ j
    have hL : (q <<< (r + 1)) = 2 * (q <<< r) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
    have hdvdL : q ∣ (q <<< r) := by
      rw [Nat.shiftLeft_eq]
      exact dvd_mul_right q (2 ^ r)
    by_cases hlt : j < (q <<< r)
    · rw [Nat.testBit_lor, Nat.testBit_shiftLeft]
      have hnot : ¬ ((q <<< r) ≤ j) := by omega
      simp [hnot, ih j hlt]
    · have hge : (q <<< r) ≤ j := by omega
      have hsub : j - (q <<< r) < (q <<< r) := by omega
      rw [Nat.testBit_lor, box_mq_above hq r j hge, Bool.false_or, Nat.testBit_shiftLeft]
      simp only [hge, decide_true, Bool.true_and, ih (j - (q <<< r)) hsub]
      constructor
      · intro hd
        have hsum := dvd_add hdvdL hd
        rwa [Nat.add_sub_of_le hge] at hsum
      · intro hd
        exact Nat.dvd_sub hd hdvdL

private lemma box_mq_mask_eq (q B : ℕ) :
    ∀ r j : ℕ, j ≤ B →
      (Nat.rec (motive := fun _ => ℕ) (1 &&& ((1 <<< (B + 1)) - 1))
        (fun k m => (m ||| (m <<< (q <<< k))) &&& ((1 <<< (B + 1)) - 1)) r).testBit j =
      (Nat.rec (motive := fun _ => ℕ) 1 (fun k m => m ||| (m <<< (q <<< k))) r).testBit j := by
  set topMask := (1 <<< (B + 1)) - 1
  have htop : ∀ j ≤ B, topMask.testBit j = true := by
    intro j hj
    dsimp only [topMask]
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  intro r
  induction r with
  | zero =>
    intro j hj
    change (1 &&& topMask).testBit j = (1 : ℕ).testBit j
    rw [Nat.testBit_land, htop j hj, Bool.and_true]
  | succ r ih =>
    intro j hj
    set m1 := Nat.rec (motive := fun _ => ℕ) (1 &&& topMask)
      (fun k m => (m ||| (m <<< (q <<< k))) &&& topMask) r
    set m2 := Nat.rec (motive := fun _ => ℕ) 1 (fun k m => m ||| (m <<< (q <<< k))) r
    change ((m1 ||| (m1 <<< (q <<< r))) &&& topMask).testBit j =
      (m2 ||| (m2 <<< (q <<< r))).testBit j
    rw [Nat.testBit_land, htop j hj, Bool.and_true, Nat.testBit_lor, Nat.testBit_lor, ih j hj]
    congr 1
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hle : (q <<< r) ≤ j
    · simp only [hle, decide_true, Bool.true_and]
      exact ih (j - (q <<< r)) ((Nat.sub_le _ _).trans hj)
    · simp [hle]

private lemma box_fold_or_testBit {r B : ℕ} (ps : List ℕ) (acc j : ℕ) :
    (ps.foldl
      (fun a q =>
        a ||| (((Nat.rec (motive := fun _ => ℕ) (1 &&& ((1 <<< (B + 1)) - 1))
          (fun k m => (m ||| (m <<< (q <<< k))) &&& ((1 <<< (B + 1)) - 1)) r) >>> (2 * q)) <<< (2 * q)))
      acc).testBit j = true ↔
      acc.testBit j = true ∨
      ∃ q ∈ ps,
        (((Nat.rec (motive := fun _ => ℕ) (1 &&& ((1 <<< (B + 1)) - 1))
          (fun k m => (m ||| (m <<< (q <<< k))) &&& ((1 <<< (B + 1)) - 1)) r) >>> (2 * q)) <<< (2 * q)).testBit j = true := by
  induction ps generalizing acc with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, Nat.testBit_lor, Bool.or_eq_true]
    constructor
    · rintro ((hacc | hq) | ⟨q', hq', hbit⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨q, Or.inl rfl, hq⟩
      · exact Or.inr ⟨q', Or.inr hq', hbit⟩
    · rintro (hacc | ⟨q', rfl | hq', hbit⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hbit)
      · exact Or.inr ⟨q', hq', hbit⟩

private lemma box_maskN_iff (n j : ℕ) (hn : 2 ≤ n) :
    (((1 <<< (n - 1)) - 1) <<< 2).testBit j = true ↔ (2 ≤ j ∧ j ≤ n) := by
  have h1 : (1 <<< (n - 1)) = 2 ^ (n - 1) := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private lemma tiny_primes_lt_21 : ∀ d : Fin 21, Nat.Prime d.val →
    d.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ) := by
  decide +kernel

private lemma box_small_prime_chk :
    ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ).all (fun q =>
      2 ≤ q && q < 425 &&
      ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).all (fun d => q ≤ d || q % d != 0)) = true := by
  decide +kernel

private lemma box_small_prime : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ), Nat.Prime q := by
  intro q hq
  have hall := box_small_prime_chk
  rw [List.all_eq_true] at hall
  have hq_ok := hall q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    bne_iff_ne] at hq_ok
  obtain ⟨⟨hq2, hq425⟩, hdivs⟩ := hq_ok
  by_contra hnp
  have hmin_p : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : q.minFac ∣ q := Nat.minFac_dvd q
  have hmin_sq : q.minFac * q.minFac ≤ q := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmin_lt21 : q.minFac < 21 := by nlinarith
  have hmin_mem : q.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ) :=
    tiny_primes_lt_21 ⟨q.minFac, hmin_lt21⟩ hmin_p
  rcases hdivs q.minFac hmin_mem with hle | hne
  · have := Nat.minFac_le (by omega : 0 < q)
    have : q.minFac = q := by omega
    exact hnp (this ▸ hmin_p)
  · exact hne (Nat.mod_eq_zero_of_dvd hmin_dvd)

private lemma box_small_complete_chk :
    (List.range 425).all (fun q =>
      q < 2 || q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ) ||
      ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).any (fun d => 2 ≤ d && d < q && q % d == 0)) = true := by
  decide +kernel

private lemma box_small_complete :
    ∀ q : ℕ, q < 425 → Nat.Prime q → q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ) := by
  intro q hq425 hqp
  have hall := box_small_complete_chk
  rw [List.all_eq_true] at hall
  have hq_ok := hall q (List.mem_range.mpr hq425)
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hq_ok
  rcases hq_ok with (hq2 | hmem) | ⟨d, _, ⟨hd2, hdq⟩, hdmod⟩
  · exact absurd hqp.two_le (by omega)
  · exact hmem
  · exfalso
    rcases hqp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with rfl | rfl <;> omega

private lemma box_primeMask_iff (j : ℕ) :
    ((((1 <<< (180503 - 1)) - 1) <<< 2) ^^^
      ((((1 <<< (180503 - 1)) - 1) <<< 2) &&&
        (let topMask := (1 <<< (180503 + 1)) - 1
        List.foldl
          (fun acc q =>
            acc ||| (((Nat.rec (motive := fun _ => ℕ) (1 &&& topMask) (fun k m => (m ||| (m <<< (q <<< k))) &&& topMask) 18) >>> (2 * q)) <<< (2 * q)))
          0 ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ)))).testBit j = true ↔
      (j ≤ 180503 ∧ Nat.Prime j) := by
  set topMask := (1 <<< (180503 + 1)) - 1
  set compMask := List.foldl
    (fun acc q =>
      acc ||| (((Nat.rec (motive := fun _ => ℕ) (1 &&& topMask) (fun k m => (m ||| (m <<< (q <<< k))) &&& topMask) 18) >>> (2 * q)) <<< (2 * q)))
    0 ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ)
  set maskN := ((1 <<< (180503 - 1)) - 1) <<< 2
  have hxor : (maskN ^^^ (maskN &&& compMask)).testBit j = (maskN.testBit j && !compMask.testBit j) := by
    rw [Nat.testBit_xor, Nat.testBit_land]
    cases maskN.testBit j <;> cases compMask.testBit j <;> rfl
  have hmaskN : maskN.testBit j = true ↔ (2 ≤ j ∧ j ≤ 180503) :=
    box_maskN_iff 180503 j (by decide)
  have hcomp : ∀ (hj : j ≤ 180503),
      compMask.testBit j = true ↔ ∃ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ), 2 * q ≤ j ∧ q ∣ j := by
    intro hj
    change (List.foldl
      (fun a q =>
        a ||| (((Nat.rec (motive := fun _ => ℕ) (1 &&& ((1 <<< (180503 + 1)) - 1))
          (fun k m => (m ||| (m <<< (q <<< k))) &&& ((1 <<< (180503 + 1)) - 1)) 18) >>> (2 * q)) <<< (2 * q)))
      0 ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ)).testBit j = true ↔ _
    rw [box_fold_or_testBit]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨q, hqmem, hbit⟩
      have hqp : Nat.Prime q := box_small_prime q hqmem
      have hqpos : 0 < q := hqp.pos
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq] at hbit
      obtain ⟨h2q, hbit⟩ := hbit
      rw [Nat.add_sub_of_le h2q, box_mq_mask_eq q 180503 18 j hj] at hbit
      have hjlt : j < (q <<< 18) := by
        rw [Nat.shiftLeft_eq]
        have hR : 180503 < 2 ^ 18 := by decide
        have hq1 : 1 ≤ q := hqp.one_le
        nlinarith
      exact ⟨q, hqmem, h2q, (box_mq_below hqpos 18 j hjlt).mp hbit⟩
    · rintro ⟨q, hqmem, h2q, hdvd⟩
      have hqp : Nat.Prime q := box_small_prime q hqmem
      have hqpos : 0 < q := hqp.pos
      have hjlt : j < (q <<< 18) := by
        rw [Nat.shiftLeft_eq]
        have hR : 180503 < 2 ^ 18 := by decide
        have hq1 : 1 ≤ q := hqp.one_le
        nlinarith
      refine ⟨q, hqmem, ?_⟩
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
      rw [Nat.add_sub_of_le h2q, box_mq_mask_eq q 180503 18 j hj]
      exact ⟨h2q, (box_mq_below hqpos 18 j hjlt).mpr hdvd⟩
  rw [hxor, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, hmaskN]
  constructor
  · rintro ⟨⟨hj2, hjN⟩, hnotc⟩
    rw [hcomp hjN] at hnotc
    refine ⟨hjN, ?_⟩
    by_contra hnp
    have hqp : j.minFac.Prime := Nat.minFac_prime (by omega)
    have hdvd : j.minFac ∣ j := Nat.minFac_dvd j
    have hsq : j.minFac * j.minFac ≤ j := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hlt_sq : j.minFac < 425 := by nlinarith
    have hmem : j.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ) :=
      box_small_complete j.minFac hlt_sq hqp
    have h2q : 2 * j.minFac ≤ j := by
      have := hqp.two_le
      nlinarith
    exact hnotc ⟨j.minFac, hmem, h2q, hdvd⟩
  · rintro ⟨hjN, hjp⟩
    refine ⟨⟨hjp.two_le, hjN⟩, ?_⟩
    rw [hcomp hjN]
    rintro ⟨q, hqmem, h2q, hdvd⟩
    have hqp : Nat.Prime q := box_small_prime q hqmem
    have heq : q = j := (Nat.prime_dvd_prime_iff_eq hqp hjp).mp hdvd
    have := hqp.two_le
    omega

-- 2. Binary-tree prime bitmask reconstruction lemma

private lemma box_tree_testBit :
    ∀ (d P j : ℕ),
      (Nat.rec (motive := fun _ => ℕ → ℕ)
        (fun X => 1 <<< (X &&& 0xFFFFF))
        (fun k rec X => rec X ||| rec (X >>> (20 <<< k)))
        d P).testBit j = true ↔
      ∃ k < (1 <<< d), ((P >>> (20 * k)) &&& 0xFFFFF) = j := by
  intro d
  induction d with
  | zero =>
    intro P j
    change (1 <<< (P &&& 0xFFFFF)).testBit j = true ↔ ∃ k < 1, ((P >>> (20 * k)) &&& 0xFFFFF) = j
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨0, by omega, by simpa using h⟩
    · rintro ⟨k, hk, h⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using h
  | succ d ih =>
    intro P j
    set rec := Nat.rec (motive := fun _ => ℕ → ℕ)
      (fun X => 1 <<< (X &&& 0xFFFFF))
      (fun k rec X => rec X ||| rec (X >>> (20 <<< k))) d
    change (rec P ||| rec (P >>> (20 <<< d))).testBit j = true ↔
      ∃ k < (1 <<< (d + 1)), ((P >>> (20 * k)) &&& 0xFFFFF) = j
    rw [Nat.testBit_lor, Bool.or_eq_true, ih P j, ih (P >>> (20 <<< d)) j]
    have hd2 : (1 <<< (d + 1)) = 2 * (1 <<< d) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; ring
    have h20 : (20 <<< d) = 20 * (1 <<< d) := by
      simp [Nat.shiftLeft_eq]
    constructor
    · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
      · exact ⟨k, by omega, h⟩
      · refine ⟨(1 <<< d) + k, by omega, ?_⟩
        rw [← Nat.shiftRight_add, h20] at h
        have heq : 20 * (1 <<< d) + 20 * k = 20 * ((1 <<< d) + k) := by ring
        rw [heq] at h
        exact h
    · rintro ⟨k, hk, h⟩
      by_cases hlt : k < (1 <<< d)
      · exact Or.inl ⟨k, hlt, h⟩
      · refine Or.inr ⟨k - (1 <<< d), by omega, ?_⟩
        rw [← Nat.shiftRight_add, h20]
        have heq : 20 * (1 <<< d) + 20 * (k - (1 <<< d)) = 20 * k := by omega
        rw [heq]
        exact h

-- 3. SWAR 20-bit lane arithmetic lemmas

private lemma box_lt18_of_bits {X : ℕ}
    (h18 : X.testBit 18 = false) (h19 : X.testBit 19 = false) :
    X % (2 ^ 20) < 2 ^ 18 := by
  have h18' : (X / 262144) % 2 = 0 := by
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] using h18
  have h19' : (X / 524288) % 2 = 0 := by
    simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] using h19
  have hmod : X % (2 ^ 20) = X % 1048576 := rfl
  have hp18 : (2 ^ 18 : ℕ) = 262144 := rfl
  rw [hmod, hp18]
  omega

private lemma box_and_mask_lt (X n : ℕ) :
    (X &&& ((1 <<< n) - 1)) < 2 ^ n := by
  have h1 : (1 <<< n) = 2 ^ n := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h1, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt X (Nat.two_pow_pos n)

private lemma box_sub_lane (X a cnt k : ℕ) (hk : k < cnt) :
    ((((X >>> (20 * a)) &&& ((1 <<< (20 * cnt)) - 1)) >>> (20 * k)) % (2 ^ 20)) =
      ((X >>> (20 * (a + k))) &&& 0xFFFFF) := by
  have hp20 : (0xFFFFF : ℕ) = 2 ^ 20 - 1 := by decide
  rw [hp20, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 20
  · rw [← Nat.and_two_pow_sub_one_eq_mod, ← Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.and_true,
      Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul]
    have hlt_bit : 20 * k + i < 20 * cnt := by omega
    have heq : 20 * a + (20 * k + i) = 20 * (a + k) + i := by ring
    simp [hlt_bit, heq]
  · have h1 : (((((X >>> (20 * a)) &&& ((1 <<< (20 * cnt)) - 1)) >>> (20 * k)) % (2 ^ 20))) < 2 ^ i :=
      (Nat.mod_lt _ (by decide)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : ((X >>> (20 * (a + k))) % (2 ^ 20)) < 2 ^ i :=
      (Nat.mod_lt _ (by decide)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

private lemma box_ones_eq_of_mul :
    ∀ (m O : ℕ), O * 0xFFFFF = (1 <<< (20 * m)) - 1 →
      O = Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m := by
  intro m
  have hrec : ∀ n : ℕ, (Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) n) * 1048575 =
      2 ^ (20 * n) - 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      set u := Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) n
      change (1 + (u <<< 20)) * 1048575 = 2 ^ (20 * (n + 1)) - 1
      have hp2 : 2 ^ (20 * (n + 1)) = (2 ^ (20 * n)) * 1048576 := by
        rw [show 20 * (n + 1) = 20 * n + 20 by ring, Nat.pow_add]
      have hS : 2 ^ (20 * n) = (2 ^ (20 * n) - 1) + 1 :=
        (Nat.sub_add_cancel Nat.one_le_two_pow).symm
      set k := 2 ^ (20 * n) - 1
      rw [hp2, hS, Nat.shiftLeft_eq, show (2 ^ 20 : ℕ) = 1048576 from rfl]
      have hlhs : (1 + u * 1048576) * 1048575 = 1048575 + (u * 1048575) * 1048576 := by ring
      have hrhs : (k + 1) * 1048576 = (1048575 + k * 1048576) + 1 := by ring
      rw [hlhs, ih, hrhs, Nat.add_sub_cancel]
  intro O hO
  have hp1 : (1 <<< (20 * m)) = 2 ^ (20 * m) := by rw [Nat.shiftLeft_eq, one_mul]
  have hf : (0xFFFFF : ℕ) = 1048575 := rfl
  rw [hp1, hf, ← hrec m] at hO
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 1048575) hO

private lemma box_ones_shift :
    ∀ (r m : ℕ), r ≤ m →
      (Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m) >>> (20 * r) =
      Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) (m - r) := by
  intro r
  induction r with
  | zero =>
    intro m _
    simp
  | succ r ih =>
    intro m hm
    rcases m with _ | m
    · omega
    · have hstep :
          ((1 + ((Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m) <<< 20)) >>> 20) =
          Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m := by
        simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        omega
      have hmul : 20 * (r + 1) = 20 + 20 * r := by ring
      change (1 + ((Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m) <<< 20)) >>> (20 * (r + 1)) = _
      rw [hmul, Nat.shiftRight_add, hstep, Nat.succ_sub_succ_eq_sub]
      exact ih m (by omega)

private lemma box_ones_lt (m : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m < 2 ^ (20 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    change 1 + ((Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m) <<< 20) < 2 ^ (20 * (m + 1))
    have hpow : 2 ^ (20 * (m + 1)) = (2 ^ (20 * m)) * (2 ^ 20) := by
      rw [← Nat.pow_add]; ring_nf
    rw [Nat.shiftLeft_eq, hpow]
    omega

private lemma box_mul_ones_lt {c m : ℕ} (hc : c < 2 ^ 20) :
    c * Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m < 2 ^ (20 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set u := Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m
    change c * (1 + (u <<< 20)) < 2 ^ (20 * (m + 1))
    have hpow : 2 ^ (20 * (m + 1)) = (2 ^ (20 * m)) * (2 ^ 20) := by
      rw [← Nat.pow_add]; ring_nf
    rw [Nat.shiftLeft_eq, hpow]
    have hc1 : c + 1 ≤ 2 ^ 20 := hc
    have hu1 : u + 1 ≤ 2 ^ (20 * m) := box_ones_lt m
    nlinarith

private lemma box_mul_ones_lane {c : ℕ} (hc : c < 2 ^ 20) :
    ∀ (t m : ℕ), t < m →
      (((c * Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m) >>> (20 * t)) % (2 ^ 20)) = c := by
  intro t
  induction t with
  | zero =>
    intro m hm
    rcases m with _ | m
    · omega
    · set u := Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m
      change ((c * (1 + (u <<< 20))) >>> 0) % (2 ^ 20) = c
      simp only [Nat.shiftRight_zero, Nat.shiftLeft_eq]
      have heq : c * (1 + u * 2 ^ 20) = c + (c * u) * 2 ^ 20 := by ring
      rw [heq]
      omega
  | succ t ih =>
    intro m hm
    rcases m with _ | m
    · omega
    · set u := Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) m
      change ((c * (1 + (u <<< 20))) >>> (20 * (t + 1))) % (2 ^ 20) = c
      have hmul : 20 * (t + 1) = 20 + 20 * t := by ring
      rw [hmul, Nat.shiftRight_add]
      have hdiv : (c * (1 + (u <<< 20))) >>> 20 = c * u := by
        simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
        have heq : c * (1 + u * 2 ^ 20) = c + (c * u) * 2 ^ 20 := by ring
        rw [heq]
        omega
      rw [hdiv]
      exact ih m (by omega)

private lemma box_mod_step (X i : ℕ) :
    X % (2 ^ (20 * (i + 1))) = X % (2 ^ (20 * i)) + (2 ^ (20 * i)) * ((X >>> (20 * i)) % (2 ^ 20)) := by
  set S := 2 ^ (20 * i)
  set T := 2 ^ 20
  have hpow : 2 ^ (20 * (i + 1)) = S * T := by
    dsimp only [S, T]; rw [← Nat.pow_add]; ring_nf
  rw [hpow, Nat.shiftRight_eq_div_pow]
  have h1 : X = S * (X / S) + X % S := (Nat.div_add_mod X S).symm
  have h2 : X / S = T * ((X / S) / T) + (X / S) % T := (Nat.div_add_mod (X / S) T).symm
  have h3 : X % S + 1 ≤ S := Nat.mod_lt X (Nat.two_pow_pos (20 * i))
  have h4 : (X / S) % T + 1 ≤ T := Nat.mod_lt (X / S) (by decide : 0 < 2 ^ 20)
  have hX : X = (X % S + S * ((X / S) % T)) + (S * T) * ((X / S) / T) := by
    calc X = S * (X / S) + X % S := h1
      _ = S * (T * ((X / S) / T) + (X / S) % T) + X % S := by rw [← h2]
      _ = (X % S + S * ((X / S) % T)) + (S * T) * ((X / S) / T) := by ring
  have hlt : X % S + S * ((X / S) % T) < S * T := by nlinarith
  conv_lhs => rw [hX]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma box_lane_add_mod {cnt X Y : ℕ}
    (h : ∀ k < cnt, ((X >>> (20 * k)) % (2 ^ 20)) + ((Y >>> (20 * k)) % (2 ^ 20)) < 2 ^ 20) :
    ∀ i ≤ cnt, X % (2 ^ (20 * i)) + Y % (2 ^ (20 * i)) < 2 ^ (20 * i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [mul_zero, pow_zero]
    omega
  | succ i ih =>
    intro hi
    rw [box_mod_step X i, box_mod_step Y i]
    set S := 2 ^ (20 * i)
    set T := 2 ^ 20
    have hlo : (X % S + Y % S) + 1 ≤ S := ih (by omega)
    have hhi : (((X >>> (20 * i)) % T) + ((Y >>> (20 * i)) % T)) + 1 ≤ T := h i (by omega)
    have hpow : 2 ^ (20 * (i + 1)) = S * T := by
      dsimp only [S, T]; rw [← Nat.pow_add]; ring_nf
    rw [hpow]
    nlinarith

private lemma box_lane_add_lt {cnt X Y : ℕ}
    (hX : X < 2 ^ (20 * cnt)) (hY : Y < 2 ^ (20 * cnt))
    (h : ∀ k < cnt, ((X >>> (20 * k)) % (2 ^ 20)) + ((Y >>> (20 * k)) % (2 ^ 20)) < 2 ^ 20) :
    X + Y < 2 ^ (20 * cnt) := by
  have hall := box_lane_add_mod h cnt le_rfl
  rwa [Nat.mod_eq_of_lt hX, Nat.mod_eq_of_lt hY] at hall

private lemma box_lane_add_get {cnt X Y : ℕ}
    (h : ∀ k < cnt, ((X >>> (20 * k)) % (2 ^ 20)) + ((Y >>> (20 * k)) % (2 ^ 20)) < 2 ^ 20)
    {t : ℕ} (ht : t < cnt) :
    (((X + Y) >>> (20 * t)) % (2 ^ 20)) =
      ((X >>> (20 * t)) % (2 ^ 20)) + ((Y >>> (20 * t)) % (2 ^ 20)) := by
  have hlo := box_lane_add_mod h t (by omega)
  have hhi := h t ht
  set S := 2 ^ (20 * t)
  have hS : 0 < S := Nat.two_pow_pos (20 * t)
  simp only [Nat.shiftRight_eq_div_pow] at hhi ⊢
  have hdiv : (X + Y) / S = X / S + Y / S := by
    have hX := (Nat.div_add_mod X S).symm
    have hY := (Nat.div_add_mod Y S).symm
    have hsum : X + Y = (X % S + Y % S) + S * (X / S + Y / S) := by linarith
    rw [hsum, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hlo, zero_add]
  change ((X + Y) / S) % (2 ^ 20) = (X / S) % (2 ^ 20) + (Y / S) % (2 ^ 20)
  rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt hhi]

private lemma box_lane_sub_mod {cnt M A : ℕ}
    (h : ∀ k < cnt, ((A >>> (20 * k)) % (2 ^ 20)) ≤ ((M >>> (20 * k)) % (2 ^ 20))) :
    ∀ i ≤ cnt, A % (2 ^ (20 * i)) ≤ M % (2 ^ (20 * i)) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [mul_zero, pow_zero]
    omega
  | succ i ih =>
    intro hi
    rw [box_mod_step A i, box_mod_step M i]
    have hlo := ih (by omega)
    have hhi := Nat.mul_le_mul_left (2 ^ (20 * i)) (h i (by omega))
    omega

private lemma box_swar_le {cnt Gc Bv A : ℕ}
    (hG : ∀ k < cnt, ((Gc >>> (20 * k)) % (2 ^ 20)) = 2 ^ 19)
    (hB : ∀ k < cnt, ((Bv >>> (20 * k)) % (2 ^ 20)) < 2 ^ 19)
    (hA : ∀ k < cnt, ((A >>> (20 * k)) % (2 ^ 20)) < 2 ^ 19)
    (hAlt : A < 2 ^ (20 * cnt))
    (hchk : (((Gc + Bv - A) &&& Gc) == Gc) = true) :
    ∀ t < cnt, ((A >>> (20 * t)) % (2 ^ 20)) ≤ ((Bv >>> (20 * t)) % (2 ^ 20)) := by
  rw [beq_iff_eq] at hchk
  have hM_lane : ∀ k < cnt, (((Gc + Bv) >>> (20 * k)) % (2 ^ 20)) = 2 ^ 19 + ((Bv >>> (20 * k)) % (2 ^ 20)) := by
    intro k hk
    rw [box_lane_add_get ?_ hk, hG k hk]
    intro j hj
    have := hG j hj
    have := hB j hj
    omega
  have hAM_lane : ∀ k < cnt, ((A >>> (20 * k)) % (2 ^ 20)) ≤ (((Gc + Bv) >>> (20 * k)) % (2 ^ 20)) := by
    intro k hk
    rw [hM_lane k hk]
    have := hA k hk
    omega
  have hAM_all := box_lane_sub_mod hAM_lane cnt le_rfl
  rw [Nat.mod_eq_of_lt hAlt] at hAM_all
  have hAleM : A ≤ Gc + Bv := hAM_all.trans (Nat.mod_le (Gc + Bv) _)
  intro t ht
  have hlo := box_lane_sub_mod hAM_lane t (by omega)
  set M := Gc + Bv
  set S := 2 ^ (20 * t)
  have hS : 0 < S := Nat.two_pow_pos (20 * t)
  have hdiv : (M - A) / S = M / S - A / S := by
    have hM := (Nat.div_add_mod M S).symm
    have hAeq := (Nat.div_add_mod A S).symm
    have hle_div : A / S ≤ M / S := Nat.div_le_div_right hAleM
    have hdiff : M - A = (M % S - A % S) + S * (M / S - A / S) := by
      have h1 : S * (M / S - A / S) = S * (M / S) - S * (A / S) := Nat.mul_sub_left_distrib S _ _
      have h2 : S * (A / S) ≤ S * (M / S) := Nat.mul_le_mul_left S hle_div
      omega
    have hlt : M % S - A % S < S := (Nat.sub_le _ _).trans_lt (Nat.mod_lt M hS)
    rw [hdiff, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hlt, zero_add]
  have hmod : ((M - A) >>> (20 * t)) % (2 ^ 20) = 2 ^ 19 + ((Bv >>> (20 * t)) % (2 ^ 20)) - ((A >>> (20 * t)) % (2 ^ 20)) := by
    have hm_t : (M / S) % (2 ^ 20) = 2 ^ 19 + ((Bv / S) % (2 ^ 20)) := by
      simpa only [Nat.shiftRight_eq_div_pow] using hM_lane t ht
    have hrem_le : (A / S) % (2 ^ 20) ≤ (M / S) % (2 ^ 20) := by
      simpa only [Nat.shiftRight_eq_div_pow] using hAM_lane t ht
    simp only [Nat.shiftRight_eq_div_pow]
    change ((M - A) / S) % (2 ^ 20) = 2 ^ 19 + ((Bv / S) % (2 ^ 20)) - ((A / S) % (2 ^ 20))
    rw [hdiv]
    have hle_q : A / S ≤ M / S := Nat.div_le_div_right hAleM
    have hM' := (Nat.div_add_mod (M / S) (2 ^ 20)).symm
    have hA' := (Nat.div_add_mod (A / S) (2 ^ 20)).symm
    have hle_qq : (A / S) / (2 ^ 20) ≤ (M / S) / (2 ^ 20) := Nat.div_le_div_right hle_q
    have hdiff2 : M / S - A / S = ((M / S) % (2 ^ 20) - (A / S) % (2 ^ 20)) + (2 ^ 20) * ((M / S) / (2 ^ 20) - (A / S) / (2 ^ 20)) := by
      have h1 : (2 ^ 20) * ((M / S) / (2 ^ 20) - (A / S) / (2 ^ 20)) = (2 ^ 20) * ((M / S) / (2 ^ 20)) - (2 ^ 20) * ((A / S) / (2 ^ 20)) :=
        Nat.mul_sub_left_distrib (2 ^ 20) _ _
      have h2 : (2 ^ 20) * ((A / S) / (2 ^ 20)) ≤ (2 ^ 20) * ((M / S) / (2 ^ 20)) :=
        Nat.mul_le_mul_left (2 ^ 20) hle_qq
      omega
    have hlt2 : (M / S) % (2 ^ 20) - (A / S) % (2 ^ 20) < 2 ^ 20 :=
      (Nat.sub_le _ _).trans_lt (Nat.mod_lt _ (by decide))
    rw [hdiff2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2, hm_t]
  have hGbit : Gc.testBit (20 * t + 19) = true := by
    have hg_t := hG t ht
    rw [← Nat.testBit_shiftRight]
    have hmod_tb : ((Gc >>> (20 * t)) % (2 ^ 20)).testBit 19 = (Gc >>> (20 * t)).testBit 19 := by
      rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
      simp
    rw [← hmod_tb, hg_t]
    decide
  have hMAbit : (M - A).testBit (20 * t + 19) = true := by
    have h := congrArg (fun x => x.testBit (20 * t + 19)) hchk
    rw [Nat.testBit_land, hGbit, Bool.and_true] at h
    exact h
  have hMA_ge : 2 ^ 19 ≤ ((M - A) >>> (20 * t)) % (2 ^ 20) := by
    by_contra hlt19
    push Not at hlt19
    have htb : (((M - A) >>> (20 * t)) % (2 ^ 20)).testBit 19 = false :=
      Nat.testBit_eq_false_of_lt hlt19
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_land, Nat.testBit_two_pow_sub_one] at htb
    simp only [show (19 < 20) = True by decide, decide_true, Bool.and_true] at htb
    rw [Nat.testBit_shiftRight, hMAbit] at htb
    cases htb
  have hb_t := hB t ht
  have ha_t := hA t ht
  omega

-- 4. Kernel-verified packed prime certificate up to p_16383 = 180503

set_option maxHeartbeats 4000000 in
private theorem box_cert_180k :
    ∃ P O : ℕ,
      O * 0xFFFFF = (1 <<< (20 * 16384)) - 1 ∧
      (P &&& 0xFFFFF) = 2 ∧
      ((P >>> (20 * 16383)) &&& 0xFFFFF) = 180503 ∧
      (P &&& ((O <<< 19) ||| (O <<< 18))) = 0 ∧
      (((((O >>> 20) <<< 19) + (P >>> 20) -
          ((P &&& ((1 <<< (20 * 16383)) - 1)) + (O >>> 20))) &&&
        ((O >>> 20) <<< 19)) == ((O >>> 20) <<< 19)) = true ∧
      Nat.rec (motive := fun _ => ℕ → ℕ)
          (fun X => 1 <<< (X &&& 0xFFFFF))
          (fun k rec X => rec X ||| rec (X >>> (20 <<< k)))
          14 P =
      ((((1 <<< (180503 - 1)) - 1) <<< 2) ^^^
        ((((1 <<< (180503 - 1)) - 1) <<< 2) &&&
          (let topMask := (1 <<< (180503 + 1)) - 1
          List.foldl
            (fun acc q =>
              acc ||| (((Nat.rec (motive := fun _ => ℕ) (1 &&& topMask) (fun k m => (m ||| (m <<< (q <<< k))) &&& topMask) 18) >>> (2 * q)) <<< (2 * q)))
            0 ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421] : List ℕ)))) ∧
      ((List.range 8191).all (fun m =>
        ((((((O >>> (40 * (m + 1))) <<< 19) + (P >>> (40 * (m + 1)))) -
           ((((P >>> (20 * (m + 1))) &&& 0xFFFFF) - 1) * (O >>> (40 * (m + 1))) +
            ((P >>> (20 * (m + 1))) &&& ((1 <<< (20 * (16384 - 2 * (m + 1)))) - 1)))) &&&
          ((O >>> (40 * (m + 1))) <<< 19)) == ((O >>> (40 * (m + 1))) <<< 19)))) = true :=
  ⟨0x2c1172c1112c10b2c0f92c0ef2c0d52c0c32c0bd2c0a72c09b2c0932c0892c07b2c0712c06b2c05d2c0572c0532c0412c03f2c0392c0272c0232c0172c0112c00f2c0092bffd2bff32bfd52bfd32bfc12bfa92bf812bf6d2bf692bf672bf552bf4b2bf372bf272bf212bf1f2bf152bf0d2bf012bef52bef12beef2beeb2bee32bed32becd2bec52bebf2bebb2beb92be892be792be732be6d2be6b2be652be5f2be592be432be252be1f2be192be072be052bded2bde92bde72bdd72bdcb2bdc92bdc32bdb12bda72bd932bd892bd872bd7d2bd7b2bd752bd6b2bd5d2bd4d2bd472bd3f2bd292bd1b2bd172bd0f2bd052bcfd2bcf12bced2bce52bcd32bccf2bcc12bcb72bcb52bca92bc9d2bc972bc7f2bc792bc752bc572bc512bc452bc3d2bc2b2bc212bc0d2bc092bc032bbe52bbdf2bbd92bbc72bbaf2bba72bba32bb9b2bb912bb8b2bb712bb6b2bb612bb592bb552bb4d2bb2b2bb1d2bb072bafb2baf52baf32bae92badd2badb2bad72bad12bac92babd2bab92baab2baa52ba8f2ba832ba812ba7d2ba772ba6f2ba692ba5d2ba452ba412ba092ba052ba032b9f92b9d32b9cf2b9c32b9bd2b9b52b9b12b9ab2b9a92b9a52b98b2b9872b9812b97f2b9692b9632b9512b9452b9392b9372b9312b9252b90f2b9092b9072b8f12b8e32b8dd2b8d92b8b92b8af2b8ad2b89d2b8972b8832b87d2b8712b8552b8532b8492b8472b8372b82f2b81f2b80b2b8072b7f92b7e72b7dd2b7cf2b7c52b7b72b7ad2b7ab2b7952b7932b7772b7752b7652b7512b73b2b72f2b7212b71d2b7172b7092b6fd2b6f92b6f32b6e52b6e12b6df2b6db2b6b12b6af2b69f2b6932b6852b67f2b67b2b6632b6612b64f2b64b2b61b2b60f2b60d2b5ef2b5d72b5c12b5b52b5912b5832b57d2b5672b5552b54f2b5492b5412b53b2b5192b5172b5132b50d2b5012b4e72b4e32b4c32b4b92b4ab2b4a72b4952b4832b4752b4692b4572b4472b4412b43b2b4392b4152b40f2b3eb2b3e72b3d92b3d52b3cd2b3c32b3932b37b2b3752b3732b36f2b35d2b3572b3512b3372b3252b31f2b31b2b3192b3072b3032b2f72b2d92b2d12b2b32b2a92b2a72b29d2b2972b2952b28b2b2892b2712b26b2b2652b2492b2472b23b2b2252b20b2b2012b1f52b1e32b1e12b1d72b1d52b1cf2b1bd2b1ad2b1a72b1a52b1992b1932b1892b17d2b17b2b1772b1712b1692b1532b14d2b14b2b12f2b1232b1212b11d2b1112b1052b0ff2b0f12b0e52b0e12b0db2b0cd2b0c92b0c72b0c12b0bd2b0af2b0ab2b0852b0732b06d2b0632b05d2b0552b04f2b0492b03f2b0332b0212b01f2b0192b0012affb2afd92afd72afd12afbf2afb52afb32afaf2afa92af972af952af912af792af772af6b2af5b2af592af4d2af432af412af2f2af252af192af132af012aef32aeed2aee32aedd2aed52aec32aea72aea52ae8f2ae8d2ae892ae6f2ae6b2ae5d2ae532ae4b2ae472ae392ae2f2ae212ae112ae0f2ae052adf12add52adb72ada32ad9f2ad8b2ad852ad792ad672ad5d2ad572ad492ad332ad2b2ad212ad1f2ad012acf52ace52acdf2accd2acc72acbb2acad2aca32ac9d2ac7d2ac6b2ac252ac192abff2abe92abe72abdd2abdb2abd52abbf2aba52ab9b2ab8f2ab8d2ab6f2ab5f2ab532ab512ab452ab3b2ab352ab2d2ab1d2ab0b2ab032aaed2aae52aacf2aab52aaaf2aaab2aaa92aa9d2aa912aa812aa6f2aa572aa512aa432aa3d2aa392aa2d2aa272aa192aa152aa072a9f72a9eb2a9e92a9c52a9bf2a99b2a9972a9912a9852a9832a9792a96b2a95f2a94d2a9472a9352a91f2a90b2a9012a8fb2a8f92a8e72a8db2a8d12a8c92a8b72a8b32a8b12a8a12a88d2a8752a8592a84d2a8452a83f2a8392a8292a8152a80b2a7ff2a7fd2a7f72a7f32a7ed2a7e12a7df2a7c32a7c12a7b72a7a92a79d2a7992a7912a76d2a7632a75d2a7552a7492a7432a72b2a7252a71b2a70f2a7032a6fb2a6ef2a6d72a6d32a6d12a6cd2a6af2a6ad2a6a12a6912a68b2a6832a6772a6732a6672a6652a65b2a6532a64f2a63d2a6312a61f2a6052a5f92a5ed2a5e72a5e32a5db2a5bd2a5b92a5b32a5ab2a5a12a5772a5752a52f2a52d2a5232a4fd2a4f12a4ed2a4eb2a4d92a4d32a4cf2a4c12a4a32a4992a4972a4872a4852a47f2a4792a45d2a4552a4512a42b2a41f2a4192a4032a3fd2a3ef2a3df2a3dd2a3c72a3c12a3bb2a3b52a3ad2a3a92a3852a3532a34d2a3472a3432a33b2a3352a3312a31d2a3072a3012a2f32a2d72a2cf2a2c52a2b12a2ad2a2a52a28f2a2892a2812a2772a2712a2692a2632a2592a24b2a23f2a23b2a2352a22d2a2272a21d2a2112a2092a1fd2a1e72a1e52a1db2a1c92a1992a1972a1912a18b2a1872a1852a17b2a16f2a1552a1452a13f2a1372a12b2a1212a1192a1132a1092a0fb2a0f72a0e32a0d32a0bf2a0bb2a0b92a0b52a0a72a0952a08b2a0892a07d2a0792a0732a05f2a0412a03d2a02f2a0252a01129fff29ffb29ff529fe929fe129fab29fa129f9929f9329f8d29f7129f6929f6529f5d29f5729f4b29f3329f2f29f2329f1b29f1729f1129ef329ef129eed29ed529ec729ec129ebb29eb129e9f29e9929e9729e8b29e8529e7929e7529e6d29e6129e3f29e3329e2729e2129e1529e1329e0929dfd29de329dd929dd129dcd29dcb29db929daf29da329d8b29d8929d7729d4d29d4129d3529d2329d1d29d0729cff29cf529cf329ce129cc329cab29ca129c9f29c9b29c9929c7b29c5f29c5329c4729c4529c2d29c2929c2729c2329c1529c0f29bff29bdb29bcd29bc929baf29ba929b9329b8729b8129b7929b6929b6329b5b29b5529b4b29b3d29b3929b3129b1929b1529b0f29b0929b0729afd29af529ad729ad329acd29ac129aad29a9729a9129a8929a8329a7129a6b29a5329a3d29a3729a2b29a2929a0d29a0729a01299f3299e9299cf299c9299ad29999299952998f29983299812997b299712996f2996b29965299572993b29935299272991b299172990929903298ff298f7298f3298e5298df298d5298cd298c3298b72989d2988b2987f2987529873298612984f298492983f2982d29825298132980729803297e5297df297d7297d1297cd297bf297b9297b5297a3297a129783297732976d297672975f297592973d297372973129729297192971729705296ed296dd296db296d1296c3296bd296b9296b1296a7296a12969b29687296772966f2965f296512963b296332961d29615296112960b295ff295f1295d3295c1295b72959d29599295912957f2957b2956f2956929567295612955b295432952b295212951b295192950329501294ef294dd294d9294c7294bf294a9294972948929485294772946d2946b29467294592943b294312942f2942b2941f29411293ef293e9293d1293c5293c3293bd293b7293a52939f29393293632934d293412933929327293212931b2930f29309292f9292e5292e1292c3292b7292b5292a929299292972926f2925d292552924f2924b292332922b292212920f292092920329201291f1291d9291c7291a12919b2918b291832916529159291552914d291472913d2913729123291132910529101290d7290cf290bf290ad290992909329087290832906b290652905d290572904d29033290232901128fed28fe728fdb28fd328fcf28fc728fc128fb728fb528f8128f7928f6328f6128f5b28f4f28f4328f3128f1f28f0328efd28eef28ed928ed128ecb28ec728ec528ebb28ead28ea928e7728e7128e6128e4328e3b28e2f28e1928e1328e1128e0d28e0528dff28df528def28de128dd528dad28dab28da128d9528d8f28d8d28d6528d6328d5d28d5128d3528d2d28d1d28d1728d0928d0528cf728ced28ccf28ccd28cc928cc328cbb28caf28ca928ca528c9f28c8b28c8728c7f28c7928c6f28c6d28c6928c6128c4b28c4328c3d28c3728c2528c1328c0728bfd28bd728bd328bcd28bc528bc128bbf28bbb28bb928ba728b9728b8f28b7f28b7d28b5528b5328b4328b2f28b2528b1728b0d28b0b28b0128af328ae728ae328adb28ad528ad128acb28ac928ac528aab28aa728aa128a8d28a5728a4728a3928a1d28a1128a0928a03289ff289f9289db289d5289cf289cd289af2899f2899d28999289912898128973289672895d2894b2893f2892d28927289192890d2890728903288d3288c1288af2889b2888f2888b288852887d2885f288492883b288352882b2880d287ff287fb287f5287e1287c9287c5287b9287b3287a728793287752875928757287512874d2874b2874728745287292872328715286f1286eb286e1286d5286d3286c1286b7286b1286af286a52869d286972869328687286672865d286572865128649286432863d286152860f2860728603285f7285e5285df285d3285c5285c1285bf285ad285a72857f285712856d2855b285532853d28535285292850d284ef284e1284db284d7284c3284b9284b7284b1284ad28489284872847b28463284592842f2841d28411283e7283e5283df283d5283c9283b5283a32839f2838728379283632835d2834b28345283372832d283132830f2830d28309282f7282eb282e5282d9282b3282a1282972827d28277282612825f2825b2824f2824d282432823d2822328219282132820b28205281f5281e1281d5281cb281c3281b7281ab2819b281992818f281892818728171281692815f281572814d28135281332811528111280fd280f9280e7280d9280d3280c7280b7280ab2809d2809928097280932808d2808b2808528057280452803d2802b2801f28015280132800d280072800127feb27fe327fcd27fc527fbb27fa927f9d27f9527f9127f7127f5f27f5927f4d27f3b27f3527f3127f2b27f2527f1d27f1127ef527eef27ee927ed727ebd27e9f27e9b27e9927e9527e8d27e6927e5927e5327e5127e4b27e4127e2727e2327e1727e0927dff27df927ded27deb27dbb27db127dab27d9727d8b27d7f27d7927d6d27d6327d6127d4f27d4b27d3927d3727d2d27d2527cf727cf527cd327ccd27ccb27cbb27cb527cad27c9d27c9b27c8327c7927c6527c5b27c5527c4927c4127c2b27c2527c1f27c1727c0d27c0727c0527be727be327bdb27bbf27bbd27bb327bab27ba727b9927b9527b8f27b8327b7b27b7527b6f27b5927b5127b4527b3f27b3327b2927b2127b1127b0327afd27af927ae127adf27adb27ad527ac327abd27aa927a9927a9327a8727a7327a6d27a5727a5527a3727a27279f5279f1279ef279e5279dd279d7279d1279cb279b5279ad279a12795f279472793d2792b2791f2790b27905278e1278db278d7278cf278bf278b9278b3278b1278a52789b2788327881278772785927857278512784d2782f278272780f277f7277f3277ed277eb277e1277d9277cf277cd277c3277c1277b5277932777b27769277672775b2774b2773f2773727725277212771b2771927707276fb276f7276f1276e3276df276bf276b5276b3276ad276832767f2766b27661276532763d2763b276352762b2761d2761727601275f3275ef275d5275d1275c5275b12758f275872757d275752757127563275452753f2752f275232751d275172750f27509274f9274f1274e5274d5274c9274c7274a52748b27487274732746f2746d2745d274492743d274312742d27427274152740d273f5273f1273ef273e3273d3273c7273c5273b9273af273a92739d273972738b273892737f2737d273732736d2736b2735b2734f2734727343273292731d272fb272f3272e3272e1272c5272b9272a727299272932728d27283272752726f27265272572723f2723927235271fd271f3271e7271d9271cf271c9271b7271a9271a32719f2718d271752715d2715b27157271512714f2714927131271212711f271132710927101270eb270e9270c1270bb270a72709b2707f2707d270712706d2705f270592704327037270312702f2702b270232701d270192701326ffb26ff926fe926fdb26fd526fd126fc326fb926fb726fb326f8f26f8d26f8726f8126f6526f5326f5126f4b26f4126f3526f3326f2126f0f26f0b26f0326ef126eed26ee726ee126ecd26ec726ebd26eaf26eab26e9d26e8126e7526e7326e6926e5726e4f26e3d26e3726e0126dfb26df726de926ddf26dd926dd726dcb26dc126dbf26db926db526d8f26d8926d7926d6726d6126d5326d2f26d2926d2526d1126d0526cef26cdd26ccf26ccb26cbd26ca126c9326c8f26c8126c7b26c5326c4726c3926c3326c2926c2726c1d26c1b26c0b26beb26bc726bc126bb726ba926b9d26b9926b9326b8526b7f26b7526b6d26b6726b6326b5726b4926b3f26b3726b2b26b1926af126aeb26add26ad326ac726ab926aa326a9b26a9726a9526a8f26a8526a7926a5f26a5526a3d26a3526a2326a1926a1726a1326a01269f9269ed269d1269bf269bd269b1269a12697d269772695f2694d2694126939269332692f26927268ff268ed268eb268d3268cd268c9268c1268b5268ab268912688d268872687f2687526867268612684b26849268332682b2682526819267ef267e5267e3267d1267c7267c5267bb2678b26783267792677726767267532674f26749267312672b2672526711266f9266f5266f3266e3266d1266b3266a7266a52668f266892667b266772666b2665f2665d26659266572664b266452663f2663b2662f2662d26623266212661b2661726605265fd265f9265eb265d5265cd265c7265b5265af2659926585265812657b265792656d2655b265552654f265332652b265272650f2650d264f1264e5264e3264d7264a9264a126497264912647f2647d2646d2644d2643d264372642f264232641f264132640b2640726405263ff263f3263e1263d7263cf263cb263b9263b1263ad263a12637b263692635f2634d2634b2634726333263152630526303262d3262c9262c1262bb262a92629f262932626d26263262612625d26251262452624326239261fd261f7261eb261e3261df261d7261cd261b9261a72619d2619b26189261732616b2616726111260f5260f3260ef260d7260d5260cb260c9260b9260ad260a1260992609526087260812607d260632605d260532604b26047260452603b260332602d26029260172600f260092600525feb25fe525fd925fcf25fc925fbd25fbb25fb125fa525f9325f9125f8125f7525f6d25f5125f4525f3d25f3325f1f25f1525f0725efb25ef725ef525ef125eeb25ec525ebf25eb525ea725ea325e9b25e8525e7325e5f25e5325e4925e4325e4125e3725e2325e1f25e1925e1125e0125def25dcf25dcb25dc925dbd25da725d9325d8925d8125d7b25d6f25d6525d3f25d3925d3525d2f25d1125d0325cfd25cf925cf725ce125cd925cc725cb725caf25ca525ca325c9125c8125c7b25c6d25c6725c6325c4b25c4325c3925c2d25c2b25c1325bfd25bfb25bf525bdf25bdd25bd325bcd25bcb25baf25b9b25b8525b7d25b7725b5b25b4725b3725b3125b2925b1325b0525b0125aef25ae325add25ad125ac925abf25ab325aa725aa525a9b25a8725a8325a7525a6525a6325a4725a4525a2f25a2d25a2925a0f259ff259f1259e7259e1259df259d9259d3259cd259c9259bb259ab259912598d25987259612595d2595b25955259492593925937259212591f259152590f258f1258d9258a32589d258952588f2588b258852587725865258592583125829258172580b25807257f5257db257d5257bd257b9257b3257b1257a7257a52579b2578f2577d2577125769257632575d257532574d257412573f257232571b2570f25709256ff256f9256e7256e1256c7256c1256bd256b7256b5256ab2569f256672563f256312562d256192561325601255f5255f1255ef255eb255e3255a9255a12559d255952557f25579255732556d2556b2554d25543255412552f25519255132550b255072550525501254f5254f3254e9254d7254cf254c9254bf254b125499254932548d254692545f25451254412543f254352542f254292541725415253f7253f3253db253d5253d3253c7253b52538d2538b2537b253792536d2536725363253612535725349253452533d253392532b252f7252e9252e5252df252cb252b9252af252a72529b252952528b252852527d25277252532523b2522f2521d25213252112520d251ff251e9251e7251dd251db251d1251c3251a12519f2518325181251652515f2515d251592514b2513f2512925127251212510925105250f7250eb250e7250db250d9250b5250b1250a5250972508d25087250812507925073250632505b250552504f2503925037250332502d2501b25015250092500124ffd24ff124feb24fe324fdd24fd324fcb24fbb24fb524faf24f9b24f8924f8524f7f24f6524f5f24f5524f5324f3d24f2f24f2b24f2924f0724ef924eef24ee924ed524ecf24ecb24ec924ec524ead24ea124e9524e8324e8124e7b24e7524e7124e6524e5124e3324e1124e0b24e0924df324de524de124ddf24dcf24dcd24dc324db724db124daf24d9124d8724d7b24d7524d6d24d6924d6324d6124d5524d3f24d3124d2b24d0d24d0724cfb24cf124cef24cd724cc124cb324ca924c8324c7924c5924c5324c4f24c3d24c3b24c3724c2b24c1f24c1724c0524bfb24bf524be724be124bc924ba724b9f24b9b24b8d24b8724b8124b6f24b6b24b6924b6524b4724b3924b3324b1d24b1b24b0f24ae724adf24acf24acd24ac924ac324ac124abb24ab524ab124a9924a8724a7324a5b24a5124a4b24a4924a4324a3d24a3324a2d24a2524a19249fb249f1249e9249d3249d1249c1249b3249a124997249952498b24985249712496b249652494f2494d249432492b2491f2490b24907248ff248f5248e3248e1248d5248d1248cf248b92487d2487b24877248632484b2483b248392482f248272481d2481b248112480f247ff247f9247f3247f1247d3247c1247af247ab247a9247a3247972479124785247812477b247672475d247552474b2473d247312472724715247092470324701246f7246dd246cd246bf246b5246a9246a7246a1246972467f24679246772466d2466b2465f246552464d24643246412463d24629246232461d2461324605245ff245e1245dd245d5245c5245c3245bf245b9245b12459b24589245832457d2457b245752455d24551245392452f2452d2451b2450b244f7244f3244f1244e7244d5244d3244bd244bb244b72449f244992449324481244632445d24445244392443324425244212441524403243f7243f5243e9243d7243cd243bb243b3243af243a32439d2438f24389243732436b2434f2434d24337243192431324305242ef242e9242e7242e1242cb242bd242b9242b7242b3242ab2429b2427b2426f242692425f2425d242352422d2421d24209241ed241e1241cf241a924197241932418d241732416324157241512414b241432413d24139241312411f2411b2410f240fd240f7240e9240d9240d7240cd240bf240ad240a12409d240972407f24073240652405f2405b240552403d2402f2401f240192400123ffb23ff923fdb23fd123fc923fc523fbf23fb123f9923f9323f8d23f8323f7723f6f23f6323f5d23f5923f5323f3f23f3523f1d23f1b23f1523f0b23f0923efd23eeb23edb23ecf23ec323ec123ea323e9923e9123e8b23e8123e6723e5723e5523e4323e2d23e2b23e2723e2123e0923dfd23df523de923de523dcd23dcb23da923da123d9b23d9523d9123d8323d7723d7123d5923d4f23d3d23d3723d1f23d0d23cfb23cf923cf523ced23cd723ccf23cb923cb123cab23c9523c8323c6f23c6b23c5f23c5923c5723c5123c2d23c1123c0523bf723bf123be723bd523bcf23bcd23bc123bb723bab23b9323b8d23b8523b7b23b7923b7323b6123b4923b3f23b2d23b2523b1b23b1523b0f23afd23af123add23ac523ab323aad23a9d23a8f23a8b23a8923a8323a7123a6723a6523a5b23a5923a4723a4323a3123a2f23a2b23a1d23a0d23a0b239ef239e9239d7239c5239a52399f2399b2398f23987239712396b2395f2395d239592393b239392392d2392723917239112390f238fd238eb238e5238e1238c3238c1238b5238a92388d2388b238872387b2386d23869238672385d2384f238452383f23837238332382b23821238192380f23809237f7237ef237e5237d1237c52379b237972378923783237732376b23765237432373d237372372923719236f3236ed236e1236d5236c3236ad236a7236932368d236872367d236712366f236572364d23647236412362d236232361523603235f9235f7235f3235cf235c7235bd235b1235972358b235852357b235752356f235612355b2354f235452353d2351f2351b23513234f5234e3234d1234cd234c7234c1234b9234b32349d2349b2347f23471234612345f2344d23443234372342b2341d2341923417233ff233fb233dd233d5233c3233b7233b3233ab233a12338f233832337d23377233712335f2334b2332d233292332723323233212330b232e7232c9232c7232bd232a52329f2328d2327f2326d2326923263232512324b23225232092320723201231d9231d7231d3231cd231c5231bf231b5231af231a32317f23171231672315f23153231472313d2313523125231232310d23101230f9230e9230d5230d1230cf230bf230b1230a72309f23099230952308f2308d230812307b230752306b23065230532303b23035230292301b22ffd22fe522fe122fbb22fb722fb122f9f22f9d22f9922f9122f8b22f8722f5d22f4922f3722f2522f2122f0922f0722f0322ef522ed722ecd22e9122e8522e8322e7d22e7922e7322e6522e5b22e3b22e3722e3122e1922e1722e1322df922df522ddb22dcf22dc522dc322db322da722da522d8d22d7722d6b22d6922d5122d4122d1b22d1122d0f22d0922cff22cfd22ced22ce722cdf22cd922cd322ccf22cc922cc122ca522c8522c7522c6122c5b22c5522c4322c3722c2d22c2122c1522bf722bef22bd922bbf22b9d22b9722b8f22b8922b8322b7122b6d22b6722b5922b4f22b4d22b4722b2b22b1f22b1322b1122af322aed22ae922ae122ad722acf22ac322ab722aa722a9322a8922a8722a7522a7122a6b22a5d22a5322a2f22a2722a1d22a1b22a0922a05229f3229eb229e1229cd229c9229c7229c1229a3229972298d2298b22981229792296f2296d22967229632295522951229452293d22937229332292d2292122913228ef228e3228d9228c7228c5228bb228b9228a922895228832287f228652285b228552283b2282f2282922807227ff227fb227f5227e3227dd227d5227cf227c9227b9227b1227a7227a5227992278f2277d2277b22769227652274b22741227332272d22717227112270b22705226f1226df226bd226b7226b12268b226812266d226612265d2265b22645226432263f22627226252261f2261b2260d225fd225eb225e5225d9225d7225c5225bb225b9225ad225912258b225892258522577225732255f225552255322549225432253b225312252b2250d2250722505224f5224ef224e9224bd224b9224a5224a12249b2248722483224812247b22477224712245d2244b2243f224332242d224212241d22409223f9223ed223e7223d9223cd223c3223bd223af223a52239f223912238b223872237f2236f2235b2234f22327223252231922315222e9222df222d7222d3222cd222c1222bf222a7222a322291222832227d222732226b2225f222552223d2223722225222192220b221ef221e9221e3221db221d1221c9221bd221b7221b1221a12218f2218d2216b22163221592214d2214722145221332211b22111220f7220ed220e5220df220db220c3220c1220af220a52209f2209122085220812207b2206922067220612204f2204b22045220312202d2202722025220212201b220092200321fe921fc121fbf21fb321fa921fa121f7d21f7321f7121f6521f5321f4721f3b21f1921f0d21ee121ed721ecf21eb921eab21ea521e9321e8d21e8921e8321e7521e6f21e5921e4d21e4521e2f21e2d21e2921e0b21df321deb21de721dbb21db721da521d9721d9121d8d21d8521d7921d6721d5b21d5521d5121d4b21d4921d4321d3f21d3321d1521d0f21d0121cfd21ce521cdd21cd321cd121cc121cbb21ca721ca321ca121c9521c8521c8321c6d21c6121c5321c4f21c4721c3121c2b21c0b21c0721c0121bff21be121bd521bcf21bc521bc321bb321bad21b9f21b9b21b8121b7b21b7521b5f21b5d21b5721b4b21b4521b3921b1721b0f21b0921aff21ae521adb21ad521acd21ac721ab721ab521a9121a8d21a8b21a7921a6721a6321a4b21a3f21a3121a2b21a0f21a09219fb219f1219eb219e3219bb219b5219a7219a1219972197d2197921973219652195f219412192f21923219132190b21905218ed218e7218e3218dd218c5218b7218b1218ab218a721899218932188f218892187d2187b21869218572183f21839218232181721803217f9217f1217ed217e7217df217d9217c1217bb217b7217ab2179f2179d217812177f217752174521727217212171f2171b217132170d21703216f7216f5216ef216c1216b9216b3216af2169d2169b21691216892166d2166b2164921641216312162f216232161d216172160721605215f5215f3215d1215cb215c9215ad2159f2159b215992157d2156f215632155d21559215532154b215472153f215352152321521215172150f21505214ff214ed214e5214e1214d3214cf214cd214c9214bb214b5214a92149f21497214912148d214872147f214752146f214552145121445214372142d2141f214192140f21401213fd213f1213e3213cb213c5213af213a32139d2138521383213792136b213612135b2134d2132b2132921301212f9212e9212e7212db212d5212cf212b3212ab212a121295212772126b212652124d2123f212332122f21229212272121521211211f7211ed211e1211df211d5211c7211c1211bd211b7211b1211af211a9211a52119d21193211872116d2115721149211372112d2112b211272112521119211092110721103210f1210eb210df210dd210c7210b9210b5210b3210a1210972108521073210712106d210672105921049210352102b210292101d210192100d2100520fef20fdb20fcf20fbd20fb120fa520f9320f8920f8320f7520f6b20f6920f5f20f5720f4d20f2720f2320f0b20f0920f0520efd20ee720ed920ed320ec920ec320eb720eb520e9720e8520e7920e6120e5520e4b20e3320e2b20e1b20e1920e1520e0d20def20dd120dc520dc120dbf20dbb20db520d7120d6b20d6720d5920d4720d2b20d2520d1120d0120cff20ce320ce120cdb20cd720cd120cc520cc320cbd20cb720c9520c9320c8f20c7d20c7720c7120c6320c5320c4b20c4520c3f20c2f20c2120c1b20c1120c0920bf120bcd20bc920bc720bc120bbd20bab20ba520b9f20b9720b9120b6f20b6920b5d20b5b20b4f20b4b20b3d20b1f20af520af120add20ad320ac720ab520ab320aa920a9520a8920a6520a5b20a5520a4f20a4d20a4120a3b20a2920a2520a1920a1120a01209ff209dd209cf209c3209b7209a7209a52098f2097b20975209692094b209472093f209292091b2090f2090b20903208e7208e5208d9208cf208c9208c7208b7208a32089f2089d208972088d20885208792085d20851208432083f20831208252082120801207fd207f5207ef207e9207df207d1207cd207bb207af207a9207952077d2076b2076720761207592075520753207412072f2071d20717206ff206fb206f9206f3206e1206d12069b20699206952068f2068d206832067120665206632065d2065920651206472063b20635206272061d206172060f2060b20603205ff205ed205c3205bd205b5205b1205af205ab2059f205932058b2057520557205552054520539205332051f205132050f20509204fb204eb204e9204d9204cb204bf204bb204a7204a120497204912048920485204672044d204492043d2043720429204112040d20407203e7203db203d1203cf203b3203a120381203772036b20365203632035d20357203452033b20335203332031520309202ff202fd202d5202c7202c3202c1202bb202af202a52029f20293202812027f2027b20275202672025720239202372022b202212021b20207201fd201e9201d7201bf201b3201ad201a9201a120197201952017920177201712016d2016720155201352012b201232011d200f9200f5200ef200e7200e1200dd200c3200b3200b12009f200952008d20083200632004d200472003920029200272001d1ffff1fff71fff31ffe11ffcf1ffc31ffc11ffab1ffa51ff9d1ff991ff8d1ff6f1ff391ff2b1ff1b1ff191ff0d1ff011fefb1fef71fee31fedf1fed11fea91fe8b1fe851fe7f1fe791fe611fe5b1fe591fe531fe4f1fe491fe471fe3d1fe3b1fe1d1fe131fdf91fdf31fde31fddb1fdd51fdd11fdb91fdb31fdad1fda51fd991fd8f1fd871fd771fd6b1fd691fd5f1fd4b1fd411fd3f1fd3b1fd2d1fd271fd211fd031fcff1fce71fcdb1fcd51fcd31fccd1fcc11fcaf1fca31fc991fc971fc871fc7b1fc631fc4f1fc491fc331fc271fc1f1fc191fc151fc091fc031fbfb1fbeb1fbe51fbd31fbb31fbaf1fba71fba11fb911fb7f1fb7d1fb6d1fb651fb5f1fb3d1fb311fb0b1fb011fae91fae31fadd1fad51fac91fac51fab71faab1fa871fa6b1fa691fa5f1fa5d1fa471fa391fa351fa331fa2d1fa111fa031f9fd1f9f91f9f71f9ed1f9e51f9db1f9d91f9d31f9bd1f9b51f9b11f9a91f9a31f99f1f98b1f97b1f9791f9631f9511f9431f93d1f9211f90d1f9091f9071f9011f8fd1f8ef1f8cd1f8c71f8c51f8b91f8ad1f8a91f8a31f8911f8671f8611f85f1f8591f8491f8411f83b1f8251f8191f80d1f7ff1f7f31f7e91f7e11f7db1f7d71f7d51f7cb1f7c91f7bf1f7b71f7ad1f7ab1f79b1f7871f76f1f7691f75d1f7591f7451f7411f73f1f7331f72d1f6ff1f6f91f6ed1f6eb1f6cd1f6b51f6ab1f6a51f69d1f6971f6931f6911f6751f66d1f65b1f6571f64f1f6331f6271f6251f6091f6071f5fd1f5e91f5e31f5dd1f5d91f5d31f5cd1f5c11f5b51f5af1f59d1f59b1f58f1f5891f5851f5791f55f1f55b1f5551f5531f5471f5411f5371f5231f51f1f5111f5011f4ef1f4ed1f4dd1f4d51f4cb1f4c91f4bd1f4ad1f49f1f4991f4931f4771f4711f46f1f4631f4351f42f1f4211f4151f3fd1f3eb1f3e51f3cf1f3bb1f3b11f3a91f3851f3811f37b1f3731f3691f3631f35d1f34b1f3491f33f1f3251f3131f3031f2fb1f2f51f2ef1f2e51f2df1f2dd1f2d71f2cb1f2c11f2bf1f2b51f2af1f2a91f2a11f29b1f2951f2791f2771f2711f26d1f2671f25f1f25b1f23d1f2351f2291f2131f2051f1ff1f1f91f1dd1f1d71f1bf1f1ab1f1a71f18d1f1831f16f1f1631f1591f1451f1411f13b1f1391f12d1f1271f11d1f1111f10f1f1091f0f31f0f11f0e71f0d51f0bb1f0b51f0a31f09d1f0931f07f1f0691f0671f04b1f03d1f0391f0371f00d1eff71eff11efe51efdf1efcb1efc11ef8b1ef891ef831ef771ef6b1ef671ef3d1ef291ef251ef1f1ef171ef131ef0d1eeff1eef91eeef1eee31eedb1eebd1eeb11eea71ee951ee931ee891ee771ee571ee531ee4d1ee351ee231ee1d1ee1b1ee171ee111ee091edfd1edf91edeb1ede11edd51edbd1ed971ed8d1ed851ed811ed731ed6d1ed671ed631ed3f1ed311ed211ed191ed151ed131ed0f1ed031ecf71ecdd1ecc71ecbf1ecb31ecaf1ec9b1ec911ec7f1ec731ec5f1ec591ec551ec4f1ec471ec431ec3d1ec3b1ec311ec0b1ec071ebf51ebed1ebe91ebe71ebe11ebcb1ebc91ebbf1eba71eb7d1eb751eb6b1eb5f1eb5d1eb511eb391eb2f1eb291eb231eb151eb0f1eb0b1eafd1eaf71eaf31eae51eadb1ead31eac91eac71eabb1eab51eab11ea9d1ea971ea6f1ea631ea571ea451ea431ea391ea1f1ea0d1ea011e9f51e9ef1e9df1e9d71e9cb1e9c71e9bb1e9a91e99b1e9911e97f1e9771e9731e9671e9551e94d1e93b1e92f1e9251e9231e9171e9111e90d1e8ff1e8dd1e8d51e8cb1e8bf1e8bd1e8b91e8b31e8ad1e8a51e8871e87d1e8651e8591e84b1e83f1e83b1e8351e8331e8171e7f71e7ed1e7eb1e7e11e7b51e7af1e7971e7931e77f1e7791e76f1e76d1e7691e7631e7611e7571e7511e7431e7311e72d1e71f1e71b1e7151e7071e7011e6fd1e6e31e6d91e6b91e6a11e6971e6911e67f1e67d1e6711e6611e64d1e6491e63d1e6371e62b1e61f1e6111e60d1e60b1e5cf1e5cb1e5bf1e5bd1e5b71e5b31e5b11e5951e58f1e58d1e5891e5831e5751e5591e5571e5471e5351e5271e5211e5171e5151e50b1e4f91e4f31e4eb1e4e51e4db1e4d91e4c11e4b71e4a31e4751e4611e45d1e4551e44f1e44b1e4451e4311e4251e41b1e4131e4071e3ef1e3d71e3cd1e3b91e3b51e3ad1e3a91e39b1e38f1e38b1e36d1e3591e3551e3531e34f1e3471e33b1e3351e31d1e3131e30d1e3051e2f51e2ef1e2e31e2d11e2c91e2bf1e2bd1e2a11e29f1e29b1e2871e27d1e26f1e26b1e2651e2631e2571e2411e2391e22f1e2291e2231e21b1e20f1e2091e2051e1f31e1f11e1ed1e1cd1e1bb1e1af1e1ab1e1991e1851e17b1e1671e15d1e1511e1491e1431e1371e1211e1071e0f71e0f11e0e91e0d31e0cb1e0c51e0b31e0a91e0971e0891e07f1e0791e05b1e0531e04d1e0491e03b1e0311e0291e00b1e0071dff51dff31dfed1dfe11dfd71dfd11dfcb1dfc31dfa51df991df891df811df771df751df5f1df4d1df451df271df1d1df1b1def31def11dee71dee51ded31dec11debd1dea51de9f1de8d1de871de851de811de791de6d1de671de551de511de4b1de211de1f1de191de151de131ddfb1ddeb1ddd71ddd31ddd11ddbb1dda71dda11dd9b1dd971dd8b1dd771dd6b1dd611dd5f1dd5b1dd591dd3d1dd371dd251dd231dd131dd051dcf31dce11dcd51dcc51dcc31dcb91dcb71dcb11dcad1dcab1dca51dc9b1dc8d1dc891dc6f1dc6b1dc5f1dc5d1dc511dc4b1dc411dc351dc211dc1b1dc0b1dbfd1dbf31dbbd1dbbb1dba31db7f1db791db6f1db611db571db3d1db251db211db1f1db151db091db071daf71daeb1dae91dae31dad71dad11dacb1dabb1dab31daa31da9d1da951da8f1da7d1da6d1da671da611da5f1da4d1da3b1da231da191da171da0d1da071da051d9ff1d9f51d9ef1d9e91d9e11d9dd1d9cb1d9c31d9b71d9b31d9ab1d98d1d9651d95d1d9531d9511d9451d93f1d9331d9231d8f91d8eb1d8e71d8e51d8cf1d8bd1d8bb1d8b51d8af1d8a91d8a51d8911d8731d86f1d86d1d8691d8611d8571d8551d84b1d8431d8391d82d1d8271d81f1d8131d80f1d8011d7fd1d7f71d7f11d7eb1d7cb1d7bf1d7bb1d7ad1d7a31d7a11d7911d7891d7851d7731d7711d7651d75f1d7551d7471d7411d72f1d72b1d71f1d70b1d7011d6f91d6f31d6ed1d6e71d6db1d6bf1d6b71d6991d66f1d66b1d65d1d6511d64d1d6471d63f1d6331d61d1d60b1d5ff1d5eb1d5e51d5db1d5d51d5b71d5a91d59f1d5911d5871d5811d5751d5671d5631d55d1d5391d5271d5211d51b1d50f1d50d1d5031d4f11d4ef1d4e91d4d11d4cb1d4b91d4af1d4ad1d4a31d49b1d4911d4791d4731d4711d4531d4491d43d1d42b1d4291d41f1d4171d4131d4051d4011d3f51d3e71d3dd1d3db1d3cf1d3c31d3b91d3ab1d3951d3931d3891d3871d37d1d3771d36b1d3691d3651d3511d34b1d3411d33b1d3271d3111d30b1d3051d2ff1d2fd1d2ed1d2d91d2cf1d2c11d2971d2851d27b1d2791d25d1d2431d23f1d2191d20f1d2031d2011d1fd1d1fb1d1e31d1cb1d1c51d1c11d1bb1d1971d18f1d18b1d1851d1771d15b1d1591d1431d13d1d13b1d1311d12f1d12b1d11d1d1111d1071d0ff1d0f91d0f31d0bd1d0b71d0931d08f1d0811d07b1d0771d0751d0711d06b1d0591d04d1d03b1d02f1d0231d0111d00f1d0031cfe51cfdf1cfdb1cfd31cfbd1cfb51cfa31cf9f1cf991cf911cf8d1cf851cf691cf5d1cf5b1cf4b1cf3d1cf371cf2b1cf151cf0f1cf011cedd1cec71cebf1ceb91ceb51ce9d1ce971ce8b1ce891ce7f1ce731ce651ce611ce591ce471ce191ce051ce011cdf31cded1cde91cde71cdcb1cdc51cdc31cdad1cd9b1cd991cd931cd831cd6f1cd4d1cd411cd2d1cd291cd231cd1b1cd151cd111cce71cce51ccdb1ccd91ccd51ccc71ccb11cc9d1cc971cc8b1cc811cc7b1cc791cc751cc5b1cc511cc4f1cc491cc331cc311cc251cc1b1cc131cc0d1cc031cbfd1cbf71cbe31cbdf1cbd91cbcd1cbc71cbc51cbaf1cba91cba71cb9b1cb8b1cb731cb711cb491cb431cb3b1cb251cb231cb191cb0d1cb071caff1cafb1caf91cac31cabd1cab71cab31caa51ca8d1ca7d1ca7b1ca711ca691ca531ca511ca471ca3b1ca211ca151ca0b1ca031c9f91c9f71c9e71c9d91c9d31c9c91c9c71c9af1c9ab1c98d1c9871c97f1c9751c96d1c94f1c93d1c9331c9311c92d1c91f1c9191c9011c8fd1c8f51c8e91c8df1c8d91c8c51c8c11c8bf1c8bb1c8af1c8a71c8911c8831c8711c8611c85b1c8531c8431c83d1c8371c8351c80b1c8051c7fb1c7ef1c7e31c7d11c7cf1c7c91c7b71c7b11c79f1c7711c7631c7451c73b1c7391c7351c7331c71b1c70b1c7031c6f71c6ed1c6df1c6db1c6d51c6c71c6bb1c6a31c69d1c6931c6871c67f1c6751c6691c6451c6371c6311c62d1c6211c6131c60f1c5e91c5df1c5dd1c5d11c5c71c5bf1c5ad1c5a31c5911c58b1c5851c5831c5791c54f1c5491c53b1c5291c5131c50d1c50b1c4fb1c4dd1c4db1c4bf1c4bd1c4b31c4ab1c4a71c4a51c4a11c4951c4931c48d1c4891c47d1c4771c46f1c4631c45f1c4511c4471c4451c4411c43b1c4391c4331c42d1c4271c41d1c4151c40f1c3ed1c3df1c3cf1c3c91c3b51c3af1c39d1c3931c3911c38d1c3851c3731c3691c3611c35b1c3431c3391c32b1c30f1c30d1c3031c2e51c2dd1c2c71c2a31c2a11c28f1c2891c2831c27f1c2791c2771c26d1c2671c2651c24f1c23b1c2311c2251c2171c20b1c2011c1ef1c1db1c1d11c1cf1c1bd1c1b71c1b31c1ad1c19b1c1871c17b1c1751c1711c14d1c14b1c1451c1391c1351c11d1c1171c0fd1c0e11c0d51c0c91c0c31c0ab1c09f1c0911c08b1c0791c06f1c06d1c05d1c0551c0511c0491c0451c03d1c0371c0191c0031c0011bff71bfef1bfe51bfe31bfd91bfd31bfd11bfb91bfb51bfa91bfa71bfa11bf911bf8b1bf791bf731bf3d1bf371bf2f1bf291bf231bf131bef31bee71bec91bec31bea71be991be8f1be871be7b1be691be651be5d1be531be351be2d1be291be1b1be171be151be111bdf71bdf11bded1bddf1bdc11bda91bda31bd9d1bd991bd931bd7b1bd791bd6f1bd5d1bd511bd451bd3f1bd311bd2b1bd251bd1b1bd0d1bd011bcf51bcef1bceb1bce31bcb31bcad1bc9b1bc911bc851bc771bc731bc711bc611bc5f1bc551bc431bc3b1bc371bc351bc131bbf91bbef1bbd71bbd51bbb71bb9f1bb951bb831bb811bb691bb5d1bb591bb511bb3b1bb2d1bb1d1bb091bae71bae51badb1bad31bacf1bacd1babd1bab11baaf1ba871ba7f1ba511ba4b1ba3d1ba391ba251ba191ba151ba131ba0f1ba091ba071ba011b9fd1b9fb1b9f71b9eb1b9e31b9dd1b9d71b9c51b9c11b9bb1b9b91b9a71b99b1b9911b98f1b9831b97f1b97d1b9791b9731b9651b9531b9471b9371b92b1b91f1b9191b9171b9111b90d1b9051b8ed1b8db1b8cb1b8bf1b8a71b89f1b8931b8831b8771b8751b8651b8331b82f1b8171b8111b8031b7ed1b7db1b7d91b7cd1b7c71b7c11b7bd1b7bb1b7af1b79f1b77b1b7751b7611b74b1b72d1b7131b70d1b6eb1b6e91b6dd1b6d31b6d11b6cb1b6c71b6af1b6a91b6a31b6a11b6971b6851b67d1b6791b6771b6711b66d1b65f1b6551b64f1b6471b6351b6231b6191b60b1b6011b5f91b5ef1b5e71b5e11b5d71b5c51b5c31b5bd1b59f1b5931b57d1b5691b5651b5571b5511b54d1b52f1b5291b5151b4ff1b4fd1b4f71b4f11b4e71b4d91b4d51b4d31b4cd1b4b71b4af1b4a51b4a31b49d1b4971b4871b4751b4731b4691b4511b4331b42b1b4251b4191b4151b4071b3fb1b3ef1b3e91b3dd1b3d91b3b31b3ad1b3a11b3951b3891b3851b3831b37f1b36b1b3531b34f1b3471b3431b3311b30d1b2f31b2ed1b2e91b2db1b2d51b2c51b2a71b2a51b29f1b2951b27d1b27b1b2711b26b1b2571b2531b22d1b2271b2171b2111b20f1b2051b1ff1b1f31b1cd1b1c91b1c31b1b71b1b51b18d1b1811b1791b1671b1631b15b1b1551b14f1b14b1b1491b1451b13d1b1331b1211b11f1b10f1b1011b0e51b0e31b0dd1b0d71b0b91b0b31b0a11b09d1b08b1b0891b0771b0591b03b1b0371b0311b0251b01f1b0111b00b1b0051affb1aff51afed1afe91afe71afe31afdd1afcf1afc51afbf1afa71afa51af9b1af8f1af8d1af7b1af691af651af5f1af531af171af031aef31aef11aee71aed31aec91aec11aebd1aeb51aeab1ae9d1ae991ae8d1ae671ae511ae311ae271ae031adf51adef1adeb1ade31add71adc71adc11ada31ad891ad771ad711ad5f1ad591ad4f1ad491ad431ad3b1ad311ad231ad191ad171ad131ad111ad071ad051acfb1acef1ace11acdd1acb71acad1ac991ac951ac691ac5f1ac5d1ac471ac351ac331ac291ac1d1ac151ac0f1ac0b1abff1abeb1abe51abe11abcf1abcd1abc31aba91ab9f1ab9d1ab8d1ab8b1ab811ab791ab6f1ab551ab4f1ab4b1ab431ab371ab331ab2d1ab131ab091ab011aaf71aaf11aadf1aad31aac51aaad1aa9b1aa911aa8f1aa731aa711aa671aa5b1aa551aa531aa4d1aa411aa371aa2f1aa291aa111aa071a9f91a9ed1a9d51a9c91a9bf1a9ab1a9a71a9a11a99f1a9951a9931a98f1a9811a97b1a9751a96b1a95d1a9571a9531a9511a94d1a9451a93f1a91b1a9151a9031a8ff1a8f91a8f71a8e11a8d91a8cf1a8c31a8b71a8a51a8a31a8851a8691a8631a85d1a8571a82b1a81b1a80d1a8091a7fd1a7f51a7f11a7e51a7d71a7d31a7d11a7af1a7ad1a7a91a7971a7851a77d1a7711a75b1a7591a7471a73b1a7371a70d1a7051a7011a6ff1a6ef1a6e71a6d71a6c91a6bf1a6b91a6b31a6ab1a6a11a69f1a69b1a6931a6811a66b1a6631a65f1a64d1a64b1a6391a62f1a61d1a6091a6051a5f71a5ed1a5eb1a5e71a5df1a5cd1a5c31a5af1a5a51a5971a5931a57f1a5791a5691a5611a55b1a5511a5431a53f1a53d1a5331a50f1a5011a4fd1a4f11a4e31a4dd1a4c71a4c51a4c11a4b31a4ad1a4a71a4971a47f1a4791a4651a4591a4531a44f1a43d1a42b1a3f51a3f31a3d11a3cb1a3bd1a3b91a3b11a3711a35d1a3571a3531a34b1a33b1a32d1a30f1a3091a3051a2f31a2eb1a2db1a2c91a2c11a2bd1a2af1a2a31a2811a2731a26f1a25d1a25b1a2511a2451a23f1a23d1a2311a22d1a2191a20d1a1f11a1e31a1d31a1d11a1cd1a1c51a1b91a1a91a19b1a1971a17d1a1771a1731a16d1a16b1a1651a1471a1311a1231a11f1a11d1a1071a1011a0ff1a0fb1a0f31a0e71a0e11a0cf1a0cb1a0c51a0b91a0ad1a0a71a0a51a0a11a0991a08d1a0831a07d1a07b1a05f1a02f1a02d1a0291a0231a00519ff719fd519fd319fc919fc119fbb19fb119fab19f9d19f9719f8519f7f19f7b19f7519f6d19f5b19f5119f4f19f4319f3f19f3919f3319f2719f2519f2119f1519f0319eeb19ee919ee519edf19ecd19ecb19ec519eb319e9119e8b19e8919e7d19e7719e6719e3119e2f19e2319e1d19e0d19dff19df919df319def19de119dd719dc919db919db319dab19d9b19d8f19d8719d6519d5919d2919d2719d2119d1719d0519cff19ce519cdb19cd319cc919cc319cb519cb119c9319c8d19c8719c8119c5b19c5519c4519c3d19c3919c3719c2d19c2519c1f19c1b19c1319bfb19be919bdd19bbf19bb919bb519bad19ba319b9d19b9719b9119b8f19b7d19b7919b7319b6b19b6719b3d19b3519b2f19b2519b2319b1719b0d19b0b19afb19aef19ad519acf19ab719ab119a9319a8919a6f19a4d19a4719a3f19a3b19a2719a1b19a0b199ff199f9199f3199e5199d5199cf199bb199af199a519993199911997f1997b1996319961199551994b1994519939199371992719919199131990d1990719903198fd198f5198eb198e9198e5198d3198cb198bf198af1989519891198831987119867198651985f198591984f198411982b1981f19819198171980b197e1197cf197c9197bf197bd197b11979b19787197831977719775197691975f19759197331972f19729197271970f196f7196f3196ed196e1196d5196d3196bb196b7196b1196ab19699196971967b196751966f196611965519649196431963d19639196371962d1962b196211961f1961b1960f195ef195e9195df195d1195bb195a3195a11959d1958519583195791956b195591952b19517195131950719501194f5194e9194e3194db194c3194bd194a71949f19499194951948f19489194811947d19469194571943b1942f194211941b193ff193fd193f1193e7193e1193df193db193bd193b5193a5193971938b1937b19379193451933f193311930f1930919303192e5192d3192bb192b5192b3192af192a71929d1929b19289192831925f19259192471923719229192131921119201191ff191e1191dd191d7191cb191b9191ad1919b1918d19189191711916b191691912d1911719115191111910b190fd190f7190f3190d3190cf190c1190bb190a31909f19097190931908b190851907b190671906319061190511903d190331902519021190091900718ffd18fdf18fd718fc118fb918fad18f9d18f9b18f9518f7318f6d18f6b18f6118f5918f5518f4918f3b18f3718f3518f2f18f2518f1118f0518efb18ee918edb18ed718ed518ebf18ebd18eb718ead18eab18e9b18e8f18e8718e8318e7d18e7118e6f18e6318e5918e4b18e4518e3318e2918e2118e1d18e0318df718df118ded18de718dcf18dcd18dc918daf18da518d9d18d8b18d7518d7318d6d18d6918d5b18d5718d4518d3d18d3118d1f18d1518d0918cfb18ceb18ce318cdf18ccd18cc518cb918ca118c9d18c9b18c9718c8918c7f18c7d18c7118c6b18c6518c5b18c4918c3518c2b18c2318c1718c0718c0118bf318bef18be318bdd18bd518bcb18bad18ba718ba118b9f18b9918b9318b6518b5918b5718b5318b4d18b3f18b3518b2918b2718b1d18b1518aff18afd18af918af718af318ae118ad918ac718abb18aa318a9d18a9118a8718a7b18a7518a5d18a4f18a4918a4318a3f18a3118a2b189f5189ef189dd189d7189cb189c1189bf189b3189a11898b189851897d1895f1895b18955189411893d189291890d1890518901188ef188cf188c5188c3188b9188ab188a7188a51889f188951888d18883188751886b1885f188411883b1883318829188271881b1880b1880918805187f7187ed187d9187c9187c3187b7187af187ab1878d187751876f187611875d18757187491873918737187211870d18707186e5186d9186d1186cb186b3186a3186971869518683186791865918653186431863d18629186251861f18613185ff185f9185f5185ef185e9185e1185d1185cb185b7185b1185951858918587185811857d1857b185691855f185531854d1853b185271851b18517184fd184f9184f3184eb184e7184df184c9184c7184c3184a91849f1848d1846f184671845118449184451843f184311842b184271841518413183f5183d9183cd183bb183b9183b3183a9183a118397183771836d183651834d18343183411833d1833b1832f183251831f183111830b18307182ed182e1182cf182c9182c5182b7182b1182a51829318289182831827b182711826f1825f1825d18253182511824d182471823918235182331822118215181f9181f7181f1181db181d5181b1181ab181a91819d1819918197181811816d18167181511814f181431813d181251810d1810318101180ef180e5180d7180cb180bb180af180a9180a31809b180951808b1807d180731806b18067180551805318049180411802b1801718013180111800d17ffb17ff917fdd17fd117fcb17fb317fad17fa517f9f17f8317f5f17f5117f4b17f3517f2117f0917eff17ef917ee117edb17ed917ec317eb517eaf17ea917e9717e8b17e8717e7f17e5b17e5717e4f17e4517e4317e3917e3717e3317e3117e2517e1517dfd17dfb17df117deb17dc117daf17d9717d8917d7317d7117d4d17d4917d4717d2f17d2b17d2917d2317d1917d1117d0d17d0b17cf317ce717cdd17cdb17cb717cb317cad17ca117c9517c8f17c7517c6b17c6517c6317c5d17c5917c5717c2f17c1717c1517c0317beb17bd917bcf17bbd17ba317b9917b9317b9117b8717b8517b7f17b6717b5d17b4f17b3917b3117b0f17afd17aef17aeb17ae917ae517add17ad317acd17abf17ab917aa317a8f17a8b17a7d17a5917a5317a4f17a3b17a3717a3517a1f17a1d17a1317a0b17a01179fb179f5179ed179e3179e1179db179bf179b91799f1799b1799517983179591794d1794b179451792d179291790f17905178f1178ed178e7178df178d5178cd178c9178c3178bb178af178a3178911787917861178511784b17849178431782517821178191780d1780717803177e9177df177dd177d3177c7177b5177b3177a71779d1779517789177611774f1773b177351772b177111770d17701176f5176f3176e3176d7176d5176cb176b9176b3176ad176a71769317689176811767d176711764b176451763b176391762f1762d176271761d17603175f9175f3175eb175e5175e1175db175d5175a3175911758d1758517581175731756d1755d17551175491753d175331752b1752717513174fb174f7174ef174eb174e5174d3174d1174c5174bb174b5174a9174a117497174891746b1745f174551744f174371742f17429174231741d174191740717401173ff173f3173ed173e3173d7173d5173c9173b1173a71739b17387173831737d17375173711736f1736b1735f17357173331732d173211731b1731717311172f1172e7172e5172d5172bb172b7172a917299172811727f172791727517267172631725b17249172451723d17239172331721b1720717203171f5171e5171df171bb171b91719d171951718b17185171771716d171611715f171531714f1714d171431714117131171131710d170ff170ef170e9170e7170e1170db170d5170bf170bd170ab1708f1708d170871707b170771707117065170631705317041170351702d170151700b16fff16ff916fd916fc916fc716fa916fa516f9f16f9d16f9316f7f16f6f16f6916f6116f5116f3916f3716f2d16f1f16f1b16f1316f0f16efd16ef516ef116ee316ed916ed716ecd16ec516ec116ebf16eaf16e9b16e8316e7316e7116e5b16e4316e4116e2b16e1716e0716e0516df316dc516dbd16da716da116d8d16d7b16d7716d7516d7116d5916d5316d3f16d3916d3516d3316d2f16d2916d2716d1716cf316ceb16cdf16cc716cc116cbb16c9916c9116c8b16c8716c7b16c6716c6316c6116c4f16c4916c4516c4316c3916c3716c2d16c0f16c0316bfb16bf116bdf16bd316bcd16bcb16bb916baf16ba916ba116b9b16b9516b8316b7d16b7716b4916b4116b3b16b1f16b1d16b1716b0d16aff16af916ae316add16ac316abf16abd16ab916ab116a9f16a9516a8916a8116a7716a7516a6b16a5f16a5916a5116a4116a3316a2d16a2316a1b16a1516a0b16a09169ff169fd169f1169e7169e1169df169d3169cf169b1169a516999169971698d169871695b16957169491693f169331692d1692b1690f16903168fd168f1168ef168e3168df168dd168d9168d1168cb168c5168c1168bb168ad1689d16897168891686d1685b168531684d16849168431683d1683b1682b1681d16813168111680d167f9167ef167d7167cf167cb167b3167ad16793167891678116769167631675d167411673f16739167351672f16727167231671116705166e1166db166c1166bd166af166a5166a31669f16699166851667b1666d16669166551663f166371662b16619165f7165ef165e5165c7165bf165b9165b5165b31659516589165791656b165651654716543165411653d165291651f165131650516501164fb164f5164ed164e9164e7164c3164ad164a7164a11649b1649316475164711646b164651645d1643f164391642f1641b16417164111640f1640516403163f9163f7163f1163db163d9163c9163c7163991638b16381163751636d163611635b1634316333163251631f1631b1631516307162ef162df162d9162d1162c7162c5162b3162a9162a31627d1626b162551624f16249162371623516223162171621116207161fb161f9161e7161d7161b3161a5161a11619f1619b1618f1618316171161691616516147161451612716123161211611d1610b1610516103160f7160f1160c9160b1160a91609f16097160871607f16073160691605b16057160551604f1604b1603d16033160251600f1600915ffb15fe915fd915fd715fd315fcb15fc515faf15fa715fa315fa115f9b15f9715f9115f8515f7f15f7915f6b15f6715f5315f4315f3d15f3515f2b15f2915f2315f0b15ef915eef15ee915edd15edb15ed115ec515eb715eb315ea715e9f15e9915e5915e5115e4715e4515e3b15e3915e3515e2115e1b15e0b15e0315dff15dfd15df715ddf15ddb15dd915dbd15db715db115daf15da915d9d15d9315d8515d7315d6915d6315d5715d4915d4515d3715d3115d2b15d2515d1b15d1315cf115ce515cd715ccd15cb915cb515cad15c9515c8f15c8b15c7d15c7915c7315c6515c4115c3115c2315c1f15c1915c1315c0d15bff15bfb15bef15bed15be115bdb15bd115bbd15bb915bb115bab15ba515ba115b8915b7715b6915b5715b4715b4115b3315b2915b2315b1d15b1515b0b15af315af115aed15aeb15ae715ae115adf15ad915ad515ac315aab15aa515a9915a9115a6915a5b15a5715a5515a5115a4b15a4315a2115a1f15a0f15a0d159e3159cb159c1159b3159ad15997159951598f1596b159671595b1594d1593b15913159111590715901158ed158e1158c5158c3158b1158ad1589f15893158711586915841158351581d1580f15805157e5157d3157c7157c3157c1157b7157a9157a51579915797157871577b1576d157671574f15749157451573d1572d1571915703156fb156f5156f1156d7156c7156bf156bb156a9156a715695156911568b156831567f15677156611565b156591564f1564d156471563d15625156231561f156071560515601155fb155f5155f3155e3155dd155d7155d5155c3155b9155b11559315589155831557d1556f1556b155571553f155291551b155151551115503154fd154f1154ed154d9154d5154d3154b7154b5154ab154931548d1548b1546f1546d1545d154511544f154431543f1542b1541f1540915401153fd153e5153e3153d1153c5153b9153af153a71539b153911538f1538b153551534d15349153431533b153351531d152ff152f3152ef152e1152d7152c9152bf152b7152a5152a1152951526515263152471523b152331522d152211520b1520515203151ed151e5151db151cd151c3151bd151b5151a9151971518d1517f151751516d151631516115155151511514f1514515133151271511915115151131510f150fd150f7150f1150e9150e3150df150c1150b9150b5150a7150a31509b150911507f150791507315065150611505f150431503d150351500d1500b1500114ffb14fef14fe714fad14fab14f9514f8f14f8114f5d14f5714f5314f4d14f4714f4514f3b14f3914f2114f1514ef714ee514ed514ecf14ec714ebb14ea514ea314e9d14e8b14e8714e7b14e7514e7314e6714e6114e5d14e4914e4314e2d14e1b14e1314e0d14e0914def14ddd14dcd14dcb14dc714dbf14db514db314da314d8514d7914d7314d7114d5514d5314d4114d3714d3114d0b14cff14cfb14cf514ced14ce714cdd14cd114ccf14cc914ca714c9b14c8d14c8114c7514c6f14c6514c6314c5f14c5914c4514c3914c2d14c2314c1d14c1114bff14bf314bf114be714be114bd314bb714bb114b8714b8514b7b14b7914b5b14b4b14b4914b3914b3314b1914b0f14b0114afb14aef14ae914add14ad914ad314ac114ab314aad14aa914a9714a9514a6d14a4f14a4714a3514a2b14a2914a1d14a1714a1314a01149f3149ef149e9149e1149db149d5149cf149c5149b7149b1149a7149a5149991497d1497b1495f1495d14959149531494b14927149171490f14905148ff148fd148f3148e7148df148d5148d3148c3148af148a9148a31489f1489914879148631485d1485b148551484f148311482b148131480f14801147e3147dd147d1147c7147bf147b3147a11479d147911478314779147651474f147411473d14731147191470714705146f5146e9146cf146c5146b9146b7146a5146a1146991468d146871467b1466b14669146651465114629146151460f14603145f9145f3145ed145e7145df145d9145cf145c9145c7145bd145b71459d1458d1458b1456f14563145491454514543145391452b145211451f1451b14515145131450714503144e9144c1144ad1449d1449514491144851447f1447714473144671444f144411443b144351442514413143fb143e1143d7143cb143c9143c31439f143951437d1437b1436f14369143631435d1434b1434714345143291432714323143211430b142e1142db142c9142bb142b5142b1142a91429f1428b14287142811427f1427514263142611424b142431423d142371423314227142251421f14219141f5141d9141d3141c5141b9141af141ad141a3141831417d141671415b14155141411413d141371412f1412b141291411f141111410d14107140fb140f3140e9140dd140db140d114099140931408314077140751406f140651405d14059140571405314035140331402f1402114017140111400b1400913fff13fed13feb13fdb13fcd13fbd13fb713faf13f9913f8713f6d13f6913f6113f5513f4913f3f13f2b13f2713f2513f1913f0d13f0713f0313ef113eef13ee513edd13ed313ecb13ea113e9b13e9713e9113e8f13e8b13e7d13e7713e6d13e6513e3713e3113e1f13e0d13e0113df913ddd13ddb13dcf13dc913dc513dbf13db313d9b13d9313d8d13d8313d8113d5713d5113d4713d3313d2f13d2d13d1d13d1513d0b13d0513ceb13cdf13ccd13cc913cbb13cb513caf13c9913c9713c9313c9113c8713c7f13c7b13c7913c7513c6913c5d13c4313c3913c2513c2113c1b13c1513c0f13c0d13c0113bdf13bd113bc113bbf13bb313ba913ba313b9513b8f13b8b13b8913b7913b6d13b6b13b6113b4913b3d13b2f13b2b13b2913b2513b1f13b1d13b1113b0b13af513af313aed13ae313adb13ad713ab713aad13a9913a8f13a8113a6b13a6913a5913a5713a4113a3f13a2d13a1713a03139f1139eb139db139d5139c9139bd139b51399f1399713991139871397b1396f13969139671395d139511394f1393f139311392d139271391913915139131390d138ef138eb138cd138c7138b3138a7138951387f1387d138731386b138651385f1384713843138231381f1381d1381113801137fb137f5137e7137e3137e1137d5137cf137c9137c5137c3137b9137a1137991378d13753137511374d1374b137471373513729137111370f1370b13705136fd136f9136f1136e5136db136c9136c7136bd136b1136ab13685136791365b13649136431363f136331362713625136211361313607135fd135f5135e9135e5135d7135cd135c5135b3135af135a91359b135891357f1357d1356113559135531354d13537135311352f1352b135231351d13507134ff134ef134d7134c3134bf134b71348d13483134811345d1345113447134351342d13429134271341d1340913405133f7133e7133d9133d3133cd133c7133c3133bd133bb1339113381133791337313369133631333d13339133331331f1330f13301132f7132f1132eb132e9132d9132cd132cb132b5132af132ad132a1132971328f1328313267132651325b132411321f1320b13205131ed131e7131e3131dd131cb131c5131b3131a113199131951317b131711316f131631315d13157131531314d1313b131391312913115130ff130eb130e1130d9130cf130c1130b7130af1309f13099130911307f1306d130691304b130451302b13027130191300f12ff512fe912fe512fd712fcd12fc112fb312faf12fa312f9b12f9712f9112f8f12f8312f7912f7712f7112f5b12f4f12f4912f3512f3112f2b12f1712f1312f0512f0112efb12ef512eef12eed12ee712ed712ed112ec912ec512eb312eb112ea712ea512e9f12e8712e7712e6b12e6912e4712e4112e3912e2f12e2712e2312e1b12e0b12e0512deb12ddf12dd512dd312dcf12dcd12dc112dbb12db712db512d9d12d9112d8712d7312d6f12d6112d5512d5112d2d12d2512d1912d0d12cf712cf112ce512cdf12cd912ccb12cbf12ca312ca112c9512c8f12c7712c7112c6b12c5312c4912c4712c2f12c2512c1f12c1d12c1312c0112bed12be912be312bd512bd112bbd12bad12b9912b8712b8112b7b12b6b12b6912b5712b3f12b3b12b3512b2312b1112aff12afd12af912ae712adf12adb12acd12ac712ac112ab712aaf12a9912a8712a8512a7312a6312a5b12a5112a4f12a3712a2d12a0f12a01129fb129e5129e3129dd129d9129d3129c7129b5129af129831297f1297d12973129611295b12947129431293b129311292f12907128ff128e3128e1128dd128d7128d5128cf128cb128bf128a5128a11289b128891286b1285d1284d128391282d12815128111280b12805127fd127f7127df127d3127c9127bd127bb127b7127a9127a31279f1278b12785127791276d12763127611275b1273f1273912733127251272112715127131270d1270712701126f7126ef126d7126ad126a71268f1268b126891267f1267d1267112667126591265312649126411263b1262b126191260d12605125f5125e7125db125d7125d1125cb125c9125b9125ad125a11259f125991258d1257d125651254b12547125211251d12515125091250512503124cf124bd124b5124b1124ab12497124911248b1248712479124751246d124691245b1244f1244b124451242d1241b124131240912407123fb123eb123e9123df123dd123d9123d3123cb123bf1239d1237f1237312371123651235b1234d123471234112337123231231f123191230d1230b122f9122e7122d5122d1122c9122b3122ad122ab1228f1228d122891227b1227512271122531224d1224712239122351222f1222712211121f7121eb121e1121db121d9121d5121cd121c1121b7121b1121af121a51219f1219312175121731216d1215d12157121431213f1212b12125121211210f120f5120e9120df120d7120d3120b3120a91209b120951208b1208312079120771205f1205b120371202b1201d1201711fff11ff911fed11fe311fdd11fd111fcf11fc911fb311fab11fa511f8d11f8911f8711f7d11f7511f6f11f6311f5911f5111f4b11f3911f3311f2d11f0b11f0511eff11ef311eed11ed911ecd11ec911eab11ea311e9911e9311e9111e8711e7311e6f11e5d11e5711e4b11e3d11e2b11e1b11e1511de511ddd11db511dad11da711da111d8311d7711d6711d6511d5311d4f11d4d11d3b11d3511d3111d2511d1111d0d11cff11cf911cf511ce911ce311cdb11ccf11ccb11cc511cbd11cb911cb311ca711ca511c9b11c7711c7111c5d11c3f11c3b11c2311c1d11c1711c0f11c0311bfd11bf111be711be111bdf11bd511bc911bc711bc311baf11ba911ba511b8111b6f11b6711b6311b5511b3711b3111b2d11b2111b1511b1311b0d11aef11ae511abf11abb11aaf11aa111a9511a9111a7911a7311a5f11a5511a4f11a4d11a3d11a3b11a2511a2311a1f11a1d11a13119ed119e9119e7119e1119cb119ad119a7119a51199b119991198d11989119751196f1196b1195f119531193f11939119331192f119231191b1190b11905118fd118ed118e5118db118cf118c9118c7118bb118b5118a9118a31189d1188d118811187f1186d11861118511183d11827118211181f1181b118131180d117f7117ef117df117d1117ad117a9117911178b1177f1177d11771117671174f1173b11737117311172f1171d117131170d11705116fb116f5116f3116e7116dd116db116c3116bf116b9116b3116ad116ab116a5116a11169f116951167d116771165f1165d11659116511164511641116291161711603115ff115f9115f1115eb115e7115d9115cf115b1115a91159d115931157f1156f1156311557115551154f1154511543115391152d115271152511519115091150711501114f5114eb114df114dd114d3114c5114c1114bb114b9114a7114891147f1147111461114491143d114351141f1140b1140711401113ef113e3113dd113db113cf113bd113b7113ad113ab1139511389113811136b113651135911357113511133b1133911333113271131d11317112f9112ed112eb112e5112cf112b7112b1112a9112a511299112911127f11269112611125d112551124f1123f1123911237112271122511221112131120d111fd111fb111eb111e9111e5111df111d3111bf111b3111ad111a311197111831117911173111711116d1116711147111351112b11129111171110b110f5110e3110e1110d7110c9110c5110c3110bd110b1110931108711083110811106b110691104d110411103b1102d1101d1101510ff710fd910fb510fa310f7b10f7910f7510f7310f6910f6110f5b10f5710f5110f3f10f3710f3310f1b10f1910f0d10f0710f0310efb10edd10ed910ec510ec110e8f10e8b10e8910e7f10e7710e7110e6510e5310e4d10e4910e4710e2b10e1f10e1d10e1710e0710dff10df510dd110dcb10dc510da710da510d9b10d9310d8910d8110d6310d5310d3f10d3510d2d10d2710d2310d2110d1b10d1110d0f10cff10cd510cd310ccd10cb710ca910ca310c9f10c8d10c8710c8110c7910c6910c6710c5b10c4f10c4b10c3d10c3310c1f10c1910c0310bf510be510bd710bbf10bbb10bb310ba910b9b10b9510b8b10b8910b8310b7d10b7910b6110b5f10b5b10b5510b2f10b2510b1310aff10ae910ad710ab910ab710aa510a8f10a8310a7b10a7510a7110a6f10a4b10a4110a3310a2d10a1110a0f10a03109f7109e7109db109d5109c9109b710999109931098b1097f109791097510967109631095d1095b109571093d109331092b1091b1090d10903108f5108eb108df108d9108cd108c7108c1108b3108af108ad108a71089d108951088b1087d108731085f108431082f10823108171081110805107fb107f9107ef107e7107db107d1107cb107c3107b7107ab107a5107a110799107951077d107771076910765107631075d1075310751107471073f10729107151070f1070b106eb106d9106c9106c7106bd106af1069f10693106911068d1068b10675106731066d106611065510651106451064310639106311061f1060710601105f5105f1105e9105e3105d9105cd105bb105a11059d1058f10585105831057f105731056b1056710549105431053d1052f10525105231051910505104f9104ed104e7104cb104bf104bd104b3104ad104a1104991048d104891047b1045d10453104451043910429104211041b1040b10409103f9103ed103e5103e1103db103cd103c3103bb103a31039f10399103911037f1036d103631034f103491034510339103371032b1032710321102fd102f5102df102bf102ad1028f102831027d1027910271102591023d1023b1023710229102231021710213101ff101f9101f5101ed101c9101bf101bd101ab101a51019f1018910187101811016b101591014b1013b101331012f1012d101271012310111100fd100f1100e1100c3100c1100b7100b5100b1100ab100a5100a3100971008d10079100731006f100611005d10051100491003f100331002d1002b1001b100151000f1000710003100010fff10ffef0ffd90ffc70ffa90ffa70ff9d0ff8f0ff8b0ff850ff7f0ff710ff650ff5b0ff4d0ff490ff2f0ff2b0ff1d0ff0d0ff070fef50fef30fee90fed70febd0feb30fe9f0fe9b0fe950fe930fe8f0fe7b0fe750fe690fe630fe5f0fe570fe4d0fe4b0fe410fe2f0fe270fe1d0fe090fe050fe030fdf30fdeb0fde50fdc90fdb70fda90fd9f0fd990fd970fd850fd7b0fd6f0fd6d0fd670fd550fd510fd310fd2b0fd190fd0f0fd0d0fcfb0fceb0fccd0fcc50fcb50fca70fc9b0fc970fc950fc790fc730fc6d0fc650fc610fc590fc4f0fc430fc410fc370fc290fc010fbf30fbe90fbe30fbc50fbc30fbb70fbb10fb930fb8f0fb7d0fb750fb4d0fb470fb3f0fb2f0fb2d0fb1b0fb170fb0f0faed0fae70fadf0fad90fabd0fabb0faab0fa9d0fa990fa970fa7b0fa6d0fa5b0fa510fa430fa3f0fa250fa210fa130fa0d0fa070f9fd0f9e90f9cd0f9b90f9a90f9a30f99d0f9770f9710f96d0f9610f95f0f94f0f9410f93b0f9370f9310f9250f91d0f9110f8ff0f8f90f8ef0f8e70f8dd0f8d70f8d10f8cb0f8c90f8b70f8b30f8ab0f8a10f89f0f88d0f8810f87b0f8770f8710f86f0f8650f8630f8590f8470f8350f82d0f8270f8210f80b0f8050f7ff0f7f10f7eb0f7e70f7d30f7cf0f7bd0f7bb0f7b10f7a50f79f0f79d0f7910f7870f7810f7790f7730f7690f7630f7550f7510f74f0f7430f7310f72d0f70f0f7090f6eb0f6df0f6dd0f6cb0f6ad0f69b0f6970f6890f67f0f6790f6670f6610f65b0f6530f6370f6350f60d0f60b0f6070f6050f5fb0f5f90f5db0f5d10f5cf0f5c90f5b70f5b10f5990f5950f58d0f5830f56b0f5630f5510f5470f5350f5290f5210f5170f50b0f5030f4ed0f4df0f4db0f4c30f4bd0f4af0f4a90f4a30f4990f48b0f4850f47f0f4750f4630f4550f44b0f4450f42b0f4250f4210f4130f40d0f4090f4030f3fb0f3d70f3d10f3c10f3af0f38f0f38b0f3770f3730f3670f35f0f35b0f3590f3410f3190f30b0f3050f2ff0f2f90f2ef0f2ed0f2db0f2bf0f2bd0f2b90f2b30f2b10f2a70f2930f2810f2770f2690f2650f25f0f2570f2410f23b0f2330f2270f2230f21d0f21b0f20f0f2090f1fd0f1ed0f1e70f1d50f1b70f1af0f1a50f1930f18d0f17b0f1750f1550f13d0f1370f1210f11b0f1150f1070f0f70f0f10f0e90f0e30f0d90f0d30f0cb0f0c50f0bf0f0bb0f0ad0f0a90f0a30f08f0f0790f0770f0710f06b0f0670f04f0f0470f0430f0350f02f0f02b0f01f0f01d0f0170f0010efe90efe10efdb0efc50efc30efb30efad0ef9f0ef9b0ef950ef930ef710ef6b0ef630ef4d0ef450ef2f0ef270ef1b0eef10eee10eedf0eed50eec90eec10eeab0eea30ee810ee7b0ee730ee670ee630ee4f0ee490ee210ee190ee0f0ee090edfb0edf70edf50edf10ede50ede30edd90edd70edc50edbb0ed950ed8b0ed790ed6b0ed650ed5b0ed590ed550ed410ed3d0ed370ed2f0ed1f0ed110ed070ecf50ecf30ece90ece70ecdd0ecd70eccf0ecc90ecc30ecbf0ecb90ecad0ec7b0ec6f0ec690ec5d0ec510ec4d0ec290ec210ec1b0ec0b0ebfd0ebed0ebdf0ebd50ebc10ebb70ebb10ebab0eb9d0eb850eb810eb6f0eb630eb610eb5b0eb3f0eb390eb310eb090eb070eb010eaf50eaeb0eae50eadf0eacb0eac70eac50eabb0eab90eab30eaad0ea890ea850ea7d0ea710ea6d0ea5f0ea4d0ea430ea350ea2f0ea190ea110e9ef0e9e70e9d70e9b90e9a10e9950e98f0e9830e97b0e9690e9630e95f0e9510e94b0e93b0e9330e92d0e9170e9150e90f0e90b0e9030e8ed0e8eb0e8e50e8e10e8db0e8bd0e8af0e8a90e8a50e8930e8790e8750e8690e8510e84f0e84b0e83d0e8370e8330e8310e81b0e8190e80f0e8070e8010e7fb0e7f10e7e90e7df0e7dd0e7d70e7cd0e7c50e7910e7890e77f0e76b0e7670e7610e7550e7530e7490e7470e73d0e72f0e71f0e7170e70d0e7050e6f30e6ef0e6e90e6e30e6d50e6cb0e6c50e6bd0e6b70e6ad0e6ab0e6950e68f0e68d0e6830e6810e6750e66f0e6630e6570e6530e63f0e6390e6290e6210e61d0e61b0e6150e6110e6090e5cf0e5a50e5a30e5930e58b0e5850e5750e56d0e5670e5570e54b0e5450e53f0e5370e5250e5210e5070e4f50e4eb0e4e90e4d30e4cd0e4c70e4b50e4af0e4a90e48f0e4710e46d0e4550e4530e4490e4470e43b0e4310e42b0e4230e4190e4170e40b0e4010e3ff0e3fb0e3e10e3d10e3c90e3c50e39f0e3830e37d0e3770e3750e3690e3630e35f0e3570e3510e34d0e33b0e3390e3290e3270e3230e3110e2ff0e2fd0e2f30e2d90e2d30e2cd0e2c90e2c10e2bb0e2af0e2ab0e29d0e2870e2790e2750e25b0e2570e2430e23d0e22d0e22b0e2190e2030e1fd0e1f70e1ef0e1e50e1d10e1cb0e1c10e1bf0e1bb0e1b50e1ad0e1970e1890e1830e17f0e1770e1710e16d0e1610e1590e14f0e1430e1350e1310e1290e1250e1010e0f90e0f30e0e30e0d70e0d50e0b90e0b70e09f0e0950e08f0e07b0e0710e0530e0450e0350e02d0e0270e01d0e0170e0050e0030dff30dff10dfd50dfc70dfc30dfb70dfb50dfab0dfa30df990df870df850df730df690df670df5b0df550df4b0df3d0df370df330df2b0df1f0df130df090df010def50def10dee30ded70ded10decd0dea70dea10de9d0de970de830de7d0de770de6d0de610de5b0de590de4f0de4d0de410de3d0de3b0de290de190de0b0ddfb0ddf50dded0dde90dde70ddcf0ddcb0ddc50ddbf0ddab0dda10dd9b0dd890dd870dd7d0dd6f0dd690dd5f0dd570dd530dd390dd350dd230dd170dd150dd0f0dcf90dcdf0dcd50dcd30dccf0dcc70dcbd0dcb70dcb50dca90dc9f0dc9d0dc990dc930dc850dc7b0dc750dc6f0dc610dc510dc490dc3f0dc390dc310dc270dc0d0dbf70dbeb0dbcd0dbcb0dbc70dbb90dbaf0dbad0db910db8f0db850db730db6b0db670db550db430db3b0db310db250db230db1d0db170db110daf50dae90dae70dac90dac30dabd0dab30da9f0da8d0da7d0da7b0da770da710da5f0da5d0da590da510da3f0da290da230da1d0da150da0f0da0b0da090da050d9ff0d9f70d9f10d9eb0d9d30d9b50d9a90d9a50d99f0d9910d98b0d9810d9790d9730d96f0d96d0d9570d9510d94f0d9450d9430d9390d9330d9250d91b0d8fb0d8f50d8e90d8d70d8cd0d8bf0d8ad0d8a10d8910d88f0d8730d8670d8550d84d0d8370d82f0d82b0d8290d8250d8230d8110d7fb0d7db0d7d10d7cb0d7bd0d7b30d7b10d7ad0d7a70d7a10d7830d77b0d76b0d7570d74d0d7450d73f0d7270d7210d7150d7110d70b0d7090d6ed0d6e10d6d90d6c70d6c30d6bd0d6af0d6a50d69d0d6870d6850d67b0d6610d65d0d6550d6430d6310d62d0d60f0d6030d5fb0d5f50d5ef0d5df0d5c70d5c10d5b90d5b50d5970d5910d58b0d5770d5670d5650d55f0d5590d5490d5370d5350d5310d5230d51f0d5130d50d0d50b0d4f90d4f50d4e70d4e30d4e10d4dd0d4c50d4b10d4ab0d4a50d4950d4930d48d0d4890d4830d4810d4690d4630d45f0d4590d44b0d43b0d4330d42f0d4270d4150d40f0d4050d3fd0d3eb0d3c90d3b10d3a50d3970d3930d3870d37b0d3750d3690d3550d34b0d3430d32b0d3210d3150d2fd0d2fb0d2f10d2e90d2e30d2c70d2bf0d2b30d2a70d2a30d29d0d28b0d2890d2830d27f0d2790d2650d2610d2590d2470d23b0d2350d21f0d2170d2110d20d0d1ff0d1e30d1d70d1d50d1c30d1bd0d1b10d1990d1950d1870d1810d17d0d1770d1710d16b0d1690d15d0d1590d1570d1410d12f0d12d0d1170d1030d0ff0d0e70d0cd0d0c10d0bd0d0ab0d0a30d09f0d0990d0850d0810d06f0d0690d04f0d04b0d03d0d0330d0210d01f0d0150d0130cff70cff10cfef0cfd10cfcd0cfc50cfb50cfb30cfa90cf9d0cf9b0cf890cf7d0cf790cf6d0cf650cf610cf5f0cf550cf4d0cf3b0cf370cf190cf0b0cf070cef50ceed0cee70cee30cedd0ced70cec90ceb70cea70cea50ce990ce930ce8f0ce7d0ce7b0ce650ce510ce4d0ce470ce2f0ce210ce150ce0b0cdfd0cdf70cdf10cde70cde50cdd90cdd30cdc10cdbb0cd9f0cd970cd930cd810cd670cd630cd5b0cd570cd510cd490cd3f0cd3d0cd310cd250cd1f0cd150cd090cce90cce50ccd10cca70cca30cc9b0cc910cc8b0cc890cc610cc590cc4d0cc430cc410cc2b0cc230cc1d0cc190cc0d0cbff0cbe90cbdd0cbd70cbd50cbd10cbc30cbb90cbb30cb9f0cb990cb870cb710cb650cb630cb590cb530cb3b0cb350cb290cb170cb090cb050cb030caed0cae50cad90cac90cac30cabb0cab50ca9f0ca9d0ca930ca8d0ca7f0ca750ca730ca690ca5b0ca550ca4b0ca390ca370ca250ca090ca070ca010c9eb0c9e30c9df0c9d90c9cb0c9bf0c9b50c9af0c99d0c9970c98f0c9890c97d0c9790c96b0c95f0c9530c9410c93d0c9370c92f0c91f0c9190c9170c9110c9050c8f90c8ef0c8ed0c8e70c8e30c8dd0c8db0c8d50c8cf0c8b70c8a10c8950c8930c88f0c88d0c8810c86b0c8570c8530c83f0c8390c8290c8270c81d0c8110c8030c7ff0c7fd0c7f90c7e10c7d50c7cf0c7c10c7bd0c7bb0c7a50c77f0c7750c7730c7670c7630c7570c7390c7310c72d0c71b0c7190c70d0c7070c6f10c6eb0c6dd0c6cd0c6cb0c6b90c6b30c6a90c6a10c6970c6910c6850c6650c6590c6550c64f0c6410c6350c6230c6130c5fb0c5ef0c5db0c5d70c5c30c5a70c5a10c59f0c59b0c5950c5770c5750c56f0c56b0c55f0c5510c5470c5410c51d0c51b0c5090c4f70c4f10c4eb0c4d30c4cf0c4c90c4bb0c4b70c4a50c49d0c4990c4910c4870c4730c46f0c4610c4570c4550c4370c4330c42d0c41f0c4010c3ef0c3e90c3e30c3d30c3d10c3cb0c3c70c3bf0c3b50c3ad0c3a70c39d0c3950c3850c3830c37f0c3710c3670c3650c34f0c3490c3470c3250c3170c3130c3110c3070c3010c2ff0c2e30c2d50c2cf0c2bd0c2b30c2a70c29f0c2930c28f0c2890c27d0c27b0c2770c25d0c2530c24d0c24b0c23f0c22f0c2210c2110c2050c2030c1ff0c1e70c1e10c1db0c1cd0c1c30c1bd0c1970c18d0c18b0c1810c17b0c1790c1730c15b0c1490c1450c1370c1330c12b0c1190c1150c1090c1030c1010c0f10c0ef0c0d90c0d70c0d30c0bb0c0b50c0b30c09b0c0910c07f0c07d0c06d0c0650c0470c03b0c0370c0310c02f0c0290c0190c0130c0110c0050bff30bfe30bfe10bfdd0bfd50bfcf0bfb90bfad0bfa10bf930bf8d0bf890bf870bf7b0bf710bf6b0bf5f0bf5d0bf4d0bf390bf330bf0b0bef90bef30bee70bee50bedb0bed90becf0beb70beb50beb10bea90be9f0be930be8d0be8b0be7f0be790be750be6f0be5d0be5b0be270be250be210be150be090be070bdef0bdeb0bde30bdd10bdcd0bdbb0bdb30bd9d0bd9b0bd950bd8f0bd8b0bd710bd6b0bd670bd610bd5f0bd590bd4f0bd410bd350bd1d0bd190bd170bd0d0bcff0bcf30bce10bcd50bcd10bcb90bcb70bcab0bc990bc8f0bc830bc770bc6f0bc5d0bc450bc410bc3b0bc330bc230bc1d0bc030bbf90bbf70bbed0bbdb0bbcf0bbc90bbb10bb9d0bb970bb910bb6d0bb690bb610bb5b0bb4f0bb4b0bb430bb3d0bb2d0bb270bb1f0bb090bafd0baf10bae30badd0bacb0bac10babf0bab50baaf0baa30baa10ba7f0ba7d0ba790ba650ba610ba5f0ba550ba530ba410ba2b0ba290ba250ba170ba0d0ba070b9f90b9ef0b9e70b9dd0b9d10b9cb0b9b70b9ad0b9a70b9a10b9990b9930b98d0b9890b9830b9630b9510b9470b93b0b9390b92f0b91d0b91b0b9150b9030b8f90b8f70b8eb0b8d50b8cd0b8c70b8c10b8bd0b8b70b8af0b8a50b8930b8850b8750b8670b8550b8390b82d0b82b0b8270b8210b8190b8130b80f0b8070b7f50b7ef0b7d30b7d10b7cb0b7c10b7a90b7950b7910b76d0b7550b7470b7350b7290b71d0b7130b70d0b7050b6ef0b6ed0b6e30b6e10b6db0b6d70b6b30b6b10b6a50b69f0b69b0b6870b6830b66f0b6630b65f0b6590b6570b6470b6390b6330b62f0b6290b61b0b6090b5ff0b5fd0b5ed0b5e70b5df0b5d50b5bb0b5af0b5ab0b5a30b5990b58d0b5870b5790b5730b56f0b5690b5670b54b0b53f0b52d0b50f0b50d0b5010b4f70b4e50b4e30b4dd0b4c70b4c10b4bf0b4b50b49d0b4950b48b0b4770b46b0b4670b4650b45b0b4490b4430b43d0b4350b4170b4130b40d0b40b0b3f90b3ed0b3e30b3e10b3cb0b3c50b3a50b39b0b3930b3870b3810b37d0b3770b3450b33f0b32d0b3270b31d0b3110b3090b3030b2ff0b2fd0b2f90b2d30b2c70b2c30b2bd0b2b70b2a90b28b0b2810b27b0b26d0b2690b2630b25b0b2490b23f0b22d0b21f0b2150b2130b2010b1f50b1f10b1e50b1dd0b1d30b1bf0b1b90b1b30b1a90b17f0b1790b1730b1650b15b0b14d0b1410b1310b11f0b11d0b1190b1110b1070b1050b0fb0b0ed0b0e90b0e10b0cf0b0cb0b0bf0b0b10b08d0b0870b07d0b07b0b0690b0530b0510b04b0b0470b0410b03f0b01b0b0150b0050affd0afd50afcf0afbb0afb70afab0afa30af9f0af990af8b0af7f0af750af6d0af5d0af570af4f0af430af330af2b0af270af130af090aefd0aef50aee90aee50aee30aed10aec50aeb90aea70ae9d0ae9b0ae8f0ae8b0ae710ae6b0ae670ae610ae590ae4f0ae4d0ae490ae2b0ae230ae130ae050adff0adf90adf50adf30ade70addb0add50add10adcb0adc30ada50ada10ad810ad650ad5f0ad5d0ad530ad450ad3f0ad050acf90acf70acf10aced0aceb0ace70ace10acd90acbd0acaf0acab0aca90ac9d0ac930ac8b0ac7f0ac630ac610ac5b0ac570ac4f0ac450ac390ac370ac270ac1b0ac150ac090abfd0abfb0abf50abf10abdd0abd70abd30abc50abc10abbb0abb90abaf0aba70ab9d0ab890ab730ab710ab5b0ab4d0ab190ab110ab0d0ab0b0ab070ab050ab010aaef0aae90aac90aac50aabf0aaab0aa950aa8d0aa830aa810aa710aa6b0aa5d0aa590aa570aa4d0aa470aa3b0aa390aa350aa170aa150a9fd0a9eb0a9df0a9d90a9c10a9bb0a9b10a9a30a9930a98b0a9870a9850a97f0a9430a9390a9370a9310a91b0a9130a9070a8fd0a8e50a8d70a8c70a8c10a8b50a8a90a8970a88f0a87d0a86d0a85f0a8550a83b0a8370a82b0a8290a81d0a80b0a8050a7fb0a7ed0a7e30a7d70a7d10a7c90a7bf0a7b90a7b10a7ab0a7950a7930a76f0a76b0a7650a7590a7570a74d0a7450a72d0a7290a7230a7150a70f0a6ff0a6f70a6f10a6e70a6df0a6d50a6cf0a6cd0a6c90a6c10a6bb0a6b50a6ab0a6990a6930a6910a6730a65d0a6510a64b0a6490a63d0a6250a60d0a6030a5fb0a5f70a5e90a5e30a5df0a5dd0a5d90a5d30a5cb0a5c50a5c10a5a90a5a70a5a30a59d0a5970a58b0a5850a5770a56d0a5610a55b0a5530a5430a53b0a5350a52b0a5290a5110a4ff0a4f30a4ef0a4ed0a4e10a4d50a4d10a4cb0a4c50a4c30a4b90a4ad0a49b0a4930a4750a4690a4630a4590a4570a44d0a43b0a4270a4230a4210a41d0a40f0a3ff0a3fd0a3f10a3e70a3e50a3e10a3db0a3d50a3c70a3b70a3af0a3a90a3a50a39f0a3970a3870a37b0a3790a3730a3550a3510a3490a3310a32b0a3210a31f0a3090a3010a2f70a2d70a2d10a2c50a2bb0a2b30a2af0a2a90a29b0a2950a2910a28b0a2890a2830a27d0a2790a26b0a24d0a2470a2430a2310a22f0a2290a2230a2130a2070a1fb0a1ed0a1e30a1c50a1c30a1b70a1ad0a1ab0a1a50a18d0a1870a17d0a1750a1530a1410a1350a12f0a1290a11b0a1110a10f0a10b0a1050a0fd0a0f30a0f10a0e50a0df0a0db0a0d90a0c90a0bd0a0b70a0b50a0ab0a09d0a0990a0790a0750a0610a05b0a0570a04f0a03f0a0390a0330a0210a00d0a00109ff509feb09fe509fdf09fc709fc109fb309faf09fa309f9509f9109f8f09f8909f7d09f7709f7309f6d09f6109f5309f4309f3b09f3709f2f09f2309f0509efb09ef909ef509ebf09ebd09eb309ea109e9509e8f09e8709e8109e6f09e5f09e5309e5109e4709e3b09e3309e2d09e2709e2309e1709e0b09df109ded09deb09de709dc309da909da509d9f09d9709d6109d5b09d5509d3d09d3109d2d09d2709d1509d0109cfd09cf109ce909ce309cd909cd709cc109cbf09cbb09caf09ca309c9d09c9709c7f09c6709c6509c5f09c4d09c4909c3509c2f09c2b09c2309c1109c0109bf909bdd09bcf09bcb09bc509bbd09bb709bb109ba709ba109b9f09b9509b9309b8d09b7709b6f09b6309b5909b5109b4509b3509b2f09b2709b1d09b1709aff09af709af309aeb09acf09ac709ac309ab709a9d09a9109a8b09a7f09a7509a6109a5709a5509a4f09a4b09a2509a1b09a1309a0f099fb099f1099e5099d7099cd099cb099c7099bf099af099ad0999b0999509991099850997d099530994909947099410993d0993b09931099290991f099170990d098fb098f9098f5098e3098dd098cf098c9098c3098bf098b9098b1098a70988709883098810986f0986b09851098410983b0982f09829098150980b0980909805097f7097eb097d9097d3097cd097c3097b7097b1097a509793097870977f0976f0975d0975b0975109749097430973909737097330972b09725097150970f0970d096fd096fb096ef096e5096d3096d1096cb096c1096a9096a7096a10969d0968f096650963d0963b09635096310962f0961f095f9095e9095e3095cf095bd095b9095b7095b1095ad0959f0959b0958f0958909581095750955f0955d095570954b09539095350952d0952709521095170950909505094e7094e1094c3094b5094a50949f094970947b0946d0946909467094630944f0944b094450943f094130940909401093f7093ef093e5093dd093d7093c7093b5093b3093a709397093950937309355093430933d0933b0931f09319093110930b09301092f3092e7092d7092d5092cb092c5092c3092bf092b9092ad092ab092a1092990928d09287092830927d09275092710926b0925709247092410922f092210921509203091f9091f3091f1091ed091db091d9091c9091c1091bd091bb0919d09199091850917b0916709161091510914f091450913d09133091270911309103090fd090e9090df090c5090c1090b9090af0909d0909b090950908b09085090730906d090530904f09043090410903b09037090310902509023090170900d0900708ff908fef08fe108fd508fc908fb908fb708fb308fad08fab08f9f08f9908f8d08f8308f7108f6908f6508f5908f5308f4b08f4508f3f08f2d08f2308f1d08f1508eff08ef708eeb08ee708edb08ed308ecf08ec708ebd08eb108eaf08eab08e9108e8d08e7f08e7908e7508e7308e6908e6308e5108e2508e1f08e1508e0108df708df508ddf08dd908dd308dcb08dc508db508dad08da708d9b08d9108d8508d7908d7108d5f08d5b08d4108d3708d2908d2308d0d08d0b08d0108cf308ce908ce308cdd08cc508cb108cad08cab08ca708c9f08c9908c8f08c8908c8108c7b08c6f08c5d08c5308c4708c3b08c3908c2708c1d08c1708c0b08bff08bfd08bf708be108bdb08bd908bd508bbb08baf08ba908ba308b9308b9108b5d08b5708b2108b1308b0d08b0908b0708af508af108ad708ad108acd08acb08ac708ac108ab508ab308aa308a8508a7908a7708a6d08a5f08a5b08a4f08a4908a4108a3508a2308a1908a0b089ff089fb089f5089ef089db089d1089cf089c3089b9089b30899b08995089810896308957089510894d08945089390892d08927089230891b089110890b08909088fd088f3088ed088eb088d3088cf088a50889308891088850887b088670886108851088430883d08837088210881f0881b0881908803087f7087dd087cb087c7087c5087bb087b3087a9087a10878f087850877f08777087710876b0875b0875908747087350872f0872b0871f0871d08717086f5086ef086e9086d7086d1086cf086c5086c3086b7086b3086a7086a508699086870867d08675086630864d086410863f086390862f08621086170860f08609085ff085fd085f9085eb085e1085db085d5085d3085cd085b7085a9085a5085a3085870857b0856f0856d085630855d085510854f0854b0850d08509084f7084f1084ef084e3084cd084af084a908495084910848b084830847708465084610844f08447084410843b0842508423084130841108405083ff083ed083e9083e7083dd083d7083d5083cb083b9083b1083a70838f0836f08369083650835d0835708353083510834d083410833f08335083330832d08329083210831b0830b082fd082f9082f1082df082d5082cf082c7082bd082b5082b10829308285082810827b0826f082610824f0824908245082430823f0823308231082250821f082150820908207081df081c7081bb081b3081af081a70819d0819b081890817f0817d0815f0815908153081430813b081310812f0811d081190810d08105080ff080f5080e7080e1080db080d7080cb080c9080bd080ad080ab080a5080950808f0808d08077080650804b08047080410803f08023080210801d080150800f0800b0800307fed07fcf07fcd07fc907fc307fb507faf07f8d07f8707f7907f6d07f6307f6107f5b07f4b07f4307f3d07f3907f3307f3107f1907f1507f1307efb07ef707ef107eeb07edf07ed307ebb07eb907ead07ea707e9d07e9b07e9107e7d07e7907e7307e7107e6b07e6707e6107e5507e4707e4307e4107e3507e2f07e2b07e2907e0507e0107dfb07ded07de907dd507dcb07dbf07dbd07db707dad07d9f07d8f07d8d07d7707d7507d6307d5907d5307d4d07d4507d3f07d3b07d3907d3307d1d07d1b07d0907d0307cf707ced07ce507cdb07cd507ca307c9307c8b07c8107c7307c6907c6707c4907c3707c3107c1b07c1907c0707bfd07bf107bef07beb07be907bd307bc707bb307baf07ba907ba107b9b07b8b07b7707b7107b5f07b5507b4f07b3b07b3707b3507b2b07b1d07b1907b1707b0107af907af507aed07aa507aa107a9f07a9b07a9307a7d07a6907a6507a5f07a5907a5707a4b07a2d07a2707a2307a1b07a1507a1107a0f07a05079ff079f7079f3079d9079d5079cf079cd079c9079b7079b1079af079ab079a307993079910797307969079670795d079570794b0793f079390792b079250790707901078fb078e5078dd078d9078d3078bf078ad078a107897078950788b078850788307879078770786d0786107859078530783d078350782b0782507807077f9077f3077ef077e9077e1077d5077cf077c5077b9077b3077ad077a707781077710775f0775d077590774b07741077350772d077210771d0771b0770507703076f1076df076db076c3076b7076b50769f0768b07685076730766f0766907663076550763f0763d076330762d076210760f07603075fb075f5075eb075e5075d9075d1075bb075b9075b5075a7075a10759d07597075910758b07589075770756b0755f0754d0753d0753b075250751f07507074fb074e7074e1074dd074b9074b7074b1074ab074a70749b0748d074890747b0746b0745d074410743f074390742d0741b07415073f3073e7073e5073df073c9073c1073bd073ab0739f073930738d07385073810737f073610735b073570733d0732b073210730d07303072fd072f5072ef072e3072d9072d7072cd072cb072c7072b3072a30729b072950728f0727f07277072710726707255072430723b0722f0722507219072170721107207071fb071f5071ef071e1071db071d1071cb071c9071c3071ad07195071870718307169071630715f0715d071590715107133071210711507105070ff070f9070ed070e5070cf070c7070c3070bb070ab070a5070910708d0708707079070750706307057070510704f0703907033070270701f070190700f06ffd06ff706ff506ff106fe906fe306fd706fd306fcd06fcb06fbf06fbb06fb506faf06fa306f9d06f9b06f8f06f8506f8306f7d06f7906f6506f6106f5306f4d06f3d06f2f06f1f06f1706f1106f0d06efb06ef906ef306ee906ee306ebf06ebd06e9f06e9506e9306e8906e8106e7b06e7706e7506e4506e3b06e3306e2906e1706e1506e0306df706ddb06dcf06dcd06dc306dc106db706db106da506d9906d9306d7f06d7b06d7306d6106d5d06d4f06d3f06d3906d3106d2b06d2706d2506d0f06d0d06cfd06cf506ceb06ccb06cc706cb306caf06ca906ca106c9b06c9706c9106c8f06c8306c7d06c7706c7306c6706c6506c5f06c5b06c5906c5506c3506c3106c2b06c2906c1906c0506bff06bef06be106bdb06bbf06bbd06b9f06b9506b9306b8906b8706b7506b5f06b5906b5706b4106b3906b2d06b2706b2306b1106b0f06b0506ae706ae106ac906ac106aa306a9306a9106a8d06a8706a7b06a7506a6906a6706a4b06a3d06a3706a2b06a07069f7069e5069e3069df069d3069c5069c1069bb069b5069b3069a3069970698906983069710696b069650694f0694906947069430692f06929069170690d0690b06901068ff068ef068ed068e1068d7068d1068c5068bd068b10689f0689906887068710686b06869068630685d06859068570684d0684b068450683f0683b068390682d06817068110680906803067e5067df067cd067c1067bd067ab067910678506781067790676f0675b06751067450673f0673706731067270671f067190671306703066f5066eb066e3066d1066cd066c5066b9066b50669b06697066950668b066890667d06673066610665b0664d06647066410663b06631066290661d0660706601065ff065fb065f3065e3065c5065b9065ad065a5065a1065930658f0658d0657d065710655f06557065530654d0654b0653f065390652f06521065110650b064f9064f7064f1064db064c9064c7064c1064ab064a30649f064930648d0648506475064670645d0644f0644906443064390642b064270642106415064090640306401063f5063ef063eb063e9063d9063c5063c1063b30637f0637d06377063710636d063670635f0634f06343063410632f0631d063170630d06305062ff062fb062e9062dd062db062d7062d5062ad062a50629f0629b062950628d06283062650625f06253062510624b062410623b06227062210621d0621706209061ff061f1061e1061cd061c9061c7061b50619d06193061910618b06187061790616f0615b06157061550614b061390612d0611b061130610f06109060f5060e9060df060d9060cd060bf060bb060ad0609d0608506079060730606b060650605f06053060370602f060230601105ffb05fe705fe305fd505fcf05fc505fbd05fb305fa105f9905f9505f7b05f7705f6505f6305f5d05f5705f4705f3b05f3505f3305f2705f1105f0905efd05ed905ebb05eb705eaf05ea505e9f05e8b05e8505e7505e7305e6905e5705e4905e4505e3905e3105e2d05e2b05e2705e2105e1b05e1305e0d05e0705dfd05df105deb05ddd05dd705dd305dc705dc105db905dad05da905da305d9505d7905d6d05d6705d6505d5b05d5505d4f05d4705d4105d3d05d3105d1905d1705d1305d0b05d0505cf905ced05cdd05cd705cd105cc905cc305cbf05cbd05ca705c8905c8705c7d05c7705c7505c6f05c5105c4d05c4b05c4705c3905c3305c2f05c2905c1d05c0f05c0b05c0905c0505bfd05bf305bf105beb05bd505bc905bb105ba305b9705b8705b7905b6705b4b05b4905b3d05b2b05b2505b1f05b1905b0f05b0105afd05afb05aef05ae505ad305abb05aa905aa305aa105a9d05a9505a8505a7f05a7705a6705a5b05a4d05a3b05a2f05a2905a1f05a1705a1305a1105a0d05a01059ff059f5059f3059ed059e9059e3059db059d1059bd059b3059b10599f05999059890597b059750595d059570594d0594b05945059210591b0591705903058ff058f9058f1058df058d5058d3058c7058c1058bd058b5058ab058a9058a3058970588d0587b058730586f0586d0585d0585b058550582d0582b05827058150580f0580d05803057ef057e5057d3057d1057c5057b5057af057a9057a1057890577d057770576d057610575f0574d05747057230571f057130570b057070570505701056ff056f3056e7056d5056b1056ad0569b0568f0568d056890568305675056710566b0565f0565d0564d0564b0563f05639056330562f0562305617056150560f0560b055fd055f3055ed055e7055d9055c9055b7055b1055a90559705585055790556f05567055630555b055510554f0553d055390552b055270551b0550d05507054fd054f7054eb054e9054df054d1054c5054b3054a90549d054910548f054710546d0546b054610545f054550545305449054410543b05437054350541905413054110540d053ff053fb053f5053f3053ef053e9053db053b9053ab0539f05399053950538f053870538305381053630535d0534b053470534505341053230531d05315052ff052eb052e5052db052c9052c7052c3052bb052b1052ab052a50529d052970529305281052730526d052610524b0524505243052270521f0521b05219052150521305209051f7051f5051e3051df051d3051cb051c1051b9051a7051a3051a1051970518f051890517905171051490514705135051250512305117051110510d0510b05107050fb050ef050ed050e3050d5050c9050b7050a10509f050930508305077050710505305047050450503f05035050290501d0501b0500304fff04ffd04fdb04fd904fcf04fbb04fb704faf04fa904fa504f9104f8704f8504f8104f7b04f7504f6d04f6704f6304f4904f3f04f2d04f2504f1904f0904f0704efb04ee904ed704ed104ecd04ec104eb504eb304eaf04ea104e9b04e9504e9104e8b04e8504e7904e6704e5f04e5304e4f04e3d04e3704e3504e2b04e1d04e1904e1704e0b04e0504dfb04df904ded04de104dd704dcf04dc904db304db104d9b04d9504d8d04d8304d8104d6b04d6504d5904d5104d4104d3304d2f04d2904d2704d1b04d0f04d0504cfd04cf304cf104ce704ce104ccd04c9904c9304c8d04c7f04c7904c7304c6704c6104c5704c5504c4b04c3304c2d04c2104c1b04c1504c0f04c0d04c0704c0104bf704bf104be904be504be304bdf04bdd04bd904bcb04bbf04bbb04bb504bb304bad04b8504b7704b6d04b6504b5904b4904b4304b3b04b3104b2504b1f04b1304b0d04b0b04b0704aef04aed04adb04ad504ac504ac304ab104a8f04a8904a8704a8104a7d04a6b04a5d04a5704a4504a4104a3904a2304a1d04a0f04a03049e7049e5049e1049df049d3049b5049ab04997049730496d049690496304955049450493d049370492b0491f049190490d04903048f7048ef048e5048cd048b9048a10489b04897048790486d0486b0485b0485904855048470483d048310481d04819048130480b0480704801047fb047ed047e1047dd047cb047c3047bf047b1047a5047990478904787047830477d047710476f0475d047510474d0474b04739047350472f0472904723047170470f04705046f9046e5046df046d5046d3046cf046c9046c7046b1046a90469d0468d0468b046810467f0467b046790465d04645046430463d0463904633046270462504613046090460304601045f7045f5045ef045e3045d9045c7045bb045af045ad045a30458f0457f0457d045770456104555045530454904541045310452b045130451104505044fb044f9044db044d7044c9044bf044bd044ad044ab044a5044a10448f044830446f044650445904453044510444b044450443f0443b0442904423044170440b04409043f9043f1043ed043eb043e7043e1043cf043c7043bd043b5043af043a9043a5043930438d0438b04369043570434f04339043370433304327043250431f0430f04307042f1042e3042dd042d3042cb042c5042b50429d04297042910428904285042830427d04273042610425b0425504253042430422f04229042230421f042190420704205041f9041f3041ef041e7041cb041bf041bd041b7041ab041930417b041770416b04165041590413f0413b04135041330412104115041110410b04109040f9040f7040eb040df040db040bd040b7040b1040a9040a304091040870406d04067040610405d04045040430403f040310402b04025040210401b03ffd03ff103feb03fe903fdd03fd303fcd03fbf03fad03f9103f8b03f7d03f7903f6703f6503f5f03f5903f4103f3d03f3b03f3703f0d03f0b03eff03eef03ee703ee103edb03ed703ec903ec503ec303ebf03ebd03eb903ea103e8703e8103e7703e6503e6303e5703e4103e3303e2f03e2903e2303e1d03e1103e0f03e0903e0503df303dcf03dc903dc103dbb03db503daf03dab03d9d03d9703d9103d8503d7b03d7903d7503d7303d6f03d4303d3f03d3703d3303d2d03d2103d1f03d1b03d1903d0d03d0303cf703cf103cdf03cdd03cd103cc703cbf03cb503ca703c9703c8903c8503c7103c6b03c6503c5b03c5303c4f03c4303c3503c2903c1f03c1703c1103c0d03c0103bff03bf503be303be103bd703bd103bcb03bc303bb903bb703bad03ba703ba503b9f03b9b03b8903b8103b7b03b7103b5f03b5903b5303b4503b3903b2d03b2303b2103b1b03b1103b0303afd03af303aeb03ae503ae103ad503acd03ab703aa903aa503a8703a7903a6d03a6703a6303a5b03a5103a4b03a3103a2b03a2703a1f03a1503a1303a03039fb039ef039eb039e5039dd039cd039bf039bb039b3039af039a7039a10399b03995039910398b039830397d039790396b0395b0394d039410393d0392f0392903925039230391d03901038ff038e3038e1038dd038d7038d5038cf038c9038c5038b7038a7038990388f0387d038710386f038650385f03857038530384b03847038410383503833038210380b03805037f7037f3037f1037df037d5037c9037ab037a9037a30378d0377f03775037610375d0374f03749037450373f0371b037070370303701036f7036e9036e3036d1036cd036bb036b9036af036ad0368f0368b0366d0366b0366103659036530364f0364d0363b03637036350363103623036110360703605035ef035e7035dd035d5035c3035bf035bd035b7035a10359b035990358f0358d035810357d0357b03577035710356f0356503551035410353b035330352d0351d0351703509034ff034f1034e1034d3034c9034bb034af034a50349d03497034910348b034810346d0346903463034570345503445034370341b03419034130340f03401033fd033f1033eb033d3033cb033c1033b9033ad033a3033a1033830337f03379033730336b033670335f0335b0334703341033350332f0332b0332503307032f9032f3032ed032e9032d1032cf032cb032c9032b7032b3032ad032a70329f032990328d0327b03277032750326f0326b032630325d0325903235032290321d032170321503209031ff031f7031ed031db031d5031c7031c3031b1031a90319f03199031910317f031730316d03167031610315d0314b0314503143031390312d0312703121031190310903103030fd030fb030ef030e5030df030d7030d1030cb030c7030bf030b9030a9030a30309503091030850307d0307903071030670305b03059030550303b0303703029030230300d0300102ff902ff502fed02fe702fdd02fdb02fd102fcf02fc302fb302fab02fa502f8302f8102f7d02f7502f6f02f5702f5102f4d02f4b02f4502f4102f2902f2702f1102f0b02f0902f0502eeb02ee702ed302ecd02ec302ec102eb702eb102ea502ea302e9d02e9702e9302e8502e7f02e7902e6f02e5b02e5702e3f02e3902e3702e3302e2d02e2502e1f02e1902e0d02e0702e0302e0102ddf02dd302dc702dc502db502db302da902da102d9d02d8902d7102d6502d6102d4d02d4902d4302d3b02d1f02d1d02d0702cff02cef02ce902ce302ce102cdb02ccf02ccb02cb702cb302cad02c9f02c9302c8702c8102c7702c6902c5902c5702c4102c3902c3502c2f02c2302c1702c0f02c0902bfd02bf902bf302beb02be702bcd02bbd02ba902ba502ba302b9902b9702b8d02b7b02b6f02b6d02b6902b5502b4f02b4b02b3f02b3d02b3302b3102b2702b1302afb02af102aeb02ae302add02acd02ac502abb02ab902a9d02a9702a8b02a8902a8302a7302a6d02a6b02a6502a5f02a5502a4f02a2f02a2502a1d02a1302a01029f3029ed029e9029e3029d7029d5029c3029bf029ab029a7029a10299b0298f0298702983029750296f02969029650295d029470293f0292302921029110290502903028f7028ed028df028db028d9028d5028c1028bd028bb0289f02897028810287502867028610285d0285b02851028490283f0283d02831028210281f0281b028130280d0280702803027ef027e3027d1027c5027c1027b9027b3027af027a70279d0279b027950277f02777027730276d0276b0275f02755027530274d02737027350271902717026f5026ef026dd026d5026cb026c9026c3026b3026ad0269f0269b0268f02683026810267b0266f026690266502659026530264b0263f0263b026350262902627026150260f0260b02605025f9025f7025e1025d9025cf025cd025bd025b1025ab0259f0259d02597025930258d02581025730254f0254b025430253d025310252702519025130250702501024fb024f7024f5024df024dd024d9024d7024cd024cb024c5024bb024b5024af024a10249b024850247f0247d024790246b024670245f0244d02443024410243d0242902419024170240b02405023f9023f3023ef023e3023dd023d5023c9023c5023bf023b1023ad023a7023950238f023830236b023630235902353023510234502335023330232f02329023270230b0230902303022f7022ed022e5022e1022db022bd022b7022a30229f0229d0229102287022850227f022750227302267022630224f0224b02239022310222b02225022210221b0220f0220902203021fb021f5021f1021e9021e5021dd021d7021c7021c1021b5021b3021af021a10219702195021850217d021730215f0215b021590214f021490214102135021130210d020ff020fb020ef020ed020e7020e3020c5020c3020b9020b1020ab020a1020890207d020770206902065020630205f020510204d02047020330202d02029020270201d0201b0201101fff01ff301feb01fe701fe101fd301fbb01fb501faf01fa501f9d01f9901f9701f9101f8501f7b01f7501f6701f5101f4b01f4901f3901f1b01f0f01f0d01f0101efd01ef701eef01ee301edd01ecb01ec701ec501ec101ebb01ead01ea101e9501e8f01e8901e7101e6d01e4f01e4d01e4901e3d01e2f01e2b01e2501e1701e1301e0b01e0701e0101df901df501de101ddb01dd701dc501db701db301da701da501d9f01d9901d9501d8901d8701d7d01d7b01d7501d7101d6901d6301d5d01d5301d4b01d4101d3f01d3901d3501d2301d2101d1b01d0901cf901cf301ce101cc901cb701cb501ca501ca301c9901c8d01c8b01c8101c7301c5501c4f01c4b01c4501c3d01c3301c2d01c2b01c2701c1901c1301c0901bf701bef01bd901bd701bd101bc501bbf01ba701b9d01b9101b8301b7f01b7301b6b01b6501b5901b5501b4f01b4701b4101b3b01b3701b3101b2f01b2501b2301b0501aff01afb01af301ae301ad701ad501acf01ac901ab901ab101aad01aab01aa701a9301a8901a8701a7d01a7b01a6b01a6901a5101a4d01a3f01a3501a2f01a2d01a2301a2101a1701a1101a0501a03019fd019ed019db019cf019c7019b5019b1019ab019a9019a301999019970199301981019790195b01951019490194501933019310191b01915018fd018f5018eb018e5018df018d9018d7018d1018c7018c1018b9018b3018ad018a70189d0189b0188f018850187f0187d018770187101867018550184d01849018430183b01837018350181d0181301807017ff017f5017f3017e9017e1017d5017cb017c9017bf017b9017b3017a50179f0179b017950178d0177b01777017630175d017410173301727017230170f01709016f9016f7016ed016eb016e5016e1016db016d9016d3016cf016c3016bd016b5016af016a90169f0169701693016750166f0166d01669016550164f016450163d0163901633016250161b0161901615016130160f0160901607015f7015d7015cd015c5015c1015bb015b50159b01597015910158f015830157f0157d0156b01567015650155f0154901543015410153d015370152b01529015250151f01517015110150b01505014e7014e3014d5014cb014bd014b7014b1014a10149f014990148d01475014710146f0146b014590144d014450143b014330142f014210141b013ff013f9013f3013ed013eb013df013d9013d5013c3013bb013af0139f0139d01393013910138b01387013810137b0136d01369013670135d013570134f013490134501343013370132d01327013190130d01307012fd012df012d1012cd012c1012bf012b9012b5012b3012af012970128f0127d0127901273012710125f01253012470124101237012310122b01229012230121f0121d0120d011fb011f5011ef011e7011d7011d1011c5011c3011ab011a7011a5011a10119b0118d01183011810116f01169011630115f011590114701145011390112d01127011150110b01105010fd010f3010f1010e7010c9010c1010bb010b1010af010a5010a30109d010930109101087010850107b010790107301069010510103f0103d010390102b01025010210101f0100f0100300ffd00ffb00fef00fe900fd900fd300fd100fbb00fb500fb300fad00fa700fa300fa100f9500f7f00f6b00f6700f5b00f5900f5300f4f00f4d00f4700f4300f3100f2900f2500f1700f0d00f0b00f0700ef900eef00eed00edb00ed500ed100ec300eb900eb700eb100e9b00e9500e8f00e8700e7d00e7500e7100e6b00e5d00e5900e5700e4b00e3b00e3500e2f00e2700e2100e1d00e1700e0900dff00dfd00df300de700de500ddb00dd500dd300dcd00dc900dc700dbd00db700dab00da300d8d00d8b00d8700d8500d8100d7900d6900d5500d4f00d3f00d3d00d2d00d2b00d2100d1f00d1300d0f00d0300d0100cfb00cf700cf100ceb00ce500ce300cc700cbb00cb900cb500cb300c9d00c9500c9100c8900c8300c7700c7300c6d00c6100c5f00c5b00c4100c3100c2f00c2500c1100c0b00c0700bfb00bf500be900be100bdd00bcf00bcb00bc300bb900bb700b9b00b9900b9300b8d00b8900b7b00b6f00b6500b5d00b5700b5100b4700b3f00b2d00b2900b2300b1b00b1500b1100b0300af300af100aed00ae700ae500ad900acf00ac100abd00ab500aab00aa900a9f00a9900a9700a9300a8b00a8500a8100a7f00a7b00a7500a6f00a6700a6300a6100a5700a4900a3d00a3900a3100a2100a1f00a13009fd009f7009f5009ef009eb009e3009d9009c7009ad009a9009a30099b0098f009890098500977009710096b0095f00959009550094f0094d0094900943009350092f0092b00925009230091d0090700905008f9008f5008ef008e9008e1008dd008db008cb008c3008bf008bd008ad008a50089f0089b0088300871008690085f0085d008590085300851008410083f0083300829008270082300821008150080f00805007f7007ed007eb007e1007db007d3007cf007cd007c9007c3007bb007b50079f0079d0078d0078b00779007730076d007610075700755007510074f0074b0074500737007270071f0071300709006fd006fb006f7006f1006df006d9006d3006cd006c5006bb006b9006ad006a3006a10069d00685006830067f00679006650065b00655006530064d0064900647006410063d0062f0062b006230061f00617006110060d00607005fb005f3005e7005db005d5005d1005cf005cb005c9005bf005b3005ad005ab005a70059f0059900595005930058f0058100577005650055d00557005510052f00529005270051b0051700515005110050b0050900503004ff004fd004eb004e1004d5004cf004cd004c7004c1004bd004b1004a9004a30049d004930048b004810047f00469004630045d004550044f0044900445004430043f0042d00427004250041b004190040f0040900407003fd003fb003f5003f1003e5003df003d7003d1003cb003c7003b9003b3003ad003a9003a1003970038f0038b0037700373003710036d0035f0035b0035900355003470033d0033b00337003350032b003290031d003130030500301002f9002f5002ef002e7002e3002dd002d7002cf002c5002bd002b3002ab002a5002a100295002930028d002870028300281002770026b00269002650025f0025900257002510024b002410023b00239002330022d002230021d0020b00209001fd001f7001f3001eb001e7001df001d3001cf001cd001c9001c1001bb001b7001b1001af001a5001a300199001910018d001850017f0017b001750016f00167001610015d0015b001510014b0013d001390013700133001250011b00119001150010f0010d0010700101000fb000f1000ef000e9000e5000e3000df000d3000c7000c5000c1000bf000b5000b3000ad000a7000a30009d00097000950008b00089000830007f000710006d0006b00067000650006100059000530004f0004900047000430003d0003b000350002f0002b00029000250001f0001d0001700013000110000d0000b00007000050000300002, ((1 <<< (20 * 16384)) - 1) / 0xFFFFF, by decide +kernel⟩

-- 5. Unconditional finite-box prime-counting subadditivity theorem (x + y ≤ 180000)

private theorem box_bound_180k : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → x + y ≤ 180000 →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y := by
  obtain ⟨P, O, hOmul, hP0, hPK, hP18, hMono_chk, hTree, hSwar⟩ := box_cert_180k
  have hO : O = Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) 16384 :=
    box_ones_eq_of_mul 16384 O hOmul
  clear hOmul
  set p : ℕ → ℕ := fun k => (P >>> (20 * k)) &&& 0xFFFFF
  have hp_mod : ∀ k, p k = (P >>> (20 * k)) % (2 ^ 20) := by
    intro k
    change (P >>> (20 * k)) &&& (2 ^ 20 - 1) = (P >>> (20 * k)) % (2 ^ 20)
    exact Nat.and_two_pow_sub_one_eq_mod _ 20
  have hp_lt18 : ∀ k < 16384, p k < 2 ^ 18 := by
    intro k hk
    rw [hp_mod]
    have hO19 : (O <<< 19).testBit (20 * k + 19) = true := by
      have hc : (2 ^ 19 : ℕ) < 2 ^ 20 := by decide
      have hlane := box_mul_ones_lane hc k 16384 hk
      rw [← hO] at hlane
      have hmul : O <<< 19 = 2 ^ 19 * O := by rw [Nat.shiftLeft_eq, mul_comm]
      rw [hmul, ← Nat.testBit_shiftRight]
      have htb : (((2 ^ 19 * O) >>> (20 * k)) % (2 ^ 20)).testBit 19 = ((2 ^ 19 * O) >>> (20 * k)).testBit 19 := by
        rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
        simp
      rw [← htb, hlane]
      decide
    have hO18 : (O <<< 18).testBit (20 * k + 18) = true := by
      have hc : (2 ^ 18 : ℕ) < 2 ^ 20 := by decide
      have hlane := box_mul_ones_lane hc k 16384 hk
      rw [← hO] at hlane
      have hmul : O <<< 18 = 2 ^ 18 * O := by rw [Nat.shiftLeft_eq, mul_comm]
      rw [hmul, ← Nat.testBit_shiftRight]
      have htb : (((2 ^ 18 * O) >>> (20 * k)) % (2 ^ 20)).testBit 18 = ((2 ^ 18 * O) >>> (20 * k)).testBit 18 := by
        rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_land, Nat.testBit_two_pow_sub_one]
        simp
      rw [← htb, hlane]
      decide
    have hz19 := congrArg (fun z => z.testBit (20 * k + 19)) hP18
    rw [Nat.testBit_land, Nat.testBit_lor, hO19, Bool.true_or, Bool.and_true, Nat.zero_testBit,
      ← Nat.testBit_shiftRight] at hz19
    have hz18 := congrArg (fun z => z.testBit (20 * k + 18)) hP18
    rw [Nat.testBit_land, Nat.testBit_lor, hO18, Bool.or_true, Bool.and_true, Nat.zero_testBit,
      ← Nat.testBit_shiftRight] at hz18
    exact box_lt18_of_bits hz18 hz19
  have hp_step : ∀ k < 16383, p k + 1 ≤ p (k + 1) := by
    have hO_sub : O >>> 20 = Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) 16383 := by
      have hsh := box_ones_shift 1 16384 (by decide)
      rw [← hO] at hsh
      exact hsh
    set O_K := O >>> 20
    have hG_lane : ∀ k < 16383, (((O_K <<< 19) >>> (20 * k)) % (2 ^ 20)) = 2 ^ 19 := by
      intro k hk
      have hmul : O_K <<< 19 = 2 ^ 19 * O_K := by rw [Nat.shiftLeft_eq, mul_comm]
      rw [hmul, hO_sub]
      exact box_mul_ones_lane (by decide) k 16383 hk
    have hB_lane : ∀ k < 16383, (((P >>> 20) >>> (20 * k)) % (2 ^ 20)) < 2 ^ 19 := by
      intro k hk
      rw [← Nat.shiftRight_add]
      have heq : 20 + 20 * k = 20 * (k + 1) := by ring
      rw [heq, ← hp_mod]
      have := hp_lt18 (k + 1) (by omega)
      omega
    set P_lo := P &&& ((1 <<< (20 * 16383)) - 1)
    have hPlo_lane : ∀ k < 16383, ((P_lo >>> (20 * k)) % (2 ^ 20)) = p k := by
      intro k hk
      have := box_sub_lane P 0 16383 k hk
      rw [Nat.mul_zero, Nat.shiftRight_zero, zero_add] at this
      exact this
    have hOK_lane : ∀ k < 16383, ((O_K >>> (20 * k)) % (2 ^ 20)) = 1 := by
      intro k hk
      have h1 : O_K = 1 * O_K := (one_mul O_K).symm
      rw [h1, hO_sub]
      exact box_mul_ones_lane (by decide) k 16383 hk
    have hsum_lt : ∀ k < 16383, ((P_lo >>> (20 * k)) % (2 ^ 20)) + ((O_K >>> (20 * k)) % (2 ^ 20)) < 2 ^ 20 := by
      intro k hk
      rw [hPlo_lane k hk, hOK_lane k hk]
      have := hp_lt18 k (by omega)
      omega
    have hA_lane : ∀ k < 16383, (((P_lo + O_K) >>> (20 * k)) % (2 ^ 20)) < 2 ^ 19 := by
      intro k hk
      rw [box_lane_add_get hsum_lt hk, hPlo_lane k hk, hOK_lane k hk]
      have := hp_lt18 k (by omega)
      omega
    have hle := box_swar_le hG_lane hB_lane hA_lane
      (box_lane_add_lt (box_and_mask_lt P (20 * 16383)) (hO_sub ▸ box_ones_lt 16383) hsum_lt) hMono_chk
    intro k hk
    have hk_le := hle k hk
    rw [box_lane_add_get hsum_lt hk, hPlo_lane k hk, hOK_lane k hk] at hk_le
    rw [← Nat.shiftRight_add] at hk_le
    have heq : 20 + 20 * k = 20 * (k + 1) := by ring
    rw [heq, ← hp_mod] at hk_le
    exact hk_le
  have hp_iff : ∀ j : ℕ, (∃ k < 16384, p k = j) ↔ (j ≤ 180503 ∧ Nat.Prime j) := by
    intro j
    rw [← box_primeMask_iff j, ← hTree, box_tree_testBit]
    have hwin : (1 <<< 14) = 16384 := by decide
    rw [hwin]
  have hp_prime : ∀ k < 16384, Nat.Prime (p k) :=
    fun k hk => ((hp_iff (p k)).mp ⟨k, hk, rfl⟩).2
  rw [List.all_eq_true] at hSwar
  have hp_add_le : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → a + b ≤ 16383 → p a + p b - 1 ≤ p (a + b) := by
    intro a b ha1 hab habK
    clear hP18 hMono_chk hTree
    have hm_mem : a - 1 ∈ List.range 8191 := List.mem_range.mpr (by omega)
    have hrow := hSwar (a - 1) hm_mem
    have ha_eq : a - 1 + 1 = a := by omega
    rw [ha_eq] at hrow
    set cnt := 16384 - 2 * a
    have h2a : 2 * a ≤ 16384 := by omega
    have hO_cnt : O >>> (40 * a) = Nat.rec (motive := fun _ => ℕ) 0 (fun _ u => 1 + (u <<< 20)) cnt := by
      have hmul : 40 * a = 20 * (2 * a) := by ring
      rw [hmul, hO]
      exact box_ones_shift (2 * a) 16384 h2a
    set O_c := O >>> (40 * a)
    clear hO hSwar
    have hG_lane : ∀ k < cnt, (((O_c <<< 19) >>> (20 * k)) % (2 ^ 20)) = 2 ^ 19 := by
      intro k hk
      have hmul : O_c <<< 19 = 2 ^ 19 * O_c := by rw [Nat.shiftLeft_eq, mul_comm]
      rw [hmul, hO_cnt]
      exact box_mul_ones_lane (by decide) k cnt hk
    have hB_lane : ∀ k < cnt, (((P >>> (40 * a)) >>> (20 * k)) % (2 ^ 20)) < 2 ^ 19 := by
      intro k hk
      rw [← Nat.shiftRight_add]
      have heq : 40 * a + 20 * k = 20 * (2 * a + k) := by ring
      rw [heq, ← hp_mod]
      have := hp_lt18 (2 * a + k) (by omega)
      omega
    set P_sub := (P >>> (20 * a)) &&& ((1 <<< (20 * cnt)) - 1)
    have hPsub_lane : ∀ k < cnt, ((P_sub >>> (20 * k)) % (2 ^ 20)) = p (a + k) :=
      fun k hk => box_sub_lane P a cnt k hk
    have hpa_lt : p a - 1 < 2 ^ 20 := by
      have := hp_lt18 a (by omega)
      omega
    have hmul_lane : ∀ k < cnt, ((((p a - 1) * O_c) >>> (20 * k)) % (2 ^ 20)) = p a - 1 := by
      intro k hk
      rw [hO_cnt]
      exact box_mul_ones_lane hpa_lt k cnt hk
    have hsum_lt : ∀ k < cnt, ((((p a - 1) * O_c) >>> (20 * k)) % (2 ^ 20)) + ((P_sub >>> (20 * k)) % (2 ^ 20)) < 2 ^ 20 := by
      intro k hk
      rw [hmul_lane k hk, hPsub_lane k hk]
      have := hp_lt18 a (by omega)
      have := hp_lt18 (a + k) (by omega)
      omega
    have hA_lane : ∀ k < cnt, (((((p a - 1) * O_c) + P_sub) >>> (20 * k)) % (2 ^ 20)) < 2 ^ 19 := by
      intro k hk
      rw [box_lane_add_get hsum_lt hk, hmul_lane k hk, hPsub_lane k hk]
      have := hp_lt18 a (by omega)
      have := hp_lt18 (a + k) (by omega)
      omega
    have hle := box_swar_le hG_lane hB_lane hA_lane
      (box_lane_add_lt (hO_cnt ▸ box_mul_ones_lt hpa_lt) (box_and_mask_lt (P >>> (20 * a)) (20 * cnt)) hsum_lt) hrow
    have ht : b - a < cnt := by omega
    have hres := hle (b - a) ht
    rw [box_lane_add_get hsum_lt ht, hmul_lane (b - a) ht, hPsub_lane (b - a) ht] at hres
    rw [← Nat.shiftRight_add] at hres
    have heq1 : a + (b - a) = b := by omega
    have heq2 : 40 * a + 20 * (b - a) = 20 * (a + b) := by omega
    rw [heq1, heq2, ← hp_mod] at hres
    have hpa2 : 2 ≤ p a := (hp_prime a (by omega)).two_le
    clear hO_cnt hrow hle
    omega
  have hp0_eq : p 0 = 2 := by simpa [p] using hP0
  have hpK_eq : p 16383 = 180503 := hPK
  clear hO hP0 hPK hP18 hMono_chk hTree hSwar hp_mod hp_lt18
  have hp_strictMono : ∀ {a b : ℕ}, a < b → b < 16384 → p a < p b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep := hp_step b (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
      · have := ih hlt (by omega)
        omega
      · omega
  have hp_mono : ∀ {a b : ℕ}, a ≤ b → b < 16384 → p a ≤ p b := by
    intro a b hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (hp_strictMono hlt hb).le
  have hpi_le : ∀ {n m : ℕ}, n ≤ 180503 → m < 16384 → n < p m → Nat.primeCounting n ≤ m := by
    intro n m hn hm hlt
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : Nat.primesLE n ⊆ (Finset.range m).image p := by
      intro q hq
      rw [Nat.mem_primesLE] at hq
      obtain ⟨hqn, hqp⟩ := hq
      obtain ⟨k, hkM, rfl⟩ := (hp_iff q).mpr ⟨hqn.trans hn, hqp⟩
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
      by_contra hkm
      have := hp_mono (by omega : m ≤ k) hkM
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hle_pi : ∀ {n m : ℕ}, 1 ≤ m → m ≤ 16384 → p (m - 1) ≤ n → m ≤ Nat.primeCounting n := by
    intro n m hm1 hmM hple
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hsub : (Finset.range m).image p ⊆ Nat.primesLE n := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨k, hk, rfl⟩ := hq
      rw [Finset.mem_range] at hk
      rw [Nat.mem_primesLE]
      exact ⟨(hp_mono (by omega : k ≤ m - 1) (by omega)).trans hple, hp_prime k (by omega)⟩
    have hinj : Set.InjOn p (Finset.range m) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (hp_strictMono hlt (by omega)).ne
      · rfl
      · exact absurd hab (hp_strictMono hgt (by omega)).ne'
    have hcard : ((Finset.range m).image p).card = m := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    rw [← hcard]
    exact Finset.card_le_card hsub
  have hbracket : ∀ {z : ℕ}, 2 ≤ z → z < p 16383 → ∃ m, 1 ≤ m ∧ m ≤ 16383 ∧ p (m - 1) ≤ z ∧ z < p m := by
    have haux : ∀ k ≤ 16383, ∀ z, p 0 ≤ z → z < p k → ∃ m, 1 ≤ m ∧ m ≤ k ∧ p (m - 1) ≤ z ∧ z < p m := by
      intro k
      induction k with
      | zero =>
        intro _ z h1 h2
        omega
      | succ k ih =>
        intro hk z hz0 hzk1
        by_cases hlt : z < p k
        · obtain ⟨m, hm1, hmk, hlo, hhi⟩ := ih (by omega) z hz0 hlt
          exact ⟨m, hm1, by omega, hlo, hhi⟩
        · exact ⟨k + 1, by omega, le_rfl, by simpa using Nat.le_of_not_lt hlt, hzk1⟩
    intro z hz2 hzk
    exact haux 16383 le_rfl z (by omega) hzk
  intro x y hx hy hxy
  have hxK : x < p 16383 := by omega
  have hyK : y < p 16383 := by omega
  obtain ⟨m, hm1, hmK, hmx_lo, hmx_hi⟩ := hbracket hx hxK
  obtain ⟨n, hn1, hnK, hny_lo, hny_hi⟩ := hbracket hy hyK
  have hpi_x : m ≤ Nat.primeCounting x := hle_pi hm1 (by omega) hmx_lo
  have hpi_y : n ≤ Nat.primeCounting y := hle_pi hn1 (by omega) hny_lo
  by_cases hsumK : 16383 ≤ m + n
  · have hpi_xy : Nat.primeCounting (x + y) ≤ 16383 :=
      hpi_le (by omega) (by omega) (by omega)
    omega
  · have hmn_le : m + n ≤ 16383 := by omega
    have hpm_pn : p m + p n - 1 ≤ p (m + n) := by
      by_cases hmn : m ≤ n
      · exact hp_add_le hm1 hmn hmn_le
      · have hnm := hp_add_le hn1 (by omega : n ≤ m) (by omega : n + m ≤ 16383)
        rw [Nat.add_comm n m] at hnm
        omega
    have hxy_lt : x + y < p (m + n) := by omega
    have hpi_xy : Nat.primeCounting (x + y) ≤ m + n :=
      hpi_le (by omega) (by omega) hxy_lt
    omega

/-- **Near-diagonal balanced regime (`y = x + 1`)**: Second Hardy–Littlewood inequality for
`90000 ≤ x` with `2 * x + 1` prime. -/
def H1 : Prop :=
  ∀ x : ℕ, 90000 ≤ x → Nat.Prime (2 * x + 1) →
    Nat.primeCounting (2 * x + 1) ≤ Nat.primeCounting x + Nat.primeCounting (x + 1)

/-- **Off-diagonal prime-`x+1` balanced regime**: Second Hardy–Littlewood inequality for
`424 ≤ x`, `x + 1 < y ≤ x ^ 2`, `180000 < x + y`, `Even x`, `Odd y`, `Nat.Prime (x + 1)`, and
`Nat.Prime (x + y)`. -/
def H2 : Prop :=
  ∀ x y : ℕ, 424 ≤ x → x + 1 < y → y ≤ x ^ 2 → 180000 < x + y →
    x % 2 = 0 → y % 2 = 1 → Nat.Prime (x + 1) → Nat.Prime (x + y) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- **Off-diagonal composite-`x+1` prime-`y` balanced regime**: Second Hardy–Littlewood inequality
for `424 ≤ x`, `x + 1 < y ≤ x ^ 2`, `180000 < x + y`, `Even x`, `Odd y`, `¬ Nat.Prime (x + 1)`,
`Nat.Prime y`, and `Nat.Prime (x + y)`. -/
def H3 : Prop :=
  ∀ x y : ℕ, 424 ≤ x → x + 1 < y → y ≤ x ^ 2 → 180000 < x + y →
    x % 2 = 0 → y % 2 = 1 → ¬ Nat.Prime (x + 1) → Nat.Prime y → Nat.Prime (x + y) →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000720_R1.H1 := by
  intro h1 h2 h3 x y hx216 hxy hyx2 h8000 hpxy hb
  by_cases h180k : x + y ≤ 180000
  · exact box_bound_180k x y (by omega) (by omega) h180k
  have h180k' : 180000 < x + y := by omega
  have hx424 : 424 ≤ x := by
    by_contra hx_lt
    have hx_le : x ≤ 423 := by omega
    have hsq : y ≤ 423 ^ 2 := hyx2.trans (Nat.pow_le_pow_left hx_le 2)
    omega
  by_cases hy1 : y ≤ x + 1
  · have hy_eq : y = x + 1 := by
      by_contra hne
      have hyx : y = x := by omega
      have h2dvd : 2 ∣ x + y := ⟨x, by omega⟩
      rcases hpxy.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
    subst hy_eq
    have hpx : 90000 ≤ x := by omega
    have hp2x1 : Nat.Prime (2 * x + 1) := by simpa [two_mul, add_assoc] using hpxy
    simpa [two_mul, add_assoc] using h1 x hpx hp2x1
  have hy_gt : x + 1 < y := by omega
  have hpxy_odd : (x + y) % 2 = 1 := by
    rcases hpxy.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  by_cases hpx1 : Nat.Prime (x + 1)
  · have hx1_odd : (x + 1) % 2 = 1 := by
      rcases hpx1.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have hx_even : x % 2 = 0 := by omega
    have hy_odd : y % 2 = 1 := by omega
    exact h2 x y hx424 hy_gt hyx2 h180k' hx_even hy_odd hpx1 hpxy
  · have hpy : Nat.Prime y := by
      rcases hb with h | h | h
      · exact (hpx1 h).elim
      · exact h
      · exact (hy1 h).elim
    have hy_odd : y % 2 = 1 := by
      rcases hpy.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have hx_even : x % 2 = 0 := by omega
    exact h3 x y hx424 hy_gt hyx2 h180k' hx_even hy_odd hpx1 hpy hpxy

end OMA.R_oeis_a000720_R1_H1_R1

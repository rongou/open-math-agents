import OMAStatements.S_oeis_a090907

-- Reduction oeis-a090907.R1 of A090907.
-- Credit: @jagraj28
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Reduction of A090907 to Nagura's theorem

Rows of the triangle of A090905: row n is (rowEnd (n-1), rowEnd n]. The first rows are computed
directly (rowEnd 2..9 = 2, 4, 8, 14, 26, 46, 86, 166). Writing B = A006992 (Bertrand primes), for
k at least 5 one has rowEnd k = 2 B(k-1), proved by induction from k = 8.

Induction step. Let X = 2a, Y = 2b with a = B(k-1), b = B(k), and c = B(k+1), the largest prime
below Y = 2b. Then rowEnd (k+2) = 2c:
* minimality: c lies in row k+1 = (X, Y] (as c > 2a), and the first multiple of c beyond Y is 2c;
* membership: the product of (X, Y] divides the product of (Y, 2c], i.e. Y!^2 divides X! (2c)!.
  By Legendre, with f(d) = X/d + Z/d - 2 (Y/d) (floor divisions, Z = 2c) it suffices that the sum
  of f(p^i) over i is nonnegative for each prime p. Using only Y < 2X and 5Y < 3Z one gets
  f(d) >= 0 for all d <= c (case analysis on q = Y/d) and trivially for d > Y; on (c, Y] there are
  no primes and at most one power p^j (j >= 2), where f = -1; then p^2 <= Y and Y >= 144 give
  2p + 2Y <= X + Z, hence f(p) >= 1, which compensates.
The bounds 5a < 3b, 5b < 3c (so c > 2a, 2c > Y) come from Nagura's theorem (H1 and H2 together) applied at floor(5b/3).
Finally the largest prime of row n-1 is B(n-1) since B(n-1) lies in that row and every prime up
to rowEnd (n-1) = 2 B(n-2) is at most B(n-1).

H1 and H2 (TRUE, known) are Nagura's theorem split at 1000: J. Nagura, On the interval
containing at least one prime number, Proc. Japan Acad. 28 (1952), 177-181: for n >= 25 there
is a prime p with n < p < 6n/5. H1 is the finite range 25 <= n <= 1000 (a computation), H2 the
range n > 1000.
-/

namespace OMA.R_oeis_a090907_R1

open OMA.S_oeis_a090907

/-- Nagura (1952), finite range: for `25 ≤ n ≤ 1000` there is a prime `p` with `n < p < 6n/5`. -/
def H1 : Prop := ∀ n : ℕ, 25 ≤ n → n ≤ 1000 → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n

/-- Nagura (1952), remaining range: for `n > 1000` there is a prime `p` with `n < p < 6n/5`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n

lemma prod_Icc_fact (X Y : ℕ) (h : X ≤ Y) :
    X.factorial * ∏ i ∈ Finset.Icc (X + 1) Y, i = Y.factorial := by
  induction Y, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ih, Nat.factorial_succ]
    ring

lemma prod_dvd_of_fact (X Y Z : ℕ) (hXY : X ≤ Y) (hYZ : Y ≤ Z)
    (h : Y.factorial * Y.factorial ∣ X.factorial * Z.factorial) :
    (∏ i ∈ Finset.Icc (X + 1) Y, i) ∣ ∏ i ∈ Finset.Icc (Y + 1) Z, i := by
  have hP := prod_Icc_fact X Y hXY
  have hQ := prod_Icc_fact Y Z hYZ
  have key : (X.factorial * Y.factorial) * (∏ i ∈ Finset.Icc (X + 1) Y, i) ∣
      (X.factorial * Y.factorial) * ∏ i ∈ Finset.Icc (Y + 1) Z, i := by
    calc (X.factorial * Y.factorial) * (∏ i ∈ Finset.Icc (X + 1) Y, i)
        = Y.factorial * (X.factorial * ∏ i ∈ Finset.Icc (X + 1) Y, i) := by ring
      _ = Y.factorial * Y.factorial := by rw [hP]
      _ ∣ X.factorial * Z.factorial := h
      _ = (X.factorial * Y.factorial) * ∏ i ∈ Finset.Icc (Y + 1) Z, i := by rw [← hQ]; ring
  exact (mul_dvd_mul_iff_left (by positivity)).mp key

lemma T0 (X Y Z d : ℕ) (hd : 0 < d) (h1 : Y < 2 * X) (h2 : 5 * Y < 3 * Z) (h3 : 2 * d ≤ Z) :
    2 * (Y / d) ≤ X / d + Z / d := by
  have hqd : Y / d * d ≤ Y := Nat.div_mul_le_self Y d
  have hu : Y / d / 2 ≤ X / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have h0 : 2 * (Y / d / 2) ≤ Y / d := Nat.mul_div_le (Y / d) 2
    have := Nat.mul_le_mul_right d h0
    nlinarith
  have hv : 5 * (Y / d) / 3 ≤ Z / d := by
    rw [Nat.le_div_iff_mul_le hd]
    have h0 : 3 * (5 * (Y / d) / 3) ≤ 5 * (Y / d) := Nat.mul_div_le (5 * (Y / d)) 3
    have := Nat.mul_le_mul_right d h0
    nlinarith
  have hw : 2 ≤ Z / d := by rw [Nat.le_div_iff_mul_le hd]; omega
  omega

lemma T1 (X Y Z c d : ℕ) (hcd : c < d) (hdY : d ≤ Y) (hYc : Y ≤ 2 * c) (hYZ : Y ≤ Z) :
    2 * (Y / d) ≤ X / d + Z / d + 1 := by
  have hd : 0 < d := by omega
  have h1 : Y / d < 2 := (Nat.div_lt_iff_lt_mul hd).2 (by omega)
  have h2 : 1 ≤ Z / d := (Nat.le_div_iff_mul_le hd).2 (by omega)
  generalize X / d = u at *
  generalize Y / d = v at *
  generalize Z / d = w at *
  omega

lemma T3 (X Y Z d : ℕ) (hd : 0 < d) (h : 2 * d + 2 * Y ≤ X + Z) :
    2 * (Y / d) + 1 ≤ X / d + Z / d := by
  have e1 := Nat.div_add_mod X d
  have e2 := Nat.div_add_mod Z d
  have e3 := Nat.div_mul_le_self Y d
  have m1 := Nat.mod_lt X hd
  have m2 := Nat.mod_lt Z hd
  by_contra hc
  have : d * (X / d + Z / d) ≤ d * (2 * (Y / d)) := Nat.mul_le_mul_left d (by omega)
  nlinarith

lemma key (X Y c : ℕ) (h1 : Y < 2 * X) (h2 : 5 * Y < 3 * (2 * c)) (hY : 144 ≤ Y)
    (hpr : ∀ p, p.Prime → p ≤ Y → p ≤ c) :
    Y.factorial * Y.factorial ∣ X.factorial * (2 * c).factorial := by
  have hYZ : Y ≤ 2 * c := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  have := Fact.mk hp
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply]
  simp only [Nat.factorization_def _ hp]
  have hK : ∀ n, n ≤ X + 2 * c → Nat.log p n < X + 2 * c + 1 := fun n hn => by
    have := Nat.log_le_self p n; omega
  rw [padicValNat_factorial (hK Y (by omega)), padicValNat_factorial (hK X (by omega)),
    padicValNat_factorial (hK (2 * c) (by omega)), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hp2 := hp.two_le
  have hpos : ∀ i, 0 < p ^ i := fun i => pow_pos hp.pos i
  by_cases hex : ∃ j ∈ Finset.Ico 1 (X + 2 * c + 1), c < p ^ j ∧ p ^ j ≤ Y
  · obtain ⟨j, hjK, hcj, hjY⟩ := hex
    have hj1 : 1 ≤ j := (Finset.mem_Ico.1 hjK).1
    have hj2 : 2 ≤ j := by
      by_contra hne
      have hj : j = 1 := by omega
      subst hj
      rw [pow_one] at hcj hjY
      have := hpr p hp hjY
      omega
    have hpp : p * p ≤ Y := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
        _ ≤ Y := hjY
    have hsmall : 2 * p + 2 * Y ≤ X + 2 * c := by
      by_contra hne
      have h12 : Y < 12 * p := by omega
      have : p < 12 := by nlinarith
      nlinarith
    have huniq : ∀ i, c < p ^ i → p ^ i ≤ Y → i = j := by
      intro i hci hiY
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h' : p ^ (i + 1) ≤ p ^ j := Nat.pow_le_pow_right hp.pos h
        rw [pow_succ] at h'
        nlinarith [Nat.mul_le_mul_left (p ^ i) hp2]
      · have h' : p ^ (j + 1) ≤ p ^ i := Nat.pow_le_pow_right hp.pos h
        rw [pow_succ] at h'
        nlinarith [Nat.mul_le_mul_left (p ^ j) hp2]
    have h1K : 1 ∈ Finset.Ico 1 (X + 2 * c + 1) := by
      rw [Finset.mem_Ico]; omega
    have hterm : ∀ i ∈ Finset.Ico 1 (X + 2 * c + 1),
        (Y / p ^ i + Y / p ^ i) + (if i = 1 then 1 else 0) ≤
          (X / p ^ i + 2 * c / p ^ i) + (if i = j then 1 else 0) := by
      intro i _
      by_cases hi1 : i = 1
      · subst hi1
        have hne : (1 : ℕ) ≠ j := by omega
        rw [if_pos rfl, if_neg hne, pow_one]
        have := T3 X Y (2 * c) p hp.pos hsmall
        omega
      · rw [if_neg hi1]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl]
          have := T1 X Y (2 * c) c (p ^ i) hcj hjY hYZ hYZ
          omega
        · rw [if_neg hij]
          by_cases hci : p ^ i ≤ c
          · have := T0 X Y (2 * c) (p ^ i) (hpos i) h1 h2 (by omega)
            omega
          · have hYi : Y < p ^ i := by
              by_contra hh
              exact hij (huniq i (by omega) (by omega))
            rw [Nat.div_eq_of_lt hYi]
            simp
    have hs := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', h1K, hjK, if_true] at hs ⊢
    linarith
  · simp only [not_exists, not_and] at hex
    apply Finset.sum_le_sum
    intro i hi
    by_cases hci : p ^ i ≤ c
    · have := T0 X Y (2 * c) (p ^ i) (hpos i) h1 h2 (by omega)
      omega
    · have hYi : Y < p ^ i := by
        by_contra hh
        have := hex i hi (by omega)
        omega
      rw [Nat.div_eq_of_lt hYi]
      simp

lemma rowEnd_eq (k X Y m : ℕ) (hX : rowEnd k = X) (hY : rowEnd (k + 1) = Y) (hm : Y < m)
    (hd : (∏ i ∈ Finset.Icc (X + 1) Y, i) ∣ ∏ i ∈ Finset.Icc (Y + 1) m, i)
    (hmin : ∀ e, Y < e → (∏ i ∈ Finset.Icc (X + 1) Y, i) ∣ (∏ i ∈ Finset.Icc (Y + 1) e, i) →
      m ≤ e) :
    rowEnd (k + 2) = m := by
  rw [rowEnd, hX, hY]
  exact le_antisymm (Nat.sInf_le ⟨hm, hd⟩) (le_csInf ⟨m, hm, hd⟩ fun e he => hmin e he.1 he.2)

lemma rowEnd_prime (k X Y c : ℕ) (hX : rowEnd k = X) (hY : rowEnd (k + 1) = Y) (hc : c.Prime)
    (hXc : X < c) (hcY : c ≤ Y) (hY2 : Y < 2 * c)
    (hdvd : Y.factorial * Y.factorial ∣ X.factorial * (2 * c).factorial) :
    rowEnd (k + 2) = 2 * c := by
  apply rowEnd_eq k X Y (2 * c) hX hY hY2 (prod_dvd_of_fact X Y (2 * c) (by omega) (by omega) hdvd)
  intro e he hd
  have hcd : c ∣ ∏ i ∈ Finset.Icc (X + 1) Y, i :=
    Finset.dvd_prod_of_mem _ (by rw [Finset.mem_Icc]; omega)
  obtain ⟨i, hi, hci⟩ := (Prime.dvd_finset_prod_iff hc.prime _).1 (hcd.trans hd)
  rw [Finset.mem_Icc] at hi
  obtain ⟨t, rfl⟩ := hci
  have ht : 2 ≤ t := by
    by_contra h
    have h' : t < 2 := by omega
    interval_cases t <;> omega
  nlinarith

lemma maxPrime_eq (m c : ℕ) (hlo : rowEnd m < c) (hhi : c ≤ rowEnd (m + 1)) (hc : c.Prime)
    (hall : ∀ p, p.Prime → p ≤ rowEnd (m + 1) → p ≤ c) : maxPrime (m + 1) = c := by
  simp only [maxPrime, row, Nat.add_sub_cancel]
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact hall p hp.2 hp.1.2
  · exact Finset.le_sup (f := id) (by rw [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by omega, hhi⟩, hc⟩)

lemma B_succ (k : ℕ) (hk : 1 ≤ k) :
    A006992 (k + 1) = Nat.findGreatest Nat.Prime (2 * A006992 k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

lemma fg_prime (b : ℕ) (hb : 2 ≤ b) : (Nat.findGreatest Nat.Prime (2 * b - 1)).Prime :=
  Nat.findGreatest_spec (m := 2) (by omega) Nat.prime_two

lemma fg_le (b : ℕ) : Nat.findGreatest Nat.Prime (2 * b - 1) ≤ 2 * b - 1 :=
  Nat.findGreatest_le _

lemma fg_max (b : ℕ) (hb : 2 ≤ b) (p : ℕ) (hp : p.Prime) (hpb : p ≤ 2 * b) :
    p ≤ Nat.findGreatest Nat.Prime (2 * b - 1) := by
  apply Nat.le_findGreatest _ hp
  rcases Nat.lt_or_ge p (2 * b) with h | h
  · omega
  · exfalso
    have hp2 : p = 2 * b := by omega
    have := Nat.Prime.eq_one_or_self_of_dvd hp 2 ⟨b, hp2⟩
    omega

lemma fg_nagura (h : (∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n)) (b : ℕ) (hb : 15 ≤ b) :
    5 * b < 3 * Nat.findGreatest Nat.Prime (2 * b - 1) := by
  obtain ⟨p, hp, h1, h2⟩ := h (5 * b / 3) (by omega)
  have := Nat.le_findGreatest (P := Nat.Prime) (show p ≤ 2 * b - 1 by omega) hp
  omega

lemma fg_val (n m : ℕ) (hm : m ≤ n) (hp : m.Prime) (h : ∀ k, m < k → k ≤ n → ¬ k.Prime) :
    Nat.findGreatest Nat.Prime n = m :=
  Nat.findGreatest_eq_iff.2 ⟨hm, fun _ => hp, fun k hk1 hk2 => h k hk1 hk2⟩

lemma B1 : A006992 1 = 2 := rfl

lemma B2 : A006992 2 = 3 := by
  rw [B_succ 1 le_rfl, B1]
  exact fg_val 3 3 le_rfl (by norm_num) (fun k h1 h2 => by omega)

lemma B3 : A006992 3 = 5 := by
  rw [B_succ 2 (by norm_num), B2]
  exact fg_val 5 5 le_rfl (by norm_num) (fun k h1 h2 => by omega)

lemma B4 : A006992 4 = 7 := by
  rw [B_succ 3 (by norm_num), B3]
  exact fg_val 9 7 (by norm_num) (by norm_num) (fun k h1 h2 => by interval_cases k <;> norm_num)

lemma B5 : A006992 5 = 13 := by
  rw [B_succ 4 (by norm_num), B4]
  exact fg_val 13 13 le_rfl (by norm_num) (fun k h1 h2 => by omega)

lemma B6 : A006992 6 = 23 := by
  rw [B_succ 5 (by norm_num), B5]
  exact fg_val 25 23 (by norm_num) (by norm_num) (fun k h1 h2 => by interval_cases k <;> norm_num)

lemma B7 : A006992 7 = 43 := by
  rw [B_succ 6 (by norm_num), B6]
  exact fg_val 45 43 (by norm_num) (by norm_num) (fun k h1 h2 => by interval_cases k <;> norm_num)

lemma B8 : A006992 8 = 83 := by
  rw [B_succ 7 (by norm_num), B7]
  exact fg_val 85 83 (by norm_num) (by norm_num) (fun k h1 h2 => by interval_cases k <;> norm_num)

lemma Bfacts (h : (∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n)) (k : ℕ) (hk : 7 ≤ k) :
    43 ≤ A006992 k ∧ 5 * A006992 k < 3 * A006992 (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => rw [B7, B8]; norm_num
  | succ k hk ih =>
    refine ⟨by omega, ?_⟩
    rw [B_succ (k + 1) (by omega)]
    exact fg_nagura h _ (by omega)

lemma Bge2 (h : (∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n)) (k : ℕ) (hk : 1 ≤ k) : 2 ≤ A006992 k := by
  rcases Nat.lt_or_ge k 7 with hk7 | hk7
  · interval_cases k <;> simp [B1, B2, B3, B4, B5, B6]
  · have := (Bfacts h k hk7).1
    omega

lemma R0 : rowEnd 0 = 0 := rfl

lemma R1 : rowEnd 1 = 1 := rfl

lemma R2 : rowEnd 2 = 2 :=
  rowEnd_eq 0 0 1 2 R0 R1 (by norm_num) (by simp) (fun e he _ => by omega)

lemma R3 : rowEnd 3 = 4 :=
  rowEnd_eq 1 1 2 4 R1 R2 (by norm_num) (by decide) (fun e he hd => by
    by_contra hlt
    have he3 : e = 3 := by omega
    subst he3
    revert hd
    decide)

lemma R4 : rowEnd 4 = 8 :=
  rowEnd_eq 2 2 4 8 R2 R3 (by norm_num) (by decide) (fun e he hd => by
    by_contra hlt
    interval_cases e <;> revert hd <;> decide)

lemma R5 : rowEnd 5 = 14 :=
  rowEnd_prime 3 4 8 7 R3 R4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

lemma R6 : rowEnd 6 = 26 :=
  rowEnd_prime 4 8 14 13 R4 R5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

lemma R7 : rowEnd 7 = 46 :=
  rowEnd_prime 5 14 26 23 R5 R6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

lemma R8 : rowEnd 8 = 86 :=
  rowEnd_prime 6 26 46 43 R6 R7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

lemma R9 : rowEnd 9 = 166 :=
  rowEnd_prime 7 46 86 83 R7 R8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)

lemma RE (h : (∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n)) (k : ℕ) (hk : 8 ≤ k) :
    rowEnd k = 2 * A006992 (k - 1) ∧ rowEnd (k + 1) = 2 * A006992 k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨by rw [R8, show 8 - 1 = 7 from rfl, B7], by rw [R9, B8]⟩
  | succ k hk ih =>
    refine ⟨by rw [Nat.add_sub_cancel]; exact ih.2, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hX : rowEnd (j + 1) = 2 * A006992 j := by
      have := ih.1
      rwa [Nat.add_sub_cancel] at this
    have hc : A006992 (j + 1 + 1) = Nat.findGreatest Nat.Prime (2 * A006992 (j + 1) - 1) :=
      B_succ (j + 1) (by omega)
    have ha2 : 2 ≤ A006992 j := Bge2 h j (by omega)
    have hba : A006992 (j + 1) = Nat.findGreatest Nat.Prime (2 * A006992 j - 1) :=
      B_succ j (by omega)
    have hb_le : A006992 (j + 1) ≤ 2 * A006992 j - 1 := hba ▸ fg_le _
    have hf1 := Bfacts h j (by omega)
    have hf2 := Bfacts h (j + 1) (by omega)
    have hcpr := fg_prime (A006992 (j + 1)) (by omega)
    have hcle := fg_le (A006992 (j + 1))
    have hcmax := fg_max (A006992 (j + 1)) (by omega)
    rw [← hc] at hcpr hcle hcmax
    apply rowEnd_prime (j + 1) (2 * A006992 j) (2 * A006992 (j + 1)) _ hX ih.2 hcpr
      (by omega) (by omega) (by omega)
    exact key _ _ _ (by omega) (by omega) (by omega) (fun p hp hpY => hcmax p hp hpY)

lemma Bgap (h : (∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n)) (j : ℕ) (hj : 4 ≤ j) : 2 * A006992 j < A006992 (j + 2) := by
  rcases Nat.lt_or_ge j 7 with hj7 | hj7
  · interval_cases j <;> norm_num [B4, B5, B6, B7, B8]
  · have h1 := Bfacts h j hj7
    have h2 := Bfacts h (j + 1) (by omega)
    show 2 * A006992 j < A006992 (j + 1 + 1)
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090907.main := by
  intro h1 h2
  have h : (∀ n : ℕ, 25 ≤ n → ∃ p : ℕ, p.Prime ∧ n < p ∧ 5 * p < 6 * n) := fun n hn =>
    if hn' : n ≤ 1000 then h1 n hn hn' else h2 n (by omega)
  intro n hn
  have hR : ∀ k, 5 ≤ k → rowEnd k = 2 * A006992 (k - 1) := by
    intro k hk
    rcases Nat.lt_or_ge k 8 with hk8 | hk8
    · interval_cases k <;> norm_num [R5, R6, R7, B4, B5, B6]
    · exact (RE h k hk8).1
  have hM : maxPrime (n - 1) = A006992 (n - 1) := by
    obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
    have hm3 : 3 ≤ m := by omega
    rw [hm]
    have hc : A006992 (m + 1) = Nat.findGreatest Nat.Prime (2 * A006992 m - 1) :=
      B_succ m (by omega)
    have hb2 := Bge2 h m (by omega)
    have hcpr := fg_prime _ hb2
    have hcle := fg_le (A006992 m)
    have hcmax := fg_max _ hb2
    rw [← hc] at hcpr hcle hcmax
    have hY : rowEnd (m + 1) ≤ 2 * A006992 m ∧ A006992 (m + 1) ≤ rowEnd (m + 1) ∧
        rowEnd m < A006992 (m + 1) := by
      rcases Nat.lt_or_ge m 5 with hm5 | hm5
      · interval_cases m <;> norm_num [R3, R4, R5, B3, B4, B5]
      · have e1 := hR (m + 1) (by omega)
        have e2 := hR m hm5
        have g := Bgap h (m - 1) (by omega)
        rw [Nat.add_sub_cancel] at e1
        have hm' : m - 1 + 2 = m + 1 := by omega
        rw [hm'] at g
        rw [e1, e2]
        omega
    exact maxPrime_eq m _ hY.2.2 hY.2.1 hcpr (fun p hp hpY => hcmax p hp (le_trans hpY hY.1))
  exact ⟨by rw [hM]; exact hR n (by omega), hM⟩

end OMA.R_oeis_a090907_R1

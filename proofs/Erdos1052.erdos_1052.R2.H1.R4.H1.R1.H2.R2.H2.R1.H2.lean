import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R4.H1.R1.H2.R2.H2.R1.H2: Zsigmondy for q^e+1 with e even: the value of the 2e-th cyclotomic polynomial at q is not a power of two times the one possible non-primitive odd prime, so some prime r has order of q equal to 2e, hence r = 1 mod 2e and r > 2e; base 2 uses the same argument with a sharper size bound
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R1_H2_R2_H2_R1.H2 := by
  have cycDvd : ∀ n d : ℕ, d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval 2).natAbs * (2 ^ d - 1) ∣ 2 ^ n - 1 := by
    intro n d hdn hlt hd0
    have h := Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨hdn, hlt⟩)
    have h2 := Polynomial.eval_dvd (x := (2 : ℤ)) h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h2
    have hpos : 0 ≤ (Polynomial.cyclotomic n ℤ).eval 2 := (Polynomial.cyclotomic_pos' n (R := ℤ) (x := 2) (by norm_num)).le
    have h3 : (Polynomial.cyclotomic n ℤ).eval 2 * ((2 : ℤ) ^ d - 1) ∣ (2 : ℤ) ^ n - 1 := by
      rw [mul_comm]; exact h2
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, Int.natAbs_of_nonneg hpos, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    exact h3
  have cycOrd : ∀ n p : ℕ, p.Prime → p ∣ ((Polynomial.cyclotomic n ℤ).eval 2).natAbs → ¬ p ∣ n → orderOf (2 : ZMod p) = n := by
    intro n p hp hdvd hpn
    haveI hprime : Fact p.Prime := ⟨hp⟩
    have hroot : Polynomial.IsRoot (Polynomial.cyclotomic n (ZMod p)) (2 : ZMod p) := by
      have h2 : (2 : ZMod p) = Int.castRingHom (ZMod p) 2 := by simp
      rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int n (ZMod p), Polynomial.eval_map, h2,
        Polynomial.eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.mpr hdvd)
    haveI : NeZero (n : ZMod p) := NeZero.of_not_dvd (ZMod p) hpn
    exact (Polynomial.isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm
  have cycNonprim : ∀ n p F : ℕ, F = ((Polynomial.cyclotomic n ℤ).eval 2).natAbs → 0 < n → p.Prime → p ∣ F → p ∣ n → ¬ p ^ 2 ∣ F ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q < p := by
    intro n p F hF hn hp hpF hpn
    haveI : Fact p.Prime := ⟨hp⟩
    have hcd : ∀ n d : ℕ, d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval 2).natAbs * (2 ^ d - 1) ∣ 2 ^ n - 1 := cycDvd
    have hF0 : F ≠ 0 := by
      rw [hF]
      exact Int.natAbs_ne_zero.mpr (Polynomial.cyclotomic_pos' n (R := ℤ) (x := 2) (by norm_num)).ne'
    have hdv : ∀ d : ℕ, d ∣ n → d < n → 0 < d → F * (2 ^ d - 1) ∣ 2 ^ n - 1 := by
      intro d h1 h2 h3; rw [hF]; exact hcd n d h1 h2 h3
    have hn2 : 2 ≤ n := le_trans hp.two_le (Nat.le_of_dvd hn hpn)
    have hF2 : F ∣ 2 ^ n - 1 := by
      have h := hdv 1 (one_dvd n) (by omega) one_pos
      simpa using h
    have hp2n : p ∣ 2 ^ n - 1 := dvd_trans hpF hF2
    have h1n : ∀ m : ℕ, 1 ≤ 2 ^ m := fun m => Nat.one_le_two_pow
    have hpodd : Odd p := by
      rcases hp.eq_two_or_odd' with h | h
      · exfalso
        rw [h] at hp2n
        have h2n : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
        have h1 := h1n n
        omega
      · exact h
    have hp2 : ¬ p ∣ 2 := by
      intro h
      have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      rw [h2] at hpodd
      exact absurd hpodd (by decide)
    have conv : ∀ m : ℕ, p ∣ 2 ^ m - 1 ↔ (2 : ZMod p) ^ m = 1 := by
      intro m
      rw [← CharP.cast_eq_zero_iff (ZMod p) p (2 ^ m - 1), Nat.cast_sub (h1n m), sub_eq_zero]
      simp
    have hvF : 1 ≤ padicValNat p F := one_le_padicValNat_of_dvd hF0 hpF
    have K : ∀ q : ℕ, q.Prime → q ∣ n → p ∣ 2 ^ (n / q) - 1 → padicValNat p F ≤ padicValNat p q := by
      intro q hq hqn hpe
      have he0 : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos
      have helt : n / q < n := Nat.div_lt_self hn hq.one_lt
      have hen : n / q ∣ n := Nat.div_dvd_of_dvd hqn
      have D := hdv (n / q) hen helt he0
      have hx1 : 1 < 2 ^ (n / q) := Nat.one_lt_two_pow (by omega)
      have hnd : ¬ p ∣ 2 ^ (n / q) := fun h => hp2 (hp.dvd_of_dvd_pow h)
      have L := padicValNat.pow_sub_pow hpodd hx1 hpe hnd hq.ne_zero
      rw [one_pow, ← pow_mul, Nat.div_mul_cancel hqn] at L
      have hne1 : 2 ^ (n / q) - 1 ≠ 0 := by omega
      have hne2 : 2 ^ n - 1 ≠ 0 := by
        have h2 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
        omega
      have M := padicValNat.mul (p := p) hF0 hne1
      have hle : padicValNat p (F * (2 ^ (n / q) - 1)) ≤ padicValNat p (2 ^ n - 1) :=
        (padicValNat_dvd_iff_le hne2).mp (dvd_trans pow_padicValNat_dvd D)
      omega
    refine ⟨?_, ?_⟩
    · intro hsq
      have h2 : 2 ≤ padicValNat p F := (padicValNat_dvd_iff_le hF0).mp hsq
      have hpe : p ∣ 2 ^ (n / p) - 1 := by
        rw [conv]
        have h1 : (2 : ZMod p) ^ n = 1 := (conv n).mp hp2n
        have h3 : ((2 : ZMod p) ^ (n / p)) ^ p = (2 : ZMod p) ^ (n / p) := ZMod.pow_card _
        rw [← h3, ← pow_mul, Nat.div_mul_cancel hpn]
        exact h1
      have h4 := K p hp hpn hpe
      have hself : padicValNat p p = 1 := padicValNat.self hp.one_lt
      omega
    · intro q hq hqn hqp
      have hne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have h1 : (2 : ZMod p) ^ n = 1 := (conv n).mp hp2n
        rw [h0, zero_pow (by omega)] at h1
        exact zero_ne_one h1
      have hd1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne
      have hdn : orderOf (2 : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one ((conv n).mp hp2n)
      have hd0 : 0 < orderOf (2 : ZMod p) := Nat.pos_of_dvd_of_pos hdn hn
      have hnot : ¬ orderOf (2 : ZMod p) ∣ n / q := by
        intro hdiv
        have hpe : p ∣ 2 ^ (n / q) - 1 := by
          rw [conv]
          obtain ⟨c, hc⟩ := hdiv
          rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
        have h1 := K q hq hqn hpe
        have hpq : ¬ p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
        have h0 : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd hpq
        omega
      have hqd : q ∣ orderOf (2 : ZMod p) := by
        by_contra hqd
        have hcop : Nat.Coprime (orderOf (2 : ZMod p)) q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
        apply hnot
        have h3 : orderOf (2 : ZMod p) ∣ n / q * q := by
          rw [Nat.div_mul_cancel hqn]; exact hdn
        exact hcop.dvd_of_dvd_mul_right h3
      have h1 : q ≤ orderOf (2 : ZMod p) := Nat.le_of_dvd hd0 hqd
      have h2le := hp.two_le
      have h2 : orderOf (2 : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hd1
      omega
  have cycCast : ∀ n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval 2 → r < ((Polynomial.cyclotomic n ℤ).eval 2).natAbs := by
    intro n r h
    have hc := Polynomial.cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom ℝ)
    have hc2 : (((Polynomial.cyclotomic n ℤ).eval 2 : ℤ) : ℝ) = (Polynomial.cyclotomic n ℝ).eval 2 := by
      first
        | simpa using hc.symm
        | (rw [eq_intCast, eq_intCast] at hc; rw [← hc]; norm_num)
    have hpos : 0 ≤ (Polynomial.cyclotomic n ℤ).eval 2 := (Polynomial.cyclotomic_pos' n (R := ℤ) (x := 2) (by norm_num)).le
    have h3 : ((((Polynomial.cyclotomic n ℤ).eval 2).natAbs : ℕ) : ℤ) = (Polynomial.cyclotomic n ℤ).eval 2 := Int.natAbs_of_nonneg hpos
    have h4 : (r : ℤ) < (Polynomial.cyclotomic n ℤ).eval 2 := by
      have h5 : ((r : ℤ) : ℝ) < (((Polynomial.cyclotomic n ℤ).eval 2 : ℤ) : ℝ) := by
        rw [hc2]; exact_mod_cast h
      exact_mod_cast h5
    have h6 : (r : ℤ) < ((((Polynomial.cyclotomic n ℤ).eval 2).natAbs : ℕ) : ℤ) := by
      rw [h3]; exact h4
    exact_mod_cast h6
  have cycBigEven : ∀ a r : ℕ, 0 < a → Even a → r.Prime → r ∣ a → r < ((Polynomial.cyclotomic (2 * a) ℤ).eval 2).natAbs := by
    intro a r ha hev hr hra
    have hcc : ∀ n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval 2 → r < ((Polynomial.cyclotomic n ℤ).eval 2).natAbs := cycCast
    apply hcc
    have h2a : (2 : ℕ) ∣ a := hev.two_dvd
    have hexp := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two h2a ℝ
    have hev2 : (Polynomial.cyclotomic (2 * a) ℝ).eval 2 = (Polynomial.cyclotomic a ℝ).eval 4 := by
      rw [mul_comm 2 a, ← hexp, Polynomial.expand_eval]; norm_num
    have ha2 : 2 ≤ a := Nat.le_of_dvd ha h2a
    have hlow := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval (n := a) (q := 4) ha2 (by norm_num)
    have h43 : ((4 : ℝ) - 1) = 3 := by norm_num
    rw [h43] at hlow
    have htot : r - 1 ≤ Nat.totient a := by
      have h := Nat.totient_dvd_of_dvd hra
      rw [Nat.totient_prime hr] at h
      exact Nat.le_of_dvd (Nat.totient_pos.mpr ha) h
    have h2le := hr.two_le
    have hr3 : r < 3 ^ (r - 1) := by
      have h1 : r - 1 < 2 ^ (r - 1) := by
        first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _
      have h2 : 2 ^ (r - 1) < 3 ^ (r - 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
      omega
    have hr3' : (r : ℝ) < 3 ^ (r - 1) := by exact_mod_cast hr3
    have hpow : (3 : ℝ) ^ (r - 1) ≤ 3 ^ Nat.totient a := pow_le_pow_right₀ (by norm_num) htot
    rw [hev2]
    linarith
  have cycBigOdd : ∀ a r : ℕ, 0 < a → Odd a → r.Prime → r ∣ a → (5 ≤ r ∨ r ^ 2 ∣ a) → r < ((Polynomial.cyclotomic (2 * a) ℤ).eval 2).natAbs := by
    intro a r ha hodd hr hra hcase
    have hcc : ∀ n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval 2 → r < ((Polynomial.cyclotomic n ℤ).eval 2).natAbs := cycCast
    apply hcc
    have hr2 : r ≠ 2 := by
      intro h2
      rw [h2] at hra
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hra)
    have h2le := hr.two_le
    have hr3 : 3 ≤ r := by omega
    obtain ⟨k, m, hrm, ham⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha.ne' r hr.ne_one
    have hk : k ≠ 0 := by
      intro hk0
      apply hrm
      rw [hk0, pow_zero, one_mul] at ham
      rw [← ham]; exact hra
    obtain ⟨j, hj⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hj] at ham
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at ham; omega
      · exact h
    have hrM : ¬ r ∣ 2 * m := by
      intro h
      rcases (Nat.Prime.dvd_mul hr).1 h with h | h
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
      · exact hrm h
    have iter : ∀ (i : ℕ) (x : ℝ), (Polynomial.cyclotomic (2 * m * r * r ^ i) ℝ).eval x = (Polynomial.cyclotomic (2 * m * r) ℝ).eval (x ^ (r ^ i)) := by
      intro i
      induction i with
      | zero => intro x; simp
      | succ i ih =>
        intro x
        have hdiv : r ∣ 2 * m * r * r ^ i := Dvd.dvd.mul_right (Dvd.intro_left (2 * m) rfl) _
        have h := Polynomial.cyclotomic_expand_eq_cyclotomic hr hdiv ℝ
        have e : 2 * m * r * r ^ (i + 1) = 2 * m * r * r ^ i * r := by ring
        have e2 : (x ^ r) ^ (r ^ i) = x ^ (r ^ (i + 1)) := by
          rw [← pow_mul, pow_succ, mul_comm]
        rw [e, ← h, Polynomial.expand_eval, ih (x ^ r), e2]
    have hmul : ∀ y : ℝ, (Polynomial.cyclotomic (2 * m * r) ℝ).eval y * (Polynomial.cyclotomic (2 * m) ℝ).eval y = (Polynomial.cyclotomic (2 * m) ℝ).eval (y ^ r) := by
      intro y
      have h := Polynomial.cyclotomic_expand_eq_cyclotomic_mul hr hrM ℝ
      rw [← Polynomial.eval_mul, ← h, Polynomial.expand_eval]
    have h2a : 2 * a = 2 * m * r * r ^ j := by
      rw [ham]; ring
    have hj1 : 1 ≤ r ^ j := Nat.one_le_pow _ _ hr.pos
    have hb2' : (2 : ℝ) ≤ 2 ^ (r ^ j) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (r ^ j) := pow_le_pow_right₀ (by norm_num) hj1
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 ^ (r ^ j) := ⟨_, rfl⟩
    have hb2 : (2 : ℝ) ≤ b := by rw [hb]; exact hb2'
    have hΦ : (Polynomial.cyclotomic (2 * a) ℝ).eval 2 * (Polynomial.cyclotomic (2 * m) ℝ).eval b = (Polynomial.cyclotomic (2 * m) ℝ).eval (b ^ r) := by
      rw [h2a, iter j 2, ← hb]; exact hmul b
    have hb1 : (1 : ℝ) < b := by linarith
    have hb0 : (0 : ℝ) ≤ b := by linarith
    have hbr1 : (1 : ℝ) < b ^ r := by
      calc (1 : ℝ) < b := hb1
        _ = b ^ 1 := by ring
        _ ≤ b ^ r := pow_le_pow_right₀ hb1.le hr.pos
    have hup := Polynomial.cyclotomic_eval_le_add_one_pow_totient hb1 (2 * m)
    have hlo := Polynomial.sub_one_pow_totient_le_cyclotomic_eval hbr1 (2 * m)
    have hposM : 0 < (Polynomial.cyclotomic (2 * m) ℝ).eval b := Polynomial.cyclotomic_pos' (2 * m) hb1
    have hφ : Nat.totient (2 * m) ≠ 0 := (Nat.totient_pos.mpr (by omega)).ne'
    have hkey0 : (2 * r : ℝ) ≤ b ^ (r - 1) := by
      rcases Nat.lt_or_ge r 5 with h5 | h5
      · have hsq : r ^ 2 ∣ a := by
          rcases hcase with h | h
          · omega
          · exact h
        have hj0 : j ≠ 0 := by
          intro hj0
          rw [hj0] at ham
          rw [ham, zero_add, pow_one, pow_two] at hsq
          exact hrm (Nat.dvd_of_mul_dvd_mul_left hr.pos hsq)
        have hj3 : 3 ≤ r ^ j := by
          calc 3 ≤ r := hr3
            _ = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ j := Nat.pow_le_pow_right hr.pos (by omega)
        have hb8 : (8 : ℝ) ≤ b := by
          rw [hb]
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (r ^ j) := pow_le_pow_right₀ (by norm_num) hj3
        have h2 : b ^ 2 ≤ b ^ (r - 1) := pow_le_pow_right₀ hb1.le (by omega)
        have h3 : (r : ℝ) ≤ 4 := by exact_mod_cast (by omega : r ≤ 4)
        have h4 : (64 : ℝ) ≤ b ^ 2 := by nlinarith
        linarith
      · have hp2 : ∀ t : ℕ, 5 ≤ t → 2 * t ≤ 2 ^ (t - 1) := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => norm_num
          | succ t ht ih =>
            have e : t + 1 - 1 = (t - 1) + 1 := by omega
            rw [e, pow_succ]
            omega
        have h1 : (2 * r : ℝ) ≤ 2 ^ (r - 1) := by exact_mod_cast hp2 r h5
        have h2 : (2 : ℝ) ^ (r - 1) ≤ b ^ (r - 1) := pow_le_pow_left₀ (by norm_num) hb2 _
        linarith
    have hrr : (3 : ℝ) ≤ r := by exact_mod_cast hr3
    have hkey : (r : ℝ) * (b + 1) < b ^ r - 1 := by
      have e : b ^ r = b * b ^ (r - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]
      nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hkey0), mul_nonneg (by linarith : (0 : ℝ) ≤ (r : ℝ)) (sub_nonneg.mpr hb2)]
    by_contra hle
    push_neg at hle
    have h1 : (Polynomial.cyclotomic (2 * m) ℝ).eval (b ^ r) ≤ r * (b + 1) ^ Nat.totient (2 * m) := by
      rw [← hΦ]
      exact mul_le_mul hle hup hposM.le (Nat.cast_nonneg r)
    have h2 : ((r : ℝ) * (b + 1)) ^ Nat.totient (2 * m) < (b ^ r - 1) ^ Nat.totient (2 * m) :=
      pow_lt_pow_left₀ hkey (mul_nonneg (Nat.cast_nonneg r) (by linarith)) hφ
    have h3 : (r : ℝ) * (b + 1) ^ Nat.totient (2 * m) ≤ ((r : ℝ) * (b + 1)) ^ Nat.totient (2 * m) := by
      rw [mul_pow]
      have hr1 : (1 : ℝ) ≤ r := by linarith
      have h4 : (r : ℝ) ≤ (r : ℝ) ^ Nat.totient (2 * m) := le_self_pow₀ hr1 hφ
      exact mul_le_mul_of_nonneg_right h4 (pow_nonneg (by linarith) _)
    linarith
  have bang2 : ∀ a : ℕ, 3 < a → ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ a + 1 ∧ 2 * a ∣ r - 1 := by
    intro a ha
    have hcd : ∀ n d : ℕ, d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval 2).natAbs * (2 ^ d - 1) ∣ 2 ^ n - 1 := cycDvd
    have hco : ∀ n p : ℕ, p.Prime → p ∣ ((Polynomial.cyclotomic n ℤ).eval 2).natAbs → ¬ p ∣ n → orderOf (2 : ZMod p) = n := cycOrd
    have hcn : ∀ n p F : ℕ, F = ((Polynomial.cyclotomic n ℤ).eval 2).natAbs → 0 < n → p.Prime → p ∣ F → p ∣ n → ¬ p ^ 2 ∣ F ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q < p := cycNonprim
    have hcc : ∀ n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval 2 → r < ((Polynomial.cyclotomic n ℤ).eval 2).natAbs := cycCast
    have hbe : ∀ a r : ℕ, 0 < a → Even a → r.Prime → r ∣ a → r < ((Polynomial.cyclotomic (2 * a) ℤ).eval 2).natAbs := cycBigEven
    have hbo : ∀ a r : ℕ, 0 < a → Odd a → r.Prime → r ∣ a → (5 ≤ r ∨ r ^ 2 ∣ a) → r < ((Polynomial.cyclotomic (2 * a) ℤ).eval 2).natAbs := cycBigOdd
    obtain ⟨F, hF⟩ : ∃ F : ℕ, F = ((Polynomial.cyclotomic (2 * a) ℤ).eval 2).natAbs := ⟨_, rfl⟩
    have hn0 : 0 < 2 * a := by omega
    have hF1 : 1 < F := by
      rw [hF]
      apply hcc
      have h := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval (n := 2 * a) (q := 2) (by omega) (by norm_num)
      have e : ((2 : ℝ) - 1) ^ Nat.totient (2 * a) = 1 := by norm_num
      rw [e] at h
      exact_mod_cast h
    have hF2 : F ∣ 2 ^ (2 * a) - 1 := by
      have h := hcd (2 * a) 1 (one_dvd _) (by omega) one_pos
      rw [← hF] at h
      simpa using h
    have hex : ∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ¬ p ∣ 2 * a := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨r, hr⟩ : ∃ r : ℕ, r = F.minFac := ⟨_, rfl⟩
      have hrp : r.Prime := by
        rw [hr]; exact Nat.minFac_prime (by omega)
      have hrF : r ∣ F := by
        rw [hr]; exact Nat.minFac_dvd F
      have hrn : r ∣ 2 * a := hcon r hrp hrF
      obtain ⟨hsq, hbig⟩ := hcn (2 * a) r F hF hn0 hrp hrF hrn
      have huniq : ∀ {d : ℕ}, d.Prime → d ∣ F → d = r := by
        intro d hd hdF
        by_contra hne
        have hdn := hcon d hd hdF
        obtain ⟨_, hbig'⟩ := hcn (2 * a) d F hF hn0 hd hdF hdn
        have h1 := hbig d hd hdn hne
        have h2 := hbig' r hrp hrn (Ne.symm hne)
        omega
      have hFr := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : F ≠ 0) huniq
      obtain ⟨t, ht⟩ : ∃ t : ℕ, t = F.primeFactorsList.length := ⟨_, rfl⟩
      rw [← ht] at hFr
      have hFeq : F = r := by
        rcases Nat.lt_or_ge t 2 with h | h
        · have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with h0 | h1
          · rw [h0, pow_zero] at hFr; omega
          · rw [h1, pow_one] at hFr; exact hFr
        · exfalso
          apply hsq
          rw [hFr]
          exact pow_dvd_pow r h
      have hr2 : r ≠ 2 := by
        intro h2
        have h3 : r ∣ 2 ^ (2 * a) - 1 := by
          rw [← hFeq]; exact hF2
        rw [h2] at h3
        have h2n : 2 ∣ 2 ^ (2 * a) := dvd_pow_self 2 (by omega)
        have h1 : 1 ≤ 2 ^ (2 * a) := Nat.one_le_two_pow
        omega
      have hra : r ∣ a := by
        rcases (Nat.Prime.dvd_mul hrp).1 hrn with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 h) hr2
        · exact h
      have hlt : r < F := by
        rw [hF]
        rcases Nat.even_or_odd a with hev | hod
        · exact hbe a r (by omega) hev hrp hra
        · by_cases hc : 5 ≤ r ∨ r ^ 2 ∣ a
          · exact hbo a r (by omega) hod hrp hra hc
          · exfalso
            push_neg at hc
            obtain ⟨hc1, hc2⟩ := hc
            obtain ⟨m', hm'⟩ := hra
            have hm1 : m' ≠ 1 := by
              intro h1
              rw [h1, mul_one] at hm'
              have hr4 : r = 4 := by omega
              rw [hr4] at hrp
              exact absurd hrp (by decide)
            have hq := Nat.minFac_prime hm1
            have hqm : m'.minFac ∣ m' := Nat.minFac_dvd m'
            have hqn : m'.minFac ∣ 2 * a := by
              rw [hm']; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hqm r) 2
            have hqr : m'.minFac ≠ r := by
              intro h
              apply hc2
              have hrm' : r ∣ m' := by
                rw [← h]; exact hqm
              rw [hm', pow_two]
              exact Nat.mul_dvd_mul_left r hrm'
            have hqlt := hbig _ hq hqn hqr
            have hq2 : m'.minFac ≠ 2 := by
              intro h2
              have h2m : 2 ∣ m' := by
                rw [← h2]; exact hqm
              have h2a : 2 ∣ a := by
                rw [hm']; exact Dvd.dvd.mul_left h2m r
              exact (Nat.not_even_iff_odd.mpr hod) (even_iff_two_dvd.mpr h2a)
            have h2le := hq.two_le
            have hr4 : r = 4 := by omega
            rw [hr4] at hrp
            exact absurd hrp (by decide)
      omega
    obtain ⟨p, hp, hpF, hpn⟩ := hex
    have hord := hco (2 * a) p hp (by rw [← hF]; exact hpF) hpn
    haveI : Fact p.Prime := ⟨hp⟩
    have h1 : ((2 : ZMod p) ^ a) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm a 2, ← hord]
      exact pow_orderOf_eq_one _
    have h2 : (2 : ZMod p) ^ a ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; omega)
    have h3 : (2 : ZMod p) ^ a = -1 := (sq_eq_one_iff.mp h1).resolve_left h2
    have hne : (2 : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega), zero_pow (by norm_num)] at h1
      exact zero_ne_one h1
    refine ⟨p, hp, ?_, ?_⟩
    · have h4 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [h3]
        ring
      exact (CharP.cast_eq_zero_iff (ZMod p) p (2 ^ a + 1)).mp h4
    · have h5 := ZMod.orderOf_dvd_card_sub_one hne
      rw [hord] at h5
      exact h5
  have gDvd : ∀ c n d : ℕ, 2 ≤ c → d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs * (c ^ d - 1) ∣ c ^ n - 1 := by
    intro c n d hc hdn hlt hd0
    have h := Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (Nat.mem_properDivisors.mpr ⟨hdn, hlt⟩)
    have h2 := Polynomial.eval_dvd (x := (c : ℤ)) h
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at h2
    have hc1 : (1 : ℤ) < (c : ℤ) := by exact_mod_cast (show 1 < c by omega)
    have hpos : 0 ≤ (Polynomial.cyclotomic n ℤ).eval (c : ℤ) := (Polynomial.cyclotomic_pos' n hc1).le
    have h3 : (Polynomial.cyclotomic n ℤ).eval (c : ℤ) * ((c : ℤ) ^ d - 1) ∣ (c : ℤ) ^ n - 1 := by
      rw [mul_comm]; exact h2
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, Int.natAbs_of_nonneg hpos, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
    push_cast
    exact h3
  have gOrd : ∀ c n p : ℕ, p.Prime → p ∣ ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → ¬ p ∣ n → orderOf (c : ZMod p) = n := by
    intro c n p hp hdvd hpn
    haveI hprime : Fact p.Prime := ⟨hp⟩
    have hroot : Polynomial.IsRoot (Polynomial.cyclotomic n (ZMod p)) (c : ZMod p) := by
      have h2 : (c : ZMod p) = Int.castRingHom (ZMod p) (c : ℤ) := by simp
      rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int n (ZMod p), Polynomial.eval_map, h2,
        Polynomial.eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.mpr hdvd)
    haveI : NeZero (n : ZMod p) := NeZero.of_not_dvd (ZMod p) hpn
    exact (Polynomial.isRoot_cyclotomic_iff.mp hroot).eq_orderOf.symm
  have gNonprim : ∀ c n p F : ℕ, F = ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → 2 ≤ c → 0 < n → p.Prime → Odd p → p ∣ F → p ∣ n → ¬ p ^ 2 ∣ F ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q < p := by
    intro c n p F hF hc hn hp hpodd hpF hpn
    haveI : Fact p.Prime := ⟨hp⟩
    have hcd : ∀ c n d : ℕ, 2 ≤ c → d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs * (c ^ d - 1) ∣ c ^ n - 1 := gDvd
    have hc1 : (1 : ℤ) < (c : ℤ) := by exact_mod_cast (show 1 < c by omega)
    have hF0 : F ≠ 0 := by
      rw [hF]
      exact Int.natAbs_ne_zero.mpr (Polynomial.cyclotomic_pos' n hc1).ne'
    have hdv : ∀ d : ℕ, d ∣ n → d < n → 0 < d → F * (c ^ d - 1) ∣ c ^ n - 1 := by
      intro d h1 h2 h3; rw [hF]; exact hcd c n d hc h1 h2 h3
    have hn2 : 2 ≤ n := le_trans hp.two_le (Nat.le_of_dvd hn hpn)
    have hF2 : F ∣ c ^ n - 1 := by
      have h := hdv 1 (one_dvd n) (by omega) one_pos
      exact dvd_trans (Dvd.intro _ rfl) h
    have hp2n : p ∣ c ^ n - 1 := dvd_trans hpF hF2
    have h1n : ∀ m : ℕ, 1 ≤ c ^ m := fun m => Nat.one_le_pow _ _ (by omega)
    have hp2 : ¬ p ∣ c := by
      intro h
      have h1 : p ∣ c ^ n := dvd_pow h (by omega)
      have h2 : p ∣ c ^ n - (c ^ n - 1) := by
        first
          | exact Nat.dvd_sub h1 hp2n
          | exact Nat.dvd_sub (Nat.sub_le _ _) h1 hp2n
          | exact (Nat.dvd_sub_iff_right (Nat.sub_le _ _) hp2n).mpr h1
      rw [Nat.sub_sub_self (h1n n)] at h2
      have h3 := Nat.le_of_dvd one_pos h2
      have h4 := hp.two_le
      omega
    have conv : ∀ m : ℕ, p ∣ c ^ m - 1 ↔ (c : ZMod p) ^ m = 1 := by
      intro m
      rw [← CharP.cast_eq_zero_iff (ZMod p) p (c ^ m - 1), Nat.cast_sub (h1n m), sub_eq_zero]
      simp
    have hvF : 1 ≤ padicValNat p F := one_le_padicValNat_of_dvd hF0 hpF
    have K : ∀ q : ℕ, q.Prime → q ∣ n → p ∣ c ^ (n / q) - 1 → padicValNat p F ≤ padicValNat p q := by
      intro q hq hqn hpe
      have he0 : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos
      have helt : n / q < n := Nat.div_lt_self hn hq.one_lt
      have hen : n / q ∣ n := Nat.div_dvd_of_dvd hqn
      have D := hdv (n / q) hen helt he0
      have hx1 : 1 < c ^ (n / q) := Nat.one_lt_pow (by omega) (by omega)
      have hnd : ¬ p ∣ c ^ (n / q) := fun h => hp2 (hp.dvd_of_dvd_pow h)
      have L := padicValNat.pow_sub_pow hpodd hx1 hpe hnd hq.ne_zero
      rw [one_pow, ← pow_mul, Nat.div_mul_cancel hqn] at L
      have hne1 : c ^ (n / q) - 1 ≠ 0 := by omega
      have hne2 : c ^ n - 1 ≠ 0 := by
        have h2 : 1 < c ^ n := Nat.one_lt_pow (by omega) (by omega)
        omega
      have M := padicValNat.mul (p := p) hF0 hne1
      have hle : padicValNat p (F * (c ^ (n / q) - 1)) ≤ padicValNat p (c ^ n - 1) :=
        (padicValNat_dvd_iff_le hne2).mp (dvd_trans pow_padicValNat_dvd D)
      omega
    refine ⟨?_, ?_⟩
    · intro hsq
      have h2 : 2 ≤ padicValNat p F := (padicValNat_dvd_iff_le hF0).mp hsq
      have hpe : p ∣ c ^ (n / p) - 1 := by
        rw [conv]
        have h1 : (c : ZMod p) ^ n = 1 := (conv n).mp hp2n
        have h3 : ((c : ZMod p) ^ (n / p)) ^ p = (c : ZMod p) ^ (n / p) := ZMod.pow_card _
        rw [← h3, ← pow_mul, Nat.div_mul_cancel hpn]
        exact h1
      have h4 := K p hp hpn hpe
      have hself : padicValNat p p = 1 := padicValNat.self hp.one_lt
      omega
    · intro q hq hqn hqp
      have hne : (c : ZMod p) ≠ 0 := by
        intro h0
        have h1 : (c : ZMod p) ^ n = 1 := (conv n).mp hp2n
        rw [h0, zero_pow (by omega)] at h1
        exact zero_ne_one h1
      have hd1 : orderOf (c : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne
      have hdn : orderOf (c : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one ((conv n).mp hp2n)
      have hd0 : 0 < orderOf (c : ZMod p) := Nat.pos_of_dvd_of_pos hdn hn
      have hnot : ¬ orderOf (c : ZMod p) ∣ n / q := by
        intro hdiv
        have hpe : p ∣ c ^ (n / q) - 1 := by
          rw [conv]
          obtain ⟨k, hk⟩ := hdiv
          rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
        have h1 := K q hq hqn hpe
        have hpq : ¬ p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
        have h0 : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd hpq
        omega
      have hqd : q ∣ orderOf (c : ZMod p) := by
        by_contra hqd
        have hcop : Nat.Coprime (orderOf (c : ZMod p)) q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
        apply hnot
        have h3 : orderOf (c : ZMod p) ∣ n / q * q := by
          rw [Nat.div_mul_cancel hqn]; exact hdn
        exact hcop.dvd_of_dvd_mul_right h3
      have h1 : q ≤ orderOf (c : ZMod p) := Nat.le_of_dvd hd0 hqd
      have h2le := hp.two_le
      have h2 : orderOf (c : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by omega) hd1
      omega
  have gCast : ∀ c n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval (c : ℝ) → 2 ≤ c → r < ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs := by
    intro c n r h hc
    have hcz := Polynomial.cyclotomic.eval_apply (c : ℤ) n (Int.castRingHom ℝ)
    have hc2 : (((Polynomial.cyclotomic n ℤ).eval (c : ℤ) : ℤ) : ℝ) = (Polynomial.cyclotomic n ℝ).eval (c : ℝ) := by
      first
        | simpa using hcz.symm
        | (rw [eq_intCast, eq_intCast] at hcz; rw [← hcz]; norm_num)
    have hc1 : (1 : ℤ) < (c : ℤ) := by exact_mod_cast (show 1 < c by omega)
    have hpos : 0 ≤ (Polynomial.cyclotomic n ℤ).eval (c : ℤ) := (Polynomial.cyclotomic_pos' n hc1).le
    have h3 : ((((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs : ℕ) : ℤ) = (Polynomial.cyclotomic n ℤ).eval (c : ℤ) := Int.natAbs_of_nonneg hpos
    have h4 : (r : ℤ) < (Polynomial.cyclotomic n ℤ).eval (c : ℤ) := by
      have h5 : ((r : ℤ) : ℝ) < (((Polynomial.cyclotomic n ℤ).eval (c : ℤ) : ℤ) : ℝ) := by
        rw [hc2]; exact_mod_cast h
      exact_mod_cast h5
    have h6 : (r : ℤ) < ((((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs : ℕ) : ℤ) := by
      rw [h3]; exact h4
    exact_mod_cast h6
  have zs : ∀ c e : ℕ, 3 ≤ c → 2 ≤ e → Even e → ∃ r : ℕ, r.Prime ∧ r ∣ c ^ e + 1 ∧ 2 * e ∣ r - 1 := by
    intro c e hc he hev
    have hgd : ∀ c n d : ℕ, 2 ≤ c → d ∣ n → d < n → 0 < d → ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs * (c ^ d - 1) ∣ c ^ n - 1 := gDvd
    have hgo : ∀ c n p : ℕ, p.Prime → p ∣ ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → ¬ p ∣ n → orderOf (c : ZMod p) = n := gOrd
    have hgn : ∀ c n p F : ℕ, F = ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs → 2 ≤ c → 0 < n → p.Prime → Odd p → p ∣ F → p ∣ n → ¬ p ^ 2 ∣ F ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≠ p → q < p := gNonprim
    have hgc : ∀ c n r : ℕ, (r : ℝ) < (Polynomial.cyclotomic n ℝ).eval (c : ℝ) → 2 ≤ c → r < ((Polynomial.cyclotomic n ℤ).eval (c : ℤ)).natAbs := gCast
    obtain ⟨F, hF⟩ : ∃ F : ℕ, F = ((Polynomial.cyclotomic (2 * e) ℤ).eval (c : ℤ)).natAbs := ⟨_, rfl⟩
    have hn0 : 0 < 2 * e := by omega
    obtain ⟨f, hf⟩ := hev
    have h4n : 4 ∣ 2 * e := ⟨f, by omega⟩
    have hsize : ∀ s : ℕ, s ≤ 2 ^ Nat.totient (2 * e) → s < F := by
      intro s hs
      rw [hF]
      apply hgc c (2 * e) s _ (by omega)
      have hcr : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (show 1 < c by omega)
      have h := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval (n := 2 * e) (q := (c : ℝ)) (by omega) hcr
      have h2 : (2 : ℝ) ^ Nat.totient (2 * e) ≤ ((c : ℝ) - 1) ^ Nat.totient (2 * e) := by
        apply pow_le_pow_left₀ (by norm_num)
        have h3c : (3 : ℝ) ≤ c := by exact_mod_cast hc
        linarith
      have h3 : (s : ℝ) ≤ 2 ^ Nat.totient (2 * e) := by exact_mod_cast hs
      linarith
    have hF2 : 2 < F := by
      apply hsize
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.totient (2 * e) := Nat.pow_le_pow_right (by norm_num) (Nat.totient_pos.mpr hn0)
    have hdvdF : ∀ d : ℕ, d ∣ 2 * e → d < 2 * e → 0 < d → F * (c ^ d - 1) ∣ c ^ (2 * e) - 1 := by
      intro d h1 h2 h3; rw [hF]; exact hgd c (2 * e) d (by omega) h1 h2 h3
    have h4F : ¬ 4 ∣ F := by
      intro h4
      have h := hdvdF e (Dvd.intro_left 2 rfl) (by omega) (by omega)
      have hce : 1 < c ^ e := Nat.one_lt_pow (by omega) (by omega)
      obtain ⟨x, hx⟩ : ∃ x : ℕ, c ^ e = x + 1 := ⟨c ^ e - 1, by omega⟩
      have e1 : c ^ (2 * e) - 1 = (x + 2) * x := by
        rw [mul_comm 2 e, pow_mul, hx]
        apply Nat.sub_eq_of_eq_add
        ring
      rw [e1, hx, Nat.add_sub_cancel] at h
      have hxpos : 0 < x := by omega
      have h5 : F ∣ x + 2 := Nat.dvd_of_mul_dvd_mul_right hxpos h
      have h6 : 4 ∣ x + 2 := dvd_trans h4 h5
      have e3 : c ^ e = (c ^ f) ^ 2 := by
        rw [hf, ← pow_mul, mul_two]
      obtain ⟨y, hy⟩ : ∃ y : ℕ, y = c ^ f := ⟨_, rfl⟩
      rw [← hy] at e3
      rcases Nat.even_or_odd' y with ⟨k, hk | hk⟩
      · have e4 : y ^ 2 = 4 * (k * k) := by rw [hk]; ring
        omega
      · have e4 : y ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
        omega
    have hex : ∃ p : ℕ, p.Prime ∧ p ∣ F ∧ ¬ p ∣ 2 * e := by
      by_contra hcon
      push_neg at hcon
      have hodd : ∃ P : ℕ, P.Prime ∧ P ∣ F ∧ P ≠ 2 := by
        by_contra hno
        push_neg at hno
        have hFp := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : F ≠ 0) (fun {d} hd hdF => hno d hd hdF)
        obtain ⟨t, ht⟩ : ∃ t : ℕ, t = F.primeFactorsList.length := ⟨_, rfl⟩
        rw [← ht] at hFp
        rcases Nat.lt_or_ge t 2 with h | h
        · have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with h0 | h1
          · rw [h0, pow_zero] at hFp; omega
          · rw [h1, pow_one] at hFp; omega
        · apply h4F
          rw [hFp]
          exact Dvd.dvd.trans (by norm_num : (4 : ℕ) ∣ 2 ^ 2) (pow_dvd_pow 2 h)
      obtain ⟨P, hP, hPF, hP2⟩ := hodd
      have hPodd : Odd P := hP.eq_two_or_odd'.resolve_left hP2
      have hPn : P ∣ 2 * e := hcon P hP hPF
      obtain ⟨hsq, hbig⟩ := hgn c (2 * e) P F hF (by omega) hn0 hP hPodd hPF hPn
      obtain ⟨G, hG⟩ := hPF
      have hG0 : G ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hG
        omega
      have hGp : ∀ {d : ℕ}, d.Prime → d ∣ G → d = 2 := by
        intro d hd hdG
        by_contra hne
        have hdF : d ∣ F := by
          rw [hG]; exact Dvd.dvd.mul_left hdG P
        have hdn := hcon d hd hdF
        have hdodd : Odd d := hd.eq_two_or_odd'.resolve_left hne
        by_cases hdP : d = P
        · apply hsq
          have hPG : P ∣ G := by
            rw [← hdP]; exact hdG
          rw [hG, pow_two]
          exact Nat.mul_dvd_mul_left P hPG
        · obtain ⟨_, hbig'⟩ := hgn c (2 * e) d F hF (by omega) hn0 hd hdodd hdF hdn
          have h1 := hbig d hd hdn hdP
          have h2 := hbig' P hP hPn (Ne.symm hdP)
          omega
      have hGpow := Nat.eq_prime_pow_of_unique_prime_dvd hG0 hGp
      obtain ⟨t, ht⟩ : ∃ t : ℕ, t = G.primeFactorsList.length := ⟨_, rfl⟩
      rw [← ht] at hGpow
      have hG2 : G ≤ 2 := by
        rcases Nat.lt_or_ge t 2 with h | h
        · have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with h0 | h1
          · rw [h0, pow_zero] at hGpow; omega
          · rw [h1, pow_one] at hGpow; omega
        · exfalso
          apply h4F
          rw [hG, hGpow]
          exact Dvd.dvd.mul_left (Dvd.dvd.trans (by norm_num : (4 : ℕ) ∣ 2 ^ 2) (pow_dvd_pow 2 h)) P
      have hFle : F ≤ 2 * P := by
        rw [hG]
        calc P * G ≤ P * 2 := Nat.mul_le_mul_left P hG2
          _ = 2 * P := mul_comm _ _
      have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
      have hcop : Nat.Coprime 4 P := by
        apply Nat.Coprime.symm
        apply (Nat.Prime.coprime_iff_not_dvd hP).mpr
        intro h
        rw [h22] at h
        exact hP2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).1 (hP.dvd_of_dvd_pow h))
      have h4P : 4 * P ∣ 2 * e := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h4n hPn
      have h4t : Nat.totient 4 = 2 := by decide
      have hφ : 2 * (P - 1) ≤ Nat.totient (2 * e) := by
        have h := Nat.totient_dvd_of_dvd h4P
        rw [Nat.totient_mul hcop, Nat.totient_prime hP, h4t] at h
        exact Nat.le_of_dvd (Nat.totient_pos.mpr hn0) h
      have hP2le := hP.two_le
      have hbnd : 2 * P ≤ 2 ^ Nat.totient (2 * e) := by
        have h1 : P - 1 < 2 ^ (P - 1) := by
          first | exact Nat.lt_two_pow_self | exact Nat.lt_two_pow_self _
        have h2 : 2 ^ (2 * (P - 1)) ≤ 2 ^ Nat.totient (2 * e) := Nat.pow_le_pow_right (by norm_num) hφ
        have h3 : 2 ^ (2 * (P - 1)) = 2 ^ (P - 1) * 2 ^ (P - 1) := by rw [two_mul, pow_add]
        have h4 : 2 ≤ 2 ^ (P - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (P - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h5 : P * 2 ≤ 2 ^ (P - 1) * 2 ^ (P - 1) := Nat.mul_le_mul (by omega) h4
        calc 2 * P = P * 2 := mul_comm _ _
          _ ≤ 2 ^ (P - 1) * 2 ^ (P - 1) := h5
          _ = 2 ^ (2 * (P - 1)) := h3.symm
          _ ≤ 2 ^ Nat.totient (2 * e) := h2
      have h7 := hsize (2 * P) hbnd
      omega
    obtain ⟨p, hp, hpF, hpn⟩ := hex
    have hord := hgo c (2 * e) p hp (by rw [← hF]; exact hpF) hpn
    haveI : Fact p.Prime := ⟨hp⟩
    have h1 : ((c : ZMod p) ^ e) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm e 2, ← hord]
      exact pow_orderOf_eq_one _
    have h2 : (c : ZMod p) ^ e ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by rw [hord]; omega)
    have h3 : (c : ZMod p) ^ e = -1 := (sq_eq_one_iff.mp h1).resolve_left h2
    have hne : (c : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega), zero_pow (by norm_num)] at h1
      exact zero_ne_one h1
    refine ⟨p, hp, ?_, ?_⟩
    · have h4 : ((c ^ e + 1 : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [h3]
        ring
      exact (CharP.cast_eq_zero_iff (ZMod p) p (c ^ e + 1)).mp h4
    · have h5 := ZMod.orderOf_dvd_card_sub_one hne
      rw [hord] at h5
      exact h5
  intro q e hq he hev
  have hb : ∀ a : ℕ, 3 < a → ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ a + 1 ∧ 2 * a ∣ r - 1 := bang2
  have hz : ∀ c e : ℕ, 3 ≤ c → 2 ≤ e → Even e → ∃ r : ℕ, r.Prime ∧ r ∣ c ^ e + 1 ∧ 2 * e ∣ r - 1 := zs
  have key : ∃ r : ℕ, r.Prime ∧ r ∣ q ^ e + 1 ∧ 2 * e ∣ r - 1 := by
    rcases Nat.lt_or_ge q 3 with h | h
    · have h2le := hq.two_le
      have hq2 : q = 2 := by omega
      rw [hq2]
      rcases Nat.lt_or_ge e 4 with h4 | h4
      · have he2 : e = 2 := by
          obtain ⟨f, hf⟩ := hev
          omega
        rw [he2]
        exact ⟨5, by norm_num, by norm_num, by norm_num⟩
      · exact hb e (by omega)
    · exact hz q e h he hev
  obtain ⟨r, hr, hdvd, h2e⟩ := key
  refine ⟨r, ?_, ?_⟩
  · rw [Nat.mem_primeFactors]
    exact ⟨hr, hdvd, by positivity⟩
  · have h2 := hr.two_le
    have h3 : 2 * e ≤ r - 1 := Nat.le_of_dvd (by omega) h2e
    omega

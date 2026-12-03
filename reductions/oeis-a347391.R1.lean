import OMAStatements.S_oeis_a347391
import Mathlib

/-!
# The even squarefree-core branch of OEIS A347391 is finite

Source: https://oeis.org/A347391

For an even member k = 2^(e+1) * m with m odd and squarefree, a maximal prime p
of m shifts to the next prime at the sibling. Descending the tree preserves or
increases that prime rank. The factors q+1 of sigma(m) cannot supply a prime
larger than p, so the required prime divides 2^(e+2)-1. Thus every prime of m
lies below 2^(e+2)-1. This uses the original Doudna model and its exact sibling.

The sibling also has value at least 3^e * m. The product of (1+1/q)^2 over the
odd primes q dividing m telescopes after comparison to the product of q/(q-2)
over all the eligible odd integers. This gives sigma(m)^2 ≤ 2^(e+2) * m^2,
and consequently 9^e ≤ 8^(e+2). Hence e < 36 and m has only finitely many
possible squarefree prime supports. No even squarefree k can occur at all.

The remaining assertions are finiteness for odd members, and for even members
whose odd part is not squarefree. Their necessity is also checked below.
-/

namespace OMA.R_oeis_a347391_R1
open OMA.S_oeis_a347391 Nat

theorem nextPrime_prime (p : ℕ) : ((Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1))).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem lt_nextPrime {p : ℕ} (hp : p.Prime) : p < (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) := by
  nth_rw 1 [← Nat.nth_count hp]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)

theorem shift_prod (n : ℕ) : A003961 n =
    ∏ p ∈ n.primeFactors, (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ n.factorization p := rfl

theorem doudna_even (i : ℕ) : doudna (2 * i) = A003961 (doudna i) := by
  by_cases h : i = 0
  · subst i
    rw [mul_zero, doudna.eq_def]
    simp [A003961]
  · rw [doudna.eq_def]
    simp [h]

theorem doudna_odd (i : ℕ) : doudna (2 * i + 1) = 2 * doudna i := by
  rw [doudna.eq_def]
  have hd : (2 * i + 1) / 2 = i := by omega
  simp [hd]

theorem shift_pos (n : ℕ) : 0 < A003961 n := by
  rw [shift_prod]
  exact Finset.prod_pos fun p _ => pow_pos (nextPrime_prime p).pos _

theorem doudna_pos (n : ℕ) : 0 < doudna n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [doudna.eq_def]
    split
    · omega
    · split
      · exact shift_pos _
      · apply Nat.mul_pos (by omega) (ih _ (by omega))

theorem shift_prime_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ∣ A003961 n := by
  rw [shift_prod]
  have hm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩
  exact (dvd_pow_self _ (hp.factorization_pos_of_dvd hn hd).ne').trans
    (Finset.dvd_prod_of_mem _ hm)

theorem descendant_prime_ge {j d q : ℕ} (hq : q.Prime)
    (hd : q ∣ doudna (j / 2 ^ d)) :
    ∃ r : ℕ, r.Prime ∧ q ≤ r ∧ r ∣ doudna j := by
  induction d generalizing j with
  | zero => exact ⟨q, hq, le_rfl, by simpa using hd⟩
  | succ d ih =>
    have he : j / 2 ^ (d + 1) = j / 2 / 2 ^ d := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    obtain ⟨r, hr, hqr, hrd⟩ := ih (j := j / 2) (he ▸ hd)
    have hj : 2 * (j / 2) + j % 2 = j := by omega
    have hcase : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hcase with hz | ho
    · have hj' : j = 2 * (j / 2) := by omega
      refine ⟨(Nat.nth Nat.Prime (Nat.count Nat.Prime r + 1)), nextPrime_prime r, hqr.trans (lt_nextPrime hr).le, ?_⟩
      conv_rhs => rw [hj']
      rw [doudna_even]
      exact shift_prime_dvd (doudna_pos _).ne' hr hrd
    · have hj' : j = 2 * (j / 2) + 1 := by omega
      refine ⟨r, hr, hqr, ?_⟩
      conv_rhs => rw [hj']
      rw [doudna_odd]
      exact dvd_mul_of_dvd_right hrd _


theorem shift_ge (n : ℕ) (hn : n ≠ 0) : n ≤ A003961 n := by
  rw [shift_prod]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn, Finsupp.prod]
  exact Finset.prod_le_prod' fun p hp => Nat.pow_le_pow_left
    (lt_nextPrime (Nat.prime_of_mem_primeFactors hp)).le _

theorem one_lt_doudna (n : ℕ) (hn : 0 < n) : 1 < doudna n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [doudna.eq_def]
    split
    · omega
    · split <;> rename_i h
      · exact (ih (n / 2) (by omega) (by omega)).trans_le
          (shift_ge _ (doudna_pos _).ne')
      · have := doudna_pos (n / 2)
        omega

theorem doudna_ne_two {i : ℕ} (hi : 2 ≤ i) : doudna i ≠ 2 := by
  by_cases h : i % 2 = 0
  · have hi' : i = 2 * (i / 2) := by omega
    have hd := one_lt_doudna (i / 2) (by omega)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : doudna (i / 2) ≠ 1)
    have hx := shift_prime_dvd (doudna_pos _).ne' hp hpd
    have hl := lt_nextPrime hp
    have htwo := hp.two_le
    rw [show doudna i = A003961 (doudna (i / 2)) from by
      conv_lhs => rw [hi']
      rw [doudna_even]]
    intro he
    rw [he] at hx
    have := Nat.le_of_dvd (by decide : 0 < 2) hx
    omega
  · have hi' : i = 2 * (i / 2) + 1 := by omega
    have hd := one_lt_doudna (i / 2) (by omega)
    calc
      doudna i = 2 * doudna (i / 2) := by
        conv_lhs => rw [hi']
        rw [doudna_odd]
      _ ≠ 2 := by omega

theorem sigma_squarefree {m : ℕ} (hm : Squarefree m) :
    ArithmeticFunction.sigma 1 m = ∏ p ∈ m.primeFactors, (p + 1) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne_zero]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hm (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  simp [Finset.sum_range_succ, add_comm]

theorem even_value_odd_index {i : ℕ} (hk2 : 2 ∣ doudna i) : i % 2 = 1 := by
  by_contra! hh
  have he : i % 2 = 0 := by omega
  have hi' : i = 2 * (i / 2) := by omega
  have hshift : doudna i = A003961 (doudna (i / 2)) := by
    conv_lhs => rw [hi']
    rw [doudna_even]
  have hoddShift : ¬ 2 ∣ A003961 (doudna (i / 2)) := by
    rw [shift_prod]
    intro h
    obtain ⟨q, hq, hdiv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hnext := lt_nextPrime hqp
    have hq2 := hqp.two_le
    have hdiv' := Nat.prime_two.dvd_of_dvd_pow hdiv
    rcases (Nat.dvd_prime (nextPrime_prime q)).mp hdiv' with h | h <;> omega
  exact hoddShift (hshift ▸ hk2)

theorem even_parent {e m i : ℕ} (hk : doudna i = 2 ^ (e + 1) * m) :
    doudna (i / 2) = 2 ^ e * m ∧
      doudna (i ^^^ 1) = A003961 (doudna (i / 2)) := by
  have hk2 : 2 ∣ doudna i := by
    rw [hk, pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
  have hie := even_value_odd_index hk2
  have hi' : i = 2 * (i / 2) + 1 := by omega
  have hival : doudna i = 2 * doudna (i / 2) := by
    conv_lhs => rw [hi']
    rw [doudna_odd]
  have hparent : doudna (i / 2) = 2 ^ e * m := by
    rw [pow_succ', mul_assoc, hival] at hk
    omega
  have hsib : doudna (i ^^^ 1) = A003961 (doudna (i / 2)) := by
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr hie)]
    rw [show i - 1 = 2 * (i / 2) by omega, doudna_even]
  exact ⟨hparent, hsib⟩

theorem sigma_two_pow (e : ℕ) : ArithmeticFunction.sigma 1 (2 ^ e) = 2 ^ (e + 1) - 1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow Nat.prime_two]
  simp only [Nat.mul_one]
  have geo (a : ℕ) : (∑ i ∈ Finset.range a, 2 ^ i) + 1 = 2 ^ a := by
    induction a with
    | zero => simp
    | succ a ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have H := geo (e + 1)
  omega

theorem prime_gt_of_even_member {k m e p : ℕ} (hk : k ∈ S)
    (hkm : k = 2 ^ (e + 1) * m) (hm : Squarefree m) (hodd : Odd m)
    (hp : p.Prime) (hpm : p ∣ m) (hmax : ∀ q ∈ m.primeFactors, q ≤ p) :
    p < 2 ^ (e + 2) - 1 := by
  obtain ⟨hkpos, i, j, d, hi, hki, hsj, hj⟩ := hk
  obtain ⟨hparent, hsib⟩ := even_parent (hki.trans hkm)
  have hsibdvd : (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ∣ doudna (j / 2 ^ d) := by
    rw [hj, hsib]
    apply shift_prime_dvd (doudna_pos _).ne' hp
    rw [hparent]
    exact dvd_mul_of_dvd_right hpm _
  obtain ⟨r, hr, hpr, hrd⟩ := descendant_prime_ge (nextPrime_prime p) hsibdvd
  have hlt : p < r := (lt_nextPrime hp).trans_le hpr
  have hr3 : 2 < r := hp.two_le.trans_lt hlt
  have hro : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hpo : p % 2 = 1 := by
    apply Nat.odd_iff.mp
    apply hp.odd_of_ne_two
    intro h
    subst p
    have ho := Nat.odd_iff.mp hodd
    have he := Nat.dvd_iff_mod_eq_zero.mp hpm
    omega
  have hmprod : ¬ r ∣ ArithmeticFunction.sigma 1 m := by
    rw [sigma_squarefree hm]
    intro hd
    obtain ⟨q, hq, hqr⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
    have := Nat.le_of_dvd (by omega : 0 < q + 1) hqr
    have := hmax q hq
    omega
  rw [hsj, hkm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
    (Nat.Coprime.pow_left _ (by
      rw [Nat.prime_two.coprime_iff_not_dvd]
      intro hd
      have ho := Nat.odd_iff.mp hodd
      have he := Nat.dvd_iff_mod_eq_zero.mp hd
      omega))] at hrd
  have hpow : r ∣ ArithmeticFunction.sigma 1 (2 ^ (e + 1)) :=
    (hr.dvd_mul.mp hrd).resolve_right hmprod
  rw [sigma_two_pow] at hpow
  have hpowpos : 0 < 2 ^ (e + 2) - 1 := by
    have : 2 ≤ 2 ^ (e + 2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ e + 2)
    omega
  exact hlt.trans_le (Nat.le_of_dvd hpowpos hpow)


theorem descendant_ge {j d : ℕ} : doudna (j / 2 ^ d) ≤ doudna j := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    apply (ih (j := j / 2)).trans
    by_cases hz : j % 2 = 0
    · have hj : j = 2 * (j / 2) := by omega
      conv_rhs => rw [hj]
      rw [doudna_even]
      exact shift_ge _ (doudna_pos _).ne'
    · have hj : j = 2 * (j / 2) + 1 := by omega
      conv_rhs => rw [hj]
      rw [doudna_odd]
      omega

theorem shift_pow_two_mul {m : ℕ} (hm : m ≠ 0) (e : ℕ) :
    A003961 (2 ^ e * m) = 3 ^ e * A003961 m := by
  have h : A003961 (2 ^ e * m) = A003961 (2 ^ e) * A003961 m := by
    unfold A003961
    rw [Nat.factorization_mul (by positivity) hm]
    exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
  have h2 : A003961 (2 ^ e) = 3 ^ e := by
    unfold A003961
    rw [Nat.Prime.factorization_pow Nat.prime_two]
    have hc : Nat.count Nat.Prime 2 = 0 := Nat.nth_injective Nat.infinite_setOfPred_prime
      ((Nat.nth_count Nat.prime_two).trans Nat.nth_prime_zero_eq_two.symm)
    simp [Finsupp.prod_single_index, hc]
  rw [h, h2]

theorem prod_odd_ratios (N : ℕ) :
    ∏ i ∈ Finset.range N, ((2 * (i : ℚ) + 3) / (2 * (i : ℚ) + 1)) = 2 * (N : ℚ) + 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih]
    have h : (2 * (N : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

theorem sigma_squarefree_sq_le {m N : ℕ} (hm : Squarefree m) (ho : Odd m)
    (h : ∀ p ∈ m.primeFactors, p ≤ 2 * N + 1) :
    ArithmeticFunction.sigma 1 m ^ 2 ≤ (2 * N + 1) * m ^ 2 := by
  let f (p : ℕ) : ℚ := ((p : ℚ) + 1) / p
  have hprod : (∏ p ∈ m.primeFactors, f p) = (ArithmeticFunction.sigma 1 m : ℚ) / m := by
    unfold f
    rw [Finset.prod_div_distrib, sigma_squarefree hm, Nat.cast_prod, ← Nat.cast_prod]
    rw [Nat.prod_primeFactors_of_squarefree hm]
    simp
  have hodd (p : ℕ) (hp : p ∈ m.primeFactors) : p % 2 = 1 := by
    apply Nat.odd_iff.mp
    apply (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
    intro he
    have hp2 : 2 ∣ m := he ▸ Nat.dvd_of_mem_primeFactors hp
    have := Nat.dvd_iff_mod_eq_zero.mp hp2
    have := Nat.odd_iff.mp ho
    omega
  let g (p : ℕ) : ℚ := p / ((p : ℚ) - 2)
  have hbound : (∏ p ∈ m.primeFactors, f p) ^ 2 ≤ 2 * (N : ℚ) + 1 := by
    rw [← Finset.prod_pow]
    calc
      _ ≤ ∏ p ∈ m.primeFactors, g p := by
        apply Finset.prod_le_prod
        · intro p _
          positivity
        · intro p hp
          have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          have hp3 : 3 ≤ p := by have := hodd p hp; omega
          have hpp : 0 < (p : ℚ) := by positivity
          have hq : 0 < (p : ℚ) - 2 := by
            apply sub_pos.mpr
            exact_mod_cast (show (2 : ℕ) < p by omega)
          unfold f g
          rw [div_pow, div_le_div_iff₀ (by positivity) hq]
          nlinarith
      _ ≤ ∏ p ∈ (Finset.range N).image (fun i => 2 * i + 3), g p := by
        apply Finset.prod_le_prod_of_subset_of_one_le
        · intro p hp
          have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
          have hpb := h p hp
          have hpodd := hodd p hp
          exact Finset.mem_image.mpr ⟨p / 2 - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro p hp
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          exact div_nonneg (by positivity) (sub_nonneg.mpr hp2)
        · intro p hp _
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
          unfold g
          push_cast
          apply (le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℚ) i])).mpr
          linarith
      _ = _ := by
        rw [Finset.prod_image (by intro a _ b _ hb; change 2 * a + 3 = 2 * b + 3 at hb; omega)]
        convert prod_odd_ratios N using 1
        apply Finset.prod_congr rfl
        intro i hi
        unfold g
        push_cast
        ring_nf
  rw [hprod, div_pow, div_le_iff₀ (by have : 0 < m := Nat.pos_of_ne_zero hm.ne_zero; positivity)] at hbound
  exact_mod_cast hbound


theorem even_sqfree_core_bounds {k m e : ℕ} (hk : k ∈ S)
    (hkm : k = 2 ^ (e + 1) * m) (hm : Squarefree m) (hodd : Odd m) :
    e < 36 ∧ ∀ p ∈ m.primeFactors, p ≤ 2 ^ 37 := by
  have hpbound (p : ℕ) (hp : p ∈ m.primeFactors) : p < 2 ^ (e + 2) - 1 := by
    let q := m.primeFactors.max' ⟨p, hp⟩
    have hq : q ∈ m.primeFactors := Finset.max'_mem _ _
    exact (Finset.le_max' _ _ hp).trans_lt <|
      prime_gt_of_even_member hk hkm hm hodd (Nat.prime_of_mem_primeFactors hq)
        (Nat.dvd_of_mem_primeFactors hq) (fun _ h => Finset.le_max' _ _ h)
  have hcmp : 3 ^ e * m ≤ ArithmeticFunction.sigma 1 k := by
    obtain ⟨_, i, j, d, _, hki, hsj, hj⟩ := hk
    obtain ⟨hparent, hsib⟩ := even_parent (hki.trans hkm)
    have hd : doudna (j / 2 ^ d) ≤ doudna j := descendant_ge
    rw [hj, hsib, hparent, shift_pow_two_mul hm.ne_zero e, hsj] at hd
    exact (Nat.mul_le_mul_left _ (shift_ge _ hm.ne_zero)).trans hd
  let b := 2 ^ (e + 2)
  have hb : b = 2 * 2 ^ (e + 1) := by dsimp [b]; rw [show e + 2 = (e + 1) + 1 by omega, pow_succ']
  let N := 2 ^ (e + 1) - 1
  have hNb : 2 * N + 1 = b - 1 := by
    have : 0 < 2 ^ (e + 1) := by positivity
    dsimp [N]
    omega
  have hsigma : ArithmeticFunction.sigma 1 m ^ 2 ≤ b * m ^ 2 := by
    have h := sigma_squarefree_sq_le hm hodd (N := N) (fun p hp => by
      rw [hNb]
      exact (hpbound p hp).le)
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  have hcop : Nat.Coprime (2 ^ (e + 1)) m := by
    apply Nat.Coprime.pow_left
    rw [Nat.prime_two.coprime_iff_not_dvd]
    rw [Nat.dvd_iff_mod_eq_zero]
    have := Nat.odd_iff.mp hodd
    omega
  have hsigmak : ArithmeticFunction.sigma 1 k ≤ b * ArithmeticFunction.sigma 1 m := by
    rw [hkm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_two_pow]
    exact Nat.mul_le_mul_right _ (by dsimp [b]; omega)
  have hpow : 9 ^ e ≤ 8 ^ (e + 2) := by
    apply Nat.le_of_mul_le_mul_right (c := m ^ 2) _ (by have := Nat.pos_of_ne_zero hm.ne_zero; positivity)
    calc
      9 ^ e * m ^ 2 = (3 ^ e * m) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm e 2, pow_mul]
        norm_num
      _ ≤ (b * ArithmeticFunction.sigma 1 m) ^ 2 :=
        Nat.pow_le_pow_left (hcmp.trans hsigmak) _
      _ ≤ b ^ 2 * (b * m ^ 2) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ hsigma
      _ = 8 ^ (e + 2) * m ^ 2 := by
        rw [← mul_assoc, ← pow_succ]
        dsimp [b]
        rw [← pow_mul, mul_comm (e + 2) 3, pow_mul]
        norm_num
  have he : e < 36 := by
    by_contra! hel
    let t := e - 36
    have h36 : 8 ^ 38 < (9 : ℕ) ^ 36 := by norm_num
    have ht : 8 ^ t ≤ 9 ^ t := Nat.pow_le_pow_left (by decide) _
    have hx : 8 ^ (e + 2) < (9 : ℕ) ^ e := by
      rw [show e + 2 = 38 + t by dsimp [t]; omega, show e = 36 + t by dsimp [t]; omega,
        pow_add, pow_add]
      exact (Nat.mul_lt_mul_of_pos_right h36 (by positivity)).trans_le
        (Nat.mul_le_mul_left _ ht)
    exact (not_lt_of_ge hpow) hx
  refine ⟨he, fun p hp => (hpbound p hp).le.trans ?_⟩
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem finite_even_sqfree_core :
    {k ∈ S | ∃ e m : ℕ, Odd m ∧ Squarefree m ∧ k = 2 ^ (e + 1) * m}.Finite := by
  let P := Finset.Icc 1 (2 ^ 37 : ℕ)
  let B := 2 ^ 36 * ∏ p ∈ P, p
  apply (Set.finite_Iic B).subset
  rintro k ⟨hk, e, m, hodd, hsq, heq⟩
  obtain ⟨he, hp⟩ := even_sqfree_core_bounds hk heq hsq hodd
  have hm : m ≤ ∏ p ∈ P, p := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · exact fun p h => Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors h).one_lt.le, hp p h⟩
    · intro p hp _
      exact (Finset.mem_Icc.mp hp).1
  change k ≤ B
  rw [heq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hm


/-- An even squarefree value cannot have its divisor sum in its sibling's subtree. -/
theorem not_even_squarefree {k : ℕ} (hk : k ∈ S) (hE : Even k) : ¬ Squarefree k := by
  intro hS
  have hk0 : k ≠ 0 := hk.1.ne'
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hE
  have hmS : Squarefree m := hS.squarefree_of_dvd ⟨2, by simpa [mul_comm] using hm⟩
  have hodd : Odd m := by
    apply Nat.odd_iff.mpr
    by_contra! he
    have hd : 2 ∣ m := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hk4 : 2 ^ 2 ∣ k := by
      obtain ⟨a, ha⟩ := hd
      rw [hm, ha, pow_two, ← mul_assoc]
      exact dvd_mul_right _ _
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization hk0).mp hk4
    have hle := hS.natFactorization_le_one 2
    omega
  by_cases hM : m = 1
  · obtain ⟨_, i, _, _, hi, hd, _, _⟩ := hk
    exact doudna_ne_two hi (by simpa [hm, hM] using hd)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hM
  let q := m.primeFactors.max' ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hmS.ne_zero⟩⟩
  have hq := Finset.max'_mem m.primeFactors ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hmS.ne_zero⟩⟩
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqD : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hq3 : 3 ≤ q := by
    have ht := hqP.two_le
    obtain he | hl := eq_or_lt_of_le ht
    · have hz : 2 ∣ m := he.symm ▸ hqD
      have hze := Nat.dvd_iff_mod_eq_zero.mp hz
      have hod := Nat.odd_iff.mp hodd
      omega
    · omega
  have h := prime_gt_of_even_member (e := 0) hk (by simpa using hm) hmS hodd hqP hqD
    (fun p' h => Finset.le_max' _ p' h)
  norm_num at h
  omega


/-- Only the odd members still require an independent finiteness bound. -/
def H1 : Prop := {k ∈ S | Odd k}.Finite

/-- The remaining even members must have a nonsquarefree odd part. -/
def H2 : Prop := {k ∈ S | Even k ∧ ¬ Squarefree (ordCompl[2] k)}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347391.main := by
  intro ho he
  apply ((ho.union he).union finite_even_sqfree_core).subset
  intro k hk
  rcases Nat.even_or_odd k with hev | hod
  · by_cases hsq : Squarefree (ordCompl[2] k)
    · have h0 : k ≠ 0 := hk.1.ne'
      have hfn := Nat.prime_two.factorization_pos_of_dvd h0 (even_iff_two_dvd.mp hev)
      have h1 : k.factorization 2 - 1 + 1 = k.factorization 2 := by omega
      have hm : Odd (ordCompl[2] k) := by
        have hh := Nat.not_dvd_ordCompl Nat.prime_two h0
        rw [Nat.dvd_iff_mod_eq_zero] at hh
        exact Nat.odd_iff.mpr (by omega)
      exact Or.inr ⟨hk, k.factorization 2 - 1, ordCompl[2] k, hm, hsq,
        by rw [h1, Nat.ordProj_mul_ordCompl_eq_self]⟩
    · exact Or.inl (Or.inr ⟨hk, hev, hsq⟩)
  · exact Or.inl (Or.inl ⟨hk, hod⟩)

theorem necessary (h : S.Finite) : H1 ∧ H2 :=
  ⟨h.subset (fun _ hx => hx.1), h.subset (fun _ hx => hx.1)⟩

end OMA.R_oeis_a347391_R1

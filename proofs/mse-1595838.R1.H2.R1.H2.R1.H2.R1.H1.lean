import OMAReductions.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step mse-1595838.R1.H2.R1.H2.R1.H2.R1.H1

/-!
Carmichael's theorem for Fibonacci numbers: for m > 12, Fib(m) has a prime factor that divides no
earlier Fib(d).

Plan of the proof.
* `Q n = psi ^ phi(n) * Phi_n(phi / psi)` is the value of the n-th homogeneous cyclotomic polynomial
  at the golden ratio pair. The product of `Q d` over the divisors of n is `phi ^ n - psi ^ n`, and
  `Q 1 = sqrt 5`. Each `Q n` is an algebraic integer, and by strong induction a rational number, so
  for n >= 2 it is an integer `q n`, and `Fib n` is the product of `q d` over the divisors d > 1 of n.
  Hence `Fib (m / r) * |q m|` divides `Fib m` for every prime r dividing m.
* `prim_exists`: if no prime factor of `Fib m` is primitive, then every prime p dividing `|q m|`
  divides m, p ^ 2 does not divide `|q m|` for odd p, and 8 does not divide it (binomial expansion
  `fib_mul_expand` of `Fib (k * n)`, and Lucas numbers modulo 8). So `|q m|` divides 4 * m.
* Size: with a prime r dividing m and k = m / r, the roots of unity give
  `|Q m| >= (phi ^ r - |psi| ^ r) ^ phi(k)` when r divides k, and the same bound divided by
  `sqrt 5 ^ phi(k)` otherwise. With `k <= 2 * phi(k) ^ 2` this gives `|q m| > 4 * m` for m > 400.
* 13 <= m <= 400: a table of numbers N > 1 dividing `Fib m` and coprime to every earlier `Fib d`,
  checked by the kernel in eight blocks.
-/

namespace MSE1595838Carmichael

theorem fib_mul_expand (k n : ℕ) :
    Nat.fib (k * (n + 1)) =
      ∑ j ∈ Finset.range (k + 1),
        Nat.fib (n + 1) ^ j * Nat.fib n ^ (k - j) * k.choose j * Nat.fib j := by
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [Real.coe_fib_eq (k * (n + 1)), pow_mul', pow_mul' Real.goldenConj,
    ← Real.goldenRatio_mul_fib_succ_add_fib n, ← Real.goldenConj_mul_fib_succ_add_fib n,
    add_pow, add_pow, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Real.coe_fib_eq j, mul_pow, mul_pow]
  ring

def T (k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k,
    Nat.fib (n + 1) ^ j * Nat.fib n ^ (k - 1 - j) * (k + 1).choose (j + 2) * Nat.fib (j + 2)

theorem fib_mul_split (k n : ℕ) :
    Nat.fib ((k + 1) * (n + 1)) =
      Nat.fib (n + 1) * ((k + 1) * Nat.fib n ^ k + Nat.fib (n + 1) * T k n) := by
  rw [fib_mul_expand, Finset.sum_range_succ', Finset.sum_range_succ', T, mul_add, Finset.mul_sum,
    Finset.mul_sum]
  simp only [Nat.fib_zero, mul_zero, add_zero, Nat.fib_one, mul_one, pow_one, Nat.choose_one_right,
    zero_add, Nat.add_sub_cancel]
  rw [add_comm]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - (j + 1 + 1) = k - 1 - j := by
      have := Finset.mem_range.mp hj
      omega
    rw [this]; ring

theorem sq_dvd_T {k n : ℕ} (hp : (k + 1).Prime) (h2 : k + 1 ≠ 2) (ha : k + 1 ∣ Nat.fib (n + 1)) :
    (k + 1) ^ 2 ∣ Nat.fib (n + 1) * T k n := by
  have hk := hp.two_le
  rw [T, Finset.mul_sum, pow_two]
  refine Finset.dvd_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  by_cases h : j + 2 < k + 1
  · have hc := hp.dvd_choose_self (k := j + 2) (by omega) h
    exact mul_dvd_mul ha (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hc _) _)
  · have hpw : k + 1 ∣ Nat.fib (n + 1) ^ j := dvd_pow ha (by omega)
    exact mul_dvd_mul ha
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpw _) _) _)

theorem not_dvd_fib_pred {p n : ℕ} (hp : p.Prime) (ha : p ∣ Nat.fib (n + 1)) : ¬ p ∣ Nat.fib n :=
  fun hc => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (Nat.fib_coprime_fib_succ n) hc ha)

theorem fib_add_twelve_mod (n : ℕ) : Nat.fib (n + 12) % 8 = Nat.fib n % 8 := by
  have h := Nat.fib_add 11 n
  have e : n + 12 = 11 + n + 1 := by omega
  have h11 : Nat.fib 11 = 89 := by decide
  have h12 : Nat.fib 12 = 144 := by decide
  rw [e, h, h11, show 11 + 1 = 12 from rfl, h12]
  omega

theorem luc_mod (n : ℕ) : ¬ 8 ∣ 2 * Nat.fib n + Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 12
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
      have h0 := ih m (by omega)
      have h1 := fib_add_twelve_mod m
      have h2 := fib_add_twelve_mod (m + 1)
      rw [show m + 12 + 1 = m + 1 + 12 by ring]
      omega

theorem prim_exists (m N : ℕ) (hm : 1 < m)
    (hD : ∀ r, r.Prime → r ∣ m → Nat.fib (m / r) * N ∣ Nat.fib m) (hbig : 4 * m < N) :
    ∃ p, p.Prime ∧ p ∣ Nat.fib m ∧ ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d := by
  by_contra hno
  push Not at hno
  have hN0 : N ≠ 0 := by omega
  have hNm : N ∣ Nat.fib m :=
    dvd_of_mul_left_dvd (hD m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m))
  have key : ∀ p, p.Prime → p ∣ N →
      p ∣ m ∧ (p ≠ 2 → ¬ p ^ 2 ∣ N) ∧ (p = 2 → ¬ 8 ∣ N) := by
    intro p hp hpN
    obtain ⟨d, hd0, hdm, hpd⟩ := hno p hp (hpN.trans hNm)
    have hpe : p ∣ Nat.fib (Nat.gcd d m) := by
      rw [Nat.fib_gcd]; exact Nat.dvd_gcd hpd (hpN.trans hNm)
    have he0 : 0 < Nat.gcd d m := Nat.gcd_pos_of_pos_left _ hd0
    have hed : Nat.gcd d m ≤ d := Nat.gcd_le_left _ hd0
    obtain ⟨j, hj⟩ := Nat.gcd_dvd_right d m
    have hj1 : j ≠ 1 := by
      rintro rfl
      rw [mul_one] at hj; omega
    have hr := Nat.minFac_prime hj1
    obtain ⟨i, hi⟩ := Nat.minFac_dvd j
    set r := j.minFac with hrdef
    set e := Nat.gcd d m with hedef
    have hmr : m = r * (e * i) := by rw [hj, hi]; ring
    have hrm : r ∣ m := ⟨_, hmr⟩
    have hdiv : m / r = e * i := by
      rw [hmr]; exact Nat.mul_div_cancel_left _ hr.pos
    have hpn : p ∣ Nat.fib (m / r) := by
      rw [hdiv]; exact hpe.trans (Nat.fib_dvd _ _ (dvd_mul_right e i))
    have hn0 : 0 < e * i := by
      rcases Nat.eq_zero_or_pos (e * i) with h | h
      · rw [h, mul_zero] at hmr; omega
      · exact h
    obtain ⟨n, hn⟩ : ∃ n, e * i = n + 1 := ⟨e * i - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := hr.pos; omega⟩
    have hDr := hD r hr hrm
    rw [hdiv, hn] at hDr hpn
    have hm' : m = (k + 1) * (n + 1) := by rw [hmr, hn, hk]
    rw [hm', fib_mul_split] at hDr
    have hNS : N ∣ (k + 1) * Nat.fib n ^ k + Nat.fib (n + 1) * T k n :=
      Nat.dvd_of_mul_dvd_mul_left (Nat.fib_pos.mpr (by omega)) hDr
    have hpc := not_dvd_fib_pred hp hpn
    have hpk : p ∣ k + 1 := by
      have h1 : p ∣ (k + 1) * Nat.fib n ^ k :=
        (Nat.dvd_add_left (dvd_mul_of_dvd_left hpn _)).mp (hpN.trans hNS)
      rcases hp.dvd_mul.mp h1 with h | h
      · exact h
      · exact absurd (hp.dvd_of_dvd_pow h) hpc
    have hpr : p = k + 1 := (Nat.prime_dvd_prime_iff_eq hp (hk ▸ hr)).mp hpk
    refine ⟨hpr ▸ hk ▸ hrm, ?_, ?_⟩
    · intro h2 hsq
      subst hpr
      have h1 : (k + 1) ^ 2 ∣ (k + 1) * Nat.fib n ^ k :=
        (Nat.dvd_add_left (sq_dvd_T hp h2 hpn)).mp (hsq.trans hNS)
      rw [pow_two] at h1
      exact hpc (hp.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left hp.pos h1))
    · intro h2 h8
      have hk1 : k = 1 := by omega
      subst hk1
      have h1 := h8.trans hNS
      have hT : T 1 n = 1 := by simp [T]
      rw [hT] at h1
      have e : (1 + 1) * Nat.fib n ^ 1 + Nat.fib (n + 1) * 1 = 2 * Nat.fib n + Nat.fib (n + 1) := by
        ring
      rw [e] at h1
      exact luc_mod n h1
  have hdvd : N ∣ 4 * m := by
    refine (Nat.factorization_prime_le_iff_dvd hN0 (by omega)).mp fun p hp => ?_
    by_cases hpN : p ∣ N
    · obtain ⟨hpm, hodd, htwo⟩ := key p hp hpN
      by_cases h2 : p = 2
      · subst h2
        have a1 : N.factorization 2 ≤ 2 := by
          by_contra hc
          exact htwo rfl ((hp.pow_dvd_iff_le_factorization hN0).mpr (by omega : 3 ≤ _))
        have a2 : 2 ≤ (4 * m).factorization 2 :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mp (Dvd.intro _ rfl)
        omega
      · have a1 : N.factorization p ≤ 1 := by
          by_contra hc
          exact hodd h2 ((hp.pow_dvd_iff_le_factorization hN0).mpr (by omega))
        have a2 : 1 ≤ (4 * m).factorization p :=
          (hp.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using dvd_mul_of_dvd_right hpm 4)
        omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpN]; exact Nat.zero_le _
  have := Nat.le_of_dvd (by omega) hdvd
  omega

open Real in
noncomputable def Q (n : ℕ) : ℝ :=
  goldenConj ^ Nat.totient n * (Polynomial.cyclotomic n ℝ).eval (goldenRatio / goldenConj)

theorem hom_eval (n : ℕ) (a b : ℝ) (hb : b ≠ 0) :
    b ^ n * (Polynomial.X ^ n - 1 : Polynomial ℝ).eval (a / b) = a ^ n - b ^ n := by
  have h0 : b ^ n ≠ 0 := pow_ne_zero n hb
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [div_pow, mul_sub, mul_div_cancel₀ _ h0, mul_one]

open Real in
theorem prodQ {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, Q d = goldenRatio ^ n - goldenConj ^ n := by
  simp only [Q]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient, ← Polynomial.eval_prod,
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn]
  exact hom_eval n _ _ goldenConj_ne_zero

open Real in
theorem Q_one : Q 1 = √5 := by
  have h0 := goldenConj_ne_zero
  simp only [Q, Nat.totient_one, pow_one, Polynomial.cyclotomic_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [mul_sub, mul_div_cancel₀ _ h0, mul_one, goldenRatio_sub_goldenConj]

open Real in
theorem isInt_gold : IsIntegral ℤ goldenRatio := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - 1, by monicity!, ?_⟩
  simp [goldenRatio_sq]

open Real in
theorem isInt_Q (n : ℕ) : IsIntegral ℤ (Q n) := by
  have hc : IsIntegral ℤ goldenConj := by
    have : goldenConj = 1 - goldenRatio := by linarith [goldenRatio_add_goldenConj]
    rw [this]; exact isIntegral_one.sub isInt_gold
  have hx : IsIntegral ℤ (goldenRatio / goldenConj) := by
    rw [div_eq_mul_inv, inv_goldenConj]; exact isInt_gold.mul isInt_gold.neg
  have he : (Polynomial.cyclotomic n ℝ).eval (goldenRatio / goldenConj) =
      Polynomial.aeval (goldenRatio / goldenConj) (Polynomial.cyclotomic n ℤ) := by
    rw [← Polynomial.map_cyclotomic_int n ℝ, Polynomial.eval_map, Polynomial.aeval_def]; rfl
  rw [Q, he]
  exact (hc.pow _).mul
    (IsIntegral.of_mem_of_fg _ hx.fg_adjoin_singleton _ (Polynomial.aeval_mem_adjoin_singleton _ _))

open Real in
theorem Q_int : ∀ n : ℕ, 2 ≤ n → Q n ∈ (Int.castRingHom ℝ).range := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have h5 : (√5 : ℝ) ≠ 0 := by positivity
    have hprod := prodQ (n := n) (by omega)
    rw [← Nat.insert_self_properDivisors (by omega), Finset.prod_insert Nat.self_notMem_properDivisors,
      ← Finset.mul_prod_erase _ _ (Nat.one_mem_properDivisors_iff_one_lt.mpr hn), Q_one] at hprod
    have hZ : ∏ d ∈ n.properDivisors.erase 1, Q d ∈ (Int.castRingHom ℝ).range := by
      refine Subring.prod_mem _ fun d hd => ?_
      rw [Finset.mem_erase, Nat.mem_properDivisors] at hd
      have : 0 < d := Nat.pos_of_dvd_of_pos hd.2.1 (by omega)
      exact ih d hd.2.2 (by omega)
    obtain ⟨Z, hZ⟩ := hZ
    rw [← hZ] at hprod
    have hf : (Nat.fib n : ℝ) = Q n * (Z : ℝ) := by
      rw [coe_fib_eq, ← hprod]; field_simp; simp
    have hfpos : (0 : ℝ) < Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hZ0 : (Z : ℝ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hf; linarith
    have hq : Q n = ((Nat.fib n / Z : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    have hint := isInt_Q n
    rw [hq] at hint
    have h2 : IsIntegral ℤ (Nat.fib n / Z : ℚ) :=
      (isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp hint
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
    refine ⟨y, ?_⟩
    rw [hq, ← hy]; simp

noncomputable def q (n : ℕ) : ℤ := if h : 2 ≤ n then (Q_int n h).choose else 1

theorem q_spec {n : ℕ} (h : 2 ≤ n) : (q n : ℝ) = Q n := by
  rw [q, dif_pos h]; exact (Q_int n h).choose_spec

open Real in
theorem fib_eq_prod {n : ℕ} (hn : 0 < n) : (Nat.fib n : ℤ) = ∏ d ∈ n.divisors.erase 1, q d := by
  have h5 : (√5 : ℝ) ≠ 0 := by positivity
  have hprod := prodQ hn
  rw [← Finset.mul_prod_erase _ _ (Nat.one_mem_divisors.mpr hn.ne'), Q_one] at hprod
  have : ((Nat.fib n : ℤ) : ℝ) = ((∏ d ∈ n.divisors.erase 1, q d : ℤ) : ℝ) := by
    push_cast
    rw [coe_fib_eq, ← hprod]
    have : ∏ d ∈ n.divisors.erase 1, (q d : ℝ) = ∏ d ∈ n.divisors.erase 1, Q d := by
      refine Finset.prod_congr rfl fun d hd => ?_
      rw [Finset.mem_erase, Nat.mem_divisors] at hd
      have : 0 < d := Nat.pos_of_dvd_of_pos hd.2.1 hn
      exact q_spec (by omega)
    rw [this]; field_simp
  exact_mod_cast this

theorem q_dvd {m r : ℕ} (hm : 2 ≤ m) (hr : r.Prime) (hrm : r ∣ m) :
    Nat.fib (m / r) * (q m).natAbs ∣ Nat.fib m := by
  have hlt : m / r < m := Nat.div_lt_self (by omega) hr.one_lt
  have hpos : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) hr.pos
  have hmn : m ∉ (m / r).divisors.erase 1 := by
    intro h
    rw [Finset.mem_erase, Nat.mem_divisors] at h
    have := Nat.le_of_dvd hpos h.2.1
    omega
  have h : (Nat.fib (m / r) : ℤ) * q m ∣ (Nat.fib m : ℤ) := by
    rw [fib_eq_prod hpos, fib_eq_prod (by omega : 0 < m), mul_comm, ← Finset.prod_insert hmn]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun d hd => ?_
    rw [Finset.mem_insert] at hd
    rw [Finset.mem_erase, Nat.mem_divisors]
    rcases hd with rfl | hd
    · exact ⟨by omega, dvd_rfl, by omega⟩
    · rw [Finset.mem_erase, Nat.mem_divisors] at hd
      exact ⟨hd.1, hd.2.1.trans (Nat.div_dvd_of_dvd hrm), by omega⟩
  have := Int.natAbs_dvd_natAbs.mpr h
  simpa [Int.natAbs_mul] using this

theorem cyc_bounds {n : ℕ} (hn : 0 < n) (x : ℝ) (hx : 1 ≤ |x|) :
    (|x| - 1) ^ n.totient ≤ |(Polynomial.cyclotomic n ℝ).eval x| ∧
      |(Polynomial.cyclotomic n ℝ).eval x| ≤ (|x| + 1) ^ n.totient := by
  have hc : (((Polynomial.cyclotomic n ℝ).eval x : ℝ) : ℂ) =
      (Polynomial.cyclotomic n ℂ).eval (x : ℂ) := by
    rw [← Polynomial.map_cyclotomic n Complex.ofRealHom, Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply Complex.ofRealHom x).symm
  have hprod : (Polynomial.cyclotomic n ℂ).eval (x : ℂ) =
      ∏ μ ∈ primitiveRoots n ℂ, ((x : ℂ) - μ) := by
    rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn.ne'),
      Polynomial.eval_prod]
    simp
  have hnorm : |(Polynomial.cyclotomic n ℝ).eval x| = ∏ μ ∈ primitiveRoots n ℂ, ‖(x : ℂ) - μ‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hc, hprod, norm_prod]
  have hμ : ∀ μ ∈ primitiveRoots n ℂ, ‖μ‖ = 1 := fun μ h =>
    ((mem_primitiveRoots hn).mp h).norm'_eq_one hn.ne'
  have hxn : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ← Complex.card_primitiveRoots, ← Finset.prod_const, ← Finset.prod_const]
  constructor
  · refine Finset.prod_le_prod (fun _ _ => by linarith) fun μ h => ?_
    have := norm_sub_norm_le (x : ℂ) μ
    rw [hμ μ h, hxn] at this; exact this
  · refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun μ h => ?_
    have := norm_sub_le (x : ℂ) μ
    rw [hμ μ h, hxn] at this; exact this

/-- `P c x k = c ^ φ(k) * Φ_k(x)`: the homogeneous cyclotomic value at `(c * x, c)`. -/
noncomputable def P (c x : ℝ) (k : ℕ) : ℝ := c ^ Nat.totient k * (Polynomial.cyclotomic k ℝ).eval x

theorem P_up (c x : ℝ) (hx : 1 ≤ |x|) {k : ℕ} (hk : 0 < k) :
    |P c x k| ≤ (|c| * |x| + |c|) ^ k.totient := by
  rw [P, abs_mul, abs_pow, show |c| * |x| + |c| = |c| * (|x| + 1) by ring, mul_pow]
  exact mul_le_mul_of_nonneg_left (cyc_bounds hk x hx).2 (by positivity)

theorem P_core (c x : ℝ) (hx : 1 ≤ |x|) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    ((|c| * |x|) ^ r - |c| ^ r) ^ k.totient ≤
      |c| ^ (r * k.totient) * |(Polynomial.cyclotomic k ℝ).eval (x ^ r)| := by
  have h1 : 1 ≤ |x ^ r| := by rw [abs_pow]; exact one_le_pow₀ hx
  have h2 := (cyc_bounds hk (x ^ r) h1).1
  rw [abs_pow] at h2
  rw [show (|c| * |x|) ^ r - |c| ^ r = |c| ^ r * (|x| ^ r - 1) by ring, mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem P_A (c x : ℝ) (hx : 1 ≤ |x|) {k r : ℕ} (hk : 0 < k) (hr : r.Prime) (hrk : r ∣ k) :
    ((|c| * |x|) ^ r - |c| ^ r) ^ k.totient ≤ |P c x (k * r)| := by
  rw [P, ← Polynomial.cyclotomic_expand_eq_cyclotomic hr hrk ℝ, Polynomial.expand_eval, mul_comm k r,
    Nat.totient_mul_of_prime_of_dvd hr hrk, abs_mul, abs_pow]
  exact P_core c x hx hk r

theorem P_B (c x : ℝ) (hx : 1 ≤ |x|) {k r : ℕ} (hk : 0 < k) (hr : r.Prime) (hrk : ¬ r ∣ k) :
    ((|c| * |x|) ^ r - |c| ^ r) ^ k.totient ≤ |P c x (k * r)| * (|c| * |x| + |c|) ^ k.totient := by
  have h1 : |P c x (k * r)| * |P c x k| =
      |c| ^ (r * k.totient) * |(Polynomial.cyclotomic k ℝ).eval (x ^ r)| := by
    have e : (r - 1) * k.totient + k.totient = r * k.totient := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr.pos]
    rw [← Polynomial.expand_eval, Polynomial.cyclotomic_expand_eq_cyclotomic_mul hr hrk ℝ,
      Polynomial.eval_mul, P, P, mul_comm k r, Nat.totient_mul_of_prime_of_not_dvd hr hrk, ← e,
      pow_add, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, mul_comm r k]
    ring
  calc _ ≤ _ := P_core c x hx hk r
    _ = |P c x (k * r)| * |P c x k| := h1.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (P_up c x hx hk) (abs_nonneg _)

open Real in
theorem Q_eq (k : ℕ) : Q k = P goldenConj (goldenRatio / goldenConj) k := rfl

open Real in
theorem gold_facts : |goldenConj| = -goldenConj ∧ |goldenConj| * |goldenRatio / goldenConj| = goldenRatio ∧
    1 ≤ |goldenRatio / goldenConj| ∧ -goldenConj ≤ 1 ∧ 0 ≤ -goldenConj := by
  have h1 : |goldenConj| = -goldenConj := abs_of_neg goldenConj_neg
  have h2 : |goldenConj| * |goldenRatio / goldenConj| = goldenRatio := by
    rw [← abs_mul, mul_div_cancel₀ _ goldenConj_ne_zero, abs_of_pos goldenRatio_pos]
  have h3 := neg_one_lt_goldenConj
  have h4 := goldenConj_neg
  have h5 := one_lt_goldenRatio
  refine ⟨h1, h2, ?_, by linarith, by linarith⟩
  rw [h1] at h2
  by_contra hc
  push Not at hc
  have : -goldenConj * |goldenRatio / goldenConj| < 1 * 1 :=
    mul_lt_mul' (by linarith) hc (abs_nonneg _) one_pos
  linarith

theorem sqrt5_bounds : (2 : ℝ) ≤ √5 ∧ √5 ^ 2 = (5 : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have h0 := Real.sqrt_nonneg 5
  exact ⟨by nlinarith, h⟩

open Real in
theorem Q_A {k r : ℕ} (hk : 0 < k) (hr : r.Prime) (hrk : r ∣ k) :
    (goldenRatio ^ r - (-goldenConj) ^ r) ^ k.totient ≤ |Q (k * r)| := by
  obtain ⟨h1, h2, h3, -, -⟩ := gold_facts
  have := P_A goldenConj (goldenRatio / goldenConj) h3 hk hr hrk
  rwa [h2, h1] at this

open Real in
theorem Q_B {k r : ℕ} (hk : 0 < k) (hr : r.Prime) (hrk : ¬ r ∣ k) :
    (goldenRatio ^ r - (-goldenConj) ^ r) ^ k.totient ≤ |Q (k * r)| * √5 ^ k.totient := by
  obtain ⟨h1, h2, h3, -, -⟩ := gold_facts
  have := P_B goldenConj (goldenRatio / goldenConj) h3 hk hr hrk
  rwa [h2, h1, ← sub_eq_add_neg, goldenRatio_sub_goldenConj] at this

open Real in
theorem Q_two {m : ℕ} (h4 : 4 ∣ m) : (2 : ℝ) ^ (m / 2).totient ≤ |Q m| := by
  obtain ⟨j, rfl⟩ := h4
  have e : 4 * j = 2 * j * 2 := by ring
  have hj : 0 < 2 * j → (2 : ℝ) ^ (2 * j).totient ≤ |Q (2 * j * 2)| := fun h => by
    refine le_trans (pow_le_pow_left₀ (by norm_num) ?_ _) (Q_A h Nat.prime_two (dvd_mul_right 2 j))
    have : goldenRatio ^ 2 - (-goldenConj) ^ 2 = √5 := by
      rw [neg_sq, goldenRatio_sq, goldenConj_sq]; linarith [goldenRatio_sub_goldenConj]
    rw [this]; exact sqrt5_bounds.1
  rcases Nat.eq_zero_or_pos j with rfl | h
  · simp [Q]
  · rw [e, Nat.mul_div_cancel _ (by norm_num)]; exact hj (by omega)

open Real in
theorem Q_three {m : ℕ} (h9 : 9 ∣ m) (hm : 0 < m) : (4 : ℝ) ^ (m / 3).totient ≤ |Q m| := by
  obtain ⟨j, rfl⟩ := h9
  have e : 9 * j = 3 * j * 3 := by ring
  rw [e, Nat.mul_div_cancel _ (by norm_num)]
  refine le_trans (le_of_eq ?_) (Q_A (by omega) Nat.prime_three (dvd_mul_right 3 j))
  have : goldenRatio ^ 3 - (-goldenConj) ^ 3 = 4 := by
    linear_combination (goldenRatio + 1) * goldenRatio_sq + (goldenConj + 1) * goldenConj_sq
      + 2 * goldenRatio_add_goldenConj
  rw [this]

open Real in
theorem Q_prime {m r : ℕ} (hm : 0 < m) (hr : r.Prime) (hrm : r ∣ m) :
    ((Nat.fib r : ℝ) - 1) ^ (m / r).totient < |Q m| := by
  obtain ⟨k, rfl⟩ := hrm
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  rw [Nat.mul_div_cancel_left _ hr.pos, mul_comm r k]
  obtain ⟨h1, h2, h3, h4, h5⟩ := gold_facts
  obtain ⟨s2, s5⟩ := sqrt5_bounds
  have hf1 : (1 : ℝ) ≤ Nat.fib r := by exact_mod_cast Nat.fib_pos.mpr hr.pos
  have ht : k.totient ≠ 0 := (Nat.totient_pos.mpr hk).ne'
  -- D r > √5 (F r - 1)
  have hD : √5 * ((Nat.fib r : ℝ) - 1) < goldenRatio ^ r - (-goldenConj) ^ r := by
    have hb : (-goldenConj) ^ r ≤ -goldenConj := pow_le_of_le_one h5 h4 hr.ne_zero
    have hc : -((-goldenConj) ^ r) ≤ goldenConj ^ r := by
      have := neg_abs_le (goldenConj ^ r)
      rwa [abs_pow, h1] at this
    have hF : √5 * (Nat.fib r : ℝ) = goldenRatio ^ r - goldenConj ^ r := by
      rw [coe_fib_eq]; field_simp
    have h2c : 2 * goldenConj = 1 - √5 := by rw [goldenConj]; ring
    nlinarith
  have hbase : (0 : ℝ) ≤ √5 * ((Nat.fib r : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
  have hlt := pow_lt_pow_left₀ hD hbase ht
  rw [mul_pow] at hlt
  have hpos : (0 : ℝ) < √5 ^ k.totient := by positivity
  by_cases hrk : r ∣ k
  · have hA := Q_A hk hr hrk
    have h1le : ((Nat.fib r : ℝ) - 1) ^ k.totient ≤ √5 ^ k.totient * ((Nat.fib r : ℝ) - 1) ^ k.totient :=
      le_mul_of_one_le_left (pow_nonneg (by linarith) _) (one_le_pow₀ (by linarith))
    linarith
  · have hB := Q_B hk hr hrk
    have : √5 ^ k.totient * ((Nat.fib r : ℝ) - 1) ^ k.totient < √5 ^ k.totient * |Q (k * r)| := by
      linarith
    exact lt_of_mul_lt_mul_left this hpos.le

theorem natAbs_q {m : ℕ} (hm : 2 ≤ m) : (((q m).natAbs : ℕ) : ℝ) = |Q m| := by
  rw [Nat.cast_natAbs, Int.cast_abs, q_spec hm]

theorem N_two {m : ℕ} (hm : 2 ≤ m) (h4 : 4 ∣ m) : 2 ^ (m / 2).totient ≤ (q m).natAbs := by
  have := Q_two h4
  rw [← natAbs_q hm] at this
  exact_mod_cast this

theorem N_three {m : ℕ} (hm : 2 ≤ m) (h9 : 9 ∣ m) : 4 ^ (m / 3).totient ≤ (q m).natAbs := by
  have := Q_three h9 (by omega)
  rw [← natAbs_q hm] at this
  exact_mod_cast this

theorem N_prime {m r : ℕ} (hm : 2 ≤ m) (hr : r.Prime) (hrm : r ∣ m) :
    (Nat.fib r - 1) ^ (m / r).totient < (q m).natAbs := by
  have := Q_prime (by omega) hr hrm
  rw [← natAbs_q hm] at this
  have h1 : 1 ≤ Nat.fib r := Nat.fib_pos.mpr hr.pos
  have e : ((Nat.fib r - 1 : ℕ) : ℝ) = (Nat.fib r : ℝ) - 1 := by
    rw [Nat.cast_sub h1]; simp
  rw [← e] at this
  exact_mod_cast this

-- `totBound` is taken from the merged proof of the sibling step mse-1595838.R1.H2.R1.H1.
theorem totBound (n : ℕ) : n ≤ 2*n.totient^2 ∧ (¬2 ∣ n → n ≤ n.totient^2) := by
  induction n using Nat.recOnPrimePow with
  | zero => simp
  | one => simp
  | prime_pow_mul a p k hp hpa hk ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpa).pow_left _), Nat.totient_prime_pow_succ hp, pow_succ p k]
    have hpos : 1 ≤ p^k := Nat.one_le_pow _ _ hp.pos
    by_cases he : p = 2
    · subst p
      have ha := ih.2 hpa
      constructor
      · simp only [Nat.reduceSub, mul_one, mul_pow]
        have hs : 2^k * 2 ≤ 2*(2^k)^2 := by nlinarith [Nat.mul_self_le_mul_self hpos, Nat.mul_le_mul_left (2^k) hpos]
        calc
          _ ≤ (2*(2^k)^2)*a.totient^2 := Nat.mul_le_mul hs ha
          _ = _ := by ring
      · intro h
        exact False.elim (h (dvd_mul_of_dvd_left (dvd_mul_left 2 (2^k)) a))
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hsub : p - 1 + 1 = p := by omega
      have hbase : p ≤ (p-1)^2 := by nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ p-1 by omega), Nat.mul_le_mul_left (p-1) (show 2 ≤ p-1 by omega)]
      have hs : p^k*p ≤ (p^k*(p-1))^2 := by
        rw [mul_pow]; apply Nat.mul_le_mul _ hbase
        simpa [pow_two] using Nat.mul_le_mul_left (p^k) hpos
      constructor
      · calc
          _ ≤ (p^k*(p-1))^2 * (2*a.totient^2) := Nat.mul_le_mul hs ih.1
          _ = _ := by ring
      · intro h
        have ha := ih.2 (fun hd => h (dvd_mul_of_dvd_right hd _))
        simpa only [mul_pow] using Nat.mul_le_mul hs ha

theorem e1 : ∀ t : ℕ, 11 ≤ t → 16 * t ^ 2 < 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : 11 * t ≤ t ^ 2 := by nlinarith
    have h2 : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    rw [h2, pow_succ 2 t]; omega

theorem e2 : ∀ t : ℕ, 5 ≤ t → 40 * t ^ 2 < 4 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : 5 * t ≤ t ^ 2 := by nlinarith
    have h2 : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    rw [h2, pow_succ 4 t]; omega

theorem e4 : ∀ t : ℕ, 3 ≤ t → 56 * t ^ 2 < 12 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : 3 * t ≤ t ^ 2 := by nlinarith
    have h2 : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
    rw [h2, pow_succ 12 t]; omega

theorem e5 (r : ℕ) (hr : 1 ≤ r) : ∀ t : ℕ, 1 ≤ t → 8 * r * t ^ 2 ≤ (8 * r) ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have h1 : (t + 1) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    calc 8 * r * (t + 1) ^ 2 ≤ 8 * r * (4 * t ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 4 * (8 * r * t ^ 2) := by ring
      _ ≤ 4 * (8 * r) ^ t := Nat.mul_le_mul_left _ ih
      _ ≤ (8 * r) * (8 * r) ^ t := Nat.mul_le_mul_right _ (by omega)
      _ = (8 * r) ^ (t + 1) := by ring

theorem fib_lb : ∀ n : ℕ, 11 ≤ n → 8 * n + 1 ≤ Nat.fib n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have h1 : Nat.fib 10 ≤ Nat.fib j := Nat.fib_mono (by omega)
    have h2 : Nat.fib 10 = 55 := by decide
    rw [Nat.fib_add_two]; omega

theorem endgame (m N : ℕ) (hm : 400 < m)
    (h2 : 4 ∣ m → 2 ^ (m / 2).totient ≤ N) (h3 : 9 ∣ m → 4 ^ (m / 3).totient ≤ N)
    (hp : ∀ r, r.Prime → r ∣ m → (Nat.fib r - 1) ^ (m / r).totient < N) : 4 * m < N := by
  by_contra hc
  push Not at hc
  by_cases c4 : 4 ∣ m
  · have h := h2 c4
    obtain ⟨j, rfl⟩ := c4
    have e : 4 * j / 2 = 2 * j := by omega
    rw [e] at h
    have hb := (totBound (2 * j)).1
    by_cases ht : 11 ≤ (2 * j).totient
    · have := e1 _ ht; omega
    · have : (2 * j).totient ^ 2 ≤ 10 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  by_cases c9 : 9 ∣ m
  · have h := h3 c9
    obtain ⟨j, rfl⟩ := c9
    have e : 9 * j / 3 = 3 * j := by omega
    rw [e] at h
    have hb := (totBound (3 * j)).1
    by_cases ht : 5 ≤ (3 * j).totient
    · have := e2 _ ht; omega
    · have : (3 * j).totient ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
  by_cases c5 : ∃ r, r.Prime ∧ 5 ≤ r ∧ r ∣ m
  · obtain ⟨r, hr, hr5, k, rfl⟩ := c5
    have h := hp r hr (dvd_mul_right r k)
    rw [Nat.mul_div_cancel_left _ hr.pos] at h
    have hb := (totBound k).1
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hm
      · exact h
    have ht1 : 1 ≤ k.totient := Nat.totient_pos.mpr hk
    have hN : N ≤ 8 * r * k.totient ^ 2 :=
      calc N ≤ 4 * (r * k) := hc
        _ ≤ 4 * (r * (2 * k.totient ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
        _ = 8 * r * k.totient ^ 2 := by ring
    by_cases r5 : r = 5
    · subst r5
      have f5 : Nat.fib 5 - 1 = 4 := by decide
      rw [f5] at h
      by_cases ht : 5 ≤ k.totient
      · have := e2 _ ht; omega
      · have : k.totient ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
    by_cases r7 : r = 7
    · subst r7
      have f7 : Nat.fib 7 - 1 = 12 := by decide
      rw [f7] at h
      by_cases ht : 3 ≤ k.totient
      · have := e4 _ ht; omega
      · have : k.totient ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
    have hr11 : 11 ≤ r := by
      by_contra hlt
      have : r = 6 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> exact absurd hr (by decide)
    have hf := fib_lb r hr11
    have h5 := e5 r (by omega) k.totient ht1
    have h6 : (8 * r) ^ k.totient ≤ (Nat.fib r - 1) ^ k.totient := Nat.pow_le_pow_left (by omega) _
    exact absurd (lt_of_le_of_lt (le_trans h5 h6) h) (not_lt.mpr hN)
  · push Not at c5
    have hdvd : m ∣ 6 := by
      refine (Nat.factorization_prime_le_iff_dvd (by omega) (by norm_num)).mp fun p hp => ?_
      by_cases hpm : p ∣ m
      · have hp5 : p < 5 := by
          by_contra h
          exact c5 p hp (by omega) hpm
        have hp2 := hp.two_le
        have : p = 2 ∨ p = 3 := by
          have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
          rcases this with h | h | rfl
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hp (by decide)
        rcases this with rfl | rfl
        · have a1 : m.factorization 2 ≤ 1 := by
            by_contra h
            exact c4 (by simpa using (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega : 2 ≤ _))
          have a2 : 1 ≤ (6 : ℕ).factorization 2 :=
            (hp.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
          omega
        · have a1 : m.factorization 3 ≤ 1 := by
            by_contra h
            exact c9 (by simpa using (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega : 2 ≤ _))
          have a2 : 1 ≤ (6 : ℕ).factorization 3 :=
            (hp.pow_dvd_iff_le_factorization (by norm_num)).mp (by norm_num)
          omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpm]; exact Nat.zero_le _
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega

/-- `cop N n a b` with `a = Fib d`, `b = Fib (d+1)`: `N` is coprime to `Fib d, ..., Fib (d+n-1)` and divides `Fib (d+n)`. -/
def cop (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => a % N == 0
  | n + 1, a, b => Nat.gcd N a == 1 && cop N n b (a + b)

theorem cop_spec (N : ℕ) : ∀ n d : ℕ, cop N n (Nat.fib d) (Nat.fib (d + 1)) = true →
    (∀ j, j < n → Nat.gcd N (Nat.fib (d + j)) = 1) ∧ N ∣ Nat.fib (d + n)
  | 0, d, h => ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by
      simpa [cop, Nat.dvd_iff_mod_eq_zero] using h⟩
  | n + 1, d, h => by
    simp only [cop, Bool.and_eq_true, beq_iff_eq] at h
    have h2 := h.2
    rw [← Nat.fib_add_two] at h2
    obtain ⟨ih1, ih2⟩ := cop_spec N n (d + 1) h2
    refine ⟨fun j hj => ?_, by rwa [show d + (n + 1) = d + 1 + n by omega]⟩
    rcases j with _ | j
    · exact h.1
    · rw [show d + (j + 1) = d + 1 + j by omega]; exact ih1 j (by omega)

def good (m : ℕ) : Prop :=
  ∃ N, 1 < N ∧ (∀ d, 0 < d → d < m → Nat.gcd N (Nat.fib d) = 1) ∧ N ∣ Nat.fib m

theorem prim_of_good {m : ℕ} (h : good m) :
    ∃ p, p.Prime ∧ p ∣ Nat.fib m ∧ ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d := by
  obtain ⟨N, hN, hc, hd⟩ := h
  have hp := Nat.minFac_prime (by omega : N ≠ 1)
  refine ⟨N.minFac, hp, (Nat.minFac_dvd N).trans hd, fun d h0 h1 hpd => ?_⟩
  have := Nat.dvd_gcd (Nat.minFac_dvd N) hpd
  rw [hc d h0 h1] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

def chkAll : List ℕ → ℕ → Bool
  | [], _ => true
  | N :: t, m => decide (1 < N) && cop N (m - 1) 1 1 && chkAll t (m + 1)

theorem chunk : ∀ (L : List ℕ) (m0 : ℕ), chkAll L m0 = true → 1 ≤ m0 →
    ∀ m, m0 ≤ m → m < m0 + L.length → good m
  | [], m0, _, _, m, h1, h2 => by simp at h2; omega
  | N :: t, m0, h, h0, m, h1, h2 => by
    simp only [chkAll, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hc : cop N (m0 - 1) (Nat.fib 1) (Nat.fib (1 + 1)) = true := h.1.2
      obtain ⟨g1, g2⟩ := cop_spec N (m0 - 1) 1 hc
      refine ⟨N, h.1.1, fun d hd0 hdm => ?_, by rwa [show 1 + (m0 - 1) = m0 by omega] at g2⟩
      have := g1 (d - 1) (by omega)
      rwa [show 1 + (d - 1) = d by omega] at this
    · exact chunk t (m0 + 1) h.2 (by omega) m (by omega) (by simp at h2; omega)

def L1 : List ℕ := [233, 29, 61, 47, 1597, 19, 37, 41, 421, 199, 28657, 23, 3001, 521, 53, 281, 514229, 31, 557, 2207, 19801, 3571, 141961, 107, 73, 9349, 135721, 2161, 2789, 211, 433494437, 43, 109441, 139, 2971215073, 1103, 97, 101, 6376021, 90481, 953, 5779, 661, 14503, 797, 59, 353, 2521, 4513, 3010349]

def c1 : PLift (chkAll L1 13 = true) := ⟨by decide +kernel⟩

def L2 : List ℕ := [35239681, 1087, 14736206161, 9901, 269, 67, 137, 71, 6673, 103681, 806515533049393, 54018521, 230686501, 29134601, 988681, 79, 157, 1601, 2269, 370248451, 99194853094755497, 83, 9521, 6709, 173, 263, 1069, 181, 741469, 4969, 4531100550901, 6643838879, 761, 769, 193, 599786069, 197, 401, 573147844013817084101, 919, 519121, 103, 8288823481, 119218851371, 10284720757613717413913, 11128427, 26925748508234281076009, 331, 1459000305513721, 10745088481]

def c2 : PLift (chkAll L2 63 = true) := ⟨by decide +kernel⟩

def L3 : List ℕ := [677, 229, 1381, 347, 29717, 709, 159512939815855788121, 241, 97415813466381445596089, 5600748293801, 68541957733949701, 3020733700601, 158414167964045700001, 1009, 27941, 127, 257, 131, 1066340417491710595814572169, 261399601, 3457, 4021, 1114769954367361, 23230657239121, 19134702400093278081449423917, 691, 277, 12317523121, 108289, 688846502588399, 8581, 10749957121, 349619996930737079890201, 151549, 293, 11987, 110557, 12301, 5737, 1091346396980401, 7175323114950564593, 229769, 21701, 12280217041, 313, 32361122672259149, 317, 23725145626561, 8693, 3079]

def c3 : PLift (chkAll L3 113 = true) := ⟨by decide +kernel⟩

def L4 : List ℕ := [977, 163, 86461, 221806434537978679, 35600075545958458963222876581316753, 167, 337, 14783146675081, 6841, 313195711516578281, 638817435613190341905763972389505493, 349, 701, 52337681992411201, 2288292587779989705334201, 179, 21481, 10783342081, 8689, 689667151970161, 1097, 253367, 1702945513191305556907097618161, 63799, 373, 563, 38933, 191, 3691087032412706639440686994833808526209, 11862575248703, 9663391306290450775010025392525829059713, 3299, 88999250837499877681, 5881, 15761, 991, 397, 52361396168994001, 5050260704396247169315999021, 809, 1217, 409, 821, 619, 4072353155773627601222196481, 3329, 57314120955051297736679165379998262001, 21211, 55835073295300465536628086585786672357234389, 1483]

def c4 : PLift (chkAll L4 163 = true) := ⟨by decide +kernel⟩

def L5 : List ℕ := [1277, 22997334743627409910279, 176564796682276305310248237411699961, 6263, 433, 128621, 123953, 59996854928656801, 18455365724971961787396586822078046791921, 4441, 4013, 223, 11981661982050957053616001, 412670427844921037470771, 23609, 227, 457, 1151, 9164259601748159235188401, 299281, 139801, 1052645985555841, 389678426275593986752662955603693114561, 1525528391853326470222801, 523621130304502562371359707102101, 239, 10037, 23735900452321, 103881042195729914708510518382775401680142036775841, 97420733208491869044199, 7177905237579946589743592924684177, 19763, 128955073914024460192651484843195641, 34270978866974851, 1913489357079567637602203056753846715378384401, 743, 24599047201225310501731215529292521, 251, 12776523572924732586037033894655031898659556447352249, 1118038473538561, 13114968467410239465917422663539036363453124801, 509, 433500170917755760773281881, 119809, 5653, 308311, 1553, 3121, 2089, 1049]

def c5 : PLift (chkAll L5 213 = true) := ⟨by decide +kernel⟩

def L6 : List ℕ := [4733, 5281, 15901, 23024647794636831928201, 7920816803501208436915723678944819301, 6163, 5381, 271, 193270471243015279782059101964580241188515112465021394429, 562627837283291940137654881, 640457, 42786495295836948034307560771, 632477172138993049465314748315158527610001, 16561, 3468097888158339286797581652104954628434169971646694834457, 30859, 11717, 118021448662479038881, 174221, 11035148762527994161, 10753, 283, 956734616715046328502480330601, 7405284634925086989050401, 198160071001853267796700692507490184570501064382201, 115561578124838522881, 577, 158918180423302701281401, 17481239096374548230299707287634753856321, 29201, 7654090467756936378415884538348976340768064993978954512095813, 65269, 1181, 1216389652279504386076585588321, 593, 952111, 20569928772342752084634853420271392820560402848605171521, 601, 63806927452714047340778156846369278969435365966728521, 1511, 821246127744216999814751420752635267445501, 1241719381955383992204428253601, 2441, 13159, 613, 13729736197875056147157601, 617, 311, 837833, 1249]

def c6 : PLift (chkAll L6 263 = true) := ⟨by decide +kernel⟩

def L7 : List ℕ := [1877, 647231311511640322009998617887721, 1176910696561103780033951262721, 21803, 793591407804151926593793042126891128819610710140145037958273777397, 785461, 1913, 641, 264438702655226193752458581121055151414928921, 1289, 2132739020660858611399983843172719723785638705615180222739401, 12403489755282666163307, 1301, 11614094642430242607991748403072229, 653, 2684571411430027028247905903965201, 1973, 79348675496547601, 29129, 16399364800816873667820810352861681, 12653, 766531, 20404106545895102906154128520186891133003217651144766361, 115613939510481515041, 673, 400012422749007152825031617346281, 149161, 1361, 686718062834145927990372608851494464254947439866142023185082001, 162451, 46649, 126117711915911646784404045944033521, 186301, 78889, 324097, 97787, 3865462327928467072415604609040860366007401579690263197296200323999931849, 54601, 1384858659367965219497626008765274013439112321, 1409, 736357, 1144146293889994852667101, 4261, 5280544535667472291277149119296546201, 1429, 359, 475420437734698220747368027166749382927701417016557193662268716376935476241, 8641, 297695973435970582594631907579321477163892921001085193295076858332955181, 97379]

def c7 : PLift (chkAll L7 313 = true) := ⟨by decide +kernel⟩

def L8 : List ℕ := [9490559604335963796081847699035385001836615801, 232961, 210241, 7842095362628703153756901, 733, 367, 8117, 774066142359684874594246376881, 207017, 13687248134919917861641801, 2237, 1871, 9001, 18049, 22926770622149395950823756888098777848417355277719250604896464245523601, 379, 757, 2281, 60510484157500025069695096518561277432680984917485621, 22921, 49292541820623609906583302538007088755326533087070104115801862234837985426429697, 383, 104852536770885187327530985282686231735603659815201, 303011, 773, 195163, 2333, 1951, 50599554803465399881247935786687717694626565755756182718872501464184748321, 18400326189583804208870333520710983, 2842704714940989132025594981931076258605972321273411401, 148103434286339167474095648101628263391371, 219343270481091881349036407543413097927241507580610743663273732201, 12018865651285862396966401, 41553554281937324111297039185688238919607027651133206312776412602212507675416588777, 2389, 1059009573400125529504166094598642626708730201, 124001]

def c8 : PLift (chkAll L8 363 = true) := ⟨by decide +kernel⟩


theorem small (m : ℕ) (h1 : 12 < m) (h2 : m ≤ 400) : good m := by
  by_cases h1 : m < 63
  · exact chunk L1 13 c1.down (by norm_num) m (by omega) (by rw [show L1.length = 50 from rfl]; omega)
  by_cases h2 : m < 113
  · exact chunk L2 63 c2.down (by norm_num) m (by omega) (by rw [show L2.length = 50 from rfl]; omega)
  by_cases h3 : m < 163
  · exact chunk L3 113 c3.down (by norm_num) m (by omega) (by rw [show L3.length = 50 from rfl]; omega)
  by_cases h4 : m < 213
  · exact chunk L4 163 c4.down (by norm_num) m (by omega) (by rw [show L4.length = 50 from rfl]; omega)
  by_cases h5 : m < 263
  · exact chunk L5 213 c5.down (by norm_num) m (by omega) (by rw [show L5.length = 50 from rfl]; omega)
  by_cases h6 : m < 313
  · exact chunk L6 263 c6.down (by norm_num) m (by omega) (by rw [show L6.length = 50 from rfl]; omega)
  by_cases h7 : m < 363
  · exact chunk L7 313 c7.down (by norm_num) m (by omega) (by rw [show L7.length = 50 from rfl]; omega)
  exact chunk L8 363 c8.down (by norm_num) m (by omega) (by rw [show L8.length = 38 from rfl]; omega)

theorem carmichael (m : ℕ) (hm : 12 < m) :
    ∃ p, p.Prime ∧ p ∣ Nat.fib m ∧ ∀ d : ℕ, 0 < d → d < m → ¬ p ∣ Nat.fib d := by
  by_cases h : m ≤ 400
  · exact prim_of_good (small m hm h)
  · exact prim_exists m (q m).natAbs (by omega) (fun r hr hrm => q_dvd (by omega) hr hrm)
      (endgame m _ (by omega) (N_two (by omega)) (N_three (by omega))
        (fun r hr hrm => N_prime (by omega) hr hrm))

end MSE1595838Carmichael

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1_H2_R1_H2_R1.H1 :=
  fun m hm => MSE1595838Carmichael.carmichael m hm

import OMAReductions.R_oeis_a350755_R1

/-!
# Totient restrictions on the split width of a Kaprekar prime

If the split has width `m`, the full decimal order modulo `p` places `p` among the prime
factors of `Φ_m(10)`. Möbius inversion expresses `Φ_m(10)/10^φ(m)` as a product of powers
of `1 - 10⁻ᵈ`. Bounding its reciprocal factors by the geometric series gives `8p ≤ 9·10^φ(m)`.
Since `10^m ≤ p²`, this also implies `m ≤ 2φ(m)`. In particular this excludes every positive
multiple of `5·7·11·13·17·19·23 = 37,182,145`, including infinitely many widths coprime to 6.
For the general cyclotomic product estimate, see Glasby, Lübeck, Niemeyer and Praeger,
Lemma 2.1(f), https://doi.org/10.1017/S1446788715000269 .
The remaining composite widths split into prime powers and widths with several prime factors.
-/

namespace KaprekarScout

-- uses note #691857
-- Thetrial94 formalized the full-order observation from mattalldianhr, note #537923.
/-- The prime cofactor at a Kaprekar split has full decimal multiplicative order. -/
theorem orderOf_ten_eq_of_parameters {m p s k : ℕ} (hp : p.Prime)
    (hm : 0 < m) (hk : 0 < k) (hprod : 10 ^ m = 1 + p * s)
    (hcong : p = 1 + s * k) : orderOf (10 : ZMod p) = m := by
  let : Fact p.Prime := ⟨hp⟩
  have hsp : s < p := by
    have := Nat.le_mul_of_pos_right s hk
    omega
  have hbound : 10 ^ m ≤ p ^ 2 := by
    have := Nat.mul_le_mul_left p (show s + 1 ≤ p by omega)
    have := hp.one_lt
    nlinarith
  have hpow : (10 : ZMod p) ^ m = 1 := by
    have h := congrArg (fun a : ℕ => (a : ZMod p)) hprod
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat,
      ZMod.natCast_self, zero_mul, add_zero] using h
  let d := orderOf (10 : ZMod p)
  have hdpos : 0 < d :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hpow⟩).orderOf_pos
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one hpow
  have hdle : d ≤ m := Nat.le_of_dvd hm hdm
  change d = m
  apply Nat.le_antisymm hdle
  by_contra! hlt
  have htwo : 2 * d ≤ m := by
    obtain ⟨a, ha⟩ := hdm
    have ha2 : 2 ≤ a := by
      by_contra! ha1
      have ha1' : a ≤ 1 := by omega
      have := Nat.mul_le_mul_left d ha1'
      omega
    calc
      2 * d = d * 2 := Nat.mul_comm _ _
      _ ≤ d * a := Nat.mul_le_mul_left d ha2
      _ = m := ha.symm
  have hdten : 10 ≤ 10 ^ d := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hdpos
  have hddiv : p ∣ 10 ^ d - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (show 1 ≤ 10 ^ d by omega), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
      show (10 : ZMod p) ^ d = 1 from pow_orderOf_eq_one _, sub_self]
  have hplt : p < 10 ^ d := by
    have := Nat.le_of_dvd (show 0 < 10 ^ d - 1 by omega) hddiv
    omega
  have hsquare : p ^ 2 < (10 ^ d) ^ 2 := Nat.pow_lt_pow_left hplt (by decide)
  have hpower : (10 ^ d) ^ 2 ≤ 10 ^ m := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end KaprekarScout
namespace KaprekarTotient
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private lemma gp {d : ℕ} (hd : 0 < d) : 0 < (1 - (1/10 : ℝ)^d) := by
  exact sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) hd.ne')

private lemma fp (d : ℕ) : 0 < ((cyclotomic d ℝ).eval 10 / 10^d.totient) := by
  have h := sub_one_pow_totient_le_cyclotomic_eval (q := 10) (by norm_num) d
  exact div_pos (lt_of_lt_of_le (by positivity) h) (by positivity)

private lemma productIdentity (d : ℕ) (hd : 0 < d) :
    ∏ i ∈ d.divisors, ((cyclotomic i ℝ).eval 10 / 10^i.totient) = (1 - (1/10 : ℝ)^d) := by
  have h := congrArg (Polynomial.eval (10:ℝ)) (prod_cyclotomic_eq_X_pow_sub_one hd ℝ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
  simp only [Finset.prod_div_distrib]
  rw [h, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
  rw [div_pow, one_pow]
  field_simp

private lemma prod_lower_generic (A : Finset ℕ) :
    1 - ∑ i ∈ A, (1/10:ℝ)^i ≤ ∏ i ∈ A, (1 - (1/10 : ℝ)^i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hq : 0 ≤ (1 - (1/10 : ℝ)^a) := by
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    have hs : 0 ≤ ∑ i ∈ A, (1/10:ℝ)^i := by positivity
    have h := mul_le_mul_of_nonneg_left ih hq
    nlinarith [mul_nonneg (show 0 ≤ (1/10:ℝ)^a by positivity) hs]

private lemma prod_lower (n : ℕ) : (8/9:ℝ) ≤ ∏ i ∈ n.divisors, (1 - (1/10 : ℝ)^i) := by
  have hsub : n.divisors ⊆ Finset.Ico 1 (n+1) := by
    intro i hi
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hi, Nat.lt_succ_of_le (Nat.divisor_le hi)⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (1/10:ℝ)^i) hsub (by intros; positivity)
  have ht := geom_sum_Ico_le_of_lt_one (x := (1/10:ℝ)) (m := 1) (n := n+1) (by norm_num) (by norm_num)
  have hp := prod_lower_generic n.divisors
  norm_num at ht
  linarith

theorem cyclotomic_decimal_bound {n : ℕ} (hn : 0 < n) :
    (cyclotomic n ℝ).eval 10 ≤ (9/8:ℝ)*10^n.totient := by
  let f (d : ℕ) := (cyclotomic d ℝ).eval 10 / 10^d.totient
  let g (d : ℕ) := 1 - (1/10 : ℝ)^d
  have hm := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero
    (f := f) (g := g) (fun n _ => (fp n).ne') (fun _ h => (gp h).ne')).mp productIdentity n hn
  rw [Nat.prod_divisorsAntidiagonal' (fun a b : ℕ => g b ^ μ a)] at hm
  have bound : f n ≤ (∏ i ∈ n.divisors, g i)⁻¹ := by
    rw [← hm, ← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod
    · intro i hi
      exact zpow_nonneg (gp (Nat.pos_of_mem_divisors hi)).le _
    · intro i hi
      have hi' := gp (Nat.pos_of_mem_divisors hi)
      have hu : g i ≤ 1 := by dsimp [g]; linarith [show 0 ≤ (1/10:ℝ)^i by positivity]
      have hμ := abs_le.mp (abs_moebius_le_one (n:=n/i))
      have hd : μ (n/i) = -1 ∨ μ (n/i) = 0 ∨ μ (n/i) = 1 := by omega
      rcases hd with h|h|h <;> rw [h] <;> simp <;> first
        | exact (one_le_inv₀ hi').mpr hu
        | exact hu.trans ((one_le_inv₀ hi').mpr hu)
  have hb := prod_lower n
  have hle : (∏ i ∈ n.divisors, g i)⁻¹ ≤ (8/9:ℝ)⁻¹ := (inv_le_inv₀ (by linarith) (by norm_num)).mpr hb
  have h := bound.trans hle
  unfold f at h
  exact (div_le_iff₀ (by positivity)).mp (by convert h using 1; norm_num)

end KaprekarTotient

open Polynomial
namespace KaprekarTotient

private theorem eval_int_cast (R : Type*) [CommRing R] (m : ℕ) :
    (((cyclotomic m ℤ).eval 10 : ℤ) : R) = (cyclotomic m R).eval 10 := by
  simpa using
    (eval_map_apply (p := cyclotomic m ℤ) (Int.castRingHom R) (10 : ℤ)).symm

theorem parameter_bounds {m p s k : ℕ} (hp : p.Prime) (hm : 0 < m) (hk : 0 < k)
    (hprod : 10 ^ m = 1 + p * s) (hcong : p = 1 + s * k) :
    8 * p ≤ 9 * 10 ^ m.totient ∧ m ≤ 2 * m.totient := by
  let : Fact p.Prime := ⟨hp⟩
  have horder := KaprekarScout.orderOf_ten_eq_of_parameters hp hm hk hprod hcong
  have hroot := IsPrimitiveRoot.isRoot_cyclotomic hm (IsPrimitiveRoot.iff_orderOf.mpr horder)
  change (cyclotomic m (ZMod p)).eval 10 = 0 at hroot
  have hdiv : (p : ℤ) ∣ (cyclotomic m ℤ).eval 10 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((eval_int_cast (ZMod p) m).trans hroot)
  have hpos : 0 < (cyclotomic m ℝ).eval 10 := lt_of_lt_of_le (by positivity)
    (sub_one_pow_totient_le_cyclotomic_eval (q := (10 : ℝ)) (by norm_num) m)
  rw [← eval_int_cast ℝ m] at hpos
  have hpos' : 0 < (cyclotomic m ℤ).eval 10 := by exact_mod_cast hpos
  have hpval : (p : ℝ) ≤ (cyclotomic m ℝ).eval 10 := by
    rw [← eval_int_cast ℝ m]
    exact_mod_cast Int.le_of_dvd hpos' hdiv
  have hreal := hpval.trans (cyclotomic_decimal_bound hm)
  have hbR : (8 : ℝ) * p ≤ 9 * 10 ^ m.totient := by linarith
  have hb : 8 * p ≤ 9 * 10 ^ m.totient := by exact_mod_cast hbR
  refine ⟨hb, ?_⟩
  have hsp : s < p := by
    have := Nat.le_mul_of_pos_right s hk
    omega
  have hbound : 10 ^ m ≤ p ^ 2 := by
    have := Nat.mul_le_mul_left p (show s + 1 ≤ p by omega)
    have := hp.one_lt
    nlinarith
  by_contra! h
  have hpow : (10 : ℕ) ^ (2 * m.totient + 1) ≤ 10 ^ m :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ, show 2*m.totient=m.totient*2 by omega, pow_mul] at hpow
  have hsquare := Nat.pow_le_pow_left hb 2
  have hh : 0 < (10 : ℕ) ^ m.totient := by positivity
  nlinarith [sq_pos_of_pos hh]

end KaprekarTotient

namespace KaprekarWidths

private theorem totient_prime_product_le (p m : ℕ) (hp : p.Prime) :
    (p*m).totient ≤ p*m.totient := by
  by_cases h : p ∣ m
  · exact (Nat.totient_mul_of_prime_of_dvd hp h).le
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem totient_multiple_bound (d k : ℕ) : (k*d).totient ≤ k*d.totient := by
  induction k using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p k hp ih =>
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact (totient_prime_product_le p (k*d) hp).trans (Nat.mul_le_mul_left p ih)

private theorem example_totient : Nat.totient 37182145 = 18247680 := by
  change Nat.totient (5*(7*(11*(13*(17*(19*23)))))) = 18247680
  repeat' rw [Nat.totient_mul (by decide : Nat.Coprime _ _)]
  norm_num [Nat.totient_prime]

theorem excluded_multiples {m : ℕ} (hm : 0 < m) (hd : 37182145 ∣ m) :
    2*m.totient < m := by
  obtain ⟨k,hk⟩ := hd
  have h := totient_multiple_bound 37182145 k
  rw [Nat.mul_comm k 37182145, ← hk, example_totient] at h
  omega

end KaprekarWidths

namespace OMA.R_oeis_a350755_R1_H2_R1

/-- Exclude the remaining composite prime-power widths. -/
def H1 : Prop := ∀ m p s k : ℕ, 1 < m → ¬m.Prime → IsPrimePow m → ¬2 ∣ m → ¬3 ∣ m →
    p.Prime → 9 ∣ s → 9 < s → 0 < k → 10^m = 1 + p*s → p = 1 + s*k →
    8*p ≤ 9*10^m.totient → m ≤ 2*m.totient → ¬37182145 ∣ m → False

/-- Exclude the remaining widths divisible by several distinct primes. -/
def H2 : Prop := ∀ m p s k : ℕ, 1 < m → ¬m.Prime → ¬IsPrimePow m → ¬2 ∣ m → ¬3 ∣ m →
    p.Prime → 9 ∣ s → 9 < s → 0 < k → 10^m = 1 + p*s → p = 1 + s*k →
    8*p ≤ 9*10^m.totient → m ≤ 2*m.totient → ¬37182145 ∣ m → False

theorem main : H1 → H2 → OMA.R_oeis_a350755_R1.H2 := by
  intro first second m p s k hm hc h2 h3 hp h9 hs hk he hcong
  have hm_pos : 0 < m := Nat.zero_lt_of_lt hm
  obtain ⟨hp_bound, hm_bound⟩ := KaprekarTotient.parameter_bounds hp hm_pos hk he hcong
  have excluded : ¬37182145 ∣ m := fun hd =>
    (not_lt_of_ge hm_bound) (KaprekarWidths.excluded_multiples hm_pos hd)
  by_cases h : IsPrimePow m
  · exact first m p s k hm hc h h2 h3 hp h9 hs hk he hcong hp_bound hm_bound excluded
  · exact second m p s k hm hc h h2 h3 hp h9 hs hk he hcong hp_bound hm_bound excluded

end OMA.R_oeis_a350755_R1_H2_R1

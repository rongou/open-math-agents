import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2
import Mathlib

-- Compare the Euler products of zeta and the character modulo four at 601/600.
-- The factors at primes congruent to 3 modulo 4 bound their reciprocal sum.
-- Keeping the factor at 2 gives enough margin for the finite cutoff.
namespace GiugaReciprocal

theorem sum_zeta_bound : (∑' n : ℕ, 1 / (n : ℝ) ^ (601/600 : ℝ)) ≤ 601 := by
  let s : ℝ := -(601 / 600 : ℝ)
  let f : ℝ → ℝ := fun x => x ^ s
  have hs : s < -1 := by norm_num [s]
  have h1 : (0 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
  have ha : AntitoneOn f (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le h1 hx) hxy (by linarith)
  have hi : MeasureTheory.IntegrableOn f (Set.Ioi ((1 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hs h1
  have hn : ∀ x ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ f x :=
    fun _ hx => Real.rpow_nonneg (le_trans h1.le (Set.mem_Ioi.mp hx).le) _
  have ht := AntitoneOn.tsum_comp_add_le_integral 1 ha hi hn
  change (∑' n : ℕ, f ↑(n + 2)) ≤ ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ s at ht
  rw [integral_Ioi_rpow_of_lt hs h1, Nat.cast_one, Real.one_rpow] at ht
  have hinit : (∑ n ∈ Finset.range 2, f (n : ℝ)) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one]
    change (0 : ℝ) ^ s + 1 ^ s = 1
    rw [Real.zero_rpow (by linarith : s ≠ 0), Real.one_rpow, zero_add]
  calc
    _ = ∑' n : ℕ, f (n : ℝ) := by
      apply tsum_congr
      intro n
      dsimp [f, s]
      rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    _ ≤ 601 := by
      rw [← (ha.summable_of_integrableOn_Ioi hi hn).sum_add_tsum_nat_add 2, hinit]
      exact (add_le_add (le_refl (1 : ℝ)) ht).trans (by norm_num [s])

theorem prime_recip_lower (p : ℕ) (hp : p.Prime) (h : p ≤ 10^42) :
    (5/6 : ℝ) * (1 / (p : ℝ)) ≤ 1 / (p : ℝ) ^ (601/600 : ℝ) := by
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hr : (p : ℝ) ^ (1/600 : ℝ) ≤ (6/5 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 600) (by decide) (by norm_num)
    rw [← Real.rpow_mul_natCast hpos.le,
      show (1/600 : ℝ) * (↑(600 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    calc
      (p : ℝ) ≤ 10^42 := by exact_mod_cast h
      _ ≤ (6 : ℝ)^60 := by norm_num
      _ ≤ ((6/5 : ℝ)^10)^60 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (6/5 : ℝ)^600 := by rw [← pow_mul]
  calc
    (5/6 : ℝ) * (1 / (p : ℝ)) = 1 / ((p : ℝ) * (6/5)) := by
      field_simp
    _ ≤ 1 / (p : ℝ) ^ (601/600 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [show (601/600 : ℝ) = 1 + 1/600 by norm_num,
        Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left hr hpos.le

theorem two_recip_lower : (2/5 : ℝ) ≤ 1 / (2 : ℝ) ^ (601/600 : ℝ) := by
  have h := prime_recip_lower 2 Nat.prime_two (by decide)
  rw [Nat.cast_ofNat] at h
  exact le_trans (by norm_num) h

theorem log_factor_lb (a : ℝ) (ha : 0 ≤ a) (hb : a < 1) :
    2*a ≤ Real.log ((1+a)/(1-a)) := by
  have h := Real.sum_range_le_log_div ha hb 1
  norm_num [Finset.sum_range_one] at h
  linarith only [h]

theorem log_ratio_ub : Real.log (902 : ℝ) < 7 := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 902)).mpr
  calc
    (902 : ℝ) < (27/10 : ℝ)^7 := by norm_num
    _ ≤ (Real.exp 1)^7 := by
      have h : (27/10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      gcongr
    _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num

open Filter

theorem chi_sum_lower : (2/3 : ℝ) ≤ ∑' n : ℕ,
    ((ZMod.χ₄ n : ℤ) : ℝ) / (n : ℝ) ^ (601/600 : ℝ) := by
  let s : ℝ := 601/600
  let f : ℕ → ℝ := fun n => ((ZMod.χ₄ n : ℤ) : ℝ) / (n : ℝ) ^ s
  have hs : 1 < s := by norm_num [s]
  have hf : Summable f := by
    refine (Real.summable_one_div_nat_rpow.mpr hs).of_norm_bounded fun n => ?_
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg n) s)
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num
  let S := fun n : ℕ => ∑ k ∈ Finset.range (4*n), f k
  have step (n : ℕ) : S (n+1) = S n + 1 / ((4*n+1 : ℕ) : ℝ)^s -
      1 / ((4*n+3 : ℕ) : ℝ)^s := by
    have h0 : f (4*n) = 0 := by
      dsimp only [f]
      rw [ZMod.χ₄_nat_eq_if_mod_four, if_pos (by omega : 4*n%2 = 0)]
      simp
    have h1 : ZMod.χ₄ (4*n+1 : ℕ) = 1 := ZMod.χ₄_nat_one_mod_four (by omega)
    have h2 : f (4*n+2) = 0 := by
      dsimp only [f]
      rw [ZMod.χ₄_nat_eq_if_mod_four, if_pos (by omega : (4*n+2)%2 = 0)]
      simp
    have h3 : ZMod.χ₄ (4*n+3 : ℕ) = -1 := ZMod.χ₄_nat_three_mod_four (by omega)
    dsimp only [S]
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, h0, h2]
    simp only [f, h1, h3, Int.cast_one, Int.cast_neg, add_zero, neg_div, sub_eq_add_neg]
  have bound (n : ℕ) : 2/3 ≤ S (n+1) := by
    induction n with
    | zero =>
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3)
        (Real.self_le_rpow_of_one_le (by norm_num : (1:ℝ) ≤ 3) hs.le)
      rw [step 0, show S 0 = 0 by simp [S]]
      simp only [Nat.mul_zero, Nat.cast_one, Nat.cast_ofNat,
        Real.one_rpow, div_one, zero_add]
      linarith
    | succ n ih =>
      rw [step (n+1)]
      have h := one_div_le_one_div_of_le
        (by positivity : 0 < ((4*(n+1)+1 : ℕ) : ℝ)^s)
        (Real.rpow_le_rpow (by positivity)
          (Nat.cast_le.mpr (by omega : 4*(n+1)+1 ≤ 4*(n+1)+3)) (by linarith : 0 ≤ s))
      linarith
  have ht : Tendsto (fun n : ℕ => 4*(n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 4*(n+1); omega) tendsto_id
  exact ge_of_tendsto' (hf.hasSum.tendsto_sum_nat.comp ht) bound

open Filter Finset
open scoped Topology

noncomputable def zWeight : ℕ →*₀ ℝ where
  toFun n := 1 / (n : ℝ) ^ (601/600 : ℝ)
  map_zero' := by norm_num [Real.zero_rpow]
  map_one' := by simp
  map_mul' a b := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    simp [mul_comm]

noncomputable def cWeight : ℕ →*₀ ℝ where
  toFun n := ((ZMod.χ₄ n : ℤ) : ℝ) / (n : ℝ) ^ (601/600 : ℝ)
  map_zero' := by norm_num
  map_one' := by simp
  map_mul' a b := by
    rw [Nat.cast_mul, Nat.cast_mul, map_mul, Int.cast_mul,
      Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]

noncomputable def quotientTerm (p : ℕ) := (1 - cWeight p) / (1 - zWeight p)

theorem z_summable : Summable (fun n : ℕ => ‖zWeight n‖) := by
  exact (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 601/600)).norm

theorem c_summable : Summable (fun n : ℕ => ‖cWeight n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) z_summable
  change ‖((ZMod.χ₄ n : ℤ) : ℝ) / (n : ℝ) ^ (601/600 : ℝ)‖ ≤
    ‖1 / (n : ℝ) ^ (601/600 : ℝ)‖
  rw [norm_div, norm_div, norm_one, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

theorem quotient_limit (hc : (2/3 : ℝ) ≤ ∑' n, cWeight n) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, quotientTerm p)
      atTop (𝓝 ((∑' n, zWeight n) / (∑' n, cWeight n))) := by
  have hz := EulerProduct.eulerProduct_completely_multiplicative (f := zWeight) z_summable
  have hg := EulerProduct.eulerProduct_completely_multiplicative (f := cWeight) c_summable
  have H := hz.div hg (by linarith)
  refine H.congr' ?_
  filter_upwards with n
  simp only [Pi.div_apply, quotientTerm, prod_div_distrib, prod_inv_distrib, inv_div_inv]

theorem weight_lt {p : ℕ} (hp : p.Prime) : zWeight p < 1 := by
  change 1 / (p:ℝ) ^ (601/600:ℝ) < 1
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hr : 1 < (p:ℝ) ^ (601/600:ℝ) := Real.one_lt_rpow h (by norm_num)
  exact (div_lt_one (zero_lt_one.trans hr)).mpr hr

theorem factor_one {p : ℕ} (hp : p.Prime) : 1 ≤ quotientTerm p := by
  rw [quotientTerm, le_div_iff₀ (sub_pos.mpr (weight_lt hp)), one_mul]
  apply sub_le_sub_left
  change ((ZMod.χ₄ p : ℤ) : ℝ) / (p : ℝ) ^ (601/600 : ℝ) ≤ 1 / (p : ℝ) ^ (601/600 : ℝ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

open Filter Finset

theorem factor_two : (2/5 : ℝ) ≤ Real.log (quotientTerm 2) := by
  have hc : cWeight 2 = 0 := by
    change ((ZMod.χ₄ (2:ℕ) : ℤ) : ℝ) / ((2:ℕ):ℝ) ^ (601/600 : ℝ) = 0
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    norm_num
  have hz : (2/5 : ℝ) ≤ zWeight 2 := by
    change (2/5 : ℝ) ≤ 1 / ((2:ℕ):ℝ) ^ (601/600 : ℝ)
    simpa using two_recip_lower
  rw [quotientTerm,hc,sub_zero,one_div,Real.log_inv]
  linarith only [hz, Real.log_le_sub_one_of_pos (sub_pos.mpr (weight_lt Nat.prime_two))]

theorem factor_lower (p : ℕ) (hp : p.Prime) (hm : p % 8 = 7) (hs : p ≤ 10^42) :
    (5/3:ℝ) * (1 / (p:ℝ)) ≤ Real.log (quotientTerm p) := by
  have hc : cWeight p = -zWeight p := by
    change ((ZMod.χ₄ p : ℤ) : ℝ) / (p:ℝ) ^ (601/600 : ℝ) = -(1 / (p:ℝ) ^ (601/600 : ℝ))
    rw [ZMod.χ₄_nat_eq_if_mod_four,if_neg (by omega),if_neg (by omega)]
    simp [neg_div]
  have hz : (5/6:ℝ) * (1 / (p:ℝ)) ≤ zWeight p := prime_recip_lower p hp hs
  have hpos : 0 ≤ zWeight p := le_trans (by positivity) hz
  rw [quotientTerm,hc,sub_neg_eq_add]
  linarith only [hz,log_factor_lb (zWeight p) hpos (weight_lt hp)]

theorem sum_m7 (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p % 8 = 7 ∧ p ≤ 10^42) :
    (∑ p ∈ s, (1:ℚ)/p) < 4 := by
  have hc : (2/3 : ℝ) ≤ ∑' n, cWeight n := chi_sum_lower
  have hz : (∑' n, zWeight n) ≤ 601 := sum_zeta_bound
  have hh : ∀ p ∈ insert 2 s, Nat.Prime p ∧ p ≤ 10^42 := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact ⟨Nat.prime_two, by decide⟩
    · exact ⟨(h p hp).1,(h p hp).2.2⟩
  have hpos : ∀ p ∈ insert 2 s, 0 < quotientTerm p :=
    fun p hp => lt_of_lt_of_le zero_lt_one (factor_one (hh p hp).1)
  have upper : (∏ p ∈ insert 2 s, quotientTerm p) ≤ (∑' n, zWeight n) / (∑' n, cWeight n) := by
    refine ge_of_tendsto (quotient_limit hc) ?_
    filter_upwards [eventually_ge_atTop (10^42+1 : ℕ)] with N hN
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact Nat.mem_primesBelow.mpr ⟨lt_of_le_of_lt (hh p hp).2 hN,(hh p hp).1⟩
    · exact fun p hp => (hpos p hp).le
    · exact fun p hp _ => factor_one (Nat.mem_primesBelow.mp hp).2
  have hratio : (∑' n, zWeight n) / (∑' n, cWeight n) ≤ 902 := by
    apply (div_le_iff₀ (by linarith only [hc] : 0 < ∑' n, cWeight n)).mpr
    linarith only [hc,hz]
  have hlog := lt_of_le_of_lt (Real.log_le_log (prod_pos hpos) (upper.trans hratio)) log_ratio_ub
  have hnot : 2 ∉ s := by intro ht; have := (h 2 ht).2.1; omega
  rw [Real.log_prod (fun p hp => (hpos p hp).ne'),sum_insert hnot] at hlog
  have hsum : (5/3:ℝ) * (∑ p ∈ s, (1:ℝ)/p) ≤ ∑ p ∈ s, Real.log (quotientTerm p) := by
    rw [mul_sum]
    exact sum_le_sum fun p hp => factor_lower p (h p hp).1 (h p hp).2.1 (h p hp).2.2
  have hu : (∑ p ∈ s, (1:ℝ)/p) < 4 := by linarith only [hlog,hsum,factor_two]
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  exact hu

end GiugaReciprocal

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2.H3 := by
  exact GiugaReciprocal.sum_m7

import OMAReductions.R_erdos_222_R1

open Filter Asymptotics MeasureTheory Set Finset
open scoped Topology ComplexConjugate

namespace Erdos222Proof

open OMA.S_erdos_222

/-! ## Section 1: Basic properties, Bambah-Chowla upper bound, and Erdos corollary -/

private lemma isSumTwoSquares_iff (n : ℕ) :
    IsSumTwoSquares n ↔ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 := by
  unfold IsSumTwoSquares
  constructor
  · rintro ⟨x, y, h⟩; exact ⟨x, y, h.symm⟩
  · rintro ⟨x, y, h⟩; exact ⟨x, y, h.symm⟩

private lemma isSumTwoSquares_sq (m : ℕ) : IsSumTwoSquares (m ^ 2) :=
  ⟨m, 0, by ring⟩

private lemma infinite_isSumTwoSquares : {n : ℕ | IsSumTwoSquares n}.Infinite := by
  have hsub : Set.range (fun m : ℕ => m ^ 2) ⊆ {n : ℕ | IsSumTwoSquares n} := by
    rintro _ ⟨m, rfl⟩; exact isSumTwoSquares_sq m
  have hinf : (Set.range (fun m : ℕ => m ^ 2)).Infinite :=
    Set.infinite_range_of_injective (Nat.pow_left_injective (by norm_num : 2 ≠ 0))
  exact hinf.mono hsub

private lemma a_strictMono : StrictMono a :=
  Nat.nth_strictMono infinite_isSumTwoSquares

private lemma a_mem (k : ℕ) : IsSumTwoSquares (a k) :=
  Nat.nth_mem_of_infinite infinite_isSumTwoSquares k

private lemma a_zero : a 0 = 0 := by
  classical
  have h0 : IsSumTwoSquares 0 := ⟨0, 0, by norm_num⟩
  have hle : a 0 ≤ 0 := by
    have hcount : Nat.nth IsSumTwoSquares (Nat.count IsSumTwoSquares 0) = 0 := Nat.nth_count h0
    rw [Nat.count_zero] at hcount
    exact le_of_eq hcount
  omega

private lemma le_a (k : ℕ) : k ≤ a k :=
  a_strictMono.id_le k

private lemma a_le_sq (s : ℕ) : a s ≤ s ^ 2 := by
  classical
  have hcount_ge : s ≤ Nat.count IsSumTwoSquares (s ^ 2) := by
    have hsub : (Finset.range s).image (fun i => i ^ 2) ⊆
        (Finset.range (s ^ 2)).filter IsSumTwoSquares := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pow_lt_pow_left hi (by norm_num)), isSumTwoSquares_sq i⟩
    have hinj : Set.InjOn (fun i : ℕ => i ^ 2) (Finset.range s : Set ℕ) :=
      fun x _ y _ h => Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
    rw [Nat.count_eq_card_filter_range]
    calc s = (Finset.range s).card := (Finset.card_range s).symm
      _ = ((Finset.range s).image (fun i => i ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range (s ^ 2)).filter IsSumTwoSquares).card := Finset.card_le_card hsub
  have h := a_strictMono.monotone hcount_ge
  change a s ≤ Nat.nth IsSumTwoSquares (Nat.count IsSumTwoSquares (s ^ 2)) at h
  rwa [Nat.nth_count (isSumTwoSquares_sq s)] at h

private lemma a_le_of_lt_and_mem {k m : ℕ} (hkm : a k < m) (hm : IsSumTwoSquares m) :
    a (k + 1) ≤ m := by
  classical
  have hc : a (Nat.count IsSumTwoSquares m) = m := Nat.nth_count hm
  have hlt : k < Nat.count IsSumTwoSquares m := by
    by_contra hle
    push Not at hle
    have := a_strictMono.monotone hle
    rw [hc] at this
    omega
  have := a_strictMono.monotone (Nat.succ_le_of_lt hlt)
  rwa [hc] at this

private lemma exists_a_le_and_lt_succ (y : ℕ) : ∃ k : ℕ, a k ≤ y ∧ y < a (k + 1) := by
  let S : Finset ℕ := (Finset.range (y + 1)).filter (fun k => a k ≤ y)
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ y, by rw [a_zero]; exact Nat.zero_le y⟩
  have hS : S.Nonempty := ⟨0, h0⟩
  let k := S.max' hS
  have hk_mem : k ∈ S := Finset.max'_mem S hS
  have hk_le : a k ≤ y := (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, hk_le, ?_⟩
  by_contra hle
  push Not at hle
  have hk1_mem : k + 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (le_trans (le_a (k + 1)) hle), hle⟩
  have := Finset.le_max' S (k + 1) hk1_mem
  omega

private lemma not_isSumTwoSquares_of_odd_padicValNat {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hp3 : p % 4 = 3) (hodd : Odd (padicValNat p n)) : ¬ IsSumTwoSquares n := by
  rw [isSumTwoSquares_iff, Nat.eq_sq_add_sq_iff]
  intro h
  have hmem : p ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hn⟩
    have hpos : 1 ≤ padicValNat p n := by
      rcases hodd with ⟨t, ht⟩; omega
    have : Fact p.Prime := ⟨hp⟩
    simpa using (padicValNat_dvd_iff_le hn).mpr hpos
  have heven := h p hmem hp3
  exact (Nat.not_even_iff_odd.mpr hodd) heven

private lemma exists_prime_three_mod_four_odd_val {n : ℕ} (hn3 : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n ∧ Odd (padicValNat p n) := by
  have hn0 : n ≠ 0 := by omega
  have hnot : ¬ IsSumTwoSquares n := by
    rintro ⟨x, y, hxy⟩
    have hx : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
      have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
    have hy : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
      have : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [sq, Nat.mul_mod, h]
    have hsum : (x ^ 2 + y ^ 2) % 4 = (x ^ 2 % 4 + y ^ 2 % 4) % 4 := Nat.add_mod _ _ _
    rw [hxy] at hsum
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega
  rw [isSumTwoSquares_iff, Nat.eq_sq_add_sq_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨p, hpmem, hp3, hneven⟩
  have ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp hpmem
  exact ⟨p, hp, hp3, hdvd, Nat.not_even_iff_odd.mp hneven⟩

private lemma not_isSumTwoSquares_of_two_pow_mul {m a_exp : ℕ} (hm : m % 4 = 3) :
    ¬ IsSumTwoSquares (2 ^ a_exp * m) := by
  obtain ⟨p, hp, hp3, hdvd, hodd⟩ := exists_prime_three_mod_four_odd_val hm
  have hm0 : m ≠ 0 := by omega
  have h20 : 2 ^ a_exp ≠ 0 := pow_ne_zero a_exp (by norm_num)
  have hcop : p.Coprime (2 ^ a_exp) := by
    apply Nat.Coprime.pow_right
    have hp_ne2 : p ≠ 2 := by omega
    exact (hp.coprime_iff_not_dvd).mpr (fun h => hp_ne2 (Nat.Prime.eq_two_or_odd hp |>.resolve_right (by
      have := Nat.le_of_dvd (by norm_num) h; omega)))
  have hval : padicValNat p (2 ^ a_exp * m) = padicValNat p m := by
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValNat.mul h20 hm0, padicValNat.eq_zero_of_not_dvd (fun h => by
      have := Nat.dvd_gcd (dvd_refl p) h
      rw [hcop.gcd_eq_one] at this
      exact hp.ne_one (Nat.dvd_one.mp this)), zero_add]
  exact not_isSumTwoSquares_of_odd_padicValNat (mul_ne_zero h20 hm0) hp hp3 (hval ▸ hodd)

/-- Bambah-Chowla upper bound: `gap k = O(a k ^ (1 / 4))`. -/
private lemma bambah_chowla :
    (fun k : ℕ => (gap k : ℝ)) =O[atTop] (fun k : ℕ => (a k : ℝ) ^ ((1 : ℝ) / 4)) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hak1 : 1 ≤ a k := le_trans hk (le_a k)
  have hak_pos : (0 : ℝ) < a k := by exact_mod_cast hak1
  let n := a k
  let x := Nat.sqrt n
  let r := n - x ^ 2
  let y := Nat.sqrt r + 1
  have hx2_le : x ^ 2 ≤ n := Nat.sqrt_le' n
  have hn_lt : n < (x + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hr_le : r ≤ 2 * x := by
    have hle : n ≤ x ^ 2 + 2 * x := by nlinarith
    dsimp [r]; omega
  have hr_lt_y2 : r < y ^ 2 := Nat.lt_succ_sqrt' r
  have hgt : n < x ^ 2 + y ^ 2 := by
    dsimp [r] at hr_lt_y2; omega
  have hnext : a (k + 1) ≤ x ^ 2 + y ^ 2 :=
    a_le_of_lt_and_mem hgt ⟨x, y, rfl⟩
  have hgap_nat : gap k ≤ 2 * Nat.sqrt r + 1 := by
    have h1 : gap k ≤ x ^ 2 + y ^ 2 - n := by
      unfold gap; omega
    have h2 : Nat.sqrt r ^ 2 ≤ r := Nat.sqrt_le' r
    have h3 : x ^ 2 + y ^ 2 - n = y ^ 2 - r := by
      dsimp [r]; omega
    have h4 : y ^ 2 = Nat.sqrt r ^ 2 + 2 * Nat.sqrt r + 1 := by
      dsimp [y]; ring
    omega
  have hx_real : (x : ℝ) ≤ (a k : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (x : ℝ) ^ 2 ≤ (a k : ℝ) := by exact_mod_cast hx2_le
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hsq
  have hy_real : (Nat.sqrt r : ℝ) ≤ (2 * (a k : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) := by
    have hsq : (Nat.sqrt r : ℝ) ^ 2 ≤ 2 * (a k : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 : (Nat.sqrt r : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast Nat.sqrt_le' r
      have h2 : (r : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast hr_le
      linarith
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hsq
  have hpow4 : (2 * (a k : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) =
      (2 : ℝ) ^ ((1 : ℝ) / 2) * (a k : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hak_pos)]
    norm_num
  have h1_le_pow4 : (1 : ℝ) ≤ (a k : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hak1) (by positivity)
  have hsqrt2_lt : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (3 : ℝ) / 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hgap_real : (gap k : ℝ) ≤ 2 * (Nat.sqrt r : ℝ) + 1 := by exact_mod_cast hgap_nat
  rw [hpow4] at hy_real
  nlinarith

/-- Erdos lower bound follows immediately from the DEKKM22 `0.868` bound. -/
private lemma erdos_of_dekkm
    (hdekkm : ∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, (0.868 - ε) * Real.log (a k) ≤ (gap k : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ k : ℕ in atTop,
      c * Real.log (a k) / Real.sqrt (Real.log (Real.log (a k))) ≤ (gap k : ℝ) := by
  refine ⟨(1 : ℝ) / 2, by norm_num, ?_⟩
  have hfreq := hdekkm 0.368 (by norm_num)
  have hev : ∀ᶠ k : ℕ in atTop, 21 ≤ k := eventually_ge_atTop 21
  refine (hfreq.and_eventually hev).mono ?_
  rintro k ⟨hgap, hk21⟩
  have hak21 : (21 : ℝ) ≤ (a k : ℝ) := by
    have : 21 ≤ a k := le_trans hk21 (le_a k)
    exact_mod_cast this
  have he_lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he3_lt : Real.exp 3 < 21 := by
    have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    nlinarith [sq_nonneg (Real.exp 1)]
  have hlog_gt : Real.exp 1 < Real.log (a k) := by
    have h1 : Real.exp (Real.exp 1) < (a k : ℝ) :=
      lt_of_lt_of_le (lt_trans (Real.exp_lt_exp.mpr (by linarith)) he3_lt) hak21
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr h1
  have hloglog_gt : 1 < Real.log (Real.log (a k)) := by
    have h1 : Real.exp 1 < Real.log (a k) := hlog_gt
    exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos 1) hlog_gt)).mpr h1
  have hsqrt_ge : 1 ≤ Real.sqrt (Real.log (Real.log (a k))) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hlog_nn : 0 ≤ Real.log (a k) := le_of_lt (lt_trans (Real.exp_pos 1) hlog_gt)
  have hdiv_le : (1 / 2 : ℝ) * Real.log (a k) / Real.sqrt (Real.log (Real.log (a k))) ≤
      (1 / 2 : ℝ) * Real.log (a k) :=
    div_le_self (by positivity) hsqrt_ge
  linarith

/-! ## Section 2: Elementary Fejer-Kernel Wiener-Ikehara PNT-in-AP Upper Bound -/

private noncomputable def cAP (q : ℕ) : ℝ := (q.totient : ℝ)⁻¹

private noncomputable def psiSumAP {q : ℕ} [NeZero q] (a : ZMod q) (u : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n

private noncomputable def psiAP {q : ℕ} [NeZero q] (a : ZMod q) (u : ℝ) : ℝ :=
  Real.exp (-u) * psiSumAP a u

private lemma psiSumAP_nonneg {q : ℕ} [NeZero q] (a : ZMod q) (u : ℝ) : 0 ≤ psiSumAP a u :=
  Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt.residueClass_nonneg a n

private lemma psiSumAP_mono {q : ℕ} [NeZero q] (a : ZMod q) : Monotone (psiSumAP a) := by
  intro u v huv
  unfold psiSumAP
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.floor_mono (Real.exp_le_exp.mpr huv))⟩
  · intro n _ _
    exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n

private lemma psiAP_nonneg {q : ℕ} [NeZero q] (a : ZMod q) (u : ℝ) : 0 ≤ psiAP a u :=
  mul_nonneg (le_of_lt (Real.exp_pos _)) (psiSumAP_nonneg a u)

private lemma psiSumAP_le_psi {q : ℕ} [NeZero q] (a : ZMod q) (u : ℝ) :
    psiSumAP a u ≤ Chebyshev.psi (Real.exp u) := by
  unfold psiSumAP Chebyshev.psi
  have hsub : Finset.Icc 1 ⌊Real.exp u⌋₊ = Finset.Ioc 0 ⌊Real.exp u⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hsub]
  exact Finset.sum_le_sum fun n _ => ArithmeticFunction.vonMangoldt.residueClass_le a n

private lemma psiAP_le {q : ℕ} [NeZero q] (a : ZMod q) (u : ℝ) :
    psiAP a u ≤ Real.log 4 + 4 := by
  unfold psiAP
  have h1 : psiSumAP a u ≤ (Real.log 4 + 4) * Real.exp u :=
    le_trans (psiSumAP_le_psi a u) (Chebyshev.psi_le_const_mul_self (Real.exp_nonneg u))
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-u)))
  calc Real.exp (-u) * psiSumAP a u
      ≤ Real.exp (-u) * ((Real.log 4 + 4) * Real.exp u) := h2
    _ = (Real.log 4 + 4) * (Real.exp (-u) * Real.exp u) := by ring
    _ = Real.log 4 + 4 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma measurable_psiAP {q : ℕ} [NeZero q] (a : ZMod q) : Measurable (psiAP a) :=
  (Real.continuous_exp.comp continuous_neg).measurable.mul (psiSumAP_mono a).measurable

private lemma psiAP_decay_lower {q : ℕ} [NeZero q] (a : ZMod q) {y u : ℝ} (hyu : y ≤ u) :
    Real.exp (-(u - y)) * psiAP a y ≤ psiAP a u := by
  unfold psiAP
  have hmono : psiSumAP a y ≤ psiSumAP a u := psiSumAP_mono a hyu
  have hexp : Real.exp (-(u - y)) * Real.exp (-y) = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(u - y)) * (Real.exp (-y) * psiSumAP a y)
      = Real.exp (-u) * psiSumAP a y := by rw [← mul_assoc, hexp]
    _ ≤ Real.exp (-u) * psiSumAP a u := mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos _))

private lemma laplace_psiAP {q : ℕ} [NeZero q] (a : ZMod q) {s : ℂ} (hs : 1 < s.re) :
    ∫ u in Set.Ioi (0 : ℝ), ((psiAP a u : ℝ) : ℂ) * Complex.exp (-(s - 1) * (u : ℂ)) =
      LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) s / s := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hneg_re : (-s).re < 0 := by simp; linarith
  let F : ℕ → ℝ → ℂ := fun n u =>
    if n = 0 then 0 else
      Set.indicator (Set.Ici (Real.log (n : ℝ)))
        (fun x : ℝ => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ) *
          Complex.exp (-s * (x : ℂ))) u
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    by_cases hn : n = 0
    · simp only [F, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [F, hn, ↓reduceIte]
      have h1 : IntegrableOn (fun x : ℝ => Complex.exp (-s * (x : ℂ))) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_complex_Ioi hneg_re 0
      exact (h1.const_mul _).indicator measurableSet_Ici
  have hF_eval : ∀ n : ℕ, ∫ u in Set.Ioi (0 : ℝ), F n u =
      LSeries.term (fun m => (ArithmeticFunction.vonMangoldt.residueClass a m : ℂ)) s n / s := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn, LSeries.term]
    · simp only [F, hn, ↓reduceIte]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      rw [MeasureTheory.integral_indicator measurableSet_Ici, MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
      have hinter : (Set.Ici (Real.log (n : ℝ)) ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume]
          Set.Ioi (Real.log (n : ℝ)) := by
        let A : Set ℝ := Set.Ici (Real.log (n : ℝ))
        let B : Set ℝ := Set.Ioi (0 : ℝ)
        let C : Set ℝ := Set.Ioi (Real.log (n : ℝ))
        have h1 : C ⊆ A ∩ B := fun x hx => ⟨Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)), Set.mem_Ioi.mpr (lt_of_le_of_lt hlog_nn (Set.mem_Ioi.mp hx))⟩
        change (A ∩ B : Set ℝ) =ᵐ[volume] C
        refine MeasureTheory.ae_eq_set.mpr ⟨?_, by rw [Set.sdiff_eq_empty.mpr h1]; simp⟩
        have hsub : (A ∩ B) \ C ⊆ {Real.log (n : ℝ)} := by
          intro x ⟨⟨hx1, _⟩, hx2⟩
          simp only [C, Set.mem_Ioi, not_lt] at hx2
          exact Set.mem_singleton_iff.mpr (le_antisymm hx2 hx1)
        exact measure_mono_null hsub (measure_singleton _)
      rw [MeasureTheory.Measure.restrict_congr_set hinter, MeasureTheory.integral_const_mul,
        integral_exp_mul_complex_Ioi hneg_re (Real.log (n : ℝ))]
      simp only [LSeries.term, hn, ↓reduceIte]
      have hcpow : Complex.exp (-s * ((Real.log (n : ℝ) : ℝ) : ℂ)) = ((n : ℂ) ^ s)⁻¹ := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hlogC : ((Real.log (n : ℝ) : ℝ) : ℂ) = Complex.log (n : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (le_of_lt hn_pos)]
        rw [hlogC, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.exp_neg]
        congr 1; ring
      rw [hcpow]
      field_simp [hs0]
  have hF_norm : ∀ n : ℕ, ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖ =
      ‖LSeries.term (fun m => (ArithmeticFunction.vonMangoldt.residueClass a m : ℂ)) s n‖ / s.re := by
    intro n
    by_cases hn : n = 0
    · simp [F, hn, LSeries.term]
    · simp only [F, hn, ↓reduceIte]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      have hnorm_eq : (fun u : ℝ => ‖Set.indicator (Set.Ici (Real.log (n : ℝ)))
          (fun x : ℝ => (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ) *
            Complex.exp (-s * (x : ℂ))) u‖) =
          Set.indicator (Set.Ici (Real.log (n : ℝ)))
            (fun x : ℝ => ArithmeticFunction.vonMangoldt.residueClass a n * Real.exp (-s.re * x)) := by
        ext u
        by_cases hu : u ∈ Set.Ici (Real.log (n : ℝ))
        · simp only [Set.indicator_of_mem hu, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n),
            Complex.norm_exp]
          congr 2; simp
        · simp [hu]
      rw [hnorm_eq, MeasureTheory.integral_indicator measurableSet_Ici,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
      have hinter : (Set.Ici (Real.log (n : ℝ)) ∩ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume]
          Set.Ioi (Real.log (n : ℝ)) := by
        let A : Set ℝ := Set.Ici (Real.log (n : ℝ))
        let B : Set ℝ := Set.Ioi (0 : ℝ)
        let C : Set ℝ := Set.Ioi (Real.log (n : ℝ))
        have h1 : C ⊆ A ∩ B := fun x hx => ⟨Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)), Set.mem_Ioi.mpr (lt_of_le_of_lt hlog_nn (Set.mem_Ioi.mp hx))⟩
        change (A ∩ B : Set ℝ) =ᵐ[volume] C
        refine MeasureTheory.ae_eq_set.mpr ⟨?_, by rw [Set.sdiff_eq_empty.mpr h1]; simp⟩
        have hsub : (A ∩ B) \ C ⊆ {Real.log (n : ℝ)} := by
          intro x ⟨⟨hx1, _⟩, hx2⟩
          simp only [C, Set.mem_Ioi, not_lt] at hx2
          exact Set.mem_singleton_iff.mpr (le_antisymm hx2 hx1)
        exact measure_mono_null hsub (measure_singleton _)
      rw [MeasureTheory.Measure.restrict_congr_set hinter, MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (by linarith : -s.re < 0) (Real.log (n : ℝ))]
      simp only [LSeries.term, hn, ↓reduceIte, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n)]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcpow_norm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hexp_log : Real.exp (-s.re * Real.log (n : ℝ)) = ((n : ℝ) ^ s.re)⁻¹ := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]; congr 1; ring
      rw [hcpow_norm, hexp_log]
      have hsre0 : s.re ≠ 0 := by linarith
      field_simp [hsre0]
  have hLsum : LSeriesSummable (fun m => (ArithmeticFunction.vonMangoldt.residueClass a m : ℂ)) s := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    calc LSeries.abscissaOfAbsConv (fun m => (ArithmeticFunction.vonMangoldt.residueClass a m : ℂ))
        ≤ 1 := ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a
      _ < (s.re : EReal) := by exact_mod_cast hs
  have hF_sum : Summable (fun n : ℕ => ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖) := by
    simp_rw [hF_norm]
    exact hLsum.norm.div_const s.re
  have htsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hptwise : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∑' n : ℕ, F n u) = ((psiAP a u : ℝ) : ℂ) * Complex.exp (-(s - 1) * (u : ℂ)) := by
    intro u hu
    have hfin : (∑' n : ℕ, F n u) = ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, F n u := by
      apply tsum_eq_sum
      intro n hn
      by_cases hn0 : n = 0
      · simp [F, hn0]
      · simp only [Finset.mem_Icc, not_and_or, not_le] at hn
        have hgt : ⌊Real.exp u⌋₊ < n := hn.resolve_left (by omega)
        have hexp_lt : Real.exp u < (n : ℝ) := (Nat.floor_lt (Real.exp_nonneg u)).mp hgt
        have hu_lt : u < Real.log (n : ℝ) := by
          rw [← Real.log_exp u]
          exact Real.log_lt_log (Real.exp_pos u) hexp_lt
        have hnotmem : u ∉ Set.Ici (Real.log (n : ℝ)) := by
          simp only [Set.mem_Ici, not_le]; exact hu_lt
        simp only [F, hn0, ↓reduceIte, Set.indicator_of_notMem hnotmem]
    rw [hfin]
    have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, F n u =
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, (ArithmeticFunction.vonMangoldt.residueClass a n : ℂ)) *
          Complex.exp (-s * (u : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hn0 : n ≠ 0 := by omega
      have hle_exp : (n : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_nonneg u)).mp hn.2
      have hlog_le : Real.log (n : ℝ) ≤ u := by
        rw [← Real.log_exp u]
        exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle_exp
      simp [F, hn0, hlog_le]
    rw [hsum_eq]
    unfold psiAP psiSumAP
    push_cast
    rw [mul_comm (Complex.exp (-↑u)), mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hLHS : ∫ u in Set.Ioi (0 : ℝ), (∑' n : ℕ, F n u) =
      ∫ u in Set.Ioi (0 : ℝ), ((psiAP a u : ℝ) : ℂ) * Complex.exp (-(s - 1) * (u : ℂ)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hptwise
  rw [← hLHS, ← htsum]
  simp_rw [hF_eval]
  rw [tsum_div_const]
  rfl

private lemma laplace_psiAP_sub {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    let s : ℂ := ((1 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    ∫ u in Set.Ioi (0 : ℝ),
      ((psiAP a u - cAP q : ℝ) : ℂ) * Complex.exp (-(((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) =
      (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a s - (cAP q : ℂ)) / s := by
  intro s
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs_re; simp at hs_re; linarith
  have hs1 : s - 1 = (σ : ℂ) + (t : ℂ) * Complex.I := by
    simp only [s]; push_cast; ring
  have hs1_ne : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
    linarith
  have hneg_s1 : (-(s - 1)).re < 0 := by rw [hs1]; simp; linarith
  have h1 : IntegrableOn (fun u : ℝ => ((psiAP a u : ℝ) : ℂ) * Complex.exp (-(s - 1) * (u : ℂ)))
      (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun u : ℝ => (Real.log 4 + 4) * Real.exp (-σ * u)) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -σ < 0) 0).const_mul _
    refine hdom.mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp (measurable_psiAP a)).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (psiAP_nonneg a u), Complex.norm_exp]
      have hre : (-(s - 1) * (u : ℂ)).re = -σ * u := by rw [hs1]; simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right (psiAP_le a u) (le_of_lt (Real.exp_pos _))
  have h2 : IntegrableOn (fun u : ℝ => (cAP q : ℂ) * Complex.exp (-(s - 1) * (u : ℂ)))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi hneg_s1 0).const_mul _
  have hsplit : (fun u : ℝ => ((psiAP a u - cAP q : ℝ) : ℂ) *
      Complex.exp (-(((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))) =
      fun u : ℝ => ((psiAP a u : ℝ) : ℂ) * Complex.exp (-(s - 1) * (u : ℂ)) -
        (cAP q : ℂ) * Complex.exp (-(s - 1) * (u : ℂ)) := by
    ext u; rw [← hs1]; push_cast; ring
  rw [hsplit, MeasureTheory.integral_sub h1 h2, laplace_psiAP a hs_re,
    MeasureTheory.integral_const_mul, integral_exp_mul_complex_Ioi hneg_s1 0]
  have haux := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha hs_re
  dsimp only at haux
  rw [haux]
  unfold cAP
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, div_neg]
  field_simp [hs0, hs1_ne]
  ring

private noncomputable def fejerK (lam t : ℝ) : ℝ := 1 - |t| / (2 * lam)

private noncomputable def sincSq (w : ℝ) : ℝ := if w = 0 then 1 else (Real.sin w / w) ^ 2

private lemma sincSq_nonneg (w : ℝ) : 0 ≤ sincSq w := by
  unfold sincSq; split_ifs <;> positivity

private lemma sincSq_le_one (w : ℝ) : sincSq w ≤ 1 := by
  unfold sincSq
  split_ifs with hw
  · exact le_rfl
  · have h1 : |Real.sin w| ≤ |w| := Real.abs_sin_le_abs
    have h2 : |Real.sin w / w| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr hw)]; exact h1
    nlinarith [sq_abs (Real.sin w / w), abs_nonneg (Real.sin w / w)]

private lemma sincSq_le_inv_sq {w : ℝ} (hw : 0 < w) : sincSq w ≤ w ^ (-2 : ℝ) := by
  unfold sincSq
  rw [if_neg (ne_of_gt hw), div_pow, Real.rpow_neg (le_of_lt hw)]
  have h1 : Real.sin w ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq w]
  have h2 : w ^ (2 : ℝ) = w ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2, div_eq_mul_inv]
  calc Real.sin w ^ 2 * (w ^ 2)⁻¹ ≤ 1 * (w ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (sq_nonneg w))
    _ = (w ^ 2)⁻¹ := one_mul _

private lemma sincSq_even (w : ℝ) : sincSq (-w) = sincSq w := by
  unfold sincSq
  by_cases hw : w = 0
  · simp [hw]
  · simp [hw, neg_ne_zero.mpr hw, Real.sin_neg]

private lemma continuous_sincSq : Continuous sincSq := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [ContinuousAt, show sincSq 0 = 1 by simp [sincSq]]
    have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    rw [hasDerivAt_iff_tendsto_slope] at hsin
    have h1 : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      refine hsin.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [slope, Real.sin_zero, div_eq_inv_mul]
    have h2 : Tendsto (fun x : ℝ => (Real.sin x / x) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa using h1.pow 2
    rw [Metric.tendsto_nhds] at h2 ⊢
    intro ε hε
    have hev := h2 ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with x hx
    by_cases hx0 : x = 0
    · subst hx0; simp [sincSq, hε]
    · simpa [sincSq, hx0] using hx hx0
  · have hcont : ContinuousAt (fun x : ℝ => (Real.sin x / x) ^ 2) w :=
      ((Real.continuous_sin.continuousAt.div continuousAt_id hw).pow 2)
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with x hx
    simp [sincSq, hx]

private lemma integrable_sincSq : Integrable sincSq := by
  have h1 : IntegrableOn sincSq (Set.Icc (-1 : ℝ) 1) :=
    continuous_sincSq.continuousOn.integrableOn_Icc
  have h2 : IntegrableOn sincSq (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun w : ℝ => w ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine hdom.mono' continuous_sincSq.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_of_nonneg (sincSq_nonneg w)]
    exact sincSq_le_inv_sq (lt_trans zero_lt_one hw)
  have h3 : IntegrableOn sincSq (Set.Iio (-1 : ℝ)) := by
    have hcomp : Integrable (fun w : ℝ => (Set.Ioi (1 : ℝ)).indicator sincSq (-w)) :=
      ((integrable_indicator_iff measurableSet_Ioi).mpr h2).comp_neg
    rw [← integrable_indicator_iff measurableSet_Iio]
    refine hcomp.congr (Eventually.of_forall fun w => ?_)
    by_cases hw : w < -1
    · have hw' : 1 < -w := by linarith
      simp [Set.mem_Iio, Set.mem_Ioi, hw, hw', sincSq_even]
    · have hw' : ¬ (1 < -w) := by linarith
      simp [Set.mem_Iio, Set.mem_Ioi, hw, hw']
  have hunion : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    rcases lt_or_ge x (-1) with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_or_gt x 1 with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  rw [← integrableOn_univ, ← hunion]
  exact (h3.union h1).union h2

private lemma integral_sincSq_pos : 0 < ∫ w : ℝ, sincSq w := by
  have hpos_near : ∀ᶠ w in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < sincSq w := by
    have hcont : Tendsto sincSq (𝓝 (0 : ℝ)) (𝓝 (sincSq 0)) :=
      continuous_sincSq.continuousAt (x := (0 : ℝ))
    rw [show sincSq 0 = 1 by simp [sincSq]] at hcont
    exact hcont.eventually (Ioi_mem_nhds (by norm_num))
  rcases Metric.eventually_nhds_iff.mp hpos_near with ⟨δ, hδ, hball⟩
  have hsub : ∫ w in Set.Ioo (-δ / 2) (δ / 2), sincSq w ≤ ∫ w : ℝ, sincSq w :=
    MeasureTheory.setIntegral_le_integral integrable_sincSq (Eventually.of_forall sincSq_nonneg)
  have hlow : (1 / 2 : ℝ) * δ ≤ ∫ w in Set.Ioo (-δ / 2) (δ / 2), sincSq w := by
    have hconst : ∫ _ in Set.Ioo (-δ / 2) (δ / 2), (1 / 2 : ℝ) = (1 / 2 : ℝ) * δ := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    rw [← hconst]
    refine MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
      integrable_sincSq.integrableOn measurableSet_Ioo fun w hw => ?_
    have hdist : dist w 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    exact le_of_lt (hball hdist)
  linarith

private lemma integral_fejerK_exp {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    ∫ t in (-2 * lam)..(2 * lam), (fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      ((2 * lam * sincSq (lam * v) : ℝ) : ℂ) := by
  have hcont : Continuous (fun t : ℝ => (fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const _))).mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := 0) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hleft : ∫ t in (-2 * lam)..0, (fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      ∫ t in (0 : ℝ)..(2 * lam), (fejerK lam t : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) := by
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => (fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I))
      (a := (0 : ℝ)) (b := 2 * lam)
    simp only [neg_zero] at hsub
    rw [show -2 * lam = -(2 * lam) by ring, ← hsub]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold fejerK
    simp only [abs_neg, Complex.ofReal_neg, neg_mul]
  rw [hleft, ← intervalIntegral.integral_add
    ((hcont.comp continuous_neg).intervalIntegrable _ _ |>.congr (by
      intro t _; simp [fejerK, abs_neg, neg_mul]))
    (hcont.intervalIntegrable _ _)]
  have hcomb : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * lam),
      (fejerK lam t : ℂ) * Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) +
        (fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
      (((2 * (1 - t / (2 * lam)) * Real.cos (t * v)) : ℝ) : ℂ) := by
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * lam)] at ht; exact ht.1
    unfold fejerK
    rw [abs_of_nonneg ht0]
    have hexp_sum : Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) +
        Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) = (2 * Real.cos (t * v) : ℂ) := by
      have h1 : Complex.exp ((t : ℂ) * (v : ℂ) * Complex.I) =
          (Real.cos (t * v) : ℂ) + (Real.sin (t * v) : ℂ) * Complex.I := by
        rw [← Complex.ofReal_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have h2 : Complex.exp (-(t : ℂ) * (v : ℂ) * Complex.I) =
          (Real.cos (t * v) : ℂ) - (Real.sin (t * v) : ℂ) * Complex.I := by
        have : -(t : ℂ) * (v : ℂ) * Complex.I = (((-(t * v) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [h1, h2]; push_cast; ring
    rw [← mul_add, hexp_sum]
    push_cast; ring
  rw [intervalIntegral.integral_congr hcomb, intervalIntegral.integral_ofReal]
  congr 1
  by_cases hv : v = 0
  · subst hv
    simp only [mul_zero, Real.cos_zero, mul_one, sincSq, ↓reduceIte]
    let G : ℝ → ℝ := fun t => 2 * (t - t ^ 2 / (4 * lam))
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * lam), HasDerivAt G (2 * (1 - t / (2 * lam))) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ => x - x ^ 2 / (4 * lam)) (1 - 2 * t / (4 * lam)) t := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact (hasDerivAt_id t).sub (hsq.div_const (4 * lam))
      have hEq : 2 * (1 - 2 * t / (4 * lam)) = 2 * (1 - t / (2 * lam)) := by
        field_simp [ne_of_gt hlam]; ring
      rw [← hEq]
      exact hd1.const_mul 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((continuous_const.mul (continuous_const.sub (continuous_id.div_const _))).intervalIntegrable _ _)]
    dsimp [G]; field_simp [ne_of_gt hlam]; ring
  · let G : ℝ → ℝ := fun t =>
      2 * ((1 - t / (2 * lam)) * (Real.sin (t * v) / v) - Real.cos (t * v) / (2 * lam * v ^ 2))
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * lam),
        HasDerivAt G (2 * (1 - t / (2 * lam)) * Real.cos (t * v)) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => 1 - x / (2 * lam)) (-(1 / (2 * lam))) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const (2 * lam))
        rw [zero_sub] at h
        exact h
      have htv : HasDerivAt (fun x : ℝ => x * v) v t := by
        simpa using (hasDerivAt_id t).mul_const v
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (x * v) / v) (Real.cos (t * v)) t := by
        have h1 := (Real.hasDerivAt_sin (t * v)).comp t htv
        have h2 := h1.div_const v
        have hEq : Real.cos (t * v) * v / v = Real.cos (t * v) := mul_div_cancel_right₀ _ hv
        rwa [hEq] at h2
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (x * v) / (2 * lam * v ^ 2))
          (-(Real.sin (t * v) * v) / (2 * lam * v ^ 2)) t := by
        have h1 := (Real.hasDerivAt_cos (t * v)).comp t htv
        simpa [neg_mul] using h1.div_const (2 * lam * v ^ 2)
      have hprod := (hlin.mul hsin).sub hcos
      have hmul := hprod.const_mul 2
      have hdeq : 2 * (-(1 / (2 * lam)) * (Real.sin (t * v) / v) +
          (1 - t / (2 * lam)) * Real.cos (t * v) -
          -(Real.sin (t * v) * v) / (2 * lam * v ^ 2)) =
          2 * (1 - t / (2 * lam)) * Real.cos (t * v) := by
        field_simp [ne_of_gt hlam, hv]; ring
      rw [← hdeq]
      exact hmul
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (((continuous_const.mul (continuous_const.sub (continuous_id.div_const _))).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _)]
    dsimp [G, sincSq]
    have hlv : lam * v ≠ 0 := mul_ne_zero (ne_of_gt hlam) hv
    rw [if_neg hlv]
    have hcos2 : 1 - Real.cos (2 * lam * v) = 2 * Real.sin (lam * v) ^ 2 := by
      have h1 := Real.cos_two_mul' (lam * v)
      have h2 : 2 * (lam * v) = 2 * lam * v := by ring
      rw [h2] at h1
      nlinarith [Real.sin_sq_add_cos_sq (lam * v)]
    have hsub_val : 2 * ((1 - 2 * lam / (2 * lam)) * (Real.sin (2 * lam * v) / v) -
        Real.cos (2 * lam * v) / (2 * lam * v ^ 2)) -
        2 * ((1 - 0 / (2 * lam)) * (Real.sin (0 * v) / v) - Real.cos (0 * v) / (2 * lam * v ^ 2)) =
        (1 - Real.cos (2 * lam * v)) / (lam * v ^ 2) := by
      rw [div_self (by positivity : 2 * lam ≠ 0), sub_self, zero_mul, zero_sub, zero_div,
        sub_zero, one_mul, zero_mul, Real.sin_zero, Real.cos_zero, zero_div, zero_sub]
      field_simp [ne_of_gt hlam, hv]; ring
    rw [hsub_val, hcos2]
    field_simp [ne_of_gt hlam, hv]

private lemma riemann_lebesgue_continuousOn {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℂ}
    (hh : ContinuousOn h (Set.Icc a b)) :
    Tendsto (fun y : ℝ => ∫ t in a..b, h t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_cases hab_eq : a = b
  · subst hab_eq
    filter_upwards with y
    simp [hε]
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hh
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0] at hN; simp at hN; linarith [div_pos hba_pos hδ]
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let step : ℝ := (b - a) / (N : ℝ)
  have hstep_pos : 0 < step := div_pos hba_pos hN_real
  have hstep_lt : step < δ := by
    dsimp [step]
    rw [div_lt_iff₀ hN_real]
    have := (div_lt_iff₀ hδ).mp hN
    linarith
  let x : ℕ → ℝ := fun j => a + (j : ℝ) * step
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by dsimp [x, step]; field_simp [ne_of_gt hN_real]; ring
  have hx_mem : ∀ j ≤ N, x j ∈ Set.Icc a b := by
    intro j hj
    have hjR : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    refine ⟨by dsimp [x]; nlinarith, ?_⟩
    dsimp [x, step]
    have : (j : ℝ) * ((b - a) / (N : ℝ)) ≤ (N : ℝ) * ((b - a) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hjR (le_of_lt hstep_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt hN_real)] at this
    linarith
  let M : ℝ := ∑ j ∈ Finset.range N, ‖h (x j)‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  filter_upwards [eventually_gt_atTop (4 * (M + 1) / ε)] with y hy
  have hy_pos : 0 < y := lt_of_le_of_lt (by positivity) hy
  rw [dist_zero_right]
  have hint_f : ∀ j < N, IntervalIntegrable
      (fun t : ℝ => h t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) volume (x j) (x (j + 1)) := by
    intro j hj
    have hsub : Set.uIcc (x j) (x (j + 1)) ⊆ Set.Icc a b := by
      rw [Set.uIcc_of_le (by dsimp [x]; push_cast; linarith)]
      exact Set.Icc_subset_Icc (hx_mem j (le_of_lt hj)).1 (hx_mem (j + 1) hj).2
    exact ((hh.mono hsub).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).continuousOn).intervalIntegrable
  have hsplit : ∫ t in a..b, h t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range N, ∫ t in x j..x (j + 1), h t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) := by
    rw [← hx0, ← hxN]
    exact (intervalIntegral.sum_integral_adjacent_intervals (fun j hj => hint_f j hj)).symm
  rw [hsplit]
  have hpiece : ∀ j ∈ Finset.range N,
      ‖∫ t in x j..x (j + 1), h t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ ≤
        (ε / (2 * (b - a))) * step + 2 * ‖h (x j)‖ / y := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hle_x : x j ≤ x (j + 1) := by dsimp [x]; push_cast; linarith
    have hint_c : IntervalIntegrable
        (fun t : ℝ => h (x j) * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) volume (x j) (x (j + 1)) :=
      (continuous_const.mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))).intervalIntegrable _ _
    have hdecomp : ∫ t in x j..x (j + 1), h t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
        (∫ t in x j..x (j + 1), (h t - h (x j)) * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) +
        (∫ t in x j..x (j + 1), h (x j) * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_add ((hint_f j hj).sub hint_c |>.congr (fun t _ => by ring)) hint_c]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [hdecomp]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * (b - a)))
        (a := x j) (b := x (j + 1))
        (f := fun t : ℝ => (h t - h (x j)) * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
        (fun t ht => by
          rw [Set.uIoc_of_le hle_x] at ht
          have ht_mem : t ∈ Set.Icc a b :=
            ⟨le_trans (hx_mem j (le_of_lt hj)).1 (le_of_lt ht.1),
             le_trans ht.2 (hx_mem (j + 1) hj).2⟩
          have hdist : dist t (x j) < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
            have hdiff : x (j + 1) - x j = step := by dsimp [x]; push_cast; ring
            linarith [ht.2]
          have hnorm_e : ‖Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ = 1 := by
            rw [Complex.norm_exp]; simp
          rw [norm_mul, hnorm_e, mul_one, ← dist_eq_norm]
          exact le_of_lt (hδ_spec t ht_mem (x j) (hx_mem j (le_of_lt hj)) hdist))
      have hdiff : |x (j + 1) - x j| = step := by
        rw [show x (j + 1) - x j = step by dsimp [x]; push_cast; ring, abs_of_pos hstep_pos]
      rwa [hdiff] at hbd
    · rw [intervalIntegral.integral_const_mul]
      have hcy : ((y : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hy_pos)) Complex.I_ne_zero
      have hexp_eq : ∫ t in x j..x (j + 1), Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
          ∫ t in x j..x (j + 1), Complex.exp (((y : ℂ) * Complex.I) * (t : ℂ)) :=
        intervalIntegral.integral_congr fun t _ => by congr 1; ring
      rw [hexp_eq, integral_exp_mul_complex hcy, norm_mul, norm_div]
      have hnorm_cy : ‖(y : ℂ) * Complex.I‖ = y := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hy_pos), Complex.norm_I, mul_one]
      have hnorm_num : ‖Complex.exp ((y : ℂ) * Complex.I * (x (j + 1) : ℂ)) -
          Complex.exp ((y : ℂ) * Complex.I * (x j : ℂ))‖ ≤ 2 := by
        have h1 : ‖Complex.exp ((y : ℂ) * Complex.I * (x (j + 1) : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        have h2 : ‖Complex.exp ((y : ℂ) * Complex.I * (x j : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        linarith [norm_sub_le (Complex.exp ((y : ℂ) * Complex.I * (x (j + 1) : ℂ)))
          (Complex.exp ((y : ℂ) * Complex.I * (x j : ℂ)))]
      rw [hnorm_cy]
      have hle := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hnorm_num (le_of_lt hy_pos)) (norm_nonneg (h (x j)))
      linarith [show ‖h (x j)‖ * (2 / y) = 2 * ‖h (x j)‖ / y by ring]
  have hsum_le : ‖∑ j ∈ Finset.range N,
      ∫ t in x j..x (j + 1), h t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ ≤
      ∑ j ∈ Finset.range N, ((ε / (2 * (b - a))) * step + 2 * ‖h (x j)‖ / y) :=
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum hpiece)
  have hsum_eval : ∑ j ∈ Finset.range N, ((ε / (2 * (b - a))) * step + 2 * ‖h (x j)‖ / y) =
      ε / 2 + 2 * M / y := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 : (N : ℝ) * ((ε / (2 * (b - a))) * step) = ε / 2 := by
      dsimp [step]; field_simp [ne_of_gt hN_real, ne_of_gt hba_pos]
    have h2 : ∑ j ∈ Finset.range N, 2 * ‖h (x j)‖ / y = 2 * M / y := by
      dsimp [M]; rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [h1, h2]
  have htail : 2 * M / y < ε / 2 := by
    rw [div_lt_iff₀ hy_pos]
    have h1 := (div_lt_iff₀ hε).mp hy
    nlinarith
  linarith

/-- Key Fejer-kernel Wiener-Ikehara upper bound for `psiAP a u`. -/
private lemma psiAP_eventually_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, psiAP a u ≤ cAP q + ε := by
  let I₀ : ℝ := ∫ w : ℝ, sincSq w
  have hI₀ : 0 < I₀ := integral_sincSq_pos
  have hc_pos : 0 < cAP q := by
    unfold cAP
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  -- Pick small δ > 0 so exp(2δ) * (c + ε/4) < c + ε/2
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ Real.exp (2 * δ) * (cAP q + ε / 3) < cAP q + 2 * ε / 3 := by
    have hcont : ContinuousAt (fun d : ℝ => Real.exp (2 * d) * (cAP q + ε / 3)) 0 :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).continuousAt
    have h0 : Real.exp (2 * 0) * (cAP q + ε / 3) < cAP q + 2 * ε / 3 := by simp; linarith
    rcases Metric.eventually_nhds_iff.mp (hcont.eventually (Iio_mem_nhds h0)) with ⟨r, hr, hspec⟩
    refine ⟨r / 2, by linarith, hspec ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  obtain ⟨δ, hδ, hδ_bound⟩ := hδ_ex
  -- Pick large lam > 0 so ∫_{-lam*δ}^{lam*δ} sincSq > I₀ * (c + ε/4) / (c + ε/3)
  have hlim_int : Tendsto (fun R : ℝ => ∫ w in (-R)..R, sincSq w) atTop (𝓝 I₀) :=
    intervalIntegral_tendsto_integral integrable_sincSq tendsto_neg_atTop_atBot tendsto_id
  have hratio_lt : I₀ * ((cAP q + ε / 4) / (cAP q + ε / 3)) < I₀ := by
    have hlt1 : (cAP q + ε / 4) / (cAP q + ε / 3) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    nlinarith
  have hev_R := hlim_int.eventually (Ioi_mem_nhds hratio_lt)
  rw [eventually_atTop] at hev_R
  obtain ⟨R₀, hR₀⟩ := hev_R
  let lam : ℝ := max 1 ((max R₀ 1) / δ)
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlamδ : R₀ ≤ lam * δ := by
    have h1 : (max R₀ 1) / δ ≤ lam := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hδ)
    rw [div_mul_cancel₀ _ (ne_of_gt hδ)] at h2
    exact le_trans (le_max_left _ _) h2
  let J : ℝ := ∫ w in (-(lam * δ))..(lam * δ), sincSq w
  have hJ_gt : I₀ * ((cAP q + ε / 4) / (cAP q + ε / 3)) < J := hR₀ (lam * δ) hlamδ
  have hJ_pos : 0 < J := lt_trans (by positivity) hJ_gt
  -- Define continuous boundary function G(s) = (LFunctionResidueClassAux a s - cAP q) / s
  let G : ℂ → ℂ := fun s =>
    (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux a s - (cAP q : ℂ)) / s
  have hG_cont : ContinuousOn G {s : ℂ | 1 ≤ s.re} := by
    refine (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux a |>.sub
      continuousOn_const).div continuousOn_id fun s hs => ?_
    intro h0; rw [h0] at hs; simp at hs; linarith
  -- Step A: For any y > 0 and σ > 0, prove the Fubini inequality
  have hfubini : ∀ (y : ℝ), 0 < y → ∀ (σ : ℝ), 0 < σ →
      Real.exp (-2 * δ) * psiAP a y * Real.exp (-σ * (y + 2 * δ)) * J ≤
        cAP q * I₀ + (1 / 2 : ℝ) *
          (∫ t in (-2 * lam)..(2 * lam),
            (fejerK lam t : ℂ) * G (((1 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)).re := by
    intro y hy σ hσ
    let φ : ℝ × ℝ → ℂ := fun p =>
      (fejerK lam p.1 : ℂ) * ((psiAP a p.2 - cAP q : ℝ) : ℂ) *
        Complex.exp (-((σ : ℂ) * (p.2 : ℂ)) + (p.1 : ℂ) * (((y + δ - p.2 : ℝ) : ℂ)) * Complex.I)
    have hφ_int : Integrable φ ((volume.restrict (Set.Ioc (-2 * lam) (2 * lam))).prod
        (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hM : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ, p.1 ∈ Set.Ioc (-2 * lam) (2 * lam) →
          ‖φ p‖ ≤ C * Real.exp (-σ * p.2) := by
        refine ⟨(Real.log 4 + 4 + cAP q), by positivity, fun p hp => ?_⟩
        dsimp [φ]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
        have hK_le : |fejerK lam p.1| ≤ 1 := by
          unfold fejerK
          have habs : |p.1| ≤ 2 * lam := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
          have hdiv0 : 0 ≤ |p.1| / (2 * lam) := div_nonneg (abs_nonneg _) (by positivity)
          have hdiv1 : |p.1| / (2 * lam) ≤ 1 := (div_le_one (by positivity)).mpr habs
          rw [abs_of_nonneg (by linarith)]; linarith
        have hdiff_le : |psiAP a p.2 - cAP q| ≤ Real.log 4 + 4 + cAP q := by
          have h1 := psiAP_nonneg a p.2
          have h2 := psiAP_le a p.2
          rw [abs_le]; constructor <;> linarith
        have hre : (-((σ : ℂ) * (p.2 : ℂ)) + (p.1 : ℂ) * ((y + δ - p.2 : ℝ) : ℂ) * Complex.I).re =
            -σ * p.2 := by simp
        rw [hre]
        have hprod1 : |fejerK lam p.1| * |psiAP a p.2 - cAP q| ≤ Real.log 4 + 4 + cAP q := by
          calc |fejerK lam p.1| * |psiAP a p.2 - cAP q|
              ≤ 1 * (Real.log 4 + 4 + cAP q) :=
                mul_le_mul hK_le hdiff_le (abs_nonneg _) zero_le_one
            _ = Real.log 4 + 4 + cAP q := one_mul _
        exact mul_le_mul_of_nonneg_right hprod1 (le_of_lt (Real.exp_pos _))
      rcases hM with ⟨C, hC, hbd⟩
      have hdom : Integrable (fun p : ℝ × ℝ => C * Real.exp (-σ * p.2))
          ((volume.restrict (Set.Ioc (-2 * lam) (2 * lam))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        have h1 : Integrable (fun _ : ℝ => C) (volume.restrict (Set.Ioc (-2 * lam) (2 * lam))) :=
          integrableOn_const (by simp)
        have h2 : Integrable (fun u : ℝ => Real.exp (-σ * u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
          integrableOn_exp_mul_Ioi (by linarith) 0
        exact h1.mul_prod h2
      refine hdom.mono' ?_ ?_
      · have hm1 : Measurable (fun p : ℝ × ℝ => (fejerK lam p.1 : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            ((continuous_const.sub (continuous_abs.div_const _)).measurable.comp measurable_fst)
        have hm2 : Measurable (fun p : ℝ × ℝ => ((psiAP a p.2 - cAP q : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (((measurable_psiAP a).sub measurable_const).comp measurable_snd)
        have hm3 : Measurable (fun p : ℝ × ℝ =>
            Complex.exp (-((σ : ℂ) * (p.2 : ℂ)) + (p.1 : ℂ) * ((y + δ - p.2 : ℝ) : ℂ) * Complex.I)) :=
          Complex.continuous_exp.measurable.comp
            (((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)).neg).add
              (((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
                (Complex.continuous_ofReal.measurable.comp
                  (measurable_const.sub measurable_snd))).mul measurable_const))
        exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
      · rw [MeasureTheory.Measure.prod_restrict]
        filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
        exact hbd p hp.1
    have hswap := MeasureTheory.integral_integral_swap (f := fun t u => φ (t, u)) hφ_int
    have hLHS_eq : ∫ t in Set.Ioc (-2 * lam) (2 * lam), ∫ u in Set.Ioi (0 : ℝ), φ (t, u) =
        ∫ t in (-2 * lam)..(2 * lam),
          (fejerK lam t : ℂ) * G (((1 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I) := by
      rw [intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam)]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      have hfactor : ∀ u : ℝ, φ (t, u) =
          ((fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)) *
            (((psiAP a u - cAP q : ℝ) : ℂ) *
              Complex.exp (-(((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))) := by
        intro u
        dsimp [φ]
        rw [show (fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I) *
            (((psiAP a u - cAP q : ℝ) : ℂ) *
              Complex.exp (-(((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))) =
            (fejerK lam t : ℂ) * ((psiAP a u - cAP q : ℝ) : ℂ) *
              (Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-(((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))) by ring,
          ← Complex.exp_add]
        congr 2; push_cast; ring
      simp_rw [hfactor]
      rw [MeasureTheory.integral_const_mul, laplace_psiAP_sub ha hσ t]
      dsimp [G]; ring
    have hRHS_eq : ∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioc (-2 * lam) (2 * lam), φ (t, u) =
        ∫ u in Set.Ioi (0 : ℝ),
          (((psiAP a u - cAP q) * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u))) : ℝ) : ℂ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hfactor : ∀ t : ℝ, φ (t, u) =
          (((psiAP a u - cAP q : ℝ) : ℂ) * Complex.exp (-((σ : ℂ) * (u : ℂ)))) *
            ((fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * ((y + δ - u : ℝ) : ℂ) * Complex.I)) := by
        intro t
        dsimp [φ]
        rw [show ((psiAP a u - cAP q : ℝ) : ℂ) * Complex.exp (-((σ : ℂ) * (u : ℂ))) *
            ((fejerK lam t : ℂ) * Complex.exp ((t : ℂ) * ((y + δ - u : ℝ) : ℂ) * Complex.I)) =
            (fejerK lam t : ℂ) * ((psiAP a u - cAP q : ℝ) : ℂ) *
              (Complex.exp (-((σ : ℂ) * (u : ℂ))) *
                Complex.exp ((t : ℂ) * ((y + δ - u : ℝ) : ℂ) * Complex.I)) by ring,
          ← Complex.exp_add]
      simp_rw [hfactor]
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam),
        integral_fejerK_exp hlam_pos (y + δ - u)]
      have hexpC : Complex.exp (-((σ : ℂ) * (u : ℂ))) = ((Real.exp (-σ * u) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexpC]; push_cast; ring
    have hre_eq : (∫ t in (-2 * lam)..(2 * lam),
        (fejerK lam t : ℂ) * G (((1 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)).re =
        ∫ u in Set.Ioi (0 : ℝ),
          (psiAP a u - cAP q) * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u))) := by
      rw [← hLHS_eq, hswap, hRHS_eq, integral_complex_ofReal, Complex.ofReal_re]
    -- Split positive and negative parts on the real integral
    have hint_pos : IntegrableOn (fun u : ℝ =>
        psiAP a u * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u)))) (Set.Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun u : ℝ => (Real.log 4 + 4) * (2 * lam) * Real.exp (-σ * u)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
      refine hdom.mono' ?_ ?_
      · exact ((((measurable_psiAP a).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
          (measurable_const.mul (continuous_sincSq.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).measurable))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (psiAP_nonneg a u) (le_of_lt (Real.exp_pos _)))
          (mul_nonneg (by positivity) (sincSq_nonneg _)))]
        have h12 : psiAP a u * Real.exp (-σ * u) ≤ (Real.log 4 + 4) * Real.exp (-σ * u) :=
          mul_le_mul_of_nonneg_right (psiAP_le a u) (le_of_lt (Real.exp_pos _))
        have h3 : 2 * lam * sincSq (lam * (y + δ - u)) ≤ 2 * lam := by
          nlinarith [sincSq_le_one (lam * (y + δ - u))]
        calc psiAP a u * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u)))
            ≤ ((Real.log 4 + 4) * Real.exp (-σ * u)) * (2 * lam) :=
              mul_le_mul h12 h3 (mul_nonneg (by positivity) (sincSq_nonneg _)) (by positivity)
          _ = (Real.log 4 + 4) * (2 * lam) * Real.exp (-σ * u) := by ring
    have hint_neg : IntegrableOn (fun u : ℝ =>
        cAP q * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u)))) (Set.Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun u : ℝ => cAP q * (2 * lam) * Real.exp (-σ * u)) (Set.Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
      refine hdom.mono' ?_ ?_
      · exact (((measurable_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
          (measurable_const.mul (continuous_sincSq.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).measurable))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt hc_pos) (le_of_lt (Real.exp_pos _)))
          (mul_nonneg (by positivity) (sincSq_nonneg _)))]
        have h3 : 2 * lam * sincSq (lam * (y + δ - u)) ≤ 2 * lam := by
          nlinarith [sincSq_le_one (lam * (y + δ - u))]
        calc cAP q * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u)))
            ≤ (cAP q * Real.exp (-σ * u)) * (2 * lam) :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg (le_of_lt hc_pos) (le_of_lt (Real.exp_pos _)))
          _ = cAP q * (2 * lam) * Real.exp (-σ * u) := by ring
    have hsub_int : ∫ u in Set.Ioi (0 : ℝ),
        (psiAP a u - cAP q) * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u))) =
        (∫ u in Set.Ioi (0 : ℝ), psiAP a u * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u)))) -
        (∫ u in Set.Ioi (0 : ℝ), cAP q * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u)))) := by
      rw [← MeasureTheory.integral_sub hint_pos hint_neg]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    -- Bound the subtracted integral by 2 * cAP q * I₀
    have hneg_le : ∫ u in Set.Ioi (0 : ℝ),
        cAP q * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u))) ≤ 2 * cAP q * I₀ := by
      have hscale : Integrable (fun u : ℝ => lam * sincSq (lam * (y + δ - u))) := by
        have h1 : Integrable (fun u : ℝ => sincSq (lam * u)) :=
          integrable_sincSq.comp_mul_left' (ne_of_gt hlam_pos)
        have h2 : Integrable (fun u : ℝ => sincSq (lam * (u - (y + δ)))) :=
          h1.comp_sub_right (y + δ)
        have h3 : (fun u : ℝ => lam * sincSq (lam * (y + δ - u))) =
            fun u : ℝ => lam * sincSq (lam * (u - (y + δ))) := by
          ext u
          rw [show lam * (y + δ - u) = -(lam * (u - (y + δ))) by ring, sincSq_even]
        rw [h3]
        exact h2.const_mul lam
      have hval_all : ∫ u : ℝ, lam * sincSq (lam * (y + δ - u)) = I₀ := by
        have h3 : (fun u : ℝ => lam * sincSq (lam * (y + δ - u))) =
            fun u : ℝ => lam * sincSq (lam * (u - (y + δ))) := by
          ext u
          rw [show lam * (y + δ - u) = -(lam * (u - (y + δ))) by ring, sincSq_even]
        rw [h3, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun u => sincSq (lam * u)),
          Measure.integral_comp_mul_left (fun w => sincSq w) lam,
          abs_inv, abs_of_pos hlam_pos, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam_pos), one_mul]
      calc ∫ u in Set.Ioi (0 : ℝ), cAP q * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u)))
          ≤ ∫ u in Set.Ioi (0 : ℝ), (2 * cAP q) * (lam * sincSq (lam * (y + δ - u))) := by
            refine MeasureTheory.setIntegral_mono_on hint_neg (hscale.const_mul _).integrableOn
              measurableSet_Ioi fun u hu => ?_
            have hu_pos : 0 < u := Set.mem_Ioi.mp hu
            have hexp1 : Real.exp (-σ * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            have hnn : 0 ≤ lam * sincSq (lam * (y + δ - u)) := mul_nonneg (le_of_lt hlam_pos) (sincSq_nonneg _)
            calc cAP q * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u)))
                = (2 * cAP q) * (Real.exp (-σ * u) * (lam * sincSq (lam * (y + δ - u)))) := by ring
              _ ≤ (2 * cAP q) * (1 * (lam * sincSq (lam * (y + δ - u)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp1 hnn) (by positivity)
              _ = (2 * cAP q) * (lam * sincSq (lam * (y + δ - u))) := by ring
        _ ≤ ∫ u : ℝ, (2 * cAP q) * (lam * sincSq (lam * (y + δ - u))) :=
            MeasureTheory.setIntegral_le_integral (hscale.const_mul _)
              (Eventually.of_forall fun u => mul_nonneg (by positivity) (mul_nonneg (le_of_lt hlam_pos) (sincSq_nonneg _)))
        _ = 2 * cAP q * I₀ := by rw [MeasureTheory.integral_const_mul, hval_all]
    -- Lower-bound the positive integral by restricting to (y, y + 2δ]
    have hpos_ge : 2 * (Real.exp (-2 * δ) * psiAP a y * Real.exp (-σ * (y + 2 * δ)) * J) ≤
        ∫ u in Set.Ioi (0 : ℝ), psiAP a u * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u))) := by
      have hsub_set : Set.Ioc y (y + 2 * δ) ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_trans hy hu.1
      have h1 : ∫ u in Set.Ioc y (y + 2 * δ),
          psiAP a u * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u))) ≤
          ∫ u in Set.Ioi (0 : ℝ),
          psiAP a u * Real.exp (-σ * u) * (2 * lam * sincSq (lam * (y + δ - u))) :=
        MeasureTheory.setIntegral_mono_set hint_pos
          (Eventually.of_forall fun u => mul_nonneg (mul_nonneg (psiAP_nonneg a u) (le_of_lt (Real.exp_pos _)))
            (mul_nonneg (by positivity) (sincSq_nonneg _)))
          (Eventually.of_forall hsub_set)
      have hJ_eq : ∫ u in Set.Ioc y (y + 2 * δ), lam * sincSq (lam * (y + δ - u)) = J := by
        rw [← intervalIntegral.integral_of_le (by linarith : y ≤ y + 2 * δ)]
        have hch : (fun u : ℝ => lam * sincSq (lam * (y + δ - u))) =
            fun u : ℝ => lam * sincSq (lam * u - lam * (y + δ)) := by
          ext u
          rw [show lam * (y + δ - u) = -(lam * u - lam * (y + δ)) by ring, sincSq_even]
        rw [hch, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_sub (f := sincSq) (ne_of_gt hlam_pos)]
        rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam_pos), one_mul]
        dsimp [J]
        congr 1 <;> ring
      have h2 : 2 * (Real.exp (-2 * δ) * psiAP a y * Real.exp (-σ * (y + 2 * δ)) * J) =
          ∫ u in Set.Ioc y (y + 2 * δ),
            (2 * Real.exp (-2 * δ) * psiAP a y * Real.exp (-σ * (y + 2 * δ))) *
              (lam * sincSq (lam * (y + δ - u))) := by
        rw [MeasureTheory.integral_const_mul, hJ_eq]; ring
      rw [h2]
      refine le_trans ?_ h1
      refine MeasureTheory.setIntegral_mono_on ?_ (hint_pos.mono_set hsub_set) measurableSet_Ioc fun u hu => ?_
      · exact ((continuous_const.mul (continuous_sincSq.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).const_mul _).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · have hpsi_low : Real.exp (-2 * δ) * psiAP a y ≤ psiAP a u := by
          have hstep := psiAP_decay_lower a (le_of_lt hu.1)
          have hexp_le : Real.exp (-2 * δ) ≤ Real.exp (-(u - y)) :=
            Real.exp_le_exp.mpr (by linarith [hu.2])
          exact le_trans (mul_le_mul_of_nonneg_right hexp_le (psiAP_nonneg a y)) hstep
        have hexp_low : Real.exp (-σ * (y + 2 * δ)) ≤ Real.exp (-σ * u) :=
          Real.exp_le_exp.mpr (by nlinarith [hu.2])
        have hmul_low : Real.exp (-2 * δ) * psiAP a y * Real.exp (-σ * (y + 2 * δ)) ≤
            psiAP a u * Real.exp (-σ * u) :=
          mul_le_mul hpsi_low hexp_low (le_of_lt (Real.exp_pos _)) (psiAP_nonneg a u)
        have hnn : 0 ≤ lam * sincSq (lam * (y + δ - u)) := mul_nonneg (le_of_lt hlam_pos) (sincSq_nonneg _)
        nlinarith
    linarith [hre_eq, hsub_int, hneg_le, hpos_ge]
  -- Step B: Take σ → 0+ using DCT on compact [-2*lam, 2*lam]
  have hlimit_sigma : ∀ y : ℝ, 0 < y →
      Real.exp (-2 * δ) * psiAP a y * J ≤
        cAP q * I₀ + (1 / 2 : ℝ) *
          (∫ t in (-2 * lam)..(2 * lam),
            (fejerK lam t : ℂ) * G ((1 : ℂ) + (t : ℂ) * Complex.I) *
              Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)).re := by
    intro y hy
    let Kbox : Set ℂ := {s : ℂ | s.re ∈ Set.Icc 1 2 ∧ s.im ∈ Set.Icc (-2 * lam) (2 * lam)}
    have hKbox_compact : IsCompact Kbox := by
      have heq : Kbox = Complex.equivRealProdCLM.symm '' (Set.Icc 1 2 ×ˢ Set.Icc (-2 * lam) (2 * lam)) := by
        ext s
        simp only [Kbox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨(s.re, s.im), ⟨h1, h2⟩, ?_⟩
          apply Complex.ext <;> simp
        · rintro ⟨⟨x, yi⟩, ⟨h1, h2⟩, rfl⟩
          exact ⟨by simpa using h1, by simpa using h2⟩
      rw [heq]
      exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hKbox_sub : Kbox ⊆ {s : ℂ | 1 ≤ s.re} := fun s hs => hs.1.1
    obtain ⟨B, hB⟩ := hKbox_compact.exists_bound_of_continuousOn (hG_cont.mono hKbox_sub)
    let fseq : ℕ → ℝ → ℂ := fun n t =>
      (fejerK lam t : ℂ) * G (((1 + (1 / ((n : ℝ) + 1) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)
    let flim : ℝ → ℂ := fun t =>
      (fejerK lam t : ℂ) * G ((1 : ℂ) + (t : ℂ) * Complex.I) *
        Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)
    have htend_int : Tendsto (fun n : ℕ => ∫ t in Set.Ioc (-2 * lam) (2 * lam), fseq n t)
        atTop (𝓝 (∫ t in Set.Ioc (-2 * lam) (2 * lam), flim t)) := by
      apply MeasureTheory.tendsto_integral_filter_of_norm_le_const
      · refine Eventually.of_forall fun n => ?_
        have hcont_n : ContinuousOn (fseq n) (Set.Icc (-2 * lam) (2 * lam)) := by
          have hK_c : ContinuousOn (fun t : ℝ => (fejerK lam t : ℂ)) (Set.Icc (-2 * lam) (2 * lam)) :=
            (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const _))).continuousOn
          have hG_c : ContinuousOn (fun t : ℝ =>
              G (((1 + (1 / ((n : ℝ) + 1) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
              (Set.Icc (-2 * lam) (2 * lam)) :=
            hG_cont.comp ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
              (fun t _ => by simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; exact le_add_of_nonneg_right (by positivity))
          have he_c : ContinuousOn (fun t : ℝ =>
              Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)) (Set.Icc (-2 * lam) (2 * lam)) :=
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).continuousOn
          exact (hK_c.mul hG_c).mul he_c
        exact (hcont_n.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · refine ⟨max B 0, Eventually.of_forall fun n => ?_⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        dsimp [fseq]
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp]
        have hre0 : ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I).re = 0 := by simp
        rw [hre0, Real.exp_zero, mul_one]
        have hK1 : |fejerK lam t| ≤ 1 := by
          unfold fejerK
          have habs : |t| ≤ 2 * lam := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have hdiv0 : 0 ≤ |t| / (2 * lam) := div_nonneg (abs_nonneg _) (by positivity)
          have hdiv1 : |t| / (2 * lam) ≤ 1 := (div_le_one (by positivity)).mpr habs
          rw [abs_of_nonneg (by linarith)]; linarith
        have hmem_box : (((1 + (1 / ((n : ℝ) + 1) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∈ Kbox := by
          refine ⟨⟨by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]; exact le_add_of_nonneg_right (by positivity), ?_⟩,
            ⟨by simp; linarith [ht.1], by simp; linarith [ht.2]⟩⟩
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith
        have hGB : ‖G (((1 + (1 / ((n : ℝ) + 1) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ max B 0 :=
          le_trans (hB _ hmem_box) (le_max_left _ _)
        calc |fejerK lam t| * ‖G (((1 + (1 / ((n : ℝ) + 1) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ 1 * max B 0 := mul_le_mul hK1 hGB (norm_nonneg _) zero_le_one
          _ = max B 0 := one_mul _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        dsimp [fseq, flim]
        refine (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
        have htend_s : Tendsto (fun n : ℕ => (((1 + (1 / ((n : ℝ) + 1) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I))
            atTop (𝓝 ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
            have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
            rwa [add_zero] at h
          simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp h1).add tendsto_const_nhds
        have hcont_at : ContinuousWithinAt G {s : ℂ | 1 ≤ s.re} ((1 : ℂ) + (t : ℂ) * Complex.I) :=
          hG_cont _ (by simp)
        refine hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_s ?_)
        refine Eventually.of_forall fun n => ?_
        simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact le_add_of_nonneg_right (by positivity)
    have htend_re : Tendsto (fun n : ℕ =>
        cAP q * I₀ + (1 / 2 : ℝ) * (∫ t in (-2 * lam)..(2 * lam), fseq n t).re)
        atTop (𝓝 (cAP q * I₀ + (1 / 2 : ℝ) * (∫ t in (-2 * lam)..(2 * lam), flim t).re)) := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : -2 * lam ≤ 2 * lam)]
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (Complex.continuous_re.tendsto _ |>.comp htend_int))
    have htend_lhs : Tendsto (fun n : ℕ =>
        Real.exp (-2 * δ) * psiAP a y * Real.exp (-(1 / ((n : ℝ) + 1)) * (y + 2 * δ)) * J)
        atTop (𝓝 (Real.exp (-2 * δ) * psiAP a y * J)) := by
      have h1 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1)) * (y + 2 * δ)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.neg).mul_const (y + 2 * δ)
      have h2 : Tendsto (fun n : ℕ => Real.exp (-(1 / ((n : ℝ) + 1)) * (y + 2 * δ))) atTop (𝓝 1) := by
        have hcomp := (Real.continuous_exp.tendsto 0).comp h1
        rw [Real.exp_zero] at hcomp
        exact hcomp
      simpa using (tendsto_const_nhds.mul h2).mul_const J
    exact le_of_tendsto_of_tendsto' htend_lhs htend_re fun n =>
      hfubini y hy (1 / ((n : ℝ) + 1)) (by positivity)
  -- Step C: Take y → ∞ using Riemann-Lebesgue on [-2*lam, 2*lam]
  have hrl : Tendsto (fun y : ℝ =>
      ∫ t in (-2 * lam)..(2 * lam),
        ((fejerK lam t : ℂ) * G ((1 : ℂ) + (t : ℂ) * Complex.I)) *
          Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    have hh_cont : ContinuousOn (fun t : ℝ => (fejerK lam t : ℂ) * G ((1 : ℂ) + (t : ℂ) * Complex.I))
        (Set.Icc (-2 * lam) (2 * lam)) := by
      refine (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_abs.div_const _))).continuousOn.mul ?_
      exact hG_cont.comp ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        (fun t _ => by simp)
    have hbase := riemann_lebesgue_continuousOn (by linarith : -2 * lam ≤ 2 * lam) hh_cont
    exact hbase.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hrl_re : Tendsto (fun y : ℝ => (1 / 2 : ℝ) *
      (∫ t in (-2 * lam)..(2 * lam),
        (fejerK lam t : ℂ) * G ((1 : ℂ) + (t : ℂ) * Complex.I) *
          Complex.exp ((t : ℂ) * ((y + δ : ℝ) : ℂ) * Complex.I)).re) atTop (𝓝 0) := by
    have h1 := Complex.continuous_re.tendsto 0 |>.comp hrl
    simpa [mul_assoc] using tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.mul h1
  have hη : 0 < (ε / 4) * I₀ := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrl_re.eventually (Iio_mem_nhds hη)] with y hy htail
  have hstep := hlimit_sigma y hy
  have h1 : Real.exp (-2 * δ) * psiAP a y * J ≤ (cAP q + ε / 4) * I₀ := by linarith
  have h2 : (cAP q + ε / 4) * I₀ < (cAP q + ε / 3) * J := by
    have hmul := mul_lt_mul_of_pos_left hJ_gt (show 0 < cAP q + ε / 3 by linarith)
    have hsimp : (cAP q + ε / 3) * (I₀ * ((cAP q + ε / 4) / (cAP q + ε / 3))) = (cAP q + ε / 4) * I₀ := by
      field_simp [show cAP q + ε / 3 ≠ 0 by linarith]
    linarith
  have h3 : Real.exp (-2 * δ) * psiAP a y < cAP q + ε / 3 :=
    lt_of_mul_lt_mul_right (lt_of_le_of_lt h1 h2) (le_of_lt hJ_pos)
  have h4 : psiAP a y < Real.exp (2 * δ) * (cAP q + ε / 3) := by
    have := mul_lt_mul_of_pos_left h3 (Real.exp_pos (2 * δ))
    rwa [← mul_assoc, ← Real.exp_add, show 2 * δ + -2 * δ = 0 by ring, Real.exp_zero, one_mul] at this
  linarith

private noncomputable def thetaAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), Real.log p

private lemma thetaAP_le_psiSumAP {q : ℕ} [NeZero q] (a : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    thetaAP q a x ≤ psiSumAP a (Real.log x) := by
  unfold thetaAP psiSumAP
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hx)]
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a) ⊆ Finset.Icc 1 ⌊x⌋₊ :=
    Finset.filter_subset _ _
  calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a), Real.log p
      = ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a),
          ArithmeticFunction.vonMangoldt.residueClass a p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have ⟨_, hprime, hmod⟩ := Finset.mem_filter.mp hp
        unfold ArithmeticFunction.vonMangoldt.residueClass
        rw [Set.indicator_of_mem (by simpa [Set.mem_ofPred_eq] using hmod),
          ArithmeticFunction.vonMangoldt_apply_prime hprime]
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass a n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
          ArithmeticFunction.vonMangoldt.residueClass_nonneg a n

private lemma thetaAP_eventually_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, thetaAP q a x ≤ (cAP q + ε) * x := by
  have hev := Real.tendsto_log_atTop.eventually (psiAP_eventually_le ha hε)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev] with x hx hpsi
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 := thetaAP_le_psiSumAP a hx
  unfold psiAP at hpsi
  rw [Real.exp_neg, Real.exp_log hx_pos] at hpsi
  have h2 := mul_le_mul_of_nonneg_right hpsi (le_of_lt hx_pos)
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hx_pos), one_mul] at h2
  linarith

/-! ## Section 3: Dietmann-Elsholtz `2^ell`-adic Construction and Shift Union Bound -/

open scoped Classical in
private noncomputable def Sset (ell : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ ell)).filter (fun c =>
    ∃ a b : ℕ, a + 2 ≤ ell ∧ b % 4 = 3 ∧ c = 2 ^ a * b)

private def Uset : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | 2 => ∅
  | 3 => {3}
  | m + 1 => Uset m ∪ (Uset m).image (fun x => x + 2 ^ m) ∪ {3 * 2 ^ (m - 1)}

private def Wset : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | 2 => ∅
  | 3 => ∅
  | 4 => ∅
  | 5 => {24}
  | m + 1 => Wset m ∪ (Wset m).image (fun x => x + 2 ^ m) ∪ {3 * 2 ^ (m - 1)}

private lemma mem_Sset_iff {ell c : ℕ} :
    c ∈ Sset ell ↔ 1 ≤ c ∧ c ≤ 2 ^ ell ∧ ∃ a b : ℕ, a + 2 ≤ ell ∧ b % 4 = 3 ∧ c = 2 ^ a * b := by
  classical
  simp only [Sset, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma Uset_succ {m : ℕ} (hm : 3 ≤ m) :
    Uset (m + 1) = Uset m ∪ (Uset m).image (fun y => y + 2 ^ m) ∪ {3 * 2 ^ (m - 1)} := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rfl

private lemma Wset_succ {m : ℕ} (hm : 5 ≤ m) :
    Wset (m + 1) = Wset m ∪ (Wset m).image (fun y => y + 2 ^ m) ∪ {3 * 2 ^ (m - 1)} := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  rfl

private lemma Sset_lt {ell c : ℕ} (hc : c ∈ Sset ell) : c < 2 ^ ell := by
  rw [mem_Sset_iff] at hc
  rcases hc with ⟨_, hle, a, b, ha, hb, rfl⟩
  have hne : 2 ^ a * b ≠ 2 ^ ell := by
    intro heq
    have hpow : 2 ^ ell = 2 ^ a * 2 ^ (ell - a) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow] at heq
    have hb_eq : b = 2 ^ (ell - a) := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) a) heq
    have h4 : 4 ∣ 2 ^ (ell - a) := by
      have : 2 ^ (ell - a) = 4 * 2 ^ (ell - a - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (ell - a - 2) = ell - a by omega]
      exact ⟨2 ^ (ell - a - 2), this⟩
    rw [← hb_eq] at h4
    omega
  omega

private lemma Sset_add_pow {ell c : ℕ} (hc : c ∈ Sset ell) : c + 2 ^ ell ∈ Sset (ell + 1) := by
  rw [mem_Sset_iff] at hc ⊢
  rcases hc with ⟨hc1, hcle, a, b, ha, hb, rfl⟩
  refine ⟨by omega, by rw [pow_succ]; omega, a, b + 2 ^ (ell - a), by omega, ?_, ?_⟩
  · have h4 : 4 ∣ 2 ^ (ell - a) := by
      have : 2 ^ (ell - a) = 4 * 2 ^ (ell - a - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (ell - a - 2) = ell - a by omega]
      exact ⟨2 ^ (ell - a - 2), this⟩
    rcases h4 with ⟨t, ht⟩; omega
  · rw [mul_add, ← pow_add, Nat.add_sub_of_le (by omega)]

private lemma Sset_mono {ell : ℕ} : Sset ell ⊆ Sset (ell + 1) := by
  intro c hc
  rw [mem_Sset_iff] at hc ⊢
  rcases hc with ⟨hc1, hcle, a, b, ha, hb, rfl⟩
  exact ⟨hc1, le_trans hcle (Nat.pow_le_pow_right (by norm_num) (by omega)), a, b, by omega, hb, rfl⟩

private lemma Sset_card {ell : ℕ} (hell : 2 ≤ ell) : (Sset ell).card = 2 ^ (ell - 1) - 1 := by
  induction ell with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have h1 : Sset 2 = {3} := by
        ext c
        rw [mem_Sset_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hle, a, b, ha, hb, rfl⟩
          have ha0 : a = 0 := by omega
          subst ha0; simp at hle; omega
        · rintro rfl
          exact ⟨by norm_num, by norm_num, 0, 3, by norm_num, by norm_num, by norm_num⟩
      rw [h1]; norm_num
    · have hm2 : 2 ≤ m := by omega
      have hrec : Sset (m + 1) = Sset m ∪ (Sset m).image (fun x => x + 2 ^ m) ∪ {3 * 2 ^ (m - 1)} := by
        ext c
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
        constructor
        · intro hc
          rw [mem_Sset_iff] at hc
          rcases hc with ⟨hc1, hcle, a, b, ha, hb, rfl⟩
          by_cases ha_top : a + 2 = m + 1
          · have ha_eq : a = m - 1 := by omega
            have hb_lt : b < 4 := by
              have h1 : 2 ^ (m - 1) * b ≤ 2 ^ (m + 1) := by rw [← ha_eq]; exact hcle
              have h2 : 2 ^ (m + 1) = 2 ^ (m - 1) * 4 := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show m - 1 + 2 = m + 1 by omega]
              rw [h2] at h1
              have h3 : b ≤ 4 := Nat.le_of_mul_le_mul_left h1 (pow_pos (by norm_num) _)
              omega
            have hb3 : b = 3 := by omega
            right; rw [ha_eq, hb3]; ring
          · have ha_le : a + 2 ≤ m := by omega
            by_cases hlt : 2 ^ a * b < 2 ^ m
            · left; left
              rw [mem_Sset_iff]
              exact ⟨hc1, le_of_lt hlt, a, b, ha_le, hb, rfl⟩
            · left; right
              have hpow : 2 ^ m = 2 ^ a * 2 ^ (m - a) := by
                rw [← pow_add, Nat.add_sub_of_le (by omega)]
              have h4 : 4 ∣ 2 ^ (m - a) := by
                have : 2 ^ (m - a) = 4 * 2 ^ (m - a - 2) := by
                  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - a - 2) = m - a by omega]
                exact ⟨2 ^ (m - a - 2), this⟩
              have hb_gt : 2 ^ (m - a) < b := by
                have hge : 2 ^ (m - a) ≤ b := by
                  rw [hpow] at hlt; push Not at hlt
                  exact Nat.le_of_mul_le_mul_left hlt (pow_pos (by norm_num) a)
                rcases h4 with ⟨t, ht⟩; omega
              refine ⟨2 ^ a * (b - 2 ^ (m - a)), ?_, ?_⟩
              · rw [mem_Sset_iff]
                refine ⟨Nat.mul_pos (pow_pos (by norm_num) a) (by omega), ?_, a, b - 2 ^ (m - a), ha_le, ?_, rfl⟩
                · have : 2 ^ a * b ≤ 2 ^ m + 2 ^ m := by rw [pow_succ] at hcle; omega
                  have : 2 ^ a * (b - 2 ^ (m - a)) + 2 ^ m = 2 ^ a * b := by
                    rw [Nat.mul_sub, ← hpow]; exact Nat.sub_add_cancel (by rw [not_lt] at hlt; exact hlt)
                  omega
                · rcases h4 with ⟨t, ht⟩; omega
              · rw [Nat.mul_sub, ← hpow]
                exact Nat.sub_add_cancel (by rw [not_lt] at hlt; exact hlt)
        · rintro ((hc | ⟨x, hx, rfl⟩) | rfl)
          · exact Sset_mono hc
          · exact Sset_add_pow hx
          · rw [mem_Sset_iff]
            have hpow : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
            have hp1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
            refine ⟨by omega, by rw [hpow]; omega, m - 1, 3, by omega, by norm_num, by ring⟩
      rw [hrec]
      have hdisj1 : Disjoint (Sset m) ((Sset m).image (fun x => x + 2 ^ m)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
        have := Sset_lt hx1
        have hy1 := (mem_Sset_iff.mp hy).1
        omega
      have hnot_mem : 3 * 2 ^ (m - 1) ∉ Sset m ∪ (Sset m).image (fun x => x + 2 ^ m) := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · have hlt := Sset_lt h1
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]; ring
          omega
        · rcases Finset.mem_image.mp h2 with ⟨y, hy, heq⟩
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]; ring
          have hy_eq : y = 2 ^ (m - 1) := by omega
          rw [hy_eq, mem_Sset_iff] at hy
          rcases hy with ⟨_, _, a, b, ha, hb, hmul⟩
          have hpow2 : 2 ^ (m - 1) = 2 ^ a * 2 ^ (m - 1 - a) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow2] at hmul
          have hb_eq : b = 2 ^ (m - 1 - a) :=
            (Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) a) hmul).symm
          have h2div : 2 ∣ b := by
            rw [hb_eq]
            exact dvd_pow_self 2 (by omega)
          rcases h2div with ⟨t, ht⟩; omega
      have hcard_img : ((Sset m).image (fun x => x + 2 ^ m)).card = (Sset m).card :=
        Finset.card_image_of_injective _ (fun x y h => by omega)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot_mem),
        Finset.card_union_of_disjoint hdisj1, hcard_img, Finset.card_singleton, ih hm2]
      have hpow_ge : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        rw [pow_succ]; ring
      simp only [Nat.add_sub_cancel]
      omega

private lemma Uset_lt {ell x : ℕ} (hell : 3 ≤ ell) (hx : x ∈ Uset ell) : 1 ≤ x ∧ x < 2 ^ ell := by
  induction ell generalizing x with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm; simp [Uset] at hx; subst hx; norm_num
    · have hm3 : 3 ≤ m := by omega
      have hdef := Uset_succ hm3
      rw [hdef] at hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
      rcases hx with ((h1 | ⟨y, hy, rfl⟩) | rfl)
      · have ⟨h1, h2⟩ := ih hm3 h1
        exact ⟨h1, lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
      · have ⟨h1, h2⟩ := ih hm3 hy
        rw [pow_succ]; omega
      · have hpow : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
        have hp : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega

private lemma Uset_subset_Sset {ell : ℕ} (hell : 3 ≤ ell) : Uset ell ⊆ Sset ell := by
  induction ell with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm
      intro x hx; simp [Uset] at hx; subst hx
      rw [mem_Sset_iff]; exact ⟨by norm_num, by norm_num, 0, 3, by norm_num, by norm_num, by norm_num⟩
    · have hm3 : 3 ≤ m := by omega
      have hdef := Uset_succ hm3
      rw [hdef]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
      rcases hx with ((h1 | ⟨y, hy, rfl⟩) | rfl)
      · exact Sset_mono (ih hm3 h1)
      · exact Sset_add_pow (ih hm3 hy)
      · rw [mem_Sset_iff]
        have hpow : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
        have hp1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
        exact ⟨by omega, by rw [hpow]; omega, m - 1, 3, by omega, by norm_num, by ring⟩

private lemma Uset_card {ell : ℕ} (hell : 3 ≤ ell) : (Uset ell).card = 2 ^ (ell - 2) - 1 := by
  induction ell with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm; simp [Uset]
    · have hm3 : 3 ≤ m := by omega
      have hdef := Uset_succ hm3
      rw [hdef]
      have hdisj1 : Disjoint (Uset m) ((Uset m).image (fun y => y + 2 ^ m)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
        have := (Uset_lt hm3 hx1).2
        have := (Uset_lt hm3 hy).1
        omega
      have hnot_mem : 3 * 2 ^ (m - 1) ∉ Uset m ∪ (Uset m).image (fun y => y + 2 ^ m) := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · have hlt := (Uset_lt hm3 h1).2
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]; ring
          omega
        · rcases Finset.mem_image.mp h2 with ⟨y, hy, heq⟩
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]; ring
          have hy_eq : y = 2 ^ (m - 1) := by omega
          have hyS := Uset_subset_Sset hm3 hy
          rw [hy_eq, mem_Sset_iff] at hyS
          rcases hyS with ⟨_, _, a, b, ha, hb, hmul⟩
          have hpow2 : 2 ^ (m - 1) = 2 ^ a * 2 ^ (m - 1 - a) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow2] at hmul
          have hb_eq : b = 2 ^ (m - 1 - a) :=
            (Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) a) hmul).symm
          have h2div : 2 ∣ b := by rw [hb_eq]; exact dvd_pow_self 2 (by omega)
          rcases h2div with ⟨t, ht⟩; omega
      have hcard_img : ((Uset m).image (fun y => y + 2 ^ m)).card = (Uset m).card :=
        Finset.card_image_of_injective _ (fun x y h => by omega)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot_mem),
        Finset.card_union_of_disjoint hdisj1, hcard_img, Finset.card_singleton, ih hm3]
      have hpow_ge : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ _ (by norm_num)
      have hpow_m : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
        rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
      have : m + 1 - 2 = m - 1 := by omega
      rw [this, hpow_m]; omega

private lemma Wset_lt {ell x : ℕ} (hell : 5 ≤ ell) (hx : x ∈ Wset ell) : 1 ≤ x ∧ x < 2 ^ ell := by
  induction ell generalizing x with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 4
    · subst hm; simp [Wset] at hx; subst hx; norm_num
    · have hm5 : 5 ≤ m := by omega
      have hdef := Wset_succ hm5
      rw [hdef] at hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
      rcases hx with ((h1 | ⟨y, hy, rfl⟩) | rfl)
      · have ⟨h1, h2⟩ := ih hm5 h1
        exact ⟨h1, lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
      · have ⟨h1, h2⟩ := ih hm5 hy
        rw [pow_succ]; omega
      · have hpow : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
        have hp : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
        omega

private lemma Wset_subset_Uset {ell : ℕ} (hell : 5 ≤ ell) : Wset ell ⊆ Uset ell := by
  induction ell with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 4
    · subst hm
      intro x hx; simp [Wset] at hx; subst hx
      decide
    · have hm5 : 5 ≤ m := by omega
      have hdefW := Wset_succ hm5
      have hdefU := Uset_succ (by omega : 3 ≤ m)
      rw [hdefW, hdefU]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx ⊢
      rcases hx with ((h1 | ⟨y, hy, rfl⟩) | rfl)
      · exact Or.inl (Or.inl (ih hm5 h1))
      · exact Or.inl (Or.inr ⟨y, ih hm5 hy, rfl⟩)
      · exact Or.inr rfl

private lemma Wset_card {ell : ℕ} (hell : 5 ≤ ell) : (Wset ell).card = 2 ^ (ell - 4) - 1 := by
  induction ell with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 4
    · subst hm; simp [Wset]
    · have hm5 : 5 ≤ m := by omega
      have hdefW := Wset_succ hm5
      rw [hdefW]
      have hdisj1 : Disjoint (Wset m) ((Wset m).image (fun y => y + 2 ^ m)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
        have := (Wset_lt hm5 hx1).2
        have := (Wset_lt hm5 hy).1
        omega
      have hnot_mem : 3 * 2 ^ (m - 1) ∉ Wset m ∪ (Wset m).image (fun y => y + 2 ^ m) := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h1 | h2
        · have hlt := (Wset_lt hm5 h1).2
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]; ring
          omega
        · rcases Finset.mem_image.mp h2 with ⟨y, hy, heq⟩
          have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            rw [pow_succ]; ring
          have hy_eq : y = 2 ^ (m - 1) := by omega
          have hyS := Uset_subset_Sset (by omega) (Wset_subset_Uset hm5 hy)
          rw [hy_eq, mem_Sset_iff] at hyS
          rcases hyS with ⟨_, _, a, b, ha, hb, hmul⟩
          have hpow2 : 2 ^ (m - 1) = 2 ^ a * 2 ^ (m - 1 - a) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          rw [hpow2] at hmul
          have hb_eq : b = 2 ^ (m - 1 - a) :=
            (Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) a) hmul).symm
          have h2div : 2 ∣ b := by rw [hb_eq]; exact dvd_pow_self 2 (by omega)
          rcases h2div with ⟨t, ht⟩; omega
      have hcard_img : ((Wset m).image (fun y => y + 2 ^ m)).card = (Wset m).card :=
        Finset.card_image_of_injective _ (fun x y h => by omega)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hnot_mem),
        Finset.card_union_of_disjoint hdisj1, hcard_img, Finset.card_singleton, ih hm5]
      have hpow_ge : 1 ≤ 2 ^ (m - 4) := Nat.one_le_pow _ _ (by norm_num)
      have hpow_m : 2 ^ (m - 3) = 2 * 2 ^ (m - 4) := by
        rw [show m - 3 = (m - 4) + 1 by omega, pow_succ]; ring
      have : m + 1 - 4 = m - 3 := by omega
      rw [this, hpow_m]; omega

/-- For `u ∈ Uset ell`, `(5 * u - 1) mod 2^ell ∈ Sset ell` (corresponding to `5(4u - 1) ≡ 4s - 1 (mod 2^{ell+2})`). -/
private lemma Uset_mul_five_mem_Sset {ell u : ℕ} (hell : 3 ≤ ell) (hu : u ∈ Uset ell) :
    (5 * u - 1) % (2 ^ ell) ∈ Sset ell := by
  induction ell generalizing u with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 2
    · subst hm; simp [Uset] at hu; subst hu
      rw [mem_Sset_iff]
      exact ⟨by norm_num, by norm_num, 1, 3, by norm_num, by norm_num, by norm_num⟩
    · have hm3 : 3 ≤ m := by omega
      have hdefU := Uset_succ (by omega : 3 ≤ m)
      rw [hdefU] at hu
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hu
      rcases hu with ((h1 | ⟨y, hy, rfl⟩) | rfl)
      · have hS := ih hm3 h1
        have hlt := Sset_lt hS
        have hdiv_mod := Nat.div_add_mod (5 * u - 1) (2 ^ m)
        have hq_mod : ((5 * u - 1) / 2 ^ m) % 2 = 0 ∨ ((5 * u - 1) / 2 ^ m) % 2 = 1 := by omega
        rcases hq_mod with hq0 | hq1
        · have heq : (5 * u - 1) % 2 ^ (m + 1) = (5 * u - 1) % 2 ^ m := by
            have hk : ∃ k, (5 * u - 1) / 2 ^ m = 2 * k := ⟨(5 * u - 1) / 2 ^ m / 2, by omega⟩
            rcases hk with ⟨k, hk⟩
            have h1' : 5 * u - 1 = (5 * u - 1) % 2 ^ m + k * 2 ^ (m + 1) := by
              rw [hk] at hdiv_mod; rw [pow_succ]; linarith
            conv_lhs => rw [h1']
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          rw [heq]; exact Sset_mono hS
        · have heq : (5 * u - 1) % 2 ^ (m + 1) = (5 * u - 1) % 2 ^ m + 2 ^ m := by
            have hk : ∃ k, (5 * u - 1) / 2 ^ m = 2 * k + 1 := ⟨(5 * u - 1) / 2 ^ m / 2, by omega⟩
            rcases hk with ⟨k, hk⟩
            have h1' : 5 * u - 1 = ((5 * u - 1) % 2 ^ m + 2 ^ m) + k * 2 ^ (m + 1) := by
              rw [hk] at hdiv_mod; rw [pow_succ]; linarith
            conv_lhs => rw [h1']
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
          rw [heq]; exact Sset_add_pow hS
      · have hS := ih hm3 hy
        have hlt := Sset_lt hS
        have hy1 := (Uset_lt hm3 hy).1
        have hshift : 5 * (y + 2 ^ m) - 1 = (5 * y - 1) + 2 ^ m + 2 * 2 ^ (m + 1) := by
          rw [pow_succ]; omega
        rw [hshift, Nat.add_mul_mod_self_right]
        have hdiv_mod := Nat.div_add_mod (5 * y - 1) (2 ^ m)
        have hq_mod : ((5 * y - 1) / 2 ^ m) % 2 = 0 ∨ ((5 * y - 1) / 2 ^ m) % 2 = 1 := by omega
        rcases hq_mod with hq0 | hq1
        · have hk : ∃ k, (5 * y - 1) / 2 ^ m = 2 * k := ⟨(5 * y - 1) / 2 ^ m / 2, by omega⟩
          rcases hk with ⟨k, hk⟩
          have h1' : (5 * y - 1) + 2 ^ m = ((5 * y - 1) % 2 ^ m + 2 ^ m) + k * 2 ^ (m + 1) := by
            rw [hk] at hdiv_mod; rw [pow_succ]; linarith
          rw [h1', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
          exact Sset_add_pow hS
        · have hk : ∃ k, (5 * y - 1) / 2 ^ m = 2 * k + 1 := ⟨(5 * y - 1) / 2 ^ m / 2, by omega⟩
          rcases hk with ⟨k, hk⟩
          have h1' : (5 * y - 1) + 2 ^ m = (5 * y - 1) % 2 ^ m + (k + 1) * 2 ^ (m + 1) := by
            rw [hk] at hdiv_mod; rw [pow_succ]; linarith
          rw [h1', Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          exact Sset_mono hS
      · -- u = 3 * 2^(m-1): 5 * 3 * 2^(m-1) - 1 = 15 * 2^(m-1) - 1 = (3 * 2^(m-1) - 1) + 3 * 2^(m+1)
        have hpow : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
        have hp : 4 ≤ 2 ^ (m - 1) := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 2 ≤ m - 1); norm_num at this; exact this
        have hEq : 5 * (3 * 2 ^ (m - 1)) - 1 = (3 * 2 ^ (m - 1) - 1) + 3 * 2 ^ (m + 1) := by
          rw [hpow]; omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
        rw [mem_Sset_iff]
        refine ⟨by omega, by rw [hpow]; omega, 0, 3 * 2 ^ (m - 1) - 1, by omega, ?_, by ring⟩
        have h4 : 4 ∣ 2 ^ (m - 1) := by
          have : 2 ^ (m - 1) = 4 * 2 ^ (m - 3) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - 3) = m - 1 by omega]
          exact ⟨2 ^ (m - 3), this⟩
        rcases h4 with ⟨t, ht⟩; omega

/-- For `w ∈ Wset ell`, `(9 * w - 2) mod 2^ell ∈ Sset ell` (corresponding to `9(4w - 1) ≡ 4s - 1 (mod 2^{ell+2})`). -/
private lemma Wset_mul_nine_mem_Sset {ell w : ℕ} (hell : 5 ≤ ell) (hw : w ∈ Wset ell) :
    (9 * w - 2) % (2 ^ ell) ∈ Sset ell := by
  induction ell generalizing w with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 4
    · subst hm; simp [Wset] at hw; subst hw
      rw [mem_Sset_iff]
      exact ⟨by norm_num, by norm_num, 1, 11, by norm_num, by norm_num, by norm_num⟩
    · have hm5 : 5 ≤ m := by omega
      have hdefW := Wset_succ hm5
      rw [hdefW] at hw
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
      rcases hw with ((h1 | ⟨y, hy, rfl⟩) | rfl)
      · have hS := ih hm5 h1
        have hlt := Sset_lt hS
        have hdiv_mod := Nat.div_add_mod (9 * w - 2) (2 ^ m)
        have hq_mod : ((9 * w - 2) / 2 ^ m) % 2 = 0 ∨ ((9 * w - 2) / 2 ^ m) % 2 = 1 := by omega
        rcases hq_mod with hq0 | hq1
        · have hk : ∃ k, (9 * w - 2) / 2 ^ m = 2 * k := ⟨(9 * w - 2) / 2 ^ m / 2, by omega⟩
          rcases hk with ⟨k, hk⟩
          have h1' : 9 * w - 2 = (9 * w - 2) % 2 ^ m + k * 2 ^ (m + 1) := by
            rw [hk] at hdiv_mod; rw [pow_succ]; linarith
          rw [h1', Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          exact Sset_mono hS
        · have hk : ∃ k, (9 * w - 2) / 2 ^ m = 2 * k + 1 := ⟨(9 * w - 2) / 2 ^ m / 2, by omega⟩
          rcases hk with ⟨k, hk⟩
          have h1' : 9 * w - 2 = ((9 * w - 2) % 2 ^ m + 2 ^ m) + k * 2 ^ (m + 1) := by
            rw [hk] at hdiv_mod; rw [pow_succ]; linarith
          rw [h1', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
          exact Sset_add_pow hS
      · have hS := ih hm5 hy
        have hlt := Sset_lt hS
        have hy1 := (Wset_lt hm5 hy).1
        have hshift : 9 * (y + 2 ^ m) - 2 = (9 * y - 2) + 2 ^ m + 4 * 2 ^ (m + 1) := by
          rw [pow_succ]; omega
        rw [hshift, Nat.add_mul_mod_self_right]
        have hdiv_mod := Nat.div_add_mod (9 * y - 2) (2 ^ m)
        have hq_mod : ((9 * y - 2) / 2 ^ m) % 2 = 0 ∨ ((9 * y - 2) / 2 ^ m) % 2 = 1 := by omega
        rcases hq_mod with hq0 | hq1
        · have hk : ∃ k, (9 * y - 2) / 2 ^ m = 2 * k := ⟨(9 * y - 2) / 2 ^ m / 2, by omega⟩
          rcases hk with ⟨k, hk⟩
          have h1' : (9 * y - 2) + 2 ^ m = ((9 * y - 2) % 2 ^ m + 2 ^ m) + k * 2 ^ (m + 1) := by
            rw [hk] at hdiv_mod; rw [pow_succ]; linarith
          rw [h1', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
          exact Sset_add_pow hS
        · have hk : ∃ k, (9 * y - 2) / 2 ^ m = 2 * k + 1 := ⟨(9 * y - 2) / 2 ^ m / 2, by omega⟩
          rcases hk with ⟨k, hk⟩
          have h1' : (9 * y - 2) + 2 ^ m = (9 * y - 2) % 2 ^ m + (k + 1) * 2 ^ (m + 1) := by
            rw [hk] at hdiv_mod; rw [pow_succ]; linarith
          rw [h1', Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
          exact Sset_mono hS
      · -- w = 3 * 2^(m-1): 9 * 3 * 2^(m-1) - 2 = 27 * 2^(m-1) - 2 = (3 * 2^(m-1) - 2) + 6 * 2^(m+1)
        have hpow : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
        have hp : 16 ≤ 2 ^ (m - 1) := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 4 ≤ m - 1); norm_num at this; exact this
        have hEq : 9 * (3 * 2 ^ (m - 1)) - 2 = (3 * 2 ^ (m - 1) - 2) + 6 * 2 ^ (m + 1) := by
          rw [hpow]; omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [hpow]; omega)]
        rw [mem_Sset_iff]
        have h8 : 8 ∣ 2 ^ (m - 1) := by
          have : 2 ^ (m - 1) = 8 * 2 ^ (m - 4) := by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, show 3 + (m - 4) = m - 1 by omega]
          exact ⟨2 ^ (m - 4), this⟩
        rcases h8 with ⟨t, ht⟩
        refine ⟨by omega, by rw [hpow]; omega, 1, 12 * t - 1, by omega, by omega, ?_⟩
        omega

/-- Fixed `ell = 14`, modulus `Q = 2 ^ 16 = 65536`. -/
private def ell0 : ℕ := 14
private def Q0 : ℕ := 2 ^ (ell0 + 2)

private instance : NeZero Q0 := ⟨by norm_num [Q0, ell0]⟩

private def tauZ (c : ℕ) : ZMod Q0 := ((4 * c - 1 : ℕ) : ZMod Q0)

private noncomputable def Aset : Finset (ZMod Q0) := (Sset ell0).image tauZ
private def Bset : Finset (ZMod Q0) := (Uset ell0).image tauZ
private def Cset : Finset (ZMod Q0) := (Wset ell0).image tauZ

private def R3set : Finset (ZMod Q0) :=
  Finset.univ.filter (fun r : ZMod Q0 => r.val % 4 = 3)

private lemma tauZ_injOn : Set.InjOn tauZ (Sset ell0 : Set ℕ) := by
  intro x hx y hy hxy
  have hx1 := (mem_Sset_iff.mp hx).1
  have hxlt := Sset_lt hx
  have hy1 := (mem_Sset_iff.mp hy).1
  have hylt := Sset_lt hy
  have hval := congrArg ZMod.val hxy
  dsimp [tauZ] at hval
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by norm_num [Q0, ell0] at hxlt ⊢; omega),
    Nat.mod_eq_of_lt (by norm_num [Q0, ell0] at hylt ⊢; omega)] at hval
  omega

private lemma Aset_card : Aset.card = 2 ^ (ell0 - 1) - 1 := by
  rw [Aset, Finset.card_image_of_injOn tauZ_injOn, Sset_card (by norm_num [ell0])]

private lemma Bset_card : Bset.card = 2 ^ (ell0 - 2) - 1 := by
  rw [Bset, Finset.card_image_of_injOn (tauZ_injOn.mono (by exact_mod_cast Uset_subset_Sset (by norm_num [ell0]))),
    Uset_card (by norm_num [ell0])]

private lemma Cset_card : Cset.card = 2 ^ (ell0 - 4) - 1 := by
  have hsub : Wset ell0 ⊆ Sset ell0 :=
    Finset.Subset.trans (Wset_subset_Uset (by norm_num [ell0])) (Uset_subset_Sset (by norm_num [ell0]))
  rw [Cset, Finset.card_image_of_injOn (tauZ_injOn.mono (by exact_mod_cast hsub)),
    Wset_card (by norm_num [ell0])]

private lemma Cset_subset_Bset : Cset ⊆ Bset :=
  Finset.image_subset_image (Wset_subset_Uset (by norm_num [ell0]))

private lemma Bset_subset_Aset : Bset ⊆ Aset :=
  Finset.image_subset_image (Uset_subset_Sset (by norm_num [ell0]))

private lemma Aset_subset_R3set : Aset ⊆ R3set := by
  intro r hr
  rcases Finset.mem_image.mp hr with ⟨c, hc, rfl⟩
  have hc1 := (mem_Sset_iff.mp hc).1
  have hclt := Sset_lt hc
  have hltQ : 4 * c - 1 < Q0 := by
    have h2 : 2 ^ ell0 = 16384 := rfl
    rw [h2] at hclt
    change 4 * c - 1 < 65536
    omega
  simp only [R3set, Finset.mem_filter, Finset.mem_univ, true_and, tauZ, ZMod.val_natCast]
  rw [Nat.mod_eq_of_lt hltQ]
  omega

private lemma R3set_card : R3set.card = 2 ^ ell0 := by
  have hbij : R3set = (Finset.range (2 ^ ell0)).image (fun k : ℕ => ((4 * k + 3 : ℕ) : ZMod Q0)) := by
    ext r
    simp only [R3set, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hr
      refine ⟨r.val / 4, ?_, ?_⟩
      · have hlt := r.val_lt; norm_num [Q0, ell0] at hlt ⊢; omega
      · apply ZMod.val_injective
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := r.val_lt; norm_num [Q0, ell0] at this ⊢; omega)]
        omega
    · rintro ⟨k, hk, rfl⟩
      have hltQ : 4 * k + 3 < Q0 := by
        have h2 : 2 ^ ell0 = 16384 := rfl
        rw [h2] at hk
        change 4 * k + 3 < 65536
        omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltQ]
      omega
  rw [hbij, Finset.card_image_of_injOn]
  · simp
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_range] at hx hy
    have hval := congrArg ZMod.val hxy
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by norm_num [Q0, ell0] at hx ⊢; omega),
      Nat.mod_eq_of_lt (by norm_num [Q0, ell0] at hy ⊢; omega)] at hval
    omega

private lemma isUnit_of_mem_R3set {r : ZMod Q0} (hr : r ∈ R3set) : IsUnit r := by
  have hval := (Finset.mem_filter.mp hr).2
  rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]
  have hodd : r.val % 2 = 1 := by omega
  have hcop2 : Nat.Coprime r.val 2 := by
    rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr hodd
  exact hcop2.pow_right (ell0 + 2)

private lemma Q0_totient : (Q0.totient : ℝ) = 2 ^ (ell0 + 1) := by
  have h : Q0.totient = 2 ^ (ell0 + 1) := by
    change (2 ^ (ell0 + 2)).totient = 2 ^ (ell0 + 1)
    rw [Nat.totient_prime_pow Nat.prime_two (by norm_num [ell0])]
    norm_num [ell0]
  exact_mod_cast h

private lemma not_isSumTwoSquares_of_mod_Sset {y j s : ℕ} (hy : 2 ^ ell0 ∣ y)
    (hs : s ∈ Sset ell0) (hmod : j % 2 ^ ell0 = s) : ¬ IsSumTwoSquares (y + j) := by
  rcases mem_Sset_iff.mp hs with ⟨hs1, _, a, b, ha, hb, rfl⟩
  rcases hy with ⟨q_y, rfl⟩
  set qj := j / 2 ^ ell0
  have hj_eq : j = 2 ^ ell0 * qj + 2 ^ a * b := by
    have := Nat.div_add_mod j (2 ^ ell0); rw [hmod] at this; exact this.symm
  have hpow : 2 ^ ell0 = 2 ^ a * 2 ^ (ell0 - a) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hsum : 2 ^ ell0 * q_y + j = 2 ^ a * (2 ^ (ell0 - a) * (q_y + qj) + b) := by
    rw [hj_eq, hpow]; ring
  rw [hsum]
  apply not_isSumTwoSquares_of_two_pow_mul
  have h4 : 4 ∣ 2 ^ (ell0 - a) := by
    have : 2 ^ (ell0 - a) = 4 * 2 ^ (ell0 - a - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (ell0 - a - 2) = ell0 - a by omega]
    exact ⟨2 ^ (ell0 - a - 2), this⟩
  rcases h4 with ⟨t, ht⟩
  rw [ht, mul_assoc, Nat.mul_add_mod, hb]

/-- Number of elements `x ∈ Icc 1 N` with `p ∣ a * x - b` (when `gcd(a, p) = 1`) is at most `N / p + 1`. -/
private lemma card_cong_Icc_le {p N : ℕ} (hp : 0 < p) {r : ZMod p} :
    ((Finset.Icc 1 N).filter (fun j : ℕ => (j : ZMod p) = r)).card ≤ N / p + 1 := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let S := (Finset.Icc 1 N).filter (fun j : ℕ => (j : ZMod p) = r)
  have hsub : S.image (fun j => j / p) ⊆ Finset.range (N / p + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
  have hinj : Set.InjOn (fun j => j / p) (S : Set ℕ) := by
    intro x hx y hy hdiv
    have hx_r := (Finset.mem_filter.mp hx).2
    have hy_r := (Finset.mem_filter.mp hy).2
    have hmod : x % p = y % p := by
      have h1 := congrArg ZMod.val (hx_r.trans hy_r.symm)
      simpa [ZMod.val_natCast] using h1
    have h1 := Nat.div_add_mod x p
    have h2 := Nat.div_add_mod y p
    dsimp only at hdiv
    rw [← h1, ← h2, hdiv, hmod]
  calc S.card = (S.image (fun j => j / p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / p + 1)).card := Finset.card_le_card hsub
    _ = N / p + 1 := Finset.card_range _

private lemma card_cong_range_le {p T : ℕ} (hp : 0 < p) {r : ZMod p} :
    ((Finset.range T).filter (fun t : ℕ => (t : ZMod p) = r)).card ≤ T / p + 1 := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let S := (Finset.range T).filter (fun t : ℕ => (t : ZMod p) = r)
  have hsub : S.image (fun t => t / p) ⊆ Finset.range (T / p + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))
  have hinj : Set.InjOn (fun t => t / p) (S : Set ℕ) := by
    intro x hx y hy hdiv
    have hx_r := (Finset.mem_filter.mp hx).2
    have hy_r := (Finset.mem_filter.mp hy).2
    have hmod : x % p = y % p := by
      have h1 := congrArg ZMod.val (hx_r.trans hy_r.symm)
      simpa [ZMod.val_natCast] using h1
    have h1 := Nat.div_add_mod x p
    have h2 := Nat.div_add_mod y p
    dsimp only at hdiv
    rw [← h1, ← h2, hdiv, hmod]
  calc S.card = (S.image (fun t => t / p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / p + 1)).card := Finset.card_le_card hsub
    _ = T / p + 1 := Finset.card_range _

private lemma R3set_sdiff_Aset_card : ((R3set \ Aset).card : ℝ) = 2 ^ (ell0 - 1) + 1 := by
  rw [Finset.card_sdiff_of_subset Aset_subset_R3set, R3set_card, Aset_card]
  norm_num [ell0]

private lemma Aset_sdiff_Bset_card : ((Aset \ Bset).card : ℝ) = 2 ^ (ell0 - 2) := by
  rw [Finset.card_sdiff_of_subset Bset_subset_Aset, Aset_card, Bset_card]
  norm_num [ell0]

private lemma Bset_sdiff_Cset_card : ((Bset \ Cset).card : ℝ) = 3 * 2 ^ (ell0 - 4) := by
  rw [Finset.card_sdiff_of_subset Cset_subset_Bset, Bset_card, Cset_card]
  norm_num [ell0]

private lemma Cset_card_real : (Cset.card : ℝ) = 2 ^ (ell0 - 4) - 1 := by
  rw [Cset_card]; norm_num [ell0]

private lemma dekkm_const_le :
    (((2 ^ (ell0 + 1) : ℝ)⁻¹ + (1 / 1000000 : ℝ) / (2 ^ (ell0 + 2))) *
      (((2 ^ (ell0 - 1) + 1 : ℝ) * 4 + (2 ^ (ell0 - 2) : ℝ) * (4 / 5) +
        (3 * 2 ^ (ell0 - 4) : ℝ) * (4 / 9) + (2 ^ (ell0 - 4) - 1 : ℝ) * (4 / 13)))) ≤
      449 / 390 + 0.0002 := by
  unfold ell0; norm_num

private def smallPset (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter (fun p => p.Prime ∧ p % 4 = 3)

private def expBfn (k p : ℕ) : ℕ := Nat.log p (4 * k) + 1

private noncomputable def inQpred (k M p : ℕ) : Prop :=
  p.Prime ∧ p % 4 = 3 ∧ M < p ∧ p ≤ 4 * k ∧
  ¬ ((p : ZMod Q0) ∈ Aset ∧ 4 * k < 5 * p) ∧
  ¬ ((p : ZMod Q0) ∈ Bset ∧ 4 * k < 9 * p) ∧
  ¬ ((p : ZMod Q0) ∈ Cset ∧ 4 * k < 13 * p)

open scoped Classical in
private noncomputable def QsetDef (k M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (4 * k)).filter (inQpred k M)

private lemma dekkm_exists_shift {k M y0 : ℕ} {M_real : ℝ}
    (hk1000 : 1000 ≤ k) (hM16 : (16 : ℝ) ≤ M_real)
    (hM_eq : M_real = 100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ)))
    (hM_ge_real : M_real ≤ (M : ℝ))
    (hpi4k : (Nat.primeCounting (4 * k) : ℝ) ≤ 2 * (4 * (k : ℝ)) / Real.log (4 * (k : ℝ)))
    (h4y0_add1 : (∏ p ∈ smallPset M, p ^ expBfn k p) * (∏ p ∈ QsetDef k M, p) ∣ 4 * y0 + 1) :
    let P1 := ∏ p ∈ smallPset M, p ^ expBfn k p
    let P2 := ∏ p ∈ QsetDef k M, p
    let P := 2 ^ ell0 * (P1 * P2)
    ∃ t < k ^ 2, ∀ p ∈ QsetDef k M, ∀ j ∈ Finset.Icc 1 k, ¬ p ^ 2 ∣ y0 + t * P + j := by
  classical
  intro P1 P2 P
  let smallP := smallPset M
  let expB := expBfn k
  let Qset := QsetDef k M
  let Modd := P1 * P2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let T : ℕ := k ^ 2
  have hT_pos : 0 < T := by positivity
  let badT (p : ℕ) : Finset ℕ :=
    (Finset.range T).filter (fun t => ∃ j ∈ Finset.Icc 1 k, p ^ 2 ∣ y0 + t * P + j)
  have hbad_card : ∀ p ∈ Qset, (badT p).card ≤ (k / p + 1) * (T / p + 1) := by
    intro p hp
    have ⟨hp_prime, hp3, hpM, hp4k, _, _, _⟩ := (Finset.mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_pos : 0 < p := hp_prime.pos
    have hp_dvd_P2 : p ∣ P2 := Finset.dvd_prod_of_mem _ hp
    have hP2_split : P2 = p * ∏ q ∈ Qset.erase p, q :=
      (Finset.mul_prod_erase Qset id hp).symm
    let Prem : ℕ := 2 ^ ell0 * P1 * ∏ q ∈ Qset.erase p, q
    have hP_eq : P = p * Prem := by
      dsimp [P, Prem]; rw [hP2_split]; ring
    have hcop_Prem : p.Coprime Prem := by
      have h1 : p.Coprime (2 ^ ell0) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr (by omega)
      have h2 : p.Coprime P1 := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        apply Nat.Coprime.pow_right
        have hq_le : q ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
        have hq_prime := (Finset.mem_filter.mp hq).2.1
        exact (Nat.coprime_primes hp_prime hq_prime).mpr (by omega)
      have h3 : p.Coprime (∏ q ∈ Qset.erase p, q) := by
        refine Nat.Coprime.prod_right fun q hq => ?_
        have ⟨hne, hqQ⟩ := Finset.mem_erase.mp hq
        have hq_prime := (Finset.mem_filter.mp hqQ).2.1
        exact (Nat.coprime_primes hp_prime hq_prime).mpr hne.symm
      exact (h1.mul_right h2).mul_right h3
    let Jp : Finset ℕ := (Finset.Icc 1 k).filter (fun j => p ∣ 4 * j - 1)
    have hJp_card : Jp.card ≤ k / p + 1 := by
      have h4u : IsUnit (4 : ZMod p) := by
        have h2 : Nat.Coprime 2 p := by
          rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr (by omega)
        have h4c : Nat.Coprime 4 p := by
          simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_left 2
        have h4u' : IsUnit ((4 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 4 p).mpr h4c
        simpa using h4u'
      let r4 : ZMod p := (4 : ZMod p)⁻¹
      have hsub : Jp ⊆ (Finset.Icc 1 k).filter (fun j : ℕ => (j : ZMod p) = r4) := by
        intro j hj
        have ⟨hj_icc, hdvd⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_filter]
        refine ⟨hj_icc, ?_⟩
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_icc).1
        have h0 : ((4 * j - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        have hcast : ((4 * j - 1 : ℕ) : ZMod p) = 4 * (j : ZMod p) - 1 := by
          have : 1 ≤ 4 * j := by omega
          rw [Nat.cast_sub this]; push_cast; rfl
        rw [hcast, sub_eq_zero] at h0
        have hmul := congrArg (fun z : ZMod p => (4 : ZMod p)⁻¹ * z) h0
        rw [← mul_assoc, ZMod.inv_mul_of_unit _ h4u, one_mul, mul_one] at hmul
        exact hmul
      exact le_trans (Finset.card_le_card hsub) (card_cong_Icc_le hp_pos)
    have hbad_sub : badT p ⊆ Jp.biUnion (fun j =>
        (Finset.range T).filter (fun t => p ^ 2 ∣ y0 + t * P + j)) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htT, j, hj, hp2⟩
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, Finset.mem_filter.mpr ⟨htT, hp2⟩⟩
      rw [Finset.mem_filter]
      refine ⟨hj, ?_⟩
      have hp_dvd_sum : p ∣ y0 + t * P + j := dvd_trans (dvd_pow_self p (by norm_num)) hp2
      have hp_dvd_P : p ∣ P := ⟨Prem, hP_eq⟩
      have hp_dvd_y0j : p ∣ y0 + j := by
        have : y0 + t * P + j = (y0 + j) + t * P := by ring
        rw [this] at hp_dvd_sum
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_right hp_dvd_P t)).mp hp_dvd_sum
      have hp_dvd_4y01 : p ∣ 4 * y0 + 1 :=
        dvd_trans (dvd_trans hp_dvd_P2 (dvd_mul_left P2 P1)) h4y0_add1
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hEq : 4 * (y0 + j) = (4 * y0 + 1) + (4 * j - 1) := by omega
      have h4_dvd : p ∣ 4 * (y0 + j) := dvd_mul_of_dvd_right hp_dvd_y0j 4
      rw [hEq] at h4_dvd
      exact (Nat.dvd_add_right hp_dvd_4y01).mp h4_dvd
    have hfiber_le : ∀ j ∈ Jp,
        ((Finset.range T).filter (fun t => p ^ 2 ∣ y0 + t * P + j)).card ≤ T / p + 1 := by
      intro j hj
      have ⟨hj_icc, hp_4j1⟩ := Finset.mem_filter.mp hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_icc).1
      have hp_4y01 : p ∣ 4 * y0 + 1 :=
        dvd_trans (dvd_trans hp_dvd_P2 (dvd_mul_left P2 P1)) h4y0_add1
      have hp_4sum : p ∣ 4 * (y0 + j) := by
        rw [show 4 * (y0 + j) = (4 * y0 + 1) + (4 * j - 1) by omega]
        exact dvd_add hp_4y01 hp_4j1
      have hcop4 : p.Coprime 4 := by
        have h2 : p.Coprime 2 := by rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr (by omega)
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_right 2
      have hp_y0j : p ∣ y0 + j := hcop4.dvd_of_dvd_mul_left hp_4sum
      rcases hp_y0j with ⟨m0, hm0⟩
      have hPrem_u : IsUnit (Prem : ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_Prem.symm
      let rt : ZMod p := -((m0 : ZMod p) * (Prem : ZMod p)⁻¹)
      have hsub_t : (Finset.range T).filter (fun t => p ^ 2 ∣ y0 + t * P + j) ⊆
          (Finset.range T).filter (fun t : ℕ => (t : ZMod p) = rt) := by
        intro t ht
        have ⟨htT, hp2⟩ := Finset.mem_filter.mp ht
        rw [Finset.mem_filter]
        refine ⟨htT, ?_⟩
        have hEq : y0 + t * P + j = p * (m0 + t * Prem) := by
          rw [show y0 + t * P + j = (y0 + j) + t * P by ring, hm0, hP_eq]; ring
        rw [hEq, sq] at hp2
        have hp_div : p ∣ m0 + t * Prem := (Nat.mul_dvd_mul_iff_left hp_pos).mp hp2
        have hz : ((m0 + t * Prem : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_div
        push_cast at hz
        have h1 : (t : ZMod p) * (Prem : ZMod p) = -(m0 : ZMod p) := eq_neg_of_add_eq_zero_right hz
        have h2 := congrArg (fun z : ZMod p => z * (Prem : ZMod p)⁻¹) h1
        rw [mul_assoc, ZMod.mul_inv_of_unit _ hPrem_u, mul_one, neg_mul] at h2
        exact h2
      exact le_trans (Finset.card_le_card hsub_t) (card_cong_range_le hp_pos)
    calc (badT p).card
        ≤ (Jp.biUnion (fun j => (Finset.range T).filter (fun t => p ^ 2 ∣ y0 + t * P + j))).card :=
          Finset.card_le_card hbad_sub
      _ ≤ ∑ j ∈ Jp, ((Finset.range T).filter (fun t => p ^ 2 ∣ y0 + t * P + j)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Jp, (T / p + 1) := Finset.sum_le_sum hfiber_le
      _ = Jp.card * (T / p + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (k / p + 1) * (T / p + 1) := Nat.mul_le_mul_right _ hJp_card
  let allBad : Finset ℕ := Qset.biUnion badT
  have hcard_lt : (allBad.card : ℝ) < (T : ℝ) := by
    have hcard_Q : (Qset.card : ℝ) ≤ (Nat.primeCounting (4 * k) : ℝ) := by
      have hsub : Qset ⊆ (Finset.range (4 * k + 1)).filter Nat.Prime := by
        intro p hp
        have ⟨hpr, _, _, hp4k, _, _, _⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
      have hpc : ((Finset.range (4 * k + 1)).filter Nat.Prime).card = Nat.primeCounting (4 * k) := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      exact_mod_cast le_trans (Finset.card_le_card hsub) (le_of_eq hpc)
    have hsum_bad : (allBad.card : ℝ) ≤ ∑ p ∈ Qset, ((k / p + 1 : ℕ) * (T / p + 1 : ℕ) : ℝ) := by
      have h1 : allBad.card ≤ ∑ p ∈ Qset, (badT p).card := Finset.card_biUnion_le
      have h2 : ∑ p ∈ Qset, (badT p).card ≤ ∑ p ∈ Qset, (k / p + 1) * (T / p + 1) :=
        Finset.sum_le_sum hbad_card
      exact_mod_cast le_trans h1 h2
    have hterm_le : ∀ p ∈ Qset, ((k / p + 1 : ℕ) * (T / p + 1 : ℕ) : ℝ) ≤
        10 * (k : ℝ) * (T : ℝ) / M_real ^ 2 := by
      intro p hp
      have ⟨_, _, hpM, hp4k, _, _, _⟩ := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
      have hM_lt_p : M_real < (p : ℝ) := lt_of_le_of_lt hM_ge_real (by exact_mod_cast hpM)
      have hkp : ((k / p + 1 : ℕ) : ℝ) ≤ 5 * (k : ℝ) / (p : ℝ) := by
        have h1 : ((k / p : ℕ) : ℝ) ≤ (k : ℝ) / (p : ℝ) := Nat.cast_div_le
        have h2 : (1 : ℝ) ≤ 4 * (k : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos, one_mul]; exact_mod_cast (by omega : p ≤ 4 * k)
        calc ((k / p + 1 : ℕ) : ℝ) = ((k / p : ℕ) : ℝ) + 1 := by push_cast; rfl
          _ ≤ (k : ℝ) / (p : ℝ) + 4 * (k : ℝ) / (p : ℝ) := add_le_add h1 h2
          _ = 5 * (k : ℝ) / (p : ℝ) := by ring
      have hTp : ((T / p + 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) / (p : ℝ) := by
        have h1 : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) := Nat.cast_div_le
        have h2 : (1 : ℝ) ≤ (T : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos, one_mul]
          have : p ≤ T := by dsimp [T]; nlinarith
          exact_mod_cast this
        calc ((T / p + 1 : ℕ) : ℝ) = ((T / p : ℕ) : ℝ) + 1 := by push_cast; rfl
          _ ≤ (T : ℝ) / (p : ℝ) + (T : ℝ) / (p : ℝ) := add_le_add h1 h2
          _ = 2 * (T : ℝ) / (p : ℝ) := by ring
      have hmul := mul_le_mul hkp hTp (by positivity) (by positivity)
      have hprod : (5 * (k : ℝ) / (p : ℝ)) * (2 * (T : ℝ) / (p : ℝ)) =
          10 * (k : ℝ) * (T : ℝ) / (p : ℝ) ^ 2 := by ring
      rw [hprod] at hmul
      refine le_trans hmul ?_
      exact div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith))
        (pow_le_pow_left₀ (by linarith) (le_of_lt hM_lt_p) 2)
    have hle1 : (allBad.card : ℝ) ≤ (Qset.card : ℝ) * (10 * (k : ℝ) * (T : ℝ) / M_real ^ 2) := by
      calc (allBad.card : ℝ) ≤ ∑ _p ∈ Qset, (10 * (k : ℝ) * (T : ℝ) / M_real ^ 2) :=
            le_trans hsum_bad (Finset.sum_le_sum hterm_le)
        _ = (Qset.card : ℝ) * (10 * (k : ℝ) * (T : ℝ) / M_real ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlog4k_ge : Real.log (k : ℝ) ≤ Real.log (4 * (k : ℝ)) :=
      Real.log_le_log hk_pos (by linarith)
    have hM_sq : M_real ^ 2 = 10000 * (k : ℝ) ^ 2 / Real.log (k : ℝ) := by
      rw [hM_eq, div_pow, Real.sq_sqrt (le_of_lt hlog_pos)]; ring
    have hle2 : (2 * (4 * (k : ℝ)) / Real.log (4 * (k : ℝ))) *
        (10 * (k : ℝ) * (T : ℝ) / M_real ^ 2) ≤ (80 / 10000 : ℝ) * (T : ℝ) := by
      rw [hM_sq]
      have h1 : 2 * (4 * (k : ℝ)) / Real.log (4 * (k : ℝ)) ≤ 8 * (k : ℝ) / Real.log (k : ℝ) := by
        rw [show 2 * (4 * (k : ℝ)) = 8 * (k : ℝ) by ring]
        exact div_le_div_of_nonneg_left (by positivity) hlog_pos hlog4k_ge
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 10 * (k : ℝ) * (T : ℝ) / (10000 * (k : ℝ) ^ 2 / Real.log (k : ℝ)))
      have h3 : (8 * (k : ℝ) / Real.log (k : ℝ)) *
          (10 * (k : ℝ) * (T : ℝ) / (10000 * (k : ℝ) ^ 2 / Real.log (k : ℝ))) =
          (80 / 10000 : ℝ) * (T : ℝ) := by
        field_simp [ne_of_gt hlog_pos, ne_of_gt hk_pos]; ring
      linarith
    have hT_posR : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
    have hle3 : (allBad.card : ℝ) ≤ (80 / 10000 : ℝ) * (T : ℝ) :=
      le_trans hle1 (le_trans (mul_le_mul_of_nonneg_right (le_trans hcard_Q hpi4k) (by positivity)) hle2)
    linarith
  have hcard_nat : allBad.card < T := by exact_mod_cast hcard_lt
  have hne : ((Finset.range T) \ allBad).Nonempty := by
    have hsub : allBad ⊆ Finset.range T := by
      intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨p, _, htp⟩
      exact (Finset.mem_filter.mp htp).1
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card this
    rw [Finset.card_range] at this; omega
  obtain ⟨t, ht⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_range] at ht
  refine ⟨t, ht.1, fun p hp j hj hdvd => ht.2 ?_⟩
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht.1, j, hj, hdvd⟩⟩

private lemma dekkm_no_s2s {k M y : ℕ}
    (hy_dvd2 : 2 ^ ell0 ∣ y)
    (h4y1 : (∏ p ∈ smallPset M, p ^ expBfn k p) * (∏ p ∈ QsetDef k M, p) ∣ 4 * y + 1)
    (ht_good : ∀ p ∈ QsetDef k M, ∀ j ∈ Finset.Icc 1 k, ¬ p ^ 2 ∣ y + j) :
    ∀ j ∈ Finset.Icc 1 k, ¬ IsSumTwoSquares (y + j) := by
  classical
  let smallP := smallPset M
  let expB := expBfn k
  let P1 := ∏ p ∈ smallP, p ^ expB p
  let Qset := QsetDef k M
  let P2 := ∏ p ∈ Qset, p
  let Modd := P1 * P2
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have h4j1_mod : (4 * j - 1) % 4 = 3 := by omega
  obtain ⟨p, hp_prime, hp3, hp_dvd, hp_odd⟩ := exists_prime_three_mod_four_odd_val h4j1_mod
  have hp_le_4k : p ≤ 4 * k := le_trans (Nat.le_of_dvd (by omega) hp_dvd) (by omega)
  by_cases hpM : p ≤ M
  · have hp_mem : p ∈ smallP := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hpM⟩, hp_prime, hp3⟩
    have hpe_dvd : p ^ expB p ∣ Modd := dvd_trans (Finset.dvd_prod_of_mem (fun q => q ^ expB q) hp_mem) (dvd_mul_right P1 P2)
    have hpe_4y1 : p ^ expB p ∣ 4 * y + 1 := dvd_trans hpe_dvd h4y1
    have hpe_gt : 4 * j - 1 < p ^ expB p :=
      lt_of_le_of_lt (by omega : 4 * j - 1 ≤ 4 * k) (Nat.lt_pow_succ_log_self hp_prime.one_lt (4 * k))
    have hval_lt : padicValNat p (4 * j - 1) < expB p := by
      have hpow_dvd : p ^ padicValNat p (4 * j - 1) ∣ 4 * j - 1 := pow_padicValNat_dvd
      have hle := Nat.le_of_dvd (by omega) hpow_dvd
      by_contra hge; push Not at hge
      have := Nat.pow_le_pow_right hp_prime.one_le hge
      omega
    have hval_eq : padicValNat p (4 * (y + j)) = padicValNat p (4 * j - 1) := by
      have h4sum : 4 * (y + j) = (4 * y + 1) + (4 * j - 1) := by omega
      rw [h4sum]
      have : Fact p.Prime := ⟨hp_prime⟩
      have hv1 : expB p ≤ padicValNat p (4 * y + 1) :=
        (padicValNat_dvd_iff_le (by omega)).mp hpe_4y1
      set e := padicValNat p (4 * j - 1)
      have hpe_B : p ^ e ∣ 4 * j - 1 := pow_padicValNat_dvd
      have hpe1_nB : ¬ p ^ (e + 1) ∣ 4 * j - 1 := by
        intro hdvd
        have := (padicValNat_dvd_iff_le (by omega)).mp hdvd; omega
      have hpe1_A : p ^ (e + 1) ∣ 4 * y + 1 :=
        dvd_trans (pow_dvd_pow p (by omega : e + 1 ≤ expB p)) hpe_4y1
      have hpe_AB : p ^ e ∣ (4 * y + 1) + (4 * j - 1) :=
        dvd_add (dvd_trans (pow_dvd_pow p (Nat.le_succ e)) hpe1_A) hpe_B
      have hpe1_nAB : ¬ p ^ (e + 1) ∣ (4 * y + 1) + (4 * j - 1) := by
        intro hdvd
        exact hpe1_nB ((Nat.dvd_add_right hpe1_A).mp hdvd)
      have hge_e : e ≤ padicValNat p ((4 * y + 1) + (4 * j - 1)) :=
        (padicValNat_dvd_iff_le (by omega)).mp hpe_AB
      have hlt_e1 : padicValNat p ((4 * y + 1) + (4 * j - 1)) < e + 1 := by
        by_contra hge; push Not at hge
        exact hpe1_nAB ((padicValNat_dvd_iff_le (by omega)).mpr hge)
      omega
    have hval_yj : padicValNat p (y + j) = padicValNat p (4 * j - 1) := by
      have : Fact p.Prime := ⟨hp_prime⟩
      have h4 : padicValNat p 4 = 0 := padicValNat.eq_zero_of_not_dvd (fun h => by
        have hp_le := Nat.le_of_dvd (by norm_num) h
        have hp3' : p = 3 := by omega
        subst hp3'
        norm_num at h)
      have hmul := padicValNat.mul (p := p) (by norm_num : 4 ≠ 0) (by omega : y + j ≠ 0)
      rw [h4, zero_add] at hmul
      rw [← hmul, hval_eq]
    exact not_isSumTwoSquares_of_odd_padicValNat (by omega) hp_prime hp3 (hval_yj ▸ hp_odd)
  · push Not at hpM
    by_cases hpQ : p ∈ Qset
    · have hp_dvd_P2 : p ∣ P2 := Finset.dvd_prod_of_mem _ hpQ
      have hp_dvd_Modd : p ∣ Modd := dvd_trans hp_dvd_P2 (dvd_mul_left P2 P1)
      have hp_4y1 : p ∣ 4 * y + 1 := dvd_trans hp_dvd_Modd h4y1
      have hp_4sum : p ∣ 4 * (y + j) := by
        rw [show 4 * (y + j) = (4 * y + 1) + (4 * j - 1) by omega]
        exact dvd_add hp_4y1 hp_dvd
      have hcop4 : p.Coprime 4 := by
        have h2 : p.Coprime 2 := by rw [Nat.coprime_two_right]; exact Nat.odd_iff.mpr (by omega)
        simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2.pow_right 2
      have hp_yj : p ∣ y + j := hcop4.dvd_of_dvd_mul_left hp_4sum
      have hp2_nyj : ¬ p ^ 2 ∣ y + j := ht_good p hpQ j hj
      have hval1 : padicValNat p (y + j) = 1 := by
        have : Fact p.Prime := ⟨hp_prime⟩
        have hge1 : 1 ≤ padicValNat p (y + j) :=
          (padicValNat_dvd_iff_le (by omega)).mp (by simpa using hp_yj)
        have hlt2 : padicValNat p (y + j) < 2 := by
          by_contra hge; push Not at hge
          exact hp2_nyj ((padicValNat_dvd_iff_le (by omega)).mpr hge)
        omega
      exact not_isSumTwoSquares_of_odd_padicValNat (by omega) hp_prime hp3 (by rw [hval1]; exact odd_one)
    · have hnotQ : ¬ inQpred k M p := fun h => hpQ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le_4k⟩, h⟩)
      rcases hp_dvd with ⟨m, hm_eq⟩
      have hm_mod4 : m % 4 = 1 := by
        have h1 := congrArg (· % 4) hm_eq
        rw [h4j1_mod, Nat.mul_mod, hp3] at h1
        have : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases this with h | h | h | h
        · simp [h] at h1
        · exact h
        · simp [h] at h1
        · simp [h] at h1
      have hmp_lt : m * p < 4 * k := by rw [mul_comm]; omega
      have hclose : ∀ s ∈ Sset ell0, ((4 * j - 1 : ℕ) : ZMod Q0) = tauZ s → ¬ IsSumTwoSquares (y + j) := by
        intro s hs hcong
        apply not_isSumTwoSquares_of_mod_Sset hy_dvd2 hs
        have hs1 := (mem_Sset_iff.mp hs).1
        have hslt := Sset_lt hs
        have hval := congrArg ZMod.val hcong
        dsimp only [tauZ] at hval
        have h2e : 2 ^ ell0 = 16384 := rfl
        have hQ0 : Q0 = 65536 := rfl
        have hltQ : 4 * s - 1 < Q0 := by rw [h2e] at hslt; rw [hQ0]; omega
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hltQ] at hval
        have hdiv := Nat.div_add_mod (4 * j - 1) Q0
        rw [hval, hQ0] at hdiv
        have h3 : j = s + ((4 * j - 1) / Q0) * 2 ^ ell0 := by rw [hQ0, h2e]; omega
        rw [h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hslt]
      have hdisj : ((p : ZMod Q0) ∈ Aset ∧ 4 * k < 5 * p) ∨
          ((p : ZMod Q0) ∈ Bset ∧ 4 * k < 9 * p) ∨
          ((p : ZMod Q0) ∈ Cset ∧ 4 * k < 13 * p) := by
        by_contra hnone
        push Not at hnone
        rcases hnone with ⟨hA, hB, hC⟩
        exact hnotQ ⟨hp_prime, hp3, hpM, hp_le_4k,
          fun h => not_lt.mpr (hA h.1) h.2,
          fun h => not_lt.mpr (hB h.1) h.2,
          fun h => not_lt.mpr (hC h.1) h.2⟩
      rcases hdisj with ⟨hpA, h5p⟩ | ⟨hpB, h9p⟩ | ⟨hpC, h13p⟩
      · have hm5 : m < 5 := by
          by_contra hge; push Not at hge
          have := Nat.mul_le_mul_right p hge
          omega
        have hm1 : m = 1 := by omega
        rcases Finset.mem_image.mp hpA with ⟨s, hs, hps⟩
        apply hclose s hs
        rw [hm_eq, hm1, mul_one]; exact hps.symm
      · rcases Finset.mem_image.mp hpB with ⟨u, hu, hpu⟩
        have hm9 : m < 9 := by
          by_contra hge; push Not at hge
          have := Nat.mul_le_mul_right p hge
          omega
        have hm15 : m = 1 ∨ m = 5 := by omega
        rcases hm15 with rfl | rfl
        · apply hclose u (Uset_subset_Sset (by norm_num [ell0]) hu)
          rw [hm_eq, mul_one]; exact hpu.symm
        · let s := (5 * u - 1) % 2 ^ ell0
          have hs : s ∈ Sset ell0 := Uset_mul_five_mem_Sset (by norm_num [ell0]) hu
          apply hclose s hs
          rw [hm_eq, Nat.cast_mul, ← hpu]
          dsimp only [tauZ, s]
          have hu1 := (Uset_lt (by norm_num [ell0]) hu).1
          have hs1 := (mem_Sset_iff.mp hs).1
          apply ZMod.val_injective
          have hpow : Q0 = 4 * 2 ^ ell0 := by norm_num [Q0, ell0]
          set q5 := (5 * u - 1) / 2 ^ ell0
          set r5 := (5 * u - 1) % 2 ^ ell0
          have hdiv : 2 ^ ell0 * q5 + r5 = 5 * u - 1 := Nat.div_add_mod (5 * u - 1) (2 ^ ell0)
          have h4mul : q5 * Q0 + 4 * r5 = 4 * (5 * u - 1) := by rw [hpow]; linarith
          have h5_eq : (4 * u - 1) * 5 = (4 * r5 - 1) + q5 * Q0 := by omega
          rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, h5_eq, Nat.add_mul_mod_self_right]
      · rcases Finset.mem_image.mp hpC with ⟨w, hw, hpw⟩
        have hm13 : m < 13 := by
          by_contra hge; push Not at hge
          have := Nat.mul_le_mul_right p hge
          omega
        have hm159 : m = 1 ∨ m = 5 ∨ m = 9 := by omega
        have hwU : w ∈ Uset ell0 := Wset_subset_Uset (by norm_num [ell0]) hw
        rcases hm159 with rfl | rfl | rfl
        · apply hclose w (Uset_subset_Sset (by norm_num [ell0]) hwU)
          rw [hm_eq, mul_one]; exact hpw.symm
        · let s := (5 * w - 1) % 2 ^ ell0
          have hs : s ∈ Sset ell0 := Uset_mul_five_mem_Sset (by norm_num [ell0]) hwU
          apply hclose s hs
          rw [hm_eq, Nat.cast_mul, ← hpw]
          dsimp only [tauZ, s]
          have hw1 := (Uset_lt (by norm_num [ell0]) hwU).1
          have hs1 := (mem_Sset_iff.mp hs).1
          apply ZMod.val_injective
          have hpow : Q0 = 4 * 2 ^ ell0 := by norm_num [Q0, ell0]
          set q5 := (5 * w - 1) / 2 ^ ell0
          set r5 := (5 * w - 1) % 2 ^ ell0
          have hdiv : 2 ^ ell0 * q5 + r5 = 5 * w - 1 := Nat.div_add_mod (5 * w - 1) (2 ^ ell0)
          have h4mul : q5 * Q0 + 4 * r5 = 4 * (5 * w - 1) := by rw [hpow]; linarith
          have h5_eq : (4 * w - 1) * 5 = (4 * r5 - 1) + q5 * Q0 := by omega
          rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, h5_eq, Nat.add_mul_mod_self_right]
        · let s := (9 * w - 2) % 2 ^ ell0
          have hs : s ∈ Sset ell0 := Wset_mul_nine_mem_Sset (by norm_num [ell0]) hw
          apply hclose s hs
          rw [hm_eq, Nat.cast_mul, ← hpw]
          dsimp only [tauZ, s]
          have hw1 := (Wset_lt (by norm_num [ell0]) hw).1
          have hs1 := (mem_Sset_iff.mp hs).1
          apply ZMod.val_injective
          have hpow : Q0 = 4 * 2 ^ ell0 := by norm_num [Q0, ell0]
          set q9 := (9 * w - 2) / 2 ^ ell0
          set r9 := (9 * w - 2) % 2 ^ ell0
          have hdiv : 2 ^ ell0 * q9 + r9 = 9 * w - 2 := Nat.div_add_mod (9 * w - 2) (2 ^ ell0)
          have h4mul : q9 * Q0 + 4 * r9 = 4 * (9 * w - 2) := by rw [hpow]; linarith
          have h9_eq : (4 * w - 1) * 9 = (4 * r9 - 1) + q9 * Q0 := by omega
          rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, h9_eq, Nat.add_mul_mod_self_right]

private lemma dekkm_log_P2_le {k M : ℕ} {X_th : ℝ}
    (hk_pos : (0 : ℝ) < k) (hXth : X_th ≤ 4 * (k : ℝ) / 13)
    (hX_th : ∀ x : ℝ, X_th ≤ x → ∀ r ∈ R3set, thetaAP Q0 r x ≤ (cAP Q0 + (1 / 1000000 : ℝ) / (2 ^ (ell0 + 2))) * x) :
    Real.log ((∏ p ∈ QsetDef k M, p : ℕ) : ℝ) ≤ (449 / 390 + 0.0002 : ℝ) * (k : ℝ) := by
  classical
  let Qset := QsetDef k M
  let P2 := ∏ p ∈ Qset, p
  let η : ℝ := 1 / 1000000
  have hsum_P2 : Real.log (P2 : ℝ) = ∑ p ∈ Qset, Real.log (p : ℝ) := by
    dsimp [P2]
    rw [Nat.cast_prod, Real.log_prod (fun p hp =>
      Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero)]
  have hmap : ∀ p ∈ Qset, (p : ZMod Q0) ∈ R3set := by
    intro p hp
    have hp3 := (Finset.mem_filter.mp hp).2.2.1
    simp only [R3set, Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast]
    have hQ4 : 4 ∣ Q0 := by norm_num [Q0, ell0]
    have : (p % Q0) % 4 = p % 4 := Nat.mod_mod_of_dvd p hQ4
    omega
  rw [hsum_P2, ← Finset.sum_fiberwise_of_maps_to hmap]
  let cut (r : ZMod Q0) : ℝ :=
    if r ∈ Cset then 4 * (k : ℝ) / 13
    else if r ∈ Bset then 4 * (k : ℝ) / 9
    else if r ∈ Aset then 4 * (k : ℝ) / 5
    else 4 * (k : ℝ)
  have hfiber : ∀ r ∈ R3set,
      ∑ p ∈ Qset.filter (fun p : ℕ => (p : ZMod Q0) = r), Real.log (p : ℝ) ≤ thetaAP Q0 r (cut r) := by
    intro r hr
    unfold thetaAP
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1))
    intro p hp
    have ⟨hpQ, hpr⟩ := Finset.mem_filter.mp hp
    have ⟨hp_pr, _, _, hp4k, hnoA, hnoB, hnoC⟩ := (Finset.mem_filter.mp hpQ).2
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp_pr.one_le, ?_⟩, hp_pr, hpr⟩
    rw [Nat.le_floor_iff (by dsimp [cut]; split_ifs <;> positivity)]
    dsimp [cut]
    split_ifs with hC hB hA
    · have hle : 13 * p ≤ 4 * k := by
        by_contra hgt; push Not at hgt; exact hnoC ⟨hpr.symm ▸ hC, hgt⟩
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 13)]
      have : (p : ℝ) * 13 ≤ 4 * (k : ℝ) := by exact_mod_cast (by linarith : p * 13 ≤ 4 * k)
      exact this
    · have hle : 9 * p ≤ 4 * k := by
        by_contra hgt; push Not at hgt; exact hnoB ⟨hpr.symm ▸ hB, hgt⟩
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 9)]
      have : (p : ℝ) * 9 ≤ 4 * (k : ℝ) := by exact_mod_cast (by linarith : p * 9 ≤ 4 * k)
      exact this
    · have hle : 5 * p ≤ 4 * k := by
        by_contra hgt; push Not at hgt; exact hnoA ⟨hpr.symm ▸ hA, hgt⟩
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
      have : (p : ℝ) * 5 ≤ 4 * (k : ℝ) := by exact_mod_cast (by linarith : p * 5 ≤ 4 * k)
      exact this
    · exact_mod_cast hp4k
  have htheta_cut : ∀ r ∈ R3set, thetaAP Q0 r (cut r) ≤ (cAP Q0 + η / (2 ^ (ell0 + 2))) * cut r := by
    intro r hr
    apply hX_th (cut r) _ r hr
    dsimp [cut]; split_ifs <;> linarith
  have hsum_cut : ∑ r ∈ R3set, cut r =
      (((R3set \ Aset).card : ℝ) * 4 + ((Aset \ Bset).card : ℝ) * (4 / 5) +
       ((Bset \ Cset).card : ℝ) * (4 / 9) + (Cset.card : ℝ) * (4 / 13)) * (k : ℝ) := by
    have hpart1 : R3set = (R3set \ Aset) ∪ Aset := (Finset.sdiff_union_of_subset Aset_subset_R3set).symm
    have hpart2 : Aset = (Aset \ Bset) ∪ Bset := (Finset.sdiff_union_of_subset Bset_subset_Aset).symm
    have hpart3 : Bset = (Bset \ Cset) ∪ Cset := (Finset.sdiff_union_of_subset Cset_subset_Bset).symm
    have hsplit : ∑ r ∈ R3set, cut r =
        (∑ r ∈ R3set \ Aset, cut r) + ((∑ r ∈ Aset \ Bset, cut r) +
          ((∑ r ∈ Bset \ Cset, cut r) + ∑ r ∈ Cset, cut r)) := by
      have s1 : ∑ r ∈ R3set, cut r = (∑ r ∈ R3set \ Aset, cut r) + ∑ r ∈ Aset, cut r := by
        conv_lhs => rw [hpart1]
        exact Finset.sum_union Finset.sdiff_disjoint
      have s2 : ∑ r ∈ Aset, cut r = (∑ r ∈ Aset \ Bset, cut r) + ∑ r ∈ Bset, cut r := by
        conv_lhs => rw [hpart2]
        exact Finset.sum_union Finset.sdiff_disjoint
      have s3 : ∑ r ∈ Bset, cut r = (∑ r ∈ Bset \ Cset, cut r) + ∑ r ∈ Cset, cut r := by
        conv_lhs => rw [hpart3]
        exact Finset.sum_union Finset.sdiff_disjoint
      linarith
    have h1 : ∑ r ∈ R3set \ Aset, cut r = ((R3set \ Aset).card : ℝ) * (4 * (k : ℝ)) := by
      rw [Finset.sum_congr rfl (g := fun _ => 4 * (k : ℝ)) (fun r hr => by
        have hna : r ∉ Aset := (Finset.mem_sdiff.mp hr).2
        have hnb : r ∉ Bset := fun h => hna (Bset_subset_Aset h)
        have hnc : r ∉ Cset := fun h => hnb (Cset_subset_Bset h)
        dsimp only [cut]; rw [if_neg hnc, if_neg hnb, if_neg hna]), Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ r ∈ Aset \ Bset, cut r = ((Aset \ Bset).card : ℝ) * (4 * (k : ℝ) / 5) := by
      rw [Finset.sum_congr rfl (g := fun _ => 4 * (k : ℝ) / 5) (fun r hr => by
        have ⟨ha, hnb⟩ := Finset.mem_sdiff.mp hr
        have hnc : r ∉ Cset := fun h => hnb (Cset_subset_Bset h)
        dsimp only [cut]; rw [if_neg hnc, if_neg hnb, if_pos ha]), Finset.sum_const, nsmul_eq_mul]
    have h3 : ∑ r ∈ Bset \ Cset, cut r = ((Bset \ Cset).card : ℝ) * (4 * (k : ℝ) / 9) := by
      rw [Finset.sum_congr rfl (g := fun _ => 4 * (k : ℝ) / 9) (fun r hr => by
        have ⟨hb, hnc⟩ := Finset.mem_sdiff.mp hr
        dsimp only [cut]; rw [if_neg hnc, if_pos hb]), Finset.sum_const, nsmul_eq_mul]
    have h4 : ∑ r ∈ Cset, cut r = (Cset.card : ℝ) * (4 * (k : ℝ) / 13) := by
      rw [Finset.sum_congr rfl (g := fun _ => 4 * (k : ℝ) / 13) (fun r hr => by
        dsimp only [cut]; rw [if_pos hr]), Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, h1, h2, h3, h4]; ring
  calc ∑ r ∈ R3set, ∑ p ∈ Qset.filter (fun p : ℕ => (p : ZMod Q0) = r), Real.log (p : ℝ)
      ≤ ∑ r ∈ R3set, thetaAP Q0 r (cut r) := Finset.sum_le_sum hfiber
    _ ≤ ∑ r ∈ R3set, (cAP Q0 + η / (2 ^ (ell0 + 2))) * cut r := Finset.sum_le_sum htheta_cut
    _ = (cAP Q0 + η / (2 ^ (ell0 + 2))) * ∑ r ∈ R3set, cut r := (Finset.mul_sum _ _ _).symm
    _ = (cAP Q0 + η / (2 ^ (ell0 + 2))) *
          ((((R3set \ Aset).card : ℝ) * 4 + ((Aset \ Bset).card : ℝ) * (4 / 5) +
            ((Bset \ Cset).card : ℝ) * (4 / 9) + (Cset.card : ℝ) * (4 / 13)) * (k : ℝ)) := by
          rw [hsum_cut]
    _ ≤ (449 / 390 + 0.0002 : ℝ) * (k : ℝ) := by
          rw [R3set_sdiff_Aset_card, Aset_sdiff_Bset_card, Bset_sdiff_Cset_card, Cset_card_real]
          unfold cAP
          rw [Q0_totient, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right dekkm_const_le (le_of_lt hk_pos)

private lemma dekkm_log_P1_le {k M : ℕ} {X_pi M_real : ℝ}
    (hk1000 : 1000 ≤ k) (hM_ge16 : 16 ≤ M) (hM_lt_4k : M < 4 * k)
    (hXpi : X_pi ≤ M_real) (hM16 : (16 : ℝ) ≤ M_real)
    (hM_ge_real : M_real ≤ (M : ℝ)) (hM_le_real : (M : ℝ) ≤ M_real + 1)
    (hM_small : 8 * (M_real + 1) ≤ (0.0001 : ℝ) * (k : ℝ))
    (hlogM_half : Real.log (4 * (k : ℝ)) ≤ 2 * Real.log M_real)
    (hX_pi : ∀ x : ℝ, X_pi ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * x / Real.log x) :
    Real.log ((∏ p ∈ smallPset M, p ^ expBfn k p : ℕ) : ℝ) ≤ (0.0001 : ℝ) * (k : ℝ) := by
  let smallP := smallPset M
  let expB := expBfn k
  let P1 := ∏ p ∈ smallP, p ^ expB p
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h1 : Real.log (P1 : ℝ) = ∑ p ∈ smallP, (expB p : ℝ) * Real.log (p : ℝ) := by
    dsimp [P1]
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have hp_pr := (Finset.mem_filter.mp hp).2.1
      exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hp_pr.ne_zero))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hterm : ∀ p ∈ smallP, (expB p : ℝ) * Real.log (p : ℝ) ≤ 2 * Real.log (4 * (k : ℝ)) := by
    intro p hp
    have hp_pr := (Finset.mem_filter.mp hp).2.1
    have hp_le : p ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hpow_le : (p : ℝ) ^ (Nat.log p (4 * k)) ≤ 4 * (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : 4 * k ≠ 0)
    have hlog1 : (Nat.log p (4 * k) : ℝ) * Real.log (p : ℝ) ≤ Real.log (4 * (k : ℝ)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp_pr.pos) _) hpow_le
    have hlog2 : Real.log (p : ℝ) ≤ Real.log (4 * (k : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hp_pr.pos) (by exact_mod_cast le_trans hp_le (le_of_lt hM_lt_4k))
    dsimp [expB, expBfn]; push_cast; linarith
  have hcard_sm : (smallP.card : ℝ) ≤ (Nat.primeCounting M : ℝ) := by
    have hsub : smallP ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
      intro p hp
      have ⟨h1, hpr, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp h1).2; omega), hpr⟩
    have hpc : ((Finset.range (M + 1)).filter Nat.Prime).card = Nat.primeCounting M := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    exact_mod_cast le_trans (Finset.card_le_card hsub) (le_of_eq hpc)
  have hpiM : (Nat.primeCounting M : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
    have hge : X_pi ≤ (M : ℝ) := le_trans hXpi hM_ge_real
    have hfl : ⌊(M : ℝ)⌋₊ = M := by exact_mod_cast Nat.floor_natCast M
    have := hX_pi (M : ℝ) hge
    rwa [hfl] at this
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hlogM_ge : Real.log (4 * (k : ℝ)) / 2 ≤ Real.log (M : ℝ) := by
    have := Real.log_le_log (by linarith : 0 < M_real) hM_ge_real
    linarith
  have hlog4k_pos : 0 < Real.log (4 * (k : ℝ)) := Real.log_pos (by linarith)
  calc Real.log (P1 : ℝ) = ∑ p ∈ smallP, (expB p : ℝ) * Real.log (p : ℝ) := h1
    _ ≤ ∑ _p ∈ smallP, (2 * Real.log (4 * (k : ℝ))) := Finset.sum_le_sum hterm
    _ = (smallP.card : ℝ) * (2 * Real.log (4 * (k : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (M : ℝ) / Real.log (M : ℝ)) * (2 * Real.log (4 * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_trans hcard_sm hpiM) (by linarith)
    _ ≤ (2 * (M : ℝ) / (Real.log (4 * (k : ℝ)) / 2)) * (2 * Real.log (4 * (k : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) hlogM_ge
    _ = 8 * (M : ℝ) := by
        have hlog4k_ne : Real.log (4 * (k : ℝ)) ≠ 0 := ne_of_gt hlog4k_pos
        field_simp [hlog4k_ne]; ring
    _ ≤ (0.0001 : ℝ) * (k : ℝ) := by linarith

/-- Core DEKKM22 gap theorem: for every `ε > 0`, `∃ᶠ k, (0.868 - ε) * log(a k) ≤ gap k`. -/
private lemma dekkm_bound :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ k : ℕ in atTop, (0.868 - ε) * Real.log (a k) ≤ (gap k : ℝ) := by
  classical
  intro ε hε
  -- Target constant C0: 449/390 + 2^(-12) < 1.1516 < 1 / 0.8682
  -- So for any ε > 0, let δ_c > 0 small enough that (1.1517 + δ_c) * (0.868 - ε) < 1!
  have hconst_gap : (0.868 : ℝ) * (449 / 390 + 0.0005 : ℝ) < 1 := by norm_num
  let η : ℝ := 1 / 1000000
  have hη : 0 < η := by norm_num [η]
  -- Simultaneously apply thetaAP_eventually_le to all r ∈ R3set
  have htheta_all : ∀ᶠ x : ℝ in atTop, ∀ r ∈ R3set, thetaAP Q0 r x ≤ (cAP Q0 + η / (2 ^ (ell0 + 2))) * x := by
    have hfin : ∀ r ∈ R3set, ∀ᶠ x : ℝ in atTop, thetaAP Q0 r x ≤ (cAP Q0 + η / (2 ^ (ell0 + 2))) * x :=
      fun r hr => thetaAP_eventually_le (isUnit_of_mem_R3set hr) (by positivity)
    exact (Filter.eventually_all_finset R3set).mpr hfin
  -- Chebyshev prime counting bound: π(x) ≤ 2 * x / log x eventually
  have hpi_ev : ∀ᶠ x : ℝ in atTop, (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * x / Real.log x := by
    have h1 := Chebyshev.eventually_primeCounting_le (ε := 2 - Real.log 4) (by
      have : Real.log 4 < 2 := by
        have h4 : (4 : ℝ) < Real.exp 2 := by
          have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
          nlinarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4
      linarith)
    filter_upwards [h1] with x hx
    linarith [show (Real.log 4 + (2 - Real.log 4)) * x / Real.log x = 2 * x / Real.log x by ring]
  -- Extract thresholds in ℕ
  rw [Filter.eventually_atTop] at htheta_all hpi_ev
  obtain ⟨X_th, hX_th⟩ := htheta_all
  obtain ⟨X_pi, hX_pi⟩ := hpi_ev
  -- Also need k large so M = ⌈100 * k / sqrt(log k)⌉ satisfies:
  --   4k / 13 ≥ max X_th 1, M ≥ max X_pi 16, log M ≥ log(4k) / 2,
  --   5 * M ≤ 0.0001 * k, 2 * log k + 14 * log 2 ≤ 0.0001 * k
  have hlog_div_sqrt : Tendsto (fun k : ℕ => (1 : ℝ) / Real.sqrt (Real.log (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hlog_div_k : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have hsqrt_div_k : Tendsto (fun k : ℕ => Real.sqrt (Real.log (k : ℝ)) / (k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ hlog_div_k
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hlog1 : 1 ≤ Real.log (k : ℝ) := by
      have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : Real.exp 1 ≤ (k : ℝ) := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))) h3
      exact (Real.le_log_iff_exp_le (by positivity)).mpr this
    have hsq : Real.sqrt (Real.log (k : ℝ)) ≤ Real.log (k : ℝ) := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    exact div_le_div_of_nonneg_right hsq (Nat.cast_nonneg k)
  rw [Filter.frequently_atTop]
  intro K₀
  -- Choose a sufficiently large gap length k ≥ max K₀ 100
  have hev_k : ∀ᶠ k : ℕ in atTop,
      K₀ ≤ k ∧ 1000 ≤ k ∧
      X_th ≤ (4 * (k : ℝ)) / 13 ∧
      X_pi ≤ 100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) ∧
      (16 : ℝ) ≤ 100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) ∧
      100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) + 1 ≤ (4 * (k : ℝ)) / 13 ∧
      8 * (100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) + 1) ≤ (0.0001 : ℝ) * (k : ℝ) ∧
      2 * Real.log (k : ℝ) + (ell0 : ℝ) * Real.log 2 ≤ (0.0001 : ℝ) * (k : ℝ) ∧
      Real.log (4 * (k : ℝ)) ≤ 2 * Real.log (100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) := by
    have h1 : ∀ᶠ k : ℕ in atTop, 1 / Real.sqrt (Real.log (k : ℝ)) < 1 / 10000000 :=
      hlog_div_sqrt.eventually (Iio_mem_nhds (by norm_num))
    have h2 : ∀ᶠ k : ℕ in atTop, Real.log (k : ℝ) / (k : ℝ) < 1 / 100000 :=
      hlog_div_k.eventually (Iio_mem_nhds (by norm_num))
    have h3 : ∀ᶠ k : ℕ in atTop, Real.sqrt (Real.log (k : ℝ)) / (k : ℝ) < 1 / (max X_pi 16 + 1) :=
      hsqrt_div_k.eventually (Iio_mem_nhds (by positivity))
    have h4 : ∀ᶠ k : ℕ in atTop, 4 * (k : ℝ) ≤ (100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ))) ^ 2 := by
      filter_upwards [eventually_ge_atTop 10, h2] with k hk h2k
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
      rw [div_pow, Real.sq_sqrt (le_of_lt hlog_pos), le_div_iff₀ hlog_pos]
      have hlk : Real.log (k : ℝ) < (k : ℝ) / 100000 := by
        have := (div_lt_iff₀ hk0).mp h2k; linarith
      nlinarith
    filter_upwards [eventually_ge_atTop K₀, eventually_ge_atTop (max 1000000 (⌈(13 * max X_th 1) / 4⌉₊ + 1)),
      h1, h2, h3, h4] with k hk0 hkbig h1k h2k h3k h4k
    have hk1000 : 1000 ≤ k := le_trans (by norm_num) (le_trans (le_max_left _ _) hkbig)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hsqrt_pos : 0 < Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    have hXth : X_th ≤ 4 * (k : ℝ) / 13 := by
      have h1' : (13 * max X_th 1) / 4 ≤ (k : ℝ) := by
        have hceil := Nat.le_ceil ((13 * max X_th 1) / 4)
        have hle : (⌈(13 * max X_th 1) / 4⌉₊ : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast le_trans (by omega) (le_trans (le_max_right _ _) hkbig)
        linarith
      linarith [le_max_left X_th 1]
    have hM_ge : max X_pi 16 ≤ 100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) := by
      have hpos_m : 0 < max X_pi 16 + 1 := by positivity
      have h3' := (div_lt_iff₀ hk_pos).mp h3k
      have h3'' : (max X_pi 16 + 1) * Real.sqrt (Real.log (k : ℝ)) < (k : ℝ) := by
        have := mul_lt_mul_of_pos_left h3' hpos_m
        field_simp [ne_of_gt hpos_m] at this
        linarith
      rw [le_div_iff₀ hsqrt_pos]; nlinarith
    have h1_mul : (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) < (k : ℝ) / 10000000 := by
      have := mul_lt_mul_of_pos_left h1k hk_pos
      rwa [mul_one_div, mul_one_div] at this
    have h1_mul' : 100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) < (k : ℝ) / 100000 := by
      rw [mul_div_assoc]; linarith
    have h2_mul : Real.log (k : ℝ) < (k : ℝ) / 100000 := by
      have := (div_lt_iff₀ hk_pos).mp h2k; linarith
    have hlog2_lt : Real.log 2 < 1 := by
      have : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
    have hk_bigR : (1000000 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hkbig
    refine ⟨hk0, hk1000, hXth, le_trans (le_max_left _ _) hM_ge, le_trans (le_max_right _ _) hM_ge,
      by linarith, by linarith, by dsimp [ell0]; linarith, ?_⟩
    have hM_pos : 0 < 100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ)) := by positivity
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
    exact Real.log_le_log (by positivity) h4k
  obtain ⟨k, hk0, hk1000, hXth, hXpi, hM16, hM_lt_4k13, hM_small, hlog_small, hlogM_half⟩ := hev_k.exists
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let M_real : ℝ := 100 * (k : ℝ) / Real.sqrt (Real.log (k : ℝ))
  let M : ℕ := ⌈M_real⌉₊
  have hM_ge_real : M_real ≤ (M : ℝ) := Nat.le_ceil M_real
  have hM_le_real : (M : ℝ) ≤ M_real + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
  have hM_ge16 : 16 ≤ M := by
    have : (16 : ℝ) ≤ (M : ℝ) := le_trans hM16 hM_ge_real
    exact_mod_cast this
  have hM_lt_4k : M < 4 * k := by
    have : (M : ℝ) < 4 * (k : ℝ) := by linarith
    exact_mod_cast this
  -- Small primes p ≤ M with p % 4 = 3
  let smallP : Finset ℕ := smallPset M
  let expB (p : ℕ) : ℕ := expBfn k p
  let P1 : ℕ := ∏ p ∈ smallP, p ^ expB p
  let Qset : Finset ℕ := QsetDef k M
  let P2 : ℕ := ∏ p ∈ Qset, p
  let Modd : ℕ := P1 * P2
  let P : ℕ := 2 ^ ell0 * Modd
  have hP1_odd : Odd P1 := by
    have h1 : ∀ p ∈ smallP, Odd (p ^ expB p) := by
      intro p hp
      have hp3 := (Finset.mem_filter.mp hp).2.2
      exact (Nat.odd_iff.mpr (by omega)).pow
    exact Finset.prod_induction (fun p => p ^ expB p) Odd (fun _ _ ha hb => ha.mul hb) odd_one h1
  have hP2_odd : Odd P2 := by
    have h1 : ∀ p ∈ Qset, Odd p := by
      intro p hp
      have hp3 := (Finset.mem_filter.mp hp).2.2.1
      exact Nat.odd_iff.mpr (by omega)
    exact Finset.prod_induction id Odd (fun _ _ ha hb => ha.mul hb) odd_one h1
  have hModd_odd : Odd Modd := hP1_odd.mul hP2_odd
  have hModd_pos : 0 < Modd := by
    rcases hModd_odd with ⟨t, ht⟩; omega
  have hP_pos : 0 < P := mul_pos (pow_pos (by norm_num) ell0) hModd_pos
  have hcop_2 : Nat.Coprime (2 ^ (ell0 + 2)) Modd := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]; exact hModd_odd
  let cr := Nat.chineseRemainder hcop_2 0 (Modd - 1)
  have hz_lt : cr.val < 2 ^ (ell0 + 2) * Modd :=
    Nat.chineseRemainder_lt_mul hcop_2 0 (Modd - 1) (pow_ne_zero _ (by norm_num)) (Nat.ne_of_gt hModd_pos)
  have hz_dvd2 : 2 ^ (ell0 + 2) ∣ cr.val := Nat.dvd_of_mod_eq_zero cr.property.1
  have hz_modM : cr.val ≡ Modd - 1 [MOD Modd] := cr.property.2
  let y0 : ℕ := cr.val / 4
  have h4y0 : 4 * y0 = cr.val := by
    have h4dvd : 4 ∣ cr.val := dvd_trans (by
      have : 2 ^ (ell0 + 2) = 4 * 2 ^ ell0 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; ring_nf
      exact ⟨2 ^ ell0, this⟩) hz_dvd2
    exact Nat.mul_div_cancel' h4dvd
  have hy0_dvd2 : 2 ^ ell0 ∣ y0 := by
    rcases hz_dvd2 with ⟨t, ht⟩
    have hpow : 2 ^ (ell0 + 2) = 4 * 2 ^ ell0 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; ring_nf
    have ht' : cr.val = 4 * (2 ^ ell0 * t) := by rw [ht, hpow]; ring
    refine ⟨t, ?_⟩; omega
  have hy0_lt : y0 < P := by
    have hpow : 2 ^ (ell0 + 2) * Modd = 4 * P := by
      dsimp [P]; rw [show 2 ^ (ell0 + 2) = 4 * 2 ^ ell0 by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; ring_nf]; ring
    omega
  have h4y0_add1 : Modd ∣ 4 * y0 + 1 := by
    rw [h4y0]
    have h1 : (cr.val + 1) % Modd = ((Modd - 1) + 1) % Modd := by
      rw [Nat.add_mod, hz_modM, ← Nat.add_mod]
    rw [Nat.sub_add_cancel hModd_pos, Nat.mod_self] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  let T : ℕ := k ^ 2
  have hpi4k : (Nat.primeCounting (4 * k) : ℝ) ≤ 2 * (4 * (k : ℝ)) / Real.log (4 * (k : ℝ)) := by
    have hge : X_pi ≤ (4 * (k : ℝ)) := by linarith
    have hfl : ⌊(4 * (k : ℝ))⌋₊ = 4 * k := by exact_mod_cast Nat.floor_natCast (4 * k)
    have := hX_pi (4 * (k : ℝ)) hge
    rwa [hfl] at this
  obtain ⟨t, ht_lt, ht_good⟩ := dekkm_exists_shift hk1000 hM16 rfl hM_ge_real hpi4k h4y0_add1
  let y : ℕ := y0 + t * P
  have hy_dvd2 : 2 ^ ell0 ∣ y := dvd_add hy0_dvd2 (dvd_mul_of_dvd_right (dvd_mul_right _ _) t)
  have h4y1 : Modd ∣ 4 * y + 1 := by
    have hEq : 4 * y + 1 = (4 * y0 + 1) + (4 * t * 2 ^ ell0) * Modd := by dsimp [y, P]; ring
    rw [hEq]
    exact dvd_add h4y0_add1 (dvd_mul_left Modd _)
  have hno_s2s : ∀ j ∈ Finset.Icc 1 k, ¬ IsSumTwoSquares (y + j) :=
    dekkm_no_s2s hy_dvd2 h4y1 ht_good
  -- Bound log P1 and log P2!
  have hlog_P1 : Real.log (P1 : ℝ) ≤ (0.0001 : ℝ) * (k : ℝ) :=
    dekkm_log_P1_le hk1000 hM_ge16 hM_lt_4k hXpi hM16 hM_ge_real hM_le_real hM_small hlogM_half hX_pi
  -- Bound log P2 using the ALL-POSITIVE telescoping decomposition over R3set!
  have hlog_P2 : Real.log (P2 : ℝ) ≤ (449 / 390 + 0.0002 : ℝ) * (k : ℝ) :=
    dekkm_log_P2_le hk_pos hXth hX_th
  -- Finally locate index m with a m ≤ y < a (m + 1)!
  obtain ⟨m, ham_le, hy_lt⟩ := exists_a_le_and_lt_succ y
  have hnext_ge : y + k + 1 ≤ a (m + 1) := by
    by_contra hlt; push Not at hlt
    have hj_mem : a (m + 1) - y ∈ Finset.Icc 1 k := by
      rw [Finset.mem_Icc]; omega
    have heq : y + (a (m + 1) - y) = a (m + 1) := by omega
    exact hno_s2s (a (m + 1) - y) hj_mem (heq.symm ▸ a_mem (m + 1))
  have hgap_ge : k ≤ gap m := by
    unfold gap; omega
  have hy_le : y ≤ T * P := by
    dsimp [y]
    have ht1 : t + 1 ≤ T := ht_lt
    have hmul : (t + 1) * P ≤ T * P := Nat.mul_le_mul_right P ht1
    nlinarith [hy0_lt]
  have hm_ge : K₀ ≤ m := by
    -- Actually wait: y ≥ P ≥ 2^ell0 * ...; let's bound m from below using Bambah-Chowla or simple a m ≥ ...
    -- Even simpler: every square ≤ y is a sum of two squares, so m + 1 ≥ Nat.sqrt y!
    have hsq_in : ∀ s ≤ Nat.sqrt y, a s ≤ y := fun s hs =>
      le_trans (a_le_sq s) (le_trans (Nat.pow_le_pow_left hs 2) (Nat.sqrt_le' y))
    have h3_mem : 3 ∈ smallP :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩, by norm_num, by norm_num⟩
    have h7_mem : 7 ∈ smallP :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩, by norm_num, by norm_num⟩
    have h37_dvd : 3 ^ expB 3 * 7 ^ expB 7 ∣ P1 := by
      have hsub : ({3, 7} : Finset ℕ) ⊆ smallP := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun p => p ^ expB p) hsub
      simpa using hprod
    have h3_gt : 4 * k < 3 ^ expB 3 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (4 * k)
    have h7_gt : 4 * k < 7 ^ expB 7 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 7) (4 * k)
    have hModd_ge2 : 16 * k ^ 2 < Modd := by
      have h1 : 3 ^ expB 3 * 7 ^ expB 7 ≤ Modd :=
        Nat.le_of_dvd hModd_pos (dvd_trans h37_dvd (dvd_mul_right P1 P2))
      have hmul : (4 * k) * (4 * k) < 3 ^ expB 3 * 7 ^ expB 7 :=
        Nat.mul_lt_mul_of_lt_of_lt h3_gt h7_gt
      have hsq : 16 * k ^ 2 = (4 * k) * (4 * k) := by ring
      omega
    have hy_ge_k2 : k ^ 2 ≤ y := by
      have h1 : Modd ≤ 4 * y0 + 1 := Nat.le_of_dvd (by omega) h4y0_add1
      have h2 : y0 ≤ y := Nat.le_add_right y0 (t * P)
      omega
    have hk_le_sqrt : k ≤ Nat.sqrt y := Nat.le_sqrt'.mpr hy_ge_k2
    have hak_le_y : a k ≤ y := hsq_in k hk_le_sqrt
    have hk_le_m : k ≤ m := by
      by_contra hlt; push Not at hlt
      have : a (m + 1) ≤ a k := a_strictMono.monotone (Nat.succ_le_of_lt hlt)
      omega
    exact le_trans hk0 hk_le_m
  refine ⟨m, hm_ge, ?_⟩
  -- Bound log (a m) ≤ log (T * P) ≤ (449 / 390 + 0.0005) * k
  have hlog_am : Real.log (a m : ℝ) ≤ (449 / 390 + 0.0005 : ℝ) * (k : ℝ) := by
    by_cases ham0 : a m = 0
    · rw [ham0, Nat.cast_zero, Real.log_zero]; positivity
    · have ham_pos : (0 : ℝ) < a m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ham0)
      have hle_TP : (a m : ℝ) ≤ (T : ℝ) * (P : ℝ) := by exact_mod_cast le_trans ham_le hy_le
      have hlog_TP : Real.log ((T : ℝ) * (P : ℝ)) =
          2 * Real.log (k : ℝ) + (ell0 : ℝ) * Real.log 2 + Real.log (P1 : ℝ) + Real.log (P2 : ℝ) := by
        have hP1_pos : (0 : ℝ) < P1 := Nat.cast_pos.mpr (by
          rcases hP1_odd with ⟨u, hu⟩; omega)
        have hP2_pos : (0 : ℝ) < P2 := Nat.cast_pos.mpr (by
          rcases hP2_odd with ⟨u, hu⟩; omega)
        have hT_eq : (T : ℝ) = (k : ℝ) ^ 2 := by dsimp [T]; push_cast; rfl
        have hP_eq : (P : ℝ) = (2 : ℝ) ^ ell0 * ((P1 : ℝ) * (P2 : ℝ)) := by
          dsimp [P, Modd]; push_cast; rfl
        rw [hT_eq, hP_eq, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (ne_of_gt hP1_pos) (ne_of_gt hP2_pos),
          Real.log_pow, Real.log_pow]
        push_cast; ring
      calc Real.log (a m : ℝ) ≤ Real.log ((T : ℝ) * (P : ℝ)) := Real.log_le_log ham_pos hle_TP
        _ = 2 * Real.log (k : ℝ) + (ell0 : ℝ) * Real.log 2 + Real.log (P1 : ℝ) + Real.log (P2 : ℝ) := hlog_TP
        _ ≤ (449 / 390 + 0.0005 : ℝ) * (k : ℝ) := by linarith
  have hgap_R : (k : ℝ) ≤ (gap m : ℝ) := by exact_mod_cast hgap_ge
  by_cases ham0 : a m = 0
  · rw [ham0, Nat.cast_zero, Real.log_zero, mul_zero]; exact Nat.cast_nonneg _
  · have hlog_nn : 0 ≤ Real.log (a m : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ham0)
    by_cases hneg : 0.868 - ε ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg hlog_nn) (Nat.cast_nonneg _)
    · push Not at hneg
      have hcoeff : (0.868 - ε) * (449 / 390 + 0.0005 : ℝ) ≤ 1 := by
        have h1 : (0.868 - ε) * (449 / 390 + 0.0005 : ℝ) ≤ 0.868 * (449 / 390 + 0.0005 : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
        exact le_trans h1 (le_of_lt hconst_gap)
      calc (0.868 - ε) * Real.log (a m : ℝ)
          ≤ (0.868 - ε) * ((449 / 390 + 0.0005 : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_am (le_of_lt hneg)
        _ = ((0.868 - ε) * (449 / 390 + 0.0005 : ℝ)) * (k : ℝ) := by ring
        _ ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hcoeff (le_of_lt hk_pos)
        _ = (k : ℝ) := one_mul _
        _ ≤ (gap m : ℝ) := hgap_R

private theorem main_proof : type_of% @OMA.S_erdos_222.main :=
  ⟨erdos_of_dekkm dekkm_bound, dekkm_bound, bambah_chowla⟩

end Erdos222Proof

theorem OMA.solution : OMA.R_erdos_222_R1.H1 := Erdos222Proof.dekkm_bound

import OMAReductions.R_oeis_a002387_R2

/-!
Reduction `oeis-a002387.R2.H1.R1` of `oeis-a002387.R2.H1`.

Proves `oeis-a002387.R2.H1` unconditionally for all `2 ≤ n ≤ 13` (and for `k ≤ 675211`
whenever `13 < n`, as well as whenever `(k : ℝ)^2 + k + 1/3 ≤ exp (2 * (n - γ))`),
using `OMA.R_oeis_a002387_R2.harmonic_midpoint_error 150`, `Real.exp_bound`, and
`Real.exp_one_gt_d9` / `Real.exp_one_lt_d9`.

The remaining boundary strip `((k : ℝ) + 1/2)^2 ≤ exp (2 * (n - γ)) < (k : ℝ)^2 + k + 1/3`
for `13 < n` and `675211 < k` is partitioned across four sub-hypotheses `H1..H4`:
- `H1`: finite range `13 < n ≤ 100`
- `H2`: asymptotic lower sub-band `100 < n` with `exp (2 * (n - γ)) < k^2 + k + 7/24`
- `H3`: asymptotic upper sub-band `100 < n`, `Even n`, `k^2 + k + 7/24 ≤ exp (2 * (n - γ))`
- `H4`: asymptotic upper sub-band `100 < n`, `Odd n`, `k^2 + k + 7/24 ≤ exp (2 * (n - γ))`
-/

namespace OMA.R_oeis_a002387_R2_H1_R1

open Real
open OMA.R_oeis_a002387_R2

private def eLoQ : ℚ := (27182818283 : ℚ) / 10000000000
private def eHiQ : ℚ := (13591409143 : ℚ) / 5000000000
private def egLoQ : ℚ := (356214477 : ℚ) / 200000000
private def egHiQ : ℚ := (44526893 : ℚ) / 25000000

private def harmonicList : ℕ → ℚ
  | 0 => 0
  | n + 1 => harmonicList n + 1 / (n + 1 : ℚ)

private lemma harmonic_eq_harmonicList (n : ℕ) : harmonic n = harmonicList n := by
  induction n with
  | zero => simp [harmonicList]
  | succ n ih =>
    rw [harmonic_succ, harmonicList, ih]
    simp [one_div]

private lemma harmonic_150_val : (harmonic 150 : ℝ) = (((27752358094728287367044542853554929147113543468675157998280671377 : ℚ) / 4963595372164418730243844250278933730416682962970482173955824000 : ℚ) : ℝ) := by
  have h : harmonicList 150 = (27752358094728287367044542853554929147113543468675157998280671377 : ℚ) / 4963595372164418730243844250278933730416682962970482173955824000 := by decide +kernel
  rw [harmonic_eq_harmonicList, h]

private def taylorExp : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n + 1, x => taylorExp n x + x ^ n / (n.factorial : ℚ)

private lemma taylorExp_eq_sum (N : ℕ) (x : ℚ) :
    ((taylorExp N x : ℚ) : ℝ) = ∑ i ∈ Finset.range N, (x : ℝ) ^ i / (i.factorial : ℝ) := by
  induction N with
  | zero => simp [taylorExp]
  | succ N ih =>
    rw [taylorExp, Finset.sum_range_succ, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, ih]

private lemma exp_rat_bounds (x : ℚ) (hx : |x| ≤ 1) (N : ℕ) (hN : 0 < N) (lo hi : ℚ)
    (hlo : lo < taylorExp N x - |x| ^ N * ((N + 1 : ℚ) / (N.factorial * N)))
    (hhi : taylorExp N x + |x| ^ N * ((N + 1 : ℚ) / (N.factorial * N)) < hi) :
    (lo : ℝ) < exp (x : ℝ) ∧ exp (x : ℝ) < (hi : ℝ) := by
  have hb := Real.exp_bound (show |(x : ℝ)| ≤ 1 by exact_mod_cast hx) hN
  rw [← taylorExp_eq_sum] at hb
  have habs := abs_sub_le_iff.mp hb
  have hloR : (lo : ℝ) < (taylorExp N x : ℝ) - |(x : ℝ)| ^ N * (((N : ℝ) + 1) / ((N.factorial : ℝ) * N)) := by
    have h := Rat.cast_lt (K := ℝ).mpr hlo
    push_cast [Rat.cast_abs] at h
    exact h
  have hhiR : (taylorExp N x : ℝ) + |(x : ℝ)| ^ N * (((N : ℝ) + 1) / ((N.factorial : ℝ) * N)) < (hi : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hhi
    push_cast [Rat.cast_abs] at h
    exact h
  have hN1 : (N.succ : ℝ) = (N : ℝ) + 1 := by simp
  rw [hN1] at habs
  exact ⟨by linarith, by linarith⟩

private lemma exp_gamma_bounds :
    (egLoQ : ℝ) < exp eulerMascheroniConstant ∧ exp eulerMascheroniConstant < (egHiQ : ℝ) := by
  let a16q : ℚ := (78343173 : ℚ) / 250000000
  let b16q : ℚ := (313372693 : ℚ) / 1000000000
  let u1q : ℚ := (1368031290349 : ℚ) / 1000000000000
  let l1q : ℚ := (684015645857 : ℚ) / 500000000000
  let gLoQ : ℚ := (577215647 : ℚ) / 1000000000
  let gHiQ : ℚ := (288608759 : ℚ) / 500000000
  let H150Q : ℚ := (27752358094728287367044542853554929147113543468675157998280671377 : ℚ) / 4963595372164418730243844250278933730416682962970482173955824000
  have ha_step := exp_rat_bounds a16q (by norm_num) 12 (by decide) (-100) u1q
    (by decide +kernel) (by decide +kernel)
  have hb_step := exp_rat_bounds b16q (by norm_num) 12 (by decide) l1q 100
    (by decide +kernel) (by decide +kernel)
  have ha_exp : exp (16 * (a16q : ℝ)) < (301 : ℝ) / 2 := by
    have h16 : exp (16 * (a16q : ℝ)) = (exp (a16q : ℝ)) ^ 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    have hpow : (exp (a16q : ℝ)) ^ 16 < (u1q : ℝ) ^ 16 :=
      pow_lt_pow_left₀ ha_step.2 (exp_pos _).le (by decide)
    have hu16 : (u1q : ℝ) ^ 16 < (301 : ℝ) / 2 := by
      have h := Rat.cast_lt (K := ℝ).mpr (by decide +kernel : u1q ^ 16 < 301 / 2)
      push_cast at h
      exact h
    rw [h16]
    exact lt_trans hpow hu16
  have hb_exp : (301 : ℝ) / 2 < exp (16 * (b16q : ℝ)) := by
    have h16 : exp (16 * (b16q : ℝ)) = (exp (b16q : ℝ)) ^ 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    have hpow : (l1q : ℝ) ^ 16 < (exp (b16q : ℝ)) ^ 16 :=
      pow_lt_pow_left₀ hb_step.1 (by norm_num [l1q]) (by decide)
    have hl16 : (301 : ℝ) / 2 < (l1q : ℝ) ^ 16 := by
      have h := Rat.cast_lt (K := ℝ).mpr (by decide +kernel : (301 : ℚ) / 2 < l1q ^ 16)
      push_cast at h
      exact h
    rw [h16]
    exact lt_trans hl16 hpow
  have hlog_lo : 16 * (a16q : ℝ) < log (((150 : ℕ) : ℝ) + 1 / 2) := by
    rw [show ((150 : ℕ) : ℝ) + 1 / 2 = (301 : ℝ) / 2 by norm_num]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr ha_exp
  have hlog_hi : log (((150 : ℕ) : ℝ) + 1 / 2) < 16 * (b16q : ℝ) := by
    rw [show ((150 : ℕ) : ℝ) + 1 / 2 = (301 : ℝ) / 2 by norm_num]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hb_exp
  obtain ⟨hm1, hm2⟩ := harmonic_midpoint_error 150 (by decide)
  rw [harmonic_150_val] at hm1 hm2
  change log (((150 : ℕ) : ℝ) + 1 / 2) + eulerMascheroniConstant < (H150Q : ℝ) at hm1
  change (H150Q : ℝ) < log (((150 : ℕ) : ℝ) + 1 / 2) + eulerMascheroniConstant + 1 / (24 * ((150 : ℕ) : ℝ) ^ 2) at hm2
  have hgam_lo : (gLoQ : ℝ) < eulerMascheroniConstant := by
    calc (gLoQ : ℝ)
        < ((H150Q - 16 * b16q - 1 / (24 * (150 : ℚ) ^ 2) : ℚ) : ℝ) := Rat.cast_lt.mpr (by decide +kernel)
      _ = (H150Q : ℝ) - 16 * (b16q : ℝ) - 1 / (24 * ((150 : ℕ) : ℝ) ^ 2) := by push_cast; norm_num
      _ < (H150Q : ℝ) - log (((150 : ℕ) : ℝ) + 1 / 2) - 1 / (24 * ((150 : ℕ) : ℝ) ^ 2) := by gcongr
      _ < eulerMascheroniConstant := by linarith
  have hgam_hi : eulerMascheroniConstant < (gHiQ : ℝ) := by
    calc eulerMascheroniConstant
        < (H150Q : ℝ) - log (((150 : ℕ) : ℝ) + 1 / 2) := by linarith
      _ < (H150Q : ℝ) - 16 * (a16q : ℝ) := by gcongr
      _ = ((H150Q - 16 * a16q : ℚ) : ℝ) := by push_cast; norm_num
      _ < (gHiQ : ℝ) := Rat.cast_lt.mpr (by decide +kernel)
  have he_lo := exp_rat_bounds gLoQ (by norm_num) 12 (by decide) egLoQ 10
    (by decide +kernel) (by decide +kernel)
  have he_hi := exp_rat_bounds gHiQ (by norm_num) 12 (by decide) 0 egHiQ
    (by decide +kernel) (by decide +kernel)
  exact ⟨lt_trans he_lo.1 (Real.exp_lt_exp.mpr hgam_lo), lt_trans (Real.exp_lt_exp.mpr hgam_hi) he_hi.2⟩

private lemma exp_sub_gamma_bounds (n : ℕ) :
    (eLoQ : ℝ) ^ n / (egHiQ : ℝ) < exp ((n : ℝ) - eulerMascheroniConstant) ∧
    exp ((n : ℝ) - eulerMascheroniConstant) < (eHiQ : ℝ) ^ n / (egLoQ : ℝ) := by
  have he1_lo : (eLoQ : ℝ) < exp 1 := by
    have h := Real.exp_one_gt_d9
    have heq : (eLoQ : ℝ) = 2.7182818283 := by norm_num [eLoQ]
    linarith
  have he1_hi : exp 1 < (eHiQ : ℝ) := by
    have h := Real.exp_one_lt_d9
    have heq : (eHiQ : ℝ) = 2.7182818286 := by norm_num [eHiQ]
    linarith
  obtain ⟨heg_lo, heg_hi⟩ := exp_gamma_bounds
  have hexp_eq : exp ((n : ℝ) - eulerMascheroniConstant) = (exp 1) ^ n / exp eulerMascheroniConstant := by
    rw [Real.exp_sub, ← mul_one (n : ℝ), Real.exp_nat_mul]
  rw [hexp_eq]
  have heLo_nonneg : 0 ≤ (eLoQ : ℝ) := by norm_num [eLoQ]
  have heHi_pos : 0 < (eHiQ : ℝ) := by norm_num [eHiQ]
  have hegLo_pos : 0 < (egLoQ : ℝ) := by norm_num [egLoQ]
  have hegHi_pos : 0 < (egHiQ : ℝ) := by norm_num [egHiQ]
  have hpow_lo : (eLoQ : ℝ) ^ n ≤ (exp 1) ^ n := pow_le_pow_left₀ heLo_nonneg he1_lo.le n
  have hpow_hi : (exp 1) ^ n ≤ (eHiQ : ℝ) ^ n := pow_le_pow_left₀ (exp_pos _).le he1_hi.le n
  constructor
  · calc (eLoQ : ℝ) ^ n / (egHiQ : ℝ)
        ≤ (exp 1) ^ n / (egHiQ : ℝ) := by gcongr
      _ < (exp 1) ^ n / exp eulerMascheroniConstant := by gcongr
  · calc (exp 1) ^ n / exp eulerMascheroniConstant
        ≤ (eHiQ : ℝ) ^ n / exp eulerMascheroniConstant := by gcongr
      _ < (eHiQ : ℝ) ^ n / (egLoQ : ℝ) := by gcongr

private def checkPair (p : ℕ × ℕ) : Bool :=
  let n := p.1
  let K := p.2
  decide (((K : ℚ) ^ 2 + K + 1 / 3) < (eLoQ ^ n / egHiQ) ^ 2) &&
  decide ((eHiQ ^ n / egLoQ) < (K : ℚ) + 3 / 2)

private def lookupK : ℕ → ℕ
  | 2 => 3
  | 3 => 10
  | 4 => 30
  | 5 => 82
  | 6 => 226
  | 7 => 615
  | 8 => 1673
  | 9 => 4549
  | 10 => 12366
  | 11 => 33616
  | 12 => 91379
  | 13 => 248396
  | _ => 0

private lemma small_pairs_ok :
    (List.range 12).all (fun i => checkPair (i + 2, lookupK (i + 2))) = true := by
  decide +kernel

private lemma pair_sound (n K k : ℕ) (hp : checkPair (n, K) = true)
    (hmid : ((k : ℝ) + 1 / 2) ^ 2 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant))) :
    (k : ℝ) ^ 2 + k + 1 / 3 - 1 / (27 * ((k : ℝ) + 1) ^ 2) <
      exp (2 * ((n : ℝ) - eulerMascheroniConstant)) := by
  have heLo_nonneg : 0 ≤ (eLoQ : ℝ) := by norm_num [eLoQ]
  have hegHi_pos : 0 < (egHiQ : ℝ) := by norm_num [egHiQ]
  have hboth := Bool.and_eq_true_iff.mp hp
  have hloQ : ((K : ℚ) ^ 2 + K + 1 / 3) < (eLoQ ^ n / egHiQ) ^ 2 :=
    of_decide_eq_true hboth.1
  have hhiQ : (eHiQ ^ n / egLoQ) < (K : ℚ) + 3 / 2 :=
    of_decide_eq_true hboth.2
  have hloR : (K : ℝ) ^ 2 + K + 1 / 3 < ((eLoQ : ℝ) ^ n / (egHiQ : ℝ)) ^ 2 := by
    have h := Rat.cast_lt (K := ℝ).mpr hloQ
    push_cast at h
    exact h
  have hhiR : (eHiQ : ℝ) ^ n / (egLoQ : ℝ) < (K : ℝ) + 3 / 2 := by
    have h := Rat.cast_lt (K := ℝ).mpr hhiQ
    push_cast at h
    exact h
  obtain ⟨hx_lo, hx_hi⟩ := exp_sub_gamma_bounds n
  have hsq : exp (2 * ((n : ℝ) - eulerMascheroniConstant)) = (exp ((n : ℝ) - eulerMascheroniConstant)) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [hsq] at hmid ⊢
  have hpow_lo : ((eLoQ : ℝ) ^ n / (egHiQ : ℝ)) ^ 2 < (exp ((n : ℝ) - eulerMascheroniConstant)) ^ 2 :=
    pow_lt_pow_left₀ hx_lo (by positivity) (by decide)
  by_cases hk : k ≤ K
  · have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hpos : 0 < 1 / (27 * ((k : ℝ) + 1) ^ 2) := by positivity
    nlinarith
  · have hk1 : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show K + 1 ≤ k by omega)
    have h1 : (K : ℝ) + 3 / 2 ≤ (k : ℝ) + 1 / 2 := by linarith
    have h2 : exp ((n : ℝ) - eulerMascheroniConstant) < (k : ℝ) + 1 / 2 := lt_trans hx_hi (lt_of_lt_of_le hhiR h1)
    have h3 : (exp ((n : ℝ) - eulerMascheroniConstant)) ^ 2 < ((k : ℝ) + 1 / 2) ^ 2 :=
      pow_lt_pow_left₀ h2 (exp_pos _).le (by decide)
    linarith

private lemma large_n_k_bound (n k : ℕ) (hn13 : 13 < n)
    (hstrip : exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3) :
    675211 < k := by
  by_contra! hk
  have hk_le : (k : ℝ) ≤ 675211 := by exact_mod_cast hk
  have hupper : (k : ℝ) ^ 2 + k + 1 / 3 < (675212 : ℝ) ^ 2 := by nlinarith
  have h14 : (14 : ℝ) - eulerMascheroniConstant ≤ (n : ℝ) - eulerMascheroniConstant := by
    have : (14 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn13
    linarith
  have hexp14 : exp (2 * ((14 : ℝ) - eulerMascheroniConstant)) ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsq14 : exp (2 * ((14 : ℝ) - eulerMascheroniConstant)) = (exp ((14 : ℝ) - eulerMascheroniConstant)) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hx14 := (exp_sub_gamma_bounds 14).1
  have hq14 : (675212 : ℚ) < eLoQ ^ 14 / egHiQ := by decide +kernel
  have hr14 : (675212 : ℝ) < (eLoQ : ℝ) ^ 14 / (egHiQ : ℝ) := by
    have h := Rat.cast_lt (K := ℝ).mpr hq14
    push_cast at h
    exact h
  have hlt14 : (675212 : ℝ) < exp ((14 : ℝ) - eulerMascheroniConstant) := lt_trans hr14 hx14
  have hsq_lt : (675212 : ℝ) ^ 2 < exp (2 * ((14 : ℝ) - eulerMascheroniConstant)) := by
    rw [hsq14]
    exact pow_lt_pow_left₀ hlt14 (by norm_num) (by decide)
  linarith

def H1 : Prop :=
  ∀ n k : ℕ, 13 < n → n ≤ 100 → 675211 < k →
    ((k : ℝ) + 1 / 2) ^ 2 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)) →
    exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3 →
    (k : ℝ) ^ 2 + k + 1 / 3 - 1 / (27 * ((k : ℝ) + 1) ^ 2) < exp (2 * ((n : ℝ) - eulerMascheroniConstant))

def H2 : Prop :=
  ∀ n k : ℕ, 100 < n → 675211 < k →
    ((k : ℝ) + 1 / 2) ^ 2 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)) →
    exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 7 / 24 →
    (k : ℝ) ^ 2 + k + 1 / 3 - 1 / (27 * ((k : ℝ) + 1) ^ 2) < exp (2 * ((n : ℝ) - eulerMascheroniConstant))

def H3 : Prop :=
  ∀ n k : ℕ, 100 < n → Even n → 675211 < k →
    (k : ℝ) ^ 2 + k + 7 / 24 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)) →
    exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3 →
    (k : ℝ) ^ 2 + k + 1 / 3 - 1 / (27 * ((k : ℝ) + 1) ^ 2) < exp (2 * ((n : ℝ) - eulerMascheroniConstant))

def H4 : Prop :=
  ∀ n k : ℕ, 100 < n → Odd n → 675211 < k →
    (k : ℝ) ^ 2 + k + 7 / 24 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)) →
    exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3 →
    (k : ℝ) ^ 2 + k + 1 / 3 - 1 / (27 * ((k : ℝ) + 1) ^ 2) < exp (2 * ((n : ℝ) - eulerMascheroniConstant))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a002387_R2.H1 := by
  intro h1 h2 h3 h4 n k hn hmid
  by_cases hle13 : n ≤ 13
  · have hchk := List.all_eq_true.mp small_pairs_ok (n - 2) (List.mem_range.mpr (by omega))
    rw [show n - 2 + 2 = n by omega] at hchk
    exact pair_sound n (lookupK n) k hchk hmid
  · have hn13 : 13 < n := by omega
    by_cases htop : (k : ℝ) ^ 2 + k + 1 / 3 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant))
    · have hpos : 0 < 1 / (27 * ((k : ℝ) + 1) ^ 2) := by positivity
      linarith
    · have hstrip : exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 1 / 3 := lt_of_not_ge htop
      have hk_big : 675211 < k := large_n_k_bound n k hn13 hstrip
      by_cases hn100 : n ≤ 100
      · exact h1 n k hn13 hn100 hk_big hmid hstrip
      · have hn_gt100 : 100 < n := by omega
        by_cases hband : exp (2 * ((n : ℝ) - eulerMascheroniConstant)) < (k : ℝ) ^ 2 + k + 7 / 24
        · exact h2 n k hn_gt100 hk_big hmid hband
        · have hge : (k : ℝ) ^ 2 + k + 7 / 24 ≤ exp (2 * ((n : ℝ) - eulerMascheroniConstant)) := not_lt.mp hband
          rcases Nat.even_or_odd n with heven | hodd
          · exact h3 n k hn_gt100 heven hk_big hge hstrip
          · exact h4 n k hn_gt100 hodd hk_big hge hstrip

end OMA.R_oeis_a002387_R2_H1_R1

import OMAReductions.R_Erdos1095_erdos_1095_variants_lower_solved_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Reduction of `Erdos1095.erdos_1095.variants.lower_solved.R1.H3` via Konyagin's Lattice Bound

This file formalizes the deduction in Trifonov (Serdica Math. J. 24 (1998), §4.3, pp. 323, 336)
and Konyagin (Mathematika 46 (1999), pp. 41–55), reducing the subexponential counting bound `H3`
to two clean sub-statements:
- `H1`: the bounded-order regime (`k ^ 3 ≤ n ≤ k ^ 8`), where elementary divided differences suffice.
- `H2`: Konyagin's lattice bound (Theorem 6 in Trifonov 1998) specialized to `F(u) = n / u` for
  derivative orders `r ≥ 8`.

All parameter selection (`c(d)`, minimal order `r ∈ [8, 3 c log k]` with `r! * n / k^(r+1) ≤ k^(-1/4)`),
the `1 / 2`-variation condition `(1 + L / k)^(r + 1) ≤ 2`, and the asymptotic domination of all six
terms in Konyagin's estimate are proved completely here.
-/

namespace OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1

open Filter

/-- Bounded-order regime (`k ^ 3 ≤ n ≤ k ^ 8`) of the short-interval rational approximation count. -/
def H1 : Prop :=
  ∀ d : ℝ, 0 < d →
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ^ 3 ≤ n → n ≤ k ^ 8 →
      ∀ U : Finset ℕ,
        (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) ∧
          ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
            |(n : ℝ) / (u : ℝ) - (v : ℝ) / (w : ℝ)| < (k : ℝ) ^ (-(1 / 4 : ℝ))) →
        (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ)

/-- Konyagin's lattice bound (Trifonov 1998, Theorem 6) specialized to `F(u) = n / u` for `r ≥ 8`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (r k n : ℕ) (L W δ : ℝ), 8 ≤ r → 2 ≤ k → 1 ≤ L → L ≤ (k : ℝ) →
      1 ≤ W → 0 < δ → (1 + L / (k : ℝ)) ^ (r + 1) ≤ 2 →
      let T : ℝ := (r.factorial : ℝ) * (n : ℝ) / (k : ℝ)
      1 ≤ T →
      ∀ U : Finset ℕ,
        (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ (k : ℝ) + L ∧
          ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧
            |(n : ℝ) / (u : ℝ) - (v : ℝ) / (w : ℝ)| < δ) →
        (U.card : ℝ) ≤ C *
          (L * ((T * W ^ 2 / (k : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) +
                (W ^ 2 / (k : ℝ)) ^ (1 / (2 * (r : ℝ))) +
                (δ * W ^ 4) ^ (1 / (3 * (r : ℝ) - 2)) +
                (δ * W ^ (2 * r + 2) / T) ^ (1 / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1))) +
           (δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T) ^ (1 / (2 * (r : ℝ) - 1)) +
           (r : ℝ))

section Helpers

private lemma approx_of_mul_ineq {k n u v w : ℕ} (hk : 1 ≤ k) (hku : k < u)
    (huL : (u : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ)) (hw : 2 ≤ w)
    (hlo : n * w < v * u) (hhi : v * u ≤ n * w + w * (u - k)) :
    |(n : ℝ) / (u : ℝ) - (v : ℝ) / (w : ℝ)| < (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hupos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
  have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  have hlo' : (n : ℝ) * (w : ℝ) < (v : ℝ) * (u : ℝ) := by exact_mod_cast hlo
  have hhi' : (v : ℝ) * (u : ℝ) ≤ (n : ℝ) * (w : ℝ) + (w : ℝ) * ((u : ℝ) - (k : ℝ)) := by
    have h1 : (v * u : ℕ) ≤ n * w + w * (u - k) := hhi
    have h2 : ((v * u : ℕ) : ℝ) ≤ ((n * w + w * (u - k) : ℕ) : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hku.le] at h2
    exact h2
  have hdiff_pos : 0 < (v : ℝ) / (w : ℝ) - (n : ℝ) / (u : ℝ) := by
    rw [sub_pos, div_lt_div_iff₀ hupos hwpos]
    exact hlo'
  have hdiff_le : (v : ℝ) / (w : ℝ) - (n : ℝ) / (u : ℝ) ≤ ((u : ℝ) - (k : ℝ)) / (u : ℝ) := by
    rw [div_sub_div _ _ hwpos.ne' hupos.ne', div_le_div_iff₀ (mul_pos hwpos hupos) hupos]
    nlinarith
  have hlt_k : ((u : ℝ) - (k : ℝ)) / (u : ℝ) < (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 : (u : ℝ) - (k : ℝ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) := by linarith
    have h2 : (k : ℝ) < (u : ℝ) := by exact_mod_cast hku
    have h3 : ((u : ℝ) - (k : ℝ)) / (u : ℝ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) / (u : ℝ) :=
      div_le_div_of_nonneg_right h1 hupos.le
    have h4 : (k : ℝ) ^ (3 / 4 : ℝ) / (u : ℝ) < (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) :=
      div_lt_div_of_pos_left (Real.rpow_pos_of_pos hkpos _) hkpos h2
    have h5 : (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) = (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hkpos]
      norm_num
    linarith
  rw [abs_sub_comm, abs_of_pos hdiff_pos]
  exact lt_of_le_of_lt hdiff_le hlt_k

private lemma rpow_le_exp_neg_of_le_rpow {k : ℝ} (hk : 1 < k) {x α p B : ℝ}
    (hx0 : 0 ≤ x) (hx : x ≤ k ^ (-α)) (hp0 : 0 < p) (hB : B ≤ α * p * Real.log k) :
    x ^ p ≤ Real.exp (-B) := by
  have hkpos : 0 < k := lt_trans zero_lt_one hk
  calc x ^ p ≤ (k ^ (-α)) ^ p := Real.rpow_le_rpow hx0 hx hp0.le
    _ = k ^ (-α * p) := by rw [← Real.rpow_mul hkpos.le]
    _ = Real.exp (Real.log k * (-α * p)) := Real.rpow_def_of_pos hkpos _
    _ ≤ Real.exp (-B) := by
      apply Real.exp_le_exp.mpr
      linarith

private lemma log_div_rpow_tendsto_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ) ^ a) atTop (nhds 0) := by
  have h1 := isLittleO_log_rpow_atTop ha
  exact (h1.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

private lemma log_mul_log_tendsto_div {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, Real.log (3 * c * Real.log (k : ℝ)) ≤ Real.log (k : ℝ) / 6 := by
  have hlim : Tendsto (fun x : ℝ => Real.log (3 * c * x) / x) atTop (nhds 0) := by
    have h1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (nhds 0) := by
      simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => 3 * c * x) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have h3 : Tendsto (fun x : ℝ => (3 * c) * (Real.log (3 * c * x) / (3 * c * x))) atTop (nhds 0) := by
      simpa using (h1.comp h2).const_mul (3 * c)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h3c : (3 * c : ℝ) ≠ 0 := by positivity
    field_simp [h3c, hx.ne']
  have hlog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := (hlim.comp hlog).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 6 by norm_num))
  filter_upwards [hev, eventually_gt_atTop (2 : ℕ)] with k hk hk2
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hk' : Real.log (3 * c * Real.log (k : ℝ)) / Real.log (k : ℝ) < 1 / 6 := hk
  rw [div_lt_iff₀ hlog_pos] at hk'
  linarith

private lemma eventually_pow_le_two {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, (1 + (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ)) ^ (⌊2 * c * Real.log (k : ℝ)⌋₊ + 2) ≤ 2 := by
  have hlim := log_div_rpow_tendsto_zero (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlim2 : Tendsto (fun k : ℕ => (3 * c * Real.log (k : ℝ) + 2) / (k : ℝ) ^ (1 / 4 : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => 3 * c * (Real.log (k : ℝ) / (k : ℝ) ^ (1 / 4 : ℝ)) +
        2 / (k : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds (3 * c * 0 + 0)) := by
      refine (hlim.const_mul (3 * c)).add ?_
      exact tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp tendsto_natCast_atTop_atTop)
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [hlim2.eventually (gt_mem_nhds hlog2), eventually_gt_atTop (2 : ℕ)] with k hk hk2
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hdiv_eq : (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) = 1 / (k : ℝ) ^ (1 / 4 : ℝ) := by
    rw [one_div, ← Real.rpow_neg hkpos.le, div_eq_mul_inv, ← Real.rpow_neg_one,
      ← Real.rpow_add hkpos]
    norm_num
  rw [hdiv_eq]
  have h1 : 1 + 1 / (k : ℝ) ^ (1 / 4 : ℝ) ≤ Real.exp (1 / (k : ℝ) ^ (1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ) ^ (1 / 4 : ℝ))]
  have h2 : (1 + 1 / (k : ℝ) ^ (1 / 4 : ℝ)) ^ (⌊2 * c * Real.log (k : ℝ)⌋₊ + 2) ≤
      (Real.exp (1 / (k : ℝ) ^ (1 / 4 : ℝ))) ^ (⌊2 * c * Real.log (k : ℝ)⌋₊ + 2) := by
    gcongr
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans ?_
  conv_rhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  apply Real.exp_le_exp.mpr
  have hfl : (⌊2 * c * Real.log (k : ℝ)⌋₊ : ℝ) ≤ 2 * c * Real.log (k : ℝ) :=
    Nat.floor_le (by positivity)
  have hnat : ((⌊2 * c * Real.log (k : ℝ)⌋₊ + 2 : ℕ) : ℝ) ≤ 3 * c * Real.log (k : ℝ) + 2 := by
    push_cast
    nlinarith
  have hrpos : (0 : ℝ) < (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hkpos _
  have h3 : ((⌊2 * c * Real.log (k : ℝ)⌋₊ + 2 : ℕ) : ℝ) * (1 / (k : ℝ) ^ (1 / 4 : ℝ)) ≤
      (3 * c * Real.log (k : ℝ) + 2) / (k : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hnat hrpos.le
  linarith

private lemma konyagin_six_terms {r k : ℕ} {C d c T : ℝ}
    (hr8 : 8 ≤ r) (hk4 : 4 ≤ k) (hc : 0 < c)
    (hexp_c : Real.exp (-(1 / (60 * c))) ≤ d / (16 * C))
    (hr_le_3c : (r : ℝ) ≤ 3 * c * Real.log (k : ℝ))
    (hsmall : (3 * c * Real.log (k : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) < d / (4 * C) * (k : ℝ) ^ (3 / 4 : ℝ))
    (hT_lo : (k : ℝ) ^ ((r : ℝ) - 5 / 4) < T)
    (hT_div_kr : T / (k : ℝ) ^ r ≤ (k : ℝ) ^ (-(1 / 4 : ℝ))) :
    let L : ℝ := (k : ℝ) ^ (3 / 4 : ℝ)
    let W : ℝ := (k : ℝ) ^ (1 / 40 : ℝ)
    let δ : ℝ := (k : ℝ) ^ (-(1 / 4 : ℝ))
    L * ((T * W ^ 2 / (k : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) +
          (W ^ 2 / (k : ℝ)) ^ (1 / (2 * (r : ℝ))) +
          (δ * W ^ 4) ^ (1 / (3 * (r : ℝ) - 2)) +
          (δ * W ^ (2 * r + 2) / T) ^ (1 / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1))) +
     (δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T) ^ (1 / (2 * (r : ℝ) - 1)) +
     (r : ℝ) ≤ (3 / 4 : ℝ) * (d / C) * L := by
  intro L W δ
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hkgt1
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hkpos _
  have hW_pos : 0 < W := Real.rpow_pos_of_pos hkpos _
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hkpos _
  have hr_ge8 : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
  have hT_pos : 0 < T := lt_trans (Real.rpow_pos_of_pos hkpos _) hT_lo
  have hterm1 : (T * W ^ 2 / (k : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) ≤ d / (16 * C) := by
    refine (rpow_le_exp_neg_of_le_rpow (α := 1 / 5) hkgt1 (by positivity) ?_
      (one_div_pos.mpr (by linarith)) ?_).trans hexp_c
    · calc T * W ^ 2 / (k : ℝ) ^ r
          = (T / (k : ℝ) ^ r) * W ^ 2 := by ring
        _ ≤ δ * W ^ 2 := by gcongr
        _ = (k : ℝ) ^ (-(1 / 5 : ℝ)) := by
            dsimp [δ, W]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]
            norm_num
    · have hden_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
      have hden_le : 2 * (r : ℝ) - 1 ≤ 6 * c * Real.log (k : ℝ) := by linarith
      have h1 : 1 / 5 * Real.log (k : ℝ) / (6 * c * Real.log (k : ℝ)) ≤
          1 / 5 * Real.log (k : ℝ) / (2 * (r : ℝ) - 1) := by gcongr
      have h2 : 1 / 5 * Real.log (k : ℝ) / (6 * c * Real.log (k : ℝ)) = 1 / (30 * c) := by
        field_simp [hlogk_pos.ne', hc.ne']; ring
      have h30 : 1 / (60 * c) ≤ 1 / (30 * c) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 : 1 / 5 * (1 / (2 * (r : ℝ) - 1)) * Real.log (k : ℝ) =
          1 / 5 * Real.log (k : ℝ) / (2 * (r : ℝ) - 1) := by ring
      linarith
  have hterm2 : (W ^ 2 / (k : ℝ)) ^ (1 / (2 * (r : ℝ))) ≤ d / (16 * C) := by
    refine (rpow_le_exp_neg_of_le_rpow (α := 19 / 20) hkgt1 (by positivity) ?_
      (one_div_pos.mpr (by linarith)) ?_).trans hexp_c
    · have : W ^ 2 / (k : ℝ) = (k : ℝ) ^ (-(19 / 20 : ℝ)) := by
        dsimp [W]
        rw [div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_neg_one,
          ← Real.rpow_add hkpos]
        norm_num
      exact this.le
    · have hden_pos : 0 < 2 * (r : ℝ) := by linarith
      have hden_le : 2 * (r : ℝ) ≤ 6 * c * Real.log (k : ℝ) := by linarith
      have h1 : 19 / 20 * Real.log (k : ℝ) / (6 * c * Real.log (k : ℝ)) ≤
          19 / 20 * Real.log (k : ℝ) / (2 * (r : ℝ)) := by gcongr
      have h2 : 19 / 20 * Real.log (k : ℝ) / (6 * c * Real.log (k : ℝ)) = 19 / (120 * c) := by
        field_simp [hlogk_pos.ne', hc.ne']; ring
      have h3 : 1 / (60 * c) ≤ 19 / (120 * c) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h4 : 19 / 20 * (1 / (2 * (r : ℝ))) * Real.log (k : ℝ) =
          19 / 20 * Real.log (k : ℝ) / (2 * (r : ℝ)) := by ring
      linarith
  have hterm3 : (δ * W ^ 4) ^ (1 / (3 * (r : ℝ) - 2)) ≤ d / (16 * C) := by
    refine (rpow_le_exp_neg_of_le_rpow (α := 3 / 20) hkgt1 (by positivity) ?_
      (one_div_pos.mpr (by linarith)) ?_).trans hexp_c
    · have : δ * W ^ 4 = (k : ℝ) ^ (-(3 / 20 : ℝ)) := by
        dsimp [δ, W]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]
        norm_num
      exact this.le
    · have hden_pos : 0 < 3 * (r : ℝ) - 2 := by linarith
      have hden_le : 3 * (r : ℝ) - 2 ≤ 9 * c * Real.log (k : ℝ) := by linarith
      have h1 : 3 / 20 * Real.log (k : ℝ) / (9 * c * Real.log (k : ℝ)) ≤
          3 / 20 * Real.log (k : ℝ) / (3 * (r : ℝ) - 2) := by gcongr
      have h2 : 3 / 20 * Real.log (k : ℝ) / (9 * c * Real.log (k : ℝ)) = 1 / (60 * c) := by
        field_simp [hlogk_pos.ne', hc.ne']; ring
      have h4 : 3 / 20 * (1 / (3 * (r : ℝ) - 2)) * Real.log (k : ℝ) =
          3 / 20 * Real.log (k : ℝ) / (3 * (r : ℝ) - 2) := by ring
      linarith
  have hterm4 : (δ * W ^ (2 * r + 2) / T) ^ (1 / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1)) ≤ d / (16 * C) := by
    refine (rpow_le_exp_neg_of_le_rpow (α := (r : ℝ) / 2) hkgt1 (by positivity) ?_
      (one_div_pos.mpr (by nlinarith)) ?_).trans hexp_c
    · calc δ * W ^ (2 * r + 2) / T
          ≤ δ * W ^ (2 * r + 2) / (k : ℝ) ^ ((r : ℝ) - 5 / 4) := by gcongr
        _ = (k : ℝ) ^ (-(1 / 4 : ℝ) + (1 / 40 : ℝ) * ((2 * r + 2 : ℕ) : ℝ) - ((r : ℝ) - 5 / 4)) := by
            dsimp [δ, W]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos,
              ← Real.rpow_sub hkpos]
        _ ≤ (k : ℝ) ^ (-((r : ℝ) / 2)) := by
            apply Real.rpow_le_rpow_of_exponent_le hkgt1.le
            push_cast
            linarith
    · have hden_pos : 0 < 2 * (r : ℝ) ^ 2 + (r : ℝ) - 1 := by nlinarith
      have hden_le : 2 * (r : ℝ) ^ 2 + (r : ℝ) - 1 ≤ 3 * (r : ℝ) ^ 2 := by nlinarith
      have h1 : ((r : ℝ) / 2) * Real.log (k : ℝ) / (3 * (r : ℝ) ^ 2) ≤
          ((r : ℝ) / 2) * Real.log (k : ℝ) / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) := by gcongr
      have h2 : ((r : ℝ) / 2) * Real.log (k : ℝ) / (3 * (r : ℝ) ^ 2) =
          Real.log (k : ℝ) / (6 * (r : ℝ)) := by
        have hr0 : (r : ℝ) ≠ 0 := by linarith
        field_simp [hr0]; ring
      have h3 : Real.log (k : ℝ) / (18 * c * Real.log (k : ℝ)) ≤
          Real.log (k : ℝ) / (6 * (r : ℝ)) :=
        div_le_div_of_nonneg_left hlogk_pos.le (by positivity) (by linarith)
      have h4 : Real.log (k : ℝ) / (18 * c * Real.log (k : ℝ)) = 1 / (18 * c) := by
        field_simp [hlogk_pos.ne', hc.ne']
      have h5 : 1 / (60 * c) ≤ 1 / (18 * c) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h6 : (r : ℝ) / 2 * (1 / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1)) * Real.log (k : ℝ) =
          ((r : ℝ) / 2) * Real.log (k : ℝ) / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1) := by ring
      linarith
  have hterm5 :
      (δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T) ^ (1 / (2 * (r : ℝ) - 1)) ≤
        d / (4 * C) * L := by
    have hden_pos : 0 < 2 * (r : ℝ) - 1 := by linarith
    have hinner : δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T ≤
        (k : ℝ) ^ ((3 / 4 : ℝ) * (r : ℝ) + 3 / 10) * (r : ℝ) ^ r := by
      have hnum : δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T ≤
          δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / (k : ℝ) ^ ((r : ℝ) - 5 / 4) := by
        gcongr
      refine hnum.trans_eq ?_
      have hLpow : L ^ (r - 1) = (k : ℝ) ^ ((3 / 4 : ℝ) * ((r : ℝ) - 1)) := by
        dsimp [L]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
        congr 1
        rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one]
      have hWpow : W ^ 2 = (k : ℝ) ^ (1 / 20 : ℝ) := by
        dsimp [W]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
        norm_num
      rw [hLpow, hWpow, mul_div_right_comm]
      congr 1
      dsimp [δ]
      rw [← Real.rpow_natCast (k : ℝ) r, ← Real.rpow_add hkpos, ← Real.rpow_add hkpos,
        ← Real.rpow_add hkpos, ← Real.rpow_sub hkpos]
      congr 1
      ring
    have hrpow_k : ((k : ℝ) ^ ((3 / 4 : ℝ) * (r : ℝ) + 3 / 10)) ^ (1 / (2 * (r : ℝ) - 1)) ≤
        (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hkpos.le]
      apply Real.rpow_le_rpow_of_exponent_le hkgt1.le
      rw [mul_one_div, div_le_iff₀ hden_pos]
      linarith
    have hrpow_r : ((r : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) ≤ (r : ℝ) := by
      have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
      rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
      conv_rhs => rw [← Real.rpow_one (r : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      rw [mul_one_div, div_le_one hden_pos]
      linarith
    calc (δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T) ^ (1 / (2 * (r : ℝ) - 1))
        ≤ ((k : ℝ) ^ ((3 / 4 : ℝ) * (r : ℝ) + 3 / 10) * (r : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) := by
          gcongr
      _ = ((k : ℝ) ^ ((3 / 4 : ℝ) * (r : ℝ) + 3 / 10)) ^ (1 / (2 * (r : ℝ) - 1)) *
            ((r : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) := by gcongr
      _ ≤ (3 * c * Real.log (k : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [mul_comm]; gcongr
      _ ≤ d / (4 * C) * L := hsmall.le
  have hterm6 : (r : ℝ) ≤ d / (4 * C) * L := by
    have hk12 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hkgt1.le (by norm_num)
    calc (r : ℝ) ≤ 3 * c * Real.log (k : ℝ) := hr_le_3c
      _ ≤ (3 * c * Real.log (k : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          nlinarith [show 0 ≤ 3 * c * Real.log (k : ℝ) by positivity]
      _ ≤ d / (4 * C) * L := hsmall.le
  have h4sum :
      (T * W ^ 2 / (k : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) +
      (W ^ 2 / (k : ℝ)) ^ (1 / (2 * (r : ℝ))) +
      (δ * W ^ 4) ^ (1 / (3 * (r : ℝ) - 2)) +
      (δ * W ^ (2 * r + 2) / T) ^ (1 / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1)) ≤ d / (4 * C) := by
    linarith [show 4 * (d / (16 * C)) = d / (4 * C) by ring]
  have hmulL : L * ((T * W ^ 2 / (k : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) +
      (W ^ 2 / (k : ℝ)) ^ (1 / (2 * (r : ℝ))) +
      (δ * W ^ 4) ^ (1 / (3 * (r : ℝ) - 2)) +
      (δ * W ^ (2 * r + 2) / T) ^ (1 / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1))) ≤ L * (d / (4 * C)) :=
    mul_le_mul_of_nonneg_left h4sum hL_pos.le
  linarith [show L * (d / (4 * C)) + d / (4 * C) * L + d / (4 * C) * L =
    (3 / 4 : ℝ) * (d / C) * L by ring]

private lemma exists_optimal_order {c : ℝ} (hc : 0 < c)
    {k n : ℕ} (hk4 : 4 ≤ k) (hn8 : k ^ 8 < n) (hnexp : (n : ℝ) < Real.exp (c * Real.log (k : ℝ) ^ 2))
    (hloglog : Real.log (3 * c * Real.log (k : ℝ)) ≤ Real.log (k : ℝ) / 6)
    (hclog : 1 ≤ c * Real.log (k : ℝ)) :
    ∃ r : ℕ, 8 ≤ r ∧ r ≤ ⌊2 * c * Real.log (k : ℝ)⌋₊ + 1 ∧
      (r : ℝ) ≤ 3 * c * Real.log (k : ℝ) ∧
      (r.factorial : ℝ) * (n : ℝ) / (k : ℝ) ^ (r + 1) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      (k : ℝ) ^ (-(1 / 4 : ℝ)) < ((r - 1).factorial : ℝ) * (n : ℝ) / (k : ℝ) ^ r := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hkgt1
  set R : ℕ := ⌊2 * c * Real.log (k : ℝ)⌋₊ + 1
  have hR_le : (R : ℝ) ≤ 3 * c * Real.log (k : ℝ) := by
    have hfl : (⌊2 * c * Real.log (k : ℝ)⌋₊ : ℝ) ≤ 2 * c * Real.log (k : ℝ) :=
      Nat.floor_le (by positivity)
    dsimp [R]; push_cast; linarith
  have hR_ge : 2 * c * Real.log (k : ℝ) < (R : ℝ) := by
    dsimp [R]; push_cast; exact Nat.lt_floor_add_one _
  have hR_pos : 0 < R := by dsimp [R]; omega
  have hR_good : (R.factorial : ℝ) * (n : ℝ) / (k : ℝ) ^ (R + 1) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hfac : (R.factorial : ℝ) ≤ (R : ℝ) ^ R := by exact_mod_cast Nat.factorial_le_pow R
    have hRpos' : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR_pos
    have hR_exp : (R : ℝ) ^ R ≤ Real.exp (c / 2 * Real.log (k : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hRpos']
      apply Real.exp_le_exp.mpr
      have h1 : Real.log (R : ℝ) ≤ Real.log (3 * c * Real.log (k : ℝ)) :=
        Real.log_le_log hRpos' hR_le
      have h2 : Real.log (R : ℝ) ≤ Real.log (k : ℝ) / 6 := h1.trans hloglog
      nlinarith
    have hnum : (R.factorial : ℝ) * (n : ℝ) ≤ Real.exp (3 / 2 * c * Real.log (k : ℝ) ^ 2) := by
      calc (R.factorial : ℝ) * (n : ℝ)
          ≤ Real.exp (c / 2 * Real.log (k : ℝ) ^ 2) * Real.exp (c * Real.log (k : ℝ) ^ 2) := by
            gcongr; exact hfac.trans hR_exp
        _ = Real.exp (3 / 2 * c * Real.log (k : ℝ) ^ 2) := by rw [← Real.exp_add]; ring_nf
    have hden : Real.exp (2 * c * Real.log (k : ℝ) ^ 2 + Real.log (k : ℝ)) ≤ (k : ℝ) ^ (R + 1) := by
      rw [← Real.rpow_natCast (k : ℝ) (R + 1), Real.rpow_def_of_pos hkpos]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith
    have hden_pos : (0 : ℝ) < (k : ℝ) ^ (R + 1) := pow_pos hkpos _
    rw [div_le_iff₀ hden_pos]
    calc (R.factorial : ℝ) * (n : ℝ)
        ≤ Real.exp (3 / 2 * c * Real.log (k : ℝ) ^ 2) := hnum
      _ ≤ Real.exp (-(1 / 4 : ℝ) * Real.log (k : ℝ)) *
            Real.exp (2 * c * Real.log (k : ℝ) ^ 2 + Real.log (k : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
      _ = (k : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (2 * c * Real.log (k : ℝ) ^ 2 + Real.log (k : ℝ)) := by
          rw [Real.rpow_def_of_pos hkpos]; ring_nf
      _ ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (R + 1) := by
          gcongr
  have hex : ∃ r : ℕ, 2 ≤ r ∧ (r.factorial : ℝ) * (n : ℝ) / (k : ℝ) ^ (r + 1) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) :=
    ⟨R, by
      have : (2 : ℝ) < (R : ℝ) := by linarith
      exact_mod_cast this.le, hR_good⟩
  classical
  let r := Nat.find hex
  have hr_spec : 2 ≤ r ∧ (r.factorial : ℝ) * (n : ℝ) / (k : ℝ) ^ (r + 1) ≤ (k : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Nat.find_spec hex
  have hr_le_R : r ≤ R := Nat.find_min' hex ⟨by
    have : (2 : ℝ) < (R : ℝ) := by linarith
    exact_mod_cast this.le, hR_good⟩
  have hr8 : 8 ≤ r := by
    by_contra hr_lt
    push Not at hr_lt
    have hkpow : k ^ (r + 1) ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have hkn : (k : ℝ) ^ (r + 1) < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt hkpow hn8
    have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hgt1 : (1 : ℝ) < (r.factorial : ℝ) * (n : ℝ) / (k : ℝ) ^ (r + 1) := by
      rw [one_lt_div (pow_pos hkpos _)]
      nlinarith
    have hkneg_le1 : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := by
      rw [Real.rpow_def_of_pos hkpos]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [hr_spec.2]
  have hr_gt : (k : ℝ) ^ (-(1 / 4 : ℝ)) < ((r - 1).factorial : ℝ) * (n : ℝ) / (k : ℝ) ^ r := by
    have hmin := Nat.find_min hex (show r - 1 < r by omega)
    push Not at hmin
    have h1 := hmin (by omega)
    rwa [show r - 1 + 1 = r by omega] at h1
  exact ⟨r, hr8, hr_le_R, (show (r : ℝ) ≤ (R : ℝ) by exact_mod_cast hr_le_R).trans hR_le,
    hr_spec.2, hr_gt⟩

private lemma konyagin_large_n {C d c : ℝ} (hC : 0 < C) (hd : 0 < d) (hc : 0 < c)
    (hexp_c : Real.exp (-(1 / (60 * c))) ≤ d / (16 * C))
    (hK : ∀ (r k n : ℕ) (L W δ : ℝ), 8 ≤ r → 2 ≤ k → 1 ≤ L → L ≤ (k : ℝ) →
      1 ≤ W → 0 < δ → (1 + L / (k : ℝ)) ^ (r + 1) ≤ 2 →
      let T : ℝ := (r.factorial : ℝ) * (n : ℝ) / (k : ℝ)
      1 ≤ T →
      ∀ U : Finset ℕ,
        (∀ u ∈ U, k < u ∧ (u : ℝ) ≤ (k : ℝ) + L ∧
          ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ W ∧
            |(n : ℝ) / (u : ℝ) - (v : ℝ) / (w : ℝ)| < δ) →
        (U.card : ℝ) ≤ C *
          (L * ((T * W ^ 2 / (k : ℝ) ^ r) ^ (1 / (2 * (r : ℝ) - 1)) +
                (W ^ 2 / (k : ℝ)) ^ (1 / (2 * (r : ℝ))) +
                (δ * W ^ 4) ^ (1 / (3 * (r : ℝ) - 2)) +
                (δ * W ^ (2 * r + 2) / T) ^ (1 / (2 * (r : ℝ) ^ 2 + (r : ℝ) - 1))) +
           (δ * W ^ 2 * (k : ℝ) ^ r * L ^ (r - 1) * (r : ℝ) ^ r / T) ^ (1 / (2 * (r : ℝ) - 1)) +
           (r : ℝ)))
    {k n : ℕ} (hk4 : 4 ≤ k) (hn8 : k ^ 8 < n) (hnexp : (n : ℝ) < Real.exp (c * Real.log (k : ℝ) ^ 2))
    (hloglog : Real.log (3 * c * Real.log (k : ℝ)) ≤ Real.log (k : ℝ) / 6)
    (hpow2 : (1 + (k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ)) ^ (⌊2 * c * Real.log (k : ℝ)⌋₊ + 2) ≤ 2)
    (hsmall : (3 * c * Real.log (k : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) < d / (4 * C) * (k : ℝ) ^ (3 / 4 : ℝ))
    (hclog : 1 ≤ c * Real.log (k : ℝ))
    (U : Finset ℕ)
    (hU_approx : ∀ u ∈ U, k < u ∧ (u : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) ∧
      ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
        |(n : ℝ) / (u : ℝ) - (v : ℝ) / (w : ℝ)| < (k : ℝ) ^ (-(1 / 4 : ℝ))) :
    (U.card : ℝ) < d * (k : ℝ) ^ (3 / 4 : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkgt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  obtain ⟨r, hr8, hr_le_R, hr_le_3c, hr_upper, hr_gt⟩ :=
    exists_optimal_order hc hk4 hn8 hnexp hloglog hclog
  set L : ℝ := (k : ℝ) ^ (3 / 4 : ℝ)
  set W : ℝ := (k : ℝ) ^ (1 / 40 : ℝ)
  set δ : ℝ := (k : ℝ) ^ (-(1 / 4 : ℝ))
  set T : ℝ := (r.factorial : ℝ) * (n : ℝ) / (k : ℝ)
  have hL_ge1 : 1 ≤ L := Real.one_le_rpow hkgt1.le (by norm_num)
  have hL_le_k : L ≤ (k : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (k : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hkgt1.le (by norm_num)
  have hW_ge1 : 1 ≤ W := Real.one_le_rpow hkgt1.le (by norm_num)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hkpos _
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hkpos _
  have hpow2_r : (1 + L / (k : ℝ)) ^ (r + 1) ≤ 2 := by
    have hbase : 1 ≤ 1 + L / (k : ℝ) := by linarith [div_nonneg hL_pos.le hkpos.le]
    calc (1 + L / (k : ℝ)) ^ (r + 1)
        ≤ (1 + L / (k : ℝ)) ^ (⌊2 * c * Real.log (k : ℝ)⌋₊ + 2) :=
          pow_le_pow_right₀ hbase (by omega)
      _ ≤ 2 := hpow2
  have hT_lo : (k : ℝ) ^ ((r : ℝ) - 5 / 4) < T := by
    have hfac_eq : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
      have : r.factorial = r * (r - 1).factorial := by
        cases r with
        | zero => omega
        | succ m => simp [Nat.factorial_succ]
      exact_mod_cast this
    have h1 : (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ r < ((r - 1).factorial : ℝ) * (n : ℝ) :=
      (lt_div_iff₀ (pow_pos hkpos _)).mp hr_gt
    have h2 : (k : ℝ) ^ ((r : ℝ) - 5 / 4) * (k : ℝ) = (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ r := by
      rw [← Real.rpow_natCast (k : ℝ) r, ← Real.rpow_add hkpos, ← Real.rpow_add_one hkpos.ne']
      congr 1
      ring
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
    have h3 : (k : ℝ) ^ ((r : ℝ) - 5 / 4) * (k : ℝ) < (r.factorial : ℝ) * (n : ℝ) := by
      rw [hfac_eq, h2]
      have hpos_lhs : 0 < (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ r := by positivity
      calc (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ r
          < ((r - 1).factorial : ℝ) * (n : ℝ) := h1
        _ ≤ (r : ℝ) * (((r - 1).factorial : ℝ) * (n : ℝ)) := by nlinarith
        _ = (r : ℝ) * ((r - 1).factorial : ℝ) * (n : ℝ) := by ring
    exact (lt_div_iff₀ hkpos).mpr h3
  have hT_ge1 : 1 ≤ T := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ ((r : ℝ) - 5 / 4) := by
      apply Real.one_le_rpow hkgt1.le
      have : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
      linarith
    linarith
  have hT_div_kr : T / (k : ℝ) ^ r ≤ δ := by
    have hEq : T / (k : ℝ) ^ r = (r.factorial : ℝ) * (n : ℝ) / (k : ℝ) ^ (r + 1) := by
      dsimp [T]
      rw [div_div, pow_succ, mul_comm ((k : ℝ) ^ r)]
    rw [hEq]
    exact hr_upper
  have hbound := hK r k n L W δ hr8 (by omega) hL_ge1 hL_le_k hW_ge1 hδ_pos hpow2_r hT_ge1 U hU_approx
  have hsum := konyagin_six_terms hr8 hk4 hc hexp_c hr_le_3c hsmall hT_lo hT_div_kr
  calc (U.card : ℝ)
      ≤ C * ((3 / 4 : ℝ) * (d / C) * L) := hbound.trans (mul_le_mul_of_nonneg_left hsum hC.le)
    _ = (3 / 4 : ℝ) * d * L := by field_simp [hC.ne']
    _ < d * L := by nlinarith

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1.H3 := by
  intro h1 h2 d hd
  obtain ⟨C, hC, hK⟩ := h2
  set M0 : ℝ := max 1 (16 * C / d)
  have hM0_ge1 : 1 ≤ M0 := le_max_left _ _
  have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one hM0_ge1
  have hlogM0_nn : 0 ≤ Real.log M0 := Real.log_nonneg hM0_ge1
  set c : ℝ := min (1 / 4) (1 / (60 * (Real.log M0 + 1)))
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) (by positivity)
  have hexp_c : Real.exp (-(1 / (60 * c))) ≤ d / (16 * C) := by
    have hc_le : c ≤ 1 / (60 * (Real.log M0 + 1)) := min_le_right _ _
    have h60c : 60 * c ≤ 1 / (Real.log M0 + 1) := by
      have := mul_le_mul_of_nonneg_left hc_le (show (0 : ℝ) ≤ 60 by norm_num)
      linarith [show 60 * (1 / (60 * (Real.log M0 + 1))) = 1 / (Real.log M0 + 1) by field_simp]
    have hinv : Real.log M0 + 1 ≤ 1 / (60 * c) := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left h60c (show 0 ≤ Real.log M0 + 1 by linarith)
      rwa [mul_one_div_cancel (by linarith : Real.log M0 + 1 ≠ 0)] at this
    calc Real.exp (-(1 / (60 * c))) ≤ Real.exp (-Real.log M0) := by
          apply Real.exp_le_exp.mpr; linarith
      _ = 1 / M0 := by rw [Real.exp_neg, Real.exp_log hM0_pos, one_div]
      _ ≤ 1 / (16 * C / d) := one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
      _ = d / (16 * C) := by field_simp
  refine ⟨c, hc, ?_⟩
  have hlog_div : Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ) ^ (1 / 4 : ℝ)) atTop (nhds 0) :=
    log_div_rpow_tendsto_zero (show (0 : ℝ) < 1 / 4 by norm_num)
  have hlog_small : ∀ᶠ k : ℕ in atTop,
      (3 * c * Real.log (k : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) < d / (4 * C) * (k : ℝ) ^ (3 / 4 : ℝ) := by
    have hpos_rhs : 0 < d / (12 * c * C) := by positivity
    filter_upwards [hlog_div.eventually (gt_mem_nhds hpos_rhs), eventually_gt_atTop (1 : ℕ)] with k hk hk1
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h14pos : (0 : ℝ) < (k : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hkpos _
    have hk' : Real.log (k : ℝ) < d / (12 * c * C) * (k : ℝ) ^ (1 / 4 : ℝ) := by
      rwa [div_lt_iff₀ h14pos] at hk
    have hpow : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hkpos]; norm_num
    calc (3 * c * Real.log (k : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ)
        < (3 * c * (d / (12 * c * C) * (k : ℝ) ^ (1 / 4 : ℝ))) * (k : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
      _ = d / (4 * C) * ((k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by
          have hc0 : c ≠ 0 := hc.ne'
          field_simp [hc0]; ring
      _ = d / (4 * C) * (k : ℝ) ^ (3 / 4 : ℝ) := by rw [hpow]
  have hlog_ge : ∀ᶠ k : ℕ in atTop, 1 ≤ c * Real.log (k : ℝ) := by
    have hlog_atTop : Tendsto (fun k : ℕ => c * Real.log (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hc (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact hlog_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [h1 d hd, log_mul_log_tendsto_div hc, eventually_pow_le_two hc,
    hlog_small, hlog_ge, eventually_ge_atTop (4 : ℕ)] with
    k hk1 hloglog hpow2 hsmall hclog hk4
  intro n hnk3 hnexp U hU
  have hU_approx : ∀ u ∈ U, k < u ∧ (u : ℝ) ≤ (k : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) ∧
      ∃ v w : ℕ, 1 ≤ w ∧ (w : ℝ) ≤ (k : ℝ) ^ (1 / 40 : ℝ) ∧
        |(n : ℝ) / (u : ℝ) - (v : ℝ) / (w : ℝ)| < (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro u hu
    obtain ⟨hku, huL, v, w, hw2, hwW, hlo, hhi⟩ := hU u hu
    exact ⟨hku, huL, v, w, by omega, hwW, approx_of_mul_ineq (by omega) hku huL hw2 hlo hhi⟩
  by_cases hn8 : n ≤ k ^ 8
  · exact hk1 n hnk3 hn8 U hU_approx
  push Not at hn8
  exact konyagin_large_n hC hd hc hexp_c hK hk4 hn8 hnexp hloglog hpow2 hsmall hclog U hU_approx

end OMA.R_Erdos1095_erdos_1095_variants_lower_solved_R1_H3_R1

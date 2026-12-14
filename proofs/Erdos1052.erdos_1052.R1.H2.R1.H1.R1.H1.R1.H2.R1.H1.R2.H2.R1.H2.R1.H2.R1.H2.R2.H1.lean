import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# Excluding the Branch with Neither 23 nor 31 in the Stripped 3^11 Balance

We cancel `257 ∣ 2^m + 1` (since `m ≡ 8 (mod 16)`) to bound the prime-power multiplicities of
`∏_{q ∈ Q} (q + 1)` by `3^5 * 19 * ∏_{q ∈ Q} q`. Every prime `q ∈ Q` is either a Mersenne prime,
a root with `ordCompl[2](q+1) ∣ 3^5 * 19`, or a child of a unique parent `p ∈ Q` with `p ∣ q + 1`.
A piecewise potential function `W` absorbs all child weights via a single telescoping sum,
yielding `∑_{q ∈ Q} 1/q < 0.1195`, whence `∏_{q ∈ Q} (1 + 1/q) ≤ exp(S) ≤ (1 - S/4)⁻⁴ < 1.129 < 1.1316`,
contradicting the balance identity.
-/

open Finset
open scoped BigOperators

private def potW (x : ℕ) : ℚ :=
  if x = 73 then 36 / 10000
  else if x = 37 then 174 / 10000
  else if x = 47 then 73 / 10000
  else if x = 53 then 98 / 10000
  else if x = 71 then 73 / 10000
  else if x = 127 then 27 / 10000
  else if x = 191 then 14 / 10000
  else 21 / (20 * (x : ℚ))

private lemma potW_nonneg (x : ℕ) : 0 ≤ potW x := by
  unfold potW
  split_ifs <;> positivity

private lemma potW_le_std {x : ℕ} (hx : 37 ≤ x) : potW x ≤ 21 / (20 * (x : ℚ)) := by
  unfold potW
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · subst h1; norm_num
  · subst h2; norm_num
  · subst h3; norm_num
  · subst h4; norm_num
  · subst h5; norm_num
  · subst h6; norm_num
  · subst h7; norm_num
  · exact le_rfl

private lemma inv_add_potW_le_std {x : ℕ} (hx : 37 ≤ x) :
    (1 : ℚ) / (x : ℚ) + potW x ≤ 41 / (20 * (x : ℚ)) := by
  have hx0 : (0 : ℚ) < x := by positivity
  have h1 := potW_le_std hx
  calc (1 : ℚ) / x + potW x
      ≤ 1 / x + 21 / (20 * x) := by linarith
    _ = 41 / (20 * x) := by field_simp; ring

private lemma child_charge {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp37 : 37 ≤ p) (hq37 : 37 ≤ q) (hdvd : p ∣ q + 1) :
    (1 : ℚ) / (q : ℚ) + potW q ≤ potW p := by
  have h2dvd : 2 ∣ q + 1 := by
    have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
    omega
  have hcop : Nat.Coprime 2 p := by
    have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    exact Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hpodd)
  have h2p : 2 * p ∣ q + 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hdvd
  obtain ⟨k, hk⟩ := h2p
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, mul_zero] at hk
    omega
  have hq_ge_2p : 2 * p - 1 ≤ q := by
    have : 2 * p * 1 ≤ 2 * p * k := Nat.mul_le_mul_left _ hk1
    omega
  have hstep : ∀ {M : ℕ}, 0 < M → M ≤ q → (41 : ℚ) / (20 * M) ≤ potW p →
      (1 : ℚ) / q + potW q ≤ potW p := by
    intro M hM hMq hbound
    have hM0 : (0 : ℚ) < M := by positivity
    have hq0 : (0 : ℚ) < q := by positivity
    have hMq' : (M : ℚ) ≤ q := by exact_mod_cast hMq
    calc (1 : ℚ) / q + potW q
        ≤ 41 / (20 * q) := inv_add_potW_le_std hq37
      _ ≤ 41 / (20 * M) := by
          gcongr
      _ ≤ potW p := hbound
  by_cases hp73 : p = 73
  · subst hp73
    have hk5 : 5 ≤ k := by
      by_contra hlt
      interval_cases k
      · have : q = 145 := by omega
        subst this; norm_num at hq
      · have : q = 291 := by omega
        subst this; norm_num at hq
      · have : q = 437 := by omega
        subst this; norm_num at hq
      · have : q = 583 := by omega
        subst this; norm_num at hq
    exact hstep (by omega) (by omega : 584 ≤ q) (by norm_num [potW])
  · by_cases hp37' : p = 37
    · subst hp37'
      by_cases hk1' : k = 1
      · have hq73 : q = 73 := by omega
        subst hq73; norm_num [potW]
      · have hk6 : 6 ≤ k := by
          by_contra hlt
          interval_cases k
          · exact hk1' rfl
          · have : q = 147 := by omega
            subst this; norm_num at hq
          · have : q = 221 := by omega
            subst this; norm_num at hq
          · have : q = 295 := by omega
            subst this; norm_num at hq
          · have : q = 369 := by omega
            subst this; norm_num at hq
        exact hstep (by omega) (by omega : 443 ≤ q) (by norm_num [potW])
    · by_cases hp47 : p = 47
      · subst hp47
        have hk3 : 3 ≤ k := by
          by_contra hlt
          interval_cases k
          · have : q = 93 := by omega
            subst this; norm_num at hq
          · have : q = 187 := by omega
            subst this; norm_num at hq
        exact hstep (by omega) (by omega : 281 ≤ q) (by norm_num [potW])
      · by_cases hp53 : p = 53
        · subst hp53
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1' : k = 1 := by omega
            have : q = 105 := by omega
            subst this; norm_num at hq
          exact hstep (by omega) (by omega : 211 ≤ q) (by norm_num [potW])
        · by_cases hp71 : p = 71
          · subst hp71
            have hk2 : 2 ≤ k := by
              by_contra hlt
              have hk1' : k = 1 := by omega
              have : q = 141 := by omega
              subst this; norm_num at hq
            exact hstep (by omega) (by omega : 283 ≤ q) (by norm_num [potW])
          · by_cases hp127 : p = 127
            · subst hp127
              have hk3 : 3 ≤ k := by
                by_contra hlt
                interval_cases k
                · have : q = 253 := by omega
                  subst this; norm_num at hq
                · have : q = 507 := by omega
                  subst this; norm_num at hq
              exact hstep (by omega) (by omega : 761 ≤ q) (by norm_num [potW])
            · by_cases hp191 : p = 191
              · subst hp191
                have hk4 : 4 ≤ k := by
                  by_contra hlt
                  interval_cases k
                  · have : q = 381 := by omega
                    subst this; norm_num at hq
                  · have : q = 763 := by omega
                    subst this; norm_num at hq
                  · have : q = 1145 := by omega
                    subst this; norm_num at hq
                exact hstep (by omega) (by omega : 1527 ≤ q) (by norm_num [potW])
              · have hwp : potW p = 21 / (20 * (p : ℚ)) := by
                  simp [potW, hp73, hp37', hp47, hp53, hp71, hp127, hp191]
                rw [hwp]
                have hp0 : (0 : ℚ) < p := by positivity
                have hq0 : (0 : ℚ) < q := by positivity
                have h2p1 : (2 * p - 1 : ℚ) ≤ q := by
                  have : (2 * p - 1 : ℕ) ≤ q := hq_ge_2p
                  have hle : (2 * p : ℕ) - 1 + 1 = 2 * p := by omega
                  have : ((2 * p - 1 : ℕ) : ℚ) ≤ q := by exact_mod_cast this
                  have hcast : ((2 * p - 1 : ℕ) : ℚ) = 2 * (p : ℚ) - 1 := by
                    have h1 : 1 ≤ 2 * p := by omega
                    rw [Nat.cast_sub h1]; push_cast; ring
                  linarith
                have h2p_pos : (0 : ℚ) < 2 * (p : ℚ) - 1 := by
                  have : (37 : ℚ) ≤ p := by exact_mod_cast hp37
                  linarith
                calc (1 : ℚ) / q + potW q
                    ≤ 41 / (20 * q) := inv_add_potW_le_std hq37
                  _ ≤ 41 / (20 * (2 * p - 1)) := by gcongr
                  _ ≤ 21 / (20 * p) := by
                      rw [div_le_div_iff₀ (by positivity) (by positivity)]
                      have : (37 : ℚ) ≤ p := by exact_mod_cast hp37
                      nlinarith

private lemma dvd_257_two_pow_add_one {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  have hdecomp : m = 16 * (m / 16) + 8 := by omega
  have h16 : 2 ^ 16 ≡ 1 [MOD 257] := by decide
  have hpow : 2 ^ m ≡ 256 [MOD 257] := by
    conv_lhs => rw [hdecomp, pow_add, pow_mul]
    have h1 := h16.pow (m / 16)
    rw [one_pow] at h1
    exact (h1.mul_right (2 ^ 8)).trans (by decide : 1 * 2 ^ 8 ≡ 256 [MOD 257])
  have hadd : 2 ^ m + 1 ≡ 256 + 1 [MOD 257] := hpow.add_right 1
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hadd)

private lemma geom_half_sum_le (n : ℕ) :
    ∑ i ∈ range n, ((1 : ℚ) / 2) ^ i ≤ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hform : ∀ t : ℕ, ∑ i ∈ range t, ((1 : ℚ) / 2) ^ i = 2 - 2 * ((1 : ℚ) / 2) ^ t := by
      intro t
      induction t with
      | zero => simp
      | succ j ihj =>
        rw [sum_range_succ, ihj]
        ring
    rw [hform]
    have hpos : (0 : ℚ) ≤ 2 * ((1 : ℚ) / 2) ^ (k + 1) := by positivity
    linarith

private lemma sum_mersenne_tail_le (K : Finset ℕ) (hK : ∀ k ∈ K, 13 ≤ k) :
    ∑ k ∈ K, (1 : ℚ) / (2 ^ k - 1 : ℚ) ≤ 2 / 8191 := by
  let N := K.sup id + 1
  have hsub : K ⊆ Ico 13 N := by
    intro k hk
    rw [mem_Ico]
    exact ⟨hK k hk, Nat.lt_succ_of_le (le_sup (f := id) hk)⟩
  have hnonneg : ∀ k ∈ Ico 13 N, (0 : ℚ) ≤ 1 / (2 ^ k - 1 : ℚ) := by
    intro k hk
    have hk13 : 13 ≤ k := (mem_Ico.mp hk).1
    have h2 : (8192 : ℚ) ≤ 2 ^ k := by
      calc (8192 : ℚ) = (2 : ℚ) ^ 13 := by norm_num
        _ ≤ (2 : ℚ) ^ k := by gcongr; norm_num
    have : (0 : ℚ) < 2 ^ k - 1 := by linarith
    positivity
  have h1 : ∑ k ∈ K, (1 : ℚ) / (2 ^ k - 1 : ℚ) ≤ ∑ k ∈ Ico 13 N, (1 : ℚ) / (2 ^ k - 1 : ℚ) :=
    sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnonneg k hk
  have h2 : ∑ k ∈ Ico 13 N, (1 : ℚ) / (2 ^ k - 1 : ℚ) ≤
      ∑ k ∈ Ico 13 N, (8192 / 8191 : ℚ) * ((1 : ℚ) / 2) ^ k := by
    apply sum_le_sum
    intro k hk
    have hk13 : 13 ≤ k := (mem_Ico.mp hk).1
    have h2k : (8192 : ℚ) ≤ (2 : ℚ) ^ k := by
      calc (8192 : ℚ) = (2 : ℚ) ^ 13 := by norm_num
        _ ≤ (2 : ℚ) ^ k := by gcongr; norm_num
    have hpos1 : (0 : ℚ) < (2 : ℚ) ^ k - 1 := by linarith
    have hpos2 : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    rw [one_div_pow, ← mul_div_assoc, div_le_div_iff₀ hpos1 (by positivity)]
    linarith
  have h3 : ∑ k ∈ Ico 13 N, ((1 : ℚ) / 2) ^ k ≤ 1 / 4096 := by
    by_cases hN : 13 ≤ N
    · have hshift : ∑ k ∈ Ico 13 N, ((1 : ℚ) / 2) ^ k =
          ((1 : ℚ) / 2) ^ 13 * ∑ i ∈ range (N - 13), ((1 : ℚ) / 2) ^ i := by
        rw [mul_sum]
        refine sum_nbij (fun k => k - 13) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Ico] at hk; rw [mem_range]; omega
        · intro a ha b hb hab; rw [mem_coe, mem_Ico] at ha hb; dsimp only at hab; omega
        · intro i hi; rw [mem_coe, mem_range] at hi
          exact ⟨i + 13, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro k hk; rw [mem_Ico] at hk
          rw [← pow_add, show 13 + (k - 13) = k by omega]
      rw [hshift]
      have hle := geom_half_sum_le (N - 13)
      calc ((1 : ℚ) / 2) ^ 13 * ∑ i ∈ range (N - 13), ((1 : ℚ) / 2) ^ i
          ≤ ((1 : ℚ) / 2) ^ 13 * 2 := by nlinarith
        _ = 1 / 4096 := by norm_num
    · have hemp : Ico 13 N = ∅ := Ico_eq_empty (by omega)
      rw [hemp, sum_empty]
      norm_num
  calc ∑ k ∈ K, (1 : ℚ) / (2 ^ k - 1 : ℚ)
      ≤ ∑ k ∈ Ico 13 N, (8192 / 8191 : ℚ) * ((1 : ℚ) / 2) ^ k := h1.trans h2
    _ = (8192 / 8191 : ℚ) * ∑ k ∈ Ico 13 N, ((1 : ℚ) / 2) ^ k := (mul_sum ..).symm
    _ ≤ (8192 / 8191 : ℚ) * (1 / 4096) := by nlinarith
    _ = 2 / 8191 := by norm_num

private lemma exp_le_inv_quartic {x : ℝ} (hx : x < 4) :
    Real.exp x ≤ ((1 - x / 4)⁻¹) ^ 4 := by
  have h1 : 1 - x / 4 ≤ Real.exp (-(x / 4)) := by
    have := Real.add_one_le_exp (-(x / 4))
    linarith
  have hpos : 0 < 1 - x / 4 := by linarith
  have h2 : Real.exp (x / 4) ≤ (1 - x / 4)⁻¹ := by
    rw [Real.exp_neg] at h1
    exact (le_inv_comm₀ hpos (Real.exp_pos _)).mp h1
  have h3 : Real.exp x = (Real.exp (x / 4)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [h3]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h2 4


private lemma qr3_nonexc_bound {q k a : ℕ} (hqP : q.Prime) (hq37 : 37 ≤ q)
    (h47 : q ≠ 47) (h71 : q ≠ 71) (h53 : q ≠ 53)
    (hpow : q + 1 = 2 ^ k * 3 ^ a) (hk1 : 1 ≤ k) (ha1 : 1 ≤ a) :
    (1 : ℚ) / q + potW q ≤ (67 / 10000 : ℚ) * (a : ℚ) := by
  by_cases ha_eq1 : a = 1
  · rw [ha_eq1]; push_cast
    have hqk : q + 1 = 2 ^ k * 3 := by simpa [ha_eq1] using hpow
    by_cases hk6 : k = 6
    · have : q = 191 := by rw [hk6] at hqk; norm_num at hqk; omega
      subst this; norm_num [potW]
    · have hk7 : 7 ≤ k := by
        by_contra hlt
        interval_cases k <;> norm_num at hqk
        all_goals try omega
        have : q = 95 := by omega
        subst this; norm_num at hqP
      have hq383 : 383 ≤ q := by
        have : 128 ≤ 2 ^ k := (show 128 = 2 ^ 7 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) hk7)
        omega
      have hq383' : (383 : ℚ) ≤ q := by exact_mod_cast hq383
      calc (1 : ℚ) / q + potW q
          ≤ 41 / (20 * q) := inv_add_potW_le_std hq37
        _ ≤ 41 / (20 * 383) := by gcongr
        _ ≤ (67 / 10000 : ℚ) * 1 := by norm_num
  · by_cases ha_eq2 : a = 2
    · rw [ha_eq2]; push_cast
      have hqk : q + 1 = 2 ^ k * 9 := by simpa [ha_eq2] using hpow
      have hk5 : 5 ≤ k := by
        by_contra hlt
        interval_cases k <;> norm_num at hqk
        all_goals try omega
        have : q = 143 := by omega
        subst this; norm_num at hqP
      have hq287 : 287 ≤ q := by
        have : 32 ≤ 2 ^ k := (show 32 = 2 ^ 5 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) hk5)
        omega
      have hq287' : (287 : ℚ) ≤ q := by exact_mod_cast hq287
      calc (1 : ℚ) / q + potW q
          ≤ 41 / (20 * q) := inv_add_potW_le_std hq37
        _ ≤ 41 / (20 * 287) := by gcongr
        _ ≤ (67 / 10000 : ℚ) * 2 := by norm_num
    · by_cases ha_eq3 : a = 3
      · rw [ha_eq3]; push_cast
        have hqk : q + 1 = 2 ^ k * 27 := by simpa [ha_eq3] using hpow
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1' : k = 1 := by omega
          exact h53 (by rw [hk1'] at hqk; norm_num at hqk; omega)
        have hq107 : 107 ≤ q := by
          have : 4 ≤ 2 ^ k := (show 4 = 2 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_right (by omega) hk2)
          omega
        have hq107' : (107 : ℚ) ≤ q := by exact_mod_cast hq107
        calc (1 : ℚ) / q + potW q
            ≤ 41 / (20 * q) := inv_add_potW_le_std hq37
          _ ≤ 41 / (20 * 107) := by gcongr
          _ ≤ (67 / 10000 : ℚ) * 3 := by norm_num
      · have ha4 : 4 ≤ a := by omega
        have hq161 : 161 ≤ q := by
          have h1 : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
          have h2 : 81 ≤ 3 ^ a := by
            calc 81 = 3 ^ 4 := by norm_num
              _ ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) ha4
          have h3 : 2 * 81 ≤ 2 ^ k * 3 ^ a := Nat.mul_le_mul h1 h2
          omega
        have hq161' : (161 : ℚ) ≤ q := by exact_mod_cast hq161
        have ha4' : (4 : ℚ) ≤ a := by exact_mod_cast ha4
        calc (1 : ℚ) / q + potW q
            ≤ 41 / (20 * q) := inv_add_potW_le_std hq37
          _ ≤ 41 / (20 * 161) := by gcongr
          _ ≤ (67 / 10000 : ℚ) * 4 := by norm_num
          _ ≤ (67 / 10000 : ℚ) * a := by nlinarith

private lemma step8_contra {m : ℕ} {Q : Finset ℕ} (hm : 128 ≤ m)
    (hQpos : ∀ q ∈ Q, 0 < q)
    (hbal : (2 ^ m + 1) * 2097152 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (m + 1) * 1186569 * (∏ q ∈ Q, q))
    (hS_rat : ∑ q ∈ Q, (1 : ℚ) / (q : ℚ) ≤ 1195 / 10000) : False := by
  have hS_real : ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ≤ 1195 / 10000 := by
    have h : ((∑ q ∈ Q, (1 : ℚ) / (q : ℚ) : ℚ) : ℝ) ≤ ((1195 / 10000 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hS_rat
    push_cast at h
    exact h
  have hprod_le : ∏ q ∈ Q, ((q + 1 : ℝ) / (q : ℝ)) ≤ ((1 - (1195 / 10000 : ℝ) / 4)⁻¹) ^ 4 := by
    have h1 : ∏ q ∈ Q, ((q + 1 : ℝ) / (q : ℝ)) ≤ ∏ q ∈ Q, Real.exp ((1 : ℝ) / (q : ℝ)) := by
      apply prod_le_prod
      · intro q hq; positivity
      · intro q hq
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hQpos q hq
        rw [show ((q + 1 : ℝ) / q) = 1 / q + 1 by field_simp; ring]
        exact Real.add_one_le_exp (1 / q)
    rw [← Real.exp_sum] at h1
    calc ∏ q ∈ Q, ((q + 1 : ℝ) / (q : ℝ))
        ≤ Real.exp (∑ q ∈ Q, (1 : ℝ) / (q : ℝ)) := h1
      _ ≤ Real.exp (1195 / 10000 : ℝ) := Real.exp_le_exp.mpr hS_real
      _ ≤ ((1 - (1195 / 10000 : ℝ) / 4)⁻¹) ^ 4 := exp_le_inv_quartic (by norm_num)
  have hprod_eq : ∏ q ∈ Q, ((q + 1 : ℝ) / (q : ℝ)) =
      ((2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ m + 1)) * (1186569 / 2097152 : ℝ) := by
    have hbal_R : ((2 : ℝ) ^ m + 1) * 2097152 * (∏ q ∈ Q, ((q : ℝ) + 1)) =
        (2 : ℝ) ^ (m + 1) * 1186569 * (∏ q ∈ Q, (q : ℝ)) := by
      have h : (((2 ^ m + 1) * 2097152 * (∏ q ∈ Q, (q + 1)) : ℕ) : ℝ) =
          (((2 ^ (m + 1) * 1186569 * (∏ q ∈ Q, q) : ℕ) : ℝ)) := by exact_mod_cast hbal
      push_cast [Nat.cast_prod] at h
      exact h
    have hden_pos : (0 : ℝ) < ∏ q ∈ Q, (q : ℝ) := by
      apply prod_pos
      intro q hq
      exact_mod_cast hQpos q hq
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m + 1 := by positivity
    rw [prod_div_distrib]
    field_simp
    linarith
  have h2m_lower : (19999 / 10000 : ℝ) ≤ (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ m + 1) := by
    have h2pow : (20000 : ℝ) ≤ (2 : ℝ) ^ m := by
      calc (20000 : ℝ) ≤ (2 : ℝ) ^ 15 := by norm_num
        _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ]
    linarith
  have hnum_contra : ((1 - (1195 / 10000 : ℝ) / 4)⁻¹) ^ 4 <
      (19999 / 10000 : ℝ) * (1186569 / 2097152 : ℝ) := by norm_num
  have hprod_ge : (19999 / 10000 : ℝ) * (1186569 / 2097152 : ℝ) ≤
      ∏ q ∈ Q, ((q + 1 : ℝ) / (q : ℝ)) := by
    rw [hprod_eq]
    nlinarith
  linarith

private lemma core_no_ge37 (m : ℕ) (Q : Finset ℕ) (hm : 128 ≤ m) (hphase : m % 16 = 8)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧
      q ∉ ({5, 7, 11, 17, 19, 43, 67, 83, 257, 331, 661} : Finset ℕ))
    (hbal : (2 ^ m + 1) * 2097152 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (m + 1) * 1186569 * (∏ q ∈ Q, q))
    (hge37 : ∀ q ∈ Q, 37 ≤ q) : False := by
  classical
  -- Step 1: Cancel 257 from the balance equation.
  obtain ⟨u, hu⟩ := dvd_257_two_pow_add_one hphase
  have hu_pos : 0 < u := by
    by_contra h
    have hu0 : u = 0 := by omega
    rw [hu0, mul_zero] at hu
    have : 0 < 2 ^ m + 1 := by positivity
    omega
  have hbal' : u * 2097152 * (∏ q ∈ Q, (q + 1)) = 2 ^ (m + 1) * 4617 * (∏ q ∈ Q, q) := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 257)
    calc 257 * (u * 2097152 * ∏ q ∈ Q, (q + 1))
        = (257 * u) * 2097152 * ∏ q ∈ Q, (q + 1) := by ring
      _ = (2 ^ m + 1) * 2097152 * ∏ q ∈ Q, (q + 1) := by rw [← hu]
      _ = 2 ^ (m + 1) * 1186569 * ∏ q ∈ Q, q := hbal
      _ = 257 * (2 ^ (m + 1) * 4617 * ∏ q ∈ Q, q) := by ring
  -- Step 2: Odd prime multiplicity bound from hbal'.
  have hprod_pos : ∏ q ∈ Q, q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q hq; exact (hQ q hq).1.ne_zero
  have hprod1_pos : ∏ q ∈ Q, (q + 1) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q _; omega
  have hodd_fac : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ Q, (q + 1).factorization r ≤ (4617 : ℕ).factorization r + ∑ q ∈ Q, q.factorization r := by
    intro r hr hr2
    have hL : (u * 2097152 * ∏ q ∈ Q, (q + 1)).factorization r =
        u.factorization r + (2097152 : ℕ).factorization r + ∑ q ∈ Q, (q + 1).factorization r := by
      rw [Nat.factorization_mul (by positivity) hprod1_pos,
        Nat.factorization_mul hu_pos.ne' (by norm_num),
        Nat.factorization_prod (fun q _ => by omega)]
      simp
    have hR : (2 ^ (m + 1) * 4617 * ∏ q ∈ Q, q).factorization r =
        (2 ^ (m + 1)).factorization r + (4617 : ℕ).factorization r + ∑ q ∈ Q, q.factorization r := by
      rw [Nat.factorization_mul (by positivity) hprod_pos,
        Nat.factorization_mul (by positivity) (by norm_num),
        Nat.factorization_prod (fun q hq => (hQ q hq).1.ne_zero)]
      simp
    have h2pow : (2 ^ (m + 1)).factorization r = 0 := by
      rw [Nat.factorization_pow]
      simp [Nat.Prime.factorization Nat.prime_two, hr2.symm]
    have h209 : (2097152 : ℕ).factorization r = 0 := by
      have : (2097152 : ℕ) = 2 ^ 21 := by norm_num
      rw [this, Nat.factorization_pow]
      simp [Nat.Prime.factorization Nat.prime_two, hr2.symm]
    have heq := congrArg (fun n => n.factorization r) hbal'
    rw [hL, hR, h2pow, h209] at heq
    omega
  have h4617_fac : ∀ r : ℕ, r.Prime →
      (4617 : ℕ).factorization r = if r = 3 then 5 else if r = 19 then 1 else 0 := by
    intro r hr
    have h4617 : (4617 : ℕ) = 3 ^ 5 * 19 := by norm_num
    rw [h4617, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.Prime.factorization (by norm_num : Nat.Prime 3),
      Nat.Prime.factorization (by norm_num : Nat.Prime 19), Finsupp.single_apply, eq_comm]
    split_ifs <;> omega
  have hsum_q_fac : ∀ r : ℕ, r.Prime → ∑ q ∈ Q, q.factorization r = if r ∈ Q then 1 else 0 := by
    intro r hr
    have hterm : ∀ q ∈ Q, q.factorization r = if q = r then 1 else 0 := by
      intro q hq
      rw [(hQ q hq).1.factorization]
      simp [Finsupp.single_apply, eq_comm]
    rw [sum_congr rfl hterm, sum_ite_eq']
  have hv3_sum : ∑ q ∈ Q, (q + 1).factorization 3 ≤ 5 := by
    have h1 := hodd_fac 3 (by norm_num) (by norm_num)
    rw [h4617_fac 3 (by norm_num), hsum_q_fac 3 (by norm_num)] at h1
    have h3not : 3 ∉ Q := fun h => (hQ 3 h).2.2.1 rfl
    simpa [h3not] using h1
  have hv19_sum : ∑ q ∈ Q, (q + 1).factorization 19 ≤ 1 := by
    have h1 := hodd_fac 19 (by norm_num) (by norm_num)
    rw [h4617_fac 19 (by norm_num), hsum_q_fac 19 (by norm_num)] at h1
    have h19not : 19 ∉ Q := fun h => (hQ 19 h).2.2.2 (by simp)
    simpa [h19not] using h1
  have hvQ_sum : ∀ p ∈ Q, ∑ q ∈ Q, (q + 1).factorization p ≤ 1 := by
    intro p hp
    have h1 := hodd_fac p (hQ p hp).1 (hQ p hp).2.1
    rw [h4617_fac p (hQ p hp).1, hsum_q_fac p (hQ p hp).1] at h1
    have hp3 : p ≠ 3 := (hQ p hp).2.2.1
    have hp19 : p ≠ 19 := fun h => (hQ p hp).2.2.2 (by simp [h])
    simpa [hp, hp3, hp19] using h1
  have hfac_support : ∀ q ∈ Q, ∀ r : ℕ, r.Prime → r ∣ q + 1 →
      r = 2 ∨ r = 3 ∨ r = 19 ∨ r ∈ Q := by
    intro q hq r hr hrd
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    by_cases hr3 : r = 3
    · exact Or.inr (Or.inl hr3)
    by_cases hr19 : r = 19
    · exact Or.inr (Or.inr (Or.inl hr19))
    by_cases hrQ : r ∈ Q
    · exact Or.inr (Or.inr (Or.inr hrQ))
    exfalso
    have h1 := hodd_fac r hr hr2
    rw [h4617_fac r hr, hsum_q_fac r hr] at h1
    simp only [hr3, hr19, hrQ, ↓reduceIte, add_zero] at h1
    have hpos : 1 ≤ (q + 1).factorization r :=
      Nat.Prime.factorization_pos_of_dvd hr (by omega) hrd
    have hle : (q + 1).factorization r ≤ ∑ x ∈ Q, (x + 1).factorization r :=
      single_le_sum (f := fun x => (x + 1).factorization r) (fun _ _ => Nat.zero_le _) hq
    omega
  -- Step 3: Partition Q into children Q_C, non-Mersenne roots Q_R, and Mersenne primes Q_M.
  let Q_C : Finset ℕ := Q.filter (fun q => ∃ p ∈ Q, p ∣ q + 1)
  let Q_R : Finset ℕ := (Q \ Q_C).filter (fun q => 3 ∣ q + 1 ∨ 19 ∣ q + 1)
  let Q_M : Finset ℕ := (Q \ Q_C) \ Q_R
  have hQC_sub : Q_C ⊆ Q := filter_subset _ _
  have hQR_sub : Q_R ⊆ Q := (filter_subset _ _).trans sdiff_subset
  have hQM_sub : Q_M ⊆ Q := sdiff_subset.trans sdiff_subset
  have hpart_sum : ∀ f : ℕ → ℚ,
      ∑ q ∈ Q, f q = ∑ q ∈ Q_M, f q + ∑ q ∈ Q_R, f q + ∑ q ∈ Q_C, f q := by
    intro f
    have h1 : Q = (Q \ Q_C) ∪ Q_C := (sdiff_union_of_subset hQC_sub).symm
    have h2 : Q \ Q_C = Q_M ∪ Q_R := (sdiff_union_of_subset (filter_subset _ _)).symm
    have hd1 : Disjoint (Q \ Q_C) Q_C := disjoint_sdiff_self_left
    have hd2 : Disjoint Q_M Q_R := disjoint_sdiff_self_left
    rw [h1, sum_union hd1, h2, sum_union hd2]
  -- Step 4: Telescoping potential bound on Q_C via injective parent choice.
  let par (q : ℕ) : ℕ := if h : ∃ p ∈ Q, p ∣ q + 1 then Classical.choose h else 0
  have hpar_spec : ∀ q ∈ Q_C, par q ∈ Q ∧ par q ∣ q + 1 := by
    intro q hq
    have hex : ∃ p ∈ Q, p ∣ q + 1 := (mem_filter.mp hq).2
    simp only [par, dif_pos hex]
    exact Classical.choose_spec hex
  have hpar_inj : Set.InjOn par (Q_C : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    by_contra hne
    have h1 := hpar_spec q1 hq1
    have h2 := hpar_spec q2 hq2
    rw [heq] at h1
    set p := par q2
    have hp := h2.1
    have hpos1 : 1 ≤ (q1 + 1).factorization p :=
      Nat.Prime.factorization_pos_of_dvd (hQ p hp).1 (by omega) h1.2
    have hpos2 : 1 ≤ (q2 + 1).factorization p :=
      Nat.Prime.factorization_pos_of_dvd (hQ p hp).1 (by omega) h2.2
    have hpair_sub : ({q1, q2} : Finset ℕ) ⊆ Q := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hQC_sub hq1
      · exact hQC_sub hq2
    have hsum2 : (q1 + 1).factorization p + (q2 + 1).factorization p ≤
        ∑ q ∈ Q, (q + 1).factorization p := by
      calc (q1 + 1).factorization p + (q2 + 1).factorization p
          = ∑ q ∈ ({q1, q2} : Finset ℕ), (q + 1).factorization p := (sum_pair (f := fun q => (q + 1).factorization p) hne).symm
        _ ≤ ∑ q ∈ Q, (q + 1).factorization p := sum_le_sum_of_subset hpair_sub
    have hle1 := hvQ_sum p hp
    omega
  have htele : ∑ q ∈ Q, (1 : ℚ) / (q : ℚ) ≤
      ∑ q ∈ Q_M, ((1 : ℚ) / q + potW q) + ∑ q ∈ Q_R, ((1 : ℚ) / q + potW q) := by
    have hC_step : ∑ q ∈ Q_C, ((1 : ℚ) / q + potW q) ≤ ∑ p ∈ Q, potW p := by
      calc ∑ q ∈ Q_C, ((1 : ℚ) / q + potW q)
          ≤ ∑ q ∈ Q_C, potW (par q) := by
              apply sum_le_sum
              intro q hq
              have hps := hpar_spec q hq
              exact child_charge (hQ _ hps.1).1 (hQ q (hQC_sub hq)).1
                (hge37 _ hps.1) (hge37 q (hQC_sub hq)) hps.2
        _ = ∑ p ∈ Q_C.image par, potW p := (sum_image hpar_inj).symm
        _ ≤ ∑ p ∈ Q, potW p := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro p hp
                obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
                exact (hpar_spec q hq).1
              · intro p _ _; exact potW_nonneg p
    have hQ_inv := hpart_sum (fun q => (1 : ℚ) / (q : ℚ))
    have hQ_W := hpart_sum potW
    rw [sum_add_distrib] at hC_step
    rw [sum_add_distrib, sum_add_distrib]
    linarith
  -- Step 5: Bound Q_M (Mersenne primes ≥ 37).
  have hQM_pow : ∀ q ∈ Q_M, q + 1 = 2 ^ ((q + 1).factorization 2) := by
    intro q hq
    have hqQ : q ∈ Q := hQM_sub hq
    have hnotC : q ∉ Q_C := (mem_sdiff.mp (mem_sdiff.mp hq).1).2
    have hnotR : q ∉ Q_R := (mem_sdiff.mp hq).2
    have hno3 : ¬ 3 ∣ q + 1 := fun h =>
      hnotR (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, Or.inl h⟩)
    have hno19 : ¬ 19 ∣ q + 1 := fun h =>
      hnotR (mem_filter.mpr ⟨(mem_sdiff.mp hq).1, Or.inr h⟩)
    have hnoQ : ∀ p ∈ Q, ¬ p ∣ q + 1 := fun p hp hd =>
      hnotC (mem_filter.mpr ⟨hqQ, ⟨p, hp, hd⟩⟩)
    have hsupp : (q + 1).factorization.support ⊆ {2} := by
      intro r hr
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hr
      rcases hfac_support q hqQ r hr.1 hr.2.1 with rfl | rfl | rfl | hrQ
      · simp
      · exact absurd hr.2.1 hno3
      · exact absurd hr.2.1 hno19
      · exact absurd hr.2.1 (hnoQ r hrQ)
    have hprod := Nat.prod_factorization_pow_eq_self (show q + 1 ≠ 0 by omega)
    rw [Finsupp.prod] at hprod
    have hprod2 : ∏ r ∈ (q + 1).factorization.support, r ^ (q + 1).factorization r =
        ∏ r ∈ ({2} : Finset ℕ), r ^ (q + 1).factorization r := by
      apply prod_subset hsupp
      intro r _ hnr
      have : (q + 1).factorization r = 0 := Finsupp.notMem_support_iff.mp hnr
      simp [this]
    simpa using (hprod2.symm.trans hprod).symm
  have hQM_bound : ∑ q ∈ Q_M, ((1 : ℚ) / q + potW q) ≤
      (1 : ℚ) / 127 + potW 127 + (41 / 20 : ℚ) * (2 / 8191) := by
    let Q_M' := Q_M.erase 127
    have hsplit : ∑ q ∈ Q_M, ((1 : ℚ) / q + potW q) ≤
        ((1 : ℚ) / 127 + potW 127) + ∑ q ∈ Q_M', ((1 : ℚ) / q + potW q) := by
      by_cases h127 : 127 ∈ Q_M
      · have h1 := add_sum_erase Q_M (fun q => (1 : ℚ) / q + potW q) h127
        dsimp only [Q_M']; linarith
      · dsimp only [Q_M']; rw [erase_eq_of_notMem h127]
        have : (0 : ℚ) ≤ 1 / 127 + potW 127 := by norm_num [potW]
        linarith
    have hk_ge13 : ∀ q ∈ Q_M', 13 ≤ (q + 1).factorization 2 := by
      intro q hq
      have hqM : q ∈ Q_M := mem_of_mem_erase hq
      have hq127 : q ≠ 127 := (mem_erase.mp hq).1
      have hqP : q.Prime := (hQ q (hQM_sub hqM)).1
      have hq37 : 37 ≤ q := hge37 q (hQM_sub hqM)
      have hpow := hQM_pow q hqM
      set k := (q + 1).factorization 2
      by_contra hlt
      interval_cases k <;> norm_num at hpow
      all_goals try omega
      · have : q = 63 := by omega
        subst this; norm_num at hqP
      · have : q = 255 := by omega
        subst this; norm_num at hqP
      · have : q = 511 := by omega
        subst this; norm_num at hqP
      · have : q = 1023 := by omega
        subst this; norm_num at hqP
      · have : q = 2047 := by omega
        subst this; norm_num at hqP
      · have : q = 4095 := by omega
        subst this; norm_num at hqP
    have htail : ∑ q ∈ Q_M', ((1 : ℚ) / q + potW q) ≤ (41 / 20 : ℚ) * (2 / 8191) := by
      have h1 : ∑ q ∈ Q_M', ((1 : ℚ) / q + potW q) ≤
          (41 / 20 : ℚ) * ∑ q ∈ Q_M', (1 : ℚ) / (q : ℚ) := by
        rw [mul_sum]
        apply sum_le_sum
        intro q hq
        have h := inv_add_potW_le_std (hge37 q (hQM_sub (mem_of_mem_erase hq)))
        linarith [show (41 : ℚ) / (20 * q) = (41 / 20 : ℚ) * (1 / q) by ring]
      have hinj : Set.InjOn (fun q : ℕ => (q + 1).factorization 2) (Q_M' : Set ℕ) := by
        intro q1 h1 q2 h2 heq
        dsimp only at heq
        have hp1 := hQM_pow q1 (mem_of_mem_erase h1)
        have hp2 := hQM_pow q2 (mem_of_mem_erase h2)
        rw [heq] at hp1
        omega
      have hsum_k : ∑ q ∈ Q_M', (1 : ℚ) / (q : ℚ) =
          ∑ k ∈ Q_M'.image (fun q => (q + 1).factorization 2), (1 : ℚ) / (2 ^ k - 1 : ℚ) := by
        rw [sum_image hinj]
        apply sum_congr rfl
        intro q hq
        have hp := hQM_pow q (mem_of_mem_erase hq)
        have hcast : (q : ℚ) = (2 : ℚ) ^ ((q + 1).factorization 2) - 1 := by
          have : (q : ℚ) + 1 = (2 : ℚ) ^ ((q + 1).factorization 2) := by exact_mod_cast hp
          linarith
        rw [hcast]
      have htail2 : ∑ k ∈ Q_M'.image (fun q => (q + 1).factorization 2), (1 : ℚ) / (2 ^ k - 1 : ℚ) ≤
          2 / 8191 := by
        apply sum_mersenne_tail_le
        intro k hk
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hk
        exact hk_ge13 q hq
      rw [hsum_k] at h1
      nlinarith
    linarith
  -- Step 6: Split Q_R into Q_R19 (19 ∣ q + 1) and Q_R3 (¬ 19 ∣ q + 1).
  let Q_R19 : Finset ℕ := Q_R.filter (fun q => 19 ∣ q + 1)
  let Q_R3 : Finset ℕ := Q_R.filter (fun q => ¬ 19 ∣ q + 1)
  have hQR_split : ∑ q ∈ Q_R, ((1 : ℚ) / q + potW q) =
      ∑ q ∈ Q_R19, ((1 : ℚ) / q + potW q) + ∑ q ∈ Q_R3, ((1 : ℚ) / q + potW q) := by
    rw [← sum_filter_add_sum_filter_not Q_R (fun q => 19 ∣ q + 1)]
  have hQR19_card : Q_R19.card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < Q_R19.card := by omega
    obtain ⟨q1, hq1, q2, hq2, hne⟩ := one_lt_card.mp h2
    have hpos1 : 1 ≤ (q1 + 1).factorization 19 :=
      Nat.Prime.factorization_pos_of_dvd (by norm_num) (by omega) (mem_filter.mp hq1).2
    have hpos2 : 1 ≤ (q2 + 1).factorization 19 :=
      Nat.Prime.factorization_pos_of_dvd (by norm_num) (by omega) (mem_filter.mp hq2).2
    have hpair : ({q1, q2} : Finset ℕ) ⊆ Q := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hQR_sub (mem_filter.mp hq1).1
      · exact hQR_sub (mem_filter.mp hq2).1
    have hsum2 : (q1 + 1).factorization 19 + (q2 + 1).factorization 19 ≤
        ∑ q ∈ Q, (q + 1).factorization 19 := by
      calc (q1 + 1).factorization 19 + (q2 + 1).factorization 19
          = ∑ q ∈ ({q1, q2} : Finset ℕ), (q + 1).factorization 19 := (sum_pair (f := fun q => (q + 1).factorization 19) hne).symm
        _ ≤ ∑ q ∈ Q, (q + 1).factorization 19 := sum_le_sum_of_subset hpair
    omega
  have hQR19_bound : ∑ q ∈ Q_R19, ((1 : ℚ) / q + potW q) ≤ (1 : ℚ) / 37 + potW 37 := by
    by_cases hemp : Q_R19 = ∅
    · rw [hemp, sum_empty]; norm_num [potW]
    · have hcard1 : Q_R19.card = 1 := by
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hemp)
        omega
      obtain ⟨q, hq_eq⟩ := card_eq_one.mp hcard1
      have hq : q ∈ Q_R19 := by rw [hq_eq]; simp
      rw [hq_eq, sum_singleton]
      by_cases hq37 : q = 37
      · subst hq37; exact le_rfl
      · have hqQ : q ∈ Q := hQR_sub (mem_filter.mp hq).1
        have hqP : q.Prime := (hQ q hqQ).1
        have h19 : 19 ∣ q + 1 := (mem_filter.mp hq).2
        have h2 : 2 ∣ q + 1 := by
          have := hqP.eq_two_or_odd.resolve_left (hQ q hqQ).2.1
          omega
        have h38 : 38 ∣ q + 1 :=
          (show Nat.Coprime 2 19 by decide).mul_dvd_of_dvd_of_dvd h2 h19
        obtain ⟨k, hk⟩ := h38
        have hk3 : 3 ≤ k := by
          by_contra hlt
          interval_cases k
          · omega
          · exact hq37 (by omega)
          · have : q = 75 := by omega
            subst this; norm_num at hqP
        have hq113 : (113 : ℚ) ≤ q := by exact_mod_cast (show 113 ≤ q by omega)
        calc (1 : ℚ) / q + potW q
            ≤ 41 / (20 * q) := inv_add_potW_le_std (hge37 q hqQ)
          _ ≤ 41 / (20 * 113) := by gcongr
          _ ≤ 1 / 37 + potW 37 := by norm_num [potW]
  -- Step 7: Bound Q_R3 using v_3(q + 1) and the 3 exceptional primes {47, 71, 53}.
  have hQR3_pow : ∀ q ∈ Q_R3,
      q + 1 = 2 ^ ((q + 1).factorization 2) * 3 ^ ((q + 1).factorization 3) ∧
      1 ≤ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 3 := by
    intro q hq
    have hqR : q ∈ Q_R := (mem_filter.mp hq).1
    have hno19 : ¬ 19 ∣ q + 1 := (mem_filter.mp hq).2
    have hqQ : q ∈ Q := hQR_sub hqR
    have hnotC : q ∉ Q_C := (mem_sdiff.mp (mem_filter.mp hqR).1).2
    have h3dvd : 3 ∣ q + 1 := ((mem_filter.mp hqR).2).resolve_right hno19
    have h2dvd : 2 ∣ q + 1 := by
      have := (hQ q hqQ).1.eq_two_or_odd.resolve_left (hQ q hqQ).2.1
      omega
    have hnoQ : ∀ p ∈ Q, ¬ p ∣ q + 1 := fun p hp hd =>
      hnotC (mem_filter.mpr ⟨hqQ, ⟨p, hp, hd⟩⟩)
    have hsupp : (q + 1).factorization.support ⊆ ({2, 3} : Finset ℕ) := by
      intro r hr
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hr
      rcases hfac_support q hqQ r hr.1 hr.2.1 with rfl | rfl | rfl | hrQ
      · simp
      · simp
      · exact absurd hr.2.1 hno19
      · exact absurd hr.2.1 (hnoQ r hrQ)
    have hprod := Nat.prod_factorization_pow_eq_self (show q + 1 ≠ 0 by omega)
    rw [Finsupp.prod] at hprod
    have hprod2 : ∏ r ∈ (q + 1).factorization.support, r ^ (q + 1).factorization r =
        ∏ r ∈ ({2, 3} : Finset ℕ), r ^ (q + 1).factorization r := by
      apply prod_subset hsupp
      intro r _ hnr
      have : (q + 1).factorization r = 0 := Finsupp.notMem_support_iff.mp hnr
      simp [this]
    rw [prod_pair (by decide : (2 : ℕ) ≠ 3)] at hprod2
    refine ⟨(hprod2.symm.trans hprod).symm, ?_, ?_⟩
    · exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2dvd
    · exact Nat.Prime.factorization_pos_of_dvd (by norm_num) (by omega) h3dvd
  let c3 : ℚ := 67 / 10000
  have hQR3_nonexc : ∀ q ∈ Q_R3, q ≠ 47 → q ≠ 71 → q ≠ 53 →
      (1 : ℚ) / q + potW q ≤ c3 * ((q + 1).factorization 3 : ℚ) := by
    intro q hq h47 h71 h53
    have hqQ : q ∈ Q := hQR_sub (mem_filter.mp hq).1
    obtain ⟨hpow, hk1, ha1⟩ := hQR3_pow q hq
    exact qr3_nonexc_bound (hQ q hqQ).1 (hge37 q hqQ) h47 h71 h53 hpow hk1 ha1
  let e47 : ℚ := (1 : ℚ) / 47 + potW 47 - c3
  let e71 : ℚ := (1 : ℚ) / 71 + potW 71 - 2 * c3
  let e53 : ℚ := (1 : ℚ) / 53 + potW 53 - 3 * c3
  have hQR3_pt : ∀ q ∈ Q_R3,
      (1 : ℚ) / q + potW q ≤ c3 * ((q + 1).factorization 3 : ℚ) +
        (if q = 47 then e47 else 0) + (if q = 71 then e71 else 0) + (if q = 53 then e53 else 0) := by
    intro q hq
    by_cases h47 : q = 47
    · subst h47
      have hv : (47 + 1 : ℕ).factorization 3 = 1 := by
        have : (48 : ℕ) = 2 ^ 4 * 3 := by norm_num
        rw [show 47 + 1 = 48 by norm_num, this, Nat.factorization_mul (by norm_num) (by norm_num),
          Nat.factorization_pow]
        simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization (by norm_num : Nat.Prime 3)]
      simp only [hv, Nat.cast_one, mul_one, ↓reduceIte, show (47 : ℕ) ≠ 71 by decide,
        show (47 : ℕ) ≠ 53 by decide, add_zero, e47]
      linarith
    · by_cases h71 : q = 71
      · subst h71
        have hv : (71 + 1 : ℕ).factorization 3 = 2 := by
          have : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := by norm_num
          rw [show 71 + 1 = 72 by norm_num, this, Nat.factorization_mul (by norm_num) (by norm_num),
            Nat.factorization_pow, Nat.factorization_pow]
          simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization (by norm_num : Nat.Prime 3)]
        simp only [hv, Nat.cast_ofNat, ↓reduceIte, show (71 : ℕ) ≠ 47 by decide,
          show (71 : ℕ) ≠ 53 by decide, add_zero, e71]
        linarith
      · by_cases h53 : q = 53
        · subst h53
          have hv : (53 + 1 : ℕ).factorization 3 = 3 := by
            have : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
            rw [show 53 + 1 = 54 by norm_num, this, Nat.factorization_mul (by norm_num) (by norm_num),
              Nat.factorization_pow]
            simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization (by norm_num : Nat.Prime 3)]
          simp only [hv, Nat.cast_ofNat, ↓reduceIte, show (53 : ℕ) ≠ 47 by decide,
            show (53 : ℕ) ≠ 71 by decide, add_zero, e53]
          linarith
        · simp only [h47, h71, h53, ↓reduceIte, add_zero]
          exact hQR3_nonexc q hq h47 h71 h53
  have hnot_all3 : ¬ (47 ∈ Q_R3 ∧ 71 ∈ Q_R3 ∧ 53 ∈ Q_R3) := by
    rintro ⟨h47, h71, h53⟩
    have hsub : ({47, 71, 53} : Finset ℕ) ⊆ Q := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hQR_sub (mem_filter.mp h47).1
      · exact hQR_sub (mem_filter.mp h71).1
      · exact hQR_sub (mem_filter.mp h53).1
    have hle := sum_le_sum_of_subset hsub (f := fun q => (q + 1).factorization 3)
    have h48 : (47 + 1 : ℕ).factorization 3 = 1 := by
      have : (48 : ℕ) = 2 ^ 4 * 3 := by norm_num
      rw [show 47 + 1 = 48 by norm_num, this, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_pow]
      simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization (by norm_num : Nat.Prime 3)]
    have h72 : (71 + 1 : ℕ).factorization 3 = 2 := by
      have : (72 : ℕ) = 2 ^ 3 * 3 ^ 2 := by norm_num
      rw [show 71 + 1 = 72 by norm_num, this, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_pow, Nat.factorization_pow]
      simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization (by norm_num : Nat.Prime 3)]
    have h54 : (53 + 1 : ℕ).factorization 3 = 3 := by
      have : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
      rw [show 53 + 1 = 54 by norm_num, this, Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_pow]
      simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization (by norm_num : Nat.Prime 3)]
    rw [sum_insert (by decide), sum_pair (by decide), h48, h72, h54] at hle
    omega
  have hQR3_bound : ∑ q ∈ Q_R3, ((1 : ℚ) / q + potW q) ≤ 5 * c3 + e47 + e53 := by
    have hsum1 := sum_le_sum hQR3_pt
    conv_rhs at hsum1 =>
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
        sum_ite_eq', sum_ite_eq', sum_ite_eq']
    have hv3_R3 : ∑ q ∈ Q_R3, ((q + 1).factorization 3 : ℚ) ≤ 5 := by
      have hnat : ∑ q ∈ Q_R3, (q + 1).factorization 3 ≤ 5 :=
        (sum_le_sum_of_subset (f := fun q => (q + 1).factorization 3) ((filter_subset _ _).trans hQR_sub)).trans hv3_sum
      exact_mod_cast hnat
    have hc3_nn : (0 : ℚ) ≤ c3 := by norm_num [c3]
    have he47_nn : (0 : ℚ) ≤ e47 := by norm_num [e47, potW, c3]
    have he71_le : e71 ≤ e53 := by norm_num [e71, e53, potW, c3]
    have he71_le47 : e71 ≤ e47 := by norm_num [e71, e47, potW, c3]
    have he53_nn : (0 : ℚ) ≤ e53 := by norm_num [e53, potW, c3]
    by_cases h47 : 47 ∈ Q_R3 <;> by_cases h71 : 71 ∈ Q_R3 <;> by_cases h53 : 53 ∈ Q_R3
    · exact absurd ⟨h47, h71, h53⟩ hnot_all3
    all_goals simp only [h47, h71, h53, ↓reduceIte] at hsum1; nlinarith
  -- Step 8: Combine all upper bounds on ∑ 1/q and contradict the balance equation in ℝ.
  have hS_rat : ∑ q ∈ Q, (1 : ℚ) / (q : ℚ) ≤ 1195 / 10000 := by
    have htot : ∑ q ∈ Q, (1 : ℚ) / (q : ℚ) ≤
        ((1 : ℚ) / 127 + potW 127 + (41 / 20 : ℚ) * (2 / 8191)) +
        ((1 : ℚ) / 37 + potW 37) + (5 * c3 + e47 + e53) := by
      linarith [htele, hQM_bound, hQR_split, hQR19_bound, hQR3_bound]
    have hnum : ((1 : ℚ) / 127 + potW 127 + (41 / 20 : ℚ) * (2 / 8191)) +
        ((1 : ℚ) / 37 + potW 37) + (5 * c3 + e47 + e53) ≤ 1195 / 10000 := by
      norm_num [potW, c3, e47, e53]
    exact htot.trans hnum
  exact step8_contra hm (fun q hq => (hQ q hq).1.pos) hbal hS_rat

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro m Q hm hphase hQ hbal h23 h31
  have hsmall_primes : ∀ n ≤ 36, n.Prime →
      n ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) := by decide
  have hge37 : ∀ q ∈ Q, 37 ≤ q := by
    intro q hq
    have hqP := (hQ q hq).1
    have hq2 := (hQ q hq).2.1
    have hq3 := (hQ q hq).2.2.1
    have hqex := (hQ q hq).2.2.2
    by_contra hlt
    have hmem := hsmall_primes q (by omega) hqP
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hq2 rfl
    · exact hq3 rfl
    · exact hqex (by simp)
    · exact hqex (by simp)
    · exact hqex (by simp)
    · have h7dvd : 7 ∣ 2 ^ (m + 1) * 1186569 * ∏ x ∈ Q, x := by
        rw [← hbal]
        have h14 : 7 ∣ (13 + 1 : ℕ) := by norm_num
        exact dvd_mul_of_dvd_right (dvd_trans h14 (dvd_prod_of_mem (fun x => x + 1) hq)) _
      have h7p : Nat.Prime 7 := by norm_num
      rcases h7p.dvd_mul.mp h7dvd with h7a | h7prod
      · rcases h7p.dvd_mul.mp h7a with h7pow | h7c
        · have : 7 ∣ 2 := h7p.dvd_of_dvd_pow h7pow
          norm_num at this
        · norm_num at h7c
      · obtain ⟨x, hxQ, h7x⟩ := (Prime.dvd_finsetProd_iff h7p.prime _).mp h7prod
        have hx7 : 7 = x := ((Nat.dvd_prime (hQ x hxQ).1).mp h7x).resolve_left (by norm_num)
        exact (hQ x hxQ).2.2.2 (by simp [← hx7])
    · exact hqex (by simp)
    · exact hqex (by simp)
    · exact h23 hq
    · have h5dvd : 5 ∣ 2 ^ (m + 1) * 1186569 * ∏ x ∈ Q, x := by
        rw [← hbal]
        have h30 : 5 ∣ (29 + 1 : ℕ) := by norm_num
        exact dvd_mul_of_dvd_right (dvd_trans h30 (dvd_prod_of_mem (fun x => x + 1) hq)) _
      have h5p : Nat.Prime 5 := by norm_num
      rcases h5p.dvd_mul.mp h5dvd with h5a | h5prod
      · rcases h5p.dvd_mul.mp h5a with h5pow | h5c
        · have : 5 ∣ 2 := h5p.dvd_of_dvd_pow h5pow
          norm_num at this
        · norm_num at h5c
      · obtain ⟨x, hxQ, h5x⟩ := (Prime.dvd_finsetProd_iff h5p.prime _).mp h5prod
        have hx5 : 5 = x := ((Nat.dvd_prime (hQ x hxQ).1).mp h5x).resolve_left (by norm_num)
        exact (hQ x hxQ).2.2.2 (by simp [← hx5])
    · exact h31 hq
  exact core_no_ge37 m Q hm hphase hQ hbal hge37

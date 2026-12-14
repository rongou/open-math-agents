import OMAReductions.R_oeis_a001101_R1

/-!
Reduction `oeis-a001101.R1.H2.R1` of `oeis-a001101.R1.H2`.

Strengthens `OMA.R_oeis_a001101_R1.H2` (Moran numbers with `3 ∣ s`, `¬ 9 ∣ s`, and `(k / s) % 3 = 1`) by:
1. Rewriting via `count_by_prime_quotient` and eliminating the redundant quotient condition
   `(k / s) % 3 = 1` unconditionally (`3 ∣ s`, `¬ 9 ∣ s`, and `digits_sum(s * p) = s` force `p % 3 = 1`).
2. Reusing the exact base-10 polynomial MGF and rational Chernoff tail bounds (`r = 9/10`, `11/10`)
   restricting digit sums to `[4 * d, 5 * d]` (`d = (Nat.digits 10 x).length`).
3. Partitioning the narrowed central window `[4 * d, 5 * d]` across `H1` (`s % 9 = 3`) and
   `H2` (`s % 9 = 6`).
-/

namespace OMA.R_oeis_a001101_R1_H2_R1

open Filter Topology OMA.S_oeis_a001101 OMA.R_oeis_a001101_R1
open scoped BigOperators Classical

private lemma digits_sum_add_ten_mul {a q : ℕ} (ha : a < 10) :
    (Nat.digits 10 (a + 10 * q)).sum = a + (Nat.digits 10 q).sum := by
  by_cases ha0 : a = 0 ∧ q = 0
  · rcases ha0 with ⟨rfl, rfl⟩; simp
  · have hne : a ≠ 0 ∨ q ≠ 0 := by tauto
    rw [Nat.digits_add 10 (by decide) a q ha hne, List.sum_cons]

private lemma sum_pow_digits (r : ℝ) (d : ℕ) :
    ∑ k ∈ Finset.range (10 ^ d), r ^ (Nat.digits 10 k).sum =
      (∑ a ∈ Finset.range 10, r ^ a) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' 10 d]
    conv_rhs => rw [pow_succ', ← ih]
    have hbij : ∑ k ∈ Finset.range (10 * 10 ^ d), r ^ (Nat.digits 10 k).sum =
        ∑ p ∈ Finset.range 10 ×ˢ Finset.range (10 ^ d),
          r ^ (Nat.digits 10 (p.1 + 10 * p.2)).sum := by
      refine (Finset.sum_bij (fun p _ => p.1 + 10 * p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2 ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        rcases Finset.mem_product.mp hp1 with ⟨h1a, _⟩
        rcases Finset.mem_product.mp hp2 with ⟨h2a, _⟩
        rw [Finset.mem_range] at h1a h2a
        exact Prod.ext (by omega) (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(k % 10, k / 10), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_range]; omega
        · rw [Finset.mem_range]; omega
        · dsimp only; omega
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    have hterm : ∀ a ∈ Finset.range 10, ∀ q ∈ Finset.range (10 ^ d),
        r ^ (Nat.digits 10 (a + 10 * q)).sum = r ^ a * r ^ (Nat.digits 10 q).sum := by
      intro a ha q _
      rw [Finset.mem_range] at ha
      rw [digits_sum_add_ten_mul ha, pow_add]
    calc ∑ a ∈ Finset.range 10, ∑ q ∈ Finset.range (10 ^ d),
          r ^ (Nat.digits 10 (a + 10 * q)).sum
        = ∑ a ∈ Finset.range 10, ∑ q ∈ Finset.range (10 ^ d),
            r ^ a * r ^ (Nat.digits 10 q).sum := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro q hq
          exact hterm a ha q hq
      _ = ∑ a ∈ Finset.range 10, r ^ a * ∑ q ∈ Finset.range (10 ^ d), r ^ (Nat.digits 10 q).sum := by
          apply Finset.sum_congr rfl
          intro a _
          rw [← Finset.mul_sum]
      _ = (∑ a ∈ Finset.range 10, r ^ a) * ∑ q ∈ Finset.range (10 ^ d), r ^ (Nat.digits 10 q).sum := by
          rw [← Finset.sum_mul]

private lemma choose_three_ge {d : ℕ} (hd : 6 ≤ d) :
    (d : ℝ) ^ 3 / 24 ≤ (Nat.choose d 3 : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  have h1 : (m + 3) * (m + 2) * (m + 1) = 6 * Nat.choose (m + 3) 3 := by
    have hm := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ m + 3)
    have hfac : Nat.factorial (m + 3) = (m + 3) * (m + 2) * (m + 1) * Nat.factorial m := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [show m + 3 - 3 = m by omega, hfac, show Nat.factorial 3 = 6 by decide] at hm
    have hpos : 0 < Nat.factorial m := Nat.factorial_pos _
    nlinarith
  have h1r : ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) = 6 * (Nat.choose (m + 3) 3 : ℝ) := by
    exact_mod_cast h1
  have hm_r : (3 : ℝ) ≤ m := by exact_mod_cast (by omega : 3 ≤ m)
  have hm1 : ((m : ℝ) + 3) / 2 ≤ (m : ℝ) + 2 := by linarith
  have hm2 : ((m : ℝ) + 3) / 2 ≤ (m : ℝ) + 1 := by linarith
  push_cast
  nlinarith

private lemma digits_len_tendsto :
    Tendsto (fun x : ℕ => (Nat.digits 10 x).length) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨10 ^ b, fun x hx => ?_⟩
  have hlt : 10 ^ b < 10 ^ (Nat.digits 10 x).length :=
    lt_of_le_of_lt hx (Nat.lt_base_pow_length_digits (by decide))
  have hlt_b : b < (Nat.digits 10 x).length :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hlt
  omega

private lemma d_sq_mul_alpha_pow_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * α ^ d) atTop (𝓝 0) := by
  let δ : ℝ := α⁻¹ - 1
  have hδ : 0 < δ := by
    have : 1 < α⁻¹ := (one_lt_inv₀ hα0).mpr hα1
    linarith
  have hα_eq : α = (1 + δ)⁻¹ := by
    dsimp [δ]
    rw [show 1 + (α⁻¹ - 1) = α⁻¹ by ring, inv_inv]
  have hbound : ∀ d : ℕ, 6 ≤ d →
      (d : ℝ) ^ 2 * α ^ d ≤ (24 / δ ^ 3) * (d : ℝ)⁻¹ := by
    intro d hd
    have hpow : δ ^ 3 * (Nat.choose d 3 : ℝ) ≤ (1 + δ) ^ d := by
      have hadd := add_pow δ 1 d
      rw [show δ + 1 = 1 + δ by ring] at hadd
      rw [hadd]
      have hmem : 3 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun m => δ ^ m * (1 : ℝ) ^ (d - m) * (Nat.choose d m : ℝ))
        (fun m _ => by positivity) hmem
      simpa using hle
    have hch := choose_three_ge hd
    have hlower : δ ^ 3 * ((d : ℝ) ^ 3 / 24) ≤ (1 + δ) ^ d :=
      le_trans (mul_le_mul_of_nonneg_left hch (by positivity)) hpow
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have h1d_pos : 0 < (1 + δ) ^ d := by positivity
    rw [hα_eq, inv_pow]
    have hinv : ((1 + δ) ^ d)⁻¹ ≤ (δ ^ 3 * ((d : ℝ) ^ 3 / 24))⁻¹ := by
      exact inv_anti₀ (by positivity) hlower
    calc (d : ℝ) ^ 2 * ((1 + δ) ^ d)⁻¹
        ≤ (d : ℝ) ^ 2 * (δ ^ 3 * ((d : ℝ) ^ 3 / 24))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (24 / δ ^ 3) * (d : ℝ)⁻¹ := by
          field_simp [hd_pos.ne', hδ.ne']
  have hlim0 : Tendsto (fun d : ℕ => (24 / δ ^ 3) * (d : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (24 / δ ^ 3)
    rw [mul_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    (Eventually.of_forall (fun d => by positivity))
    (eventually_atTop.mpr ⟨6, hbound⟩)

private lemma ten_pow_digits_len_le {x : ℕ} (hx : 1 ≤ x) :
    (10 : ℝ) ^ (Nat.digits 10 x).length ≤ 10 * (x : ℝ) := by
  exact_mod_cast Nat.base_pow_length_digits_le 10 x (by decide) (by omega)

private lemma chernoff_low_count (x : ℕ) (hx : 1 ≤ x) :
    let d := (Nat.digits 10 x).length
    let α₁ : ℝ := (∑ a ∈ Finset.range 10, (9 / 10 : ℝ) ^ a) / 10 / ((9 / 10 : ℝ) ^ 4)
    (Nat.count (fun k => (Nat.digits 10 k).sum < 4 * d) x : ℝ) ≤
      10 * (x : ℝ) * α₁ ^ d := by
  intro d α₁
  let r : ℝ := 9 / 10
  have hr_pos : 0 < r := by norm_num [r]
  have hr_le : r ≤ 1 := by norm_num [r]
  have hx_lt : x < 10 ^ d := Nat.lt_base_pow_length_digits (by decide)
  let S : Finset ℕ := (Finset.range x).filter (fun k => (Nat.digits 10 k).sum < 4 * d)
  have hsub : S ⊆ Finset.range (10 ^ d) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_range]
    omega
  have hterm : ∀ k ∈ S, (r ^ 4) ^ d ≤ r ^ (Nat.digits 10 k).sum := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hr_pos.le hr_le (by omega)
  have hsum_le : (S.card : ℝ) * (r ^ 4) ^ d ≤
      ∑ k ∈ Finset.range (10 ^ d), r ^ (Nat.digits 10 k).sum := by
    calc (S.card : ℝ) * (r ^ 4) ^ d
        = ∑ _k ∈ S, (r ^ 4) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, r ^ (Nat.digits 10 k).sum := Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (10 ^ d), r ^ (Nat.digits 10 k).sum :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [sum_pow_digits] at hsum_le
  have hα_eq : (∑ a ∈ Finset.range 10, r ^ a) ^ d = (10 : ℝ) ^ d * α₁ ^ d * (r ^ 4) ^ d := by
    dsimp [α₁, r]
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [hα_eq] at hsum_le
  have hr4_pos : 0 < (r ^ 4) ^ d := by positivity
  have hcard_le : (S.card : ℝ) ≤ (10 : ℝ) ^ d * α₁ ^ d :=
    le_of_mul_le_mul_right hsum_le hr4_pos
  have hcount_eq : Nat.count (fun k => (Nat.digits 10 k).sum < 4 * d) x = S.card := by
    rw [Nat.count_eq_card_filter_range]
  rw [hcount_eq]
  have h10d := ten_pow_digits_len_le hx
  exact le_trans hcard_le (mul_le_mul_of_nonneg_right h10d (by positivity))

private lemma chernoff_high_count (x : ℕ) (hx : 1 ≤ x) :
    let d := (Nat.digits 10 x).length
    let α₂ : ℝ := (∑ a ∈ Finset.range 10, (11 / 10 : ℝ) ^ a) / 10 / ((11 / 10 : ℝ) ^ 5)
    (Nat.count (fun k => 5 * d < (Nat.digits 10 k).sum) x : ℝ) ≤
      10 * (x : ℝ) * α₂ ^ d := by
  intro d α₂
  let r : ℝ := 11 / 10
  have hr_ge : 1 ≤ r := by norm_num [r]
  have hx_lt : x < 10 ^ d := Nat.lt_base_pow_length_digits (by decide)
  let S : Finset ℕ := (Finset.range x).filter (fun k => 5 * d < (Nat.digits 10 k).sum)
  have hsub : S ⊆ Finset.range (10 ^ d) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_range]
    omega
  have hterm : ∀ k ∈ S, (r ^ 5) ^ d ≤ r ^ (Nat.digits 10 k).sum := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [← pow_mul]
    exact pow_le_pow_right₀ hr_ge (by omega)
  have hsum_le : (S.card : ℝ) * (r ^ 5) ^ d ≤
      ∑ k ∈ Finset.range (10 ^ d), r ^ (Nat.digits 10 k).sum := by
    calc (S.card : ℝ) * (r ^ 5) ^ d
        = ∑ _k ∈ S, (r ^ 5) ^ d := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, r ^ (Nat.digits 10 k).sum := Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (10 ^ d), r ^ (Nat.digits 10 k).sum :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  rw [sum_pow_digits] at hsum_le
  have hα_eq : (∑ a ∈ Finset.range 10, r ^ a) ^ d = (10 : ℝ) ^ d * α₂ ^ d * (r ^ 5) ^ d := by
    dsimp [α₂, r]
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [hα_eq] at hsum_le
  have hr5_pos : 0 < (r ^ 5) ^ d := by positivity
  have hcard_le : (S.card : ℝ) ≤ (10 : ℝ) ^ d * α₂ ^ d :=
    le_of_mul_le_mul_right hsum_le hr5_pos
  have hcount_eq : Nat.count (fun k => 5 * d < (Nat.digits 10 k).sum) x = S.card := by
    rw [Nat.count_eq_card_filter_range]
  rw [hcount_eq]
  have h10d := ten_pow_digits_len_le hx
  exact le_trans hcard_le (mul_le_mul_of_nonneg_right h10d (by positivity))

private lemma chernoff_tail_tendsto (R : ℕ → ℕ → Prop) :
    Tendsto (fun x : ℕ =>
      (∑ s ∈ (Finset.Icc 1 (9 * (Nat.digits 10 x).length)).filter
          (fun s => ¬ (4 * (Nat.digits 10 x).length ≤ s ∧ s ≤ 5 * (Nat.digits 10 x).length)),
        Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s ∧ R s p)
          ((x - 1) / s + 1) : ℝ) * Real.log x ^ 2 / x) atTop (𝓝 0) := by
  let α₁ : ℝ := (∑ a ∈ Finset.range 10, (9 / 10 : ℝ) ^ a) / 10 / ((9 / 10 : ℝ) ^ 4)
  let α₂ : ℝ := (∑ a ∈ Finset.range 10, (11 / 10 : ℝ) ^ a) / 10 / ((11 / 10 : ℝ) ^ 5)
  have hα₁_pos : 0 < α₁ := by dsimp [α₁]; norm_num [Finset.sum_range_succ]
  have hα₁_lt : α₁ < 1 := by dsimp [α₁]; norm_num [Finset.sum_range_succ]
  have hα₂_pos : 0 < α₂ := by dsimp [α₂]; norm_num [Finset.sum_range_succ]
  have hα₂_lt : α₂ < 1 := by dsimp [α₂]; norm_num [Finset.sum_range_succ]
  have hlim1 : Tendsto (fun x : ℕ =>
      10 * Real.log 10 ^ 2 * (((Nat.digits 10 x).length : ℝ) ^ 2 *
        α₁ ^ (Nat.digits 10 x).length)) atTop (𝓝 0) := by
    simpa using ((d_sq_mul_alpha_pow_tendsto hα₁_pos hα₁_lt).comp digits_len_tendsto).const_mul
      (10 * Real.log 10 ^ 2)
  have hlim2 : Tendsto (fun x : ℕ =>
      10 * Real.log 10 ^ 2 * (((Nat.digits 10 x).length : ℝ) ^ 2 *
        α₂ ^ (Nat.digits 10 x).length)) atTop (𝓝 0) := by
    simpa using ((d_sq_mul_alpha_pow_tendsto hα₂_pos hα₂_lt).comp digits_len_tendsto).const_mul
      (10 * Real.log 10 ^ 2)
  have hsum_lim : Tendsto (fun x : ℕ =>
      10 * Real.log 10 ^ 2 * (((Nat.digits 10 x).length : ℝ) ^ 2 *
        α₁ ^ (Nat.digits 10 x).length) +
      10 * Real.log 10 ^ 2 * (((Nat.digits 10 x).length : ℝ) ^ 2 *
        α₂ ^ (Nat.digits 10 x).length)) atTop (𝓝 0) := by
    simpa using hlim1.add hlim2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall (fun x => by positivity)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with x hx
  let d := (Nat.digits 10 x).length
  let Rtail (s p : ℕ) : Prop := R s p ∧ ¬ (4 * d ≤ s ∧ s ≤ 5 * d)
  have hcb := count_by_prime_quotient Rtail x
  have hsum_eq :
      ∑ s ∈ (Finset.Icc 1 (9 * d)).filter (fun s => ¬ (4 * d ≤ s ∧ s ≤ 5 * d)),
        Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s ∧ R s p)
          ((x - 1) / s + 1) =
      Nat.count (fun k => let s := (Nat.digits 10 k).sum; IsMoran k ∧ Rtail s (k / s)) x := by
    have hcb' :
        Nat.count (fun k => let s := (Nat.digits 10 k).sum; IsMoran k ∧ Rtail s (k / s)) x =
        ∑ s ∈ Finset.Icc 1 (9 * d),
          Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s ∧ Rtail s p)
            ((x - 1) / s + 1) := by
      convert hcb
    rw [hcb', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : ¬ (4 * d ≤ s ∧ s ≤ 5 * d)
    · rw [if_pos hs]
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      refine congr_arg Finset.card (Finset.filter_congr fun p _ => ?_)
      dsimp only [Rtail]
      tauto
    · rw [if_neg hs]
      symm
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      dsimp only [Rtail]
      tauto
  have hle_count :
      Nat.count (fun k => let s := (Nat.digits 10 k).sum; IsMoran k ∧ Rtail s (k / s)) x ≤
        Nat.count (fun k => (Nat.digits 10 k).sum < 4 * d) x +
        Nat.count (fun k => 5 * d < (Nat.digits 10 k).sum) x := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
      Nat.count_eq_card_filter_range]
    have hsub :
        (Finset.range x).filter (fun k => let s := (Nat.digits 10 k).sum; IsMoran k ∧ Rtail s (k / s)) ⊆
          (Finset.range x).filter (fun k => (Nat.digits 10 k).sum < 4 * d) ∪
          (Finset.range x).filter (fun k => 5 * d < (Nat.digits 10 k).sum) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hk ⊢
      have hnot := hk.2.2.2
      by_cases hlt : (Nat.digits 10 k).sum < 4 * d
      · exact Or.inl ⟨hk.1, hlt⟩
      · exact Or.inr ⟨hk.1, by omega⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcast_le :
      ((∑ s ∈ (Finset.Icc 1 (9 * d)).filter (fun s => ¬ (4 * d ≤ s ∧ s ≤ 5 * d)),
          Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s ∧ R s p)
            ((x - 1) / s + 1) : ℕ) : ℝ) ≤
        10 * (x : ℝ) * α₁ ^ d + 10 * (x : ℝ) * α₂ ^ d := by
    have h1 : (Nat.count (fun k => (Nat.digits 10 k).sum < 4 * d) x : ℝ) ≤
        10 * (x : ℝ) * α₁ ^ d := chernoff_low_count x (by omega)
    have h2 : (Nat.count (fun k => 5 * d < (Nat.digits 10 k).sum) x : ℝ) ≤
        10 * (x : ℝ) * α₂ ^ d := chernoff_high_count x (by omega)
    have hnat : _ ≤ _ := hle_count
    rw [← hsum_eq] at hnat
    have hnatr :
        ((∑ s ∈ (Finset.Icc 1 (9 * d)).filter (fun s => ¬ (4 * d ≤ s ∧ s ≤ 5 * d)),
            Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s ∧ R s p)
              ((x - 1) / s + 1) : ℕ) : ℝ) ≤
          (Nat.count (fun k => (Nat.digits 10 k).sum < 4 * d) x : ℝ) +
          (Nat.count (fun k => 5 * d < (Nat.digits 10 k).sum) x : ℝ) := by
      exact_mod_cast hnat
    exact le_trans hnatr (add_le_add h1 h2)
  have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hlog_le : Real.log x ≤ d * Real.log 10 := by
    have hx_lt : (x : ℝ) < (10 : ℝ) ^ d := by
      exact_mod_cast Nat.lt_base_pow_length_digits (m := x) (by decide)
    have h1 := Real.log_lt_log hx_pos hx_lt
    rw [Real.log_pow] at h1
    exact h1.le
  have hlog_sq : Real.log x ^ 2 ≤ (d : ℝ) ^ 2 * Real.log 10 ^ 2 := by
    calc Real.log x ^ 2 ≤ ((d : ℝ) * Real.log 10) ^ 2 :=
          pow_le_pow_left₀ hlog_pos hlog_le 2
      _ = (d : ℝ) ^ 2 * Real.log 10 ^ 2 := by ring
  have hmul :
      ((∑ s ∈ (Finset.Icc 1 (9 * d)).filter (fun s => ¬ (4 * d ≤ s ∧ s ≤ 5 * d)),
          Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s ∧ R s p)
            ((x - 1) / s + 1) : ℕ) : ℝ) * Real.log x ^ 2 / x ≤
        (10 * (x : ℝ) * α₁ ^ d + 10 * (x : ℝ) * α₂ ^ d) * Real.log x ^ 2 / x := by
    apply div_le_div_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right hcast_le (by positivity)
    · positivity
  have hrhs :
      (10 * (x : ℝ) * α₁ ^ d + 10 * (x : ℝ) * α₂ ^ d) * Real.log x ^ 2 / x =
        10 * Real.log x ^ 2 * α₁ ^ d + 10 * Real.log x ^ 2 * α₂ ^ d := by
    field_simp [hx_pos.ne']
  rw [hrhs] at hmul
  push_cast at hmul
  have h1 : 10 * Real.log x ^ 2 * α₁ ^ d ≤ 10 * Real.log 10 ^ 2 * ((d : ℝ) ^ 2 * α₁ ^ d) := by
    calc 10 * Real.log x ^ 2 * α₁ ^ d
        ≤ 10 * ((d : ℝ) ^ 2 * Real.log 10 ^ 2) * α₁ ^ d := by
          gcongr
      _ = 10 * Real.log 10 ^ 2 * ((d : ℝ) ^ 2 * α₁ ^ d) := by ring
  have h2 : 10 * Real.log x ^ 2 * α₂ ^ d ≤ 10 * Real.log 10 ^ 2 * ((d : ℝ) ^ 2 * α₂ ^ d) := by
    calc 10 * Real.log x ^ 2 * α₂ ^ d
        ≤ 10 * ((d : ℝ) ^ 2 * Real.log 10 ^ 2) * α₂ ^ d := by
          gcongr
      _ = 10 * Real.log 10 ^ 2 * ((d : ℝ) ^ 2 * α₂ ^ d) := by ring
  exact le_trans hmul (add_le_add h1 h2)

private lemma quotient_mod3_of_sum {s p : ℕ} (h3 : 3 ∣ s) (h9 : ¬ 9 ∣ s)
    (hdig : (Nat.digits 10 (s * p)).sum = s) : p % 3 = 1 := by
  have hmod : s * p ≡ s [MOD 9] := by
    conv_rhs => rw [← hdig]
    exact Nat.modEq_nine_digits_sum (s * p)
  have h9eq : (s * p) % 9 = s % 9 := hmod
  rw [Nat.mul_mod] at h9eq
  have hs_cases : s % 9 = 3 ∨ s % 9 = 6 := by omega
  rcases hs_cases with h | h <;> rw [h] at h9eq <;> omega

private lemma h2_count_eq (x : ℕ) (hx : 1 ≤ x) :
    let d := (Nat.digits 10 x).length
    let R (s p : ℕ) : Prop := 3 ∣ s ∧ ¬ 9 ∣ s ∧ p % 3 = 1
    Nat.count (fun k => let s := (Nat.digits 10 k).sum; IsMoran k ∧ 3 ∣ s ∧ ¬ 9 ∣ s ∧ (k / s) % 3 = 1) x =
      (∑ s ∈ (Finset.Icc (4 * d) (5 * d)).filter (fun s => s % 9 = 3),
        Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s) ((x - 1) / s + 1) +
       ∑ s ∈ (Finset.Icc (4 * d) (5 * d)).filter (fun s => s % 9 = 6),
        Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s) ((x - 1) / s + 1)) +
      ∑ s ∈ (Finset.Icc 1 (9 * d)).filter (fun s => ¬ (4 * d ≤ s ∧ s ≤ 5 * d)),
        Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s ∧ R s p) ((x - 1) / s + 1) := by
  intro d R
  have hd : 1 ≤ d := List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr (by omega))
  have hcb := count_by_prime_quotient R x
  have hcb' :
      Nat.count (fun k => let s := (Nat.digits 10 k).sum; IsMoran k ∧ 3 ∣ s ∧ ¬ 9 ∣ s ∧ (k / s) % 3 = 1) x =
      ∑ s ∈ Finset.Icc 1 (9 * d),
        Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s ∧ R s p)
          ((x - 1) / s + 1) := by
    convert hcb
  rw [hcb']
  have hdisj : Disjoint
      ((Finset.Icc (4 * d) (5 * d)).filter (fun s => s % 9 = 3))
      ((Finset.Icc (4 * d) (5 * d)).filter (fun s => s % 9 = 6)) := by
    rw [Finset.disjoint_filter]
    intro _ _ h1' h2'
    omega
  have hunion :
      (Finset.Icc (4 * d) (5 * d)).filter (fun s => s % 9 = 3) ∪
        (Finset.Icc (4 * d) (5 * d)).filter (fun s => s % 9 = 6) =
      (Finset.Icc 1 (9 * d)).filter (fun s => 4 * d ≤ s ∧ s ≤ 5 * d ∧ 3 ∣ s ∧ ¬ 9 ∣ s) := by
    ext s
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (9 * d))
    (fun s => 4 * d ≤ s ∧ s ≤ 5 * d)]
  congr 1
  rw [← Finset.sum_union hdisj, hunion, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : 4 * d ≤ s ∧ s ≤ 5 * d
  · by_cases h39 : 3 ∣ s ∧ ¬ 9 ∣ s
    · rw [if_pos hs, if_pos ⟨hs.1, hs.2, h39.1, h39.2⟩]
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      refine congr_arg Finset.card (Finset.filter_congr fun p _ => ?_)
      simp only [R]
      exact ⟨fun ⟨hp, hd', _, _, _⟩ => ⟨hp, hd'⟩,
        fun ⟨hp, hd'⟩ => ⟨hp, hd', h39.1, h39.2, quotient_mod3_of_sum h39.1 h39.2 hd'⟩⟩
    · rw [if_pos hs, if_neg (fun h => h39 h.2.2)]
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      dsimp only [R]
      tauto
  · have hnot : ¬ (4 * d ≤ s ∧ s ≤ 5 * d ∧ 3 ∣ s ∧ ¬ 9 ∣ s) := fun h => hs ⟨h.1, h.2.1⟩
    rw [if_neg hs, if_neg hnot]

def H1 : Prop :=
  let f (x : ℕ) : ℕ :=
    let d := (Nat.digits 10 x).length
    ∑ s ∈ (Finset.Icc (4 * d) (5 * d)).filter (fun s => s % 9 = 3),
      Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s) ((x - 1) / s + 1)
  ∃ C : ℝ, Tendsto (fun x : ℕ => (f x : ℝ) * Real.log x ^ 2 / x) atTop (𝓝 C)

def H2 : Prop :=
  let f (x : ℕ) : ℕ :=
    let d := (Nat.digits 10 x).length
    ∑ s ∈ (Finset.Icc (4 * d) (5 * d)).filter (fun s => s % 9 = 6),
      Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s * p)).sum = s) ((x - 1) / s + 1)
  ∃ C : ℝ, Tendsto (fun x : ℕ => (f x : ℝ) * Real.log x ^ 2 / x) atTop (𝓝 C)

theorem main : H1 → H2 → OMA.R_oeis_a001101_R1.H2 := by
  intro h1 h2
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  have htail := chernoff_tail_tendsto (fun s p => 3 ∣ s ∧ ¬ 9 ∣ s ∧ p % 3 = 1)
  refine ⟨C₁ + C₂, ?_⟩
  have htot := (hC₁.add hC₂).add htail
  rw [add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
  have heq := h2_count_eq x hx
  dsimp only at heq
  rw [heq]
  simp only [Nat.cast_add, Nat.cast_sum, add_mul, add_div]
  convert rfl
  rfl

end OMA.R_oeis_a001101_R1_H2_R1

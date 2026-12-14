import OMAStatements.S_mo_171394
-- Credit: @dynamicwebpaige

namespace MO171394Proof

open OMA.S_mo_171394
open scoped Real Topology

/-! ### Section 1: Elementary sequence properties -/

private def cSeq (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k

private def dSeq (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)

private lemma cSeq_zero (a : ℕ → ℝ) : cSeq a 0 = a 0 := by
  simp [cSeq]

private lemma S1_eq_dSeq_sub_cSeq (a : ℕ → ℝ) (n : ℕ) :
    S1 a n = dSeq a n - cSeq a n := by
  unfold S1 dSeq cSeq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma S2_eq_dSeq_add_cSeq (a : ℕ → ℝ) (n : ℕ) :
    S2 a n = dSeq a n + cSeq a n := by
  unfold S2 dSeq cSeq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma S1_mul_S2_eq (a : ℕ → ℝ) (n : ℕ) :
    S1 a n * S2 a n = dSeq a n ^ 2 - cSeq a n ^ 2 := by
  rw [S1_eq_dSeq_sub_cSeq, S2_eq_dSeq_add_cSeq]
  ring

private lemma cSeq_succ (a : ℕ → ℝ) (n : ℕ) :
    cSeq a (n + 1) = dSeq a n - cSeq a n := by
  unfold cSeq dSeq
  rw [Finset.sum_range_succ']
  have h1 :
      ∑ k ∈ Finset.range (n + 1),
        (((n + 1).choose (k + 1) : ℝ) * (-1 : ℝ) ^ (n + 1 - (k + 1)) * a (k + 1)) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)) +
      (∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hch : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ n k
    have hsub : n + 1 - (k + 1) = n - k := Nat.succ_sub_succ n k
    rw [hch, hsub]
    ring
  rw [h1]
  have h2 :
      (∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1)) +
        (((n + 1).choose 0 : ℝ) * (-1 : ℝ) ^ (n + 1 - 0) * a 0) =
      - ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k := by
    rw [Finset.sum_range_succ (fun k => (n.choose (k + 1) : ℝ) * (-1 : ℝ) ^ (n - k) * a (k + 1))]
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ' (fun k => (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k)]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · simp [pow_succ]
  linarith

private lemma dSeq_eq_cSeq_succ_add (a : ℕ → ℝ) (n : ℕ) :
    dSeq a n = cSeq a (n + 1) + cSeq a n := by
  linarith [cSeq_succ a n]

private lemma exp_decay_of_unimodal_logConcave {a : ℕ → ℝ}
    (hpos : ∀ k, 0 < a k) (huni : Unimodal a) (hlc : LogConcave a) :
    ∃ r C : ℝ, 0 < r ∧ r < 1 ∧ 0 < C ∧ ∀ k, a k ≤ C * r ^ k := by
  rcases huni with ⟨m, _, hdec⟩
  set r : ℝ := a (m + 1) / a m
  have hr_pos : 0 < r := div_pos (hpos (m + 1)) (hpos m)
  have hr_lt : r < 1 := (div_lt_one (hpos m)).2 (hdec m le_rfl)
  have hstep : ∀ k, m ≤ k → a (k + 1) ≤ r * a k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp only [r]
      rw [div_mul_cancel₀ _ (hpos m).ne']
    | succ k hk ih =>
      have hlc' := hlc (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
      simp only [Nat.add_sub_cancel] at hlc'
      have h1 : a k * a (k + 2) < r * a k * a (k + 1) := by
        calc a k * a (k + 2) < a (k + 1) ^ 2 := hlc'
          _ = a (k + 1) * a (k + 1) := sq (a (k + 1))
          _ ≤ (r * a k) * a (k + 1) := mul_le_mul_of_nonneg_right ih (hpos (k + 1)).le
      have h2 : a k * a (k + 2) < a k * (r * a (k + 1)) := by linarith
      exact (mul_lt_mul_iff_right₀ (hpos k)).1 h2 |>.le
  have htail : ∀ k, m ≤ k → a k ≤ (a m / r ^ m) * r ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [div_mul_cancel₀ _ (pow_pos hr_pos m).ne']
    | succ k hk ih =>
      calc a (k + 1) ≤ r * a k := hstep k hk
        _ ≤ r * ((a m / r ^ m) * r ^ k) := mul_le_mul_of_nonneg_left ih hr_pos.le
        _ = (a m / r ^ m) * r ^ (k + 1) := by rw [pow_succ]; ring
  let S : Finset ℝ := insert (a m / r ^ m) ((Finset.range m).image fun k => a k / r ^ k)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  set C : ℝ := S.max' hSne
  have hC_tail : a m / r ^ m ≤ C := Finset.le_max' S _ (Finset.mem_insert_self _ _)
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos (hpos m) (pow_pos hr_pos m)) hC_tail
  refine ⟨r, C, hr_pos, hr_lt, hC_pos, fun k => ?_⟩
  by_cases hkm : m ≤ k
  · exact (htail k hkm).trans (mul_le_mul_of_nonneg_right hC_tail (pow_pos hr_pos k).le)
  · have hlt : k < m := Nat.lt_of_not_le hkm
    have hmem : a k / r ^ k ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 hlt))
    have hle : a k / r ^ k ≤ C := Finset.le_max' S _ hmem
    exact (div_le_iff₀ (pow_pos hr_pos k)).1 hle

private lemma abs_cSeq_le {a : ℕ → ℝ} {r C : ℝ}
    (ha : ∀ k, |a k| ≤ C * r ^ k) (n : ℕ) :
    |cSeq a n| ≤ C * (1 + r) ^ n := by
  unfold cSeq
  calc |∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k|
      ≤ ∑ k ∈ Finset.range (n + 1), |(n.choose k : ℝ) * (-1 : ℝ) ^ (n - k) * a k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (C * r ^ k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_one,
          one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left (ha k) (Nat.cast_nonneg _)
    _ = C * ∑ k ∈ Finset.range (n + 1), r ^ k * 1 ^ (n - k) * (n.choose k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [one_pow, mul_one]
        ring
    _ = C * (r + 1) ^ n := by rw [add_pow]
    _ = C * (1 + r) ^ n := by ring

/-! ### Section 2: Elementary integral and combinatorial helpers -/

private lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : ((k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hk) Complex.I_ne_zero
    have heq : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)) =
        (fun θ : ℝ => Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ))) := by
      ext θ; congr 1; ring
    rw [heq, integral_exp_mul_complex hc]
    have h1 : Complex.exp (((k : ℂ) * Complex.I) * (2 * ↑π)) = 1 := by
      have : ((k : ℂ) * Complex.I) * (2 * ↑π) = (k : ℂ) * (2 * ↑π * Complex.I) := by ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

private lemma sum_range_choose_add (k n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j + k).choose k = (n + k + 1).choose (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h : n + 1 + k = n + k + 1 := by omega
    rw [h, add_comm, ← Nat.choose_succ_succ (n + k + 1) k]

private lemma hasSum_choose_mul_pow_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    HasSum (fun m : ℕ => ((m + k).choose k : ℝ) * x ^ m) ((1 - x)⁻¹ ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    exact hasSum_geometric_of_lt_one hx0 hx1
  | succ k ih =>
    have hg : HasSum (fun m : ℕ => x ^ m) (1 - x)⁻¹ := hasSum_geometric_of_lt_one hx0 hx1
    have hnorm1 : Summable fun m : ℕ => ‖((m + k).choose k : ℝ) * x ^ m‖ := by
      refine ih.summable.congr fun m => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))]
    have hnorm2 : Summable fun m : ℕ => ‖x ^ m‖ := by
      refine hg.summable.congr fun m => ?_
      rw [Real.norm_of_nonneg (pow_nonneg hx0 _)]
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [ih.tsum_eq, hg.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun n => ?_
    have hsum :
        ∑ j ∈ Finset.range (n + 1), ((j + k).choose k : ℝ) * x ^ j * x ^ (n - j) =
        (∑ j ∈ Finset.range (n + 1), ((j + k).choose k : ℝ)) * x ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjn]
    rw [hsum]
    congr 1
    have hch : ∑ j ∈ Finset.range (n + 1), (j + k).choose k = (n + (k + 1)).choose (k + 1) := by
      rw [sum_range_choose_add, add_assoc]
    exact_mod_cast hch.symm

private lemma hasSum_choose_mul_pow_complex {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) :
    HasSum (fun m : ℕ => ((m + k).choose k : ℂ) * z ^ m) ((1 - z)⁻¹ ^ (k + 1)) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    exact hasSum_geometric_of_norm_lt_one hz
  | succ k ih =>
    have hg : HasSum (fun m : ℕ => z ^ m) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz
    have hnorm1 : Summable fun m : ℕ => ‖((m + k).choose k : ℂ) * z ^ m‖ := by
      have h := (hasSum_choose_mul_pow_real (norm_nonneg z) hz k).summable
      refine h.congr fun m => ?_
      simp [norm_pow]
    have hnorm2 : Summable fun m : ℕ => ‖z ^ m‖ := by
      have h := (hasSum_geometric_of_lt_one (norm_nonneg z) hz).summable
      refine h.congr fun m => by simp [norm_pow]
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [ih.tsum_eq, hg.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun n => ?_
    have hsum :
        ∑ j ∈ Finset.range (n + 1), ((j + k).choose k : ℂ) * z ^ j * z ^ (n - j) =
        (∑ j ∈ Finset.range (n + 1), ((j + k).choose k : ℂ)) * z ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hjn]
    rw [hsum]
    congr 1
    have hch : ∑ j ∈ Finset.range (n + 1), (j + k).choose k = (n + (k + 1)).choose (k + 1) := by
      rw [sum_range_choose_add, add_assoc]
    exact_mod_cast hch.symm

private lemma hasSum_inv_add_one_pow {w : ℂ} (hw : 1 < ‖w‖) (k : ℕ) :
    HasSum (fun m : ℕ => ((m + k).choose k : ℂ) * (-1 : ℂ) ^ m / w ^ (m + k + 1))
      (1 / (w + 1) ^ (k + 1)) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; linarith
  have hw1 : w + 1 ≠ 0 := by
    intro h
    have h' : w = -1 := eq_neg_of_add_eq_zero_left h
    rw [h', norm_neg, norm_one] at hw
    exact lt_irrefl 1 hw
  have hnorm : ‖-w⁻¹‖ < 1 := by
    rw [norm_neg, norm_inv]
    exact inv_lt_one_of_one_lt₀ hw
  have hbase := (hasSum_choose_mul_pow_complex hnorm k).mul_left (w⁻¹ ^ (k + 1))
  have hrhs : w⁻¹ ^ (k + 1) * (1 - -w⁻¹)⁻¹ ^ (k + 1) = 1 / (w + 1) ^ (k + 1) := by
    rw [← mul_pow, one_div, ← inv_pow]
    congr 1
    field_simp [hw0, hw1]
    ring
  rw [hrhs] at hbase
  refine hbase.congr_fun fun m => ?_
  have hpow : (-w⁻¹) ^ m = (-1 : ℂ) ^ m * w⁻¹ ^ m := by
    rw [show -w⁻¹ = (-1 : ℂ) * w⁻¹ by ring, mul_pow]
  rw [hpow]
  have hwm : w ^ (m + k + 1) = w ^ (k + 1) * w ^ m := by
    rw [← pow_add]; congr 1; omega
  rw [hwm, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow]
  ring

/-! ### Section 3: Growth exponent `β₀` and proof that `1 - r ≤ β₀ ≤ 1 + r` -/

private noncomputable def betaZero (a : ℕ → ℝ) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ C > 0, ∀ n, |cSeq a n| ≤ C * β ^ n}

private lemma betaZero_le {a : ℕ → ℝ} {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 < C) (h : ∀ n, |cSeq a n| ≤ C * β ^ n) :
    betaZero a ≤ β := by
  refine csInf_le ⟨0, fun x hx => hx.1⟩ ⟨hβ, C, hC, h⟩

private lemma exists_bound_of_betaZero_lt {a : ℕ → ℝ} {β₁ : ℝ}
    (hne : {β : ℝ | 0 ≤ β ∧ ∃ C > 0, ∀ n, |cSeq a n| ≤ C * β ^ n}.Nonempty)
    (hβ₁ : betaZero a < β₁) :
    ∃ C > 0, ∀ n, |cSeq a n| ≤ C * β₁ ^ n := by
  obtain ⟨β, ⟨hβ0, C, hC, hle⟩, hlt⟩ := exists_lt_of_csInf_lt hne hβ₁
  refine ⟨C, hC, fun n => (hle n).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0 hlt.le n) hC.le

private lemma exists_large_cSeq_of_lt_betaZero {a : ℕ → ℝ} {β' : ℝ}
    (hβ'0 : 0 < β') (hβ' : β' < betaZero a) (N : ℕ) :
    ∃ n ≥ N, β' ^ n < |cSeq a n| := by
  let S : Finset ℝ := insert 1 ((Finset.range N).image fun k => |cSeq a k| / β' ^ k)
  have hSne : S.Nonempty := Finset.insert_nonempty _ _
  set C : ℝ := S.max' hSne
  have hC1 : 1 ≤ C := Finset.le_max' S 1 (Finset.mem_insert_self _ _)
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hnot : ¬ (∀ n, |cSeq a n| ≤ C * β' ^ n) := by
    intro hall
    have hle := betaZero_le hβ'0.le hC0 hall
    linarith
  push Not at hnot
  obtain ⟨n, hn⟩ := hnot
  have hnN : N ≤ n := by
    by_contra hlt
    have hlt' : n < N := Nat.lt_of_not_le hlt
    have hmem : |cSeq a n| / β' ^ n ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 hlt'))
    have hle : |cSeq a n| / β' ^ n ≤ C := Finset.le_max' S _ hmem
    have hle' : |cSeq a n| ≤ C * β' ^ n := (div_le_iff₀ (pow_pos hβ'0 n)).1 hle
    linarith
  refine ⟨n, hnN, ?_⟩
  calc β' ^ n = 1 * β' ^ n := (one_mul _).symm
    _ ≤ C * β' ^ n := mul_le_mul_of_nonneg_right hC1 (pow_pos hβ'0 n).le
    _ < |cSeq a n| := hn

private lemma isPathConnected_compl_two_closedBalls {β₁ r : ℝ}
    (hβ₁ : 0 ≤ β₁) (hr : 0 < r) (hsum : β₁ + r < 1) :
    IsPreconnected {w : ℂ | β₁ < ‖w‖ ∧ r < ‖w + 1‖} := by
  set U : Set ℂ := {w : ℂ | β₁ < ‖w‖ ∧ r < ‖w + 1‖}
  have hbase_mem : (3 : ℂ) + 3 * Complex.I ∈ U := by
    refine ⟨?_, ?_⟩
    · have h1 : (3 : ℝ) ≤ ‖(3 : ℂ) + 3 * Complex.I‖ := by
        calc (3 : ℝ) = |(3 : ℂ).re + (3 * Complex.I).re| := by simp
          _ = |((3 : ℂ) + 3 * Complex.I).re| := by simp
          _ ≤ ‖(3 : ℂ) + 3 * Complex.I‖ := Complex.abs_re_le_norm _
      linarith
    · have h2 : (3 : ℝ) ≤ ‖(3 : ℂ) + 3 * Complex.I + 1‖ := by
        calc (3 : ℝ) = |((3 : ℂ) + 3 * Complex.I + 1).im| := by simp
          _ ≤ ‖(3 : ℂ) + 3 * Complex.I + 1‖ := Complex.abs_im_le_norm _
      linarith
  suffices hpc : IsPathConnected U from hpc.isConnected.isPreconnected
  refine ⟨(3 : ℂ) + 3 * Complex.I, hbase_mem, fun w hw => ?_⟩
  have seg_mem : ∀ {p q : ℂ}, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * p + (t : ℂ) * q ∈ U) →
      JoinedIn U p q := by
    intro p q hseg
    refine ⟨{
      toFun := fun t => (1 - (t : ℂ)) * p + (t : ℂ) * q
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => hseg t.1 t.2⟩
  have norm_ge_of_re_im : ∀ {z : ℂ} {c : ℝ},
      (c ≤ |z.re| ∨ c ≤ |z.im|) → c ≤ ‖z‖ := by
    intro z c h
    rcases h with h | h
    · exact h.trans (Complex.abs_re_le_norm z)
    · exact h.trans (Complex.abs_im_le_norm z)
  have hjoin_vert_pos : ∀ {z : ℂ}, z ∈ U → 0 ≤ z.im →
      JoinedIn U z ((z.re : ℂ) + ((z.im + 3 : ℝ) : ℂ) * Complex.I) := by
    intro z hz him
    refine seg_mem fun t ht => ?_
    set u : ℂ := (1 - (t : ℂ)) * z + (t : ℂ) * ((z.re : ℂ) + ((z.im + 3 : ℝ) : ℂ) * Complex.I)
    have hre : u.re = z.re := by simp [u]; ring
    have him' : u.im = z.im + 3 * t := by simp [u]; ring
    have hnsq : ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hre, him']
      nlinarith [ht.1]
    have hnsq1 : ‖z + 1‖ ^ 2 ≤ ‖u + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, hre, him']
      nlinarith [ht.1]
    have h1 : ‖z‖ ≤ ‖u‖ := by nlinarith [norm_nonneg z, norm_nonneg u]
    have h2 : ‖z + 1‖ ≤ ‖u + 1‖ := by nlinarith [norm_nonneg (z + 1), norm_nonneg (u + 1)]
    exact ⟨lt_of_lt_of_le hz.1 h1, lt_of_lt_of_le hz.2 h2⟩
  have hjoin_vert_neg : ∀ {z : ℂ}, z ∈ U → z.im ≤ 0 →
      JoinedIn U z ((z.re : ℂ) + ((z.im - 3 : ℝ) : ℂ) * Complex.I) := by
    intro z hz him
    refine seg_mem fun t ht => ?_
    set u : ℂ := (1 - (t : ℂ)) * z + (t : ℂ) * ((z.re : ℂ) + ((z.im - 3 : ℝ) : ℂ) * Complex.I)
    have hre : u.re = z.re := by simp [u]; ring
    have him' : u.im = z.im - 3 * t := by simp [u]; ring
    have hnsq : ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hre, him']
      nlinarith [ht.1]
    have hnsq1 : ‖z + 1‖ ^ 2 ≤ ‖u + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, hre, him']
      nlinarith [ht.1]
    have h1 : ‖z‖ ≤ ‖u‖ := by nlinarith [norm_nonneg z, norm_nonneg u]
    have h2 : ‖z + 1‖ ≤ ‖u + 1‖ := by nlinarith [norm_nonneg (z + 1), norm_nonneg (u + 1)]
    exact ⟨lt_of_lt_of_le hz.1 h1, lt_of_lt_of_le hz.2 h2⟩
  have hjoin_horiz : ∀ {x y : ℝ}, 3 ≤ |y| →
      JoinedIn U ((x : ℂ) + (y : ℂ) * Complex.I) ((3 : ℂ) + (y : ℂ) * Complex.I) := by
    intro x y hy
    refine seg_mem fun t _ => ?_
    set u : ℂ := (1 - (t : ℂ)) * ((x : ℂ) + (y : ℂ) * Complex.I) +
      (t : ℂ) * ((3 : ℂ) + (y : ℂ) * Complex.I)
    have him' : u.im = y := by simp [u]; ring
    have h1 : (3 : ℝ) ≤ ‖u‖ := norm_ge_of_re_im (Or.inr (by rw [him']; exact hy))
    have h2 : (3 : ℝ) ≤ ‖u + 1‖ := norm_ge_of_re_im (Or.inr (by simp [him']; exact hy))
    exact ⟨by linarith, by linarith⟩
  have hjoin_right : ∀ {y : ℝ},
      JoinedIn U ((3 : ℂ) + (y : ℂ) * Complex.I) ((3 : ℂ) + 3 * Complex.I) := by
    intro y
    refine seg_mem fun t _ => ?_
    set u : ℂ := (1 - (t : ℂ)) * ((3 : ℂ) + (y : ℂ) * Complex.I) +
      (t : ℂ) * ((3 : ℂ) + 3 * Complex.I)
    have hre' : u.re = 3 := by simp [u]; ring
    have h1 : (3 : ℝ) ≤ ‖u‖ := norm_ge_of_re_im (Or.inl (by rw [hre']; norm_num))
    have h2 : (4 : ℝ) ≤ ‖u + 1‖ := norm_ge_of_re_im (Or.inl (by simp [hre']; norm_num))
    exact ⟨by linarith, by linarith⟩
  by_cases him : 0 ≤ w.im
  · have h1 := hjoin_vert_pos hw him
    have h2 : JoinedIn U ((w.re : ℂ) + ((w.im + 3 : ℝ) : ℂ) * Complex.I)
        ((3 : ℂ) + ((w.im + 3 : ℝ) : ℂ) * Complex.I) :=
      hjoin_horiz (by rw [abs_of_nonneg (by linarith)]; linarith)
    have h3 := hjoin_right (y := w.im + 3)
    exact (h1.trans h2).trans h3 |>.symm
  · have him' : w.im ≤ 0 := le_of_not_ge him
    have h1 := hjoin_vert_neg hw him'
    have h2 : JoinedIn U ((w.re : ℂ) + ((w.im - 3 : ℝ) : ℂ) * Complex.I)
        ((3 : ℂ) + ((w.im - 3 : ℝ) : ℂ) * Complex.I) :=
      hjoin_horiz (by rw [abs_of_nonpos (by linarith)]; linarith)
    have h3 := hjoin_right (y := w.im - 3)
    exact (h1.trans h2).trans h3 |>.symm

private lemma one_sub_le_betaZero {a : ℕ → ℝ} {r C_a : ℝ}
    (ha0 : 0 < a 0) (hr0 : 0 < r) (hr1 : r < 1) (hCa : 0 < C_a)
    (ha : ∀ k, |a k| ≤ C_a * r ^ k) :
    1 - r ≤ betaZero a := by
  by_contra hlt
  push Not at hlt
  have hne : {β : ℝ | 0 ≤ β ∧ ∃ C > 0, ∀ n, |cSeq a n| ≤ C * β ^ n}.Nonempty :=
    ⟨1 + r, by linarith, C_a, hCa, abs_cSeq_le ha⟩
  obtain ⟨β₁, ⟨hβ₁0, C₁, hC₁, hc_le⟩, hβ₁lt⟩ := exists_lt_of_csInf_lt hne hlt
  let F₁ : ℂ → ℂ := fun w => ∑' n : ℕ, (cSeq a n : ℂ) / w ^ (n + 1)
  let F₂ : ℂ → ℂ := fun w => ∑' k : ℕ, (a k : ℂ) / (w + 1) ^ (k + 1)
  let D₁ : Set ℂ := {w : ℂ | β₁ < ‖w‖}
  let D₂ : Set ℂ := {w : ℂ | r < ‖w + 1‖}
  have hD₁_open : IsOpen D₁ := isOpen_lt continuous_const continuous_norm
  have hD₂_open : IsOpen D₂ :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))
  have hF₁_diff : DifferentiableOn ℂ F₁ D₁ := by
    intro w₀ hw₀
    have hw₀' : β₁ < ‖w₀‖ := hw₀
    obtain ⟨ρ, hρ_eq⟩ : ∃ ρ : ℝ, ρ = (β₁ + ‖w₀‖) / 2 := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by linarith
    have hβρ : β₁ < ρ := by linarith
    have hw₀ρ : ρ < ‖w₀‖ := by linarith
    let V : Set ℂ := {w : ℂ | ρ < ‖w‖}
    have hV_open : IsOpen V := isOpen_lt continuous_const continuous_norm
    have hdiffV : DifferentiableOn ℂ F₁ V := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun n : ℕ => (C₁ / ρ) * (β₁ / ρ) ^ n) ?_ ?_ hV_open ?_
      · exact (summable_geometric_of_lt_one (div_nonneg hβ₁0 hρ0.le)
          ((div_lt_one hρ0).2 hβρ)).mul_left (C₁ / ρ)
      · intro n
        refine (differentiableOn_const _).div (differentiableOn_id.pow _) fun w hw => ?_
        have hw' : ρ < ‖w‖ := hw
        have hne0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw'; linarith
        exact pow_ne_zero _ hne0
      · intro n w hw
        have hw' : ρ < ‖w‖ := hw
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        calc |cSeq a n| / ‖w‖ ^ (n + 1)
            ≤ (C₁ * β₁ ^ n) / ρ ^ (n + 1) := by
              refine div_le_div₀ (mul_nonneg hC₁.le (pow_nonneg hβ₁0 n)) (hc_le n)
                (pow_pos hρ0 _) (pow_le_pow_left₀ hρ0.le hw'.le _)
          _ = (C₁ / ρ) * (β₁ / ρ) ^ n := by rw [pow_succ, div_pow]; field_simp [hρ0.ne']
    exact (hdiffV.differentiableAt (hV_open.mem_nhds hw₀ρ)).differentiableWithinAt
  have hF₂_diff : DifferentiableOn ℂ F₂ D₂ := by
    intro w₀ hw₀
    have hw₀' : r < ‖w₀ + 1‖ := hw₀
    obtain ⟨ρ, hρ_eq⟩ : ∃ ρ : ℝ, ρ = (r + ‖w₀ + 1‖) / 2 := ⟨_, rfl⟩
    have hρ0 : 0 < ρ := by linarith
    have hrρ : r < ρ := by linarith
    have hw₀ρ : ρ < ‖w₀ + 1‖ := by linarith
    let V : Set ℂ := {w : ℂ | ρ < ‖w + 1‖}
    have hV_open : IsOpen V :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.add continuous_const))
    have hdiffV : DifferentiableOn ℂ F₂ V := by
      refine Complex.differentiableOn_tsum_of_summable_norm
        (u := fun k : ℕ => (C_a / ρ) * (r / ρ) ^ k) ?_ ?_ hV_open ?_
      · exact (summable_geometric_of_lt_one (div_nonneg hr0.le hρ0.le)
          ((div_lt_one hρ0).2 hrρ)).mul_left (C_a / ρ)
      · intro k
        refine (differentiableOn_const _).div ((differentiableOn_id.add (differentiableOn_const 1)).pow _)
          fun w hw => ?_
        have hw' : ρ < ‖w + 1‖ := hw
        have hne0 : w + 1 ≠ 0 := by intro h; rw [h, norm_zero] at hw'; linarith
        exact pow_ne_zero _ hne0
      · intro k w hw
        have hw' : ρ < ‖w + 1‖ := hw
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        calc |a k| / ‖w + 1‖ ^ (k + 1)
            ≤ (C_a * r ^ k) / ρ ^ (k + 1) := by
              refine div_le_div₀ (mul_nonneg hCa.le (pow_nonneg hr0.le k)) (ha k)
                (pow_pos hρ0 _) (pow_le_pow_left₀ hρ0.le hw'.le _)
          _ = (C_a / ρ) * (r / ρ) ^ k := by rw [pow_succ, div_pow]; field_simp [hρ0.ne']
    exact (hdiffV.differentiableAt (hV_open.mem_nhds hw₀ρ)).differentiableWithinAt
  -- Show F₁ w = F₂ w for 1 + r < ‖w‖
  have heq_large : ∀ w : ℂ, 1 + r < ‖w‖ → F₁ w = F₂ w := by
    intro w hw
    have hw1 : 1 < ‖w‖ := by linarith
    have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; linarith
    let G : ℕ × ℕ → ℂ := fun p =>
      ((p.2 + p.1).choose p.1 : ℂ) * (-1 : ℂ) ^ p.2 * (a p.1 : ℂ) / w ^ (p.2 + p.1 + 1)
    have hG_summable : Summable G := by
      refine Summable.of_norm ?_
      rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
      refine ⟨fun k => ?_, ?_⟩
      · have h1 := (hasSum_choose_mul_pow_real (inv_nonneg.2 (norm_nonneg w))
          (inv_lt_one_of_one_lt₀ hw1) k).summable.mul_left (|a k| / ‖w‖ ^ (k + 1))
        refine h1.congr fun m => ?_
        rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one,
          one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        have hwm : ‖w‖ ^ (m + k + 1) = ‖w‖ ^ (k + 1) * ‖w‖ ^ m := by
          rw [← pow_add]; congr 1; omega
        rw [hwm, inv_pow]
        ring
      · have hinner : ∀ k : ℕ, ∑' m : ℕ, ‖G (k, m)‖ = |a k| / (‖w‖ - 1) ^ (k + 1) := by
          intro k
          have h1 := (hasSum_choose_mul_pow_real (inv_nonneg.2 (norm_nonneg w))
            (inv_lt_one_of_one_lt₀ hw1) k).mul_left (|a k| / ‖w‖ ^ (k + 1))
          have hrhs : (|a k| / ‖w‖ ^ (k + 1)) * (1 - ‖w‖⁻¹)⁻¹ ^ (k + 1) =
              |a k| / (‖w‖ - 1) ^ (k + 1) := by
            have hw_ne : ‖w‖ ≠ 0 := (zero_lt_one.trans hw1).ne'
            have hw1_ne : ‖w‖ - 1 ≠ 0 := (sub_pos.2 hw1).ne'
            rw [div_eq_mul_inv, mul_assoc, ← inv_pow, ← mul_pow, div_eq_mul_inv, ← inv_pow]
            congr 1
            congr 1
            field_simp [hw_ne, hw1_ne]
          rw [hrhs] at h1
          refine (h1.congr_fun fun m => ?_).tsum_eq
          rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one,
            one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_pow]
          have hwm : ‖w‖ ^ (m + k + 1) = ‖w‖ ^ (k + 1) * ‖w‖ ^ m := by
            rw [← pow_add]; congr 1; omega
          rw [hwm, inv_pow]
          ring
        simp_rw [hinner]
        have hsub_pos : 0 < ‖w‖ - 1 := sub_pos.2 hw1
        have hratio : r / (‖w‖ - 1) < 1 := (div_lt_one hsub_pos).2 (by linarith)
        refine Summable.of_nonneg_of_le (fun k => div_nonneg (abs_nonneg _) (pow_nonneg hsub_pos.le _))
          (fun k => ?_) ((summable_geometric_of_lt_one (div_nonneg hr0.le hsub_pos.le) hratio).mul_left
            (C_a / (‖w‖ - 1)))
        calc |a k| / (‖w‖ - 1) ^ (k + 1)
            ≤ (C_a * r ^ k) / (‖w‖ - 1) ^ (k + 1) :=
              div_le_div_of_nonneg_right (ha k) (pow_nonneg hsub_pos.le _)
          _ = (C_a / (‖w‖ - 1)) * (r / (‖w‖ - 1)) ^ k := by
              rw [pow_succ, div_pow]; field_simp [hsub_pos.ne']
    -- Sum G by (k, m) to get F₂ w
    have hF₂_eq : ∑' p : ℕ × ℕ, G p = F₂ w := by
      rw [hG_summable.tsum_prod]
      refine tsum_congr fun k => ?_
      have hs := (hasSum_inv_add_one_pow hw1 k).mul_left (a k : ℂ)
      have hterm : (fun m : ℕ => (a k : ℂ) * (((m + k).choose k : ℂ) * (-1 : ℂ) ^ m / w ^ (m + k + 1))) =
          (fun m : ℕ => G (k, m)) := by
        ext m; simp only [G]; ring
      rw [hterm] at hs
      rw [hs.tsum_eq]
      ring
    -- Reindex G via Equiv (Σ n, Fin (n + 1)) ≃ ℕ × ℕ to get F₁ w
    let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
      { toFun := fun ⟨n, k⟩ => (k.1, n - k.1)
        invFun := fun ⟨k, m⟩ => ⟨m + k, ⟨k, by omega⟩⟩
        left_inv := fun ⟨n, ⟨k, hk⟩⟩ => by
          dsimp only
          have h : n - k + k = n := Nat.sub_add_cancel (Nat.lt_succ_iff.1 hk)
          exact Sigma.ext h ((Fin.heq_ext_iff (congrArg (· + 1) h)).2 rfl)
        right_inv := fun ⟨k, m⟩ => by
          ext <;> simp }
    have hF₁_eq : ∑' p : ℕ × ℕ, G p = F₁ w := by
      rw [← e.tsum_eq G]
      have hGe : Summable (G ∘ e) := e.summable_iff.2 hG_summable
      change ∑' c, (G ∘ e) c = F₁ w
      rw [hGe.tsum_sigma]
      refine tsum_congr fun n => ?_
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, G, tsum_fintype, cSeq]
      rw [Fin.sum_univ_eq_sum_range (fun k => ((n - k + k).choose k : ℂ) * (-1 : ℂ) ^ (n - k) * (a k : ℂ) / w ^ (n - k + k + 1))]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [Nat.sub_add_cancel hkn]
    exact hF₁_eq.symm.trans hF₂_eq
  -- Analytic continuation on D₁ ∩ D₂
  have hU_open : IsOpen (D₁ ∩ D₂) := hD₁_open.inter hD₂_open
  have hU_preconn : IsPreconnected (D₁ ∩ D₂) :=
    isPathConnected_compl_two_closedBalls hβ₁0 hr0 (by linarith)
  have hF₁_ana : AnalyticOnNhd ℂ F₁ (D₁ ∩ D₂) :=
    (hF₁_diff.mono Set.inter_subset_left).analyticOnNhd hU_open
  have hF₂_ana : AnalyticOnNhd ℂ F₂ (D₁ ∩ D₂) :=
    (hF₂_diff.mono Set.inter_subset_right).analyticOnNhd hU_open
  set z₀ : ℂ := (3 : ℂ) + 3 * Complex.I
  have hz₀_norm : (3 : ℝ) ≤ ‖z₀‖ := by
    calc (3 : ℝ) = |z₀.re| := by simp [z₀]
      _ ≤ ‖z₀‖ := Complex.abs_re_le_norm z₀
  have hz₀_mem : z₀ ∈ D₁ ∩ D₂ := by
    refine ⟨?_, ?_⟩
    · show β₁ < ‖z₀‖; linarith
    · show r < ‖z₀ + 1‖
      have h : (3 : ℝ) ≤ ‖z₀ + 1‖ := by
        calc (3 : ℝ) = |(z₀ + 1).im| := by simp [z₀]
          _ ≤ ‖z₀ + 1‖ := Complex.abs_im_le_norm _
      linarith
  have hev : ∀ᶠ z in 𝓝 z₀, F₁ z = F₂ z := by
    have hopen : IsOpen {w : ℂ | 1 + r < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hmem : z₀ ∈ {w : ℂ | 1 + r < ‖w‖} := by show 1 + r < ‖z₀‖; linarith
    exact Filter.eventually_of_mem (hopen.mem_nhds hmem) heq_large
  have hEqOn : Set.EqOn F₁ F₂ (D₁ ∩ D₂) :=
    hF₁_ana.eqOn_of_preconnected_of_frequently_eq hF₂_ana hU_preconn hz₀_mem
      (hev.filter_mono nhdsWithin_le_nhds).frequently
  -- Integrate on the circle |w| = R where β₁ < R < 1 - r
  obtain ⟨R, hR_eq⟩ : ∃ R : ℝ, R = (β₁ + (1 - r)) / 2 := ⟨_, rfl⟩
  have hR_pos : 0 < R := by linarith
  have hβ₁R : β₁ < R := by linarith
  have hRr : R < 1 - r := by linarith
  -- Circle integral of F₂ is 0 by Cauchy's theorem
  have hball_sub : Metric.closedBall (0 : ℂ) R ⊆ D₂ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    show r < ‖w + 1‖
    have htri : (1 : ℝ) - ‖w‖ ≤ ‖w + 1‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-w)
      simpa [sub_neg_eq_add, add_comm] using this
    linarith
  have hF₂_int : ∮ w in C((0 : ℂ), R), F₂ w = 0 := by
    have hdiff : DiffContOnCl ℂ F₂ (Metric.ball (0 : ℂ) R) := by
      refine ⟨hF₂_diff.mono (Metric.ball_subset_closedBall.trans hball_sub), ?_⟩
      rw [closure_ball (0 : ℂ) hR_pos.ne']
      exact (hF₂_diff.mono hball_sub).continuousOn
    exact hdiff.circleIntegral_eq_zero hR_pos.le
  -- Circle integral of F₁ equals circle integral of F₂
  have hF₁_eq_F₂_int : ∮ w in C((0 : ℂ), R), F₁ w = ∮ w in C((0 : ℂ), R), F₂ w := by
    refine circleIntegral.integral_congr hR_pos.le fun w hw => ?_
    rw [Metric.mem_sphere, dist_zero_right] at hw
    apply hEqOn
    refine ⟨?_, hball_sub (by rw [Metric.mem_closedBall, dist_zero_right]; exact hw.le)⟩
    show β₁ < ‖w‖
    linarith
  -- Compute circle integral of F₁ directly
  have hF₁_val : ∮ w in C((0 : ℂ), R), F₁ w = 2 * ↑π * Complex.I * (a 0 : ℂ) := by
    unfold circleIntegral
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hrew : ∀ θ : ℝ,
        deriv (circleMap (0 : ℂ) R) θ • F₁ (circleMap (0 : ℂ) R θ) =
        ∑' n : ℕ, (cSeq a n : ℂ) * Complex.I * (R : ℂ)⁻¹ ^ n *
          Complex.exp (((-(n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) := by
      intro θ
      rw [deriv_circleMap, smul_eq_mul]
      simp only [F₁, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hcm : circleMap (0 : ℂ) R θ = (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        simp [circleMap]
      have hcm0 : circleMap (0 : ℂ) R θ ≠ 0 := by
        rw [hcm]
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hR_pos.ne') (Complex.exp_ne_zero _)
      have hpow : circleMap (0 : ℂ) R θ * Complex.I * ((cSeq a n : ℂ) / circleMap (0 : ℂ) R θ ^ (n + 1)) =
          (cSeq a n : ℂ) * Complex.I / circleMap (0 : ℂ) R θ ^ n := by
        rw [pow_succ']
        field_simp [hcm0]
      rw [hpow, hcm, mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow, ← Complex.exp_nat_mul,
        ← Complex.exp_neg]
      have hexp : -((n : ℂ) * ((θ : ℂ) * Complex.I)) = ((-(n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp]
      ring
    simp_rw [hrew]
    set μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
    have hF_int : ∀ n : ℕ, MeasureTheory.Integrable
        (fun θ : ℝ => (cSeq a n : ℂ) * Complex.I * (R : ℂ)⁻¹ ^ n *
          Complex.exp (((-(n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)) μ := by
      intro n
      refine Continuous.integrableOn_Ioc (by fun_prop)
    have hF_sum : Summable fun n : ℕ => ∫ θ : ℝ,
        ‖(cSeq a n : ℂ) * Complex.I * (R : ℂ)⁻¹ ^ n *
          Complex.exp (((-(n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)‖ ∂μ := by
      have hnorm : ∀ n : ℕ, ∀ θ : ℝ,
          ‖(cSeq a n : ℂ) * Complex.I * (R : ℂ)⁻¹ ^ n *
            Complex.exp (((-(n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I)‖ =
          |cSeq a n| / R ^ n := by
        intro n θ
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          mul_one, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
          Complex.norm_exp]
        have hre0 : (((-(n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I).re = 0 := by
          simp
        rw [hre0, Real.exp_zero, mul_one, inv_pow, div_eq_mul_inv]
      simp_rw [hnorm, MeasureTheory.integral_const, smul_eq_mul]
      have hmeas : μ.real Set.univ = 2 * π := by
        simp [μ, MeasureTheory.Measure.real, Real.volume_Ioc, Real.pi_pos.le]
      simp_rw [hmeas]
      refine Summable.of_nonneg_of_le
        (fun n => mul_nonneg Real.two_pi_pos.le (div_nonneg (abs_nonneg _) (pow_nonneg hR_pos.le n)))
        (fun n => ?_)
        ((summable_geometric_of_lt_one (div_nonneg hβ₁0 hR_pos.le) ((div_lt_one hR_pos).2 hβ₁R)).mul_left
          (2 * π * C₁))
      calc 2 * π * (|cSeq a n| / R ^ n)
          ≤ 2 * π * ((C₁ * β₁ ^ n) / R ^ n) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hc_le n) (pow_nonneg hR_pos.le n))
              Real.two_pi_pos.le
        _ = 2 * π * C₁ * (β₁ / R) ^ n := by rw [div_pow]; ring
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm : ∀ n : ℕ,
        ∫ θ : ℝ, (cSeq a n : ℂ) * Complex.I * (R : ℂ)⁻¹ ^ n *
          Complex.exp (((-(n : ℤ)) : ℂ) * (θ : ℂ) * Complex.I) ∂μ =
        if n = 0 then 2 * ↑π * Complex.I * (a 0 : ℂ) else 0 := by
      intro n
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
      have hI := integral_exp_int_mul_I (-(n : ℤ))
      simp only [Int.cast_neg] at hI
      rw [hI]
      by_cases hn : n = 0
      · subst hn; simp [cSeq_zero]; ring
      · have hne : -(n : ℤ) ≠ 0 := by omega
        simp [hn, hne]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  have hzero : (2 * ↑π * Complex.I * (a 0 : ℂ)) = 0 := by
    rw [← hF₁_val, hF₁_eq_F₂_int, hF₂_int]
  have hcoeff_ne : (2 * ↑π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero
  have ha0_eq : (a 0 : ℂ) = 0 := (mul_eq_zero.1 hzero).resolve_left hcoeff_ne
  exact ha0.ne' (Complex.ofReal_eq_zero.1 ha0_eq)

/-! ### Section 4: The entire function `g` and its three exponential bounds -/

private noncomputable def fFun (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (a k : ℂ) * z ^ k / (k.factorial : ℂ)

private noncomputable def gFun (a : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (cSeq a n : ℂ) * z ^ n / (n.factorial : ℂ)

private lemma summable_norm_fFun {a : ℕ → ℝ} {r C : ℝ}
    (ha : ∀ k, |a k| ≤ C * r ^ k) (z : ℂ) :
    Summable fun k : ℕ => ‖(a k : ℂ) * z ^ k / (k.factorial : ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((Real.summable_pow_div_factorial (r * ‖z‖)).mul_left C)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_natCast]
  calc |a k| * ‖z‖ ^ k / (k.factorial : ℝ)
      ≤ (C * r ^ k) * ‖z‖ ^ k / (k.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (norm_nonneg z) k))
          (Nat.cast_nonneg _)
    _ = C * ((r * ‖z‖) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring

private lemma summable_norm_gFun {a : ℕ → ℝ} {β C : ℝ}
    (hc : ∀ n, |cSeq a n| ≤ C * β ^ n) (z : ℂ) :
    Summable fun n : ℕ => ‖(cSeq a n : ℂ) * z ^ n / (n.factorial : ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_pow_div_factorial (β * ‖z‖)).mul_left C)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_natCast]
  calc |cSeq a n| * ‖z‖ ^ n / (n.factorial : ℝ)
      ≤ (C * β ^ n) * ‖z‖ ^ n / (n.factorial : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg z) n))
          (Nat.cast_nonneg _)
    _ = C * ((β * ‖z‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring

private lemma gFun_eq_exp_mul_fFun {a : ℕ → ℝ} {r C : ℝ}
    (ha : ∀ k, |a k| ≤ C * r ^ k) (z : ℂ) :
    gFun a z = Complex.exp (-z) * fFun a z := by
  have hexp : Complex.exp (-z) = ∑' j : ℕ, (-z) ^ j / (j.factorial : ℂ) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  have hs1 : Summable fun j : ℕ => ‖(-z) ^ j / (j.factorial : ℂ)‖ := by
    refine (Real.summable_pow_div_factorial ‖z‖).congr fun j => ?_
    rw [norm_div, norm_pow, norm_neg, Complex.norm_natCast]
  have hs2 := summable_norm_fFun ha z
  rw [hexp, fFun, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs1 hs2]
  unfold gFun
  refine tsum_congr fun n => ?_
  rw [cSeq]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := Nat.sub_sub_self hkn
  rw [hsub, hsub2, Nat.choose_symm hkn]
  have hch : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hneg : (-z) ^ k = (-1 : ℂ) ^ k * z ^ k := by
    rw [show -z = (-1 : ℂ) * z by ring, mul_pow]
  have hpow : z ^ k * z ^ (n - k) = z ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  have hf1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  have hf2 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - k))
  have hf3 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [hneg]
  field_simp [hf1, hf2, hf3]
  calc (n.choose k : ℂ) * (a (n - k) : ℂ) * z ^ n * (k.factorial : ℂ) * ((n - k).factorial : ℂ)
      = (a (n - k) : ℂ) * z ^ n *
          ((n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ)) := by ring
    _ = (a (n - k) : ℂ) * (z ^ k * z ^ (n - k)) * (n.factorial : ℂ) := by rw [hch, hpow]
    _ = (a (n - k) : ℂ) * (n.factorial : ℂ) * z ^ k * z ^ (n - k) := by ring

private lemma norm_gFun_le_exp {a : ℕ → ℝ} {β C : ℝ}
    (hc : ∀ n, |cSeq a n| ≤ C * β ^ n) (z : ℂ) :
    ‖gFun a z‖ ≤ C * Real.exp (β * ‖z‖) := by
  have hs := summable_norm_gFun hc z
  calc ‖gFun a z‖
      ≤ ∑' n : ℕ, ‖(cSeq a n : ℂ) * z ^ n / (n.factorial : ℂ)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, C * ((β * ‖z‖) ^ n / (n.factorial : ℝ)) := by
        refine hs.tsum_le_tsum (fun n => ?_) ((Real.summable_pow_div_factorial (β * ‖z‖)).mul_left C)
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_natCast]
        calc |cSeq a n| * ‖z‖ ^ n / (n.factorial : ℝ)
            ≤ (C * β ^ n) * ‖z‖ ^ n / (n.factorial : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hc n) (pow_nonneg (norm_nonneg z) n))
                (Nat.cast_nonneg _)
          _ = C * ((β * ‖z‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    _ = C * Real.exp (β * ‖z‖) := by
        rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma norm_gFun_le_exp_re {a : ℕ → ℝ} {r C : ℝ}
    (ha : ∀ k, |a k| ≤ C * r ^ k) (z : ℂ) :
    ‖gFun a z‖ ≤ C * Real.exp (-z.re + r * ‖z‖) := by
  rw [gFun_eq_exp_mul_fFun ha z, norm_mul, Complex.norm_exp, Complex.neg_re, Real.exp_add]
  have hf : ‖fFun a z‖ ≤ C * Real.exp (r * ‖z‖) := by
    have hs := summable_norm_fFun ha z
    calc ‖fFun a z‖
        ≤ ∑' k : ℕ, ‖(a k : ℂ) * z ^ k / (k.factorial : ℂ)‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' k : ℕ, C * ((r * ‖z‖) ^ k / (k.factorial : ℝ)) := by
          refine hs.tsum_le_tsum (fun k => ?_) ((Real.summable_pow_div_factorial (r * ‖z‖)).mul_left C)
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_natCast]
          calc |a k| * ‖z‖ ^ k / (k.factorial : ℝ)
              ≤ (C * r ^ k) * ‖z‖ ^ k / (k.factorial : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (ha k) (pow_nonneg (norm_nonneg z) k))
                  (Nat.cast_nonneg _)
            _ = C * ((r * ‖z‖) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
      _ = C * Real.exp (r * ‖z‖) := by
          rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc Real.exp (-z.re) * ‖fFun a z‖
      ≤ Real.exp (-z.re) * (C * Real.exp (r * ‖z‖)) :=
        mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
    _ = C * (Real.exp (-z.re) * Real.exp (r * ‖z‖)) := by ring

private lemma gFun_conj {a : ℕ → ℝ} (z : ℂ) :
    gFun a (starRingEnd ℂ z) = starRingEnd ℂ (gFun a z) := by
  unfold gFun
  change _ = Complex.conjCLE (∑' n : ℕ, (cSeq a n : ℂ) * z ^ n / (n.factorial : ℂ))
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr fun n => ?_
  simp

private lemma differentiable_gFun {a : ℕ → ℝ} {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc : ∀ n, |cSeq a n| ≤ C * β ^ n) :
    Differentiable ℂ (gFun a) := by
  intro z₀
  set R : ℝ := ‖z₀‖ + 1
  have hR0 : 0 < R := by positivity
  have hdiff : DifferentiableOn ℂ (gFun a) (Metric.ball (0 : ℂ) R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun n : ℕ => C * ((β * R) ^ n / (n.factorial : ℝ)))
      ((Real.summable_pow_div_factorial (β * R)).mul_left C)
      (fun n => by fun_prop) Metric.isOpen_ball ?_
    intro n z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_natCast]
    calc |cSeq a n| * ‖z‖ ^ n / (n.factorial : ℝ)
        ≤ (C * β ^ n) * R ^ n / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hc n) (pow_le_pow_left₀ (norm_nonneg z) hz.le n)
              (pow_nonneg (norm_nonneg z) n) (mul_nonneg hC (pow_nonneg hβ n)))
            (Nat.cast_nonneg _)
      _ = C * ((β * R) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))

/-! ### Section 5: 1D polar and Gaussian integral identities -/

private lemma integral_gFun_sq_mul_exp {a : ℕ → ℝ} {β C : ℝ}
    (hc : ∀ n, |cSeq a n| ≤ C * β ^ n)
    (r : ℝ) (hr : 0 ≤ r) (p : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * π),
      gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      gFun a ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
      Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I) =
    ∑' q : ℕ × ℕ,
      (cSeq a q.1 : ℂ) * (cSeq a q.2 : ℂ) * (r : ℂ) ^ (q.1 + q.2) /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) *
      (if (q.1 : ℤ) - (q.2 : ℤ) + p = 0 then (2 * π : ℂ) else 0) := by
  let term : ℕ × ℕ → ℝ → ℂ := fun q θ =>
    (cSeq a q.1 : ℂ) * (cSeq a q.2 : ℂ) * (r : ℂ) ^ (q.1 + q.2) /
      ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) *
    Complex.exp ((((q.1 : ℤ) - (q.2 : ℤ) + p : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
  have hpoint : ∀ θ : ℝ,
      gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      gFun a ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
      Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I) =
      ∑' q : ℕ × ℕ, term q θ := by
    intro θ
    have hs1 := summable_norm_gFun hc ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    have hs2 := summable_norm_gFun hc ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I))
    unfold gFun
    rw [tsum_mul_tsum_of_summable_norm hs1 hs2]
    rw [← tsum_mul_right]
    refine tsum_congr fun ⟨n, m⟩ => ?_
    simp only [term]
    rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have hpow : (r : ℂ) ^ n * (r : ℂ) ^ m = (r : ℂ) ^ (n + m) := (pow_add _ _ _).symm
    have hexp :
        Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
        Complex.exp ((m : ℂ) * (-(θ : ℂ) * Complex.I)) *
        Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp ((((n : ℤ) - (m : ℤ) + p : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hf1 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have hf2 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    calc (cSeq a n : ℂ) * ((r : ℂ) ^ n * Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) / (n.factorial : ℂ) *
          ((cSeq a m : ℂ) * ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * (-(θ : ℂ) * Complex.I))) / (m.factorial : ℂ)) *
          Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I)
        = (cSeq a n : ℂ) * (cSeq a m : ℂ) * ((r : ℂ) ^ n * (r : ℂ) ^ m) /
            ((n.factorial : ℂ) * (m.factorial : ℂ)) *
          (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I)) *
            Complex.exp ((m : ℂ) * (-(θ : ℂ) * Complex.I)) *
            Complex.exp ((p : ℂ) * (θ : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [hpow, hexp]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
  set μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  have hint : ∀ q : ℕ × ℕ, MeasureTheory.Integrable (term q) μ := fun q =>
    Continuous.integrableOn_Ioc (by fun_prop)
  have hnorm_eq : ∀ q : ℕ × ℕ, ∀ θ : ℝ,
      ‖term q θ‖ = (|cSeq a q.1| * r ^ q.1 / (q.1.factorial : ℝ)) *
        (|cSeq a q.2| * r ^ q.2 / (q.2.factorial : ℝ)) := by
    intro ⟨n, m⟩ θ
    simp only [term]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_exp]
    have hre0 : (((((n : ℤ) - (m : ℤ) + p : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re = 0 := by simp
    rw [hre0, Real.exp_zero, mul_one, pow_add]
    ring
  have hsum_norm : Summable fun q : ℕ × ℕ => ∫ θ : ℝ, ‖term q θ‖ ∂μ := by
    simp_rw [hnorm_eq, MeasureTheory.integral_const, smul_eq_mul]
    have hmeas : μ.real Set.univ = 2 * π := by
      simp [μ, MeasureTheory.Measure.real, Real.volume_Ioc, Real.pi_pos.le]
    simp_rw [hmeas]
    have hs : Summable fun n : ℕ => |cSeq a n| * r ^ n / (n.factorial : ℝ) := by
      have h := summable_norm_gFun hc (r : ℂ)
      refine h.congr fun n => ?_
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr, Complex.norm_natCast]
    exact (hs.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)).mul_left (2 * π)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum_norm]
  refine tsum_congr fun q => ?_
  simp only [term]
  rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    integral_exp_int_mul_I]

private lemma parseval_gFun_I0 {a : ℕ → ℝ} {β C : ℝ}
    (hc : ∀ n, |cSeq a n| ≤ C * β ^ n)
    (r : ℝ) (hr : 0 ≤ r) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
      ‖gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
    ∑' n : ℕ, (cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2) * r ^ (2 * n) := by
  have hcomplex := integral_gFun_sq_mul_exp hc r hr 0
  have hlhs :
      ∫ θ in (0 : ℝ)..(2 * π),
        gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        gFun a ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
        Complex.exp (((0 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      ((∫ θ in (0 : ℝ)..(2 * π),
        ‖gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hconj : (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) =
        starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [map_mul]
    rw [hconj, gFun_conj]
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hlhs] at hcomplex
  have hs_prod : Summable fun q : ℕ × ℕ =>
      (cSeq a q.1 : ℂ) * (cSeq a q.2 : ℂ) * (r : ℂ) ^ (q.1 + q.2) /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) *
      (if (q.1 : ℤ) - (q.2 : ℤ) + 0 = 0 then (2 * π : ℂ) else 0) := by
    have hs : Summable fun n : ℕ => |cSeq a n| * r ^ n / (n.factorial : ℝ) := by
      have h := summable_norm_gFun hc (r : ℂ)
      refine h.congr fun n => ?_
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr, Complex.norm_natCast]
    refine Summable.of_norm_bounded (g := fun q : ℕ × ℕ =>
      (|cSeq a q.1| * r ^ q.1 / (q.1.factorial : ℝ)) *
      (|cSeq a q.2| * r ^ q.2 / (q.2.factorial : ℝ)) * (2 * π))
      ((hs.mul_of_nonneg hs (fun _ => by positivity) (fun _ => by positivity)).mul_right (2 * π))
      fun ⟨n, m⟩ => ?_
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr,
      Complex.norm_natCast, Complex.norm_natCast, pow_add]
    have hif : ‖(if (n : ℤ) - (m : ℤ) + 0 = 0 then (2 * π : ℂ) else 0)‖ ≤ 2 * π := by
      split_ifs
      · rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg Real.two_pi_pos.le]
      · simp [Real.two_pi_pos.le]
    calc |cSeq a n| * |cSeq a m| * (r ^ n * r ^ m) / ((n.factorial : ℝ) * (m.factorial : ℝ)) *
          ‖if (n : ℤ) - (m : ℤ) + 0 = 0 then (2 * π : ℂ) else 0‖
        ≤ |cSeq a n| * |cSeq a m| * (r ^ n * r ^ m) / ((n.factorial : ℝ) * (m.factorial : ℝ)) * (2 * π) :=
          mul_le_mul_of_nonneg_left hif (by positivity)
      _ = _ := by ring
  rw [hs_prod.tsum_prod] at hcomplex
  have hrhs :
      (∑' n : ℕ, ∑' m : ℕ,
        (cSeq a n : ℂ) * (cSeq a m : ℂ) * (r : ℂ) ^ (n + m) /
          ((n.factorial : ℂ) * (m.factorial : ℂ)) *
        (if (n : ℤ) - (m : ℤ) + 0 = 0 then (2 * π : ℂ) else 0)) =
      ((2 * π * ∑' n : ℕ, (cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2) * r ^ (2 * n) : ℝ) : ℂ) := by
    have hinner : ∀ n : ℕ,
        (∑' m : ℕ,
          (cSeq a n : ℂ) * (cSeq a m : ℂ) * (r : ℂ) ^ (n + m) /
            ((n.factorial : ℂ) * (m.factorial : ℂ)) *
          (if (n : ℤ) - (m : ℤ) + 0 = 0 then (2 * π : ℂ) else 0)) =
        (((2 * π) * ((cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2) * r ^ (2 * n)) : ℝ) : ℂ) := by
      intro n
      have hite : ∀ m : ℕ,
          (cSeq a n : ℂ) * (cSeq a m : ℂ) * (r : ℂ) ^ (n + m) /
            ((n.factorial : ℂ) * (m.factorial : ℂ)) *
          (if (n : ℤ) - (m : ℤ) + 0 = 0 then (2 * π : ℂ) else 0) =
          if m = n then
            (cSeq a n : ℂ) * (cSeq a n : ℂ) * (r : ℂ) ^ (n + n) /
              ((n.factorial : ℂ) * (n.factorial : ℂ)) * (2 * π : ℂ)
          else 0 := by
        intro m
        by_cases hmn : m = n
        · subst hmn; simp
        · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
          simp [hmn, hne]
      simp_rw [hite, tsum_ite_eq]
      push_cast
      rw [two_mul, sq, sq]
      ring
    simp_rw [hinner, Complex.ofReal_mul]
    rw [tsum_mul_left]
    simp_rw [← Complex.ofReal_mul]
    rw [← Complex.ofReal_tsum]
    push_cast
    rfl
  rw [hrhs] at hcomplex
  have hreal := Complex.ofReal_injective hcomplex
  rw [hreal, ← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul]

private lemma parseval_gFun_I1 {a : ℕ → ℝ} {β C : ℝ}
    (hβ : 0 ≤ β) (hC : 0 ≤ C) (hc : ∀ n, |cSeq a n| ≤ C * β ^ n)
    (r : ℝ) (hr : 0 ≤ r) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
      ‖gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * Real.cos θ) =
    ∑' n : ℕ, (2 * cSeq a n * cSeq a (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
      r ^ (2 * n + 1) := by
  have hp1 := integral_gFun_sq_mul_exp hc r hr 1
  have hm1 := integral_gFun_sq_mul_exp hc r hr (-1)
  have hadd := congrArg₂ (· + ·) hp1 hm1
  have hint_pos : IntervalIntegrable (fun θ : ℝ =>
      gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      gFun a ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
      Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) MeasureTheory.volume 0 (2 * π) := by
    have hcont : Continuous (gFun a) := (differentiable_gFun hβ hC hc).continuous
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_neg : IntervalIntegrable (fun θ : ℝ =>
      gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      gFun a ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
      Complex.exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) MeasureTheory.volume 0 (2 * π) := by
    have hcont : Continuous (gFun a) := (differentiable_gFun hβ hC hc).continuous
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add hint_pos hint_neg] at hadd
  have hlhs :
      ∫ θ in (0 : ℝ)..(2 * π),
        (gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          gFun a ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
          Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
        gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          gFun a ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)) *
          Complex.exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) =
      ((∫ θ in (0 : ℝ)..(2 * π),
        ‖gFun a ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * Real.cos θ) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hconj : (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) =
        starRingEnd ℂ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [map_mul]
    rw [hconj, gFun_conj, ← mul_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcos : Complex.exp (((1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) +
        Complex.exp (((-1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = ((2 * Real.cos θ : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      push_cast
      have h1 : (1 : ℂ) * (θ : ℂ) * Complex.I = (θ : ℂ) * Complex.I := by ring
      have h2 : (-1 : ℂ) * (θ : ℂ) * Complex.I = -(θ : ℂ) * Complex.I := by ring
      rw [h1, h2]
      ring
    rw [hcos]
    push_cast
    rfl
  rw [hlhs] at hadd
  have hs_base : Summable fun n : ℕ => |cSeq a n| * r ^ n / (n.factorial : ℝ) := by
    have h := summable_norm_gFun hc (r : ℂ)
    refine h.congr fun n => ?_
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr, Complex.norm_natCast]
  have hs_prod : ∀ p : ℤ, Summable fun q : ℕ × ℕ =>
      (cSeq a q.1 : ℂ) * (cSeq a q.2 : ℂ) * (r : ℂ) ^ (q.1 + q.2) /
        ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) *
      (if (q.1 : ℤ) - (q.2 : ℤ) + p = 0 then (2 * π : ℂ) else 0) := by
    intro p
    refine Summable.of_norm_bounded (g := fun q : ℕ × ℕ =>
      (|cSeq a q.1| * r ^ q.1 / (q.1.factorial : ℝ)) *
      (|cSeq a q.2| * r ^ q.2 / (q.2.factorial : ℝ)) * (2 * π))
      ((hs_base.mul_of_nonneg hs_base (fun _ => by positivity) (fun _ => by positivity)).mul_right (2 * π))
      fun ⟨n, m⟩ => ?_
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr,
      Complex.norm_natCast, Complex.norm_natCast, pow_add]
    have hif : ‖(if (n : ℤ) - (m : ℤ) + p = 0 then (2 * π : ℂ) else 0)‖ ≤ 2 * π := by
      split_ifs
      · rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg Real.two_pi_pos.le]
      · simp [Real.two_pi_pos.le]
    calc |cSeq a n| * |cSeq a m| * (r ^ n * r ^ m) / ((n.factorial : ℝ) * (m.factorial : ℝ)) *
          ‖if (n : ℤ) - (m : ℤ) + p = 0 then (2 * π : ℂ) else 0‖
        ≤ |cSeq a n| * |cSeq a m| * (r ^ n * r ^ m) / ((n.factorial : ℝ) * (m.factorial : ℝ)) * (2 * π) :=
          mul_le_mul_of_nonneg_left hif (by positivity)
      _ = _ := by ring
  have hs1_eq :
      (∑' q : ℕ × ℕ,
        (cSeq a q.1 : ℂ) * (cSeq a q.2 : ℂ) * (r : ℂ) ^ (q.1 + q.2) /
          ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) *
        (if (q.1 : ℤ) - (q.2 : ℤ) + 1 = 0 then (2 * π : ℂ) else 0)) =
      ∑' n : ℕ, (((2 * π) * (cSeq a n * cSeq a (n + 1) /
        ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) * r ^ (2 * n + 1)) : ℝ) : ℂ) := by
    rw [(hs_prod 1).tsum_prod]
    refine tsum_congr fun n => ?_
    have hite : ∀ m : ℕ,
        (cSeq a n : ℂ) * (cSeq a m : ℂ) * (r : ℂ) ^ (n + m) /
          ((n.factorial : ℂ) * (m.factorial : ℂ)) *
        (if (n : ℤ) - (m : ℤ) + 1 = 0 then (2 * π : ℂ) else 0) =
        if m = n + 1 then
          (cSeq a n : ℂ) * (cSeq a (n + 1) : ℂ) * (r : ℂ) ^ (n + (n + 1)) /
            ((n.factorial : ℂ) * ((n + 1).factorial : ℂ)) * (2 * π : ℂ)
        else 0 := by
      intro m
      by_cases hmn : m = n + 1
      · subst hmn; simp
      · have hne : (n : ℤ) - (m : ℤ) + 1 ≠ 0 := by omega
        simp [hmn, hne]
    simp_rw [hite, tsum_ite_eq]
    push_cast
    have hexp : n + (n + 1) = 2 * n + 1 := by omega
    rw [hexp]
    ring
  have hsum1 : Summable fun n : ℕ =>
      (|cSeq a n| * r ^ n / (n.factorial : ℝ)) *
      (|cSeq a (n + 1)| * r ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    have hbd : ∀ n, |cSeq a (n + 1)| * r ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
        ∑' k, |cSeq a k| * r ^ k / (k.factorial : ℝ) := fun n =>
      hs_base.le_tsum (n + 1) (fun _ _ => by positivity)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (hs_base.mul_right (∑' k, |cSeq a k| * r ^ k / (k.factorial : ℝ)))
    exact mul_le_mul_of_nonneg_left (hbd n) (by positivity)
  have hreal_bd : ∀ n : ℕ,
      ‖(2 * π) * (cSeq a n * cSeq a (n + 1) /
        ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) * r ^ (2 * n + 1))‖ ≤
      (2 * π) *
        ((|cSeq a n| * r ^ n / (n.factorial : ℝ)) *
         (|cSeq a (n + 1)| * r ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
    intro n
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg Real.two_pi_pos.le,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1).factorial),
      abs_of_nonneg (pow_nonneg hr _)]
    have hexp : r ^ (2 * n + 1) = r ^ n * r ^ (n + 1) := by rw [← pow_add]; congr 1; omega
    rw [hexp]
    exact le_of_eq (by ring)
  have hs_real : Summable fun n : ℕ =>
      (2 * π) * (cSeq a n * cSeq a (n + 1) /
        ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) * r ^ (2 * n + 1)) :=
    Summable.of_norm_bounded (hsum1.mul_left (2 * π)) hreal_bd
  have hs2_eq :
      (∑' q : ℕ × ℕ,
        (cSeq a q.1 : ℂ) * (cSeq a q.2 : ℂ) * (r : ℂ) ^ (q.1 + q.2) /
          ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) *
        (if (q.1 : ℤ) - (q.2 : ℤ) + (-1) = 0 then (2 * π : ℂ) else 0)) =
      ∑' m : ℕ, (((2 * π) * (cSeq a m * cSeq a (m + 1) /
        ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) * r ^ (2 * m + 1)) : ℝ) : ℂ) := by
    rw [(hs_prod (-1)).tsum_prod]
    have hinner : ∀ n : ℕ,
        (∑' m : ℕ,
          (cSeq a n : ℂ) * (cSeq a m : ℂ) * (r : ℂ) ^ (n + m) /
            ((n.factorial : ℂ) * (m.factorial : ℂ)) *
          (if (n : ℤ) - (m : ℤ) + (-1) = 0 then (2 * π : ℂ) else 0)) =
        match n with
        | 0 => 0
        | k + 1 => (((2 * π) * (cSeq a k * cSeq a (k + 1) /
            ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) * r ^ (2 * k + 1)) : ℝ) : ℂ) := by
      intro n
      cases n with
      | zero =>
        trans (∑' _m : ℕ, (0 : ℂ))
        · refine tsum_congr fun m => ?_
          rw [if_neg (by omega), mul_zero]
        · exact tsum_zero
      | succ k =>
        have hite : ∀ m : ℕ,
            (cSeq a (k + 1) : ℂ) * (cSeq a m : ℂ) * (r : ℂ) ^ (k + 1 + m) /
              (((k + 1).factorial : ℂ) * (m.factorial : ℂ)) *
            (if ((k + 1 : ℕ) : ℤ) - (m : ℤ) + (-1) = 0 then (2 * π : ℂ) else 0) =
            if m = k then
              (cSeq a (k + 1) : ℂ) * (cSeq a k : ℂ) * (r : ℂ) ^ (k + 1 + k) /
                (((k + 1).factorial : ℂ) * (k.factorial : ℂ)) * (2 * π : ℂ)
            else 0 := by
          intro m
          by_cases hmk : m = k
          · subst hmk; simp
          · rw [if_neg (by omega), if_neg hmk, mul_zero]
        simp_rw [hite, tsum_ite_eq]
        push_cast
        have hexp : k + 1 + k = 2 * k + 1 := by omega
        rw [hexp]
        ring
    simp_rw [hinner]
    have hs_out : Summable fun n : ℕ =>
        match n with
        | 0 => (0 : ℂ)
        | k + 1 => (((2 * π) * (cSeq a k * cSeq a (k + 1) /
            ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) * r ^ (2 * k + 1)) : ℝ) : ℂ) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded (hsum1.mul_left (2 * π)) fun n => ?_
      dsimp only
      rw [Complex.norm_real]
      exact hreal_bd n
    rw [hs_out.tsum_eq_zero_add, zero_add]
  rw [hs1_eq, hs2_eq] at hadd
  have hsum_c : (∑' n : ℕ, ((2 * π * (cSeq a n * cSeq a (n + 1) /
      ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) * r ^ (2 * n + 1)) : ℝ) : ℂ)) +
      (∑' n : ℕ, ((2 * π * (cSeq a n * cSeq a (n + 1) /
      ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) * r ^ (2 * n + 1)) : ℝ) : ℂ)) =
      ((2 * π * ∑' n : ℕ, (2 * cSeq a n * cSeq a (n + 1) /
        ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) * r ^ (2 * n + 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_add, ← hs_real.tsum_add hs_real]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun n => by ring
  rw [hsum_c] at hadd
  have hreal := Complex.ofReal_injective hadd
  rw [hreal, ← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul]

private lemma tendsto_pow_mul_exp_neg_sq (t : ℝ) (ht : 0 < t) (k : ℕ) :
    Filter.Tendsto (fun u : ℝ => u ^ k * Real.exp (-t * u ^ 2)) Filter.atTop (𝓝 0) := by
  have h1 : Filter.Tendsto (fun u : ℝ => t * u ^ 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ht (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have h2 : Filter.Tendsto (fun y : ℝ => y ^ k * Real.exp (-y)) Filter.atTop (𝓝 0) := by
    simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h3 := h2.comp h1
  refine squeeze_zero_norm' (a := fun u => (t ^ k)⁻¹ * ((t * u ^ 2) ^ k * Real.exp (-(t * u ^ 2))))
    ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) k) (Real.exp_pos _).le)]
    have hpow : u ^ k ≤ (u ^ 2) ^ k := by
      refine pow_le_pow_left₀ (by linarith) ?_ k
      nlinarith
    have hmul : (t ^ k)⁻¹ * ((t * u ^ 2) ^ k * Real.exp (-(t * u ^ 2))) =
        (u ^ 2) ^ k * Real.exp (-t * u ^ 2) := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos ht k).ne', one_mul]
      congr 2; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  · simpa using h3.const_mul (t ^ k)⁻¹

private lemma integrable_and_integral_pow_mul_gaussian (t : ℝ) (ht : 0 < t) (n : ℕ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => u ^ (2 * n) * (2 * t * u * Real.exp (-t * u ^ 2))) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * n) * (2 * t * u * Real.exp (-t * u ^ 2)) =
      (n.factorial : ℝ) / t ^ n := by
  induction n with
  | zero =>
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -Real.exp (-t * x ^ 2))
          (u ^ (2 * 0) * (2 * t * u * Real.exp (-t * u ^ 2))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => -t * x ^ 2) (-t * (2 * u)) u := by
        simpa [mul_assoc] using (hasDerivAt_pow 2 u).const_mul (-t)
      have h2 := h1.exp.neg
      exact h2.congr_deriv (by simp; ring)
    have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ u ^ (2 * 0) * (2 * t * u * Real.exp (-t * u ^ 2)) := by
      intro u hu
      have hu0 : 0 < u := hu
      positivity
    have htend : Filter.Tendsto (fun x : ℝ => -Real.exp (-t * x ^ 2)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq t ht 0).neg
    refine ⟨MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend, ?_⟩
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]
    simp
  | succ n ih =>
    rcases ih with ⟨hint_n, hval_n⟩
    -- First show integrability by bounding with a nonneg derivative of -u^(2n+2) exp(-t u^2) + ...
    -- Even simpler: u^(2n+2) * 2t u * exp(-t u^2) - (2n+2) u^(2n+1) exp(-t u^2) = d/du (-u^(2n+2) exp(-t u^2))
    -- Wait: u^(2n+2) * (2t u exp(-t u^2)) is integrable because for u ≥ 1,
    -- u^(2n+3) exp(-t u^2) = u^(2n+3) exp(-t/2 u^2) * exp(-t/2 u^2) ≤ C * (2(t/2) u exp(-(t/2) u^2))!
    have hderiv_diff : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(x ^ (2 * n + 2) * Real.exp (-t * x ^ 2)))
          (u ^ (2 * (n + 1)) * (2 * t * u * Real.exp (-t * u ^ 2)) -
            ((n + 1 : ℝ) / t) * (u ^ (2 * n) * (2 * t * u * Real.exp (-t * u ^ 2)))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => x ^ (2 * n + 2)) ((2 * n + 2 : ℝ) * u ^ (2 * n + 1)) u := by
        simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow (2 * n + 2) u
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-t * x ^ 2))
          ((-t * (2 * u)) * Real.exp (-t * u ^ 2)) u := by
        have hsq : HasDerivAt (fun x : ℝ => -t * x ^ 2) (-t * (2 * u)) u := by
          simpa [mul_assoc] using (hasDerivAt_pow 2 u).const_mul (-t)
        simpa [mul_comm] using hsq.exp
      have h3 := (h1.mul h2).neg
      refine h3.congr_deriv ?_
      have hexp : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [hexp]
      field_simp [ht.ne']
      ring
    -- Integrability of the (n+1) term via comparison on Ioi 0 with C * u * exp(-(t/2) u^2)
    have hint_succ : MeasureTheory.IntegrableOn
        (fun u : ℝ => u ^ (2 * (n + 1)) * (2 * t * u * Real.exp (-t * u ^ 2))) (Set.Ioi 0) := by
      have ht2 : 0 < t / 2 := half_pos ht
      have hbase_int : MeasureTheory.IntegrableOn
          (fun u : ℝ => 2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) (Set.Ioi 0) := by
        have hderiv0 : ∀ u ∈ Set.Ici (0 : ℝ),
            HasDerivAt (fun x : ℝ => -Real.exp (-(t / 2) * x ^ 2))
              (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) u := by
          intro u _
          have h1 : HasDerivAt (fun x : ℝ => -(t / 2) * x ^ 2) (-(t / 2) * (2 * u)) u := by
            simpa [mul_assoc] using (hasDerivAt_pow 2 u).const_mul (-(t / 2))
          exact h1.exp.neg.congr_deriv (by ring)
        refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' (l := 0) hderiv0
          (fun u hu => by have : 0 < u := hu; positivity) ?_
        simpa using (tendsto_pow_mul_exp_neg_sq (t / 2) ht2 0).neg
      have hbd_tend := tendsto_pow_mul_exp_neg_sq (t / 2) ht2 (2 * (n + 1))
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hbd_tend.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
      set M' : ℝ := max M 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      set K : ℝ := max (2 * M' ^ (2 * (n + 1))) 2
      have hdom : MeasureTheory.IntegrableOn
          (fun u : ℝ => K * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2))) (Set.Ioi 0) :=
        hbase_int.const_mul K
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_split : Real.exp (-t * u ^ 2) = Real.exp (-(t / 2) * u ^ 2) * Real.exp (-(t / 2) * u ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_split]
      by_cases huM : u ≤ M'
      · have h1 : u ^ (2 * (n + 1)) ≤ M' ^ (2 * (n + 1)) := pow_le_pow_left₀ hu0.le huM _
        have h2 : Real.exp (-(t / 2) * u ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        calc u ^ (2 * (n + 1)) * (2 * t * u * (Real.exp (-(t / 2) * u ^ 2) * Real.exp (-(t / 2) * u ^ 2)))
            ≤ M' ^ (2 * (n + 1)) * (2 * t * u * (1 * Real.exp (-(t / 2) * u ^ 2))) := by
              gcongr
          _ = (2 * M' ^ (2 * (n + 1))) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by ring
          _ ≤ K * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by
              gcongr; exact le_max_left _ _
      · have huM' : M ≤ u := (le_max_left M 1).trans (le_of_not_ge huM)
        have hlt1 : u ^ (2 * (n + 1)) * Real.exp (-(t / 2) * u ^ 2) ≤ 1 := by
          have := hM u huM'
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          exact this.le
        calc u ^ (2 * (n + 1)) * (2 * t * u * (Real.exp (-(t / 2) * u ^ 2) * Real.exp (-(t / 2) * u ^ 2)))
            = 2 * (u ^ (2 * (n + 1)) * Real.exp (-(t / 2) * u ^ 2)) *
                (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by ring
          _ ≤ 2 * 1 * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by gcongr
          _ = 2 * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by ring
          _ ≤ K * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by
              gcongr; exact le_max_right _ _
    refine ⟨hint_succ, ?_⟩
    have htend : Filter.Tendsto (fun x : ℝ => -(x ^ (2 * n + 2) * Real.exp (-t * x ^ 2)))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_mul_exp_neg_sq t ht (2 * n + 2)).neg
    have hzero := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_diff
      (hint_succ.sub (hint_n.const_mul ((n + 1 : ℝ) / t))) htend
    simp only [zero_pow (by omega : 2 * n + 2 ≠ 0), zero_mul, neg_zero, sub_zero] at hzero
    rw [MeasureTheory.integral_sub hint_succ (hint_n.const_mul _),
      MeasureTheory.integral_const_mul, hval_n] at hzero
    have heq : ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * (n + 1)) * (2 * t * u * Real.exp (-t * u ^ 2)) =
        ((n + 1 : ℝ) / t) * ((n.factorial : ℝ) / t ^ n) := sub_eq_zero.1 hzero
    rw [heq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [ht.ne']

/-! ### Section 6: Factorial lower bound and main theorem -/

private lemma factorial_le_exp_mul_pow (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [div_eq_mul_inv]
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hexp_step : Real.exp 1 ≤ (((n + 1 : ℝ) / (n : ℝ)) ^ (n + 1)) := by
      have h1 : (n : ℝ) / (n + 1 : ℝ) ≤ Real.exp (-(1 / (n + 1 : ℝ))) := by
        have := Real.add_one_le_exp (-(1 / (n + 1 : ℝ)))
        have heq : -(1 / (n + 1 : ℝ)) + 1 = (n : ℝ) / (n + 1 : ℝ) := by
          field_simp [hn1_pos.ne']
          ring
        rwa [heq] at this
      have h2 : Real.exp (1 / (n + 1 : ℝ)) ≤ (n + 1 : ℝ) / (n : ℝ) := by
        rw [Real.exp_neg] at h1
        have h1' := inv_anti₀ (div_pos hn_pos hn1_pos) h1
        simpa [inv_inv, inv_div] using h1'
      have h3 := pow_le_pow_left₀ (Real.exp_pos _).le h2 (n + 1)
      rw [← Real.exp_nat_mul] at h3
      have hmul : ((n + 1 : ℕ) : ℝ) * (1 / (n + 1 : ℝ)) = 1 := by
        push_cast; field_simp [hn1_pos.ne']
      rwa [hmul] at h3
    have hkey : (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n ≤ ((n + 1 : ℝ) / Real.exp 1) ^ (n + 1) := by
      rw [div_pow, div_pow, pow_succ (Real.exp 1) n]
      have hnum : (n : ℝ) * (n : ℝ) ^ n * Real.exp 1 ≤ (n + 1 : ℝ) ^ (n + 1) := by
        have := mul_le_mul_of_nonneg_left hexp_step (pow_nonneg hn_pos.le (n + 1))
        rw [div_pow, mul_div_cancel₀ _ (pow_pos hn_pos _).ne'] at this
        simpa [pow_succ'] using this
      rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos (Real.exp_pos 1) n)
        (mul_pos (pow_pos (Real.exp_pos 1) n) (Real.exp_pos 1))]
      have hcancel : (n : ℝ) * (n : ℝ) ^ n * (Real.exp 1 ^ n * Real.exp 1) =
          ((n : ℝ) * (n : ℝ) ^ n * Real.exp 1) * Real.exp 1 ^ n := by ring
      rw [hcancel]
      exact mul_le_mul_of_nonneg_right hnum (pow_nonneg (Real.exp_pos 1).le n)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc (n + 1 : ℝ) * (n.factorial : ℝ)
        ≤ (n + 1 : ℝ) * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) :=
          mul_le_mul_of_nonneg_left ih hn1_pos.le
      _ = Real.exp 1 * (n + 1 : ℝ) * ((n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by ring
      _ ≤ Real.exp 1 * (n + 1 : ℝ) * ((n + 1 : ℝ) / Real.exp 1) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)

private lemma arg_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < Complex.arg w := by
  have hnorm_pos : 0 < ‖w‖ := by
    have : 0 < |w.im| := abs_pos.2 hw.ne'
    exact lt_of_lt_of_le this (Complex.abs_im_le_norm w)
  have hsin_pos : 0 < Real.sin (Complex.arg w) := by
    rw [Complex.sin_arg]
    exact div_pos hw hnorm_pos
  by_contra hle
  have hle' : Complex.arg w ≤ 0 := le_of_not_gt hle
  have hgt : -π < Complex.arg w := Complex.neg_pi_lt_arg w
  have hsin_nonpos : Real.sin (Complex.arg w) ≤ 0 := by
    have h1 := Real.sin_nonneg_of_mem_Icc (x := -Complex.arg w) ⟨by linarith, by linarith⟩
    rw [Real.sin_neg] at h1
    linarith
  linarith

private lemma gFun_sector_PL {a : ℕ → ℝ} {r C_a β₁ C₁ r₁ x₀ y₀ α₁ α₂ : ℝ}
    (hr1 : r < r₁) (hCa : 0 < C_a) (hβ₁ : 0 < β₁) (hC₁ : 0 < C₁) (hr₁ : 0 < r₁)
    (ha_abs : ∀ k, |a k| ≤ C_a * r ^ k) (hc_le : ∀ n, |cSeq a n| ≤ C₁ * β₁ ^ n)
    (hxy_β₁ : x₀ ^ 2 + y₀ ^ 2 = β₁ ^ 2) (hxy_r₁ : (x₀ + 1) ^ 2 + y₀ ^ 2 = r₁ ^ 2)
    (hcos_α₁ : Real.cos α₁ = x₀ / β₁) (hsin_α₁ : Real.sin α₁ = y₀ / β₁)
    (hcos_α₂ : Real.cos α₂ = (x₀ + 1) / r₁) (hsin_α₂ : Real.sin α₂ = y₀ / r₁)
    (hα₂_lt_α₁ : α₂ < α₁) (hdiff_lt_pi : α₁ - α₂ < π)
    {ρ θ : ℝ} (hρ : 0 ≤ ρ) (hθ_lo : α₂ ≤ θ) (hθ_hi : θ ≤ α₁) :
    ‖gFun a ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      max C_a C₁ * Real.exp (ρ * (x₀ * Real.cos θ + y₀ * Real.sin θ)) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp only [Complex.ofReal_zero, zero_mul, Real.exp_zero, mul_one]
    have hg0 : gFun a 0 = (a 0 : ℂ) := by
      unfold gFun
      rw [tsum_eq_single 0]
      · simp [cSeq_zero]
      · intro n hn; simp [zero_pow hn]
    rw [hg0, Complex.norm_real, Real.norm_eq_abs]
    have h0 : |a 0| ≤ C_a := by simpa using ha_abs 0
    exact h0.trans (le_max_left _ _)
  · let H : ℂ → ℂ := fun w =>
      gFun a (Complex.exp w) * Complex.exp (-((x₀ : ℂ) - (y₀ : ℂ) * Complex.I) * Complex.exp w)
    have hH_diff : Differentiable ℂ H := by
      have hg := differentiable_gFun hβ₁.le hC₁.le hc_le
      exact (hg.comp Complex.differentiable_exp).mul ((Complex.differentiable_exp.const_mul _).cexp)
    have hnorm_xy : ‖(x₀ : ℂ) - (y₀ : ℂ) * Complex.I‖ = β₁ := by
      have hsq : ‖(x₀ : ℂ) - (y₀ : ℂ) * Complex.I‖ ^ 2 = β₁ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, zero_sub]
        nlinarith [hxy_β₁]
      nlinarith [norm_nonneg ((x₀ : ℂ) - (y₀ : ℂ) * Complex.I)]
    have hH_bound_all : ∀ w : ℂ, ‖H w‖ ≤ C₁ * Real.exp (2 * β₁ * Real.exp |w.re|) := by
      intro w
      simp only [H, norm_mul, Complex.norm_exp]
      have hg_le := norm_gFun_le_exp hc_le (Complex.exp w)
      rw [Complex.norm_exp] at hg_le
      have hre_le : (-((x₀ : ℂ) - (y₀ : ℂ) * Complex.I) * Complex.exp w).re ≤
          β₁ * Real.exp w.re := by
        calc (-((x₀ : ℂ) - (y₀ : ℂ) * Complex.I) * Complex.exp w).re
            ≤ ‖-((x₀ : ℂ) - (y₀ : ℂ) * Complex.I) * Complex.exp w‖ := Complex.re_le_norm _
          _ = ‖(x₀ : ℂ) - (y₀ : ℂ) * Complex.I‖ * Real.exp w.re := by
              rw [norm_mul, norm_neg, Complex.norm_exp]
          _ = β₁ * Real.exp w.re := by rw [hnorm_xy]
      calc ‖gFun a (Complex.exp w)‖ * Real.exp (-((x₀ : ℂ) - (y₀ : ℂ) * Complex.I) * Complex.exp w).re
          ≤ (C₁ * Real.exp (β₁ * Real.exp w.re)) * Real.exp (β₁ * Real.exp w.re) :=
            mul_le_mul hg_le (Real.exp_le_exp.2 hre_le) (Real.exp_pos _).le (by positivity)
        _ = C₁ * Real.exp (2 * β₁ * Real.exp w.re) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C₁ * Real.exp (2 * β₁ * Real.exp |w.re|) := by
            gcongr; exact le_abs_self w.re
    have hB : ∃ c < π / (α₁ - α₂), ∃ B : ℝ,
        H =O[Filter.comap (abs ∘ Complex.re) Filter.atTop ⊓
          Filter.principal (Complex.im ⁻¹' Set.Ioo α₂ α₁)]
          fun w => Real.exp (B * Real.exp (c * |w.re|)) := by
      refine ⟨1, (one_lt_div (sub_pos.2 hα₂_lt_α₁)).2 hdiff_lt_pi, 2 * β₁, ?_⟩
      refine Asymptotics.IsBigO.of_bound C₁ (Filter.Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
      exact hH_bound_all w
    have hre_formula : ∀ w : ℂ,
        (-((x₀ : ℂ) - (y₀ : ℂ) * Complex.I) * Complex.exp w).re =
        -Real.exp w.re * (x₀ * Real.cos w.im + y₀ * Real.sin w.im) := by
      intro w
      rw [Complex.exp_eq_exp_re_mul_sin_add_cos, ← Complex.ofReal_exp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.sub_re,
        Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      ring
    have hle_a : ∀ w : ℂ, w.im = α₂ → ‖H w‖ ≤ max C_a C₁ := by
      intro w hw
      simp only [H, norm_mul, Complex.norm_exp, hre_formula, hw]
      have hg := norm_gFun_le_exp_re ha_abs (Complex.exp w)
      rw [Complex.norm_exp, Complex.exp_re, hw] at hg
      have hident : x₀ * Real.cos α₂ + y₀ * Real.sin α₂ = -Real.cos α₂ + r₁ := by
        rw [hcos_α₂, hsin_α₂]
        field_simp [hr₁.ne']
        linarith [hxy_r₁]
      rw [hident]
      calc ‖gFun a (Complex.exp w)‖ * Real.exp (-Real.exp w.re * (-Real.cos α₂ + r₁))
          ≤ (C_a * Real.exp (-(Real.exp w.re * Real.cos α₂) + r * Real.exp w.re)) *
              Real.exp (-Real.exp w.re * (-Real.cos α₂ + r₁)) :=
            mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
        _ = C_a * Real.exp ((r - r₁) * Real.exp w.re) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C_a * 1 := by
            gcongr
            exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
        _ ≤ max C_a C₁ := by rw [mul_one]; exact le_max_left _ _
    have hle_b : ∀ w : ℂ, w.im = α₁ → ‖H w‖ ≤ max C_a C₁ := by
      intro w hw
      simp only [H, norm_mul, Complex.norm_exp, hre_formula, hw]
      have hg := norm_gFun_le_exp hc_le (Complex.exp w)
      rw [Complex.norm_exp] at hg
      have hident : x₀ * Real.cos α₁ + y₀ * Real.sin α₁ = β₁ := by
        rw [hcos_α₁, hsin_α₁]
        field_simp [hβ₁.ne']
        linarith [hxy_β₁]
      rw [hident]
      calc ‖gFun a (Complex.exp w)‖ * Real.exp (-Real.exp w.re * β₁)
          ≤ (C₁ * Real.exp (β₁ * Real.exp w.re)) * Real.exp (-Real.exp w.re * β₁) :=
            mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le
        _ = C₁ * Real.exp 0 := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ max C_a C₁ := by rw [Real.exp_zero, mul_one]; exact le_max_right _ _
    let w : ℂ := (Real.log ρ : ℂ) + (θ : ℂ) * Complex.I
    have hPL := PhragmenLindelof.horizontal_strip (z := w) hH_diff.diffContOnCl hB hle_a hle_b
      (by simp [w, hθ_lo]) (by simp [w, hθ_hi])
    have hexp_w : Complex.exp w = (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [w, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
    have hw_re : Real.exp w.re = ρ := by simp [w, Real.exp_log hρ_pos]
    have hw_im : w.im = θ := by simp [w]
    simp only [H, norm_mul, Complex.norm_exp] at hPL
    rw [hre_formula w, hexp_w, hw_re, hw_im] at hPL
    have hmul := mul_le_mul_of_nonneg_right hPL (Real.exp_pos (ρ * (x₀ * Real.cos θ + y₀ * Real.sin θ))).le
    rw [mul_assoc, ← Real.exp_add] at hmul
    have hzero : -ρ * (x₀ * Real.cos θ + y₀ * Real.sin θ) + ρ * (x₀ * Real.cos θ + y₀ * Real.sin θ) = 0 := by
      ring
    rwa [hzero, Real.exp_zero, mul_one] at hmul

private lemma gFun_outer_bound {a : ℕ → ℝ} {r C_a β₁ C₁ r₁ η ρ_cut : ℝ}
    (hr1 : r < r₁) (hr₁_lt : r₁ < 1) (hr₁_pos : 0 < r₁)
    (hCa : 0 < C_a) (hβ₁ : 0 < β₁) (hC₁ : 0 < C₁) (hη_pos : 0 < η)
    (hρ_gt : r₁ < ρ_cut) (hgap_cut : η ≤ (ρ_cut - r₁) ^ 2)
    (ha_abs : ∀ k, |a k| ≤ C_a * r ^ k) (hc_le : ∀ n, |cSeq a n| ≤ C₁ * β₁ ^ n)
    (hy₀_sq_ge : η ≤ β₁ ^ 2 - ((r₁ ^ 2 - 1 - β₁ ^ 2) / 2) ^ 2) :
    ∀ (t u θ : ℝ), 0 < t → 0 ≤ u → 0 ≤ θ → θ ≤ 2 * π →
      ρ_cut ≤ ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ →
      ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2) ≤
        max C_a C₁ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by
  obtain ⟨x₀, hx₀_eq⟩ : ∃ x₀ : ℝ, x₀ = (r₁ ^ 2 - 1 - β₁ ^ 2) / 2 := ⟨_, rfl⟩
  rw [← hx₀_eq] at hy₀_sq_ge
  obtain ⟨y₀, hy₀_eq⟩ : ∃ y₀ : ℝ, y₀ = Real.sqrt (β₁ ^ 2 - x₀ ^ 2) := ⟨_, rfl⟩
  have hy₀_sq : y₀ ^ 2 = β₁ ^ 2 - x₀ ^ 2 := by rw [hy₀_eq, Real.sq_sqrt (by linarith)]
  have hy₀_pos : 0 < y₀ := by rw [hy₀_eq]; exact Real.sqrt_pos.2 (by linarith)
  have hxy_β₁ : x₀ ^ 2 + y₀ ^ 2 = β₁ ^ 2 := by linarith
  have hxy_r₁ : (x₀ + 1) ^ 2 + y₀ ^ 2 = r₁ ^ 2 := by nlinarith [hx₀_eq, hxy_β₁]
  let w₁ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
  let w₂ : ℂ := ((x₀ + 1 : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I
  have hw₁_norm : ‖w₁‖ = β₁ := by
    have hsq : ‖w₁‖ ^ 2 = β₁ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w₁]; linarith
    nlinarith [norm_nonneg w₁]
  have hw₂_norm : ‖w₂‖ = r₁ := by
    have hsq : ‖w₂‖ ^ 2 = r₁ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [w₂]; linarith
    nlinarith [norm_nonneg w₂]
  obtain ⟨α₁, hα₁_eq⟩ : ∃ α₁ : ℝ, α₁ = Complex.arg w₁ := ⟨_, rfl⟩
  obtain ⟨α₂, hα₂_eq⟩ : ∃ α₂ : ℝ, α₂ = Complex.arg w₂ := ⟨_, rfl⟩
  have hcos_α₁ : Real.cos α₁ = x₀ / β₁ := by
    rw [hα₁_eq, Complex.cos_arg (by intro h; rw [h, norm_zero] at hw₁_norm; linarith), hw₁_norm]
    simp [w₁]
  have hsin_α₁ : Real.sin α₁ = y₀ / β₁ := by
    rw [hα₁_eq, Complex.sin_arg, hw₁_norm]; simp [w₁]
  have hcos_α₂ : Real.cos α₂ = (x₀ + 1) / r₁ := by
    rw [hα₂_eq, Complex.cos_arg (by intro h; rw [h, norm_zero] at hw₂_norm; linarith), hw₂_norm]
    simp [w₂]
  have hsin_α₂ : Real.sin α₂ = y₀ / r₁ := by
    rw [hα₂_eq, Complex.sin_arg, hw₂_norm]; simp [w₂]
  have hα₁_pos : 0 < α₁ := by rw [hα₁_eq]; exact arg_pos_of_im_pos (by simp [w₁, hy₀_pos])
  have hα₁_lt : α₁ < π := by
    have hle : α₁ ≤ π := by rw [hα₁_eq]; exact Complex.arg_le_pi w₁
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsin0 : Real.sin α₁ = 0 := by rw [heq, Real.sin_pi]
    rw [hsin_α₁] at hsin0
    exact (div_pos hy₀_pos hβ₁).ne' hsin0
  have hα₂_pos : 0 < α₂ := by rw [hα₂_eq]; exact arg_pos_of_im_pos (by simp [w₂, hy₀_pos])
  have hα₂_lt : α₂ < π := by
    have hle : α₂ ≤ π := by rw [hα₂_eq]; exact Complex.arg_le_pi w₂
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsin0 : Real.sin α₂ = 0 := by rw [heq, Real.sin_pi]
    rw [hsin_α₂] at hsin0
    exact (div_pos hy₀_pos hr₁_pos).ne' hsin0
  have hsin_diff : Real.sin (α₁ - α₂) = y₀ / (β₁ * r₁) := by
    rw [Real.sin_sub, hsin_α₁, hcos_α₂, hcos_α₁, hsin_α₂]
    field_simp [hβ₁.ne', hr₁_pos.ne']
    ring
  have hα₂_lt_α₁ : α₂ < α₁ := by
    by_contra hle
    have hsin_nonpos : Real.sin (α₁ - α₂) ≤ 0 := by
      have h1 := Real.sin_nonneg_of_mem_Icc (x := α₂ - α₁) ⟨by linarith, by linarith⟩
      rw [show α₁ - α₂ = -(α₂ - α₁) by ring, Real.sin_neg]
      linarith
    rw [hsin_diff] at hsin_nonpos
    linarith [div_pos hy₀_pos (mul_pos hβ₁ hr₁_pos)]
  have hdiff_lt_pi : α₁ - α₂ < π := by linarith
  have hbound_upper : ∀ (t u θ : ℝ), 0 < t → 0 ≤ u → 0 ≤ θ → θ ≤ π →
      ρ_cut ≤ ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ →
      ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2) ≤
        max C_a C₁ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by
    intro t u θ ht hu hθ0 hθπ hfar
    by_cases hθ1 : θ ≤ α₂
    · have hg := norm_gFun_le_exp_re ha_abs
        (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hnorm_z : ‖((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t * u := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.le hu),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre_z : (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = t * u * Real.cos θ := by
        rw [Complex.exp_mul_I]
        simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
      rw [hnorm_z, hre_z] at hg
      have hcos_ge : Real.cos α₂ ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθπ⟩ ⟨hα₂_pos.le, hα₂_lt.le⟩ hθ1
      have hcos_diff_eq : r₁ - Real.cos α₂ = β₁ * Real.cos (α₁ - α₂) := by
        rw [Real.cos_sub, hcos_α₁, hcos_α₂, hsin_α₁, hsin_α₂]
        field_simp [hβ₁.ne', hr₁_pos.ne']
        linarith [hxy_r₁]
      have hquad : 2 * (r - Real.cos θ) * u - u ^ 2 ≤ β₁ ^ 2 - η := by
        have hrc : r - Real.cos θ ≤ β₁ * Real.cos (α₁ - α₂) := by linarith
        by_cases hc : β₁ * Real.cos (α₁ - α₂) ≤ 0
        · have h1 : 2 * (r - Real.cos θ) * u - u ^ 2 ≤ 0 := by nlinarith only [hu, hrc, hc]
          have h2 : η ≤ β₁ ^ 2 := by nlinarith only [hy₀_sq_ge, sq_nonneg x₀]
          linarith
        · push Not at hc
          have hcsq : (β₁ * Real.cos (α₁ - α₂)) ^ 2 = β₁ ^ 2 - (y₀ / r₁) ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq (α₁ - α₂)
            rw [hsin_diff] at hsc
            have h1 : β₁ ^ 2 * (y₀ / (β₁ * r₁)) ^ 2 = (y₀ / r₁) ^ 2 := by
              field_simp [hβ₁.ne', hr₁_pos.ne']
            nlinarith only [hsc, h1]
          have hy_ge : η ≤ (y₀ / r₁) ^ 2 := by
            have : y₀ ^ 2 ≤ (y₀ / r₁) ^ 2 := by
              rw [div_pow, le_div_iff₀ (sq_pos_of_pos hr₁_pos)]
              have hr₁_sq : r₁ ^ 2 ≤ 1 := by nlinarith only [hr₁_lt, hr₁_pos]
              nlinarith only [sq_nonneg y₀, hr₁_sq]
            linarith [hy₀_sq_ge, hy₀_sq]
          have hsq : 2 * (r - Real.cos θ) * u - u ^ 2 ≤ (β₁ * Real.cos (α₁ - α₂)) ^ 2 := by
            nlinarith only [hu, hrc, sq_nonneg (u - β₁ * Real.cos (α₁ - α₂))]
          linarith
      have hC_le : C_a ≤ max C_a C₁ := le_max_left _ _
      calc ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)
          ≤ (C_a * Real.exp (-(t * u * Real.cos θ) + r * (t * u))) ^ 2 * Real.exp (-t * u ^ 2) := by gcongr
        _ = C_a ^ 2 * Real.exp (t * (2 * (r - Real.cos θ) * u - u ^ 2)) := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ max C_a C₁ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by gcongr
    · by_cases hθ2 : θ ≤ α₁
      · have hg := gFun_sector_PL hr1 hCa hβ₁ hC₁ hr₁_pos ha_abs hc_le hxy_β₁ hxy_r₁
          hcos_α₁ hsin_α₁ hcos_α₂ hsin_α₂ hα₂_lt_α₁ hdiff_lt_pi
          (mul_nonneg ht.le hu) (le_of_not_ge hθ1) hθ2
        let ζ : ℂ := (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hdist : ρ_cut - r₁ ≤ ‖ζ - w₁‖ := by
          have htri : ‖ζ + 1‖ - ‖w₁ + 1‖ ≤ ‖ζ - w₁‖ := by
            have := norm_sub_norm_le (ζ + 1) (w₁ + 1)
            simpa [add_sub_add_right_eq_sub] using this
          have hw1_add : ‖w₁ + 1‖ = r₁ := by
            have : w₁ + 1 = w₂ := by simp only [w₁, w₂]; push_cast; ring
            rw [this, hw₂_norm]
          linarith
        have hnorm_diff_sq : ‖ζ - w₁‖ ^ 2 = u ^ 2 - 2 * u * (x₀ * Real.cos θ + y₀ * Real.sin θ) + β₁ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hζ_re : ζ.re = u * Real.cos θ := by
            simp [ζ, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
          have hζ_im : ζ.im = u * Real.sin θ := by
            simp [ζ, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
          simp only [Complex.sub_re, Complex.sub_im, hζ_re, hζ_im, w₁, Complex.add_re,
            Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          have hsc := Real.sin_sq_add_cos_sq θ
          nlinarith only [hsc, hxy_β₁]
        have hquad : 2 * u * (x₀ * Real.cos θ + y₀ * Real.sin θ) - u ^ 2 ≤ β₁ ^ 2 - η := by
          have hsq : (ρ_cut - r₁) ^ 2 ≤ ‖ζ - w₁‖ ^ 2 := by nlinarith only [hdist, hρ_gt]
          linarith [hgap_cut]
        calc ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)
            ≤ (max C_a C₁ * Real.exp (t * u * (x₀ * Real.cos θ + y₀ * Real.sin θ))) ^ 2 * Real.exp (-t * u ^ 2) := by
              gcongr
          _ = max C_a C₁ ^ 2 * Real.exp (t * (2 * u * (x₀ * Real.cos θ + y₀ * Real.sin θ) - u ^ 2)) := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ max C_a C₁ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by gcongr
      · have hg := norm_gFun_le_exp hc_le
          (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        have hnorm_z : ‖((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t * u := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.le hu),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_z] at hg
        have hcos_le : Real.cos θ ≤ Real.cos α₁ :=
          Real.strictAntiOn_cos.antitoneOn ⟨hα₁_pos.le, hα₁_lt.le⟩ ⟨hθ0, hθπ⟩ (le_of_not_ge hθ2)
        let ζ : ℂ := (u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        let ξ : ℂ := (β₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
        have hξ_add : ‖ξ + 1‖ ≤ r₁ := by
          have hsq : ‖ξ + 1‖ ^ 2 ≤ r₁ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            have hξ_re : ξ.re = β₁ * Real.cos θ := by
              simp [ξ, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
            have hξ_im : ξ.im = β₁ * Real.sin θ := by
              simp [ξ, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
            simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, hξ_re, hξ_im,
              add_zero]
            have hsc := Real.sin_sq_add_cos_sq θ
            have h2 : β₁ * Real.cos α₁ = x₀ := by rw [hcos_α₁]; field_simp [hβ₁.ne']
            nlinarith only [hsc, hcos_le, hβ₁, h2, hxy_r₁, hxy_β₁]
          nlinarith only [hsq, hr₁_pos, norm_nonneg (ξ + 1)]
        have hdist : ρ_cut - r₁ ≤ |u - β₁| := by
          have htri : ‖ζ + 1‖ - ‖ξ + 1‖ ≤ ‖ζ - ξ‖ := by
            have := norm_sub_norm_le (ζ + 1) (ξ + 1)
            simpa [add_sub_add_right_eq_sub] using this
          have hdiff : ‖ζ - ξ‖ = |u - β₁| := by
            have : ζ - ξ = ((u - β₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
              simp only [ζ, ξ]; push_cast; ring
            rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith
        have hquad : 2 * β₁ * u - u ^ 2 ≤ β₁ ^ 2 - η := by
          have hsq : (ρ_cut - r₁) ^ 2 ≤ (u - β₁) ^ 2 := by
            rw [← sq_abs (u - β₁)]; nlinarith only [hdist, hρ_gt]
          linarith [hgap_cut]
        have hC_le : C₁ ≤ max C_a C₁ := le_max_right _ _
        calc ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)
            ≤ (C₁ * Real.exp (β₁ * (t * u))) ^ 2 * Real.exp (-t * u ^ 2) := by gcongr
          _ = C₁ ^ 2 * Real.exp (t * (2 * β₁ * u - u ^ 2)) := by
              rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ max C_a C₁ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by gcongr
  intro t u θ ht hu hθ0 hθ2π hfar
  by_cases hθπ : θ ≤ π
  · exact hbound_upper t u θ ht hu hθ0 hθπ hfar
  · obtain ⟨θ', hθ'_eq⟩ : ∃ θ' : ℝ, θ' = 2 * π - θ := ⟨_, rfl⟩
    have hθ'0 : 0 ≤ θ' := by linarith
    have hθ'π : θ' ≤ π := by linarith
    have hconj_exp : Complex.exp ((θ' : ℂ) * Complex.I) =
        starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, hθ'_eq]
      rw [show ((2 * π - θ : ℝ) : ℂ) * Complex.I = (2 * ↑π * Complex.I) + ((θ : ℂ) * (-Complex.I)) by
        push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
    have hfar' : ρ_cut ≤ ‖(u : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) + 1‖ := by
      have : (u : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) + 1 =
          starRingEnd ℂ ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1) := by
        simp [hconj_exp]
      rw [this, RCLike.norm_conj]
      exact hfar
    have hgeq : ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ =
        ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I))‖ := by
      have : ((t * u : ℝ) : ℂ) * Complex.exp ((θ' : ℂ) * Complex.I) =
          starRingEnd ℂ (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        simp [hconj_exp]
      rw [this, gFun_conj, RCLike.norm_conj]
    rw [hgeq]
    exact hbound_upper t u θ' ht hu hθ'0 hθ'π hfar'

private noncomputable def radialIntegrand (a : ℕ → ℝ) (δ₀ t u : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
    ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
      (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
      (2 * t * u * Real.exp (-t * u ^ 2))

private lemma radial_integral_lower_bound {a : ℕ → ℝ} {β₁ C₁ δ₀ t : ℝ}
    (hβ₁ : 0 < β₁) (hC₁ : 0 < C₁) (ht : 0 < t)
    (hc_le : ∀ n, |cSeq a n| ≤ C₁ * β₁ ^ n)
    (hsq_ge : ∀ n : ℕ, cSeq a n ^ 2 ≤ dSeq a n ^ 2) :
    MeasureTheory.IntegrableOn (radialIntegrand a δ₀ t) (Set.Ioi 0) ∧
    δ₀ * (∑' n : ℕ, cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n) ≤
      ∫ u in Set.Ioi (0 : ℝ), radialIntegrand a δ₀ t u := by
  have hs_g : Summable fun n : ℕ => cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (β₁ ^ 2 * t)).mul_left (C₁ ^ 2))
    have hc2 : cSeq a n ^ 2 ≤ (C₁ * β₁ ^ n) ^ 2 := by
      rw [← sq_abs (cSeq a n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_le n) 2
    calc cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n
        ≤ (C₁ * β₁ ^ n) ^ 2 / (n.factorial : ℝ) * t ^ n := by gcongr
      _ = C₁ ^ 2 * ((β₁ ^ 2 * t) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]; ring
  have hs_csucc : Summable fun n : ℕ => cSeq a (n + 1) ^ 2 / (n.factorial : ℝ) * t ^ n := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (β₁ ^ 2 * t)).mul_left (C₁ ^ 2 * β₁ ^ 2))
    have hc2 : cSeq a (n + 1) ^ 2 ≤ (C₁ * β₁ ^ (n + 1)) ^ 2 := by
      rw [← sq_abs (cSeq a (n + 1))]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_le (n + 1)) 2
    calc cSeq a (n + 1) ^ 2 / (n.factorial : ℝ) * t ^ n
        ≤ (C₁ * β₁ ^ (n + 1)) ^ 2 / (n.factorial : ℝ) * t ^ n := by gcongr
      _ = C₁ ^ 2 * β₁ ^ 2 * ((β₁ ^ 2 * t) ^ n / (n.factorial : ℝ)) := by
          rw [pow_succ β₁ n, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]; ring
  have hs_g_shift : Summable fun n : ℕ => ((n + 1 : ℝ) * cSeq a n ^ 2 / (n.factorial : ℝ)) * (t ^ n / t) := by
    have h1 : Summable fun n : ℕ => ((n : ℝ) * cSeq a n ^ 2 / (n.factorial : ℝ)) * (t ^ n / t) := by
      rw [← summable_nat_add_iff 1]
      refine hs_csucc.congr fun n => ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ t n]
      field_simp [ht.ne', (Nat.cast_pos.2 (Nat.factorial_pos n)).ne']
    refine (h1.add (hs_g.div_const t)).congr fun n => by ring
  have hs_cross : Summable fun n : ℕ => (2 * cSeq a n * cSeq a (n + 1) / (n.factorial : ℝ)) * t ^ n := by
    refine Summable.of_norm_bounded (g := fun n =>
      2 * C₁ ^ 2 * β₁ * ((β₁ ^ 2 * t) ^ n / (n.factorial : ℝ)))
      ((Real.summable_pow_div_factorial (β₁ ^ 2 * t)).mul_left (2 * C₁ ^ 2 * β₁)) fun n => ?_
    simp only [Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
      abs_of_nonneg (pow_nonneg ht.le n)]
    calc 2 * |cSeq a n| * |cSeq a (n + 1)| / (n.factorial : ℝ) * t ^ n
        ≤ 2 * (C₁ * β₁ ^ n) * (C₁ * β₁ ^ (n + 1)) / (n.factorial : ℝ) * t ^ n := by
          gcongr
          · exact hc_le n
          · exact hc_le (n + 1)
      _ = 2 * C₁ ^ 2 * β₁ * ((β₁ ^ 2 * t) ^ n / (n.factorial : ℝ)) := by
          rw [pow_succ, mul_pow, ← pow_mul, mul_comm 2 n]; ring
  let I0 : ℝ → ℝ := fun u =>
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
      ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
  let I1 : ℝ → ℝ := fun u =>
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
      ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * Real.cos θ)
  let W : ℝ → ℝ := fun u => 2 * t * u * Real.exp (-t * u ^ 2)
  have hI0_eq : ∀ u : ℝ, 0 ≤ u →
      I0 u = ∑' n : ℕ, (cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2) * (t * u) ^ (2 * n) := fun u hu =>
    parseval_gFun_I0 hc_le (t * u) (mul_nonneg ht.le hu)
  have hI1_eq : ∀ u : ℝ, 0 ≤ u →
      I1 u = ∑' n : ℕ, (2 * cSeq a n * cSeq a (n + 1) /
        ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) * (t * u) ^ (2 * n + 1) := fun u hu =>
    parseval_gFun_I1 hβ₁.le hC₁.le hc_le (t * u) (mul_nonneg ht.le hu)
  have hdom_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => (4 * C₁ ^ 2 * Real.exp (2 * t * β₁ ^ 2)) *
        ((1 + u ^ 2) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)))) (Set.Ioi 0) := by
    have h0 := (integrable_and_integral_pow_mul_gaussian (t / 2) (half_pos ht) 0).1
    have h1 := (integrable_and_integral_pow_mul_gaussian (t / 2) (half_pos ht) 1).1
    have hsum : MeasureTheory.IntegrableOn
        (fun u : ℝ => (1 + u ^ 2) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2))) (Set.Ioi 0) := by
      refine (h0.add h1).congr_fun (fun u _ => ?_) measurableSet_Ioi
      dsimp only [Pi.add_apply]
      simp only [mul_zero, pow_zero, one_mul, mul_one]
      ring
    exact hsum.const_mul _
  have hI0_bd : ∀ u : ℝ, 0 ≤ u → |I0 u| ≤ C₁ ^ 2 * Real.exp (2 * β₁ * t * u) := by
    intro u hu
    have hcont : Continuous (gFun a) := (differentiable_gFun hβ₁.le hC₁.le hc_le).continuous
    have hint_θ : IntervalIntegrable (fun θ : ℝ =>
        ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
        MeasureTheory.volume 0 (2 * π) := Continuous.intervalIntegrable (by fun_prop) _ _
    have hnonneg : 0 ≤ I0 u := by
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg hnonneg]
    have hle : ∫ θ in (0 : ℝ)..(2 * π),
        ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤
        ∫ _ in (0 : ℝ)..(2 * π), C₁ ^ 2 * Real.exp (2 * β₁ * t * u) := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_θ intervalIntegrable_const fun θ _ => ?_
      have hg := norm_gFun_le_exp hc_le (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hnz : ‖((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t * u := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.le hu),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnz] at hg
      calc ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
          ≤ (C₁ * Real.exp (β₁ * (t * u))) ^ 2 := by gcongr
        _ = C₁ ^ 2 * Real.exp (2 * β₁ * t * u) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    calc I0 u ≤ (1 / (2 * π)) * ((2 * π) * (C₁ ^ 2 * Real.exp (2 * β₁ * t * u))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C₁ ^ 2 * Real.exp (2 * β₁ * t * u) := by
          rw [← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul]
  have hI1_bd : ∀ u : ℝ, 0 ≤ u → |I1 u| ≤ 2 * C₁ ^ 2 * Real.exp (2 * β₁ * t * u) := by
    intro u hu
    have hcont : Continuous (gFun a) := (differentiable_gFun hβ₁.le hC₁.le hc_le).continuous
    have hint_θ : IntervalIntegrable (fun θ : ℝ =>
        ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * Real.cos θ))
        MeasureTheory.volume 0 (2 * π) := Continuous.intervalIntegrable (by fun_prop) _ _
    have hnorm_le : ‖∫ θ in (0 : ℝ)..(2 * π),
        ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * Real.cos θ)‖ ≤
        (2 * C₁ ^ 2 * Real.exp (2 * β₁ * t * u)) * |2 * π - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
      have hg := norm_gFun_le_exp hc_le (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hnz : ‖((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t * u := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.le hu),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnz] at hg
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hcos : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      calc ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * |Real.cos θ|)
          ≤ (C₁ * Real.exp (β₁ * (t * u))) ^ 2 * (2 * 1) := by gcongr
        _ = 2 * C₁ ^ 2 * Real.exp (2 * β₁ * t * u) := by
            rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [sub_zero, abs_of_pos Real.two_pi_pos] at hnorm_le
    simp only [I1, abs_mul, abs_of_pos (div_pos zero_lt_one Real.two_pi_pos)]
    rw [← Real.norm_eq_abs]
    calc (1 / (2 * π)) * ‖∫ θ in (0 : ℝ)..(2 * π),
            ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * Real.cos θ)‖
        ≤ (1 / (2 * π)) * (2 * C₁ ^ 2 * Real.exp (2 * β₁ * t * u) * (2 * π)) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = 2 * C₁ ^ 2 * Real.exp (2 * β₁ * t * u) := by
          rw [mul_comm _ (2 * π), ← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul]
  have hexp_dom : ∀ u : ℝ,
      Real.exp (2 * β₁ * t * u) * Real.exp (-t * u ^ 2) ≤
        Real.exp (2 * t * β₁ ^ 2) * Real.exp (-(t / 2) * u ^ 2) := by
    intro u
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith only [ht, sq_nonneg (u - 2 * β₁)]
  have hint_I0 :
      MeasureTheory.IntegrableOn (fun u => I0 u * W u) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), I0 u * W u =
        ∑' n : ℕ, cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n := by
    let F : ℕ → ℝ → ℝ := fun n u =>
      (cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2) * t ^ (2 * n) * (u ^ (2 * n) * W u)
    have hF_int : ∀ n, MeasureTheory.IntegrableOn (F n) (Set.Ioi 0) := fun n =>
      (integrable_and_integral_pow_mul_gaussian t ht n).1.const_mul _
    have hF_val : ∀ n, ∫ u in Set.Ioi (0 : ℝ), F n u =
        cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n := by
      intro n
      simp only [F]
      rw [MeasureTheory.integral_const_mul, (integrable_and_integral_pow_mul_gaussian t ht n).2]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      have ht2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, pow_add]
      rw [ht2n]
      field_simp [hfac, ht.ne']
    have hF_norm_sum : Summable fun n => ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖ := by
      refine hs_g.congr fun n => ?_
      rw [← hF_val n]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := hu
      exact (Real.norm_of_nonneg (by simp only [F, W]; positivity)).symm
    have heq_ae : Set.EqOn (fun u => I0 u * W u) (fun u => ∑' n, F n u) (Set.Ioi 0) := by
      intro u hu
      dsimp only
      rw [hI0_eq u (le_of_lt hu), ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      simp only [F, mul_pow]; ring
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun u => I0 u * W u)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
      have hF_sum_pt : ∀ u ∈ Set.Ioi (0 : ℝ), Summable fun n => F n u := by
        intro u hu
        have hu0 : 0 < u := hu
        refine Summable.of_nonneg_of_le (fun _ => by simp only [F, W]; positivity) (fun n => ?_)
          ((Real.summable_pow_div_factorial ((β₁ * (t * u)) ^ 2)).mul_left (C₁ ^ 2 * W u))
        simp only [F]
        have hc2 : cSeq a n ^ 2 ≤ (C₁ * β₁ ^ n) ^ 2 := by
          rw [← sq_abs (cSeq a n)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_le n) 2
        have hfac_le : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
          nlinarith only [this]
        have hdiv : cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2 ≤ (C₁ * β₁ ^ n) ^ 2 / (n.factorial : ℝ) :=
          div_le_div₀ (by positivity) hc2 (Nat.cast_pos.2 (Nat.factorial_pos n)) hfac_le
        calc cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2 * t ^ (2 * n) * (u ^ (2 * n) * W u)
            ≤ (C₁ * β₁ ^ n) ^ 2 / (n.factorial : ℝ) * t ^ (2 * n) * (u ^ (2 * n) * W u) := by
              have : 0 ≤ W u := by simp only [W]; positivity
              gcongr
          _ = C₁ ^ 2 * W u * (((β₁ * (t * u)) ^ 2) ^ n / (n.factorial : ℝ)) := by
              rw [mul_pow, ← pow_mul, mul_comm 2 n, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul,
                ← pow_mul, ← pow_mul, mul_comm n 2]
              ring
      have hm_tsum : MeasureTheory.AEStronglyMeasurable (fun u => ∑' n, F n u)
          (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
        refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
          (f := fun N u => ∑ n ∈ Finset.range N, F n u)
          (fun N => Continuous.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        exact (hF_sum_pt u hu).hasSum.tendsto_sum_nat
      exact hm_tsum.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (heq_ae hu).symm)
    have hI0_int : MeasureTheory.IntegrableOn (fun u => I0 u * W u) (Set.Ioi 0) := by
      refine hdom_int.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hW0 : 0 ≤ W u := by simp only [W]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW0]
      have hb := hI0_bd u hu0.le
      have he := hexp_dom u
      have hu1 : (1 : ℝ) ≤ 1 + u ^ 2 := by nlinarith only [sq_nonneg u]
      calc |I0 u| * W u ≤ (C₁ ^ 2 * Real.exp (2 * β₁ * t * u)) * (2 * t * u * Real.exp (-t * u ^ 2)) := by
            simp only [W]; gcongr
        _ = 2 * C₁ ^ 2 * (Real.exp (2 * β₁ * t * u) * Real.exp (-t * u ^ 2)) * (2 * (t / 2) * u) := by ring
        _ ≤ 2 * C₁ ^ 2 * (Real.exp (2 * t * β₁ ^ 2) * Real.exp (-(t / 2) * u ^ 2)) * (2 * (t / 2) * u) := by gcongr
        _ ≤ (4 * C₁ ^ 2 * Real.exp (2 * t * β₁ ^ 2)) * ((1 + u ^ 2) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2))) := by
            have : 0 ≤ C₁ ^ 2 * Real.exp (2 * t * β₁ ^ 2) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by positivity
            nlinarith only [hu1, this]
    refine ⟨hI0_int, ?_⟩
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_ae,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    exact tsum_congr hF_val
  have hint_u2I0 :
      MeasureTheory.IntegrableOn (fun u => u ^ 2 * I0 u * W u) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), u ^ 2 * I0 u * W u =
        ∑' n : ℕ, ((n + 1 : ℝ) * cSeq a n ^ 2 / (n.factorial : ℝ)) * (t ^ n / t) := by
    let F : ℕ → ℝ → ℝ := fun n u =>
      (cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2) * t ^ (2 * n) * (u ^ (2 * (n + 1)) * W u)
    have hF_int : ∀ n, MeasureTheory.IntegrableOn (F n) (Set.Ioi 0) := fun n =>
      (integrable_and_integral_pow_mul_gaussian t ht (n + 1)).1.const_mul _
    have hF_val : ∀ n, ∫ u in Set.Ioi (0 : ℝ), F n u =
        ((n + 1 : ℝ) * cSeq a n ^ 2 / (n.factorial : ℝ)) * (t ^ n / t) := by
      intro n
      simp only [F]
      rw [MeasureTheory.integral_const_mul, (integrable_and_integral_pow_mul_gaussian t ht (n + 1)).2]
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ t n]
      have ht2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, pow_add]
      rw [ht2n]
      field_simp [hfac, ht.ne']
    have hF_norm_sum : Summable fun n => ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖ := by
      refine hs_g_shift.congr fun n => ?_
      rw [← hF_val n]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hu0 : 0 < u := hu
      exact (Real.norm_of_nonneg (by simp only [F, W]; positivity)).symm
    have heq_ae : Set.EqOn (fun u => u ^ 2 * I0 u * W u) (fun u => ∑' n, F n u) (Set.Ioi 0) := by
      intro u hu
      dsimp only
      rw [hI0_eq u (le_of_lt hu), ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      simp only [F, mul_pow]
      have hpow : u ^ 2 * u ^ (2 * n) = u ^ (2 * (n + 1)) := by
        rw [← pow_add]; congr 1; omega
      calc u ^ 2 * (cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2 * (t ^ (2 * n) * u ^ (2 * n))) * W u
          = cSeq a n ^ 2 / (n.factorial : ℝ) ^ 2 * t ^ (2 * n) * (u ^ 2 * u ^ (2 * n) * W u) := by ring
        _ = _ := by rw [hpow]
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun u => u ^ 2 * I0 u * W u)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
      have h1 : MeasureTheory.AEStronglyMeasurable (fun u => u ^ 2 * (I0 u * W u))
          (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
        (Continuous.aestronglyMeasurable (by fun_prop)).mul hint_I0.1.aestronglyMeasurable
      exact h1.congr (Filter.Eventually.of_forall fun u => by ring)
    have hu2I0_int : MeasureTheory.IntegrableOn (fun u => u ^ 2 * I0 u * W u) (Set.Ioi 0) := by
      refine hdom_int.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hW0 : 0 ≤ W u := by simp only [W]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg u),
        abs_of_nonneg hW0]
      have hb := hI0_bd u hu0.le
      have he := hexp_dom u
      have hu2 : u ^ 2 ≤ 1 + u ^ 2 := by linarith
      calc u ^ 2 * |I0 u| * W u ≤ u ^ 2 * (C₁ ^ 2 * Real.exp (2 * β₁ * t * u)) * (2 * t * u * Real.exp (-t * u ^ 2)) := by
            simp only [W]; gcongr
        _ = 2 * C₁ ^ 2 * u ^ 2 * (Real.exp (2 * β₁ * t * u) * Real.exp (-t * u ^ 2)) * (2 * (t / 2) * u) := by ring
        _ ≤ 2 * C₁ ^ 2 * u ^ 2 * (Real.exp (2 * t * β₁ ^ 2) * Real.exp (-(t / 2) * u ^ 2)) * (2 * (t / 2) * u) := by gcongr
        _ ≤ (4 * C₁ ^ 2 * Real.exp (2 * t * β₁ ^ 2)) * ((1 + u ^ 2) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2))) := by
            have : 0 ≤ C₁ ^ 2 * Real.exp (2 * t * β₁ ^ 2) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by positivity
            nlinarith only [hu2, this]
    refine ⟨hu2I0_int, ?_⟩
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_ae,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    exact tsum_congr hF_val
  have hint_uI1 :
      MeasureTheory.IntegrableOn (fun u => u * I1 u * W u) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), u * I1 u * W u =
        ∑' n : ℕ, (2 * cSeq a n * cSeq a (n + 1) / (n.factorial : ℝ)) * t ^ n := by
    let F : ℕ → ℝ → ℝ := fun n u =>
      (2 * cSeq a n * cSeq a (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
        t ^ (2 * n + 1) * (u ^ (2 * (n + 1)) * W u)
    have hF_int : ∀ n, MeasureTheory.IntegrableOn (F n) (Set.Ioi 0) := fun n =>
      (integrable_and_integral_pow_mul_gaussian t ht (n + 1)).1.const_mul _
    have hF_val : ∀ n, ∫ u in Set.Ioi (0 : ℝ), F n u =
        (2 * cSeq a n * cSeq a (n + 1) / (n.factorial : ℝ)) * t ^ n := by
      intro n
      simp only [F]
      rw [MeasureTheory.integral_const_mul, (integrable_and_integral_pow_mul_gaussian t ht (n + 1)).2]
      have hf1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      have hf2 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n + 1))
      have ht2n1 : t ^ (2 * n + 1) = t ^ n * t ^ (n + 1) := by rw [← pow_add]; congr 1; omega
      rw [ht2n1]
      field_simp [hf1, hf2, ht.ne']
    have hF_norm_sum : Summable fun n => ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖ := by
      have hval_abs : ∀ n, ∫ u in Set.Ioi (0 : ℝ), ‖F n u‖ =
          (2 * |cSeq a n| * |cSeq a (n + 1)| / (n.factorial : ℝ)) * t ^ n := by
        intro n
        have hnorm_u : Set.EqOn (fun u => ‖F n u‖)
            (fun u => (2 * |cSeq a n| * |cSeq a (n + 1)| / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
              t ^ (2 * n + 1) * (u ^ (2 * (n + 1)) * W u)) (Set.Ioi 0) := by
          intro u hu
          have hu0 : 0 < u := hu
          simp only [F, W, Real.norm_eq_abs, abs_mul, abs_div,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1).factorial),
            abs_of_nonneg ht.le,
            abs_of_nonneg (pow_nonneg ht.le _),
            abs_of_nonneg (pow_nonneg hu0.le _),
            abs_of_nonneg hu0.le,
            abs_of_nonneg (Real.exp_pos _).le]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hnorm_u,
          MeasureTheory.integral_const_mul, (integrable_and_integral_pow_mul_gaussian t ht (n + 1)).2]
        have hf1 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
        have hf2 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n + 1))
        have ht2n1 : t ^ (2 * n + 1) = t ^ n * t ^ (n + 1) := by rw [← pow_add]; congr 1; omega
        rw [ht2n1]
        field_simp [hf1, hf2, ht.ne']
      simp_rw [hval_abs]
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        ((Real.summable_pow_div_factorial (β₁ ^ 2 * t)).mul_left (2 * C₁ ^ 2 * β₁))
      calc 2 * |cSeq a n| * |cSeq a (n + 1)| / (n.factorial : ℝ) * t ^ n
          ≤ 2 * (C₁ * β₁ ^ n) * (C₁ * β₁ ^ (n + 1)) / (n.factorial : ℝ) * t ^ n := by
            gcongr
            · exact hc_le n
            · exact hc_le (n + 1)
        _ = 2 * C₁ ^ 2 * β₁ * ((β₁ ^ 2 * t) ^ n / (n.factorial : ℝ)) := by
            rw [pow_succ, mul_pow, ← pow_mul, mul_comm 2 n]; ring
    have heq_ae : Set.EqOn (fun u => u * I1 u * W u) (fun u => ∑' n, F n u) (Set.Ioi 0) := by
      intro u hu
      dsimp only
      rw [hI1_eq u (le_of_lt hu), ← tsum_mul_left, ← tsum_mul_right]
      refine tsum_congr fun n => ?_
      simp only [F, mul_pow]
      have hpow : u * u ^ (2 * n + 1) = u ^ (2 * (n + 1)) := by
        rw [← pow_succ', show 2 * n + 1 + 1 = 2 * (n + 1) by omega]
      calc u * (2 * cSeq a n * cSeq a (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            (t ^ (2 * n + 1) * u ^ (2 * n + 1))) * W u
          = 2 * cSeq a n * cSeq a (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
            t ^ (2 * n + 1) * (u * u ^ (2 * n + 1) * W u) := by ring
        _ = _ := by rw [hpow]
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun u => u * I1 u * W u)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
      have hF_sum_pt : ∀ u ∈ Set.Ioi (0 : ℝ), Summable fun n => F n u := by
        intro u hu
        have hu0 : 0 < u := hu
        refine Summable.of_norm_bounded (g := fun n =>
          2 * C₁ ^ 2 * β₁ * t * u ^ 2 * W u * (((β₁ * (t * u)) ^ 2) ^ n / (n.factorial : ℝ)))
          ((Real.summable_pow_div_factorial ((β₁ * (t * u)) ^ 2)).mul_left
            (2 * C₁ ^ 2 * β₁ * t * u ^ 2 * W u)) fun n => ?_
        have hW0 : 0 ≤ W u := by simp only [W]; positivity
        simp only [F, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1).factorial),
          abs_of_nonneg (pow_nonneg ht.le _),
          abs_of_nonneg (pow_nonneg hu0.le _),
          abs_of_nonneg hW0]
        have hfac_le : (n.factorial : ℝ) ≤ (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := by
          have : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
          nlinarith only [this, Nat.cast_nonneg (α := ℝ) n.factorial]
        have hnum : 2 * |cSeq a n| * |cSeq a (n + 1)| ≤ 2 * (C₁ * β₁ ^ n) * (C₁ * β₁ ^ (n + 1)) := by
          gcongr
          · exact hc_le n
          · exact hc_le (n + 1)
        have hdiv : 2 * |cSeq a n| * |cSeq a (n + 1)| / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) ≤
            2 * (C₁ * β₁ ^ n) * (C₁ * β₁ ^ (n + 1)) / (n.factorial : ℝ) :=
          div_le_div₀ (by positivity) hnum (Nat.cast_pos.2 (Nat.factorial_pos n)) hfac_le
        calc 2 * |cSeq a n| * |cSeq a (n + 1)| / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ)) *
              t ^ (2 * n + 1) * (u ^ (2 * (n + 1)) * W u)
            ≤ 2 * (C₁ * β₁ ^ n) * (C₁ * β₁ ^ (n + 1)) / (n.factorial : ℝ) *
              t ^ (2 * n + 1) * (u ^ (2 * (n + 1)) * W u) := by gcongr
          _ = 2 * C₁ ^ 2 * β₁ * t * u ^ 2 * W u * (((β₁ * (t * u)) ^ 2) ^ n / (n.factorial : ℝ)) := by
              have hu2n : u ^ (2 * (n + 1)) = u ^ 2 * u ^ (2 * n) := by rw [← pow_add]; congr 1; omega
              have hβ2n : β₁ ^ (2 * n) = β₁ ^ n * β₁ ^ n := by rw [two_mul, pow_add]
              rw [hu2n, pow_succ β₁ n, pow_succ t (2 * n), mul_pow, mul_pow, mul_pow, mul_pow,
                ← pow_mul, ← pow_mul, ← pow_mul, hβ2n]
              ring
      have hm_tsum : MeasureTheory.AEStronglyMeasurable (fun u => ∑' n, F n u)
          (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
        refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
          (f := fun N u => ∑ n ∈ Finset.range N, F n u)
          (fun N => Continuous.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        exact (hF_sum_pt u hu).hasSum.tendsto_sum_nat
      exact hm_tsum.congr (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => (heq_ae hu).symm)
    have huI1_int : MeasureTheory.IntegrableOn (fun u => u * I1 u * W u) (Set.Ioi 0) := by
      refine hdom_int.mono' hmeas ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hW0 : 0 ≤ W u := by simp only [W]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hu0.le,
        abs_of_nonneg hW0]
      have hb := hI1_bd u hu0.le
      have he := hexp_dom u
      have hu1 : u ≤ 1 + u ^ 2 := by nlinarith only [sq_nonneg (u - 1)]
      calc u * |I1 u| * W u ≤ u * (2 * C₁ ^ 2 * Real.exp (2 * β₁ * t * u)) * (2 * t * u * Real.exp (-t * u ^ 2)) := by
            simp only [W]; gcongr
        _ = 4 * C₁ ^ 2 * u * (Real.exp (2 * β₁ * t * u) * Real.exp (-t * u ^ 2)) * (2 * (t / 2) * u) := by ring
        _ ≤ 4 * C₁ ^ 2 * u * (Real.exp (2 * t * β₁ ^ 2) * Real.exp (-(t / 2) * u ^ 2)) * (2 * (t / 2) * u) := by gcongr
        _ ≤ (4 * C₁ ^ 2 * Real.exp (2 * t * β₁ ^ 2)) * ((1 + u ^ 2) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2))) := by
            have : 0 ≤ C₁ ^ 2 * Real.exp (2 * t * β₁ ^ 2) * (2 * (t / 2) * u * Real.exp (-(t / 2) * u ^ 2)) := by positivity
            nlinarith only [hu1, this]
    refine ⟨huI1_int, ?_⟩
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_ae,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum]
    exact tsum_congr hF_val
  let Φ : ℝ → ℝ := fun u =>
    (u ^ 2 * I0 u * W u - (1 / t) * (I0 u * W u)) + u * I1 u * W u + δ₀ * (I0 u * W u)
  have hint_a : MeasureTheory.IntegrableOn (fun u => u ^ 2 * I0 u * W u - (1 / t) * (I0 u * W u)) (Set.Ioi 0) :=
    hint_u2I0.1.sub (hint_I0.1.const_mul (1 / t))
  have hint_b : MeasureTheory.IntegrableOn (fun u => (u ^ 2 * I0 u * W u - (1 / t) * (I0 u * W u)) + u * I1 u * W u) (Set.Ioi 0) :=
    hint_a.add hint_uI1.1
  have hint_c : MeasureTheory.IntegrableOn (fun u => δ₀ * (I0 u * W u)) (Set.Ioi 0) :=
    hint_I0.1.const_mul δ₀
  have hΦ_int : MeasureTheory.IntegrableOn Φ (Set.Ioi 0) := hint_b.add hint_c
  have hΦ_eq_rad : Set.EqOn Φ (radialIntegrand a δ₀ t) (Set.Ioi 0) := by
    intro u _
    have hcont : Continuous (gFun a) := (differentiable_gFun hβ₁.le hC₁.le hc_le).continuous
    have hi0 : IntervalIntegrable (fun θ : ℝ =>
        ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
        MeasureTheory.volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi1 : IntervalIntegrable (fun θ : ℝ =>
        ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * Real.cos θ))
        MeasureTheory.volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hnorm_sq : ∀ θ : ℝ,
        ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 = u ^ 2 + u * (2 * Real.cos θ) := by
      intro θ
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    unfold radialIntegrand
    simp_rw [hnorm_sq]
    have hsplit : (fun θ : ℝ =>
        ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
          (u ^ 2 + u * (2 * Real.cos θ) - 1 / t + δ₀) * W u) =
        fun θ : ℝ =>
          ((u ^ 2 - 1 / t + δ₀) * W u) *
            ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 +
          (u * W u) *
            (‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * (2 * Real.cos θ)) := by
      ext θ; ring
    change Φ u = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
      ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
        (u ^ 2 + u * (2 * Real.cos θ) - 1 / t + δ₀) * W u
    rw [hsplit, intervalIntegral.integral_add (hi0.const_mul _) (hi1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [Φ, I0, I1]
    ring
  have hΦ_val : ∫ u in Set.Ioi (0 : ℝ), Φ u =
      (∑' n : ℕ, (dSeq a n ^ 2 - cSeq a n ^ 2) / (n.factorial : ℝ) * t ^ n) +
      δ₀ * (∑' n : ℕ, cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n) := by
    simp only [Φ]
    rw [MeasureTheory.integral_add hint_b hint_c,
        MeasureTheory.integral_add hint_a hint_uI1.1,
        MeasureTheory.integral_sub hint_u2I0.1 (hint_I0.1.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        hint_u2I0.2, hint_I0.2, hint_uI1.2]
    congr 1
    have hdiff_sum :
        (∑' n : ℕ, ((n + 1 : ℝ) * cSeq a n ^ 2 / (n.factorial : ℝ)) * (t ^ n / t)) -
        (1 / t) * (∑' n : ℕ, cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n) =
        ∑' n : ℕ, cSeq a (n + 1) ^ 2 / (n.factorial : ℝ) * t ^ n := by
      rw [← tsum_mul_left, ← hs_g_shift.tsum_sub (hs_g.mul_left (1 / t))]
      have hstep : (fun n : ℕ =>
          ((n + 1 : ℝ) * cSeq a n ^ 2 / (n.factorial : ℝ)) * (t ^ n / t) -
          (1 / t) * (cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n)) =
          fun n : ℕ => ((n : ℝ) * cSeq a n ^ 2 / (n.factorial : ℝ)) * (t ^ n / t) := by
        ext n; ring
      rw [hstep]
      have hs_sub : Summable fun n : ℕ => ((n : ℝ) * cSeq a n ^ 2 / (n.factorial : ℝ)) * (t ^ n / t) :=
        (hs_g_shift.sub (hs_g.mul_left (1 / t))).congr fun n => by ring
      rw [hs_sub.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
      refine tsum_congr fun n => ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ t n]
      field_simp [ht.ne', (Nat.cast_pos.2 (Nat.factorial_pos n)).ne']
    rw [hdiff_sum, ← hs_csucc.tsum_add hs_cross]
    refine tsum_congr fun n => ?_
    rw [dSeq_eq_cSeq_succ_add]
    ring
  have hnonneg_diff : 0 ≤ ∑' n : ℕ, (dSeq a n ^ 2 - cSeq a n ^ 2) / (n.factorial : ℝ) * t ^ n := by
    refine tsum_nonneg fun n => ?_
    have h1 : 0 ≤ dSeq a n ^ 2 - cSeq a n ^ 2 := sub_nonneg.2 (hsq_ge n)
    positivity
  refine ⟨hΦ_int.congr_fun hΦ_eq_rad measurableSet_Ioi, ?_⟩
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hΦ_eq_rad, hΦ_val]
  linarith

private lemma radial_integral_upper_bound {a : ℕ → ℝ} {β₁ C₁ M₀ η ρ_cut δ₀ Rmax t : ℝ}
    (hβ₁ : 0 < β₁) (hC₁ : 0 < C₁) (hM₀ : 0 < M₀) (hδ₀_eq : δ₀ = 1 - ρ_cut ^ 2)
    (hδ₀_lt : δ₀ < 1) (hRmax_ge4 : 4 ≤ Rmax) (hRmax_ge4β : 4 * β₁ ≤ Rmax)
    (hβ₁_sq_gt_η : 0 < β₁ ^ 2 - η) (ht1 : 1 ≤ t)
    (hc_le : ∀ n, |cSeq a n| ≤ C₁ * β₁ ^ n)
    (hbound_all : ∀ (u θ : ℝ), 0 ≤ u → 0 ≤ θ → θ ≤ 2 * π →
      ρ_cut ≤ ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ →
      ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2) ≤
        M₀ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)))
    (hΦ_int : MeasureTheory.IntegrableOn (radialIntegrand a δ₀ t) (Set.Ioi 0)) :
    ∫ u in Set.Ioi (0 : ℝ), radialIntegrand a δ₀ t u ≤
      (2 * Rmax ^ 2 * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * t + 64 * C₁ ^ 2) *
        Real.exp (t * (β₁ ^ 2 - η)) := by
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hRmax_pos : 0 < Rmax := by linarith
  have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 Rmax ∪ Set.Ioi Rmax := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hu
      by_cases h : u ≤ Rmax
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr (lt_of_not_ge h)
    · rintro (⟨hu, _⟩ | hu)
      · exact hu
      · linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) Rmax) (Set.Ioi Rmax) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    exact not_lt_of_ge hu1.2 hu2
  have hΦ_split : ∫ u in Set.Ioi (0 : ℝ), radialIntegrand a δ₀ t u =
      (∫ u in Set.Ioc (0 : ℝ) Rmax, radialIntegrand a δ₀ t u) +
      (∫ u in Set.Ioi Rmax, radialIntegrand a δ₀ t u) := by
    rw [hsplit_set, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hΦ_int.mono_set (by rw [hsplit_set]; exact Set.subset_union_left))
      (hΦ_int.mono_set (by rw [hsplit_set]; exact Set.subset_union_right))]
  have hcont : Continuous (gFun a) := (differentiable_gFun hβ₁.le hC₁.le hc_le).continuous
  -- Part 1: u ∈ (0, Rmax]
  have hpart1 : ∫ u in Set.Ioc (0 : ℝ) Rmax, radialIntegrand a δ₀ t u ≤
      2 * Rmax ^ 2 * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * t * Real.exp (t * (β₁ ^ 2 - η)) := by
    have hpw : ∀ u ∈ Set.Ioc (0 : ℝ) Rmax,
        radialIntegrand a δ₀ t u ≤
          2 * t * Rmax * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by
      intro u hu
      unfold radialIntegrand
      have hint_θ : IntervalIntegrable (fun θ : ℝ =>
          ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
            (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
            (2 * t * u * Real.exp (-t * u ^ 2)))
          MeasureTheory.volume 0 (2 * π) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hθ_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
          ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
            (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
            (2 * t * u * Real.exp (-t * u ^ 2)) ≤
          2 * t * Rmax * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by
        intro θ hθ
        by_cases hnear : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ≤ ρ_cut
        · have hneg : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀ ≤ 0 := by
            have : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 ≤ ρ_cut ^ 2 := by
              nlinarith [norm_nonneg ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1)]
            have hinv : 0 < 1 / t := div_pos zero_lt_one ht
            linarith [hδ₀_eq]
          have hW0 : 0 ≤ 2 * t * u * Real.exp (-t * u ^ 2) := by have := hu.1; positivity
          exact (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos
              (sq_nonneg ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖) hneg)
            hW0).trans (by positivity)
        · have hfar : ρ_cut ≤ ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ := le_of_not_ge hnear
          have hgb := hbound_all u θ hu.1.le hθ.1 hθ.2 hfar
          have hfac_le : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀ ≤
              (Rmax + 1) ^ 2 + 1 := by
            have htri : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ≤ Rmax + 1 := by
              calc ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖
                  ≤ ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
                _ = u + 1 := by
                    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le,
                      Complex.norm_exp_ofReal_mul_I, mul_one, norm_one]
                _ ≤ Rmax + 1 := by linarith [hu.2]
            have hsq : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 ≤ (Rmax + 1) ^ 2 := by
              nlinarith [norm_nonneg ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1)]
            have hinv : 0 < 1 / t := div_pos zero_lt_one ht
            linarith
          have hrew : ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
              (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
              (2 * t * u * Real.exp (-t * u ^ 2)) =
              (‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)) *
              (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) * (2 * t * u) := by
            ring
          rw [hrew]
          have hu_pos := hu.1
          have h2 : 2 * t * u ≤ 2 * t * Rmax := by nlinarith [hu.2]
          calc (‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)) *
                (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) * (2 * t * u)
              ≤ (‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)) *
                  ((Rmax + 1) ^ 2 + 1) * (2 * t * u) := by gcongr
            _ ≤ (M₀ ^ 2 * Real.exp (t * (β₁ ^ 2 - η))) * ((Rmax + 1) ^ 2 + 1) * (2 * t * Rmax) := by gcongr
            _ = 2 * t * Rmax * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by ring
      have hint_le := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_θ
        intervalIntegrable_const hθ_le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      calc (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
            ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
              (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
              (2 * t * u * Real.exp (-t * u ^ 2))
          ≤ (1 / (2 * π)) * ((2 * π) * (2 * t * Rmax * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 *
              Real.exp (t * (β₁ ^ 2 - η)))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 2 * t * Rmax * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by
            rw [← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul]
    have hint_part1 : MeasureTheory.IntegrableOn (radialIntegrand a δ₀ t) (Set.Ioc 0 Rmax) :=
      hΦ_int.mono_set (by rw [hsplit_set]; exact Set.subset_union_left)
    have hint_const : MeasureTheory.IntegrableOn
        (fun _ : ℝ => 2 * t * Rmax * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)))
        (Set.Ioc 0 Rmax) :=
      MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    have hle := MeasureTheory.setIntegral_mono_on hint_part1 hint_const measurableSet_Ioc hpw
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hle
    have hmeas : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) Rmax) = Rmax := by
      simp [MeasureTheory.Measure.real, Real.volume_Ioc, hRmax_pos.le]
    rw [hmeas] at hle
    calc ∫ u in Set.Ioc (0 : ℝ) Rmax, radialIntegrand a δ₀ t u
        ≤ Rmax * (2 * t * Rmax * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * Real.exp (t * (β₁ ^ 2 - η))) := hle
      _ = 2 * Rmax ^ 2 * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 * t * Real.exp (t * (β₁ ^ 2 - η)) := by ring
  -- Part 2: u > Rmax
  have hpart2 : ∫ u in Set.Ioi Rmax, radialIntegrand a δ₀ t u ≤
      64 * C₁ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by
    have hderiv_dom : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -(64 * C₁ ^ 2 * Real.exp (-(x ^ 2 / 4))))
          (32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 4)) (-(2 * u / 4)) u := by
        have h0 := ((hasDerivAt_pow 2 u).div_const 4).const_mul (-1 : ℝ)
        have hfun : (fun x : ℝ => -(x ^ 2 / 4)) = fun x : ℝ => (-1 : ℝ) * (x ^ 2 / 4) := by
          ext x; ring
        rw [hfun]
        exact h0.congr_deriv (by simp)
      have h2 := (h1.exp).const_mul (-(64 * C₁ ^ 2))
      have hfun2 : (fun x : ℝ => -(64 * C₁ ^ 2 * Real.exp (-(x ^ 2 / 4)))) =
          fun x : ℝ => -(64 * C₁ ^ 2) * Real.exp (-(x ^ 2 / 4)) := by
        ext x; ring
      rw [hfun2]
      exact h2.congr_deriv (by ring)
    have htend_dom : Filter.Tendsto (fun x : ℝ => -(64 * C₁ ^ 2 * Real.exp (-(x ^ 2 / 4))))
        Filter.atTop (𝓝 0) := by
      have h1 := tendsto_pow_mul_exp_neg_sq (1 / 4 : ℝ) (by norm_num) 0
      have h2 : (fun x : ℝ => -(64 * C₁ ^ 2 * Real.exp (-(x ^ 2 / 4)))) =
          fun x : ℝ => -(64 * C₁ ^ 2) * (x ^ 0 * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by
        ext x
        simp only [pow_zero, one_mul]
        have hexp : -(x ^ 2 / 4) = -(1 / 4 : ℝ) * x ^ 2 := by ring
        rw [hexp]
        ring
      rw [h2]
      simpa using h1.const_mul (-(64 * C₁ ^ 2))
    have hdom_int : MeasureTheory.IntegrableOn
        (fun u : ℝ => 32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4))) (Set.Ioi 0) :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv_dom
        (fun u hu => by have : 0 < u := hu; positivity) htend_dom
    have hdom_val : ∫ u in Set.Ioi (0 : ℝ), 32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)) = 64 * C₁ ^ 2 := by
      rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_dom
        (fun u hu => by have : 0 < u := hu; positivity) htend_dom]
      simp
    have hpw : ∀ u ∈ Set.Ioi Rmax,
        radialIntegrand a δ₀ t u ≤ 32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)) := by
      intro u hu
      have hu_gt4 : 4 < u := lt_of_le_of_lt hRmax_ge4 hu
      have hu_gt4β : 4 * β₁ < u := lt_of_le_of_lt hRmax_ge4β hu
      have hu0 : 0 < u := by linarith
      unfold radialIntegrand
      have hint_θ : IntervalIntegrable (fun θ : ℝ =>
          ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
            (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
            (2 * t * u * Real.exp (-t * u ^ 2)))
          MeasureTheory.volume 0 (2 * π) :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hθ_le : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π),
          ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
            (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
            (2 * t * u * Real.exp (-t * u ^ 2)) ≤
          32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)) := by
        intro θ _
        have hg := norm_gFun_le_exp hc_le
          (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
        have hnorm_z : ‖((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t * u := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.le hu0.le),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [hnorm_z] at hg
        have hg2 : ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
            Real.exp (-t * u ^ 2) ≤ C₁ ^ 2 * Real.exp (-(t * u ^ 2 / 2)) := by
          calc ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)
              ≤ (C₁ * Real.exp (β₁ * (t * u))) ^ 2 * Real.exp (-t * u ^ 2) := by gcongr
            _ = C₁ ^ 2 * Real.exp (t * (2 * β₁ * u - u ^ 2)) := by
                rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ C₁ ^ 2 * Real.exp (-(t * u ^ 2 / 2)) := by
                have hquad : 2 * β₁ * u - u ^ 2 ≤ -(u ^ 2 / 2) := by nlinarith only [hu0, hu_gt4β]
                gcongr
                nlinarith only [ht, hquad]
        have hfac : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀ ≤ 2 * u ^ 2 := by
          have htri : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ≤ u + 1 := by
            calc ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖
                ≤ ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ = u + 1 := by
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu0.le,
                    Complex.norm_exp_ofReal_mul_I, mul_one, norm_one]
          have hsq : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 ≤ (u + 1) ^ 2 := by
            nlinarith [norm_nonneg ((u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1)]
          have hinv : 0 < 1 / t := div_pos zero_lt_one ht
          nlinarith
        have hexp_bound : t * u ^ 2 * Real.exp (-(t * u ^ 2 / 4)) ≤ 4 := by
          have h1 : t * u ^ 2 / 4 ≤ Real.exp (t * u ^ 2 / 4) := by
            linarith [Real.add_one_le_exp (t * u ^ 2 / 4)]
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(t * u ^ 2 / 4))).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
          linarith
        have hexp_t : Real.exp (-(t * u ^ 2 / 4)) ≤ Real.exp (-(u ^ 2 / 4)) := by
          apply Real.exp_le_exp.2; nlinarith
        have hrew : ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
            (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
            (2 * t * u * Real.exp (-t * u ^ 2)) =
            (‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)) *
            (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) * (2 * t * u) := by
          ring
        rw [hrew]
        calc (‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 * Real.exp (-t * u ^ 2)) *
              (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) * (2 * t * u)
            ≤ (C₁ ^ 2 * Real.exp (-(t * u ^ 2 / 2))) * (2 * u ^ 2) * (2 * t * u) := by
              by_cases hneg : ‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀ ≤ 0
              · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)
                  (by positivity)).trans (by positivity)
              · push Not at hneg
                gcongr
          _ = 4 * C₁ ^ 2 * u * (t * u ^ 2 * Real.exp (-(t * u ^ 2 / 4))) * Real.exp (-(t * u ^ 2 / 4)) := by
              have hs : Real.exp (-(t * u ^ 2 / 2)) =
                  Real.exp (-(t * u ^ 2 / 4)) * Real.exp (-(t * u ^ 2 / 4)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [hs]; ring
          _ ≤ 4 * C₁ ^ 2 * u * 4 * Real.exp (-(u ^ 2 / 4)) := by gcongr
          _ ≤ 32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)) := by
              have : 0 ≤ C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)) := by positivity
              linarith
      have hint_le := intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_θ
        intervalIntegrable_const hθ_le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
      calc (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π),
            ‖gFun a (((t * u : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 *
              (‖(u : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) + 1‖ ^ 2 - 1 - 1 / t + δ₀) *
              (2 * t * u * Real.exp (-t * u ^ 2))
          ≤ (1 / (2 * π)) * ((2 * π) * (32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)))) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = 32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)) := by
            rw [← mul_assoc, one_div_mul_cancel Real.two_pi_pos.ne', one_mul]
    have hsub : Set.Ioi Rmax ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hRmax_pos.le
    have hint_part2 : MeasureTheory.IntegrableOn (radialIntegrand a δ₀ t) (Set.Ioi Rmax) :=
      hΦ_int.mono_set hsub
    have hdom_part2 : MeasureTheory.IntegrableOn
        (fun u : ℝ => 32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4))) (Set.Ioi Rmax) :=
      hdom_int.mono_set hsub
    have hle1 := MeasureTheory.setIntegral_mono_on hint_part2 hdom_part2 measurableSet_Ioi hpw
    have hle2 : ∫ u in Set.Ioi Rmax, 32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)) ≤
        ∫ u in Set.Ioi (0 : ℝ), 32 * C₁ ^ 2 * u * Real.exp (-(u ^ 2 / 4)) :=
      MeasureTheory.setIntegral_mono_set hdom_int
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
          have hu0 : 0 < u := hu; positivity)
        (Filter.Eventually.of_forall hsub)
    have hexp1 : (1 : ℝ) ≤ Real.exp (t * (β₁ ^ 2 - η)) :=
      Real.one_le_exp (mul_nonneg ht.le hβ₁_sq_gt_η.le)
    calc ∫ u in Set.Ioi Rmax, radialIntegrand a δ₀ t u
        ≤ 64 * C₁ ^ 2 := by linarith
      _ = 64 * C₁ ^ 2 * 1 := (mul_one _).symm
      _ ≤ 64 * C₁ ^ 2 * Real.exp (t * (β₁ ^ 2 - η)) := by gcongr
  rw [hΦ_split]
  have := add_le_add hpart1 hpart2
  linarith

private lemma main_proof :
    ∀ a : ℕ → ℝ, (∀ k, 0 < a k) → Unimodal a → LogConcave a →
      ∃ n : ℕ, S1 a n * S2 a n < 0 := by
  intro a hpos huni hlc
  by_contra hall
  push Not at hall
  have hsq_ge : ∀ n : ℕ, cSeq a n ^ 2 ≤ dSeq a n ^ 2 := fun n => by
    have h := hall n
    rw [S1_mul_S2_eq] at h
    linarith
  obtain ⟨r, C_a, hr0, hr1, hCa, ha_le⟩ := exp_decay_of_unimodal_logConcave hpos huni hlc
  have ha_abs : ∀ k, |a k| ≤ C_a * r ^ k := fun k => by
    rw [abs_of_pos (hpos k)]; exact ha_le k
  have hne_S : {β : ℝ | 0 ≤ β ∧ ∃ C > 0, ∀ n, |cSeq a n| ≤ C * β ^ n}.Nonempty :=
    ⟨1 + r, by linarith, C_a, hCa, abs_cSeq_le ha_abs⟩
  obtain ⟨β₀, hβ₀_eq⟩ : ∃ β₀ : ℝ, β₀ = betaZero a := ⟨_, rfl⟩
  have hβ₀_hi : β₀ ≤ 1 + r := hβ₀_eq ▸ betaZero_le (by linarith) hCa (abs_cSeq_le ha_abs)
  have hβ₀_lo : 1 - r ≤ β₀ := hβ₀_eq ▸ one_sub_le_betaZero (hpos 0) hr0 hr1 hCa ha_abs
  obtain ⟨r₁, hr₁_eq⟩ : ∃ r₁ : ℝ, r₁ = (1 + r) / 2 := ⟨_, rfl⟩
  have hr₁_gt : r < r₁ := by linarith
  have hr₁_lt : r₁ < 1 := by linarith
  have hr₁_pos : 0 < r₁ := by linarith
  obtain ⟨η, hη_eq⟩ : ∃ η : ℝ, η = (1 - r) ^ 3 / 64 := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  obtain ⟨ε, hε_eq⟩ : ∃ ε : ℝ, ε = min ((1 - r) / 8) (η / 16) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by rw [hε_eq]; exact lt_min (by linarith) (by linarith)
  have hε_le1 : ε ≤ (1 - r) / 8 := by rw [hε_eq]; exact min_le_left _ _
  have hε_le2 : ε ≤ η / 16 := by rw [hε_eq]; exact min_le_right _ _
  obtain ⟨β₁, hβ₁_eq⟩ : ∃ β₁ : ℝ, β₁ = β₀ + ε := ⟨_, rfl⟩
  obtain ⟨β', hβ'_eq⟩ : ∃ β' : ℝ, β' = β₀ - ε := ⟨_, rfl⟩
  have hβ₁_pos : 0 < β₁ := by linarith
  have hβ'_pos : 0 < β' := by linarith
  obtain ⟨C₁, hC₁, hc_le⟩ := exists_bound_of_betaZero_lt hne_S (by linarith : betaZero a < β₁)
  obtain ⟨ρ_cut, hρ_eq⟩ : ∃ ρ_cut : ℝ, ρ_cut = (1 + r₁) / 2 := ⟨_, rfl⟩
  have hρ_gt : r₁ < ρ_cut := by linarith
  have hρ_lt : ρ_cut < 1 := by linarith
  have hgap_cut : η ≤ (ρ_cut - r₁) ^ 2 := by
    have hdiff : ρ_cut - r₁ = (1 - r) / 4 := by linarith
    rw [hdiff, hη_eq]
    have h1r : 0 < 1 - r := by linarith
    have h1r_lt : 1 - r < 1 := by linarith
    have : (1 - r) ^ 3 ≤ (1 - r) ^ 2 := by nlinarith
    nlinarith
  have hx₀_neg : (r₁ ^ 2 - 1 - β₁ ^ 2) / 2 < 0 := by
    have : r₁ ^ 2 < 1 := by nlinarith
    have : 0 < β₁ ^ 2 := sq_pos_of_pos hβ₁_pos
    linarith
  have hy₀_sq_ge : η ≤ β₁ ^ 2 - ((r₁ ^ 2 - 1 - β₁ ^ 2) / 2) ^ 2 := by
    have hfac : β₁ ^ 2 - ((r₁ ^ 2 - 1 - β₁ ^ 2) / 2) ^ 2 =
        (1 + β₁ + r₁) * (1 + β₁ - r₁) * (r₁ + 1 - β₁) * (r₁ - 1 + β₁) / 4 := by ring
    rw [hfac]
    have hf1 : (1 : ℝ) ≤ 1 + β₁ + r₁ := by linarith
    have hf2 : (1 - r) / 2 ≤ 1 + β₁ - r₁ := by linarith
    have hf3 : (1 - r) / 4 ≤ r₁ + 1 - β₁ := by linarith
    have hf4 : (1 - r) / 2 ≤ r₁ - 1 + β₁ := by linarith
    have h1r : 0 < 1 - r := by linarith
    have hp1 : (1 : ℝ) * ((1 - r) / 2) ≤ (1 + β₁ + r₁) * (1 + β₁ - r₁) :=
      mul_le_mul hf1 hf2 (by positivity) (by linarith)
    have hp2 : ((1 - r) / 4) * ((1 - r) / 2) ≤ (r₁ + 1 - β₁) * (r₁ - 1 + β₁) :=
      mul_le_mul hf3 hf4 (by positivity) (by linarith)
    have hprod : (1 * ((1 - r) / 2)) * (((1 - r) / 4) * ((1 - r) / 2)) ≤
        ((1 + β₁ + r₁) * (1 + β₁ - r₁)) * ((r₁ + 1 - β₁) * (r₁ - 1 + β₁)) :=
      mul_le_mul hp1 hp2 (by positivity) (by linarith [hp1])
    rw [hη_eq]
    linarith
  have houter := gFun_outer_bound hr₁_gt hr₁_lt hr₁_pos hCa hβ₁_pos hC₁ hη_pos hρ_gt hgap_cut
    ha_abs hc_le hy₀_sq_ge
  obtain ⟨δ₀, hδ₀_eq⟩ : ∃ δ₀ : ℝ, δ₀ = 1 - ρ_cut ^ 2 := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := by nlinarith only [hδ₀_eq, hρ_lt, hρ_gt, hr₁_pos]
  have hδ₀_lt : δ₀ < 1 := by nlinarith only [hδ₀_eq, hρ_gt, hr₁_pos]
  obtain ⟨Rmax, hRmax_eq⟩ : ∃ Rmax : ℝ, Rmax = max (4 * β₁) 4 := ⟨_, rfl⟩
  have hRmax_ge4 : 4 ≤ Rmax := hRmax_eq ▸ le_max_right _ _
  have hRmax_ge4β : 4 * β₁ ≤ Rmax := hRmax_eq ▸ le_max_left _ _
  have hβ₁_sq_gt_η : 0 < β₁ ^ 2 - η := by
    nlinarith only [hy₀_sq_ge, sq_pos_of_pos (neg_pos.2 hx₀_neg)]
  obtain ⟨M₀, hM₀_eq⟩ : ∃ M₀ : ℝ, M₀ = max C_a C₁ := ⟨_, rfl⟩
  have hM₀_pos : 0 < M₀ := hM₀_eq ▸ lt_of_lt_of_le hCa (le_max_left _ _)
  obtain ⟨M₁, hM₁_eq⟩ : ∃ M₁ : ℝ, M₁ = 2 * Rmax ^ 2 * ((Rmax + 1) ^ 2 + 1) * M₀ ^ 2 := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂_eq⟩ : ∃ M₂ : ℝ, M₂ = 64 * C₁ ^ 2 := ⟨_, rfl⟩
  have hmain_ineq : ∀ t : ℝ, 1 ≤ t →
      δ₀ * (∑' n : ℕ, cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n) ≤
        (M₁ * t + M₂) * Real.exp (t * (β₁ ^ 2 - η)) := by
    intro t ht1
    have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    obtain ⟨hΦ_int, hlow⟩ := radial_integral_lower_bound hβ₁_pos hC₁ ht hc_le hsq_ge
    have hup := radial_integral_upper_bound hβ₁_pos hC₁ hM₀_pos hδ₀_eq hδ₀_lt hRmax_ge4 hRmax_ge4β
      hβ₁_sq_gt_η ht1 hc_le (fun u θ hu h0 h2 hfar => hM₀_eq ▸ houter t u θ ht hu h0 h2 hfar) hΦ_int
    rw [hM₁_eq, hM₂_eq]
    exact hlow.trans hup
  -- Final asymptotic contradiction
  have hgap_exp : η / 2 ≤ β' ^ 2 - (β₁ ^ 2 - η) := by
    have hdiff : β₁ ^ 2 - β' ^ 2 = 4 * β₀ * ε := by rw [hβ₁_eq, hβ'_eq]; ring
    have hβ₀_lt2 : β₀ < 2 := by linarith
    have : 4 * β₀ * ε ≤ η / 2 := by nlinarith only [hβ₀_lt2, hβ₀_lo, hr1, hε_le2, hε_pos]
    linarith
  obtain ⟨K₀, hK₀_eq⟩ : ∃ K₀ : ℝ, K₀ = Real.exp 1 * β' ^ 2 / δ₀ := ⟨_, rfl⟩
  have hK₀_pos : 0 < K₀ := by rw [hK₀_eq]; positivity
  obtain ⟨A₁, hA₁_eq⟩ : ∃ A₁ : ℝ, A₁ = 12 * K₀ * M₁ / (η / 2) ^ 3 + 1 := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂_eq⟩ : ∃ A₂ : ℝ, A₂ = 12 * K₀ * M₂ / (η / 2) ^ 3 + 1 := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀_eq⟩ : ∃ T₀ : ℝ, T₀ = max 1 (max A₁ A₂) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (T₀ * β' ^ 2)
  obtain ⟨n, hnN, hcn⟩ := exists_large_cSeq_of_lt_betaZero hβ'_pos (by linarith : β' < betaZero a) (max N 1)
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hnN
  have hnN' : N ≤ n := le_trans (le_max_left N 1) hnN
  obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, t = (n : ℝ) / β' ^ 2 := ⟨_, rfl⟩
  have ht_gt_T₀ : T₀ < t := by
    rw [ht_eq, lt_div_iff₀ (sq_pos_of_pos hβ'_pos)]
    exact hN.trans_le (Nat.cast_le.2 hnN')
  have ht1 : 1 ≤ t := (hT₀_eq ▸ le_max_left 1 _).trans ht_gt_T₀.le
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hupper := hmain_ineq t ht1
  have hs_g : Summable fun k : ℕ => cSeq a k ^ 2 / (k.factorial : ℝ) * t ^ k := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((Real.summable_pow_div_factorial (β₁ ^ 2 * t)).mul_left (C₁ ^ 2))
    have hc2 : cSeq a k ^ 2 ≤ (C₁ * β₁ ^ k) ^ 2 := by
      rw [← sq_abs (cSeq a k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hc_le k) 2
    calc cSeq a k ^ 2 / (k.factorial : ℝ) * t ^ k
        ≤ (C₁ * β₁ ^ k) ^ 2 / (k.factorial : ℝ) * t ^ k := by gcongr
      _ = C₁ ^ 2 * ((β₁ ^ 2 * t) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]; ring
  have hterm_le : cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n ≤
      ∑' k : ℕ, cSeq a k ^ 2 / (k.factorial : ℝ) * t ^ k :=
    hs_g.le_tsum n (fun _ _ => by positivity)
  have hcn2 : (β' ^ n) ^ 2 < cSeq a n ^ 2 := by
    rw [← sq_abs (cSeq a n)]
    exact pow_lt_pow_left₀ hcn (pow_nonneg hβ'_pos.le n) (by norm_num)
  have hfact := factorial_le_exp_mul_pow n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1)
  have hlow : Real.exp (β' ^ 2 * t) / (Real.exp 1 * β' ^ 2 * t) <
      cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n := by
    have hbt : β' ^ 2 * t = (n : ℝ) := by rw [ht_eq, mul_div_cancel₀ _ (sq_pos_of_pos hβ'_pos).ne']
    rw [mul_assoc (Real.exp 1), hbt]
    have h1 : (n : ℝ) ^ n / (n.factorial : ℝ) < cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n := by
      have ht_pow : (β' ^ n) ^ 2 * t ^ n = (n : ℝ) ^ n := by
        rw [ht_eq, div_pow, ← pow_mul, mul_comm n 2, pow_mul,
          mul_div_cancel₀ _ (pow_pos (sq_pos_of_pos hβ'_pos) n).ne']
      calc (n : ℝ) ^ n / (n.factorial : ℝ)
          = (β' ^ n) ^ 2 / (n.factorial : ℝ) * t ^ n := by rw [div_mul_eq_mul_div, ht_pow]
        _ < cSeq a n ^ 2 / (n.factorial : ℝ) * t ^ n := by gcongr
    have h2 : Real.exp (n : ℝ) / (Real.exp 1 * (n : ℝ)) ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos (Real.exp_pos 1) hn_pos) (Nat.cast_pos.2 (Nat.factorial_pos n))]
      calc Real.exp (n : ℝ) * (n.factorial : ℝ)
          ≤ Real.exp (n : ℝ) * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) :=
            mul_le_mul_of_nonneg_left hfact (Real.exp_pos _).le
        _ = (n : ℝ) ^ n * (Real.exp 1 * (n : ℝ)) := by
            rw [div_pow, ← Real.exp_nat_mul, mul_one]
            field_simp [(Real.exp_pos (n : ℝ)).ne']
    exact h2.trans_lt h1
  have hcomb : Real.exp (β' ^ 2 * t) < K₀ * t * (M₁ * t + M₂) * Real.exp (t * (β₁ ^ 2 - η)) := by
    have h1 : δ₀ * (Real.exp (β' ^ 2 * t) / (Real.exp 1 * β' ^ 2 * t)) <
        (M₁ * t + M₂) * Real.exp (t * (β₁ ^ 2 - η)) :=
      (mul_lt_mul_of_pos_left (hlow.trans_le hterm_le) hδ₀_pos).trans_le hupper
    have h2 : Real.exp (β' ^ 2 * t) / (K₀ * t) < (M₁ * t + M₂) * Real.exp (t * (β₁ ^ 2 - η)) := by
      have heq : δ₀ * (Real.exp (β' ^ 2 * t) / (Real.exp 1 * β' ^ 2 * t)) =
          Real.exp (β' ^ 2 * t) / (K₀ * t) := by
        rw [hK₀_eq]
        field_simp [hδ₀_pos.ne', (Real.exp_pos 1).ne', hβ'_pos.ne', ht_pos.ne']
      rwa [heq] at h1
    rwa [div_lt_iff₀ (mul_pos hK₀_pos ht_pos), mul_comm _ (K₀ * t), ← mul_assoc] at h2
  have hexp_lt : Real.exp (η / 2 * t) < K₀ * t * (M₁ * t + M₂) := by
    have h1 : Real.exp (η / 2 * t) * Real.exp (t * (β₁ ^ 2 - η)) ≤ Real.exp (β' ^ 2 * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith only [hgap_exp, ht_pos]
    have h2 : Real.exp (η / 2 * t) * Real.exp (t * (β₁ ^ 2 - η)) <
        (K₀ * t * (M₁ * t + M₂)) * Real.exp (t * (β₁ ^ 2 - η)) := h1.trans_lt hcomb
    exact lt_of_mul_lt_mul_right h2 (Real.exp_pos _).le
  have hexp_cube : (η / 2 * t) ^ 3 / 6 ≤ Real.exp (η / 2 * t) := by
    have hx : 0 ≤ η / 2 * t := by positivity
    have hsum := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hsum
    have h0 : 0 ≤ (η / 2 * t) ^ 0 / (1 : ℝ) := by positivity
    have h1 : 0 ≤ (η / 2 * t) ^ 1 / (1 : ℝ) := by positivity
    have h2 : 0 ≤ (η / 2 * t) ^ 2 / (2 : ℝ) := by positivity
    norm_num at hsum
    linarith
  have hcube_ge : K₀ * t * (M₁ * t + M₂) ≤ (η / 2 * t) ^ 3 / 6 := by
    have hA1_le_T : A₁ ≤ T₀ := hT₀_eq ▸ le_trans (le_max_left A₁ A₂) (le_max_right 1 _)
    have hA2_le_T : A₂ ≤ T₀ := hT₀_eq ▸ le_trans (le_max_right A₁ A₂) (le_max_right 1 _)
    have ht_m1 : 12 * K₀ * M₁ / (η / 2) ^ 3 < t := by linarith
    have ht_m2 : 12 * K₀ * M₂ / (η / 2) ^ 3 < t := by linarith
    have hη3 : 0 < (η / 2) ^ 3 := by positivity
    have hA : K₀ * M₁ * t ^ 2 ≤ (η / 2) ^ 3 * t ^ 3 / 12 := by
      have h1 := (div_lt_iff₀ hη3).1 ht_m1
      nlinarith only [h1, sq_nonneg t]
    have hB : K₀ * M₂ * t ≤ (η / 2) ^ 3 * t ^ 3 / 12 := by
      have h1 : 12 * K₀ * M₂ < t * (η / 2) ^ 3 := (div_lt_iff₀ hη3).1 ht_m2
      have ht2 : 1 ≤ t ^ 2 := by nlinarith only [ht1]
      have h3 : t ^ 2 ≤ t ^ 3 := by nlinarith only [ht1, ht2]
      have h4 : (η / 2) ^ 3 * t ^ 2 ≤ (η / 2) ^ 3 * t ^ 3 :=
        mul_le_mul_of_nonneg_left h3 hη3.le
      have h5 : 12 * K₀ * M₂ * t ≤ (η / 2) ^ 3 * t ^ 2 := by nlinarith only [h1, ht1]
      linarith
    have hpow : (η / 2 * t) ^ 3 / 6 = (η / 2) ^ 3 * t ^ 3 / 12 + (η / 2) ^ 3 * t ^ 3 / 12 := by
      rw [mul_pow]; ring
    linarith
  linarith

end MO171394Proof

theorem OMA.solution : type_of% @OMA.S_mo_171394.main :=
  MO171394Proof.main_proof

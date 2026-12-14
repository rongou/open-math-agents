import OMAReductions.R_mse_5133875_R2

-- Step mse-5133875.R2.H1: hypothesis H1 of reduction mse-5133875.R2
-- Credit: @mettavector

namespace MSE5133875_R2_H1

open Finset Filter Topology Complex Real MeasureTheory intervalIntegral

private lemma finite_diff_pow_eq_zero :
    ∀ (k d : ℕ), d < k → ∀ x : ℝ,
      ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (x - (j : ℝ)) ^ d = 0 := by
  intro k
  induction k with
  | zero =>
    intro d hd
    omega
  | succ k ih =>
    intro d hd x
    have hsplit :
        ∑ j ∈ range (k + 2), (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * (x - (j : ℝ)) ^ d =
        ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) *
          ((x - (j : ℝ)) ^ d - (x - 1 - (j : ℝ)) ^ d) := by
      have h1 :
          ∑ j ∈ range (k + 2), (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * (x - (j : ℝ)) ^ d =
          ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * (x - (j : ℝ)) ^ d +
          ∑ j ∈ range (k + 1), (-1 : ℝ) ^ (j + 1) * (k.choose j : ℝ) * (x - ((j + 1 : ℕ) : ℝ)) ^ d := by
        rw [sum_range_succ' (fun j => (-1 : ℝ) ^ j * ((k + 1).choose j : ℝ) * (x - (j : ℝ)) ^ d) (k + 1)]
        rw [sum_range_succ (fun j => (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) *
          (x - ((j + 1 : ℕ) : ℝ)) ^ d) k]
        rw [sum_range_succ' (fun j => (-1 : ℝ) ^ j * (k.choose j : ℝ) * (x - (j : ℝ)) ^ d) k]
        rw [sum_range_succ (fun j => (-1 : ℝ) ^ (j + 1) * (k.choose j : ℝ) * (x - ((j + 1 : ℕ) : ℝ)) ^ d) k]
        simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, one_mul, Nat.cast_zero,
          sub_zero, Nat.cast_one]
        have hmid :
            ∑ j ∈ range k, (-1 : ℝ) ^ (j + 1) * ((k + 1).choose (j + 1) : ℝ) *
              (x - ((j + 1 : ℕ) : ℝ)) ^ d =
            ∑ j ∈ range k, (-1 : ℝ) ^ (j + 1) * (k.choose (j + 1) : ℝ) *
              (x - ((j + 1 : ℕ) : ℝ)) ^ d +
            ∑ j ∈ range k, (-1 : ℝ) ^ (j + 1) * (k.choose j : ℝ) *
              (x - ((j + 1 : ℕ) : ℝ)) ^ d := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [Nat.choose_succ_succ]
          push_cast
          ring
        rw [hmid]
        ring
      rw [h1, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      push_cast
      have : x - ((j : ℝ) + 1) = x - 1 - (j : ℝ) := by ring
      rw [this]
      ring
    rw [hsplit]
    have hdiff : ∀ j : ℕ,
        (x - (j : ℝ)) ^ d - (x - 1 - (j : ℝ)) ^ d =
        ∑ i ∈ range d, (d.choose i : ℝ) * (x - 1 - (j : ℝ)) ^ i := by
      intro j
      have hx : x - (j : ℝ) = (x - 1 - (j : ℝ)) + 1 := by ring
      rw [hx, add_pow, sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
      refine sum_congr rfl fun i _ => ?_
      ring
    simp_rw [hdiff, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    have hid : i < d := mem_range.mp hi
    have hpull :
        ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) *
          ((d.choose i : ℝ) * (x - 1 - (j : ℝ)) ^ i) =
        (d.choose i : ℝ) * ∑ j ∈ range (k + 1),
          (-1 : ℝ) ^ j * (k.choose j : ℝ) * (x - 1 - (j : ℝ)) ^ i := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => by ring
    rw [hpull, ih i (by omega) (x - 1), mul_zero]

private lemma newton_inversion (f : ℕ → ℝ) (r : ℕ) :
    ∑ k ∈ range (r + 1), (r.choose k : ℝ) *
      (∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (k - j)) = f r := by
  have hreidx : ∀ k ∈ range (r + 1),
      ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (k - j) =
      ∑ m ∈ range (k + 1), (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * f m := by
    intro k _
    rw [← sum_range_reflect (fun m => (-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * f m) (k + 1)]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h1 : k + 1 - 1 - j = k - j := by omega
    have h2 : k - (k - j) = j := by omega
    rw [h1, h2, Nat.choose_symm hjk]
  have h1 :
      ∑ k ∈ range (r + 1), (r.choose k : ℝ) *
        (∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * f (k - j)) =
      ∑ k ∈ range (r + 1), ∑ m ∈ range (r + 1),
        if m ≤ k then (r.choose k : ℝ) * ((-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * f m) else 0 := by
    refine sum_congr rfl fun k hk => ?_
    rw [hreidx k hk, mul_sum]
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_filter]
    have hfilt : (range (r + 1)).filter (fun m => m ≤ k) = range (k + 1) := by
      ext m; simp only [mem_filter, mem_range]; omega
    rw [hfilt]
  rw [h1, sum_comm]
  have hterm : ∀ m ∈ range (r + 1),
      (∑ k ∈ range (r + 1),
        if m ≤ k then (r.choose k : ℝ) * ((-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * f m) else 0) =
      if m = r then f r else 0 := by
    intro m hm
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hbij :
        (∑ k ∈ range (r + 1),
          if m ≤ k then (r.choose k : ℝ) * ((-1 : ℝ) ^ (k - m) * (k.choose m : ℝ) * f m) else 0) =
        ∑ l ∈ range (r - m + 1),
          (r.choose (m + l) : ℝ) * ((-1 : ℝ) ^ l * ((m + l).choose m : ℝ) * f m) := by
      rw [← sum_filter]
      refine sum_nbij (fun k => k - m) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_filter, mem_range] at hk ⊢
        omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_coe, mem_filter, mem_range] at hk1 hk2
        dsimp only at heq
        omega
      · intro l hl
        simp only [Finset.mem_coe, mem_range] at hl
        refine ⟨m + l, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, mem_filter, mem_range]
        omega
      · intro k hk
        simp only [mem_filter, mem_range] at hk
        have hkm : m + (k - m) = k := by omega
        rw [hkm]
    rw [hbij]
    have hchoose : ∀ l ∈ range (r - m + 1),
        (r.choose (m + l) : ℝ) * ((-1 : ℝ) ^ l * ((m + l).choose m : ℝ) * f m) =
        (r.choose m : ℝ) * f m * ((-1 : ℝ) ^ l * ((r - m).choose l : ℝ)) := by
      intro l hl
      have hml : m + l ≤ r := by simp only [mem_range] at hl; omega
      have hnat : r.choose (m + l) * (m + l).choose m = r.choose m * (r - m).choose l := by
        have h1 := Nat.choose_mul (n := r) (k := m + l) (s := m) (by omega)
        have h2 : m + l - m = l := by omega
        rw [h2] at h1
        exact h1
      have hreal : (r.choose (m + l) : ℝ) * ((m + l).choose m : ℝ) =
          (r.choose m : ℝ) * ((r - m).choose l : ℝ) := by exact_mod_cast hnat
      calc
        (r.choose (m + l) : ℝ) * ((-1 : ℝ) ^ l * ((m + l).choose m : ℝ) * f m) =
            ((r.choose (m + l) : ℝ) * ((m + l).choose m : ℝ)) * ((-1 : ℝ) ^ l * f m) := by ring
        _ = ((r.choose m : ℝ) * ((r - m).choose l : ℝ)) * ((-1 : ℝ) ^ l * f m) := by rw [hreal]
        _ = (r.choose m : ℝ) * f m * ((-1 : ℝ) ^ l * ((r - m).choose l : ℝ)) := by ring
    rw [sum_congr rfl hchoose, ← mul_sum]
    have halt : ∑ l ∈ range (r - m + 1), (-1 : ℝ) ^ l * ((r - m).choose l : ℝ) =
        ((-1 : ℝ) + 1) ^ (r - m) := by
      rw [add_pow]
      refine sum_congr rfl fun l _ => by simp [one_pow]
    rw [halt, neg_add_cancel]
    by_cases heq : m = r
    · subst heq
      simp
    · have hpos : r - m ≠ 0 := by omega
      simp [heq, zero_pow hpos]
  rw [sum_congr rfl hterm]
  simp

private lemma pow_succ_eq_newton (n r : ℕ) :
    ((r + 1 : ℕ) : ℝ) ^ n =
    ∑ k ∈ range (n + 1), (r.choose k : ℝ) *
      (∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n) := by
  let A : ℕ → ℝ := fun k =>
    ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n
  have hAzero : ∀ k, n < k → A k = 0 := by
    intro k hk
    dsimp [A]
    have hcast : ∀ j ∈ range (k + 1),
        ((k + 1 - j : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) - (j : ℝ) := by
      intro j hj
      have hjk : j ≤ k + 1 := by simp only [mem_range] at hj; omega
      rw [Nat.cast_sub hjk]
    refine (sum_congr rfl fun j hj => by rw [hcast j hj]).trans ?_
    exact finite_diff_pow_eq_zero k n hk ((k + 1 : ℕ) : ℝ)
  have hinv := newton_inversion (fun m => ((m + 1 : ℕ) : ℝ) ^ n) r
  have hfeq : ∀ k ∈ range (r + 1),
      (∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k - j + 1 : ℕ) : ℝ) ^ n) = A k := by
    intro k _
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub : k - j + 1 = k + 1 - j := by omega
    rw [hsub]
  have hinv' : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * A k = ((r + 1 : ℕ) : ℝ) ^ n := by
    rw [← hinv]
    refine sum_congr rfl fun k hk => by rw [hfeq k hk]
  rw [← hinv']
  let M := max r n
  have hM1 : ∑ k ∈ range (r + 1), (r.choose k : ℝ) * A k =
      ∑ k ∈ range (M + 1), (r.choose k : ℝ) * A k := by
    refine sum_subset (range_mono (by omega : r + 1 ≤ M + 1)) ?_
    intro k _ hkr
    have hgt : r < k := by simp only [mem_range] at hkr; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  have hM2 : ∑ k ∈ range (n + 1), (r.choose k : ℝ) * A k =
      ∑ k ∈ range (M + 1), (r.choose k : ℝ) * A k := by
    refine sum_subset (range_mono (by omega : n + 1 ≤ M + 1)) ?_
    intro k _ hkn
    have hgt : n < k := by simp only [mem_range] at hkn; omega
    simp [hAzero k hgt]
  rw [hM1, hM2]

private lemma summable_pow_mul_exp_neg (n : ℕ) :
    Summable (fun r : ℕ => ((r : ℝ) + 1) ^ n * Real.exp (-((r : ℝ) + 1))) := by
  have hlt : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    norm_num
  have h0 : Summable (fun r : ℕ => ((r : ℝ)) ^ n * (Real.exp (-1)) ^ r) :=
    summable_pow_mul_geometric_of_norm_lt_one n hlt
  have h1 : Summable (fun r : ℕ => ((r + 1 : ℕ) : ℝ) ^ n * (Real.exp (-1)) ^ (r + 1)) :=
    (summable_nat_add_iff 1).mpr h0
  refine h1.congr fun r => ?_
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  congr 1
  ring

private lemma summable_choose_mul_exp_neg (k : ℕ) :
    Summable (fun r : ℕ => (r.choose k : ℝ) * Real.exp (-((r : ℝ) + 1))) := by
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (summable_pow_mul_exp_neg k)
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hnat : r.choose k ≤ (r + 1) ^ k := by
    have h1 : r.choose k ≤ r ^ k := Nat.choose_le_pow r k
    exact h1.trans (Nat.pow_le_pow_left (Nat.le_succ r) k)
  exact_mod_cast hnat

private lemma hasSum_choose_mul_exp_neg :
    ∀ k : ℕ,
      HasSum (fun r : ℕ => (r.choose k : ℝ) * Real.exp (-((r : ℝ) + 1)))
        ((Real.exp 1 - 1)⁻¹ ^ (k + 1)) := by
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have he_sub : Real.exp 1 - 1 ≠ 0 := sub_ne_zero.mpr he.ne'
  have hx_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hx_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hratio : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ = (Real.exp 1 - 1)⁻¹ := by
    have h1 : 1 - Real.exp (-1) = (Real.exp 1 - 1) * Real.exp (-1) := by
      rw [sub_mul, one_mul, ← Real.exp_add]
      norm_num
    rw [h1, mul_inv, mul_comm (Real.exp 1 - 1)⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (Real.exp_ne_zero (-1)), one_mul]
  intro k
  induction k with
  | zero =>
    have hgeom := (hasSum_geometric_of_lt_one hx_nn hx_lt).mul_left (Real.exp (-1))
    rw [hratio, ← pow_one (Real.exp 1 - 1)⁻¹] at hgeom
    refine hgeom.congr_fun fun r => ?_
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  | succ k ih =>
    have hs := summable_choose_mul_exp_neg (k + 1)
    let S := ∑' r : ℕ, (r.choose (k + 1) : ℝ) * Real.exp (-((r : ℝ) + 1))
    have hS : HasSum (fun r : ℕ => (r.choose (k + 1) : ℝ) * Real.exp (-((r : ℝ) + 1))) S :=
      hs.hasSum
    have hshift : HasSum (fun r : ℕ => ((r + 1).choose (k + 1) : ℝ) *
        Real.exp (-(((r + 1 : ℕ) : ℝ) + 1))) S := by
      have h0 : ((0 : ℕ).choose (k + 1) : ℝ) * Real.exp (-(((0 : ℕ) : ℝ) + 1)) = 0 := by
        simp [Nat.choose_zero_succ]
      have h := (hasSum_nat_add_iff' 1 (f := fun r : ℕ =>
        (r.choose (k + 1) : ℝ) * Real.exp (-((r : ℝ) + 1)))).mpr hS
      simpa [h0] using h
    have hmul : HasSum (fun r : ℕ => Real.exp (-1) *
        ((r.choose (k + 1) : ℝ) * Real.exp (-((r : ℝ) + 1)))) (Real.exp (-1) * S) :=
      hS.mul_left (Real.exp (-1))
    have hsub := hshift.sub hmul
    have hsub_eq : ∀ r : ℕ,
        ((r + 1).choose (k + 1) : ℝ) * Real.exp (-(((r + 1 : ℕ) : ℝ) + 1)) -
        Real.exp (-1) * ((r.choose (k + 1) : ℝ) * Real.exp (-((r : ℝ) + 1))) =
        Real.exp (-1) * ((r.choose k : ℝ) * Real.exp (-((r : ℝ) + 1))) := by
      intro r
      have hexp : Real.exp (-(((r + 1 : ℕ) : ℝ) + 1)) =
          Real.exp (-1) * Real.exp (-((r : ℝ) + 1)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp, Nat.choose_succ_succ]
      push_cast; ring
    have hsub' := hsub.congr_fun fun r => (hsub_eq r).symm
    have hih' := ih.mul_left (Real.exp (-1))
    have heq : S - Real.exp (-1) * S = Real.exp (-1) * (Real.exp 1 - 1)⁻¹ ^ (k + 1) :=
      hsub'.unique hih'
    have h1m : 1 - Real.exp (-1) ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    have hSeq : S = (Real.exp 1 - 1)⁻¹ ^ (k + 2) := by
      have h1 : (1 - Real.exp (-1)) * S = Real.exp (-1) * (Real.exp 1 - 1)⁻¹ ^ (k + 1) := by
        linarith
      have h2 : S = Real.exp (-1) * (1 - Real.exp (-1))⁻¹ * (Real.exp 1 - 1)⁻¹ ^ (k + 1) := by
        apply mul_left_cancel₀ h1m
        rw [h1]
        field_simp [h1m]
      rw [h2, hratio]
      ring
    rwa [hSeq] at hS

private lemma Q_div_eq_tsum (n : ℕ) :
    (-(Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ) + ∑ k ∈ range (n + 1),
      (Real.exp 1 - 1) ^ (n - k) * ∑ j ∈ range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n) /
      (Real.exp 1 - 1) ^ (n + 1) =
    (∑' r : ℕ, ((r : ℝ) + 1) ^ n * Real.exp (-((r : ℝ) + 1))) - (n.factorial : ℝ) := by
  have he : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  let A : ℕ → ℝ := fun k =>
    ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n
  have hsum : HasSum (fun r : ℕ => ((r : ℝ) + 1) ^ n * Real.exp (-((r : ℝ) + 1)))
      (∑ k ∈ range (n + 1), (Real.exp 1 - 1)⁻¹ ^ (k + 1) * A k) := by
    have hfin : HasSum (fun r : ℕ => ∑ k ∈ range (n + 1),
        ((r.choose k : ℝ) * Real.exp (-((r : ℝ) + 1))) * A k)
        (∑ k ∈ range (n + 1), (Real.exp 1 - 1)⁻¹ ^ (k + 1) * A k) :=
      hasSum_sum fun k _ => (hasSum_choose_mul_exp_neg k).mul_right (A k)
    refine hfin.congr_fun fun r => ?_
    have hnew := pow_succ_eq_newton n r
    have hr : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [← hr, hnew, sum_mul]
    refine sum_congr rfl fun k _ => by dsimp [A]; ring
  rw [hsum.tsum_eq]
  have hpow_ne : (Real.exp 1 - 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ he.ne'
  rw [add_div, neg_mul, neg_div, mul_div_cancel_left₀ _ hpow_ne, sum_div]
  have hterm : ∀ k ∈ range (n + 1),
      (Real.exp 1 - 1) ^ (n - k) * A k / (Real.exp 1 - 1) ^ (n + 1) =
      (Real.exp 1 - 1)⁻¹ ^ (k + 1) * A k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hexp : n + 1 = (n - k) + (k + 1) := by omega
    rw [hexp, pow_add, inv_pow]
    have h1 : (Real.exp 1 - 1) ^ (n - k) ≠ 0 := pow_ne_zero _ he.ne'
    have h2 : (Real.exp 1 - 1) ^ (k + 1) ≠ 0 := pow_ne_zero _ he.ne'
    field_simp [h1, h2]
  rw [sum_congr rfl hterm]
  ring

private noncomputable def gammaAntideriv (n : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  -Complex.exp (-z * (x : ℂ)) *
    ∑ j ∈ range (n + 1), ((n.factorial : ℂ) / (j.factorial : ℂ)) * ((x : ℂ) ^ j / z ^ (n + 1 - j))

private lemma hasDerivAt_gammaAntideriv (n : ℕ) {z : ℂ} (hz : z ≠ 0) (x : ℝ) :
    HasDerivAt (gammaAntideriv n z) ((x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) x := by
  let S : ℝ → ℂ := fun t =>
    ∑ j ∈ range (n + 1), ((n.factorial : ℂ) / (j.factorial : ℂ)) * ((t : ℂ) ^ j / z ^ (n + 1 - j))
  let S' : ℝ → ℂ := fun t =>
    ∑ j ∈ range n, ((n.factorial : ℂ) / (j.factorial : ℂ)) * ((t : ℂ) ^ j / z ^ (n - j))
  have hS : HasDerivAt S (S' x) x := by
    have hterm : ∀ j ∈ range (n + 1),
        HasDerivAt (fun t : ℝ => ((n.factorial : ℂ) / (j.factorial : ℂ)) *
          ((t : ℂ) ^ j / z ^ (n + 1 - j)))
          (if j = 0 then 0 else ((n.factorial : ℂ) / ((j - 1).factorial : ℂ)) *
            ((x : ℂ) ^ (j - 1) / z ^ (n + 1 - j))) x := by
      intro j _
      cases j with
      | zero =>
        simp only [pow_zero, ↓reduceIte]
        exact hasDerivAt_const x _
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (j + 1))
            (((j + 1 : ℕ) : ℂ) * (x : ℂ) ^ j * 1) x := hx.pow (j + 1)
        have h1 := (hpow.div_const (z ^ (n + 1 - (j + 1)))).const_mul
          ((n.factorial : ℂ) / ((j + 1).factorial : ℂ))
        have hval : ((n.factorial : ℂ) / ((j + 1).factorial : ℂ)) *
            (((j + 1 : ℕ) : ℂ) * (x : ℂ) ^ j * 1 / z ^ (n + 1 - (j + 1))) =
            ((n.factorial : ℂ) / (j.factorial : ℂ)) * ((x : ℂ) ^ j / z ^ (n + 1 - (j + 1))) := by
          rw [Nat.factorial_succ]
          push_cast
          have hj1 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
          have hfj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
          have hzp : z ^ (n + 1 - (j + 1)) ≠ 0 := pow_ne_zero _ hz
          field_simp [hj1, hfj, hzp]
        rw [← hval]
        exact h1
    have hsum := HasDerivAt.fun_sum hterm
    have heq : (∑ j ∈ range (n + 1),
        if j = 0 then (0 : ℂ) else ((n.factorial : ℂ) / ((j - 1).factorial : ℂ)) *
          ((x : ℂ) ^ (j - 1) / z ^ (n + 1 - j))) = S' x := by
      rw [sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub]
      rfl
    rw [← heq]
    exact hsum
  have hexp : HasDerivAt (fun t : ℝ => -Complex.exp (-z * (t : ℂ)))
      (z * Complex.exp (-z * (x : ℂ))) x := by
    have hlin : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z * 1) x :=
      Complex.ofRealCLM.hasDerivAt.const_mul (-z)
    have h1 := (hlin.cexp).neg
    have hval : -(Complex.exp (-z * (x : ℂ)) * (-z * 1)) = z * Complex.exp (-z * (x : ℂ)) := by
      ring
    rw [← hval]
    exact h1
  have hprod := hexp.mul hS
  have hval : z * Complex.exp (-z * (x : ℂ)) * S x + -Complex.exp (-z * (x : ℂ)) * S' x =
      (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ)) := by
    have hzS : z * S x = S' x + (x : ℂ) ^ n := by
      dsimp [S, S']
      rw [sum_range_succ, mul_add, mul_sum]
      have hlast : z * (((n.factorial : ℂ) / (n.factorial : ℂ)) *
          ((x : ℂ) ^ n / z ^ (n + 1 - n))) = (x : ℂ) ^ n := by
        have hfn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have h1 : n + 1 - n = 1 := by omega
        rw [h1, pow_one, div_self hfn, one_mul, mul_div_cancel₀ _ hz]
      rw [hlast]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hjn : j < n := mem_range.mp hj
      have h1 : n + 1 - j = (n - j) + 1 := by omega
      rw [h1, pow_succ]
      have hzp : z ^ (n - j) ≠ 0 := pow_ne_zero _ hz
      field_simp [hz, hzp]
    calc
      z * Complex.exp (-z * (x : ℂ)) * S x + -Complex.exp (-z * (x : ℂ)) * S' x =
          Complex.exp (-z * (x : ℂ)) * (z * S x - S' x) := by ring
      _ = Complex.exp (-z * (x : ℂ)) * (x : ℂ) ^ n := by rw [hzS]; ring
      _ = (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ)) := by ring
  rw [← hval]
  exact hprod

private lemma tendsto_gammaAntideriv_zero (n : ℕ) {z : ℂ} (hre : z.re = 1) :
    Tendsto (fun M : ℕ => gammaAntideriv n z (M : ℝ)) atTop (𝓝 0) := by
  have hnorm : ∀ M : ℕ, ‖Complex.exp (-z * ((M : ℝ) : ℂ))‖ = Real.exp (-(M : ℝ)) := by
    intro M
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, hre]
  have hsum_zero : ∀ j ∈ range (n + 1),
      Tendsto (fun M : ℕ => -Complex.exp (-z * ((M : ℝ) : ℂ)) *
        (((n.factorial : ℂ) / (j.factorial : ℂ)) * (((M : ℝ) : ℂ) ^ j / z ^ (n + 1 - j))))
        atTop (𝓝 0) := by
    intro j _
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hconst : 0 ≤ ‖((n.factorial : ℂ) / (j.factorial : ℂ)) / z ^ (n + 1 - j)‖ := norm_nonneg _
    have hpow : Tendsto (fun M : ℕ => (M : ℝ) ^ j * Real.exp (-(M : ℝ))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun x : ℝ => x ^ j * Real.exp (-x)) atTop (𝓝 0) := by
        simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j
      exact hreal.comp tendsto_natCast_atTop_atTop
    have hmul := hpow.const_mul ‖((n.factorial : ℂ) / (j.factorial : ℂ)) / z ^ (n + 1 - j)‖
    rw [mul_zero] at hmul
    refine hmul.congr fun M => ?_
    simp only [norm_neg, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M), hnorm]
    ring
  have htot := tendsto_finsetSum (range (n + 1)) hsum_zero
  simp only [sum_const_zero] at htot
  refine htot.congr fun M => ?_
  dsimp [gammaAntideriv]
  rw [mul_sum]

private lemma gammaAntideriv_at_zero (n : ℕ) (z : ℂ) :
    gammaAntideriv n z 0 = -(n.factorial : ℂ) / z ^ (n + 1) := by
  dsimp [gammaAntideriv]
  rw [mul_zero, Complex.exp_zero, sum_range_succ']
  have hrest : ∑ k ∈ range n,
      ((n.factorial : ℂ) / ((k + 1).factorial : ℂ)) * ((0 : ℂ) ^ (k + 1) / z ^ (n + 1 - (k + 1))) =
      0 := by
    refine sum_eq_zero fun k _ => ?_
    simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hrest, zero_add]
  simp [div_eq_mul_inv, neg_mul]

private noncomputable def periodized (n : ℕ) (u : ℝ) : ℂ :=
  ∑' m : ℕ, ((((m : ℝ) + u) ^ n * Real.exp (-((m : ℝ) + u)) : ℝ) : ℂ)

private lemma summable_periodized_bound (n : ℕ) :
    Summable (fun m : ℕ => ((m : ℝ) + 1) ^ n * Real.exp (-(m : ℝ))) := by
  have h := (summable_pow_mul_exp_neg n).mul_left (Real.exp 1)
  refine h.congr fun m => ?_
  have hexp : Real.exp 1 * Real.exp (-((m : ℝ) + 1)) = Real.exp (-(m : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp 1 * (((m : ℝ) + 1) ^ n * Real.exp (-((m : ℝ) + 1))) =
        ((m : ℝ) + 1) ^ n * (Real.exp 1 * Real.exp (-((m : ℝ) + 1))) := by ring
    _ = ((m : ℝ) + 1) ^ n * Real.exp (-(m : ℝ)) := by rw [hexp]

private lemma norm_periodized_term_le (n m : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖((((m : ℝ) + u) ^ n * Real.exp (-((m : ℝ) + u)) : ℝ) : ℂ)‖ ≤
      ((m : ℝ) + 1) ^ n * Real.exp (-(m : ℝ)) := by
  have hbase_nn : 0 ≤ (m : ℝ) + u := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hbase_nn _) (Real.exp_pos _).le)]
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · exact pow_le_pow_left₀ hbase_nn (by linarith [hu.2]) n
  · exact Real.exp_le_exp.mpr (by linarith [hu.1])

private lemma continuousOn_periodized (n : ℕ) :
    ContinuousOn (periodized n) (Set.Icc (0 : ℝ) 1) := by
  let f : ℕ → Set.Icc (0 : ℝ) 1 → ℂ := fun m u =>
    ((((m : ℝ) + (u : ℝ)) ^ n * Real.exp (-((m : ℝ) + (u : ℝ))) : ℝ) : ℂ)
  have hcont : Continuous (fun u : Set.Icc (0 : ℝ) 1 => ∑' m : ℕ, f m u) := by
    refine continuous_tsum (fun m => ?_) (summable_periodized_bound n) (fun m u => ?_)
    · fun_prop
    · exact norm_periodized_term_le n m u.2
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

private lemma periodized_zero_eq_one {n : ℕ} (hn : 1 ≤ n) :
    periodized n 0 = periodized n 1 := by
  dsimp [periodized]
  have hs : Summable (fun m : ℕ =>
      ((((m : ℝ) + 0) ^ n * Real.exp (-((m : ℝ) + 0)) : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded (summable_periodized_bound n) fun m => ?_
    exact norm_periodized_term_le n m ⟨le_rfl, zero_le_one⟩
  rw [hs.tsum_eq_zero_add]
  have h0 : ((((0 : ℕ) : ℝ) + 0) ^ n * Real.exp (-(((0 : ℕ) : ℝ) + 0)) : ℝ) = 0 := by
    simp [zero_pow (by omega : n ≠ 0)]
  rw [h0, Complex.ofReal_zero, zero_add]
  congr 1
  ext m
  push_cast
  simp [add_zero]

private lemma periodized_zero_re {n : ℕ} (hn : 1 ≤ n) :
    (periodized n 0).re = ∑' r : ℕ, ((r : ℝ) + 1) ^ n * Real.exp (-((r : ℝ) + 1)) := by
  rw [periodized_zero_eq_one hn]
  dsimp [periodized]
  have hs : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ n * Real.exp (-((m : ℝ) + 1))) :=
    summable_pow_mul_exp_neg n
  have hcast : (∑' m : ℕ, ((((m : ℝ) + 1) ^ n * Real.exp (-((m : ℝ) + 1)) : ℝ) : ℂ)) =
      ((∑' m : ℕ, ((m : ℝ) + 1) ^ n * Real.exp (-((m : ℝ) + 1)) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_tsum hs).symm
  rw [hcast, Complex.ofReal_re]

private lemma fourierCoeff_periodized [Fact ((0 : ℝ) < 1)] {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    fourierCoeff (T := (1 : ℝ)) (AddCircle.liftIoc (1 : ℝ) 0 (periodized n)) k =
      (n.factorial : ℂ) / ((1 : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I) ^ (n + 1) := by
  rw [fourierCoeff_eq_intervalIntegral _ k 0]
  simp only [one_div, inv_one, one_smul, zero_add]
  let z : ℂ := 1 + (2 * Real.pi * (k : ℂ)) * Complex.I
  have hz_eq_cast : ((1 : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I) = z := by
    dsimp [z]
  rw [hz_eq_cast]
  have hz_re : z.re = 1 := by simp [z, Complex.mul_re]
  have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hz_re; norm_num at hz_re
  have hint_eq :
      (∫ x in (0 : ℝ)..1,
        fourier (T := (1 : ℝ)) (-k) (x : AddCircle (1 : ℝ)) •
          AddCircle.liftIoc (1 : ℝ) 0 (periodized n) (x : AddCircle (1 : ℝ))) =
      ∫ x in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * (k : ℂ)) * Complex.I * (x : ℂ)) *
        periodized n x := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hae] with x hx hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have hlift : AddCircle.liftIoc (1 : ℝ) 0 (periodized n) (x : AddCircle (1 : ℝ)) =
        periodized n x := AddCircle.liftIoc_zero_coe_apply hmem
    rw [hlift, smul_eq_mul, fourier_coe_apply]
    congr 1
    congr 1
    push_cast
    ring
  rw [hint_eq]
  -- Swap integral and tsum over m : ℕ
  let F : ℕ → ℝ → ℂ := fun m x =>
    Complex.exp (-(2 * Real.pi * (k : ℂ)) * Complex.I * (x : ℂ)) *
      ((((m : ℝ) + x) ^ n * Real.exp (-((m : ℝ) + x)) : ℝ) : ℂ)
  have hnorm_e : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * (k : ℂ)) * Complex.I * (x : ℂ))‖ = 1 := by
    intro x
    rw [Complex.norm_exp]
    have hre0 : (-(2 * Real.pi * (k : ℂ)) * Complex.I * (x : ℂ)).re = 0 := by
      simp [Complex.mul_re]
    rw [hre0, Real.exp_zero]
  have hswap_fn : ∀ x : ℝ,
      Complex.exp (-(2 * Real.pi * (k : ℂ)) * Complex.I * (x : ℂ)) * periodized n x =
      ∑' m : ℕ, F m x := by
    intro x
    dsimp [periodized, F]
    rw [tsum_mul_left]
  simp_rw [hswap_fn]
  have htsum_int :
      (∫ x in (0 : ℝ)..1, ∑' m : ℕ, F m x) = ∑' m : ℕ, ∫ x in (0 : ℝ)..1, F m x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hmeas : ∀ m : ℕ, AEStronglyMeasurable (F m) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      intro m
      exact (show Continuous (F m) by fun_prop).aestronglyMeasurable
    have hbd : ∀ m : ℕ,
        ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖F m x‖ₑ ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ n * Real.exp (-(m : ℝ))) := by
      intro m
      calc
        ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖F m x‖ₑ ≤
            ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (((m : ℝ) + 1) ^ n * Real.exp (-(m : ℝ))) := by
          refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
          have hle : ‖F m x‖ ≤ ((m : ℝ) + 1) ^ n * Real.exp (-(m : ℝ)) := by
            dsimp [F]
            rw [norm_mul, hnorm_e x, one_mul]
            exact norm_periodized_term_le n m ⟨hx.1.le, hx.2⟩
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal (((m : ℝ) + 1) ^ n * Real.exp (-(m : ℝ))) := by
          simp [Real.volume_Ioc]
    have hne_top : (∑' m : ℕ, ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖F m x‖ₑ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbd)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (summable_periodized_bound n)]
      exact ENNReal.ofReal_ne_top
    exact MeasureTheory.integral_tsum hmeas hne_top
  rw [htsum_int]
  -- Evaluate each integral on [0, 1] as integral on [m, m + 1] of x^n * exp(-z * x)
  have hpiece : ∀ m : ℕ,
      (∫ x in (0 : ℝ)..1, F m x) =
      ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ)) := by
    intro m
    have hshift :
        (∫ x in (0 : ℝ)..1, (((m : ℝ) + x : ℝ) : ℂ) ^ n * Complex.exp (-z * (((m : ℝ) + x : ℝ) : ℂ))) =
        ∫ x in ((m : ℝ) + 0)..((m : ℝ) + 1), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ)) :=
      intervalIntegral.integral_comp_add_left
        (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) (m : ℝ)
    rw [add_zero] at hshift
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast, ← hshift]
    refine intervalIntegral.integral_congr fun x _ => ?_
    dsimp [F, z]
    have hexp_per : Complex.exp (-(2 * Real.pi * (k : ℂ)) * Complex.I * (m : ℂ)) = 1 := by
      have harg : -(2 * Real.pi * (k : ℂ)) * Complex.I * (m : ℂ) =
          ((-(k * (m : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
    have hprod :
        Complex.exp (-((1 : ℂ) + (2 * Real.pi * (k : ℂ)) * Complex.I) * (((m : ℝ) + x : ℝ) : ℂ)) =
        Complex.exp (-(2 * Real.pi * (k : ℂ)) * Complex.I * (x : ℂ)) *
          Complex.exp ((-((m : ℝ) + x) : ℝ) : ℂ) := by
      calc
        Complex.exp (-((1 : ℂ) + (2 * Real.pi * (k : ℂ)) * Complex.I) * (((m : ℝ) + x : ℝ) : ℂ)) =
            Complex.exp (-(2 * Real.pi * (k : ℂ)) * Complex.I * (m : ℂ)) *
            (Complex.exp (-(2 * Real.pi * (k : ℂ)) * Complex.I * (x : ℂ)) *
              Complex.exp ((-((m : ℝ) + x) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        _ = _ := by rw [hexp_per, one_mul]
    rw [hprod]
    ring
  simp_rw [hpiece]
  -- Telescoping partial sums via FTC
  have hpartial : ∀ M : ℕ,
      (∑ m ∈ range M, ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) =
      gammaAntideriv n z (M : ℝ) - gammaAntideriv n z 0 := by
    intro M
    have hftc : ∀ m : ℕ,
        (∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) =
        gammaAntideriv n z ((m + 1 : ℕ) : ℝ) - gammaAntideriv n z (m : ℝ) := by
      intro m
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_gammaAntideriv n hz_ne x) ?_
      exact (show Continuous (fun x : ℝ => (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) by
        fun_prop).intervalIntegrable _ _
    simp_rw [hftc]
    rw [sum_range_sub (fun m => gammaAntideriv n z (m : ℝ)) M]
    simp
  have hsumm : Summable (fun m : ℕ =>
      ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ))) := by
    refine Summable.of_norm_bounded (summable_periodized_bound n) fun m => ?_
    rw [← hpiece m]
    have hle : ‖∫ x in (0 : ℝ)..1, F m x‖ ≤
        (((m : ℝ) + 1) ^ n * Real.exp (-(m : ℝ))) * |1 - (0 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
      rw [Set.uIoc_of_le zero_le_one] at hx
      dsimp [F]
      rw [norm_mul, hnorm_e x, one_mul]
      exact norm_periodized_term_le n m ⟨hx.1.le, hx.2⟩
    simpa using hle
  have htend : Tendsto (fun M : ℕ => ∑ m ∈ range M,
      ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), (x : ℂ) ^ n * Complex.exp (-z * (x : ℂ)))
      atTop (𝓝 ((n.factorial : ℂ) / z ^ (n + 1))) := by
    simp_rw [hpartial, gammaAntideriv_at_zero]
    have h0 := (tendsto_gammaAntideriv_zero n hz_re).sub_const (-(n.factorial : ℂ) / z ^ (n + 1))
    simpa [sub_neg_eq_add, neg_div] using h0
  exact tendsto_nhds_unique hsumm.hasSum.tendsto_sum_nat htend

theorem main_identity (n : ℕ) (hn : 1 ≤ n) :
    HasSum (fun harmonic : ℕ =>
      ((((1 : ℂ) + ((2 * Real.pi * ((harmonic : ℝ) + 1) : ℝ) : ℂ) * Complex.I) ^ (n + 1))⁻¹).re)
      ((-(Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ) + ∑ k ∈ range (n + 1),
        (Real.exp 1 - 1) ^ (n - k) * ∑ j ∈ range (k + 1),
          (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n) /
        (2 * (Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ))) := by
  let : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIoc (1 : ℝ) 0 (periodized n),
      AddCircle.liftIoc_zero_continuous (periodized_zero_eq_one hn) (continuousOn_periodized n)⟩
  have hfc : ∀ k : ℤ,
      fourierCoeff G k =
        (n.factorial : ℂ) / ((1 : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I) ^ (n + 1) :=
    fun k => fourierCoeff_periodized hn k
  -- Summability of Fourier coefficients
  have hsumm_fc : Summable (fourierCoeff G) := by
    have hnat_sq : Summable (fun m : ℕ => (n.factorial : ℝ) / ((m : ℝ)) ^ 2) := by
      simpa [div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (n.factorial : ℝ)
    have hint_sq : Summable (fun k : ℤ => (n.factorial : ℝ) / ((k : ℝ)) ^ 2) := by
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · exact hnat_sq
      · refine hnat_sq.congr fun m => ?_
        simp
    have hbd : ∀ k : ℤ, k ≠ 0 → ‖fourierCoeff G k‖ ≤ (n.factorial : ℝ) / ((k : ℝ)) ^ 2 := by
      intro k hk
      rw [hfc k, norm_div, norm_pow, Complex.norm_natCast]
      have hkm : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have him : ((1 : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi * (k : ℝ) := by
        simp [Complex.mul_im]
      have hnorm_ge : |(k : ℝ)| ≤ ‖(1 : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I‖ := by
        have h1 : |2 * Real.pi * (k : ℝ)| ≤ ‖(1 : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I‖ := by
          rw [← him]; exact Complex.abs_im_le_norm _
        have h2 : |(k : ℝ)| ≤ |2 * Real.pi * (k : ℝ)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
          nlinarith [abs_nonneg (k : ℝ)]
        exact h2.trans h1
      have hpow_ge : (k : ℝ) ^ 2 ≤ ‖(1 : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I‖ ^ (n + 1) := by
        calc
          (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ |(k : ℝ)| ^ (n + 1) := pow_le_pow_right₀ hkm (by omega)
          _ ≤ ‖(1 : ℂ) + (2 * Real.pi * (k : ℝ) : ℂ) * Complex.I‖ ^ (n + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) hnorm_ge (n + 1)
      have hpos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos hpow_ge
    refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => (n.factorial : ℝ) / ((k : ℝ)) ^ 2)
      hint_sq ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    intro k hk
    by_contra hne
    exact hk (hbd k hne)
  -- Pointwise Fourier series at 0
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm_fc (0 : AddCircle (1 : ℝ))
  have hG0 : G 0 = periodized n 0 := by
    change AddCircle.liftIoc (1 : ℝ) 0 (periodized n) (0 : AddCircle (1 : ℝ)) = periodized n 0
    have h01 : (0 : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ)) := by
      simp [AddCircle.coe_period]
    rw [h01, AddCircle.liftIoc_zero_coe_apply ⟨zero_lt_one, le_rfl⟩, periodized_zero_eq_one hn]
  have hpt' : HasSum (fun k : ℤ => fourierCoeff G k) (periodized n 0) := by
    rw [← hG0]
    refine hpt.congr_fun fun k => ?_
    simp
  -- Fold ℤ into 0 plus ℕ (pairing +(m+1) and -(m+1))
  let fcRe : ℤ → ℝ := fun k => (fourierCoeff G k).re
  have hpt_re : HasSum fcRe (periodized n 0).re := Complex.reCLM.hasSum hpt'
  have hsumm_re : Summable fcRe := hpt_re.summable
  have hnat_pos : Summable (fun m : ℕ => fcRe (m : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hsumm_re).1
  have hpos_summ : Summable (fun m : ℕ => fcRe ((m : ℤ) + 1)) := by
    have h := (summable_nat_add_iff 1).mpr hnat_pos
    refine h.congr fun m => by push_cast; rfl
  have hneg_summ : Summable (fun m : ℕ => fcRe (-((m : ℤ) + 1))) := by
    have h1 := (summable_int_iff_summable_nat_and_neg.mp hsumm_re).2
    have h2 := (summable_nat_add_iff 1).mpr h1
    refine h2.congr fun m => by push_cast; ring_nf
  have hpair_eq : ∀ m : ℕ, fcRe (-((m : ℤ) + 1)) = fcRe ((m : ℤ) + 1) := by
    intro m
    dsimp [fcRe]
    rw [hfc, hfc]
    let w : ℂ := (1 : ℂ) + (2 * Real.pi * (((m : ℝ) + 1 : ℝ)) : ℂ) * Complex.I
    have hconj : (1 : ℂ) + (2 * Real.pi * ((-((m : ℤ) + 1) : ℤ) : ℝ) : ℂ) * Complex.I =
        starRingEnd ℂ w := by
      dsimp [w]
      simp [Complex.conj_ofReal, map_ofNat]
      ring
    have hw_eq : (1 : ℂ) + (2 * Real.pi * ((((m : ℤ) + 1 : ℤ) : ℝ)) : ℂ) * Complex.I = w := by
      dsimp [w]; push_cast; ring
    rw [hconj, hw_eq]
    have hdiv : (n.factorial : ℂ) / (starRingEnd ℂ w) ^ (n + 1) =
        starRingEnd ℂ ((n.factorial : ℂ) / w ^ (n + 1)) := by
      rw [map_div₀, map_pow, map_natCast]
    rw [hdiv, Complex.conj_re]
  have hfold : fcRe 0 + 2 * (∑' m : ℕ, fcRe ((m : ℤ) + 1)) = (periodized n 0).re := by
    have h1 : (∑' k : ℤ, fcRe k) =
        (∑' m : ℕ, fcRe (m : ℤ)) + (∑' m : ℕ, fcRe (-((m : ℤ) + 1))) :=
      tsum_of_nat_of_neg_add_one hnat_pos hneg_summ
    have h2 : (∑' m : ℕ, fcRe (m : ℤ)) = fcRe 0 + ∑' m : ℕ, fcRe ((m : ℤ) + 1) := by
      rw [hnat_pos.tsum_eq_zero_add]
      simp [Nat.cast_add]
    have htsum_eq : (∑' m : ℕ, fcRe (-((m : ℤ) + 1))) = ∑' m : ℕ, fcRe ((m : ℤ) + 1) :=
      tsum_congr hpair_eq
    rw [← hpt_re.tsum_eq, h1, h2, htsum_eq]
    ring
  have hfc0 : fcRe 0 = (n.factorial : ℝ) := by
    dsimp [fcRe]
    rw [hfc 0]
    simp
  have htsum_pos :
      HasSum (fun m : ℕ => fcRe ((m : ℤ) + 1))
        (((periodized n 0).re - (n.factorial : ℝ)) / 2) := by
    have h := hpos_summ.hasSum
    have hval : (∑' m : ℕ, fcRe ((m : ℤ) + 1)) =
        ((periodized n 0).re - (n.factorial : ℝ)) / 2 := by
      rw [hfc0] at hfold
      linarith
    rwa [hval] at h
  have hfn_pos : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hdiv_sum := htsum_pos.div_const (n.factorial : ℝ)
  have htarget_eq :
      ((periodized n 0).re - (n.factorial : ℝ)) / 2 / (n.factorial : ℝ) =
      (-(Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ) + ∑ k ∈ range (n + 1),
        (Real.exp 1 - 1) ^ (n - k) * ∑ j ∈ range (k + 1),
          (-1 : ℝ) ^ j * (k.choose j : ℝ) * ((k + 1 - j : ℕ) : ℝ) ^ n) /
        (2 * (Real.exp 1 - 1) ^ (n + 1) * (n.factorial : ℝ)) := by
    rw [periodized_zero_re hn, ← Q_div_eq_tsum n, div_div, div_div]
    congr 1
    ring
  rw [htarget_eq] at hdiv_sum
  refine hdiv_sum.congr_fun fun m => ?_
  dsimp [fcRe]
  rw [hfc]
  have hcast : (1 : ℂ) + (2 * Real.pi * ((((m : ℤ) + 1 : ℤ) : ℝ)) : ℂ) * Complex.I =
      (1 : ℂ) + ((2 * Real.pi * ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hcast, div_eq_mul_inv (n.factorial : ℂ), ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  field_simp [hfn_pos]

end MSE5133875_R2_H1

theorem OMA.solution : OMA.R_mse_5133875_R2.H1 := by
  intro index hindex
  simpa [OMA.S_mse_5133875.Q] using MSE5133875_R2_H1.main_identity index hindex

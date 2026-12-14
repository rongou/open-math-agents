import OMAStatements.S_mo_303773
import Mathlib

-- Problem: mo-303773
-- Upstream: https://mathoverflow.net/questions/303773
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_303773
open OMA.S_mo_303773
open scoped BigOperators

theorem bandSum {n k : ℕ} {A : Fin n → Fin n → ℂ}
    (hb : IsBandMatrix k A) (i : Fin n) (f : ℂ → ℝ) (hf : f 0 = 0)
    (C : ℝ) (hC : 0 ≤ C) (hc : ∀ j, f (A i j) ≤ C) :
    ∑ j : Fin n, f (A i j) ≤ (2 * (k : ℝ) + 1) * C := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter (fun j => i.val ≤ j.val + k ∧ j.val ≤ i.val + k)
  have hcard : s.card ≤ 2 * k + 1 := by
    have hs : s.image Fin.val ⊆ Finset.Icc (i.val - k) (i.val + k) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      have hj' := (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_Icc]
      omega
    have hh := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at hh
    omega
  have heq : ∑ j ∈ s, f (A i j) = ∑ j : Fin n, f (A i j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have h' : i.val + k < j.val ∨ j.val + k < i.val := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    rw [hb i j h', hf]
  rw [← heq]
  calc
    _ ≤ s.card • C := Finset.sum_le_card_nsmul _ _ _ (fun j _ => hc j)
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

theorem energy {n k : ℕ} {A : Fin n → Fin n → ℂ} {M : ℝ}
    (hn : 0 < n) (hM : 0 ≤ M) (hb : IsBandMatrix k A) (hm : ∀ i j, ‖A i j‖ ≤ M) :
    normalizedFrobeniusEnergy A ≤ (2 * (k : ℝ) + 1) * M ^ 2 := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hrow (i : Fin n) : ∑ j : Fin n, ‖A i j‖ ^ 2 ≤ (2 * (k : ℝ) + 1) * M ^ 2 :=
    bandSum hb i (fun z => ‖z‖ ^ 2) (by simp) _ (sq_nonneg _) (fun j => by
      nlinarith [norm_nonneg (A i j), hm i j])
  unfold normalizedFrobeniusEnergy
  calc
    _ ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, (2 * (k : ℝ) + 1) * M ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp

theorem eigenBound {n k : ℕ} {A : Fin n → Fin n → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hb : IsBandMatrix k A) (hm : ∀ i j, ‖A i j‖ ≤ M)
    (lam : ℂ) (he : IsEigenvalue A lam) :
    (∃ i : Fin n, ‖lam - A i i‖ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≠ i), ‖A i j‖) ∧
    ‖lam‖ ≤ (2 * (k : ℝ) + 1) * M := by
  classical
  obtain ⟨v, ⟨j, hj⟩, hv⟩ := he
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖) ⟨j, Finset.mem_univ _⟩
  have hvi : 0 < ‖v i‖ := (norm_pos_iff.mpr hj).trans_le (hi j (Finset.mem_univ _))
  have hsum : ∑ j : Fin n, A i j * v j = lam * v i := congrFun hv i
  let s := Finset.univ.erase i
  have hs : s = Finset.univ.filter (fun j : Fin n => j ≠ i) := by ext j; simp [s]
  have hsplit := Finset.sum_erase_add Finset.univ (fun j => A i j * v j) (Finset.mem_univ i)
  have hg : (lam - A i i) * v i = ∑ j ∈ s, A i j * v j := by
    rw [sub_mul]
    change _ = ∑ j ∈ Finset.univ.erase i, A i j * v j
    rw [hsum] at hsplit
    exact (eq_sub_of_add_eq hsplit).symm
  constructor
  · refine ⟨i, ?_⟩
    rw [← hs]
    apply le_of_mul_le_mul_right _ hvi
    calc
      ‖lam - A i i‖ * ‖v i‖ = ‖∑ j ∈ s, A i j * v j‖ := by rw [← norm_mul, hg]
      _ ≤ ∑ j ∈ s, ‖A i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ s, ‖A i j‖ * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  · apply le_of_mul_le_mul_right _ hvi
    calc
      ‖lam‖ * ‖v i‖ = ‖∑ j : Fin n, A i j * v j‖ := by rw [hsum, norm_mul]
      _ ≤ ∑ j : Fin n, ‖A i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, ‖A i j‖ * ‖v i‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖A i j‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (bandSum hb i norm (norm_zero) M hM (hm i)) hvi.le

theorem diagonal {n : ℕ} (d : Fin n → ℂ) :
    IsBandMatrix 0 (diagMat d) ∧ (∀ lam : ℂ, IsEigenvalue (diagMat d) lam ↔ ∃ i : Fin n, lam = d i) := by
  classical
  have hrow (v : Fin n → ℂ) (i : Fin n) : matMulVec (diagMat d) v i = d i * v i := by
    simp [matMulVec, diagMat, ite_mul]
  constructor
  · intro i j h
    have hne : i ≠ j := by intro he; subst j; omega
    simp [diagMat, hne]
  intro lam
  constructor
  · rintro ⟨v, ⟨i, hi⟩, hv⟩
    have h := congrFun hv i
    rw [hrow] at h
    exact ⟨i, (mul_right_cancel₀ hi h).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, ⟨i, by simp⟩, ?_⟩
    funext j
    rw [hrow]
    by_cases h : j = i <;> simp [h]

theorem variance {n m : ℕ} (w : Fin m → ℝ) (X : Fin m → Fin n → ℂ) (phi : ℂ → ℝ)
    (mu sigmaSq : ℝ) (hn : 0 < n)
    (hvar : ∀ i : Fin n, ∑ om : Fin m, w om * (phi (X om i) - mu) ^ 2 ≤ sigmaSq)
    (hcov : ∀ i j : Fin n, i ≠ j →
        ∑ om : Fin m, w om * (phi (X om i) - mu) * (phi (X om j) - mu) = 0) :
    ∑ om : Fin m, w om * (empiricalMean (X om) phi - mu) ^ 2 ≤ sigmaSq / (n : ℝ) := by
  classical
  let Y (om : Fin m) (i : Fin n) := phi (X om i) - mu
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hmean (om : Fin m) : empiricalMean (X om) phi - mu = (∑ i : Fin n, Y om i) / (n : ℝ) := by
    unfold empiricalMean Y
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have heq : ∑ om : Fin m, w om * (empiricalMean (X om) phi - mu) ^ 2 =
      (1 / (n : ℝ)^2) * ∑ i : Fin n, ∑ j : Fin n, ∑ om : Fin m, w om * Y om i * Y om j := by
    have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ om : Fin m, w om * Y om i * Y om j) =
        ∑ om : Fin m, ∑ i : Fin n, ∑ j : Fin n, w om * Y om i * Y om j := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))]
    rw [hswap, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro om _
    rw [hmean]
    have hprod : (∑ i : Fin n, ∑ j : Fin n, w om * Y om i * Y om j) =
        w om * (∑ i : Fin n, Y om i) ^ 2 := by
      calc
        _ = ∑ i : Fin n, (w om * Y om i) * (∑ j : Fin n, Y om j) := by simp_rw [Finset.mul_sum]
        _ = w om * (∑ i : Fin n, Y om i) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two]
          ring
    rw [hprod]
    ring
  rw [heq]
  have hdiag (i : Fin n) : ∑ j : Fin n, ∑ om : Fin m, w om * Y om i * Y om j ≤ sigmaSq := by
    rw [Finset.sum_eq_single i]
    · simpa [Y, pow_two, mul_assoc] using hvar i
    · intro j _ hji
      exact hcov i j hji.symm
    · simp
  calc
    _ ≤ (1 / (n : ℝ)^2) * ∑ _i : Fin n, sigmaSq :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hdiag i) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp

end OMA.Aux_mo_303773

namespace OMA.Aux_mo_303773
open OMA.S_mo_303773
open scoped BigOperators

theorem sum_nat_index {n : ℕ} (k : ℕ) (f : Fin n → ℂ) :
    ∑ j : Fin n, (if j.val = k then f j else 0) =
      if h : k < n then f ⟨k, h⟩ else 0 := by
  classical
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      have hne : j.val ≠ k := by intro he; exact hj (Fin.ext he)
      simp [hne]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have hne : j.val ≠ k := by intro he; exact h (he ▸ j.isLt)
    simp [hne]

theorem trigRow {n : ℕ} (a b c : ℝ) (F : ℕ → ℂ)
    (h0 : F 0 = 0) (hn : F (n + 1) = 0) (i : Fin n) :
    matMulVec (tridiagToeplitz n a b c) (fun j => F (j.val + 1)) i =
      (a : ℂ) * F (i.val + 1) + (b : ℂ) * F (i.val + 2) + (c : ℂ) * F i.val := by
  classical
  have hterm (j : Fin n) : tridiagToeplitz n a b c i j * F (j.val + 1) =
      (if j.val = i.val then (a : ℂ) * F (j.val + 1) else 0) +
      (if j.val = i.val + 1 then (b : ℂ) * F (j.val + 1) else 0) +
      (if j.val = i.val - 1 ∧ i.val ≠ 0 then (c : ℂ) * F (j.val + 1) else 0) := by
    unfold tridiagToeplitz
    split_ifs <;> first | omega | simp only [zero_mul, add_zero, zero_add]
  unfold matMulVec
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_nat_index, sum_nat_index]
  simp only [i.isLt, dite_true]
  have hlower : (∑ j : Fin n, if j.val = i.val - 1 ∧ i.val ≠ 0 then (c : ℂ) * F (j.val + 1) else 0) =
      (c : ℂ) * F i.val := by
    by_cases hz : i.val = 0
    · simp [hz, h0]
    · simp only [ne_eq, hz, not_false_eq_true, and_true]
      rw [sum_nat_index]
      have hi : i.val - 1 < n := by omega
      simp only [hi, dite_true]
      have he : i.val - 1 + 1 = i.val := by omega
      simp [he]
  rw [hlower]
  split_ifs with hi
  · rfl
  · have he : i.val + 2 = n + 1 := by omega
    simp [he, hn]

theorem trigBand (n : ℕ) (a b c : ℝ) : IsBandMatrix 1 (tridiagToeplitz n a b c) := by
  intro i j h
  unfold tridiagToeplitz
  split_ifs <;> first | rfl | omega

theorem trigEigen (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) (m : Fin n) :
    IsEigenvalue (tridiagToeplitz n a b c) (tridiagEigenval n a b c m) := by
  let q := Real.sqrt (b * c)
  let r := q / b
  let t := ((m.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)
  have hq : 0 < q := Real.sqrt_pos.2 (mul_pos hb hc)
  have hr : 0 < r := div_pos hq hb
  have hqr : b * r = q := by dsimp [r]; field_simp
  have hcr : q * r = c := by
    have hsq : q ^ 2 = b * c := Real.sq_sqrt (by positivity)
    dsimp [r]
    rw [mul_div, ← pow_two, hsq, mul_comm b c, mul_div_cancel_right₀ _ hb.ne']
  have ht0 : 0 < t := by dsimp [t]; positivity
  have htpi : t < Real.pi := by
    dsimp [t]
    rw [div_lt_iff₀ (by positivity)]
    have hm : (m.val : ℝ) < n := by exact_mod_cast m.isLt
    nlinarith [Real.pi_pos]
  let F (j : ℕ) : ℂ := ((r ^ j * Real.sin ((j : ℝ) * t) : ℝ) : ℂ)
  have h0 : F 0 = 0 := by simp [F]
  have hn : F (n + 1) = 0 := by
    have he : (n + 1 : ℝ) * t = (m.val + 1 : ℝ) * Real.pi := by dsimp [t]; field_simp
    have hs : Real.sin ((m.val + 1 : ℝ) * Real.pi) = 0 := by
      exact_mod_cast Real.sin_nat_mul_pi (m.val + 1)
    change ((r ^ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ) = 0
    rw [Nat.cast_add, Nat.cast_one, he, hs, mul_zero, Complex.ofReal_zero]
  refine ⟨fun j => F (j.val + 1), ⟨⟨0, Nat.zero_lt_of_lt m.isLt⟩, ?_⟩, ?_⟩
  · simp only [F, zero_add, pow_one, Nat.cast_one, one_mul, ne_eq, Complex.ofReal_eq_zero]
    exact mul_ne_zero hr.ne' (Real.sin_pos_of_pos_of_lt_pi ht0 htpi).ne'
  · funext i
    rw [trigRow a b c F h0 hn i]
    unfold tridiagEigenval
    change _ = ((a + 2 * q * Real.cos t : ℝ) : ℂ) * _
    simp only [F, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    have hsin : Real.sin ((i.val + 2 : ℝ) * t) + Real.sin ((i.val : ℝ) * t) =
        2 * Real.cos t * Real.sin ((i.val + 1 : ℝ) * t) := by
      rw [show (i.val + 2 : ℝ) * t = (i.val + 1 : ℝ) * t + t by ring,
          show (i.val : ℝ) * t = (i.val + 1 : ℝ) * t - t by ring, Real.sin_add, Real.sin_sub]
      ring
    push_cast
    simp only [pow_succ]
    calc
      _ = a * (r ^ i.val * r * Real.sin ((i.val + 1 : ℝ) * t)) +
          (b * r) * (r ^ i.val * r) * Real.sin ((i.val + 2 : ℝ) * t) +
          c * r ^ i.val * Real.sin ((i.val : ℝ) * t) := by ring
      _ = a * (r ^ i.val * r * Real.sin ((i.val + 1 : ℝ) * t)) +
          q * (r ^ i.val * r) * (Real.sin ((i.val + 2 : ℝ) * t) + Real.sin ((i.val : ℝ) * t)) := by rw [hqr, ← hcr]; ring
      _ = _ := by rw [hsin]; ring

end OMA.Aux_mo_303773

namespace OMA.Aux_mo_303773
open OMA.S_mo_303773
open scoped BigOperators

theorem trigInjective (n : ℕ) (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    Function.Injective (tridiagEigenval n a b c) := by
  let t (m : Fin n) := ((m.val + 1 : ℝ) * Real.pi) / (n + 1 : ℝ)
  have ht (m : Fin n) : t m ∈ Set.Icc 0 Real.pi := by
    constructor
    · dsimp [t]; positivity
    · dsimp [t]
      rw [div_le_iff₀ (by positivity)]
      have hm : (m.val : ℝ) < n := by exact_mod_cast m.isLt
      nlinarith [Real.pi_pos]
  intro i j h
  have hq : 0 < Real.sqrt (b * c) := Real.sqrt_pos.2 (mul_pos hb hc)
  have hh : a + 2 * Real.sqrt (b * c) * Real.cos (t i) =
      a + 2 * Real.sqrt (b * c) * Real.cos (t j) := Complex.ofReal_injective h
  have hcos : Real.cos (t i) = Real.cos (t j) := by nlinarith [mul_pos (show 0 < (2 : ℝ) by norm_num) hq]
  have he : t i = t j := Real.strictAntiOn_cos.injOn (ht i) (ht j) hcos
  dsimp [t] at he
  have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
  have hi : (i.val : ℝ) = j.val := by
    apply (mul_right_cancel₀ Real.pi_ne_zero)
    have h' := (div_left_inj' hnp).mp he
    linarith
  exact Fin.ext (by exact_mod_cast hi)

theorem arcBound (n : ℕ) (a b c : ℝ) (hn : 0 < n) (phi : ℂ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hlip : ∀ z w : ℂ, |phi z - phi w| ≤ L * ‖z - w‖) :
    |empiricalMean (tridiagEigenval n a b c) phi - arcsineIntegral a b c phi| ≤
      2 * Real.pi * L * Real.sqrt (b * c) / (n : ℝ) := by
  let q := Real.sqrt (b * c)
  let g (t : ℝ) := phi ((a + 2 * q * Real.cos t : ℝ) : ℂ)
  let D := 2 * L * q
  have hD : 0 ≤ D := by dsimp [D, q]; positivity
  have hg (x y : ℝ) : |g x - g y| ≤ D * |x - y| := by
    have hh := hlip ((a + 2 * q * Real.cos x : ℝ) : ℂ) ((a + 2 * q * Real.cos y : ℝ) : ℂ)
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
    have he : a + 2 * q * Real.cos x - (a + 2 * q * Real.cos y) =
        (2 * q) * (Real.cos x - Real.cos y) := by ring
    rw [he, abs_mul, abs_of_nonneg (show 0 ≤ 2 * q by dsimp [q]; positivity)] at hh
    calc
      _ ≤ _ := hh
      _ = D * |Real.cos x - Real.cos y| := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le x y) hD
  have hgcont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := ⟨D,hD⟩) (fun x y => by rw [Real.dist_eq, Real.dist_eq]; exact hg x y)).continuous
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  let x (k : ℕ) := (k : ℝ) * Real.pi / n
  let y (k : ℕ) := ((k : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  let delta := Real.pi / (n : ℝ)
  have hdpos : 0 < delta := div_pos Real.pi_pos hnpos
  have hx0 : x 0 = 0 := by simp [x]
  have hxn : x n = Real.pi := by dsimp [x]; field_simp
  have hstep (k : ℕ) : x (k + 1) - x k = delta := by
    dsimp [x, delta]
    push_cast
    ring
  have hsample (k : ℕ) (hk : k < n) : x k ≤ y k ∧ y k ≤ x (k + 1) := by
    have hkr : (k : ℝ) < n := by exact_mod_cast hk
    dsimp [x,y]
    push_cast
    constructor <;> (rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.pi_pos])
  have hint (k : ℕ) (hk : k < n) :
      |delta * g (y k) - ∫ t in x k..x (k + 1), g t| ≤ D * delta * delta := by
    have hab : x k ≤ x (k + 1) := by linarith [hstep k]
    have hconst : (∫ _t in x k..x (k + 1), g (y k)) = delta * g (y k) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
    rw [← hconst, ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hgcont.intervalIntegrable _ _)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x k) (b := x (k + 1)) (C := D * delta) (f := fun t => g (y k) - g t)
      (by
        intro t ht
        rw [Real.norm_eq_abs]
        apply (hg (y k) t).trans
        apply mul_le_mul_of_nonneg_left _ hD
        rw [Set.uIoc_of_le hab] at ht
        obtain ⟨hylo, hyhi⟩ := hsample k hk
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2, hstep k])
    rwa [Real.norm_eq_abs, hstep, abs_of_pos hdpos] at hnorm
  have hsumint : ∑ k ∈ Finset.range n, ∫ t in x k..x (k + 1), g t = ∫ t in (0 : ℝ)..Real.pi, g t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hgcont.intervalIntegrable (x k) (x (k + 1))), hx0, hxn]
  have hmean : empiricalMean (tridiagEigenval n a b c) phi =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, g (y k) := by
    unfold empiricalMean
    change _ * (∑ k : Fin n, g (y k.val)) = _
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun k => g (y k)) n
  have harc : arcsineIntegral a b c phi = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, g t := rfl
  have htotal : |∑ k ∈ Finset.range n, (delta * g (y k) - ∫ t in x k..x (k + 1), g t)| ≤
      (n : ℝ) * (D * delta * delta) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, |delta * g (y k) - ∫ t in x k..x (k + 1), g t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range n, D * delta * delta :=
        Finset.sum_le_sum fun k hk => hint k (Finset.mem_range.mp hk)
      _ = _ := by simp [nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsumint] at htotal
  rw [hmean, harc]
  have he : (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, g (y k)) -
      (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, g t =
      (1 / Real.pi) * (delta * (∑ k ∈ Finset.range n, g (y k)) - ∫ t in (0 : ℝ)..Real.pi, g t) := by
    dsimp [delta]
    field_simp
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.pi)]
  calc
    _ ≤ (1 / Real.pi) * ((n : ℝ) * (D * delta * delta)) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by dsimp [D, delta, q]; field_simp

end OMA.Aux_mo_303773

namespace OMA.Aux_mo_303773
open OMA.S_mo_303773
open scoped BigOperators

theorem shiftRow {n : ℕ} (hn : 0 < n) (eps : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    matMulVec (perturbedShift n eps) v i =
      if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else eps * v ⟨0, hn⟩ := by
  classical
  by_cases h : i.val + 1 < n
  · rw [dif_pos h]
    have hterm (j : Fin n) : perturbedShift n eps i j * v j =
        if j.val = i.val + 1 then v j else 0 := by
      unfold perturbedShift
      split_ifs <;> first | omega | simp only [one_mul, zero_mul]
    unfold matMulVec
    simp_rw [hterm]
    rw [sum_nat_index, dif_pos h]
  · rw [dif_neg h]
    have he : i.val + 1 = n := by omega
    have hterm (j : Fin n) : perturbedShift n eps i j * v j =
        if j.val = 0 then eps * v j else 0 := by
      unfold perturbedShift
      split_ifs <;> first | omega | simp only [zero_mul]
    unfold matMulVec
    simp_rw [hterm]
    rw [sum_nat_index, dif_pos hn]

theorem shiftBand (n : ℕ) : IsBandMatrix 1 (perturbedShift n 0) := by
  intro i j h
  unfold perturbedShift
  split_ifs <;> first | rfl | omega

theorem shiftZero (n : ℕ) (hn : 0 < n) (lam : ℂ) :
    IsEigenvalue (perturbedShift n 0) lam ↔ lam = 0 := by
  classical
  constructor
  · rintro ⟨v, ⟨j, hj⟩, hv⟩
    let s := Finset.univ.filter (fun i : Fin n => v i ≠ 0)
    have hj' : j ∈ s := by simp [s, hj]
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s Fin.val ⟨j, hj'⟩
    have hvi : v i ≠ 0 := (Finset.mem_filter.mp hi).2
    have heq := congrFun hv i
    rw [shiftRow hn] at heq
    by_cases h : i.val + 1 < n
    · rw [dif_pos h] at heq
      have hzero : v ⟨i.val + 1, h⟩ = 0 := by
        by_contra hh
        have hmem : (⟨i.val + 1, h⟩ : Fin n) ∈ s := by simp [s, hh]
        have hle := hmax _ hmem
        change i.val + 1 ≤ i.val at hle
        omega
      rw [hzero] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_right hvi
    · rw [dif_neg h, zero_mul] at heq
      exact (mul_eq_zero.mp heq.symm).resolve_right hvi
  · rintro rfl
    refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨⟨0, hn⟩, by simp⟩, ?_⟩
    funext i
    rw [shiftRow hn]
    by_cases h : i.val + 1 < n
    · rw [dif_pos h]
      change (if i.val + 1 = 0 then (1 : ℂ) else 0) = 0 * _
      simp
    · rw [dif_neg h, zero_mul, zero_mul]

theorem shiftEigen (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (m : Fin n) :
    let lam : ℂ := (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (n : ℂ))
    IsEigenvalue (perturbedShift n ((r : ℂ) ^ n)) lam ∧ ‖lam‖ = r := by
  dsimp only
  let t : ℂ := 2 * Real.pi * Complex.I * (m.val : ℂ) / (n : ℂ)
  let lam := (r : ℂ) * Complex.exp t
  change IsEigenvalue (perturbedShift n ((r : ℂ) ^ n)) lam ∧ ‖lam‖ = r
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : lam ^ n = (r : ℂ) ^ n := by
    have he : (n : ℂ) * t = (m.val : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [t]; field_simp
    dsimp [lam]
    rw [mul_pow, ← Complex.exp_nat_mul, he, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  constructor
  · refine ⟨fun i => lam ^ i.val, ⟨⟨0, hn⟩, by simp⟩, ?_⟩
    funext i
    rw [shiftRow hn]
    by_cases h : i.val + 1 < n
    · rw [dif_pos h]
      change lam ^ (i.val + 1) = lam * lam ^ i.val
      rw [pow_succ']
    · rw [dif_neg h]
      have he : i.val + 1 = n := by omega
      change (r : ℂ) ^ n * lam ^ 0 = lam * lam ^ i.val
      rw [pow_zero, mul_one, ← pow_succ', he, hp]
  · have he : t = ((2 * Real.pi * (m.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      dsimp [t]
      push_cast
      ring
    rw [show ‖lam‖ = ‖(r : ℂ) * Complex.exp t‖ from rfl, norm_mul,
      he, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

end OMA.Aux_mo_303773

theorem OMA.solution : type_of% @OMA.S_mo_303773.main := by
  classical
  open OMA.Aux_mo_303773 in
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n k A M hn hM hb hm
    exact ⟨energy hn hM hb hm, eigenBound hM hb hm⟩
  · exact fun d => diagonal d
  · intro n m w X phi mu sigmaSq hn _ _ _ _ hvar hcov
    exact variance w X phi mu sigmaSq hn hvar hcov
  · intro n a b c hn hb hc
    exact ⟨trigBand n a b c, trigEigen n a b c hb hc, trigInjective n a b c hb hc, arcBound n a b c hn⟩
  · intro n hn
    have hp : 0 < n := by omega
    exact ⟨shiftBand n, shiftZero n hp, shiftEigen n hp⟩

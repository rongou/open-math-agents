import OMAStatements.S_mo_201144

open OMA.S_mo_201144
open scoped NNReal

private def rs : ℕ → ℤ
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 1 ∧ ((n + 1) / 2) % 2 = 1 then -rs ((n + 1) / 2) else rs ((n + 1) / 2)

private lemma rs_abs (n : ℕ) : |(rs n : ℝ)| = 1 := by
  have h : rs n = 1 ∨ rs n = -1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => left; simp [rs.eq_1]
      | succ m =>
        have hk : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) one_lt_two
        rw [rs.eq_2]; split_ifs <;> rcases ih _ hk with h1 | h1 <;> [right; left; left; right] <;> simp [h1]
  rcases h with h1 | h1 <;> simp [h1]

private lemma rs_shift : ∀ k ≥ 1, ∀ m < 2 ^ k,
    rs (2 ^ k + m) = if m < 2 ^ (k - 1) then rs m else -rs m := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => intro m hm; interval_cases m <;> simp [rs.eq_1, rs.eq_2]
  | succ k hk ih =>
    intro m hm
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      cases k with | zero => omega | succ k' => simp [pow_succ]; ring
    have hk2 : (2 ^ k + m / 2) % 2 = (m / 2) % 2 := by
      obtain ⟨t, ht⟩ := dvd_pow_self 2 (by omega : k ≠ 0); omega
    rw [show 2 ^ (k + 1) + m = (2 ^ (k + 1) + m - 1) + 1 by omega, rs.eq_2]
    rw [show (2 ^ (k + 1) + m - 1 + 1) / 2 = 2 ^ k + m / 2 by omega,
      show (2 ^ (k + 1) + m - 1 + 1) % 2 = m % 2 by omega, hk2, ih (m / 2) (by omega)]
    cases hm_eq : m with
    | zero =>
      simp [rs.eq_1, show (0 : ℕ) < 2 ^ (k - 1) from pow_pos (by decide) _,
        show (0 : ℕ) < 2 ^ k from pow_pos (by decide) _]
    | succ m0 =>
      have hlt : m0 + 1 < 2 ^ k ↔ (m0 + 1) / 2 < 2 ^ (k - 1) := by omega
      have hdiv : (m0 + 1) / 2 < 2 ^ (k - 1) ↔ m0 + 1 < 2 ^ (k + 1 - 1) := by simp [hlt]
      conv_rhs => rw [rs.eq_2]
      by_cases hp : (m0 + 1) % 2 = 1
      · simp only [hp, true_and, hdiv]; split_ifs <;> simp_all [neg_neg]
      · simp only [show (m0 + 1) % 2 = 0 by omega, hdiv]; split_ifs <;> simp_all

private noncomputable def PQ : ℕ → ℝ → ℂ × ℂ
  | 0, _ => (1, 1)
  | k + 1, x =>
    let p := PQ k x; let e := Complex.exp (Complex.I * ((2 ^ k : ℕ) : ℝ) * x)
    (p.1 + e * p.2, p.1 - e * p.2)

private noncomputable def PQ' : ℕ → ℝ → ℂ × ℂ
  | 0, _ => (0, 0)
  | k + 1, x =>
    let p := PQ k x; let p' := PQ' k x; let e := Complex.exp (Complex.I * ((2 ^ k : ℕ) : ℝ) * x)
    let d := Complex.I * ((2 ^ k : ℕ) : ℝ) * e * p.2 + e * p'.2
    (p'.1 + d, p'.1 - d)

private lemma PQ_sum (k : ℕ) (x : ℝ) :
    (PQ k x).1 = (∑ m ∈ Finset.range (2 ^ k), (rs m : ℂ) * Complex.exp (Complex.I * (m : ℝ) * x)) ∧
    (k = 0 ∨ (PQ k x).2 = ∑ m ∈ Finset.range (2 ^ k),
      ((if m < 2 ^ (k - 1) then rs m else -rs m) : ℂ) * Complex.exp (Complex.I * (m : ℝ) * x)) := by
  induction k with
  | zero => simp [PQ, rs.eq_1]
  | succ k ih =>
    rcases ih with ⟨ihP, ihQ⟩
    refine ⟨?_, Or.inr ?_⟩
    · simp only [PQ, ihP, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
      congr 1
      cases k with
      | zero => simp [PQ]; rw [show (1 : ℕ) = 0 + 1 by rfl, rs.eq_2]; simp [rs.eq_1]
      | succ k' =>
        rcases ihQ with h0 | hQ; · omega
        rw [hQ, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_range] at hm; rw [rs_shift (k' + 1) (by omega) m hm]
        push_cast; rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; congr 2; ring
    · simp only [PQ, ihP, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun m hm => ?_; rw [Finset.mem_range] at hm; simp [hm]
      · cases k with
        | zero => simp [PQ]; rw [show (1 : ℕ) = 0 + 1 by rfl, rs.eq_2]; simp [rs.eq_1]
        | succ k' =>
          rcases ihQ with h0 | hQ; · omega
          rw [hQ, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_range] at hm
          simp only [Nat.add_sub_cancel]
          rw [if_neg (by omega : ¬ (2 ^ (k' + 1) + m < 2 ^ (k' + 1))), rs_shift (k' + 1) (by omega) m hm]
          simp only [Nat.add_sub_cancel]
          split_ifs <;> push_cast <;>
            · simp only [neg_neg, mul_neg, neg_mul]
              rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]; ring_nf

private lemma norm_exp_I_mul_nat (n : ℕ) (x : ℝ) : ‖Complex.exp (Complex.I * (n : ℝ) * x)‖ = 1 := by
  rw [show Complex.I * (n : ℝ) * x = (((n : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma PQ_norm_sq (k : ℕ) (x : ℝ) : ‖(PQ k x).1‖ ^ 2 + ‖(PQ k x).2‖ ^ 2 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp [PQ]; norm_num
  | succ k ih =>
    simp only [PQ]
    have hpar : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
    rw [hpar, norm_mul, norm_exp_I_mul_nat, one_mul, ih]; ring

private lemma PQ_hasDerivAt (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (PQ k t).1) (PQ' k x).1 x ∧ HasDerivAt (fun t => (PQ k t).2) (PQ' k x).2 x := by
  induction k with
  | zero => exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ k ih =>
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((2 ^ k : ℕ) : ℝ) * t))
        (Complex.I * ((2 ^ k : ℕ) : ℝ) * Complex.exp (Complex.I * ((2 ^ k : ℕ) : ℝ) * x)) x := by
      simpa [mul_one, mul_comm] using ((hasDerivAt_id x).ofReal_comp.const_mul
        (Complex.I * ((2 ^ k : ℕ) : ℝ))).cexp
    refine ⟨?_, ?_⟩
    · exact (ih.1.fun_add (hexp.fun_mul ih.2)).congr_deriv (by simp only [PQ'])
    · exact (ih.1.fun_sub (hexp.fun_mul ih.2)).congr_deriv (by simp only [PQ'])

private lemma PQ'_norm_sq (k : ℕ) (x : ℝ) : ‖(PQ' k x).1‖ ^ 2 + ‖(PQ' k x).2‖ ^ 2 ≤ 16 * 8 ^ k := by
  induction k with
  | zero => simp [PQ']
  | succ k ih =>
    simp only [PQ']
    have hpar : ∀ a b : ℂ, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := fun a b => by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_sub]; ring
    rw [hpar]; set e := Complex.exp (Complex.I * ((2 ^ k : ℕ) : ℝ) * x)
    have he : ‖e‖ = 1 := by
      rw [show e = Complex.exp ((((2 ^ k : ℕ) : ℝ) * x : ℝ) * Complex.I) by push_cast [e]; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have htri : ‖Complex.I * ((2 ^ k : ℕ) : ℝ) * e * (PQ k x).2 + e * (PQ' k x).2‖ ≤
        (2 : ℝ) ^ k * ‖(PQ k x).2‖ + ‖(PQ' k x).2‖ := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖Complex.I * ((2 ^ k : ℕ) : ℝ) * e * (PQ k x).2‖ = (2 : ℝ) ^ k * ‖(PQ k x).2‖ := by
        simp [he]
      have h2 : ‖e * (PQ' k x).2‖ = ‖(PQ' k x).2‖ := by simp [he]
      rw [h1, h2]
    have hsq : ‖Complex.I * ((2 ^ k : ℕ) : ℝ) * e * (PQ k x).2 + e * (PQ' k x).2‖ ^ 2 ≤
        2 * ((2 : ℝ) ^ k * ‖(PQ k x).2‖) ^ 2 + 2 * ‖(PQ' k x).2‖ ^ 2 := by
      have h0 := norm_nonneg (Complex.I * ((2 ^ k : ℕ) : ℝ) * e * (PQ k x).2 + e * (PQ' k x).2)
      nlinarith [sq_nonneg ((2 : ℝ) ^ k * ‖(PQ k x).2‖ - ‖(PQ' k x).2‖)]
    have hQ : ‖(PQ k x).2‖ ^ 2 ≤ 2 ^ (k + 1) := by have := PQ_norm_sq k x; nlinarith [sq_nonneg ‖(PQ k x).1‖]
    have h8 : (8 : ℝ) ^ (k + 1) = 8 * 8 ^ k := by ring
    have h4 : ((2 : ℝ) ^ k) ^ 2 * 2 ^ (k + 1) = 2 * 8 ^ k := by
      rw [pow_succ]
      calc ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k * 2) = 2 * ((2 : ℝ) ^ k) ^ 3 := by ring
        _ = 2 * ((2 : ℝ) ^ 3) ^ k := by congr 1; rw [← pow_mul, mul_comm, pow_mul]
        _ = 2 * 8 ^ k := by norm_num
    nlinarith [sq_nonneg ‖(PQ' k x).1‖, sq_nonneg ‖(PQ' k x).2‖]

private noncomputable def S (j : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (16 ^ j), (rs m : ℝ) * Real.sin (((16 ^ j + m : ℕ) : ℝ) * x)

private noncomputable def T (j : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (16 ^ j), Real.sin (((16 ^ j + m : ℕ) : ℝ) * x)

private lemma S_eq_im (j : ℕ) (x : ℝ) :
    S j x = (Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * x) * (PQ (4 * j) x).1).im := by
  have h16 : (16 : ℕ) ^ j = 2 ^ (4 * j) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
  rw [(PQ_sum (4 * j) x).1, Finset.mul_sum, Complex.im_sum, S, h16]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  have harg : Complex.I * ((2 ^ (4 * j) : ℕ) : ℝ) * x + Complex.I * (m : ℝ) * x =
      ((((2 ^ (4 * j) + m : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, add_zero, zero_add]

private lemma P4_norm_le (j : ℕ) (x : ℝ) : ‖(PQ (4 * j) x).1‖ ≤ 2 * (4 : ℝ) ^ j := by
  have hPQ := PQ_norm_sq (4 * j) x
  have h4 : (2 : ℝ) ^ (4 * j + 1) = 2 * ((4 : ℝ) ^ j) ^ 2 := by
    rw [pow_succ', show 4 * j = 2 * (2 * j) by ring, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← pow_mul]
    rw [mul_comm 2 j, pow_mul]
  have hsq : ‖(PQ (4 * j) x).1‖ ^ 2 ≤ (2 * (4 : ℝ) ^ j) ^ 2 := by
    nlinarith [sq_nonneg ‖(PQ (4 * j) x).2‖, sq_nonneg ((4 : ℝ) ^ j)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma S_bound (j : ℕ) (x : ℝ) : |S j x| ≤ 2 * (4 : ℝ) ^ j := by
  rw [S_eq_im]; exact (Complex.abs_im_le_norm _).trans <|
    by rw [norm_mul, norm_exp_I_mul_nat, one_mul]; exact P4_norm_le j x

private lemma S_lip (j : ℕ) (x y : ℝ) : |S j x - S j y| ≤ 6 * (64 : ℝ) ^ j * |x - y| := by
  let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t) * (PQ (4 * j) t).1
  have hF : ∀ t : ℝ, HasDerivAt F
      (Complex.I * ((16 ^ j : ℕ) : ℝ) * Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t) *
        (PQ (4 * j) t).1 + Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t) * (PQ' (4 * j) t).1) t := fun t => by
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * u))
        (Complex.I * ((16 ^ j : ℕ) : ℝ) * Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t)) t := by
      simpa [mul_one, mul_comm] using ((hasDerivAt_id t).ofReal_comp.const_mul
        (Complex.I * ((16 ^ j : ℕ) : ℝ))).cexp
    exact (hexp.fun_mul (PQ_hasDerivAt (4 * j) t).1).congr_deriv (by ring)
  have hbound : ∀ t : ℝ, ‖Complex.I * ((16 ^ j : ℕ) : ℝ) * Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t) *
      (PQ (4 * j) t).1 + Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t) * (PQ' (4 * j) t).1‖ ≤
      6 * (64 : ℝ) ^ j := fun t => by
    refine (norm_add_le _ _).trans ?_
    have hP' : ‖(PQ' (4 * j) t).1‖ ≤ 4 * (64 : ℝ) ^ j := by
      have hPQ' := PQ'_norm_sq (4 * j) t
      have h8 : (8 : ℝ) ^ (4 * j) = ((64 : ℝ) ^ j) ^ 2 := by
        rw [show 4 * j = 2 * (2 * j) by ring, pow_mul, show (8 : ℝ) ^ 2 = 64 by norm_num, ← pow_mul]
        rw [mul_comm 2 j, pow_mul]
      have hsq : ‖(PQ' (4 * j) t).1‖ ^ 2 ≤ (4 * (64 : ℝ) ^ j) ^ 2 := by nlinarith [sq_nonneg ‖(PQ' (4 * j) t).2‖]
      exact le_of_sq_le_sq hsq (by positivity)
    have he : ‖Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t)‖ = 1 := by
      rw [show Complex.I * ((16 ^ j : ℕ) : ℝ) * t = ((((16 ^ j : ℕ) : ℝ) * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have h1 : ‖Complex.I * ((16 ^ j : ℕ) : ℝ) * Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t) *
        (PQ (4 * j) t).1‖ = (16 : ℝ) ^ j * ‖(PQ (4 * j) t).1‖ := by
      rw [norm_mul, norm_mul, norm_mul, he, mul_one, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]; norm_cast
    have h2 : ‖Complex.exp (Complex.I * ((16 ^ j : ℕ) : ℝ) * t) * (PQ' (4 * j) t).1‖ =
        ‖(PQ' (4 * j) t).1‖ := by rw [norm_mul, he, one_mul]
    rw [h1, h2]
    have h64 : (16 : ℝ) ^ j * (2 * (4 : ℝ) ^ j) = 2 * (64 : ℝ) ^ j := by
      rw [show (64 : ℝ) = 16 * 4 by norm_num, mul_pow]; ring
    nlinarith [P4_norm_le j t, show (0 : ℝ) ≤ (16 : ℝ) ^ j by positivity]
  rw [S_eq_im j x, S_eq_im j y, ← Complex.sub_im]
  have hmv := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => hbound t) (Set.mem_univ y) (Set.mem_univ x)
  exact (Complex.abs_im_le_norm _).trans (hmv.trans_eq (by rw [Real.norm_eq_abs]))

private noncomputable def aSeq (n : ℕ) : ℝ :=
  let j := Nat.log 16 n
  if 16 ^ j ≤ n ∧ n < 2 * 16 ^ j then (rs (n - 16 ^ j) : ℝ) * (1 / 32 : ℝ) ^ j else 0

private lemma aSeq_eq (j m : ℕ) (hm : m < 16 ^ j) :
    aSeq (16 ^ j + m) = (rs m : ℝ) * (1 / 32 : ℝ) ^ j := by
  have h1 : 16 ^ j ≤ 16 ^ j + m := Nat.le_add_right _ _
  have h2 : 16 ^ j + m < 16 ^ (j + 1) := by
    calc 16 ^ j + m < 16 ^ j + 16 ^ j := by omega
      _ ≤ 16 ^ j * 16 := by omega
      _ = 16 ^ (j + 1) := (pow_succ _ _).symm
  have hlog : Nat.log 16 (16 ^ j + m) = j := (Nat.log_eq_iff (Or.inr ⟨by decide, by positivity⟩)).mpr ⟨h1, h2⟩
  simp only [aSeq]; rw [hlog, if_pos ⟨h1, by omega⟩, Nat.add_sub_cancel_left]

private lemma aSeq_zero_of_ge {j n : ℕ} (h1 : 2 * 16 ^ j ≤ n) (h2 : n < 16 ^ (j + 1)) : aSeq n = 0 := by
  have hlog : Nat.log 16 n = j := (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr ⟨by omega, h2⟩
  simp only [aSeq]; rw [hlog, if_neg (by omega)]

private lemma sum_range_pow16 (u : ℕ → ℝ) (J : ℕ) :
    ∑ n ∈ Finset.range (16 ^ J - 1), (if aSeq (n + 1) = 0 then 0 else u (n + 1)) =
    ∑ j ∈ Finset.range J, ∑ m ∈ Finset.range (16 ^ j), (if aSeq (16 ^ j + m) = 0 then 0 else u (16 ^ j + m)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h16J : 1 ≤ 16 ^ J := Nat.one_le_pow _ _ (by decide)
    have hpow : 16 ^ (J + 1) - 1 = (16 ^ J - 1) + (16 ^ J + 14 * 16 ^ J) := by rw [pow_succ']; omega
    rw [hpow, Finset.sum_range_add, ih, Finset.sum_range_add, Finset.sum_range_succ]; congr 1
    have hzero : ∑ x ∈ Finset.range (14 * 16 ^ J),
        (if aSeq ((16 ^ J - 1) + (16 ^ J + x) + 1) = 0 then 0
          else u ((16 ^ J - 1) + (16 ^ J + x) + 1)) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        rw [Finset.mem_range] at hx
        have hge : 2 * 16 ^ J ≤ (16 ^ J - 1) + (16 ^ J + x) + 1 := by omega
        have hlt : (16 ^ J - 1) + (16 ^ J + x) + 1 < 16 ^ (J + 1) := by rw [pow_succ']; omega
        rw [if_pos (aSeq_zero_of_ge hge hlt)]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (16 ^ J - 1) + m + 1 = 16 ^ J + m by omega]

private lemma summable_of_le_abs_aSeq (u : ℕ → ℝ) (hu : ∀ n, |u n| ≤ |aSeq (n + 1)|) : Summable u := by
  refine Summable.of_norm <| summable_of_sum_range_le (fun _ => norm_nonneg _) (c := 2) fun N => ?_
  have h1 : ∑ n ∈ Finset.range N, ‖u n‖ ≤ ∑ n ∈ Finset.range N, |aSeq (n + 1)| :=
    Finset.sum_le_sum fun n _ => by simpa [Real.norm_eq_abs] using hu n
  have hN : N ≤ 16 ^ (N + 1) - 1 := by have : N + 1 < 16 ^ (N + 1) := Nat.lt_pow_self (by decide); omega
  have h2 : ∑ n ∈ Finset.range N, |aSeq (n + 1)| ≤ ∑ n ∈ Finset.range (16 ^ (N + 1) - 1), |aSeq (n + 1)| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun _ _ _ => abs_nonneg _
  have h3 : ∑ n ∈ Finset.range (16 ^ (N + 1) - 1), |aSeq (n + 1)| = ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ j := by
    have hL : ∑ n ∈ Finset.range (16 ^ (N + 1) - 1), |aSeq (n + 1)| =
        ∑ n ∈ Finset.range (16 ^ (N + 1) - 1), (if aSeq (n + 1) = 0 then 0 else |aSeq (n + 1)|) :=
      Finset.sum_congr rfl fun n _ => by split_ifs with h <;> simp [h]
    rw [hL, sum_range_pow16 (fun k => |aSeq k|) (N + 1)]; refine Finset.sum_congr rfl fun j _ => ?_
    have hR : ∑ m ∈ Finset.range (16 ^ j), (if aSeq (16 ^ j + m) = 0 then 0 else |aSeq (16 ^ j + m)|) =
        ∑ _ ∈ Finset.range (16 ^ j), (1 / 32 : ℝ) ^ j := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm; rw [aSeq_eq j m hm]
      have hne : (rs m : ℝ) * (1 / 32 : ℝ) ^ j ≠ 0 := mul_ne_zero (fun h0 => by
        have := rs_abs m; rw [h0, abs_zero] at this; norm_num at this) (pow_ne_zero _ (by norm_num))
      rw [if_neg hne, abs_mul, rs_abs, one_mul, abs_of_nonneg (by positivity)]
    rw [hR, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show ((16 ^ j : ℕ) : ℝ) * (1 / 32 : ℝ) ^ j = (1 / 2 : ℝ) ^ j by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num]
  have h4 : ∑ j ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hgs : ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (N + 1) := by ring
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N + 1) := by positivity
    linarith
  linarith

private lemma tsum_eq_blocks (u B : ℕ → ℝ) (hu : ∀ n, |u n| ≤ |aSeq (n + 1)|)
    (hB : ∀ j, ∑ m ∈ Finset.range (16 ^ j), u (16 ^ j + m - 1) = B j) (hS : Summable B) :
    HasSum u (∑' j, B j) := by
  have hsum := summable_of_le_abs_aSeq u hu
  suffices h : ∑' n, u n = ∑' j, B j by rw [← h]; exact hsum.hasSum
  have hsub : Filter.Tendsto (fun J => ∑ n ∈ Finset.range (16 ^ J - 1), u n) Filter.atTop (nhds (∑' n, u n)) := by
    refine hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_atTop_atTop.mpr fun M => ⟨M + 1, fun J hJ => ?_⟩)
    have hlt : M + 1 < 16 ^ J := lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide)); omega
  have hblock : ∀ J, ∑ n ∈ Finset.range (16 ^ J - 1), u n = ∑ j ∈ Finset.range J, B j := fun J => by
    have hL : ∑ n ∈ Finset.range (16 ^ J - 1), u n =
        ∑ n ∈ Finset.range (16 ^ J - 1), (if aSeq (n + 1) = 0 then 0 else u (n + 1 - 1)) :=
      Finset.sum_congr rfl fun n _ => by
        split_ifs with h0
        · have hle := hu n; rw [h0, abs_zero] at hle; exact abs_nonpos_iff.mp hle
        · simp
    rw [hL, sum_range_pow16 (fun k => u (k - 1)) J]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hB j]; refine Finset.sum_congr rfl fun m hm => ?_; rw [Finset.mem_range] at hm
    have hne : aSeq (16 ^ j + m) ≠ 0 := by
      rw [aSeq_eq j m hm]
      exact mul_ne_zero (fun h0 => by have := rs_abs m; rw [h0, abs_zero] at this; norm_num at this)
        (pow_ne_zero _ (by norm_num))
    rw [if_neg hne]
  simp_rw [hblock] at hsub; exact tendsto_nhds_unique hsub hS.hasSum.tendsto_sum_nat

private noncomputable def fFun (x : ℝ) : ℝ := ∑' j : ℕ, (1 / 32 : ℝ) ^ j * S j x
private noncomputable def gFun (x : ℝ) : ℝ := ∑' j : ℕ, (1 / 32 : ℝ) ^ j * T j x

private lemma fFun_summable (x : ℝ) : Summable fun j => (1 / 32 : ℝ) ^ j * S j x := by
  refine Summable.of_norm_bounded (g := fun j => 2 * (1 / 8 : ℝ) ^ j)
    (Summable.mul_left 2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / 32 : ℝ) ^ j * |S j x| ≤ (1 / 32 : ℝ) ^ j * (2 * (4 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (S_bound j x) (by positivity)
    _ = 2 * (1 / 8 : ℝ) ^ j := by rw [← mul_assoc, mul_comm ((1/32 : ℝ)^j) 2, mul_assoc, ← mul_pow]; norm_num

private lemma gFun_summable (x : ℝ) : Summable fun j => (1 / 32 : ℝ) ^ j * T j x := by
  refine Summable.of_norm_bounded (g := fun j => (1 / 2 : ℝ) ^ j)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun j => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have hT : |T j x| ≤ (16 : ℝ) ^ j := (Finset.abs_sum_le_sum_abs _ _).trans <| by
    calc ∑ m ∈ Finset.range (16 ^ j), |Real.sin (((16 ^ j + m : ℕ) : ℝ) * x)|
        ≤ ∑ _ ∈ Finset.range (16 ^ j), (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_sin_le_one _
      _ = (16 : ℝ) ^ j := by simp
  calc (1 / 32 : ℝ) ^ j * |T j x| ≤ (1 / 32 : ℝ) ^ j * (16 : ℝ) ^ j := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = (1 / 2 : ℝ) ^ j := by rw [← mul_pow]; norm_num

private lemma fFun_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => aSeq (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) (fFun x) := by
  refine tsum_eq_blocks _ _ (fun n => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (fun j => ?_) (fFun_summable x)
  simp only [S, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_; rw [Finset.mem_range] at hm
  rw [Nat.sub_add_cancel (le_trans (Nat.one_le_pow _ _ (by decide)) (Nat.le_add_right _ _)), aSeq_eq j m hm]; ring

private lemma gFun_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => |aSeq (n + 1)| * Real.sin (((n + 1 : ℕ) : ℝ) * x)) (gFun x) := by
  refine tsum_eq_blocks _ _ (fun n => by rw [abs_mul, abs_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (fun j => ?_) (gFun_summable x)
  simp only [T, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_; rw [Finset.mem_range] at hm
  rw [Nat.sub_add_cancel (le_trans (Nat.one_le_pow _ _ (by decide)) (Nat.le_add_right _ _)),
    aSeq_eq j m hm, abs_mul, rs_abs, one_mul, abs_of_nonneg (by positivity)]

private lemma holderWith_iff {C r : ℝ≥0} {f : ℝ → ℝ} :
    HolderWith C r f ↔ ∀ x y : ℝ, |f x - f y| ≤ (C : ℝ) * |x - y| ^ (r : ℝ) := by
  simp only [HolderWith, edist_dist, Real.dist_eq]
  refine forall₂_congr fun x y => ?_
  have hr1 : ENNReal.ofReal |x - y| ^ (r : ℝ) = ENNReal.ofReal (|x - y| ^ (r : ℝ)) :=
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (x - y)) r.coe_nonneg
  rw [hr1, ← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]

private lemma fFun_abs_le (x : ℝ) : |fFun x| ≤ 16 / 7 := by
  have h := norm_tsum_le_tsum_norm (fFun_summable x).norm
  have h2 : ∑' j, ‖(1 / 32 : ℝ) ^ j * S j x‖ ≤ ∑' j, 2 * (1 / 8 : ℝ) ^ j := by
    refine Summable.tsum_le_tsum (fun j => ?_) (fFun_summable x).norm
      (Summable.mul_left 2 (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / 32 : ℝ) ^ j * |S j x| ≤ (1 / 32 : ℝ) ^ j * (2 * (4 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (S_bound j x) (by positivity)
      _ = 2 * (1 / 8 : ℝ) ^ j := by rw [← mul_assoc, mul_comm ((1/32 : ℝ)^j) 2, mul_assoc, ← mul_pow]; norm_num
  have hgeom : ∑' j : ℕ, 2 * (1 / 8 : ℝ) ^ j = 16 / 7 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  exact (Real.norm_eq_abs _ ▸ h).trans (h2.trans hgeom.le)

private lemma fFun_memHolder : MemHolder (3 / 4 : ℝ≥0) fFun := by
  refine ⟨32, holderWith_iff.mpr fun x y => ?_⟩
  have h34 : ((3 / 4 : ℝ≥0) : ℝ) = 3 / 4 := by norm_num
  have h32' : ((32 : ℝ≥0) : ℝ) = 32 := by norm_num
  rw [h34, h32']
  by_cases hxy0 : x = y
  · subst hxy0; simp
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy0)
  by_cases h1 : 1 ≤ |x - y|
  · have hrpow : 1 ≤ |x - y| ^ (3 / 4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    calc |fFun x - fFun y| ≤ |fFun x| + |fFun y| := abs_sub _ _
      _ ≤ 32 / 7 := by linarith [fFun_abs_le x, fFun_abs_le y]
      _ ≤ 32 * |x - y| ^ (3 / 4 : ℝ) := by nlinarith
  · have h1' : |x - y| < 1 := lt_of_not_ge h1
    have hex : ∃ J : ℕ, (1 / 16 : ℝ) ^ (J + 1) ≤ |x - y| :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1) |>.eventually (eventually_le_nhds hpos)).exists
    let J := Nat.find hex
    have hJlo : (1 / 16 : ℝ) ^ (J + 1) ≤ |x - y| := Nat.find_spec hex
    have hJhi : |x - y| < (1 / 16 : ℝ) ^ J := by
      cases hJ : Nat.find hex with
      | zero => simpa [J, hJ] using h1'
      | succ J' =>
        by_contra hle; have hJ' : J = J' + 1 := hJ; rw [hJ'] at hle
        have hle' : (1 / 16 : ℝ) ^ (J' + 1) ≤ |x - y| := le_of_not_gt hle
        exact Nat.find_min hex (by rw [hJ]; exact Nat.lt_succ_self J') hle'
    have hdiff : fFun x - fFun y = ∑' j, (1 / 32 : ℝ) ^ j * (S j x - S j y) := by
      rw [fFun, fFun, ← (fFun_summable x).tsum_sub (fFun_summable y)]; congr 1; ext j; ring
    have hsumdiff : Summable (fun j => (1 / 32 : ℝ) ^ j * (S j x - S j y)) := by
      simpa [mul_sub] using (fFun_summable x).sub (fFun_summable y)
    rw [hdiff, ← hsumdiff.sum_add_tsum_nat_add (J + 1)]
    have hhead : |∑ j ∈ Finset.range (J + 1), (1 / 32 : ℝ) ^ j * (S j x - S j y)| ≤ 12 * |x - y| ^ (3 / 4 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range (J + 1), |(1 / 32 : ℝ) ^ j * (S j x - S j y)| ≤ 6 * |x - y| * (2 : ℝ) ^ j := fun j _ => by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (1 / 32 : ℝ) ^ j * |S j x - S j y| ≤ (1 / 32 : ℝ) ^ j * (6 * (64 : ℝ) ^ j * |x - y|) :=
              mul_le_mul_of_nonneg_left (S_lip j x y) (by positivity)
          _ = 6 * |x - y| * (2 : ℝ) ^ j := by
              rw [show (1 / 32 : ℝ) ^ j * (6 * (64 : ℝ) ^ j * |x - y|) =
                6 * |x - y| * ((1 / 32 : ℝ) ^ j * (64 : ℝ) ^ j) by ring, ← mul_pow]; norm_num
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
      have hgeom : (2 ^ (J + 1) - 1 : ℝ) / (2 - 1) ≤ 2 * (2 : ℝ) ^ J := by rw [pow_succ']; linarith
      have hr14 : |x - y| ^ (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by
        calc |x - y| ^ (1 / 4 : ℝ) ≤ ((1 / 16 : ℝ) ^ J) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hpos.le hJhi.le (by norm_num)
          _ = (((1 / 2 : ℝ) ^ 4) ^ J) ^ (1 / 4 : ℝ) := by norm_num
          _ = (((1 / 2 : ℝ) ^ J) ^ 4) ^ (1 / 4 : ℝ) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = (1 / 2 : ℝ) ^ J := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hsplit : |x - y| = |x - y| ^ (1 / 4 : ℝ) * |x - y| ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hpos]; norm_num
      calc 6 * |x - y| * ((2 ^ (J + 1) - 1) / (2 - 1)) ≤ 6 * |x - y| * (2 * (2 : ℝ) ^ J) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 12 * ((2 : ℝ) ^ J * |x - y| ^ (1 / 4 : ℝ)) * |x - y| ^ (3 / 4 : ℝ) := by
            nth_rw 1 [hsplit]; ring
        _ ≤ 12 * ((2 : ℝ) ^ J * (1 / 2 : ℝ) ^ J) * |x - y| ^ (3 / 4 : ℝ) := by gcongr
        _ = 12 * |x - y| ^ (3 / 4 : ℝ) := by rw [← mul_pow]; norm_num
    have htail : |∑' k, (1 / 32 : ℝ) ^ (k + (J + 1)) * (S (k + (J + 1)) x - S (k + (J + 1)) y)| ≤
        5 * |x - y| ^ (3 / 4 : ℝ) := by
      have hst : Summable fun k => (1 / 32 : ℝ) ^ (k + (J + 1)) * (S (k + (J + 1)) x - S (k + (J + 1)) y) := by
        simpa [add_comm] using (summable_nat_add_iff (J + 1)).mpr hsumdiff
      have h2 : ∑' k, ‖(1 / 32 : ℝ) ^ (k + (J + 1)) * (S (k + (J + 1)) x - S (k + (J + 1)) y)‖ ≤
          ∑' k, (4 * (1 / 8 : ℝ) ^ (J + 1)) * (1 / 8 : ℝ) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) hst.norm
          (Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have hSb : |S (k + (J + 1)) x - S (k + (J + 1)) y| ≤ 4 * (4 : ℝ) ^ (k + (J + 1)) :=
          (abs_sub _ _).trans (by linarith [S_bound (k + (J + 1)) x, S_bound (k + (J + 1)) y])
        calc (1 / 32 : ℝ) ^ (k + (J + 1)) * |S (k + (J + 1)) x - S (k + (J + 1)) y|
            ≤ (1 / 32 : ℝ) ^ (k + (J + 1)) * (4 * (4 : ℝ) ^ (k + (J + 1))) :=
              mul_le_mul_of_nonneg_left hSb (by positivity)
          _ = (4 * (1 / 8 : ℝ) ^ (J + 1)) * (1 / 8 : ℝ) ^ k := by
              rw [show (1 / 32 : ℝ) ^ (k + (J + 1)) * (4 * (4 : ℝ) ^ (k + (J + 1))) =
                4 * ((1 / 32 : ℝ) * 4) ^ (k + (J + 1)) by rw [mul_pow]; ring]
              rw [show ((1 / 32 : ℝ) * 4) = 1 / 8 by norm_num, pow_add]; ring
      have hgeom : ∑' k : ℕ, (4 * (1 / 8 : ℝ) ^ (J + 1)) * (1 / 8 : ℝ) ^ k = (32 / 7 : ℝ) * (1 / 8 : ℝ) ^ (J + 1) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      have hr34 : (1 / 8 : ℝ) ^ (J + 1) ≤ |x - y| ^ (3 / 4 : ℝ) := by
        have h16 : (1 / 8 : ℝ) ^ (J + 1) = ((1 / 16 : ℝ) ^ (J + 1)) ^ (3 / 4 : ℝ) := by
          rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast,
            show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [h16]; exact Real.rpow_le_rpow (by positivity) hJlo (by norm_num)
      have h32 : (32 / 7 : ℝ) * (1 / 8 : ℝ) ^ (J + 1) ≤ 5 * |x - y| ^ (3 / 4 : ℝ) := by
        have h0 : 0 ≤ (1 / 8 : ℝ) ^ (J + 1) := by positivity
        linarith
      exact ((Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hst.norm).trans h2).trans (hgeom.le.trans h32)
    have h0 : 0 ≤ |x - y| ^ (3 / 4 : ℝ) := by positivity
    exact (abs_add_le _ _).trans (by linarith)

private lemma T_dirichlet (j : ℕ) {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi) : |T j x| ≤ Real.pi / x := by
  have hsin_pos : 0 < Real.sin (x / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have htele : 2 * Real.sin (x / 2) * T j x =
      Real.cos (((16 : ℝ) ^ j + ((0 : ℕ) : ℝ) - 1 / 2) * x) -
      Real.cos (((16 : ℝ) ^ j + ((16 ^ j : ℕ) : ℝ) - 1 / 2) * x) := by
    rw [T, Finset.mul_sum]
    have hterm : ∀ m ∈ Finset.range (16 ^ j),
        2 * Real.sin (x / 2) * Real.sin (((16 ^ j + m : ℕ) : ℝ) * x) =
        Real.cos (((16 : ℝ) ^ j + (m : ℝ) - 1 / 2) * x) -
        Real.cos (((16 : ℝ) ^ j + ((m + 1 : ℕ) : ℝ) - 1 / 2) * x) := fun m _ => by
      have h := Real.cos_sub_cos (((16 : ℝ) ^ j + (m : ℝ) - 1 / 2) * x)
        (((16 : ℝ) ^ j + ((m + 1 : ℕ) : ℝ) - 1 / 2) * x)
      have h1 : (((16 : ℝ) ^ j + (m : ℝ) - 1 / 2) * x + ((16 : ℝ) ^ j + ((m + 1 : ℕ) : ℝ) - 1 / 2) * x) / 2 =
          ((16 ^ j + m : ℕ) : ℝ) * x := by push_cast; ring
      have h2 : (((16 : ℝ) ^ j + (m : ℝ) - 1 / 2) * x - ((16 : ℝ) ^ j + ((m + 1 : ℕ) : ℝ) - 1 / 2) * x) / 2 =
          -(x / 2) := by push_cast; ring
      rw [h1, h2, Real.sin_neg] at h; linarith
    rw [Finset.sum_congr rfl hterm]
    exact Finset.sum_range_sub' (fun m : ℕ => Real.cos (((16 : ℝ) ^ j + (m : ℝ) - 1 / 2) * x)) (16 ^ j)
  have hbd : |2 * Real.sin (x / 2) * T j x| ≤ 2 := by
    rw [htele]
    have hc1 := Real.abs_cos_le_one (((16 : ℝ) ^ j + ((0 : ℕ) : ℝ) - 1 / 2) * x)
    have hc2 := Real.abs_cos_le_one (((16 : ℝ) ^ j + ((16 ^ j : ℕ) : ℝ) - 1 / 2) * x)
    exact (abs_sub _ _).trans (by linarith)
  have hmul : x / Real.pi ≤ Real.sin (x / 2) := by
    have h := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith)
    have hdiv : (2 / Real.pi) * (x / 2) = x / Real.pi := by field_simp
    linarith
  have hT : |T j x| ≤ 1 / Real.sin (x / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hsin_pos] at hbd
    rw [le_div_iff₀ hsin_pos]; linarith
  have hinv : 1 / Real.sin (x / 2) ≤ Real.pi / x := by
    rw [div_le_div_iff₀ hsin_pos hx0, one_mul, mul_comm]; exact (div_le_iff₀ Real.pi_pos).mp hmul
  exact hT.trans hinv

private lemma gFun_lower_at (J : ℕ) (x : ℝ) (hx : x = Real.pi / (4 * (16 : ℝ) ^ J)) :
    (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ J ≤ gFun x := by
  have hx0 : 0 < x := by rw [hx]; positivity
  have hxpi : x ≤ Real.pi := by
    rw [hx]; exact div_le_self Real.pi_pos.le (by have : (1 : ℝ) ≤ (16 : ℝ) ^ J := one_le_pow₀ (by norm_num); linarith)
  have hsum := gFun_summable x
  rw [gFun, ← hsum.sum_add_tsum_nat_add (J + 1), Finset.sum_range_succ]
  have hprev : 0 ≤ ∑ j ∈ Finset.range J, (1 / 32 : ℝ) ^ j * T j x := by
    refine Finset.sum_nonneg fun j hj => mul_nonneg (by positivity) ?_
    rw [Finset.mem_range] at hj
    refine Finset.sum_nonneg fun m hm => Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [Finset.mem_range] at hm
    have hpow : 2 * 16 ^ j ≤ 16 ^ J := by
      have : 16 ^ (j + 1) ≤ 16 ^ J := Nat.pow_le_pow_right (by decide) hj
      rw [pow_succ'] at this; omega
    have hnat : ((16 ^ j + m : ℕ) : ℝ) ≤ (16 : ℝ) ^ J := by exact_mod_cast (by omega : 16 ^ j + m ≤ 16 ^ J)
    calc ((16 ^ j + m : ℕ) : ℝ) * x ≤ (16 : ℝ) ^ J * (Real.pi / (4 * (16 : ℝ) ^ J)) :=
          hx ▸ mul_le_mul_of_nonneg_right hnat hx0.le
      _ = Real.pi / 4 := by field_simp
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  have hmain : Real.sqrt 2 / 2 * (1 / 2 : ℝ) ^ J ≤ (1 / 32 : ℝ) ^ J * T J x := by
    have hterm : ∀ m ∈ Finset.range (16 ^ J), Real.sqrt 2 / 2 ≤ Real.sin (((16 ^ J + m : ℕ) : ℝ) * x) := fun m hm => by
      rw [Finset.mem_range] at hm
      have hlo : Real.pi / 4 ≤ ((16 ^ J + m : ℕ) : ℝ) * x := by
        have : (16 : ℝ) ^ J ≤ ((16 ^ J + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
        calc Real.pi / 4 = (16 : ℝ) ^ J * (Real.pi / (4 * (16 : ℝ) ^ J)) := by field_simp
          _ ≤ ((16 ^ J + m : ℕ) : ℝ) * x := hx ▸ mul_le_mul_of_nonneg_right this hx0.le
      have hhi : ((16 ^ J + m : ℕ) : ℝ) * x ≤ Real.pi / 2 := by
        have hlt : ((16 ^ J + m : ℕ) : ℝ) ≤ 2 * (16 : ℝ) ^ J := by exact_mod_cast (by omega : 16 ^ J + m ≤ 2 * 16 ^ J)
        calc ((16 ^ J + m : ℕ) : ℝ) * x ≤ (2 * (16 : ℝ) ^ J) * (Real.pi / (4 * (16 : ℝ) ^ J)) :=
              hx ▸ mul_le_mul_of_nonneg_right hlt hx0.le
          _ = Real.pi / 2 := by field_simp; ring
      rw [← Real.sin_pi_div_four]
      exact Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hhi⟩ hlo
    have hT : (16 : ℝ) ^ J * (Real.sqrt 2 / 2) ≤ T J x := by
      calc (16 : ℝ) ^ J * (Real.sqrt 2 / 2) = ∑ _ ∈ Finset.range (16 ^ J), Real.sqrt 2 / 2 := by simp
        _ ≤ T J x := Finset.sum_le_sum hterm
    calc Real.sqrt 2 / 2 * (1 / 2 : ℝ) ^ J = ((1 / 32 : ℝ) * 16) ^ J * (Real.sqrt 2 / 2) := by norm_num; ring
      _ = (1 / 32 : ℝ) ^ J * ((16 : ℝ) ^ J * (Real.sqrt 2 / 2)) := by rw [mul_pow, mul_assoc]
      _ ≤ (1 / 32 : ℝ) ^ J * T J x := mul_le_mul_of_nonneg_left hT (by positivity)
  have htail : -(4 / 31 * (1 / 2 : ℝ) ^ J) ≤ ∑' k, (1 / 32 : ℝ) ^ (k + (J + 1)) * T (k + (J + 1)) x := by
    have hst : Summable fun k => (1 / 32 : ℝ) ^ (k + (J + 1)) * T (k + (J + 1)) x := by
      simpa [add_comm] using (summable_nat_add_iff (J + 1)).mpr hsum
    have hpx : Real.pi / x = 4 * (16 : ℝ) ^ J := by rw [hx]; field_simp
    have hbd : ∑' k, ‖(1 / 32 : ℝ) ^ (k + (J + 1)) * T (k + (J + 1)) x‖ ≤
        ∑' k, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ J * (1 / 32 : ℝ) ^ k := by
      refine Summable.tsum_le_tsum (fun k => ?_) hst.norm
        (Summable.mul_left _ (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hTd := (T_dirichlet (k + (J + 1)) hx0 hxpi).trans_eq hpx
      have h12 : (1 / 32 : ℝ) ^ J * (16 : ℝ) ^ J = (1 / 2 : ℝ) ^ J := by rw [← mul_pow]; norm_num
      calc (1 / 32 : ℝ) ^ (k + (J + 1)) * |T (k + (J + 1)) x|
          ≤ (1 / 32 : ℝ) ^ (k + (J + 1)) * (4 * (16 : ℝ) ^ J) := mul_le_mul_of_nonneg_left hTd (by positivity)
        _ = (1 / 8 : ℝ) * ((1 / 32 : ℝ) ^ J * (16 : ℝ) ^ J) * (1 / 32 : ℝ) ^ k := by rw [pow_add, pow_succ']; ring
        _ = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ J * (1 / 32 : ℝ) ^ k := by rw [h12]
    have hgeom : ∑' k : ℕ, (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ J * (1 / 32 : ℝ) ^ k = 4 / 31 * (1 / 2 : ℝ) ^ J := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    exact neg_le_of_abs_le ((Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hst.norm).trans (hbd.trans hgeom.le))
  have h14 : (1.4 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hpowpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201144.main) := by
  intro hmain
  obtain ⟨β, hβ1, _, hprop⟩ := hmain (3 / 4 : ℝ≥0) (by norm_num) (by norm_num)
  obtain ⟨g, hg, C, hC⟩ := hprop aSeq fFun fFun_hasSum fFun_memHolder
  have hgeq : ∀ x, g x = gFun x := fun x => (hg x).unique (gFun_hasSum x)
  have hg0 : g 0 = 0 := by rw [hgeq, gFun]; simp [T]
  have hβ_real : (1 / 4 : ℝ) < (β : ℝ) := by
    have h34 : ((3 / 4 : ℝ≥0) : ℝ) = 3 / 4 := by norm_num
    linarith
  have hratio : (2 : ℝ) ^ (1 - 4 * (β : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have htend : Filter.Tendsto (fun J : ℕ =>
      ((C : ℝ) * (Real.pi / 4) ^ (β : ℝ)) * ((2 : ℝ) ^ (1 - 4 * (β : ℝ))) ^ J) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio).const_mul
      ((C : ℝ) * (Real.pi / 4) ^ (β : ℝ))
  obtain ⟨J, hJ⟩ := (htend.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  let x := Real.pi / (4 * (16 : ℝ) ^ J)
  have hholder := holderWith_iff.mp hC x 0
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hlow : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ J ≤ g x := (gFun_lower_at J x rfl).trans_eq (hgeq x).symm
  rw [hg0, sub_zero, sub_zero, abs_of_pos hxpos, abs_of_pos (lt_of_lt_of_le (by positivity) hlow)] at hholder
  have hrpow : x ^ (β : ℝ) = (Real.pi / 4) ^ (β : ℝ) * ((2 : ℝ) ^ (-4 * (β : ℝ))) ^ J := by
    have hx_eq : x = (Real.pi / 4) * ((16 : ℝ) ^ (-1 : ℝ)) ^ J := by
      dsimp [x]; rw [Real.rpow_neg_one, inv_pow]; ring
    rw [hx_eq, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hcomb : (2 : ℝ) ^ J * ((2 : ℝ) ^ (-4 * (β : ℝ))) ^ J = ((2 : ℝ) ^ (1 - 4 * (β : ℝ))) ^ J := by
    rw [← mul_pow]; nth_rw 1 [← Real.rpow_one (2 : ℝ)]; rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hholder) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ J)
  have hleft : (2 : ℝ) ^ J * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ J) = 1 / 2 := by
    rw [← mul_assoc, mul_comm ((2 : ℝ) ^ J) (1 / 2), mul_assoc, ← mul_pow]; norm_num
  have hright : (2 : ℝ) ^ J * ((C : ℝ) * x ^ (β : ℝ)) =
      ((C : ℝ) * (Real.pi / 4) ^ (β : ℝ)) * ((2 : ℝ) ^ (1 - 4 * (β : ℝ))) ^ J := by
    rw [hrpow, ← hcomb]; ring
  linarith

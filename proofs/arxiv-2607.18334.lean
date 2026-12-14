import OMAStatements.S_arxiv_2607_18334

/-!
# Signed circulants at the Ramanujan bound

Proof of arXiv:2607.18334: for even `n ≥ 10`, the signed adjacency matrix `signedAdj n` of the
circulant graph `C_n(1, 2)` (weight `+1` on step-1 edges and `(-1)^i` on step-2 edges `{i, i+2}`)
has spectral radius exactly `2√2`.

For the upper bound, expanding `∑ i, (A *ᵥ x) i ^ 2` reveals that all cross terms between the
step-1 and step-2 neighbors cancel after index shifts on `Fin n`, leaving
`∑ i, (x (i + 1) + x (i - 1)) ^ 2 + ∑ i, (x (i + 2) + x (i - 2)) ^ 2 ≤ 8 * ∑ i, x i ^ 2`.
For the lower bound, the alternating vector `v i = 1` (even `i`) and `v i = √2 - 1` (odd `i`)
is a nonzero eigenvector with eigenvalue `2√2`.
-/

namespace OMA.S_arxiv_2607_18334

private def sgn {n : ℕ} (i : Fin n) : ℝ := (-1 : ℝ) ^ (i : ℕ)

private lemma q1 {n : ℕ} (i : Fin n) : sgn i ^ 2 = 1 := by
  simp [sgn, ← pow_mul]

private lemma q2 {n : ℕ} [NeZero n] : (2 : Fin n) = 1 + 1 := by
  ext; simp [Fin.val_add]

private lemma q3 {n : ℕ} [NeZero n] : (3 : Fin n) = 2 + 1 := by
  ext; simp [Fin.val_add]

private lemma q4 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i + 1) = -sgn i := by
  unfold sgn
  have hval : ((i + 1 : Fin n) : ℕ) = ((i : ℕ) + 1) % n := by
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega)]
  rw [hval]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Nat.mod_eq_of_lt h, pow_succ]; ring
  · have hi : (i : ℕ) + 1 = n := by omega
    rw [hi, Nat.mod_self, pow_zero]
    obtain ⟨k, hk⟩ := hn_even
    have hi_odd : Odd (i : ℕ) := ⟨k - 1, by omega⟩
    rw [hi_odd.neg_one_pow]; norm_num

private lemma q5 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i - 1) = -sgn i := by
  have h := q4 hn_even hn (i - 1)
  rw [sub_add_cancel] at h
  linarith

private lemma q6 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i + 2) = sgn i := by
  rw [q2, ← add_assoc, q4 hn_even hn, q4 hn_even hn, neg_neg]

private lemma q7 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i - 2) = sgn i := by
  have h := q6 hn_even hn (i - 2)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma q8 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (i : Fin n) :
    sgn (i + 3) = -sgn i := by
  rw [q3, ← add_assoc, q4 hn_even hn, q6 hn_even hn]

private lemma q9 {n : ℕ} [NeZero n] (hn : 10 ≤ n) (i j : Fin n) :
    (j : ℕ) = ((i : ℕ) + 1) % n ↔ j = i + 1 := by
  simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 1 < n by omega)]

private lemma q10 {n : ℕ} [NeZero n] (hn : 10 ≤ n) (i j : Fin n) :
    (j : ℕ) = ((i : ℕ) + 2) % n ↔ j = i + 2 := by
  simp [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt (show 2 < n by omega)]

private lemma q11 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n)
    (x : Fin n → ℝ) (i : Fin n) :
    (signedAdj n).mulVec x i = (x (i + 1) + x (i - 1)) + sgn i * (x (i + 2) + x (i - 2)) := by
  simp only [Matrix.mulVec, dotProduct, signedAdj]
  have h1 : ∀ j : Fin n, ((j : ℕ) = ((i : ℕ) + 1) % n) ↔ j = i + 1 :=
    q9 hn i
  have h2 : ∀ j : Fin n, ((i : ℕ) = ((j : ℕ) + 1) % n) ↔ j = i - 1 := fun j => by
    rw [q9 hn j i]
    exact ⟨fun h => eq_sub_of_add_eq h.symm, fun h => by rw [h, sub_add_cancel]⟩
  have h3 : ∀ j : Fin n, ((j : ℕ) = ((i : ℕ) + 2) % n) ↔ j = i + 2 :=
    q10 hn i
  have h4 : ∀ j : Fin n, ((i : ℕ) = ((j : ℕ) + 2) % n) ↔ j = i - 2 := fun j => by
    rw [q10 hn j i]
    exact ⟨fun h => eq_sub_of_add_eq h.symm, fun h => by rw [h, sub_add_cancel]⟩
  simp_rw [h1, h2, h3, h4, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  change x (i + 1) + x (i - 1) + sgn i * x (i + 2) + sgn (i - 2) * x (i - 2) = _
  rw [q7 hn_even hn i]
  ring

private lemma q12 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (sgn i * x (i + 1) * x (i + 2) + sgn i * x (i - 1) * x (i - 2)) = 0 := by
  rw [Finset.sum_add_distrib]
  have hshift :
      ∑ i : Fin n, sgn i * x (i - 1) * x (i - 2) =
      ∑ i : Fin n, sgn (i + 3) * x ((i + 3) - 1) * x ((i + 3) - 2) :=
    (Equiv.sum_comp (Equiv.addRight (3 : Fin n)) (fun i => sgn i * x (i - 1) * x (i - 2))).symm
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [q8 hn_even hn i]
  have ha : (i + 3 : Fin n) - 1 = i + 2 := by
    rw [q3, ← add_assoc, add_sub_cancel_right]
  have hb : (i + 3 : Fin n) - 2 = i + 1 := by
    rw [q3, q2]; abel
  rw [ha, hb]
  ring

private lemma q13 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (sgn i * x (i + 1) * x (i - 2) + sgn i * x (i - 1) * x (i + 2)) = 0 := by
  rw [Finset.sum_add_distrib]
  have hshift :
      ∑ i : Fin n, sgn i * x (i - 1) * x (i + 2) =
      ∑ i : Fin n, sgn (i - 1) * x ((i - 1) - 1) * x ((i - 1) + 2) := by
    have := (Equiv.sum_comp (Equiv.addRight (-1 : Fin n))
      (fun i => sgn i * x (i - 1) * x (i + 2))).symm
    simpa [sub_eq_add_neg] using this
  rw [hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [q5 hn_even hn i]
  have ha : (i - 1 : Fin n) - 1 = i - 2 := by
    rw [q2]; abel
  have hb : (i - 1 : Fin n) + 2 = i + 1 := by
    rw [q2]; abel
  rw [ha, hb]
  ring

private lemma q14 {n : ℕ} [NeZero n] (x : Fin n → ℝ) (k : Fin n) :
    ∑ i : Fin n, x (i + k) ^ 2 = ∑ i : Fin n, x i ^ 2 :=
  Equiv.sum_comp (Equiv.addRight k) (fun i => x i ^ 2)

private lemma q15 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n)
    (x : Fin n → ℝ) :
    ∑ i : Fin n, ((signedAdj n).mulVec x i) ^ 2 ≤ 8 * ∑ i : Fin n, x i ^ 2 := by
  have hexpand : ∀ i : Fin n, ((signedAdj n).mulVec x i) ^ 2 =
      (x (i + 1) + x (i - 1)) ^ 2 + (x (i + 2) + x (i - 2)) ^ 2 +
      2 * (sgn i * x (i + 1) * x (i + 2) + sgn i * x (i - 1) * x (i - 2)) +
      2 * (sgn i * x (i + 1) * x (i - 2) + sgn i * x (i - 1) * x (i + 2)) := by
    intro i
    rw [q11 hn_even hn x i]
    have hs := q1 i
    nlinarith
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [q12 hn_even hn x, q13 hn_even hn x, mul_zero, add_zero, add_zero]
  have hle1 : ∑ i : Fin n, (x (i + 1) + x (i - 1)) ^ 2 ≤
      ∑ i : Fin n, (2 * x (i + 1) ^ 2 + 2 * x (i - 1) ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x (i + 1) - x (i - 1))]
  have hle2 : ∑ i : Fin n, (x (i + 2) + x (i - 2)) ^ 2 ≤
      ∑ i : Fin n, (2 * x (i + 2) ^ 2 + 2 * x (i - 2) ^ 2) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x (i + 2) - x (i - 2))]
  have hs1 : ∑ i : Fin n, (2 * x (i + 1) ^ 2 + 2 * x (i - 1) ^ 2) = 4 * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hm1 : ∑ i : Fin n, x (i - 1) ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      simpa [sub_eq_add_neg] using q14 x (-1)
    rw [q14 x 1, hm1]; ring
  have hs2 : ∑ i : Fin n, (2 * x (i + 2) ^ 2 + 2 * x (i - 2) ^ 2) = 4 * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hm2 : ∑ i : Fin n, x (i - 2) ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      simpa [sub_eq_add_neg] using q14 x (-2)
    rw [q14 x 2, hm2]; ring
  linarith

private lemma abs_le_of_mem_spectrum {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (signedAdj n)) : |μ| ≤ 2 * √2 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨x, hx_ne, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hAx : (signedAdj n).mulVec x = μ • x := by
    ext i
    have hi := congr_fun hMx i
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hbound := q15 hn_even hn x
  have hnorm_eq : ∑ i : Fin n, ((signedAdj n).mulVec x i) ^ 2 = μ ^ 2 * ∑ i : Fin n, x i ^ 2 := by
    rw [hAx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hnorm_eq] at hbound
  have hpos : 0 < ∑ i : Fin n, x i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ 0 := Function.ne_iff.mp hx_ne
    exact Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩
  have hμ_sq : μ ^ 2 ≤ 8 := by nlinarith
  have h2sq : (2 * √2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hnonneg : 0 ≤ 2 * √2 := by positivity
  rw [← sq_abs] at hμ_sq
  nlinarith [abs_nonneg μ]

private noncomputable def q16 (n : ℕ) : Fin n → ℝ :=
  fun i => if Even (i : ℕ) then 1 else √2 - 1

private lemma q17 {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n)
    (i : Fin n) :
    (signedAdj n).mulVec (q16 n) i = (2 * √2) * q16 n i := by
  rw [q11 hn_even hn]
  have hparity : ∀ j : Fin n, Even (j : ℕ) ↔ sgn j = 1 := fun j => by
    unfold sgn
    constructor
    · intro hj; exact hj.neg_one_pow
    · intro h
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      rw [hodd.neg_one_pow] at h
      norm_num at h
  have h1 : Even ((i + 1 : Fin n) : ℕ) ↔ ¬Even (i : ℕ) := by
    rw [hparity, hparity, q4 hn_even hn]
    rcases sq_eq_one_iff.mp (q1 i) with hs | hs <;> simp [hs] <;> norm_num
  have h2 : Even ((i - 1 : Fin n) : ℕ) ↔ ¬Even (i : ℕ) := by
    rw [hparity, hparity, q5 hn_even hn]
    rcases sq_eq_one_iff.mp (q1 i) with hs | hs <;> simp [hs] <;> norm_num
  have h3 : Even ((i + 2 : Fin n) : ℕ) ↔ Even (i : ℕ) := by
    rw [hparity, hparity, q6 hn_even hn]
  have h4 : Even ((i - 2 : Fin n) : ℕ) ↔ Even (i : ℕ) := by
    rw [hparity, hparity, q7 hn_even hn]
  unfold q16
  by_cases hi : Even (i : ℕ)
  · have hs : sgn i = 1 := (hparity i).mp hi
    simp only [hi, h1, h2, h3, h4, not_true_eq_false, ↓reduceIte, hs]
    ring
  · have hs : sgn i = -1 := by
      rw [Nat.not_even_iff_odd] at hi
      exact hi.neg_one_pow
    simp only [hi, h1, h2, h3, h4, not_false_eq_true, ↓reduceIte, hs]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith

private lemma two_sqrt_two_mem_spectrum {n : ℕ} [NeZero n] (hn_even : Even n) (hn : 10 ≤ n) :
    2 * √2 ∈ spectrum ℝ (signedAdj n) := by
  rw [spectrum.mem_iff]
  intro hunit
  obtain ⟨u, hu⟩ := hunit
  have hv_ne : q16 n ≠ 0 := by
    intro hzero
    have h0 := congr_fun hzero 0
    simp [q16] at h0
  have hMv : (algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (2 * √2) - signedAdj n).mulVec
      (q16 n) = 0 := by
    ext i
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [q17 hn_even hn i]
    ring
  have hzero : q16 n = 0 := by
    calc q16 n
        = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec (q16 n) := (Matrix.one_mulVec _).symm
      _ = (u.inv * u.val).mulVec (q16 n) := by rw [u.inv_val]
      _ = u.inv.mulVec (u.val.mulVec (q16 n)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = u.inv.mulVec 0 := by rw [hu, hMv]
      _ = 0 := Matrix.mulVec_zero _
  exact hv_ne hzero

end OMA.S_arxiv_2607_18334

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_18334.main := by
  intro n hn_even hn
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun μ hμ => OMA.S_arxiv_2607_18334.abs_le_of_mem_spectrum hn_even hn hμ,
    ⟨2 * √2, OMA.S_arxiv_2607_18334.two_sqrt_two_mem_spectrum hn_even hn,
      abs_of_nonneg (by positivity)⟩⟩

import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: PFR-free sharp shift-derivative reduction (`R5`)

For any probability distribution `p` on `(Finset (Fin n), symmDiff) ≅ 𝔽₂ⁿ` with Shannon entropy
`H(p)`, mean Hamming weight `I(p) = ∑_S |S| p(S)`, and self-convolution
`(p * p)(D) = ∑_A p(A) p(A ∆ D)`:

1. **PFR-Free Hamming Doubling Inequality** (proved unconditionally here via a single Gibbs
   inequality against the coordinatewise conditional product prior `Q(D, A)`):
   `2 · H(p) - H(p * p) ≤ 4 · I(p)`.
   This directly sharpens the doubling multiplier in `R3` from `2 K = 50` down to `1` without
   invoking Entropic PFR.
2. For any Boolean function `f : (Fin n → Bool) → Bool` and shift `a : Fin n → Bool`, define the
   multiplicative shift derivative `shiftDeriv f a x := (f x == f (fun i => xor (x i) (a i)))`
   (so `sgn (shiftDeriv f a x) = sgn (f x) * sgn (f (x ⊕ a))`). Its expected squared Fourier
   spectrum over uniform `a` equals `(f̂² * f̂²)`.
3. Combining (1) with:
   * `H1` (**Shift-Derivative Gross-LSI Inequality**, proved unconditionally in `R5.H1`):
     `H(f̂² * f̂²) - E_a[H(f̂^{(a)}²)] ≤ (2 / ln 2) · I(f)`, and
   * `H2` (**Shift-Derivative Entropy Sub-Doubling**):
     `∃ C₂, ∀ n f, E_a[H(f̂^{(a)}²)] - H(f̂²) ≤ C₂ · I(f)`
   immediately yields the full Friedgut–Kalai FEI conjecture with constant `4 + 2 / ln 2 + C₂`.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R5

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Shift-Derivative Gross-LSI Inequality, proved unconditionally in `R5.H1`)**:
For every Boolean function `f`, the mutual information between a uniform shift `a` and the Fourier
spectrum of `f^{(a)}(x) = (f x == f (x ⊕ a))` satisfies
`H(f̂² * f̂²) - E_a[H(f̂^{(a)}²)] ≤ (2 / ln 2) · I(f)`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∑ D : Finset (Fin n),
      (∑ A : Finset (Fin n), fourier f A ^ 2 * fourier f (symmDiff A D) ^ 2) *
        Real.logb 2 (1 / (∑ A : Finset (Fin n), fourier f A ^ 2 * fourier f (symmDiff A D) ^ 2))) -
    (∑ a : Fin n → Bool, spectralEntropy (fun x => f x == f (fun i => xor (x i) (a i)))) / (2 : ℝ) ^ n
    ≤ (2 / Real.log 2) * totalInfluence f

/-- **Hypothesis 2 (Shift-Derivative Entropy Sub-Doubling)**:
There exists a universal constant `C₂` such that for every Boolean function `f`,
`E_a[H(f̂^{(a)}²)] - H(f̂²) ≤ C₂ · I(f)`. -/
def H2 : Prop :=
  ∃ C₂ : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∑ a : Fin n → Bool, spectralEntropy (fun x => f x == f (fun i => xor (x i) (a i)))) / (2 : ℝ) ^ n -
      spectralEntropy f
    ≤ C₂ * totalInfluence f

lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

lemma sum_insertNth {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x : Fin (n + 1) → Bool, F x =
      ∑ y : Fin n → Bool, (F (Fin.insertNth i false y) + F (Fin.insertNth i true y)) := by
  let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun p => Fin.insertNth (α := fun _ => Bool) i p.1 p.2
      invFun := fun x => (x i, fun j => x (i.succAbove j))
      left_inv := fun ⟨b, y⟩ => by
        dsimp only
        refine Prod.ext (Fin.insertNth_apply_same (α := fun _ => Bool) i b y) ?_
        ext j
        exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b y j
      right_inv := fun x => by
        dsimp only
        ext j
        refine Fin.succAboveCases i ?_ ?_ j
        · exact Fin.insertNth_apply_same (α := fun _ => Bool) i (x i) (fun k => x (i.succAbove k))
        · intro k
          exact Fin.insertNth_apply_succAbove (α := fun _ => Bool) i (x i)
            (fun k => x (i.succAbove k)) k }
  rw [← Equiv.sum_comp e F, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  change F (Fin.insertNth i true y) + F (Fin.insertNth i false y) = _
  ring

private lemma prod_chi_sum_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∑ x : Fin n → Bool, (∏ i ∈ S, sgn (x i)) = 0 := by
  obtain ⟨i, hi⟩ := hS
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [sum_insertNth i]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hfalse : ∏ j ∈ S, sgn (Fin.insertNth (α := fun _ => Bool) i false y j) =
        sgn false * ∏ j ∈ S.erase i, sgn (Fin.insertNth (α := fun _ => Bool) i false y j) := by
      rw [← Finset.mul_prod_erase S _ hi, Fin.insertNth_apply_same]
    have htrue : ∏ j ∈ S, sgn (Fin.insertNth (α := fun _ => Bool) i true y j) =
        sgn true * ∏ j ∈ S.erase i, sgn (Fin.insertNth (α := fun _ => Bool) i true y j) := by
      rw [← Finset.mul_prod_erase S _ hi, Fin.insertNth_apply_same]
    have hrest :
        ∏ j ∈ S.erase i, sgn (Fin.insertNth (α := fun _ => Bool) i false y j) =
        ∏ j ∈ S.erase i, sgn (Fin.insertNth (α := fun _ => Bool) i true y j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rw [hfalse, htrue, hrest]
    simp [sgn]

private lemma parseval {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have h1 : ∀ S : Finset (Fin n), fourier f S ^ 2 =
      (∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * (∏ i ∈ S, sgn (x i) * sgn (y i))) / (2 : ℝ) ^ (2 * n) := by
    intro S
    unfold OMA.S_wpc_entropy_influence_conjecture.fourier
    rw [mul_pow, one_div_pow, ← pow_mul, mul_comm n 2, one_div_mul_eq_div, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [h1, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hinner : ∀ x : Fin n → Bool,
      ∑ S : Finset (Fin n), ∑ y : Fin n → Bool,
        sgn (f x) * sgn (f y) * (∏ i ∈ S, sgn (x i) * sgn (y i)) = (2 : ℝ) ^ n := by
    intro x
    rw [Finset.sum_comm]
    have hprod : ∀ y : Fin n → Bool,
        ∑ S : Finset (Fin n), sgn (f x) * sgn (f y) * (∏ i ∈ S, sgn (x i) * sgn (y i)) =
          if y = x then (2 : ℝ) ^ n else 0 := by
      intro y
      rw [← Finset.mul_sum]
      have hsub : ∑ S : Finset (Fin n), ∏ i ∈ S, sgn (x i) * sgn (y i) =
          ∏ i : Fin n, (sgn (x i) * sgn (y i) + 1) := by
        simpa [Finset.prod_const_one, mul_one] using
          (Fintype.prod_add (fun i : Fin n => sgn (x i) * sgn (y i)) (fun _ => (1 : ℝ))).symm
      rw [hsub]
      split_ifs with hyx
      · subst hyx
        have hfx : sgn (f y) * sgn (f y) = 1 := by rw [← sq, sgn_sq]
        have h2 : ∏ i : Fin n, (sgn (y i) * sgn (y i) + 1) = (2 : ℝ) ^ n := by
          have hterm : ∀ i : Fin n, sgn (y i) * sgn (y i) + 1 = 2 := fun i => by
            rw [← sq, sgn_sq]; norm_num
          simp [hterm]
        rw [hfx, h2, one_mul]
      · have hne : ∃ i : Fin n, x i ≠ y i := by
          by_contra hall; push Not at hall; exact hyx (funext fun i => (hall i).symm)
        obtain ⟨i, hi⟩ := hne
        have hzero : sgn (x i) * sgn (y i) + 1 = 0 := by
          cases hx : x i <;> cases hy : y i <;> simp_all [sgn]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, mul_zero]
    simp_rw [hprod]
    simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add, ← two_mul]
  exact div_self (by positivity)

/-- Elementary 1-bit conditional entropy bound: for every `q ∈ [0, 1]`,
`2 q (1 - q) + q² log₂((q² + (1-q)²) / q²) + (1-q)² log₂((q² + (1-q)²) / (1-q)²) ≤ 4 q`. -/
private lemma one_bit_cond_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    2 * q * (1 - q) +
      q ^ 2 * Real.logb 2 ((q ^ 2 + (1 - q) ^ 2) / q ^ 2) +
      (1 - q) ^ 2 * Real.logb 2 ((q ^ 2 + (1 - q) ^ 2) / (1 - q) ^ 2)
    ≤ 4 * q := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsum_le1 : q ^ 2 + (1 - q) ^ 2 ≤ 1 := by nlinarith
  have hsum_pos : 0 < q ^ 2 + (1 - q) ^ 2 := by nlinarith
  -- Bound the third term: `(1 - q)² log₂(1 + q² / (1 - q)²) ≤ q² / ln 2`.
  have hterm3 : (1 - q) ^ 2 * Real.logb 2 ((q ^ 2 + (1 - q) ^ 2) / (1 - q) ^ 2) ≤
      q ^ 2 / Real.log 2 := by
    by_cases hq_eq1 : q = 1
    · subst hq_eq1; simp; positivity
    · have h1q_pos : 0 < 1 - q := by linarith [lt_of_le_of_ne hq1 hq_eq1]
      have harg_pos : 0 < (q ^ 2 + (1 - q) ^ 2) / (1 - q) ^ 2 := by positivity
      have hln : Real.log ((q ^ 2 + (1 - q) ^ 2) / (1 - q) ^ 2) ≤ q ^ 2 / (1 - q) ^ 2 := by
        have h1 := Real.log_le_sub_one_of_pos harg_pos
        have h2 : (q ^ 2 + (1 - q) ^ 2) / (1 - q) ^ 2 - 1 = q ^ 2 / (1 - q) ^ 2 := by
          field_simp [ne_of_gt h1q_pos]; ring
        linarith
      rw [Real.logb, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      calc (1 - q) ^ 2 * Real.log ((q ^ 2 + (1 - q) ^ 2) / (1 - q) ^ 2)
          ≤ (1 - q) ^ 2 * (q ^ 2 / (1 - q) ^ 2) := mul_le_mul_of_nonneg_left hln (sq_nonneg _)
        _ = q ^ 2 := by field_simp [ne_of_gt h1q_pos]
  -- Bound the second term: `q² log₂((q² + (1 - q)²) / q²) ≤ q / ln 2`.
  have hterm2 : q ^ 2 * Real.logb 2 ((q ^ 2 + (1 - q) ^ 2) / q ^ 2) ≤ q / Real.log 2 := by
    by_cases hq_eq0 : q = 0
    · subst hq_eq0; simp
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_eq0)
      have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
      have h1 : (q ^ 2 + (1 - q) ^ 2) / q ^ 2 ≤ 1 / q ^ 2 :=
        div_le_div_of_nonneg_right hsum_le1 (sq_nonneg q)
      have hln1 : Real.log ((q ^ 2 + (1 - q) ^ 2) / q ^ 2) ≤ Real.log (1 / q ^ 2) :=
        Real.log_le_log (by positivity) h1
      have hln2 : Real.log (1 / q ^ 2) = 4 * Real.log (1 / Real.sqrt q) := by
        have hpow : (1 / Real.sqrt q) ^ 4 = 1 / q ^ 2 := by
          rw [one_div_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hq0]
        rw [← hpow, Real.log_pow]
        norm_num
      have hln3 : Real.log (1 / Real.sqrt q) ≤ 1 / Real.sqrt q - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hquad : q * (1 / Real.sqrt q - 1) ≤ 1 / 4 := by
        have hsq : q * (1 / Real.sqrt q - 1) = Real.sqrt q - q := by
          have hqdiv : q / Real.sqrt q = Real.sqrt q := by
            rw [div_eq_iff (ne_of_gt hsq_pos)]
            exact (Real.mul_self_sqrt hq0).symm
          rw [mul_sub, mul_one, mul_one_div, hqdiv]
        have hsq2 : q = Real.sqrt q ^ 2 := (Real.sq_sqrt hq0).symm
        nlinarith [sq_nonneg (Real.sqrt q - 1 / 2)]
      rw [Real.logb, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      calc q ^ 2 * Real.log ((q ^ 2 + (1 - q) ^ 2) / q ^ 2)
          ≤ q ^ 2 * (4 * (1 / Real.sqrt q - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg q)
            linarith
        _ = 4 * q * (q * (1 / Real.sqrt q - 1)) := by ring
        _ ≤ 4 * q * (1 / 4) := mul_le_mul_of_nonneg_left hquad (by positivity)
        _ = q := by ring
  -- Combine: `2 q (1 - q) + q² / ln 2 ≤ 2 q` and `q / ln 2 ≤ 2 q` since `ln 2 > 1/2`.
  have h12 : q ^ 2 / Real.log 2 ≤ 2 * q ^ 2 := by
    rw [div_le_iff₀ hlog2_pos]; nlinarith [sq_nonneg q]
  have h22 : q / Real.log 2 ≤ 2 * q := by
    rw [div_le_iff₀ hlog2_pos]; nlinarith
  linarith

/-- **PFR-Free Hamming Doubling Inequality**:
For any probability distribution `p` on `(Finset (Fin n), symmDiff)`,
`2 · H(p) - H(p * p) ≤ 4 · ∑_S |S| p(S)`. -/
theorem doubling_hamming_bound {n : ℕ} (p : Finset (Fin n) → ℝ)
    (hp0 : ∀ S, 0 ≤ p S) (hp1 : ∑ S : Finset (Fin n), p S = 1) :
    2 * (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) -
      (∑ D : Finset (Fin n),
        (∑ A : Finset (Fin n), p A * p (symmDiff A D)) *
          Real.logb 2 (1 / (∑ A : Finset (Fin n), p A * p (symmDiff A D))))
    ≤ 4 * ∑ S : Finset (Fin n), (S.card : ℝ) * p S := by
  let conv : Finset (Fin n) → ℝ := fun D => ∑ A : Finset (Fin n), p A * p (symmDiff A D)
  let q : Fin n → ℝ := fun i => ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), p S
  have hq0 : ∀ i, 0 ≤ q i := fun i => Finset.sum_nonneg fun _ _ => hp0 _
  have hq1 : ∀ i, q i ≤ 1 := fun i => by
    calc q i ≤ ∑ S : Finset (Fin n), p S := Finset.sum_le_univ_sum_of_nonneg hp0
      _ = 1 := hp1
  have h1q : ∀ i, 1 - q i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S), p S := by
    intro i
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
      (p := fun S : Finset (Fin n) => i ∈ S) (f := p)
    linarith [hp1]
  have hq_sum : ∑ i : Fin n, q i = ∑ S : Finset (Fin n), (S.card : ℝ) * p S := by
    dsimp [q]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by
      ext i; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  -- Define coordinatewise conditional prior `Q_i(D, A)` and its product `Q(D, A)`.
  let denom : Fin n → ℝ := fun i => q i ^ 2 + (1 - q i) ^ 2
  have hdenom_pos : ∀ i, 0 < denom i := fun i => by
    dsimp [denom]; nlinarith [hq0 i, hq1 i]
  let Qcoord : Fin n → Finset (Fin n) → Finset (Fin n) → ℝ := fun i D A =>
    if i ∈ D then (1 / 2 : ℝ)
    else if i ∈ A then q i ^ 2 / denom i
    else (1 - q i) ^ 2 / denom i
  let Q : Finset (Fin n) → Finset (Fin n) → ℝ := fun D A => ∏ i : Fin n, Qcoord i D A
  have hQcoord_nn : ∀ i D A, 0 ≤ Qcoord i D A := fun i D A => by
    dsimp [Qcoord]
    split_ifs
    · positivity
    · exact div_nonneg (sq_nonneg _) (hdenom_pos i).le
    · exact div_nonneg (sq_nonneg _) (hdenom_pos i).le
  have hQ_nn : ∀ D A, 0 ≤ Q D A := fun D A => Finset.prod_nonneg fun i _ => hQcoord_nn i D A
  have hQ_sum : ∀ D : Finset (Fin n), ∑ A : Finset (Fin n), Q D A = 1 := by
    intro D
    dsimp [Q]
    have h1 : ∀ A : Finset (Fin n),
        ∏ i : Fin n, Qcoord i D A =
          (∏ i ∈ A, (if i ∈ D then (1 / 2 : ℝ) else q i ^ 2 / denom i)) *
          (∏ i ∈ Aᶜ, (if i ∈ D then (1 / 2 : ℝ) else (1 - q i) ^ 2 / denom i)) := by
      intro A
      rw [← Finset.prod_mul_prod_compl A (fun i => Qcoord i D A)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => by
          dsimp [Qcoord]; split_ifs with hD <;> simp
      · refine Finset.prod_congr rfl fun i hi => by
          have hni : i ∉ A := Finset.mem_compl.mp hi
          dsimp [Qcoord]; split_ifs with hD <;> simp
    simp_rw [h1]
    rw [← Fintype.prod_add]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hD
    · norm_num
    · rw [← add_div]; exact div_self (ne_of_gt (hdenom_pos i))
  -- Symmetry bijection `(D, A) ↦ (A, A ∆ D)`.
  let hsymm_inv : Finset (Fin n) → (Finset (Fin n)) ≃ (Finset (Fin n)) := fun A =>
    { toFun := fun D => symmDiff A D
      invFun := fun B => symmDiff A B
      left_inv := fun D => by
        ext i; simp only [Finset.mem_symmDiff]; tauto
      right_inv := fun B => by
        ext i; simp only [Finset.mem_symmDiff]; tauto }
  have hconv_nn : ∀ D, 0 ≤ conv D := fun D =>
    Finset.sum_nonneg fun A _ => mul_nonneg (hp0 A) (hp0 _)
  have hconv_sum : ∑ D : Finset (Fin n), conv D = 1 := by
    dsimp [conv]
    rw [Finset.sum_comm]
    have hinner : ∀ A : Finset (Fin n), ∑ D : Finset (Fin n), p A * p (symmDiff A D) = p A := by
      intro A
      rw [← Finset.mul_sum]
      have := Equiv.sum_comp (hsymm_inv A) p
      change p A * (∑ D : Finset (Fin n), p ((hsymm_inv A) D)) = p A
      rw [this, hp1, mul_one]
    simp_rw [hinner]; exact hp1
  -- Support positivity: if `p A * p (A ∆ D) > 0`, then `conv D > 0` and `Qcoord i D A > 0`.
  have hpos_imp : ∀ D A, 0 < p A * p (symmDiff A D) →
      0 < conv D ∧ ∀ i, 0 < Qcoord i D A := by
    intro D A hpos
    have hpA : 0 < p A := by
      by_contra h; push Not at h
      have h0 : p A = 0 := le_antisymm h (hp0 A)
      rw [h0, zero_mul] at hpos; exact lt_irrefl 0 hpos
    have hconv_pos : 0 < conv D := by
      have hle := Finset.single_le_sum (f := fun A' => p A' * p (symmDiff A' D))
        (fun A' _ => mul_nonneg (hp0 A') (hp0 _)) (Finset.mem_univ A)
      exact lt_of_lt_of_le hpos hle
    refine ⟨hconv_pos, fun i => ?_⟩
    dsimp [Qcoord]
    split_ifs with hD hA
    · positivity
    · have hqi : p A ≤ q i :=
        Finset.single_le_sum (f := p) (fun _ _ => hp0 _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)
      exact div_pos (sq_pos_of_pos (lt_of_lt_of_le hpA hqi)) (hdenom_pos i)
    · have h1qi : p A ≤ 1 - q i := by
        rw [h1q i]
        exact Finset.single_le_sum (f := p) (fun _ _ => hp0 _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hA⟩)
      exact div_pos (sq_pos_of_pos (lt_of_lt_of_le hpA h1qi)) (hdenom_pos i)
  -- Step 1: Gibbs' inequality `∑_{D, A} J(D, A) log₂(1 / J(D, A)) ≤ ∑_{D, A} J(D, A) log₂(1 / (conv D * Q D A))`.
  have hGibbs :
      ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (p A * p (symmDiff A D)) * Real.logb 2 (1 / (p A * p (symmDiff A D))) ≤
      ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (p A * p (symmDiff A D)) * Real.logb 2 (1 / (conv D * Q D A)) := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hterm : ∀ D A : Finset (Fin n),
        (p A * p (symmDiff A D)) * Real.logb 2 (1 / (p A * p (symmDiff A D))) -
        (p A * p (symmDiff A D)) * Real.logb 2 (1 / (conv D * Q D A)) ≤
        (conv D * Q D A - p A * p (symmDiff A D)) / Real.log 2 := by
      intro D A
      set u := p A * p (symmDiff A D)
      set v := conv D * Q D A
      have hu0 : 0 ≤ u := mul_nonneg (hp0 A) (hp0 _)
      have hv0 : 0 ≤ v := mul_nonneg (hconv_nn D) (hQ_nn D A)
      by_cases hu : u = 0
      · rw [hu]; simp; positivity
      · have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu)
        obtain ⟨hcp, hqp⟩ := hpos_imp D A hupos
        have hvpos : 0 < v := mul_pos hcp (Finset.prod_pos fun i _ => hqp i)
        have hdiff : u * Real.logb 2 (1 / u) - u * Real.logb 2 (1 / v) =
            (u * Real.log (v / u)) / Real.log 2 := by
          rw [Real.logb, Real.logb, Real.log_div one_ne_zero (ne_of_gt hupos),
            Real.log_div one_ne_zero (ne_of_gt hvpos), Real.log_one,
            Real.log_div (ne_of_gt hvpos) (ne_of_gt hupos)]
          ring
        rw [hdiff]
        refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
        have hle := Real.log_le_sub_one_of_pos (div_pos hvpos hupos)
        have hmul := mul_le_mul_of_nonneg_left hle hupos.le
        have hcancel : u * (v / u - 1) = v - u := by field_simp [ne_of_gt hupos]
        linarith
    have hsum_le :
        ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          ((p A * p (symmDiff A D)) * Real.logb 2 (1 / (p A * p (symmDiff A D))) -
           (p A * p (symmDiff A D)) * Real.logb 2 (1 / (conv D * Q D A))) ≤
        ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (conv D * Q D A - p A * p (symmDiff A D)) / Real.log 2 :=
      Finset.sum_le_sum fun D _ => Finset.sum_le_sum fun A _ => hterm D A
    have hrhs_zero :
        ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (conv D * Q D A - p A * p (symmDiff A D)) / Real.log 2 = 0 := by
      simp_rw [← Finset.sum_div, Finset.sum_sub_distrib]
      have hR : ∑ D : Finset (Fin n), ∑ A : Finset (Fin n), conv D * Q D A = 1 := by
        simp_rw [← Finset.mul_sum, hQ_sum, mul_one]; exact hconv_sum
      have hJ : ∑ D : Finset (Fin n), ∑ A : Finset (Fin n), p A * p (symmDiff A D) = 1 := hconv_sum
      rw [hR, hJ, sub_self, zero_div]
    simp_rw [Finset.sum_sub_distrib] at hsum_le
    linarith
  -- Step 2: LHS of Gibbs equals `2 H(p)`.
  have hLHS :
      ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (p A * p (symmDiff A D)) * Real.logb 2 (1 / (p A * p (symmDiff A D))) =
      2 * (∑ S : Finset (Fin n), p S * Real.logb 2 (1 / p S)) := by
    rw [Finset.sum_comm]
    have h1 : ∀ A : Finset (Fin n),
        ∑ D : Finset (Fin n), (p A * p (symmDiff A D)) * Real.logb 2 (1 / (p A * p (symmDiff A D))) =
        ∑ B : Finset (Fin n), (p A * p B) * Real.logb 2 (1 / (p A * p B)) := fun A =>
      Equiv.sum_comp (hsymm_inv A) (fun B => (p A * p B) * Real.logb 2 (1 / (p A * p B)))
    simp_rw [h1]
    have hsplit : ∀ A B : Finset (Fin n),
        (p A * p B) * Real.logb 2 (1 / (p A * p B)) =
        p B * (p A * Real.logb 2 (1 / p A)) + p A * (p B * Real.logb 2 (1 / p B)) := by
      intro A B
      by_cases hA : p A = 0
      · simp [hA]
      · by_cases hB : p B = 0
        · simp [hB]
        · have hAp : 0 < p A := lt_of_le_of_ne (hp0 A) (Ne.symm hA)
          have hBp : 0 < p B := lt_of_le_of_ne (hp0 B) (Ne.symm hB)
          have hdiv : 1 / (p A * p B) = (1 / p A) * (1 / p B) := by ring
          rw [hdiv, Real.logb_mul (by positivity) (by positivity)]
          ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA_sum : ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), p B * (p A * Real.logb 2 (1 / p A)) =
        ∑ A : Finset (Fin n), p A * Real.logb 2 (1 / p A) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_mul, hp1, one_mul]
    have hB_sum : ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), p A * (p B * Real.logb 2 (1 / p B)) =
        ∑ B : Finset (Fin n), p B * Real.logb 2 (1 / p B) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]
    rw [hA_sum, hB_sum]; ring
  -- Step 3: RHS of Gibbs splits into `H(p * p)` + coordinatewise sum `≤ 4 ∑ q_i`.
  have hRHS :
      ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (p A * p (symmDiff A D)) * Real.logb 2 (1 / (conv D * Q D A)) =
      (∑ D : Finset (Fin n), conv D * Real.logb 2 (1 / conv D)) +
      ∑ i : Fin n, ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (p A * p (symmDiff A D)) * Real.logb 2 (1 / Qcoord i D A) := by
    have hsplit : ∀ D A : Finset (Fin n),
        (p A * p (symmDiff A D)) * Real.logb 2 (1 / (conv D * Q D A)) =
        (p A * p (symmDiff A D)) * Real.logb 2 (1 / conv D) +
        ∑ i : Fin n, (p A * p (symmDiff A D)) * Real.logb 2 (1 / Qcoord i D A) := by
      intro D A
      by_cases hu : p A * p (symmDiff A D) = 0
      · simp [hu]
      · have hupos : 0 < p A * p (symmDiff A D) :=
          lt_of_le_of_ne (mul_nonneg (hp0 A) (hp0 _)) (Ne.symm hu)
        obtain ⟨hcp, hqp⟩ := hpos_imp D A hupos
        have hQp : 0 < Q D A := Finset.prod_pos fun i _ => hqp i
        have h1 : 1 / (conv D * Q D A) = (1 / conv D) * (1 / Q D A) := by ring
        rw [h1, Real.logb_mul (by positivity) (by positivity)]
        have hQlog : Real.logb 2 (1 / Q D A) = ∑ i : Fin n, Real.logb 2 (1 / Qcoord i D A) := by
          dsimp [Q]
          rw [one_div, ← Finset.prod_inv_distrib, Real.logb_prod _ _ fun i _ => by
            exact inv_ne_zero (ne_of_gt (hqp i))]
          refine Finset.sum_congr rfl fun i _ => by rw [one_div]
        rw [hQlog, mul_add, Finset.mul_sum]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun D _ => ?_
      rw [← Finset.sum_mul]
    · trans ∑ D : Finset (Fin n), ∑ i : Fin n, ∑ A : Finset (Fin n),
          (p A * p (symmDiff A D)) * Real.logb 2 (1 / Qcoord i D A)
      · refine Finset.sum_congr rfl fun D _ => Finset.sum_comm
      · exact Finset.sum_comm
  -- Step 4: Evaluate each coordinate `i`'s sum and bound by `4 q_i`.
  have hcoord : ∀ i : Fin n,
      ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (p A * p (symmDiff A D)) * Real.logb 2 (1 / Qcoord i D A) ≤ 4 * q i := by
    intro i
    rw [Finset.sum_comm]
    have hrew : ∀ A : Finset (Fin n),
        ∑ D : Finset (Fin n), (p A * p (symmDiff A D)) * Real.logb 2 (1 / Qcoord i D A) =
        ∑ B : Finset (Fin n), (p A * p B) *
          (if (i ∈ A) ≠ (i ∈ B) then 1
           else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
           else Real.logb 2 (denom i / (1 - q i) ^ 2)) := by
      intro A
      conv_rhs => rw [← Equiv.sum_comp (hsymm_inv A)]
      refine Finset.sum_congr rfl fun D _ => ?_
      change (p A * p (symmDiff A D)) * Real.logb 2 (1 / Qcoord i D A) =
        (p A * p (symmDiff A D)) * _
      congr 1
      have hiff : (i ∈ D) ↔ ((i ∈ A) ≠ (i ∈ symmDiff A D)) := by
        simp only [Finset.mem_symmDiff]; tauto
      dsimp only [Qcoord, hsymm_inv, Equiv.coe_fn_mk]
      by_cases hD : i ∈ D
      · rw [if_pos hD, if_pos (hiff.mp hD)]
        norm_num [Real.logb_self_eq_one]
      · rw [if_neg hD, if_neg (fun h => hD (hiff.mpr h))]
        split_ifs <;> rw [one_div_div]
    simp_rw [hrew]
    -- Partition `A` and `B` by `i ∈ A` and `i ∈ B`.
    let S1 := Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S)
    let S0 := Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S)
    have hsplitS : ∀ F : Finset (Fin n) → ℝ,
        ∑ S : Finset (Fin n), F S = (∑ S ∈ S1, F S) + (∑ S ∈ S0, F S) := fun F =>
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => i ∈ S) F).symm
    have hS1_sum : ∑ S ∈ S1, p S = q i := rfl
    have hS0_sum : ∑ S ∈ S0, p S = 1 - q i := (h1q i).symm
    rw [hsplitS]
    have hpart1 : ∑ A ∈ S1, ∑ B : Finset (Fin n), (p A * p B) *
          (if (i ∈ A) ≠ (i ∈ B) then 1
           else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
           else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
        q i ^ 2 * Real.logb 2 (denom i / q i ^ 2) + q i * (1 - q i) := by
      have hA : ∀ A ∈ S1, ∑ B : Finset (Fin n), (p A * p B) *
            (if (i ∈ A) ≠ (i ∈ B) then 1
             else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
             else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
          p A * (q i * Real.logb 2 (denom i / q i ^ 2) + (1 - q i)) := by
        intro A hA
        have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
        rw [hsplitS]
        have hB1 : ∑ B ∈ S1, (p A * p B) *
              (if (i ∈ A) ≠ (i ∈ B) then 1
               else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
               else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
            p A * (q i * Real.logb 2 (denom i / q i ^ 2)) := by
          have : ∀ B ∈ S1, (p A * p B) *
              (if (i ∈ A) ≠ (i ∈ B) then 1
               else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
               else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
              p B * (p A * Real.logb 2 (denom i / q i ^ 2)) := fun B hB => by
            have hiB : i ∈ B := (Finset.mem_filter.mp hB).2
            simp [hiA, hiB]; ring
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hS1_sum]; ring
        have hB0 : ∑ B ∈ S0, (p A * p B) *
              (if (i ∈ A) ≠ (i ∈ B) then 1
               else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
               else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
            p A * (1 - q i) := by
          have : ∀ B ∈ S0, (p A * p B) *
              (if (i ∈ A) ≠ (i ∈ B) then 1
               else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
               else Real.logb 2 (denom i / (1 - q i) ^ 2)) = p A * p B := fun B hB => by
            have hiB : i ∉ B := (Finset.mem_filter.mp hB).2
            simp [hiA, hiB]
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hS0_sum]
        rw [hB1, hB0]; ring
      rw [Finset.sum_congr rfl hA, ← Finset.sum_mul, hS1_sum]; ring
    have hpart0 : ∑ A ∈ S0, ∑ B : Finset (Fin n), (p A * p B) *
          (if (i ∈ A) ≠ (i ∈ B) then 1
           else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
           else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
        (1 - q i) * q i + (1 - q i) ^ 2 * Real.logb 2 (denom i / (1 - q i) ^ 2) := by
      have hA : ∀ A ∈ S0, ∑ B : Finset (Fin n), (p A * p B) *
            (if (i ∈ A) ≠ (i ∈ B) then 1
             else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
             else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
          p A * (q i + (1 - q i) * Real.logb 2 (denom i / (1 - q i) ^ 2)) := by
        intro A hA
        have hiA : i ∉ A := (Finset.mem_filter.mp hA).2
        rw [hsplitS]
        have hB1 : ∑ B ∈ S1, (p A * p B) *
              (if (i ∈ A) ≠ (i ∈ B) then 1
               else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
               else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
            p A * q i := by
          have : ∀ B ∈ S1, (p A * p B) *
              (if (i ∈ A) ≠ (i ∈ B) then 1
               else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
               else Real.logb 2 (denom i / (1 - q i) ^ 2)) = p A * p B := fun B hB => by
            have hiB : i ∈ B := (Finset.mem_filter.mp hB).2
            simp [hiA, hiB]
          rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hS1_sum]
        have hB0 : ∑ B ∈ S0, (p A * p B) *
              (if (i ∈ A) ≠ (i ∈ B) then 1
               else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
               else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
            p A * ((1 - q i) * Real.logb 2 (denom i / (1 - q i) ^ 2)) := by
          have : ∀ B ∈ S0, (p A * p B) *
              (if (i ∈ A) ≠ (i ∈ B) then 1
               else if i ∈ A then Real.logb 2 (denom i / q i ^ 2)
               else Real.logb 2 (denom i / (1 - q i) ^ 2)) =
              p B * (p A * Real.logb 2 (denom i / (1 - q i) ^ 2)) := fun B hB => by
            have hiB : i ∉ B := (Finset.mem_filter.mp hB).2
            simp [hiA, hiB]; ring
          rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hS0_sum]; ring
        rw [hB1, hB0]; ring
      rw [Finset.sum_congr rfl hA, ← Finset.sum_mul, hS0_sum]; ring
    rw [hpart1, hpart0]
    have hbound := one_bit_cond_le (q i) (hq0 i) (hq1 i)
    dsimp [denom]
    linarith
  have hcoord_sum :
      ∑ i : Fin n, ∑ D : Finset (Fin n), ∑ A : Finset (Fin n),
          (p A * p (symmDiff A D)) * Real.logb 2 (1 / Qcoord i D A) ≤
      4 * ∑ S : Finset (Fin n), (S.card : ℝ) * p S := by
    calc _ ≤ ∑ i : Fin n, 4 * q i := Finset.sum_le_sum fun i _ => hcoord i
      _ = 4 * ∑ i : Fin n, q i := by rw [← Finset.mul_sum]
      _ = 4 * ∑ S : Finset (Fin n), (S.card : ℝ) * p S := by rw [hq_sum]
  dsimp [conv] at hGibbs hRHS hcoord_sum
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨4 + 2 / Real.log 2 + C₂, fun n f => ?_⟩
  have hdoub := doubling_hamming_bound (fun S => fourier f S ^ 2) (fun _ => sq_nonneg _) (parseval f)
  have hH1 := h1 n f
  have hH2 := hC₂ n f
  have hH_eq : ∑ S : Finset (Fin n), fourier f S ^ 2 * Real.logb 2 (1 / fourier f S ^ 2) =
      spectralEntropy f := rfl
  have hI_eq : ∑ S : Finset (Fin n), (S.card : ℝ) * fourier f S ^ 2 = totalInfluence f := rfl
  rw [hH_eq, hI_eq] at hdoub
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R5

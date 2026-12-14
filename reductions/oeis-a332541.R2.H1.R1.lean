import OMAReductions.R_oeis_a332541_R2

/-!
For A332541, a first off-diagonal congruence in the inverse Gregory series
gives exact odd-prime denominator valuations on infinitely many indices.
Credit: @Deldor14. The following Stirling-polynomial derivation up to
`sum_gregory_prod` is reused from @longvvy, PR #222496 (commit
763cc2f0a966c3ee969c0f7a35e0a398ab203872). The weighted diagonal
observation is due to @ilpoli, board note #1952698.
-/
namespace OMA.R_oeis_a332541_R2_H1_R1
open Finset Polynomial OMA.S_oeis_a332541

private lemma s_zero_right (n : ℕ) (hn : 0 < n) : s n 0 = 0 := by
  cases n with
  | zero => omega
  | succ n => rfl

private lemma s_eq_zero_of_lt {n k : ℕ} (h : n < k) : s n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [s, ih (by omega : n < k), ih (by omega : n < k + 1), mul_zero, sub_zero]

set_option maxHeartbeats 6000000 in
private theorem gregoryIdentities :
    (∀ k : ℕ, 1 ≤ k → ∑ j ∈ Finset.Icc 1 k, g j / ((k+1-j : ℕ):ℚ) = 1 / ((k+1 : ℕ):ℚ)) ∧
    (∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, g k * g (n+2-k) =
      ((n+3:ℕ):ℚ)*g (n+2) - ((2*n+1:ℕ):ℚ)/2 * g (n+1)) := by
  let stirlingPoly (n : ℕ) : ℚ[X] :=
    ∑ j ∈ Finset.range (n + 1), C (s n j : ℚ) * X ^ j

  have stirlingPoly_coeff (n k : ℕ) : (stirlingPoly n).coeff k = (s n k : ℚ) := by
    simp only [stirlingPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [s_eq_zero_of_lt (by omega : n < k), Int.cast_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hblt := Finset.mem_range.mp hb
      simp [show k ≠ b by omega]

  have stirlingPoly_zero : stirlingPoly 0 = 1 := by
    simp [stirlingPoly, s]

  have stirlingPoly_succ (n : ℕ) :
      stirlingPoly (n + 1) = (X - C (n : ℚ)) * stirlingPoly n := by
    ext k
    rw [sub_mul, coeff_sub, coeff_C_mul, stirlingPoly_coeff, stirlingPoly_coeff]
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, s_zero_right (n + 1) (Nat.succ_pos n)]
      by_cases hn : n = 0
      · subst hn; simp
      · rw [s_zero_right n (Nat.pos_of_ne_zero hn)]; simp
    | succ k =>
      rw [coeff_X_mul, stirlingPoly_coeff]
      simp [s]

  have stirlingPoly_eval_zero (n : ℕ) (hn : 0 < n) : (stirlingPoly n).eval 0 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    clear hn
    induction m with
    | zero => simp [stirlingPoly_succ, stirlingPoly_zero]
    | succ m ih =>
      rw [stirlingPoly_succ, eval_mul, ih, mul_zero]

  have stirlingPoly_eval_one (n : ℕ) (hn : 2 ≤ n) : (stirlingPoly n).eval 1 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    clear hn
    induction m with
    | zero => simp [stirlingPoly_succ, stirlingPoly_zero]
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, stirlingPoly_succ, eval_mul, ih, mul_zero]

  have stirlingPoly_comp_add_one (n : ℕ) :
      (stirlingPoly (n + 1)).comp (X + 1) - stirlingPoly (n + 1) =
        C ((n + 1 : ℕ) : ℚ) * stirlingPoly n := by
    induction n with
    | zero =>
      simp [stirlingPoly_succ, stirlingPoly_zero]
    | succ n ih =>
      have h1 : (stirlingPoly (n + 2)).comp (X + 1) =
          (X - C (n : ℚ)) * (stirlingPoly (n + 1)).comp (X + 1) := by
        rw [stirlingPoly_succ, mul_comp, sub_comp, X_comp, C_comp]
        have hsub : (X + 1 : ℚ[X]) - C ((n + 1 : ℕ) : ℚ) = X - C (n : ℚ) := by
          simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
        rw [hsub]
      have h2 : stirlingPoly (n + 2) = (X - C ((n + 1 : ℕ) : ℚ)) * stirlingPoly (n + 1) :=
        stirlingPoly_succ (n + 1)
      have h3 : (stirlingPoly (n + 1)).comp (X + 1) =
          stirlingPoly (n + 1) + C ((n + 1 : ℕ) : ℚ) * stirlingPoly n := by
        linear_combination ih
      rw [h1, h2, h3, stirlingPoly_succ n]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
      ring

  have poly_eq_zero_of_shift_eq {P : ℚ[X]}
      (hshift : P.comp (X + 1) = P) (h0 : P.eval 0 = 0) : P = 0 := by
    have hnat : ∀ m : ℕ, P.eval (m : ℚ) = 0 := by
      intro m
      induction m with
      | zero => simpa using h0
      | succ m ih =>
        have := congrArg (fun Q : ℚ[X] => Q.eval (m : ℚ)) hshift
        simp only [eval_comp, eval_add, eval_X, eval_one] at this
        rw [Nat.cast_succ, this, ih]
    by_contra hne
    let S : Finset ℚ := (Finset.range (P.natDegree + 1)).image (fun m : ℕ => (m : ℚ))
    have hsub : S.val ≤ P.roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨m, _, rfl⟩ := hx
      exact (mem_roots hne).mpr (hnat m)
    have hcard : P.natDegree + 1 ≤ P.roots.card := by
      calc P.natDegree + 1 = S.card := by
            dsimp [S]
            rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
        _ = S.val.card := rfl
        _ ≤ P.roots.card := Multiset.card_le_card hsub
    have hbound := Polynomial.card_roots' P
    omega

  have stirlingPoly_deriv_eval_zero (n : ℕ) (hn : 1 ≤ n) :
      (stirlingPoly n).derivative.eval 0 = (-1 : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    clear hn
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp [stirlingPoly_succ, stirlingPoly_zero]
    | succ m ih =>
      rw [stirlingPoly_succ (m + 1), derivative_mul, eval_add, eval_mul, eval_mul,
        stirlingPoly_eval_zero (m + 1) (Nat.succ_pos m), mul_zero, zero_add]
      simp only [eval_sub, eval_X, eval_C, zero_sub, ih, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring

  have stirlingPoly_deriv_scaled (n : ℕ) :
      C ((n.factorial : ℚ)⁻¹) * (stirlingPoly n).derivative =
        ∑ m ∈ Finset.Icc 1 n,
          C ((-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((n - m).factorial : ℚ)⁻¹) * stirlingPoly (n - m) := by
    induction n with
    | zero =>
      simp [stirlingPoly_zero]
    | succ n ih =>
      let LHS : ℚ[X] := C (((n + 1).factorial : ℚ)⁻¹) * (stirlingPoly (n + 1)).derivative
      let RHS : ℚ[X] := ∑ m ∈ Finset.Icc 1 (n + 1),
        C ((-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((n + 1 - m).factorial : ℚ)⁻¹) * stirlingPoly (n + 1 - m)
      change LHS = RHS
      suffices hdiff : LHS - RHS = 0 by exact sub_eq_zero.mp hdiff
      apply poly_eq_zero_of_shift_eq
      · rw [sub_comp]
        have hderiv_comp : ∀ P : ℚ[X], P.derivative.comp (X + 1) = (P.comp (X + 1)).derivative := by
          intro P
          rw [derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul]
        have hL : LHS.comp (X + 1) - LHS = C ((n.factorial : ℚ)⁻¹) * (stirlingPoly n).derivative := by
          dsimp [LHS]
          rw [mul_comp, C_comp, hderiv_comp, ← mul_sub, ← derivative_sub,
            stirlingPoly_comp_add_one n, derivative_C_mul, ← mul_assoc, ← C_mul]
          congr 1
          apply congrArg C
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp
        have hR : RHS.comp (X + 1) - RHS =
            ∑ m ∈ Finset.Icc 1 n,
              C ((-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((n - m).factorial : ℚ)⁻¹) * stirlingPoly (n - m) := by
          dsimp [RHS]
          rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
          have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have htop : (C ((-1 : ℚ) ^ (n + 1 - 1) / ((n + 1 : ℕ) : ℚ) * ((n + 1 - (n + 1)).factorial : ℚ)⁻¹) *
              stirlingPoly (n + 1 - (n + 1))).comp (X + 1) -
              C ((-1 : ℚ) ^ (n + 1 - 1) / ((n + 1 : ℕ) : ℚ) * ((n + 1 - (n + 1)).factorial : ℚ)⁻¹) *
              stirlingPoly (n + 1 - (n + 1)) = 0 := by
            simp [stirlingPoly_zero]
          rw [htop, zero_add]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
          have hsub : n + 1 - m = (n - m) + 1 := by omega
          rw [hsub, mul_comp, C_comp, ← mul_sub, stirlingPoly_comp_add_one (n - m), ← mul_assoc, ← C_mul]
          congr 1
          apply congrArg C
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hne : (((n - m) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          field_simp
        have heq : LHS.comp (X + 1) - LHS = RHS.comp (X + 1) - RHS := by
          rw [hL, hR, ih]
        linear_combination heq
      · rw [eval_sub]
        dsimp [LHS, RHS]
        rw [eval_mul, eval_C, stirlingPoly_deriv_eval_zero (n + 1) (Nat.succ_pos n)]
        simp only [Nat.add_sub_cancel]
        rw [eval_finsetSum, Finset.sum_eq_single (n + 1)]
        · simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
            stirlingPoly_zero, eval_C, Nat.add_sub_cancel]
          rw [Nat.factorial_succ, Nat.cast_mul]
          have hf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          field_simp
          ring
        · intro m hm hmn
          have hmlt : m < n + 1 := lt_of_le_of_ne (Finset.mem_Icc.mp hm).2 hmn
          rw [eval_mul, stirlingPoly_eval_zero (n + 1 - m) (by omega), mul_zero]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨Nat.succ_pos n, le_rfl⟩) hnot

  let intZeroOne (P : ℚ[X]) : ℚ :=
    ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j / (j + 1 : ℚ)

  have intZeroOne_eq_sum_of_le {P : ℚ[X]} {N : ℕ} (hN : P.natDegree ≤ N) :
      intZeroOne P = ∑ j ∈ Finset.range (N + 1), P.coeff j / (j + 1 : ℚ) := by
    unfold intZeroOne
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
    have hgt : P.natDegree < j := by simp only [Finset.mem_range] at hj; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_div]

  have intZeroOne_C_mul (c : ℚ) (P : ℚ[X]) :
      intZeroOne (C c * P) = c * intZeroOne P := by
    have hdeg : (C c * P).natDegree ≤ P.natDegree := by
      calc (C c * P).natDegree ≤ (C c).natDegree + P.natDegree := Polynomial.natDegree_mul_le
        _ = P.natDegree := by simp
    rw [intZeroOne_eq_sum_of_le hdeg]
    dsimp only [intZeroOne]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul]; ring

  have intZeroOne_add (P Q : ℚ[X]) :
      intZeroOne (P + Q) = intZeroOne P + intZeroOne Q := by
    let N := max P.natDegree Q.natDegree
    have hPQ : (P + Q).natDegree ≤ N := Polynomial.natDegree_add_le_of_degree_le
      (by exact_mod_cast le_max_left _ _) (by exact_mod_cast le_max_right _ _)
    rw [intZeroOne_eq_sum_of_le hPQ, intZeroOne_eq_sum_of_le (le_max_left _ _),
      intZeroOne_eq_sum_of_le (le_max_right _ _), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_add, add_div]

  have intZeroOne_sum {ι : Type} (S : Finset ι) (f : ι → ℚ[X]) :
      intZeroOne (∑ i ∈ S, f i) = ∑ i ∈ S, intZeroOne (f i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [intZeroOne]
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, intZeroOne_add, ih, Finset.sum_insert hi]

  have intZeroOne_deriv (P : ℚ[X]) :
      intZeroOne P.derivative = P.eval 1 - P.eval 0 := by
    have hdeg : P.derivative.natDegree ≤ P.natDegree :=
      (Polynomial.natDegree_derivative_le P).trans (Nat.sub_le _ _)
    rw [intZeroOne_eq_sum_of_le hdeg]
    have hterm : ∀ j, P.derivative.coeff j / (j + 1 : ℚ) = P.coeff (j + 1) := by
      intro j
      rw [coeff_derivative]
      have hne : (j : ℚ) + 1 ≠ 0 := by positivity
      field_simp
    simp_rw [hterm]
    have htop : P.coeff (P.natDegree + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    conv_lhs => rw [Finset.sum_range_succ, htop, add_zero]
    rw [Polynomial.eval_eq_sum_range, ← Polynomial.coeff_zero_eq_eval_zero, Finset.sum_range_succ']
    simp only [one_pow, mul_one, add_sub_cancel_right]

  have intZeroOne_stirlingPoly_zero : intZeroOne (stirlingPoly 0) = 1 := by
    simp [stirlingPoly_zero, intZeroOne]

  have intZeroOne_stirlingPoly_eq_g (k : ℕ) (hk : 1 ≤ k) :
      (-1 : ℚ) ^ (k - 1) * intZeroOne (stirlingPoly k) / (k.factorial : ℚ) = g k := by
    have hdeg : (stirlingPoly k).natDegree ≤ k := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun j hj => ?_⟩
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      calc (C (s k j : ℚ) * X ^ j).natDegree ≤ (C (s k j : ℚ)).natDegree + (X ^ j : ℚ[X]).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + j := by simp
        _ ≤ k := by omega
    rw [intZeroOne_eq_sum_of_le hdeg]
    have hsum : (∑ j ∈ Finset.range (k + 1), (stirlingPoly k).coeff j / (j + 1 : ℚ)) =
        ∑ j ∈ Finset.Icc 1 k, (s k j : ℚ) / (j + 1 : ℚ) := by
      simp_rw [stirlingPoly_coeff]
      have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), s_zero_right k (by omega)]
      simp
    rw [hsum]
    unfold g
    have hsign : (-1 : ℚ) ^ (k - 1) = -(-1 : ℚ) ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp [pow_succ]
    rw [hsign]

  /- The fundamental Gregory recurrence: `∑_{j=1}^k g j / (k + 1 - j) = 1 / (k + 1)`. -/
  have gregory_recurrence (k : ℕ) (hk : 1 ≤ k) :
      ∑ j ∈ Finset.Icc 1 k, g j / ((k + 1 - j : ℕ) : ℚ) = 1 / ((k + 1 : ℕ) : ℚ) := by
    have h := congrArg intZeroOne (stirlingPoly_deriv_scaled (k + 1))
    rw [intZeroOne_C_mul, intZeroOne_deriv, stirlingPoly_eval_one (k + 1) (by omega),
      stirlingPoly_eval_zero (k + 1) (by omega), sub_self, mul_zero, intZeroOne_sum] at h
    simp_rw [intZeroOne_C_mul] at h
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at h
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      intZeroOne_stirlingPoly_zero, Nat.add_sub_cancel] at h
    have hreindex : (∑ m ∈ Finset.Icc 1 k,
        (-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((k + 1 - m).factorial : ℚ)⁻¹ *
          intZeroOne (stirlingPoly (k + 1 - m))) =
        (-1 : ℚ) ^ (k + 1) * ∑ j ∈ Finset.Icc 1 k, g j / ((k + 1 - j : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => k + 1 - m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj
        refine ⟨k + 1 - j, ?_, by simp only [Finset.mem_Icc] at hj; omega⟩
        simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
        have hsub : k + 1 - (k + 1 - m) = m := by omega
        rw [hsub, ← intZeroOne_stirlingPoly_eq_g (k + 1 - m) (by omega)]
        have hsign : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1 - m - 1) = (-1 : ℚ) ^ (m - 1) := by
          have h1 : (-1 : ℚ) ^ (m - 1) * (-1 : ℚ) ^ (k + 1 - m - 1) = (-1 : ℚ) ^ (k - 1) := by
            rw [← pow_add]; congr 1; omega
          have h2 : (-1 : ℚ) ^ (k + 1) = (-1 : ℚ) ^ (k - 1) := by
            rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; norm_num
          have hsq : ((-1 : ℚ) ^ (k + 1 - m - 1)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [h2, ← h1]
          calc (-1 : ℚ) ^ (m - 1) * (-1) ^ (k + 1 - m - 1) * (-1) ^ (k + 1 - m - 1)
              = (-1 : ℚ) ^ (m - 1) * ((-1) ^ (k + 1 - m - 1)) ^ 2 := by ring
            _ = (-1 : ℚ) ^ (m - 1) := by rw [hsq, mul_one]
        calc (-1 : ℚ) ^ (m - 1) / (m : ℚ) * ((k + 1 - m).factorial : ℚ)⁻¹ *
                intZeroOne (stirlingPoly (k + 1 - m))
            = ((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1 - m - 1)) / (m : ℚ) *
                ((k + 1 - m).factorial : ℚ)⁻¹ * intZeroOne (stirlingPoly (k + 1 - m)) := by
              rw [hsign]
          _ = (-1 : ℚ) ^ (k + 1) *
                ((-1 : ℚ) ^ (k + 1 - m - 1) * intZeroOne (stirlingPoly (k + 1 - m)) /
                  ((k + 1 - m).factorial : ℚ) / (m : ℚ)) := by ring
    rw [hreindex] at h
    have hne : (-1 : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hneg : (-1 : ℚ) ^ k = -((-1 : ℚ) ^ (k + 1)) := by rw [pow_succ]; ring
    rw [hneg] at h
    have hmul : (-1 : ℚ) ^ (k + 1) *
        ((∑ j ∈ Finset.Icc 1 k, g j / ((k + 1 - j : ℕ) : ℚ)) - 1 / ((k + 1 : ℕ) : ℚ)) = 0 := by
      linear_combination -h
    rcases mul_eq_zero.mp hmul with hz | hres
    · exact absurd hz hne
    · exact sub_eq_zero.mp hres

  /- ## Section 3: Closed form for `S_n = ∑ k ∈ Icc 1 n, g k * g (n + 2 - k)` -/

  have g_one : g 1 = 1 / 2 := by
    have := gregory_recurrence 1 le_rfl
    simpa using this

  have X_pow_dvd_of_coeff_zero {P : ℚ[X]} {M : ℕ}
      (h : ∀ k < M, P.coeff k = 0) : X ^ M ∣ P := by
    rw [Polynomial.X_pow_dvd_iff]
    exact h

  have sum_gregory_prod (n : ℕ) (hn : 1 ≤ n) :
      ∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k) =
        ((n + 3 : ℕ) : ℚ) * g (n + 2) - ((2 * n + 1 : ℕ) : ℚ) / 2 * g (n + 1) := by
    let N := n + 2
    let G : ℚ[X] := ∑ k ∈ Finset.Icc 1 N, C (g k) * X ^ k
    let L : ℚ[X] := ∑ m ∈ Finset.range (N + 1), C (1 / ((m + 1 : ℕ) : ℚ)) * X ^ m
    have hG_coeff : ∀ k ≤ N, G.coeff k = if k = 0 then 0 else g k := by
      intro k hk
      simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        simp [show 0 ≠ j by omega]
      · simp only [hk0, ↓reduceIte]
        rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hk⟩) hnot
    have hL_coeff : ∀ m ≤ N, L.coeff m = 1 / ((m + 1 : ℕ) : ℚ) := by
      intro m hm
      simp only [L, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [Ne.symm hbm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hE1 : X ^ (N + 1) ∣ (1 - G) * L - 1 := by
      apply X_pow_dvd_of_coeff_zero
      intro k hk
      rw [coeff_sub]
      cases k with
      | zero =>
        rw [Polynomial.mul_coeff_zero, coeff_sub, coeff_one_zero, hG_coeff 0 (Nat.zero_le _),
          if_pos rfl, sub_zero, hL_coeff 0 (Nat.zero_le _)]
        norm_num
      | succ k =>
        rw [coeff_one, if_neg (Nat.succ_ne_zero k), sub_zero, Polynomial.coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (1 - G).coeff i * L.coeff j)]
        rw [Finset.sum_range_succ']
        simp only [coeff_sub, coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero, Nat.sub_zero,
          hG_coeff 0 (Nat.zero_le _), hL_coeff (k + 1) (by omega), zero_sub, one_mul, neg_mul]
        have hrest : (∑ x ∈ Finset.range (k + 1),
            -((G.coeff (x + 1)) * L.coeff (k + 1 - (x + 1)))) =
            -(∑ j ∈ Finset.Icc 1 (k + 1), g j / ((k + 1 + 1 - j : ℕ) : ℚ)) := by
          rw [Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
          · intro x hx; simp only [Finset.mem_range] at hx; simp only [Finset.mem_Icc]; omega
          · intro x₁ _ x₂ _ h; omega
          · intro j hj
            simp only [Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro x hx
            have hxlt : x < k + 1 := Finset.mem_range.mp hx
            have hxle : x + 1 ≤ N := by omega
            rw [hG_coeff (x + 1) hxle, if_neg (Nat.succ_ne_zero x),
              hL_coeff (k + 1 - (x + 1)) (by omega)]
            have hidx : k + 1 - (x + 1) + 1 = k + 1 + 1 - (x + 1) := by omega
            rw [hidx]; ring
        rw [hrest, gregory_recurrence (k + 1) (Nat.succ_pos k)]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    have hE2 : X ^ (N + 1) ∣ (1 - X) * (L + X * L.derivative) - 1 := by
      have hXL : (X * L).derivative = ∑ m ∈ Finset.range (N + 1), X ^ m := by
        have hmul : X * L = ∑ m ∈ Finset.range (N + 1), C (1 / ((m + 1 : ℕ) : ℚ)) * X ^ (m + 1) := by
          simp only [L, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [hmul, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
        have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have h1 : (1 / ((m + 1 : ℕ) : ℚ)) * ((m + 1 : ℕ) : ℚ) = 1 := by field_simp
        rw [h1, map_one, one_mul]
      have hgeom : (1 - X : ℚ[X]) * (∑ m ∈ Finset.range (N + 1), X ^ m) = 1 - X ^ (N + 1) := by
        have := geom_sum_mul (X : ℚ[X]) (N + 1)
        linear_combination -this
      have hder : L + X * L.derivative = (X * L).derivative := by
        rw [derivative_mul, derivative_X, one_mul]
      rw [hder, hXL, hgeom]
      exact ⟨-1, by ring⟩
    have hE3 : X ^ (N + 1) ∣ X * ((1 - G) * L.derivative - G.derivative * L) := by
      obtain ⟨A, hA⟩ := hE1
      have hA' : (1 - G) * L = 1 + X ^ (N + 1) * A := by linear_combination hA
      have hd := congrArg Polynomial.derivative hA'
      simp only [derivative_mul, derivative_sub, derivative_one, zero_sub, derivative_add,
        zero_add, derivative_X_pow, Nat.add_sub_cancel] at hd
      refine ⟨C ((N + 1 : ℕ) : ℚ) * A + X * A.derivative, ?_⟩
      calc X * ((1 - G) * L.derivative - G.derivative * L)
          = X * (-G.derivative * L + (1 - G) * L.derivative) := by ring
        _ = X * (C ((N + 1 : ℕ) : ℚ) * X ^ N * A + X ^ (N + 1) * A.derivative) := by rw [hd]
        _ = X ^ (N + 1) * (C ((N + 1 : ℕ) : ℚ) * A + X * A.derivative) := by
            rw [pow_succ]; ring
    have hmain : X ^ (N + 1) ∣ (1 - G) ^ 2 - (1 - X) * (1 - G + X * G.derivative) := by
      have hcomb : (1 - G) ^ 2 - (1 - X) * (1 - G + X * G.derivative) =
          -(1 - G) ^ 2 * ((1 - X) * (L + X * L.derivative) - 1) +
          (1 - X) * (1 - G) * ((1 - G) * L - 1) +
          (1 - X) * X * G.derivative * ((1 - G) * L - 1) +
          (1 - X) * (1 - G) * (X * ((1 - G) * L.derivative - G.derivative * L)) := by ring
      rw [hcomb]
      exact dvd_add (dvd_add (dvd_add
        (dvd_mul_of_dvd_right hE2 _)
        (dvd_mul_of_dvd_right hE1 _))
        (dvd_mul_of_dvd_right hE1 _))
        (dvd_mul_of_dvd_right hE3 _)
    have hcoeff0 : ((1 - G) ^ 2 - (1 - X) * (1 - G + X * G.derivative)).coeff N = 0 :=
      (Polynomial.X_pow_dvd_iff.mp hmain) N (Nat.lt_succ_self N)
    have hrewrite : (1 - G) ^ 2 - (1 - X) * (1 - G + X * G.derivative) =
        G ^ 2 - (X * (1 - X) * G.derivative + (1 + X) * G - X) := by ring
    rw [hrewrite, coeff_sub] at hcoeff0
    have heq : (G ^ 2).coeff N = (X * (1 - X) * G.derivative + (1 + X) * G - X).coeff N :=
      sub_eq_zero.mp hcoeff0
    have hlhs : (G ^ 2).coeff N = (∑ k ∈ Finset.Icc 1 n, g k * g (n + 2 - k)) + g (n + 1) * (1 / 2) := by
      rw [sq, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => G.coeff i * G.coeff j)]
      have hsplit : Finset.range (N + 1) = insert 0 (insert N (insert (n + 1) (Finset.Icc 1 n))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc, N]; omega
      rw [hsplit, Finset.sum_insert (by simp [N]), Finset.sum_insert (by simp [N]),
        Finset.sum_insert (by simp)]
      simp only [hG_coeff 0 (Nat.zero_le _), ↓reduceIte, zero_mul, zero_add,
        Nat.sub_self, mul_zero]
      rw [hG_coeff (n + 1) (by omega), if_neg (Nat.succ_ne_zero n),
        show N - (n + 1) = 1 by omega, hG_coeff 1 (by omega), if_neg one_ne_zero, g_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hkn := (Finset.mem_Icc.mp hk).2
      rw [hG_coeff k (by omega), if_neg (by omega),
        hG_coeff (N - k) (by omega), if_neg (by omega)]
    have hrhs : (X * (1 - X) * G.derivative + (1 + X) * G - X).coeff N =
        ((n + 3 : ℕ) : ℚ) * g (n + 2) - (n : ℚ) * g (n + 1) := by
      have hrew : X * (1 - X) * G.derivative + (1 + X) * G - X =
          X * G.derivative - X ^ 2 * G.derivative + G + X * G - X := by ring
      rw [hrew]
      dsimp only [N]
      rw [coeff_sub, coeff_add, coeff_add, coeff_sub, coeff_X_mul, coeff_X_pow_mul',
        if_pos (by omega : 2 ≤ n + 2), show n + 2 - 2 = n by omega, coeff_X_mul, coeff_X,
        if_neg (by omega : 1 ≠ n + 2), sub_zero, coeff_derivative, coeff_derivative,
        hG_coeff (n + 2) (by omega), if_neg (by omega),
        hG_coeff (n + 1) (by omega), if_neg (by omega)]
      push_cast
      ring
    rw [hlhs, hrhs] at heq
    push_cast at heq ⊢
    linarith
  exact ⟨gregory_recurrence, sum_gregory_prod⟩

set_option maxHeartbeats 6000000 in
private theorem valuationFormulas :
  (∀ {p t n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t)
    (hn : n+1 = (p-1)*t) (hpoly : ¬ p ∣ t*t+t-1),
    padicValNat p (a n) = t + padicValNat p t) ∧
  (∀ {p t n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t)
    (hn0 : 0 < n) (hn : n+2 = (p-1)*t) (hunit : ¬ p ∣ n+3),
    padicValNat p (a n) = t + padicValNat p (n+1)) := by
  obtain ⟨gregory_recurrence, sum_gregory_prod⟩ := gregoryIdentities
  let b (n : ℕ) : ℚ := if n = 0 then 1 else -g n

  have conv_zero (n : ℕ) (hn : 0 < n) :
      ∑ i ∈ Icc 0 n, b (n-i) / ((i:ℚ)+1) = 0 := by
    have eqn : ∑ i ∈ Icc 0 n, b (n-i) / ((i:ℚ)+1) =
        ∑ j ∈ Icc 0 n, b j / ((n+1-j : ℕ):ℚ) := by
      refine sum_bij (fun i _ => n-i) ?_ ?_ ?_ ?_
      · intro i hi; simp
      · intro i hi j hj h
        have := (mem_Icc.mp hi).2
        have := (mem_Icc.mp hj).2
        omega
      · intro j hj; have := (mem_Icc.mp hj).2
        exact ⟨n-j, by simp, by omega⟩
      · intro i hi; have := (mem_Icc.mp hi).2
        rw [show n+1-(n-i) = i+1 by omega]; push_cast; rfl
    rw [eqn, show Icc 0 n = insert 0 (Icc 1 n) by ext; simp; omega,
      sum_insert (by simp)]
    simp only [b, ite_true, Nat.sub_zero]
    have h : (∑ x ∈ Icc 1 n, (if x=0 then (1:ℚ) else -g x) / ((n+1-x : ℕ):ℚ)) =
        -∑ x ∈ Icc 1 n, g x / ((n+1-x : ℕ):ℚ) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro x hx; have := (mem_Icc.mp hx).1
      simp [show x ≠ 0 by omega, neg_div]
    rw [h, gregory_recurrence n hn]; ring

  let vGroup (p : ℕ) [hp : Fact p.Prime] (k : ℤ) : AddSubgroup ℚ := {
    carrier := {x | x = 0 ∨ k ≤ padicValRat p x}
    zero_mem' := Or.inl rfl
    add_mem' := by
      rintro x y (rfl|hx) hy
      · simpa using hy
      rcases hy with rfl|hy
      · simpa using (Or.inr hx : x=0 ∨ k ≤ padicValRat p x)
      by_cases h : x+y=0
      · exact Or.inl h
      · exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add h))
    neg_mem' := by
      rintro x (rfl|hx)
      · exact Or.inl (neg_zero)
      · exact Or.inr (by simpa using hx)

  }

  let res (p : ℕ) [Fact p.Prime] := QuotientAddGroup.mk' (vGroup p 1)

  have res_zero {p : ℕ} [Fact p.Prime] {x : ℚ} :
      res p x = 0 ↔ x=0 ∨ 1 ≤ padicValRat p x := QuotientAddGroup.eq_zero_iff x

  have valInput {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (i : ℕ) :
      padicValNat p (i+1) ≤ i/(p-1) ∧
      (p-1 ≤ i → i ≠ p-1 → padicValNat p (i+1) < i/(p-1)) := by
    let v := padicValNat p (i+1)
    have hw : 0 < p-1 := by omega
    have hv : p^v ∣ i+1 := (padicValNat_dvd_iff_le (by omega : i+1≠0)).mpr le_rfl
    have hpow := Nat.le_of_dvd (by omega : 0 < i+1) hv
    change v ≤ _ ∧ (_ → _ → v < _)
    rcases v with _|v
    · exact ⟨Nat.zero_le _, fun h _ => (Nat.le_div_iff_mul_le hw).mpr (by simpa using h)⟩
    cases v with
    | zero =>
      change p^1 ∣ i+1 at hv
      change p^1 ≤ i+1 at hpow
      simp only [pow_one] at hv hpow
      refine ⟨(Nat.le_div_iff_mul_le hw).mpr (by omega), fun _ hne => ?_⟩
      obtain ⟨c,hc⟩ := hv
      have hc2 : 2 ≤ c := by
        by_contra! h
        interval_cases c <;> simp_all <;> omega
      apply (Nat.le_div_iff_mul_le hw).mpr
      have he := Nat.mul_le_mul_left p hc2
      omega
    | succ v =>
      have hbound : ∀ u : ℕ, (u+3)*(p-1) < p^(u+2) := by
        intro u
        induction u with
        | zero => simp only [Nat.zero_add, pow_two]; nlinarith [Nat.sub_add_cancel (by omega : 1≤p), Nat.mul_self_le_mul_self hp3]
        | succ u ih =>
          rw [show u+1+2 = (u+2)+1 by omega, pow_succ]
          have h1 := Nat.mul_le_mul_left (p^(u+2)) hp3
          have h2 : p-1 ≤ (u+3)*(p-1) := Nat.le_mul_of_pos_left _ (by omega)
          nlinarith
      change p^(v+2) ≤ i+1 at hpow
      have hlt : v+3 ≤ i/(p-1) := (Nat.le_div_iff_mul_le hw).mpr (by have := hbound v; omega)
      omega

  let c (p n : ℕ) : ℚ := (p:ℚ)^(n/(p-1))*b n

  have termVal {p : ℕ} [hp : Fact p.Prime] (_hp3 : 3 ≤ p) {n i : ℕ}
      (_hi : i ≤ n) {k : ℤ} (hc : c p (n-i) ∈ vGroup p 0)
      (hk : k + padicValNat p (i+1) + ((n-i)/(p-1):ℕ) ≤ (n/(p-1):ℕ)) :
      (p:ℚ)^(n/(p-1))*b (n-i)/((i:ℚ)+1) ∈ vGroup p k := by
    change _ = 0 ∨ _
    by_cases hb : b (n-i) = 0
    · exact Or.inl (by simp [hb])
    have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.out.ne_zero
    have hg (j : ℕ) : padicValRat p ((p:ℚ)^j*b (n-i)) = j+padicValRat p (b (n-i)) := by
      rw [padicValRat.mul (pow_ne_zero _ hp0) hb, padicValRat.pow, padicValRat.self hp.out.one_lt, mul_one]
    change c p (n-i) = 0 ∨ _ at hc
    rcases hc with h|h
    · exact False.elim ((mul_ne_zero (pow_ne_zero _ hp0) hb) h)
    · unfold c at h; rw [hg] at h
      right
      rw [padicValRat.div (mul_ne_zero (pow_ne_zero _ hp0) hb) (by positivity), hg,
        ← Nat.cast_one (R:=ℚ), ← Nat.cast_add, padicValRat.of_nat]
      omega

  have normalizedIntegral {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (n : ℕ) :
      c p n ∈ vGroup p 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n=0
      · subst n; simpa [c,b,vGroup]
      have h := congrArg (fun x : ℚ => (p:ℚ)^(n/(p-1))*x) (conv_zero n (by omega))
      simp only [mul_zero, mul_sum, ← mul_div_assoc] at h
      rw [show Icc 0 n = insert 0 (Icc 1 n) by ext; simp; omega, sum_insert (by simp)] at h
      simp only [Nat.sub_zero, Nat.cast_zero, zero_add, div_one] at h
      change c p n + _ = 0 at h
      rw [eq_neg_of_add_eq_zero_left h]
      apply AddSubgroup.neg_mem
      apply AddSubgroup.sum_mem
      intro i hi
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      apply termVal hp3 hi2 (ih _ (by omega))
      have h1 := (valInput hp3 i).1
      have h2 := @Nat.div_add_div_le_add_div (n-i) i (p-1)
      rw [Nat.sub_add_cancel hi2] at h2
      omega

  have smallRows {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (t r : ℕ) (hr : r ≤ 1) :
      let w := p-1
      let n := w*(t+1)+r
      ∑ i ∈ insert w (Icc 0 r), res p ((p:ℚ)^(t+1)*b (n-i)/((i:ℚ)+1)) = 0 := by
    intro w n
    have hw : 1 < w := by dsimp [w]; omega
    have hdiv : n/w = t+1 := by simp [n, Nat.mul_add_div hw.bot_lt, Nat.div_eq_of_lt (by omega : r<w)]
    have hn : w ≤ n := by dsimp [n]; rw [Nat.mul_succ]; omega
    have eqn := congrArg (fun x : ℚ => res p ((p:ℚ)^(t+1)*x)) (conv_zero n (by omega))
    simp only [mul_zero, map_zero, mul_sum, ← mul_div_assoc, map_sum] at eqn
    rw [← eqn]
    apply sum_subset
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_Icc.mpr ⟨by omega,hn⟩
      · exact mem_Icc.mpr ⟨by omega, by have := (mem_Icc.mp hi).2; omega⟩
    intro i hi hskip
    have hi2 := (mem_Icc.mp hi).2
    have hne : i ≠ w := fun e => hskip (mem_insert.mpr (Or.inl e))
    have hir : r < i := by
      by_contra! h
      exact hskip (mem_insert_of_mem (mem_Icc.mpr ⟨by omega,h⟩))
    apply res_zero.mpr
    rw [← hdiv]
    apply termVal hp3 hi2 (normalizedIntegral hp3 _)
    have he := @Nat.div_add_div_le_add_div (n-i) i w
    rw [Nat.sub_add_cancel hi2] at he
    by_cases h : w ≤ i
    · have hs := (valInput hp3 i).2 h hne
      change 1 + (padicValNat p (i+1):ℤ) + (↑((n-i)/w):ℤ) ≤ ↑(n/w)
      change padicValNat p (i+1) < i/w at hs
      omega
    · have hs := (valInput hp3 i).1
      rw [show i/(p-1) = 0 from Nat.div_eq_of_lt (by exact Nat.lt_of_not_ge h)] at hs
      have hj : (n-i)/w < t+1 := (Nat.div_lt_iff_lt_mul hw.bot_lt).mpr (by
        dsimp [n] at *; rw [Nat.mul_comm (t+1)]; omega)
      change 1 + (padicValNat p (i+1):ℤ) + (↑((n-i)/w):ℤ) ≤ ↑(n/w)
      omega

  have rowRec {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (t r : ℕ) (hr : r ≤ 1) :
      let w := p-1
      res p (c p (w*(t+1)+r)) + res p (c p (w*t+r)) +
        (if r=1 then res p (c p (w*(t+1))/2) else 0) = 0 := by
    intro w
    have hw : 1 < w := by dsimp [w]; omega
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hwcast : (w:ℚ)+1 = p := by exact_mod_cast (show w+1=p by dsimp [w]; omega)
    have hdiv (j r : ℕ) (hr : r < w) : (w*j+r)/(p-1)=j := by
      change (w*j+r)/w=j
      simp [Nat.mul_add_div hw.bot_lt, Nat.div_eq_of_lt hr]
    have hwterm : (p:ℚ)^(t+1)*b (w*(t+1)+r-w)/((w:ℚ)+1) = c p (w*t+r) := by
      unfold c
      rw [hdiv _ _ (by omega),hwcast,pow_succ,
        show w*(t+1)+r-w = w*t+r by rw [Nat.mul_succ]; omega]
      field_simp
    have h := smallRows hp3 t r hr
    change ∑ i ∈ insert w (Icc 0 r), _ = 0 at h
    rw [sum_insert (by simp; omega), hwterm] at h
    interval_cases r
    · simp only [Icc_self, sum_singleton, Nat.add_zero, Nat.sub_zero, Nat.cast_zero,
        zero_add, div_one] at h
      simp only [if_false, zero_ne_one, add_zero]
      rw [add_comm]
      convert h using 2
      unfold c
      rw [show w*(t+1)/(p-1)=t+1 by simpa using hdiv (t+1) 0 (by omega)]
    · rw [show Icc 0 1 = {0,1} by decide, sum_pair (by decide : (0:ℕ)≠1)] at h
      simp only [Nat.sub_zero, Nat.cast_zero, zero_add, div_one, Nat.add_sub_cancel,
        Nat.cast_one, one_add_one_eq_two] at h
      simp only [ite_true]
      unfold c
      rw [hdiv _ _ (by omega),hdiv _ _ (by omega),show w*(t+1)/(p-1)=t+1 by simpa using hdiv (t+1) 0 (by omega)]
      unfold c at h
      rw [hdiv _ _ (by omega)] at h
      abel_nf at h ⊢
      exact h


  /- ## Exact denominator exponents -/

  have twiceRec {p : ℕ} [Fact p.Prime] {x y z : ℚ}
      (h : res p x + res p y + res p (z/2) = 0) :
      res p (2*x) = - res p (2*y) - res p z := by
    have hz : res p z = res p (z/2) + res p (z/2) := by
      rw [← map_add]; congr 1; ring
    have hh : res p x = -res p (z/2) - res p y :=
      eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h)
    rw [two_mul,two_mul,map_add,map_add,hz,hh]
    abel

  have coeffRows {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (t : ℕ) :
      res p (c p ((p-1)*t)) = res p ((-1:ℚ)^t) ∧
      res p (2*c p ((p-1)*t+1)) = res p (-((t:ℚ)+1)*(-1:ℚ)^t) := by
    induction t with
    | zero =>
      have h1 : g 1 = 1/2 := by simpa using gregory_recurrence 1 le_rfl
      norm_num [c,b, h1,Nat.div_eq_of_lt (by omega : 1 < p-1)]
    | succ t ih =>
      have h0 := rowRec hp3 t 0 (by decide)
      simp only [if_false, zero_ne_one, add_zero] at h0
      have h0' := eq_neg_of_add_eq_zero_left h0
      rw [ih.1, ← map_neg] at h0'
      have hA : res p (c p ((p-1)*(t+1))) = res p ((-1:ℚ)^(t+1)) := by
        simpa [pow_succ] using h0'
      refine ⟨hA,?_⟩
      have h1 := rowRec hp3 t 1 le_rfl
      simp only [ite_true] at h1
      rw [twiceRec h1, ih.2, hA, ← map_neg, ← map_sub]
      congr 1
      push_cast
      rw [pow_succ]
      ring

  have intMultiple {p : ℕ} [Fact p.Prime] (k : ℕ) (x : ℚ) :
      res p ((k:ℚ)*x) = k • res p x := by rw [← nsmul_eq_mul, map_nsmul]

  have unitRes {p : ℕ} [Fact p.Prime] {x y : ℚ} (hy : y ≠ 0)
      (hyv : padicValRat p y = 0) (h : res p x = res p y) :
      x ≠ 0 ∧ padicValRat p x = 0 := by
    have hres : res p x ≠ 0 := by
      rw [h]; intro hz
      rcases res_zero.mp hz with hy'|hy' <;> simp_all
    have hx : x ≠ 0 := by intro he; simp [he] at hres
    refine ⟨hx,?_⟩
    have hdiff : res p (x-y)=0 := by rw [map_sub,h,sub_self]
    rcases res_zero.mp hdiff with he|he
    · simpa [sub_eq_zero.mp he] using hyv
    · have hm := padicValRat.min_le_padicValRat_add (p:=p)
          (q:=x-y) (r:=y) (by simpa using hx)
      simp only [sub_add_cancel,hyv, min_eq_right (by omega : 0 ≤ padicValRat p (x-y))] at hm
      have hu : ¬ 1 ≤ padicValRat p x := fun hle => hres (res_zero.mpr (Or.inr hle))
      omega

  let raw (n : ℕ) : ℚ := 2*(∑ k ∈ Icc 1 n, g k * g (n+2-k))/((n:ℚ)+1)

  have signedNumerator {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
      {t n : ℕ} (ht : 0 < t) (hn : n+1 = (p-1)*t) :
      res p ((p:ℚ)^t*((n:ℚ)+1)*raw n) =
      res p (((n+3)*(t+1)+(2*n+1):ℕ)*(-1:ℚ)^t) := by
    have hw : 1 < p-1 := by omega
    have hn0 : 0 < n := by have := Nat.le_mul_of_pos_right (p-1) ht; omega
    have hdiv (r : ℕ) (hr : r < p-1) : ((p-1)*t+r)/(p-1)=t := by
      simp [Nat.mul_add_div hw.bot_lt,Nat.div_eq_of_lt hr]
    have hc0 : c p ((p-1)*t) = (p:ℚ)^t * (-g (n+1)) := by
      unfold c
      rw [show (p-1)*t/(p-1)=t by simpa using hdiv 0 (by omega),←hn]
      simp [b]
    have hc1 : c p ((p-1)*t+1) = (p:ℚ)^t * (-g (n+2)) := by
      unfold c
      rw [hdiv 1 hw,←hn]
      simp [b]
    have hsc : (p:ℚ)^t*((n:ℚ)+1)*raw n =
        -((n+3:ℕ):ℚ)*(2*c p ((p-1)*t+1))+((2*n+1:ℕ):ℚ)*c p ((p-1)*t) := by
      unfold raw
      rw [sum_gregory_prod n hn0,hc0,hc1]
      push_cast
      field_simp
      ring
    obtain ⟨ha,hb⟩ := coeffRows hp3 t
    rw [hsc,neg_mul,map_add,map_neg,intMultiple,intMultiple,hb,ha,← intMultiple,← intMultiple,
      ← map_neg,← map_add]
    congr 1
    push_cast
    ring

  have den_exact {p : ℕ} [hp : Fact p.Prime] {x : ℚ} {e : ℕ} (he : 0 < e)
      (h : padicValRat p x = -(e:ℤ)) : padicValNat p x.den = e := by
    rw [padicValRat_def, padicValInt] at h
    have hd : p ∣ x.den := dvd_of_one_le_padicValNat (by omega)
    have hc := x.reduced
    have hnum : ¬p ∣ x.num.natAbs := by
      intro hpnum
      exact hp.out.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpnum hd)
    rw [padicValNat.eq_zero_of_not_dvd hnum] at h
    omega

  /- At first off-diagonal indices, only a root of t²+t−1 modulo p can cancel the leading term. -/
  have offDiagonal {p t n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t)
      (hn : n+1 = (p-1)*t) (hpoly : ¬ p ∣ t*t+t-1) :
      padicValNat p (a n) = t + padicValNat p t := by
    let : Fact p.Prime := ⟨hp⟩
    let D := (n+3)*(t+1)+(2*n+1)
    have hD : ¬p ∣ D := by
      intro hd
      have hsum : D+(t*t+t-1) = p*(t*(t+3)) := by
        dsimp [D]
        have h1 := Nat.sub_add_cancel (by omega : 1 ≤ p)
        have h2 := Nat.sub_add_cancel (by nlinarith : 1 ≤ t*t+t)
        nlinarith [congrArg (·*t) h1,congrArg (·*(t*t)) h1,congrArg (·*t) hn]
      exact hpoly ((Nat.dvd_add_right hd).mp (hsum ▸ dvd_mul_right p _))
    have hDz : (D:ℚ) ≠ 0 := by exact_mod_cast (show D≠0 by dsimp [D]; omega)
    have hDy : padicValRat p ((D:ℚ)*(-1:ℚ)^t) = 0 := by
      rw [padicValRat.mul hDz (by positivity),padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hD]
      simp
    obtain ⟨hsc,hv⟩ := unitRes (mul_ne_zero hDz (pow_ne_zero _ (by norm_num))) hDy
      (signedNumerator hp3 ht hn)
    have hnq : (n:ℚ)+1≠0 := by positivity
    have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    have hraw : raw n ≠ 0 := fun h => hsc (by simp [h])
    rw [padicValRat.mul (mul_ne_zero (pow_ne_zero _ hp0) hnq) hraw,
      padicValRat.mul (pow_ne_zero _ hp0) hnq,padicValRat.pow,padicValRat.self hp.one_lt,
      ← Nat.cast_one (R:=ℚ), ← Nat.cast_add,padicValRat.of_nat,hn,
      padicValNat.mul (by omega) ht.ne'] at hv
    have hunit : ¬ p ∣ p-1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [padicValNat.eq_zero_of_not_dvd hunit] at hv
    have hn0 : 0 < n := by have := Nat.le_mul_of_pos_right (p-1) ht; omega
    have ha : a n = (raw n).den := by simp [a,raw,hn0.ne']
    rw [ha]
    apply den_exact (by omega)
    omega


  /- The diagonal formula includes the extra power from p dividing n+1. -/
  have onDiagonal {p t n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t)
      (hn0 : 0 < n) (hn : n+2 = (p-1)*t) (hunit : ¬ p ∣ n+3) :
      padicValNat p (a n) = t + padicValNat p (n+1) := by
    let : Fact p.Prime := ⟨hp⟩
    let w := p-1
    have hw : 1 < w := by dsimp [w]; omega
    have hp0 : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
    have hdiv : (n+2)/w = t := by rw [hn]; exact Nat.mul_div_cancel_left _ hw.bot_lt
    have hdiv' : (n+1)/w = t-1 := by
      have := Nat.mod_add_div (n+1) w
      have hr := Nat.mod_lt (n+1) hw.bot_lt
      change n+2 = w*t at hn
      apply Nat.le_antisymm
      · have hlt : n+1 < t*w := by rw [mul_comm]; omega
        have := (Nat.div_lt_iff_lt_mul hw.bot_lt).mpr hlt
        omega
      · apply (Nat.le_div_iff_mul_le hw.bot_lt).mpr
        rw [mul_comm, Nat.mul_sub, mul_one]
        omega
    have hprev : res p ((p:ℚ)^t * b (n+1)) = 0 := by
      apply res_zero.mpr
      have he : (p:ℚ)^t*b (n+1) = p*c p (n+1) := by
        unfold c
        rw [show (n+1)/(p-1)=t-1 from hdiv',← mul_assoc,← pow_succ',
          show t-1+1=t by omega]
      rw [he]
      have hc := normalizedIntegral hp3 (n+1)
      change c p (n+1)=0 ∨ _ at hc
      rcases hc with h|h
      · left; simp [h]
      · by_cases hz : c p (n+1)=0
        · left; simp [hz]
        · right; rw [padicValRat.mul hp0 hz,padicValRat.self hp.one_lt]; omega
    have hnow : res p ((p:ℚ)^t*b (n+2)) = res p ((-1:ℚ)^t) := by
      have he := (coeffRows hp3 t).1
      rw [←hn] at he
      unfold c at he
      rw [show (n+2)/(p-1)=t from hdiv] at he
      exact he
    let D := 2*(n+3)
    have he : (p:ℚ)^t*((n:ℚ)+1)*raw n =
        -(D:ℚ)*((p:ℚ)^t*b (n+2))+((2*n+1:ℕ):ℚ)*((p:ℚ)^t*b (n+1)) := by
      unfold raw
      rw [sum_gregory_prod n hn0]; simp only [b,Nat.succ_ne_zero,if_false,D]
      push_cast
      field_simp
      ring
    have hres : res p ((p:ℚ)^t*((n:ℚ)+1)*raw n) =
        res p (-(D:ℚ)*(-1:ℚ)^t) := by
      rw [he,neg_mul,map_add,map_neg,intMultiple,intMultiple,hprev,hnow,nsmul_zero,add_zero,
        neg_mul,map_neg,intMultiple]
    have hD : ¬ p ∣ D := fun h =>
      (hp.dvd_mul.mp h).elim (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hunit
    have hy : (D:ℚ)*(-1:ℚ)^t ≠ 0 := mul_ne_zero (by dsimp [D]; positivity) (pow_ne_zero _ (by norm_num))
    rw [neg_mul] at hres
    have hvy : padicValRat p (-((D:ℚ)*(-1:ℚ)^t)) = 0 := by
      rw [padicValRat.neg,padicValRat.mul (by dsimp [D]; positivity) (pow_ne_zero _ (by norm_num)),
        padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hD]; simp
    obtain ⟨hs,hv⟩ := unitRes (neg_ne_zero.mpr hy) hvy hres
    have hnq : (n:ℚ)+1≠0 := by positivity
    have hraw : raw n ≠ 0 := fun h => hs (by simp [h])
    rw [padicValRat.mul (mul_ne_zero (pow_ne_zero _ hp0) hnq) hraw,
      padicValRat.mul (pow_ne_zero _ hp0) hnq,padicValRat.pow,padicValRat.self hp.one_lt,
      ← Nat.cast_one (R:=ℚ), ← Nat.cast_add,padicValRat.of_nat] at hv
    have ha : a n = (raw n).den := by simp [a,raw,hn0.ne']
    rw [ha]
    apply den_exact (by omega)
    omega
  exact ⟨offDiagonal,onDiagonal⟩

/-- The first off-diagonal valuation for an odd prime away from roots of t²+t−1. -/
theorem offDiagonal {p t n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t)
    (hn : n+1 = (p-1)*t) (hpoly : ¬ p ∣ t*t+t-1) :
    padicValNat p (a n) = t + padicValNat p t := valuationFormulas.1 hp hp3 ht hn hpoly

/-- The diagonal valuation, including the contribution from n+1. -/
theorem onDiagonal {p t n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (ht : 0 < t)
    (hn0 : 0 < n) (hn : n+2 = (p-1)*t) (hunit : ¬ p ∣ n+3) :
    padicValNat p (a n) = t + padicValNat p (n+1) := valuationFormulas.2 hp hp3 ht hn0 hn hunit

/-- At every odd index, the valuation at three has no exceptional residue class. -/
theorem valuationThree {t : ℕ} (ht : 0 < t) :
    padicValNat 3 (a (2*t-1)) = t + padicValNat 3 t := by
  apply offDiagonal (by decide) (by decide) ht (by omega)
  intro h
  have hsum : t*t+t = (t*t+t-1)+1 := by nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ t*t+t)]
  have he : (t*t+t)%3 = 1 := by rw [hsum,Nat.add_mod,Nat.mod_eq_zero_of_dvd h]
  rw [Nat.add_mod,Nat.mul_mod] at he
  have hb := Nat.mod_lt t (by decide : 0<3)
  interval_cases t%3 <;> norm_num at he

private theorem factorWitness {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hp3 : 3 ≤ p)
    (ho : Odd (padicValNat p N)) :
    ∃ q s m : ℕ, q.Prime ∧ Odd q ∧ (2 ^ padicValNat 2 N * q ^ (2*s+1)).Coprime m ∧
      N = (2 ^ padicValNat 2 N * q ^ (2*s+1))*m := by
  let : Fact p.Prime := ⟨hp⟩
  let B := N.divMaxPow 2
  let M := B.divMaxPow p
  have hB := Nat.pow_padicValNat_mul_divMaxPow 2 N
  change 2^padicValNat 2 N * B = N at hB
  have hB0 : B ≠ 0 := by intro h; rw [h,mul_zero] at hB; omega
  have hM := Nat.pow_padicValNat_mul_divMaxPow p B
  change p^padicValNat p B * M = B at hM
  have h2 := Nat.not_dvd_divMaxPow (by decide : 1 < 2) hN.ne'
  have hM2 : ¬2 ∣ M := by
    intro hm
    apply h2
    change 2 ∣ B
    rw [←hM]
    exact dvd_mul_of_dvd_right hm _
  have hMp := Nat.not_dvd_divMaxPow hp.one_lt hB0
  have hv : padicValNat p N = padicValNat p B := by
    rw [←hB]
    rw [padicValNat.mul (by positivity) hB0,padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))]
    simp
  obtain ⟨s,hs⟩ := ho
  have hodd := hp.odd_of_ne_two (by omega)
  refine ⟨p,s,M,hp,hodd,Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr hM2).pow_left _,(hp.coprime_iff_not_dvd.mpr hMp).pow_left _⟩,?_⟩
  rw [←hs,hv,mul_assoc,hM,hB]

/-- At even indices, the residual cases pass the diagonal tests at every eligible odd prime. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → Even n →
    (∀ p t : ℕ, p.Prime → 3 ≤ p → 0 < t → n+2=(p-1)*t → ¬p ∣ n+3 →
      Even (t+padicValNat p (n+1))) →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ Odd (padicValNat p (a n))

/-- At odd indices the residual case requires the off-diagonal test to fail at all candidates. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n →
    (∀ p t : ℕ, p.Prime → 3 ≤ p → 0 < t → n+1=(p-1)*t → ¬p ∣ t*t+t-1 →
      Even (t+padicValNat p t)) →
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ Odd (padicValNat p (a n))

theorem main : H1 → H2 → OMA.R_oeis_a332541_R2.H1 := by
  intro he ho n hn
  have hN : 0 < a n := by simp only [a,if_neg hn.ne']; exact Rat.den_pos _
  suffices h : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ Odd (padicValNat p (a n)) by
    obtain ⟨p,hp,h3,hv⟩ := h; exact factorWitness hN hp h3 hv
  by_contra h
  push Not at h
  rcases Nat.even_or_odd n with hpar|hpar
  · have hr := he n hn hpar (by
      intro p t hp h3 ht hidx hc
      rw [← onDiagonal hp h3 ht hn hidx hc]
      exact Nat.not_odd_iff_even.mp (h p hp h3))
    exact hr.elim fun p ⟨hp,h3,hv⟩ => h p hp h3 hv
  · have hr := ho n hn hpar (by
      intro p t hp h3 ht hidx hc
      rw [← offDiagonal hp h3 ht hidx hc]
      exact Nat.not_odd_iff_even.mp (h p hp h3))
    exact hr.elim fun p ⟨hp,h3,hv⟩ => h p hp h3 hv

end OMA.R_oeis_a332541_R2_H1_R1

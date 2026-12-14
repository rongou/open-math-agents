import OMAStatements.S_oeis_a290268

/-!
OEIS A290268: signed coefficients in the derivatives of x^(x²).
The predicted family of holes is proved for all derivative orders via finite
differences. The two remaining cases address disjoint powers of x. The
cardinality lemma adapts the MIT-0 work of Vladimir Reshetnikov / ProveIt
Contributors (source blob 29bf97f1d313e7e3e54e8ebb53d041e67f765024).
Afires (project initiation and research coordination); derivation,
formalization and verification by Codex. Account: balacccpbule-ux.
-/

/-! Exact finite differences for the coefficients of the expanded derivatives.
The descending factorial polynomial is encoded over the rationals. -/
namespace A290268Kernel
open Polynomial Finset OMA.S_oeis_a290268
open scoped fwdDiff


lemma diff_iter_zero (k : ℕ) :
    (fwdDiff (2 : ℚ))^[k] (fun _ : ℚ ↦ (0 : ℚ)) = fun _ ↦ 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; simp only [fwdDiff_const]

lemma diff_iter_mul_linear (f : ℚ → ℚ) (k : ℕ) (x a : ℚ) :
    (fwdDiff (2 : ℚ))^[k + 1] (fun z ↦ (z - a) * f z) x =
      (x + 2 * ((k : ℚ) + 1) - a) * (fwdDiff (2 : ℚ))^[k + 1] f x +
        (2 * ((k : ℚ) + 1)) * (fwdDiff (2 : ℚ))^[k] f x := by
  induction k generalizing x with
  | zero => simp only [Nat.zero_add, Function.iterate_one, Function.iterate_zero, id_eq, fwdDiff]; ring
  | succ k ih =>
      rw [Function.iterate_succ_apply', fwdDiff, ih, ih]
      simp only [Nat.cast_add, Nat.cast_one]
      simp only [Function.iterate_succ_apply', fwdDiff]
      ring

lemma diff_iter_shift (f : ℚ → ℚ) (k : ℕ) (x : ℚ) :
    (fwdDiff (2 : ℚ))^[k] f (x + 2) =
      (fwdDiff (2 : ℚ))^[k] f x + (fwdDiff (2 : ℚ))^[k + 1] f x := by
  rw [Function.iterate_succ_apply', fwdDiff]
  ring

theorem original_triangle_zero : ∀ (n : ℕ) (i : ℤ) (k : ℕ),
    (n : ℤ) + i < 2 * (k : ℤ) → OMA.S_oeis_a290268.c n i k = 0
  | 0, i, k, h => by
      rw [OMA.S_oeis_a290268.c]
      split_ifs with hi
      · obtain ⟨rfl, rfl⟩ := hi
        norm_num at h
      · rfl
  | n + 1, i, k, h => by
      have h1 := original_triangle_zero n (i - 1) k (by omega)
      have h2 := original_triangle_zero n (i + 1) k (by omega)
      have h3 := original_triangle_zero n (i + 1) (k + 1) (by push_cast; omega)
      rw [OMA.S_oeis_a290268.c, h1, h2, h3]
      by_cases hk : k = 0
      · simp [hk]
      · have h4 := original_triangle_zero n (i - 1) (k - 1) (by omega)
        rw [if_neg hk, h4]
        ring

theorem falling_difference_identity (n D k : ℕ) :
    (k.factorial : ℚ) * (c n (2*((k:ℤ)+D)-n) k : ℚ) =
    (fwdDiff (2:ℚ))^[k] (fun z : ℚ =>
      ((∏ i ∈ range n, (X - C (i:ℚ))).comp (C z + X)).coeff D) (2*D) := by
  let fallingPoly (n : ℕ) : Polynomial ℚ :=
    ∏ i ∈ range n, (X - C (i : ℚ))
  let shiftCoeff (n D : ℕ) (z : ℚ) : ℚ :=
    ((fallingPoly n).comp (C z + X)).coeff D
  let diffCoeff (n D k : ℕ) : ℚ :=
    (fwdDiff (2 : ℚ))^[k] (shiftCoeff n D) (2 * (D : ℚ))
  have fallingPoly_succ (n : ℕ) :
      fallingPoly (n + 1) = (X - C (n : ℚ)) * fallingPoly n := by
    simp only [fallingPoly, prod_range_succ]
    ring
  have shiftCoeff_succ_zero (n : ℕ) (z : ℚ) :
      shiftCoeff (n + 1) 0 z = (z - n) * shiftCoeff n 0 z := by
    unfold shiftCoeff
    rw [fallingPoly_succ]
    have hp : ((X - C (n : ℚ)) * fallingPoly n).comp (C z + X) =
        (X + C (z - n)) * (fallingPoly n).comp (C z + X) := by
      simp only [mul_comp, sub_comp, X_comp, C_comp, map_sub]
      ring
    rw [hp, add_mul, coeff_add, coeff_X_mul_zero, coeff_C_mul]
    ring
  have shiftCoeff_succ_succ (n D : ℕ) (z : ℚ) :
      shiftCoeff (n + 1) (D + 1) z =
        (z - n) * shiftCoeff n (D + 1) z + shiftCoeff n D z := by
    unfold shiftCoeff
    rw [fallingPoly_succ]
    have hp : ((X - C (n : ℚ)) * fallingPoly n).comp (C z + X) =
        (X + C (z - n)) * (fallingPoly n).comp (C z + X) := by
      simp only [mul_comp, sub_comp, X_comp, C_comp, map_sub]
      ring
    rw [hp, add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    ring
  have diffCoeff_zero_zero (k : ℕ) :
      diffCoeff 0 0 k = if k = 0 then 1 else 0 := by
    cases k with
    | zero => simp [diffCoeff, shiftCoeff, fallingPoly]
    | succ k =>
        unfold diffCoeff
        have hf : shiftCoeff 0 0 = fun _ : ℚ ↦ (1 : ℚ) := by
          funext x
          simp [shiftCoeff, fallingPoly]
        rw [hf, Function.iterate_succ_apply, fwdDiff_const, diff_iter_zero]
        simp
  have diffCoeff_zero_succ (D k : ℕ) : diffCoeff 0 (D + 1) k = 0 := by
    unfold diffCoeff
    have hf : shiftCoeff 0 (D + 1) = fun _ : ℚ ↦ (0 : ℚ) := by
      funext x
      simp [shiftCoeff, fallingPoly, Polynomial.coeff_one]
    rw [hf, diff_iter_zero]
  have diffCoeff_succ_zero_zero (n : ℕ) :
      diffCoeff (n + 1) 0 0 = -(n : ℚ) * diffCoeff n 0 0 := by
    simp only [diffCoeff, Function.iterate_zero, id_eq, Nat.cast_zero, mul_zero]
    rw [shiftCoeff_succ_zero]
    ring
  have diffCoeff_succ_zero_succ (n k : ℕ) :
      diffCoeff (n + 1) 0 (k + 1) =
        (2 * ((k : ℚ) + 1) - n) * diffCoeff n 0 (k + 1) +
          (2 * ((k : ℚ) + 1)) * diffCoeff n 0 k := by
    unfold diffCoeff
    have hf : shiftCoeff (n + 1) 0 = fun z ↦ (z - n) * shiftCoeff n 0 z :=
      funext (shiftCoeff_succ_zero n)
    rw [hf, diff_iter_mul_linear]
    simp
  have diffCoeff_succ_succ (n D k : ℕ) :
      diffCoeff (n + 1) (D + 1) k =
        (2 * ((D : ℚ) + (k : ℚ) + 1) - n) * diffCoeff n (D + 1) k +
          (if k = 0 then 0 else 2 * (k : ℚ) * diffCoeff n (D + 1) (k - 1)) +
            diffCoeff n D k + diffCoeff n D (k + 1) := by
    have hf : shiftCoeff (n + 1) (D + 1) =
        (fun z ↦ (z - n) * shiftCoeff n (D + 1) z) + shiftCoeff n D := by
      funext z
      exact shiftCoeff_succ_succ n D z
    have hshift : (fwdDiff (2 : ℚ))^[k] (shiftCoeff n D) (2 * ((D + 1 : ℕ) : ℚ)) =
        diffCoeff n D k + diffCoeff n D (k + 1) := by
      rw [show 2 * ((D + 1 : ℕ) : ℚ) = 2 * (D : ℚ) + 2 by push_cast; ring]
      exact diff_iter_shift (shiftCoeff n D) k (2 * (D : ℚ))
    unfold diffCoeff at hshift
    unfold diffCoeff
    rw [hf, fwdDiff_iter_add]
    simp only [Pi.add_apply]
    rw [hshift]
    cases k with
    | zero => simp; ring
    | succ k =>
        rw [diff_iter_mul_linear]
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
        ring
  have factorial_mul_c_of_index (n : ℕ) : ∀ (D k : ℕ) (j : ℤ),
      2 * ((k : ℤ) + D) = (n : ℤ) + j →
        (k.factorial : ℚ) * (OMA.S_oeis_a290268.c n j k : ℚ) = diffCoeff n D k := by
    induction n with
    | zero =>
        intro D k j hj
        cases D with
        | zero =>
            cases k with
            | zero =>
                have hj0 : j = 0 := by omega
                subst j
                simp [OMA.S_oeis_a290268.c, diffCoeff_zero_zero]
            | succ k =>
                have hj0 : j ≠ 0 := by omega
                simp [OMA.S_oeis_a290268.c, hj0, diffCoeff_zero_zero]
        | succ D =>
            have hj0 : j ≠ 0 := by omega
            simp [OMA.S_oeis_a290268.c, hj0, diffCoeff_zero_succ]
    | succ n ih =>
        intro D k j hj
        cases D with
        | zero =>
            have hz1 := original_triangle_zero n (j - 1) k (by omega)
            have hz3 := original_triangle_zero n (j + 1) (k + 1) (by omega)
            have h2 := ih 0 k (j + 1) (by omega)
            have hjq : (j : ℚ) + 1 = 2 * (k : ℚ) - n := by
              have hz : j + 1 = 2 * (k : ℤ) - n := by omega
              exact_mod_cast hz
            cases k with
            | zero =>
                rw [OMA.S_oeis_a290268.c, hz1, hz3]
                simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_add,
                  zero_mul, add_zero, ↓reduceIte, one_mul] at h2 ⊢
                rw [diffCoeff_succ_zero_zero]
                push_cast
                rw [hjq]
                simp only [Nat.cast_zero, mul_zero, zero_sub] at h2 ⊢
                exact congrArg (fun z : ℚ ↦ -(n : ℚ) * z) h2
            | succ k =>
                have h4 := ih 0 k (j - 1) (by omega)
                rw [OMA.S_oeis_a290268.c, hz1, hz3, if_neg (by omega)]
                rw [diffCoeff_succ_zero_succ]
                simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
                  Nat.cast_add, Nat.cast_one] at h2 h4 ⊢
                push_cast
                simp only [Nat.cast_add, Nat.cast_one] at hjq
                rw [← hjq]
                linear_combination ((j : ℚ) + 1) * h2 + 2 * ((k : ℚ) + 1) * h4
        | succ D =>
            have h1 := ih D k (j - 1) (by omega)
            have h2 := ih (D + 1) k (j + 1) (by omega)
            have h3 := ih D (k + 1) (j + 1) (by omega)
            have hjq : (j : ℚ) + 1 = 2 * ((D : ℚ) + (k : ℚ) + 1) - n := by
              have hz : j + 1 = 2 * ((D : ℤ) + (k : ℤ) + 1) - n := by omega
              exact_mod_cast hz
            cases k with
            | zero =>
                rw [OMA.S_oeis_a290268.c]
                rw [diffCoeff_succ_succ]
                simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
                  Nat.cast_zero, zero_add, zero_mul, add_zero,
                  ↓reduceIte, one_mul] at h1 h2 h3 ⊢
                push_cast
                simp only [Nat.cast_zero, add_zero] at hjq
                rw [← hjq]
                linear_combination h1 + ((j : ℚ) + 1) * h2 + h3
            | succ k =>
                have h4 := ih (D + 1) k (j - 1) (by omega)
                rw [OMA.S_oeis_a290268.c, if_neg (by omega)]
                rw [diffCoeff_succ_succ]
                simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
                  Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, ↓reduceIte] at h1 h2 h3 h4 ⊢
                push_cast
                simp only [Nat.cast_add, Nat.cast_one] at hjq
                rw [← hjq]
                linear_combination h1 + ((j : ℚ) + 1) * h2 + h3 +
                  2 * ((k : ℚ) + 1) * h4
  exact factorial_mul_c_of_index n D k _ (by omega)


lemma coeff_neg_input (p : Polynomial ℚ) (d : ℕ) :
    (p.comp (-X)).coeff d = (-1 : ℚ)^d * p.coeff d := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simp [add_comp, ha, hb, mul_add]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    rw [show (-X : Polynomial ℚ) = C (-1 : ℚ) * X by simp, mul_pow, ← map_pow]
    simp only [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst d; ring
    · ring

lemma reflected_difference (f : ℚ → ℚ) (b s h : ℚ)
    (hf : ∀ z, f (b-z) = s * f z) (k : ℕ) (z : ℚ) :
    (fwdDiff h)^[k] f (b-z-k*h) = s * (-1 : ℚ)^k * (fwdDiff h)^[k] f z := by
  induction k generalizing z with
  | zero => simpa using hf z
  | succ k ih =>
    simp only [Function.iterate_succ_apply', fwdDiff]
    change (fwdDiff h)^[k] f (b-z-(k+1:ℕ)*h+h) - (fwdDiff h)^[k] f (b-z-(k+1:ℕ)*h) =
      s * (-1 : ℚ)^(k+1) * ((fwdDiff h)^[k] f (z+h) - (fwdDiff h)^[k] f z)
    push_cast
    rw [show b-z-((k:ℚ)+1)*h+h=b-z-k*h by ring,
        show b-z-((k:ℚ)+1)*h=b-(z+h)-k*h by ring, ih z, ih (z+h), pow_succ]
    ring

theorem vanishing_difference (k D : ℕ) (hpar : Even (k+D)) :
    (fwdDiff (2:ℚ))^[k] (fun z : ℚ =>
      ((∏ i ∈ range (2*k+4*D+1), (X - C (i:ℚ))).comp (C z + X)).coeff D) (2*D) = 0 := by
  let P (n : ℕ) : Polynomial ℚ := ∏ i ∈ range n, (X - C (i : ℚ))
  let value (n D : ℕ) (z : ℚ) : ℚ := ((P n).comp (C z + X)).coeff D
  have mirror_comp (n : ℕ) (z : ℚ) :
      (P n).comp (C ((n : ℚ)-1-z) + X) =
        C ((-1 : ℚ)^n) * ((P n).comp (C z + X)).comp (-X) := by
    simp only [P, Polynomial.prod_comp, sub_comp, C_comp, X_comp, add_comp]
    rw [← prod_range_reflect (fun i : ℕ => (C ((n : ℚ)-1-z)+X) - C (i:ℚ)) n]
    calc
      _ = ∏ i ∈ range n, C (-1 : ℚ) * (C z + -X - C (i:ℚ)) := by
        apply prod_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        have he : ((n - 1 - i : ℕ) : ℚ) = (n : ℚ)-1-i := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ n)]
          simp
        rw [he]
        simp only [map_sub, map_one, map_neg]
        ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, map_pow]
  have value_reflect (n D : ℕ) (z : ℚ) :
      value n D ((n : ℚ)-1-z) = (-1 : ℚ)^(n+D) * value n D z := by
    simp only [value, mirror_comp, coeff_C_mul, coeff_neg_input, pow_add]
    ring
  have hole_kernel (k D : ℕ) (he : Even (k+D)) :
      (fwdDiff (2:ℚ))^[k] (value (2*k+4*D+1) D) (2*D) = 0 := by
    let n := 2*k+4*D+1
    have h := reflected_difference (value n D) ((n:ℚ)-1) ((-1:ℚ)^(n+D)) 2
      (value_reflect n D) k (2*D)
    have hz : (n:ℚ)-1-2*D-k*2 = 2*D := by dsimp [n]; push_cast; ring
    rw [hz, ← pow_add] at h
    have ho : Odd (n+D+k) := by
      obtain ⟨t,ht⟩ := he
      exact ⟨k+2*D+t, by dsimp [n]; omega⟩
    rw [ho.neg_one_pow] at h
    change (fwdDiff (2:ℚ))^[k] (value n D) (2*D) = 0
    linarith
  exact hole_kernel k D hpar

theorem centered_hole (k D : ℕ) (h : Even (k+D)) :
    c (2*k+4*D+1) (-2*(D:ℤ)-1) k = 0 := by
  let n := 2*k+4*D+1
  have he := (falling_difference_identity n D k).trans (vanishing_difference k D h)
  have hindex : 2*((k:ℤ)+D)-(n:ℤ) = -2*(D:ℤ)-1 := by
    dsimp [n]; push_cast; ring
  rw [hindex] at he
  have hfac : (k.factorial:ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  exact_mod_cast (mul_eq_zero.mp he).resolve_left hfac

theorem prescribed_holes (n : ℕ) (i : ℤ) (k : ℕ)
    (hn : (n : ℤ) % 2 = 1) (hm : (-i) % 4 = (n : ℤ) % 4)
    (hi : 3 ≤ -i) (hb : 2*(-i)-1 ≤ (n : ℤ)) (hk : 2*(k:ℤ) = (n:ℤ)+2*i+1) :
    c n i k = 0 := by
  let d := ((-i-1)/2).toNat
  have hd : (d:ℤ) = (-i-1)/2 := Int.toNat_of_nonneg (by omega)
  have hid : i = -2*(d:ℤ)-1 := by omega
  have hnd : n = 2*k+4*d+1 := by omega
  have he : Even (k+d) := by
    rw [Nat.even_iff]
    omega
  rw [hnd, hid]
  exact centered_hole k d he

end A290268Kernel

/-!
Finite lattice counting for the A290268 reduction. Adapted from Vladimir
Reshetnikov's ProveIt Count.lean, source blob
29bf97f1d313e7e3e54e8ebb53d041e67f765024, under MIT-0.
All helper functions and helper propositions are proof-local, so the final
reduction introduces no top-level definitions beyond its numbered hypotheses.
-/

namespace OMA.R_oeis_a290268_R1

open Finset

theorem support_cardinality (n : ℕ) :
    (((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (n : ℤ))).filter fun p =>
      ((n : ℤ) + p.1) % 2 = 0 ∧
        ((0 ≤ p.1 ∧ 2 * p.2 ≤ (n : ℤ) + p.1) ∨
          (p.1 < 0 ∧ 2 * p.2 ≤ (n : ℤ) + p.1 - 2 ∧
            ¬((n : ℤ) % 2 = 1 ∧ (-p.1) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -p.1 ∧
              2 * (-p.1) - 1 ≤ (n : ℤ) ∧ 2 * p.2 = (n : ℤ) + 2 * p.1 + 1)))).card =
      (if n % 2 = 0 then n ^ 2 / 2 + n + 1 else (n + 1) ^ 2 / 2 - (n + 1) / 8) := by
  classical
  let closedForm (n : ℕ) : ℕ :=
    if n % 2 = 0 then n ^ 2 / 2 + n + 1 else (n + 1) ^ 2 / 2 - (n + 1) / 8

  /- The conjectured support set of the coefficient array of the n-th
  derivative: pairs `(j, k)` as described in the module docstring.  The removed
  point condition `2k = n + 2j + 1` encodes `k = (n - 2r + 1) / 2` with
  `r = -j`. -/
  let S (n : ℕ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (n : ℤ))).filter fun p =>
      ((n : ℤ) + p.1) % 2 = 0 ∧
        ((0 ≤ p.1 ∧ 2 * p.2 ≤ (n : ℤ) + p.1) ∨
          (p.1 < 0 ∧ 2 * p.2 ≤ (n : ℤ) + p.1 - 2 ∧
            ¬((n : ℤ) % 2 = 1 ∧ (-p.1) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -p.1 ∧
              2 * (-p.1) - 1 ≤ (n : ℤ) ∧ 2 * p.2 = (n : ℤ) + 2 * p.1 + 1)))

  /- Membership in the support set, spelled out. -/
  have mem_S (n : ℕ) (j k : ℤ) :
      (j, k) ∈ S n ↔
        ((n : ℤ) + j) % 2 = 0 ∧ 0 ≤ k ∧
          ((0 ≤ j ∧ j ≤ (n : ℤ) ∧ 2 * k ≤ (n : ℤ) + j) ∨
            (j < 0 ∧ 2 * k ≤ (n : ℤ) + j - 2 ∧
              ¬((n : ℤ) % 2 = 1 ∧ (-j) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -j ∧
                2 * (-j) - 1 ≤ (n : ℤ) ∧ 2 * k = (n : ℤ) + 2 * j + 1))) := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega

  /- The support set lies in the window `-n ≤ j ≤ n`, `0 ≤ k ≤ n` used by the
  counting function `a`. -/
  have S_subset_window (n : ℕ) :
      S n ⊆ (Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (n : ℤ)) :=
    Finset.filter_subset _ _

  /- Size of the column `j = n - 2i` of the support set: `n - i + 1` for a
  nonnegative column, `n - i` for a negative column, minus one for the removed
  point when `n` is odd, `i ≡ n (mod 2)`, `n + 3 ≤ 2i` and `4i ≤ 3n + 1`
  (the translation of `r ≥ 3`, `r ≡ n (mod 4)`, `2r - 1 ≤ n` to `r = 2i - n`). -/
  let colCard (n i : ℕ) : ℕ :=
    if 2 * i ≤ n then n - i + 1
    else if n % 2 = 1 ∧ i % 2 = 1 ∧ n + 3 ≤ 2 * i ∧ 4 * i ≤ 3 * n + 1 then n - i - 1
    else n - i

  /- The fiber of `S n` over the column `j = n - 2i` has `colCard n i`
  elements. -/
  have card_fiber (n i : ℕ) (hi : i < n + 1) :
      ((S n).filter fun p => p.1 = (n : ℤ) - 2 * (i : ℤ)).card = colCard n i := by
    have hinj : Function.Injective fun k : ℤ => ((n : ℤ) - 2 * (i : ℤ), k) :=
      fun a b hab => (Prod.ext_iff.mp hab).2
    by_cases h2 : 2 * i ≤ n
    · -- nonnegative column: `k` ranges over `Icc 0 (n - i)`
      have himg : ((S n).filter fun p => p.1 = (n : ℤ) - 2 * (i : ℤ))
          = (Finset.Icc (0 : ℤ) ((n : ℤ) - (i : ℤ))).image
              (fun k => ((n : ℤ) - 2 * (i : ℤ), k)) := by
        ext ⟨j, k⟩
        simp only [Finset.mem_filter, mem_S, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
        constructor
        · rintro ⟨hS, rfl⟩
          exact ⟨k, ⟨by omega, by omega⟩, rfl, rfl⟩
        · rintro ⟨k', ⟨hk0, hk1⟩, hj, rfl⟩
          exact ⟨by omega, hj.symm⟩
      rw [himg, Finset.card_image_of_injective _ hinj, Int.card_Icc]
      simp only [colCard]
      split_ifs <;> omega
    · by_cases hh : n % 2 = 1 ∧ i % 2 = 1 ∧ n + 3 ≤ 2 * i ∧ 4 * i ≤ 3 * n + 1
      · -- negative column with a removed point
        have himg : ((S n).filter fun p => p.1 = (n : ℤ) - 2 * (i : ℤ))
            = ((Finset.Icc (0 : ℤ) ((n : ℤ) - (i : ℤ) - 1)).erase
                  (((3 * n + 1 - 4 * i) / 2 : ℕ) : ℤ)).image
                (fun k => ((n : ℤ) - 2 * (i : ℤ), k)) := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, mem_S, Finset.mem_image, Finset.mem_erase,
            Finset.mem_Icc, Prod.mk.injEq]
          constructor
          · rintro ⟨hS, rfl⟩
            exact ⟨k, ⟨by omega, by omega, by omega⟩, rfl, rfl⟩
          · rintro ⟨k', ⟨hne, hk0, hk1⟩, hj, rfl⟩
            exact ⟨by omega, hj.symm⟩
        have hmem : (((3 * n + 1 - 4 * i) / 2 : ℕ) : ℤ) ∈
            Finset.Icc (0 : ℤ) ((n : ℤ) - (i : ℤ) - 1) := by
          rw [Finset.mem_Icc]
          omega
        rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem hmem,
          Int.card_Icc]
        simp only [colCard]
        split_ifs <;> omega
      · -- negative column, no removed point
        have himg : ((S n).filter fun p => p.1 = (n : ℤ) - 2 * (i : ℤ))
            = (Finset.Icc (0 : ℤ) ((n : ℤ) - (i : ℤ) - 1)).image
                (fun k => ((n : ℤ) - 2 * (i : ℤ), k)) := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, mem_S, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
          constructor
          · rintro ⟨hS, rfl⟩
            exact ⟨k, ⟨by omega, by omega⟩, rfl, rfl⟩
          · rintro ⟨k', ⟨hk0, hk1⟩, hj, rfl⟩
            exact ⟨by omega, hj.symm⟩
        rw [himg, Finset.card_image_of_injective _ hinj, Int.card_Icc]
        simp only [colCard]
        split_ifs <;> omega

  /- Odd numbers below `b`: there are `b / 2` of them. -/
  have card_odd_range (b : ℕ) :
      ((Finset.range b).filter fun i => i % 2 = 1).card = b / 2 := by
    induction b with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : m % 2 = 1
      · rw [if_pos h, Finset.card_insert_of_notMem
          (fun hmem => absurd (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
            (lt_irrefl m)), ih]
        omega
      · rw [if_neg h, ih]
        omega

  /- Odd numbers in `[a, b)`: there are `b / 2 - a / 2` of them. -/
  have card_odd_Ico (a b : ℕ) (hab : a ≤ b) :
      ((Finset.Ico a b).filter fun i => i % 2 = 1).card = b / 2 - a / 2 := by
    have key := card_odd_range b
    rw [Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab,
      Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 a b))] at key
    have h0 := card_odd_range a
    rw [Finset.range_eq_Ico] at h0
    omega

  /- For even `n` there are no removed points. -/
  have card_hole_even (n : ℕ) (hn : n % 2 = 0) :
      ((Finset.range (n + 1)).filter fun i =>
        n % 2 = 1 ∧ i % 2 = 1 ∧ n + 3 ≤ 2 * i ∧ 4 * i ≤ 3 * n + 1).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    omega

  /- For odd `n` the removed points are counted by `⌊(n + 1) / 8⌋`. -/
  have card_hole_odd (n : ℕ) (hn : n % 2 = 1) :
      ((Finset.range (n + 1)).filter fun i =>
        n % 2 = 1 ∧ i % 2 = 1 ∧ n + 3 ≤ 2 * i ∧ 4 * i ≤ 3 * n + 1).card = (n + 1) / 8 := by
    have hset : ((Finset.range (n + 1)).filter fun i =>
          n % 2 = 1 ∧ i % 2 = 1 ∧ n + 3 ≤ 2 * i ∧ 4 * i ≤ 3 * n + 1)
        = (Finset.Ico ((n + 3) / 2) ((3 * n + 1) / 4 + 1)).filter fun i => i % 2 = 1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hset, card_odd_Ico _ _ (by omega)]
    -- The remaining identity `((3n+1)/4+1)/2 - ((n+3)/2)/2 = (n+1)/8` mixes three
    -- nested divisions; expose the residue of `n` mod 8 so every quotient becomes
    -- linear, then `omega` closes each case.
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 8 ∧ n = 8 * q + r :=
      ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r <;> omega

  /- Column-count summation: the total size of the support set. -/
  have sum_colCard (n : ℕ) :
      ∑ i ∈ Finset.range (n + 1), colCard n i = closedForm n := by
    have key : ∀ i ∈ Finset.range (n + 1),
        colCard n i +
            (if n % 2 = 1 ∧ i % 2 = 1 ∧ n + 3 ≤ 2 * i ∧ 4 * i ≤ 3 * n + 1 then 1 else 0)
          = (n - i) + (if 2 * i ≤ n then 1 else 0) := by
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [colCard]
      split_ifs <;> omega
    have hsum := Finset.sum_congr rfl key
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter,
      ← Finset.card_filter] at hsum
    have hpos : ((Finset.range (n + 1)).filter fun i => 2 * i ≤ n).card = n / 2 + 1 := by
      have hp : ((Finset.range (n + 1)).filter fun i => 2 * i ≤ n)
          = Finset.range (n / 2 + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hp, Finset.card_range]
    have hrefl : ∑ j ∈ Finset.range (n + 1), (n - j) = ∑ j ∈ Finset.range (n + 1), j := by
      simpa using Finset.sum_range_reflect (fun j => j) (n + 1)
    have h2G : (∑ i ∈ Finset.range (n + 1), i) * 2 = n * n + n := by
      have h := Finset.sum_range_id_mul_two (n + 1)
      simp only [Nat.add_sub_cancel] at h
      rw [h]; ring
    by_cases hpar : n % 2 = 0
    · have hHc := card_hole_even n hpar
      simp only [closedForm, if_pos hpar, pow_two]
      set s := n * n with hs
      omega
    · have hHc := card_hole_odd n (by omega)
      simp only [closedForm, if_neg hpar]
      have hsq : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
      rw [hsq]
      set s := n * n with hs
      omega

  /- **The main count**: the conjectured support set has exactly `closedForm n`
  elements. -/
  have card_S (n : ℕ) : (S n).card = closedForm n := by
    have hmem : ∀ p ∈ S n, (fun p : ℤ × ℤ => p.1) p ∈
        (Finset.range (n + 1)).image fun i : ℕ => (n : ℤ) - 2 * (i : ℤ) := by
      rintro ⟨j, k⟩ hp
      rw [mem_S] at hp
      simp only [Finset.mem_image, Finset.mem_range]
      exact ⟨((n : ℤ) - j).toNat / 2, by omega, by omega⟩
    have hinj : ∀ x ∈ Finset.range (n + 1), ∀ y ∈ Finset.range (n + 1),
        (n : ℤ) - 2 * (x : ℤ) = (n : ℤ) - 2 * (y : ℤ) → x = y := by
      intro x _ y _ h
      omega
    calc (S n).card
        = ∑ i ∈ Finset.range (n + 1),
            ((S n).filter fun p => p.1 = (n : ℤ) - 2 * (i : ℤ)).card := by
          rw [Finset.card_eq_sum_card_fiberwise hmem, Finset.sum_image hinj]
      _ = ∑ i ∈ Finset.range (n + 1), colCard n i :=
          Finset.sum_congr rfl fun i hi => card_fiber n i (Finset.mem_range.mp hi)
      _ = closedForm n := sum_colCard n

  -- Numeric validation of the definition of `S` against the OEIS values.

  exact card_S n

theorem even_count_of_quasipolynomial (g : ℕ → ℕ)
    (hg : ∀ n, g n = if n % 2 = 0 then n ^ 2 / 2 + n + 1
      else (n + 1) ^ 2 / 2 - (n + 1) / 8) (m : ℕ) :
    g (2 * m) = 2 * m ^ 2 + 2 * m + 1 := by
  rw [hg, if_pos (show 2 * m % 2 = 0 by omega),
    show (2 * m) ^ 2 = 4 * (m * m) by ring, show m ^ 2 = m * m by ring]
  generalize m * m = s
  omega

theorem odd_count_of_quasipolynomial (g : ℕ → ℕ)
    (hg : ∀ n, g n = if n % 2 = 0 then n ^ 2 / 2 + n + 1
      else (n + 1) ^ 2 / 2 - (n + 1) / 8) (m : ℕ) :
    g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4 := by
  rw [hg, if_neg (show ¬(2 * m + 1) % 2 = 0 by omega),
    show (2 * m + 1 + 1) ^ 2 = 4 * (m * m) + 8 * m + 4 by ring,
    show (m + 1) ^ 2 = m * m + 2 * m + 1 by ring]
  generalize m * m = s
  omega

end OMA.R_oeis_a290268_R1

/-! Exact official-array counting bridge. The finite lattice cardinality lemma
is licensed MIT-0 and credited in A290268CountStandalone. No helper function
is introduced at top level; the support set and the logarithm-index embedding
are local to the proof. -/

namespace OMA.R_oeis_a290268_R1

open OMA.S_oeis_a290268 Finset

theorem c_eq_zero_of_gt : ∀ (n : ℕ) (i : ℤ) (j : ℕ),
    (n : ℤ) < i → c n i j = 0
  | 0, i, j, hi => by
      rw [c, if_neg]
      rintro ⟨rfl, _⟩
      omega
  | n + 1, i, j, hi => by
      have h₁ := c_eq_zero_of_gt n (i - 1) j (by omega)
      have h₂ := c_eq_zero_of_gt n (i + 1) j (by omega)
      have h₃ := c_eq_zero_of_gt n (i + 1) (j + 1) (by omega)
      have h₄ := c_eq_zero_of_gt n (i - 1) (j - 1) (by omega)
      simp only [c, h₁, h₂, h₃, h₄, mul_zero, add_zero]
      split_ifs <;> ring

theorem c_eq_zero_of_parity : ∀ (n : ℕ) (i : ℤ) (j : ℕ),
    ((n : ℤ) + i) % 2 = 1 → c n i j = 0
  | 0, i, j, hi => by
      rw [c, if_neg]
      rintro ⟨rfl, _⟩
      norm_num at hi
  | n + 1, i, j, hi => by
      have h₁ := c_eq_zero_of_parity n (i - 1) j (by omega)
      have h₂ := c_eq_zero_of_parity n (i + 1) j (by omega)
      have h₃ := c_eq_zero_of_parity n (i + 1) (j + 1) (by omega)
      have h₄ := c_eq_zero_of_parity n (i - 1) (j - 1) (by omega)
      simp only [c, h₁, h₂, h₃, h₄, mul_zero, add_zero]
      split_ifs <;> ring

theorem c_eq_zero_of_two_j_gt : ∀ (n : ℕ) (i : ℤ) (j : ℕ),
    (n : ℤ) + i < 2 * (j : ℤ) → c n i j = 0
  | 0, i, j, h => by
      rw [c, if_neg]
      rintro ⟨rfl, rfl⟩
      omega
  | n + 1, i, j, h => by
      have h₁ := c_eq_zero_of_two_j_gt n (i - 1) j (by omega)
      have h₂ := c_eq_zero_of_two_j_gt n (i + 1) j (by omega)
      have h₃ := c_eq_zero_of_two_j_gt n (i + 1) (j + 1) (by omega)
      rw [c, h₁, h₂, h₃]
      by_cases hj : j = 0
      · simp [hj]
      · have h₄ := c_eq_zero_of_two_j_gt n (i - 1) (j - 1) (by omega)
        simp [hj, h₄]

/-- Negative columns have no term at the top triangular logarithm degree. -/
theorem c_negtop_eq_zero : ∀ (n : ℕ) (i : ℤ) (j : ℕ),
    (n : ℤ) + i = 2 * (j : ℤ) → i < 0 → c n i j = 0
  | 0, i, j, _, hi => by
      rw [c, if_neg]
      rintro ⟨rfl, _⟩
      omega
  | n + 1, i, j, hij, hi => by
      have h₂ := c_eq_zero_of_two_j_gt n (i - 1) j (by omega)
      have h₄ := c_eq_zero_of_two_j_gt n (i + 1) (j + 1) (by omega)
      have h₃ : (i + 1) * c n (i + 1) j = 0 := by
        rcases lt_or_eq_of_le (show i + 1 ≤ 0 by omega) with hlt | heq
        · rw [c_negtop_eq_zero n (i + 1) j (by omega) hlt, mul_zero]
        · rw [heq, zero_mul]
      rw [c, h₂, h₄, h₃]
      by_cases hj : j = 0
      · simp [hj]
      · have h₁ := c_negtop_eq_zero n (i - 1) (j - 1) (by omega) (by omega)
        simp [hj, h₁]

/-- Every actual nonzero coefficient lies in the prescribed support, once the
hole vanishing is known. This direction uses no nonvanishing conjecture. -/
theorem permitted_of_c_ne_zero
    (hhole : ∀ (n : ℕ) (i : ℤ) (j : ℕ),
      (n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
        2 * (-i) - 1 ≤ (n : ℤ) ∧ 2 * (j : ℤ) = (n : ℤ) + 2 * i + 1 → c n i j = 0)
    (n : ℕ) (i : ℤ) (j : ℕ) (hne : c n i j ≠ 0) :
    ((n : ℤ) + i) % 2 = 0 ∧ 0 ≤ (j : ℤ) ∧
      ((0 ≤ i ∧ i ≤ (n : ℤ) ∧ 2 * (j : ℤ) ≤ (n : ℤ) + i) ∨
        (i < 0 ∧ 2 * (j : ℤ) ≤ (n : ℤ) + i - 2 ∧
          ¬((n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
            2 * (-i) - 1 ≤ (n : ℤ) ∧ 2 * (j : ℤ) = (n : ℤ) + 2 * i + 1))) := by
  have hpar : ((n : ℤ) + i) % 2 = 0 := by
    by_contra h
    exact hne (c_eq_zero_of_parity n i j (by omega))
  have hi : i ≤ (n : ℤ) := by
    by_contra h
    exact hne (c_eq_zero_of_gt n i j (by omega))
  have htri : 2 * (j : ℤ) ≤ (n : ℤ) + i := by
    by_contra h
    exact hne (c_eq_zero_of_two_j_gt n i j (by omega))
  refine ⟨hpar, by positivity, ?_⟩
  by_cases hi0 : 0 ≤ i
  · exact Or.inl ⟨hi0, hi, htri⟩
  · refine Or.inr ⟨by omega, ?_, ?_⟩
    · have htop : (n : ℤ) + i ≠ 2 * (j : ℤ) := by
        intro heq
        exact hne (c_negtop_eq_zero n i j heq (by omega))
      omega
    · intro h
      exact hne (hhole n i j h)

/-- Complete support-to-count transport for the exact official coefficient array.
The three hypotheses concern only coefficients, while finite counting is proved. -/
theorem count_of_support
    (hhole : ∀ (n : ℕ) (i : ℤ) (j : ℕ),
      (n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
        2 * (-i) - 1 ≤ (n : ℤ) ∧ 2 * (j : ℤ) = (n : ℤ) + 2 * i + 1 → c n i j = 0)
    (hneg : ∀ (n : ℕ) (i : ℤ) (j : ℕ), i < 0 → ((n : ℤ) + i) % 2 = 0 →
      2 * (j : ℤ) ≤ (n : ℤ) + i - 2 →
      ¬((n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
        2 * (-i) - 1 ≤ (n : ℤ) ∧ 2 * (j : ℤ) = (n : ℤ) + 2 * i + 1) → c n i j ≠ 0)
    (hpos : ∀ (n : ℕ) (i : ℤ) (j : ℕ), 0 ≤ i → i ≤ (n : ℤ) →
      ((n : ℤ) + i) % 2 = 0 → 2 * (j : ℤ) ≤ (n : ℤ) + i → 0 < c n i j)
    (n : ℕ) :
    a n = if n % 2 = 0 then n ^ 2 / 2 + n + 1
      else (n + 1) ^ 2 / 2 - (n + 1) / 8 := by
  classical
  let S (n : ℕ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (n : ℤ))).filter fun p =>
      ((n : ℤ) + p.1) % 2 = 0 ∧
        ((0 ≤ p.1 ∧ 2 * p.2 ≤ (n : ℤ) + p.1) ∨
          (p.1 < 0 ∧ 2 * p.2 ≤ (n : ℤ) + p.1 - 2 ∧
            ¬((n : ℤ) % 2 = 1 ∧ (-p.1) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -p.1 ∧
              2 * (-p.1) - 1 ≤ (n : ℤ) ∧ 2 * p.2 = (n : ℤ) + 2 * p.1 + 1)))
  have mem_S (n : ℕ) (i k : ℤ) : (i, k) ∈ S n ↔
      ((n : ℤ) + i) % 2 = 0 ∧ 0 ≤ k ∧
        ((0 ≤ i ∧ i ≤ (n : ℤ) ∧ 2 * k ≤ (n : ℤ) + i) ∨
          (i < 0 ∧ 2 * k ≤ (n : ℤ) + i - 2 ∧
            ¬((n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
              2 * (-i) - 1 ≤ (n : ℤ) ∧ 2 * k = (n : ℤ) + 2 * i + 1))) := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  have forward (i : ℤ) (j : ℕ) (hne : c n i j ≠ 0) : (i, (j : ℤ)) ∈ S n := by
    exact (mem_S n i (j : ℤ)).mpr (permitted_of_c_ne_zero hhole n i j hne)
  have backward (i : ℤ) (j : ℕ) (hmem : (i, (j : ℤ)) ∈ S n) : c n i j ≠ 0 := by
    obtain ⟨hpar, _, hp | hn⟩ := (mem_S n i (j : ℤ)).mp hmem
    · exact ne_of_gt (hpos n i j hp.1 hp.2.1 hpar hp.2.2)
    · exact hneg n i j hn.1 hpar hn.2.1 hn.2.2
  let supp : Finset (ℤ × ℕ) :=
    (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.range (n + 1)).filter
      (fun p ↦ c n p.1 p.2 ≠ 0)
  let logCast (p : ℤ × ℕ) : ℤ × ℤ := (p.1, (p.2 : ℤ))
  have hinj : Function.Injective logCast := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [logCast, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by exact_mod_cast h.2⟩
  have hmap : supp.image logCast = S n := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨i, j⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
      exact forward i j (Finset.mem_filter.mp hmem).2
    · intro hp
      rcases p with ⟨i, j⟩
      have hw : (i, j) ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (0 : ℤ) (n : ℤ) :=
        (Finset.mem_filter.mp hp).1
      simp only [Finset.mem_product, Finset.mem_Icc] at hw
      have hj : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hw.2.1
      refine Finset.mem_image.mpr ⟨(i, j.toNat), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        constructor
        · simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
          omega
        · apply backward i j.toNat
          simpa only [hj] using hp
      · simp only [logCast, hj]
  calc
    a n = supp.card := rfl
    _ = (supp.image logCast).card := (Finset.card_image_of_injective _ hinj).symm
    _ = (S n).card := by rw [hmap]
    _ = _ := support_cardinality n

/-- The full upper half of the counting conjecture follows from hole vanishing
alone. Neither of the surviving-column nonvanishing hypotheses is used. -/
theorem upper_bound_of_holes
    (hhole : ∀ (n : ℕ) (i : ℤ) (j : ℕ),
      (n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
        2 * (-i) - 1 ≤ (n : ℤ) ∧ 2 * (j : ℤ) = (n : ℤ) + 2 * i + 1 → c n i j = 0)
    (n : ℕ) :
    a n ≤ if n % 2 = 0 then n ^ 2 / 2 + n + 1
      else (n + 1) ^ 2 / 2 - (n + 1) / 8 := by
  classical
  let S (n : ℕ) : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (0 : ℤ) (n : ℤ))).filter fun p =>
      ((n : ℤ) + p.1) % 2 = 0 ∧
        ((0 ≤ p.1 ∧ 2 * p.2 ≤ (n : ℤ) + p.1) ∨
          (p.1 < 0 ∧ 2 * p.2 ≤ (n : ℤ) + p.1 - 2 ∧
            ¬((n : ℤ) % 2 = 1 ∧ (-p.1) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -p.1 ∧
              2 * (-p.1) - 1 ≤ (n : ℤ) ∧ 2 * p.2 = (n : ℤ) + 2 * p.1 + 1)))
  have mem_S (i k : ℤ) : (i, k) ∈ S n ↔
      ((n : ℤ) + i) % 2 = 0 ∧ 0 ≤ k ∧
        ((0 ≤ i ∧ i ≤ (n : ℤ) ∧ 2 * k ≤ (n : ℤ) + i) ∨
          (i < 0 ∧ 2 * k ≤ (n : ℤ) + i - 2 ∧
            ¬((n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
              2 * (-i) - 1 ≤ (n : ℤ) ∧ 2 * k = (n : ℤ) + 2 * i + 1))) := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  let supp : Finset (ℤ × ℕ) :=
    (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.range (n + 1)).filter
      (fun p ↦ c n p.1 p.2 ≠ 0)
  let logCast (p : ℤ × ℕ) : ℤ × ℤ := (p.1, (p.2 : ℤ))
  have hinj : Function.Injective logCast := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [logCast, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by exact_mod_cast h.2⟩
  have hsub : supp.image logCast ⊆ S n := by
    intro p hp
    obtain ⟨⟨i, j⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_S i (j : ℤ)).mpr
      (permitted_of_c_ne_zero hhole n i j (Finset.mem_filter.mp hmem).2)
  calc
    a n = supp.card := rfl
    _ = (supp.image logCast).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (S n).card := Finset.card_le_card hsub
    _ = _ := support_cardinality n

end OMA.R_oeis_a290268_R1

namespace OMA.R_oeis_a290268_R1
open OMA.S_oeis_a290268

lemma boundary_nonneg (h : (∀ (n k : ℕ), ((n : ℤ)-1) % 2 = 0 → 2*(k:ℤ) ≤ (n:ℤ)-3 → 0 < c n (-1) k)) (n k : ℕ) : 0 ≤ c n (-1) k := by
  by_cases hp : ((n:ℤ)-1)%2=0
  · by_cases ht : 2*(k:ℤ) ≤ (n:ℤ)-3
    · exact (h n k hp ht).le
    · by_cases he : (n:ℤ)+(-1)=2*(k:ℤ)
      · rw [c_negtop_eq_zero n (-1) k he (by decide)]
      · rw [c_eq_zero_of_two_j_gt n (-1) k (by omega)]
  · rw [c_eq_zero_of_parity n (-1) k (by omega)]

/-- The signed recurrence has nonnegative multipliers inside the half-plane
i≥0. At its boundary only input from i=-1 can be negative. -/
theorem nonnegative_powers_from_boundary (hb : (∀ (n k : ℕ), ((n : ℤ)-1) % 2 = 0 → 2*(k:ℤ) ≤ (n:ℤ)-3 → 0 < c n (-1) k)) :
    ∀ (n : ℕ) (i : ℤ) (k : ℕ), 0 ≤ i → i ≤ (n:ℤ) →
       ((n:ℤ)+i)%2 = 0 → 2*(k:ℤ) ≤ (n:ℤ)+i → 0 < c n i k := by
  intro n
  induction n with
  | zero =>
    intro i k hi hu hp ht
    have hi0 : i=0 := by omega
    have hk0 : k=0 := by omega
    subst i; subst k; decide
  | succ n ih =>
    have weak (i : ℤ) (k : ℕ) (hi : -1 ≤ i) : 0 ≤ c n i k := by
      by_cases hm : i = -1
      · simpa [hm] using boundary_nonneg hb n k
      by_cases hu : i ≤ (n:ℤ)
      · by_cases hp : ((n:ℤ)+i)%2 = 0
        · by_cases ht : 2*(k:ℤ) ≤ (n:ℤ)+i
          · exact (ih i k (by omega) hu hp ht).le
          · rw [c_eq_zero_of_two_j_gt n i k (by omega)]
        · rw [c_eq_zero_of_parity n i k (by omega)]
      · rw [c_eq_zero_of_gt n i k (by omega)]
    intro i k hi hu hp ht
    have w1 := weak (i-1) k (by omega)
    have w2 := weak (i+1) k (by omega)
    have w3 := weak (i+1) (k+1) (by omega)
    have w4 := weak (i-1) (k-1) (by omega)
    have t2 : 0 ≤ (i+1)*c n (i+1) k := mul_nonneg (by omega) w2
    have t3 : 0 ≤ ((k:ℤ)+1)*c n (i+1) (k+1) := mul_nonneg (by positivity) w3
    have t4 : 0 ≤ (if k=0 then 0 else 2*c n (i-1) (k-1)) := by split <;> omega
    rw [c]
    by_cases b : i=0
    · subst i
      have t := ih 1 k (by decide) (by omega) (by omega) (by omega)
      simp only [zero_add, one_mul] at *
      omega
    · by_cases hlow : 2*(k:ℤ) ≤ (n:ℤ)+(i-1)
      · have t := ih (i-1) k (by omega) (by omega) (by omega) hlow
        omega
      · have hk : k ≠ 0 := by omega
        have t := ih (i-1) (k-1) (by omega) (by omega) (by omega) (by omega)
        rw [if_neg hk]
        omega

end OMA.R_oeis_a290268_R1

/- Portions of the additive recurrence proof are adapted from
VladimirReshetnikov/ProveIt, Copyright 2026 ProveIt Contributors,
MIT No Attribution License. Actual FPS and official trigonometric
identities are proved below from the two explicit parity equations.
There is no assumed derivative-support theorem and no global sequence definition. -/

namespace OMA.R_oeis_a290268_R1

private theorem two_mul_or_two_mul_add_one (n : ℕ) :
    (∃ m, n = 2 * m) ∨ (∃ m, n = 2 * m + 1) :=
  (Nat.mod_two_eq_zero_or_one n).imp
    (fun h => ⟨n / 2, by omega⟩) (fun h => ⟨n / 2, by omega⟩)

private theorem closedForm_gf_recurrence (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (n : ℕ) :
    g (n + 11) + g (n + 8) + g (n + 2) + g (n + 1)
      = g (n + 10) + g (n + 9) + g (n + 3) + g n := by
  rcases two_mul_or_two_mul_add_one n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · -- even case: `n, n+2, n+8, n+10` are even and `n+1, n+3, n+9, n+11` odd.
    rw [show 2 * m + 11 = 2 * (m + 5) + 1 by ring,
      show 2 * m + 10 = 2 * (m + 5) by ring,
      show 2 * m + 9 = 2 * (m + 4) + 1 by ring,
      show 2 * m + 8 = 2 * (m + 4) by ring,
      show 2 * m + 3 = 2 * (m + 1) + 1 by ring,
      show 2 * m + 2 = 2 * (m + 1) by ring]
    simp only [he, ho]
    -- Note: `rw` abstracts occurrences up to defeq, so the pattern
    -- `(m + 4 + 1) ^ 2` also rewrites the defeq `(m + 5) ^ 2`, etc.
    rw [show (m + 5 + 1) ^ 2 = m * m + 12 * m + 36 by ring,
      show (m + 4 + 1) ^ 2 = m * m + 10 * m + 25 by ring,
      show (m + 1 + 1) ^ 2 = m * m + 4 * m + 4 by ring,
      show (m + 4) ^ 2 = m * m + 8 * m + 16 by ring,
      show (m + 1) ^ 2 = m * m + 2 * m + 1 by ring,
      show m ^ 2 = m * m by ring]
    generalize m * m = s
    omega
  · -- odd case: `n, n+2, n+8, n+10` are odd and `n+1, n+3, n+9, n+11` even.
    rw [show 2 * m + 1 + 11 = 2 * (m + 6) by ring,
      show 2 * m + 1 + 10 = 2 * (m + 5) + 1 by ring,
      show 2 * m + 1 + 9 = 2 * (m + 5) by ring,
      show 2 * m + 1 + 8 = 2 * (m + 4) + 1 by ring,
      show 2 * m + 1 + 3 = 2 * (m + 2) by ring,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    simp only [he, ho]
    -- `(m + 6) ^ 2` also rewrites the defeq `(m + 5 + 1) ^ 2`, etc.
    rw [show (m + 6) ^ 2 = m * m + 12 * m + 36 by ring,
      show (m + 5) ^ 2 = m * m + 10 * m + 25 by ring,
      show (m + 2) ^ 2 = m * m + 4 * m + 4 by ring,
      show (m + 1) ^ 2 = m * m + 2 * m + 1 by ring]
    generalize m * m = s
    omega




open PowerSeries in
/-- Actual denominator-cleared generating function of the explicit integer closed form. -/
private theorem closedForm_gf (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) :
    (PowerSeries.mk fun n ↦ (g n : ℚ)) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 8)) =
      1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 +
        2 * X ^ 8 + X ^ 9 := by
  let F : PowerSeries ℚ := PowerSeries.mk fun n ↦ (g n : ℚ)
  have hD : F * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 8)) =
      F - F * X - F * X ^ 2 + F * X ^ 3 - F * X ^ 8 + F * X ^ 9 + F * X ^ 10 - F * X ^ 11 := by
    ring
  have hFX (n : ℕ) : coeff n (F * X) = if 1 ≤ n then (g (n - 1) : ℚ) else 0 := by
    simpa only [F, pow_one, coeff_mk] using coeff_mul_X_pow' F 1 n
  have hc2 (n : ℕ) : coeff n (2 : PowerSeries ℚ) = if n = 0 then 2 else 0 := by
    rw [show (2 : PowerSeries ℚ) = 1 + 1 by ring, map_add, coeff_one]
    split_ifs <;> norm_num
  have hc20 : constantCoeff (2 : PowerSeries ℚ) = 2 := by
    simpa using hc2 0
  have hg0 : g 0 = 1 := by simpa using he 0
  have hg1 : g 1 = 2 := by simpa using ho 0
  have hg2 : g 2 = 5 := by simpa using he 1
  have hg3 : g 3 = 8 := by simpa using ho 1
  have hg4 : g 4 = 13 := by simpa using he 2
  have hg5 : g 5 = 18 := by simpa using ho 2
  have hg6 : g 6 = 25 := by simpa using he 3
  have hg7 : g 7 = 31 := by simpa using ho 3
  have hg8 : g 8 = 41 := by simpa using he 4
  have hg9 : g 9 = 49 := by simpa using ho 4
  have hg10 : g 10 = 61 := by simpa using he 5
  change F * _ = _
  rw [hD]
  ext n
  by_cases hn : 11 ≤ n
  · have hrec : (g (n - 11 + 11) : ℚ) + g (n - 11 + 8) +
          g (n - 11 + 2) + g (n - 11 + 1) =
        g (n - 11 + 10) + g (n - 11 + 9) +
          g (n - 11 + 3) + g (n - 11) := by
      exact_mod_cast closedForm_gf_recurrence g he ho (n - 11)
    have h11 : n - 11 + 11 = n := by omega
    have h10 : n - 11 + 10 = n - 1 := by omega
    have h9 : n - 11 + 9 = n - 2 := by omega
    have h8 : n - 11 + 8 = n - 3 := by omega
    have h3 : n - 11 + 3 = n - 8 := by omega
    have h2 : n - 11 + 2 = n - 9 := by omega
    have h1 : n - 11 + 1 = n - 10 := by omega
    simp only [h11, h10, h9, h8, h3, h2, h1] at hrec
    have hl1 : 1 ≤ n := by omega
    have hl2 : 2 ≤ n := by omega
    have hl3 : 3 ≤ n := by omega
    have hl4 : 4 ≤ n := by omega
    have hl5 : 5 ≤ n := by omega
    have hl6 : 6 ≤ n := by omega
    have hl7 : 7 ≤ n := by omega
    have hl8 : 8 ≤ n := by omega
    have hl9 : 9 ≤ n := by omega
    have hl10 : 10 ≤ n := by omega
    have hl11 : 11 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    have hn3 : n ≠ 3 := by omega
    have hn4 : n ≠ 4 := by omega
    have hn5 : n ≠ 5 := by omega
    have hn6 : n ≠ 6 := by omega
    have hn7 : n ≠ 7 := by omega
    have hn8 : n ≠ 8 := by omega
    have hn9 : n ≠ 9 := by omega
    have hn10 : n ≠ 10 := by omega
    have hs1 : n - 1 ≠ 0 := by omega
    have hs2 : n - 2 ≠ 0 := by omega
    have hs3 : n - 3 ≠ 0 := by omega
    have hs4 : n - 4 ≠ 0 := by omega
    have hs5 : n - 5 ≠ 0 := by omega
    have hs6 : n - 6 ≠ 0 := by omega
    have hs7 : n - 7 ≠ 0 := by omega
    have hs8 : n - 8 ≠ 0 := by omega
    have hs9 : n - 9 ≠ 0 := by omega
    have hs10 : n - 10 ≠ 0 := by omega
    simp [F, hFX, hc2, hc20, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_X, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9, hn10, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]
    linarith
  · have hn' : n ≤ 10 := by omega
    interval_cases n <;>
      norm_num [F, hFX, hc2, hc20, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_X, hg0, hg1, hg2, hg3, hg4, hg5, hg6, hg7, hg8, hg9, hg10]

private theorem sin_quarter_block (q r : ℕ) :
    Real.sin (Real.pi * ((8 * q + r : ℕ) : ℝ) / 4) = Real.sin (Real.pi * r / 4) := by
  have he : Real.pi * ((8 * q + r : ℕ) : ℝ) / 4 = Real.pi * r / 4 + (q : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [he, Real.sin_add_nat_mul_two_pi]

private theorem sin_half_block (q r : ℕ) :
    Real.sin (Real.pi * ((8 * q + r : ℕ) : ℝ) / 2) = Real.sin (Real.pi * r / 2) := by
  have he : Real.pi * ((8 * q + r : ℕ) : ℝ) / 2 = Real.pi * r / 2 + ((2 * q : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [he, Real.sin_add_nat_mul_two_pi]

private theorem neg_one_block (q r : ℕ) : (-1 : ℝ) ^ (8 * q + r) = (-1 : ℝ) ^ r := by
  rw [pow_add, pow_mul]
  norm_num

private theorem sin_three_quarter : Real.sin (Real.pi * 3 / 4) = Real.sqrt 2 / 2 := by
  rw [show Real.pi * 3 / 4 = Real.pi - Real.pi / 4 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_four]

private theorem sin_five_quarter : Real.sin (Real.pi * 5 / 4) = -(Real.sqrt 2 / 2) := by
  rw [show Real.pi * 5 / 4 = Real.pi / 4 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_four]

private theorem sin_seven_quarter : Real.sin (Real.pi * 7 / 4) = -(Real.sqrt 2 / 2) := by
  rw [show Real.pi * 7 / 4 = 2 * Real.pi - Real.pi / 4 by ring,
    Real.sin_two_pi_sub, Real.sin_pi_div_four]

private theorem sin_three_half : Real.sin (Real.pi * 3 / 2) = -1 := by
  rw [show Real.pi * 3 / 2 = Real.pi / 2 + Real.pi by ring,
    Real.sin_add_pi, Real.sin_pi_div_two]

private theorem sin_five_half : Real.sin (Real.pi * 5 / 2) = 1 := by
  rw [show Real.pi * 5 / 2 = Real.pi / 2 + 1 * (2 * Real.pi) by ring]
  simpa using Real.sin_add_nat_mul_two_pi (Real.pi / 2) 1

private theorem sin_seven_half : Real.sin (Real.pi * 7 / 2) = -1 := by
  rw [show Real.pi * 7 / 2 = Real.pi * 3 / 2 + 1 * (2 * Real.pi) by ring]
  simpa using (Real.sin_add_nat_mul_two_pi (Real.pi * 3 / 2) 1).trans sin_three_half

private theorem closedForm_residue_0 (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (q : ℕ) :
    g (8 * q + 0) = 32 * q ^ 2 + 8 * q + 1 := by
  rw [show 8 * q + 0 = 2 * (4 * q + 0) by ring, he]
  ring

private theorem closedForm_residue_1 (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (q : ℕ) :
    g (8 * q + 1) = 32 * q ^ 2 + 15 * q + 2 := by
  rw [show 8 * q + 1 = 2 * (4 * q + 0) + 1 by ring, ho]
  rw [show (4 * q + 0 + 1) ^ 2 = 16 * (q * q) + 8 * q + 1 by ring,
    show q ^ 2 = q * q by ring]
  generalize q * q = z
  omega

private theorem closedForm_residue_2 (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (q : ℕ) :
    g (8 * q + 2) = 32 * q ^ 2 + 24 * q + 5 := by
  rw [show 8 * q + 2 = 2 * (4 * q + 1) by ring, he]
  ring

private theorem closedForm_residue_3 (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (q : ℕ) :
    g (8 * q + 3) = 32 * q ^ 2 + 31 * q + 8 := by
  rw [show 8 * q + 3 = 2 * (4 * q + 1) + 1 by ring, ho]
  rw [show (4 * q + 1 + 1) ^ 2 = 16 * (q * q) + 16 * q + 4 by ring,
    show q ^ 2 = q * q by ring]
  generalize q * q = z
  omega

private theorem closedForm_residue_4 (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (q : ℕ) :
    g (8 * q + 4) = 32 * q ^ 2 + 40 * q + 13 := by
  rw [show 8 * q + 4 = 2 * (4 * q + 2) by ring, he]
  ring

private theorem closedForm_residue_5 (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (q : ℕ) :
    g (8 * q + 5) = 32 * q ^ 2 + 47 * q + 18 := by
  rw [show 8 * q + 5 = 2 * (4 * q + 2) + 1 by ring, ho]
  rw [show (4 * q + 2 + 1) ^ 2 = 16 * (q * q) + 24 * q + 9 by ring,
    show q ^ 2 = q * q by ring]
  generalize q * q = z
  omega

private theorem closedForm_residue_6 (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (q : ℕ) :
    g (8 * q + 6) = 32 * q ^ 2 + 56 * q + 25 := by
  rw [show 8 * q + 6 = 2 * (4 * q + 3) by ring, he]
  ring

private theorem closedForm_residue_7 (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (q : ℕ) :
    g (8 * q + 7) = 32 * q ^ 2 + 63 * q + 31 := by
  rw [show 8 * q + 7 = 2 * (4 * q + 3) + 1 by ring, ho]
  rw [show (4 * q + 3 + 1) ^ 2 = 16 * (q * q) + 32 * q + 16 by ring,
    show q ^ 2 = q * q by ring]
  generalize q * q = z
  omega


/-- The explicit parity/quadratic closed form equals the exact sine formula
printed in OEIS and in the official parent statement. -/
private theorem closedForm_trig (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) (n : ℕ) :
    (g n : ℝ) =
      (8 * (n : ℝ) ^ 2 + 15 * n + 14 + ((n : ℝ) + 2) * (-1) ^ n +
        (2 - 4 * Real.sqrt 2 * Real.sin (Real.pi * n / 4)) * Real.sin (Real.pi * n / 2)) / 16 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 8 ∧ n = 8 * q + r :=
    ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [sin_quarter_block, sin_half_block, neg_one_block]
  have hsqrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  interval_cases r
  · rw [closedForm_residue_0 g he ho]
    push_cast
    norm_num <;> ring
  · rw [closedForm_residue_1 g he ho]
    push_cast
    norm_num [Real.sin_pi_div_four, Real.sin_pi_div_two] <;> nlinarith [hsqrt]
  · rw [closedForm_residue_2 g he ho]
    push_cast
    rw [show Real.pi * 2 / 2 = Real.pi by ring]
    simp only [Real.sin_pi, mul_zero, add_zero]
    norm_num <;> ring
  · rw [closedForm_residue_3 g he ho]
    push_cast
    norm_num [sin_three_quarter, sin_three_half] <;> nlinarith [hsqrt]
  · rw [closedForm_residue_4 g he ho]
    push_cast
    rw [show Real.pi * 4 / 2 = 2 * Real.pi by ring]
    simp only [Real.sin_two_pi, mul_zero, add_zero]
    norm_num <;> ring
  · rw [closedForm_residue_5 g he ho]
    push_cast
    norm_num [sin_five_quarter, sin_five_half] <;> nlinarith [hsqrt]
  · rw [closedForm_residue_6 g he ho]
    push_cast
    rw [show Real.pi * 6 / 2 = (3 : ℕ) * Real.pi by ring, Real.sin_nat_mul_pi]
    simp only [mul_zero, add_zero]
    norm_num <;> ring
  · rw [closedForm_residue_7 g he ho]
    push_cast
    norm_num [sin_seven_quarter, sin_seven_half] <;> nlinarith [hsqrt]


open PowerSeries in
theorem arithmetic_of_parity (g : ℕ → ℕ)
    (he : ∀ m : ℕ, g (2 * m) = 2 * m ^ 2 + 2 * m + 1)
    (ho : ∀ m : ℕ, g (2 * m + 1) = 2 * (m + 1) ^ 2 - (m + 1) / 4) :
    (PowerSeries.mk fun n ↦ (g n : ℚ)) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 8)) =
      1 + X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 2 * X ^ 6 + X ^ 7 +
        2 * X ^ 8 + X ^ 9 ∧
    ∀ n : ℕ, (g n : ℝ) =
      (8 * (n : ℝ) ^ 2 + 15 * n + 14 + ((n : ℝ) + 2) * (-1) ^ n +
        (2 - 4 * Real.sqrt 2 * Real.sin (Real.pi * n / 4)) * Real.sin (Real.pi * n / 2)) / 16 :=
  ⟨closedForm_gf g he ho, closedForm_trig g he ho⟩

end OMA.R_oeis_a290268_R1


namespace OMA.R_oeis_a290268_R1
open OMA.S_oeis_a290268

/-- The surviving terms strictly left of x⁻¹. -/
def H1 : Prop :=
  ∀ (n : ℕ) (i : ℤ) (k : ℕ), i ≤ -2 → ((n : ℤ) + i) % 2 = 0 →
    2 * (k : ℤ) ≤ (n : ℤ) + i - 2 →
    ¬((n : ℤ) % 2 = 1 ∧ (-i) % 4 = (n : ℤ) % 4 ∧ 3 ≤ -i ∧
      2*(-i)-1 ≤ (n:ℤ) ∧ 2*(k:ℤ) = (n:ℤ)+2*i+1) → c n i k ≠ 0

/-- Boundary positivity is needed only at admissible logarithmic powers. -/
def H2 : Prop :=
  ∀ (n k : ℕ), ((n : ℤ) - 1) % 2 = 0 → 2 * (k : ℤ) ≤ (n : ℤ) - 3 →
    0 < c n (-1) k

/-- Unconditional upper half of the proposed term-count formula. -/
theorem term_count_upper_bound (n : ℕ) :
    a n ≤ (if n % 2 = 0 then n ^ 2 / 2 + n + 1
      else (n + 1) ^ 2 / 2 - (n + 1) / 8) := by
  apply upper_bound_of_holes _ n
  rintro N i k ⟨h1,h2,h3,h4,h5⟩
  exact A290268Kernel.prescribed_holes N i k h1 h2 h3 h4 h5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290268.main := by
  intro residual boundary
  have eqn := count_of_support (fun n i k h ↦
    A290268Kernel.prescribed_holes n i k h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    (fun n i k hi hp ht hh ↦ by
      by_cases b : i = -1
      · subst i
        exact ne_of_gt (boundary n k (by omega) (by omega))
      · exact residual n i k (by omega) hp ht hh)
    (nonnegative_powers_from_boundary boundary)
  exact arithmetic_of_parity a (even_count_of_quasipolynomial a eqn)
    (odd_count_of_quasipolynomial a eqn)

end OMA.R_oeis_a290268_R1

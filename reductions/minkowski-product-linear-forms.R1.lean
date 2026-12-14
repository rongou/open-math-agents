import OMAStatements.S_minkowski_product_linear_forms

/-!
Reduction R1 for Minkowski's conjecture on products of inhomogeneous linear forms
(`minkowski-product-linear-forms`).

In `main`, we prove:
* the 1-dimensional case `n = 1` directly by integer rounding (`minkowski_one`);
* the unimodular normalization from arbitrary nonsingular `A` (`A.det ≠ 0`) to `A.det = 1`
  by flipping the sign of row `0` when `A.det < 0` and homogeneously rescaling `A` and `c`
  by `(A.det ^ (n⁻¹ : ℝ))⁻¹` (`minkowski_of_det_pos`, `minkowski_of_det_eq_one`).

This reduces the conjecture for `n ≥ 2` and unimodular `A.det = 1` to three regimes:
* `H1`: classical and Woods/McMullen/Kathuria-Raka range (`2 ≤ n ≤ 9`);
* `H2`: Ordentlich-Klartag-Weiss computer-assisted induction range (`10 ≤ n ≤ 42`);
* `H3`: open high-dimensional core (`43 ≤ n`).
-/

namespace OMA.R_minkowski_product_linear_forms_R1

def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → n ≤ 9 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

def H2 : Prop :=
  ∀ (n : ℕ), 10 ≤ n → n ≤ 42 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

def H3 : Prop :=
  ∀ (n : ℕ), 43 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det = 1 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ 1 / 2 ^ n

lemma minkowski_one (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : A.det ≠ 0) (c : Fin 1 → ℝ) :
    ∃ x : Fin 1 → ℤ, ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ 1 := by
  have ha : A 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hA
  refine ⟨fun _ => round (c 0 / A 0 0), ?_⟩
  rw [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.det_fin_one, pow_one]
  have h1 : A 0 0 * (round (c 0 / A 0 0) : ℝ) - c 0 =
      -(A 0 0 * (c 0 / A 0 0 - (round (c 0 / A 0 0) : ℝ))) := by
    rw [mul_sub, mul_div_cancel₀ _ ha]
    ring
  rw [h1, abs_neg, abs_mul]
  have hr : |c 0 / A 0 0 - (round (c 0 / A 0 0) : ℝ)| ≤ 1 / 2 := abs_sub_round (c 0 / A 0 0)
  calc
    |A 0 0| * |c 0 / A 0 0 - (round (c 0 / A 0 0) : ℝ)|
      ≤ |A 0 0| * (1 / 2) := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
    _ = |A 0 0| / 2 := by ring

lemma minkowski_of_det_pos {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hpos : 0 < A.det) (c : Fin n → ℝ)
    (hunim : ∀ (B : Matrix (Fin n) (Fin n) ℝ), B.det = 1 → ∀ d : Fin n → ℝ,
      ∃ x : Fin n → ℤ, ∏ i, |(∑ j, B i j * (x j : ℝ)) - d i| ≤ 1 / 2 ^ n) :
    ∃ x : Fin n → ℤ, ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n := by
  have hn0 : n ≠ 0 := by omega
  let r : ℝ := A.det ^ ((n : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hpos _
  have hr_pow : r ^ n = A.det := Real.rpow_inv_natCast_pow (le_of_lt hpos) hn0
  let s : ℝ := r⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hr_pos
  have hs_pow : s ^ n * A.det = 1 := by
    rw [show s ^ n = (r ^ n)⁻¹ from inv_pow r n, hr_pow, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hBdet : (s • A).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact hs_pow
  obtain ⟨x, hx⟩ := hunim (s • A) hBdet (fun i => s * c i)
  refine ⟨x, ?_⟩
  have hprod : ∏ i : Fin n, |(∑ j, (s • A) i j * (x j : ℝ)) - s * c i| =
      s ^ n * ∏ i : Fin n, |(∑ j, A i j * (x j : ℝ)) - c i| := by
    have hterm : ∀ i : Fin n, |(∑ j, (s • A) i j * (x j : ℝ)) - s * c i| =
        s * |(∑ j, A i j * (x j : ℝ)) - c i| := by
      intro i
      have hsum : (∑ j, (s • A) i j * (x j : ℝ)) - s * c i =
          s * ((∑ j, A i j * (x j : ℝ)) - c i) := by
        simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_sub]
      rw [hsum, abs_mul, abs_of_pos hs_pos]
    simp_rw [hterm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod] at hx
  rw [abs_of_pos hpos]
  have hmul := mul_le_mul_of_nonneg_left hx (le_of_lt hpos)
  calc
    ∏ i : Fin n, |(∑ j, A i j * (x j : ℝ)) - c i|
      = A.det * (s ^ n * ∏ i : Fin n, |(∑ j, A i j * (x j : ℝ)) - c i|) := by
          rw [← mul_assoc, mul_comm A.det (s ^ n), hs_pow, one_mul]
    _ ≤ A.det * (1 / 2 ^ n) := hmul
    _ = A.det / 2 ^ n := by ring

lemma minkowski_of_det_eq_one {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) (c : Fin n → ℝ)
    (hunim : ∀ (B : Matrix (Fin n) (Fin n) ℝ), B.det = 1 → ∀ d : Fin n → ℝ,
      ∃ x : Fin n → ℤ, ∏ i, |(∑ j, B i j * (x j : ℝ)) - d i| ≤ 1 / 2 ^ n) :
    ∃ x : Fin n → ℤ, ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n := by
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · let i0 : Fin n := ⟨0, by omega⟩
    let sg : Fin n → ℝ := fun i => if i = i0 then (-1 : ℝ) else 1
    let A' : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal sg * A
    have hsg_prod : ∏ i : Fin n, sg i = -1 := by
      simp [sg]
    have hdet' : A'.det = -A.det := by
      rw [Matrix.det_mul, Matrix.det_diagonal, hsg_prod]
      ring
    have hpos' : 0 < A'.det := by linarith
    obtain ⟨x, hx⟩ := minkowski_of_det_pos hn A' hpos' (fun i => sg i * c i) hunim
    refine ⟨x, ?_⟩
    have hprod : ∏ i : Fin n, |(∑ j, A' i j * (x j : ℝ)) - sg i * c i| =
        ∏ i : Fin n, |(∑ j, A i j * (x j : ℝ)) - c i| := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hsum : (∑ j, A' i j * (x j : ℝ)) - sg i * c i =
          sg i * ((∑ j, A i j * (x j : ℝ)) - c i) := by
        simp only [A', Matrix.diagonal_mul, mul_assoc, ← Finset.mul_sum, ← mul_sub]
      have habs : |sg i| = 1 := by
        dsimp [sg]
        split_ifs <;> norm_num
      rw [hsum, abs_mul, habs, one_mul]
    rw [hprod, hdet', abs_neg] at hx
    exact hx
  · exact minkowski_of_det_pos hn A hpos c hunim

theorem main : H1 → H2 → H3 → type_of% @OMA.S_minkowski_product_linear_forms.main := by
  intro h1 h2 h3 n hn A hA c
  by_cases hn1 : n = 1
  · subst hn1
    exact minkowski_one A hA c
  · apply minkowski_of_det_eq_one hn A hA c
    intro B hB d
    by_cases hn9 : n ≤ 9
    · exact h1 n (by omega) hn9 B hB d
    · by_cases hn42 : n ≤ 42
      · exact h2 n (by omega) hn42 B hB d
      · exact h3 n (by omega) B hB d

end OMA.R_minkowski_product_linear_forms_R1

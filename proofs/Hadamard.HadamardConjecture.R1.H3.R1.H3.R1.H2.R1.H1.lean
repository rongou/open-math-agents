import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1
import Mathlib

open scoped BigOperators Kronecker
open Matrix Hadamard

namespace OMA.Proof_Hadamard_SpenceTower

private lemma transpose_kronecker {α β : Type*} (X : Matrix α α ℝ) (Y : Matrix β β ℝ) :
    (X ⊗ₖ Y)ᵀ = Xᵀ ⊗ₖ Yᵀ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

private lemma neg_kronecker {α β : Type*} (X : Matrix α α ℝ) (Y : Matrix β β ℝ) :
    (-X) ⊗ₖ Y = -(X ⊗ₖ Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply]

private lemma pm_mem_mul {x y : ℝ}
    (hx : x ∈ ({1, -1} : Finset ℝ)) (hy : y ∈ ({1, -1} : Finset ℝ)) :
    x * y ∈ ({1, -1} : Finset ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma quad_correlation {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (x y : F) :
    (∑ t : F, quadraticChar F (x - t) * quadraticChar F (y - t)) =
      if x = y then (Fintype.card F : ℤ) - 1 else -1 := by
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl]
    have hterm : ∀ t : F,
        quadraticChar F (x - t) * quadraticChar F (x - t) =
          1 - (if t = x then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = x
      · subst ht; simp
      · have hne : x - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hsq := quadraticChar_sq_one hne
        rw [if_neg ht, sub_zero, ← sq, hsq]
    simp_rw [hterm, Finset.sum_sub_distrib]
    simp
  · rw [if_neg hxy]
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    let e : F ≃ F := ((Equiv.subLeft y).trans (Equiv.divLeft₀ (x - y) hd)).trans (Equiv.addLeft 1)
    have he : ∀ t : F, e t = 1 + (x - y) / (y - t) := fun _ => rfl
    have hterm : ∀ t : F,
        quadraticChar F (x - t) * quadraticChar F (y - t) =
          quadraticChar F (e t) - (if t = y then (1 : ℤ) else 0) := by
      intro t
      by_cases ht : t = y
      · subst ht
        simp [he]
      · have hyt : y - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
        have hsplit : (x - t) * (y - t) = e t * (y - t) ^ 2 := by
          rw [he]
          field_simp [hyt]
          ring
        rw [← map_mul, hsplit, map_mul, quadraticChar_sq_one' hyt, mul_one, if_neg ht, sub_zero]
    simp_rw [hterm, Finset.sum_sub_distrib]
    rw [e.sum_comp (quadraticChar F), quadraticChar_sum_zero hF]
    simp

private lemma spence_pair_step {F : Type*} [Fintype F] [DecidableEq F]
    {q : ℕ} (hcard : Fintype.card F = q)
    (C : Matrix F F ℝ)
    (hC_diag : ∀ i, C i i = 0)
    (hC_off : ∀ i j, i ≠ j → C i j ∈ ({1, -1} : Finset ℝ))
    (hC_skew : Cᵀ = -C)
    (hC_J : C * Matrix.of (fun _ _ : F => (1 : ℝ)) = 0)
    (hJ_C : Matrix.of (fun _ _ : F => (1 : ℝ)) * C = 0)
    (hC_gram : C * Cᵀ = (q : ℝ) • (1 : Matrix F F ℝ) - Matrix.of (fun _ _ : F => (1 : ℝ))) :
    ∀ t : ℕ, ∃ A B : Matrix (Fin (q ^ t)) (Fin (q ^ t)) ℝ,
      (∀ i j, A i j ∈ ({1, -1} : Finset ℝ)) ∧
      (∀ i j, B i j ∈ ({1, -1} : Finset ℝ)) ∧
      A * Aᵀ + (q : ℝ) • (B * Bᵀ) = (((q + 1) * q ^ t : ℕ) : ℝ) • 1 ∧
      A * Bᵀ = B * Aᵀ := by
  let J : Matrix F F ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have hJ_tr : Jᵀ = J := by ext i j; rfl
  have hJJ : J * J = (q : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply, hcard]
  intro t
  induction t with
  | zero =>
    refine ⟨1, 1, ?_, ?_, ?_, ?_⟩
    · intro i j
      have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; simp at *; omega)
      subst hij
      simp
    · intro i j
      have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; simp at *; omega)
      subst hij
      simp
    · simp only [transpose_one, mul_one, pow_zero, Nat.cast_add, Nat.cast_one]
      rw [add_smul, one_smul, add_comm]
    · simp
  | succ t ih =>
    obtain ⟨A, B, hA_pm, hB_pm, hgram, hcomm⟩ := ih
    let A' : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ := J ⊗ₖ B
    let B' : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ := (1 : Matrix F F ℝ) ⊗ₖ A + C ⊗ₖ B
    have hA'_pm : ∀ u v, A' u v ∈ ({1, -1} : Finset ℝ) := by
      rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      change J i₁ j₁ * B i₂ j₂ ∈ ({1, -1} : Finset ℝ)
      simp only [J, Matrix.of_apply, one_mul]
      exact hB_pm i₂ j₂
    have hB'_pm : ∀ u v, B' u v ∈ ({1, -1} : Finset ℝ) := by
      rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      change (1 : Matrix F F ℝ) i₁ j₁ * A i₂ j₂ + C i₁ j₁ * B i₂ j₂ ∈ ({1, -1} : Finset ℝ)
      by_cases h1 : i₁ = j₁
      · subst h1
        simp only [Matrix.one_apply_eq, one_mul, hC_diag, zero_mul, add_zero]
        exact hA_pm i₂ j₂
      · simp only [Matrix.one_apply_ne h1, zero_mul, zero_add]
        exact pm_mem_mul (hC_off i₁ j₁ h1) (hB_pm i₂ j₂)
    have hA'_sq : A' * A'ᵀ = (q : ℝ) • (J ⊗ₖ (B * Bᵀ)) := by
      dsimp only [A']
      rw [transpose_kronecker, hJ_tr, ← Matrix.mul_kronecker_mul, hJJ, Matrix.smul_kronecker]
    have hB'_sq : B' * B'ᵀ =
        (((q + 1) * q ^ t : ℕ) : ℝ) • (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) -
          J ⊗ₖ (B * Bᵀ) := by
      dsimp only [B']
      rw [Matrix.transpose_add, transpose_kronecker, transpose_kronecker,
        Matrix.transpose_one, hC_skew, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, one_mul, one_mul, mul_one, neg_kronecker, hcomm]
      have hCC : C * (-C) = (q : ℝ) • (1 : Matrix F F ℝ) - J := by
        rw [← hC_skew]; exact hC_gram
      rw [hCC, sub_eq_add_neg, Matrix.add_kronecker, neg_kronecker, ← sub_eq_add_neg,
        Matrix.smul_kronecker, ← Matrix.kronecker_smul]
      have h1 : (1 : Matrix F F ℝ) ⊗ₖ (A * Aᵀ) + (1 : Matrix F F ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ)) =
          (((q + 1) * q ^ t : ℕ) : ℝ) • (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) := by
        rw [← Matrix.kronecker_add, hgram, Matrix.kronecker_smul, Matrix.one_kronecker_one]
      have h2 : -(C ⊗ₖ (B * Aᵀ)) + C ⊗ₖ (B * Aᵀ) = 0 := neg_add_cancel _
      calc
        ((1 : Matrix F F ℝ) ⊗ₖ (A * Aᵀ) + -(C ⊗ₖ (B * Aᵀ))) +
            (C ⊗ₖ (B * Aᵀ) + ((1 : Matrix F F ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ)) - J ⊗ₖ (B * Bᵀ)))
            = (((1 : Matrix F F ℝ) ⊗ₖ (A * Aᵀ) + (1 : Matrix F F ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ))) -
                J ⊗ₖ (B * Bᵀ)) +
              (-(C ⊗ₖ (B * Aᵀ)) + C ⊗ₖ (B * Aᵀ)) := by abel
        _ = _ := by rw [h1, h2, add_zero]
    have hgram' : A' * A'ᵀ + (q : ℝ) • (B' * B'ᵀ) =
        (((q + 1) * q ^ (t + 1) : ℕ) : ℝ) • (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) := by
      rw [hA'_sq, hB'_sq, smul_sub, smul_smul]
      have hcancel : (q : ℝ) • (J ⊗ₖ (B * Bᵀ)) +
          (((q : ℝ) * (((q + 1) * q ^ t : ℕ) : ℝ)) •
            (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) -
            (q : ℝ) • (J ⊗ₖ (B * Bᵀ))) =
          ((q : ℝ) * (((q + 1) * q ^ t : ℕ) : ℝ)) •
            (1 : Matrix (F × Fin (q ^ t)) (F × Fin (q ^ t)) ℝ) := by abel
      rw [hcancel]
      congr 1
      push_cast
      ring
    have hcomm' : A' * B'ᵀ = B' * A'ᵀ := by
      dsimp only [A', B']
      rw [Matrix.transpose_add, transpose_kronecker, transpose_kronecker,
        transpose_kronecker, Matrix.transpose_one, hJ_tr, hC_skew, Matrix.mul_add,
        Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul,
        Matrix.mul_neg, hJ_C, neg_zero, Matrix.zero_kronecker, add_zero, hC_J,
        Matrix.zero_kronecker, add_zero, hcomm]
    let e : Fin (q ^ (t + 1)) ≃ F × Fin (q ^ t) :=
      Fintype.equivOfCardEq (by simp [hcard, pow_succ, mul_comm])
    refine ⟨A'.submatrix e e, B'.submatrix e e,
      fun i j => hA'_pm (e i) (e j), fun i j => hB'_pm (e i) (e j), ?_, ?_⟩
    · rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv]
      ext i j
      have h := congr_fun (congr_fun hgram' (e i)) (e j)
      simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.one_apply,
        smul_eq_mul, e.injective.eq_iff] using h
    · rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv, hcomm']

private lemma spence_tower_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {q : ℕ} (hcard : Fintype.card F = q) (hq3 : q % 4 = 3) (t : ℕ) :
    ∃ M, IsHadamard' (n := q ^ t * (q + 1)) M := by
  have hcard3 : Fintype.card F % 4 = 3 := by rw [hcard]; exact hq3
  have hneg : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr
      (fun h => FiniteField.isSquare_neg_one_iff.mp h hcard3)
  let chi (x : F) : ℝ := ((quadraticChar F x : ℤ) : ℝ)
  have hchi_neg : ∀ x : F, chi (-x) = -chi x := fun x => by
    dsimp only [chi]
    rw [show -x = (-1 : F) * x by ring, map_mul, hneg]
    push_cast
    ring
  have hchi_sum : (∑ x : F, chi x) = 0 := by
    dsimp only [chi]
    rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
  have hchi_corr : ∀ x y : F,
      (∑ z : F, chi (x - z) * chi (y - z)) = if x = y then (q : ℝ) - 1 else -1 := by
    intro x y
    dsimp only [chi]
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (quad_correlation hF x y)
    rw [hcard] at hc
    by_cases hxy : x = y <;> simpa only [hxy, ↓reduceIte, Int.cast_sum, Int.cast_mul,
      Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_neg] using hc
  let C : Matrix F F ℝ := Matrix.of fun i j => chi (i - j)
  have hC_diag : ∀ i : F, C i i = 0 := fun i => by simp [C, chi]
  have hC_off : ∀ i j : F, i ≠ j → C i j ∈ ({1, -1} : Finset ℝ) := by
    intro i j hij
    simp only [C, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton]
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr hij) with h | h
    · left; dsimp only [chi]; rw [h]; norm_num
    · right; dsimp only [chi]; rw [h]; norm_num
  have hC_skew : Cᵀ = -C := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, C, Matrix.of_apply]
    rw [← neg_sub i j, hchi_neg]
  have hC_J : C * Matrix.of (fun _ _ : F => (1 : ℝ)) = 0 := by
    ext i k
    simp only [Matrix.mul_apply, C, Matrix.of_apply, mul_one, Matrix.zero_apply]
    exact ((Equiv.subLeft i).sum_comp chi).trans hchi_sum
  have hJ_C : Matrix.of (fun _ _ : F => (1 : ℝ)) * C = 0 := by
    ext i k
    simp only [Matrix.mul_apply, C, Matrix.of_apply, one_mul, Matrix.zero_apply]
    exact ((Equiv.subRight k).sum_comp chi).trans hchi_sum
  have hC_gram : C * Cᵀ = (q : ℝ) • (1 : Matrix F F ℝ) - Matrix.of (fun _ _ : F => (1 : ℝ)) := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hchi_corr i k]
    by_cases hik : i = k <;> simp [hik]
  obtain ⟨A, B, hA_pm, hB_pm, hgram, hcomm⟩ :=
    spence_pair_step hcard C hC_diag hC_off hC_skew hC_J hJ_C hC_gram t
  let S : Matrix (Option F) (Option F) ℝ
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some i, some j => C i j
  have hS_diag : ∀ u : Option F, S u u = 0 := by
    rintro (_ | i)
    · rfl
    · exact hC_diag i
  have hS_off : ∀ u v : Option F, u ≠ v → S u v ∈ ({1, -1} : Finset ℝ) := by
    rintro (_ | i) (_ | j) huv
    · exact (huv rfl).elim
    · simp [S]
    · simp [S]
    · exact hC_off i j (fun h => huv (congrArg some h))
  have hS_skew : Sᵀ = -S := by
    ext u v
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    rcases u with _ | i <;> rcases v with _ | j
    · simp [S]
    · simp [S]
    · simp [S]
    · have h := congr_fun (congr_fun hC_skew i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      simpa [S] using h
  have hS_gram : S * Sᵀ = (q : ℝ) • (1 : Matrix (Option F) (Option F) ℝ) := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases u with _ | i <;> rcases v with _ | k
    · simp [Fintype.sum_option, S, hcard]
    · simp only [Fintype.sum_option, S, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, one_mul,
        zero_add, C, Matrix.of_apply]
      exact ((Equiv.subLeft k).sum_comp chi).trans hchi_sum
    · simp only [Fintype.sum_option, S, reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, mul_one,
        zero_add, C, Matrix.of_apply]
      exact ((Equiv.subLeft i).sum_comp chi).trans hchi_sum
    · simp only [Fintype.sum_option, S, neg_mul, mul_neg, neg_neg, one_mul, Option.some.injEq,
        C, Matrix.of_apply]
      rw [hchi_corr i k]
      by_cases hik : i = k <;> simp [hik] <;> ring
  let H : Matrix (Option F × Fin (q ^ t)) (Option F × Fin (q ^ t)) ℝ :=
    (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ A + S ⊗ₖ B
  have hH_pm : ∀ u v, H u v ∈ ({1, -1} : Finset ℝ) := by
    rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change (1 : Matrix (Option F) (Option F) ℝ) i₁ j₁ * A i₂ j₂ + S i₁ j₁ * B i₂ j₂ ∈
      ({1, -1} : Finset ℝ)
    by_cases h1 : i₁ = j₁
    · subst h1
      simp only [Matrix.one_apply_eq, one_mul, hS_diag, zero_mul, add_zero]
      exact hA_pm i₂ j₂
    · simp only [Matrix.one_apply_ne h1, zero_mul, zero_add]
      exact pm_mem_mul (hS_off i₁ j₁ h1) (hB_pm i₂ j₂)
  have hH_orth : H * Hᵀ =
      ((q ^ t * (q + 1) : ℕ) : ℝ) •
        (1 : Matrix (Option F × Fin (q ^ t)) (Option F × Fin (q ^ t)) ℝ) := by
    have htr_kron : ∀ (X : Matrix (Option F) (Option F) ℝ) (Y : Matrix (Fin (q ^ t)) (Fin (q ^ t)) ℝ),
        (X ⊗ₖ Y)ᵀ = Xᵀ ⊗ₖ Yᵀ := fun X Y => by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.kroneckerMap_apply]
    dsimp only [H]
    rw [Matrix.transpose_add, htr_kron, htr_kron,
      Matrix.transpose_one, hS_skew, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, one_mul, one_mul, mul_one, neg_kronecker, hcomm]
    have hSS : S * (-S) = (q : ℝ) • (1 : Matrix (Option F) (Option F) ℝ) := by
      rw [← hS_skew]; exact hS_gram
    rw [hSS, Matrix.smul_kronecker, ← Matrix.kronecker_smul]
    have h1 : (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ (A * Aᵀ) +
        (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ)) =
        ((q ^ t * (q + 1) : ℕ) : ℝ) •
          (1 : Matrix (Option F × Fin (q ^ t)) (Option F × Fin (q ^ t)) ℝ) := by
      rw [← Matrix.kronecker_add, hgram, Matrix.kronecker_smul, Matrix.one_kronecker_one,
        mul_comm (q + 1) (q ^ t)]
    have h2 : -(S ⊗ₖ (B * Aᵀ)) + S ⊗ₖ (B * Aᵀ) = 0 := neg_add_cancel _
    calc
      ((1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ (A * Aᵀ) + -(S ⊗ₖ (B * Aᵀ))) +
          (S ⊗ₖ (B * Aᵀ) + (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ)))
          = ((1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ (A * Aᵀ) +
              (1 : Matrix (Option F) (Option F) ℝ) ⊗ₖ ((q : ℝ) • (B * Bᵀ))) +
            (-(S ⊗ₖ (B * Aᵀ)) + S ⊗ₖ (B * Aᵀ)) := by abel
      _ = _ := by rw [h1, h2, add_zero]
  let e : Fin (q ^ t * (q + 1)) ≃ Option F × Fin (q ^ t) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_option, hcard, mul_comm])
  refine ⟨(Hᵀ).submatrix e e, fun i j => hH_pm (e j) (e i), ?_⟩
  rw [Matrix.transpose_submatrix, Matrix.transpose_transpose, Matrix.submatrix_mul_equiv, hH_orth]
  ext i j
  rw [← Matrix.diagonal_natCast, Matrix.diagonal_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  simp only [e.injective.eq_iff]
  by_cases hij : i = j <;> simp [hij]

end OMA.Proof_Hadamard_SpenceTower

theorem OMA.solution :
    OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro q hq hq3 t
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2div : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hF : ringChar (GaloisField p k) ≠ 2 := by rw [ringChar.eq _ p]; exact hp2
  have hcard : Fintype.card (GaloisField p k) = p ^ k :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p k hk.ne')
  exact OMA.Proof_Hadamard_SpenceTower.spence_tower_field hF hcard hq3 t

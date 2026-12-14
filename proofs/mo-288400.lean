import OMAStatements.S_mo_288400

open OMA.S_mo_288400

namespace OMA.P_mo_288400

open Equiv Finset

def eqv (n : ℕ) : {p : Perm (Fin n) × Perm (Fin n) // ∀ i, p.1 i ≠ p.2 i} ≃
    Perm (Fin n) × derangements (Fin n) where
  toFun p := (p.1.1, ⟨p.1.1⁻¹ * p.1.2, fun i h => p.2 i (by
      have := congrArg p.1.1 h
      simp [Perm.mul_apply] at this
      exact this.symm)⟩)
  invFun q := ⟨(q.1, q.1 * q.2.1), fun i h => q.2.2 i (by
      have := congrArg (⇑(q.1⁻¹)) h
      simp [Perm.mul_apply] at this
      exact this.symm)⟩
  left_inv p := by
    rcases p with ⟨⟨x, o⟩, h⟩
    apply Subtype.ext
    simp
  right_inv q := by
    rcases q with ⟨x, s, hs⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp

lemma card_eq (n : ℕ) : Fintype.card (GridDiagram n) = n.factorial * numDerangements n := by
  have h : Fintype.card (GridDiagram n) =
      Fintype.card (Perm (Fin n) × derangements (Fin n)) :=
    Fintype.card_congr (eqv n : GridDiagram n ≃ _)
  rw [h, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    card_derangements_eq_numDerangements, Fintype.card_fin]

lemma der_real (n : ℕ) : (numDerangements n : ℝ) =
    (n.factorial : ℝ) * ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  have hs := numDerangements_sum n
  have h1 : (numDerangements n : ℝ) =
      ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k * ((k + 1).ascFactorial (n - k) : ℝ) := by
    have h2 : ((numDerangements n : ℤ) : ℝ) =
        (((∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * ((k + 1).ascFactorial (n - k) : ℤ)) : ℤ) : ℝ) := by
      rw [hs]
    push_cast at h2
    exact h2
  rw [h1, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h3 := Nat.factorial_mul_ascFactorial k (n - k)
  rw [Nat.add_sub_cancel' hk'] at h3
  have h4 : (k.factorial : ℝ) * ((k + 1).ascFactorial (n - k) : ℝ) = n.factorial := by
    exact_mod_cast h3
  have h5 : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [← h4]
  field_simp

lemma key (n : ℕ) (hn : 2 ≤ n) :
    |(n.factorial : ℝ) / Real.exp 1 - numDerangements n| < 1 / 2 := by
  have hB := Real.exp_bound (x := -1) (by norm_num) (n := n + 1) (by omega)
  have hx : (n.factorial : ℝ) / Real.exp 1 - numDerangements n =
      (n.factorial : ℝ) * (Real.exp (-1) -
        ∑ m ∈ range (n + 1), (-1 : ℝ) ^ m / (m.factorial : ℝ)) := by
    rw [der_real, Real.exp_neg]; ring
  have hf : (0 : ℝ) < n.factorial := by positivity
  rw [hx, abs_mul, abs_of_pos hf]
  calc (n.factorial : ℝ) * |Real.exp (-1) - ∑ m ∈ range (n + 1), (-1 : ℝ) ^ m / (m.factorial : ℝ)|
      ≤ (n.factorial : ℝ) * (|(-1 : ℝ)| ^ (n + 1) *
          (((n + 1).succ : ℕ) / (((n + 1).factorial : ℕ) * ((n + 1 : ℕ) : ℝ)))) :=
        mul_le_mul_of_nonneg_left hB hf.le
    _ = ((n : ℝ) + 2) / (((n : ℝ) + 1) ^ 2) := by
        rw [Nat.factorial_succ]
        push_cast
        simp only [abs_neg, abs_one, one_pow, one_mul]
        field_simp
        ring
    _ < 1 / 2 := by
        have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

end OMA.P_mo_288400

theorem OMA.solution : type_of% @OMA.S_mo_288400.main := by
  intro n hn
  rw [OMA.P_mo_288400.card_eq]
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · have hr : round ((Nat.factorial 1 : ℝ) / Real.exp 1) = 0 := by
      rw [round_eq_iff]
      have he := Real.exp_one_gt_d9
      have hp := Real.exp_pos 1
      simp only [Nat.factorial_one, Nat.cast_one, Int.cast_zero, zero_sub, zero_add,
        Set.mem_Ico]
      constructor
      · have : (0 : ℝ) ≤ 1 / Real.exp 1 := by positivity
        linarith
      · rw [div_lt_iff₀ hp]
        norm_num at he ⊢
        linarith
    rw [hr]
    rfl
  · have hr : round ((n.factorial : ℝ) / Real.exp 1) = (numDerangements n : ℤ) := by
      rw [round_eq_iff]
      have hk := abs_lt.mp (OMA.P_mo_288400.key n h2)
      push_cast
      constructor <;> linarith [hk.1, hk.2]
    rw [hr, Int.toNat_natCast]

import OMAStatements.S_mo_38063
import Mathlib

theorem OMA.digits_zero_aux : ∀ (n : ℕ) (c : Fin n → ℤ), (∀ i, -4 ≤ c i ∧ c i ≤ 4) →
    (5 : ℤ) ^ n ∣ ∑ i, c i * (5 : ℤ) ^ i.val → ∀ i, c i = 0 := by
  intro n
  induction n with
  | zero =>
    intro c _ _ i
    exact i.elim0
  | succ n ih =>
    intro c hc hdvd
    rw [Fin.sum_univ_succ] at hdvd
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at hdvd
    have hsum : ∑ i : Fin n, c i.succ * ((5 : ℤ) ^ i.val * 5) =
        5 * ∑ i : Fin n, c i.succ * (5 : ℤ) ^ i.val := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsum] at hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h5 : (5 : ℤ) ∣ c 0 :=
      ⟨(5 : ℤ) ^ n * k - ∑ i : Fin n, c i.succ * (5 : ℤ) ^ i.val, by linear_combination hk⟩
    have hc0 : c 0 = 0 := by
      have h1 := hc 0
      obtain ⟨m, hm⟩ := h5
      omega
    have h' : (5 : ℤ) ^ n ∣ ∑ i : Fin n, c i.succ * (5 : ℤ) ^ i.val := by
      rw [hc0] at hk
      exact ⟨k, by linarith⟩
    have hrec := ih (fun i => c i.succ) (fun i => hc i.succ) h'
    intro i
    exact Fin.cases hc0 (fun j => hrec j) i

theorem OMA.solution : type_of% @OMA.S_mo_38063.main := by
  intro n a T
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨1, fun i => if b i then -1 else 1, fun i => if b i then 1 else 0, by norm_num, ?_,
      Or.inl one_ne_zero, ?_⟩
    · intro i
      by_cases h : b i = true <;> simp [h]
    · have key : ∀ i : Fin n, (if b i then (-1 : ℤ) else 1) * (5 : ℤ) ^ i.val +
          (if b i then (1 : ℤ) else 0) * (2 * (5 : ℤ) ^ i.val + a i * 5 ^ n) =
          (5 : ℤ) ^ i.val + (if b i then a i else 0) * 5 ^ n := by
        intro i
        cases b i <;> simp <;> ring
      have hs : ∑ i : Fin n, (if b i then (-1 : ℤ) else 1) * (5 : ℤ) ^ i.val +
          ∑ i : Fin n, (if b i then (1 : ℤ) else 0) * (2 * (5 : ℤ) ^ i.val + a i * 5 ^ n) =
          ∑ i : Fin n, (5 : ℤ) ^ i.val + T * 5 ^ n := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => key i),
          Finset.sum_add_distrib, ← Finset.sum_mul, hb]
      linear_combination hs
  · rintro ⟨t, x, y, ht, hxy, hnz, heq⟩
    have e1 : ∑ i : Fin n, (x i + 2 * y i - t) * (5 : ℤ) ^ i.val =
        ∑ i : Fin n, x i * (5 : ℤ) ^ i.val + 2 * ∑ i : Fin n, y i * (5 : ℤ) ^ i.val
          - t * ∑ i : Fin n, (5 : ℤ) ^ i.val := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have e2 : ∑ i : Fin n, y i * (2 * (5 : ℤ) ^ i.val + a i * 5 ^ n) =
        2 * ∑ i : Fin n, y i * (5 : ℤ) ^ i.val + 5 ^ n * ∑ i : Fin n, y i * a i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hexp : ∑ i : Fin n, (x i + 2 * y i - t) * (5 : ℤ) ^ i.val =
        5 ^ n * (t * T - ∑ i : Fin n, y i * a i) := by
      rw [e1]
      rw [e2] at heq
      linear_combination heq
    have hdvd : (5 : ℤ) ^ n ∣ ∑ i : Fin n, (x i + 2 * y i - t) * (5 : ℤ) ^ i.val := by
      rw [hexp]
      exact dvd_mul_right _ _
    have hc' : ∀ i, x i + 2 * y i - t = 0 :=
      OMA.digits_zero_aux n (fun i => x i + 2 * y i - t)
        (fun i => by
          have h1 := hxy i
          show -4 ≤ x i + 2 * y i - t ∧ x i + 2 * y i - t ≤ 4
          omega) hdvd
    have hsum0 : (5 : ℤ) ^ n * (t * T - ∑ i : Fin n, y i * a i) = 0 := by
      rw [← hexp]
      exact Finset.sum_eq_zero (fun i _ => by rw [hc' i, zero_mul])
    have hT : t * T - ∑ i : Fin n, y i * a i = 0 :=
      (mul_eq_zero.1 hsum0).resolve_left (pow_ne_zero n (by norm_num))
    have ht' : t = -1 ∨ t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl | rfl
    · have hpt : ∀ i, (if decide (y i = -1) = true then a i else 0) = -(y i * a i) := by
        intro i
        have h1 := hc' i
        have h2 := hxy i
        have h3 : y i = 0 ∨ y i = -1 := by omega
        rcases h3 with h3 | h3 <;> simp [h3]
      have goal : ∑ i, (if decide (y i = -1) = true then a i else 0) = T := by
        rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_neg_distrib]
        linarith
      exact ⟨fun i => decide (y i = -1), goal⟩
    · exfalso
      rcases hnz with h | ⟨i, h⟩
      · exact h rfl
      · have h1 := hc' i
        have h2 := hxy i
        omega
    · have hpt : ∀ i, (if decide (y i = 1) = true then a i else 0) = y i * a i := by
        intro i
        have h1 := hc' i
        have h2 := hxy i
        have h3 : y i = 0 ∨ y i = 1 := by omega
        rcases h3 with h3 | h3 <;> simp [h3]
      have goal : ∑ i, (if decide (y i = 1) = true then a i else 0) = T := by
        rw [Finset.sum_congr rfl (fun i _ => hpt i)]
        linarith
      exact ⟨fun i => decide (y i = 1), goal⟩

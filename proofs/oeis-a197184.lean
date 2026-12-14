import OMAStatements.S_oeis_a197184
import Mathlib

namespace A197184Proof
open Polynomial

theorem coeffL (p : ℚ[X]) (k : ℕ) :
    ((X + 2) * p - p.comp (X - 1)).coeff (k + 1)
      = p.coeff k + 2 * p.coeff (k + 1) - (p.comp (X - 1)).coeff (k + 1) := by
  have h2 : (2 : ℚ[X]) * p = C 2 * p := by rw [(map_ofNat C 2 : (C 2 : ℚ[X]) = 2)]
  rw [coeff_sub, add_mul, coeff_add, coeff_X_mul, h2, coeff_C_mul]

theorem compcoeff (p : ℚ[X]) (k N : ℕ) (hN : 0 < N) (h : p.natDegree < k + N) :
    (p.comp (X - 1)).coeff k
      = ∑ i ∈ Finset.range N, ((i + k).choose k : ℚ) * p.coeff (i + k) * (-1) ^ i := by
  have hx : (X - 1 : ℚ[X]) = X + C (-1) := by simp [sub_eq_add_neg]
  rw [hx, ← taylor_apply, taylor_coeff, eval_eq_sum_range' (n := N)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [hasseDeriv_coeff]
  · have := natDegree_hasseDeriv_le p k
    omega

theorem ch1 (t : ℕ) : ((t + 1).choose t : ℚ) = t + 1 := by
  rw [Nat.choose_succ_self_right]; push_cast; ring

theorem ch2 (t : ℕ) : ((t + 2).choose t : ℚ) = (t + 1) * (t + 2) / 2 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 from rfl, Nat.choose_succ_succ', Nat.cast_add, ih,
      show t + 2 = (t + 1) + 1 from rfl, ch1]
    push_cast; ring

theorem ch3 (t : ℕ) : ((t + 3).choose t : ℚ) = (t + 1) * (t + 2) * (t + 3) / 6 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show t + 1 + 3 = (t + 3) + 1 from rfl, Nat.choose_succ_succ', Nat.cast_add, ih,
      show t + 3 = (t + 1) + 2 from rfl, ch2]
    push_cast; ring

theorem ch4 (t : ℕ) : ((t + 4).choose t : ℚ) = (t + 1) * (t + 2) * (t + 3) * (t + 4) / 24 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [show t + 1 + 4 = (t + 4) + 1 from rfl, Nat.choose_succ_succ', Nat.cast_add, ih,
      show t + 4 = (t + 1) + 3 from rfl, ch3]
    push_cast; ring

/-- The coefficient of x^(k+1) of the identity, with five terms of the shift expanded. -/
theorem eqn (p : ℚ[X]) (a : ℚ) (n : ℕ)
    (h : (X + 2) * p - p.comp (X - 1) = X ^ n - C a) (k : ℕ) (hk : p.natDegree < k + 6) :
    p.coeff k + 2 * p.coeff (k + 1)
      - (p.coeff (k + 1) - ((k : ℚ) + 2) * p.coeff (k + 2)
          + ((k : ℚ) + 2) * (k + 3) / 2 * p.coeff (k + 3)
          - ((k : ℚ) + 2) * (k + 3) * (k + 4) / 6 * p.coeff (k + 4)
          + ((k : ℚ) + 2) * (k + 3) * (k + 4) * (k + 5) / 24 * p.coeff (k + 5))
      = if k + 1 = n then 1 else 0 := by
  have e := coeffL p k
  rw [h, compcoeff p (k + 1) 5 (by omega) (by omega)] at e
  have r : (X ^ n - C a : ℚ[X]).coeff (k + 1) = if k + 1 = n then 1 else 0 := by
    simp [coeff_X_pow]
  rw [r] at e
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have a1 : ((1 + (k + 1)).choose (k + 1) : ℚ) = (k : ℚ) + 2 := by
    rw [Nat.add_comm 1, ch1]; push_cast; ring
  have a2 : ((2 + (k + 1)).choose (k + 1) : ℚ) = ((k : ℚ) + 2) * (k + 3) / 2 := by
    rw [Nat.add_comm 2, ch2]; push_cast; ring
  have a3 : ((3 + (k + 1)).choose (k + 1) : ℚ) = ((k : ℚ) + 2) * (k + 3) * (k + 4) / 6 := by
    rw [Nat.add_comm 3, ch3]; push_cast; ring
  have a4 : ((4 + (k + 1)).choose (k + 1) : ℚ)
      = ((k : ℚ) + 2) * (k + 3) * (k + 4) * (k + 5) / 24 := by
    rw [Nat.add_comm 4, ch4]; push_cast; ring
  rw [a1, a2, a3, a4]
  simp
  ring_nf

theorem deg_lt (p : ℚ[X]) (a : ℚ) (n : ℕ) (hn : 1 ≤ n)
    (h : (X + 2) * p - p.comp (X - 1) = X ^ n - C a) : p.natDegree < n := by
  by_contra hc
  have hd : n ≤ p.natDegree := by omega
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hd
    omega
  have e := coeffL p p.natDegree
  have r : (X ^ n - C a : ℚ[X]).coeff (p.natDegree + 1) = 0 := by
    have : ¬ (p.natDegree + 1 = n) := by omega
    simp [coeff_X_pow, this]
  have c0 : (p.comp (X - 1)).coeff (p.natDegree + 1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have h1 := natDegree_comp_le (p := p) (q := (X - 1 : ℚ[X]))
    have h2 : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
    rw [h2] at h1
    omega
  have c1 : p.coeff (p.natDegree + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h, r, c0, c1] at e
  have : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  apply this
  rw [leadingCoeff]
  linarith

theorem exists_aux : ∀ d : ℕ, ∀ q : ℚ[X], q.natDegree ≤ d →
    ∃ (p : ℚ[X]) (a : ℚ), (X + 2) * p - p.comp (X - 1) = q - C a := by
  intro d
  induction d with
  | zero =>
    intro q hq
    refine ⟨0, q.coeff 0, ?_⟩
    have := eq_C_of_natDegree_le_zero hq
    simp
    rw [← this]
    simp
  | succ d ih =>
    intro q hq
    set w : ℚ[X] := (X + 2) * X ^ d - (X ^ d : ℚ[X]).comp (X - 1) with hw
    have hwc : w.coeff (d + 1) = 1 := by
      rw [hw, coeffL]
      have c0 : ((X ^ d : ℚ[X]).comp (X - 1)).coeff (d + 1) = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have h1 := natDegree_comp_le (p := (X ^ d : ℚ[X])) (q := (X - 1 : ℚ[X]))
        have h2 : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
        rw [h2, natDegree_X_pow] at h1
        omega
      rw [c0]
      simp [coeff_X_pow]
    have hwd : w.natDegree ≤ d + 1 := by
      rw [hw]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · apply natDegree_mul_le.trans
        have h1 : (X + 2 : ℚ[X]).natDegree ≤ 1 := by
          have := natDegree_X_add_C (2 : ℚ)
          have h3 : (X + 2 : ℚ[X]) = X + C 2 := by rw [(map_ofNat C 2 : (C 2 : ℚ[X]) = 2)]
          rw [h3, this]
        rw [natDegree_X_pow]
        omega
      · have h1 := natDegree_comp_le (p := (X ^ d : ℚ[X])) (q := (X - 1 : ℚ[X]))
        have h2 : (X - 1 : ℚ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℚ)
        rw [h2, natDegree_X_pow] at h1
        omega
    have hq' : (q - C (q.coeff (d + 1)) * w).natDegree ≤ d := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_C_mul]
      rcases Nat.lt_or_ge (d + 1) N with h1 | h1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h1),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hwd h1)]
        simp
      · have : N = d + 1 := by omega
        subst this
        rw [hwc]; ring
    obtain ⟨p1, a, h1⟩ := ih _ hq'
    refine ⟨p1 + C (q.coeff (d + 1)) * X ^ d, a, ?_⟩
    have : (X + 2) * (p1 + C (q.coeff (d + 1)) * X ^ d)
          - (p1 + C (q.coeff (d + 1)) * X ^ d).comp (X - 1)
        = ((X + 2) * p1 - p1.comp (X - 1)) + C (q.coeff (d + 1)) * w := by
      rw [hw]
      simp only [add_comp, mul_comp, C_comp]
      ring
    rw [this, h1]
    ring

theorem div2 (m : ℕ) : (((m + 2) * (m + 2 + 5) / 2 : ℕ) : ℚ) = ((m : ℚ) + 2) * (m + 7) / 2 := by
  obtain ⟨r, hr⟩ : 2 ∣ (m + 2) * (m + 2 + 5) := by
    rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
    · exact ⟨(r + 1) * (2 * r + 7), by ring⟩
    · exact ⟨(2 * r + 3) * (r + 4), by ring⟩
  rw [hr, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have : (((m + 2) * (m + 2 + 5) : ℕ) : ℚ) = ((2 * r : ℕ) : ℚ) := by rw [hr]
  push_cast at this
  linarith

end A197184Proof

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a197184.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · exact A197184Proof.exists_aux n (X ^ n) (by rw [natDegree_X_pow])
  intro p a h
  have hd := A197184Proof.deg_lt p a n hn h
  have hz : ∀ i, n ≤ i → p.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have E := A197184Proof.eqn p a n h
  have h1 : p.coeff (n - 1) = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e := E m (by omega)
    rw [if_pos rfl, hz (m + 1) (by omega), hz (m + 2) (by omega), hz (m + 3) (by omega),
      hz (m + 4) (by omega), hz (m + 5) (by omega)] at e
    rw [Nat.add_sub_cancel]
    linear_combination e
  have h2 : 2 ≤ n → p.coeff (n - 2) = -1 := by
    intro hn2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1
    rw [if_neg (by omega), h1, hz (m + 2) (by omega), hz (m + 3) (by omega),
      hz (m + 4) (by omega), hz (m + 5) (by omega)] at e
    rw [Nat.add_sub_cancel]
    linear_combination e
  have h3 : 3 ≤ n → p.coeff (n - 3) = -((n : ℚ) - 2) := by
    intro hn3
    have h2 := h2 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1 h2
    rw [if_neg (by omega), h1, h2, hz (m + 3) (by omega),
      hz (m + 4) (by omega), hz (m + 5) (by omega)] at e
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination e
  have h4 : 4 ≤ n → p.coeff (n - 4) = (OMA.S_oeis_a197184.A055998 (n - 2) : ℚ) := by
    intro hn4
    have h2 := h2 (by omega)
    have h3 := h3 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1 h2 h3
    push_cast at h3
    rw [if_neg (by omega), h1, h2, h3, hz (m + 4) (by omega), hz (m + 5) (by omega)] at e
    rw [show m + 4 - 4 = m by omega, show m + 4 - 2 = m + 2 by omega]
    unfold OMA.S_oeis_a197184.A055998
    rw [A197184Proof.div2]
    linear_combination e
  have h5 : 5 ≤ n → p.coeff (n - 5) = -((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 4 * n + 21) / 6 := by
    intro hn5
    have h2 := h2 (by omega)
    have h3 := h3 (by omega)
    have h4 := h4 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1 h2 h3
    rw [show m + 5 - 4 = m + 1 by omega, show m + 5 - 2 = (m + 1) + 2 by omega] at h4
    unfold OMA.S_oeis_a197184.A055998 at h4
    rw [A197184Proof.div2] at h4
    push_cast at h3 h4
    rw [if_neg (by omega), h1, h2, h3, h4, hz (m + 5) (by omega)] at e
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination e
  have h6 : 6 ≤ n →
      p.coeff (n - 6) = ((n : ℚ) - 5) * ((n : ℚ) - 2) * ((n : ℚ) ^ 2 - 19 * n - 24) / 24 := by
    intro hn6
    have h2 := h2 (by omega)
    have h3 := h3 (by omega)
    have h4 := h4 (by omega)
    have h5 := h5 (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have e := E m (by omega)
    simp only [Nat.reduceSubDiff] at h1 h2 h3 h5
    rw [show m + 6 - 4 = m + 2 by omega, show m + 6 - 2 = (m + 2) + 2 by omega] at h4
    unfold OMA.S_oeis_a197184.A055998 at h4
    rw [A197184Proof.div2] at h4
    push_cast at h3 h4 h5
    rw [if_neg (by omega), h1, h2, h3, h4, h5] at e
    rw [Nat.add_sub_cancel]
    push_cast
    linear_combination e
  exact ⟨hd, h1, h2, h3, h4, h5, h6⟩

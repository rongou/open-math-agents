import OMAStatements.S_mo_186503
import Mathlib

namespace W248_186503

lemma tensor_formula {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (P Q : Fin n → Fin d → ℝ) :
    ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
      (∏ k, P k (u k)) * (∏ k, A (u k) (v k)) * (∏ k, Q k (v k)) =
      ∏ k, ∑ a, ∑ b, P k a * A a b * Q k b := by
  have h1 : ∀ k, ∑ a, ∑ b, P k a * A a b * Q k b =
      ∑ c : Fin d × Fin d, P k c.1 * A c.1 c.2 * Q k c.2 := fun k =>
    (Fintype.sum_prod_type' (fun a b => P k a * A a b * Q k b)).symm
  simp_rw [h1]
  rw [Fintype.prod_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ ?_
  intro w
  simp [Finset.prod_mul_distrib]

noncomputable def bil {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p q : Fin d → ℝ) : ℝ :=
  ∑ a, ∑ b, p a * A a b * q b

lemma bil_symm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hS : A.IsSymm) (p q : Fin d → ℝ) :
    bil A q p = bil A p q := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hS.apply]; ring

lemma quad {d n : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hS : A.IsSymm) (P Q : Fin n → Fin d → ℝ)
    (s t : ℝ) :
    ∑ u : Fin n → Fin d, ∑ v : Fin n → Fin d,
      (s * ∏ k, P k (u k) + t * ∏ k, Q k (u k)) * (∏ k, A (u k) (v k)) *
        (s * ∏ k, P k (v k) + t * ∏ k, Q k (v k)) =
      s ^ 2 * ∏ k, bil A (P k) (P k) + 2 * s * t * ∏ k, bil A (P k) (Q k) +
        t ^ 2 * ∏ k, bil A (Q k) (Q k) := by
  have e1 := tensor_formula A P P
  have e2 := tensor_formula A P Q
  have e3 := tensor_formula A Q P
  have e4 := tensor_formula A Q Q
  have hs : ∏ k, bil A (Q k) (P k) = ∏ k, bil A (P k) (Q k) :=
    Finset.prod_congr rfl fun k _ => bil_symm A hS _ _
  unfold bil at hs ⊢
  rw [← e1, ← e4, show 2 * s * t * ∏ k, ∑ a, ∑ b, P k a * A a b * Q k b =
    s * t * ∏ k, ∑ a, ∑ b, P k a * A a b * Q k b +
      s * t * ∏ k, ∑ a, ∑ b, Q k a * A a b * P k b by rw [hs]; ring, ← e2, ← e3]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

end W248_186503

open W248_186503 in
theorem OMA.solution : type_of% @OMA.S_mo_186503.main := by
  rintro ⟨d, A, hS, hcop, hnpsd, hneg⟩
  -- positivity of the quadratic form on two pure tensors
  have hpos : ∀ n : ℕ, 0 < n → ∀ (P Q : Fin n → Fin d → ℝ), (∀ k a, 0 ≤ P k a) →
      (∀ k a, 0 ≤ Q k a) → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      0 ≤ s ^ 2 * ∏ k, bil A (P k) (P k) + 2 * s * t * ∏ k, bil A (P k) (Q k) +
        t ^ 2 * ∏ k, bil A (Q k) (Q k) := by
    intro n hn P Q hP hQ s t hs ht
    rw [← quad A hS]
    exact hcop n hn _ fun u => add_nonneg
      (mul_nonneg hs (Finset.prod_nonneg fun k _ => hP k _))
      (mul_nonneg ht (Finset.prod_nonneg fun k _ => hQ k _))
  -- the case n = 1
  have hone : ∀ p : Fin d → ℝ, (∀ a, 0 ≤ p a) → 0 ≤ bil A p p := by
    intro p hp
    have := hpos 1 one_pos (fun _ => p) (fun _ => p) (fun _ => hp) (fun _ => hp) 1 0
      zero_le_one le_rfl
    simpa using this
  let e : Fin d → Fin d → ℝ := fun i a => if a = i then 1 else 0
  have he : ∀ i a, 0 ≤ e i a := fun i a => by simp only [e]; split_ifs <;> norm_num
  have hbe : ∀ i j, bil A (e i) (e j) = A i j := by
    intro i j; simp [bil, e]
  have hdiag : ∀ i, 0 ≤ A i i := fun i => by rw [← hbe]; exact hone _ (he i)
  -- a negative entry
  push Not at hneg
  obtain ⟨i, j, hij⟩ := hneg
  -- a vector with negative form
  have hherm : A.IsHermitian := by
    unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hnpsd
  push Not at hnpsd
  obtain ⟨z, hz⟩ := hnpsd hherm
  have hz' : bil A z z < 0 := by
    have : dotProduct (star z) (A.mulVec z) = bil A z z := by
      simp [bil, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [← this]; exact hz
  let p : Fin d → ℝ := fun a => max (z a) 0
  let q : Fin d → ℝ := fun a => max (-z a) 0
  have hp : ∀ a, 0 ≤ p a := fun a => le_max_right _ _
  have hq : ∀ a, 0 ≤ q a := fun a => le_max_right _ _
  have hzpq : z = fun a => p a - q a := by
    funext a; simp only [p, q]
    rcases le_total (z a) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hexp : bil A z z = bil A p p - 2 * bil A p q + bil A q q := by
    have hs := bil_symm A hS p q
    rw [hzpq]
    unfold bil at hs ⊢
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [← hs]; ring
  set α := bil A p p
  set β := bil A q q
  set γ := bil A p q
  have hα := hone p hp
  have hβ := hone q hq
  have hγ : (α + β) / 2 < γ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hXY : α * β < γ ^ 2 := by nlinarith [sq_nonneg (α - β)]
  -- choose the power
  have hc0 : 0 < A i j ^ 2 / (A i i * A j j + 1) := by
    have := mul_nonneg (hdiag i) (hdiag j)
    have : 0 < A i j ^ 2 := by nlinarith
    exact div_pos this (by linarith)
  have hr : α * β / γ ^ 2 < 1 := by rw [div_lt_one (pow_pos hγ0 2)]; exact hXY
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hc0 hr
  have hkey : A i i * A j j * (α * β) ^ N < A i j ^ 2 * (γ ^ 2) ^ N := by
    rw [div_pow, div_lt_div_iff₀ (pow_pos (pow_pos hγ0 2) N) (by linarith [mul_nonneg (hdiag i) (hdiag j)])] at hN
    have h1 := mul_nonneg (hdiag i) (hdiag j)
    have h2 : 0 ≤ (α * β) ^ N := pow_nonneg (mul_nonneg hα hβ) N
    nlinarith
  -- the two tensors
  let P : Fin (N + 1) → Fin d → ℝ := Fin.cons (e i) (fun _ => p)
  let Q : Fin (N + 1) → Fin d → ℝ := Fin.cons (e j) (fun _ => q)
  have hP : ∀ k a, 0 ≤ P k a := by
    intro k a; refine Fin.cases ?_ (fun k => ?_) k
    · simp only [P, Fin.cons_zero]; exact he i a
    · simp only [P, Fin.cons_succ]; exact hp a
  have hQ : ∀ k a, 0 ≤ Q k a := by
    intro k a; refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Q, Fin.cons_zero]; exact he j a
    · simp only [Q, Fin.cons_succ]; exact hq a
  have hPP : ∏ k, bil A (P k) (P k) = A i i * α ^ N := by
    rw [Fin.prod_univ_succ]
    simp only [P, Fin.cons_zero, Fin.cons_succ, hbe, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    (try rfl)
  have hPQ : ∏ k, bil A (P k) (Q k) = A i j * γ ^ N := by
    rw [Fin.prod_univ_succ]
    simp only [P, Q, Fin.cons_zero, Fin.cons_succ, hbe, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    (try rfl)
  have hQQ : ∏ k, bil A (Q k) (Q k) = A j j * β ^ N := by
    rw [Fin.prod_univ_succ]
    simp only [Q, Fin.cons_zero, Fin.cons_succ, hbe, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    (try rfl)
  have H := hpos (N + 1) N.succ_pos P Q hP hQ
  rw [hPP, hPQ, hQQ] at H
  set a := A i i * α ^ N
  set b := A j j * β ^ N
  set c := A i j * γ ^ N
  have ha : 0 ≤ a := mul_nonneg (hdiag i) (pow_nonneg hα N)
  have hb : 0 ≤ b := mul_nonneg (hdiag j) (pow_nonneg hβ N)
  have hc : c < 0 := mul_neg_of_neg_of_pos hij (pow_pos hγ0 N)
  have hab : a * b < c ^ 2 := by
    have e1 : a * b = A i i * A j j * (α * β) ^ N := by simp only [a, b]; ring
    have e2 : c ^ 2 = A i j ^ 2 * (γ ^ 2) ^ N := by simp only [c]; ring
    rw [e1, e2]; exact hkey
  rcases ha.eq_or_lt with ha0 | ha0
  · have := H (b + 1) (-c) (by linarith) (by linarith)
    rw [← ha0] at this
    nlinarith [sq_nonneg c, mul_pos (neg_pos.2 hc) (neg_pos.2 hc)]
  · have := H (-c) a (by linarith) ha
    have : a * (a * b - c ^ 2) < 0 := mul_neg_of_pos_of_neg ha0 (by linarith)
    nlinarith

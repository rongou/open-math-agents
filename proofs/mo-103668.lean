import OMAStatements.S_mo_103668
import Mathlib

lemma W291sum_two {α : Type*} [Fintype α] [DecidableEq α] (z : α) (P Q : ℝ) (g : α → ℝ)
    (hg : ∀ x, g x = if x = z then P else Q) :
    ∑ x, g x = P + ((Fintype.card α : ℝ) - 1) * Q := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have h1 : ∀ x ∈ Finset.univ.erase z, g x = Q := fun x hx => by
    rw [hg, if_neg (Finset.ne_of_mem_erase hx)]
  rw [Finset.sum_congr rfl h1, hg, if_pos rfl, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, nsmul_eq_mul]
  have : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨z⟩
  rw [Nat.cast_sub this]
  simp

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103668.main) := by
  intro h
  obtain ⟨C, hC⟩ := h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (94 * |C| + 4) (by norm_num : (1:ℝ) < 2)
  have hCa := abs_nonneg C
  set M : ℝ := 2 ^ m with hMdef
  have hM4 : 4 ≤ M := by linarith
  have hMpos : 0 < M := by linarith
  set e : ℝ := M⁻¹ with hedef
  have hMe : M * e = 1 := mul_inv_cancel₀ hMpos.ne'
  have he0 : 0 < e := inv_pos.2 hMpos
  have he4 : e ≤ 1 / 4 := by
    rw [hedef]; rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hM4
  have hCe : |C| * e * 94 < 1 := by
    have : (94 * |C| + 4) * e < M * e := mul_lt_mul_of_pos_right hm he0
    nlinarith
  set N : ℝ := M ^ 4 with hNdef
  have hcard : (Fintype.card (Fin (4 * m) → ZMod 2) : ℝ) = N := by
    simp [ZMod.card, hNdef, hMdef, ← pow_mul, mul_comm]
  set b : ℝ := e ^ 3 with hbdef
  set t : ℝ := (N - 1) * b ^ 2 with htdef
  have hNe : N * e ^ 4 = 1 := by rw [hNdef, ← mul_pow, hMe, one_pow]
  have ht : t = e ^ 2 - e ^ 6 := by
    rw [htdef, hbdef]
    have : N * e ^ 6 = e ^ 2 := by
      calc N * e ^ 6 = (N * e ^ 4) * e ^ 2 := by ring
        _ = e ^ 2 := by rw [hNe, one_mul]
    linear_combination this
  have he2 : e ^ 2 ≤ 1 / 16 := by nlinarith
  have ht0 : 0 ≤ t := by rw [ht]; nlinarith [pow_pos he0 2, pow_pos he0 4]
  have ht1 : t ≤ e ^ 2 := by rw [ht]; nlinarith [pow_pos he0 6]
  set a : ℝ := Real.sqrt (1 - t) with hadef
  have ha2 : a ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha1 : a ≤ 1 := by nlinarith
  set f : (Fin (4 * m) → ZMod 2) → ℝ := fun x => if x = 0 then a else b with hfdef
  have hsum : ∑ x, f x ^ 2 = 1 := by
    rw [W291sum_two 0 (a ^ 2) (b ^ 2) (fun x => f x ^ 2)
      (fun x => by by_cases hx : x = 0 <;> simp [hfdef, hx]), hcard, ha2, htdef]
    ring
  have key := hC (4 * m) f hsum
  -- entropy of f
  have hHf : OMA.S_mo_103668.entropy f
      = -(a ^ 2 * Real.log (a ^ 2)) + t * (6 * Real.log M) := by
    unfold OMA.S_mo_103668.entropy
    rw [W291sum_two 0 (a ^ 2 * Real.log (a ^ 2)) (b ^ 2 * Real.log (b ^ 2))
      (fun x => f x ^ 2 * Real.log (f x ^ 2))
      (fun x => by by_cases hx : x = 0 <;> simp [hfdef, hx]), hcard]
    have hlb : Real.log (b ^ 2) = -(6 * Real.log M) := by
      rw [hbdef, hedef, Real.log_pow, Real.log_pow, Real.log_inv]; push_cast; ring
    rw [hlb, htdef]; ring
  have hL1 : 1 ≤ Real.log M := by
    have h1 : Real.exp 1 < M := by
      have := Real.exp_one_lt_d9; linarith
    have := Real.log_lt_log (Real.exp_pos 1) h1
    rw [Real.log_exp] at this; linarith
  have hfa : -(a ^ 2 * Real.log (a ^ 2)) ≤ t := by
    rcases eq_or_lt_of_le (sq_nonneg a) with h0 | h0
    · rw [← h0]; simp; exact ht0
    · have := Real.one_sub_inv_le_log_of_pos h0
      have h3 : a ^ 2 * (1 - (a ^ 2)⁻¹) ≤ a ^ 2 * Real.log (a ^ 2) :=
        mul_le_mul_of_nonneg_left this h0.le
      rw [mul_sub, mul_inv_cancel₀ h0.ne'] at h3
      linarith
  have hfb : 0 ≤ -(a ^ 2 * Real.log (a ^ 2)) := by
    have := Real.log_nonpos (sq_nonneg a) (by nlinarith)
    nlinarith [sq_nonneg a]
  have hHf0 : 0 ≤ OMA.S_mo_103668.entropy f := by
    rw [hHf]; nlinarith
  have hHf1 : OMA.S_mo_103668.entropy f ≤ 7 * e ^ 2 * Real.log M := by
    rw [hHf]; nlinarith
  -- convolution
  set c : ℝ := 2 * a * b + (N - 2) * b ^ 2 with hcdef
  have hsf : ∑ y, f y = a + (N - 1) * b := by
    rw [W291sum_two 0 a b f (fun x => by by_cases hx : x = 0 <;> simp [hfdef, hx]), hcard]
  have hconv : ∀ x, OMA.S_mo_103668.conv f x = if x = 0 then 1 else c := by
    intro x
    by_cases hx : x = 0
    · rw [if_pos hx, hx]
      unfold OMA.S_mo_103668.conv
      simp only [zero_add]
      rw [← hsum]
      congr 1; ext y; ring
    · rw [if_neg hx]
      have hf : ∀ y, f y = b + if y = 0 then a - b else 0 := by
        intro y; by_cases hy : y = 0 <;> simp [hfdef, hy]
      have hfx : f x = b := by simp [hfdef, hx]
      unfold OMA.S_mo_103668.conv
      calc ∑ y, f y * f (x + y)
          = ∑ y, (b * f (x + y) + if y = 0 then (a - b) * f (x + y) else 0) := by
            refine Finset.sum_congr rfl (fun y _ => ?_)
            rw [hf y]; split_ifs <;> ring
        _ = b * ∑ y, f (x + y) + (a - b) * f x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
        _ = c := by
            have hs : ∑ y, f (x + y) = ∑ y, f y := Equiv.sum_comp (Equiv.addLeft x) f
            rw [hs, hsf, hfx, hcdef]; ring
  have hc : c = e ^ 2 + 2 * a * e ^ 3 - 2 * e ^ 6 := by
    have : N * e ^ 6 = e ^ 2 := by
      calc N * e ^ 6 = (N * e ^ 4) * e ^ 2 := by ring
        _ = e ^ 2 := by rw [hNe, one_mul]
    rw [hcdef, hbdef]; linear_combination this
  have he6 : e ^ 6 ≤ e ^ 2 / 4 := by
    have h4 : e ^ 4 ≤ 1 / 4 := by
      have : e ^ 4 = e ^ 2 * e ^ 2 := by ring
      rw [this]; nlinarith [pow_pos he0 2]
    have h6 : e ^ 6 = e ^ 4 * e ^ 2 := by ring
    rw [h6]
    have := mul_le_mul_of_nonneg_right h4 (pow_pos he0 2).le
    linarith
  have hc1 : e ^ 2 / 2 ≤ c := by rw [hc]; nlinarith [pow_pos he0 3]
  have hc2 : c ≤ 2 * e ^ 2 := by
    rw [hc]; nlinarith [pow_pos he0 3, pow_pos he0 6]
  set W : ℝ := (N - 1) * c ^ 2 with hWdef
  have hcpos : 0 < c := by nlinarith [pow_pos he0 2]
  have hc2sq : c ^ 2 ≤ 4 * e ^ 4 := by nlinarith
  have hc1sq : e ^ 4 / 4 ≤ c ^ 2 := by nlinarith [pow_pos he0 2]
  have hN1 : 1 ≤ N := by rw [hNdef]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hM4 4]
  have hN16 : 2 ≤ N := by rw [hNdef]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hM4 4]
  have hW1 : 1 / 8 ≤ W := by
    rw [hWdef]
    have : (N - 1) * (e ^ 4 / 4) ≤ (N - 1) * c ^ 2 := mul_le_mul_of_nonneg_left hc1sq (by linarith)
    have h4 : e ^ 4 ≤ 1 / 256 := by nlinarith
    nlinarith
  have hW2 : W ≤ 4 := by
    rw [hWdef]
    have : (N - 1) * c ^ 2 ≤ (N - 1) * (4 * e ^ 4) := mul_le_mul_of_nonneg_left hc2sq (by linarith)
    nlinarith [pow_pos he0 4]
  set Z : ℝ := 1 + W with hZdef
  have hZ : ∑ x, OMA.S_mo_103668.conv f x ^ 2 = Z := by
    rw [W291sum_two 0 1 (c ^ 2) (fun x => OMA.S_mo_103668.conv f x ^ 2)
      (fun x => by by_cases hx : x = 0 <;> simp [hconv, hx]), hcard]
  have hZpos : 0 < Z := by linarith
  have hq : ∀ x, (OMA.S_mo_103668.conv f x / OMA.S_mo_103668.l2norm (OMA.S_mo_103668.conv f)) ^ 2
      = if x = 0 then 1 / Z else c ^ 2 / Z := by
    intro x
    unfold OMA.S_mo_103668.l2norm
    rw [hZ, div_pow, Real.sq_sqrt hZpos.le, hconv x]
    split_ifs <;> simp
  have hHq : OMA.S_mo_103668.entropy
      (fun x => OMA.S_mo_103668.conv f x / OMA.S_mo_103668.l2norm (OMA.S_mo_103668.conv f))
      = -(1 / Z * Real.log (1 / Z) + (N - 1) * (c ^ 2 / Z * Real.log (c ^ 2 / Z))) := by
    unfold OMA.S_mo_103668.entropy
    rw [W291sum_two 0 (1 / Z * Real.log (1 / Z)) (c ^ 2 / Z * Real.log (c ^ 2 / Z)) _
      (fun x => by rw [hq x]; split_ifs <;> rfl), hcard]
  -- lower bound for entropy of q
  have hq1 : 0 ≤ -(1 / Z * Real.log (1 / Z)) := by
    have h1 : Real.log (1 / Z) ≤ 0 := Real.log_nonpos (by positivity)
      (by rw [div_le_one hZpos]; linarith)
    have h2 : 0 ≤ 1 / Z := by positivity
    exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos h2 h1)
  have hlogq : 3 * Real.log M ≤ Real.log (Z / c ^ 2) := by
    have hl3 : Real.log (M ^ 3) = 3 * Real.log M := by rw [Real.log_pow]; norm_num
    rw [← hl3]
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have hM3 : M ^ 3 * e ^ 4 = e := by
      calc M ^ 3 * e ^ 4 = (M * e) ^ 3 * e := by ring
        _ = e := by rw [hMe]; ring
    nlinarith
  have hq2 : (N - 1) * (c ^ 2 / Z * Real.log (c ^ 2 / Z))
      = -(W / Z * Real.log (Z / c ^ 2)) := by
    rw [Real.log_div (by positivity) hZpos.ne', Real.log_div hZpos.ne' (by positivity), hWdef]
    ring
  have hWZ : 1 / 40 ≤ W / Z := by
    rw [le_div_iff₀ hZpos]; linarith
  have hHq1 : 3 / 40 * Real.log M ≤ OMA.S_mo_103668.entropy
      (fun x => OMA.S_mo_103668.conv f x / OMA.S_mo_103668.l2norm (OMA.S_mo_103668.conv f)) := by
    rw [hHq, neg_add, hq2, neg_neg]
    have hl0 : 0 ≤ Real.log (Z / c ^ 2) := by linarith
    have : 1 / 40 * Real.log (Z / c ^ 2) ≤ W / Z * Real.log (Z / c ^ 2) :=
      mul_le_mul_of_nonneg_right hWZ hl0
    nlinarith
  -- C * H(f) is small
  have hCH : C * OMA.S_mo_103668.entropy f ≤ |C| * (7 * e ^ 2 * Real.log M) := by
    calc C * OMA.S_mo_103668.entropy f ≤ |C| * OMA.S_mo_103668.entropy f :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hHf0
      _ ≤ |C| * (7 * e ^ 2 * Real.log M) := mul_le_mul_of_nonneg_left hHf1 hCa
  have hsmall : |C| * (7 * e ^ 2) < 3 / 40 := by nlinarith
  have hfin : |C| * (7 * e ^ 2 * Real.log M) < 3 / 40 * Real.log M := by
    have := mul_lt_mul_of_pos_right hsmall (by linarith : (0:ℝ) < Real.log M)
    linarith
  linarith

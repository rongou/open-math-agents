import OMAStatements.S_mo_161931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_161931.main := by
  intro q hfact hq
  have hp : q.Prime := hfact.out
  have hne : ∀ n : ℕ, 0 < n → n < q → ((n : ZMod q) ≠ 0) := by
    intro n h0 hn h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  have h2 : (2 : ZMod q) ≠ 0 := by exact_mod_cast hne 2 (by norm_num) (by omega)
  have h3 : (3 : ZMod q) ≠ 0 := by exact_mod_cast hne 3 (by norm_num) (by omega)
  have e1 : ∀ x : ZMod q, (x + 2 ≠ 0) ↔ x ≠ -2 := by
    intro x; rw [Ne, add_eq_zero_iff_eq_neg]
  have e2 : ∀ x : ZMod q, (2 * x + 1 ≠ 0) ↔ x ≠ -2⁻¹ := by
    intro x; rw [Ne, Ne, not_iff_not]
    constructor
    · intro h; field_simp; linear_combination h
    · intro h; rw [h]; field_simp; ring
  have d1 : (-2 : ZMod q) ≠ 0 := neg_ne_zero.mpr h2
  have d2 : (-2⁻¹ : ZMod q) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2)
  have d3 : (-2⁻¹ : ZMod q) ≠ -2 := by
    intro h
    apply h3
    have : (2 : ZMod q) * (-2⁻¹) = 2 * (-2) := by rw [h]
    field_simp at this
    linear_combination this
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have cb : (Finset.univ.filter (fun x : ZMod q => x ≠ 0)).card = q - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  have ct : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter
      (fun x => x + 2 ≠ 0)).card = q - 2 := by
    rw [Finset.filter_congr (fun x _ => e1 x), Finset.filter_ne', Finset.filter_ne',
      Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      hcard]
    · omega
    · simp [d1]
  have cg : ((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter
      (fun x => 2 * x + 1 ≠ 0)).card = q - 2 := by
    rw [Finset.filter_congr (fun x _ => e2 x), Finset.filter_ne', Finset.filter_ne',
      Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      hcard]
    · omega
    · simp [d2]
  have cbo : (((Finset.univ.filter (fun x : ZMod q => x ≠ 0)).filter
      (fun x => x + 2 ≠ 0)).filter (fun x => 2 * x + 1 ≠ 0)).card = q - 3 := by
    rw [Finset.filter_congr (fun x _ => e2 x), Finset.filter_congr (fun x _ => e1 x),
      Finset.filter_ne', Finset.filter_ne', Finset.filter_ne',
      Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hcard]
    · omega
    · simp [d1]
    · simp [d2, d3]
  intro base twins germain both tf bf
  have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq
  have htf : tf = ((q : ℝ) - 3) / ((q : ℝ) - 2) := by
    simp only [tf, both, twins, base]
    rw [cbo, ct, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hbf : bf = ((q : ℝ) - 2) / ((q : ℝ) - 1) := by
    simp only [bf, germain, base]
    rw [cg, cb, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  rw [htf, hbf]
  have a1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have a2 : (q : ℝ) - 2 ≠ 0 := by linarith
  have a3 : (q : ℝ) - 3 ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

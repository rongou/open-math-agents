import OMAStatements.S_oeis_a267855
import Mathlib

namespace CAOEISA267855Aux

/-- State of cell `i` after `t` steps: outside the light cone on the left (`i < 0`) the pattern is
periodic in `i - t`, and the cell at the origin is always on. -/
def F (t : ℕ) (i : ℤ) : Prop :=
  -(t : ℤ) ≤ i ∧ i ≤ 0 ∧ (i = 0 ∨ ¬ ((i - (t : ℤ) - 1) % 4 = 0))

open OMA.S_oeis_a267855

lemma rule_step (b1 b2 b3 : Bool) (P1 P2 P3 Q : Prop) (h1 : b1 = true ↔ P1) (h2 : b2 = true ↔ P2)
    (h3 : b3 = true ↔ P3)
    (H0 : ¬P1 → ¬P2 → ¬P3 → ¬Q) (H1 : ¬P1 → ¬P2 → P3 → Q)
    (H2 : ¬P1 → P2 → ¬P3 → Q) (H3 : ¬P1 → P2 → P3 → ¬Q)
    (H4 : P1 → ¬P2 → ¬P3 → ¬Q) (H5 : P1 → ¬P2 → P3 → Q)
    (H6 : P1 → P2 → ¬P3 → Q) (H7 : P1 → P2 → P3 → Q) :
    ruleOut 230 b1 b2 b3 = true ↔ Q := by
  have hr : ∀ x y z : Bool, ruleOut 230 x y z = true ↔
      (x = true ∧ y = true ∨ (y = true ∧ z = false) ∨ (y = false ∧ z = true)) := by decide
  cases b1 <;> cases b2 <;> cases b3 <;>
    simp [hr] at h1 h2 h3 ⊢ <;> simp_all

set_option maxHeartbeats 4000000 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 230 t i = true ↔ F t i := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [cell]
    simp only [decide_eq_true_eq]
    unfold F
    omega
  | succ t ih =>
    intro i
    rw [cell]
    apply rule_step _ _ _ _ _ _ _ (ih (i - 1)) (ih i) (ih (i + 1)) <;> (unfold F; omega)

def wd (t j : ℕ) : ℤ := if cell 230 t ((j : ℤ) - t) = true then (2 : ℤ) ^ (2 * t - j) else 0

lemma a_wd (t : ℕ) : a t = ∑ j ∈ Finset.range (2 * t + 1), wd t j := rfl

lemma wd_pos (t j : ℕ) (h : F t ((j : ℤ) - t)) : wd t j = (2 : ℤ) ^ (2 * t - j) := by
  unfold wd
  rw [if_pos ((cell_iff _ _).mpr h)]

lemma wd_zero (t j : ℕ) (h : ¬ F t ((j : ℤ) - t)) : wd t j = 0 := by
  unfold wd
  rw [if_neg (fun hc => h ((cell_iff _ _).mp hc))]

lemma wd_pe (t j e : ℕ) (h : F t ((j : ℤ) - t)) (he : 2 * t - j = e) : wd t j = 2 ^ e := by
  rw [wd_pos t j h, he]

lemma wd_congr (t t' j j' e : ℕ) (h : F t' ((j' : ℤ) - t') ↔ F t ((j : ℤ) - t))
    (he : 2 * t' - j' = e + (2 * t - j)) : wd t' j' = 2 ^ e * wd t j := by
  by_cases hf : F t ((j : ℤ) - t)
  · rw [wd_pos t' j' (h.mpr hf), wd_pos t j hf, he, pow_add]
  · rw [wd_zero t' j' (fun h' => hf (h.mp h')), wd_zero t j hf, mul_zero]

lemma sum_cutZ (f g : ℕ → ℤ) (c : ℤ) (A e B s1 s2 s3 : ℕ)
    (h1 : ∀ j, j < A → f (s1 + j) = c * g j)
    (h2 : ∀ x, x < B → f (s1 + A + s2 + x) = c * g (A + e + x)) :
    ∑ j ∈ Finset.range (s1 + A + s2 + B + s3), f j =
      c * (∑ j ∈ Finset.range (A + e + B), g j) - c * (∑ k ∈ Finset.range e, g (A + k))
        + (∑ k ∈ Finset.range s1, f k + ∑ k ∈ Finset.range s2, f (s1 + A + k)
        + ∑ k ∈ Finset.range s3, f (s1 + A + s2 + B + k)) := by
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add g (A + e) B, Finset.sum_range_add g A e]
  rw [Finset.sum_congr rfl (fun x hx => h1 x (Finset.mem_range.mp hx)),
    Finset.sum_congr rfl (fun x hx => h2 x (Finset.mem_range.mp hx)), ← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Four steps later every old cell moves up by `2 ^ 4`, and only the two leftmost new cells
(`1` and `3`) still depend on the parity of `t`. -/
lemma stepd (t : ℕ) :
    a (t + 4) = 2 ^ 4 * a t + (wd (t + 4) 1 + wd (t + 4) 3) + (2 : ℤ) ^ (2 * t + 8) + (2 : ℤ) ^ (2 * t + 6) := by
  have e1 : a (t + 4) = ∑ j ∈ Finset.range (4 + (2 * t + 1) + 4 + (0) + 0), wd (t + 4) j := by
    rw [a_wd, show 2 * (t + 4) + 1 = 4 + (2 * t + 1) + 4 + (0) + 0 from by omega]
  have e2 : a t = ∑ j ∈ Finset.range ((2 * t + 1) + 0 + (0)), wd t j := by
    rw [a_wd, show 2 * t + 1 = (2 * t + 1) + 0 + (0) from by omega]
  rw [e1, e2, sum_cutZ (wd (t + 4)) (wd t) (2 ^ 4) (2 * t + 1) 0 (0) 4 4 0
    (fun j _ => wd_congr _ _ _ _ 4 (by unfold F; omega) (by omega))
    (fun x _ => wd_congr _ _ _ _ 4 (by unfold F; omega) (by omega))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have v1 : wd (t + 4) (0) = 2 ^ (2 * t + 8) := wd_pe _ _ _ (by unfold F; omega) (by omega)
  have v3 : wd (t + 4) (2) = 2 ^ (2 * t + 6) := wd_pe _ _ _ (by unfold F; omega) (by omega)
  have v5 : wd (t + 4) (4 + (2 * t + 1) + 0) = 0 := wd_zero _ _ (by unfold F; omega)
  have v6 : wd (t + 4) (4 + (2 * t + 1) + 1) = 0 := wd_zero _ _ (by unfold F; omega)
  have v7 : wd (t + 4) (4 + (2 * t + 1) + 2) = 0 := wd_zero _ _ (by unfold F; omega)
  have v8 : wd (t + 4) (4 + (2 * t + 1) + 3) = 0 := wd_zero _ _ (by unfold F; omega)
  rw [v1, v3, v5, v6, v7, v8]
  ring

lemma stepd0 (t : ℕ) (hp : t % 2 = 0) :
    a (t + 4) = 2 ^ 4 * a t + (2 : ℤ) ^ (2 * t + 8) + (2 : ℤ) ^ (2 * t + 6) + (2 : ℤ) ^ (2 * t + 5) := by
  rw [stepd t, wd_zero (t + 4) 1 (by unfold F; omega),
    wd_pe (t + 4) 3 (2 * t + 5) (by unfold F; omega) (by omega)]
  ring

lemma stepd1 (t : ℕ) (hp : t % 2 = 1) :
    a (t + 4) = 2 ^ 4 * a t + (2 : ℤ) ^ (2 * t + 8) + (2 : ℤ) ^ (2 * t + 7) + (2 : ℤ) ^ (2 * t + 6) := by
  rw [stepd t, wd_pe (t + 4) 1 (2 * t + 7) (by unfold F; omega) (by omega),
    wd_zero (t + 4) 3 (by unfold F; omega)]
  ring

lemma rec6 (m : ℕ) : a (m + 6) = 16 * a (m + 4) + 16 * a (m + 2) - 256 * a m := by
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hp | hp
  · have s0 := stepd0 m hp
    have s2 := stepd0 (m + 2) (by omega)
    linear_combination (-16) * s0 + (1) * s2
  · have s0 := stepd1 m hp
    have s2 := stepd1 (m + 2) (by omega)
    linear_combination (-16) * s0 + (1) * s2

lemma ad0 : a 0 = 1 := by
  rw [a_wd]
  simp only [Finset.sum_range_succ]
  rw [wd_pe 0 0 0 (by unfold F; omega) (by omega)]
  norm_num

lemma ad1 : a 1 = 6 := by
  rw [a_wd]
  norm_num [wd, cell_iff, F, Finset.sum_range_succ]

lemma ad2 : a 2 = 20 := by
  rw [a_wd]
  norm_num [wd, cell_iff, F, Finset.sum_range_succ]

lemma ad3 : a 3 = 120 := by
  rw [a_wd]
  norm_num [wd, cell_iff, F, Finset.sum_range_succ]

lemma ad4 : a 4 = 368 := by
  rw [a_wd]
  norm_num [wd, cell_iff, F, Finset.sum_range_succ]

lemma ad5 : a 5 = 1888 := by
  rw [a_wd]
  norm_num [wd, cell_iff, F, Finset.sum_range_succ]

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end CAOEISA267855Aux

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a267855 CAOEISA267855Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a267855.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    rcases Nat.lt_or_ge n 6 with h | h
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [show m + 6 - 2 = m + 4 from by omega, show m + 6 - 4 = m + 2 from by omega, show m + 6 - 6 = m from by omega]
      exact_mod_cast rec6 m
  · have hD : (((1 - 2 * PowerSeries.X) * (1 + 2 * PowerSeries.X) * (1 - 4 * PowerSeries.X) * (1 + 4 * PowerSeries.X) * (1 + 4 * PowerSeries.X ^ 2)) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-16) * PowerSeries.X ^ 2 + PowerSeries.C (-16) * PowerSeries.X ^ 4 + PowerSeries.C 256 * PowerSeries.X ^ 6 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : ((1 + 6 * PowerSeries.X + 4 * PowerSeries.X ^ 2 + 24 * PowerSeries.X ^ 3 + 32 * PowerSeries.X ^ 4 - 128 * PowerSeries.X ^ 5) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 6 * PowerSeries.X ^ 1 + PowerSeries.C 4 * PowerSeries.X ^ 2 + PowerSeries.C 24 * PowerSeries.X ^ 3 + PowerSeries.C 32 * PowerSeries.X ^ 4 + PowerSeries.C (-128) * PowerSeries.X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> norm_num [ad0, ad1, ad2, ad3, ad4, ad5]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [if_pos (show 0 ≤ m + 6 from by omega), if_pos (show 2 ≤ m + 6 from by omega), if_pos (show 4 ≤ m + 6 from by omega), if_pos (show 6 ≤ m + 6 from by omega)]
      rw [if_neg (show ¬ (m + 6 = 0) from by omega), if_neg (show ¬ (m + 6 = 1) from by omega), if_neg (show ¬ (m + 6 = 2) from by omega), if_neg (show ¬ (m + 6 = 3) from by omega), if_neg (show ¬ (m + 6 = 4) from by omega), if_neg (show ¬ (m + 6 = 5) from by omega)]
      rw [show m + 6 - 6 = m from by omega, show m + 6 - 4 = m + 2 from by omega, show m + 6 - 2 = m + 4 from by omega, show m + 6 - 0 = m + 6 from by omega]
      norm_num [rec6 m]
      ring

import OMAStatements.S_oeis_a257843
import Mathlib

-- Problem: 89 is a term of OEIS A257843
-- Upstream: statements/oeis-a257843.lean (declaration OMA.S_oeis_a257843.main)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
-- Clearing denominators, 4xyz = 89(yz + xz + xy) forces 23 <= x <= 66, 4xy < 89y + 178x and
-- z = 89xy / (4xy - 89x - 89y). A Boolean search over these (x, y) (checked by the kernel with
-- `decide +kernel`) shows every solution is lexicographically at least (23, 690, 61410) and has
-- z <= 108936; both triples are solutions and they differ.

namespace OMA.P257843

open OMA.S_oeis_a257843

/-- The property to verify on every solution. -/
def good (x y z : ℕ) : Bool :=
  (23 < x || (x == 23 && (690 < y || (y == 690 && 61410 ≤ z)))) && z ≤ 108936

/-- Runs over every `x ∈ [23, 66]`, `y ∈ (x, 178x/(4x-89)]` and the forced `z`. -/
def check : Bool :=
  (List.range' 23 44).all fun x =>
    (List.range' (x + 1) (178 * x / (4 * x - 89) - x)).all fun y =>
      !(decide (89 * x + 89 * y < 4 * x * y) &&
          (89 * x * y) % (4 * x * y - 89 * x - 89 * y) == 0 &&
          decide (y < (89 * x * y) / (4 * x * y - 89 * x - 89 * y))) ||
        good x y ((89 * x * y) / (4 * x * y - 89 * x - 89 * y))

lemma check_true : check = true := by decide +kernel

lemma sol_nat {a b c : ℕ} (h : Sol 89 a b c) :
    0 < a ∧ a < b ∧ b < c ∧ 4 * a * b * c = 89 * (b * c + a * c + a * b) := by
  obtain ⟨ha, hab, hbc, h⟩ := h
  refine ⟨ha, hab, hbc, ?_⟩
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hc' : (c : ℚ) ≠ 0 := by positivity
  field_simp at h
  exact_mod_cast (by linear_combination h : (4 : ℚ) * a * b * c = 89 * (b * c + a * c + a * b))

lemma good_of_sol {a b c : ℕ} (h : Sol 89 a b c) : good a b c = true := by
  obtain ⟨ha, hab, hbc, E⟩ := sol_nat h
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have a_lo : 23 ≤ a := by
    have : 89 * (b * c) < 4 * a * (b * c) := by nlinarith [mul_pos hb hc, mul_pos ha hc, mul_pos ha hb]
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have a_hi : a ≤ 66 := by
    have : 4 * a * (b * c) < 267 * (b * c) := by
      nlinarith [mul_lt_mul_of_pos_right hab hc, mul_lt_mul_of_pos_left hbc ha, mul_pos hb hc]
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  have hy : 4 * a * b < 89 * b + 178 * a := by
    have : 4 * a * b * c < (89 * b + 178 * a) * c := by
      nlinarith [mul_lt_mul_of_pos_left hbc (show 0 < 89 * a by omega)]
    exact Nat.lt_of_mul_lt_mul_right this
  have hg : 89 * a + 89 * b < 4 * a * b := by
    have : (89 * a + 89 * b) * c < 4 * a * b * c := by nlinarith [mul_pos ha hb]
    exact Nat.lt_of_mul_lt_mul_right this
  set D := 4 * a * b - 89 * a - 89 * b with hD
  have hDpos : 0 < D := by omega
  have hcD : 89 * a * b = c * D := by
    rw [hD, Nat.mul_sub, Nat.mul_sub]
    have : c * (4 * a * b) = 89 * a * b + c * (89 * a) + c * (89 * b) := by nlinarith
    omega
  have hz : 89 * a * b / D = c := by rw [hcD, Nat.mul_div_cancel _ hDpos]
  have hmod : 89 * a * b % D = 0 := by rw [hcD]; simp
  have hb_hi : b ≤ 178 * a / (4 * a - 89) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_sub]
    have : b * (4 * a) = 4 * a * b := by ring
    omega
  have hc0 := check_true
  simp only [check, List.all_eq_true, List.mem_range'_1] at hc0
  have := hc0 a (by omega) b (by omega)
  rw [hz] at this
  have hmod' : 89 * a * b % (4 * a * b - 89 * a - 89 * b) = 0 := hmod
  simpa [hg, hmod', hbc] using this

end OMA.P257843

open OMA.S_oeis_a257843 OMA.P257843 in
theorem OMA.solution : type_of% @OMA.S_oeis_a257843.main := by
  have s1 : Sol 89 23 690 61410 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have s2 : Sol 89 24 306 108936 := ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have lex : ∀ a b c, Sol 89 a b c → LexLE 23 690 61410 a b c := fun a b c h => by
    have := good_of_sol h
    simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    unfold LexLE
    omega
  have zb : ∀ a b c, Sol 89 a b c → c ≤ 108936 := fun a b c h => by
    have := good_of_sol h
    simp only [good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    omega
  exact ⟨⟨s1, lex⟩, ⟨s2, zb⟩, 23, 690, 61410, 24, 306, 108936, ⟨s1, lex⟩, ⟨s2, zb⟩, by decide⟩

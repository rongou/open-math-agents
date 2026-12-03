import OMAStatements.S_oeis_a116184
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a116184

open OMA.S_oeis_a116184

private abbrev M := 37 ^ 3

private def powMod (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => (a * powMod a e) % M

private def uArr : List ℕ :=
  [0, 1, 25327, 33769, 37990, 30392, 42211, 43417, 18995, 45025, 15196, 27629,
   46432, 19482, 47035, 27015, 34824, 14898, 47839, 2666, 7598, 48241, 39141, 28630,
   23216, 16209, 9741, 48777, 48844, 5240, 38834, 1634, 17412, 26094, 7449, 18814, 49246]

private def uVal (j : ℕ) : ℕ := uArr.getD j 0
private def dVal (j : ℕ) : ℕ := (powMod (uVal j) 36 + M - 1) % M

private lemma powMod_zmod (a e : ℕ) : (powMod a e : ZMod M) = (a : ZMod M) ^ e := by
  induction e with
  | zero => simp [powMod]
  | succ e ih => simp only [powMod, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ']

private lemma sum_u_pow_zero (k : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) 36, (uVal j : ZMod M) ^ (3 + 36 * k) = 0 := by
  have hpow : ∀ x : ZMod M, x ^ 3 = 0 → ∀ m : ℕ, (1 + x) ^ m = 1 + m * x + (m.choose 2 : ZMod M) * x ^ 2 := by
    intro x hx m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ih, show (m + 1).choose 2 = m.choose 2 + m by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]]
      push_cast
      calc (1 + x) * (1 + m * x + m.choose 2 * x ^ 2)
          = 1 + (m + 1) * x + (m.choose 2 + m) * x ^ 2 + m.choose 2 * x ^ 3 := by ring
        _ = _ := by rw [hx]; ring
  have hu36m : ∀ j ∈ Finset.Icc (1 : ℕ) 36, powMod (uVal j) 36 = (1 + dVal j) % M := by decide
  have hd3m : ∀ j ∈ Finset.Icc (1 : ℕ) 36, (dVal j ^ 3) % M = 0 := by decide
  have hc0m : (∑ j ∈ Finset.Icc (1 : ℕ) 36, (uVal j ^ 3) % M) % M = 0 := by decide
  have hc1m : (∑ j ∈ Finset.Icc (1 : ℕ) 36, ((uVal j ^ 3) % M * dVal j) % M) % M = 0 := by decide
  have hc2m : (∑ j ∈ Finset.Icc (1 : ℕ) 36, (((uVal j ^ 3) % M * dVal j) % M * dVal j) % M) % M = 0 := by decide
  have hc0 : ∑ j ∈ Finset.Icc (1 : ℕ) 36, (uVal j : ZMod M) ^ 3 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ M).mpr (Nat.dvd_of_mod_eq_zero hc0m)
    simp only [Nat.cast_sum, ZMod.natCast_mod, Nat.cast_pow] at h; exact h
  have hc1 : ∑ j ∈ Finset.Icc (1 : ℕ) 36, (uVal j : ZMod M) ^ 3 * dVal j = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ M).mpr (Nat.dvd_of_mod_eq_zero hc1m)
    simp only [Nat.cast_sum, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] at h; exact h
  have hc2 : ∑ j ∈ Finset.Icc (1 : ℕ) 36, (uVal j : ZMod M) ^ 3 * (dVal j : ZMod M) ^ 2 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff _ M).mpr (Nat.dvd_of_mod_eq_zero hc2m)
    simp only [Nat.cast_sum, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow] at h
    convert h using 2 with j; ring
  have hterm : ∀ j ∈ Finset.Icc (1 : ℕ) 36,
      (uVal j : ZMod M) ^ (3 + 36 * k) =
        (uVal j : ZMod M) ^ 3 + k * ((uVal j : ZMod M) ^ 3 * dVal j) +
        (k.choose 2 : ZMod M) * ((uVal j : ZMod M) ^ 3 * (dVal j : ZMod M) ^ 2) := fun j hj => by
    have hd3 : (dVal j : ZMod M) ^ 3 = 0 := by
      have h := (ZMod.natCast_eq_zero_iff _ M).mpr (Nat.dvd_of_mod_eq_zero (hd3m j hj))
      simp only [Nat.cast_pow] at h; exact h
    have hu36 : (uVal j : ZMod M) ^ 36 = 1 + dVal j := by
      rw [← powMod_zmod, hu36m j hj, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [pow_add, pow_mul, hu36, hpow _ hd3 k]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hc0, hc1, hc2]
  ring

theorem main_proof (k : ℕ) : ((37 ^ 3 : ℕ) : ℤ) ∣ (H36 (3 + 36 * k)).num := by
  set n := 3 + 36 * k
  set S : ℕ := ∑ j ∈ Finset.Icc (1 : ℕ) 36, (Nat.factorial 36 / j) ^ n
  set D : ℕ := (Nat.factorial 36) ^ n
  have hinv : ∀ j ∈ Finset.Icc (1 : ℕ) 36, (j * uVal j) % M = 1 := by decide
  have hS_dvd : M ∣ S := (ZMod.natCast_eq_zero_iff S M).mp (by
    simp only [S, Nat.cast_sum, Nat.cast_pow]
    have hterm : ∀ j ∈ Finset.Icc (1 : ℕ) 36,
        ((Nat.factorial 36 / j : ℕ) : ZMod M) ^ n =
          ((Nat.factorial 36 : ℕ) : ZMod M) ^ n * (uVal j : ZMod M) ^ n := fun j hj => by
      rw [← mul_pow]; congr 1
      have hmul : ((Nat.factorial 36 / j : ℕ) : ZMod M) * j = (Nat.factorial 36 : ℕ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.dvd_factorial (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2)]
      have hi : (j : ZMod M) * uVal j = 1 := by
        rw [← Nat.cast_mul, ← ZMod.natCast_mod, hinv j hj, Nat.cast_one]
      calc ((Nat.factorial 36 / j : ℕ) : ZMod M)
          = ((Nat.factorial 36 / j : ℕ) : ZMod M) * ((j : ZMod M) * uVal j) := by rw [hi, mul_one]
        _ = (((Nat.factorial 36 / j : ℕ) : ZMod M) * j) * uVal j := by ring
        _ = _ := by rw [hmul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_u_pow_zero k, mul_zero])
  have hq : H36 n = (S : ℚ) / D := by
    unfold H36; dsimp only [S, D]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd := Nat.dvd_factorial (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hf0 : ((Nat.factorial 36 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 36)
    have hdiv : ((Nat.factorial 36 / j : ℕ) : ℚ) = ((Nat.factorial 36 : ℕ) : ℚ) / j :=
      (eq_div_iff hj0).mpr (by exact_mod_cast Nat.div_mul_cancel hjd)
    rw [hdiv, div_pow, div_div, mul_comm ((j : ℚ) ^ n), ← div_div, div_self (pow_ne_zero n hf0), one_div]
  have hnum : ((H36 n).num : ℚ) / (H36 n).den = (S : ℚ) / D := by rw [Rat.num_div_den, hq]
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (Nat.factorial_ne_zero 36))
  have hden0 : ((H36 n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H36 n).den_nz
  have hcross : (H36 n).num * (D : ℤ) = (S : ℤ) * (H36 n).den := by
    exact_mod_cast (by field_simp at hnum; linarith : ((H36 n).num : ℚ) * D = S * (H36 n).den)
  have hcop : Nat.Coprime M (Nat.factorial 36) := by
    have hgen : ∀ m ≤ 36, Nat.Coprime 37 m.factorial := fun m => by
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm; rw [Nat.factorial_succ]
        exact ((by decide : Nat.Prime 37).coprime_iff_not_dvd.mpr fun hd => by
          have := Nat.le_of_dvd (by omega) hd; omega).mul_right (ih (by omega))
    exact (hgen 36 le_rfl).pow_left 3
  exact (hcop.pow_right n).isCoprime.dvd_of_dvd_mul_right (by rw [hcross]; exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hS_dvd) _)

end OMA.P_oeis_a116184

theorem OMA.solution : type_of% @OMA.S_oeis_a116184.main := OMA.P_oeis_a116184.main_proof

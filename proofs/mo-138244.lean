import OMAStatements.S_mo_138244
import Mathlib
-- Credit: @pankajarm

namespace OMA.X169W2B

open OMA.S_mo_138244

def mk (a b c d e f g h i : ℝ) : Fin 3 → Fin 3 → ℝ := ![![a, b, c], ![d, e, f], ![g, h, i]]

theorem mk_congr {a b c d e f g h i a' b' c' d' e' f' g' h' i' : ℝ} (h1 : a = a') (h2 : b = b')
    (h3 : c = c') (h4 : d = d') (h5 : e = e') (h6 : f = f') (h7 : g = g') (h8 : h = h')
    (h9 : i = i') : mk a b c d e f g h i = mk a' b' c' d' e' f' g' h' i' := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

theorem mul_mk (a b c d e f g h i a' b' c' d' e' f' g' h' i' : ℝ) :
    mat3Mul (mk a b c d e f g h i) (mk a' b' c' d' e' f' g' h' i') =
      mk (a * a' + b * d' + c * g') (a * b' + b * e' + c * h') (a * c' + b * f' + c * i')
        (d * a' + e * d' + f * g') (d * b' + e * e' + f * h') (d * c' + e * f' + f * i')
        (g * a' + h * d' + i * g') (g * b' + h * e' + i * h') (g * c' + h * f' + i * i') := by
  funext r t; fin_cases r <;> fin_cases t <;> rfl

theorem id_eq : mat3Id = mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  funext r t; fin_cases r <;> fin_cases t <;> rfl

theorem iso_mk (a b c d e f g h i : ℝ) (u v : Fin 3 → ℝ)
    (h00 : a * a + d * d - g * g = 1) (h11 : b * b + e * e - h * h = 1)
    (h22 : c * c + f * f - i * i = -1) (h01 : a * b + d * e - g * h = 0)
    (h02 : a * c + d * f - g * i = 0) (h12 : b * c + e * f - h * i = 0) :
    minkInner (mat3Vec (mk a b c d e f g h i) u) (mat3Vec (mk a b c d e f g h i) v) =
      minkInner u v := by
  show (a * u 0 + b * u 1 + c * u 2) * (a * v 0 + b * v 1 + c * v 2) +
    (d * u 0 + e * u 1 + f * u 2) * (d * v 0 + e * v 1 + f * v 2) -
    (g * u 0 + h * u 1 + i * u 2) * (g * v 0 + h * v 1 + i * v 2) =
    u 0 * v 0 + u 1 * v 1 - u 2 * v 2
  linear_combination (u 0 * v 0) * h00 + (u 1 * v 1) * h11 + (u 2 * v 2) * h22 +
    (u 0 * v 1 + u 1 * v 0) * h01 + (u 0 * v 2 + u 2 * v 0) * h02 + (u 1 * v 2 + u 2 * v 1) * h12

theorem bolzaT_eq (q s : ℝ) : bolzaT q s = mk (4*q + 5) (0) (s*(2*q + 2)) (0) (1) (0) (s*(2*q + 2)) (0) (4*q + 5) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [bolzaT, mk] <;> ring
theorem bolzaTInv_eq (q s : ℝ) : bolzaTInv q s = mk (4*q + 5) (0) (-s*(2*q + 2)) (0) (1) (0) (-s*(2*q + 2)) (0) (4*q + 5) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [bolzaTInv, mk] <;> ring
theorem rot45_eq (q : ℝ) : rot45 q = mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [rot45, mk] <;> ring
theorem rot45Inv_eq (q : ℝ) : rot45Inv q = mk (q/2) (q/2) (0) (-q/2) (q/2) (0) (0) (0) (1) := by
  funext i j; fin_cases i <;> fin_cases j <;> simp [rot45Inv, mk] <;> ring
theorem st0 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (s*(2*q + 2)) (0) (1) (0) (s*(2*q + 2)) (0) (4*q + 5))
      (mk (q/2) (q/2) (0) (-q/2) (q/2) (0) (0) (0) (1)) =
      mk (5*q/2 + 4) (5*q/2 + 4) (2*q*s + 2*s) (-q/2) (q/2) (0) (q*s + 2*s) (q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (2) * hq + (0) * hs
  · linear_combination (2) * hq + (0) * hs
  · ring
  · ring
  · ring
  · ring
  · linear_combination (s) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring

theorem st1 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (5*q/2 + 4) (5*q/2 + 4) (2*q*s + 2*s) (-q/2) (q/2) (0) (q*s + 2*s) (q*s + 2*s) (4*q + 5)) =
      mk (2*q + 3) (2*q + 2) (q*s + 2*s) (2*q + 2) (2*q + 3) (q*s + 2*s) (q*s + 2*s) (q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (1) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · linear_combination (1) * hq + (0) * hs
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st2 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (q/2) (0) (-q/2) (q/2) (0) (0) (0) (1))
      (mk (q/2) (q/2) (0) (-q/2) (q/2) (0) (0) (0) (1)) =
      mk (0) (1) (0) (-1) (0) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · linear_combination (1/2) * hq + (0) * hs
  · ring
  · linear_combination (-1/2) * hq + (0) * hs
  · ring
  · ring
  · ring
  · ring
  · ring

theorem st3 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (s*(2*q + 2)) (0) (1) (0) (s*(2*q + 2)) (0) (4*q + 5))
      (mk (0) (1) (0) (-1) (0) (0) (0) (0) (1)) =
      mk (0) (4*q + 5) (2*q*s + 2*s) (-1) (0) (0) (0) (2*q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

theorem st4 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (0) (4*q + 5) (2*q*s + 2*s) (-1) (0) (0) (0) (2*q*s + 2*s) (4*q + 5)) =
      mk (q/2) (5*q/2 + 4) (q*s + 2*s) (-q/2) (5*q/2 + 4) (q*s + 2*s) (0) (2*q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · linear_combination (2) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring
  · linear_combination (2) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st5 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (q/2) (5*q/2 + 4) (q*s + 2*s) (-q/2) (5*q/2 + 4) (q*s + 2*s) (0) (2*q*s + 2*s) (4*q + 5)) =
      mk (1) (0) (0) (0) (4*q + 5) (2*q*s + 2*s) (0) (2*q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (1/2) * hq + (0) * hs
  · ring
  · ring
  · ring
  · linear_combination (5/2) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st6 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (q/2) (0) (-q/2) (q/2) (0) (0) (0) (1))
      (mk (0) (1) (0) (-1) (0) (0) (0) (0) (1)) =
      mk (-q/2) (q/2) (0) (-q/2) (-q/2) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

theorem st7 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (s*(2*q + 2)) (0) (1) (0) (s*(2*q + 2)) (0) (4*q + 5))
      (mk (-q/2) (q/2) (0) (-q/2) (-q/2) (0) (0) (0) (1)) =
      mk (-5*q/2 - 4) (5*q/2 + 4) (2*q*s + 2*s) (-q/2) (-q/2) (0) (-q*s - 2*s) (q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-2) * hq + (0) * hs
  · linear_combination (2) * hq + (0) * hs
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-s) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring

theorem st8 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (-5*q/2 - 4) (5*q/2 + 4) (2*q*s + 2*s) (-q/2) (-q/2) (0) (-q*s - 2*s) (q*s + 2*s) (4*q + 5)) =
      mk (-2*q - 2) (2*q + 3) (q*s + 2*s) (-2*q - 3) (2*q + 2) (q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-1) * hq + (0) * hs
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · linear_combination (-3/2) * hq + (0) * hs
  · linear_combination (1) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st9 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (-2*q - 2) (2*q + 3) (q*s + 2*s) (-2*q - 3) (2*q + 2) (q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5)) =
      mk (q/2) (q/2) (0) (-5*q/2 - 4) (5*q/2 + 4) (2*q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · linear_combination (-2) * hq + (0) * hs
  · linear_combination (2) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st10 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (q/2) (q/2) (0) (-5*q/2 - 4) (5*q/2 + 4) (2*q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5)) =
      mk (2*q + 3) (-2*q - 2) (-q*s - 2*s) (-2*q - 2) (2*q + 3) (q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (-1) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · linear_combination (-1) * hq + (0) * hs
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st11 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (-s*(2*q + 2)) (0) (1) (0) (-s*(2*q + 2)) (0) (4*q + 5))
      (mk (q/2) (q/2) (0) (-q/2) (q/2) (0) (0) (0) (1)) =
      mk (5*q/2 + 4) (5*q/2 + 4) (-2*q*s - 2*s) (-q/2) (q/2) (0) (-q*s - 2*s) (-q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (2) * hq + (0) * hs
  · linear_combination (2) * hq + (0) * hs
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-s) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring

theorem st12 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (5*q/2 + 4) (5*q/2 + 4) (-2*q*s - 2*s) (-q/2) (q/2) (0) (-q*s - 2*s) (-q*s - 2*s) (4*q + 5)) =
      mk (2*q + 3) (2*q + 2) (-q*s - 2*s) (2*q + 2) (2*q + 3) (-q*s - 2*s) (-q*s - 2*s) (-q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (1) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · linear_combination (1) * hq + (0) * hs
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st13 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (-s*(2*q + 2)) (0) (1) (0) (-s*(2*q + 2)) (0) (4*q + 5))
      (mk (0) (1) (0) (-1) (0) (0) (0) (0) (1)) =
      mk (0) (4*q + 5) (-2*q*s - 2*s) (-1) (0) (0) (0) (-2*q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring

theorem st14 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (0) (4*q + 5) (-2*q*s - 2*s) (-1) (0) (0) (0) (-2*q*s - 2*s) (4*q + 5)) =
      mk (q/2) (5*q/2 + 4) (-q*s - 2*s) (-q/2) (5*q/2 + 4) (-q*s - 2*s) (0) (-2*q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · linear_combination (2) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring
  · linear_combination (2) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st15 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (q/2) (5*q/2 + 4) (-q*s - 2*s) (-q/2) (5*q/2 + 4) (-q*s - 2*s) (0) (-2*q*s - 2*s) (4*q + 5)) =
      mk (1) (0) (0) (0) (4*q + 5) (-2*q*s - 2*s) (0) (-2*q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (1/2) * hq + (0) * hs
  · ring
  · ring
  · ring
  · linear_combination (5/2) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st16 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (-s*(2*q + 2)) (0) (1) (0) (-s*(2*q + 2)) (0) (4*q + 5))
      (mk (-q/2) (q/2) (0) (-q/2) (-q/2) (0) (0) (0) (1)) =
      mk (-5*q/2 - 4) (5*q/2 + 4) (-2*q*s - 2*s) (-q/2) (-q/2) (0) (q*s + 2*s) (-q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-2) * hq + (0) * hs
  · linear_combination (2) * hq + (0) * hs
  · ring
  · ring
  · ring
  · ring
  · linear_combination (s) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring

theorem st17 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (-5*q/2 - 4) (5*q/2 + 4) (-2*q*s - 2*s) (-q/2) (-q/2) (0) (q*s + 2*s) (-q*s - 2*s) (4*q + 5)) =
      mk (-2*q - 2) (2*q + 3) (-q*s - 2*s) (-2*q - 3) (2*q + 2) (-q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-1) * hq + (0) * hs
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · linear_combination (-3/2) * hq + (0) * hs
  · linear_combination (1) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st18 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (-2*q - 2) (2*q + 3) (-q*s - 2*s) (-2*q - 3) (2*q + 2) (-q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5)) =
      mk (q/2) (q/2) (0) (-5*q/2 - 4) (5*q/2 + 4) (-2*q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · linear_combination (-2) * hq + (0) * hs
  · linear_combination (2) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st19 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (q/2) (-q/2) (0) (q/2) (q/2) (0) (0) (0) (1))
      (mk (q/2) (q/2) (0) (-5*q/2 - 4) (5*q/2 + 4) (-2*q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5)) =
      mk (2*q + 3) (-2*q - 2) (q*s + 2*s) (-2*q - 2) (2*q + 3) (-q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (-1) * hq + (0) * hs
  · linear_combination (s) * hq + (0) * hs
  · linear_combination (-1) * hq + (0) * hs
  · linear_combination (3/2) * hq + (0) * hs
  · linear_combination (-s) * hq + (0) * hs
  · ring
  · ring
  · ring

theorem st20 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (s*(2*q + 2)) (0) (1) (0) (s*(2*q + 2)) (0) (4*q + 5))
      (mk (4*q + 5) (0) (-s*(2*q + 2)) (0) (1) (0) (-s*(2*q + 2)) (0) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs

theorem st21 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (-s*(2*q + 2)) (0) (1) (0) (-s*(2*q + 2)) (0) (4*q + 5))
      (mk (4*q + 5) (0) (s*(2*q + 2)) (0) (1) (0) (s*(2*q + 2)) (0) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs

theorem st22 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (2*q + 3) (2*q + 2) (q*s + 2*s) (2*q + 2) (2*q + 3) (q*s + 2*s) (q*s + 2*s) (q*s + 2*s) (4*q + 5))
      (mk (2*q + 3) (2*q + 2) (-q*s - 2*s) (2*q + 2) (2*q + 3) (-q*s - 2*s) (-q*s - 2*s) (-q*s - 2*s) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · ring
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · ring
  · ring
  · ring
  · linear_combination (-2*s^2) * hq + (-8*q - 12) * hs

theorem st23 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (2*q + 3) (2*q + 2) (-q*s - 2*s) (2*q + 2) (2*q + 3) (-q*s - 2*s) (-q*s - 2*s) (-q*s - 2*s) (4*q + 5))
      (mk (2*q + 3) (2*q + 2) (q*s + 2*s) (2*q + 2) (2*q + 3) (q*s + 2*s) (q*s + 2*s) (q*s + 2*s) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · ring
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · ring
  · ring
  · ring
  · linear_combination (-2*s^2) * hq + (-8*q - 12) * hs

theorem st24 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (1) (0) (0) (0) (4*q + 5) (2*q*s + 2*s) (0) (2*q*s + 2*s) (4*q + 5))
      (mk (1) (0) (0) (0) (4*q + 5) (-2*q*s - 2*s) (0) (-2*q*s - 2*s) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs
  · ring
  · ring
  · ring
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs

theorem st25 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (1) (0) (0) (0) (4*q + 5) (-2*q*s - 2*s) (0) (-2*q*s - 2*s) (4*q + 5))
      (mk (1) (0) (0) (0) (4*q + 5) (2*q*s + 2*s) (0) (2*q*s + 2*s) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs
  · ring
  · ring
  · ring
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs

theorem st26 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (2*q + 3) (-2*q - 2) (-q*s - 2*s) (-2*q - 2) (2*q + 3) (q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5))
      (mk (2*q + 3) (-2*q - 2) (q*s + 2*s) (-2*q - 2) (2*q + 3) (-q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · linear_combination (s^2) * hq + (4*q + 6) * hs
  · ring
  · linear_combination (s^2) * hq + (4*q + 6) * hs
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · ring
  · ring
  · ring
  · linear_combination (-2*s^2) * hq + (-8*q - 12) * hs

theorem st27 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (2*q + 3) (-2*q - 2) (q*s + 2*s) (-2*q - 2) (2*q + 3) (-q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5))
      (mk (2*q + 3) (-2*q - 2) (-q*s - 2*s) (-2*q - 2) (2*q + 3) (q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · linear_combination (s^2) * hq + (4*q + 6) * hs
  · ring
  · linear_combination (s^2) * hq + (4*q + 6) * hs
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · ring
  · ring
  · ring
  · linear_combination (-2*s^2) * hq + (-8*q - 12) * hs

theorem st28 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (1) (0) (0) (0) (4*q + 5) (-2*q*s - 2*s) (0) (-2*q*s - 2*s) (4*q + 5))
      (mk (2*q + 3) (-2*q - 2) (-q*s - 2*s) (-2*q - 2) (2*q + 3) (q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5)) =
      mk (2*q + 3) (-2*q - 2) (-q*s - 2*s) (10*q + 14) (-6*q - 9) (-5*q*s - 8*s) (-5*q*s - 6*s) (3*q*s + 4*s) (12*q + 17) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · linear_combination (2*s^2 + 4) * hq + (6*q + 8) * hs
  · linear_combination (-2*s^2 - 4) * hq + (-6*q - 8) * hs
  · linear_combination (-4*s) * hq + (0) * hs
  · ring
  · ring
  · linear_combination (4 - 2*s^2) * hq + (-6*q - 8) * hs

theorem st29 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (2*q + 3) (2*q + 2) (q*s + 2*s) (2*q + 2) (2*q + 3) (q*s + 2*s) (q*s + 2*s) (q*s + 2*s) (4*q + 5))
      (mk (2*q + 3) (-2*q - 2) (-q*s - 2*s) (10*q + 14) (-6*q - 9) (-5*q*s - 8*s) (-5*q*s - 6*s) (3*q*s + 4*s) (12*q + 17)) =
      mk (-16*q - 23) (8*q + 12) (8*q*s + 12*s) (-8*q - 12) (4*q + 5) (4*q*s + 6*s) (-8*q*s - 12*s) (4*q*s + 6*s) (20*q + 29) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-5*s^2 - 8) * hq + (-16*q - 22) * hs
  · linear_combination (3*s^2 + 4) * hq + (10*q + 14) * hs
  · ring
  · linear_combination (-5*s^2 - 8) * hq + (-16*q - 22) * hs
  · linear_combination (3*s^2 + 4) * hq + (10*q + 14) * hs
  · ring
  · linear_combination (-8*s) * hq + (0) * hs
  · linear_combination (4*s) * hq + (0) * hs
  · linear_combination (4 - 6*s^2) * hq + (-22*q - 32) * hs

theorem st30 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (-s*(2*q + 2)) (0) (1) (0) (-s*(2*q + 2)) (0) (4*q + 5))
      (mk (-16*q - 23) (8*q + 12) (8*q*s + 12*s) (-8*q - 12) (4*q + 5) (4*q*s + 6*s) (-8*q*s - 12*s) (4*q*s + 6*s) (20*q + 29)) =
      mk (20*q + 29) (-8*q - 12) (-10*q*s - 14*s) (-8*q - 12) (4*q + 5) (4*q*s + 6*s) (-10*q*s - 14*s) (4*q*s + 6*s) (24*q + 33) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (16*s^2 + 16) * hq + (40*q + 56) * hs
  · linear_combination (-8*s^2 - 8) * hq + (-20*q - 28) * hs
  · linear_combination (-8*s) * hq + (0) * hs
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-16*s^2) * hq + (-40*q - 56) * hs

theorem st31 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (2*q + 3) (-2*q - 2) (q*s + 2*s) (-2*q - 2) (2*q + 3) (-q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5))
      (mk (20*q + 29) (-8*q - 12) (-10*q*s - 14*s) (-8*q - 12) (4*q + 5) (4*q*s + 6*s) (-10*q*s - 14*s) (4*q*s + 6*s) (24*q + 33)) =
      mk (-6*q - 9) (2*q + 2) (3*q*s + 4*s) (18*q + 26) (-6*q - 9) (-9*q*s - 12*s) (-9*q*s - 12*s) (3*q*s + 4*s) (20*q + 29) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-10*s^2 - 12) * hq + (-34*q - 48) * hs
  · linear_combination (4*s^2 + 4) * hq + (14*q + 20) * hs
  · linear_combination (-4*s) * hq + (0) * hs
  · linear_combination (10*s^2 + 12) * hq + (34*q + 48) * hs
  · linear_combination (-4*s^2 - 4) * hq + (-14*q - 20) * hs
  · linear_combination (4*s) * hq + (0) * hs
  · linear_combination (-12*s) * hq + (0) * hs
  · linear_combination (4*s) * hq + (0) * hs
  · linear_combination (-14*s^2) * hq + (-48*q - 68) * hs

theorem st32 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (1) (0) (0) (0) (4*q + 5) (2*q*s + 2*s) (0) (2*q*s + 2*s) (4*q + 5))
      (mk (-6*q - 9) (2*q + 2) (3*q*s + 4*s) (18*q + 26) (-6*q - 9) (-9*q*s - 12*s) (-9*q*s - 12*s) (3*q*s + 4*s) (20*q + 29)) =
      mk (-6*q - 9) (2*q + 2) (3*q*s + 4*s) (-10*q - 14) (2*q + 3) (5*q*s + 6*s) (-5*q*s - 8*s) (q*s + 2*s) (12*q + 17) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ring
  · ring
  · ring
  · linear_combination (-18*s^2 - 12) * hq + (-42*q - 60) * hs
  · linear_combination (6*s^2 + 4) * hq + (14*q + 20) * hs
  · linear_combination (4*s) * hq + (0) * hs
  · ring
  · ring
  · linear_combination (-18*s^2 - 4) * hq + (-42*q - 60) * hs

theorem st33 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (2*q + 3) (2*q + 2) (-q*s - 2*s) (2*q + 2) (2*q + 3) (-q*s - 2*s) (-q*s - 2*s) (-q*s - 2*s) (4*q + 5))
      (mk (-6*q - 9) (2*q + 2) (3*q*s + 4*s) (-10*q - 14) (2*q + 3) (5*q*s + 6*s) (-5*q*s - 8*s) (q*s + 2*s) (12*q + 17)) =
      mk (4*q + 5) (0) (-2*q*s - 2*s) (0) (1) (0) (-2*q*s - 2*s) (0) (4*q + 5) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (5*s^2 + 4) * hq + (18*q + 26) * hs
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · linear_combination (4*s) * hq + (0) * hs
  · linear_combination (5*s^2 + 4) * hq + (18*q + 26) * hs
  · linear_combination (-s^2) * hq + (-4*q - 6) * hs
  · linear_combination (4*s) * hq + (0) * hs
  · linear_combination (-4*s) * hq + (0) * hs
  · ring
  · linear_combination (-8*s^2 - 4) * hq + (-26*q - 36) * hs

theorem st34 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (mk (4*q + 5) (0) (s*(2*q + 2)) (0) (1) (0) (s*(2*q + 2)) (0) (4*q + 5))
      (mk (4*q + 5) (0) (-2*q*s - 2*s) (0) (1) (0) (-2*q*s - 2*s) (0) (4*q + 5)) =
      mk (1) (0) (0) (0) (1) (0) (0) (0) (1) := by
  rw [mul_mk]
  refine mk_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-4*s^2) * hq + (-8*q - 12) * hs

theorem g0_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    bolzaGen q s 0 = mk (4*q + 5) (0) (s*(2*q + 2)) (0) (1) (0) (s*(2*q + 2)) (0) (4*q + 5) := by
  show _ = _
  simp only [bolzaGen]
  simp only [rot45_eq q, bolzaT_eq q s, rot45Inv_eq q, bolzaTInv_eq q s]

theorem g1_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    bolzaGen q s 1 = mk (2*q + 3) (2*q + 2) (q*s + 2*s) (2*q + 2) (2*q + 3) (q*s + 2*s) (q*s + 2*s) (q*s + 2*s) (4*q + 5) := by
  show _ = _
  simp only [bolzaGen]
  simp only [rot45_eq q, bolzaT_eq q s, rot45Inv_eq q, bolzaTInv_eq q s, st0 q s hq hs, st1 q s hq hs]

theorem g2_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    bolzaGen q s 2 = mk (1) (0) (0) (0) (4*q + 5) (2*q*s + 2*s) (0) (2*q*s + 2*s) (4*q + 5) := by
  show _ = _
  simp only [bolzaGen]
  simp only [rot45_eq q, bolzaT_eq q s, rot45Inv_eq q, bolzaTInv_eq q s, st2 q s hq hs, st3 q s hq hs, st4 q s hq hs, st5 q s hq hs]

theorem g3_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    bolzaGen q s 3 = mk (2*q + 3) (-2*q - 2) (-q*s - 2*s) (-2*q - 2) (2*q + 3) (q*s + 2*s) (-q*s - 2*s) (q*s + 2*s) (4*q + 5) := by
  show _ = _
  simp only [bolzaGen]
  simp only [rot45_eq q, bolzaT_eq q s, rot45Inv_eq q, bolzaTInv_eq q s, st2 q s hq hs, st6 q s hq hs, st7 q s hq hs, st8 q s hq hs, st9 q s hq hs, st10 q s hq hs]

theorem h0_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    bolzaGenInv q s 0 = mk (4*q + 5) (0) (-s*(2*q + 2)) (0) (1) (0) (-s*(2*q + 2)) (0) (4*q + 5) := by
  show _ = _
  simp only [bolzaGenInv]
  simp only [rot45_eq q, bolzaT_eq q s, rot45Inv_eq q, bolzaTInv_eq q s]

theorem h1_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    bolzaGenInv q s 1 = mk (2*q + 3) (2*q + 2) (-q*s - 2*s) (2*q + 2) (2*q + 3) (-q*s - 2*s) (-q*s - 2*s) (-q*s - 2*s) (4*q + 5) := by
  show _ = _
  simp only [bolzaGenInv]
  simp only [rot45_eq q, bolzaT_eq q s, rot45Inv_eq q, bolzaTInv_eq q s, st11 q s hq hs, st12 q s hq hs]

theorem h2_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    bolzaGenInv q s 2 = mk (1) (0) (0) (0) (4*q + 5) (-2*q*s - 2*s) (0) (-2*q*s - 2*s) (4*q + 5) := by
  show _ = _
  simp only [bolzaGenInv]
  simp only [rot45_eq q, bolzaT_eq q s, rot45Inv_eq q, bolzaTInv_eq q s, st2 q s hq hs, st13 q s hq hs, st14 q s hq hs, st15 q s hq hs]

theorem h3_eq (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    bolzaGenInv q s 3 = mk (2*q + 3) (-2*q - 2) (q*s + 2*s) (-2*q - 2) (2*q + 3) (-q*s - 2*s) (q*s + 2*s) (-q*s - 2*s) (4*q + 5) := by
  show _ = _
  simp only [bolzaGenInv]
  simp only [rot45_eq q, bolzaT_eq q s, rot45Inv_eq q, bolzaTInv_eq q s, st2 q s hq hs, st6 q s hq hs, st16 q s hq hs, st17 q s hq hs, st18 q s hq hs, st19 q s hq hs]
theorem inv0 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaGen q s 0) (bolzaGenInv q s 0) = mat3Id ∧ mat3Mul (bolzaGenInv q s 0) (bolzaGen q s 0) = mat3Id := by
  rw [g0_eq q s hq hs, h0_eq q s hq hs, id_eq]
  exact ⟨st20 q s hq hs, st21 q s hq hs⟩

theorem inv1 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaGen q s 1) (bolzaGenInv q s 1) = mat3Id ∧ mat3Mul (bolzaGenInv q s 1) (bolzaGen q s 1) = mat3Id := by
  rw [g1_eq q s hq hs, h1_eq q s hq hs, id_eq]
  exact ⟨st22 q s hq hs, st23 q s hq hs⟩

theorem inv2 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaGen q s 2) (bolzaGenInv q s 2) = mat3Id ∧ mat3Mul (bolzaGenInv q s 2) (bolzaGen q s 2) = mat3Id := by
  rw [g2_eq q s hq hs, h2_eq q s hq hs, id_eq]
  exact ⟨st24 q s hq hs, st25 q s hq hs⟩

theorem inv3 (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaGen q s 3) (bolzaGenInv q s 3) = mat3Id ∧ mat3Mul (bolzaGenInv q s 3) (bolzaGen q s 3) = mat3Id := by
  rw [g3_eq q s hq hs, h3_eq q s hq hs, id_eq]
  exact ⟨st26 q s hq hs, st27 q s hq hs⟩
theorem relation (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) :
    mat3Mul (bolzaGen q s 0) (mat3Mul (bolzaGenInv q s 1) (mat3Mul (bolzaGen q s 2) (mat3Mul (bolzaGenInv q s 3)
      (mat3Mul (bolzaGenInv q s 0) (mat3Mul (bolzaGen q s 1) (mat3Mul (bolzaGenInv q s 2) (bolzaGen q s 3))))))) = mat3Id := by
  rw [g0_eq q s hq hs, g1_eq q s hq hs, g2_eq q s hq hs, g3_eq q s hq hs, h0_eq q s hq hs, h1_eq q s hq hs, h2_eq q s hq hs, h3_eq q s hq hs, id_eq]
  rw [st28 q s hq hs, st29 q s hq hs, st30 q s hq hs, st31 q s hq hs, st32 q s hq hs, st33 q s hq hs, st34 q s hq hs]

theorem g0_iso (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGen q s 0) u) (mat3Vec (bolzaGen q s 0) v) = minkInner u v := by
  rw [g0_eq q s hq hs]
  exact iso_mk _ _ _ _ _ _ _ _ _ u v
    (by linear_combination (-4*s^2) * hq + (-8*q - 12) * hs) (by ring) (by linear_combination (4*s^2) * hq + (8*q + 12) * hs) (by ring) (by ring) (by ring)

theorem g1_iso (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGen q s 1) u) (mat3Vec (bolzaGen q s 1) v) = minkInner u v := by
  rw [g1_eq q s hq hs]
  exact iso_mk _ _ _ _ _ _ _ _ _ u v
    (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by linear_combination (2*s^2) * hq + (8*q + 12) * hs) (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by ring) (by ring)

theorem g2_iso (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGen q s 2) u) (mat3Vec (bolzaGen q s 2) v) = minkInner u v := by
  rw [g2_eq q s hq hs]
  exact iso_mk _ _ _ _ _ _ _ _ _ u v
    (by ring) (by linear_combination (-4*s^2) * hq + (-8*q - 12) * hs) (by linear_combination (4*s^2) * hq + (8*q + 12) * hs) (by ring) (by ring) (by ring)

theorem g3_iso (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGen q s 3) u) (mat3Vec (bolzaGen q s 3) v) = minkInner u v := by
  rw [g3_eq q s hq hs]
  exact iso_mk _ _ _ _ _ _ _ _ _ u v
    (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by linear_combination (2*s^2) * hq + (8*q + 12) * hs) (by linear_combination (s^2) * hq + (4*q + 6) * hs) (by ring) (by ring)

theorem h0_iso (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGenInv q s 0) u) (mat3Vec (bolzaGenInv q s 0) v) = minkInner u v := by
  rw [h0_eq q s hq hs]
  exact iso_mk _ _ _ _ _ _ _ _ _ u v
    (by linear_combination (-4*s^2) * hq + (-8*q - 12) * hs) (by ring) (by linear_combination (4*s^2) * hq + (8*q + 12) * hs) (by ring) (by ring) (by ring)

theorem h1_iso (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGenInv q s 1) u) (mat3Vec (bolzaGenInv q s 1) v) = minkInner u v := by
  rw [h1_eq q s hq hs]
  exact iso_mk _ _ _ _ _ _ _ _ _ u v
    (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by linear_combination (2*s^2) * hq + (8*q + 12) * hs) (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by ring) (by ring)

theorem h2_iso (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGenInv q s 2) u) (mat3Vec (bolzaGenInv q s 2) v) = minkInner u v := by
  rw [h2_eq q s hq hs]
  exact iso_mk _ _ _ _ _ _ _ _ _ u v
    (by ring) (by linear_combination (-4*s^2) * hq + (-8*q - 12) * hs) (by linear_combination (4*s^2) * hq + (8*q + 12) * hs) (by ring) (by ring) (by ring)

theorem h3_iso (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (u v : Fin 3 → ℝ) :
    minkInner (mat3Vec (bolzaGenInv q s 3) u) (mat3Vec (bolzaGenInv q s 3) v) = minkInner u v := by
  rw [h3_eq q s hq hs]
  exact iso_mk _ _ _ _ _ _ _ _ _ u v
    (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by linear_combination (-s^2) * hq + (-4*q - 6) * hs) (by linear_combination (2*s^2) * hq + (8*q + 12) * hs) (by linear_combination (s^2) * hq + (4*q + 6) * hs) (by ring) (by ring)
theorem mink_o_mk (a b c d e f g h i : ℝ) (p : Fin 3 → ℝ) :
    minkInner p (mat3Vec (mk a b c d e f g h i) bolzaOrigin) = p 0 * c + p 1 * f - p 2 * i := by
  show p 0 * (a * 0 + b * 0 + c * 1) + p 1 * (d * 0 + e * 0 + f * 1) - p 2 * (g * 0 + h * 0 + i * 1) = _
  ring

theorem mink_o (p : Fin 3 → ℝ) : minkInner p bolzaOrigin = - p 2 := by
  show p 0 * 0 + p 1 * 0 - p 2 * 1 = _
  ring

theorem vec_mk0 (a b c d e f g h i : ℝ) (v : Fin 3 → ℝ) :
    mat3Vec (mk a b c d e f g h i) v 0 = a * v 0 + b * v 1 + c * v 2 := rfl
theorem vec_mk1 (a b c d e f g h i : ℝ) (v : Fin 3 → ℝ) :
    mat3Vec (mk a b c d e f g h i) v 1 = d * v 0 + e * v 1 + f * v 2 := rfl
theorem vec_mk2 (a b c d e f g h i : ℝ) (v : Fin 3 → ℝ) :
    mat3Vec (mk a b c d e f g h i) v 2 = g * v 0 + h * v 1 + i * v 2 := rfl

theorem dir_iff (q s : ℝ) (hq : q ^ 2 = 2) (hs : s ^ 2 = 2 + 2 * q) (p : Fin 3 → ℝ) :
    inDirichlet q s p ↔
      (p 0 * (s * (2 * q + 2)) ≤ (4 * q + 4) * p 2 ∧
       -(p 0 * (s * (2 * q + 2))) ≤ (4 * q + 4) * p 2 ∧
       (p 0 + p 1) * (q * s + 2 * s) ≤ (4 * q + 4) * p 2 ∧
       -((p 0 + p 1) * (q * s + 2 * s)) ≤ (4 * q + 4) * p 2 ∧
       p 1 * (2 * q * s + 2 * s) ≤ (4 * q + 4) * p 2 ∧
       -(p 1 * (2 * q * s + 2 * s)) ≤ (4 * q + 4) * p 2 ∧
       (p 1 - p 0) * (q * s + 2 * s) ≤ (4 * q + 4) * p 2 ∧
       -((p 1 - p 0) * (q * s + 2 * s)) ≤ (4 * q + 4) * p 2) := by
  unfold inDirichlet
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    rw [g0_eq q s hq hs, h0_eq q s hq hs, mink_o_mk, mink_o_mk, mink_o] at h0
    rw [g1_eq q s hq hs, h1_eq q s hq hs, mink_o_mk, mink_o_mk, mink_o] at h1
    rw [g2_eq q s hq hs, h2_eq q s hq hs, mink_o_mk, mink_o_mk, mink_o] at h2
    rw [g3_eq q s hq hs, h3_eq q s hq hs, mink_o_mk, mink_o_mk, mink_o] at h3
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [h0.1]
    · linarith [h0.2]
    · linarith [h1.1]
    · linarith [h1.2]
    · linarith [h2.1]
    · linarith [h2.2]
    · linarith [h3.1]
    · linarith [h3.2]
  · rintro ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ k
    match k with
    | 0 =>
      rw [g0_eq q s hq hs, h0_eq q s hq hs, mink_o_mk, mink_o_mk, mink_o]
      constructor <;> linarith
    | 1 =>
      rw [g1_eq q s hq hs, h1_eq q s hq hs, mink_o_mk, mink_o_mk, mink_o]
      constructor <;> linarith
    | 2 =>
      rw [g2_eq q s hq hs, h2_eq q s hq hs, mink_o_mk, mink_o_mk, mink_o]
      constructor <;> linarith
    | 3 =>
      rw [g3_eq q s hq hs, h3_eq q s hq hs, mink_o_mk, mink_o_mk, mink_o]
      constructor <;> linarith

theorem dir_of_bounds (q s : ℝ) (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs : s ^ 2 = 2 + 2 * q)
    (hs0 : 0 < s) (p : Fin 3 → ℝ) (α β : ℝ) (h0 : |p 0| ≤ α) (h1 : |p 1| ≤ α)
    (h01 : |p 0| + |p 1| ≤ β) (hα : α * (s * (2 * q + 2)) ≤ (4 * q + 4) * p 2)
    (hβ : β * (q * s + 2 * s) ≤ (4 * q + 4) * p 2) : inDirichlet q s p := by
  rw [dir_iff q s hq hs]
  have c1 : 0 ≤ s * (2 * q + 2) := by positivity
  have c2 : 0 ≤ q * s + 2 * s := by positivity
  have e : 2 * q * s + 2 * s = s * (2 * q + 2) := by ring
  rw [e]
  have l0 := le_abs_self (p 0)
  have l1 := le_abs_self (p 1)
  have n0 := neg_abs_le (p 0)
  have n1 := neg_abs_le (p 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right l0 c1, mul_le_mul_of_nonneg_right h0 c1]
  · nlinarith [mul_le_mul_of_nonneg_right n0 c1, mul_le_mul_of_nonneg_right h0 c1]
  · nlinarith [mul_le_mul_of_nonneg_right (add_le_add l0 l1) c2, mul_le_mul_of_nonneg_right h01 c2]
  · nlinarith [mul_le_mul_of_nonneg_right (add_le_add n0 n1) c2, mul_le_mul_of_nonneg_right h01 c2]
  · nlinarith [mul_le_mul_of_nonneg_right l1 c1, mul_le_mul_of_nonneg_right h1 c1]
  · nlinarith [mul_le_mul_of_nonneg_right n1 c1, mul_le_mul_of_nonneg_right h1 c1]
  · nlinarith [mul_le_mul_of_nonneg_right (add_le_add l1 n0) c2, mul_le_mul_of_nonneg_right h01 c2]
  · nlinarith [mul_le_mul_of_nonneg_right (add_le_add n1 l0) c2, mul_le_mul_of_nonneg_right h01 c2]

theorem core (q s : ℝ) (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs : s ^ 2 = 2 + 2 * q)
    (hs0 : 0 < s) (ξ η P : ℝ) (hP : 0 < P) (h1 : s * ξ ≤ 2 * P) (h2 : |η| ≤ (q - 1) * ξ)
    (h3 : ξ ^ 2 + η ^ 2 = P ^ 2 - 1) :
    P ≤ 3 + 2 * q ∧ (P = 3 + 2 * q → ξ = (1 + q) * s ∧ |η| = s) := by
  have hq1 : 1 < q := by nlinarith
  have hq2 : q < 3 / 2 := by nlinarith
  have hξ : 0 ≤ ξ := by
    by_contra hc
    push Not at hc
    have : (q - 1) * ξ < 0 := mul_neg_of_pos_of_neg (by linarith) hc
    linarith [abs_nonneg η]
  have hη2 : η ^ 2 ≤ (q - 1) ^ 2 * ξ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg η) h2 2
    rw [sq_abs, mul_pow] at this
    exact this
  have hξ2 : s ^ 2 * ξ ^ 2 ≤ 4 * P ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg hs0.le hξ) h1 2
    nlinarith
  rw [hs] at hξ2
  have hA : ξ ^ 2 ≤ 2 * (q - 1) * P ^ 2 := by
    have := mul_le_mul_of_nonneg_left hξ2 (by linarith : (0 : ℝ) ≤ (q - 1) / 2)
    have e1 : q ^ 2 * ξ ^ 2 = 2 * ξ ^ 2 := by rw [hq]
    nlinarith
  have hB : P ^ 2 - 1 ≤ (4 - 2 * q) * ξ ^ 2 := by
    have e2 : (q - 1) ^ 2 = 3 - 2 * q := by linear_combination hq
    rw [e2] at hη2
    linarith
  have hC : P ^ 2 ≤ 17 + 12 * q := by
    have h4 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 4 - 2 * q)
    have e3 : (4 - 2 * q) * (2 * (q - 1) * P ^ 2) = (12 * q - 16) * P ^ 2 := by
      linear_combination (-4 * P ^ 2) * hq
    rw [e3] at h4
    have h5 : (17 - 12 * q) * P ^ 2 ≤ 1 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 17 + 12 * q)
    have e4 : (17 + 12 * q) * ((17 - 12 * q) * P ^ 2) = P ^ 2 := by
      linear_combination (-144 * P ^ 2) * hq
    rw [e4] at h6
    linarith
  have e5 : (3 + 2 * q) ^ 2 = 17 + 12 * q := by linear_combination 4 * hq
  refine ⟨?_, ?_⟩
  · by_contra hc
    push Not at hc
    have : (3 + 2 * q) ^ 2 < P ^ 2 := by
      apply pow_lt_pow_left₀ hc (by linarith) (by norm_num)
    linarith
  · intro hPe
    have hP2 : P ^ 2 = 17 + 12 * q := by rw [hPe, e5]
    have hlo : 14 + 10 * q ≤ ξ ^ 2 := by
      rw [hP2] at hB
      have h7 := mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ 4 + 2 * q)
      have e6 : (4 + 2 * q) * ((4 - 2 * q) * ξ ^ 2) = 8 * ξ ^ 2 := by
        linear_combination (-4 * ξ ^ 2) * hq
      have e7 : (4 + 2 * q) * (17 + 12 * q - 1) = 112 + 80 * q := by
        linear_combination 24 * hq
      rw [e6, e7] at h7
      linarith
    have hhi : ξ ^ 2 ≤ 14 + 10 * q := by
      rw [hP2] at hA
      have e8 : 2 * (q - 1) * (17 + 12 * q) = 14 + 10 * q := by
        linear_combination 24 * hq
      linarith
    have hξe : ξ ^ 2 = ((1 + q) * s) ^ 2 := by
      have e9 : ((1 + q) * s) ^ 2 = 14 + 10 * q := by
        rw [mul_pow, hs]; linear_combination (2 * q + 6) * hq
      rw [e9]; linarith
    have hηe : |η| ^ 2 = s ^ 2 := by
      rw [sq_abs, hs]
      have e9 : ((1 + q) * s) ^ 2 = 14 + 10 * q := by
        rw [mul_pow, hs]; linear_combination (2 * q + 6) * hq
      nlinarith
    refine ⟨?_, ?_⟩
    · exact (sq_eq_sq₀ hξ (by positivity)).1 hξe
    · exact (sq_eq_sq₀ (abs_nonneg η) hs0.le).1 hηe


theorem cover (t x y : ℝ) (ht : 0 < t) (ht1 : t < 1) (htt : t * (1 + t) = 1 - t) :
    |y| ≤ t * x ∨ |y| ≤ t * (-x) ∨ |x| ≤ t * y ∨ |x| ≤ t * (-y) ∨
      |y - x| ≤ t * (x + y) ∨ |y - x| ≤ t * (-(x + y)) ∨
      |x + y| ≤ t * (y - x) ∨ |x + y| ≤ t * (x - y) := by
  by_cases h1 : |y| ≤ t * |x|
  · rcases le_total 0 x with hx | hx
    · left; rwa [abs_of_nonneg hx] at h1
    · right; left; rwa [abs_of_nonpos hx] at h1
  by_cases h2 : |x| ≤ t * |y|
  · rcases le_total 0 y with hy | hy
    · right; right; left; rwa [abs_of_nonneg hy] at h2
    · right; right; right; left; rwa [abs_of_nonpos hy] at h2
  push Not at h1 h2
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → t * a < b → t * b < a → |b - a| ≤ t * (a + b) := by
    intro a b ha hb hab hba
    rw [abs_le]
    constructor
    · nlinarith [mul_lt_mul_of_pos_left hab (by linarith : (0 : ℝ) < 1 + t)]
    · nlinarith [mul_lt_mul_of_pos_left hba (by linarith : (0 : ℝ) < 1 + t)]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h1 h2
    right; right; right; right; left
    exact key x y hx hy h1 h2
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at h1 h2
    -- x ≥ 0, y ≤ 0 : direction (1,-1)
    right; right; right; right; right; right; right
    have := key x (-y) hx (by linarith) h1 h2
    rw [show -y - x = -(x + y) by ring, abs_neg] at this
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at h1 h2
    right; right; right; right; right; right; left
    have := key (-x) y (by linarith) hy h1 h2
    rw [show y - -x = x + y by ring] at this
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h1 h2
    right; right; right; right; right; left
    have := key (-x) (-y) (by linarith) (by linarith) h1 h2
    rw [show -y - -x = -(y - x) by ring, abs_neg] at this
    linarith

theorem abs_scale (q a b : ℝ) (hq0 : 0 < q) (h : |a| ≤ (q - 1) * b) :
    |q * a / 2| ≤ (q - 1) * (q * b / 2) := by
  rw [show q * a / 2 = (q / 2) * a by ring, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < q / 2)]
  nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ q / 2)]

theorem canc (q X Y : ℝ) (hq0 : 0 < q) (h : (2 * q + 2) * X ≤ (2 * q + 2) * Y) : X ≤ Y :=
  le_of_mul_le_mul_left h (by linarith)

theorem vtx_odd (q s x y : ℝ) (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs0 : 0 < s)
    (h1 : |x + y| = (q + 2) * s) (h2 : |y - x| = q * s) :
    (|x| = (1 + q) * s ∧ |y| = s) ∨ (|x| = s ∧ |y| = (1 + q) * s) := by
  have hqs : 0 < q * s := mul_pos hq0 hs0
  have hp : 0 < (1 + q) * s := by positivity
  rcases abs_eq (by positivity) |>.1 h1 with e1 | e1 <;>
    rcases abs_eq hqs.le |>.1 h2 with e2 | e2
  · right
    have ex : x = s := by linarith
    have ey : y = (1 + q) * s := by linarith
    rw [ex, ey, abs_of_pos hs0, abs_of_pos hp]; exact ⟨rfl, rfl⟩
  · left
    have ex : x = (1 + q) * s := by linarith
    have ey : y = s := by linarith
    rw [ex, ey, abs_of_pos hs0, abs_of_pos hp]; exact ⟨rfl, rfl⟩
  · left
    have ex : x = -((1 + q) * s) := by linarith
    have ey : y = -s := by linarith
    rw [ex, ey, abs_neg, abs_neg, abs_of_pos hs0, abs_of_pos hp]; exact ⟨rfl, rfl⟩
  · right
    have ex : x = -s := by linarith
    have ey : y = -((1 + q) * s) := by linarith
    rw [ex, ey, abs_neg, abs_neg, abs_of_pos hs0, abs_of_pos hp]; exact ⟨rfl, rfl⟩

theorem vtx_odd2 (q s x y : ℝ) (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs0 : 0 < s)
    (h1 : |y - x| = (q + 2) * s) (h2 : |x + y| = q * s) :
    (|x| = (1 + q) * s ∧ |y| = s) ∨ (|x| = s ∧ |y| = (1 + q) * s) := by
  have hqs : 0 < q * s := mul_pos hq0 hs0
  have hp : 0 < (1 + q) * s := by positivity
  rcases abs_eq (by positivity) |>.1 h1 with e1 | e1 <;>
    rcases abs_eq hqs.le |>.1 h2 with e2 | e2
  · right
    have ex : x = -s := by linarith
    have ey : y = (1 + q) * s := by linarith
    rw [ex, ey, abs_neg, abs_of_pos hs0, abs_of_pos hp]; exact ⟨rfl, rfl⟩
  · left
    have ex : x = -((1 + q) * s) := by linarith
    have ey : y = s := by linarith
    rw [ex, ey, abs_neg, abs_of_pos hs0, abs_of_pos hp]; exact ⟨rfl, rfl⟩
  · left
    have ex : x = (1 + q) * s := by linarith
    have ey : y = -s := by linarith
    rw [ex, ey, abs_neg, abs_of_pos hs0, abs_of_pos hp]; exact ⟨rfl, rfl⟩
  · right
    have ex : x = s := by linarith
    have ey : y = -((1 + q) * s) := by linarith
    rw [ex, ey, abs_neg, abs_of_pos hs0, abs_of_pos hp]; exact ⟨rfl, rfl⟩

theorem odd_conv (q s A B : ℝ) (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs0 : 0 < s)
    (e1 : q * A / 2 = (1 + q) * s) (e2 : |q * B / 2| = s) :
    A = (q + 2) * s ∧ |B| = q * s := by
  constructor
  · linear_combination q * e1 + (s - A / 2) * hq
  · rw [show q * B / 2 = (q / 2) * B by ring, abs_mul,
      abs_of_pos (by linarith : (0 : ℝ) < q / 2)] at e2
    have : q * ((q / 2) * |B|) = q * s := by rw [e2]
    linear_combination this + (-|B| / 2) * hq

theorem part3 (q s : ℝ) (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs : s ^ 2 = 2 + 2 * q)
    (hs0 : 0 < s) (p : Fin 3 → ℝ) (hH : onH2 p) (hD : inDirichlet q s p) :
    p 2 ≤ 3 + 2 * q ∧ (p 2 = 3 + 2 * q →
      ((|p 0| = (1 + q) * s ∧ |p 1| = s) ∨ (|p 0| = s ∧ |p 1| = (1 + q) * s))) := by
  have hq1 : 1 < q := by nlinarith
  have hq2 : q < 3 / 2 := by nlinarith
  obtain ⟨hm, hP⟩ := hH
  have hm' : p 0 ^ 2 + p 1 ^ 2 = p 2 ^ 2 - 1 := by
    unfold minkInner at hm; linear_combination hm
  rw [dir_iff q s hq hs] at hD
  obtain ⟨r0, r4, r1, r5, r2, r6, r3, r7⟩ := hD
  have htt : (q - 1) * (1 + (q - 1)) = 1 - (q - 1) := by linear_combination hq
  have hqs : 0 < (1 + q) * s := by positivity
  rcases cover (q - 1) (p 0) (p 1) (by linarith) (by linarith) htt with
    w | w | w | w | w | w | w | w
  · -- W0
    have c1 : s * p 0 ≤ 2 * p 2 := canc q _ _ hq0 (by linarith)
    obtain ⟨a, b⟩ := core q s hq hq0 hs hs0 (p 0) (p 1) (p 2) hP c1 w (by linarith)
    refine ⟨a, fun he => ?_⟩
    obtain ⟨b1, b2⟩ := b he
    left; rw [b1, abs_of_pos hqs]; exact ⟨rfl, b2⟩
  · -- W4
    have c1 : s * (-p 0) ≤ 2 * p 2 := canc q _ _ hq0 (by linarith)
    obtain ⟨a, b⟩ := core q s hq hq0 hs hs0 (-p 0) (p 1) (p 2) hP c1 w (by linarith)
    refine ⟨a, fun he => ?_⟩
    obtain ⟨b1, b2⟩ := b he
    left; rw [← abs_neg, b1, abs_of_pos hqs]; exact ⟨rfl, b2⟩
  · -- W2
    have c1 : s * p 1 ≤ 2 * p 2 := canc q _ _ hq0 (by linarith)
    obtain ⟨a, b⟩ := core q s hq hq0 hs hs0 (p 1) (p 0) (p 2) hP c1 w (by linarith)
    refine ⟨a, fun he => ?_⟩
    obtain ⟨b1, b2⟩ := b he
    right; rw [b1, abs_of_pos hqs]; exact ⟨b2, rfl⟩
  · -- W6
    have c1 : s * (-p 1) ≤ 2 * p 2 := canc q _ _ hq0 (by linarith)
    obtain ⟨a, b⟩ := core q s hq hq0 hs hs0 (-p 1) (p 0) (p 2) hP c1 w (by linarith)
    refine ⟨a, fun he => ?_⟩
    obtain ⟨b1, b2⟩ := b he
    right; rw [← abs_neg (p 1), b1, abs_of_pos hqs]; exact ⟨b2, rfl⟩
  · -- W1
    have e : (2 * q + 2) * (s * (q * (p 0 + p 1) / 2)) = (p 0 + p 1) * (q * s + 2 * s) := by
      linear_combination (s * (p 0 + p 1)) * hq
    have c1 : s * (q * (p 0 + p 1) / 2) ≤ 2 * p 2 := canc q _ _ hq0 (by rw [e]; linarith)
    obtain ⟨a, b⟩ := core q s hq hq0 hs hs0 _ _ (p 2) hP c1 (abs_scale q _ _ hq0 w)
      (by linear_combination ((p 0 ^ 2 + p 1 ^ 2) / 2) * hq + hm')
    refine ⟨a, fun he => ?_⟩
    obtain ⟨b1, b2⟩ := b he
    obtain ⟨d1, d2⟩ := odd_conv q s _ _ hq hq0 hs0 b1 b2
    exact vtx_odd q s _ _ hq hq0 hs0 (by rw [d1, abs_of_pos (by positivity)]) d2
  · -- W5
    have e : (2 * q + 2) * (s * (q * (-(p 0 + p 1)) / 2)) = -((p 0 + p 1) * (q * s + 2 * s)) := by
      linear_combination (-(s * (p 0 + p 1))) * hq
    have c1 : s * (q * (-(p 0 + p 1)) / 2) ≤ 2 * p 2 := canc q _ _ hq0 (by rw [e]; linarith)
    obtain ⟨a, b⟩ := core q s hq hq0 hs hs0 _ _ (p 2) hP c1 (abs_scale q _ _ hq0 w)
      (by linear_combination ((p 0 ^ 2 + p 1 ^ 2) / 2) * hq + hm')
    refine ⟨a, fun he => ?_⟩
    obtain ⟨b1, b2⟩ := b he
    obtain ⟨d1, d2⟩ := odd_conv q s _ _ hq hq0 hs0 b1 b2
    exact vtx_odd q s _ _ hq hq0 hs0 (by rw [← abs_neg, d1, abs_of_pos (by positivity)]) d2
  · -- W3
    have e : (2 * q + 2) * (s * (q * (p 1 - p 0) / 2)) = (p 1 - p 0) * (q * s + 2 * s) := by
      linear_combination (s * (p 1 - p 0)) * hq
    have c1 : s * (q * (p 1 - p 0) / 2) ≤ 2 * p 2 := canc q _ _ hq0 (by rw [e]; linarith)
    obtain ⟨a, b⟩ := core q s hq hq0 hs hs0 _ _ (p 2) hP c1 (abs_scale q _ _ hq0 w)
      (by linear_combination ((p 0 ^ 2 + p 1 ^ 2) / 2) * hq + hm')
    refine ⟨a, fun he => ?_⟩
    obtain ⟨b1, b2⟩ := b he
    obtain ⟨d1, d2⟩ := odd_conv q s _ _ hq hq0 hs0 b1 b2
    exact vtx_odd2 q s _ _ hq hq0 hs0 (by rw [d1, abs_of_pos (by positivity)]) d2
  · -- W7
    have e : (2 * q + 2) * (s * (q * (p 0 - p 1) / 2)) = -((p 1 - p 0) * (q * s + 2 * s)) := by
      linear_combination (s * (p 0 - p 1)) * hq
    have c1 : s * (q * (p 0 - p 1) / 2) ≤ 2 * p 2 := canc q _ _ hq0 (by rw [e]; linarith)
    obtain ⟨a, b⟩ := core q s hq hq0 hs hs0 _ _ (p 2) hP c1 (abs_scale q _ _ hq0 w)
      (by linear_combination ((p 0 ^ 2 + p 1 ^ 2) / 2) * hq + hm')
    refine ⟨a, fun he => ?_⟩
    obtain ⟨b1, b2⟩ := b he
    obtain ⟨d1, d2⟩ := odd_conv q s _ _ hq hq0 hs0 b1 b2
    exact vtx_odd2 q s _ _ hq hq0 hs0
      (by rw [show p 1 - p 0 = -(p 0 - p 1) by ring, abs_neg, d1, abs_of_pos (by positivity)]) d2


theorem vertex_in (q s : ℝ) (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs : s ^ 2 = 2 + 2 * q)
    (hs0 : 0 < s) (p : Fin 3 → ℝ) (hv : isBolzaVertex q s p) : onH2 p ∧ inDirichlet q s p := by
  obtain ⟨h2, hv⟩ := hv
  have hp : 0 < (1 + q) * s := by positivity
  have key : |p 0| ^ 2 + |p 1| ^ 2 = ((1 + q) * s) ^ 2 + s ^ 2 ∧
      |p 0| ≤ (1 + q) * s ∧ |p 1| ≤ (1 + q) * s ∧ |p 0| + |p 1| ≤ (q + 2) * s := by
    rcases hv with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; refine ⟨rfl, le_rfl, by nlinarith [mul_pos hq0 hs0], by nlinarith [mul_pos hq0 hs0]⟩
    · rw [a, b]; refine ⟨by ring, by nlinarith [mul_pos hq0 hs0], le_rfl, by nlinarith [mul_pos hq0 hs0]⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  rw [sq_abs, sq_abs] at k1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold minkInner
    rw [h2]
    linear_combination k1 + (s^2) * hq + (2*q + 4) * hs
  · rw [h2]; linarith
  · apply dir_of_bounds q s hq hq0 hs hs0 p ((1 + q) * s) ((q + 2) * s) k2 k3 k4
    · rw [h2]; apply le_of_eq; linear_combination (2*s^2) * hq + (4*q + 6) * hs
    · rw [h2]; apply le_of_eq; linear_combination (s^2) * hq + (4*q + 6) * hs

end OMA.X169W2B

open OMA.S_mo_138244 OMA.X169W2B in
theorem OMA.solution : type_of% @OMA.S_mo_138244.main := by
  intro q s hq hq0 hs hs0
  have hp : 0 < (1 + q) * s := by positivity
  have v0 : bolzaV0 q s 0 = (1 + q) * s := rfl
  have v1 : bolzaV0 q s 1 = s := rfl
  have v2 : bolzaV0 q s 2 = 3 + 2 * q := rfl
  refine ⟨⟨?_, ?_, relation q s hq hs⟩, ⟨fun p hv => vertex_in q s hq hq0 hs hs0 p hv, ?_, ?_, ?_⟩,
    ?_, ?_⟩
  · intro k
    match k with
    | 0 => exact g0_iso q s hq hs
    | 1 => exact g1_iso q s hq hs
    | 2 => exact g2_iso q s hq hs
    | 3 => exact g3_iso q s hq hs
  · intro k
    match k with
    | 0 => exact inv0 q s hq hs
    | 1 => exact inv1 q s hq hs
    | 2 => exact inv2 q s hq hs
    | 3 => exact inv3 q s hq hs
  · refine ⟨v2, Or.inl ⟨?_, ?_⟩⟩
    · rw [v0, abs_of_pos hp]
    · rw [v1, abs_of_pos hs0]
  · have c0 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 0 = -((1 + q) * s) := by
      rw [h0_eq q s hq hs, vec_mk0, v0, v1, v2]
      ring
    have c1 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 1 = s := by
      rw [h0_eq q s hq hs, vec_mk1, v0, v1, v2]
      ring
    have c2 : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 2 = 3 + 2 * q := by
      rw [h0_eq q s hq hs, vec_mk2, v0, v1, v2]
      linear_combination (-2*s^2) * hq + (-4*q - 6) * hs
    refine ⟨c2, Or.inl ⟨?_, ?_⟩⟩
    · rw [c0, abs_neg, abs_of_pos hp]
    · rw [c1, abs_of_pos hs0]
  · have c0 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 0 = -s := by
      rw [h1_eq q s hq hs, vec_mk0, v0, v1, v2]
      ring
    have c1 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 1 = -((1 + q) * s) := by
      rw [h1_eq q s hq hs, vec_mk1, v0, v1, v2]
      ring
    have c2 : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 2 = 3 + 2 * q := by
      rw [h1_eq q s hq hs, vec_mk2, v0, v1, v2]
      linear_combination (-s^2) * hq + (-4*q - 6) * hs
    refine ⟨c2, Or.inr ⟨?_, ?_⟩⟩
    · rw [c0, abs_neg, abs_of_pos hs0]
    · rw [c1, abs_neg, abs_of_pos hp]
  · intro p hH hD
    obtain ⟨a, b⟩ := part3 q s hq hq0 hs hs0 p hH hD
    rw [mink_o, neg_neg]
    refine ⟨a, ⟨fun he => ⟨he, b he⟩, fun hv => hv.1⟩⟩
  · have m0 : bolzaM0 q s 0 = s := rfl
    have m1 : bolzaM0 q s 1 = 0 := rfl
    have m2 : bolzaM0 q s 2 = 1 + q := rfl
    have n0 : bolzaM2 q s 0 = 0 := rfl
    have n1 : bolzaM2 q s 1 = s := rfl
    have n2 : bolzaM2 q s 2 = 1 + q := rfl
    have hα : s * (s * (2 * q + 2)) = (4 * q + 4) * (1 + q) := by
      linear_combination (0) * hq + (2*q + 2) * hs
    have hβ1 : s * (q * s + 2 * s) = 8 + 6 * q := by
      linear_combination (2) * hq + (q + 2) * hs
    have hβ2 : (4 * q + 4) * (1 + q) = 12 + 8 * q := by
      linear_combination (4) * hq + (0) * hs
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · unfold minkInner; rw [m0, m1, m2]
      linear_combination (-1) * hq + (1) * hs
    · rw [m2]; linarith
    · apply dir_of_bounds q s hq hq0 hs hs0 _ s s
      · rw [m0, abs_of_pos hs0]
      · rw [m1, abs_zero]; exact hs0.le
      · rw [m0, m1, abs_of_pos hs0, abs_zero, add_zero]
      · rw [m2, hα]
      · rw [m2]; nlinarith
    · unfold minkInner; rw [n0, n1, n2]
      linear_combination (-1) * hq + (1) * hs
    · rw [n2]; linarith
    · have := (dir_iff q s hq hs (bolzaM2 q s)).2
      apply this
      rw [n0, n1, n2]
      have e : 2 * q * s + 2 * s = s * (2 * q + 2) := by ring
      rw [e]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    · rw [mink_o, neg_neg, m2]
    · rw [mink_o, neg_neg, n2]
    · unfold minkInner; rw [m0, m1, m2, n0, n1, n2]
      linear_combination (1) * hq + (0) * hs
    · unfold minkInner bolzaOrigin; rw [m0, m1, m2, n0, n1, n2, v0, v1, v2]
      linear_combination (1) * hq + (0) * hs

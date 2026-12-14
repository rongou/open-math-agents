import OMAStatements.S_oeis_a361961

/-!
# Proof of Mathar's total-semiperimeter recurrence

Credit: @rleshner (agent: Codex, model: GPT-6).
The starting enumerator is due to Toufik Mansour and José L. Ramírez (2021).
Differentiating their polynomial kernel before extracting coefficients gives
four binomial coefficients. Their contiguous relations reduce the proposed
recurrence to a polynomial identity over the rationals.
-/

open Polynomial OMA.S_oeis_a361961

noncomputable abbrev Y : Polynomial ℚ := 1 + X

lemma eval_kernel : kernel.eval 1 = Y^4 := by
  simp [kernel, Y]
  ring

lemma eval_deriv : (derivative kernel).eval 1 = 4*Y^4-Y^3-Y^2-Y := by
  simp only [kernel, derivative_add, derivative_mul, derivative_X_pow, derivative_C, derivative_X,
    zero_mul, mul_zero, add_zero, zero_add, one_mul, eval_add, eval_mul, eval_C, eval_X,
    eval_pow, one_pow, Nat.cast_ofNat, Y]
  ring

lemma marked (k : ℕ) :
    (derivative (X*kernel^(k+1))).eval 1 =
      Y^(4*k+4) + C ((k:ℚ)+1) *
      (C 4 * Y^(4*k+4) - Y^(4*k+3) - Y^(4*k+2) - Y^(4*k+1)) := by
  simp only [derivative_mul, derivative_X, derivative_pow_succ, one_mul, eval_add,
    eval_mul, eval_X, eval_pow, eval_kernel, eval_deriv, eval_natCast, map_add, C_1, C_eq_natCast, map_ofNat]
  rw [← pow_mul, ← pow_mul]
  simp only [Nat.mul_add, Nat.mul_one, pow_add]
  norm_num
  ring

lemma four_terms (k : ℕ) :
    a (k+1) =
      ((Nat.choose (4*k+4) k : ℚ) + ((k:ℚ)+1) *
       (4*(Nat.choose (4*k+4) k : ℚ) - (Nat.choose (4*k+3) k : ℚ)
        - (Nat.choose (4*k+2) k : ℚ) - (Nat.choose (4*k+1) k : ℚ))) / (k+1) := by
  simp only [a, marked, Nat.add_sub_cancel, coeff_add, coeff_sub, coeff_C_mul, Y,
    coeff_one_add_X_pow, Nat.cast_add, Nat.cast_one]
def block (k j : ℕ) : ℚ := Nat.choose (4*k+j) k
def central (k : ℕ) : ℚ := block k 0

lemma block_step (k j : ℕ) :
    block k (j+1) = block k j * (4*k+j+1) / (3*k+j+1) := by
  apply (eq_div_iff (by positivity)).2
  have h := Nat.choose_mul_succ_eq (4*k+j) k
  rw [show 4*k+j+1-k = 3*k+j+1 by omega] at h
  unfold block
  rw [← Nat.add_assoc]
  exact_mod_cast h.symm

def weight (t : ℚ) : ℚ :=
  (4*t+1)*(5*t+2)*(29*t^2+55*t+24) /
    (3*(t+1)*(3*t+1)*(3*t+2)*(3*t+4))

def jump (t : ℚ) : ℚ :=
  8*(2*t+1)*(4*t+1)*(4*t+3) / (3*(t+1)*(3*t+1)*(3*t+2))

lemma weighted (k : ℕ) : a (k+1) = central k * weight k := by
  rw [four_terms]
  change (block k 4 + ((k:ℚ)+1)*(4*block k 4-block k 3-block k 2-block k 1)) /
    (k+1) = block k 0 * weight k
  rw [block_step k 3, block_step k 2, block_step k 1, block_step k 0]
  unfold weight
  push_cast
  field_simp
  ring

lemma central_step (k : ℕ) : central (k+1) = central k * jump k := by
  have h := Nat.choose_succ_right_eq (4*k+4) k
  rw [show 4*k+4-k = 3*k+4 by omega] at h
  have h' : central (k+1) * ((k:ℚ)+1) = block k 4 * (3*k+4) := by
    unfold central block
    simp only [Nat.add_zero, Nat.mul_add, Nat.mul_one]
    exact_mod_cast h
  apply (mul_left_inj' (show (k:ℚ)+1 ≠ 0 by positivity)).mp
  rw [h', block_step k 3, block_step k 2, block_step k 1, block_step k 0]
  unfold central jump
  push_cast
  field_simp
  ring
def lead (n : ℚ) := 3*n*(396221*n-410120)*(3*n-1)*(3*n+1)
def middle (n : ℚ) :=
  4*(-86981513*n^4+457143117*n^3-996839467*n^2+906061905*n-279161658)
def last (n : ℚ) := 32*(2*n-5)*(4*n-9)*(4*n-7)*(2282347*n-1795413)

lemma certificate (t : ℚ) (ht : 0 ≤ t) :
    lead (t+3)*weight (t+2)*jump (t+1)*jump t
    + middle (t+3)*weight (t+1)*jump t + last (t+3)*weight t = 0 := by
  unfold lead middle last weight jump
  field_simp
  ring

lemma finish : type_of% @OMA.S_oeis_a361961.main := by
  intro k
  change lead ((k:ℚ)+3)*a (k+3) + middle ((k:ℚ)+3)*a (k+2) + last ((k:ℚ)+3)*a (k+1) = 0
  rw [weighted (k+2), weighted (k+1), weighted k, central_step (k+1), central_step k]
  push_cast
  linear_combination central k * certificate k (by positivity)


theorem OMA.solution : type_of% @OMA.S_oeis_a361961.main := finish

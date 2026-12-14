/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Wentao Li.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The list evaluator is adapted from Wentao Li's
FCPalomar/OeisA000464/Solution.lean. Here the recurrence applies to every
scaled coefficient of the statement's power series.
-/
import OMAStatements.S_oeis_a000464

namespace OMA.A000464Proof

open PowerSeries Finset OMA.S_oeis_a000464

private noncomputable def scaled (F : ℚ⟦X⟧) (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * coeff n F

private theorem scaled_mul (F G : ℚ⟦X⟧) (n : ℕ) :
    scaled (F * G) n =
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * scaled F k * scaled G (n - k) := by
  unfold scaled
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G),
    mul_sum]
  apply sum_congr rfl
  intro k hk
  have hFactorial : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n-k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [← hFactorial]
  ring

private def cosTerm (n : ℕ) : ℤ :=
  if n % 2 = 0 then 2 ^ n * (-1) ^ (n / 2) else 0

private def sinTerm (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else (-1) ^ (n / 2)

private theorem scaled_cos (n : ℕ) :
    scaled (rescale (2 : ℚ) (cos ℚ)) n = (cosTerm n : ℚ) := by
  by_cases h : n % 2 = 0 <;>
    simp [scaled, coeff_rescale, PowerSeries.cos, Nat.even_iff, cosTerm, h]
  field_simp

private theorem scaled_sin (n : ℕ) : scaled (sin ℚ) n = (sinTerm n : ℚ) := by
  by_cases h : n % 2 = 0 <;>
    simp [scaled, PowerSeries.sin, Nat.even_iff, sinTerm, h]
  field_simp

private theorem recurrence (n : ℕ) :
    scaled egf n + ∑ j ∈ range n, (n.choose (j + 1) : ℚ) * (cosTerm (j + 1) : ℚ) *
      scaled egf (n - 1 - j) = sinTerm n := by
  let C := rescale (2 : ℚ) (cos ℚ)
  have h0 : constantCoeff C ≠ 0 := by
    simp [C, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, PowerSeries.cos]
  have hmul : C * egf = sin ℚ := by
    change C * (sin ℚ * C⁻¹) = sin ℚ
    rw [mul_left_comm, PowerSeries.mul_inv_cancel C h0, mul_one]
  have h := scaled_mul C egf n
  rw [hmul, scaled_sin, sum_range_succ'] at h
  dsimp [C] at h
  simp_rw [scaled_cos] at h
  simpa only [show cosTerm 0 = 1 by rfl, Int.cast_one, Nat.choose_zero_right,
    Nat.cast_one, mul_one, one_mul, Nat.sub_zero, Nat.sub_sub, add_comm] using h.symm

private def chooseFast (n k : ℕ) : ℕ :=
  n.factorial / (k.factorial * (n - k).factorial)

private def step (n : ℕ) (l : List ℤ) : ℤ :=
  sinTerm n - ∑ j ∈ range n, (chooseFast n (j + 1) : ℤ) * cosTerm (j + 1) * l.getD j 0

private def values : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    let previous := values n
    step n previous :: previous

private theorem values_getD (n : ℕ) :
    ∀ j < n, ((values n).getD j 0 : ℚ) = scaled egf (n - 1 - j) := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rcases j with _ | j
    · change (step n (values n) : ℚ) = scaled egf n
      rw [step, Int.cast_sub, Int.cast_sum, sub_eq_iff_eq_add, ← recurrence n]
      congr 1
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      push_cast
      rw [chooseFast, ← Nat.choose_eq_factorial_div_factorial (by omega), ih j hj']
    · show ((values n).getD j 0 : ℚ) = scaled egf (n + 1 - 1 - (j + 1))
      rw [ih j (by omega), show n + 1 - 1 - (j + 1) = n - 1 - j by omega]

private def computed (n : ℕ) : ℤ := (values (n + 1)).getD 0 0

private theorem computed_eq (n : ℕ) : (computed n : ℚ) = scaled egf n := by
  simpa [computed] using values_getD (n + 1) 0 (by omega)

end OMA.A000464Proof

open OMA.A000464Proof OMA.S_oeis_a000464

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000464.main) := by
  intro h
  have htotient : Nat.totient 81 = 54 := by decide +kernel
  obtain ⟨z, hz⟩ := h 81 (by norm_num) 1 (by norm_num)
  rw [htotient] at hz
  change scaled egf 111 - scaled egf 3 = (81 : ℚ) * z at hz
  rw [← computed_eq, ← computed_eq] at hz
  have hzInt : computed 111 - computed 3 = 81 * z := by exact_mod_cast hz
  have h3 : computed 3 = 11 := by decide +kernel
  have h111 : computed 111 % 81 = 65 := by decide +kernel
  omega

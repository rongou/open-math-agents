import OMAStatements.S_oeis_a285473
import Mathlib

/-!
With rule 3 a cell turns on exactly when its four neighbors are off.
The isolated origin and the complement of its four neighbors form a two-cycle.
-/

open OMA.S_oeis_a285473 PowerSeries

theorem step (n : ℕ) (x y : ℤ) : state (n+1) (x,y) = true ↔
    state n (x+1,y) = false ∧ state n (x-1,y) = false ∧
    state n (x,y+1) = false ∧ state n (x,y-1) = false := by
  simp only [state, nbrs, List.countP_cons, List.countP_nil]
  cases state n (x,y) <;> cases state n (x+1,y) <;> cases state n (x-1,y) <;>
    cases state n (x,y+1) <;> cases state n (x,y-1) <;> decide

noncomputable def cross (x y : ℤ) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = -1)) ∨ (y = 0 ∧ (x = 1 ∨ x = -1))

theorem odd_of_even (n : ℕ)
    (h : ∀ x y : ℤ, state (2*n) (x,y) = true ↔ x=0 ∧ y=0) (x y : ℤ) :
    state (2*n+1) (x,y) = true ↔ ¬ cross x y := by
  rw [step]
  simp only [Bool.eq_false_iff, ne_eq, h, cross]
  omega

theorem even_stage (n : ℕ) (x y : ℤ) :
    state (2*n) (x,y) = true ↔ x=0 ∧ y=0 := by
  induction n generalizing x y with
  | zero => simp [state, Prod.ext_iff]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, step]
    simp only [Bool.eq_false_iff, ne_eq, odd_of_even n ih, not_not, cross]
    omega

theorem even_val (n : ℕ) : a (2*n) = 1 := by
  simp [a, even_stage, Finset.sum_ite_eq']

theorem odd_val (n : ℕ) : a (2*n+1) = ∑ j ∈ Finset.range (2*n+2), 10^j := by
  have h (j : ℕ) : state (2*n+1) ((j:ℤ),(j:ℤ)) = true :=
    (odd_of_even n (even_stage n) _ _).2 (by unfold cross; omega)
  simp [a, h, Nat.add_assoc]

theorem geometric (j : ℕ) :
    9 * (∑ k ∈ Finset.range j, (10:ℕ)^k) + 1 = 10^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem odd_nine (i : ℕ) : 9 * (a (2*i+1) : ℤ) + 1 = 100^(i+1) := by
  have h := geometric (2*i+2)
  rw [← odd_val, show 2*i+2=2*(i+1) by omega, pow_mul] at h
  exact_mod_cast h

theorem recurrence (n : ℕ) :
    (a (n+4) : ℤ) = 101 * a (n+2) - 100 * a n := by
  obtain ⟨i,hi|hi⟩ : ∃ i, n=2*i ∨ n=2*i+1 := ⟨n/2,by omega⟩
  · subst n
    rw [show 2*i+4=2*(i+2) by omega, show 2*i+2=2*(i+1) by omega]
    norm_num [even_val]
  · subst n
    rw [show 2*i+1+4=2*(i+2)+1 by omega, show 2*i+1+2=2*(i+1)+1 by omega]
    have h0 := odd_nine i
    have h1 := odd_nine (i+1)
    have h2 := odd_nine (i+2)
    simp only [pow_succ] at h0 h1 h2
    linarith

theorem closed_form (n : ℕ) :
    (a n : ℚ) = (4 + 5 * (-1) ^ n - (-2) ^ n * 5 ^ (1 + n) + 2 ^ n * 5 ^ (1 + n)) / 9 := by
  obtain ⟨i,hi|hi⟩ : ∃ i, n=2*i ∨ n=2*i+1 := ⟨n/2,by omega⟩
  · subst n
    rw [even_val]
    norm_num [pow_mul]
  · subst n
    have h : 9 * (a (2*i+1) : ℚ) + 1 = 100^(i+1) := by exact_mod_cast odd_nine i
    have hpow : (100 : ℚ)^i = 4^i * 25^i := by rw [← mul_pow]; norm_num
    rw [pow_succ, hpow] at h
    rw [show 1+(2*i+1)=2*i+2 by omega]
    norm_num [pow_add, pow_mul]
    linarith

theorem coefficients (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) := (map_ofNat C n).symm

theorem generating :
    A = (1 + 11 * X - 100 * X^2) * ((1-X)*(1+X)*(1-10*X)*(1+10*X))⁻¹ := by
  apply (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2
  rw [show A*((1-X)*(1+X)*(1-10*X)*(1+10*X)) =
    A - 101*(X*(X*A)) + 100*(X*(X*(X*(X*A)))) by ring]
  ext n
  have coeff_A (i : ℕ) : coeff i A = (a i : ℚ) := coeff_mk _ _
  rcases n with _ | _ | _ | _ | m
  all_goals simp only [map_add, map_sub, coefficients, coeff_C_mul, coeff_succ_X_mul,
    coeff_zero_X_mul, coeff_A, pow_succ, pow_zero, one_mul, mul_assoc, coeff_X, coeff_one]
  · norm_num [closed_form]
  · norm_num [closed_form]
  · norm_num [closed_form]
  · norm_num [closed_form]
  · have h : (a (m+4) : ℚ) = 101*a (m+2)-100*a m := by exact_mod_cast recurrence m
    simp at *
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a285473.main := by
  refine ⟨generating, closed_form, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
  simpa using recurrence m

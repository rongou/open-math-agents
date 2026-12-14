import OMAStatements.S_oeis_a270111
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A270111Aux

open OMA.S_oeis_a270111 in
/-- The number of columns of length `m + 1` with exactly `k` adjacent pairs totalling seven. -/
def N (m k : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin (m + 1) → Fin 8 => pairsTotallingSeven m x = k)).card

open OMA.S_oeis_a270111 in
lemma pairs_snoc (m : ℕ) (x : Fin (m + 1) → Fin 8) (y : Fin 8) :
    pairsTotallingSeven (m + 1) (Fin.snoc x y : Fin (m + 1 + 1) → Fin 8) =
      pairsTotallingSeven m x + (if (x (Fin.last m) : ℕ) + (y : ℕ) = 7 then 1 else 0) := by
  unfold pairsTotallingSeven
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  · rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

lemma inner (v : Fin 8) (p k : ℕ) :
    (∑ y : Fin 8, if p + (if (v : ℕ) + (y : ℕ) = 7 then 1 else 0) = k then 1 else 0) =
      7 * (if p = k then 1 else 0) + (if p + 1 = k then 1 else 0) := by
  have A1 : (Finset.univ.filter (fun y : Fin 8 => (v : ℕ) + (y : ℕ) = 7)).card = 1 := by
    revert v
    decide
  have A2 : (Finset.univ.filter (fun y : Fin 8 => ¬ ((v : ℕ) + (y : ℕ) = 7))).card = 7 := by
    revert v
    decide
  have e : ∀ y : Fin 8, (if p + (if (v : ℕ) + (y : ℕ) = 7 then 1 else 0) = k then 1 else 0) =
      (if (v : ℕ) + (y : ℕ) = 7 then (if p + 1 = k then 1 else 0)
        else (if p = k then 1 else 0)) := by
    intro y
    by_cases h : (v : ℕ) + (y : ℕ) = 7 <;> simp [h]
  simp only [e]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, A1, A2]
  simp only [smul_eq_mul]
  ring

open OMA.S_oeis_a270111 in
lemma N_succ (m k : ℕ) : N (m + 1) k = 7 * N m k +
    (Finset.univ.filter (fun x : Fin (m + 1) → Fin 8 => pairsTotallingSeven m x + 1 = k)).card := by
  unfold N
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1 + 1) => Fin 8)),
    Fintype.sum_prod_type_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := inner (x (Fin.last m)) (pairsTotallingSeven m x) k
  have e : ∀ y : Fin 8, (Fin.snocEquiv (fun _ : Fin (m + 1 + 1) => Fin 8)) (y, x) =
      (Fin.snoc x y : Fin (m + 1 + 1) → Fin 8) := fun y => rfl
  simp only [e, pairs_snoc]
  exact h

open OMA.S_oeis_a270111 in
lemma N_zero (m : ℕ) : N m 0 = 8 * 7 ^ m := by
  induction m with
  | zero =>
    unfold N pairsTotallingSeven
    simp
  | succ m ih =>
    rw [N_succ, ih]
    have h : (Finset.univ.filter
        (fun x : Fin (m + 1) → Fin 8 => pairsTotallingSeven m x + 1 = 0)) = ∅ := by
      apply Finset.filter_false_of_mem
      intro x _
      omega
    rw [h, Finset.card_empty]
    ring

open OMA.S_oeis_a270111 in
lemma N_one_zero : N 0 1 = 0 := by
  unfold N pairsTotallingSeven
  simp

open OMA.S_oeis_a270111 in
lemma N_one (m : ℕ) : N (m + 1) 1 = 8 * (m + 1) * 7 ^ m := by
  have hstep : ∀ j : ℕ, N (j + 1) 1 = 7 * N j 1 + 8 * 7 ^ j := by
    intro j
    rw [N_succ, ← N_zero j]
    congr 1
    unfold N
    congr 1
    ext x
    simp
  induction m with
  | zero =>
    rw [hstep 0, N_one_zero]
    norm_num
  | succ m ih =>
    rw [hstep (m + 1), ih]
    ring

open OMA.S_oeis_a270111 in
lemma a_succ (m : ℕ) : a (m + 1) = N m 1 := rfl

open OMA.S_oeis_a270111 in
lemma a_two (m : ℕ) : a (m + 2) = 8 * (m + 1) * 7 ^ m := by
  rw [show m + 2 = (m + 1) + 1 from rfl, a_succ, N_one]

open OMA.S_oeis_a270111 in
lemma a_one : a 1 = 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, a_succ, N_one_zero]

open OMA.S_oeis_a270111 in
lemma a_zero : a 0 = 0 := rfl

open OMA.S_oeis_a270111 in
lemma arec (m : ℕ) : (a (m + 3) : ℤ) = 14 * a (m + 2) - 49 * a (m + 1) := by
  rcases m with _ | m
  · rw [a_two 1, a_two 0, a_one]
    norm_num
  · rw [a_two (m + 2), a_two (m + 1), show m + 1 + 1 = m + 2 from rfl, a_two m]
    push_cast
    ring

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A270111Aux

open OMA.S_oeis_a270111 A270111Aux PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270111.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 from by omega, show m + 3 - 2 = m + 1 from by omega]
    exact arec m
  · have hD : ((1 - 7 * X) ^ 2 : PowerSeries ℚ) =
        C (1 : ℚ) * X ^ 0 + C (-14 : ℚ) * X ^ 1 + C (49 : ℚ) * X ^ 2 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : (8 * X ^ 2 : PowerSeries ℚ) = C (8 : ℚ) * X ^ 2 := by
      simp only [map_ofNat]
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 3 with hs | hs
    · have h2 := a_two 0
      interval_cases n <;> norm_num [a_zero, a_one, h2]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [if_pos (show 0 ≤ m + 3 by omega), if_pos (show 1 ≤ m + 3 by omega),
        if_pos (show 2 ≤ m + 3 by omega), if_neg (show ¬ (m + 3 = 2) by omega)]
      rw [show m + 3 - 0 = m + 3 from by omega, show m + 3 - 1 = m + 2 from by omega,
        show m + 3 - 2 = m + 1 from by omega]
      have h := arec m
      have hq : ((a (m + 3) : ℤ) : ℚ) = 14 * ((a (m + 2) : ℤ) : ℚ) - 49 * ((a (m + 1) : ℤ) : ℚ) := by
        exact_mod_cast h
      push_cast at hq
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases m with _ | m
    · rw [a_one]
      norm_num
    · rw [a_two m, show m + 1 + 1 - 2 = m from by omega, show m + 1 + 1 - 1 = m + 1 from by omega]
      ring

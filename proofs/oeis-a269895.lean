import OMAStatements.S_oeis_a269895
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A269895Aux

open OMA.S_oeis_a269895 in
lemma pairs_cons (m : ℕ) (c : Fin 7) (z : Fin (m + 1) → Fin 7) :
    pairsTotallingSix (m + 1) (Fin.cons c z) =
      (if (c : ℕ) + (z 0 : ℕ) = 6 then 1 else 0) + pairsTotallingSix m z := by
  unfold pairsTotallingSix
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  congr 1

open OMA.S_oeis_a269895 in
def S (m k : ℕ) (c : Fin 7) : ℕ :=
  ∑ z : Fin (m + 1) → Fin 7, if (z 0 = c ∧ pairsTotallingSix m z = k) then 1 else 0

open OMA.S_oeis_a269895 in
lemma S_succ (m k : ℕ) (c : Fin 7) : S (m + 1) k c =
    ∑ d : Fin 7, ∑ z : Fin (m + 1) → Fin 7,
      if (z 0 = d ∧ (if (c : ℕ) + (d : ℕ) = 6 then 1 else 0) + pairsTotallingSix m z = k)
        then 1 else 0 := by
  unfold S
  trans (∑ z : Fin (m + 1) → Fin 7,
    if ((if (c : ℕ) + (z 0 : ℕ) = 6 then 1 else 0) + pairsTotallingSix m z = k) then 1 else 0)
  · rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 2) => Fin 7)), Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    simp only [Fin.consEquiv_apply, Fin.cons_zero, ite_and]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    rw [show (Fin.consEquiv (fun _ : Fin (m + 2) => Fin 7)) (c, z) = Fin.cons c z from rfl,
      pairs_cons]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    simp only [ite_and]
    rw [Finset.sum_ite_eq]
    simp

lemma collapse (c : Fin 7) (A B : ℕ) :
    ∑ d : Fin 7, (if (c : ℕ) + (d : ℕ) = 6 then A else B) = A + 6 * B := by
  fin_cases c <;> simp [Fin.sum_univ_seven] <;> ring

open OMA.S_oeis_a269895 in
lemma S_zero (k : ℕ) (c : Fin 7) : S 0 k c = if k = 0 then 1 else 0 := by
  unfold S
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 7)).symm]
  have h : ∀ d : Fin 7, pairsTotallingSix 0 ((Equiv.funUnique (Fin 1) (Fin 7)).symm d) = 0 := by
    intro d
    unfold pairsTotallingSix
    simp
  simp only [h]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hk' : ¬ (0 = k) := fun e => hk e.symm
    simp [hk, hk']

open OMA.S_oeis_a269895 in
lemma S0 (m : ℕ) : ∀ c : Fin 7, S m 0 c = 6 ^ m := by
  induction m with
  | zero => intro c; rw [S_zero]; simp
  | succ m ih =>
    intro c
    rw [S_succ]
    have h : ∀ d : Fin 7, (∑ z : Fin (m + 1) → Fin 7,
        if (z 0 = d ∧ (if (c : ℕ) + (d : ℕ) = 6 then 1 else 0) + pairsTotallingSix m z = 0)
          then 1 else 0) = if (c : ℕ) + (d : ℕ) = 6 then 0 else 6 ^ m := by
      intro d
      by_cases hd : (c : ℕ) + (d : ℕ) = 6
      · simp [hd]
      · have e := ih d
        unfold S at e
        simp only [hd, if_false, zero_add]
        exact e
    simp only [h]
    rw [collapse]
    ring

open OMA.S_oeis_a269895 in
lemma S1 (m : ℕ) : ∀ c : Fin 7, 6 * S m 1 c = m * 6 ^ m := by
  induction m with
  | zero => intro c; rw [S_zero]; simp
  | succ m ih =>
    intro c
    rw [S_succ]
    have h : ∀ d : Fin 7, (∑ z : Fin (m + 1) → Fin 7,
        if (z 0 = d ∧ (if (c : ℕ) + (d : ℕ) = 6 then 1 else 0) + pairsTotallingSix m z = 1)
          then 1 else 0) = if (c : ℕ) + (d : ℕ) = 6 then 6 ^ m else S m 1 0 := by
      intro d
      by_cases hd : (c : ℕ) + (d : ℕ) = 6
      · have e := S0 m d
        unfold S at e
        simp only [hd, if_true]
        rw [← e]
        apply Finset.sum_congr rfl
        intro z _
        simp
      · have e1 := ih d
        have e2 := ih 0
        have e3 : S m 1 d = S m 1 0 := by omega
        simp only [hd, if_false, zero_add]
        exact e3
    simp only [h]
    rw [collapse]
    have e2 := ih 0
    rw [pow_succ]
    nlinarith [e2]

open OMA.S_oeis_a269895 in
lemma a_val (m : ℕ) : 6 * a (m + 1) = 7 * (m * 6 ^ m) := by
  have h : a (m + 1) = ∑ c : Fin 7, S m 1 c := by
    rw [a, Finset.card_filter]
    unfold S
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    simp only [ite_and]
    rw [Finset.sum_ite_eq]
    simp
  rw [h, Finset.mul_sum]
  simp only [S1]
  simp

open OMA.S_oeis_a269895 in
lemma a_rec (p : ℕ) : ((a (p + 3) : ℕ) : ℤ) = 12 * a (p + 2) - 36 * a (p + 1) := by
  have h3 : 6 * ((a (p + 2 + 1) : ℕ) : ℤ) = 7 * (((p + 2 : ℕ) : ℤ) * 6 ^ (p + 2)) := by
    exact_mod_cast a_val (p + 2)
  have h2 : 6 * ((a (p + 1 + 1) : ℕ) : ℤ) = 7 * (((p + 1 : ℕ) : ℤ) * 6 ^ (p + 1)) := by
    exact_mod_cast a_val (p + 1)
  have h1 : 6 * ((a (p + 1) : ℕ) : ℤ) = 7 * ((p : ℤ) * 6 ^ p) := by
    exact_mod_cast a_val p
  push_cast at h3 h2
  have key : 6 * ((a (p + 3) : ℕ) : ℤ) = 6 * (12 * a (p + 2) - 36 * a (p + 1)) := by
    linear_combination h3 - 12 * h2 + 36 * h1
  linarith

open OMA.S_oeis_a269895 in
lemma a_0 : ((a 0 : ℕ) : ℚ) = 0 := by
  have h : a 0 = 0 := rfl
  rw [h]; norm_num

open OMA.S_oeis_a269895 in
lemma a_1 : ((a 1 : ℕ) : ℚ) = 0 := by
  have h := a_val 0
  have h' : a 1 = 0 := by simpa using h
  rw [h']; norm_num

open OMA.S_oeis_a269895 in
lemma a_2 : ((a 2 : ℕ) : ℚ) = 7 := by
  have h := a_val 1
  have h' : a 2 = 7 := by norm_num at h; omega
  rw [h']; norm_num

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A269895Aux

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a269895 A269895Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a269895.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 3 := ⟨n - 3, by omega⟩
    simp only [show p + 3 - 1 = p + 2 by omega, show p + 3 - 2 = p + 1 by omega]
    exact a_rec p
  · have hD : ((1 - 6 * PowerSeries.X) ^ 2 : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-12) * PowerSeries.X ^ 1 + PowerSeries.C 36 * PowerSeries.X ^ 2 := by
      first | (simp only [map_one, map_ofNat, map_neg]; ring) | simp only [map_one, map_ofNat, map_neg]
    have hN : (7 * PowerSeries.X ^ 2 : PowerSeries ℚ) =
        PowerSeries.C 7 * PowerSeries.X ^ 2 := by
      first | (simp only [map_one, map_ofNat, map_neg]; ring) | simp only [map_one, map_ofNat, map_neg]
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | n
    · simp [a_0] <;> norm_num
    · simp [a_0, a_1] <;> norm_num
    · simp [a_0, a_1, a_2] <;> norm_num
    · have h := a_rec n
      have h' : ((a (n + 3) : ℕ) : ℚ) = 12 * a (n + 2) - 36 * a (n + 1) := by exact_mod_cast h
      simp
      linarith
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases m with _ | q
    · have h := a_val 0
      have h' : a 1 = 0 := by simpa using h
      simp [h']
    · have h := a_val (q + 1)
      rw [show q + 1 + 1 - 2 = q by omega, show q + 1 + 1 - 1 = q + 1 by omega]
      have key : 6 * a (q + 1 + 1) = 6 * (7 * 6 ^ q * (q + 1)) := by
        rw [h]; ring
      omega

import OMAStatements.S_oeis_a259290
import Mathlib.Tactic

namespace OMA.P_oeis_a259290

open OMA.S_oeis_a259290 PowerSeries

private abbrev adj (r1 r2 : Bool × Bool) : Bool := decide (validBlock r1.1 r1.2 r2.2 r2.1)

private def stepVec (v : Bool × Bool → ℤ) (r2 : Bool × Bool) : ℤ :=
  ∑ r1 : Bool × Bool, if adj r1 r2 then v r1 else 0

private abbrev isValidArr (n : ℕ) (A : Fin (n + 1) × Fin 2 → Bool) : Prop :=
  ∀ i : Fin n, validBlock (A (⟨i.1, by omega⟩, 0)) (A (⟨i.1, by omega⟩, 1))
    (A (⟨i.1 + 1, by omega⟩, 1)) (A (⟨i.1 + 1, by omega⟩, 0))

private def rowCount (n : ℕ) (r : Bool × Bool) : ℤ :=
  ∑ A : Fin (n + 1) × Fin 2 → Bool,
    if isValidArr n A ∧ (A (⟨n, Nat.lt_succ_self n⟩, 0), A (⟨n, Nat.lt_succ_self n⟩, 1)) = r
    then 1 else 0

private lemma A259290_eq_sum (n : ℕ) : (A259290 n : ℤ) = ∑ r : Bool × Bool, rowCount n r := by
  unfold A259290 rowCount; rw [Finset.sum_comm]
  rw [show ((Finset.univ.filter fun A : Fin (n + 1) × Fin 2 → Bool => isValidArr n A).card : ℤ) =
    ∑ A : Fin (n + 1) × Fin 2 → Bool, if isValidArr n A then 1 else 0 by simp]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : isValidArr n A
  · rw [if_pos hA, Finset.sum_eq_single (A (⟨n, Nat.lt_succ_self n⟩, 0), A (⟨n, Nat.lt_succ_self n⟩, 1))]
    · simp [hA]
    · intro r _ hne; simp [hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [if_neg hA]; exact (Finset.sum_eq_zero fun _ _ => by simp [hA]).symm

private lemma rowCount_zero : rowCount 0 = fun _ => 1 := funext fun r => by
  unfold rowCount
  rw [Finset.sum_eq_single (fun p : Fin 1 × Fin 2 => if p.2 = 0 then r.1 else r.2)]
  · simp
  · intro A _ hne; rw [if_neg]; rintro ⟨_, hr⟩; apply hne
    funext ⟨i, j⟩; fin_cases i; fin_cases j
    · exact congrArg Prod.fst hr
    · exact congrArg Prod.snd hr
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma rowCount_succ (n : ℕ) : rowCount (n + 1) = stepVec (rowCount n) := funext fun r => by
  let e : (Fin (n + 2) × Fin 2 → Bool) ≃ ((Fin (n + 1) × Fin 2 → Bool) × (Bool × Bool)) :=
    { toFun := fun A => (fun p => A (⟨p.1.1, by omega⟩, p.2), (A (⟨n + 1, Nat.lt_succ_self _⟩, 0), A (⟨n + 1, Nat.lt_succ_self _⟩, 1)))
      invFun := fun ⟨A', r'⟩ p => if h : p.1.1 < n + 1 then A' (⟨p.1.1, h⟩, p.2) else if p.2 = 0 then r'.1 else r'.2
      left_inv := fun A => funext fun ⟨i, j⟩ => by
        by_cases h : i.1 < n + 1
        · simp [h]
        · have hi : i = ⟨n + 1, Nat.lt_succ_self _⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
          subst hi; fin_cases j <;> simp
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun ⟨i, _⟩ => by simp [i.isLt]) (by simp) }
  unfold rowCount stepVec
  rw [Fintype.sum_equiv e _ (fun p =>
      if isValidArr n p.1 ∧ adj (p.1 (⟨n, Nat.lt_succ_self n⟩, 0), p.1 (⟨n, Nat.lt_succ_self n⟩, 1)) p.2 = true ∧ p.2 = r
      then (1 : ℤ) else 0) fun A => by
    simp only [e, Equiv.coe_fn_mk, decide_eq_true_eq]
    congr 1; refine propext ⟨fun ⟨hA, hr⟩ => ⟨fun i => hA ⟨i.1, by omega⟩, hA ⟨n, Nat.lt_succ_self n⟩, hr⟩,
      fun ⟨hA', hlast, hr⟩ => ⟨fun i => ?_, hr⟩⟩
    by_cases hi : i.1 < n
    · exact hA' ⟨i.1, hi⟩
    · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      subst hieq; exact hlast]
  rw [Fintype.sum_prod_type]
  have hr : ∀ A' : Fin (n + 1) × Fin 2 → Bool,
      (∑ r' : Bool × Bool, if isValidArr n A' ∧ adj (A' (⟨n, Nat.lt_succ_self n⟩, 0), A' (⟨n, Nat.lt_succ_self n⟩, 1)) r' = true ∧ r' = r then (1 : ℤ) else 0) =
      if isValidArr n A' ∧ adj (A' (⟨n, Nat.lt_succ_self n⟩, 0), A' (⟨n, Nat.lt_succ_self n⟩, 1)) r = true then 1 else 0 := fun A' => by
    rw [Finset.sum_eq_single r]; simp; (intro _ _ h; simp [h]); (intro h; exact (h (Finset.mem_univ _)).elim)
  simp_rw [hr]; symm
  calc ∑ r1 : Bool × Bool, (if adj r1 r = true then ∑ A' : Fin (n + 1) × Fin 2 → Bool,
          if isValidArr n A' ∧ (A' (⟨n, Nat.lt_succ_self n⟩, 0), A' (⟨n, Nat.lt_succ_self n⟩, 1)) = r1 then (1 : ℤ) else 0 else 0)
      = ∑ r1 : Bool × Bool, ∑ A' : Fin (n + 1) × Fin 2 → Bool,
          if isValidArr n A' ∧ (A' (⟨n, Nat.lt_succ_self n⟩, 0), A' (⟨n, Nat.lt_succ_self n⟩, 1)) = r1 ∧ adj r1 r = true then 1 else 0 :=
        Finset.sum_congr rfl fun r1 _ => by by_cases h : adj r1 r = true <;> simp [h]
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A' _ => ?_
        rw [Finset.sum_eq_single (A' (⟨n, Nat.lt_succ_self n⟩, 0), A' (⟨n, Nat.lt_succ_self n⟩, 1))]
        · simp
        · intro _ _ h; simp [h.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim

private lemma A259290_rec (n : ℕ) : (A259290 (n + 3) : ℤ) = A259290 (n + 2) + 4 * A259290 (n + 1) := by
  have hsym : ∀ k, rowCount k (false, true) = rowCount k (true, false) := fun k => by
    induction k with
    | zero => simp [rowCount_zero]
    | succ m ih => rw [rowCount_succ]; unfold stepVec; simp [Fintype.sum_prod_type, validBlock, ih]; ring
  have hrec : ∀ r, rowCount (n + 3) r = rowCount (n + 2) r + 4 * rowCount (n + 1) r := fun ⟨a, b⟩ => by
    rw [rowCount_succ (n + 2), rowCount_succ (n + 1), rowCount_succ n]
    unfold stepVec; cases a <;> cases b <;> simp [Fintype.sum_prod_type, validBlock, hsym n] <;> ring
  simp only [A259290_eq_sum, hrec, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem main_proof : type_of% @OMA.S_oeis_a259290.main := by
  have h1 : A259290 1 = 10 := by exact_mod_cast (by rw [A259290_eq_sum, rowCount_succ 0, rowCount_zero]; decide : (A259290 1 : ℤ) = 10)
  have h2 : A259290 2 = 26 := by exact_mod_cast (by rw [A259290_eq_sum, rowCount_succ 1, rowCount_succ 0, rowCount_zero]; decide : (A259290 2 : ℤ) = 26)
  refine ⟨?_, ?_⟩
  · set F : PowerSeries ℤ := mk fun n => if n = 0 then 0 else (A259290 n : ℤ)
    rw [show (1 - X - 4 * X ^ 2) * F = F - X ^ 1 * F - C 4 * (X ^ 2 * F) by
        change _ = F - X ^ 1 * F - (4 : PowerSeries ℤ) * (X ^ 2 * F); rw [pow_one]; ring,
      show 2 * (X : PowerSeries ℤ) * (5 + 8 * X) = C 10 * X + C 16 * X ^ 2 by
        change _ = (10 : PowerSeries ℤ) * X + (16 : PowerSeries ℤ) * X ^ 2; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X]
    by_cases hn2 : n ≤ 2
    · interval_cases n <;> simp [F, h1, h2]
    · simp only [F, coeff_mk, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
        show 1 ≤ n by omega, show 2 ≤ n by omega, show n - 1 ≠ 0 by omega, show n - 2 ≠ 0 by omega, ↓reduceIte, mul_zero, add_zero]
      have := A259290_rec (n - 3)
      simp only [show n - 3 + 3 = n by omega, show n - 3 + 2 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] at this
      linarith
  · intro n hn
    have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    suffices h : ∀ k : ℕ, (A259290 (k + 1) : ℝ) * Real.sqrt 17 =
        (2 : ℝ) ^ (1 - ((k + 1 : ℕ) : ℤ)) *
          ((1 - Real.sqrt 17) ^ (k + 1) * (-4 + Real.sqrt 17) + (1 + Real.sqrt 17) ^ (k + 1) * (4 + Real.sqrt 17)) by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact (eq_div_iff (by positivity : Real.sqrt 17 ≠ 0)).mpr (h k)
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | m
      · simp [h1]; ring
      · simp only [Nat.reduceAdd, h2, Nat.cast_ofNat, show (2 : ℝ) ^ ((1 : ℤ) - 2) = 1 / 2 by norm_num]
        linear_combination -Real.sqrt 17 * hs
      · have hrec : (A259290 (m + 3) : ℝ) = A259290 (m + 2) + 4 * A259290 (m + 1) := by exact_mod_cast A259290_rec m
        rw [hrec, add_mul, mul_assoc, ih (m + 1) (by omega), ih m (by omega),
          show (2 : ℝ) ^ (1 - ((m + 2 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (1 - ((m + 3 : ℕ) : ℤ)) by
            rw [show 1 - ((m + 2 : ℕ) : ℤ) = 1 + (1 - ((m + 3 : ℕ) : ℤ)) by omega, zpow_add₀ (by norm_num), zpow_one],
          show (2 : ℝ) ^ (1 - ((m + 1 : ℕ) : ℤ)) = 4 * (2 : ℝ) ^ (1 - ((m + 3 : ℕ) : ℤ)) by
            rw [show 1 - ((m + 1 : ℕ) : ℤ) = 2 + (1 - ((m + 3 : ℕ) : ℤ)) by omega, zpow_add₀ (by norm_num)]; norm_num]
        have hr1 : (1 - Real.sqrt 17) ^ 2 = 2 * (1 - Real.sqrt 17) + 16 := by linear_combination hs
        have hr2 : (1 + Real.sqrt 17) ^ 2 = 2 * (1 + Real.sqrt 17) + 16 := by linear_combination hs
        rw [show (1 - Real.sqrt 17) ^ (m + 3) = (1 - Real.sqrt 17) ^ (m + 1) * (1 - Real.sqrt 17) ^ 2 by rw [← pow_add],
          show (1 + Real.sqrt 17) ^ (m + 3) = (1 + Real.sqrt 17) ^ (m + 1) * (1 + Real.sqrt 17) ^ 2 by rw [← pow_add],
          pow_succ (1 - Real.sqrt 17) (m + 1), pow_succ (1 + Real.sqrt 17) (m + 1), hr1, hr2]
        ring

end OMA.P_oeis_a259290

theorem OMA.solution : type_of% @OMA.S_oeis_a259290.main := OMA.P_oeis_a259290.main_proof

import OMAStatements.S_oeis_a397345
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a397345

open PowerSeries OMA.S_oeis_a397345

private noncomputable def U : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).1
private noncomputable def L : PowerSeries ℤ := PowerSeries.mk fun n => (terms n).2
private noncomputable def E (F : PowerSeries (ZMod 2)) := X * derivative (ZMod 2) F

private lemma coeff_E (F : PowerSeries (ZMod 2)) (n : ℕ) : (E F).coeff n = (n : ZMod 2) * F.coeff n := by
  cases n with
  | zero => simp [E]
  | succ n => rw [E, coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private lemma pair_rule (n : ℕ) :
    terms n = (let s := (U * L).coeff n
               let u := (if n = 1 then 1 else 0) + 5 * (n : ℤ) * s
               (u, (n : ℤ) * u - s)) := by
  have h0 : terms 0 = (0, 0) := by rw [terms]; simp
  by_cases hn : n = 0
  · subst n; simp [h0, U, L, coeff_zero_eq_constantCoeff]
  · conv_lhs => rw [terms]
    rw [if_neg hn]; dsimp only
    congr 1; all_goals
      have htr : ((PowerSeries.mk fun k => if _h : k < n then (terms k).1 else 0) *
          (PowerSeries.mk fun k => if _h : k < n then (terms k).2 else 0)).coeff n = (U * L).coeff n := by
        rw [coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
        have := Finset.mem_antidiagonal.mp hij
        simp only [U, L, coeff_mk]
        by_cases hi : i < n <;> by_cases hj : j < n
        · simp [hi, hj]
        · simp [show i = 0 by omega, h0]
        · simp [hi, show j = 0 by omega, h0]
        · omega
      try rw [htr]

private lemma reduced_eq :
    series.map (Int.castRingHom (ZMod 2)) = 1 + X * (series.map (Int.castRingHom (ZMod 2))) ^ 2 := by
  let φ := Int.castRingHom (ZMod 2)
  let u := U.map φ
  let l := L.map φ
  have hE2 : ∀ F, E (E F) = E F := fun F => by
    ext n; rw [coeff_E, coeff_E, ← mul_assoc, ← pow_two, ZMod.pow_card]
  have hu : u = X + E (u * l) := by
    ext n
    have h := congrArg (fun p : ℤ × ℤ => φ p.1) (pair_rule n)
    dsimp only at h
    rw [map_add, coeff_X, coeff_E, ← map_mul, coeff_map, coeff_map]
    simp only [U, coeff_mk, map_add, map_mul, map_natCast,
      show φ 5 = 1 by decide, one_mul, apply_ite φ, map_one, map_zero] at h ⊢
    exact h
  have hl : E u = (1 + u) * l := by
    ext n
    have h := congrArg (fun p : ℤ × ℤ => φ ((n : ℤ) * p.1 - p.2)) (pair_rule n)
    dsimp only at h
    rw [coeff_E, add_mul, one_mul, map_add, ← map_mul, coeff_map, coeff_map, coeff_map]
    simp only [U, L, coeff_mk, map_sub, map_mul, map_natCast] at h ⊢
    linear_combination h
  have eu : E u = u := calc
    E u = E (X + E (u * l)) := congrArg E hu
    _ = X + E (u * l) := by
      simp only [E, map_add, mul_add, derivative_X, mul_one]; exact congrArg (X + ·) (hE2 _)
    _ = u := hu.symm
  have fac : u = (1 + u) * l := eu.symm.trans hl
  have el : E l = X := by
    have h : u * l = u - l := by linear_combination -fac
    have h1 := hu; rw [h] at h1
    simp only [E, map_sub, mul_sub] at h1
    change u = X + (E u - E l) at h1
    rw [eu] at h1; linear_combination h1
  have hd : E u = E u * l + (1 + u) * E l := by
    have := congrArg E fac
    simp only [E, Derivation.leibniz, smul_eq_mul, map_add, derivative_one, zero_add] at this ⊢
    linear_combination this
  rw [eu, el] at hd
  have shifted : l = (1 + u) * X := by linear_combination hd - fac
  rw [shifted] at fac
  have cat : 1 + u = 1 + X * (1 + u) ^ 2 := by linear_combination fac
  simpa only [series, map_add, map_one, u, U] using cat

theorem main_proof (n : ℕ) : Odd (series.coeff n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  let F := series.map (Int.castRingHom (ZMod 2))
  have hF : F = 1 + X * F ^ 2 := reduced_eq
  have hsq : F ^ 2 = expand 2 (by decide) F := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm
  have hsupp : ∀ n : ℕ, F.coeff n ≠ 0 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · cases m with
        | zero =>
          have f0 : F.coeff 0 = 1 := by simpa [coeff_one] using congrArg (coeff 0) hF
          simpa [f0] using (⟨0, rfl⟩ : ∃ k, 1 = 2 ^ k)
        | succ j =>
          have he := congrArg (coeff ((2 * j + 1) + 1)) hF
          rw [map_add, coeff_one, if_neg (by omega), zero_add, coeff_succ_X_mul, hsq,
            coeff_expand_of_not_dvd 2 (by decide) F (by omega)] at he
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, he]
          refine ⟨fun h => (h rfl).elim, fun ⟨k, hk⟩ => ?_⟩
          cases k with
          | zero => simp at hk
          | succ k => rw [pow_succ] at hk; omega
      · have ho := congrArg (coeff (2 * m + 1)) hF
        simp only [map_add, coeff_one, if_neg (show 2 * m + 1 ≠ 0 by omega), zero_add,
          coeff_succ_X_mul, hsq, coeff_expand_mul] at ho
        rw [ho, ih m (by omega)]
        refine ⟨fun ⟨k, hk⟩ => ⟨k + 1, by rw [pow_succ]; omega⟩, fun ⟨k, hk⟩ => ?_⟩
        cases k with
        | zero => simp at hk
        | succ k => rw [pow_succ] at hk; exact ⟨k, by omega⟩
  have h := hsupp n
  rw [coeff_map, ne_eq] at h
  change ¬ ((series.coeff n : ℤ) : ZMod 2) = 0 ↔ _ at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  change ¬ (2 : ℤ) ∣ series.coeff n ↔ _ at h
  rwa [← even_iff_two_dvd, Int.not_even_iff_odd] at h

end OMA.P_oeis_a397345

theorem OMA.solution : type_of% @OMA.S_oeis_a397345.main := OMA.P_oeis_a397345.main_proof

import OMAStatements.S_oeis_a230218
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a230218

open PowerSeries OMA.S_oeis_a230218
open scoped Classical

private lemma power_diff {R : Type*} [CommRing R] (F G : PowerSeries R)
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1) (n r : ℕ)
    (hag : ∀ k < n, F.coeff k = G.coeff k) :
    (F ^ r).coeff n - (G ^ r).coeff n = (r : R) * (F.coeff n - G.coeff n) := by
  obtain ⟨T, hT⟩ : (X : PowerSeries R) ^ n ∣ F - G := X_pow_dvd_iff.mpr fun k hk => by simp [hag k hk]
  have shift : ∀ U : PowerSeries R, (X ^ n * U).coeff n = U.constantCoeff := fun U => by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U n 0
  have hfac : F ^ r - G ^ r = X ^ n * (T * ∑ i ∈ Finset.range r, F ^ i * G ^ (r - 1 - i)) := by
    rw [← (Commute.all F G).mul_geom_sum₂ r, hT, mul_assoc]
  rw [← map_sub, hfac, shift, map_mul, show T.constantCoeff = F.coeff n - G.coeff n by rw [← map_sub, hT, shift],
    mul_comm]
  simp [hF, hG]

private lemma source_diag (n : ℕ) (hn : 1 < n) :
    ((PowerSeries.mk a) ^ (n ^ 2 + n + 1)).coeff n = 0 := by
  let P : PowerSeries ℤ := PowerSeries.mk fun k => if k < n then a k else 0
  let r := n ^ 2 + n + 1
  have ha0 : a 0 = 1 := by rw [a]; decide
  have hdiff := power_diff (PowerSeries.mk a) P (by simp [ha0]) (by simp [P, ha0, show 0 < n by omega])
    n r (fun k hk => by simp [P, hk])
  have hdiv : ((n : ℤ) ^ 2 + n + 1) ∣ (P ^ r).coeff n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd := congrArg (coeff m) (derivative_pow P r)
    rw [coeff_derivative, mul_assoc, show (r : PowerSeries ℤ) = C (r : ℤ) by simp, coeff_C_mul] at hd
    refine ⟨(P ^ r).coeff (m + 1) - ((m : ℤ) + 2) * (P ^ (r - 1) * derivative ℤ P).coeff m, ?_⟩
    dsimp only [r] at hd ⊢; push_cast at hd ⊢; linear_combination -((m : ℤ) + 2) * hd
  have hrec : a n = -((P ^ r).coeff n) / ((n : ℤ) ^ 2 + n + 1) := by
    conv_lhs => rw [a]
    simp only [show ¬n < 2 by omega, ↓reduceIte]; rfl
  have hex := Int.ediv_mul_cancel (dvd_neg.mpr hdiv)
  rw [coeff_mk, show P.coeff n = 0 by simp [P], sub_zero, show (r : ℤ) = (n : ℤ) ^ 2 + n + 1 by simp [r],
    hrec, mul_comm] at hdiff
  change (-((P ^ r).coeff n) / _ * _) = -((P ^ r).coeff n) at hex
  rw [hex] at hdiff; dsimp only [r] at hdiff; omega

private noncomputable def B : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if n = 0 ∨ ∃ k : ℕ, n = 2 ^ k then 1 else 0

private lemma sq_even (F : PowerSeries (ZMod 2)) (m : ℕ) : (F ^ 2).coeff (2 * m) = F.coeff m := by
  have h : F ^ 2 = expand 2 (by decide) F := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm
  rw [h, coeff_expand_mul]

private lemma sq_odd (F : PowerSeries (ZMod 2)) (m : ℕ) : (F ^ 2).coeff (2 * m + 1) = 0 := by
  have h : F ^ 2 = expand 2 (by decide) F := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm
  rw [h]; exact coeff_expand_of_not_dvd 2 (by decide) F (by omega)

private lemma b_odd_pow (e : ℕ) : B ^ (2 * e + 1) = (B ^ (e + 1)) ^ 2 + X * (B ^ e) ^ 2 := by
  have hB : B = B ^ 2 + X := by
    ext n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have h : (2 * m = 0 ∨ ∃ k : ℕ, 2 * m = 2 ^ k) ↔ (m = 0 ∨ ∃ k : ℕ, m = 2 ^ k) :=
        ⟨fun h => h.elim (fun hz => Or.inl (by omega)) fun ⟨k, hk⟩ => by
          cases k with | zero => simp at hk | succ k => rw [pow_succ] at hk; exact Or.inr ⟨k, by omega⟩,
         fun h => h.elim (fun hz => Or.inl (by omega)) fun ⟨k, hk⟩ => Or.inr ⟨k + 1, by rw [pow_succ]; omega⟩⟩
      rw [map_add, sq_even, coeff_X, if_neg (by omega), add_zero]
      simp only [B, coeff_mk, h]
    · have h : (2 * m + 1 = 0 ∨ ∃ k : ℕ, 2 * m + 1 = 2 ^ k) ↔ m = 0 :=
        ⟨fun h => h.elim (fun hz => by omega) fun ⟨k, hk⟩ => by
          cases k with | zero => simp at hk; omega | succ k => rw [pow_succ] at hk; omega,
         fun hm => Or.inr ⟨0, by omega⟩⟩
      rw [map_add, sq_odd, coeff_X, zero_add]
      simp only [B, coeff_mk, h, show (2 * m + 1 = 1) ↔ m = 0 by omega]
  calc B ^ (2 * e + 1) = B * (B ^ e) ^ 2 := by rw [pow_succ, Nat.mul_comm 2 e, pow_mul, mul_comm]
    _ = (B ^ 2 + X) * (B ^ e) ^ 2 := congrArg (· * (B ^ e) ^ 2) hB
    _ = _ := by rw [pow_succ B e, mul_pow]; ring

private lemma diag_odd (m q : ℕ) (hm : 0 < m) (hq : Odd q) : (B ^ (m * q + 1)).coeff m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * j * q + 1 = 2 * (j * q) + 1 by ring, b_odd_pow, map_add, sq_even]
      cases j with
      | zero => omega
      | succ j =>
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, coeff_succ_X_mul, sq_odd, add_zero]
        exact ih (j + 1) (by omega) (by omega)
    · obtain ⟨t, rfl⟩ := hq
      rw [show (2 * j + 1) * (2 * t + 1) + 1 = (2 * j * t + j + t + 1) * 2 by ring, pow_mul, sq_odd]

theorem main_proof (n : ℕ) (hn : 0 < n) : Odd (a n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  let F := (PowerSeries.mk a).map (Int.castRingHom (ZMod 2))
  have ha0 : a 0 = 1 := by rw [a]; decide
  have ha1 : a 1 = 1 := by rw [a]; decide
  have hFB : F = B := by
    have f0 : F.constantCoeff = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [F, coeff_map, ha0]
    have b0 : B.constantCoeff = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [B]
    ext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : 1 < k
      · let r := k ^ 2 + k + 1
        have hF : (F ^ r).coeff k = 0 := by rw [← map_pow, coeff_map, source_diag k hk, map_zero]
        have hBd : (B ^ r).coeff k = 0 := by
          rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
          · rw [show r = 2 * m * (2 * m + 1) + 1 by dsimp [r]; ring]
            exact diag_odd _ _ (by omega) ⟨m, rfl⟩
          · rw [show r = 2 * (m * (2 * (m + 1) + 1) + 1) + 1 by dsimp [r]; ring,
              b_odd_pow, map_add, sq_odd, coeff_succ_X_mul, sq_even, zero_add]
            exact diag_odd _ _ (by omega) ⟨m + 1, rfl⟩
        have hr : (r : ZMod 2) = 1 := by
          rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩ <;> simp [r, hm, show (2 : ZMod 2) = 0 by decide]
          decide
        have hd := power_diff F B f0 b0 k r ih
        rw [hF, hBd, sub_self, hr, one_mul] at hd
        exact sub_eq_zero.mp hd.symm
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · simpa [coeff_zero_eq_constantCoeff] using f0.trans b0.symm
        · simp [F, B, coeff_map, ha1]; exact ⟨0, rfl⟩
  have hc := congrArg (coeff n) hFB
  rw [coeff_map, coeff_mk] at hc
  simp only [B, coeff_mk, Nat.ne_of_gt hn, false_or] at hc
  change (a n : ZMod 2) = _ at hc
  have he : (a n : ZMod 2) ≠ 0 ↔ ∃ k : ℕ, n = 2 ^ k := by rw [hc]; split_ifs <;> simp_all
  rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at he
  change ¬ (2 : ℤ) ∣ a n ↔ _ at he
  rwa [← even_iff_two_dvd, Int.not_even_iff_odd] at he

end OMA.P_oeis_a230218

theorem OMA.solution : type_of% @OMA.S_oeis_a230218.main := OMA.P_oeis_a230218.main_proof

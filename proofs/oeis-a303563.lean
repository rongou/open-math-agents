import OMAStatements.S_oeis_a303563
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open PowerSeries
open scoped Classical

namespace OMA.P_oeis_a303563

open OMA.S_oeis_a303563

private lemma pow_diff {R : Type*} [CommRing R] (F G : PowerSeries R)
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1) (n r : ℕ)
    (hag : ∀ k < n, F.coeff k = G.coeff k) :
    (F ^ r).coeff n - (G ^ r).coeff n = (r : R) * (F.coeff n - G.coeff n) := by
  obtain ⟨T, hT⟩ : (X : PowerSeries R) ^ n ∣ F - G := X_pow_dvd_iff.mpr fun k hk => by simp [hag k hk]
  have shift (U : PowerSeries R) : (X ^ n * U).coeff n = U.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U n 0
  rw [← map_sub, ← (Commute.all F G).mul_geom_sum₂ r, hT, mul_assoc, shift, map_mul,
    show constantCoeff (∑ i ∈ Finset.range r, F ^ i * G ^ (r - 1 - i)) = (r : R) by simp [hF, hG],
    show F.coeff n - G.coeff n = T.constantCoeff by rw [← map_sub, hT, shift], mul_comm]

private lemma source_diag (n : ℕ) (hn : 1 < n) :
    ((mk recipCoeff) ^ (n ^ 2 + n + 1)).coeff n = 0 := by
  let P : PowerSeries ℤ := mk fun k => if k < n then recipCoeff k else 0
  let r := n ^ 2 + n + 1
  have h0 : recipCoeff 0 = 1 := by rw [recipCoeff]; decide
  have hdiff := pow_diff (mk recipCoeff) P (by simp [h0]) (by simp [P, h0, show 0 < n by omega]) n r (fun k hk => by simp [P, hk])
  have hdiv : ((n : ℤ) ^ 2 + n + 1) ∣ (P ^ r).coeff n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd := congrArg (coeff (R := ℤ) m) (derivative_pow P r)
    rw [coeff_derivative, mul_assoc, show (r : PowerSeries ℤ) = C (r : ℤ) by simp, coeff_C_mul] at hd
    refine ⟨(P ^ r).coeff (m + 1) - ((m : ℤ) + 2) * (P ^ (r - 1) * derivative ℤ P).coeff m, ?_⟩
    dsimp [r] at hd ⊢; push_cast at hd ⊢; linear_combination -((m : ℤ) + 2) * hd
  have hrec : recipCoeff n = -((P ^ r).coeff n) / ((n : ℤ) ^ 2 + n + 1) := by
    conv_lhs => rw [recipCoeff]
    simp [P, r, show ¬n < 2 by omega]; rfl
  have hex := Int.ediv_mul_cancel (dvd_neg.mpr hdiv)
  rw [coeff_mk, show P.coeff n = 0 by simp [P], sub_zero, show (r : ℤ) = (n : ℤ) ^ 2 + n + 1 by simp [r],
    hrec, mul_comm] at hdiff
  change ((mk recipCoeff) ^ r).coeff n = 0
  change (-((P ^ r).coeff n) / _ * _) = -((P ^ r).coeff n) at hex
  rw [hex] at hdiff; omega

private lemma sq_exp (F : PowerSeries (ZMod 2)) : F ^ 2 = expand 2 (by decide) F := by
  simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm

private noncomputable def B : PowerSeries (ZMod 2) :=
  mk fun n => if n = 0 ∨ ∃ k : ℕ, n = 2 ^ k then 1 else 0

private lemma b_eq : B = B ^ 2 + X := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [map_add, sq_exp, coeff_expand_mul, coeff_X, if_neg (by omega), add_zero]
    simp only [B, coeff_mk]
    have h : (2 * m = 0 ∨ ∃ k : ℕ, 2 * m = 2 ^ k) ↔ (m = 0 ∨ ∃ k : ℕ, m = 2 ^ k) := by
      refine ⟨fun h => h.elim (fun h0 => Or.inl (by omega)) fun ⟨k, hk⟩ => ?_,
        fun h => h.elim (fun h0 => Or.inl (by omega)) fun ⟨k, hk⟩ => Or.inr ⟨k + 1, by rw [pow_succ', hk]⟩⟩
      rcases k with _ | k
      · simp at hk
      · rw [pow_succ'] at hk; exact Or.inr ⟨k, by omega⟩
    simp only [h]
  · rw [map_add, sq_exp, coeff_expand_of_not_dvd (h := by omega), zero_add, coeff_X]
    simp only [B, coeff_mk]
    have h : (2 * m + 1 = 0 ∨ ∃ k : ℕ, 2 * m + 1 = 2 ^ k) ↔ 2 * m + 1 = 1 := by
      refine ⟨fun h => h.elim (fun h0 => by omega) fun ⟨k, hk⟩ => ?_, fun h => Or.inr ⟨0, h⟩⟩
      rcases k with _ | k
      · exact hk
      · rw [pow_succ'] at hk; omega
    simp only [h]

private lemma odd_pow (e : ℕ) : B ^ (2 * e + 1) = (B ^ (e + 1)) ^ 2 + X * (B ^ e) ^ 2 := by
  calc B ^ (2 * e + 1) = B * (B ^ e) ^ 2 := by rw [pow_succ, Nat.mul_comm 2 e, pow_mul, mul_comm]
    _ = (B ^ 2 + X) * (B ^ e) ^ 2 := congrArg (· * (B ^ e) ^ 2) b_eq
    _ = _ := by rw [pow_succ B e, mul_pow]; ring

private lemma diag_odd (m q : ℕ) (hm : 0 < m) (hq : Odd q) : (B ^ (m * q + 1)).coeff m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * j * q + 1 = 2 * (j * q) + 1 by ring, odd_pow, map_add, sq_exp, coeff_expand_mul]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega, coeff_succ_X_mul, sq_exp,
        coeff_expand_of_not_dvd (h := by omega), add_zero]
      exact ih (j' + 1) (by omega) (by omega)
    · obtain ⟨t, rfl⟩ := hq
      rw [show (2 * j + 1) * (2 * t + 1) + 1 = (2 * j * t + j + t + 1) * 2 by ring, pow_mul, sq_exp]
      exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

theorem parity (n : ℕ) : Odd (series.coeff n) ↔ ∃ k : ℕ, n = 2 ^ k - 1 := by
  have hid : (mk recipCoeff).map (Int.castRingHom (ZMod 2)) = B := by
    let F := (mk recipCoeff).map (Int.castRingHom (ZMod 2))
    have h0 : recipCoeff 0 = 1 := by rw [recipCoeff]; decide
    have h1 : recipCoeff 1 = -1 := by rw [recipCoeff]; decide
    have f0 : F.constantCoeff = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [F, coeff_map, h0]
    have b0 : B.constantCoeff = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [B]
    change F = B; ext m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | r
      · simpa [coeff_zero_eq_constantCoeff] using f0.trans b0.symm
      · simp [F, B, coeff_map, h1, show ∃ k : ℕ, 1 = 2 ^ k from ⟨0, rfl⟩]
      · set m := r + 2
        have hF : (F ^ (m ^ 2 + m + 1)).coeff m = 0 := by
          dsimp [F]; rw [← map_pow, coeff_map, source_diag m (by omega), map_zero]
        have hB : (B ^ (m ^ 2 + m + 1)).coeff m = 0 := by
          rcases Nat.even_or_odd' m with ⟨j, hm | hm⟩
          · rw [hm, show (2 * j) ^ 2 + 2 * j + 1 = 2 * j * (2 * j + 1) + 1 by ring]
            exact diag_odd _ _ (by omega) ⟨j, rfl⟩
          · rw [hm, show (2 * j + 1) ^ 2 + (2 * j + 1) + 1 = 2 * (j * (2 * (j + 1) + 1) + 1) + 1 by ring,
              odd_pow, map_add, sq_exp, coeff_expand_of_not_dvd (h := by omega), coeff_succ_X_mul, sq_exp,
              coeff_expand_mul, zero_add]
            exact diag_odd _ _ (by omega) ⟨j + 1, rfl⟩
        have hr : ((m ^ 2 + m + 1 : ℕ) : ZMod 2) = 1 := by
          rcases Nat.even_or_odd' m with ⟨j, hm | hm⟩ <;> simp [hm, show (2 : ZMod 2) = 0 by decide]; decide
        have hd := pow_diff F B f0 b0 m (m ^ 2 + m + 1) ih
        rw [hF, hB, sub_self, hr, one_mul] at hd; exact sub_eq_zero.mp hd.symm
  let A := series.map (Int.castRingHom (ZMod 2))
  have hinv : A * B = 1 := by
    have hp : series * mk recipCoeff = 1 := by
      apply invOfUnit_mul; simp [show recipCoeff 0 = 1 by rw [recipCoeff]; decide]
    rw [← hid]; dsimp [A]; rw [← map_mul, hp, map_one]
  have hshift : X * A = 1 - B := by
    have hx : (X : PowerSeries (ZMod 2)) = B * (1 - B) := by linear_combination -b_eq
    calc X * A = (A * B) * (1 - B) := by rw [hx]; ring
      _ = 1 - B := by rw [hinv, one_mul]
  have hc := congrArg (coeff (R := ZMod 2) (n + 1)) hshift
  rw [coeff_succ_X_mul, map_sub, coeff_one, if_neg (by omega), zero_sub] at hc
  simp only [B, coeff_mk, Nat.succ_ne_zero, false_or] at hc
  rw [← ZMod.intCast_eq_one_iff_odd]
  change A.coeff n = 1 ↔ _
  rw [hc]; split_ifs with h
  · exact ⟨fun _ => let ⟨k, hk⟩ := h; ⟨k, by omega⟩, fun _ => by decide⟩
  · refine ⟨fun h0 => absurd h0 (by decide), fun ⟨k, hk⟩ => absurd ⟨k, ?_⟩ h⟩
    have := Nat.pow_pos (a := 2) (n := k) (by decide); omega

end OMA.P_oeis_a303563

theorem OMA.solution : type_of% @OMA.S_oeis_a303563.main := OMA.P_oeis_a303563.parity

import OMAStatements.S_oeis_a229044
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open PowerSeries
open scoped Classical

namespace OMA.P_oeis_a229044

open OMA.S_oeis_a229044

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

private lemma deriv_diff {R : Type*} [CommRing R] (F G : PowerSeries R)
    (hG : G.constantCoeff = 1) (n r : ℕ)
    (hag : ∀ k < n + 1, F.coeff k = G.coeff k) :
    (F ^ r * derivative R F).coeff n - (G ^ r * derivative R G).coeff n =
      ((n : R) + 1) * (F.coeff (n + 1) - G.coeff (n + 1)) := by
  obtain ⟨T, hT⟩ : (X : PowerSeries R) ^ (n + 1) ∣ F - G := X_pow_dvd_iff.mpr fun k hk => by simp [hag k hk]
  obtain ⟨U, hU⟩ := sub_dvd_pow_sub_pow F G r
  have shift (m : ℕ) (V : PowerSeries R) : (X ^ m * V).coeff m = V.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul V m 0
  let W : PowerSeries R := ((n : PowerSeries R) + 1) * T + X * derivative R T
  have hd : derivative R F - derivative R G = X ^ n * W := by
    rw [← map_sub, hT, Derivation.leibniz, Derivation.leibniz_pow, derivative_X]
    simp only [W, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; push_cast; ring
  have hfac : F ^ r * derivative R F - G ^ r * derivative R G =
      X ^ n * (X * T * U * derivative R F + G ^ r * W) := by
    rw [hT] at hU; linear_combination (derivative R F) * hU + G ^ r * hd
  rw [← map_sub, hfac, shift, show F.coeff (n + 1) - G.coeff (n + 1) = T.constantCoeff by rw [← map_sub, hT, shift]]
  simp [W, hG]

private lemma source_cond (n : ℕ) (hn : 0 < n) : ((mk a) ^ (n ^ 2)).coeff (n + 1) = 0 := by
  let P : PowerSeries ℤ := mk fun k => if k < n + 1 then a k else 0
  let r := n ^ 2
  have h0 : a 0 = 1 := by rw [a]; decide
  have hdiff := pow_diff (mk a) P (by simp [h0]) (by simp [P, h0]) (n + 1) r (fun k hk => by simp only [P, coeff_mk, if_pos hk])
  have hdiv : ((n : ℤ) ^ 2) ∣ (P ^ r).coeff (n + 1) := by
    have hd := congrArg (coeff (R := ℤ) n) (derivative_pow P r)
    rw [coeff_derivative, mul_assoc, show (r : PowerSeries ℤ) = C (r : ℤ) by simp, coeff_C_mul] at hd
    refine ⟨(P ^ r).coeff (n + 1) - ((n : ℤ) - 1) * (P ^ (r - 1) * derivative ℤ P).coeff n, ?_⟩
    dsimp [r] at hd ⊢; push_cast at hd ⊢; linear_combination -((n : ℤ) - 1) * hd
  have hrec : a (n + 1) = -((P ^ r).coeff (n + 1)) / ((n : ℤ) ^ 2) := by
    conv_lhs => rw [a]
    simp [P, r, show ¬n + 1 < 2 by omega]; rfl
  have hex := Int.ediv_mul_cancel (dvd_neg.mpr hdiv)
  rw [coeff_mk, show P.coeff (n + 1) = 0 by simp [P], sub_zero, show (r : ℤ) = (n : ℤ) ^ 2 by simp [r],
    hrec, mul_comm] at hdiff
  change ((mk a) ^ r).coeff (n + 1) = 0
  change (-((P ^ r).coeff (n + 1)) / _ * _) = -((P ^ r).coeff (n + 1)) at hex
  rw [hex] at hdiff; omega

private lemma sq_exp (F : PowerSeries (ZMod 2)) : F ^ 2 = expand 2 (by decide) F := by
  simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm

private noncomputable def D : PowerSeries (ZMod 2) :=
  mk fun n => if ∃ k : ℕ, n + 1 = 2 ^ k then 1 else 0

private lemma d_eq : D = 1 + X * D ^ 2 := by
  ext n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases m with _ | m
    · simp [D]; exact ⟨0, rfl⟩
    · rw [map_add, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul, sq_exp,
        coeff_expand_of_not_dvd (h := by omega), coeff_one, if_neg (by omega), add_zero]
      simp only [D, coeff_mk]
      rw [if_neg]; rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp at hk
      · rw [pow_succ'] at hk; omega
  · rw [map_add, coeff_succ_X_mul, sq_exp, coeff_expand_mul, coeff_one, if_neg (by omega), zero_add]
    simp only [D, coeff_mk]
    have h : (∃ k, 2 * m + 1 + 1 = 2 ^ k) ↔ ∃ k, m + 1 = 2 ^ k := by
      refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ⟨k + 1, by rw [pow_succ']; omega⟩⟩
      rcases k with _ | k
      · simp at hk
      · rw [pow_succ'] at hk; exact ⟨k, by omega⟩
    simp only [h]

private lemma odd_pow_even (e m : ℕ) : (D ^ (2 * e + 1)).coeff (2 * m) = (D ^ e).coeff m := by
  have hop : D ^ (2 * e + 1) = (D ^ e) ^ 2 + X * (D ^ (e + 1)) ^ 2 := by
    calc D ^ (2 * e + 1) = D * (D ^ e) ^ 2 := by rw [pow_succ, Nat.mul_comm 2 e, pow_mul, mul_comm]
      _ = (1 + X * D ^ 2) * (D ^ e) ^ 2 := congrArg (· * (D ^ e) ^ 2) d_eq
      _ = _ := by rw [pow_succ D e, mul_pow]; ring
  rw [hop, map_add, sq_exp, coeff_expand_mul]
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul, sq_exp,
      coeff_expand_of_not_dvd (h := by omega), add_zero]

private lemma diag_even (m c : ℕ) (hm : 0 < m) (hc : Even c) : (D ^ (m * c)).coeff m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [show 2 * j * c = (j * c) * 2 by ring, pow_mul, sq_exp, coeff_expand_mul]
      exact ih j (by omega) (by omega)
    · obtain ⟨t, rfl⟩ := hc
      rw [show (2 * j + 1) * (t + t) = ((2 * j + 1) * t) * 2 by ring, pow_mul, sq_exp]
      exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

theorem parity (n : ℕ) : Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  have hd_deriv : derivative (ZMod 2) D = D ^ 2 := by
    ext m; rw [coeff_derivative]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · rw [sq_exp, coeff_expand_mul, show ((2 * j : ℕ) : ZMod 2) = 0 by rw [Nat.cast_mul]; exact mul_eq_zero_of_left (by decide) _]
      simp only [zero_add, mul_one, D, coeff_mk]
      have h : (∃ k, 2 * j + 1 + 1 = 2 ^ k) ↔ ∃ k, j + 1 = 2 ^ k := by
        refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ⟨k + 1, by rw [pow_succ']; omega⟩⟩
        rcases k with _ | k
        · simp at hk
        · rw [pow_succ'] at hk; exact ⟨k, by omega⟩
      simp only [h]
    · rw [sq_exp, coeff_expand_of_not_dvd (h := by omega),
        show ((2 * j + 1 : ℕ) : ZMod 2) + 1 = 0 by push_cast; simp [show (2 : ZMod 2) = 0 by decide]; decide, mul_zero]
  have hid : (mk a).map (Int.castRingHom (ZMod 2)) = D := by
    let F := (mk a).map (Int.castRingHom (ZMod 2))
    have h0 : a 0 = 1 := by rw [a]; decide
    have h1 : a 1 = 1 := by rw [a]; decide
    have f0 : F.constantCoeff = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [F, coeff_map, h0]
    have d0 : D.constantCoeff = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [D]; exact ⟨0, rfl⟩
    change F = D; ext m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | r
      · simpa [coeff_zero_eq_constantCoeff] using f0.trans d0.symm
      · simp [F, D, coeff_map, h1]; exact ⟨1, rfl⟩
      · set k := r + 1
        rcases Nat.even_or_odd' k with ⟨j, hk | hk⟩
        · have hsd : ((mk a) ^ (k ^ 2 - 1) * derivative ℤ (mk a)).coeff k = 0 := by
            have hd := congrArg (coeff (R := ℤ) k) (derivative_pow (mk a) (k ^ 2))
            rw [coeff_derivative, source_cond k (by omega), mul_assoc,
              show ((k ^ 2 : ℕ) : PowerSeries ℤ) = C ((k ^ 2 : ℕ) : ℤ) by simp, coeff_C_mul, zero_mul] at hd
            exact (mul_eq_zero.mp hd.symm).resolve_left (by positivity)
          have hmd : (derivative ℤ (mk a)).map (Int.castRingHom (ZMod 2)) = derivative (ZMod 2) F := by
            ext i; simp [F, coeff_derivative, coeff_map]
          have hF : (F ^ (k ^ 2 - 1) * derivative (ZMod 2) F).coeff k = 0 := by
            dsimp [F]; rw [← hmd, ← map_pow, ← map_mul, coeff_map, hsd, map_zero]
          have hD : (D ^ (k ^ 2 - 1) * derivative (ZMod 2) D).coeff k = 0 := by
            rw [hk, hd_deriv, ← pow_add, show (2 * j) ^ 2 - 1 + 2 = 2 * (j * (2 * j)) + 1 by
              have : 1 ≤ (2 * j) ^ 2 := Nat.one_le_pow _ _ (by omega)
              have : (2 * j) ^ 2 = 2 * (j * (2 * j)) := by ring
              omega, odd_pow_even]
            exact diag_even _ _ (by omega) ⟨j, by ring⟩
          have hd := deriv_diff F D d0 k (k ^ 2 - 1) ih
          rw [hF, hD, sub_self, show ((k : ZMod 2) + 1) = 1 by rw [hk]; push_cast; simp [show (2 : ZMod 2) = 0 by decide], one_mul] at hd
          exact sub_eq_zero.mp hd.symm
        · have hF : (F ^ (k ^ 2)).coeff (k + 1) = 0 := by
            dsimp [F]; rw [← map_pow, coeff_map, source_cond k (by omega), map_zero]
          have hD : (D ^ (k ^ 2)).coeff (k + 1) = 0 := by
            rw [hk, show (2 * j + 1) ^ 2 = 2 * ((j + 1) * (2 * j)) + 1 by ring,
              show 2 * j + 1 + 1 = 2 * (j + 1) by ring, odd_pow_even]
            exact diag_even _ _ (by omega) ⟨j, by ring⟩
          have hd := pow_diff F D f0 d0 (k + 1) (k ^ 2) ih
          rw [hF, hD, sub_self, show ((k ^ 2 : ℕ) : ZMod 2) = 1 by rw [hk]; push_cast; simp [show (2 : ZMod 2) = 0 by decide], one_mul] at hd
          exact sub_eq_zero.mp hd.symm
  have hc := congrArg (coeff (R := ZMod 2) n) hid
  rw [← ZMod.intCast_eq_one_iff_odd]
  simp only [coeff_map, coeff_mk, D, Int.coe_castRingHom] at hc
  rw [hc]; split_ifs with h <;> simp [h]

end OMA.P_oeis_a229044

theorem OMA.solution : type_of% @OMA.S_oeis_a229044.main := OMA.P_oeis_a229044.parity

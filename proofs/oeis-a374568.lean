import OMAStatements.S_oeis_a374568
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries
open scoped Classical

namespace OMA.P_oeis_a374568

open OMA.S_oeis_a374568

private lemma sq_exp (f : PowerSeries (ZMod 2)) : f ^ 2 = f.expand 2 (by decide) := by
  simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide)).symm

private lemma h2z : (2 : PowerSeries (ZMod 2)) = 0 := by
  rw [← map_ofNat (C (R := ZMod 2)), show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma coeff_subst_range {R : Type*} [CommRing R] {f g : PowerSeries R}
    (hg : g.constantCoeff = 0) (n : ℕ) :
    coeff n (f.subst g) = ∑ k ∈ Finset.range (n + 1), coeff k f * coeff n (g ^ k) := by
  have hgX : g = X * mk (fun p => coeff (p + 1) g) := by
    ext k; rw [← pow_one X, coeff_X_pow_mul']
    rcases k with _ | p
    · rw [if_neg (by omega), coeff_zero_eq_constantCoeff, hg]
    · rw [if_pos (by omega), Nat.add_sub_cancel, coeff_mk]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hg)]
  simp only [smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
  simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hk ⊢
  by_contra hge
  exact hk (by rw [hgX, mul_pow, coeff_X_pow_mul', if_neg (by omega), mul_zero])

theorem main_proof : type_of% @OMA.S_oeis_a374568.main := by
  intro A hA n
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2))
  let G : PowerSeries (ZMod 2) := X + X ^ 2
  have hG0 : G.constantCoeff = 0 := by simp [G]
  have hGs : HasSubst G := HasSubst.of_constantCoeff_zero hG0
  have hmap : ∀ g : PowerSeries ℤ, g.constantCoeff = 0 →
      φ (psComp A g) = (φ A).subst (φ g) := fun g hg => by
    ext m
    rw [coeff_map, coeff_subst_range (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hg, map_zero]),
      psComp, coeff_mk, map_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul, coeff_map, ← map_pow, coeff_map]
  have hsubG : φ (X - X ^ 2) = G := by
    dsimp [φ, G]; rw [map_sub, map_pow, map_X]; linear_combination -X ^ 2 * h2z
  have haddG : φ (X + X ^ 2) = G := by dsimp [φ, G]; rw [map_add, map_pow, map_X]
  let F : PowerSeries (ZMod 2) := (φ A).subst G
  have hFeq : F = X + F ^ 2 := by
    have h := congrArg φ hA.2
    rw [map_X, map_sub, map_pow, hmap _ (by simp), hmap _ (by simp), hsubG, haddG] at h
    linear_combination -h
  have hF4 : F = G + F ^ 4 := by
    have hF2 : F ^ 2 = X ^ 2 + F ^ 4 := by
      have h2 : (X + F ^ 2) ^ 2 = X ^ 2 + F ^ 4 := by linear_combination (X * F ^ 2) * h2z
      rw [← h2, ← hFeq]
    dsimp [G]; linear_combination hFeq + hF2
  let P : PowerSeries (ZMod 2) := mk fun m => if ∃ k : ℕ, m = 4 ^ k then 1 else 0
  have hP0_not : ¬ ∃ k : ℕ, (0 : ℕ) = 4 ^ k := by rintro ⟨k, hk⟩; have := Nat.one_le_pow k 4 (by decide); omega
  have hP4 : P = X + P ^ 4 := by
    have h4 : P ^ 4 = (P.expand 2 (by decide)).expand 2 (by decide) := by
      rw [show P ^ 4 = (P ^ 2) ^ 2 by ring, sq_exp, sq_exp]
    ext m; rw [map_add, coeff_X, h4, coeff_expand, coeff_expand]
    simp only [P, coeff_mk]
    rcases m with _ | _ | r
    · simp [hP0_not]
    · simp; exact ⟨0, rfl⟩
    · rw [if_neg (by omega : r + 2 ≠ 1), zero_add]
      by_cases h2 : 2 ∣ r + 2
      · rw [if_pos h2]
        by_cases h22 : 2 ∣ (r + 2) / 2
        · rw [if_pos h22]
          have hiff : (∃ k, r + 2 = 4 ^ k) ↔ ∃ k, (r + 2) / 2 / 2 = 4 ^ k := by
            refine ⟨fun ⟨k, hk⟩ => ?_, fun ⟨k, hk⟩ => ⟨k + 1, by rw [pow_succ']; omega⟩⟩
            rcases k with _ | k
            · simp at hk
            · rw [pow_succ'] at hk; exact ⟨k, by omega⟩
          simp only [hiff]
        · rw [if_neg h22, if_neg]; rintro ⟨k, hk⟩
          rcases k with _ | k
          · simp at hk
          · rw [pow_succ'] at hk; omega
      · rw [if_neg h2, if_neg]; rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk
        · rw [pow_succ'] at hk; omega
  let H : PowerSeries (ZMod 2) := P.subst G
  have hH4 : H = G + H ^ 4 := by
    dsimp [H]; conv_lhs => rw [hP4]
    rw [subst_add hGs, subst_X hGs, subst_pow hGs]
  have hFH : F = H := by
    let D : PowerSeries (ZMod 2) := F - H
    have hD4 : D ^ 4 = F ^ 4 - H ^ 4 := by
      dsimp [D]; linear_combination -(2 * F ^ 3 * H - 3 * F ^ 2 * H ^ 2 + 2 * F * H ^ 3 - H ^ 4) * h2z
    have hDeq : D * (1 - D ^ 3) = 0 := by
      have : D = D ^ 4 := by dsimp [D]; rw [hD4]; linear_combination hF4 - hH4
      linear_combination this
    have hD0 : D.constantCoeff = 0 := by
      have hF0 : F.constantCoeff = 0 := by
        rw [← coeff_zero_eq_constantCoeff, coeff_subst_range hG0]; simp [φ, hA.1]
      have hH0 : H.constantCoeff = 0 := by
        rw [← coeff_zero_eq_constantCoeff, coeff_subst_range hG0]; simp [P, hP0_not]
      simp [D, hF0, hH0]
    have hu : IsUnit (1 - D ^ 3) := isUnit_iff_constantCoeff.mpr (by simp [hD0])
    exact sub_eq_zero.mp (hu.mul_left_eq_zero.mp hDeq)
  have hAP : φ A = P := by
    ext m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      have hm := congrArg (coeff m) hFH
      dsimp only [F, H] at hm
      rw [coeff_subst_range hG0, coeff_subst_range hG0, Finset.sum_range_succ, Finset.sum_range_succ] at hm
      have hpre : ∑ k ∈ Finset.range m, coeff k (φ A) * coeff m (G ^ k) =
          ∑ k ∈ Finset.range m, coeff k P * coeff m (G ^ k) :=
        Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
      have hGm : coeff m (G ^ m) = 1 := by
        rw [show G = X * (1 + X) by dsimp [G]; ring, mul_pow, coeff_X_pow_mul', if_pos le_rfl,
          Nat.sub_self, coeff_zero_eq_constantCoeff, map_pow]; simp
      rw [hpre, hGm, mul_one, mul_one] at hm
      exact add_left_cancel hm
  have hc := congrArg (coeff n) hAP
  simp only [φ, P, coeff_map, Int.coe_castRingHom, coeff_mk] at hc
  have hmod : coeff n A % 2 = 1 ↔ ((coeff n A : ℤ) : ZMod 2) = 1 := by
    rw [ZMod.intCast_eq_one_iff_odd, Int.odd_iff]
  rw [hmod, hc]; split_ifs with h <;> simp [h]

end OMA.P_oeis_a374568

theorem OMA.solution : type_of% @OMA.S_oeis_a374568.main := OMA.P_oeis_a374568.main_proof

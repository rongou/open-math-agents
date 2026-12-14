import OMAReductions.R_Erdos976_erdos_976_parts_i_R1
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.Tactic


-- Credit: @samuelmichelich
/-! Integral normalization preserves the degree and transfers prime factors along the
leading-coefficient progression. The two degree ranges have different analytic inputs. -/

open Polynomial

namespace OMA.R_Erdos976_erdos_976_parts_i_R1_H2_R1

private theorem irreducible_scaleRoots {g : ℚ[X]} {s : ℚ} (hs : s ≠ 0) (hg : Irreducible g) :
    Irreducible (g.scaleRoots s) := by
  constructor
  · intro hu
    exact hg.not_isUnit (by simpa only [Polynomial.isUnit_iff_degree_eq_zero, degree_scaleRoots] using hu)
  · intro a b hab
    have heq : g = a.scaleRoots s⁻¹ * b.scaleRoots s⁻¹ := by
      have h := congrArg (fun p : ℚ[X] => p.scaleRoots s⁻¹) hab
      rw [← scaleRoots_mul, mul_inv_cancel₀ hs, scaleRoots_one, mul_scaleRoots_of_noZeroDivisors] at h
      exact h
    simpa only [Polynomial.isUnit_iff_degree_eq_zero, degree_scaleRoots] using hg.isUnit_or_isUnit heq

private theorem monic_normalization_irreducible {f : ℤ[X]} (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    f.integralNormalization.Monic ∧ Irreducible f.integralNormalization ∧
      f.integralNormalization.natDegree = f.natDegree := by
  have hmonic := monic_integralNormalization hf.ne_zero
  have hprim := hf.isPrimitive (show f.natDegree ≠ 0 by omega)
  have hQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hf
  have haZ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
  have haQ : (Int.castRingHom ℚ) f.leadingCoeff ≠ 0 := by
    change (f.leadingCoeff : ℚ) ≠ 0
    exact_mod_cast haZ
  have hScale := irreducible_scaleRoots haQ hQ
  have hm := congrArg (fun g : ℤ[X] => g.map (Int.castRingHom ℚ))
    (integralNormalization_mul_C_leadingCoeff f)
  rw [Polynomial.map_mul, map_C, map_scaleRoots _ _ _ haQ] at hm
  rw [← hm] at hScale
  have hunit : IsUnit (C ((Int.castRingHom ℚ) f.leadingCoeff)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr haQ)
  have hn := (irreducible_mul_isUnit hunit).mp hScale
  exact ⟨hmonic, (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive).mpr hn,
    natDegree_integralNormalization⟩

private theorem normalized_coeff_dvd (f : ℤ[X]) (i : ℕ)
    (hi : i < f.integralNormalization.natDegree) :
    f.leadingCoeff ^ (f.integralNormalization.natDegree - 1 - i) ∣ f.integralNormalization.coeff i := by
  rw [natDegree_integralNormalization] at hi ⊢
  rw [integralNormalization_coeff_ne_natDegree (ne_of_lt hi)]
  exact dvd_mul_left _ _

private theorem recover_prime_bound {f : ℤ[X]} (hd : 1 ≤ f.natDegree)
    (h : ∃ k C N₀ : ℕ, 1 ≤ k ∧ 1 ≤ C ∧ ∀ n ≥ N₀,
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧
        (p : ℤ) ∣ f.integralNormalization.eval (f.leadingCoeff * (m : ℤ)) ∧ n ^ (k + 1) ≤ (C * p) ^ k) :
    ∃ k C N₀ : ℕ, 1 ≤ k ∧ 1 ≤ C ∧ ∀ n ≥ N₀,
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧
        (p : ℤ) ∣ f.eval (m : ℤ) ∧ n ^ (k + 1) ≤ (C * p) ^ k := by
  have heval (m : ℕ) : f.integralNormalization.eval (f.leadingCoeff * (m : ℤ)) =
      f.leadingCoeff ^ (f.natDegree - 1) * f.eval (m : ℤ) := by
    simpa using integralNormalization_eval₂_leadingCoeff_mul hd (RingHom.id ℤ) (m : ℤ)
  obtain ⟨k, C, N₀, hk, hC, h⟩ := h
  refine ⟨k, C, max N₀ (C * f.leadingCoeff.natAbs + 1), hk, hC, fun n hn => ?_⟩
  obtain ⟨m, hm, hmn, p, hp, hdiv, hpow⟩ := h n ((le_max_left _ _).trans hn)
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hd)
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rw [heval] at hdiv
  have hnot : ¬ (p : ℤ) ∣ f.leadingCoeff ^ (f.natDegree - 1) := by
    intro hdvd
    obtain ⟨z, hz⟩ := hpZ.dvd_of_dvd_pow hdvd
    have habs : p ∣ f.leadingCoeff.natAbs :=
      ⟨z.natAbs, by simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hz⟩
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) habs
    have hlt : C * p < n := by
      have h₀ := (le_max_right N₀ (C * f.leadingCoeff.natAbs + 1)).trans hn
      exact (Nat.mul_le_mul_left C hle).trans_lt (by omega)
    have hsmall : (C * p) ^ k < n ^ k := Nat.pow_lt_pow_left hlt (by omega)
    have hlarge : n ^ k ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega : 0 < n) (by omega)
    exact (not_lt_of_ge (hlarge.trans hpow)) hsmall
  exact ⟨m, hm, hmn, p, hp, (hpZ.dvd_mul.mp hdiv).resolve_left hnot, hpow⟩

/-- The quadratic and cubic prime-divisor bound on compatible progressions. -/
def H1 : Prop := ∀ (g : ℤ[X]) (a : ℤ), g.Monic → Irreducible g →
  2 ≤ g.natDegree → g.natDegree ≤ 3 → a ≠ 0 →
  (∀ i < g.natDegree, a ^ (g.natDegree - 1 - i) ∣ g.coeff i) →
  ∃ k C N₀ : ℕ, 1 ≤ k ∧ 1 ≤ C ∧ ∀ n ≥ N₀,
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧
      (p : ℤ) ∣ g.eval (a * (m : ℤ)) ∧ n ^ (k + 1) ≤ (C * p) ^ k

/-- The prime-divisor bound on compatible progressions in degrees at least four. -/
def H2 : Prop := ∀ (g : ℤ[X]) (a : ℤ), g.Monic → Irreducible g →
  4 ≤ g.natDegree → a ≠ 0 →
  (∀ i < g.natDegree, a ^ (g.natDegree - 1 - i) ∣ g.coeff i) →
  ∃ k C N₀ : ℕ, 1 ≤ k ∧ 1 ≤ C ∧ ∀ n ≥ N₀,
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧
      (p : ℤ) ∣ g.eval (a * (m : ℤ)) ∧ n ^ (k + 1) ≤ (C * p) ^ k

theorem main : H1 → H2 → OMA.R_Erdos976_erdos_976_parts_i_R1.H2 := by
  intro hlow hhigh f hf hd
  have hdpos : 1 ≤ f.natDegree := by omega
  obtain ⟨hm, hi, hdeg⟩ := monic_normalization_irreducible hf hdpos
  have hlead : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
  apply recover_prime_bound hdpos
  by_cases hsmall : f.natDegree ≤ 3
  · exact hlow f.integralNormalization f.leadingCoeff hm hi (by omega) (by omega) hlead
      (normalized_coeff_dvd f)
  · exact hhigh f.integralNormalization f.leadingCoeff hm hi (by omega) hlead
      (normalized_coeff_dvd f)

end OMA.R_Erdos976_erdos_976_parts_i_R1_H2_R1

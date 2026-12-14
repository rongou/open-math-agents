import OMAStatements.S_mo_403787
import Mathlib

open MvPolynomial

lemma opus54_const_of_eq_C {n : ℕ} {R : Type} [CommSemiring R] (p : MvPolynomial (Fin n) R) (c : R)
    (h : p = C c) : p = C (p.coeff 0) := by
  rw [h, coeff_zero_C]

lemma opus54_cplx (n : ℕ) (p q : MvPolynomial (Fin n) ℂ) (h : p ^ 2 + q ^ 2 = 1) :
    p = C (p.coeff 0) ∧ q = C (q.coeff 0) := by
  have hI : (C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have h2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from (map_ofNat C 2).symm, ← map_mul]; norm_num
  have e1 : (p + C Complex.I * q) * (p - C Complex.I * q) = 1 := by
    linear_combination h - q ^ 2 * hI
  have e2 : (p - C Complex.I * q) * (p + C Complex.I * q) = 1 := by
    linear_combination h - q ^ 2 * hI
  have hu : IsUnit (p + C Complex.I * q) := ⟨⟨_, _, e1, e2⟩, rfl⟩
  have hv : IsUnit (p - C Complex.I * q) := ⟨⟨_, _, e2, e1⟩, rfl⟩
  obtain ⟨a, _, ha⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  obtain ⟨b, _, hb⟩ := isUnit_iff_eq_C_of_isReduced.mp hv
  constructor
  · apply opus54_const_of_eq_C p ((1 / 2) * (a + b))
    rw [map_mul, map_add]
    linear_combination C (1 / 2 : ℂ) * ha + C (1 / 2 : ℂ) * hb - p * h2
  · apply opus54_const_of_eq_C q ((-Complex.I / 2) * (a - b))
    have hc : (-Complex.I / 2 * 2 * Complex.I : ℂ) = 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    have hk : (C (-Complex.I / 2) : MvPolynomial (Fin n) ℂ) * 2 * C Complex.I = 1 := by
      rw [show (2 : MvPolynomial (Fin n) ℂ) = C 2 from (map_ofNat C 2).symm, ← map_mul, ← map_mul, hc, map_one]
    rw [map_mul, map_sub]
    linear_combination C (-Complex.I / 2) * (ha - hb) - q * hk

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  refine ⟨opus54_cplx, fun n p q h => ?_⟩
  have hinj := MvPolynomial.map_injective (σ := Fin n) Complex.ofRealHom Complex.ofReal_injective
  have hmap : (map Complex.ofRealHom p) ^ 2 + (map Complex.ofRealHom q) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  obtain ⟨hp, hq⟩ := opus54_cplx n _ _ hmap
  rw [coeff_map] at hp hq
  constructor
  · apply hinj
    rw [map_C]
    exact hp
  · apply hinj
    rw [map_C]
    exact hq

import OMAStatements.S_arxiv_2407_16000

/-!
In `R[X]`, the geometric sum identity gives `(X + a) * G = X ^ d - (-a) ^ d = X ^ d`, where `G` is
the alternating geometric factor. Both `X + a` and `G` are monic (the second because the product is
monic), hence non-zero-divisors of `R[X]`, of degrees `1` and `d - 1`, both smaller than `d`. So
neither is divisible by `X ^ d`, and if `(X + a) * u` is a multiple `X ^ d * w = (X + a) * G * w`
then `u = G * w`; symmetrically for `G`.
-/

namespace Arxiv240716000

open OMA.S_arxiv_2407_16000 Polynomial

variable {R : Type} [CommRing R]

theorem mul_geom (a : R) (d : ℕ) (ha : a ^ d = 0) :
    (X + C a) * geometricFactor a d = X ^ d := by
  have h := geom_sum₂_mul (X : R[X]) (C (-a)) d
  have hz : (C (-a) : R[X]) ^ d = 0 := by
    rw [← C_pow, neg_pow, ha, mul_zero, C_0]
  have e : (X : R[X]) - C (-a) = X + C a := by rw [C_neg, sub_neg_eq_add]
  rw [e, hz, sub_zero] at h
  unfold geometricFactor
  rw [mul_comm]
  exact h

theorem monic_geom [Nontrivial R] (a : R) (d : ℕ) (ha : a ^ d = 0) :
    (geometricFactor a d).Monic := by
  have h : ((X + C a) * geometricFactor a d).Monic := by
    rw [mul_geom a d ha]
    exact monic_X_pow d
  exact (monic_X_add_C a).of_mul_monic_left h

theorem natDegree_geom [Nontrivial R] (a : R) (d : ℕ) (ha : a ^ d = 0) :
    (geometricFactor a d).natDegree + 1 = d := by
  have h := (monic_X_add_C a).natDegree_mul (monic_geom a d ha)
  rw [mul_geom a d ha, natDegree_X_pow, natDegree_X_add_C] at h
  omega

theorem mk_ne_zero [Nontrivial R] (d : ℕ) (p : R[X]) (hp : p.Monic) (hdeg : p.natDegree < d) :
    Ideal.Quotient.mk (Ideal.span ({(X : R[X]) ^ d} : Set R[X])) p ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine (monic_X_pow d).not_dvd_of_natDegree_lt hp.ne_zero ?_
  rw [natDegree_X_pow]
  exact hdeg

theorem ann_iff (d : ℕ) (p g : R[X]) (hp : p.Monic) (hpg : p * g = X ^ d)
    (u : R[X] ⧸ Ideal.span ({(X : R[X]) ^ d} : Set R[X])) :
    Ideal.Quotient.mk _ p * u = 0 ↔ Ideal.Quotient.mk _ g ∣ u := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
  constructor
  · intro h
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    obtain ⟨w, hw⟩ := h
    have h0 : p * (v - g * w) = 0 := by
      rw [mul_sub, hw, ← mul_assoc, hpg, sub_self]
    have h1 : v - g * w = 0 := (hp.mul_right_eq_zero_iff).mp h0
    refine ⟨Ideal.Quotient.mk _ w, ?_⟩
    rw [← map_mul, ← sub_eq_zero.mp h1]
  · rintro ⟨w, hw⟩
    rw [hw, ← mul_assoc, ← map_mul, hpg, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self _), zero_mul]

end Arxiv240716000

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16000.main := by
  intro R _ _ a d hd ha
  have hmul := Arxiv240716000.mul_geom a d ha
  have hG := Arxiv240716000.monic_geom a d ha
  have hdeg := Arxiv240716000.natDegree_geom a d ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Arxiv240716000.mk_ne_zero d _ (monic_X_add_C a) ?_
    rw [natDegree_X_add_C]
    omega
  · exact Arxiv240716000.mk_ne_zero d _ hG (by omega)
  · intro u
    exact Arxiv240716000.ann_iff d _ _ (monic_X_add_C a) hmul u
  · intro u
    exact Arxiv240716000.ann_iff d _ _ hG (by rw [mul_comm]; exact hmul) u

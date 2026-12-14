import OMAStatements.S_mo_288876
import Mathlib

/-!
Two polynomials have the same class modulo `X^(n+1)` exactly when their coefficients agree in
degrees at most `n`. Everything reduces to this: truncation is compatible with sums and
products in low degrees, a compatible family determines the coefficients of a unique power
series, the geometric sum inverts `1 - X` because `X^(n+1)` vanishes, and a polynomial has
vanishing coefficients beyond its degree while the geometric series does not.
-/

open OMA.S_mo_288876 in
theorem OMA.solution : type_of% @OMA.S_mo_288876.main := by
  have hmk : ∀ (R : Type) [CommRing R] (n : ℕ) (p q : Polynomial R),
      (Ideal.Quotient.mk (truncIdeal R n) p = Ideal.Quotient.mk (truncIdeal R n) q ↔
        ∀ i < n + 1, p.coeff i = q.coeff i) := by
    intro R _ n p q
    rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    simp only [Polynomial.coeff_sub, sub_eq_zero]
  have hpst : ∀ (R : Type) [CommRing R] (n : ℕ) (f : PowerSeries R) (p : Polynomial R),
      (∀ i < n + 1, p.coeff i = PowerSeries.coeff i f) →
        powerSeriesTrunc R n f = Ideal.Quotient.mk (truncIdeal R n) p := by
    intro R _ n f p h
    unfold powerSeriesTrunc
    rw [hmk]
    intro i hi
    rw [PowerSeries.coeff_trunc, if_pos hi, h i hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ n
    refine ⟨Ideal.Quotient.factor_surjective _, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨p, hpst R n _ p fun i _ => (Polynomial.coeff_coe p i).symm⟩
    · rw [← Polynomial.coe_one, hpst R n _ 1 fun i _ => (Polynomial.coeff_coe (1 : Polynomial R) i).symm, map_one]
    · intro f g
      refine (hpst R n (f + g) (PowerSeries.trunc (n + 1) f + PowerSeries.trunc (n + 1) g)
        fun i hi => ?_).trans (map_add _ _ _)
      rw [Polynomial.coeff_add, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hi,
        if_pos hi, map_add]
    · intro f g
      refine (hpst R n (f * g) (PowerSeries.trunc (n + 1) f * PowerSeries.trunc (n + 1) g)
        fun i hi => ?_).trans (map_mul _ _ _)
      rw [Polynomial.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos (show x.1 < n + 1 by omega),
        if_pos (show x.2 < n + 1 by omega)]
    · intro f
      unfold powerSeriesTrunc truncMap
      rw [Ideal.Quotient.factor_mk, hmk]
      intro i hi
      rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hi,
        if_pos (show i < n + 1 + 1 by omega)]
  · intro R _ c hc
    choose p hp using fun n => Ideal.Quotient.mk_surjective (c n)
    have step : ∀ n, ∀ i < n + 1, (p (n + 1)).coeff i = (p n).coeff i := by
      intro n
      rw [← hmk, hp n, ← hc n, ← hp (n + 1)]
      unfold truncMap
      rw [Ideal.Quotient.factor_mk]
    have stepk : ∀ n k, ∀ i < n + 1, (p (n + k)).coeff i = (p n).coeff i := by
      intro n k
      induction k with
      | zero => intro i _; rfl
      | succ k ih =>
        intro i hi
        rw [← ih i hi, ← Nat.add_assoc]
        exact step (n + k) i (by omega)
    have hf : ∀ n, powerSeriesTrunc R n (PowerSeries.mk fun i => (p i).coeff i) = c n := by
      intro n
      rw [hpst R n _ (p n), hp n]
      intro i hi
      rw [PowerSeries.coeff_mk]
      have := stepk i (n - i) i (by omega)
      rw [Nat.add_sub_of_le (by omega : i ≤ n)] at this
      exact this
    refine ⟨_, hf, fun g hg => PowerSeries.ext fun i => ?_⟩
    have hi : i < i + 1 := Nat.lt_succ_self i
    have := (hmk R i _ _).mp ((hg i).trans (hf i).symm) i hi
    rwa [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, if_pos hi, if_pos hi] at this
  · intro R _
    refine ⟨?_, fun n => ?_⟩
    · ext k
      rcases k with _ | k
      · simp [sub_mul, geomSeries]
      · simp [sub_mul, geomSeries, PowerSeries.coeff_succ_X_mul]
    · intro t
      have ht : t ^ (n + 1) = 0 := by
        simp only [t, ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      refine ⟨by rw [mul_neg_geom_sum, ht, sub_zero], ?_⟩
      simp only [t, ← map_pow, ← map_sum]
      apply hpst
      intro i hi
      simp [Polynomial.coeff_X_pow, geomSeries, hi]
  · intro R _ _
    refine ⟨fun a b h => Polynomial.coe_injective R h, ?_⟩
    rintro ⟨p, hp⟩
    have h := congrArg (PowerSeries.coeff (p.natDegree + 1)) hp
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), geomSeries,
      PowerSeries.coeff_mk] at h
    exact zero_ne_one h

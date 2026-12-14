import OMAStatements.S_mo_337777

open OMA.S_mo_337777
open Polynomial

namespace OMA.P_mo_337777

lemma monic_aux {R : Type*} [CommRing R] [IsDomain R] (q : ℕ) (t : R) :
    Monic (X ^ q * (X - 1) - C t) := by
  have h : Monic (X ^ q * (X - 1) : R[X]) :=
    (monic_X.pow q).mul (by simpa using monic_X_sub_C (1 : R))
  apply h.sub_of_left
  change (C t).degree < (X ^ q * (X - C (1 : R))).degree
  rw [degree_mul, degree_X_pow, degree_X_sub_C]
  exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.zero_lt_succ q)

lemma degree_aux {R : Type*} [CommRing R] [IsDomain R] (q : ℕ) (t : R) :
    (X ^ q * (X - 1) - C t).natDegree = q + 1 := by
  rw [natDegree_sub_C, natDegree_mul, natDegree_X_pow]
  · simpa using natDegree_X_sub_C (1 : R)
  · exact pow_ne_zero _ X_ne_zero
  · simpa using (monic_X_sub_C (1 : R)).ne_zero

lemma diff_rel {R : Type*} [CommRing R] [IsDomain R] (p : ℕ)
    [Fact p.Prime] [CharP R p] {x y : R} (h : x ≠ y)
    (he : x ^ (p ^ 2) * (x - 1) = y ^ (p ^ 2) * (y - 1)) :
    (x - y) ^ (p ^ 2 - 1) * (1 - x) = y ^ (p ^ 2) := by
  have hp := (Fact.out : p.Prime).two_le
  have hpos : 0 < p ^ 2 := by positivity
  have hn : p ^ 2 - 1 + 1 = p ^ 2 := by omega
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  calc
    (x - y) * ((x - y) ^ (p ^ 2 - 1) * (1 - x)) =
        (x - y) ^ (p ^ 2) * (1 - x) := by
      calc
        _ = (x - y) ^ (p ^ 2 - 1 + 1) * (1 - x) := by rw [pow_succ]; ring
        _ = _ := by rw [hn]
    _ = (x ^ (p ^ 2) - y ^ (p ^ 2)) * (1 - x) := by rw [sub_pow_char_pow]
    _ = (x - y) * y ^ (p ^ 2) := by linear_combination -he

end OMA.P_mo_337777

open OMA.P_mo_337777

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_337777.main := by
  classical
  intro Base _ _ p _ _
  have hp := (Fact.out : p.Prime).two_le
  have hq : 3 ≤ p ^ 2 := by nlinarith
  let t : A Base := PowerSeries.X
  let tk := algebraMap (A Base) (K Base) t
  have ht : t ≠ 0 := PowerSeries.X_ne_zero
  have htk : tk ≠ 0 := by simpa [tk] using (IsFractionRing.injective (A Base) (K Base)).ne ht
  let : CharP (K Base) p :=
    charP_of_injective_ringHom (algebraMap Base (K Base)).injective p
  have hc : (↑(p ^ 2) : K Base) = 0 := by simp [CharP.cast_eq_zero]
  have hd : (F Base p).derivative = X ^ (p ^ 2) := by
    simp [F, derivative_mul, derivative_X_pow, hc]
  have hs : (F Base p).Separable := by
    rw [separable_def, hd]
    refine ⟨-C tk⁻¹, C tk⁻¹ * (X - 1), ?_⟩
    change -C tk⁻¹ * (X ^ (p ^ 2) * (X - 1) - C tk) +
      C tk⁻¹ * (X - 1) * X ^ (p ^ 2) = 1
    calc
      _ = C tk⁻¹ * C tk := by ring
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ htk, C_1]
  refine ⟨hs, ?_⟩
  let : IsGalois (K Base) (L Base p) := IsGalois.of_separable_splitting_field hs
  let : IsDedekindDomain (B Base p) :=
    integralClosure.isDedekindDomain (A Base) (K Base) (L Base p)
  let : IsNoetherian (A Base) (B Base p) :=
    IsIntegralClosure.isNoetherian (A Base) (K Base) (L Base p) (B Base p)
  let : Module.IsTorsionFree (A Base) (L Base p) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr ((algebraMap (K Base) (L Base p)).injective.comp (IsFractionRing.injective (A Base) (K Base)))
  let : Module.Free (A Base) (B Base p) :=
    IsIntegralClosure.module_free (A Base) (K Base) (L Base p) (B Base p)
  let : IsFractionRing (B Base p) (L Base p) :=
    IsIntegralClosure.isFractionRing_of_finite_extension (A Base) (K Base) (L Base p) (B Base p)
  let : IsGaloisGroup (G Base p) (A Base) (B Base p) :=
    IsGaloisGroup.of_isFractionRing _ _ _ (K Base) (L Base p)
  let : (parameterIdeal Base).IsMaximal := by
    rw [parameterIdeal, ← PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  obtain ⟨P, hP, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := B Base p) (parameterIdeal Base)
  let := hP
  let := hOver
  refine ⟨P, inferInstance, (P.over_def (parameterIdeal Base)).symm, ?_⟩
  let tb := algebraMap (A Base) (B Base p) t
  have htb : tb ≠ 0 := by simpa [tb] using (FaithfulSMul.algebraMap_injective (A Base) (B Base p)).ne ht
  have htbP : tb ∈ P := by
    change t ∈ P.under (A Base)
    rw [← P.over_def (parameterIdeal Base)]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hP0 : P ≠ ⊥ := fun e => htb (by simpa [e] using htbP)
  have hprime : Prime P := Ideal.prime_of_isPrime hP0 inferInstance
  let : PerfectField (parameterIdeal Base).ResidueField := by
    have : Field (A Base ⧸ parameterIdeal Base) := Ideal.Quotient.field _
    let e := RingEquiv.ofBijective (algebraMap (A Base ⧸ parameterIdeal Base)
      (parameterIdeal Base).ResidueField) (Ideal.bijective_algebraMap_quotient_residueField _)
    let e' : (A Base ⧸ parameterIdeal Base) ≃+* Base :=
      (Ideal.quotEquivOfEq PowerSeries.maximalIdeal_eq_span_X.symm).trans
        (PowerSeries.residueFieldOfPowerSeries (k := Base))
    exact PerfectField.of_ringEquiv (e'.symm.trans e)
  have hmap : (parameterIdeal Base).map (algebraMap (A Base) (B Base p)) =
      Ideal.span {tb} := by simp [parameterIdeal, Ideal.map_span, tb, t]
  have hcard : Nat.card (P.inertia (G Base p)) = multiplicity P (Ideal.span {tb}) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (parameterIdeal Base) P,
      Ideal.ramificationIdxIn_eq_ramificationIdx (parameterIdeal Base) P (G Base p),
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (parameterIdeal Base) P (by simp [hmap, htb]), hmap]
  let : CharP (L Base p) p := charP_of_injective_ringHom (algebraMap (K Base) (L Base p)).injective p
  let : CharP (B Base p) p :=
    (algebraMap (B Base p) (L Base p)).charP (IsFractionRing.injective (B Base p) (L Base p)) p
  let S := (F Base p).rootSet (L Base p)
  have hS : Fintype.card S = p ^ 2 + 1 := by
    change Fintype.card ((F Base p).rootSet (L Base p)) = p ^ 2 + 1
    rw [card_rootSet_eq_natDegree hs (SplittingField.splits _)]
    exact degree_aux _ _
  let f : S → B Base p := fun x => ⟨x.1, by
    refine ⟨X ^ (p ^ 2) * (X - 1) - C t, monic_aux _ _, ?_⟩
    have h := aeval_eq_zero_of_mem_rootSet x.2
    simpa [F, t, tk, IsScalarTower.algebraMap_apply (A Base) (K Base) (L Base p)] using h⟩
  have hf : Function.Injective f := fun x y h => Subtype.ext (congrArg (fun z : B Base p => (z : L Base p)) h)
  have he : ∀ x : S, f x ^ (p ^ 2) * (f x - 1) = tb := by
    intro x
    apply (IsFractionRing.injective (B Base p) (L Base p))
    have h := aeval_eq_zero_of_mem_rootSet x.2
    simpa [F, f, tb, t, sub_eq_zero, ← IsScalarTower.algebraMap_apply (A Base) (B Base p) (L Base p),
      IsScalarTower.algebraMap_apply (A Base) (K Base) (L Base p)] using h
  have hout : ∀ x y : S, f x ∉ P → f y ∉ P → x = y := by
    intro x y hx hy
    by_contra h
    have hm : f x - 1 ∈ P := by
      exact (Ideal.IsPrime.mem_or_mem inferInstance (he x ▸ htbP)).resolve_left
        (fun h => hx ((Ideal.IsPrime.mem_of_pow_mem inferInstance _ h)))
    have hd := diff_rel p (fun e => h (hf e)) ((he x).trans (he y).symm)
    have hz : f y ^ (p ^ 2) ∈ P := by
      rw [← hd]
      exact P.mul_mem_left _ (by simpa [neg_sub] using P.neg_mem hm)
    exact hy (Ideal.IsPrime.mem_of_pow_mem inferInstance _ hz)
  have htwo : ∃ x y : S, x ≠ y ∧ f x ∈ P ∧ f y ∈ P := by
    by_contra hn
    push Not at hn
    have hinj : Function.Injective (fun x : S => if f x ∈ P then true else false) := by
      intro x y h
      by_cases hx : f x ∈ P <;> by_cases hy : f y ∈ P <;> simp [hx, hy] at h
      · by_contra hne; exact hn x y hne hx hy
      · exact hout x y hx hy
    have := Fintype.card_le_of_injective _ hinj
    simp [hS] at this
    omega
  obtain ⟨x, y, hxy, hx, hy⟩ := htwo
  let v : B Base p → ℕ∞ := fun z => emultiplicity P (Ideal.span {z})
  have vmul (a b : B Base p) : v (a * b) = v a + v b := by
    simp [v, ← Ideal.span_singleton_mul_span_singleton, emultiplicity_mul hprime]
  have vpow (a : B Base p) (n : ℕ) : v (a ^ n) = n * v a := by
    rw [show v (a ^ n) = emultiplicity P (Ideal.span {a ^ n}) from rfl,
      ← Ideal.span_singleton_pow, emultiplicity_pow hprime]
  have vz (a : B Base p) (ha : a ∉ P) : v a = 0 := by
    exact emultiplicity_eq_zero.2 (by simpa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] using ha)
  have hxu : 1 - f x ∉ P := by
    intro h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (by simpa using P.add_mem h hx) isUnit_one)
  have hyu : f y - 1 ∉ P := by
    intro h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P (by simpa using P.sub_mem hy h) isUnit_one)
  have hrel := diff_rel p (fun e => hxy (hf e)) ((he x).trans (he y).symm)
  have vt : v tb = (↑(Nat.card (P.inertia (G Base p))) : ℕ∞) := by
    rw [hcard]
    exact (FiniteMultiplicity.of_prime_left hprime (by simp [htb])).emultiplicity_eq_multiplicity
  have hfinite (a : B Base p) (ha : a ≠ 0) : v a = ↑(multiplicity P (Ideal.span {a})) :=
    (FiniteMultiplicity.of_prime_left hprime (by simp [ha])).emultiplicity_eq_multiplicity
  have hy0 : f y ≠ 0 := by
    intro h
    exact htb (by simpa [h, zero_pow (by positivity : p ^ 2 ≠ 0)] using (he y).symm)
  have hv1 : v tb = (p ^ 2 : ℕ) * v (f y) := by rw [← he y, vmul, vpow, vz _ hyu, add_zero]
  have hv2 : v tb = (p ^ 2 - 1 : ℕ) * v (f x - f y) := by
    rw [hv1, ← vpow, ← hrel, vmul, vpow, vz _ hxu, add_zero]
  rw [vt, hfinite _ hy0] at hv1
  rw [vt, hfinite _ (sub_ne_zero.mpr (fun e => hxy (hf e)))] at hv2
  have h1 : p ^ 2 ∣ Nat.card (P.inertia (G Base p)) := ⟨_, by exact_mod_cast hv1⟩
  have h2 : p ^ 2 - 1 ∣ Nat.card (P.inertia (G Base p)) := ⟨_, by exact_mod_cast hv2⟩
  refine ⟨h1, h2, ?_⟩
  intro h
  rw [h] at h2
  have hh : p ^ 2 - 1 ∣ 1 := by
    convert Nat.dvd_sub h2 (dvd_refl (p ^ 2 - 1)) using 1 <;> (try omega)
  have := Nat.le_of_dvd (by decide : 0 < 1) hh
  omega

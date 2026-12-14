import OMAStatements.S_mo_292959
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.Data.Rat.Lemmas

open OMA.S_mo_292959

namespace OMA.P_mo_292959

open IsLocalRing

lemma fiber_height {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f] :
    ((maximalIdeal S).map (Ideal.Quotient.mk ((maximalIdeal R).map f))).height =
      ringKrullDim (S ⧸ (maximalIdeal R).map f) := by
  let I := (maximalIdeal R).map f
  letI : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    (map_maximalIdeal_lt_top f).ne
  letI : IsLocalRing (S ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  change ((maximalIdeal S).map (Ideal.Quotient.mk I)).height = ringKrullDim (S ⧸ I)
  rw [map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
    maximalIdeal_height_eq_ringKrullDim]

lemma dim_le {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (f : R →+* S) [IsLocalHom f] :
    ringKrullDim S ≤ ringKrullDim R + ringKrullDim (S ⧸ (maximalIdeal R).map f) := by
  letI := f.toAlgebra
  letI : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨(maximalIdeal_comap f).symm⟩
  have h := Ideal.height_le_height_add_of_liesOver (maximalIdeal R) (maximalIdeal S)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := S),
    ← maximalIdeal_height_eq_ringKrullDim (R := R), ← fiber_height f,
    ← WithBot.coe_add]
  exact WithBot.coe_le_coe.mpr h

lemma dim_eq {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] (f : R →+* S) [IsLocalHom f]
    (hf : @Module.Flat R S _ _ f.toModule) :
    ringKrullDim S = ringKrullDim R + ringKrullDim (S ⧸ (maximalIdeal R).map f) := by
  letI := f.toAlgebra
  letI : Module.Flat R S := hf
  letI : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨(maximalIdeal_comap f).symm⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal R) (maximalIdeal S)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := S),
    ← maximalIdeal_height_eq_ringKrullDim (R := R), ← fiber_height f,
    ← WithBot.coe_add]
  exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) h

end OMA.P_mo_292959

open OMA.P_mo_292959

theorem OMA.solution : type_of% @OMA.S_mo_292959.main := by
  refine ⟨fun f => dim_le f, fun f _ hf => dim_eq f hf, ?_⟩
  let f : PowerSeries ℚ →+* ℚ := PowerSeries.constantCoeff
  have hf : Function.Surjective f := fun x => ⟨PowerSeries.C x, rfl⟩
  letI : IsLocalHom f := IsLocalHom.of_surjective f hf
  refine ⟨PowerSeries ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f, inferInstance, hf, ?_⟩
  rw [IsLocalRing.map_maximalIdeal_of_surjective f hf, IsLocalRing.maximalIdeal_eq_bot,
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot ℚ), ringKrullDim_eq_zero_of_field,
    add_zero]
  have h := ringKrullDim_succ_le_ringKrullDim_powerseries (R := ℚ)
  rw [ringKrullDim_eq_zero_of_field, zero_add] at h
  exact lt_of_lt_of_le zero_lt_one h

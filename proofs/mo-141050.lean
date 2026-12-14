import OMAStatements.S_mo_141050
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

open OMA.S_mo_141050

theorem OMA.solution : type_of% @OMA.S_mo_141050.main := by
  intro A G _ _ hIC _ _
  let R := FixedPoints.subring A G
  let K := FractionRing R
  let L := FractionRing A
  rw [isIntegrallyClosed_iff K]
  intro x hx
  have hmaps : nonZeroDivisors R ≤ Submonoid.comap R.subtype (nonZeroDivisors A) := by
    intro s hs
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hs
    intro h0
    exact hs (Subtype.ext h0)
  let f : K →+* L := IsLocalization.map L R.subtype hmaps
  have hf_comp : ∀ r : R, f (algebraMap R K r) = algebraMap A L r.1 := fun r =>
    IsLocalization.map_eq hmaps r
  have hxL : IsIntegral A (f x) := by
    obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨p.map R.subtype, hp.map R.subtype, ?_⟩
    have h1 : Polynomial.aeval (f x) (p.map R.subtype) =
        Polynomial.eval₂ (f.comp (algebraMap R K)) (f x) p := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      ext r
      exact (hf_comp r).symm
    rw [← Polynomial.aeval_def, h1, ← Polynomial.hom_eval₂, hpx, map_zero]
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff L).1 hIC hxL
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) x
  have hs_ne : (s : R).1 ≠ 0 := by
    intro h0
    have hs0 : (s : R) = 0 := Subtype.ext h0
    exact mem_nonZeroDivisors_iff_ne_zero.1 s.2 hs0
  have hmulL : algebraMap A L ((s : R).1 * a) = algebraMap A L r.1 := by
    rw [map_mul, ha, ← hf_comp s, ← map_mul, IsLocalization.mul_mk'_eq_mk'_of_mul,
        IsLocalization.mk'_mul_cancel_left, hf_comp r]
  have hmulA : (s : R).1 * a = r.1 := IsFractionRing.injective A L hmulL
  have ha_fixed : ∀ g : G, g • a = a := by
    intro g
    have hg : (s : R).1 * (g • a) = (s : R).1 * a := by
      calc
        (s : R).1 * (g • a) = (g • (s : R).1) * (g • a) := by rw [(s : R).2 g]
        _ = g • ((s : R).1 * a) := (smul_mul' g (s : R).1 a).symm
        _ = g • r.1 := by rw [hmulA]
        _ = r.1 := r.2 g
        _ = (s : R).1 * a := hmulA.symm
    exact mul_left_cancel₀ hs_ne hg
  let a' : R := ⟨a, ha_fixed⟩
  refine ⟨a', ?_⟩
  have hmulR : (s : R) * a' = r := Subtype.ext hmulA
  have hsK_ne : algebraMap R K (s : R) ≠ 0 := by
    intro h0
    exact mem_nonZeroDivisors_iff_ne_zero.1 s.2 (IsFractionRing.injective R K (by simpa using h0))
  apply mul_left_cancel₀ hsK_ne
  rw [← map_mul, hmulR, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mul_cancel_left]

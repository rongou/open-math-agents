import OMAStatements.S_mo_348091
import Mathlib.RingTheory.RootsOfUnity.Complex

open OMA.S_mo_348091

namespace OMA.P_mo_348091

section General
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {n : ℕ} [NeZero n] {π : K} {a : L} {I : Subgroup (L ≃ₐ[K] L)}

lemma nz (hp : π ≠ 0) (ha : a ^ n = algebraMap K L π) : a ≠ 0 := by
  intro h
  rw [h, zero_pow (NeZero.ne n)] at ha
  exact ((_root_.map_ne_zero (algebraMap K L)).2 hp) ha.symm

lemma charPow (hp : π ≠ 0) (ha : a ^ n = algebraMap K L π) (t : L ≃ₐ[K] L) :
    tameCharVal a t ^ n = 1 := by
  rw [tameCharVal, div_pow, ← map_pow, ha, t.commutes, div_self ((_root_.map_ne_zero (algebraMap K L)).2 hp)]

lemma fix (hf : FixesRootsOfUnity n I) {t : L ≃ₐ[K] L} (ht : t ∈ I)
    {z : L} (hz : z ^ n = 1) : t z = z := by
  simpa only [rootsOfUnity.coe_mkOfPowEq] using hf t ht (rootsOfUnity.mkOfPowEq z hz)

lemma independent (hp : π ≠ 0) (ha : a ^ n = algebraMap K L π)
    (hf : FixesRootsOfUnity n I) {b : L} (hb : b ^ n = algebraMap K L π)
    {t : L ≃ₐ[K] L} (ht : t ∈ I) : tameCharVal b t = tameCharVal a t := by
  have h : t (b / a) = b / a := fix hf ht (by
    rw [div_pow, hb, ha, div_self ((_root_.map_ne_zero (algebraMap K L)).2 hp)])
  rw [map_div₀, div_eq_div_iff ((_root_.map_ne_zero t).2 (nz hp ha)) (nz hp ha)] at h
  exact (div_eq_div_iff (nz hp hb) (nz hp ha)).2 (by simpa [mul_comm] using h)

lemma conjLaw (hp : π ≠ 0) (ha : a ^ n = algebraMap K L π)
    (hf : FixesRootsOfUnity n I) (g t : L ≃ₐ[K] L) (ht : t ∈ I) :
    tameCharVal a (g * t * g⁻¹) = g (tameCharVal a t) := by
  have hb : (g.symm a) ^ n = algebraMap K L π := by rw [← map_pow, ha, g.symm.commutes]
  have h := independent hp ha hf hb ht
  simpa [tameCharVal, map_div₀] using congrArg g h

end General

lemma p1 : part1_tame_character_hom_and_independence := by
  intro K L _ _ _ n _ π a I hp ha hf
  refine ⟨fun t _ => charPow hp ha t, ?_, ?_, ?_⟩
  · intro s hs t ht
    have h := fix hf hs (charPow hp ha t)
    change s (t a / a) = t a / a at h
    rw [map_div₀] at h
    change s (t a) / a = (s a / a) * (t a / a)
    calc
      _ = (s a / a) * (s (t a) / s a) := by
        field_simp [nz hp ha, (_root_.map_ne_zero s).2 (nz hp ha)]
      _ = _ := by rw [h]
  · intro b hb t ht
    exact independent hp ha hf hb ht
  · intro u v hu hv hvf t ht
    have h := nz hu hv
    simp [tameCharVal, map_mul, hvf t ht, mul_div_mul_left _ _ h]

lemma p2 : part2_conjugation_equivariance_deligne := by
  intro K L _ _ _ n _ π a I hp ha hf
  refine ⟨fun g t ht => conjLaw hp ha hf g t ht, ?_⟩
  intro g₁ g₂ t hg ht
  have h := fix hf hg (charPow hp ha t)
  simpa using (congrArg g₁ h).symm

lemma p3 : part3_compatibility_inverse_system := by
  intro K L _ _ _ m n _ _ π a I hp ha hf t ht
  simp [tameCharVal, div_pow, map_pow]

open Polynomial

lemma witness :
    ∃ (K : Subfield (RatFunc ℂ)) (π : K) (I : Subgroup (RatFunc ℂ ≃ₐ[K] RatFunc ℂ))
      (g τ : RatFunc ℂ ≃ₐ[K] RatFunc ℂ),
      π ≠ 0 ∧ (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) ^ 3 = algebraMap K (RatFunc ℂ) π ∧
      FixesRootsOfUnity 3 I ∧ τ ∈ I ∧
      g * τ * g⁻¹ ≠ τ ∧
      tameCharVal (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) (g * τ * g⁻¹) =
        (tameCharVal (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X) τ)⁻¹ := by
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / 3)
  have hz : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hz0 : z ≠ 0 := by
    intro h
    simpa [h] using hz.pow_eq_one
  letI : Invertible z := invertibleOfNonzero hz0
  let L := RatFunc ℂ
  let A : Polynomial ℂ →+* L := algebraMap _ _
  let c : ℂ →+* L := A.comp Polynomial.C
  let x : L := A X
  have hx : x ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  let s : L ≃+* L := IsFractionRing.ringEquivOfRingEquiv (Polynomial.algEquivCMulXAddC z 0).toRingEquiv
  let r : L ≃+* L := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv Complex.conjAe.toRingEquiv)
  have hsx : s x = c z * x := by
    simp [s, x, A, c, IsFractionRing.ringEquivOfRingEquiv_algebraMap, Polynomial.algEquivCMulXAddC]
  have hrx : r x = x := by
    simp [r, x, A, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  have hsc (v : ℂ) : s (c v) = c v := by
    simp [s, c, A, IsFractionRing.ringEquivOfRingEquiv_algebraMap, Polynomial.algEquivCMulXAddC]
  have hrc (v : ℂ) : r (c v) = c (star v) := by
    simp [r, c, A, IsFractionRing.ringEquivOfRingEquiv_algebraMap, Complex.conjAe_coe]
  let K := s.toRingHom.eqLocusField (RingHom.id L) ⊓ r.toRingHom.eqLocusField (RingHom.id L)
  have hzL : IsPrimitiveRoot (c z) 3 := hz.map_of_injective c.injective
  have hs3 : s (x ^ 3) = x ^ 3 := by
    rw [map_pow, hsx, mul_pow, hzL.pow_eq_one, one_mul]
  have hr3 : r (x ^ 3) = x ^ 3 := by rw [map_pow, hrx]
  let π : K := ⟨x ^ 3, ⟨hs3, hr3⟩⟩
  let τ : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := s) (fun v => v.property.1)
  let g : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := r) (fun v => v.property.2)
  let I : Subgroup (L ≃ₐ[K] L) :=
    { carrier := {t | ∀ w : L, w ^ 3 = 1 → t w = w}
      one_mem' := fun w hw => rfl
      mul_mem' := fun ha hb w hw => by rw [AlgEquiv.mul_apply, hb w hw, ha w hw]
      inv_mem' := fun {t} ht w hw => t.injective (by simpa using (ht w hw).symm) }
  have ht : τ ∈ I := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := hzL.eq_pow_of_pow_eq_one hw
    change s (c z ^ i) = c z ^ i
    rw [map_pow, hsc]
  have hc : FixesRootsOfUnity 3 I := by
    intro t ht w
    exact ht _ ((mem_rootsOfUnity' 3 (w : Lˣ)).mp w.property)
  have hgz : g (c z) = (c z)⁻¹ := by
    change r (c z) = _
    rw [hrc, ← map_inv₀, Complex.star_def, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide))]
  have hgx : g x = x := hrx
  have htx : τ x = c z * x := hsx
  have hgi : g.symm x = x := by simpa using (congrArg g.symm hgx).symm
  have h1 : tameCharVal x τ = c z := by simp [tameCharVal, htx, hx]
  have h2 : tameCharVal x (g * τ * g⁻¹) = (c z)⁻¹ := by
    simp [tameCharVal, hgi, htx, map_mul, hgz, hgx, hx]
  refine ⟨K, π, I, g, τ, ?_, rfl, hc, ht, ?_, by rw [h1, h2]⟩
  · intro h
    have hh := congrArg Subtype.val h
    exact (pow_ne_zero 3 hx) hh
  · intro h
    rw [h, h1] at h2
    have he : c z ^ 2 = 1 := by
      rw [pow_two]
      calc
        c z * c z = c z * (c z)⁻¹ := congrArg (fun y => c z * y) h2
        _ = 1 := by
          have hcz : c z ≠ 0 := (_root_.map_ne_zero c).2 hz0
          exact @mul_inv_cancel₀ (RatFunc ℂ) _ (c z) hcz
    exact (by decide : ¬ 3 ∣ 2) (hzL.dvd_of_pow_eq_one 2 he)

end OMA.P_mo_348091

open OMA.P_mo_348091

theorem OMA.solution : type_of% @OMA.S_mo_348091.main := by
  refine ⟨p1, p2, p3, ?_, witness⟩
  intro K L _ _ _ n q _ π a I g hp ha hf hq t ht
  rw [conjLaw hp ha hf g t ht]
  simpa only [rootsOfUnity.coe_mkOfPowEq] using hq (rootsOfUnity.mkOfPowEq _ (charPow hp ha t))

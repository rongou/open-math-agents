import OMAStatements.S_mo_177195
import Mathlib
namespace OMA.P177195

open NumberField TensorProduct IsDedekindDomain

theorem nonint {K : Type} [Field K] [NumberField K] (y : K) (hy : IsIntegral ℤ y) (n : ℕ) (q : ℚ)
    (h : y ^ n = algebraMap ℚ K q) (hq : ∀ m : ℤ, (m : ℚ) ≠ q) : False := by
  have h1 : IsIntegral ℤ (algebraMap ℚ K q) := h ▸ hy.pow n
  have h2 : IsIntegral ℤ q := by
    have hinj : Function.Injective ((Algebra.ofId ℚ K).restrictScalars ℤ) :=
      (algebraMap ℚ K).injective
    exact (isIntegral_algHom_iff _ hinj).1 h1
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  exact hq m (by simpa using hm)

abbrev K4 := CyclotomicField 4 ℚ

instance ne4 : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩

instance cyc4 : IsCyclotomicExtension {4} ℚ K4 := CyclotomicField.isCyclotomicExtension 4 ℚ

noncomputable abbrev A4 := (∅ : Set (HeightOneSpectrum (𝓞 K4))).integer K4

theorem hA : (∅ : Set (HeightOneSpectrum (𝓞 K4))).integer K4 = ⊥ :=
  integer_empty (𝓞 K4) K4

theorem integral_of_mem (x : A4) : IsIntegral ℤ (x : K4) := by
  have hx : (x : K4) ∈ (⊥ : Subalgebra (𝓞 K4) K4) := hA ▸ x.2
  obtain ⟨r, hr⟩ := Algebra.mem_bot.1 hx
  rw [← hr]
  exact r.isIntegral_coe

theorem zeta_sq : (IsCyclotomicExtension.zeta 4 ℚ K4) ^ 2 = -1 := by
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K4
  have h2 := hζ.pow_of_dvd (p := 2) (by norm_num) (by norm_num)
  norm_num at h2
  exact h2.eq_neg_one_of_two_right

theorem zeta_mem : IsCyclotomicExtension.zeta 4 ℚ K4 ∈ (∅ : Set (HeightOneSpectrum (𝓞 K4))).integer K4 := by
  rw [hA]
  exact Algebra.mem_bot.2 ⟨(IsCyclotomicExtension.zeta_spec 4 ℚ K4).toInteger, rfl⟩

theorem not_two_dvd (y : A4) (h : 2 * y = 1 + ⟨_, zeta_mem⟩) : False := by
  set ζ := IsCyclotomicExtension.zeta 4 ℚ K4 with hζdef
  have c2 : ((2 : A4) : K4) = 2 := map_ofNat ((∅ : Set (HeightOneSpectrum (𝓞 K4))).integer K4).val 2
  have hK : 2 * (y : K4) = 1 + ζ := by
    have := congrArg Subtype.val h
    rw [MulMemClass.coe_mul, c2, AddMemClass.coe_add, OneMemClass.coe_one] at this
    exact this
  apply nonint (y : K4) (integral_of_mem y) 4 (-1/4) _ (fun m hm => by
    have : (4 : ℚ) * m = -1 := by rw [hm]; norm_num
    have : (4 : ℤ) * m = -1 := by exact_mod_cast this
    omega)
  have e : (2 * (y : K4)) ^ 4 = (1 + ζ) ^ 4 := by rw [hK]
  have z2 := zeta_sq
  rw [← hζdef] at z2
  simp only [map_div₀, map_neg, map_one, map_ofNat]
  linear_combination (1/16 : K4) * e + ((ζ ^ 2 + 4 * ζ + 5) / 16) * z2

theorem two_not_unit : Ideal.span {(2 : A4)} ≠ ⊤ := by
  intro htop
  have h1 : (1 : A4) ∈ Ideal.span {(2 : A4)} := htop ▸ Submodule.mem_top
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 h1
  have c2 : ((2 : A4) : K4) = 2 := map_ofNat ((∅ : Set (HeightOneSpectrum (𝓞 K4))).integer K4).val 2
  have hK : (u : K4) * 2 = 1 := by
    have := congrArg Subtype.val hu
    rw [MulMemClass.coe_mul, c2, OneMemClass.coe_one] at this
    exact this
  apply nonint (u : K4) (integral_of_mem u) 1 (1/2) _ (fun m hm => by
    have : (2 : ℚ) * m = 1 := by rw [hm]; norm_num
    have : (2 : ℤ) * m = 1 := by exact_mod_cast this
    omega)
  simp only [map_div₀, map_one, map_ofNat, pow_one]
  field_simp
  linear_combination hK

theorem free_A4 : Module.Free ℤ A4 := by
  have e1 : A4 ≃ₐ[𝓞 K4] (⊥ : Subalgebra (𝓞 K4) K4) := Subalgebra.equivOfEq _ _ hA
  have e2 : (⊥ : Subalgebra (𝓞 K4) K4) ≃ₐ[𝓞 K4] 𝓞 K4 :=
    Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective (𝓞 K4) K4)
  exact Module.Free.of_equiv (e1.trans e2).toRingEquiv.toAddEquiv.toIntLinearEquiv.symm

theorem odd_ne {B : Type} [CommRing B] [Nontrivial B] (h2 : (2 : B) = 0) (n : ℤ)
    (hn : (n : B) = 0) : Even n := by
  rcases Int.even_or_odd n with h | ⟨k, rfl⟩
  · exact h
  · exfalso
    push_cast at hn
    have : (2 : B) * k + 1 = 1 := by rw [h2]; ring
    rw [this] at hn
    exact one_ne_zero hn

theorem gen (B : Type) [CommRing B] [IsDomain B] [Algebra A4 B] (h2 : (2 : B) = 0)
    (m : ℕ) (e : A4 ⊗[ℤ] B ≃+* (Fin m → B)) : False := by
  set ζA : A4 := ⟨_, zeta_mem⟩ with hζA
  set ε : A4 := 1 + ζA with hε
  have hεsq : ε * ε = 2 * ζA := by
    apply Subtype.ext
    have z2 := zeta_sq
    have c2 : ((2 : A4) : K4) = 2 := map_ofNat ((∅ : Set (HeightOneSpectrum (𝓞 K4))).integer K4).val 2
    simp only [hε, hζA, MulMemClass.coe_mul, AddMemClass.coe_add, OneMemClass.coe_one, c2]
    linear_combination z2
  set z : A4 ⊗[ℤ] (B) := ε ⊗ₜ (1 : B) with hz
  have hz2 : z * z = 0 := by
    rw [hz, Algebra.TensorProduct.tmul_mul_tmul, hεsq, mul_one]
    have : (2 * ζA : A4) = (2 : ℤ) • ζA := by rw [zsmul_eq_mul]; norm_num
    rw [this, TensorProduct.smul_tmul, zsmul_eq_mul, mul_one, Int.cast_ofNat, h2,
      TensorProduct.tmul_zero]
  have hz0 : z = 0 := by
    have : e z * e z = 0 := by rw [← RingEquiv.map_mul, hz2, RingEquiv.map_zero]
    have : e z = 0 := by
      funext i
      have hi := congrFun this i
      simp only [Pi.mul_apply, Pi.zero_apply] at hi
      exact mul_self_eq_zero.1 hi
    exact e.injective (this.trans (RingEquiv.map_zero e).symm)
  haveI := free_A4
  let b := Module.Free.chooseBasis ℤ A4
  let bB := Algebra.TensorProduct.basis (B) b
  have hc : (TensorProduct.comm ℤ A4 (B)) z = (1 : B) ⊗ₜ ε := by
    rw [hz, TensorProduct.comm_tmul]
  rw [hz0, map_zero] at hc
  have hr := congrArg bB.repr hc
  rw [map_zero, Algebra.TensorProduct.basis_repr_tmul, one_smul] at hr
  have hev : ∀ j, Even (b.repr ε j) := by
    intro j
    have := congrArg (fun f => f j) hr
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.mapRange_apply] at this
    exact odd_ne h2 _ (by simpa using this.symm)
  let y : A4 := b.repr.symm ((b.repr ε).mapRange (fun t => t / 2) (by simp))
  have hy : 2 * y = ε := by
    apply b.repr.injective
    rw [show (2 : A4) * y = (2 : ℤ) • y by rw [zsmul_eq_mul]; norm_num, map_zsmul]
    ext j
    simp only [y, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, Finsupp.mapRange_apply,
      smul_eq_mul]
    obtain ⟨t, ht⟩ := hev j
    rw [ht]; omega
  exact not_two_dvd y hy

end OMA.P177195

open NumberField TensorProduct IsDedekindDomain OMA.P177195 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177195.main) := by
  intro H
  obtain ⟨P, hP, hPle⟩ := Ideal.exists_le_maximal _ two_not_unit
  have hPp : P.IsPrime := hP.isPrime
  obtain ⟨m, -, ⟨e⟩⟩ := H K4 ∅ Set.finite_empty (A4 ⧸ P)
  have h2 : (2 : A4 ⧸ P) = 0 := by
    have : (2 : A4) ∈ P := hPle (Ideal.mem_span_singleton_self 2)
    have := (Ideal.Quotient.eq_zero_iff_mem).2 this
    rwa [map_ofNat] at this
  exact gen (A4 ⧸ P) h2 m e

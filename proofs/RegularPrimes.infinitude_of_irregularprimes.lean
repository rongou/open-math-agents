import FormalConjectures.Wikipedia.RegularPrimes
import Mathlib

namespace OMA_Kummer

open NumberField NumberField.IsCMField NumberField.InfinitePlace NumberField.Units
open IsCyclotomicExtension Polynomial Finset Ideal Module
open scoped NumberField nonZeroDivisors Classical Real

noncomputable section

abbrev Kp (p : ℕ) := CyclotomicField p ℚ
abbrev Kplus (p : ℕ) := maximalRealSubfield (Kp p)

/-- Class number of a degree-1 number field is 1. -/
lemma classNumber_eq_one_of_finrank_one (F : Type*) [Field F] [NumberField F]
    (h : finrank ℚ F = 1) : classNumber F = 1 := by
  rw [classNumber_eq_one_iff]
  refine IsPrincipalIdealRing.of_surjective (algebraMap ℤ (𝓞 F)) fun x => ?_
  have hx : (x : F) ∈ (⊥ : Subalgebra ℚ F) := (Subalgebra.bot_eq_top_of_finrank_eq_one h) ▸ Algebra.mem_top
  obtain ⟨q, hq⟩ := Algebra.mem_bot.mp hx
  have hint : IsIntegral ℤ q := (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp (by rw [hq]; exact x.isIntegral_coe)
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact ⟨n, RingOfIntegers.ext (by rw [← hq, ← hn]; simp)⟩

/-- `p * a ^ 2 = b ^ 2` is impossible for prime `p` and `a ≠ 0`. -/
lemma no_sq (p a b : ℕ) (hp : p.Prime) (ha : a ≠ 0) (h : a ^ 2 * p = b ^ 2) : False := by
  have hb : b ≠ 0 := by
    rintro rfl; simp only [zero_pow two_ne_zero, mul_eq_zero, sq_eq_zero_iff] at h
    exact h.elim ha hp.ne_zero
  have := Fact.mk hp
  have h1 := congrArg (padicValNat p) h
  rw [padicValNat.mul (pow_ne_zero 2 ha) hp.ne_zero, padicValNat.pow a 2, padicValNat.pow b 2,
    padicValNat_self] at h1
  omega

/-- If ideal extension reflects principality, then `Nat.card (ClassGroup R) ∣ Nat.card (ClassGroup S)`. -/
lemma card_classGroup_dvd {R S : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S]
    [IsDedekindDomain S] [Algebra R S] (hinj : Function.Injective (algebraMap R S))
    (H : ∀ I : Ideal R, I ≠ ⊥ → (I.map (algebraMap R S)).IsPrincipal → I.IsPrincipal) :
    Nat.card (ClassGroup R) ∣ Nat.card (ClassGroup S) := by
  have hmap (I : (Ideal R)⁰) : (I : Ideal R).map (algebraMap R S) ∈ (Ideal S)⁰ := by
    rw [mem_nonZeroDivisors_iff_ne_zero, Ne, zero_eq_bot, map_eq_bot_iff_of_injective hinj]
    exact nonZeroDivisors.coe_ne_zero I
  let g : (Ideal R)⁰ →* (Ideal S)⁰ :=
    { toFun := fun I => ⟨_, hmap I⟩
      map_one' := Subtype.ext (by simp [Ideal.map_top])
      map_mul' := fun I J => Subtype.ext (by simp [Ideal.map_mul]) }
  let ψ : (Ideal R)⁰ →* ClassGroup S := ClassGroup.mk0.comp g
  have hψ (I J : (Ideal R)⁰) (h : ClassGroup.mk0 I = ClassGroup.mk0 J) : ψ I = ψ J := by
    obtain ⟨x, y, hx, hy, e⟩ := ClassGroup.mk0_eq_mk0_iff.mp h
    refine ClassGroup.mk0_eq_mk0_iff.mpr ⟨algebraMap R S x, algebraMap R S y,
      (map_ne_zero_iff _ hinj).mpr hx, (map_ne_zero_iff _ hinj).mpr hy, ?_⟩
    change span {algebraMap R S x} * Ideal.map (algebraMap R S) I =
      span {algebraMap R S y} * Ideal.map (algebraMap R S) J
    simpa [Ideal.map_mul, map_span] using congrArg (Ideal.map (algebraMap R S)) e
  let f (c : ClassGroup R) : ClassGroup S := ψ (ClassGroup.mk0_surjective c).choose
  have hf (I : (Ideal R)⁰) : f (ClassGroup.mk0 I) = ψ I :=
    hψ _ _ (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec
  let F : ClassGroup R →* ClassGroup S := MonoidHom.mk' f fun a b => by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective a; obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective b
    rw [← map_mul ClassGroup.mk0 I J, hf, hf, hf, map_mul]
  refine Subgroup.card_dvd_of_injective F ((injective_iff_map_eq_one F).mpr fun a ha => ?_)
  obtain ⟨⟨I, hI0⟩, rfl⟩ := ClassGroup.mk0_surjective a
  change f _ = 1 at ha; rw [hf] at ha
  exact (ClassGroup.mk0_eq_one_iff hI0).mpr (H I (nonZeroDivisors.coe_ne_zero ⟨I, hI0⟩)
    ((ClassGroup.mk0_eq_one_iff (hmap ⟨I, hI0⟩)).mp ha))

/-- Complex conjugation inverts roots of unity in `𝓞 K` for a CM field. -/
lemma conj_mul_self (K : Type*) [Field K] [NumberField K] [IsCMField K]
    (x : 𝓞 K) (n : ℕ) (hn : 0 < n) (hx : x ^ n = 1) :
    ringOfIntegersComplexConj K x * x = 1 := by
  have hxu : IsUnit x := IsUnit.of_pow_eq_one hx hn.ne'
  have hv : hxu.unit ∈ Units.torsion K :=
    (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext (by simpa using hx)⟩)
  have h1 := complexConj_torsion K ⟨hxu.unit, hv⟩
  have hx0 : (x : K) ≠ 0 := fun h0 => hxu.ne_zero (RingOfIntegers.ext (by simpa using h0))
  exact RingOfIntegers.ext (by change complexConj K (x : K) * (x : K) = 1; rw [show complexConj K (x : K) = (x : K)⁻¹ by simpa using h1, inv_mul_cancel₀ hx0])

section OddPrime
variable (p : ℕ) [hp : Fact p.Prime]

local instance (p : ℕ) [Fact p.Prime] : IsCyclotomicExtension {p} ℚ (Kp p) :=
  CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero p ℚ

local instance (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

lemma isCM_Kp (hp2 : p ≠ 2) : IsCMField (Kp p) :=
  Rat.isCMField (Kp p) (S := {p}) ⟨p, rfl, lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)⟩

lemma norm_delta_eq_p (hp2 : p ≠ 2) :
    let _ := isCM_Kp p hp2
    let hζ := zeta_spec p ℚ (Kp p)
    let zz : 𝓞 (Kp p) := hζ.toInteger
    absNorm (span {zz - ringOfIntegersComplexConj (Kp p) zz}) = p := by
  let _ := isCM_Kp p hp2
  set K := Kp p
  have hζ := zeta_spec p ℚ K
  set zz : 𝓞 K := hζ.toInteger
  have hzzp : zz ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hσz : ringOfIntegersComplexConj K zz * zz = 1 := conj_mul_self K zz p hp.out.pos hzzp
  have hzu : IsUnit zz := IsUnit.of_pow_eq_one hzzp hp.out.ne_zero
  have hδz : (zz - ringOfIntegersComplexConj K zz) * zz = zz ^ 2 - 1 := by linear_combination -hσz
  dsimp only
  rw [← span_singleton_mul_right_unit hzu _, hδz, absNorm_span_singleton]
  have hζ2 : IsPrimitiveRoot (zeta p ℚ K ^ 2) p :=
    hζ.pow_of_coprime 2 ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm hp2))
  have hn := hζ2.norm_sub_one_of_prime_ne_two' (K := ℚ) (cyclotomic.irreducible_rat hp.out.pos) hp2
  have hz : Algebra.norm ℤ (zz ^ 2 - 1) = (p : ℤ) := Int.cast_injective (α := ℚ) <| by
    rw [Algebra.coe_norm_int]; change Algebra.norm ℚ (algebraMap (𝓞 K) K (zz ^ 2 - 1)) = _
    rw [map_sub, map_pow, map_one]; exact hn
  rw [hz, Int.natAbs_natCast]

lemma classNumber_Kplus_dvd (hp2 : p ≠ 2) : classNumber (Kplus p) ∣ classNumber (Kp p) := by
  let _ := isCM_Kp p hp2
  set K := Kp p; set Kpos := Kplus p
  unfold classNumber; rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  refine card_classGroup_dvd (FaithfulSMul.algebraMap_injective _ _) fun I hI h => ?_
  obtain ⟨α, hα⟩ := h
  change Ideal.map (algebraMap (𝓞 Kpos) (𝓞 K)) I = span {α} at hα
  have hinj : Function.Injective (algebraMap (𝓞 Kpos) (𝓞 K)) := FaithfulSMul.algebraMap_injective _ _
  have hα0 : α ≠ 0 := by rintro rfl; exact hI ((map_eq_bot_iff_of_injective hinj).mp (by simpa using hα))
  have hσσ (x : 𝓞 K) : ringOfIntegersComplexConj K (ringOfIntegersComplexConj K x) = x :=
    RingOfIntegers.ext (complexConj_apply_apply K x)
  have h1 : Ideal.map (ringOfIntegersComplexConj K : 𝓞 K →+* 𝓞 K)
      (Ideal.map (algebraMap (𝓞 Kpos) (𝓞 K)) I) = Ideal.map (algebraMap (𝓞 Kpos) (𝓞 K)) I := by
    rw [Ideal.map_map]; congr 1; ext r; exact congrArg _ ((ringOfIntegersComplexConj K).commutes r)
  rw [hα, map_span, Set.image_singleton] at h1
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h1.symm
  replace hu : α * u = ringOfIntegersComplexConj K α := hu
  have h3 : (u : 𝓞 K) * ringOfIntegersComplexConj K u = 1 := mul_left_cancel₀ hα0 <| by
    rw [mul_one, ← mul_assoc, hu, ← map_mul, hu, hσσ]
  have huK : (u : K) * complexConj K (u : K) = 1 := by simpa using congrArg (algebraMap (𝓞 K) K) h3
  have hut : u ∈ Units.torsion K := (Units.mem_torsion K).mpr fun w => by
    have h4 : w (u : K) * w (complexConj K (u : K)) = 1 := by rw [← map_mul, huK, map_one]
    rw [infinitePlace_complexConj] at h4
    exact (mul_self_eq_one_iff.mp h4).resolve_right (by linarith [apply_nonneg w (u : K)])
  have hfin : IsOfFinOrder (u : K) := by
    obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion _).mp hut)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using congrArg (fun v : (𝓞 K)ˣ => ((v : 𝓞 K) : K)) hun⟩
  have hζ := zeta_spec p ℚ K
  obtain ⟨r, -, hr⟩ := hζ.exists_pow_or_neg_mul_pow_of_isOfFinOrder (hp.out.odd_of_ne_two hp2) hfin
  set zz : 𝓞 K := hζ.toInteger
  have hzzp : zz ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hu' : (u : 𝓞 K) = zz ^ r ∨ (u : 𝓞 K) = -zz ^ r := hr.imp
    (fun h => RingOfIntegers.ext (by change (u : K) = algebraMap (𝓞 K) K (zz ^ r); rw [map_pow]; exact h))
    (fun h => RingOfIntegers.ext (by change (u : K) = algebraMap (𝓞 K) K (-zz ^ r); rw [map_neg, map_pow]; exact h))
  obtain ⟨m, hm⟩ : ∃ m, p + 1 = 2 * m := by obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2; exact ⟨k + 1, by omega⟩
  set η : 𝓞 K := zz ^ (r * m)
  have hη2 : η ^ 2 = zz ^ r := by rw [← pow_mul, show r * m * 2 = r + p * r by nlinarith, pow_add, pow_mul, hzzp, one_pow, mul_one]
  have hηp : η ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, hzzp, one_pow]
  have hση : ringOfIntegersComplexConj K η * η = 1 := conj_mul_self K η p hp.out.pos hηp
  have hβspan : span {α * η} = span {α} := span_singleton_mul_right_unit (IsUnit.of_pow_eq_one hηp hp.out.ne_zero) α
  rcases hu' with hu' | hu'
  · have hβ : ringOfIntegersComplexConj K (α * η) = α * η := by rw [map_mul, ← hu, hu', ← hη2]; linear_combination (α * η) * hση
    obtain ⟨b, hb⟩ := (ringOfIntegersComplexConj_eq_self_iff K (α * η)).mp hβ
    have e : I.map (algebraMap (𝓞 Kpos) (𝓞 K)) = (span {b}).map (algebraMap (𝓞 Kpos) (𝓞 K)) := by
      rw [hα, map_span, Set.image_singleton, hb, hβspan]
    have e' := congrArg (comap (algebraMap (𝓞 Kpos) (𝓞 K))) e
    rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.comap_map_eq_self_of_faithfullyFlat] at e'
    exact ⟨⟨b, e'⟩⟩
  · exfalso
    have hβ : ringOfIntegersComplexConj K (α * η) = -(α * η) := by rw [map_mul, ← hu, hu', ← hη2]; linear_combination -(α * η) * hση
    set δ : 𝓞 K := zz - ringOfIntegersComplexConj K zz
    have hγ : ringOfIntegersComplexConj K (α * η * δ) = α * η * δ := by rw [map_mul, hβ, map_sub, hσσ]; ring
    obtain ⟨c, hc⟩ := (ringOfIntegersComplexConj_eq_self_iff K (α * η * δ)).mp hγ
    have e : I.map (algebraMap (𝓞 Kpos) (𝓞 K)) * span {δ} = (span {c}).map (algebraMap (𝓞 Kpos) (𝓞 K)) := by
      rw [hα, map_span, Set.image_singleton, hc, ← hβspan, Ideal.span_singleton_mul_span_singleton]
    have hfr : finrank (𝓞 Kpos) (𝓞 K) = 2 := by
      rw [← IsFractionRing.finrank_eq (𝓞 Kpos) Kpos (𝓞 K) K]; exact Algebra.IsQuadraticExtension.finrank_eq_two Kpos K
    have e2 := congrArg absNorm e
    rw [map_mul, norm_delta_eq_p p hp2, Ideal.absNorm_algebraMap, Ideal.absNorm_algebraMap, hfr] at e2
    exact no_sq p _ _ hp.out (by rwa [Ne, Ideal.absNorm_eq_zero_iff]) e2

/-- Every totally real number field has `torsionOrder F = 2`. -/
lemma torsionOrder_eq_two_of_isTotallyReal (F : Type*) [Field F] [NumberField F] [IsTotallyReal F] :
    torsionOrder F = 2 := by
  refine dvd_antisymm ?_ (even_iff_two_dvd.mp (even_torsionOrder F))
  obtain ⟨ζ, hζ⟩ := exists_zpow_surjective (Units.torsion F)
  have hord : orderOf ζ = torsionOrder F :=
    orderOf_eq_card_of_forall_mem_zpowers fun x => by obtain ⟨n, rfl⟩ := hζ x; exact ⟨n, rfl⟩
  rw [← hord]
  refine orderOf_dvd_of_pow_eq_one (Subtype.ext (Units.ext (RingOfIntegers.ext ?_)))
  let φ : F →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  have hreal : ComplexEmbedding.IsReal φ := IsTotallyReal.complexEmbedding_isReal φ
  have hconj : starRingEnd ℂ (φ (ζ.1 : F)) = φ (ζ.1 : F) :=
    RingHom.congr_fun (ComplexEmbedding.isReal_iff.mp hreal) (ζ.1 : F)
  have hnorm : ‖φ (ζ.1 : F)‖ = 1 := (Units.mem_torsion F).mp ζ.2 (InfinitePlace.mk φ)
  have hsq : (φ (ζ.1 : F)) ^ 2 = 1 := by
    rw [sq]; nth_rw 1 [← hconj]; rw [Complex.conj_mul', hnorm]; norm_num
  simpa using hsq

/-- Unit index `Q = indexRealUnits (CyclotomicField p ℚ) = 1` for odd prime `p`. -/
lemma indexRealUnits_Kp_eq_one (hp2 : p ≠ 2) :
    let _ := isCM_Kp p hp2
    indexRealUnits (Kp p) = 1 := by
  let _ := isCM_Kp p hp2
  set K := Kp p
  refine (indexRealUnits_eq_one_or_two K).resolve_right fun h2 => ?_
  obtain ⟨u, hu⟩ := (indexRealUnits_eq_two_iff K).mp h2
  have hneg : (-1 : (𝓞 K)ˣ) ∈ Units.torsion K :=
    (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hu.symm ▸ Subgroup.mem_top (⟨-1, hneg⟩ : Units.torsion K))
  set v : (𝓞 K)ˣ := u ^ k
  have hv : unitsMulComplexConjInv K v = ⟨-1, hneg⟩ := by rw [map_zpow, hk]
  have hv' : (v : 𝓞 K) = -(ringOfIntegersComplexConj K v) := by
    have h1 := congrArg (fun t : Units.torsion K => (t.1 : 𝓞 K)) hv
    have h2 : (v : 𝓞 K) * ((unitsComplexConj K v)⁻¹ : (𝓞 K)ˣ) = -1 := h1
    have h3 : (v : 𝓞 K) = -(unitsComplexConj K v : 𝓞 K) := by
      calc (v : 𝓞 K) = ((v : 𝓞 K) * ((unitsComplexConj K v)⁻¹ : (𝓞 K)ˣ)) * (unitsComplexConj K v : 𝓞 K) := by
              rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = -(unitsComplexConj K v : 𝓞 K) := by rw [h2, neg_one_mul]
    exact h3
  have hζ := zeta_spec p ℚ K
  set zz : 𝓞 K := hζ.toInteger
  set P : Ideal (𝓞 K) := span {zz - 1}
  have hconj_mod (x : 𝓞 K) : ringOfIntegersComplexConj K x - x ∈ P := by
    have hsub : Algebra.adjoin ℤ ({zz} : Set (𝓞 K)) = ⊤ := by
      rw [show zz = hζ.integralPowerBasis.gen from hζ.integralPowerBasis_gen.symm]
      exact hζ.integralPowerBasis.adjoin_gen_eq_top
    have hmem : x ∈ Algebra.adjoin ℤ ({zz} : Set (𝓞 K)) := hsub ▸ Algebra.mem_top
    induction hmem using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.mp hy]
      have hzzp : zz ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
      have hσz : ringOfIntegersComplexConj K zz * zz = 1 := conj_mul_self K zz p hp.out.pos hzzp
      have hsub1 : (ringOfIntegersComplexConj K zz - zz) * zz = -(zz ^ 2 - 1) := by linear_combination hσz
      have hdvd : zz - 1 ∣ ringOfIntegersComplexConj K zz - zz := by
        have h1 : zz - 1 ∣ (ringOfIntegersComplexConj K zz - zz) * zz := by
          rw [hsub1]; exact ⟨-(zz + 1), by ring⟩
        have hzu : IsUnit zz := IsUnit.of_pow_eq_one hzzp hp.out.ne_zero
        obtain ⟨q, hq⟩ := h1
        exact ⟨q * (hzu.unit⁻¹ : (𝓞 K)ˣ), by
          have := congrArg (· * ((hzu.unit⁻¹ : (𝓞 K)ˣ) : 𝓞 K)) hq
          simpa [mul_assoc, hzu.unit_spec] using this⟩
      exact mem_span_singleton.mpr hdvd
    | algebraMap r => simp [P]
    | add a b _ _ ha hb =>
      rw [map_add, show ringOfIntegersComplexConj K a + ringOfIntegersComplexConj K b - (a + b) =
        (ringOfIntegersComplexConj K a - a) + (ringOfIntegersComplexConj K b - b) by ring]
      exact P.add_mem ha hb
    | mul a b _ _ ha hb =>
      rw [map_mul, show ringOfIntegersComplexConj K a * ringOfIntegersComplexConj K b - a * b =
        (ringOfIntegersComplexConj K a - a) * ringOfIntegersComplexConj K b + a * (ringOfIntegersComplexConj K b - b) by ring]
      exact P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_left _ hb)
  have h2v : (2 : 𝓞 K) * (v : 𝓞 K) ∈ P := by
    have h := hconj_mod v
    have hσσ (x : 𝓞 K) : ringOfIntegersComplexConj K (ringOfIntegersComplexConj K x) = x :=
      RingOfIntegers.ext (complexConj_apply_apply K x)
    have hcv : ringOfIntegersComplexConj K v = -(v : 𝓞 K) := by
      have := congrArg (ringOfIntegersComplexConj K) hv'
      rw [map_neg, hσσ] at this; exact this
    rw [hcv, show -((v : 𝓞 K)) - (v : 𝓞 K) = -((2 : 𝓞 K) * (v : 𝓞 K)) by ring] at h
    exact P.neg_mem_iff.mp h
  have h2mem : (2 : 𝓞 K) ∈ P := by
    have := P.mul_mem_right ((v⁻¹ : (𝓞 K)ˣ) : 𝓞 K) h2v
    rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at this
  have : IsCyclotomicExtension {p ^ (0 + 1)} ℚ K := by rw [zero_add, pow_one]; infer_instance
  have hζ' : IsPrimitiveRoot (zeta p ℚ K) (p ^ (0 + 1)) := by simp [hζ]
  exact mem_span_singleton.not.mpr
    (hζ'.toInteger_sub_one_not_dvd_two (lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)).ne') h2mem

/-- `(discr (Kplus p)).natAbs = p ^ ((p - 3) / 2)`. -/
lemma natAbs_discr_Kplus (hp2 : p ≠ 2) :
    (discr (Kplus p)).natAbs = p ^ ((p - 3) / 2) := by
  let _ := isCM_Kp p hp2
  set K := Kp p; set Kpos := Kplus p
  have hdiscrK : (discr K).natAbs = p ^ (p - 2) := by
    rw [Rat.discr_prime p K, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
      Int.natAbs_one, one_pow, one_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hfr : finrank Kpos K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two Kpos K
  have htower : (discr K).natAbs = absNorm (differentIdeal (𝓞 Kpos) (𝓞 K)) * (discr Kpos).natAbs ^ 2 := by
    rw [← hfr]; exact natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow Kpos (𝓞 Kpos) K (𝓞 K)
  rw [hdiscrK] at htower
  have hζ := zeta_spec p ℚ K
  set zz : 𝓞 K := hζ.toInteger
  set δ : 𝓞 K := zz - ringOfIntegersComplexConj K zz
  have hδ_mem : δ ∈ differentIdeal (𝓞 Kpos) (𝓞 K) := by
    have hσσ (x : 𝓞 K) : ringOfIntegersComplexConj K (ringOfIntegersComplexConj K x) = x :=
      RingOfIntegers.ext (complexConj_apply_apply K x)
    obtain ⟨θ, hθ⟩ := (ringOfIntegersComplexConj_eq_self_iff K (zz + ringOfIntegersComplexConj K zz)).mp (by rw [map_add, hσσ, add_comm])
    let Q : Polynomial (𝓞 Kpos) := X ^ 2 - C θ * X + 1
    have hQdeg : Q.natDegree = 2 := by
      dsimp [Q]; compute_degree!
    have hQmon : Q.Monic := by
      rw [Monic, Polynomial.leadingCoeff, hQdeg]
      simp [Q, Polynomial.coeff_one]
    have hQroot : aeval zz Q = 0 := by
      have hzzp : zz ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
      have hσz : ringOfIntegersComplexConj K zz * zz = 1 := conj_mul_self K zz p hp.out.pos hzzp
      simp only [Q, map_add, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C]
      have hθ' : algebraMap (𝓞 Kpos) (𝓞 K) θ = zz + ringOfIntegersComplexConj K zz := hθ
      rw [hθ']; linear_combination -hσz
    have hint_zz : IsIntegral (𝓞 Kpos) zz := IsIntegral.tower_top (R := ℤ) (Algebra.IsIntegral.isIntegral zz)
    have hdvd : minpoly (𝓞 Kpos) zz ∣ Q := minpoly.isIntegrallyClosed_dvd hint_zz hQroot
    have hdeg : (minpoly (𝓞 Kpos) zz).natDegree = 2 := by
      have hle : (minpoly (𝓞 Kpos) zz).natDegree ≤ 2 := by
        have hQne : Q ≠ 0 := hQmon.ne_zero
        exact (natDegree_le_of_dvd hdvd hQne).trans hQdeg.le
      have hge : 2 ≤ (minpoly (𝓞 Kpos) zz).natDegree := by
        by_contra hlt
        have hpos : 0 < (minpoly (𝓞 Kpos) zz).natDegree := minpoly.natDegree_pos hint_zz
        have hdeg1 : (minpoly (𝓞 Kpos) zz).natDegree = 1 := by omega
        have hm := minpoly.monic hint_zz
        have hlin := Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le hdeg1.le)
        have hc1 : (minpoly (𝓞 Kpos) zz).coeff 1 = 1 := by rw [← hdeg1]; exact hm
        rw [hc1, map_one, one_mul] at hlin
        have hrt := minpoly.aeval (𝓞 Kpos) zz
        rw [hlin, map_add, aeval_X, aeval_C] at hrt
        have hreal : ringOfIntegersComplexConj K zz = zz := by
          have h1 : zz = algebraMap (𝓞 Kpos) (𝓞 K) (-((minpoly (𝓞 Kpos) zz).coeff 0)) := by
            rw [map_neg]; exact eq_neg_of_add_eq_zero_left hrt
          rw [h1]; exact (ringOfIntegersComplexConj K).commutes _
        have hzzp : zz ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
        have hσz : ringOfIntegersComplexConj K zz * zz = 1 := conj_mul_self K zz p hp.out.pos hzzp
        rw [hreal, ← sq] at hσz
        have h2p : p ∣ 2 := hζ.toInteger_isPrimitiveRoot.dvd_of_pow_eq_one 2 hσz
        exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2p |>.resolve_left hp.out.ne_one)
      omega
    have hmin_eq : minpoly (𝓞 Kpos) zz = Q := Polynomial.eq_of_monic_of_associated
      (minpoly.monic hint_zz) hQmon
      (associated_of_dvd_dvd hdvd (by
        obtain ⟨R, hR⟩ := hdvd
        have hRdeg : R.natDegree = 0 := by
          have h1 := congrArg natDegree hR
          rw [Polynomial.natDegree_mul (minpoly.ne_zero hint_zz)
            (fun h0 => hQmon.ne_zero (by rw [hR, h0, mul_zero])), hdeg, hQdeg] at h1
          omega
        have hRmon : R.Monic := (minpoly.monic hint_zz).of_mul_monic_left (hR ▸ hQmon)
        have hR1 : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hRmon hRdeg
        rw [hR, hR1, mul_one]))
    have hadj : Algebra.adjoin Kpos ({algebraMap (𝓞 K) K zz} : Set K) = ⊤ := by
      suffices ∀ x : K, x ∈ Algebra.adjoin Kpos ({algebraMap (𝓞 K) K zz} : Set K) from
        eq_top_iff.mpr fun x _ => this x
      intro x
      have hx : x ∈ Algebra.adjoin ℚ ({zeta p ℚ K} : Set K) := by
        rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; exact Algebra.mem_top
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact Algebra.subset_adjoin (by rw [Set.mem_singleton_iff] at hy ⊢; exact hy)
      | algebraMap r =>
        have hq : algebraMap ℚ K r = algebraMap Kpos K (algebraMap ℚ Kpos r) := rfl
        rw [hq]; exact Subalgebra.algebraMap_mem _ _
      | add _ _ _ _ ha hb => exact Subalgebra.add_mem _ ha hb
      | mul _ _ _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
    have hm := aeval_derivative_mem_differentIdeal (A := 𝓞 Kpos) (K := Kpos) (L := K) zz hadj
    rw [hmin_eq] at hm
    have hderiv : aeval zz (derivative Q) = δ := by
      have hθ' : algebraMap (𝓞 Kpos) (𝓞 K) θ = zz + ringOfIntegersComplexConj K zz := hθ
      simp only [Q, derivative_add, derivative_X_pow, derivative_mul, derivative_C,
        derivative_X, derivative_one, zero_mul, mul_one, zero_add, add_zero, map_sub, map_mul,
        map_pow, aeval_C, aeval_X, Nat.cast_ofNat, map_ofNat]
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, hθ']; dsimp [δ]; ring
    rwa [hderiv] at hm
  have hdvd_diff : absNorm (differentIdeal (𝓞 Kpos) (𝓞 K)) ∣ p :=
    (Ideal.absNorm_dvd_absNorm_of_le (span_le.mpr (Set.singleton_subset_iff.mpr hδ_mem))).trans
      (norm_delta_eq_p p hp2).dvd
  have hdiff_eq : absNorm (differentIdeal (𝓞 Kpos) (𝓞 K)) = p := by
    rcases (Nat.dvd_prime hp.out).mp hdvd_diff with h1 | hp_eq
    · exfalso
      rw [h1, one_mul] at htower
      have hval := congrArg (padicValNat p) htower
      rw [padicValNat.pow _ (p - 2), padicValNat_self, mul_one, padicValNat.pow _ 2] at hval
      obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
      have hp2le := hp.out.two_le
      clear * - hval hk hp2le; omega
    · exact hp_eq
  rw [hdiff_eq] at htower
  have hsq : (discr Kpos).natAbs ^ 2 = (p ^ ((p - 3) / 2)) ^ 2 := by
    have h3 : 3 ≤ p := by have := hp.out.two_le; omega
    obtain ⟨k, hk⟩ := hp.out.odd_of_ne_two hp2
    have heq : p ^ (p - 2) = p * (p ^ ((p - 3) / 2)) ^ 2 := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos (htower.symm.trans heq)
  exact (Nat.pow_left_inj two_ne_zero).mp hsq

/-- Exact ratio of Dedekind zeta residues `Res(ζ_K) / Res(ζ_{K⁺})`. -/
lemma dedekindZeta_residue_div (hp2 : p ≠ 2) :
    let m := (p - 1) / 2
    let hMinus := classNumber (Kp p) / classNumber (Kplus p)
    dedekindZeta_residue (Kp p) / dedekindZeta_residue (Kplus p) =
      (2 : ℝ) ^ (m - 1) * π ^ m / ((p : ℝ) * Real.sqrt ((p : ℝ) ^ m)) * (hMinus : ℝ) := by
  let _ := isCM_Kp p hp2
  set K := Kp p; set Kpos := Kplus p; set m := (p - 1) / 2
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hm_pos : 1 ≤ m := by obtain ⟨k, hk⟩ := hodd; have := hp.out.two_le; omega
  have h2m : 2 * m = p - 1 := by obtain ⟨k, hk⟩ := hodd; omega
  have hfrK : finrank ℚ K = p - 1 := by
    rw [Rat.finrank p K, Nat.totient_prime hp.out]
  have hfrKpos : finrank ℚ Kpos = m := by
    have h := Module.finrank_mul_finrank ℚ Kpos K
    rw [hfrK, Algebra.IsQuadraticExtension.finrank_eq_two Kpos K, ← h2m] at h; omega
  have hrK : nrRealPlaces K = 0 := IsTotallyComplex.nrRealPlaces_eq_zero K
  have hcK : nrComplexPlaces K = m := by
    have h := IsTotallyComplex.finrank K; rw [hfrK, ← h2m] at h; omega
  have hrKp : nrRealPlaces Kpos = m := by rw [← IsTotallyReal.finrank Kpos, hfrKpos]
  have hcKp : nrComplexPlaces Kpos = 0 := IsTotallyReal.nrComplexPlaces_eq_zero Kpos
  have htorK : torsionOrder K = 2 * p := by
    rw [Rat.torsionOrder_eq (n := p) (K := K), if_neg (Nat.not_even_iff_odd.mpr hodd)]
  have htorKp : torsionOrder Kpos = 2 := torsionOrder_eq_two_of_isTotallyReal Kpos
  have hrankK : NumberField.Units.rank K = m - 1 := by
    rw [NumberField.Units.rank]
    have hcard : Fintype.card (InfinitePlace K) = m := by
      rw [← hcK, nrComplexPlaces]
      exact (Fintype.card_congr (Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex)).symm
    rw [hcard]
  have hreg : regulator K / regulator Kpos = (2 : ℝ) ^ (m - 1) := by
    rw [regulator_div_regulator_eq_two_pow_mul_indexRealUnits_inv K, indexRealUnits_Kp_eq_one p hp2,
      Nat.cast_one, inv_one, mul_one, hrankK]
  have hdK : (|(discr K : ℝ)|) = (p : ℝ) ^ (p - 2) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Rat.discr_prime p K,
      Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_pow, Int.natAbs_natCast]; push_cast; rfl
  have hdKp : (|(discr Kpos : ℝ)|) = (p : ℝ) ^ (m - 1) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, natAbs_discr_Kplus p hp2,
      show (p - 3) / 2 = m - 1 by obtain ⟨k, hk⟩ := hodd; omega]; push_cast; rfl
  have hdivH : ((classNumber K / classNumber Kpos : ℕ) : ℝ) = (classNumber K : ℝ) / (classNumber Kpos : ℝ) := by
    rw [Nat.cast_div (classNumber_Kplus_dvd p hp2) (Nat.cast_ne_zero.mpr (classNumber_pos Kpos).ne')]
  have hsqrt : Real.sqrt ((p : ℝ) ^ (p - 2)) = Real.sqrt ((p : ℝ) ^ (m - 1)) * Real.sqrt ((p : ℝ) ^ m) := by
    rw [← Real.sqrt_mul (by positivity), ← pow_add]; congr 2; omega
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hsq1 : Real.sqrt ((p : ℝ) ^ (m - 1)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : Real.sqrt ((p : ℝ) ^ m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hregp : regulator Kpos ≠ 0 := (regulator_pos Kpos).ne'
  have hclp : (classNumber Kpos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (classNumber_pos Kpos).ne'
  dsimp only
  change dedekindZeta_residue K / dedekindZeta_residue Kpos =
    (2 : ℝ) ^ (m - 1) * π ^ m / ((p : ℝ) * Real.sqrt ((p : ℝ) ^ m)) * ((classNumber K / classNumber Kpos : ℕ) : ℝ)
  rw [dedekindZeta_residue_def, dedekindZeta_residue_def, hrK, hcK, hrKp, hcKp, htorK, htorKp,
    hdK, hdKp, hdivH, hsqrt]
  rw [show regulator K = (2 : ℝ) ^ (m - 1) * regulator Kpos from (div_eq_iff hregp).mp hreg]
  simp only [pow_zero, one_mul, mul_one, mul_pow, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hp0, hsq1, hsq2, hregp, hclp]

end OddPrime

/-! ### Part 5: Purely elementary `ℤ[X]` + `ZMod (p ^ (2m))` + Faulhaber + Voronoi congruence -/
section ModP2

lemma bernoulli'_den_not_dvd (p : ℕ) [hp : Fact p.Prime] :
    ∀ r < p - 1, ¬ p ∣ (bernoulli' r).den := by
  intro r; induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr
    have hsb := sum_bernoulli' (r + 1)
    rw [sum_range_succ, Nat.choose_succ_self_right] at hsb
    have hbr : ((r + 1 : ℕ) : ℚ) * bernoulli' r =
        (r + 1 : ℕ) - ∑ i ∈ range r, (((r + 1).choose i : ℕ) : ℚ) * bernoulli' i := by
      linarith
    -- Multiply by D = ∏ i ∈ range r, (bernoulli' i).den
    let D : ℕ := ∏ i ∈ range r, (bernoulli' i).den
    have hD_not_dvd : ¬ p ∣ D := by
      intro hdiv
      obtain ⟨i, hi, hpi⟩ := hp.out.prime.dvd_finsetProd_iff _ |>.mp hdiv
      exact ih i (mem_range.mp hi) (lt_trans (mem_range.mp hi) hr) hpi
    have hInt : ∃ z : ℤ, ((D : ℚ) * ((r + 1 : ℕ) : ℚ)) * bernoulli' r = (z : ℚ) := by
      rw [mul_assoc, hbr, mul_sub, mul_sum]
      refine ⟨(D : ℤ) * (r + 1 : ℕ) - ∑ i ∈ range r,
        ((D / (bernoulli' i).den : ℕ) : ℤ) * ((r + 1).choose i : ℕ) * (bernoulli' i).num, ?_⟩
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]; congr 1
      refine sum_congr rfl fun i hi => ?_
      have hdvd : (bernoulli' i).den ∣ D := dvd_prod_of_mem _ hi
      have hden0 : ((bernoulli' i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli' i).den_nz
      conv_lhs => rw [← Rat.num_div_den (bernoulli' i)]
      rw [Nat.cast_div hdvd hden0]; field_simp [hden0]
    obtain ⟨z, hz⟩ := hInt
    have hnum_den : (bernoulli' r).den ∣ D * (r + 1) := by
      have h1 : ((D * (r + 1) : ℕ) : ℚ) * ((bernoulli' r).num / (bernoulli' r).den) = (z : ℚ) := by
        rw [Rat.num_div_den]; simpa [Nat.cast_mul] using hz
      have hden0 : ((bernoulli' r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli' r).den_nz
      rw [← mul_div_assoc, div_eq_iff hden0] at h1
      have h2 : ((D * (r + 1) : ℕ) : ℤ) * (bernoulli' r).num = z * (bernoulli' r).den :=
        Int.cast_injective (α := ℚ) (by simpa [Int.cast_mul, Int.cast_natCast] using h1)
      have hcop : IsCoprime ((bernoulli' r).den : ℤ) (bernoulli' r).num :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using (bernoulli' r).reduced.symm)
      have h3 : ((bernoulli' r).den : ℤ) ∣ ((D * (r + 1) : ℕ) : ℤ) :=
        hcop.dvd_of_dvd_mul_right ⟨z, by linarith⟩
      exact Int.natCast_dvd_natCast.mp h3
    intro hpr
    have hmul : p ∣ D * (r + 1) := dvd_trans hpr hnum_den
    rcases hp.out.dvd_mul.mp hmul with h1 | h2
    · exact hD_not_dvd h1
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) (by omega) h2

/-- Faulhaber mod `p ^ 2`: for `2 ≤ k ≤ p - 3` even, `(bernoulli' k).den * ∑_{a=1}^{p-1} a^k = (bernoulli' k).num * p` in `ZMod (p ^ 2)`. -/
lemma sum_pow_mod_p_sq (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3) (hke : Even k) :
    ((bernoulli' k).den : ZMod (p ^ 2)) * (∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) ^ k) =
      ((bernoulli' k).num : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have hk0 : k ≠ 0 := by omega
  have hsum0 : ∑ a ∈ range p, (a : ℚ) ^ k = ∑ a ∈ Ico 1 p, (a : ℚ) ^ k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.out.pos, Nat.cast_zero, zero_pow hk0, zero_add]
  have hF := sum_range_pow p k
  rw [hsum0] at hF
  have hbe (r : ℕ) : _root_.bernoulli r = (-1 : ℚ) ^ r * bernoulli' r := by
    rw [bernoulli'_eq_bernoulli, ← mul_assoc, ← mul_pow]; norm_num
  have hbk : _root_.bernoulli k = bernoulli' k := by
    rw [hbe, hke.neg_one_pow, one_mul]
  let D : ℕ := ∏ r ∈ range (k + 1), (_root_.bernoulli r).den
  have hD_not_dvd : ¬ p ∣ D := by
    intro hdiv
    obtain ⟨r, hr, hpr⟩ := hp.out.prime.dvd_finsetProd_iff _ |>.mp hdiv
    have hden_eq : (_root_.bernoulli r).den = (bernoulli' r).den := by
      rw [hbe]; rcases Nat.even_or_odd r with he | ho
      · rw [he.neg_one_pow, one_mul]
      · rw [ho.neg_one_pow, neg_one_mul, Rat.den_neg_eq_den]
    rw [hden_eq] at hpr
    exact bernoulli'_den_not_dvd p r (by have := mem_range.mp hr; omega) hpr
  have hEqQ : (D : ℚ) * ((k + 1 : ℕ) : ℚ) * (∑ a ∈ Ico 1 p, (a : ℚ) ^ k) =
      ∑ r ∈ range (k + 1), ((D / (_root_.bernoulli r).den : ℕ) : ℚ) * (_root_.bernoulli r).num *
        ((k + 1).choose r : ℕ) * (p : ℚ) ^ (k + 1 - r) := by
    rw [hF, mul_sum]; refine sum_congr rfl fun r hr => ?_
    have hdvd : (_root_.bernoulli r).den ∣ D := dvd_prod_of_mem _ hr
    have hden0 : ((_root_.bernoulli r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (_root_.bernoulli r).den_nz
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    conv_lhs => rw [← Rat.num_div_den (_root_.bernoulli r)]
    rw [Nat.cast_div hdvd hden0, Nat.cast_add, Nat.cast_one]; field_simp [hden0, hk1]
  have hEqZ : ((D : ℤ) * (k + 1 : ℕ)) * (∑ a ∈ Ico 1 p, (a : ℤ) ^ k) =
      ∑ r ∈ range (k + 1), ((D / (_root_.bernoulli r).den : ℕ) : ℤ) * (_root_.bernoulli r).num *
        ((k + 1).choose r : ℕ) * (p : ℤ) ^ (k + 1 - r) :=
    Int.cast_injective (α := ℚ) (by simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow]; exact hEqQ)
  have hMod := congrArg (Int.castRingHom (ZMod (p ^ 2))) hEqZ
  simp only [map_mul, map_sum, map_pow, map_natCast, eq_intCast] at hMod
  rw [sum_range_succ] at hMod
  have hZero : ∑ r ∈ range k, (((D / (_root_.bernoulli r).den : ℕ) : ZMod (p ^ 2)) * ((_root_.bernoulli r).num : ZMod (p ^ 2)) *
      (((k + 1).choose r : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) ^ (k + 1 - r)) = 0 :=
    sum_eq_zero fun r hr => by
      have hge2 : 2 ≤ k + 1 - r := by have := mem_range.mp hr; omega
      have hp0 : (p : ZMod (p ^ 2)) ^ (k + 1 - r) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p hge2
      rw [hp0, mul_zero]
  rw [hZero, zero_add, Nat.choose_succ_self_right, show k + 1 - k = 1 by omega, pow_one, hbk] at hMod
  have hD_split : ((D : ZMod (p ^ 2))) =
      ((D / (bernoulli' k).den : ℕ) : ZMod (p ^ 2)) * ((bernoulli' k).den : ZMod (p ^ 2)) := by
    have hdvd : (bernoulli' k).den ∣ D := by rw [← hbk]; exact dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_self k))
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  have hu1 : IsUnit (((D / (bernoulli' k).den : ℕ) : ZMod (p ^ 2))) := by
    rw [ZMod.isUnit_iff_coprime]
    refine (Nat.coprime_pow_right_iff two_pos _ _).mpr ((hp.out.coprime_iff_not_dvd.mpr fun hdiv => ?_).symm)
    have hdvd : (bernoulli' k).den ∣ D := by rw [← hbk]; exact dvd_prod_of_mem _ (mem_range.mpr (Nat.lt_succ_self k))
    exact hD_not_dvd (dvd_trans hdiv (Nat.div_dvd_of_dvd hdvd))
  have hu2 : IsUnit (((k + 1 : ℕ) : ZMod (p ^ 2))) := by
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_pow_right_iff two_pos _ _).mpr ((hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega))).symm)
  have hMod' : (((D / (bernoulli' k).den : ℕ) : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))) *
      (((bernoulli' k).den : ZMod (p ^ 2)) * ∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) ^ k) =
      (((D / (bernoulli' k).den : ℕ) : ZMod (p ^ 2)) * ((k + 1 : ℕ) : ZMod (p ^ 2))) *
      (((bernoulli' k).num : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
    rw [hD_split] at hMod; linear_combination hMod
  exact (hu1.mul hu2).mul_left_cancel hMod'

/-- `a ≡ b (mod p)` implies `a ^ p = b ^ p` in `ZMod (p ^ 2)`. -/
lemma pow_p_mod_p_sq (p : ℕ) [Fact p.Prime] {a b : ℕ} (h : a % p = b % p) :
    (a : ZMod (p ^ 2)) ^ p = (b : ZMod (p ^ 2)) ^ p := by
  obtain ⟨t, ht⟩ : (p : ℤ) ∣ (a : ℤ) - b := by rw [← Int.modEq_iff_dvd]; exact Int.natCast_modEq_iff.mpr h.symm
  have ha : (a : ZMod (p ^ 2)) = (t : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + (b : ZMod (p ^ 2)) := by
    have := congrArg (Int.castRingHom (ZMod (p ^ 2))) (show (a : ℤ) = t * p + b by linarith)
    simpa [mul_comm] using this
  rw [ha, add_pow, sum_range_succ']
  have h0 : ∑ i ∈ range p, ((t : ZMod (p ^ 2)) * p) ^ (i + 1) * (b : ZMod (p ^ 2)) ^ (p - (i + 1)) * (p.choose (i + 1) : ZMod (p ^ 2)) = 0 :=
    sum_eq_zero fun i _ => by
      rcases eq_or_ne i 0 with rfl | hi0
      · simp only [zero_add, pow_one, Nat.choose_one_right]
        have hp2z : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
        linear_combination (t : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) ^ (p - 1) * hp2z
      · have hp2z : (p : ZMod (p ^ 2)) ^ (i + 1) = 0 := by
          rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p (by omega)
        rw [mul_pow, hp2z, mul_zero, zero_mul, zero_mul]
  rw [h0, zero_add]; simp

/-- Voronoi congruence in `ZMod (p ^ 2)`: for `2 ≤ k ≤ p - 3`,
`k * ∑_{a=1}^{p-1} a * (a ^ p) ^ (k - 1) = ∑_{a=1}^{p-1} a ^ k` in `ZMod (p ^ 2)`. -/
lemma voronoi_mod_p_sq (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk2 : 2 ≤ k) (hkp : k ≤ p - 3) :
    (k : ZMod (p ^ 2)) * (∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ p) ^ (k - 1)) =
      ∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) ^ k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set c : ℕ := g.val.val
  let π1 := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hc_cop : Nat.Coprime c p := (ZMod.isUnit_iff_coprime _ _).mp ⟨g, by simp [c]⟩
  have hck_ne : (c : ZMod p) ^ k ≠ 1 := fun h1 => by
    have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [c] using h1))
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out] at hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hck_unit : IsUnit ((c : ZMod (p ^ 2)) ^ k - 1) := by
    have hge1 : 1 ≤ c ^ k := Nat.one_le_pow k c (Nat.pos_of_ne_zero fun h0 => by
      rw [h0, Nat.coprime_zero_left] at hc_cop; exact hp.out.ne_one hc_cop)
    have hnd : ¬ p ∣ (c ^ k - 1) := fun hdvd => by
      have h0 : ((c ^ k - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0; exact hck_ne h0
    rw [show (c : ZMod (p ^ 2)) ^ k - 1 = ((c ^ k - 1 : ℕ) : ZMod (p ^ 2)) by rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one]]
    exact (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_pow_right_iff two_pos _ _).mpr (hp.out.coprime_iff_not_dvd.mpr hnd).symm)
  have hbij : ∀ s : ℕ → ZMod (p ^ 2), ∑ a ∈ Ico 1 p, s ((c * a) % p) = ∑ a ∈ Ico 1 p, s a := fun s =>
    sum_nbij (fun a => (c * a) % p)
      (fun a ha => mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
        have ha' := mem_Ico.mp ha
        rcases hp.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h2 | h2
        · exact hp.out.ne_one (Nat.eq_one_of_dvd_coprimes hc_cop h2 dvd_rfl)
        · exact Nat.not_dvd_of_pos_of_lt ha'.1 ha'.2 h2, Nat.mod_lt _ hp.out.pos⟩)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1 := mem_Ico.mp ha₁; have h2 := mem_Ico.mp ha₂
        have hc0 : (c : ZMod p) ≠ 0 := fun h0 =>
          hp.out.ne_one (Nat.eq_one_of_dvd_coprimes hc_cop ((ZMod.natCast_eq_zero_iff _ _).mp h0) dvd_rfl)
        have hae := (ZMod.natCast_eq_natCast_iff _ _ _).mp (mul_left_cancel₀ hc0
          (show (c : ZMod p) * a₁ = (c : ZMod p) * a₂ by
            rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]; exact heq))
        rwa [Nat.ModEq, Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2] at hae)
      (fun b hb => by
        have hb' := mem_Ico.mp hb
        have hb0 : (b : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt hb'.1 hb'.2 ((ZMod.natCast_eq_zero_iff _ _).mp h0)
        let u : (ZMod p)ˣ := g⁻¹ * Units.mk0 (b : ZMod p) hb0
        refine ⟨u.val.val, mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 =>
          u.ne_zero (by rw [← ZMod.natCast_zmod_val u.val, h0, Nat.cast_zero]), ZMod.val_lt u.val⟩, ?_⟩
        have hmul : (c * u.val.val : ℕ) % p = b % p := by
          rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          change (g : ZMod p) * ((g⁻¹ * Units.mk0 (b : ZMod p) hb0 : (ZMod p)ˣ) : ZMod p) = (b : ZMod p)
          rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, Units.val_mk0]
        rwa [Nat.mod_eq_of_lt hb'.2] at hmul)
      (fun _ _ => rfl)
  have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hEqA : ((c : ZMod (p ^ 2)) ^ k - 1) * (∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) ^ k) =
      (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ∑ a ∈ Ico 1 p, ((c * a / p : ℕ) : ZMod (p ^ 2)) * (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (k - 1) := by
    have hterm (a : ℕ) : ((c * a : ℕ) : ZMod (p ^ 2)) ^ k =
        (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ k +
        (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2)) * (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (k - 1) := by
      have hsplit : ∑ i ∈ range k, ((p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2))) ^ (i + 1) *
          (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (k - (i + 1)) * (k.choose (i + 1) : ZMod (p ^ 2)) =
          ((p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2))) ^ 1 *
          (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (k - 1) * (k.choose 1 : ZMod (p ^ 2)) := by
        rw [show k = (k - 1) + 1 by omega, sum_range_succ']
        have hzero : ∑ i ∈ range (k - 1), ((p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2))) ^ (i + 1 + 1) *
            (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ ((k - 1 + 1) - (i + 1 + 1)) * ((k - 1 + 1).choose (i + 1 + 1) : ZMod (p ^ 2)) = 0 :=
          sum_eq_zero fun i _ => by
            have hp0 : (p : ZMod (p ^ 2)) ^ (i + 1 + 1) = 0 := by
              rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p (by omega)
            rw [mul_pow, hp0, zero_mul, zero_mul, zero_mul]
        rw [hzero, zero_add, show k - 1 + 1 = k by omega]
      conv_lhs => rw [← Nat.div_add_mod (c * a) p]
      rw [Nat.cast_add, Nat.cast_mul, add_pow, sum_range_succ', hsplit]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right]; ring
    have hsum := sum_congr (s₁ := Ico 1 p) rfl fun a _ => hterm a
    simp_rw [Nat.cast_mul, mul_pow, ← mul_sum, sum_add_distrib,
      hbij (fun a => (a : ZMod (p ^ 2)) ^ k), mul_assoc, ← mul_sum] at hsum
    linear_combination hsum
  set S : ZMod (p ^ 2) := ∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ p) ^ (k - 1)
  have hmul_p_flt (x : ℕ) : (p : ZMod (p ^ 2)) * (x : ZMod (p ^ 2)) ^ p = (p : ZMod (p ^ 2)) * (x : ZMod (p ^ 2)) := by
    have h1 : x ≤ x ^ p := Nat.le_self_pow hp.out.ne_zero x
    obtain ⟨t, ht⟩ : p ∣ x ^ p - x := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, ZMod.pow_card, sub_self]
    have hz : (x : ZMod (p ^ 2)) ^ p - (x : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      rw [← Nat.cast_pow, ← Nat.cast_sub h1, ht, Nat.cast_mul]
    linear_combination (p : ZMod (p ^ 2)) * hz + (t : ZMod (p ^ 2)) * hp2z
  have hmul_p_flt_pow (x n : ℕ) : (p : ZMod (p ^ 2)) * ((x : ZMod (p ^ 2)) ^ p) ^ n = (p : ZMod (p ^ 2)) * (x : ZMod (p ^ 2)) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ ((x : ZMod (p ^ 2)) ^ p) n, pow_succ (x : ZMod (p ^ 2)) n, ← mul_assoc, ih]
      linear_combination (x : ZMod (p ^ 2)) ^ n * hmul_p_flt x
  have hEqB : ((c : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) ^ p) ^ (k - 1) - 1) * S =
      (p : ZMod (p ^ 2)) * ∑ a ∈ Ico 1 p, ((c * a / p : ℕ) : ZMod (p ^ 2)) * (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (k - 1) := by
    have hterm (a : ℕ) : ((c : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) ^ p) ^ (k - 1)) *
        ((a : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ p) ^ (k - 1)) =
        (p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2)) * (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (k - 1) +
        (((c * a) % p : ℕ) : ZMod (p ^ 2)) * ((((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ p) ^ (k - 1) := by
      have hdiv : (c : ZMod (p ^ 2)) * (a : ZMod (p ^ 2)) =
          (p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2)) + (((c * a) % p : ℕ) : ZMod (p ^ 2)) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
      have hω : ((c : ZMod (p ^ 2)) ^ p) ^ (k - 1) * ((a : ZMod (p ^ 2)) ^ p) ^ (k - 1) =
          ((((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ p) ^ (k - 1) := by
        rw [← mul_pow, ← mul_pow, ← Nat.cast_mul, pow_p_mod_p_sq p (Nat.mod_mod _ _)]
      calc ((c : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) ^ p) ^ (k - 1)) *
              ((a : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ p) ^ (k - 1))
          = ((c : ZMod (p ^ 2)) * (a : ZMod (p ^ 2))) *
              (((c : ZMod (p ^ 2)) ^ p) ^ (k - 1) * ((a : ZMod (p ^ 2)) ^ p) ^ (k - 1)) := by ring
        _ = ((p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2)) + (((c * a) % p : ℕ) : ZMod (p ^ 2))) *
              ((((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ p) ^ (k - 1) := by rw [hdiv, hω]
        _ = ((c * a / p : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ p) ^ (k - 1)) +
              (((c * a) % p : ℕ) : ZMod (p ^ 2)) * ((((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ p) ^ (k - 1) := by ring
        _ = _ := by rw [hmul_p_flt_pow]; ring
    have hsum := sum_congr (s₁ := Ico 1 p) rfl fun a _ => hterm a
    rw [← mul_sum, sum_add_distrib,
      hbij (fun a => (a : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ p) ^ (k - 1))] at hsum
    simp_rw [mul_assoc, ← mul_sum] at hsum; linear_combination hsum
  have hmul_p_of_ker (x : ZMod (p ^ 2)) (hx : π1 x = 0) : ∃ u : ZMod (p ^ 2), x = (p : ZMod (p ^ 2)) * u := by
    obtain ⟨t, ht⟩ : p ∣ x.val := by rw [← ZMod.natCast_eq_zero_iff]; simpa [π1, ZMod.castHom_apply] using hx
    exact ⟨(t : ZMod (p ^ 2)), by rw [← ZMod.natCast_zmod_val x, ht, Nat.cast_mul]⟩
  obtain ⟨u, hu⟩ := hmul_p_of_ker S <| by
    have hcast : π1 S = ∑ a ∈ Ico 1 p, (a : ZMod p) ^ k := by
      simp only [S, map_sum, map_mul, map_pow, map_natCast, ZMod.pow_card]
      exact sum_congr rfl fun a _ => by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hcast]
    have h1 := congrArg π1 hEqA
    simp only [map_mul, map_sub, map_pow, map_one, map_sum, map_natCast, ZMod.natCast_self, mul_zero, zero_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hck_ne)
  obtain ⟨v, hv⟩ := hmul_p_of_ker ((c : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) ^ p) ^ (k - 1) - (c : ZMod (p ^ 2)) ^ k) <| by
    simp only [map_sub, map_mul, map_pow, map_natCast, ZMod.pow_card, ← pow_succ']
    rw [Nat.sub_add_cancel (by omega), sub_self]
  have hswap : ((c : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) ^ p) ^ (k - 1) - 1) * S = ((c : ZMod (p ^ 2)) ^ k - 1) * S := by
    have hprod : ((c : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) ^ p) ^ (k - 1) - (c : ZMod (p ^ 2)) ^ k) * S = 0 := by
      rw [hv, hu]; linear_combination u * v * hp2z
    linear_combination hprod
  exact hck_unit.mul_left_cancel (by linear_combination (k : ZMod (p ^ 2)) * hswap.symm + (k : ZMod (p ^ 2)) * hEqB - hEqA)

/-- For any `M ≥ 1` and generator `g : (ZMod p)ˣ`, `g_M = g^(p^(M-1))` is a root of `Φ_{p-1}` in `ZMod (p^M)`. -/
lemma eval_cyclotomic_eq_zero_zmod (p M : ℕ) [hp : Fact p.Prime] (hM : 1 ≤ M)
    (g : (ZMod p)ˣ) (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    let gM : ZMod (p ^ M) := (g.val.val : ZMod (p ^ M)) ^ (p ^ (M - 1))
    aeval gM (cyclotomic (p - 1) ℤ) = 0 := by
  intro gM
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hcop : Nat.Coprime g.val.val (p ^ M) := by
    refine (Nat.coprime_pow_right_iff (by omega) _ _).mpr ?_
    exact (ZMod.isUnit_iff_coprime _ _).mp ⟨g, by simp⟩
  have hpow : gM ^ (p - 1) = 1 := by
    dsimp [gM]; rw [← pow_mul, ← Nat.totient_prime_pow hp.out (by omega : 0 < M)]
    have hu := (ZMod.isUnit_iff_coprime g.val.val (p ^ M)).mpr hcop
    have h1 := congrArg Units.val (ZMod.pow_totient hu.unit)
    rwa [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one] at h1
  have hprod := congrArg (aeval gM) (prod_cyclotomic_eq_X_pow_sub_one hp1 ℤ)
  simp only [map_prod, map_sub, map_pow, aeval_X, map_one, hpow, sub_self] at hprod
  rw [← mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hp1.ne'⟩)] at hprod
  have hunit : IsUnit (∏ d ∈ (p - 1).divisors.erase (p - 1), aeval gM (cyclotomic d ℤ)) := by
    refine prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one fun d hd => ?_
    have hd_ne : d ≠ p - 1 := (mem_erase.mp hd).1
    have hd_dvd : d ∣ p - 1 := (Nat.mem_divisors.mp (mem_erase.mp hd).2).1
    have hd_lt : d < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd hp1 hd_dvd) hd_ne
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hp1
    have hdiv : aeval gM (cyclotomic d ℤ) ∣ gM ^ d - 1 := by
      have hd_dvd_X : cyclotomic d ℤ ∣ X ^ d - 1 := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ]
        exact dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, hd_pos.ne'⟩)
      have := map_dvd (aeval gM) hd_dvd_X
      simpa using this
    refine isUnit_of_dvd_unit hdiv ?_
    have hgM_mod : ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) gM = (g : ZMod p) := by
      change ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) ((g.val.val : ZMod (p ^ M)) ^ (p ^ (M - 1))) = _
      rw [map_pow, map_natCast, ZMod.natCast_zmod_val]
      induction M - 1 with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
    have hne : ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p) (gM ^ d - 1) ≠ 0 := by
      rw [map_sub, map_pow, map_one, hgM_mod, sub_ne_zero]
      intro h1
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
      have hdvd' : p - 1 ∣ d := hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1))
      exact absurd (Nat.le_of_dvd hd_pos hdvd') (not_le.mpr hd_lt)
    rw [← ZMod.natCast_zmod_val (gM ^ d - 1)]
    refine (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_pow_right_iff (by omega) _ _).mpr ?_)
    refine (hp.out.coprime_iff_not_dvd.mpr fun hdiv' => hne ?_).symm
    have h2 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv'
    simpa [ZMod.castHom_apply] using h2
  exact hunit.mul_left_eq_zero.mp (mul_comm (aeval gM (cyclotomic (p - 1) ℤ)) _ ▸ hprod)

/-- Master algebraic bridge: if `‖∏_{j odd} ∑_{a=1}^{p-1} a * ζ^{j * ind a}‖ = 2^(m-1) * p^(m-1) * hMinus`,
then `p ∣ hMinus ↔ ∃ k ∈ Icc 2 (p - 3), Even k ∧ (p : ℤ) ∣ (bernoulli' k).num`. -/
lemma dvd_hMinus_iff_bernoulli_of_norm_prod (p hMinus : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (g : (ZMod p)ˣ) (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (ind : ℕ → ℕ) (hind : ∀ a (ha : a ∈ Ico 1 p), g ^ ind a = Units.mk0 (a : ZMod p) (fun h0 =>
      Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2 ((ZMod.natCast_eq_zero_iff _ _).mp h0)))
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (p - 1))
    (hnorm : ‖∏ j ∈ (range (p - 1)).filter Odd, ∑ a ∈ Ico 1 p, (a : ℂ) * ζ ^ (j * ind a % (p - 1))‖ =
      ((2 ^ ((p - 1) / 2 - 1) * p ^ ((p - 1) / 2 - 1) * hMinus : ℕ) : ℝ)) :
    p ∣ hMinus ↔ ∃ k ∈ Icc 2 (p - 3), Even k ∧ (p : ℤ) ∣ (bernoulli' k).num := by
  set m := (p - 1) / 2
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hm_pos : 1 ≤ m := by obtain ⟨t, ht⟩ := hodd; have := hp.out.two_le; omega
  have h2m : 2 * m = p - 1 := by obtain ⟨t, ht⟩ := hodd; omega
  have hp1_pos : 0 < p - 1 := by omega
  set odds := (range (p - 1)).filter Odd
  let f (j : ℕ) : Polynomial ℤ := ∑ a ∈ Ico 1 p, (a : Polynomial ℤ) * X ^ (j * ind a % (p - 1))
  let F : Polynomial ℤ := ∏ j ∈ odds, f j
  set N : ℤ := ((2 ^ (m - 1) * p ^ (m - 1) * hMinus : ℕ) : ℤ)
  -- Step 1: `F(ζ)` is real, hence `F(ζ)^2 = N^2`.
  have hFζ_eq : aeval ζ F = ∏ j ∈ odds, ∑ a ∈ Ico 1 p, (a : ℂ) * ζ ^ (j * ind a % (p - 1)) := by
    simp [F, f, map_prod, map_sum]
  have hFζ_real : star (aeval ζ F) = aeval ζ F := by
    rw [hFζ_eq, Complex.star_def, map_prod]
    refine prod_nbij (fun j => p - 1 - j)
      (fun j hj => by
        obtain ⟨hjr, hjo⟩ := mem_filter.mp hj
        have hlt := mem_range.mp hjr
        refine mem_filter.mpr ⟨mem_range.mpr (by obtain ⟨t, ht⟩ := hjo; omega), ?_⟩
        obtain ⟨t, ht⟩ := hjo; obtain ⟨s, hs⟩ := hodd; exact ⟨s - 1 - t, by omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := mem_range.mp (mem_filter.mp hj₁).1
        have h2 := mem_range.mp (mem_filter.mp hj₂).1
        dsimp only at h; omega)
      (fun j hj => by
        obtain ⟨hjr, hjo⟩ := mem_filter.mp hj
        have hlt := mem_range.mp hjr
        refine ⟨p - 1 - j, mem_filter.mpr ⟨mem_range.mpr (by obtain ⟨t, ht⟩ := hjo; omega), ?_⟩, ?_⟩
        · obtain ⟨t, ht⟩ := hjo; obtain ⟨s, hs⟩ := hodd; exact ⟨s - 1 - t, by omega⟩
        · dsimp only; omega)
      (fun j hj => by
        have hlt := mem_range.mp (mem_filter.mp hj).1
        rw [map_sum]; refine sum_congr rfl fun a _ => ?_
        rw [map_mul, map_pow, Complex.conj_natCast]
        congr 1
        have hstarζ : starRingEnd ℂ ζ = ζ⁻¹ := by
          have hn1 : ‖ζ‖ = 1 := hζ.norm'_eq_one hp1_pos.ne'
          have hns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hn1, one_pow]
          exact eq_inv_of_mul_eq_one_left (by rw [← Complex.normSq_eq_conj_mul_self, hns, Complex.ofReal_one])
        rw [hstarζ, inv_pow]
        have hpow_mod (n : ℕ) : ζ ^ (n % (p - 1)) = ζ ^ n := by
          conv_rhs => rw [← Nat.div_add_mod n (p - 1), pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        have hmul : ζ ^ ((p - 1 - j) * ind a % (p - 1)) * ζ ^ (j * ind a % (p - 1)) = 1 := by
          rw [hpow_mod, hpow_mod, ← pow_add, ← add_mul, Nat.sub_add_cancel hlt.le, pow_mul,
            hζ.pow_eq_one, one_pow]
        exact (eq_inv_of_mul_eq_one_left hmul).symm)
  have hFζ_sq : (aeval ζ F) ^ 2 = (N : ℂ) ^ 2 := by
    have him : (aeval ζ F).im = 0 := by
      have := congrArg Complex.im hFζ_real; simp only [Complex.star_def, Complex.conj_im] at this; linarith
    have hre_eq : aeval ζ F = ((aeval ζ F).re : ℂ) := Complex.ext rfl (by simp [him])
    have habs : |(aeval ζ F).re| = (N : ℝ) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hre_eq, hFζ_eq, hnorm]; simp [N]
    rw [hre_eq, ← Complex.ofReal_pow, ← sq_abs, habs]; norm_cast
  -- Step 2: `Φ_{p-1} ∣ F^2 - C (N^2)` in `ℤ[X]`.
  set Φ := cyclotomic (p - 1) ℤ
  have hΦmon : Φ.Monic := cyclotomic.monic (p - 1) ℤ
  have hΦdvd : Φ ∣ F ^ 2 - C (N ^ 2) := by
    set R := (F ^ 2 - C (N ^ 2)) %ₘ Φ
    suffices hR0 : R = 0 by
      have hdiv := modByMonic_add_div (F ^ 2 - C (N ^ 2)) Φ
      rw [show (F ^ 2 - C (N ^ 2)) %ₘ Φ = 0 from hR0, zero_add] at hdiv
      exact ⟨(F ^ 2 - C (N ^ 2)) /ₘ Φ, hdiv.symm⟩
    have hRζ : aeval ζ R = 0 := by
      have hdiv := congrArg (aeval ζ) (modByMonic_add_div (F ^ 2 - C (N ^ 2)) Φ)
      have : NeZero ((p - 1 : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hp1_pos.ne'⟩
      have hΦζ : aeval ζ Φ = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]
        have hmap : Φ.map (algebraMap ℤ ℂ) = cyclotomic (p - 1) ℂ := by
          simp [Φ, map_cyclotomic]
        rw [hmap]; exact isRoot_cyclotomic_iff.mpr hζ
      change aeval ζ (R + Φ * ((F ^ 2 - C (N ^ 2)) /ₘ Φ)) =
        aeval ζ (F ^ 2 - C (N ^ 2)) at hdiv
      rw [map_add, map_mul, hΦζ, zero_mul, add_zero, map_sub, map_pow, hFζ_sq, aeval_C,
        eq_intCast, Int.cast_pow, sub_self] at hdiv
      exact hdiv
    have hmin_dvd : minpoly ℚ ζ ∣ R.map (Int.castRingHom ℚ) := by
      refine minpoly.dvd ℚ ζ ?_
      have h1 : aeval ζ (R.map (algebraMap ℤ ℚ)) = aeval ζ R :=
        aeval_map_algebraMap ℚ ζ R
      change aeval ζ (R.map (algebraMap ℤ ℚ)) = 0
      rw [h1, hRζ]
    have : NeZero ((p - 1 : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hp1_pos.ne'⟩
    have hmin_eq : minpoly ℚ ζ = cyclotomic (p - 1) ℚ :=
      (hζ.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp1_pos)).symm
    by_contra hRne
    have hRm_ne : R.map (Int.castRingHom ℚ) ≠ 0 := fun h0 =>
      hRne (map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
    have hdeg_le : (minpoly ℚ ζ).natDegree ≤ (R.map (Int.castRingHom ℚ)).natDegree :=
      natDegree_le_of_dvd hmin_dvd hRm_ne
    have hdeg_lt : R.natDegree < Φ.natDegree := by
      have hΦne1 : Φ ≠ 1 := by
        intro h1
        have hnd := natDegree_cyclotomic (p - 1) ℤ
        rw [show cyclotomic (p - 1) ℤ = 1 from h1, natDegree_one] at hnd
        have htot : 0 < (p - 1).totient := Nat.totient_pos.mpr hp1_pos
        omega
      exact natDegree_modByMonic_lt _ hΦmon hΦne1
    have h1 : (R.map (Int.castRingHom ℚ)).natDegree = R.natDegree :=
      natDegree_map_eq_of_injective Int.cast_injective _
    have h2 : (minpoly ℚ ζ).natDegree = Φ.natDegree := by
      rw [hmin_eq, natDegree_cyclotomic, natDegree_cyclotomic]
    omega
  -- Step 3: Evaluate at `gM ∈ ZMod (p^(2m))` where `M = 2 * m`.
  set M := 2 * m
  have hM1 : 1 ≤ M := by omega
  set gM : ZMod (p ^ M) := (g.val.val : ZMod (p ^ M)) ^ (p ^ (M - 1))
  have hFN_mod : (aeval gM F) ^ 2 = (N : ZMod (p ^ M)) ^ 2 := by
    obtain ⟨Q, hQ⟩ := hΦdvd
    have hev := congrArg (aeval gM) hQ
    rw [map_sub, map_pow, map_mul, aeval_C, eq_intCast, Int.cast_pow,
      eval_cyclotomic_eq_zero_zmod p M hM1 g hg, zero_mul] at hev
    exact sub_eq_zero.mp hev
  -- Step 4: Analyze `z_j = (aeval gM (f j)).val` for each `j ∈ odds`.
  have hcast2 : p ^ 2 ∣ p ^ M := pow_dvd_pow p (by omega)
  let π2 : ZMod (p ^ M) →+* ZMod (p ^ 2) := ZMod.castHom hcast2 (ZMod (p ^ 2))
  let π1 : ZMod (p ^ M) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
  let π21 : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hgM_π2 : π2 gM = (g.val.val : ZMod (p ^ 2)) ^ p := by
    change π2 ((g.val.val : ZMod (p ^ M)) ^ (p ^ (M - 1))) = _
    rw [map_pow, map_natCast]
    have hM2 : 1 ≤ M - 1 := by omega
    suffices ∀ t : ℕ, (g.val.val : ZMod (p ^ 2)) ^ (p ^ (t + 1)) = (g.val.val : ZMod (p ^ 2)) ^ p by
      simpa [Nat.sub_add_cancel hM2] using this (M - 1 - 1)
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ p (t + 1), pow_mul, ih]
      have hmod : (g.val.val ^ p) % p = g.val.val % p := by
        rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, ZMod.pow_card]
      simpa [Nat.cast_pow] using pow_p_mod_p_sq p hmod
  have hfj_π2 (j : ℕ) : π2 (aeval gM (f j)) =
      ∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ p) ^ j := by
    simp only [f, map_sum, map_mul, map_pow, aeval_X, map_natCast, hgM_π2]
    refine sum_congr rfl fun a ha => ?_
    congr 1
    have hcop : Nat.Coprime g.val.val (p ^ 2) :=
      (Nat.coprime_pow_right_iff two_pos _ _).mpr ((ZMod.isUnit_iff_coprime _ _).mp ⟨g, by simp⟩)
    have hgp : ((g.val.val : ZMod (p ^ 2)) ^ p) ^ (p - 1) = 1 := by
      rw [← pow_mul, show p * (p - 1) = (p ^ 2).totient by rw [Nat.totient_prime_pow hp.out two_pos]; simp]
      have hu := (ZMod.isUnit_iff_coprime g.val.val (p ^ 2)).mpr hcop
      have h1 := congrArg Units.val (ZMod.pow_totient hu.unit)
      rwa [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one] at h1
    have hmod_pow : ((g.val.val : ZMod (p ^ 2)) ^ p) ^ (j * ind a % (p - 1)) =
        ((g.val.val : ZMod (p ^ 2)) ^ p) ^ (j * ind a) := by
      conv_rhs => rw [← Nat.div_add_mod (j * ind a) (p - 1), pow_add, pow_mul, hgp, one_pow, one_mul]
    rw [hmod_pow, mul_comm j (ind a), pow_mul]
    congr 1
    rw [← pow_mul, mul_comm p (ind a), pow_mul]
    have ha_mod : (g.val.val ^ ind a) % p = a % p := by
      rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
      have := congrArg Units.val (hind a ha)
      simpa using this
    rw [← Nat.cast_pow, pow_p_mod_p_sq p ha_mod]
  -- Evaluate `j = p - 2`: `π1 (aeval gM (f (p - 2))) = -1 ≠ 0`, so `¬ p ∣ z_{p-2}`!
  have hp2_mem : p - 2 ∈ odds := mem_filter.mpr ⟨mem_range.mpr (by omega), by
    obtain ⟨t, ht⟩ := hodd; exact ⟨t - 1, by omega⟩⟩
  have hlast_ne : ¬ p ∣ (aeval gM (f (p - 2))).val := by
    intro hdvd
    have h0 : π1 (aeval gM (f (p - 2))) = 0 := by
      have h1 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      simpa [π1, ZMod.castHom_apply] using h1
    have hπ12 : π1 (aeval gM (f (p - 2))) =
        π21 (π2 (aeval gM (f (p - 2)))) := by
      exact (RingHom.congr_fun (ZMod.castHom_comp (dvd_pow_self p two_ne_zero) hcast2) _).symm
    rw [hπ12, hfj_π2, map_sum] at h0
    have hsum1 : ∑ a ∈ Ico 1 p, π21
        ((a : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ p) ^ (p - 2)) = (-1 : ZMod p) := by
      have hterm (a : ℕ) (ha : a ∈ Ico 1 p) : π21
          ((a : ZMod (p ^ 2)) * ((a : ZMod (p ^ 2)) ^ p) ^ (p - 2)) = 1 := by
        simp only [map_mul, map_pow, map_natCast, ZMod.pow_card]
        rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
        exact ZMod.pow_card_sub_one_eq_one (fun ha0 =>
          Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2 ((ZMod.natCast_eq_zero_iff _ _).mp ha0))
      rw [sum_congr rfl hterm, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub hp.out.pos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hsum1] at h0
    exact neg_ne_zero.mpr one_ne_zero h0
  -- For `j ∈ odds.erase (p - 2)`: `k = j + 1 ∈ Icc 2 (p - 3)` even, `p ∣ z_j`, and `p^2 ∣ z_j ↔ (p : ℤ) ∣ (bernoulli' k).num`!
  have hother (j : ℕ) (hj : j ∈ odds.erase (p - 2)) :
      p ∣ (aeval gM (f j)).val ∧
        (p ^ 2 ∣ (aeval gM (f j)).val ↔ (p : ℤ) ∣ (bernoulli' (j + 1)).num) := by
    have hne : j ≠ p - 2 := (mem_erase.mp hj).1
    obtain ⟨hjr, hjo⟩ := mem_filter.mp (mem_erase.mp hj).2
    have hlt := mem_range.mp hjr
    have hk2 : 2 ≤ j + 1 := by obtain ⟨t, ht⟩ := hjo; omega
    have hkp : j + 1 ≤ p - 3 := by obtain ⟨t, ht⟩ := hjo; obtain ⟨s, hs⟩ := hodd; omega
    have hke : Even (j + 1) := by obtain ⟨t, ht⟩ := hjo; exact ⟨t + 1, by omega⟩
    have hV := voronoi_mod_p_sq p hk2 hkp
    have hF := sum_pow_mod_p_sq p hk2 hkp hke
    rw [Nat.add_sub_cancel] at hV
    have hcomb : ((bernoulli' (j + 1)).den : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2)) *
        π2 (aeval gM (f j)) = ((bernoulli' (j + 1)).num : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      rw [hfj_π2, mul_assoc, hV, hF]
    have hu_den : IsUnit (((bernoulli' (j + 1)).den : ZMod (p ^ 2))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_pow_right_iff two_pos _ _).mpr
        (hp.out.coprime_iff_not_dvd.mpr (bernoulli'_den_not_dvd p (j + 1) (by omega))).symm)
    have hu_k : IsUnit (((j + 1 : ℕ) : ZMod (p ^ 2))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_pow_right_iff two_pos _ _).mpr
        (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm)
    have hu := hu_den.mul hu_k
    have hπ2_eq : π2 (aeval gM (f j)) = ((aeval gM (f j)).val : ZMod (p ^ 2)) := by
      simp [π2, ZMod.castHom_apply]
    constructor
    · have h1 := congrArg π21 hcomb
      simp only [map_mul, map_natCast, ZMod.natCast_self, mul_zero] at h1
      have hπ10 : π21 (π2 (aeval gM (f j))) = 0 := by
        refine (mul_eq_zero.mp h1).resolve_left (mul_ne_zero ?_ ?_)
        · intro h0; exact bernoulli'_den_not_dvd p (j + 1) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
        · intro h0; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
      rw [← ZMod.natCast_eq_zero_iff]
      rw [hπ2_eq, map_natCast] at hπ10; exact hπ10
    · rw [← ZMod.natCast_eq_zero_iff, ← hπ2_eq]
      rw [show π2 (aeval gM (f j)) = 0 ↔
          (((bernoulli' (j + 1)).den : ZMod (p ^ 2)) * ((j + 1 : ℕ) : ZMod (p ^ 2))) *
            π2 (aeval gM (f j)) = 0 from ⟨fun h => by rw [h, mul_zero], fun h => hu.mul_right_eq_zero.mp h⟩,
        hcomb]
      constructor
      · intro h0
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (bernoulli' (j + 1)).num * (p : ℤ) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact h0
        obtain ⟨q, hq⟩ := h1
        exact ⟨q, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) (by push_cast at hq; linarith [show (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) by ring])⟩
      · rintro ⟨q, hq⟩
        have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ (bernoulli' (j + 1)).num * (p : ℤ) := ⟨q, by push_cast; rw [hq]; ring⟩
        have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
        simpa using h2
  -- Step 5: Combine valuations in `ZMod (p ^ M)` (`M = 2 * m`).
  have hcard_er : (odds.erase (p - 2)).card = m - 1 := by
    rw [card_erase_of_mem hp2_mem]
    have hcard_odds : odds.card = m := by
      have hbij' : odds = (range m).image (fun t => 2 * t + 1) := by
        ext j; simp only [odds, mem_filter, mem_range, mem_image]
        constructor
        · rintro ⟨hjr, ⟨t, rfl⟩⟩; exact ⟨t, by omega, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨by omega, ⟨t, rfl⟩⟩
      rw [hbij', card_image_of_injective _ (fun _ _ h => by omega), card_range]
    rw [hcard_odds]
  have hN_zero_iff : (N : ZMod (p ^ M)) ^ 2 = 0 ↔ p ∣ hMinus := by
    have hN_nat : (N : ZMod (p ^ M)) ^ 2 = (((2 ^ (m - 1) * p ^ (m - 1) * hMinus) ^ 2 : ℕ) : ZMod (p ^ M)) := by
      simp [N]
    rw [hN_nat, ZMod.natCast_eq_zero_iff]
    have hpow2 : (2 ^ (m - 1) * p ^ (m - 1) * hMinus) ^ 2 = p ^ (2 * m - 2) * (2 ^ (2 * m - 2) * hMinus ^ 2) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]; ring
    have hMsplit : p ^ M = p ^ (2 * m - 2) * p ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [hpow2, hMsplit, Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)]
    have hcop2 : Nat.Coprime (p ^ 2) (2 ^ (2 * m - 2)) :=
      ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2).pow_left 2 |>.pow_right _
    rw [hcop2.dvd_mul_left, Nat.pow_dvd_pow_iff two_ne_zero]
  -- Compare with `(aeval gM F)^2 = 0` in `ZMod (p ^ M)`:
  have hF_zero_iff : (aeval gM F) ^ 2 = 0 ↔ ∃ j ∈ odds.erase (p - 2), p ^ 2 ∣ (aeval gM (f j)).val := by
    have hprod_val : (aeval gM F) ^ 2 =
        (((∏ j ∈ odds, (aeval gM (f j)).val) ^ 2 : ℕ) : ZMod (p ^ M)) := by
      simp [F, map_prod, Nat.cast_prod]
    rw [hprod_val, ZMod.natCast_eq_zero_iff]
    rw [← mul_prod_erase _ _ hp2_mem]
    set z_last := (aeval gM (f (p - 2))).val
    let u (j : ℕ) : ℕ := (aeval gM (f j)).val / p
    have hsplit : ∏ j ∈ odds.erase (p - 2), (aeval gM (f j)).val =
        p ^ (m - 1) * ∏ j ∈ odds.erase (p - 2), u j := by
      calc ∏ j ∈ odds.erase (p - 2), (aeval gM (f j)).val
          = ∏ j ∈ odds.erase (p - 2), (p * u j) := prod_congr rfl fun j hj =>
              (Nat.mul_div_cancel' (hother j hj).1).symm
        _ = (∏ _j ∈ odds.erase (p - 2), p) * ∏ j ∈ odds.erase (p - 2), u j := prod_mul_distrib
        _ = p ^ (m - 1) * ∏ j ∈ odds.erase (p - 2), u j := by rw [prod_const, hcard_er]
    rw [hsplit, show (z_last * (p ^ (m - 1) * ∏ j ∈ odds.erase (p - 2), u j)) ^ 2 =
        p ^ (2 * m - 2) * (z_last ^ 2 * (∏ j ∈ odds.erase (p - 2), u j) ^ 2) by
      rw [mul_pow, mul_pow, ← pow_mul, show (m - 1) * 2 = 2 * m - 2 by omega]; ring]
    have hMsplit : p ^ M ∣ p ^ (2 * m - 2) * (z_last ^ 2 * (∏ j ∈ odds.erase (p - 2), u j) ^ 2) ↔
        p ^ (2 * m - 2) * p ^ 2 ∣ p ^ (2 * m - 2) * (z_last ^ 2 * (∏ j ∈ odds.erase (p - 2), u j) ^ 2) := by
      rw [show p ^ M = p ^ (2 * m - 2) * p ^ 2 by rw [← pow_add]; congr 1; omega]
    rw [hMsplit, Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos _)]
    have hcop_last : Nat.Coprime (p ^ 2) (z_last ^ 2) :=
      (hp.out.coprime_iff_not_dvd.mpr hlast_ne).pow_left 2 |>.pow_right 2
    rw [hcop_last.dvd_mul_left, Nat.pow_dvd_pow_iff two_ne_zero, hp.out.prime.dvd_finsetProd_iff]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    have hmul_u : p * u j = (aeval gM (f j)).val := Nat.mul_div_cancel' (hother j hj).1
    rw [← hmul_u, sq, Nat.mul_dvd_mul_iff_left hp.out.pos]
  rw [← hN_zero_iff, ← hFN_mod, hF_zero_iff]
  constructor
  · rintro ⟨j, hj, hdiv⟩
    have hne : j ≠ p - 2 := (mem_erase.mp hj).1
    obtain ⟨hjr, hjo⟩ := mem_filter.mp (mem_erase.mp hj).2
    have hlt := mem_range.mp hjr
    obtain ⟨t, rfl⟩ := hjo
    obtain ⟨s, hs⟩ := hodd
    have ht1 : 2 ≤ 2 * t + 1 + 1 := Nat.le_add_left 2 (2 * t)
    have ht2 : 2 * t + 1 + 1 ≤ p - 3 := by clear * - hlt hne hs; omega
    exact ⟨2 * t + 1 + 1, mem_Icc.mpr ⟨ht1, ht2⟩, ⟨t + 1, by omega⟩, (hother _ hj).2.mp hdiv⟩
  · rintro ⟨k, hk, hke, hbk⟩
    have hk' := mem_Icc.mp hk
    have hj_mem : k - 1 ∈ odds.erase (p - 2) := by
      refine mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
      obtain ⟨t, ht⟩ := hke; exact ⟨t - 1, by omega⟩
    have h1 : k - 1 + 1 = k := by omega
    exact ⟨k - 1, hj_mem, (hother (k - 1) hj_mem).2.mpr (h1.symm ▸ hbk)⟩

end ModP2

end
end OMA_Kummer


section

open scoped Real BigOperators NumberField Pointwise
open Complex Filter Topology Finset NumberField Ideal

namespace OMA_Kummer.EulerProd
open IsCyclotomicExtension DirichletCharacter

/-! ### Part 3.1: Euler product for `dedekindZeta` -/

lemma absNorm_mem_ideal {F : Type*} [Field F] [NumberField F] (I : Ideal (𝓞 F)) :
    (absNorm I : 𝓞 F) ∈ I := by
  by_cases hI : I = ⊥
  · subst hI; simp [absNorm_bot]
  · have : Finite (𝓞 F ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
    have hcard : Nat.card (𝓞 F ⧸ I) = absNorm I := rfl
    have h0 : (absNorm I : 𝓞 F ⧸ I) = 0 := by
      rw [← hcard, ← nsmul_one, addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)]
    have hmk : Ideal.Quotient.mk I (absNorm I : 𝓞 F) = 0 := by
      simpa only [map_natCast] using h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk

lemma card_ideal_absNorm_mul_coprime (F : Type*) [Field F] [NumberField F]
    {m n : ℕ} (hcop : m.Coprime n) :
    Nat.card {I : Ideal (𝓞 F) // absNorm I = m * n} =
      Nat.card {I : Ideal (𝓞 F) // absNorm I = m} *
      Nat.card {I : Ideal (𝓞 F) // absNorm I = n} := by
  rw [← Nat.card_prod]
  rcases eq_or_ne m 0 with rfl | hm0
  · have hn : n = 1 := (Nat.coprime_zero_left n).mp hcop
    subst hn
    have : Unique {I : Ideal (𝓞 F) // absNorm I = 1} :=
      ⟨⟨⟨⊤, absNorm_top⟩⟩, fun ⟨I, hI⟩ => Subtype.ext (absNorm_eq_one_iff.mp hI)⟩
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans (Equiv.prodUnique _ _).symm)
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm : m = 1 := (Nat.coprime_zero_right m).mp hcop
    subst hm
    have : Unique {I : Ideal (𝓞 F) // absNorm I = 1} :=
      ⟨⟨⟨⊤, absNorm_top⟩⟩, fun ⟨I, hI⟩ => Subtype.ext (absNorm_eq_one_iff.mp hI)⟩
    exact Nat.card_congr ((Equiv.subtypeEquivRight fun _ => by simp).trans (Equiv.uniqueProd _ _).symm)
  have hiscop : IsCoprime (m : 𝓞 F) (n : 𝓞 F) := by
    have hZ : IsCoprime (m : ℤ) (n : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    simpa using hZ.map (Int.castRingHom (𝓞 F))
  obtain ⟨a, b, hab⟩ := hiscop
  have hmul_sup_left (I J : Ideal (𝓞 F)) (hI : absNorm I = m) (hJ : absNorm J = n) :
      I * J ⊔ span {(m : 𝓞 F)} = I := by
    apply le_antisymm
    · refine sup_le Ideal.mul_le_left ?_
      rw [Ideal.span_singleton_le_iff_mem, ← hI]; exact absNorm_mem_ideal I
    · intro x hx
      have hx1 : x = (a * x) * (m : 𝓞 F) + x * (b * (n : 𝓞 F)) := by
        calc x = (a * (m : 𝓞 F) + b * (n : 𝓞 F)) * x := by rw [hab, one_mul]
          _ = (a * x) * (m : 𝓞 F) + x * (b * (n : 𝓞 F)) := by ring
      rw [hx1]
      refine Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))) ?_
      exact Ideal.mem_sup_left (Ideal.mul_mem_mul hx (Ideal.mul_mem_left J b (hJ ▸ absNorm_mem_ideal J)))
  have hmul_sup_right (I J : Ideal (𝓞 F)) (hI : absNorm I = m) (hJ : absNorm J = n) :
      I * J ⊔ span {(n : 𝓞 F)} = J := by
    apply le_antisymm
    · refine sup_le Ideal.mul_le_right ?_
      rw [Ideal.span_singleton_le_iff_mem, ← hJ]; exact absNorm_mem_ideal J
    · intro x hx
      have hx1 : x = ((a * (m : 𝓞 F)) * x) + (b * x) * (n : 𝓞 F) := by
        calc x = (a * (m : 𝓞 F) + b * (n : 𝓞 F)) * x := by rw [hab, one_mul]
          _ = (a * (m : 𝓞 F)) * x + (b * x) * (n : 𝓞 F) := by ring
      rw [hx1]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_mul ?_ hx)) ?_
      · exact Ideal.mul_mem_left I a (hI ▸ absNorm_mem_ideal I)
      · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hsup_mul (K : Ideal (𝓞 F)) (hK : absNorm K = m * n) :
      (K ⊔ span {(m : 𝓞 F)}) * (K ⊔ span {(n : 𝓞 F)}) = K := by
    apply le_antisymm
    · rw [Ideal.mul_sup, Ideal.sup_mul, Ideal.sup_mul]
      refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_right) (sup_le Ideal.mul_le_left ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem, ← Nat.cast_mul, ← hK]
      exact absNorm_mem_ideal K
    · intro x hx
      have hx1 : x = (a * (m : 𝓞 F)) * x + x * (b * (n : 𝓞 F)) := by
        calc x = (a * (m : 𝓞 F) + b * (n : 𝓞 F)) * x := by rw [hab, one_mul]
          _ = (a * (m : 𝓞 F)) * x + x * (b * (n : 𝓞 F)) := by ring
      rw [hx1]
      refine Ideal.add_mem _ (Ideal.mul_mem_mul ?_ (Ideal.mem_sup_left hx))
        (Ideal.mul_mem_mul (Ideal.mem_sup_left hx) ?_)
      · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ a (Ideal.subset_span rfl))
      · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ b (Ideal.subset_span rfl))
  have hsup_norms (K : Ideal (𝓞 F)) (hK : absNorm K = m * n) :
      absNorm (K ⊔ span {(m : 𝓞 F)}) = m ∧
      absNorm (K ⊔ span {(n : 𝓞 F)}) = n := by
    set A := absNorm (K ⊔ span {(m : 𝓞 F)})
    set B := absNorm (K ⊔ span {(n : 𝓞 F)})
    have hAB : A * B = m * n := by rw [← map_mul, hsup_mul K hK, hK]
    have hAm : A ∣ m ^ Module.finrank ℚ F := by
      have hd := Ideal.absNorm_dvd_absNorm_of_le (le_sup_right : span {(m : 𝓞 F)} ≤ K ⊔ span {(m : 𝓞 F)})
      have hspan : absNorm (span {(m : 𝓞 F)}) = m ^ Module.finrank ℚ F := by
        rw [absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast,
          RingOfIntegers.rank]
      rwa [hspan] at hd
    have hBn : B ∣ n ^ Module.finrank ℚ F := by
      have hd := Ideal.absNorm_dvd_absNorm_of_le (le_sup_right : span {(n : 𝓞 F)} ≤ K ⊔ span {(n : 𝓞 F)})
      have hspan : absNorm (span {(n : 𝓞 F)}) = n ^ Module.finrank ℚ F := by
        rw [absNorm_span_singleton, Algebra.norm_natCast, Int.natAbs_pow, Int.natAbs_natCast,
          RingOfIntegers.rank]
      rwa [hspan] at hd
    have hA_dvd : A ∣ m := ((hcop.pow_left _).coprime_dvd_left hAm).dvd_of_dvd_mul_right ⟨B, hAB.symm⟩
    have hB_dvd : B ∣ n := ((hcop.symm.pow_left _).coprime_dvd_left hBn).dvd_of_dvd_mul_left ⟨A, by linarith⟩
    have hA_le : A ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hA_dvd
    have hB_le : B ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hB_dvd
    refine ⟨le_antisymm hA_le ?_, le_antisymm hB_le ?_⟩
    · nlinarith [Nat.pos_of_ne_zero hn0]
    · nlinarith [Nat.pos_of_ne_zero hm0]
  refine Nat.card_congr
    { toFun := fun K => (⟨K.1 ⊔ span {(m : 𝓞 F)}, (hsup_norms K.1 K.2).1⟩,
        ⟨K.1 ⊔ span {(n : 𝓞 F)}, (hsup_norms K.1 K.2).2⟩)
      invFun := fun p => ⟨p.1.1 * p.2.1, by rw [map_mul, p.1.2, p.2.2]⟩
      left_inv := fun K => Subtype.ext (hsup_mul K.1 K.2)
      right_inv := fun ⟨I, J⟩ => Prod.ext (Subtype.ext (hmul_sup_left I.1 J.1 I.2 J.2))
        (Subtype.ext (hmul_sup_right I.1 J.1 I.2 J.2)) }

lemma dedekindZeta_summable_norm (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ‖LSeries.term (fun k => (Nat.card {I : Ideal (𝓞 F) // absNorm I = k} : ℂ)) (s : ℂ) n‖) := by
  let a (k : ℕ) : ℝ := (Nat.card {I : Ideal (𝓞 F) // absNorm I = k} : ℝ)
  have htend : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 n, a k) / (n : ℝ)) atTop (𝓝 (dedekindZeta_residue F)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ F).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, a, Nat.cast_le, ← Nat.cast_sum]
    congr 2
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 F) // absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hbigO : (fun n : ℕ => ∑ k ∈ Icc 1 n, a k) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    have h1 := htend.isBigO_one ℝ
    have h2 := h1.mul (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
    refine h2.congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [div_mul_cancel₀ _ hn']
    · filter_upwards with n; simp
  have hls : LSeriesSummable (fun k => (a k : ℂ)) (s : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg hbigO (fun _ => Nat.cast_nonneg _) zero_le_one (by simpa using hs)
  have hreal_sum : Summable (fun n : ℕ => (LSeries.term (fun k => (a k : ℂ)) (s : ℂ) n).re) :=
    Complex.reCLM.summable hls
  refine hreal_sum.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [LSeries.term_of_ne_zero hn, a]
    have hcp : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← ofReal_natCast, ← ofReal_cpow (Nat.cast_nonneg n)]
    rw [hcp, ← ofReal_natCast, ← ofReal_div, ofReal_re, norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))]

lemma fin_prod_tsum_of_summable_norm (n : ℕ) (f : Fin n → ℕ → ℂ)
    (hf : ∀ i : Fin n, Summable (fun k => ‖f i k‖)) :
    (∏ i : Fin n, ∑' k : ℕ, f i k) = ∑' g : Fin n → ℕ, ∏ i : Fin n, f i (g i) ∧
    Summable (fun g : Fin n → ℕ => ‖∏ i : Fin n, f i (g i)‖) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, prod_empty]
    exact ⟨by rw [tsum_fintype, Finset.univ_unique, Finset.sum_singleton], (hasSum_fintype _).summable⟩
  | succ n ih =>
    obtain ⟨hprod, hsum⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h0 : Summable (fun k => ‖f 0 k‖) := hf 0
    let e : (Fin (n + 1) → ℕ) ≃ ℕ × (Fin n → ℕ) :=
      { toFun := fun g => (g 0, fun i => g i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun g => funext (Fin.cases rfl fun _ => rfl)
        right_inv := fun ⟨_, _⟩ => rfl }
    have hterm (g : Fin (n + 1) → ℕ) :
        (∏ i : Fin (n + 1), f i (g i)) = f 0 (e g).1 * ∏ i : Fin n, f i.succ ((e g).2 i) := by
      rw [Fin.prod_univ_succ]; rfl
    have hmul : (∑' k : ℕ, f 0 k) * (∑' g : Fin n → ℕ, ∏ i : Fin n, f i.succ (g i)) =
        ∑' p : ℕ × (Fin n → ℕ), f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) :=
      tsum_mul_tsum_of_summable_norm h0 hsum
    have hsum_p : Summable (fun p : ℕ × (Fin n → ℕ) => ‖f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)‖) := by
      simp_rw [norm_mul]
      exact h0.mul_of_nonneg hsum (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    constructor
    · rw [Fin.prod_univ_succ, hprod, hmul,
        ← e.tsum_eq (fun p : ℕ × (Fin n → ℕ) => f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i))]
      exact tsum_congr fun g => (hterm g).symm
    · exact (e.summable_iff.mpr hsum_p).congr fun g => by simp only [Function.comp_apply, ← hterm g]

lemma fintype_prod_tsum_of_summable_norm {ι : Type*} [Fintype ι]
    (f : ι → ℕ → ℂ) (hf : ∀ i : ι, Summable (fun k => ‖f i k‖)) :
    (∏ i : ι, ∑' k : ℕ, f i k) = ∑' g : ι → ℕ, ∏ i : ι, f i (g i) ∧
    Summable (fun g : ι → ℕ => ‖∏ i : ι, f i (g i)‖) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨hprod, hsum⟩ := fin_prod_tsum_of_summable_norm (Fintype.card ι) (fun i k => f (e.symm i) k)
    (fun i => hf (e.symm i))
  let eFun : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  have hprod_eq (g : ι → ℕ) : (∏ i : Fin (Fintype.card ι), f (e.symm i) (eFun g i)) = ∏ i : ι, f i (g i) :=
    Fintype.prod_equiv e.symm (fun i => f (e.symm i) (eFun g i)) (fun i => f i (g i)) (fun i => by simp [eFun])
  constructor
  · rw [Fintype.prod_equiv e (fun i => ∑' k, f i k) (fun i => ∑' k, f (e.symm i) k) (fun i => by simp),
      hprod, ← eFun.tsum_eq (fun h : Fin (Fintype.card ι) → ℕ => ∏ i : Fin (Fintype.card ι), f (e.symm i) (h i))]
    exact tsum_congr hprod_eq
  · exact (eFun.summable_iff.mpr hsum).congr fun g => by
      change ‖∏ i : Fin (Fintype.card ι), f (e.symm i) (eFun g i)‖ = _
      rw [hprod_eq g]

lemma equiv_primesOver_pow_absNorm (F : Type*) [Field F] [NumberField F]
    {q : ℕ} (hq : q.Prime) [Fintype ((span {(q : ℤ)}).primesOver (𝓞 F))] :
    ∃ e : (((span {(q : ℤ)}).primesOver (𝓞 F)) → ℕ) ≃
      {I : Ideal (𝓞 F) // ∃ k : ℕ, absNorm I = q ^ k},
      ∀ g, (e g).1 = ∏ P : (span {(q : ℤ)}).primesOver (𝓞 F), P.1 ^ g P := by
  classical
  let pq : Ideal ℤ := span {(q : ℤ)}
  have hP_norm (P : pq.primesOver (𝓞 F)) : absNorm P.1 = q ^ (P.1.inertiaDeg ℤ) := by
    have : P.1.IsPrime := P.2.1; have : P.1.LiesOver pq := P.2.2
    exact (pow_inertiaDeg q P.1).symm
  have hPne (P : pq.primesOver (𝓞 F)) : P.1 ≠ ⊥ := fun h0 => by
    have := hP_norm P; rw [h0, absNorm_bot] at this
    exact pow_ne_zero _ hq.ne_zero this.symm
  have hprod_norm (g : pq.primesOver (𝓞 F) → ℕ) :
      absNorm (∏ P : pq.primesOver (𝓞 F), P.1 ^ g P) =
        q ^ (∑ P : pq.primesOver (𝓞 F), P.1.inertiaDeg ℤ * g P) := by
    rw [map_prod]; simp_rw [map_pow, hP_norm, ← pow_mul]; rw [prod_pow_eq_pow_sum]
  have hfactor_mem {I : Ideal (𝓞 F)} {k : ℕ} (hI : absNorm I = q ^ k)
      {Q : Ideal (𝓞 F)} (hQ : Q ∈ UniqueFactorizationMonoid.normalizedFactors I) :
      Q ∈ pq.primesOver (𝓞 F) := by
    have hQp : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQprime : Q.IsPrime := Ideal.isPrime_of_prime hQp
    have hQne : Q ≠ ⊥ := hQp.ne_zero
    have hQdvd : absNorm Q ∣ q ^ k := by
      rw [← hI]; exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hQ))
    have hQgt1 : 1 < absNorm Q :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Ideal.absNorm_eq_zero_iff.not.mpr hQne,
        fun h1 => hQprime.ne_top (absNorm_eq_one_iff.mp h1)⟩
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hq).mp hQdvd
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, pow_zero] at hm; omega
    have hq_mem : (q : 𝓞 F) ∈ Q := by
      have hqm : (q : 𝓞 F) ^ m ∈ Q := by rw [← Nat.cast_pow, ← hm]; exact absNorm_mem_ideal Q
      exact hQprime.mem_of_pow_mem m hqm
    refine ⟨hQprime, ⟨?_⟩⟩
    have hle : pq ≤ Q.comap (algebraMap ℤ (𝓞 F)) := by
      rw [Ideal.span_singleton_le_iff_mem]; simpa using hq_mem
    have hpq_max : pq.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
    exact hpq_max.eq_of_le (Ideal.comap_isPrime (algebraMap ℤ (𝓞 F)) Q).ne_top hle
  refine ⟨{
    toFun := fun g => ⟨∏ P : pq.primesOver (𝓞 F), P.1 ^ g P, ⟨_, hprod_norm g⟩⟩
    invFun := fun I P => (UniqueFactorizationMonoid.normalizedFactors I.1).count P.1
    left_inv := fun g => by
      ext P
      let M : Multiset (Ideal (𝓞 F)) := ∑ Q : pq.primesOver (𝓞 F), g Q • {Q.1}
      have hMprod : M.prod = ∏ Q : pq.primesOver (𝓞 F), Q.1 ^ g Q := by
        simp [M, Multiset.prod_sum, Multiset.prod_nsmul]
      have hMprime : ∀ Q ∈ M, Prime Q := by
        intro Q hQ
        simp only [M, Multiset.mem_sum, mem_univ, true_and, Multiset.mem_nsmul,
          Multiset.mem_singleton] at hQ
        obtain ⟨R, _, rfl⟩ := hQ
        exact Ideal.prime_of_isPrime (hPne R) R.2.1
      change (UniqueFactorizationMonoid.normalizedFactors (∏ Q : pq.primesOver (𝓞 F), Q.1 ^ g Q)).count P.1 = g P
      rw [← hMprod, UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hMprime]
      simp only [M, Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
      have hite (Q : pq.primesOver (𝓞 F)) : (g Q) * (if P.1 = Q.1 then 1 else 0) = if Q = P then g P else 0 := by
        by_cases hQP : Q = P
        · subst hQP; simp
        · have hne : P.1 ≠ Q.1 := fun h => hQP (Subtype.ext h.symm)
          simp [hQP, hne]
      simp_rw [hite, sum_ite_eq', mem_univ, if_true]
    right_inv := fun ⟨I, k, hI⟩ => by
      apply Subtype.ext
      have hI0 : I ≠ ⊥ := fun h0 => by
        rw [h0, absNorm_bot] at hI; exact pow_ne_zero k hq.ne_zero hI.symm
      set M := UniqueFactorizationMonoid.normalizedFactors I
      have hMeq : M = ∑ P : pq.primesOver (𝓞 F), (M.count P.1) • {P.1} := by
        ext Q
        simp only [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
        by_cases hQ : Q ∈ pq.primesOver (𝓞 F)
        · have hite (P : pq.primesOver (𝓞 F)) :
              M.count P.1 * (if Q = P.1 then 1 else 0) = if P = ⟨Q, hQ⟩ then M.count Q else 0 := by
            by_cases hPQ : P = ⟨Q, hQ⟩
            · subst hPQ; simp
            · have hne : Q ≠ P.1 := fun h => hPQ (Subtype.ext h.symm)
              simp [hPQ, hne]
          simp_rw [hite, sum_ite_eq', mem_univ, if_true]
        · have h0 : M.count Q = 0 := Multiset.count_eq_zero.mpr fun hmem => hQ (hfactor_mem hI hmem)
          rw [h0]
          symm; refine sum_eq_zero fun P _ => ?_
          have hne : Q ≠ P.1 := fun heq => hQ (heq ▸ P.2)
          simp [hne]
      have hprodM : M.prod = ∏ P : pq.primesOver (𝓞 F), P.1 ^ M.count P.1 := by
        conv_lhs => rw [hMeq]
        simp [Multiset.prod_sum, Multiset.prod_nsmul]
      change (∏ P : pq.primesOver (𝓞 F), P.1 ^ M.count P.1) = I
      rw [← hprodM, Ideal.prod_normalizedFactors_eq_self hI0] }, fun _ => rfl⟩

lemma hasSum_const_of_finite {α : Type*} [Finite α] (c : ℂ) :
    HasSum (fun _ : α => c) ((Nat.card α : ℂ) * c) := by
  let _ : Fintype α := Fintype.ofFinite α
  have h := hasSum_fintype (fun _ : α => c)
  rwa [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at h

lemma tsum_sigma_const_of_equiv {α : Type*} {β : ℕ → Type*} [∀ k, Finite (β k)]
    (e : ((k : ℕ) × β k) ≃ α) (g : α → ℂ) (c : ℕ → ℂ)
    (hg : Summable g) (hgc : ∀ k x, g (e ⟨k, x⟩) = c k) :
    (∑' k : ℕ, (Nat.card (β k) : ℂ) * c k) = ∑' a : α, g a := by
  have h_all : HasSum (fun p : (k : ℕ) × β k => g (e p)) (∑' a : α, g a) :=
    e.hasSum_iff.mpr hg.hasSum
  have h_in (k : ℕ) : HasSum (fun x : β k => g (e ⟨k, x⟩)) ((Nat.card (β k) : ℂ) * c k) := by
    simp_rw [hgc k]; exact hasSum_const_of_finite (c k)
  exact (h_all.sigma h_in).tsum_eq

lemma tsum_pow_absNorm_eq (F : Type*) [Field F] [NumberField F]
    {q : ℕ} (hq : q.Prime) (s : ℝ)
    (hsum_I : Summable (fun I : {I : Ideal (𝓞 F) // ∃ k : ℕ, absNorm I = q ^ k} =>
      ((absNorm I.1 : ℂ) ^ (-(s : ℂ))))) :
    (∑' k : ℕ, LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 F) // absNorm I = n} : ℂ)) (s : ℂ) (q ^ k)) =
      ∑' I : {I : Ideal (𝓞 F) // ∃ k : ℕ, absNorm I = q ^ k}, ((absNorm I.1 : ℂ) ^ (-(s : ℂ))) := by
  have : Fact q.Prime := ⟨hq⟩
  have : ∀ k : ℕ, Finite {I : Ideal (𝓞 F) // absNorm I = q ^ k} := fun k =>
    Set.finite_coe_iff.mpr (Ideal.finite_setOfPred_absNorm_eq (q ^ k))
  have hf_val (I : {I : Ideal (𝓞 F) // ∃ k : ℕ, absNorm I = q ^ k}) :
      absNorm I.1 = q ^ padicValNat q (absNorm I.1) := by
    obtain ⟨k, hk⟩ := I.2; rw [hk, padicValNat.prime_pow]
  let eSigma : ((k : ℕ) × {I : Ideal (𝓞 F) // absNorm I = q ^ k}) ≃
      {I : Ideal (𝓞 F) // ∃ k : ℕ, absNorm I = q ^ k} :=
    { toFun := fun ⟨k, I⟩ => ⟨I.1, ⟨k, I.2⟩⟩
      invFun := fun I => ⟨padicValNat q (absNorm I.1), ⟨I.1, hf_val I⟩⟩
      left_inv := fun ⟨k, ⟨I, hI⟩⟩ => by
        have hk : padicValNat q (absNorm I) = k := by rw [hI, padicValNat.prime_pow]
        change (⟨padicValNat q (absNorm I), ⟨I, _⟩⟩ :
          (m : ℕ) × {J : Ideal (𝓞 F) // absNorm J = q ^ m}) = ⟨k, ⟨I, hI⟩⟩
        revert hI; rw [← hk]; intro hI; rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hterm : (∑' k : ℕ, LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 F) // absNorm I = n} : ℂ)) (s : ℂ) (q ^ k)) =
      ∑' k : ℕ, (Nat.card {I : Ideal (𝓞 F) // absNorm I = q ^ k} : ℂ) * ((q ^ k : ℕ) : ℂ) ^ (-(s : ℂ)) := by
    refine tsum_congr fun k => ?_
    rw [LSeries.term_of_ne_zero (pow_ne_zero k hq.ne_zero), div_eq_mul_inv, ← Complex.cpow_neg]
  rw [hterm]
  exact tsum_sigma_const_of_equiv eSigma
    (fun I => ((absNorm I.1 : ℂ) ^ (-(s : ℂ))))
    (fun k => ((q ^ k : ℕ) : ℂ) ^ (-(s : ℂ)))
    hsum_I (fun k I => by change ((absNorm I.1 : ℂ) ^ (-(s : ℂ))) = _; rw [I.2])

lemma dedekindZeta_localFactor (F : Type*) [Field F] [NumberField F]
    {q : ℕ} (hq : q.Prime) {s : ℝ} (hs : 1 < s)
    [Fintype ((span {(q : ℤ)}).primesOver (𝓞 F))] :
    (∑' k : ℕ, LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 F) // absNorm I = n} : ℂ)) (s : ℂ) (q ^ k)) =
      ∏ P : (span {(q : ℤ)}).primesOver (𝓞 F), (1 - (absNorm P.1 : ℂ) ^ (-(s : ℂ)))⁻¹ := by
  let pq : Ideal ℤ := span {(q : ℤ)}
  have hP_norm (P : pq.primesOver (𝓞 F)) : absNorm P.1 = q ^ (P.1.inertiaDeg ℤ) := by
    have : P.1.IsPrime := P.2.1; have : P.1.LiesOver pq := P.2.2
    exact (pow_inertiaDeg q P.1).symm
  have hP_lt (P : pq.primesOver (𝓞 F)) : ‖(absNorm P.1 : ℂ) ^ (-(s : ℂ))‖ < 1 := by
    have : P.1.IsPrime := P.2.1; have : P.1.LiesOver pq := P.2.2
    have hf_pos : 0 < P.1.inertiaDeg ℤ := P.1.inertiaDeg_pos ℤ
    have hgt1 : (1 : ℝ) < (absNorm P.1 : ℝ) := by
      rw [hP_norm P, Nat.cast_pow]
      exact one_lt_pow₀ (Nat.one_lt_cast.mpr hq.one_lt) hf_pos.ne'
    have hcp : (absNorm P.1 : ℂ) ^ (-(s : ℂ)) = (((absNorm P.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg _)]
    rw [hcp, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hgt1 (by linarith))
  have hgeom (P : pq.primesOver (𝓞 F)) :
      (1 - (absNorm P.1 : ℂ) ^ (-(s : ℂ)))⁻¹ = ∑' e : ℕ, ((absNorm P.1 : ℂ) ^ (-(s : ℂ))) ^ e :=
    (tsum_geometric_of_norm_lt_one (hP_lt P)).symm
  have hgeom_sum (P : pq.primesOver (𝓞 F)) :
      Summable (fun e : ℕ => ‖((absNorm P.1 : ℂ) ^ (-(s : ℂ))) ^ e‖) := by
    simp_rw [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) (hP_lt P)
  obtain ⟨hprod_eq, hsum_g'⟩ := fintype_prod_tsum_of_summable_norm
    (fun (P : pq.primesOver (𝓞 F)) e => ((absNorm P.1 : ℂ) ^ (-(s : ℂ))) ^ e) hgeom_sum
  have hprod_S : (∏ P : pq.primesOver (𝓞 F), (1 - (absNorm P.1 : ℂ) ^ (-(s : ℂ)))⁻¹) =
      ∑' g : pq.primesOver (𝓞 F) → ℕ, ∏ P : pq.primesOver (𝓞 F), ((absNorm P.1 : ℂ) ^ (-(s : ℂ))) ^ g P := by
    simp_rw [hgeom]; exact hprod_eq
  obtain ⟨eIdeal, heIdeal⟩ := equiv_primesOver_pow_absNorm F hq
  have hterm_g (g : pq.primesOver (𝓞 F) → ℕ) :
      (∏ P : pq.primesOver (𝓞 F), ((absNorm P.1 : ℂ) ^ (-(s : ℂ))) ^ g P) =
        ((absNorm (eIdeal g).1 : ℂ) ^ (-(s : ℂ))) := by
    have hnorm_pos (n : ℕ) : ((n : ℂ) ^ (-(s : ℂ))) = (((n : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg n)]
    rw [heIdeal g]
    simp_rw [hnorm_pos, ← ofReal_pow, ← Complex.ofReal_prod]
    congr 1
    rw [map_prod, Nat.cast_prod]
    have hrpow : (∏ P : pq.primesOver (𝓞 F), ((absNorm (P.1 ^ g P) : ℝ))) ^ (-s) =
        ∏ P : pq.primesOver (𝓞 F), (absNorm (P.1 ^ g P) : ℝ) ^ (-s) :=
      (Real.finsetProd_rpow Finset.univ (fun P : pq.primesOver (𝓞 F) => (absNorm (P.1 ^ g P) : ℝ))
        (fun P _ => Nat.cast_nonneg _) (-s)).symm
    rw [hrpow]
    refine prod_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_comm, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
  have hsum_I : Summable (fun I : {I : Ideal (𝓞 F) // ∃ k : ℕ, absNorm I = q ^ k} =>
      ((absNorm I.1 : ℂ) ^ (-(s : ℂ)))) := by
    refine Summable.of_norm ?_
    refine (eIdeal.symm.summable_iff.mpr hsum_g').congr fun I => ?_
    change ‖∏ P : pq.primesOver (𝓞 F), ((absNorm P.1 : ℂ) ^ (-(s : ℂ))) ^ eIdeal.symm I P‖ = _
    rw [hterm_g (eIdeal.symm I), Equiv.apply_symm_apply]
  rw [tsum_pow_absNorm_eq F hq s hsum_I, hprod_S,
    ← eIdeal.tsum_eq (fun I : {I : Ideal (𝓞 F) // ∃ k : ℕ, absNorm I = q ^ k} =>
      ((absNorm I.1 : ℂ) ^ (-(s : ℂ))))]
  exact tsum_congr fun g => (hterm_g g).symm

lemma dedekindZeta_eulerProduct (F : Type*) [Field F] [NumberField F] {s : ℝ} (hs : 1 < s) :
    Tendsto (fun n : ℕ => ∏ q ∈ Nat.primesBelow n,
      ∑' k : ℕ, LSeries.term (fun m => (Nat.card {I : Ideal (𝓞 F) // absNorm I = m} : ℂ)) (s : ℂ) (q ^ k))
      atTop (𝓝 (dedekindZeta F (s : ℂ))) := by
  let f (m : ℕ) : ℂ := LSeries.term (fun k => (Nat.card {I : Ideal (𝓞 F) // absNorm I = k} : ℂ)) (s : ℂ) m
  have hf0 : f 0 = 0 := LSeries.term_zero _ _
  have hf1 : f 1 = 1 := by
    have : Unique {I : Ideal (𝓞 F) // absNorm I = 1} :=
      ⟨⟨⟨⊤, absNorm_top⟩⟩, fun ⟨I, hI⟩ => Subtype.ext (absNorm_eq_one_iff.mp hI)⟩
    simp [f]
  have hmul : ∀ {a b : ℕ}, a.Coprime b → f (a * b) = f a * f b := by
    intro a b hcop
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [f]
    rcases eq_or_ne b 0 with rfl | hb0
    · simp [f]
    have hab : a * b ≠ 0 := mul_ne_zero ha0 hb0
    simp only [f, LSeries.term_of_ne_zero ha0, LSeries.term_of_ne_zero hb0, LSeries.term_of_ne_zero hab,
      card_ideal_absNorm_mul_coprime F hcop, Nat.cast_mul]
    rw [← ofReal_natCast a, ← ofReal_natCast b,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  exact EulerProduct.eulerProduct hf1 hmul (dedekindZeta_summable_norm F hs) hf0

/-! ### Part 3.2: Cyclic character product identities -/

lemma prod_one_sub_primitiveRoot_mul {n : ℕ} (hn : 0 < n) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n) (T : ℂ) :
    ∏ r ∈ range n, (1 - ξ ^ r * T) = 1 - T ^ n := by
  by_cases hT : T = 0
  · subst hT; simp [zero_pow hn.ne']
  have : NeZero n := ⟨hn.ne'⟩
  have hpoly0 := Polynomial.X_pow_sub_one_eq_prod hn hξ
  have hpoly : Polynomial.X ^ n - 1 = ∏ r ∈ range n, (Polynomial.X - Polynomial.C (ξ ^ r)) := by
    rw [hpoly0]
    symm
    refine prod_nbij (fun r => ξ ^ r)
      (fun r _ => (Polynomial.mem_nthRootsFinset hn (1 : ℂ)).mpr (by rw [← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow]))
      (fun r₁ hr₁ r₂ hr₂ h => hξ.injOn_pow hr₁ hr₂ h)
      (fun z hz => by
        obtain ⟨r, hr, hr_eq⟩ := hξ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hn (1 : ℂ)).mp hz)
        exact ⟨r, mem_range.mpr hr, hr_eq⟩)
      (fun _ _ => rfl)
  have hev := congrArg (Polynomial.eval T⁻¹) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_prod, Polynomial.eval_C] at hev
  have hTn : T ^ n ≠ 0 := pow_ne_zero n hT
  have h1 : T ^ n * ((T⁻¹) ^ n - 1) = 1 - T ^ n := by
    rw [inv_pow, mul_sub, mul_inv_cancel₀ hTn, mul_one]
  have h2 : T ^ n * ∏ r ∈ range n, (T⁻¹ - ξ ^ r) = ∏ r ∈ range n, (1 - ξ ^ r * T) := by
    rw [show T ^ n = ∏ _r ∈ range n, T by simp, ← prod_mul_distrib]
    refine prod_congr rfl fun r _ => ?_
    rw [mul_sub, mul_inv_cancel₀ hT, mul_comm T]
  rw [← h2, ← hev, h1]

lemma exists_pow_eq_of_cyclic_generator {G : Type*} [Group G] [Fintype G]
    (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (x : G) :
    ∃ t : ℕ, t < orderOf g ∧ g ^ t = x := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hne : (orderOf g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hord_pos.ne'
  set r : ℤ := k % (orderOf g : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg k hne
  have hr_lt : r < orderOf g := Int.emod_lt_of_pos k (Int.natCast_pos.mpr hord_pos)
  refine ⟨r.toNat, by omega, ?_⟩
  have hdiv := Int.mul_ediv_add_emod k (orderOf g : ℤ)
  rw [← hk, ← hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul,
    ← zpow_natCast, Int.toNat_of_nonneg hr_nonneg]

lemma exists_dirichletChar_param (p : ℕ) [hp : Fact p.Prime]
    (g : (ZMod p)ˣ) (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (p - 1)) :
    ∃ φ : ℕ → DirichletCharacter ℂ p,
      (∀ j t : ℕ, φ j ((g ^ t : (ZMod p)ˣ) : ZMod p) = ζ ^ (j * t)) ∧
      (∀ j₁ ∈ range (p - 1), ∀ j₂ ∈ range (p - 1), φ j₁ = φ j₂ → j₁ = j₂) ∧
      (∀ χ : DirichletCharacter ℂ p, ∃ j ∈ range (p - 1), φ j = χ) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have : NeZero (p - 1) := ⟨hp1_pos.ne'⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hp1_pos.ne'
  have hpow_mod (n : ℕ) : ζ ^ (n % (p - 1)) = ζ ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n (p - 1), pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  let idx (x : (ZMod p)ˣ) : ℕ := Classical.choose (exists_pow_eq_of_cyclic_generator g hg x)
  have hidx_pow (x : (ZMod p)ˣ) : g ^ idx x = x :=
    (Classical.choose_spec (exists_pow_eq_of_cyclic_generator g hg x)).2
  have hpow_eq_iff (a b : ℕ) (h : g ^ a = g ^ b) : ζ ^ a = ζ ^ b := by
    have hmod : a ≡ b [MOD p - 1] := by rw [← hord_g]; exact pow_eq_pow_iff_modEq.mp h
    rw [← hpow_mod a, ← hpow_mod b, hmod]
  let φ (j : ℕ) : DirichletCharacter ℂ p :=
    MulChar.ofUnitHom
      { toFun := fun x => Units.mk0 (ζ ^ (j * idx x)) (pow_ne_zero _ hζ_ne)
        map_one' := by
          ext; simp only [Units.val_mk0, Units.val_one]
          have h1 : g ^ idx 1 = g ^ 0 := by rw [hidx_pow, pow_zero]
          have h2 := hpow_eq_iff (idx 1) 0 h1
          rw [mul_comm, pow_mul, h2, pow_zero, one_pow]
        map_mul' := fun x y => by
          ext; simp only [Units.val_mk0, Units.val_mul]
          have h1 : g ^ idx (x * y) = g ^ (idx x + idx y) := by
            rw [hidx_pow, pow_add, hidx_pow, hidx_pow]
          have h2 := hpow_eq_iff (idx (x * y)) (idx x + idx y) h1
          rw [mul_comm, pow_mul, h2, ← pow_mul, mul_comm _ j, mul_add, pow_add] }
  have hφ_pow (j t : ℕ) : φ j ((g ^ t : (ZMod p)ˣ) : ZMod p) = ζ ^ (j * t) := by
    have hval (u : (ZMod p)ˣ) : φ j (u : ZMod p) = ζ ^ (j * idx u) := by simp [φ]
    rw [hval (g ^ t), mul_comm j (idx (g ^ t)), pow_mul, hpow_eq_iff (idx (g ^ t)) t (hidx_pow (g ^ t)),
      ← pow_mul, mul_comm]
  refine ⟨φ, hφ_pow, ?_, ?_⟩
  · intro j₁ hj₁ j₂ hj₂ h
    have hg_eq := congrArg (fun χ : DirichletCharacter ℂ p => χ (g : ZMod p)) h
    have hm1 : φ j₁ (g : ZMod p) = ζ ^ j₁ := by simpa using hφ_pow j₁ 1
    have hm2 : φ j₂ (g : ZMod p) = ζ ^ j₂ := by simpa using hφ_pow j₂ 1
    rw [hm1, hm2] at hg_eq
    exact hζ.injOn_pow hj₁ hj₂ hg_eq
  · intro χ
    have hpow : (χ (g : ZMod p)) ^ (p - 1) = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, ← hord_g, pow_orderOf_eq_one, Units.val_one, map_one]
    obtain ⟨j, hj, hj_eq⟩ := hζ.eq_pow_of_pow_eq_one hpow
    refine ⟨j, mem_range.mpr hj, ?_⟩
    ext x
    obtain ⟨t, _, ht⟩ := exists_pow_eq_of_cyclic_generator g hg x
    rw [← ht, hφ_pow, Units.val_pow_eq_pow_val, map_pow, ← hj_eq, ← pow_mul]

lemma isPrimitiveRoot_pow_orderOf {G : Type*} [Group G] [Fintype G] {ζ : ℂ} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) {g : G} (hord : orderOf g = n) (a : ℕ) :
    IsPrimitiveRoot (ζ ^ a) (orderOf (g ^ a)) := by
  rw [IsPrimitiveRoot.iff_def]
  constructor
  · have hdvd : n ∣ a * orderOf (g ^ a) := by
      rw [← hord, orderOf_dvd_iff_pow_eq_one, pow_mul, pow_orderOf_eq_one]
    rw [← pow_mul]; exact (hζ.pow_eq_one_iff_dvd _).mpr hdvd
  · intro k hk
    rw [← pow_mul] at hk
    have hdvd : n ∣ a * k := (hζ.pow_eq_one_iff_dvd _).mp hk
    rw [← hord, orderOf_dvd_iff_pow_eq_one, pow_mul] at hdvd
    exact orderOf_dvd_of_pow_eq_one hdvd

lemma prod_one_sub_pow_periodic {ξ T : ℂ} {f m : ℕ} (hf : 0 < f) (hdvd : f ∣ m)
    (hξ : IsPrimitiveRoot ξ f) :
    ∏ i ∈ range m, (1 - ξ ^ i * T) = (1 - T ^ f) ^ (m / f) := by
  have hsplit : ∀ q : ℕ, ∏ i ∈ range (q * f), (1 - ξ ^ i * T) = (∏ r ∈ range f, (1 - ξ ^ r * T)) ^ q := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, prod_range_add, ih, pow_succ]
      congr 1; refine prod_congr rfl fun r _ => ?_
      rw [pow_add, mul_comm q f, pow_mul, hξ.pow_eq_one, one_pow, one_mul]
  conv_lhs => rw [← Nat.div_mul_cancel hdvd]
  rw [hsplit, prod_one_sub_primitiveRoot_mul hf hξ T]

lemma prod_one_sub_char_all (p : ℕ) [hp : Fact p.Prime] (u : (ZMod p)ˣ) (T : ℂ) :
    ∏ χ : DirichletCharacter ℂ p, (1 - χ u * T) =
      (1 - T ^ orderOf u) ^ ((p - 1) / orderOf u) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hord_g : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  obtain ⟨a, _, ha_eq⟩ := exists_pow_eq_of_cyclic_generator g hg u
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / (p - 1 : ℕ))
  have hζ : IsPrimitiveRoot ζ (p - 1) := isPrimitiveRoot_exp (p - 1) hp1_pos.ne'
  obtain ⟨φ, hφ_pow, hφ_inj, hφ_surj⟩ := exists_dirichletChar_param p g hg ζ hζ
  have hbij : ∏ χ : DirichletCharacter ℂ p, (1 - χ u * T) = ∏ j ∈ range (p - 1), (1 - (ζ ^ a) ^ j * T) := by
    symm
    exact prod_nbij φ (fun _ _ => mem_univ _) (fun j₁ hj₁ j₂ hj₂ h => hφ_inj j₁ hj₁ j₂ hj₂ h)
      (fun χ _ => by obtain ⟨j, hj, rfl⟩ := hφ_surj χ; exact ⟨j, hj, rfl⟩)
      (fun j _ => by rw [← ha_eq, hφ_pow, ← pow_mul, mul_comm j a])
  rw [hbij]
  exact prod_one_sub_pow_periodic (orderOf_pos u) (hcard ▸ orderOf_dvd_card)
    (ha_eq ▸ isPrimitiveRoot_pow_orderOf hζ hord_g a)

lemma prod_one_sub_char_even (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (T : ℂ) :
    ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ (-1) = 1), (1 - χ u * T) =
      (1 - T ^ orderOf (u ^ 2)) ^ (((p - 1) / 2) / orderOf (u ^ 2)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  set m := (p - 1) / 2
  have hm_pos : 0 < m := by obtain ⟨t, ht⟩ := hodd; have := hp.out.two_le; omega
  have h2m : 2 * m = p - 1 := by obtain ⟨t, ht⟩ := hodd; omega
  have hp1_pos : 0 < p - 1 := by omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hgm : g ^ m = -1 := by
    have hsq : (g ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, h2m, ← hord_g, pow_orderOf_eq_one]
    have hne1 : g ^ m ≠ 1 := fun h1 =>
      absurd (Nat.le_of_dvd hm_pos (hord_g ▸ orderOf_dvd_of_pow_eq_one h1)) (by omega)
    exact Units.ext ((sq_eq_one_iff.mp (by rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one])).resolve_left
      fun h1 => hne1 (Units.ext h1))
  obtain ⟨a, _, ha_eq⟩ := exists_pow_eq_of_cyclic_generator g hg u
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / (p - 1 : ℕ))
  have hζ : IsPrimitiveRoot ζ (p - 1) := isPrimitiveRoot_exp (p - 1) hp1_pos.ne'
  obtain ⟨φ, hφ_pow, hφ_inj, hφ_surj⟩ := exists_dirichletChar_param p g hg ζ hζ
  have hbij : ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ (-1) = 1), (1 - χ u * T) =
      ∏ i ∈ range m, (1 - (ζ ^ (2 * a)) ^ i * T) := by
    symm
    refine prod_nbij (fun i => φ (2 * i))
      (fun i _ => mem_filter.mpr ⟨mem_univ _, by
        rw [show (-1 : ZMod p) = ((g ^ m : (ZMod p)ˣ) : ZMod p) by rw [hgm]; simp,
          hφ_pow, mul_assoc, mul_comm i m, ← mul_assoc, h2m, pow_mul, hζ.pow_eq_one, one_pow]⟩)
      (fun i₁ hi₁ i₂ hi₂ h => by
        have h1 := mem_range.mp hi₁; have h2 := mem_range.mp hi₂
        have := hφ_inj (2 * i₁) (mem_range.mpr (by omega)) (2 * i₂) (mem_range.mpr (by omega)) h; omega)
      (fun χ hχ => by
        obtain ⟨j, hj, rfl⟩ := hφ_surj χ
        have hjlt := mem_range.mp hj
        have heven : φ j (-1) = 1 := (mem_filter.mp hχ).2
        rw [show (-1 : ZMod p) = ((g ^ m : (ZMod p)ˣ) : ZMod p) by rw [hgm]; simp, hφ_pow] at heven
        obtain ⟨r, hr⟩ := h2m ▸ (hζ.pow_eq_one_iff_dvd _).mp heven
        have hrj : 2 * r = j := by nlinarith
        exact ⟨r, mem_range.mpr (by clear * - hjlt h2m hrj; omega), by dsimp only; rw [hrj]⟩)
      (fun i _ => by rw [← ha_eq, hφ_pow, ← pow_mul, show 2 * i * a = 2 * a * i by ring])
  rw [hbij]
  have hf2_eq_g : orderOf (u ^ 2) = orderOf (g ^ (2 * a)) := by rw [← ha_eq, ← pow_mul, mul_comm]
  have hf2_dvd : orderOf (u ^ 2) ∣ m := by
    rw [hf2_eq_g, orderOf_pow, hord_g, ← h2m, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ two_pos]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m a)
  exact prod_one_sub_pow_periodic (orderOf_pos _) hf2_dvd (hf2_eq_g ▸ isPrimitiveRoot_pow_orderOf hζ hord_g (2 * a))

lemma neg_one_mem_zpowers_iff_even_orderOf (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (u : (ZMod p)ˣ) :
    (-1 : (ZMod p)ˣ) ∈ Subgroup.zpowers u ↔ Even (orderOf u) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hne1 : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have hval : (-1 : ZMod p) = 1 := congrArg Units.val h
    have h2 : (2 : ZMod p) = 0 := by linear_combination -hval
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.out.ne_one)
  have hord_neg1 : orderOf (-1 : (ZMod p)ˣ) = 2 := orderOf_eq_prime (by simp) hne1
  constructor
  · intro hmem
    have hdvd : orderOf (-1 : (ZMod p)ˣ) ∣ Nat.card (Subgroup.zpowers u) := by
      have h1 : orderOf (⟨-1, hmem⟩ : Subgroup.zpowers u) ∣ Nat.card (Subgroup.zpowers u) := orderOf_dvd_natCard _
      simpa [Subgroup.orderOf_coe] using h1
    rw [hord_neg1, Nat.card_zpowers] at hdvd
    exact even_iff_two_dvd.mpr hdvd
  · rintro ⟨k, hk⟩
    have hsq : (u ^ k) ^ 2 = 1 := by
      rw [← pow_mul, show k * 2 = orderOf u by omega, pow_orderOf_eq_one]
    have huk_ne1 : u ^ k ≠ 1 := fun h1 => by
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      have hpos : 0 < orderOf u := orderOf_pos u
      exact absurd (Nat.le_of_dvd (by omega : 0 < k) hdvd) (by omega)
    have hval_sq : ((u ^ k : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    rcases sq_eq_one_iff.mp hval_sq with h1 | hm1
    · exact absurd (Units.ext h1) huk_ne1
    · have : u ^ k = -1 := Units.ext hm1
      rw [← this]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers u) k

/-! ### Part 3.3: Local factor comparison for `Kp p` and `Kplus p` & Dedekind zeta factorization -/


lemma localFactor_Kp_eq_Kplus_mul_odd (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {q : ℕ} (hq : q.Prime) {s : ℝ} (_hs : 1 < s)
    [Fintype ((span {(q : ℤ)}).primesOver (𝓞 (Kp p)))]
    [Fintype ((span {(q : ℤ)}).primesOver (𝓞 (Kplus p)))] :
    (∏ P : (span {(q : ℤ)}).primesOver (𝓞 (Kp p)), (1 - (absNorm P.1 : ℂ) ^ (-(s : ℂ)))⁻¹) =
      (∏ Q : (span {(q : ℤ)}).primesOver (𝓞 (Kplus p)), (1 - (absNorm Q.1 : ℂ) ^ (-(s : ℂ)))⁻¹) *
      ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ (-1) = -1),
        (1 - χ q * (q : ℂ) ^ (-(s : ℂ)))⁻¹ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have : IsCyclotomicExtension {p} ℚ (Kp p) := CyclotomicField.isCyclotomicExtension p ℚ
  let _ := isCM_Kp p hp2
  set K := Kp p
  set Kpos := Kplus p
  set pq : Ideal ℤ := span {(q : ℤ)}
  set T : ℂ := (q : ℂ) ^ (-(s : ℂ))
  have hpow_cpow (f : ℕ) : ((q ^ f : ℕ) : ℂ) ^ (-(s : ℂ)) = T ^ f := by
    have hT : T = (((q : ℝ) ^ (-s) : ℝ) : ℂ) := by
      dsimp only [T]; rw [← ofReal_natCast, ← ofReal_neg,
        ← ofReal_cpow (Nat.cast_nonneg _)]
    rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (Nat.cast_nonneg _),
      hT, ← ofReal_pow]
    congr 1
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
  have hprod_inv_eq :
      (∏ P : pq.primesOver (𝓞 K), (1 - (absNorm P.1 : ℂ) ^ (-(s : ℂ)))) =
        (∏ Q : pq.primesOver (𝓞 Kpos), (1 - (absNorm Q.1 : ℂ) ^ (-(s : ℂ)))) *
        ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ (-1) = -1),
          (1 - χ q * T) := by
    have hP_pow (P : pq.primesOver (𝓞 K)) : (absNorm P.1 : ℂ) ^ (-(s : ℂ)) = T ^ (P.1.inertiaDeg ℤ) := by
      have : P.1.IsPrime := P.2.1; have : P.1.LiesOver pq := P.2.2
      rw [← pow_inertiaDeg q P.1, hpow_cpow]
    have hQ_pow (Q : pq.primesOver (𝓞 Kpos)) : (absNorm Q.1 : ℂ) ^ (-(s : ℂ)) = T ^ (Q.1.inertiaDeg ℤ) := by
      have : Q.1.IsPrime := Q.2.1; have : Q.1.LiesOver pq := Q.2.2
      rw [← pow_inertiaDeg q Q.1, hpow_cpow]
    simp_rw [hP_pow, hQ_pow]
    by_cases hqp : q = p
    · -- Case 1: `q = p`
      subst q
      have hcardK : (pq.primesOver (𝓞 K)).ncard = 1 :=
        Rat.ncard_primesOver_of_prime p K
      obtain ⟨P₀, hP₀_eq⟩ := Set.ncard_eq_one.mp hcardK
      have hP₀_mem : P₀ ∈ pq.primesOver (𝓞 K) := by rw [hP₀_eq]; exact Set.mem_singleton P₀
      have : P₀.IsPrime := hP₀_mem.1
      have : P₀.LiesOver pq := hP₀_mem.2
      have hfK : P₀.inertiaDeg ℤ = 1 := Rat.inertiaDeg_eq_of_prime p K P₀
      let _ : Unique (pq.primesOver (𝓞 K)) :=
        ⟨⟨⟨P₀, hP₀_mem⟩⟩, fun P => Subtype.ext (Set.mem_singleton_iff.mp (hP₀_eq ▸ P.2))⟩
      set Q₀ : Ideal (𝓞 Kpos) := P₀.under (𝓞 Kpos)
      have : P₀.LiesOver Q₀ := ⟨rfl⟩
      have : Q₀.IsPrime := Ideal.isPrime_of_liesOver P₀ Q₀
      have : Q₀.LiesOver pq := LiesOver.tower_bot P₀ Q₀ pq
      have hQ₀_mem : Q₀ ∈ pq.primesOver (𝓞 Kpos) := ⟨inferInstance, inferInstance⟩
      have hker : RingHom.ker (algebraMap (𝓞 Kpos) (𝓞 K)) = ⊥ :=
        (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 Kpos) (𝓞 K))
      let _ : Unique (pq.primesOver (𝓞 Kpos)) :=
        ⟨⟨⟨Q₀, hQ₀_mem⟩⟩, fun Q => by
          have : Q.1.IsPrime := Q.2.1; have : Q.1.LiesOver pq := Q.2.2
          obtain ⟨P', hP'prime, hP'over⟩ :=
            Q.1.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) (hker ▸ bot_le)
          have : P'.IsPrime := hP'prime
          have : P'.LiesOver Q.1 := ⟨hP'over.symm⟩
          have : P'.LiesOver pq := LiesOver.trans P' Q.1 pq
          have hP'mem : P' ∈ pq.primesOver (𝓞 K) := ⟨hP'prime, inferInstance⟩
          rw [hP₀_eq, Set.mem_singleton_iff] at hP'mem
          subst hP'mem
          exact Subtype.ext hP'over.symm⟩
      have hfQ₀ : Q₀.inertiaDeg ℤ = 1 := by
        have htower := inertiaDeg_tower (R := ℤ) (S := 𝓞 Kpos) (T := 𝓞 K) (q := Q₀) (r := P₀)
        rw [hfK] at htower
        exact (mul_eq_one.mp htower.symm).1
      have hodd_one : ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ (-1) = -1),
          (1 - χ p * T) = 1 := by
        refine prod_eq_one fun χ _ => ?_
        rw [ZMod.natCast_self, MulChar.map_nonunit _ (not_isUnit_zero (M₀ := ZMod p)), zero_mul, sub_zero]
      rw [Fintype.prod_unique, Fintype.prod_unique, hodd_one, mul_one]
      have hdK : (default : pq.primesOver (𝓞 K)).1 = P₀ := rfl
      have hdQ : (default : pq.primesOver (𝓞 Kpos)).1 = Q₀ := rfl
      rw [hdK, hdQ, hfK, hfQ₀]
    · -- Case 2: `q ≠ p`
      have hndvd : ¬ q ∣ p := fun hd => hqp ((Nat.dvd_prime hp.out).mp hd |>.resolve_left hq.ne_one)
      have hcop : q.Coprime p := hq.coprime_iff_not_dvd.mpr hndvd
      set u : (ZMod p)ˣ := ZMod.unitOfCoprime q hcop
      have hu_val : (u : ZMod p) = (q : ZMod p) := ZMod.coe_unitOfCoprime q hcop
      have hord_u : orderOf u = orderOf (q : ZMod p) := by
        rw [← hu_val]; exact (orderOf_injective _ Units.coeHom_injective u).symm
      set f := orderOf u
      have hf_pos : 0 < f := orderOf_pos u
      have heK (P : pq.primesOver (𝓞 K)) : P.1.ramificationIdx ℤ = 1 := by
        have : P.1.IsPrime := P.2.1; have : P.1.LiesOver pq := P.2.2
        exact Rat.ramificationIdx_eq_of_not_dvd q K P.1 hndvd
      have hfK (P : pq.primesOver (𝓞 K)) : P.1.inertiaDeg ℤ = f := by
        have : P.1.IsPrime := P.2.1; have : P.1.LiesOver pq := P.2.2
        rw [Rat.inertiaDeg_eq_of_not_dvd q K P.1 hndvd, hord_u]
      have hfrK : Module.finrank ℤ (𝓞 K) = p - 1 := by
        rw [RingOfIntegers.rank, finrank K (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
          Nat.totient_prime hp.out]
      have hcardK : Fintype.card (pq.primesOver (𝓞 K)) = (p - 1) / f := by
        have hsum := sum_ramification_inertia_eq_finrank (p := pq) (R := ℤ) (S := 𝓞 K)
        simp_rw [heK, hfK, one_mul, sum_const, card_univ, smul_eq_mul, hfrK] at hsum
        exact Nat.eq_div_of_mul_eq_left hf_pos.ne' hsum
      have hlhs : (∏ P : pq.primesOver (𝓞 K), (1 - T ^ P.1.inertiaDeg ℤ)) =
          (1 - T ^ f) ^ ((p - 1) / f) := by
        simp_rw [hfK, prod_const, card_univ, hcardK]
      have hfr_Kpos_K : Module.finrank Kpos K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two Kpos K
      have hfrKpos : Module.finrank ℤ (𝓞 Kpos) = (p - 1) / 2 := by
        rw [RingOfIntegers.rank]
        have hm := Module.finrank_mul_finrank ℚ Kpos K
        rw [hfr_Kpos_K, finrank K (Polynomial.cyclotomic.irreducible_rat hp.out.pos),
          Nat.totient_prime hp.out] at hm
        omega
      have : IsGalois ℚ K := isGalois {p} ℚ K
      have : IsGalois Kpos K := IsGalois.tower_top_of_isGalois ℚ Kpos K
      have : IsGaloisGroup (K ≃ₐ[Kpos] K) (𝓞 Kpos) (𝓞 K) :=
        IsGaloisGroup.of_isFractionRing (K ≃ₐ[Kpos] K) (𝓞 Kpos) (𝓞 K) Kpos K
      let σKpos : K ≃ₐ[Kpos] K := IsCMField.complexConj K
      let σQ : K ≃ₐ[ℚ] K := σKpos.restrictScalars ℚ
      have hgal_σQ : Rat.galEquivZMod p K σQ = -1 := by
        have hζ := zeta_spec p ℚ K
        set ζ := zeta p ℚ K
        have hact := Rat.galEquivZMod_apply_of_pow_eq p K σQ hζ.pow_eq_one
        have hconj_mul : σQ ζ * ζ = 1 := by
          have : Nonempty (K →+* ℂ) := NumberField.Embeddings.instNonemptyRingHom K ℂ
          let φ : K →+* ℂ := Classical.arbitrary (K →+* ℂ)
          apply φ.injective
          rw [map_mul, map_one]
          have hφσ : φ (σQ ζ) = star (φ ζ) := IsCMField.complexEmbedding_complexConj K φ ζ
          have hpow1 : (φ ζ) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
          have hn1 : ‖φ ζ‖ = 1 := by
            have := congrArg norm hpow1; rw [norm_pow, norm_one] at this
            exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp this
          rw [hφσ, star_def, ← Complex.normSq_eq_conj_mul_self, normSq_eq_norm_sq, hn1]
          simp
        rw [hact, ← pow_succ] at hconj_mul
        have hdvd : p ∣ (Rat.galEquivZMod p K σQ).val.val + 1 :=
          hζ.dvd_of_pow_eq_one _ hconj_mul
        have h0 : ((Rat.galEquivZMod p K σQ).val : ZMod p) + 1 = 0 := by
          have := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          simpa using this
        exact Units.ext (eq_neg_of_add_eq_zero_left h0)
      have hσ_ne_one : σKpos ≠ 1 := by
        intro h1
        have hσQ1 : σQ = 1 := AlgEquiv.ext fun x => congrArg (fun f : K ≃ₐ[Kpos] K => f x) h1
        have := congrArg (Rat.galEquivZMod p K) hσQ1
        rw [hgal_σQ, map_one] at this
        have h2 : (2 : ZMod p) = 0 := by
          have hv := congrArg Units.val this
          simp only [Units.val_neg, Units.val_one] at hv
          linear_combination -hv
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
        exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.out.ne_one)
      have hker : RingHom.ker (algebraMap (𝓞 Kpos) (𝓞 K)) = ⊥ :=
        (RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective (𝓞 Kpos) (𝓞 K))
      have heQ_and_fQ (Q : pq.primesOver (𝓞 Kpos)) :
          Q.1.ramificationIdx ℤ = 1 ∧ Q.1.inertiaDeg ℤ = orderOf (u ^ 2) := by
        have : Q.1.IsPrime := Q.2.1; have : Q.1.LiesOver pq := Q.2.2
        have hQne : Q.1 ≠ ⊥ := by
          intro hbot
          have hov := LiesOver.over (P := Q.1) (p := pq)
          rw [hbot, Ideal.under_def, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 Kpos))] at hov
          exact (span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)) hov
        obtain ⟨P, hPprime, hPover⟩ :=
          Q.1.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) (hker ▸ bot_le)
        have : P.IsPrime := hPprime
        have : P.LiesOver Q.1 := ⟨hPover.symm⟩
        have : P.LiesOver pq := LiesOver.trans P Q.1 pq
        have hPmem : P ∈ pq.primesOver (𝓞 K) := ⟨hPprime, inferInstance⟩
        have heP : P.ramificationIdx ℤ = 1 := heK ⟨P, hPmem⟩
        have hfP : P.inertiaDeg ℤ = f := hfK ⟨P, hPmem⟩
        have hetower := ramificationIdx_tower (R := ℤ) (S := 𝓞 Kpos) (T := 𝓞 K) (q := Q.1) (r := P)
        rw [heP] at hetower
        have heQ : Q.1.ramificationIdx ℤ = 1 := (mul_eq_one.mp hetower.symm).1
        have hePQ : P.ramificationIdx (𝓞 Kpos) = 1 := (mul_eq_one.mp hetower.symm).2
        have hftower := inertiaDeg_tower (R := ℤ) (S := 𝓞 Kpos) (T := 𝓞 K) (q := Q.1) (r := P)
        rw [hfP] at hftower
        have : Q.1.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQne Q.2.1
        have : P.IsMaximal := IsMaximal.of_liesOver_isMaximal P Q.1
        have : Finite (𝓞 Kpos ⧸ Q.1) := Ring.HasFiniteQuotients.finiteQuotient hQne
        have hstab_card := card_stabilizer_eq (G := K ≃ₐ[Kpos] K) Q.1 P
        rw [Ideal.ramificationIdxIn_eq_ramificationIdx Q.1 P (K ≃ₐ[Kpos] K),
          Ideal.inertiaDegIn_eq_inertiaDeg Q.1 P (K ≃ₐ[Kpos] K), hePQ, one_mul] at hstab_card
        have hgal_card : Nat.card (K ≃ₐ[Kpos] K) = 2 := by
          rw [IsGalois.card_aut_eq_finrank Kpos K, hfr_Kpos_K]
        have hmem_stab_iff : σKpos ∈ MulAction.stabilizer (K ≃ₐ[Kpos] K) P ↔ Even f := by
          have h1 : σKpos ∈ MulAction.stabilizer (K ≃ₐ[Kpos] K) P ↔
              σQ ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) P := by
            simp only [MulAction.mem_stabilizer_iff]; rfl
          rw [h1, ← neg_one_mem_zpowers_iff_even_orderOf p hp2 u]
          have hgs := Rat.galEquivZMod_stabilizer p K q P hcop
          rw [← hgal_σQ]
          constructor
          · intro hmem
            have hmem' : Rat.galEquivZMod p K σQ ∈
                (Rat.galEquivZMod p K).mapSubgroup (MulAction.stabilizer (K ≃ₐ[ℚ] K) P) :=
              ⟨σQ, hmem, rfl⟩
            rwa [hgs] at hmem'
          · intro hmem
            rw [← hgs] at hmem
            obtain ⟨τ, hτ, hτeq⟩ := hmem
            have hτσ : τ = σQ := (Rat.galEquivZMod p K).injective hτeq
            rwa [← hτσ]
        have hτ_cases (τ : K ≃ₐ[Kpos] K) : τ = 1 ∨ τ = σKpos := by
          obtain ⟨x, y, _, hset⟩ := Nat.card_eq_two_iff.mp hgal_card
          have h1in : (1 : K ≃ₐ[Kpos] K) ∈ ({x, y} : Set _) := hset ▸ Set.mem_univ 1
          have hσin : σKpos ∈ ({x, y} : Set _) := hset ▸ Set.mem_univ σKpos
          have hτin : τ ∈ ({x, y} : Set _) := hset ▸ Set.mem_univ τ
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1in hσin hτin
          rcases h1in with rfl | rfl <;> rcases hσin with hσe | hσe
          · exact absurd hσe hσ_ne_one
          · subst hσe; exact hτin
          · subst hσe; exact hτin.symm
          · exact absurd hσe hσ_ne_one
        have hfPQ : P.inertiaDeg (𝓞 Kpos) = if Even f then 2 else 1 := by
          rw [← hstab_card]
          split_ifs with hev
          · have htop : MulAction.stabilizer (K ≃ₐ[Kpos] K) P = ⊤ := by
              rw [eq_top_iff]; intro τ _
              rcases hτ_cases τ with rfl | rfl
              · exact Subgroup.one_mem _
              · exact hmem_stab_iff.mpr hev
            rw [htop, Subgroup.card_top, hgal_card]
          · have hbot : MulAction.stabilizer (K ≃ₐ[Kpos] K) P = ⊥ := by
              rw [eq_bot_iff]; intro τ hτ
              rcases hτ_cases τ with rfl | rfl
              · exact Subgroup.mem_bot.mpr rfl
              · exact absurd (hmem_stab_iff.mp hτ) hev
            rw [hbot]; exact Nat.card_unique
        have hord_u2 : orderOf (u ^ 2) = if Even f then f / 2 else f := by
          rw [orderOf_pow]
          split_ifs with hev
          · rw [Nat.gcd_eq_right (even_iff_two_dvd.mp hev)]
          · have hcop2 : f.Coprime 2 := by
              rw [Nat.coprime_two_right]; exact Nat.not_even_iff_odd.mp hev
            rw [hcop2.gcd_eq_one, Nat.div_one]
        refine ⟨heQ, ?_⟩
        rw [hfPQ] at hftower
        rw [hord_u2]
        split_ifs at hftower ⊢ with hev
        · exact Nat.eq_div_of_mul_eq_left two_ne_zero hftower.symm
        · simpa using hftower.symm
      have hcardKpos : Fintype.card (pq.primesOver (𝓞 Kpos)) = ((p - 1) / 2) / orderOf (u ^ 2) := by
        have hsum := sum_ramification_inertia_eq_finrank (p := pq) (R := ℤ) (S := 𝓞 Kpos)
        simp_rw [fun Q => (heQ_and_fQ Q).1, fun Q => (heQ_and_fQ Q).2, one_mul, sum_const,
          card_univ, smul_eq_mul, hfrKpos] at hsum
        exact Nat.eq_div_of_mul_eq_left (orderOf_pos (u ^ 2)).ne' hsum
      have hrhs1 : (∏ Q : pq.primesOver (𝓞 Kpos), (1 - T ^ Q.1.inertiaDeg ℤ)) =
          (1 - T ^ orderOf (u ^ 2)) ^ (((p - 1) / 2) / orderOf (u ^ 2)) := by
        simp_rw [fun Q => (heQ_and_fQ Q).2, prod_const, card_univ, hcardKpos]
      rw [hlhs, hrhs1, ← prod_one_sub_char_all p u T, ← prod_one_sub_char_even p hp2 u T]
      simp_rw [hu_val]
      rw [← prod_filter_mul_prod_filter_not Finset.univ (fun χ : DirichletCharacter ℂ p => χ (-1) = 1)]
      congr 1
      refine prod_congr ?_ fun _ _ => rfl
      ext χ
      simp only [mem_filter, mem_univ, true_and]
      have hsq : (χ (-1)) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
  have hinv := congrArg Inv.inv hprod_inv_eq
  rw [mul_inv, ← prod_inv_distrib, ← prod_inv_distrib, ← prod_inv_distrib] at hinv
  convert hinv

/-- Analytic factorization at `s = 1`:
`dedekindZeta_residue (Kp p) / dedekindZeta_residue (Kplus p) = ∏_{χ odd} LFunction χ 1`. -/
lemma dedekindZeta_residue_div_eq_prod_LFunction_one (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ((dedekindZeta_residue (Kp p) / dedekindZeta_residue (Kplus p) : ℝ) : ℂ) =
      ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ (-1) = -1),
        LFunction χ 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set K := Kp p
  set Kpos := Kplus p
  set odds := (Finset.univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ (-1) = -1)
  have hχ_ne1 (χ : DirichletCharacter ℂ p) (hχ : χ ∈ odds) : χ ≠ 1 := by
    intro h1
    have hodd : χ (-1) = -1 := (mem_filter.mp hχ).2
    rw [h1, MulChar.one_apply isUnit_one.neg] at hodd
    norm_num at hodd
  have hzeta_eq (s : ℝ) (hs : 1 < s) :
      dedekindZeta K (s : ℂ) =
        dedekindZeta Kpos (s : ℂ) * ∏ χ ∈ odds, LFunction χ (s : ℂ) := by
    have hre : 1 < (s : ℂ).re := by simpa using hs
    have htK := dedekindZeta_eulerProduct K hs
    have htKpos := dedekindZeta_eulerProduct Kpos hs
    have htL (χ : DirichletCharacter ℂ p) (_ : χ ∈ odds) :
        Tendsto (fun n : ℕ => ∏ q ∈ Nat.primesBelow n, (1 - χ q * (q : ℂ) ^ (-(s : ℂ)))⁻¹)
          atTop (𝓝 (LFunction χ (s : ℂ))) := by
      rw [LFunction_eq_LSeries χ hre]
      exact LSeries_eulerProduct χ hre
    have htRHS := htKpos.mul (tendsto_finsetProd odds htL)
    refine tendsto_nhds_unique htK (htRHS.congr fun n => ?_)
    rw [← Finset.prod_comm, ← prod_mul_distrib]
    refine prod_congr rfl fun q hq => ?_
    have hqp : q.Prime := Nat.prime_of_mem_primesBelow hq
    have : Fintype ((span {(q : ℤ)}).primesOver (𝓞 K)) :=
      (Algebra.QuasiFinite.finite_primesOver (span {(q : ℤ)})).fintype
    have : Fintype ((span {(q : ℤ)}).primesOver (𝓞 Kpos)) :=
      (Algebra.QuasiFinite.finite_primesOver (span {(q : ℤ)})).fintype
    rw [dedekindZeta_localFactor K hqp hs, dedekindZeta_localFactor Kpos hqp hs,
      localFactor_Kp_eq_Kplus_mul_odd p hp2 hqp hs]
  have hlimK := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hlimKpos := tendsto_sub_one_mul_dedekindZeta_nhdsGT Kpos
  have hlimL : Tendsto (fun s : ℝ => ∏ χ ∈ odds, LFunction χ (s : ℂ)) (𝓝[>] 1)
      (𝓝 (∏ χ ∈ odds, LFunction χ 1)) := by
    refine tendsto_finsetProd odds fun χ hχ => ?_
    have h1 := ((differentiable_LFunction (hχ_ne1 χ hχ)).continuous.comp
      continuous_ofReal).tendsto 1
    simpa [Function.comp_def] using h1.mono_left nhdsWithin_le_nhds
  have hlimRHS := hlimKpos.mul hlimL
  have hlimEq : (dedekindZeta_residue K : ℂ) =
      (dedekindZeta_residue Kpos : ℂ) * ∏ χ ∈ odds, LFunction χ 1 := by
    refine tendsto_nhds_unique hlimK (hlimRHS.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    rw [hzeta_eq s hs]; ring
  have hne : (dedekindZeta_residue Kpos : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero Kpos)
  rw [ofReal_div, div_eq_iff hne, mul_comm]
  exact hlimEq

end OMA_Kummer.EulerProd

end

section

open scoped Real BigOperators
open Complex Filter Topology Finset

namespace OMA_Kummer.LValOdd
open DirichletCharacter

lemma sum_by_parts (c a : ℕ → ℂ) (M : ℕ) :
    let S (k : ℕ) := ∑ j ∈ range k, c (j + 1)
    ∑ n ∈ range M, c (n + 1) * a (n + 1) =
      S M * a (M + 1) + ∑ n ∈ range M, S (n + 1) * (a (n + 1) - a (n + 2)) := by
  intro S
  induction M with
  | zero => simp [S]
  | succ M ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have hSM : S (M + 1) = S M + c (M + 1) := sum_range_succ _ M
    rw [hSM]; ring

lemma summable_inv_sub_inv : Summable (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
  have hnonneg (n : ℕ) : 0 ≤ (1 : ℝ) / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  refine ((hasSum_iff_tendsto_nat_of_nonneg hnonneg 1).mpr ?_).summable
  have htel (N : ℕ) : ∑ n ∈ range N, ((1 : ℝ) / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) = 1 - 1 / (N + 1 : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; push_cast; ring
  simp_rw [htel]
  have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub h0

lemma rpow_sub_rpow_bounds {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (n : ℕ) :
    0 ≤ (n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) ∧
      (n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) ≤ 2 * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
  have hx : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx0 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hx1 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hnonneg : 0 ≤ (n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) := by
    rw [sub_nonneg, Real.rpow_neg hx0.le, Real.rpow_neg hx1.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 s)
      (Real.rpow_le_rpow hx0.le (by linarith) (by linarith))
  refine ⟨hnonneg, ?_⟩
  have hfac : (n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) =
      (n + 1 : ℝ) ^ (-s) * (1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s) := by
    rw [Real.div_rpow hx0.le hx1.le, Real.rpow_neg hx0.le, Real.rpow_neg hx1.le]
    have hpos1 : (n + 1 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hx0 s).ne'
    have hpos2 : (n + 2 : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hx1 s).ne'
    field_simp
  have hle1 : (n + 1 : ℝ) ^ (-s) ≤ 1 / (n + 1 : ℝ) := by
    rw [Real.rpow_neg hx0.le, one_div]
    exact inv_anti₀ hx0 (by simpa using Real.rpow_le_rpow_of_exponent_le hx hs1.le)
  have hratio : ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℝ) ≤ ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hx1).mpr (by linarith)) hs2.le
  have hle2 : 1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s ≤ 2 / (n + 2 : ℝ) := by
    have hsq : ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℝ) = ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℕ) :=
      Real.rpow_two _
    have halg : 1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ (2 : ℕ) ≤ 2 / (n + 2 : ℝ) := by
      rw [sub_le_iff_le_add, div_pow, ← sub_nonneg]
      have : 2 / (n + 2 : ℝ) + (n + 1 : ℝ) ^ 2 / (n + 2 : ℝ) ^ 2 - 1 = 1 / (n + 2 : ℝ) ^ 2 := by
        field_simp; ring
      rw [this]; positivity
    rw [← hsq] at halg; linarith
  have hnonneg2 : 0 ≤ 1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s := sub_nonneg.mpr
    (Real.rpow_le_one (by positivity) ((div_le_one hx1).mpr (by linarith)) (by linarith))
  rw [hfac]
  calc (n + 1 : ℝ) ^ (-s) * (1 - ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ s)
      ≤ (1 / (n + 1 : ℝ)) * (2 / (n + 2 : ℝ)) := mul_le_mul hle1 hle2 hnonneg2 (by positivity)
    _ = 2 * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by field_simp; ring

lemma isPrimitive_of_ne_one_prime {p : ℕ} [hp : Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) : χ.IsPrimitive := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime hp.out).mp χ.conductor_dvd_level with h1 | hp_eq
  · exfalso
    have hft : χ.FactorsThrough χ.conductor :=
      ⟨χ.conductor_dvd_level, χ.primitiveCharacter, χ.changeLevel_primitiveCharacter.symm⟩
    rw [h1] at hft
    exact hχ ((DirichletCharacter.factorsThrough_one_iff χ).mp hft)
  · exact hp_eq

lemma chi_norm_le_one {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (a : ZMod p) :
    ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hpow : (χ u) ^ Fintype.card (ZMod p)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have h := congrArg norm hpow; rw [norm_pow, norm_one] at h
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp h).le
  · rw [MulChar.map_nonunit _ ha, norm_zero]; exact zero_le_one

lemma chi_inv_eq_star {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) (a : ZMod p) :
    χ⁻¹ a = star (χ a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have hpow : (χ u) ^ Fintype.card (ZMod p)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ u‖ = 1 := by
      have h := congrArg norm hpow; rw [norm_pow, norm_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp h
    have hns : Complex.normSq (χ u) = 1 := by rw [normSq_eq_norm_sq, hnorm, one_pow]
    have hinv_star : (χ u)⁻¹ = star (χ u) := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [mul_comm, star_def, ← Complex.normSq_eq_conj_mul_self, hns, ofReal_one]
    have hinv_u : χ⁻¹ u = (χ u)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
    rw [hinv_u, hinv_star]
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, star_zero]

lemma norm_gaussSum_prime {p : ℕ} [hp : Fact p.Prime]
    {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set e : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  have hstar_e (x : ZMod p) : star (e x) = e (-x) := by
    change star ((ZMod.toCircle x : Circle) : ℂ) = ((ZMod.toCircle (-x) : Circle) : ℂ)
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, star_def]
  have hsum_e (t : ZMod p) : ∑ b : ZMod p, e (b * t) = if t = 0 then (p : ℂ) else 0 := by
    split_ifs with ht
    · simp [ht, ZMod.card]
    · have hne : e.mulShift t ≠ 1 := fun h1 => (ZMod.isPrimitive_stdAddChar p) ht h1
      simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one hne
  have hmul : gaussSum χ e * star (gaussSum χ e) = (p : ℂ) := by
    rw [gaussSum, star_sum, mul_sum]
    have hswap : ∑ b : ZMod p, (∑ a : ZMod p, χ a * e a) * star (χ b * e b) =
        ∑ b : ZMod p, ∑ a : ZMod p, (χ a * star (χ b)) * e (a - b) := by
      refine sum_congr rfl fun b _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [star_mul', hstar_e, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring
    rw [hswap]
    have hterm (b : ZMod p) :
        ∑ a : ZMod p, χ a * star (χ b) * e (a - b) =
          if b = 0 then 0 else ∑ c : ZMod p, χ c * e (b * (c - 1)) := by
      split_ifs with hb
      · simp [hb, MulChar.map_nonunit _ (not_isUnit_zero (M₀ := ZMod p))]
      · have hbu : IsUnit b := isUnit_iff_ne_zero.mpr hb
        refine (Fintype.sum_equiv (Equiv.mulLeft₀ b hb) _ _ fun c => ?_).symm
        change χ c * e (b * (c - 1)) = χ (b * c) * star (χ b) * e (b * c - b)
        have hb1 : χ b * χ⁻¹ b = 1 := by rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hbu]
        have he : b * (c - 1) = b * c - b := by ring
        rw [map_mul χ b c, ← chi_inv_eq_star, he]; linear_combination -χ c * e (b * c - b) * hb1
    simp_rw [hterm]
    have hsplit : ∑ b : ZMod p, (if b = 0 then (0 : ℂ) else ∑ c : ZMod p, χ c * e (b * (c - 1))) =
        ∑ c : ZMod p, χ c * ((∑ b : ZMod p, e (b * (c - 1))) - 1) := by
      have h0 : ∑ b : ZMod p, (if b = 0 then (0 : ℂ) else ∑ c : ZMod p, χ c * e (b * (c - 1))) =
          (∑ b : ZMod p, ∑ c : ZMod p, χ c * e (b * (c - 1))) - ∑ c : ZMod p, χ c * e (0 * (c - 1)) := by
        conv_rhs => rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), add_sub_cancel_right]
        rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), if_pos rfl, add_zero]
        exact sum_congr rfl fun b hb => if_neg (Finset.ne_of_mem_erase hb)
      rw [h0, sum_comm, ← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [zero_mul, AddChar.map_zero_eq_one, mul_one, mul_sub, mul_one, mul_sum]
    rw [hsplit]
    simp_rw [hsum_e, mul_sub, mul_one, sum_sub_distrib]
    have hχ0 : ∑ c : ZMod p, χ c = 0 := χ.sum_eq_zero_of_ne_one hχ
    rw [hχ0, sub_zero]
    have hiff (c : ZMod p) : c - 1 = 0 ↔ c = 1 := sub_eq_zero
    simp_rw [hiff, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, map_one, one_mul]
  have hsq : ‖gaussSum χ e‖ ^ 2 = (p : ℝ) := by
    have := congrArg norm hmul
    rw [norm_mul, norm_star, ← sq, norm_natCast] at this
    exact this
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

lemma log_one_sub_exp_I (θ : ℝ) (h0 : 0 < θ) (h2 : θ < 2 * π) :
    Complex.log (1 - Complex.exp (Complex.I * θ)) =
      (Real.log (2 * Real.sin (θ / 2)) : ℂ) + Complex.I * ((θ - π) / 2 : ℝ) := by
  have hsin_pos : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2sin : 0 < 2 * Real.sin (θ / 2) := by positivity
  have hid : 1 - Complex.exp (Complex.I * θ) =
      Complex.exp ((Real.log (2 * Real.sin (θ / 2)) : ℂ) + Complex.I * ((θ - π) / 2 : ℝ)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log h2sin]
    rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, exp_mul_I]
    rw [show Complex.I * (((θ - π) / 2 : ℝ) : ℂ) = (((θ - π) / 2 : ℝ) : ℂ) * Complex.I by ring,
      exp_mul_I]
    rw [← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin]
    have hcos_half : Real.cos ((θ - π) / 2) = Real.sin (θ / 2) := by
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
    have hsin_half : Real.sin ((θ - π) / 2) = -Real.cos (θ / 2) := by
      rw [show (θ - π) / 2 = θ / 2 - π / 2 by ring, Real.sin_sub_pi_div_two]
    have hcos_dbl : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin_dbl : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at this
    rw [hcos_half, hsin_half, hcos_dbl, hsin_dbl]
    push_cast; ring
  rw [hid, log_exp]
  · simp only [add_im, ofReal_im, mul_im, I_re, ofReal_re, mul_zero, I_im, one_mul, zero_add]
    linarith
  · simp only [add_im, ofReal_im, mul_im, I_re, ofReal_re, mul_zero, I_im, one_mul, zero_add]
    linarith

lemma norm_LFunction_one_odd (p : ℕ) [hp : Fact p.Prime] (_hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ p) (hodd : χ (-1) = -1) :
    ‖LFunction χ 1‖ =
      π / ((p : ℝ) * Real.sqrt p) * ‖∑ a ∈ Ico 1 p, (a : ℂ) * star (χ a)‖ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hχ_ne1 : χ ≠ 1 := fun h1 => by
    have := congrArg (fun f : DirichletCharacter ℂ p => f (-1)) h1
    rw [hodd, MulChar.one_apply isUnit_one.neg] at this; norm_num at this
  have hχi_ne1 : χ⁻¹ ≠ 1 := fun h1 => hχ_ne1 (inv_eq_one.mp h1)
  have hχi_prim : χ⁻¹.IsPrimitive := isPrimitive_of_ne_one_prime hχi_ne1
  set e : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  set τ : ℂ := gaussSum χ⁻¹ e
  have hτ_norm : ‖τ‖ = Real.sqrt p := norm_gaussSum_prime hχi_ne1
  have hsum_Ico_zmod (g : ZMod p → ℂ) (hg0 : g 0 = 0) : ∑ a ∈ Ico 1 p, g a = ∑ z : ZMod p, g z := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), hg0, add_zero]
    refine sum_nbij (fun a => (a : ZMod p))
      (fun a ha => mem_erase.mpr ⟨fun h0 => by
        obtain ⟨h1, h2⟩ := mem_Ico.mp ha
        exact Nat.not_dvd_of_pos_of_lt h1 h2 ((ZMod.natCast_eq_zero_iff _ _).mp h0), mem_univ _⟩)
      (fun a₁ ha₁ a₂ ha₂ h => by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt (mem_Ico.mp ha₁).2, ZMod.val_natCast_of_lt (mem_Ico.mp ha₂).2] at this)
      (fun z hz => ⟨z.val, mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => (mem_erase.mp hz).1
        (by rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero]), ZMod.val_lt z⟩, ZMod.natCast_zmod_val z⟩)
      (fun _ _ => rfl)
  -- Bounded running sums `S k = ∑ j ∈ range k, χ ((j + 1 : ℕ) : ZMod p)`
  let S (k : ℕ) : ℂ := ∑ j ∈ range k, χ ((j + 1 : ℕ) : ZMod p)
  have hS_bound (k : ℕ) : ‖S k‖ ≤ p := by
    have hblock (q : ℕ) : ∑ j ∈ range (q * p), χ ((j + 1 : ℕ) : ZMod p) = 0 := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul, sum_range_add, ih, zero_add]
        have hsum_zmod : ∑ x ∈ range p, χ ((q * p + x + 1 : ℕ) : ZMod p) = ∑ z : ZMod p, χ z := by
          refine sum_nbij (fun x => ((q * p + x + 1 : ℕ) : ZMod p)) (fun _ _ => mem_univ _)
            (fun x₁ hx₁ x₂ hx₂ h => by
              simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, add_left_inj] at h
              have := congrArg ZMod.val h
              rwa [ZMod.val_natCast_of_lt (mem_range.mp hx₁), ZMod.val_natCast_of_lt (mem_range.mp hx₂)] at this)
            (fun z _ => ⟨(z - 1).val, mem_range.mpr (ZMod.val_lt _), by simp⟩) (fun _ _ => rfl)
        exact hsum_zmod.trans (χ.sum_eq_zero_of_ne_one hχ_ne1)
    have hSk : S k = ∑ x ∈ range (k % p), χ ((k / p * p + x + 1 : ℕ) : ZMod p) := by
      dsimp only [S]; conv_lhs => rw [← Nat.div_add_mod' k p]
      rw [sum_range_add, hblock, zero_add]
    rw [hSk]
    calc ‖∑ x ∈ range (k % p), χ ((k / p * p + x + 1 : ℕ) : ZMod p)‖
        ≤ ∑ x ∈ range (k % p), ‖χ ((k / p * p + x + 1 : ℕ) : ZMod p)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ range (k % p), (1 : ℝ) := sum_le_sum fun _ _ => chi_norm_le_one χ _
      _ = ((k % p : ℕ) : ℝ) := by simp
      _ ≤ p := Nat.cast_le.mpr (Nat.mod_lt k hp.out.pos).le
  have hnorm_add_one (k : ℕ) : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
    rw [show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm_add_two (k : ℕ) : ‖(k + 2 : ℂ)‖ = (k + 2 : ℝ) := by
    rw [show (k + 2 : ℂ) = ((k + 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
  let L : ℂ := ∑' n : ℕ, S (n + 1) * (1 / (n + 1 : ℂ) - 1 / (n + 2 : ℂ))
  -- Step A: `LFunction χ 1 = L` via `s → 1⁺`.
  have hL_eq : LFunction χ 1 = L := by
    have hcont : Tendsto (fun s : ℝ => LFunction χ (s : ℂ)) (𝓝[>] 1)
        (𝓝 (LFunction χ 1)) := by
      simpa [Function.comp_def] using
        (((differentiable_LFunction hχ_ne1).continuous.comp continuous_ofReal).tendsto 1).mono_left
          nhdsWithin_le_nhds
    have hdom_bd {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2) (n : ℕ) :
        ‖S (n + 1) * (((n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) : ℝ) : ℂ)‖ ≤
          2 * (p : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
      obtain ⟨hnonneg, hineq⟩ := rpow_sub_rpow_bounds hs1 hs2 n
      rw [norm_mul, norm_real, Real.norm_of_nonneg hnonneg]
      calc ‖S (n + 1)‖ * ((n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s))
          ≤ (p : ℝ) * (2 * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) :=
            mul_le_mul (hS_bound _) hineq hnonneg (by positivity)
        _ = 2 * (p : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by ring
    have hlim : Tendsto (fun s : ℝ => LFunction χ (s : ℂ)) (𝓝[>] 1) (𝓝 L) := by
      have hdom : Tendsto (fun s : ℝ => ∑' n : ℕ,
          S (n + 1) * (((n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 L) := by
        refine tendsto_tsum_of_dominated_convergence (summable_inv_sub_inv.mul_left (2 * (p : ℝ))) (fun n => ?_) ?_
        · have h1 : Tendsto (fun s : ℝ => ((n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) : ℝ)) (𝓝[>] 1)
              (𝓝 ((n + 1 : ℝ) ^ (-(1 : ℝ)) - (n + 2 : ℝ) ^ (-(1 : ℝ)))) :=
            ((ContinuousAt.tendsto (continuousAt_const.rpow continuousAt_id.neg (Or.inl (by positivity)))).sub
              (ContinuousAt.tendsto (continuousAt_const.rpow continuousAt_id.neg (Or.inl (by positivity))))).mono_left
              nhdsWithin_le_nhds
          rw [show (1 : ℂ) / (n + 1 : ℂ) - 1 / (n + 2 : ℂ) =
              (((n + 1 : ℝ) ^ (-(1 : ℝ)) - (n + 2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) by
            rw [Real.rpow_neg_one, Real.rpow_neg_one]; push_cast; simp [one_div]]
          exact (continuous_ofReal.tendsto _ |>.comp h1).const_mul (S (n + 1))
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs n
          exact hdom_bd hs.1 hs.2 n
      refine hdom.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with s hs
      have hre : 1 < (s : ℂ).re := by simpa using hs.1
      rw [LFunction_eq_LSeries χ hre, LSeries]
      have hser_sum := LSeriesSummable_of_one_lt_re χ hre
      have hterm_eq (n : ℕ) : LSeries.term (fun k => χ k) (s : ℂ) (n + 1) =
          χ ((n + 1 : ℕ) : ZMod p) * (((n + 1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
        rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv, ← Complex.cpow_neg,
          ofReal_cpow (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))]; push_cast; rfl
      have hser_shift : Summable (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod p) * (((n + 1 : ℝ) ^ (-s) : ℝ) : ℂ)) :=
        ((summable_nat_add_iff 1).mpr hser_sum).congr hterm_eq
      rw [hser_sum.tsum_eq_zero_add, LSeries.term_zero, zero_add, tsum_congr hterm_eq]
      have htail : Tendsto (fun M : ℕ => S M * (((M + 1 : ℝ) ^ (-s) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun M : ℕ => (p : ℝ) * ((M : ℝ) + 1) ^ (-s)) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (by linarith [hs.1] : 0 < s)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (p : ℝ)
        refine squeeze_zero_norm (fun M => ?_) h0
        rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact mul_le_mul_of_nonneg_right (hS_bound M) (Real.rpow_nonneg (by positivity) _)
      have hrhs_sum : Summable (fun n : ℕ => S (n + 1) * (((n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) : ℝ) : ℂ)) :=
        Summable.of_norm_bounded (summable_inv_sub_inv.mul_left _) fun n => hdom_bd hs.1 hs.2 n
      have hlhs_t := hser_shift.hasSum.tendsto_sum_nat
      have hrhs_t := htail.add hrhs_sum.hasSum.tendsto_sum_nat
      rw [zero_add] at hrhs_t
      have hcongr : (fun M => ∑ n ∈ range M, χ ((n + 1 : ℕ) : ZMod p) * (((n + 1 : ℝ) ^ (-s) : ℝ) : ℂ)) =
          (fun M => S M * (((M + 1 : ℝ) ^ (-s) : ℝ) : ℂ) +
            ∑ n ∈ range M, S (n + 1) * (((n + 1 : ℝ) ^ (-s) - (n + 2 : ℝ) ^ (-s) : ℝ) : ℂ)) := funext fun M => by
        simpa [S, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          sum_by_parts (fun n => χ (n : ZMod p)) (fun n => (((n : ℝ) ^ (-s) : ℝ) : ℂ)) M
      rw [hcongr] at hlhs_t; exact tendsto_nhds_unique hrhs_t hlhs_t
    exact tendsto_nhds_unique hcont hlim
  -- Step B: `∑' n, χ (n + 1) * r^(n+1) / (n+1) → L` as `r → 1⁻`.
  have hpow_lim : Tendsto (fun r : ℝ => ∑' n : ℕ, χ ((n + 1 : ℕ) : ZMod p) * (r : ℂ) ^ (n + 1) / (n + 1 : ℂ))
      (𝓝[<] 1) (𝓝 L) := by
    let f1 (r : ℝ) : ℂ := ∑' n : ℕ, S (n + 1) * ((r : ℂ) ^ (n + 1) * (1 / (n + 1 : ℂ) - 1 / (n + 2 : ℂ)))
    let f2 (r : ℝ) : ℂ := ((1 - r : ℝ) : ℂ) * ∑' n : ℕ, S (n + 1) * ((r : ℂ) ^ (n + 1) / (n + 2 : ℂ))
    have hdiff_nonneg (n : ℕ) : 0 ≤ (1 : ℝ) / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
    have hf1_bd {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (n : ℕ) :
        ‖S (n + 1) * ((r : ℂ) ^ (n + 1) * (1 / (n + 1 : ℂ) - 1 / (n + 2 : ℂ)))‖ ≤
          (p : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by
      rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le,
        show (1 : ℂ) / (n + 1 : ℂ) - 1 / (n + 2 : ℂ) = ((1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ) : ℝ) : ℂ) by
          push_cast; rfl, norm_real, Real.norm_of_nonneg (hdiff_nonneg n)]
      calc ‖S (n + 1)‖ * (r ^ (n + 1) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)))
          ≤ (p : ℝ) * (1 * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ))) :=
            mul_le_mul (hS_bound _) (mul_le_mul_of_nonneg_right (pow_le_one₀ hr.1.le hr.2.le) (hdiff_nonneg n))
              (mul_nonneg (pow_nonneg hr.1.le _) (hdiff_nonneg n)) hp_pos.le
        _ = (p : ℝ) * (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) := by rw [one_mul]
    have hf1 : Tendsto f1 (𝓝[<] 1) (𝓝 L) := by
      refine tendsto_tsum_of_dominated_convergence (summable_inv_sub_inv.mul_left (p : ℝ)) (fun n => ?_) ?_
      · have hr : Tendsto (fun r : ℝ => ((r : ℂ) ^ (n + 1))) (𝓝[<] 1) (𝓝 1) := by
          simpa using ((continuous_ofReal.tendsto 1).pow (n + 1)).mono_left nhdsWithin_le_nhds
        simpa using (hr.mul_const (1 / (n + 1 : ℂ) - 1 / (n + 2 : ℂ))).const_mul (S (n + 1))
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr n using hf1_bd hr n
    have hf2 : Tendsto f2 (𝓝[<] 1) (𝓝 0) := by
      have hcont : Tendsto (fun r : ℝ => (p : ℝ) * (-(1 - r) * Real.log (1 - r))) (𝓝[<] 1) (𝓝 0) := by
        have h1 := (Real.continuous_mul_log.comp (continuous_const (y := (1 : ℝ)).sub continuous_id)).tendsto 1
        simp only [Function.comp_apply, Pi.sub_apply, id_eq, sub_self, zero_mul] at h1
        have h2 := (h1.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))).neg.const_mul (p : ℝ)
        rw [neg_zero, mul_zero] at h2
        exact h2.congr fun r => by simp only [Function.comp_apply, Pi.sub_apply, id_eq]; ring
      refine squeeze_zero_norm' ?_ hcont
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      dsimp only [f2]
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [hr.2])]
      have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := r) (by rw [abs_of_pos hr.1]; exact hr.2)
      have hbound_n (n : ℕ) : ‖S (n + 1) * ((r : ℂ) ^ (n + 1) / (n + 2 : ℂ))‖ ≤
          (p : ℝ) * (r ^ (n + 1) / (n + 1 : ℝ)) := by
        rw [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le, hnorm_add_two]
        exact mul_le_mul (hS_bound _) (div_le_div_of_nonneg_left (pow_nonneg hr.1.le _) (by positivity) (by linarith))
          (div_nonneg (pow_nonneg hr.1.le _) (by positivity)) hp_pos.le
      have hsum_norm : Summable (fun n : ℕ => ‖S (n + 1) * ((r : ℂ) ^ (n + 1) / (n + 2 : ℂ))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_n (hlog.summable.mul_left _)
      have htsum_le : ‖∑' n : ℕ, S (n + 1) * ((r : ℂ) ^ (n + 1) / (n + 2 : ℂ))‖ ≤ (p : ℝ) * (-Real.log (1 - r)) :=
        (norm_tsum_le_tsum_norm hsum_norm).trans
          ((Summable.tsum_le_tsum hbound_n hsum_norm (hlog.summable.mul_left _)).trans
            (by rw [tsum_mul_left, hlog.tsum_eq]))
      calc (1 - r) * ‖∑' n : ℕ, S (n + 1) * ((r : ℂ) ^ (n + 1) / (n + 2 : ℂ))‖
          ≤ (1 - r) * ((p : ℝ) * (-Real.log (1 - r))) := mul_le_mul_of_nonneg_left htsum_le (by linarith [hr.2])
        _ = (p : ℝ) * (-(1 - r) * Real.log (1 - r)) := by ring
    have hsum_lim := hf1.add hf2
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    have hgeom : Summable (fun n : ℕ => r ^ (n + 1)) :=
      (summable_geometric_of_lt_one hr.1.le hr.2).comp_injective Nat.succ_injective
    have hlhs_sum : Summable (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod p) * (r : ℂ) ^ (n + 1) / (n + 1 : ℂ)) :=
      Summable.of_norm_bounded hgeom fun n => by
        rw [norm_div, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le, hnorm_add_one]
        have hpos_r : 0 ≤ r ^ (n + 1) := pow_nonneg hr.1.le _
        calc ‖χ ((n + 1 : ℕ) : ZMod p)‖ * r ^ (n + 1) / (n + 1 : ℝ)
            ≤ 1 * r ^ (n + 1) / 1 := div_le_div₀ (mul_nonneg zero_le_one hpos_r)
              (mul_le_mul_of_nonneg_right (chi_norm_le_one χ _) hpos_r) zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
          _ = r ^ (n + 1) := by ring
    have hf1_sum : Summable (fun n : ℕ => S (n + 1) * ((r : ℂ) ^ (n + 1) * (1 / (n + 1 : ℂ) - 1 / (n + 2 : ℂ)))) :=
      Summable.of_norm_bounded (summable_inv_sub_inv.mul_left (p : ℝ)) (hf1_bd hr)
    have hf2_sum : Summable (fun n : ℕ => S (n + 1) * ((r : ℂ) ^ (n + 1) / (n + 2 : ℂ))) :=
      Summable.of_norm_bounded (hgeom.mul_left (p : ℝ)) fun n => by
        rw [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le, hnorm_add_two]
        have hpos_r : 0 ≤ r ^ (n + 1) := pow_nonneg hr.1.le _
        calc ‖S (n + 1)‖ * (r ^ (n + 1) / (n + 2 : ℝ))
            ≤ (p : ℝ) * (r ^ (n + 1) / 1) := mul_le_mul (hS_bound _)
              (div_le_div_of_nonneg_left hpos_r zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n]))
              (div_nonneg hpos_r (by positivity)) hp_pos.le
          _ = (p : ℝ) * r ^ (n + 1) := by rw [div_one]
    have htail : Tendsto (fun M : ℕ => S M * ((r : ℂ) ^ (M + 1) / (M + 1 : ℂ))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun M => ?_) (by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).comp (tendsto_add_atTop_nat 1)).const_mul (p : ℝ))
      rw [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hr.1.le, hnorm_add_one]
      have hpos_r : 0 ≤ r ^ (M + 1) := pow_nonneg hr.1.le _
      calc ‖S M‖ * (r ^ (M + 1) / (M + 1 : ℝ))
          ≤ (p : ℝ) * (r ^ (M + 1) / 1) := mul_le_mul (hS_bound _)
            (div_le_div_of_nonneg_left hpos_r zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) M]))
            (div_nonneg hpos_r (by positivity)) hp_pos.le
        _ = (p : ℝ) * r ^ (M + 1) := by rw [div_one]
    have hsum_comb : Summable (fun n : ℕ => S (n + 1) * ((r : ℂ) ^ (n + 1) / (n + 1 : ℂ) - (r : ℂ) ^ (n + 2) / (n + 2 : ℂ))) :=
      (hf1_sum.add (hf2_sum.mul_left ((1 - r : ℝ) : ℂ))).congr fun n => by push_cast; ring
    have ht1 := hlhs_sum.hasSum.tendsto_sum_nat
    have ht2 := htail.add hsum_comb.hasSum.tendsto_sum_nat
    rw [zero_add] at ht2
    have hcongr : (fun M => ∑ n ∈ range M, χ ((n + 1 : ℕ) : ZMod p) * (r : ℂ) ^ (n + 1) / (n + 1 : ℂ)) =
        (fun M => S M * ((r : ℂ) ^ (M + 1) / (M + 1 : ℂ)) +
          ∑ n ∈ range M, S (n + 1) * ((r : ℂ) ^ (n + 1) / (n + 1 : ℂ) - (r : ℂ) ^ (n + 2) / (n + 2 : ℂ))) := funext fun M => by
      simpa only [S, mul_div_assoc, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using
        sum_by_parts (fun n => χ (n : ZMod p)) (fun n => (r : ℂ) ^ n / (n : ℂ)) M
    rw [hcongr] at ht1
    dsimp only [f1, f2]
    rw [← tsum_mul_left, ← hf1_sum.tsum_add (hf2_sum.mul_left _)]
    exact (tsum_congr fun n => by push_cast; ring).trans (tendsto_nhds_unique ht2 ht1)
  -- Step C: Gauss sum + `-log(1 - r * e a)` identity for `r ∈ (0, 1)`.
  have he_eq (a : ℕ) : e a = Complex.exp (Complex.I * ((2 * π * (a : ℝ) / p : ℝ) : ℂ)) := by
    have := ZMod.stdAddChar_coe (N := p) (a : ℤ); simp only [Int.cast_natCast] at this
    rw [show e a = ZMod.stdAddChar (a : ZMod p) from rfl, this]; congr 1; push_cast; ring
  have hlog_lim : Tendsto (fun r : ℝ => - ∑ a ∈ Ico 1 p, star (χ a) * Complex.log (1 - (r : ℂ) * e a))
      (𝓝[<] 1) (𝓝 (-(π * Complex.I / p) * ∑ a ∈ Ico 1 p, (a : ℂ) * star (χ a))) := by
    have hcont : Tendsto (fun r : ℝ => - ∑ a ∈ Ico 1 p, star (χ a) * Complex.log (1 - (r : ℂ) * e a))
        (𝓝[<] 1) (𝓝 (- ∑ a ∈ Ico 1 p, star (χ a) * Complex.log (1 - e a))) := by
      refine (tendsto_finsetSum _ fun a ha => ?_).neg
      have hmem := mem_Ico.mp ha
      have hslit : 1 - e a ∈ slitPlane := by
        left
        rw [he_eq a, sub_re, one_re, show Complex.I * ((2 * π * (a : ℝ) / p : ℝ) : ℂ) =
            ((2 * π * (a : ℝ) / p : ℝ) : ℂ) * Complex.I by ring, exp_mul_I]
        simp only [add_re, ← ofReal_cos, ← ofReal_sin, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hsin_pos : 0 < Real.sin (π * (a : ℝ) / p) := Real.sin_pos_of_pos_of_lt_pi
          (by have : (0 : ℝ) < a := Nat.cast_pos.mpr hmem.1; positivity)
          (by have := (div_lt_one hp_pos).mpr (Nat.cast_lt (α := ℝ).mpr hmem.2)
              rw [mul_div_assoc]; nlinarith [Real.pi_pos])
        have hsc := Real.cos_two_mul' (π * (a : ℝ) / p)
        rw [show 2 * (π * (a : ℝ) / p) = 2 * π * (a : ℝ) / p by ring] at hsc
        nlinarith [Real.sin_sq_add_cos_sq (π * (a : ℝ) / p), sq_pos_of_pos hsin_pos]
      have h1 : Tendsto (fun r : ℝ => 1 - (r : ℂ) * e a) (𝓝[<] 1) (𝓝 (1 - e a)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub
          (((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).mul_const (e a))
      exact ((_root_.continuousAt_clog hslit).tendsto.comp h1).const_mul _
    have hval : - ∑ a ∈ Ico 1 p, star (χ a) * Complex.log (1 - e a) =
        -(π * Complex.I / p) * ∑ a ∈ Ico 1 p, (a : ℂ) * star (χ a) := by
      have hlog_a (a : ℕ) (ha : a ∈ Ico 1 p) :
          Complex.log (1 - e a) = (Real.log (2 * Real.sin (π * a / p)) : ℂ) +
            Complex.I * ((π * a / p - π / 2 : ℝ) : ℂ) := by
        have hmem := mem_Ico.mp ha
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr hmem.1
        rw [he_eq a, log_one_sub_exp_I (2 * π * (a : ℝ) / p) (by positivity)
          (by have := (div_lt_one hp_pos).mpr (Nat.cast_lt (α := ℝ).mpr hmem.2)
              rw [show 2 * π * (a : ℝ) / p = 2 * π * ((a : ℝ) / p) by ring]; nlinarith [Real.pi_pos]),
          show 2 * π * (a : ℝ) / p / 2 = π * a / p by ring,
          show (2 * π * (a : ℝ) / p - π) / 2 = π * a / p - π / 2 by ring]
      have hsplit : ∑ a ∈ Ico 1 p, star (χ a) * Complex.log (1 - e a) =
          (∑ a ∈ Ico 1 p, star (χ a) * (Real.log (2 * Real.sin (π * a / p)) : ℂ)) +
          (∑ a ∈ Ico 1 p, star (χ a) * (Complex.I * ((π * a / p : ℝ) : ℂ))) -
          (∑ a ∈ Ico 1 p, star (χ a) * (Complex.I * ((π / 2 : ℝ) : ℂ))) := by
        rw [sum_congr rfl fun a ha => by rw [hlog_a a ha], ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => by push_cast; ring
      have hre_zero : ∑ a ∈ Ico 1 p, star (χ a) * (Real.log (2 * Real.sin (π * a / p)) : ℂ) = 0 := by
        set T := ∑ a ∈ Ico 1 p, star (χ a) * (Real.log (2 * Real.sin (π * a / p)) : ℂ)
        have hneg : T = -T := by
          dsimp only [T]; rw [← sum_neg_distrib]
          refine sum_nbij (fun a => p - a)
            (fun a ha => by obtain ⟨h1, h2⟩ := mem_Ico.mp ha; exact mem_Ico.mpr ⟨by omega, by omega⟩)
            (fun a₁ ha₁ a₂ ha₂ h => by
              obtain ⟨_, h2⟩ := mem_Ico.mp ha₁; obtain ⟨_, h4⟩ := mem_Ico.mp ha₂; dsimp only at h; omega)
            (fun a ha => by obtain ⟨h1, h2⟩ := mem_Ico.mp ha; exact ⟨p - a, mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩)
            (fun a ha => by
              have h2 := (mem_Ico.mp ha).2
              rw [Nat.cast_sub h2.le, Nat.cast_sub h2.le, show π * ((p : ℝ) - a) / p = π - π * a / p by field_simp,
                Real.sin_pi_sub, ZMod.natCast_self, zero_sub,
                show χ (-(a : ZMod p)) = -χ a by rw [← neg_one_mul, map_mul, hodd, neg_one_mul], star_neg]; ring)
        exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * T = 0)).resolve_left two_ne_zero
      have hconst_zero : ∑ a ∈ Ico 1 p, star (χ a) * (Complex.I * ((π / 2 : ℝ) : ℂ)) = 0 := by
        rw [← sum_mul, ← star_sum, hsum_Ico_zmod (fun z => χ z) (MulChar.map_nonunit _ (not_isUnit_zero (M₀ := ZMod p))),
          χ.sum_eq_zero_of_ne_one hχ_ne1, star_zero, zero_mul]
      rw [hsplit, hre_zero, zero_add, hconst_zero, sub_zero, mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun a _ => by push_cast; ring
    rwa [hval] at hcont
  -- Step D: Match the two limits for `r ∈ (0, 1)` via Gauss sum and take norms!
  have hmatch : τ * L = -(π * Complex.I / p) * ∑ a ∈ Ico 1 p, (a : ℂ) * star (χ a) := by
    refine tendsto_nhds_unique (hpow_lim.const_mul τ) (hlog_lim.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    have hsum_all := hasSum_sum fun a (_ : a ∈ Ico 1 p) => by
      have hnorm_lt : ‖(r : ℂ) * e a‖ < 1 := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hr.1.le,
          show ‖e a‖ = 1 from Circle.norm_coe (ZMod.toCircle (a : ZMod p)), mul_one]; exact hr.2
      simpa only [mul_neg, Nat.cast_add, Nat.cast_one] using
        (Complex.hasSum_taylorSeries_neg_log' hnorm_lt).mul_left (star (χ a))
    rw [sum_neg_distrib] at hsum_all
    have hcoeff (n : ℕ) :
        (∑ a ∈ Ico 1 p, star (χ a) * (((r : ℂ) * e a) ^ (n + 1) / (n + 1 : ℂ))) =
          τ * (χ ((n + 1 : ℕ) : ZMod p) * (r : ℂ) ^ (n + 1) / (n + 1 : ℂ)) := by
      have hgs := gaussSum_mulShift_of_isPrimitive e hχi_prim ((n + 1 : ℕ) : ZMod p)
      rw [inv_inv] at hgs
      have hgs_eq : ∑ a ∈ Ico 1 p, star (χ a) * (e a) ^ (n + 1) = χ ((n + 1 : ℕ) : ZMod p) * τ := by
        rw [← hgs, gaussSum, ← hsum_Ico_zmod (fun z => χ⁻¹ z * e.mulShift ((n + 1 : ℕ) : ZMod p) z)
          (by rw [MulChar.map_nonunit _ (not_isUnit_zero (M₀ := ZMod p)), zero_mul])]
        exact sum_congr rfl fun a _ => by
          rw [AddChar.mulShift_apply, ← chi_inv_eq_star, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      calc ∑ a ∈ Ico 1 p, star (χ a) * (((r : ℂ) * e a) ^ (n + 1) / (n + 1 : ℂ))
          = (∑ a ∈ Ico 1 p, star (χ a) * (e a) ^ (n + 1)) * ((r : ℂ) ^ (n + 1) / (n + 1 : ℂ)) := by
            rw [sum_mul]; exact sum_congr rfl fun a _ => by rw [mul_pow]; ring
        _ = τ * (χ ((n + 1 : ℕ) : ZMod p) * (r : ℂ) ^ (n + 1) / (n + 1 : ℂ)) := by rw [hgs_eq]; ring
    simp_rw [hcoeff] at hsum_all
    rw [← hsum_all.tsum_eq, tsum_mul_left]
  rw [hL_eq]
  have hnorm_eq := congrArg norm hmatch
  rw [norm_mul, hτ_norm, norm_mul, norm_neg, norm_div, norm_mul, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, Complex.norm_natCast] at hnorm_eq
  rw [← mul_right_inj' (Real.sqrt_pos.mpr hp_pos).ne', hnorm_eq]; field_simp

end OMA_Kummer.LValOdd

end


/-! ### Final Assembly: Kummer criterion for `h⁻(ℚ(ζ_p))` -/

section
open Finset NumberField OMA_Kummer OMA_Kummer.EulerProd OMA_Kummer.LValOdd
open scoped Real

theorem OMA_Kummer.hminus_dvd_iff_bernoulli
    (p : ℕ) [hp : Fact p.Prime] :
    let hPlus := NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ))
    p ∣ NumberField.classNumber (CyclotomicField p ℚ) / hPlus ↔
      ∃ k ∈ Finset.Icc 2 (p - 3), Even k ∧ (p : ℤ) ∣ (bernoulli' k).num := by
  intro hPlus
  by_cases hp2 : p = 2
  · subst hp2
    have hfinK : Module.finrank ℚ (Kp 2) = 1 := by
      have : IsCyclotomicExtension {2} ℚ (Kp 2) := CyclotomicField.isCyclotomicExtension 2 ℚ
      rw [IsCyclotomicExtension.Rat.finrank 2 (Kp 2)]; decide
    have hfinP : Module.finrank ℚ (Kplus 2) = 1 := by
      have hmul := Module.finrank_mul_finrank ℚ (Kplus 2) (Kp 2)
      rw [hfinK] at hmul; exact Nat.eq_one_of_mul_eq_one_right hmul
    rw [classNumber_eq_one_of_finrank_one _ hfinK,
      show hPlus = 1 from classNumber_eq_one_of_finrank_one _ hfinP]
    exact ⟨fun h => by norm_num at h, fun ⟨_, hk, _⟩ => by simp at hk⟩
  · have : NeZero p := ⟨hp.out.ne_zero⟩
    set m := (p - 1) / 2
    set hMinus := classNumber (Kp p) / classNumber (Kplus p)
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    have hm_pos : 1 ≤ m := by obtain ⟨t, ht⟩ := hodd; have := hp.out.two_le; omega
    have h2m : 2 * m = p - 1 := by obtain ⟨t, ht⟩ := hodd; omega
    have hp1_pos : 0 < p - 1 := by omega
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    set ζ : ℂ := Complex.exp (2 * π * Complex.I / (p - 1 : ℕ))
    have hζ : IsPrimitiveRoot ζ (p - 1) := Complex.isPrimitiveRoot_exp (p - 1) hp1_pos.ne'
    have hζ_inv : IsPrimitiveRoot ζ⁻¹ (p - 1) := hζ.inv
    have hstar_inv : star (ζ⁻¹) = ζ := by
      have h2 : star ζ * ζ = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          hζ.norm'_eq_one hp1_pos.ne']; norm_num
      have hsz : star ζ = ζ⁻¹ := mul_right_cancel₀ (hζ.ne_zero hp1_pos.ne')
        (by rw [h2, inv_mul_cancel₀ (hζ.ne_zero hp1_pos.ne')])
      rw [← hsz, star_star]
    obtain ⟨φ, hφ_pow, hφ_inj, hφ_surj⟩ := exists_dirichletChar_param p g hg ζ⁻¹ hζ_inv
    let ind (a : ℕ) : ℕ :=
      if ha : a ∈ Ico 1 p then
        (exists_pow_eq_of_cyclic_generator g hg (Units.mk0 (a : ZMod p) (fun h0 =>
          Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
            ((ZMod.natCast_eq_zero_iff _ _).mp h0)))).choose
      else 0
    have hind : ∀ a (ha : a ∈ Ico 1 p), g ^ ind a = Units.mk0 (a : ZMod p) (fun h0 =>
        Nat.not_dvd_of_pos_of_lt (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
          ((ZMod.natCast_eq_zero_iff _ _).mp h0)) := fun a ha => by
      simp only [ind, dif_pos ha]; exact (exists_pow_eq_of_cyclic_generator g hg _).choose_spec.2
    have hgm : g ^ m = -1 := by
      have hsq : (g ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm m 2, h2m, ← hord_g, pow_orderOf_eq_one]
      have hne : g ^ m ≠ 1 := fun h1 =>
        absurd (Nat.le_of_dvd (by omega) (hord_g ▸ orderOf_dvd_of_pow_eq_one h1)) (by omega)
      exact Units.ext ((sq_eq_one_iff.mp (by rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one])).resolve_left
        fun h1 => hne (Units.ext h1))
    have hζm : (ζ⁻¹) ^ m = -1 := by
      have hsq : ((ζ⁻¹) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm m 2, h2m, hζ_inv.pow_eq_one]
      have hne : (ζ⁻¹) ^ m ≠ 1 := fun h1 =>
        absurd (Nat.le_of_dvd (by omega) ((hζ_inv.pow_eq_one_iff_dvd m).mp h1)) (by omega)
      exact (sq_eq_one_iff.mp hsq).resolve_left hne
    have hφ_odd_iff (j : ℕ) : φ j (-1) = -1 ↔ Odd j := by
      have h1 : φ j (-1) = (-1 : ℂ) ^ j := by
        rw [show (-1 : ZMod p) = ((g ^ m : (ZMod p)ˣ) : ZMod p) by rw [hgm]; rfl,
          hφ_pow, mul_comm j m, pow_mul, hζm]
      rw [h1]
      rcases Nat.even_or_odd j with he | ho
      · rw [he.neg_one_pow]; exact ⟨fun h => by norm_num at h, fun ho => absurd ho (Nat.not_odd_iff_even.mpr he)⟩
      · rw [ho.neg_one_pow]; exact ⟨fun _ => ho, fun _ => rfl⟩
    set odds := (range (p - 1)).filter Odd
    set oddChars := (univ : Finset (DirichletCharacter ℂ p)).filter (fun χ => χ (-1) = -1)
    have hcard_odds : odds.card = m := by
      have hbij : odds = (range m).image (fun t => 2 * t + 1) := by
        ext j; simp only [odds, mem_filter, mem_range, mem_image]
        exact ⟨by rintro ⟨h1, t, rfl⟩; exact ⟨t, by omega, rfl⟩, by rintro ⟨t, ht, rfl⟩; exact ⟨by omega, t, rfl⟩⟩
      rw [hbij, card_image_of_injective _ (fun _ _ h => by omega), card_range]
    have hmem_map : ∀ j ∈ odds, φ j ∈ oddChars := fun j hj =>
      mem_filter.mpr ⟨mem_univ _, (hφ_odd_iff j).mpr (mem_filter.mp hj).2⟩
    have hinj_map : Set.InjOn φ odds := fun j₁ hj₁ j₂ hj₂ h =>
      hφ_inj j₁ (mem_filter.mp hj₁).1 j₂ (mem_filter.mp hj₂).1 h
    have hsurj_map : Set.SurjOn φ odds oddChars := fun χ hχ => by
      obtain ⟨j, hj, rfl⟩ := hφ_surj χ
      exact ⟨j, mem_filter.mpr ⟨hj, (hφ_odd_iff j).mp (mem_filter.mp hχ).2⟩, rfl⟩
    have hprod_bij : (∏ χ ∈ oddChars, ‖∑ a ∈ Ico 1 p, (a : ℂ) * star (χ a)‖) =
        ‖∏ j ∈ odds, ∑ a ∈ Ico 1 p, (a : ℂ) * ζ ^ (j * ind a % (p - 1))‖ := by
      rw [norm_prod]; symm
      refine prod_nbij φ hmem_map hinj_map hsurj_map fun j _ => ?_
      congr 1; refine sum_congr rfl fun a ha => ?_
      rw [show (a : ZMod p) = ((g ^ ind a : (ZMod p)ˣ) : ZMod p) by rw [hind a ha]; rfl,
        hφ_pow, star_pow, hstar_inv]
      congr 1; conv_rhs => rw [← Nat.div_add_mod (j * ind a) (p - 1)]
      rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
    have hcard_oddChars : oddChars.card = m :=
      (card_nbij φ hmem_map hinj_map hsurj_map).symm.trans hcard_odds
    have heq_norm : (2 : ℝ) ^ (m - 1) * π ^ m / ((p : ℝ) * Real.sqrt ((p : ℝ) ^ m)) * (hMinus : ℝ) =
        (π / ((p : ℝ) * Real.sqrt p)) ^ m *
          ‖∏ j ∈ odds, ∑ a ∈ Ico 1 p, (a : ℂ) * ζ ^ (j * ind a % (p - 1))‖ := by
      have h1 := congrArg norm (dedekindZeta_residue_div_eq_prod_LFunction_one p hp2)
      rw [Complex.norm_real, dedekindZeta_residue_div p hp2, Real.norm_of_nonneg (by positivity),
        norm_prod] at h1
      rw [h1, prod_congr rfl fun χ hχ => norm_LFunction_one_odd p hp2 χ (mem_filter.mp hχ).2,
        prod_mul_distrib, prod_const, hcard_oddChars, hprod_bij]
    have hnorm_prod : ‖∏ j ∈ odds, ∑ a ∈ Ico 1 p, (a : ℂ) * ζ ^ (j * ind a % (p - 1))‖ =
        ((2 ^ (m - 1) * p ^ (m - 1) * hMinus : ℕ) : ℝ) := by
      have hsqrt_eq : ∀ k : ℕ, (Real.sqrt (p : ℝ)) ^ k = Real.sqrt ((p : ℝ) ^ k) := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, ih, ← Real.sqrt_mul (by positivity), pow_succ]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hpm : (p : ℝ) ^ m = (p : ℝ) * (p : ℝ) ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      rw [div_pow, mul_pow, hsqrt_eq m] at heq_norm
      push_cast
      refine mul_left_cancel₀ (show (π ^ m / ((p : ℝ) ^ m * Real.sqrt ((p : ℝ) ^ m))) ≠ 0 by positivity) ?_
      rw [← heq_norm]
      have hpi : π ^ m ≠ 0 := pow_ne_zero m Real.pi_pos.ne'
      have hsq : Real.sqrt ((p : ℝ) ^ m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hpow_ne : (p : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ hp0
      have hpm_ne : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ hp0
      field_simp [hpi, hp0, hsq, hpow_ne, hpm_ne]; rw [hpm]; ring
    exact dvd_hMinus_iff_bernoulli_of_norm_prod p hMinus hp2 g hg ind hind ζ hζ hnorm_prod

end


namespace OMA_KummerInf

open Finset
open scoped Real

/-- From `Bernoulli.vonStaudt_clausen`: for prime `p` and `k > 0`,
`p ∣ (bernoulli (2 * k)).den ↔ (p - 1) ∣ 2 * k`, and `¬ p ^ 2 ∣ (bernoulli (2 * k)).den`. -/
lemma vonStaudt_den_props (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (p ∣ (bernoulli (2 * k)).den ↔ (p - 1) ∣ 2 * k) ∧ ¬ p ^ 2 ∣ (bernoulli (2 * k)).den := by
  let S := (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
  obtain ⟨a, ha⟩ := Bernoulli.vonStaudt_clausen k
  have hB : bernoulli (2 * k) = (a : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by
    have : (a : ℚ) = bernoulli (2 * k) + ∑ q ∈ S, (1 : ℚ) / q := ha
    linarith
  have hden_one (q : ℕ) (hq : q.Prime) : ((1 : ℚ) / q).den = q := by simp [hq.ne_zero]
  have hcop_erase : (∑ q ∈ S.erase p, (1 : ℚ) / q).den.Coprime p := by
    refine Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) (Nat.Coprime.prod_left fun q hq => ?_)
    have hne : q ≠ p := (mem_erase.mp hq).1
    have hqp : q.Prime := (mem_filter.mp (mem_erase.mp hq).2).2.1
    rw [hden_one q hqp]; exact (Nat.coprime_primes hqp hp).mpr hne
  have hiff : p ∣ (bernoulli (2 * k)).den ↔ (p - 1) ∣ 2 * k := by
    constructor
    · intro hdvd; by_contra hndvd
      have hp_nmem : p ∉ S := fun h => hndvd (mem_filter.mp h).2.2
      have hSer : S.erase p = S := erase_eq_of_notMem hp_nmem
      have hcop : (bernoulli (2 * k)).den.Coprime p := by
        rw [hB]; refine Nat.Coprime.of_dvd_left (Rat.sub_den_dvd _ _) ?_
        simpa [hSer] using hcop_erase
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop.symm dvd_rfl hdvd)
    · intro hdvd
      have hp_mem : p ∈ S := mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd (by omega) hdvd; omega), hp, hdvd⟩
      have hsplit : bernoulli (2 * k) + (1 : ℚ) / p = (a : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / q := by
        rw [hB, ← add_sum_erase _ _ hp_mem]; ring
      by_contra hndvd
      have hcop1 : (bernoulli (2 * k)).den.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
      have hcop2 : ((a : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / q).den.Coprime p := by
        refine Nat.Coprime.of_dvd_left (Rat.sub_den_dvd _ _) (by simpa using hcop_erase)
      have hcop3 : ((1 : ℚ) / p).den.Coprime p := by
        have heq : (1 : ℚ) / p = ((a : ℚ) - ∑ q ∈ S.erase p, (1 : ℚ) / q) - bernoulli (2 * k) := by linarith
        rw [heq]; exact Nat.Coprime.of_dvd_left (Rat.sub_den_dvd _ _) (hcop2.mul_left hcop1)
      rw [hden_one p hp] at hcop3
      exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop3 dvd_rfl dvd_rfl)
  refine ⟨hiff, fun hp2 => ?_⟩
  have hden_dvd_prod : (bernoulli (2 * k)).den ∣ ∏ q ∈ S, q := by
    rw [hB]
    have h1 : ((a : ℚ) - ∑ q ∈ S, (1 : ℚ) / q).den ∣ (∑ q ∈ S, (1 : ℚ) / q).den := by
      have := Rat.sub_den_dvd (a : ℚ) (∑ q ∈ S, (1 : ℚ) / q); rwa [Rat.den_intCast, one_mul] at this
    have h2 : (∑ q ∈ S, (1 : ℚ) / q).den ∣ ∏ q ∈ S, ((1 : ℚ) / q).den := Rat.den_sum_dvd_prod_den _ _
    have h3 : ∏ q ∈ S, ((1 : ℚ) / q).den = ∏ q ∈ S, q := prod_congr rfl fun q hq => hden_one q (mem_filter.mp hq).2.1
    exact h1.trans (h3 ▸ h2)
  have hprod_ndvd : ¬ p ^ 2 ∣ ∏ q ∈ S, q := by
    by_cases hp_mem : p ∈ S
    · rw [← mul_prod_erase _ _ hp_mem, sq, Nat.mul_dvd_mul_iff_left hp.pos]
      intro hdvd
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (g := id)).mp hdvd
      have hqp : q.Prime := (mem_filter.mp (mem_erase.mp hq).2).2.1
      exact (mem_erase.mp hq).1 (((Nat.dvd_prime hqp).mp hpq).resolve_left hp.ne_one).symm
    · intro hdvd
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (g := id)).mp ((dvd_pow_self p two_ne_zero).trans hdvd)
      have hqp : q.Prime := (mem_filter.mp hq).2.1
      exact hp_mem (((Nat.dvd_prime hqp).mp hpq).resolve_left hp.ne_one ▸ hq)
  exact hprod_ndvd (hp2.trans hden_dvd_prod)

/-- Elementary `p`-adic valuation check: for prime `p ≥ 5` and `d ≥ 1`, `v_p(d + 1) ≤ d - 1`,
and if `d ≥ 2` then `v_p(d + 1) ≤ d - 2`. -/
lemma padicValNat_succ_le {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ d : ℕ, (1 ≤ d → padicValNat p (d + 1) ≤ d - 1) ∧ (2 ≤ d → padicValNat p (d + 1) ≤ d - 2) := by
  have hpow : ∀ n : ℕ, 2 ≤ n → n + 1 < p ^ (n - 1) := by
    intro n hn; induction hn with
    | refl => norm_num; omega
    | @step m hm ih =>
      have hm1 : 1 ≤ p ^ (m - 1) := Nat.one_le_pow _ _ hp.out.pos
      have hm2 : 2 ≤ m := hm
      calc m + 1 + 1 ≤ p ^ (m - 1) + 1 := by omega
        _ < p ^ (m - 1) * p := by nlinarith
        _ = p ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow2 : ∀ n : ℕ, 4 ≤ n → n + 1 < p ^ (n - 2) := by
    intro n hn; induction hn with
    | refl => change 5 < p ^ 2; nlinarith
    | @step m hm ih =>
      have hm1 : 1 ≤ p ^ (m - 2) := Nat.one_le_pow _ _ hp.out.pos
      have hm4 : 4 ≤ m := hm
      calc m + 1 + 1 ≤ p ^ (m - 2) + 1 := by omega
        _ < p ^ (m - 2) * p := by nlinarith
        _ = p ^ (m - 1) := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  intro d
  constructor
  · intro hd1
    rcases eq_or_lt_of_le hd1 with rfl | hd2
    · simp [padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) : ¬ p ∣ 2)]
    · by_contra h; push Not at h
      have hdvd : p ^ d ∣ d + 1 :=
        (pow_dvd_pow p (by omega : d ≤ padicValNat p (d + 1))).trans pow_padicValNat_dvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hlt := hpow d hd2
      have : p ^ (d - 1) ≤ p ^ d := Nat.pow_le_pow_right hp.out.pos (by omega)
      omega
  · intro hd2
    by_cases hd4 : 4 ≤ d
    · by_contra h; push Not at h
      have hdvd : p ^ (d - 1) ∣ d + 1 :=
        (pow_dvd_pow p (by omega : d - 1 ≤ padicValNat p (d + 1))).trans pow_padicValNat_dvd
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hlt := hpow2 d hd4
      have : p ^ (d - 2) ≤ p ^ (d - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
      omega
    · have hcase : d = 2 ∨ d = 3 := by omega
      rcases hcase with rfl | rfl
      · simp [padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) : ¬ p ∣ 3)]
      · simp [padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) : ¬ p ∣ 4)]

/-- Faulhaber mod `p^2` for ALL even `m ≥ 2` with `¬ (p - 1) ∣ m` and prime `p ≥ 5`. -/
lemma sum_pow_mod_p_sq_any (p m : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hm2 : 2 ≤ m) (hme : Even m) :
    ((bernoulli' m).den : ZMod (p ^ 2)) * (∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) ^ m) =
      ((bernoulli' m).num : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have hm_ne1 : m ≠ 1 := by omega
  have hBeq : bernoulli m = bernoulli' m := bernoulli_eq_bernoulli'_of_ne_one hm_ne1
  have hfaul : (∑ a ∈ Ico 1 p, (a : ℚ) ^ m) - (p : ℚ) * bernoulli m =
      ∑ j ∈ range m, ((m.choose j : ℚ) * bernoulli j * (p : ℚ) ^ (m + 1 - j) / ((m + 1 - j : ℕ) : ℚ)) := by
    have hsp := sum_range_pow p m
    have h0 : ∑ a ∈ range p, (a : ℚ) ^ m = ∑ a ∈ Ico 1 p, (a : ℚ) ^ m := by
      rw [← sum_range_add_sum_Ico _ hp.out.pos, sum_range_one, Nat.cast_zero, zero_pow (by omega), zero_add]
    rw [h0, sum_range_succ, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one] at hsp
    have hm1_ne : (m + 1 : ℚ) ≠ 0 := by positivity
    have hlast : bernoulli m * ((m + 1 : ℕ) : ℚ) * (p : ℚ) / (m + 1 : ℚ) = (p : ℚ) * bernoulli m := by
      push_cast; field_simp [hm1_ne]
    have hterm (j : ℕ) (hj : j ∈ range m) :
        bernoulli j * ((m + 1).choose j : ℚ) * (p : ℚ) ^ (m + 1 - j) / (m + 1 : ℚ) =
        (m.choose j : ℚ) * bernoulli j * (p : ℚ) ^ (m + 1 - j) / ((m + 1 - j : ℕ) : ℚ) := by
      have hjlt := mem_range.mp hj
      have hch : ((m + 1).choose j : ℚ) * ((m + 1 - j : ℕ) : ℚ) = (m.choose j : ℚ) * (m + 1 : ℚ) := by
        exact_mod_cast (Nat.choose_mul_succ_eq m j).symm
      have hd_ne : ((m + 1 - j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_div_iff hm1_ne hd_ne]
      linear_combination (bernoulli j * (p : ℚ) ^ (m + 1 - j)) * hch
    rw [hlast, sum_congr rfl hterm] at hsp
    linarith
  have hterm_p2 (j : ℕ) (hj : j ∈ range m) :
      let q : ℚ := (m.choose j : ℚ) * bernoulli j * (p : ℚ) ^ (m + 1 - j) / ((m + 1 - j : ℕ) : ℚ)
      ((p ^ 2 : ℕ) : ℤ) ∣ q.num ∧ ¬ p ∣ q.den := by
    intro q
    have hjlt := mem_range.mp hj
    set d := m - j
    have hd1 : 1 ≤ d := by omega
    have hmd : m + 1 - j = d + 1 := by omega
    by_cases hBj0 : bernoulli j = 0
    · have hq0 : q = 0 := by simp [q, hBj0]
      rw [hq0]; exact ⟨dvd_zero _, by simp [hp.out.ne_one]⟩
    · have hd2_of : j ≠ 1 → 2 ≤ d := fun hj1 => by
        have hj_even : Even j := by
          by_contra hjo
          have hoddj := Nat.not_even_iff_odd.mp hjo
          have h1lt : 1 < j := by obtain ⟨t, ht⟩ := hoddj; omega
          exact hBj0 (bernoulli_eq_zero_of_odd hoddj h1lt)
        obtain ⟨a, ha⟩ := hme; obtain ⟨b, hb⟩ := hj_even; omega
      have hval_d : padicValNat p (d + 1) ≤ if j = 1 then d - 1 else d - 2 := by
        split_ifs with hj1
        · exact (padicValNat_succ_le hp5 d).1 hd1
        · exact (padicValNat_succ_le hp5 d).2 (hd2_of hj1)
      have hden_v : padicValNat p (bernoulli j).den ≤ if j = 1 then 0 else 1 := by
        split_ifs with hj1
        · subst hj1; norm_num [bernoulli_one]
          exact Or.inr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
        · by_cases hj0 : j = 0
          · subst hj0; simp [bernoulli_zero]
          · have hj_even : Even j := by
              by_contra hjo
              have hoddj := Nat.not_even_iff_odd.mp hjo
              have h1lt : 1 < j := by obtain ⟨t, ht⟩ := hoddj; omega
              exact hBj0 (bernoulli_eq_zero_of_odd hoddj h1lt)
            obtain ⟨k, hk⟩ := hj_even
            have hjk : j = 2 * k := by omega
            have hnp2 := (vonStaudt_den_props p k hp.out (by omega)).2
            rw [← hjk] at hnp2
            by_contra hlt; push Not at hlt
            exact hnp2 ((pow_dvd_pow p hlt).trans (pow_padicValNat_dvd (p := p) (n := (bernoulli j).den)))
      set v1 := padicValNat p (d + 1)
      set v2 := padicValNat p (bernoulli j).den
      have hv_sum : v1 + v2 + 2 ≤ d + 1 := by
        by_cases hj1 : j = 1
        · simp only [hj1, ↓reduceIte] at hval_d hden_v; omega
        · simp only [hj1, ↓reduceIte] at hval_d hden_v; have := hd2_of hj1; omega
      set D1 := (d + 1) / p ^ v1
      set D2 := (bernoulli j).den / p ^ v2
      have hD1_eq : p ^ v1 * D1 = d + 1 := Nat.mul_div_cancel' pow_padicValNat_dvd
      have hD2_eq : p ^ v2 * D2 = (bernoulli j).den := Nat.mul_div_cancel' pow_padicValNat_dvd
      have hD1_nd : ¬ p ∣ D1 := fun hdvd => by
        have h1 : p ^ (v1 + 1) ∣ d + 1 := by rw [pow_succ, ← hD1_eq]; exact mul_dvd_mul_left _ hdvd
        have hle := (padicValNat_dvd_iff_le (by omega : d + 1 ≠ 0)).mp h1
        omega
      have hD2_nd : ¬ p ∣ D2 := fun hdvd => by
        have h1 : p ^ (v2 + 1) ∣ (bernoulli j).den := by rw [pow_succ, ← hD2_eq]; exact mul_dvd_mul_left _ hdvd
        have hle := (padicValNat_dvd_iff_le (bernoulli j).den_pos.ne').mp h1
        omega
      have hD1_ne0 : D1 ≠ 0 := fun h => by rw [h, mul_zero] at hD1_eq; omega
      have hD2_ne0 : D2 ≠ 0 := fun h => by rw [h, mul_zero] at hD2_eq; exact (bernoulli j).den_pos.ne' hD2_eq.symm
      have hD12_pos : 0 < D1 * D2 := Nat.mul_pos (Nat.pos_of_ne_zero hD1_ne0) (Nat.pos_of_ne_zero hD2_ne0)
      have hD12_nd : ¬ p ∣ D1 * D2 := fun h => (hp.out.dvd_mul.mp h).elim hD1_nd hD2_nd
      set e := d + 1 - (v1 + v2 + 2)
      have he_eq : v1 + v2 + (e + 2) = d + 1 := by omega
      have hq_eq : q = (((p ^ 2 * (p ^ e * m.choose j) : ℕ) : ℤ) * (bernoulli j).num : ℤ) / ((D1 * D2 : ℕ) : ℚ) := by
        dsimp only [q]
        conv_lhs => rw [hmd, ← Rat.num_div_den (bernoulli j)]
        have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hD1_ne : (D1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD1_ne0
        have hD2_ne : (D2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD2_ne0
        have hd1c : ((d + 1 : ℕ) : ℚ) = (p : ℚ) ^ v1 * (D1 : ℚ) := by exact_mod_cast hD1_eq.symm
        have hd2c : ((bernoulli j).den : ℚ) = (p : ℚ) ^ v2 * (D2 : ℚ) := by exact_mod_cast hD2_eq.symm
        rw [hd1c, hd2c, ← he_eq]
        push_cast; field_simp [hp_ne, hD1_ne, hD2_ne]; ring
      have hmul_eq : q.num * ((D1 * D2 : ℕ) : ℤ) =
          (((p ^ 2 * (p ^ e * m.choose j) : ℕ) : ℤ) * (bernoulli j).num) * (q.den : ℤ) := by
        have h1 : (q.num : ℚ) / (q.den : ℚ) =
            ((((p ^ 2 * (p ^ e * m.choose j) : ℕ) : ℤ) * (bernoulli j).num : ℤ) : ℚ) / ((D1 * D2 : ℕ) : ℚ) := by
          rw [Rat.num_div_den, hq_eq]
        have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
        have hD0 : ((D1 * D2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD12_pos.ne'
        rw [div_eq_div_iff hden0 hD0] at h1; exact_mod_cast h1
      have hden_dvd : q.den ∣ D1 * D2 := by
        have hdvd_z : (q.den : ℤ) ∣ q.num * ((D1 * D2 : ℕ) : ℤ) :=
          ⟨((p ^ 2 * (p ^ e * m.choose j) : ℕ) : ℤ) * (bernoulli j).num, by linarith⟩
        have hdvd_n : q.den ∣ q.num.natAbs * (D1 * D2) := by
          have := Int.natCast_dvd.mp hdvd_z; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_n
      have hq_den_nd : ¬ p ∣ q.den := fun h => hD12_nd (h.trans hden_dvd)
      have hq_num_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ q.num := by
        have hdvd_z : ((p ^ 2 : ℕ) : ℤ) ∣ q.num * ((D1 * D2 : ℕ) : ℤ) := by
          rw [hmul_eq]; exact ⟨((p ^ e * m.choose j : ℕ) : ℤ) * (bernoulli j).num * (q.den : ℤ), by push_cast; ring⟩
        have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) ((D1 * D2 : ℕ) : ℤ) :=
          ((hp.out.coprime_iff_not_dvd.mpr hD12_nd).pow_left 2).isCoprime
        exact hcop.dvd_of_dvd_mul_right hdvd_z
      exact ⟨hq_num_dvd, hq_den_nd⟩
  set R : ℚ := ∑ j ∈ range m, ((m.choose j : ℚ) * bernoulli j * (p : ℚ) ^ (m + 1 - j) / ((m + 1 - j : ℕ) : ℚ))
  have hR_p2 : ((p ^ 2 : ℕ) : ℤ) ∣ R.num ∧ ¬ p ∣ R.den := by
    suffices ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ range m) →
        let T := ∑ j ∈ s, ((m.choose j : ℚ) * bernoulli j * (p : ℚ) ^ (m + 1 - j) / ((m + 1 - j : ℕ) : ℚ))
        ((p ^ 2 : ℕ) : ℤ) ∣ T.num ∧ ¬ p ∣ T.den from this (range m) (fun _ h => h)
    intro s; induction s using Finset.induction_on with
    | empty => intro _; exact ⟨by simp, by simp [hp.out.ne_one]⟩
    | @insert a s ha ih =>
      intro hs
      obtain ⟨h1n, h1d⟩ := hterm_p2 a (hs a (mem_insert_self a s))
      obtain ⟨h2n, h2d⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj))
      set q1 : ℚ := (m.choose a : ℚ) * bernoulli a * (p : ℚ) ^ (m + 1 - a) / ((m + 1 - a : ℕ) : ℚ)
      set q2 : ℚ := ∑ j ∈ s, ((m.choose j : ℚ) * bernoulli j * (p : ℚ) ^ (m + 1 - j) / ((m + 1 - j : ℕ) : ℚ))
      have hsum : (∑ j ∈ insert a s, ((m.choose j : ℚ) * bernoulli j * (p : ℚ) ^ (m + 1 - j) / ((m + 1 - j : ℕ) : ℚ))) = q1 + q2 :=
        sum_insert ha
      dsimp only; rw [hsum]
      have hden_nd : ¬ p ∣ (q1 + q2).den := fun hd =>
        (hp.out.dvd_mul.mp (hd.trans (Rat.add_den_dvd q1 q2))).elim h1d h2d
      have hmul : (q1 + q2).num * ((q1.den * q2.den : ℕ) : ℤ) =
          (q1.num * (q2.den : ℤ) + q2.num * (q1.den : ℤ)) * ((q1 + q2).den : ℤ) := by
        have hq : ((q1 + q2).num : ℚ) / ((q1 + q2).den : ℚ) =
            ((q1.num * (q2.den : ℤ) + q2.num * (q1.den : ℤ) : ℤ) : ℚ) / ((q1.den * q2.den : ℕ) : ℚ) := by
          conv_lhs => rw [Rat.num_div_den, ← Rat.num_div_den q1, ← Rat.num_div_den q2]
          have hd1 : (q1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q1.den_pos.ne'
          have hd2 : (q2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q2.den_pos.ne'
          push_cast; field_simp [hd1, hd2]
        have hd0 : ((q1 + q2).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q1 + q2).den_pos.ne'
        have hd12 : ((q1.den * q2.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos q1.den_pos q2.den_pos).ne'
        rw [div_eq_div_iff hd0 hd12] at hq; exact_mod_cast hq
      have hdvd_rhs : ((p ^ 2 : ℕ) : ℤ) ∣ (q1 + q2).num * ((q1.den * q2.den : ℕ) : ℤ) := by
        rw [hmul]; exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left h1n _) (dvd_mul_of_dvd_left h2n _)) _
      have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) ((q1.den * q2.den : ℕ) : ℤ) :=
        ((hp.out.coprime_iff_not_dvd.mpr fun h => (hp.out.dvd_mul.mp h).elim h1d h2d).pow_left 2).isCoprime
      exact ⟨hcop.dvd_of_dvd_mul_right hdvd_rhs, hden_nd⟩
  have hclear : ((bernoulli m).den : ℤ) * (R.den : ℤ) * (∑ a ∈ Ico 1 p, (a : ℤ) ^ m) -
      (p : ℤ) * (bernoulli m).num * (R.den : ℤ) = ((bernoulli m).den : ℤ) * R.num := by
    have hq : ((bernoulli m).den : ℚ) * (R.den : ℚ) * ((∑ a ∈ Ico 1 p, (a : ℚ) ^ m) - (p : ℚ) * bernoulli m) =
        ((bernoulli m).den : ℚ) * (R.den : ℚ) * R := congrArg _ hfaul
    rw [← Rat.num_div_den (bernoulli m), ← Rat.num_div_den R] at hq
    have hdB : ((bernoulli m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli m).den_pos.ne'
    have hdR : (R.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr R.den_pos.ne'
    have hq' : ((bernoulli m).den : ℚ) * (R.den : ℚ) * (∑ a ∈ Ico 1 p, (a : ℚ) ^ m) -
        (p : ℚ) * ((bernoulli m).num : ℚ) * (R.den : ℚ) = ((bernoulli m).den : ℚ) * (R.num : ℚ) := by
      field_simp [hdB, hdR] at hq ⊢; linarith
    exact_mod_cast hq'
  have hmod := congrArg (Int.cast (R := ZMod (p ^ 2))) hclear
  have hRnum0 : (R.num : ZMod (p ^ 2)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hR_p2.1
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_pow, hRnum0, mul_zero] at hmod
  have huR : IsUnit (R.den : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_pow_right_iff two_pos _ _).mpr
      (hp.out.coprime_iff_not_dvd.mpr hR_p2.2).symm)
  have hsub0 : (((bernoulli m).den : ZMod (p ^ 2)) * (∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) ^ m) -
      ((bernoulli m).num : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (R.den : ZMod (p ^ 2)) = 0 := by
    linear_combination hmod
  rw [← hBeq]; exact sub_eq_zero.mp (huR.mul_left_eq_zero.mp hsub0)

/-- Voronoi congruence in `ZMod p` for ANY prime `p ≥ 5` and even `m ≥ 2` with `¬ (p - 1) ∣ m`. -/
lemma voronoi_mod_p_any (p m c : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    (hm2 : 2 ≤ m) (hme : Even m) (hc : Nat.Coprime c p) :
    ((c : ZMod p) ^ m - 1) * ((bernoulli' m).num : ZMod p) =
      ((bernoulli' m).den : ZMod p) * (m : ZMod p) *
        ∑ a ∈ Ico 1 p, ((c * a / p : ℕ) : ZMod p) * (((c * a) % p : ℕ) : ZMod p) ^ (m - 1) := by
  have hbij : ∀ s : ℕ → ZMod (p ^ 2), ∑ a ∈ Ico 1 p, s ((c * a) % p) = ∑ a ∈ Ico 1 p, s a := fun s =>
    sum_nbij (fun a => (c * a) % p)
      (fun a ha => mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => by
        have ha' := mem_Ico.mp ha
        rcases hp.out.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h2 | h2
        · exact hp.out.ne_one (Nat.eq_one_of_dvd_coprimes hc h2 dvd_rfl)
        · exact Nat.not_dvd_of_pos_of_lt ha'.1 ha'.2 h2, Nat.mod_lt _ hp.out.pos⟩)
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have h1 := mem_Ico.mp ha₁; have h2 := mem_Ico.mp ha₂
        have hc0 : (c : ZMod p) ≠ 0 := fun h0 =>
          hp.out.ne_one (Nat.eq_one_of_dvd_coprimes hc ((ZMod.natCast_eq_zero_iff _ _).mp h0) dvd_rfl)
        have hae := (ZMod.natCast_eq_natCast_iff _ _ _).mp (mul_left_cancel₀ hc0
          (show (c : ZMod p) * a₁ = (c : ZMod p) * a₂ by
            rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]; exact heq))
        rwa [Nat.ModEq, Nat.mod_eq_of_lt h1.2, Nat.mod_eq_of_lt h2.2] at hae)
      (fun b hb => by
        have hb' := mem_Ico.mp hb
        have hb0 : (b : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt hb'.1 hb'.2 ((ZMod.natCast_eq_zero_iff _ _).mp h0)
        let g : (ZMod p)ˣ := ZMod.unitOfCoprime c hc
        let u : (ZMod p)ˣ := g⁻¹ * Units.mk0 (b : ZMod p) hb0
        refine ⟨u.val.val, mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 =>
          u.ne_zero (by rw [← ZMod.natCast_zmod_val u.val, h0, Nat.cast_zero]), ZMod.val_lt u.val⟩, ?_⟩
        have hmul : (c * u.val.val : ℕ) % p = b % p := by
          rw [← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
          have hg : (c : ZMod p) = (g : ZMod p) := (ZMod.coe_unitOfCoprime c hc).symm
          rw [hg]; change (g : ZMod p) * ((g⁻¹ * Units.mk0 (b : ZMod p) hb0 : (ZMod p)ˣ) : ZMod p) = (b : ZMod p)
          rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, Units.val_mk0]
        rwa [Nat.mod_eq_of_lt hb'.2] at hmul)
      (fun _ _ => rfl)
  have hEqA : ((c : ZMod (p ^ 2)) ^ m - 1) * (∑ a ∈ Ico 1 p, (a : ZMod (p ^ 2)) ^ m) =
      (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
        ∑ a ∈ Ico 1 p, ((c * a / p : ℕ) : ZMod (p ^ 2)) * (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (m - 1) := by
    have hterm (a : ℕ) : ((c * a : ℕ) : ZMod (p ^ 2)) ^ m =
        (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ m +
        (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2)) * (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (m - 1) := by
      have hsplit : ∑ i ∈ range m, ((p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2))) ^ (i + 1) *
          (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (m - (i + 1)) * (m.choose (i + 1) : ZMod (p ^ 2)) =
          ((p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2))) ^ 1 *
          (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ (m - 1) * (m.choose 1 : ZMod (p ^ 2)) := by
        rw [show m = (m - 1) + 1 by omega, sum_range_succ']
        have hzero : ∑ i ∈ range (m - 1), ((p : ZMod (p ^ 2)) * ((c * a / p : ℕ) : ZMod (p ^ 2))) ^ (i + 1 + 1) *
            (((c * a) % p : ℕ) : ZMod (p ^ 2)) ^ ((m - 1 + 1) - (i + 1 + 1)) * ((m - 1 + 1).choose (i + 1 + 1) : ZMod (p ^ 2)) = 0 :=
          sum_eq_zero fun i _ => by
            have hp0 : (p : ZMod (p ^ 2)) ^ (i + 1 + 1) = 0 := by
              rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p (by omega)
            rw [mul_pow, hp0, zero_mul, zero_mul, zero_mul]
        rw [hzero, zero_add, show m - 1 + 1 = m by omega]
      conv_lhs => rw [← Nat.div_add_mod (c * a) p]
      rw [Nat.cast_add, Nat.cast_mul, add_pow, sum_range_succ', hsplit]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        pow_one, Nat.choose_one_right]; ring
    have hsum := sum_congr (s₁ := Ico 1 p) rfl fun a _ => hterm a
    simp_rw [Nat.cast_mul, mul_pow, ← mul_sum, sum_add_distrib,
      hbij (fun a => (a : ZMod (p ^ 2)) ^ m), mul_assoc, ← mul_sum] at hsum
    linear_combination hsum
  have hmul := congrArg (((bernoulli' m).den : ZMod (p ^ 2)) * ·) hEqA
  have hfaul := sum_pow_mod_p_sq_any p m hp5 hm2 hme
  let A : ℤ := ((c : ℤ) ^ m - 1) * (bernoulli' m).num -
    ((bernoulli' m).den : ℤ) * (m : ℤ) *
      ∑ a ∈ Ico 1 p, ((c * a / p : ℕ) : ℤ) * (((c * a) % p : ℕ) : ℤ) ^ (m - 1)
  have hAp : ((A * (p : ℤ) : ℤ) : ZMod (p ^ 2)) = 0 := by
    simp only [A, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_one, Int.cast_natCast, Int.cast_sum]
    linear_combination hmul - ((c : ZMod (p ^ 2)) ^ m - 1) * hfaul
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A * p) (p ^ 2)).mp hAp
  have hdvd_p : (p : ℤ) ∣ A :=
    ⟨q, mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      (by have hsq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * p := by push_cast; ring
          linear_combination hq + q * hsq)⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mpr hdvd_p
  simp only [A, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_natCast, Int.cast_sum] at hz
  exact sub_eq_zero.mp hz

/-- Infinitely many irregular primes via `hasSum_zeta_nat` + `vonStaudt_clausen` + `voronoi_mod_p_any`. -/
theorem exists_bernoulli_prime_gt (N : ℕ) :
    ∃ (p : ℕ) (_ : p.Prime) (k : ℕ), N < p ∧ k ∈ Icc 2 (p - 3) ∧ Even k ∧ (p : ℤ) ∣ (bernoulli' k).num := by
  set M := max N 3
  have hM3 : 3 ≤ M := le_max_right N 3
  set n := 32 * M.factorial
  have hn_ge21 : 21 ≤ n := by
    have : 6 ≤ M.factorial := Nat.factorial_le hM3
    omega
  have hne : Even n := ⟨16 * M.factorial, by omega⟩
  have hn_pos : 0 < n := by omega
  set s := n / 2
  have h2s : 2 * s = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hne)
  have hs_ne : s ≠ 0 := by omega
  have hzeta_ge1 : (1 : ℝ) ≤ (-1) ^ (s + 1) * 2 ^ (2 * s - 1) * π ^ (2 * s) * (bernoulli (2 * s) : ℝ) / ((2 * s).factorial : ℝ) := by
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * s) ≤ _ :=
      le_hasSum (hasSum_zeta_nat hs_ne) 1 (fun _ _ => by positivity)
    simpa using h1
  have h7_lt_fac : ∀ t : ℕ, 20 ≤ t → 7 ^ (t + 1) < t.factorial := by
    intro t ht; induction ht with
    | refl => norm_num [Nat.factorial]
    | @step m hm ih =>
      rw [Nat.factorial_succ, pow_succ]
      have hm20 : 20 ≤ m := hm
      have : 7 ≤ m + 1 := by omega
      nlinarith
  have habs_B : (1 : ℝ) < |((bernoulli n / (n : ℚ) : ℚ) : ℝ)| := by
    have hbound : ((2 * s).factorial : ℝ) ≤ 2 ^ (2 * s - 1) * π ^ (2 * s) * |(bernoulli (2 * s) : ℝ)| := by
      have h1 := le_trans hzeta_ge1 (le_abs_self _)
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * s - 1)),
        abs_of_pos (by positivity : (0 : ℝ) < π ^ (2 * s)),
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * s).factorial : ℝ))] at h1
      simpa using (le_div_iff₀ (by positivity : (0 : ℝ) < ((2 * s).factorial : ℝ))).mp h1
    rw [h2s] at hbound
    have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
      push_cast; rw [Nat.cast_sub hn_pos, Nat.cast_one]; ring
    have h2pi_lt : 2 * π < 7 := by linarith [Real.pi_lt_d2]
    have hpi_bound : (2 : ℝ) ^ (n - 1) * π ^ n < ((n - 1).factorial : ℝ) := by
      have h1 : (2 : ℝ) ^ (n - 1) * π ^ n ≤ (2 * π) ^ n := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      have h2 : (2 * π) ^ n < (7 : ℝ) ^ n := pow_lt_pow_left₀ h2pi_lt (by positivity) hn_pos.ne'
      have h3 : (7 : ℝ) ^ n < ((n - 1).factorial : ℝ) := by
        have := h7_lt_fac (n - 1) (by omega)
        rw [Nat.sub_add_cancel hn_pos] at this
        exact_mod_cast this
      linarith
    rw [Rat.cast_div, Rat.cast_natCast, abs_div, abs_of_pos (show (0 : ℝ) < n by positivity),
      one_lt_div (show (0 : ℝ) < n by positivity)]
    by_contra hle; push Not at hle
    have h1 : (2 : ℝ) ^ (n - 1) * π ^ n * |(bernoulli n : ℝ)| ≤ ((n - 1).factorial : ℝ) * (n : ℝ) := by
      have := mul_le_mul hpi_bound.le hle (abs_nonneg _) (by positivity)
      linarith
    have hpos_B : 0 < |(bernoulli n : ℝ)| := by
      by_contra h0; push Not at h0
      have h0' : |(bernoulli n : ℝ)| = 0 := le_antisymm h0 (abs_nonneg _)
      rw [h0', mul_zero] at hbound
      have : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
      linarith
    have h2 : (2 : ℝ) ^ (n - 1) * π ^ n * |(bernoulli n : ℝ)| < ((n - 1).factorial : ℝ) * |(bernoulli n : ℝ)| :=
      mul_lt_mul_of_pos_right hpi_bound hpos_B
    have h3 : ((n - 1).factorial : ℝ) * |(bernoulli n : ℝ)| ≤ ((n - 1).factorial : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  set q : ℚ := bernoulli n / (n : ℚ)
  have hq_gt1 : (1 : ℚ) < |q| := by exact_mod_cast habs_B
  have hden_lt : q.den < q.num.natAbs := by
    have h1 : (q.den : ℚ) < |q.num| := by
      have := hq_gt1
      rw [← Rat.num_div_den q, abs_div, abs_of_pos (show (0 : ℚ) < q.den by positivity),
        one_lt_div (show (0 : ℚ) < q.den by positivity)] at this
      exact_mod_cast this
    have h2 : (q.den : ℤ) < |q.num| := by exact_mod_cast h1
    rw [← Int.natCast_natAbs] at h2; exact_mod_cast h2
  obtain ⟨p, hp, hpdvd_nat⟩ := Nat.exists_prime_and_dvd (show q.num.natAbs ≠ 1 by have := q.den_pos; omega)
  have hpdvd_q : (p : ℤ) ∣ q.num := (Int.natCast_dvd (m := p) (n := q.num)).mpr hpdvd_nat
  have : Fact p.Prime := ⟨hp⟩
  have hq_mul : q.num * ((bernoulli n).den * n : ℕ) = (bernoulli n).num * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = ((bernoulli n).num : ℚ) / (((bernoulli n).den * n : ℕ) : ℚ) := by
      rw [Rat.num_div_den]; dsimp only [q]
      conv_lhs => rw [← Rat.num_div_den (bernoulli n)]
      rw [div_div]; push_cast; rfl
    have h2 := (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_pos.ne')
      (Nat.cast_ne_zero.mpr (Nat.mul_pos (bernoulli n).den_pos hn_pos).ne')).mp h1
    exact_mod_cast h2
  have hp_ndvd_qden : ¬ p ∣ q.den := fun hd =>
    hp.ne_one (Nat.eq_one_of_dvd_coprimes q.reduced.symm hd hpdvd_nat)
  have hp_dvd_Bnum : (p : ℤ) ∣ (bernoulli n).num := by
    have h1 : (p : ℤ) ∣ (bernoulli n).num * (q.den : ℤ) := by rw [← hq_mul]; exact dvd_mul_of_dvd_left hpdvd_q _
    exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_qden).isCoprime.dvd_of_dvd_mul_right h1
  have hp_ndvd_Bden : ¬ p ∣ (bernoulli n).den := fun hd =>
    hp.ne_one (Nat.eq_one_of_dvd_coprimes (bernoulli n).reduced.symm hd ((Int.natCast_dvd (m := p)).mp hp_dvd_Bnum))
  have hndvd_sub : ¬ (p - 1) ∣ n := by
    rw [← h2s] at hp_ndvd_Bden ⊢
    exact (vonStaudt_den_props p s hp (by omega)).1.not.mp hp_ndvd_Bden
  have hM_lt : M < p - 1 := by
    by_contra hle; push Not at hle
    exact hndvd_sub ((Nat.dvd_factorial (Nat.sub_pos_of_lt hp.one_lt) hle).trans (dvd_mul_left _ _))
  have hp5 : 5 ≤ p := by omega
  have hN_lt : N < p := by omega
  have hp_ndvd_n : ¬ p ∣ n := by
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 5 from h1))) (by omega)
    · exact absurd (hp.dvd_factorial.mp h2) (by omega)
  set k := n % (p - 1)
  have hp1_even : Even (p - 1) := by obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega); exact ⟨t, by omega⟩
  have hk_ne0 : k ≠ 0 := fun h0 => hndvd_sub (Nat.dvd_of_mod_eq_zero h0)
  have hk_even : Even k := Even.mod_even hne hp1_even
  have hk_lt : k < p - 1 := Nat.mod_lt n (by omega)
  have hk_Icc : k ∈ Icc 2 (p - 3) := mem_Icc.mpr ⟨by obtain ⟨t, ht⟩ := hk_even; omega, by
    obtain ⟨t, ht⟩ := hk_even; obtain ⟨u, hu⟩ := hp1_even; omega⟩
  have hndvd_k : ¬ (p - 1) ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) hk_lt
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set c := g.val.val
  have hc_cop : Nat.Coprime c p := (ZMod.isUnit_iff_coprime _ _).mp ⟨g, by simp [c]⟩
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hVn := voronoi_mod_p_any p n c hp5 (by omega) hne hc_cop
  have hVk := voronoi_mod_p_any p k c hp5 (mem_Icc.mp hk_Icc).1 hk_even hc_cop
  have hBn0 : ((bernoulli' n).num : ZMod p) = 0 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hp_dvd_Bnum
  rw [hBn0, mul_zero] at hVn
  have hBnden_ne : ((bernoulli' n).den : ZMod p) ≠ 0 := by
    rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]; exact (ZMod.natCast_eq_zero_iff _ _).not.mpr hp_ndvd_Bden
  have hn_ne : (n : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr hp_ndvd_n
  have hsum_n0 : ∑ a ∈ Ico 1 p, ((c * a / p : ℕ) : ZMod p) * (((c * a) % p : ℕ) : ZMod p) ^ (n - 1) = 0 :=
    (mul_eq_zero.mp hVn.symm).resolve_left (mul_ne_zero hBnden_ne hn_ne)
  have hsum_eq : ∑ a ∈ Ico 1 p, ((c * a / p : ℕ) : ZMod p) * (((c * a) % p : ℕ) : ZMod p) ^ (k - 1) =
      ∑ a ∈ Ico 1 p, ((c * a / p : ℕ) : ZMod p) * (((c * a) % p : ℕ) : ZMod p) ^ (n - 1) := by
    refine sum_congr rfl fun a ha => ?_
    congr 1
    have hra0 : (((c * a) % p : ℕ) : ZMod p) ≠ 0 := fun h0 => by
      have ha' := mem_Ico.mp ha
      have h1 : p ∣ c * a % p := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have h2 : p ∣ c * a := (Nat.dvd_mod_iff dvd_rfl).mp h1
      rcases hp.dvd_mul.mp h2 with h3 | h4
      · exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc_cop h3 dvd_rfl)
      · exact Nat.not_dvd_of_pos_of_lt ha'.1 ha'.2 h4
    have hdiv_eq : n - 1 = (p - 1) * (n / (p - 1)) + (k - 1) := by
      have h1 := Nat.div_add_mod n (p - 1); dsimp only [k]; omega
    rw [hdiv_eq, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hra0, one_pow, one_mul]
  rw [hsum_eq, hsum_n0, mul_zero] at hVk
  have hck_ne : (c : ZMod p) ^ k - 1 ≠ 0 := sub_ne_zero.mpr fun h1 => by
    have hdvd : p - 1 ∣ k := hord_g ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [c] using h1))
    exact hndvd_k hdvd
  have hBk0 : ((bernoulli' k).num : ZMod p) = 0 := (mul_eq_zero.mp hVk).resolve_left hck_ne
  exact ⟨p, hp, k, hN_lt, hk_Icc, hk_even, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hBk0⟩

end OMA_KummerInf

theorem OMA.solution : type_of% @RegularPrimes.infinitude_of_irregularprimes := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp, k, hgt, hk, hev, hdvd⟩ := OMA_KummerInf.exists_bernoulli_prime_gt N
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨p, ⟨hp, fun hreg => ?_⟩, hgt⟩
  have hnot : ¬ p ∣ NumberField.classNumber (CyclotomicField p ℚ) :=
    hp.coprime_iff_not_dvd.mp hreg
  have hp2 : p ≠ 2 := by
    intro h2; subst h2; rw [Finset.mem_Icc] at hk; omega
  have hmin : p ∣ NumberField.classNumber (CyclotomicField p ℚ) /
      NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) :=
    (OMA_Kummer.hminus_dvd_iff_bernoulli p).mpr ⟨k, hk, hev, hdvd⟩
  exact hnot (dvd_trans hmin (Nat.div_dvd_of_dvd (OMA_Kummer.classNumber_Kplus_dvd p hp2)))

import OMAStatements.S_mo_151545

/-
Crux. For every pair of commutative Noetherian rings A and B, every
A-algebra structure on B for which B is flat over A, every maximal
ideal q of A, and every ideal J of B, suppose that B is local and
qB is proper. If J ∩ qB = (qB)J, then B/J is flat over A.
-/

namespace OMA.Mo151545

open Function LinearMap
open scoped TensorProduct

universe u v w

private theorem tensor_quotient_injective_iff
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (J : Ideal B) (a : Ideal A) :
    Injective ((J.subtype.restrictScalars A).lTensor (A ⧸ a)) ↔
      J ⊓ a.map (algebraMap A B) ≤ a.map (algebraMap A B) * J := by
  have hB := Submodule.restrictScalars_map_smul_eq a (⊤ : Submodule B B)
  have hJ := Submodule.restrictScalars_map_smul_eq a (J : Submodule B B)
  rw [show (⊤ : Submodule B B) = (⊤ : Ideal B) from rfl, smul_eq_mul, Ideal.mul_top,
    Submodule.restrictScalars_top] at hB
  change ((a.map (algebraMap A B) * J : Ideal B) : Submodule B B).restrictScalars A =
    a • J.restrictScalars A at hJ
  rw [injective_iff_map_eq_zero]
  have hzero (x : J) :
      (1 : A ⧸ a) ⊗ₜ[A] x = 0 ↔ (x : B) ∈ a.map (algebraMap A B) * J := by
    rw [← (TensorProduct.quotTensorEquivQuotSMul J a).map_eq_zero_iff,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]
    change (x : J.restrictScalars A) ∈ a • (⊤ : Submodule A (J.restrictScalars A)) ↔ _
    refine (Submodule.mem_smul_top_iff a (J.restrictScalars A) (x : J.restrictScalars A)).trans ?_
    rw [← hJ]
    rfl
  have hzeroB (x : B) :
      (1 : A ⧸ a) ⊗ₜ[A] x = 0 ↔ x ∈ a.map (algebraMap A B) := by
    rw [← (TensorProduct.quotTensorEquivQuotSMul B a).map_eq_zero_iff,
      TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero, ← hB]
    rfl
  constructor
  · intro h x hx
    apply (hzero ⟨x, hx.1⟩).mp
    apply h
    simpa using (hzeroB x).mpr hx.2
  · intro h z hz
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective A J (A ⧸ a) Ideal.Quotient.mk_surjective z
    apply (hzero x).mpr
    exact h ⟨x.property, (hzeroB x).mp (by simpa using hz)⟩

private theorem tensor_injective_on_extension
    {A : Type u} [CommRing A] {L : Type v} {P : Type w}
    [AddCommGroup L] [Module A L] [AddCommGroup P] [Module A P] [Module.Flat A P]
    (f : L →ₗ[A] P) {N : Type*} [AddCommGroup N] [Module A N] (U : Submodule A N)
    (hU : Injective (f.lTensor U)) (hQ : Injective (f.lTensor (N ⧸ U))) :
    Injective (f.lTensor N) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hn : U.mkQ.rTensor L x = 0 := by
    apply hQ
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hx, map_zero]
  obtain ⟨y, rfl⟩ := show x ∈ LinearMap.range (U.subtype.rTensor L) by
    rw [← rTensor_mkQ, LinearMap.mem_ker]
    exact hn
  have hy : f.lTensor U y = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap U.subtype Subtype.val_injective
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hx]
  rw [(injective_iff_map_eq_zero _).mp hU _ hy, map_zero]

private theorem tensor_injective_of_torsion
    {A : Type u} [CommRing A] {L : Type v} {P : Type w}
    [AddCommGroup L] [Module A L] [AddCommGroup P] [Module A P]
    (f : L →ₗ[A] P) (q : Ideal A) [q.IsMaximal]
    (hf : Injective (f.lTensor (A ⧸ q))) {N : Type u} [AddCommGroup N] [Module A N]
    (hN : q ≤ Module.annihilator A N) : Injective (f.lTensor N) := by
  letI : Field (A ⧸ q) := Ideal.Quotient.field q
  have htor : Module.IsTorsionBySet A N (q : Set A) :=
    fun x r => Module.mem_annihilator.mp (hN r.2) x
  letI := htor.module
  letI : IsScalarTower A (A ⧸ q) N := htor.isScalarTower
  let eL := TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ q) (A ⧸ q) N L
  let eP := TensorProduct.AlgebraTensorModule.cancelBaseChange A (A ⧸ q) (A ⧸ q) N P
  have hh (z : N ⊗[A ⧸ q] ((A ⧸ q) ⊗[A] L)) :
      (f.lTensor N) (eL z) = eP (((f.baseChange (A ⧸ q)).lTensor N) z) := by
    have h := TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      (R := A) (A := A ⧸ q) (B := A ⧸ q) (M := N) f
    exact DFunLike.congr_fun h z
  have hflat : Injective ((f.baseChange (A ⧸ q)).lTensor N) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hf
  intro x y hxy
  apply eL.symm.injective
  apply hflat
  apply eP.injective
  rw [← hh, ← hh, eL.apply_symm_apply, eL.apply_symm_apply]
  exact hxy

private theorem tensor_injective_of_pow_torsion
    {A : Type u} [CommRing A] {L : Type v} {P : Type w}
    [AddCommGroup L] [Module A L] [AddCommGroup P] [Module A P] [Module.Flat A P]
    (f : L →ₗ[A] P) (q : Ideal A) [q.IsMaximal]
    (hf : Injective (f.lTensor (A ⧸ q))) (n : ℕ) :
    ∀ (N : Type u) [AddCommGroup N] [Module A N], q ^ n ≤ Module.annihilator A N →
      Injective (f.lTensor N) := by
  induction n with
  | zero =>
    intro N _ _ hN
    rw [pow_zero, Ideal.one_eq_top, top_le_iff, Module.annihilator_eq_top_iff] at hN
    letI := hN
    exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro N _ _ hN
    let U := q • (⊤ : Submodule A N)
    apply tensor_injective_on_extension f U
    · apply ih
      rw [← Submodule.annihilator, Submodule.le_annihilator_iff, smul_smul, ← pow_succ]
      exact Submodule.le_annihilator_iff.mp (by rwa [Submodule.annihilator_top])
    · apply tensor_injective_of_torsion f q hf
      intro r hr
      rw [Module.mem_annihilator]
      intro x
      obtain ⟨y, rfl⟩ := U.mkQ_surjective x
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top

private theorem flat_quotient_iff_intersections
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (J : Ideal B) :
    Module.Flat A (B ⧸ J) ↔
      ∀ a : Ideal A, J ⊓ a.map (algebraMap A B) ≤ a.map (algebraMap A B) * J := by
  let ι := J.subtype.restrictScalars A
  let π := (Ideal.Quotient.mkₐ A J).toLinearMap
  have hex : Exact ι π := by
    rw [LinearMap.exact_iff]
    ext x
    change Ideal.Quotient.mk J x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩
  have hsur : Surjective π := Ideal.Quotient.mk_surjective
  simp only [← tensor_quotient_injective_iff]
  constructor
  · intro h a
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective
      (LinearMap.exact_subtype_mkQ a) (Submodule.mkQ_surjective a) hex hsur
      (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective)
      (Module.Flat.lTensor_preserves_injective_linearMap ι Subtype.val_injective)
  · intro h
    apply Module.Flat.iff_lTensor_injective'.mpr
    intro a
    exact lTensor_injective_of_exact_of_exact_of_rTensor_injective
      hex hsur (LinearMap.exact_subtype_mkQ a) (Submodule.mkQ_surjective a)
      ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp (h a))
      (Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective)

set_option maxHeartbeats 600000 in
private theorem flat_quotient_of_intersection
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing B] [Module.Flat A B]
    (q : Ideal A) [q.IsMaximal] (J : Ideal B)
    (hq : q.map (algebraMap A B) ≠ ⊤)
    (hJ : J ⊓ q.map (algebraMap A B) ≤ q.map (algebraMap A B) * J) :
    Module.Flat A (B ⧸ J) := by
  apply (flat_quotient_iff_intersections J).mpr
  intro a x hx
  let V : Submodule B J := a.map (algebraMap A B) • ⊤
  let y : J := ⟨x, hx.1⟩
  have hsep := (q.map (algebraMap A B)).iInf_pow_smul_eq_bot_of_isLocalRing
    (M := J ⧸ V) hq
  have hz : V.mkQ y = 0 := by
    apply (Submodule.mem_bot B).mp
    rw [← hsep, Submodule.mem_iInf]
    intro n
    let b := a ⊔ q ^ n
    have hinj := tensor_injective_of_pow_torsion (J.subtype.restrictScalars A) q
      ((tensor_quotient_injective_iff J q).mpr hJ) n (A ⧸ b) (by
        intro t ht
        rw [Module.mem_annihilator]
        intro z
        have ht' : Ideal.Quotient.mk b t = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr ((show q ^ n ≤ b from le_sup_right) ht)
        change (Ideal.Quotient.mk b t) * z = 0
        rw [ht', zero_mul])
    have hx' := (tensor_quotient_injective_iff J b).mp hinj
      ⟨hx.1, Ideal.map_mono (show a ≤ b from le_sup_left) hx.2⟩
    change x ∈ (a ⊔ q ^ n).map (algebraMap A B) * J at hx'
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.sup_mul] at hx'
    obtain ⟨z, hz, t, ht, he⟩ := Submodule.mem_sup.mp hx'
    have hzJ : z ∈ J := (Ideal.mul_le_left (I := J) (J := a.map (algebraMap A B))) (by simpa only [mul_comm] using hz)
    have htJ : t ∈ J := (Ideal.mul_le_left (I := J) (J := (q.map (algebraMap A B)) ^ n)) (by simpa only [mul_comm] using ht)
    have he' : (⟨z, hzJ⟩ : J) + ⟨t, htJ⟩ = y := Subtype.ext he
    have hz' : (⟨z, hzJ⟩ : J) ∈ V := (Submodule.mem_smul_top_iff _ _ ⟨z, hzJ⟩).mpr hz
    have ht' : (⟨t, htJ⟩ : J) ∈ (q.map (algebraMap A B)) ^ n • (⊤ : Submodule B J) :=
      (Submodule.mem_smul_top_iff _ _ ⟨t, htJ⟩).mpr ht
    have hmap : (⊤ : Submodule B J).map V.mkQ = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective V)]
    rw [← he', map_add, show V.mkQ ⟨z, hzJ⟩ = 0 from Submodule.Quotient.mk_eq_zero V |>.mpr hz',
      zero_add, ← hmap, ← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem ht'
  exact (Submodule.mem_smul_top_iff _ _ y).mp (Submodule.Quotient.mk_eq_zero V |>.mp hz)

private theorem localRingHom_flat_iff_comp
    {A C : Type u} [CommRing A] [CommRing C] (φ : A →+* C) (p : Ideal C) [p.IsPrime] :
    (Localization.localRingHom (p.comap φ) p φ rfl).Flat ↔
      ((algebraMap C (Localization.AtPrime p)).comp φ).Flat := by
  let q := p.comap φ
  let L := Localization.AtPrime q
  let T := Localization.AtPrime p
  letI : Algebra L T := (Localization.localRingHom q p φ rfl).toAlgebra
  letI : Algebra A T := ((algebraMap C T).comp φ).toAlgebra
  letI : IsScalarTower A L T := .of_algebraMap_eq fun x =>
    (Localization.localRingHom_to_map q p φ rfl x).symm
  change Module.Flat L T ↔ Module.Flat A T
  exact Module.flat_iff_of_isLocalization L q.primeCompl T

private theorem stalk_flat_iff_intersection
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]
    (q : Ideal A) [q.IsMaximal] (J : Ideal B)
    (p : Ideal (B ⧸ J)) [p.IsPrime] (P : Ideal B) [P.IsPrime]
    (hP : P = p.comap (Ideal.Quotient.mk J))
    (hq : p.comap ((Ideal.Quotient.mk J).comp (algebraMap A B)) = q) :
    (Localization.localRingHom
      (p.comap ((Ideal.Quotient.mk J).comp (algebraMap A B))) p
      ((Ideal.Quotient.mk J).comp (algebraMap A B)) rfl).Flat ↔
      J.map (algebraMap B (Localization.AtPrime P)) ⊓
        (q.map (algebraMap A B)).map (algebraMap B (Localization.AtPrime P)) ≤
      (q.map (algebraMap A B)).map (algebraMap B (Localization.AtPrime P)) *
        J.map (algebraMap B (Localization.AtPrime P)) := by
  subst P
  let P := p.comap (Ideal.Quotient.mk J)
  let L := Localization.AtPrime P
  let T := Localization.AtPrime p
  let π := (Ideal.Quotient.mk J).comp (algebraMap A B)
  let ψ := Localization.localRingHom P p (Ideal.Quotient.mk J) rfl
  letI : Module.Flat B L := IsLocalization.flat L P.primeCompl
  letI : Module.Flat A L := Module.Flat.trans A B L
  have hsur : Surjective ψ :=
    RingHom.surjective_localRingHom_of_surjective _ Ideal.Quotient.mk_surjective p
  have hker : RingHom.ker ψ = J.map (algebraMap B L) := by
    have hM : Submonoid.map (Ideal.Quotient.mk J) P.primeCompl = p.primeCompl :=
      Ideal.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective p
    unfold ψ Localization.localRingHom
    apply Eq.trans (IsLocalization.ker_map (S := Localization.AtPrime P) (Localization.AtPrime p)
      (Ideal.Quotient.mk J) hM)
    exact congrArg (Ideal.map (algebraMap B L)) (Ideal.mk_ker (I := J))
  have hmap : q.map (algebraMap A L) = (q.map (algebraMap A B)).map (algebraMap B L) :=
    by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A B L]
  have hproper : q.map (algebraMap A L) ≠ ⊤ := by
    have hqP : q.map (algebraMap A B) ≤ P := by
      apply (Ideal.map_le_iff_le_comap).mpr
      exact hq.ge
    have hle := Ideal.map_mono (f := algebraMap B L) hqP
    rw [← hmap, IsLocalization.AtPrime.map_eq_maximalIdeal P L] at hle
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal L).ne_top hle
  let e := ψ.quotientKerEquivOfSurjective hsur
  have he : e.toRingHom.comp (algebraMap A (L ⧸ RingHom.ker ψ)) =
      (algebraMap (B ⧸ J) T).comp π := by
    apply RingHom.ext
    intro x
    change e (Ideal.Quotient.mk _ ((algebraMap B L) ((algebraMap A B) x))) = _
    rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
    exact Localization.localRingHom_to_map P p (Ideal.Quotient.mk J) rfl _
  change (Localization.localRingHom (p.comap π) p π rfl).Flat ↔ _
  rw [localRingHom_flat_iff_comp, ← he]
  have hflat : (e.toRingHom.comp (algebraMap A (L ⧸ RingHom.ker ψ))).Flat ↔
      Module.Flat A (L ⧸ RingHom.ker ψ) := by
    rw [← RingHom.flat_algebraMap_iff]
    constructor
    · intro h
      have ht := h.comp (RingHom.Flat.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
      have he' : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ :=
        RingHom.ext fun y => e.symm_apply_apply y
      rwa [← RingHom.comp_assoc, he', RingHom.id_comp] at ht
    · intro h
      exact h.comp (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective)
  rw [hflat]
  constructor
  · intro hf
    have h := (flat_quotient_iff_intersections (RingHom.ker ψ)).mp hf q
    rwa [hker, hmap] at h
  · intro h
    apply flat_quotient_of_intersection q _ hproper
    rwa [hker, hmap]

private theorem fiber_flat_iff_intersection
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]
    (q : Ideal A) [q.IsMaximal] (J : Ideal B) :
    let π := (Ideal.Quotient.mk J).comp (algebraMap A B)
    (∀ p : PrimeSpectrum (B ⧸ J), p.asIdeal.comap π = q →
      (Localization.localRingHom (p.asIdeal.comap π) p.asIdeal π rfl).Flat) ↔
    J ⊓ q.map (algebraMap A B) ≤ q.map (algebraMap A B) * J := by
  let π := (Ideal.Quotient.mk J).comp (algebraMap A B)
  let Q := q.map (algebraMap A B)
  change (∀ p : PrimeSpectrum (B ⧸ J), p.asIdeal.comap π = q →
    (Localization.localRingHom (p.asIdeal.comap π) p.asIdeal π rfl).Flat) ↔ J ⊓ Q ≤ Q * J
  constructor
  · intro h
    apply Ideal.le_of_localization_maximal
    intro P hP
    let L := Localization.AtPrime P
    rw [IsLocalization.map_inf P.primeCompl L, Ideal.map_mul]
    by_cases hJ : J ≤ P
    · by_cases hQ : Q ≤ P
      · let p : PrimeSpectrum (B ⧸ J) :=
          ⟨P.map (Ideal.Quotient.mk J),
            Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩
        have hp : P = p.asIdeal.comap (Ideal.Quotient.mk J) := by
          change P = (P.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J)
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker, Ideal.mk_ker, sup_eq_left.mpr hJ]
        letI : p.asIdeal.IsPrime := p.isPrime
        have hq : p.asIdeal.comap π = q := by
          symm
          apply Ideal.IsMaximal.eq_of_le (inferInstance : q.IsMaximal) Ideal.IsPrime.ne_top'
          change q ≤ p.asIdeal.comap ((Ideal.Quotient.mk J).comp (algebraMap A B))
          rw [← Ideal.comap_comap, ← hp]
          exact (Ideal.map_le_iff_le_comap).mp hQ
        exact (stalk_flat_iff_intersection q J p.asIdeal P hp hq).mp (h p hq)
      · rw [IsLocalization.AtPrime.map_eq_top_of_not_le L hQ, inf_top_eq, Ideal.top_mul]
    · rw [IsLocalization.AtPrime.map_eq_top_of_not_le L hJ, top_inf_eq, Ideal.mul_top]
  · intro h p hq
    let P := p.asIdeal.comap (Ideal.Quotient.mk J)
    let L := Localization.AtPrime P
    apply (stalk_flat_iff_intersection q J p.asIdeal P rfl hq).mpr
    have hloc := Ideal.map_mono (f := algebraMap B L) h
    rwa [IsLocalization.map_inf P.primeCompl L, Ideal.map_mul] at hloc

private theorem relations_iff_intersection
    {B : Type u} {C : Type v} [CommRing B] [CommRing C]
    (s : B →+* C) (hs : Surjective s) {ι : Type*} [Fintype ι] (f : ι → B) :
    (∀ g : ι → C, (∑ i, g i * s (f i)) = 0 →
      ∃ G : ι → B, (∑ i, G i * f i) = 0 ∧ ∀ i, s (G i) = g i) ↔
      Ideal.span (Set.range f) ⊓ RingHom.ker s ≤ RingHom.ker s * Ideal.span (Set.range f) := by
  classical
  let J := Ideal.span (Set.range f)
  let Q := RingHom.ker s
  have hsum (x : B) : x ∈ Q * J ↔
      ∃ a : ι → B, (∀ i, a i ∈ Q) ∧ (∑ i, a i * f i) = x := by
    rw [← smul_eq_mul]
    change x ∈ Q • Submodule.span B (Set.range f) ↔ _
    rw [Submodule.mem_ideal_smul_span_iff_exists_sum]
    constructor
    · rintro ⟨a, ha, hax⟩
      exact ⟨a, ha, by simpa [Finsupp.sum_fintype, smul_eq_mul] using hax⟩
    · rintro ⟨a, ha, hax⟩
      refine ⟨Finsupp.equivFunOnFinite.symm a, by simpa, ?_⟩
      simpa [Finsupp.sum_fintype, smul_eq_mul] using hax
  change _ ↔ J ⊓ Q ≤ Q * J
  constructor
  · intro h x hx
    have hxJ : x ∈ J := hx.1
    have hxQ : s x = 0 := hx.2
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hxJ
    have ha' : (∑ i, s (a i) * s (f i)) = 0 := by
      simpa only [map_sum, map_mul] using (congrArg s ha).trans hxQ
    obtain ⟨b, hb, hbs⟩ := h (fun i => s (a i)) ha'
    refine (hsum x).mpr ⟨fun i => a i - b i, ?_, ?_⟩
    · intro i
      rw [RingHom.mem_ker, map_sub, hbs i, sub_self]
    · simp only [sub_mul, Finset.sum_sub_distrib, ha, hb, sub_zero]
  · intro h g hg
    choose a ha using fun i => hs (g i)
    let x := ∑ i, a i * f i
    have hxJ : x ∈ J := Ideal.mem_span_range_iff_exists_fun.mpr ⟨a, rfl⟩
    have hxQ : x ∈ Q := by
      change s (∑ i, a i * f i) = 0
      simpa only [map_sum, map_mul, ha] using hg
    obtain ⟨b, hb, hbx⟩ := (hsum x).mp (h ⟨hxJ, hxQ⟩)
    refine ⟨fun i => a i - b i, ?_, ?_⟩
    · simp only [sub_mul, Finset.sum_sub_distrib, hbx, x, sub_self]
    · intro i
      rw [map_sub, ha i, RingHom.mem_ker.mp (hb i), sub_zero]

open OMA.S_mo_151545

private theorem ambient_flat (K : Type u) [Field K] (n m : ℕ) :
    let φ : MvPolynomial (Fin m) K →+* Ambient K n m :=
      (MvPolynomial.rename Sum.inr).toRingHom
    φ.Flat := by
  let A := MvPolynomial (Fin m) K
  let B := Ambient K n m
  let φ : A →+* B := (MvPolynomial.rename Sum.inr).toRingHom
  letI : Algebra A B := φ.toAlgebra
  let e := MvPolynomial.sumAlgEquiv K (Fin n) (Fin m)
  let e' : B ≃ₗ[A] MvPolynomial (Fin n) A :=
    { e.toAddEquiv with
      map_smul' := fun a b => by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        change e (φ a * b) = MvPolynomial.C a * e b
        rw [map_mul]
        congr 1
        exact DFunLike.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr
          (R := K) (S₁ := Fin n) (S₂ := Fin m)) a }
  change Module.Flat A B
  exact Module.Flat.of_linearEquiv e'

private theorem specialize_kernel (K : Type u) [Field K] (n m : ℕ) :
    let φ : MvPolynomial (Fin m) K →+* Ambient K n m :=
      (MvPolynomial.rename Sum.inr).toRingHom
    let ev := MvPolynomial.eval (fun _ : Fin m => (0 : K))
    (RingHom.ker ev).map φ = RingHom.ker (specializeAtOrigin K n m) := by
  let A := MvPolynomial (Fin m) K
  let B := Ambient K n m
  let C := MvPolynomial (Fin n) K
  let φ : A →+* B := (MvPolynomial.rename Sum.inr).toRingHom
  let σ : C →+* B := (MvPolynomial.rename Sum.inl).toRingHom
  let s := specializeAtOrigin K n m
  let ev := MvPolynomial.eval (fun _ : Fin m => (0 : K))
  let Q := (RingHom.ker ev).map φ
  change Q = RingHom.ker s
  have he : s.comp φ = MvPolynomial.C.comp ev := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [s, φ, ev, specializeAtOrigin]
    · intro i
      simp [s, φ, ev, specializeAtOrigin]
  apply le_antisymm
  · apply (Ideal.map_le_iff_le_comap).mpr
    intro x hx
    change (s.comp φ) x = 0
    rw [he, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  · let μ := Ideal.Quotient.mk Q
    have hμ : μ = μ.comp (σ.comp s) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        have hc : σ (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.rename_C _ _
        simp only [RingHom.comp_apply, s, specializeAtOrigin, MvPolynomial.eval₂Hom_C, hc]
      · intro i
        cases i with
        | inl i =>
          have hi : σ (MvPolynomial.X i) = MvPolynomial.X (Sum.inl i) :=
            MvPolynomial.rename_X _ _
          simp only [RingHom.comp_apply, s, specializeAtOrigin, MvPolynomial.eval₂Hom_X',
            Sum.elim_inl, hi]
        | inr i =>
          simp only [RingHom.comp_apply, s, specializeAtOrigin, MvPolynomial.eval₂Hom_X',
            Sum.elim_inr, map_zero]
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          have hi : MvPolynomial.X i ∈ RingHom.ker ev := by simp [RingHom.mem_ker, ev]
          change MvPolynomial.X (Sum.inr i) ∈ (RingHom.ker ev).map φ
          have hxi : φ (MvPolynomial.X i) = MvPolynomial.X (Sum.inr i) :=
            MvPolynomial.rename_X _ _
          rw [← hxi]
          exact Ideal.mem_map_of_mem φ hi
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change μ x = 0
    rw [DFunLike.congr_fun hμ x, RingHom.comp_apply, RingHom.comp_apply, RingHom.mem_ker.mp hx,
      map_zero, map_zero]

end OMA.Mo151545

open OMA.S_mo_151545 in
theorem OMA.solution : type_of% @OMA.S_mo_151545.main := by
  intro K _ n m r f
  let A := MvPolynomial (Fin m) K
  let B := Ambient K n m
  let φ : A →+* B := (MvPolynomial.rename Sum.inr).toRingHom
  let σ : MvPolynomial (Fin n) K →+* B := (MvPolynomial.rename Sum.inl).toRingHom
  let ev := MvPolynomial.eval (fun _ : Fin m => (0 : K))
  let q := RingHom.ker ev
  let s := specializeAtOrigin K n m
  let J := Ideal.span (Set.range f)
  letI : Algebra A B := φ.toAlgebra
  letI : Module.Flat A B := Mo151545.ambient_flat K n m
  letI : q.IsMaximal := RingHom.ker_isMaximal_of_surjective ev fun a =>
    ⟨MvPolynomial.C a, by simp [ev]⟩
  have hs : Function.Surjective s := by
    have hσ : s.comp σ = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [s, σ, specializeAtOrigin]
      · intro i
        simp [s, σ, specializeAtOrigin]
    intro x
    exact ⟨σ x, DFunLike.congr_fun hσ x⟩
  apply (Mo151545.fiber_flat_iff_intersection q J).trans
  have hk : q.map (algebraMap A B) = RingHom.ker s := Mo151545.specialize_kernel K n m
  rw [hk]
  exact (Mo151545.relations_iff_intersection s hs f).symm

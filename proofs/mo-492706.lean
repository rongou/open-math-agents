import OMAStatements.S_mo_492706
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct
open OMA.S_mo_492706

namespace OMA.P492706

section infra
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]

theorem ses_tensor {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : IsShortExact f g)
    (N : Type) [AddCommGroup N] [Module R N] (hi : Function.Injective (LinearMap.lTensor N f)) :
    IsShortExact (LinearMap.lTensor N f) (LinearMap.lTensor N g) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hex : Function.Exact f g := (LinearMap.exact_iff).2 h3.symm
  refine ⟨hi, LinearMap.lTensor_surjective N h2, ?_⟩
  exact ((LinearMap.exact_iff).1 (lTensor_exact N hex h2)).symm

theorem inj_of_equiv {S S' : Type} [AddCommGroup S] [Module R S] [AddCommGroup S'] [Module R S']
    (e : S ≃ₗ[R] S') (f : A →ₗ[R] B) (h : Function.Injective (LinearMap.lTensor S' f)) :
    Function.Injective (LinearMap.lTensor S f) := by
  have h1 : (LinearMap.rTensor B e.toLinearMap) ∘ₗ (LinearMap.lTensor S f) =
      (LinearMap.lTensor S' f) ∘ₗ (LinearMap.rTensor A e.toLinearMap) := by
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have h2 : Function.Injective ((LinearMap.lTensor S' f) ∘ₗ (LinearMap.rTensor A e.toLinearMap)) :=
    h.comp (LinearEquiv.rTensor A e).injective
  rw [← h1] at h2
  exact Function.Injective.of_comp h2

theorem smul_top_le (I : Ideal R) (f : A →ₗ[R] B) :
    I • (⊤ : Submodule R A) ≤ (I • (⊤ : Submodule R B)).comap f := by
  rw [Submodule.smul_le]
  intro r hr n _
  simp only [Submodule.mem_comap, map_smul]
  exact Submodule.smul_mem_smul hr trivial

theorem quot_inj_iff (I : Ideal R) (f : A →ₗ[R] B) :
    Function.Injective (LinearMap.lTensor (R ⧸ I) f) ↔
      ∀ a, f a ∈ I • (⊤ : Submodule R B) → a ∈ I • (⊤ : Submodule R A) := by
  let Q := (I • (⊤ : Submodule R A)).mapQ (I • (⊤ : Submodule R B)) f (smul_top_le I f)
  have key : (TensorProduct.quotTensorEquivQuotSMul B I).toLinearMap ∘ₗ
      (LinearMap.lTensor (R ⧸ I) f) = Q ∘ₗ (TensorProduct.quotTensorEquivQuotSMul A I).toLinearMap := by
    apply TensorProduct.ext'
    intro s a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    simp [Q]
  have e1 : Function.Injective (LinearMap.lTensor (R ⧸ I) f) ↔ Function.Injective Q := by
    constructor
    · intro h
      have : Function.Injective (Q ∘ₗ (TensorProduct.quotTensorEquivQuotSMul A I).toLinearMap) := by
        rw [← key]; exact (TensorProduct.quotTensorEquivQuotSMul B I).injective.comp h
      intro x y hxy
      obtain ⟨x', rfl⟩ := (TensorProduct.quotTensorEquivQuotSMul A I).surjective x
      obtain ⟨y', rfl⟩ := (TensorProduct.quotTensorEquivQuotSMul A I).surjective y
      exact congrArg _ (this (a₁ := x') (a₂ := y') hxy)
    · intro h
      have : Function.Injective ((TensorProduct.quotTensorEquivQuotSMul B I).toLinearMap ∘ₗ
          (LinearMap.lTensor (R ⧸ I) f)) := by
        rw [key]; exact h.comp (TensorProduct.quotTensorEquivQuotSMul A I).injective
      rw [LinearMap.coe_comp] at this
      exact Function.Injective.of_comp this
  rw [e1]
  constructor
  · intro h a ha
    have : Q (Submodule.Quotient.mk a) = Q 0 := by
      simp [Q, (Submodule.Quotient.mk_eq_zero _).2 ha]
    have := h this
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  · intro h
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker] at hx
    simp only [Q, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (h a hx)

theorem simple_inj_iff (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    (f : A →ₗ[R] B) : ∃ I : Ideal R, I.IsMaximal ∧
      ((∀ a, f a ∈ I • (⊤ : Submodule R B) → a ∈ I • (⊤ : Submodule R A)) →
        Function.Injective (LinearMap.lTensor S f)) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹_›
  exact ⟨I, hI, fun h => inj_of_equiv e f ((quot_inj_iff I f).2 h)⟩

theorem mem_span_smul (r : R) (N : Submodule R A) (x : A) :
    x ∈ (Ideal.span {r} : Ideal R) • N ↔ ∃ b ∈ N, r • b = x := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

end infra

/-! Part 1 -/
theorem part1 (R : Type) [CommRing R] (h : EverySPureIsPure R) : EverySFlatIsFlat R := by
  intro M _ _ hM K L _ _ _ _ f g hfg
  exact h K L M f g (hM K L f g hfg)

/-! Part 5 -/
section part5
variable {R : Type} [CommRing R] (p : Ideal R) [p.IsPrime]

theorem rf_smul_zero {a : R} (ha : a ∈ p) (x : p.ResidueField) : a • x = 0 := by
  rw [Algebra.smul_def]
  have : algebraMap R p.ResidueField a = 0 := by
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]; exact ha
  rw [this, zero_mul]

theorem rf_ne {b : R} (hb : b ∉ p) : algebraMap R p.ResidueField b ≠ 0 := by
  intro h
  apply hb
  rw [← Ideal.ker_algebraMap_residueField p, RingHom.mem_ker]; exact h

theorem sflat_rf (hpm : ¬ p.IsMaximal) : IsSFlatMod R p.ResidueField := by
  intro K L _ _ _ _ f g hfg
  refine ⟨hfg, ?_⟩
  intro S _ _ _
  obtain ⟨hinj, hsurj, hex⟩ := hfg
  have hker : ∀ l, g l = 0 → ∃ k, f k = l := by
    intro l hl
    have : l ∈ LinearMap.ker g := hl
    rw [← hex] at this
    exact this
  refine ses_tensor ⟨hinj, hsurj, hex⟩ S ?_
  obtain ⟨n, hn, H⟩ := simple_inj_iff S f
  apply H
  intro y hy
  by_cases hpn : p ≤ n
  · have : ∃ b ∈ n, b ∉ p := by
      by_contra hc
      push Not at hc
      have : p = n := le_antisymm hpn hc
      exact hpm (this ▸ hn)
    obtain ⟨b, hbn, hbp⟩ := this
    have hb := rf_ne p hbp
    have hP : ∀ z ∈ n • (⊤ : Submodule R L), ∃ k ∈ n • (⊤ : Submodule R K), ∃ w, z = f k + b • w := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr l _
        obtain ⟨l', hl'⟩ := hsurj ((algebraMap R p.ResidueField b)⁻¹ * g l)
        obtain ⟨k0, hk0⟩ := hker (l - b • l') (by
          rw [map_sub, map_smul, hl', Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hb, one_mul,
            sub_self])
        refine ⟨r • k0, Submodule.smul_mem_smul hr trivial, r • l', ?_⟩
        rw [map_smul, hk0, smul_sub, smul_comm r b l']
        abel
      · rintro z1 z2 ⟨k1, hk1, w1, rfl⟩ ⟨k2, hk2, w2, rfl⟩
        refine ⟨k1 + k2, Submodule.add_mem _ hk1 hk2, w1 + w2, ?_⟩
        rw [map_add, smul_add]; abel
    obtain ⟨k, hk, w, hw⟩ := hP _ hy
    have hgw : g w = 0 := by
      have h1 : g (f y) = 0 := by
        have : f y ∈ LinearMap.range f := ⟨y, rfl⟩
        rw [hex] at this; exact this
      have h2 : g (f k) = 0 := by
        have : f k ∈ LinearMap.range f := ⟨k, rfl⟩
        rw [hex] at this; exact this
      rw [hw, map_add, h2, zero_add, map_smul, Algebra.smul_def] at h1
      exact (mul_eq_zero.1 h1).resolve_left hb
    obtain ⟨k', rfl⟩ := hker w hgw
    have : y = k + b • k' := hinj (by rw [hw, map_add, map_smul])
    rw [this]
    exact Submodule.add_mem _ hk (Submodule.smul_mem_smul hbn trivial)
  · have : ∃ a ∈ p, a ∉ n := by
      by_contra hc
      push Not at hc
      exact hpn hc
    obtain ⟨a, hap, han⟩ := this
    obtain ⟨r, i, hi, hri⟩ := hn.exists_inv han
    have hP : ∀ z ∈ n • (⊤ : Submodule R L), ∃ k ∈ n • (⊤ : Submodule R K), f k = a • z := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro s hs l _
        obtain ⟨k0, hk0⟩ := hker (a • l) (by rw [map_smul]; exact rf_smul_zero p hap _)
        refine ⟨s • k0, Submodule.smul_mem_smul hs trivial, ?_⟩
        rw [map_smul, hk0, smul_comm]
      · rintro z1 z2 ⟨k1, hk1, e1⟩ ⟨k2, hk2, e2⟩
        exact ⟨k1 + k2, Submodule.add_mem _ hk1 hk2, by rw [map_add, e1, e2, smul_add]⟩
    obtain ⟨k, hk, hfk⟩ := hP _ hy
    have hay : a • y = k := hinj (by rw [hfk, map_smul])
    have : y = r • (a • y) + i • y := by
      rw [smul_smul, ← add_smul, hri, one_smul]
    rw [this, hay]
    exact Submodule.add_mem _ (Submodule.smul_of_tower_mem _ r hk)
      (Submodule.smul_mem_smul hi trivial)

theorem not_flat_gen {R : Type} [CommRing R] [IsDomain R] (M : Type) [AddCommGroup M] [Module R M]
    (a : R) (ha0 : a ≠ 0) (hkill : ∀ x : M, a • x = 0) (m : M) (hm : m ≠ 0) :
    ¬ IsFlatMod R M := by
  intro H
  let g : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hg : Function.Surjective g := by
    intro x; exact ⟨Finsupp.single x 1, by simp [g]⟩
  have hses : @IsShortExact R _ (LinearMap.ker g) (M →₀ R) M (Submodule.addCommGroup _) _ _
      (Submodule.module _) _ _ (LinearMap.ker g).subtype g := by
    refine ⟨Submodule.injective_subtype _, hg, ?_⟩
    exact Submodule.range_subtype _
  have hinj := (@H (LinearMap.ker g) (M →₀ R) (Submodule.addCommGroup _) _
    (Submodule.module _) _ _ g hses).2 (R ⧸ Ideal.span {a})
  have hc := (@quot_inj_iff R _ (LinearMap.ker g) (M →₀ R) (Submodule.addCommGroup _) _
    (Submodule.module _) _ (Ideal.span {a}) (LinearMap.ker g).subtype).1 hinj.1
  let l : M →₀ R := Finsupp.single m 1
  have hl : g l = m := by simp [g, l]
  have hy : a • l ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_smul, hl]; exact hkill m
  have := hc ⟨a • l, hy⟩ ((mem_span_smul a ⊤ _).2 ⟨l, trivial, rfl⟩)
  obtain ⟨k, _, hk⟩ := (mem_span_smul a ⊤ _).1 this
  have hk' : a • (k : M →₀ R) = a • l := by
    have := congrArg Subtype.val hk
    simpa using this
  have := smul_right_injective _ ha0 hk'
  have h0 : g k = 0 := k.2
  rw [this, hl] at h0
  exact hm h0

theorem not_flat_rf [IsDomain R] (hp0 : p ≠ ⊥) : ¬ IsFlatMod R p.ResidueField := by
  obtain ⟨a, hap, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  exact not_flat_gen _ a ha0 (rf_smul_zero p hap) 1 one_ne_zero

theorem part5 : ∀ (R : Type) [CommRing R] [IsDomain R],
    EverySFlatIsFlat R → ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → p.IsMaximal := by
  intro R _ _ H p hp hp0
  by_contra hm
  exact not_flat_rf p hp0 (H _ (sflat_rf p hm))

end part5


/-! Part 2 -/

section pid
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem no_prime_torsion (M : Type) [AddCommGroup M] [Module R M] (hM : IsSFlatMod R M)
    (p : R) (hp : Prime p) (m : M) (hm : p • m = 0) : m = 0 := by
  let g : (M →₀ R) →ₗ[R] M := Finsupp.linearCombination R id
  have hg : Function.Surjective g := by
    intro x; exact ⟨Finsupp.single x 1, by simp [g]⟩
  have hses : @IsShortExact R _ (LinearMap.ker g) (M →₀ R) M (Submodule.addCommGroup _) _ _
      (Submodule.module _) _ _ (LinearMap.ker g).subtype g := by
    refine ⟨Submodule.injective_subtype _, hg, ?_⟩
    exact Submodule.range_subtype _
  have hmax : (Ideal.span {p} : Ideal R).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  haveI : IsSimpleModule R (R ⧸ Ideal.span {p}) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hmax)
  have hinj := ((@hM (LinearMap.ker g) (M →₀ R) (Submodule.addCommGroup _) _
    (Submodule.module _) _ _ g hses).2 (R ⧸ Ideal.span {p})).1
  have hc := (@quot_inj_iff R _ (LinearMap.ker g) (M →₀ R) (Submodule.addCommGroup _) _
    (Submodule.module _) _ (Ideal.span {p}) (LinearMap.ker g).subtype).1 hinj
  let l : M →₀ R := Finsupp.single m 1
  have hl : g l = m := by simp [g, l]
  have hy : p • l ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_smul, hl]; exact hm
  have := hc ⟨p • l, hy⟩ ((mem_span_smul p ⊤ _).2 ⟨l, trivial, rfl⟩)
  obtain ⟨k, _, hk⟩ := (mem_span_smul p ⊤ _).1 this
  have hk' : p • (k : M →₀ R) = p • l := by
    have := congrArg Subtype.val hk
    simpa using this
  have := smul_right_injective _ hp.ne_zero hk'
  have h0 : g k = 0 := k.2
  rw [this, hl] at h0
  exact h0

theorem pid_torsion_free (M : Type) [AddCommGroup M] [Module R M] (hM : IsSFlatMod R M) :
    ∀ a : R, a ≠ 0 → ∀ m : M, a • m = 0 → m = 0 := by
  intro a
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx => intro _ m hm; exact (hx.smul_eq_zero).1 hm
  | h₃ a p ha hp ih =>
    intro _ m hm
    rw [mul_smul] at hm
    exact ih ha m (no_prime_torsion M hM p hp _ hm)

end pid

theorem flat_of_flat {R : Type} [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Flat R M] : IsFlatMod R M := by
  intro K L _ _ _ _ f g hfg
  refine ⟨hfg, fun N _ _ => ses_tensor hfg N ?_⟩
  obtain ⟨h1, h2, h3⟩ := hfg
  exact LinearMap.lTensor_injective_of_exact_of_flat g h2 f h1 ((LinearMap.exact_iff).2 h3.symm) N

theorem pid_sflat (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    EverySFlatIsFlat R := by
  intro M _ _ hM
  have ht : Submodule.torsion R M = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro m hm
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff m).1 hm
    exact pid_torsion_free M hM a (nonZeroDivisors.ne_zero a.2) m ha
  haveI : Module.Flat R M := (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).2 ht
  exact flat_of_flat M

theorem part2a : EverySFlatIsFlat ℤ := pid_sflat ℤ

abbrev Z2 := ℤ ⧸ (Ideal.span {(2 : ℤ)} : Ideal ℤ)

def fz : ℤ →ₗ[ℤ] ℤ × Z2 := LinearMap.prod ((2 : ℤ) • LinearMap.id) (Ideal.span {(2 : ℤ)}).mkQ

theorem fz_apply (k : ℤ) : fz k = (2 * k, Ideal.Quotient.mk _ k) := by
  simp [fz]

theorem part2b : ¬ EverySPureIsPure ℤ := by
  intro H
  have hses : IsShortExact fz (LinearMap.range fz).mkQ := by
    refine ⟨?_, Submodule.mkQ_surjective _, (Submodule.ker_mkQ _).symm⟩
    intro a b hab
    rw [fz_apply, fz_apply] at hab
    have := congrArg Prod.fst hab
    simp at this
    exact this
  have hsp : IsSPure fz (LinearMap.range fz).mkQ := by
    refine ⟨hses, ?_⟩
    intro S _ _ _
    refine ses_tensor hses S ?_
    obtain ⟨I, hI, HI⟩ := simple_inj_iff S fz
    apply HI
    intro a ha
    have hIt : I • (⊤ : Submodule ℤ ℤ) = I := by
      rw [Ideal.smul_eq_mul I, Ideal.mul_top]
    rw [hIt]
    -- first coordinate
    have h1 : ∀ z ∈ I • (⊤ : Submodule ℤ (ℤ × Z2)), z.1 ∈ I ∧
        ∃ r ∈ I, Ideal.Quotient.mk _ r = z.2 := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r hr n _
        refine ⟨by simpa using I.mul_mem_right n.1 hr, ?_⟩
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective n.2
        refine ⟨r * s, I.mul_mem_right s hr, ?_⟩
        simp [← hs]
      · rintro z1 z2 ⟨a1, r1, hr1, e1⟩ ⟨a2, r2, hr2, e2⟩
        refine ⟨by simpa using I.add_mem a1 a2, r1 + r2, I.add_mem hr1 hr2, ?_⟩
        simp [map_add, e1, e2]
    obtain ⟨h1a, r, hr, hr2⟩ := h1 _ ha
    rw [fz_apply] at h1a hr2
    by_cases h2 : (2 : ℤ) ∈ I
    · have : a - r ∈ (Ideal.span {(2 : ℤ)} : Ideal ℤ) := by
        rw [← Ideal.Quotient.eq]; exact hr2.symm
      have hle : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≤ I := by
        rw [Ideal.span_le]; simpa using h2
      have := hle this
      have := I.add_mem this hr
      simpa using this
    · exact ((hI.isPrime.mem_or_mem h1a).resolve_left h2)
  have hp := (H _ _ _ fz _ hsp).2 (ℤ ⧸ (Ideal.span {(4 : ℤ)} : Ideal ℤ))
  have hc := (quot_inj_iff _ fz).1 hp.1 2 (by
    rw [mem_span_smul]
    refine ⟨((1 : ℤ), 0), trivial, ?_⟩
    rw [fz_apply]
    ext
    · simp
    · simp
      symm
      rw [← map_ofNat (Ideal.Quotient.mk _) 2, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _)
  have hIt : (Ideal.span {(4 : ℤ)} : Ideal ℤ) • (⊤ : Submodule ℤ ℤ) = Ideal.span {(4 : ℤ)} := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [hIt, Ideal.mem_span_singleton] at hc
  norm_num at hc


/-! Part 4 -/

theorem nilp_top {R : Type} [CommRing R] {N : Type} [AddCommMonoid N] [Module R N] (I : Ideal R)
    (n : ℕ) (hn : I ^ n = ⊥) (P : Submodule R N) (h : ⊤ ≤ P ⊔ I • (⊤ : Submodule R N)) :
    P = ⊤ := by
  have key : ∀ j : ℕ, ⊤ ≤ P ⊔ (I ^ j) • (⊤ : Submodule R N) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (⊤ : Submodule R N) ≤ P ⊔ I • ⊤ := h
        _ ≤ P ⊔ I • (P ⊔ (I ^ j) • ⊤) := sup_le_sup_left (Submodule.smul_mono le_rfl ih) _
        _ = P ⊔ (I • P ⊔ I • (I ^ j) • ⊤) := by rw [Submodule.smul_sup]
        _ ≤ P ⊔ (I ^ (j + 1)) • ⊤ := by
          rw [pow_succ', Submodule.mul_smul]
          apply sup_le le_sup_left
          apply sup_le
          · exact le_trans Submodule.smul_le_right le_sup_left
          · exact le_sup_right
  have := key n
  rw [hn, Submodule.bot_smul, sup_bot_eq] at this
  exact top_le_iff.1 this

section part4
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem sflat_free (n : ℕ) (hn : IsLocalRing.maximalIdeal R ^ n = ⊥) (M : Type) [AddCommGroup M]
    [Module R M] (hM : IsSFlatMod R M) : Module.Free R M := by
  set m := IsLocalRing.maximalIdeal R with hm_def
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  let V := M ⧸ m • (⊤ : Submodule R M)
  let b := Module.Basis.ofVectorSpace (R ⧸ m) V
  let ι := Module.Basis.ofVectorSpaceIndex (R ⧸ m) V
  have hx : ∀ i : ι, ∃ y : M, Submodule.Quotient.mk y = b i := fun i =>
    Submodule.Quotient.mk_surjective _ (b i)
  choose x hx using hx
  let φ : (ι →₀ R) →ₗ[R] M := Finsupp.linearCombination R x
  have hsm : ∀ (r : R) (v : V), Ideal.Quotient.mk m r • v = r • v := by
    intro r v
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rfl
  have key : ∀ c : ι →₀ R, (Submodule.Quotient.mk (φ c) : V) =
      Finsupp.linearCombination (R ⧸ m) b (c.mapRange (Ideal.Quotient.mk m) (map_zero _)) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Submodule.Quotient.mk_add, hf, hg, ← map_add]
      congr 1
      ext i; simp
    | single i r =>
      simp only [φ, Finsupp.linearCombination_single, Finsupp.mapRange_single]
      rw [Submodule.Quotient.mk_smul, hx, hsm]
  have hsurj : Function.Surjective φ := by
    have : LinearMap.range φ = ⊤ := by
      apply nilp_top m n hn
      intro y _
      obtain ⟨c, hc⟩ := Finsupp.mapRange_surjective (Ideal.Quotient.mk m) (map_zero _)
        Ideal.Quotient.mk_surjective (b.repr (Submodule.Quotient.mk y))
      have h1 : (Submodule.Quotient.mk (φ c) : V) = Submodule.Quotient.mk y := by
        rw [key, hc, ← Module.Basis.coe_repr_symm]; exact b.repr.symm_apply_apply _
      rw [Submodule.Quotient.eq] at h1
      have : y = φ c - (φ c - y) := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨c, rfl⟩) (Submodule.mem_sup_right h1)
    exact LinearMap.range_eq_top.1 this
  have hkm : ∀ c ∈ LinearMap.ker φ, c ∈ m • (⊤ : Submodule R (ι →₀ R)) := by
    intro c hc
    have h1 := key c
    rw [LinearMap.mem_ker.1 hc, Submodule.Quotient.mk_zero, ← Module.Basis.coe_repr_symm] at h1
    have h2 : c.mapRange (Ideal.Quotient.mk m) (map_zero _) = 0 :=
      b.repr.symm.injective (by rw [map_zero]; exact h1.symm)
    rw [← Finsupp.sum_single c]
    apply Submodule.finsuppSum_mem
    intro i _
    have : c i ∈ m := by
      have := congrArg (fun f => f i) h2
      simp only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    rw [← mul_one (c i), ← smul_eq_mul, ← Finsupp.smul_single]
    exact Submodule.smul_mem_smul this trivial
  have hses : @IsShortExact R _ (LinearMap.ker φ) (ι →₀ R) M (Submodule.addCommGroup _) _ _
      (Submodule.module _) _ _ (LinearMap.ker φ).subtype φ := by
    refine ⟨Submodule.injective_subtype _, hsurj, ?_⟩
    exact Submodule.range_subtype _
  haveI : IsSimpleModule R (R ⧸ m) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 (IsLocalRing.maximalIdeal.isMaximal R))
  have hinj := ((@hM (LinearMap.ker φ) (ι →₀ R) (Submodule.addCommGroup _) _
    (Submodule.module _) _ _ φ hses).2 (R ⧸ m)).1
  have hc := (@quot_inj_iff R _ (LinearMap.ker φ) (ι →₀ R) (Submodule.addCommGroup _) _
    (Submodule.module _) _ m (LinearMap.ker φ).subtype).1 hinj
  have htop : (⊥ : Submodule R (LinearMap.ker φ)) = ⊤ := by
    apply nilp_top m n hn
    intro y _
    exact Submodule.mem_sup_right (hc y (hkm y y.2))
  have hinjφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    have : (⟨c, hc⟩ : LinearMap.ker φ) ∈ (⊥ : Submodule R (LinearMap.ker φ)) := by
      rw [htop]; trivial
    rw [Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  exact Module.Free.of_equiv (LinearEquiv.ofBijective φ ⟨hinjφ, hsurj⟩)

theorem part4 (n : ℕ) (hn : IsLocalRing.maximalIdeal R ^ n = ⊥) : EverySFlatIsFlat R := by
  intro M _ _ hM
  haveI := sflat_free n hn M hM
  exact flat_of_flat M

end part4


/-! Part 3, sufficiency -/

section part3
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem unit_or_mul (x : R) (hm : IsLocalRing.maximalIdeal R = Ideal.span {x}) (r : R) :
    IsUnit r ∨ ∃ s, r = s * x := by
  by_cases hr : IsUnit r
  · exact Or.inl hr
  · right
    have : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).2 hr
    rw [hm, Ideal.mem_span_singleton'] at this
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs.symm⟩

theorem mul_x_zero (x : R) (hm : IsLocalRing.maximalIdeal R = Ideal.span {x}) (hx : x ^ 2 = 0)
    (s : R) (hs : ¬ IsUnit s) : s * x = 0 := by
  rcases unit_or_mul x hm s with h | ⟨t, rfl⟩
  · exact absurd h hs
  · rw [mul_assoc, ← pow_two, hx, mul_zero]

def PureSub {B : Type} [AddCommGroup B] [Module R B] (x : R) (Q : Submodule R B) : Prop :=
  ∀ b : B, x • b ∈ Q → ∃ q ∈ Q, x • b = x • q

theorem extend_step {B : Type} [AddCommGroup B] [Module R B] (x : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {x}) (hx : x ^ 2 = 0)
    (P D : Submodule R B) (hdis : Disjoint P D) (hpure : PureSub x (P ⊔ D)) (b : B)
    (hb : b ∉ P ⊔ D) (hcase : x • b ∉ P ⊔ D ∨ (x • b = 0 ∧ ∀ c : B, x • c ∈ P ⊔ D)) :
    Disjoint P (D ⊔ Submodule.span R {b}) ∧ PureSub x (P ⊔ (D ⊔ Submodule.span R {b})) := by
  set Q := P ⊔ D
  -- key: r • b ∈ Q → r • b = 0
  have hrb : ∀ r : R, r • b ∈ Q → r • b = 0 := by
    intro r hr
    rcases unit_or_mul x hm r with hu | ⟨s, rfl⟩
    · exfalso; apply hb
      have := Submodule.smul_mem Q (hu.unit⁻¹ : Rˣ).val hr
      rwa [smul_smul, hu.val_inv_mul, one_smul] at this
    · by_cases hs : IsUnit s
      · rcases hcase with hc | hc
        · exfalso; apply hc
          have := Submodule.smul_mem Q (hs.unit⁻¹ : Rˣ).val hr
          rwa [smul_smul, ← mul_assoc, hs.val_inv_mul, one_mul] at this
        · rw [mul_smul, hc.1, smul_zero]
      · rw [mul_x_zero x hm hx s hs, zero_smul]
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro p hp hpd
    obtain ⟨d, hd, rb, hrb', rfl⟩ := Submodule.mem_sup.1 hpd
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hrb'
    have h1 : r • b ∈ Q := by
      have : r • b = (d + r • b) - d := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hd)
    rw [hrb r h1, add_zero] at hp ⊢
    exact (Submodule.disjoint_def.1 hdis) d hp hd
  · intro c hc
    have hQ : P ⊔ (D ⊔ Submodule.span R {b}) = Q ⊔ Submodule.span R {b} := by
      simp only [Q, sup_assoc]
    rw [hQ] at hc ⊢
    obtain ⟨q, hq, rb, hrb', hqe⟩ := Submodule.mem_sup.1 hc
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hrb'
    rcases unit_or_mul x hm r with hu | ⟨s, rfl⟩
    · -- r unit
      rcases hcase with hc' | hc'
      · exfalso; apply hc'
        -- b = r⁻¹ (x c - q), so x b = - r⁻¹ x q ∈ Q
        have e : b = (hu.unit⁻¹ : Rˣ).val • (x • c - q) := by
          rw [← hqe, add_sub_cancel_left, smul_smul, hu.val_inv_mul, one_smul]
        rw [e, smul_comm, smul_sub, smul_smul, ← pow_two, hx, zero_smul, zero_sub, smul_neg]
        exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hq))
      · exfalso
        apply hb
        have h1 : r • b ∈ Q := by
          have : r • b = x • c - q := by rw [← hqe]; abel
          rw [this]; exact Submodule.sub_mem _ (hc'.2 c) hq
        have := Submodule.smul_mem Q (hu.unit⁻¹ : Rˣ).val h1
        rwa [smul_smul, hu.val_inv_mul, one_smul] at this
    · -- r = s x
      have h1 : x • (c - s • b) = q := by
        rw [smul_sub, ← hqe, smul_comm x s, ← mul_smul s x b]; abel
      obtain ⟨q0, hq0, he⟩ := hpure (c - s • b) (by rw [h1]; exact hq)
      refine ⟨q0 + s • b, Submodule.add_mem _ (Submodule.mem_sup_left hq0)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b))), ?_⟩
      rw [smul_add, ← he, smul_sub]; abel


theorem exists_compl {B : Type} [AddCommGroup B] [Module R B] (x : R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {x}) (hx : x ^ 2 = 0)
    (P : Submodule R B) (hP : PureSub x P) : ∃ D : Submodule R B, IsCompl P D := by
  let S : Set (Submodule R B) := {D | Disjoint P D ∧ PureSub x (P ⊔ D)}
  have h0 : (⊥ : Submodule R B) ∈ S := ⟨disjoint_bot_right, by simpa using hP⟩
  obtain ⟨D, -, hmax⟩ := zorn_le_nonempty₀ S (by
    intro c hcS hchain y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    have hdir := hchain.directedOn
    refine ⟨sSup c, ⟨?_, ?_⟩, fun z hz => le_sSup hz⟩
    · rw [Submodule.disjoint_def]
      intro p hp hpc
      obtain ⟨D', hD', hpD'⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hpc
      exact (Submodule.disjoint_def.1 (hcS hD').1) p hp hpD'
    · intro b hb
      obtain ⟨p, hp, d, hd, hpd⟩ := Submodule.mem_sup.1 hb
      obtain ⟨D', hD', hdD'⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hd
      have : x • b ∈ P ⊔ D' := by
        rw [← hpd]; exact Submodule.add_mem _ (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hdD')
      obtain ⟨q, hq, he⟩ := (hcS hD').2 b this
      exact ⟨q, sup_le_sup_left (le_sSup hD') P hq, he⟩) ⊥ h0
  obtain ⟨⟨hdis, hpure⟩, hmax2⟩ := hmax
  refine ⟨D, hdis, codisjoint_iff.2 ?_⟩
  by_contra hne
  obtain ⟨b0, hb0⟩ : ∃ b0, b0 ∉ P ⊔ D := by
    by_contra hc
    push Not at hc
    exact hne (eq_top_iff.2 (fun z _ => hc z))
  have finish : ∀ b, b ∉ P ⊔ D → (x • b ∉ P ⊔ D ∨ (x • b = 0 ∧ ∀ c : B, x • c ∈ P ⊔ D)) → False := by
    intro b hb hcase
    obtain ⟨h1, h2⟩ := extend_step x hm hx P D hdis hpure b hb hcase
    have := hmax2 ⟨h1, h2⟩ le_sup_left
    apply hb
    exact Submodule.mem_sup_right (this (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)))
  by_cases h : ∃ b, b ∉ P ⊔ D ∧ x • b ∉ P ⊔ D
  · obtain ⟨b, hb, hxb⟩ := h
    exact finish b hb (Or.inl hxb)
  · push Not at h
    have hall : ∀ c : B, x • c ∈ P ⊔ D := by
      intro c
      by_cases hc : c ∈ P ⊔ D
      · exact Submodule.smul_mem _ _ hc
      · exact h c hc
    obtain ⟨q0, hq0, he⟩ := hpure b0 (hall b0)
    refine finish (b0 - q0) ?_ (Or.inr ⟨by rw [smul_sub, he, sub_self], hall⟩)
    intro hmem
    apply hb0
    have : b0 = (b0 - q0) + q0 := by abel
    rw [this]; exact Submodule.add_mem _ hmem hq0

theorem suff (x : R) (hm : IsLocalRing.maximalIdeal R = Ideal.span {x}) (hx : x ^ 2 = 0) :
    EverySPureIsPure R := by
  intro A B C _ _ _ _ _ _ f g hsp
  obtain ⟨hses, hS⟩ := hsp
  haveI : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
    isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 (IsLocalRing.maximalIdeal.isMaximal R))
  have hc := (quot_inj_iff _ f).1 (hS (R ⧸ IsLocalRing.maximalIdeal R)).1
  rw [hm] at hc
  have hP : PureSub x (LinearMap.range f) := by
    intro b hb
    obtain ⟨a, ha⟩ := hb
    have := hc a ((mem_span_smul x ⊤ _).2 ⟨b, trivial, ha.symm⟩)
    obtain ⟨a', _, rfl⟩ := (mem_span_smul x ⊤ _).1 this
    refine ⟨f a', ⟨a', rfl⟩, ?_⟩
    rw [← ha, map_smul]
  obtain ⟨D, hD⟩ := exists_compl x hm hx _ hP
  let e := LinearEquiv.ofInjective f hses.1
  let r : B →ₗ[R] A := e.symm.toLinearMap ∘ₗ Submodule.projectionOnto _ D hD
  have hrf : ∀ a, r (f a) = a := by
    intro a
    have h1 : (f a : B) = ((e a : LinearMap.range f) : B) := by simp [e]
    simp only [r, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    rw [h1, Submodule.projectionOnto_apply_left, LinearEquiv.symm_apply_apply]
  have hrf' : r ∘ₗ f = LinearMap.id := LinearMap.ext hrf
  refine ⟨hses, fun N _ _ => ses_tensor hses N ?_⟩
  have hli : Function.LeftInverse (LinearMap.lTensor N r) (LinearMap.lTensor N f) := by
    intro t
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hrf', LinearMap.lTensor_id,
      LinearMap.id_apply]
  exact hli.injective


/-! Part 3, necessity -/

theorem counter {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hses : IsShortExact f g)
    (hs : ∀ a, f a ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R B) →
      a ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R A))
    (I : Ideal R) (a0 : A) (h1 : f a0 ∈ I • (⊤ : Submodule R B)) (h2 : a0 ∉ I • (⊤ : Submodule R A)) :
    ¬ EverySPureIsPure R := by
  intro H
  have hsp : IsSPure f g := by
    refine ⟨hses, fun S _ _ _ => ses_tensor hses S ?_⟩
    obtain ⟨I', hI', HI⟩ := simple_inj_iff S f
    apply HI
    rw [IsLocalRing.eq_maximalIdeal hI']
    exact hs
  have := (H _ _ _ f g hsp).2 (R ⧸ I)
  exact h2 ((quot_inj_iff I f).1 this.1 a0 h1)

theorem counter_sub {B : Type} [AddCommGroup B] [Module R B] (P : Submodule R B)
    (hs : ∀ a : P, (a : B) ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R B) →
      a ∈ (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R P))
    (I : Ideal R) (a0 : P) (h1 : (a0 : B) ∈ I • (⊤ : Submodule R B))
    (h2 : a0 ∉ I • (⊤ : Submodule R P)) : ¬ EverySPureIsPure R := by
  have hses : @IsShortExact R _ P B (B ⧸ P) (Submodule.addCommGroup _) _ _
      (Submodule.module _) _ _ P.subtype P.mkQ := by
    refine ⟨Submodule.injective_subtype _, Submodule.mkQ_surjective _, ?_⟩
    rw [Submodule.ker_mkQ]; exact Submodule.range_subtype _
  exact @counter R _ _ P B (B ⧸ P) (Submodule.addCommGroup _) _ _ (Submodule.module _) _ _
    P.subtype P.mkQ hses hs I a0 h1 h2

theorem quot_m_smul (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R)
    (t : R ⧸ IsLocalRing.maximalIdeal R) : r • t = 0 := by
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective t
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hr

theorem one_sub_unit (t : R) (ht : t ∈ IsLocalRing.maximalIdeal R) : IsUnit (1 - t) := by
  by_contra h
  have h1 : 1 - t ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).2 h
  have := Ideal.add_mem _ h1 ht
  rw [sub_add_cancel] at this
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem counter1 (x : R) (hxm : x ∈ IsLocalRing.maximalIdeal R) (hx2 : x ^ 2 ≠ 0) :
    ¬ EverySPureIsPure R := by
  set m := IsLocalRing.maximalIdeal R
  let v : R × (R ⧸ m) := (x, 1)
  let P := Submodule.span R {v}
  have hv : v ∈ P := Submodule.mem_span_singleton_self v
  have hP : ∀ a : P, ∃ r : R, a = r • (⟨v, hv⟩ : P) := by
    intro a
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 a.2
    exact ⟨r, Subtype.ext (by simp [hr])⟩
  apply counter_sub P
  · intro a ha
    obtain ⟨r, rfl⟩ := hP a
    have h2 : ∀ z ∈ m • (⊤ : Submodule R (R × (R ⧸ m))), z.2 = 0 := by
      intro z hz
      refine Submodule.smul_induction_on hz ?_ ?_
      · intro r' hr' n _
        exact quot_m_smul r' hr' n.2
      · intro z1 z2 e1 e2
        simp [e1, e2]
    have := h2 _ ha
    simp only [Submodule.coe_smul, Prod.smul_snd, v] at this
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at this
    exact Submodule.smul_mem_smul this trivial
  · show (((x • (⟨v, hv⟩ : P)) : P) : R × (R ⧸ m)) ∈ (Ideal.span {x ^ 2}) • ⊤
    rw [mem_span_smul]
    refine ⟨(1, 0), trivial, ?_⟩
    simp only [Submodule.coe_smul, v]
    ext
    · simp [pow_two]
    · simp only [Prod.smul_snd, smul_zero]
      exact (quot_m_smul x hxm 1).symm
  · intro h
    rw [mem_span_smul] at h
    obtain ⟨z, _, hz⟩ := h
    obtain ⟨s, rfl⟩ := hP z
    have := congrArg (fun w : P => (w : R × (R ⧸ m)).1) hz
    simp only [Submodule.coe_smul, Prod.smul_fst, v, smul_eq_mul] at this
    apply hx2
    have hu := one_sub_unit (s * x) (Ideal.mul_mem_left _ s hxm)
    have e : x ^ 2 * (1 - s * x) = 0 := by
      rw [mul_sub, mul_one, sub_eq_zero, this]; ring
    exact (hu.mul_left_eq_zero).1 e


theorem counter2 (x y : R) (hxm : x ∈ IsLocalRing.maximalIdeal R) (hx0 : x ≠ 0)
    (hym : y ∈ IsLocalRing.maximalIdeal R) (hyx : y ∉ Ideal.span {x}) :
    ¬ EverySPureIsPure R := by
  set m := IsLocalRing.maximalIdeal R
  let w : R × R := (-x, y)
  let W := Submodule.span R {w}
  let v : (R × R) ⧸ W := Submodule.Quotient.mk (0, 1)
  let P := Submodule.span R {v}
  have hv : v ∈ P := Submodule.mem_span_singleton_self v
  have hP : ∀ a : P, ∃ r : R, a = r • (⟨v, hv⟩ : P) := by
    intro a
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 a.2
    exact ⟨r, Subtype.ext (by simp [hr])⟩
  apply counter_sub P
  · intro a ha
    obtain ⟨r, rfl⟩ := hP a
    by_cases hr : r ∈ m
    · exact Submodule.smul_mem_smul hr trivial
    · exfalso
      let lam0 : R × R →ₗ[R] R ⧸ m := m.mkQ ∘ₗ LinearMap.snd R R R
      have hW : W ≤ LinearMap.ker lam0 := by
        rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
        simp only [lam0, w, LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
          Submodule.mkQ_apply]
        exact (Submodule.Quotient.mk_eq_zero _).2 hym
      let lam : (R × R) ⧸ W →ₗ[R] R ⧸ m := W.liftQ lam0 hW
      have h0 : ∀ z ∈ m • (⊤ : Submodule R ((R × R) ⧸ W)), lam z = 0 := by
        intro z hz
        refine Submodule.smul_induction_on hz ?_ ?_
        · intro r' hr' n _
          rw [map_smul]; exact quot_m_smul r' hr' _
        · intro z1 z2 e1 e2
          rw [map_add, e1, e2, add_zero]
      have := h0 _ ha
      simp only [Submodule.coe_smul, map_smul, v, lam, Submodule.liftQ_apply, lam0,
        LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply, Submodule.mkQ_apply] at this
      rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at this
      exact hr this
  · show (((y • (⟨v, hv⟩ : P)) : P) : (R × R) ⧸ W) ∈ (Ideal.span {x}) • ⊤
    rw [mem_span_smul]
    refine ⟨Submodule.Quotient.mk (1, 0), trivial, ?_⟩
    simp only [Submodule.coe_smul, v, ← Submodule.Quotient.mk_smul]
    rw [Submodule.Quotient.eq]
    have : x • ((1 : R), (0 : R)) - y • ((0 : R), (1 : R)) = (-1 : R) • w := by
      simp [w]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w)
  · intro h
    rw [mem_span_smul] at h
    obtain ⟨z, _, hz⟩ := h
    obtain ⟨s, rfl⟩ := hP z
    have := congrArg (fun u : P => (u : (R × R) ⧸ W)) hz
    simp only [Submodule.coe_smul, v, ← Submodule.Quotient.mk_smul, smul_smul] at this
    rw [Submodule.Quotient.eq] at this
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 this
    have e1 := congrArg Prod.fst ht
    have e2 := congrArg Prod.snd ht
    simp [w] at e1 e2
    by_cases htm : t ∈ m
    · apply hyx
      have hu := one_sub_unit (-t) ((Ideal.neg_mem_iff _).2 htm)
      rw [sub_neg_eq_add] at hu
      have : y * (1 + t) = x * s := by linear_combination e2
      rw [Ideal.mem_span_singleton']
      refine ⟨s * hu.unit⁻¹, ?_⟩
      calc s * ↑hu.unit⁻¹ * x = (x * s) * ↑hu.unit⁻¹ := by ring
        _ = y * (1 + t) * ↑hu.unit⁻¹ := by rw [this]
        _ = y := by rw [mul_assoc, hu.mul_val_inv, mul_one]
    · have hu : IsUnit t := by
        by_contra hc; exact htm ((IsLocalRing.mem_maximalIdeal _).2 hc)
      apply hx0
      exact (hu.mul_right_eq_zero).1 e1


theorem nec (H : EverySPureIsPure R) :
    ∃ x : R, IsLocalRing.maximalIdeal R = Ideal.span ({x} : Set R) ∧ x ^ 2 = 0 := by
  by_contra hne
  by_cases hsq : ∃ x ∈ IsLocalRing.maximalIdeal R, x ^ 2 ≠ 0
  · obtain ⟨x, hxm, hx2⟩ := hsq
    exact counter1 x hxm hx2 H
  · push Not at hsq
    have hbot : IsLocalRing.maximalIdeal R ≠ ⊥ := by
      intro h
      apply hne
      exact ⟨0, by rw [h, Ideal.span_singleton_eq_bot.2 rfl], by ring⟩
    obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hne' : IsLocalRing.maximalIdeal R ≠ Ideal.span {x} := fun h => hne ⟨x, h, hsq x hxm⟩
    have hle : Ideal.span {x} ≤ IsLocalRing.maximalIdeal R := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact hxm
    obtain ⟨y, hym, hyx⟩ : ∃ y ∈ IsLocalRing.maximalIdeal R, y ∉ Ideal.span {x} := by
      by_contra hc
      push Not at hc
      exact hne' (le_antisymm hc hle)
    exact counter2 x y hxm hx0 hym hyx H

end part3

end OMA.P492706

theorem OMA.solution : type_of% @OMA.S_mo_492706.main :=
  ⟨fun R _ => OMA.P492706.part1 R, ⟨OMA.P492706.part2a, OMA.P492706.part2b⟩,
    fun R _ _ => ⟨OMA.P492706.nec, fun ⟨x, hm, hx⟩ => OMA.P492706.suff x hm hx⟩,
    fun R _ _ ⟨n, hn⟩ => OMA.P492706.part4 n hn,
    OMA.P492706.part5⟩

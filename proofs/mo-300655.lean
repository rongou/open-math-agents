import OMAStatements.S_mo_300655

/- Crux. Let L = F₃((T)) and K be the fixed field of T ↦ −T.
There exists a ℤ-linear map d : K₂ L → ZMod 2 such that for all a,b : Lˣ,
d({a,b}) = v(a)v(b) + ε(lc(a))v(b) + v(a)ε(lc(b)), where v is the
T-adic order reduced modulo two, lc is the leading coefficient, and
ε(1) = 0, ε(−1) = 1. For every σ : L ≃ₐ[K] L and every z : K₂ L,
d(galoisRep K L σ z) = d(z). -/

noncomputable section

open OMA.S_mo_300655
open scoped TensorProduct
open HahnSeries

private abbrev F := ZMod 3
private abbrev L := HahnSeries ℤ F
private abbrev C₂ := Multiplicative (ZMod 2)

private def phase (e : ZMod 2) : F := if e = 0 then 1 else -1
private def bit (r : F) : ZMod 2 := if r = 1 then 0 else 1

private theorem phase_ne : ∀ e, phase e ≠ 0 := by decide
private theorem phase_add : ∀ e f, phase (e + f) = phase e * phase f := by decide
private theorem phase_inj : Function.Injective phase := by decide
private theorem bit_mul : ∀ r s : F, r ≠ 0 → s ≠ 0 → bit (r * s) = bit r + bit s := by decide
private theorem bit_phase : ∀ e r, r ≠ 0 → bit (phase e * r) = e + bit r := by decide

-- The nonidentity automorphism sends T to −T.
private def twist (g : ZMod 2) (x : L) : L where
  coeff n := phase (g * (n : ZMod 2)) * x.coeff n
  isPWO_support' := x.isPWO_support.mono (fun _ h hx => h (by simp [hx]))

private theorem twist_coeff (g : ZMod 2) (x : L) (n : ℤ) :
    (twist g x).coeff n = phase (g * (n : ZMod 2)) * x.coeff n := rfl

private theorem twist_support (g : ZMod 2) (x : L) : (twist g x).support = x.support := by
  ext n
  simp [HahnSeries.mem_support, twist_coeff, phase_ne]

private theorem twist_mul (g : ZMod 2) (x y : L) :
    twist g (x * y) = twist g x * twist g y := by
  classical
  ext n
  simp only [twist_coeff, HahnSeries.coeff_mul, Finset.mul_sum]
  apply Finset.sum_congr
  · ext ij
    simp only [Finset.mem_antidiagonal, twist_support]
  · intro ij hij
    have h := (Finset.mem_antidiagonal.mp hij).2.2
    have hp : phase (g * (n : ZMod 2)) =
        phase (g * (ij.1 : ZMod 2)) * phase (g * (ij.2 : ZMod 2)) := by
      rw [← h, Int.cast_add, mul_add, phase_add]
    rw [hp]
    ring

private instance : MulSemiringAction C₂ L where
  smul g x := twist g.toAdd x
  one_smul x := by
    ext n
    change phase (0 * (n : ZMod 2)) * x.coeff n = x.coeff n
    simp [phase]
  mul_smul g h x := by
    ext n
    change phase ((g.toAdd + h.toAdd) * (n : ZMod 2)) * x.coeff n =
      phase (g.toAdd * (n : ZMod 2)) * (phase (h.toAdd * (n : ZMod 2)) * x.coeff n)
    rw [add_mul, phase_add, mul_assoc]
  smul_zero g := by
    ext n
    change (twist g.toAdd 0).coeff n = (0 : L).coeff n
    simp [twist_coeff]
  smul_add g x y := by
    ext n
    change (twist g.toAdd (x + y)).coeff n = (twist g.toAdd x + twist g.toAdd y).coeff n
    simp [twist_coeff, HahnSeries.coeff_add, mul_add]
  smul_one g := by
    ext n
    change (twist g.toAdd 1).coeff n = (1 : L).coeff n
    by_cases h : n = 0
    · subst n
      simp [twist_coeff, phase]
    · simp [twist_coeff, HahnSeries.coeff_one, h]
  smul_mul g x y := twist_mul g.toAdd x y

private def uniformizer : L := HahnSeries.single 1 1
private theorem uniformizer_ne : uniformizer ≠ 0 := HahnSeries.single_ne_zero one_ne_zero

private instance : FaithfulSMul C₂ L where
  eq_of_smul_eq_smul := by
    intro g h he
    have hh := congrArg (fun x : L => x.coeff 1) (he uniformizer)
    change (twist g.toAdd uniformizer).coeff 1 = (twist h.toAdd uniformizer).coeff 1 at hh
    have hphase : phase g.toAdd = phase h.toAdd := by
      simpa [twist_coeff, uniformizer] using hh
    exact Multiplicative.toAdd.injective (phase_inj hphase)

private abbrev K := FixedPoints.subfield C₂ L
private def galEquiv : C₂ ≃* (L ≃ₐ[K] L) := FixedPoints.toAlgAutMulEquiv C₂ L


-- Write the tame symbol additively in ZMod 2.
private def ord₂ (a : Lˣ) : ZMod 2 := ((a : L).order : ℤ)
private def lc₂ (a : Lˣ) : ZMod 2 := bit (a : L).leadingCoeff

private theorem ord₂_mul (a b : Lˣ) : ord₂ (a * b) = ord₂ a + ord₂ b := by
  simp only [ord₂, Units.val_mul, HahnSeries.order_mul a.ne_zero b.ne_zero, Int.cast_add]

private theorem lc₂_mul (a b : Lˣ) : lc₂ (a * b) = lc₂ a + lc₂ b := by
  simp only [lc₂, Units.val_mul, HahnSeries.leadingCoeff_mul,
    bit_mul _ _ (HahnSeries.leadingCoeff_ne_zero.mpr a.ne_zero)
      (HahnSeries.leadingCoeff_ne_zero.mpr b.ne_zero)]

private def tamePair (a b : Lˣ) : ZMod 2 :=
  ord₂ a * ord₂ b + lc₂ a * ord₂ b + ord₂ a * lc₂ b

private theorem tamePair_mul_left (a a' b : Lˣ) :
    tamePair (a * a') b = tamePair a b + tamePair a' b := by
  simp only [tamePair, ord₂_mul, lc₂_mul]
  ring

private theorem tamePair_mul_right (a b b' : Lˣ) :
    tamePair a (b * b') = tamePair a b + tamePair a b' := by
  simp only [tamePair, ord₂_mul, lc₂_mul]
  ring

private theorem unit_orderTop (a : Lˣ) : (a : L).orderTop = ((a : L).order : WithTop ℤ) :=
  (HahnSeries.order_eq_orderTop_of_ne_zero a.ne_zero).symm

private theorem lower_order_of_add_eq_one (a b : Lˣ) (hab : (a : L) + (b : L) = 1)
    (hlt : (a : L).order < (b : L).order) : ord₂ a = 0 ∧ lc₂ a = 0 := by
  have ht : (a : L).orderTop < (b : L).orderTop := by
    simpa only [unit_orderTop, WithTop.coe_lt_coe] using hlt
  have ho := HahnSeries.orderTop_add_eq_left ht
  have hc := HahnSeries.leadingCoeff_add_eq_left ht
  rw [hab, HahnSeries.orderTop_one, unit_orderTop] at ho
  rw [hab, HahnSeries.leadingCoeff_one] at hc
  have ho' : (a : L).order = 0 := by exact_mod_cast ho.symm
  simp [ord₂, lc₂, ho', ← hc, bit]

private theorem same_order_tame :
    ∀ (e : ZMod 2) (r : F), r ≠ 0 → e * e + bit r * e + e * bit (-r) = 0 := by decide

private theorem tamePair_steinberg (a b : Lˣ) (hab : (a : L) + (b : L) = 1) :
    tamePair a b = 0 := by
  rcases lt_trichotomy (a : L).order (b : L).order with hlt | heq | hgt
  · obtain ⟨ho, hc⟩ := lower_order_of_add_eq_one a b hab hlt
    simp [tamePair, ho, hc]
  · by_cases h0 : (a : L).order = 0
    · have hb : (b : L).order = 0 := heq.symm.trans h0
      simp [tamePair, ord₂, h0, hb]
    · have hh := congrArg (fun x : L => x.coeff (a : L).order) hab
      change ((a : L) + (b : L)).coeff (a : L).order = (1 : L).coeff (a : L).order at hh
      rw [HahnSeries.coeff_add, HahnSeries.coeff_one, if_neg h0,
        ← HahnSeries.leadingCoeff_eq, heq, ← HahnSeries.leadingCoeff_eq] at hh
      have hc : (b : L).leadingCoeff = -(a : L).leadingCoeff := eq_neg_of_add_eq_zero_right hh
      simpa only [tamePair, lc₂, ord₂, hc, ← heq] using
        same_order_tame ((a : L).order : ZMod 2) (a : L).leadingCoeff
          (HahnSeries.leadingCoeff_ne_zero.mpr a.ne_zero)
  · obtain ⟨ho, hc⟩ := lower_order_of_add_eq_one b a (by simpa [add_comm] using hab) hgt
    simp [tamePair, ho, hc]

private def tameBiadd : Additive Lˣ →+ Additive Lˣ →+ ZMod 2 :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => tamePair a.toMul b.toMul)
    (fun b b' => tamePair_mul_right a.toMul b.toMul b'.toMul))
    (by
      intro a a'
      apply AddMonoidHom.ext
      intro b
      exact tamePair_mul_left a.toMul a'.toMul (Additive.toMul b))

private def tameTensor : SymbolTensor L →ₗ[ℤ] ZMod 2 :=
  (TensorProduct.liftAddHom tameBiadd (R := ℤ) (by
    intro r a b
    rw [map_zsmul, AddMonoidHom.zsmul_apply, map_zsmul])).toIntLinearMap

private def tame : K₂ L →ₗ[ℤ] ZMod 2 :=
  (steinbergRelations L).liftQ tameTensor (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, hab, rfl⟩
    exact tamePair_steinberg a b hab)

private def symbol {E : Type*} [Field E] (a b : Eˣ) : K₂ E :=
  (steinbergRelations E).mkQ (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b)

private theorem tame_symbol (a b : Lˣ) : tame (symbol a b) = tamePair a b := rfl

private theorem twist_order (g : ZMod 2) {x : L} (hx : x ≠ 0) :
    (twist g x).order = x.order := by
  have h := HahnSeries.coeff_order_eq_zero.not.mpr hx
  have h' : (twist g x).coeff x.order ≠ 0 := by
    rw [twist_coeff]
    exact mul_ne_zero (phase_ne _) h
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h')
  have hn := HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero h')
  rw [twist_coeff] at hn
  exact HahnSeries.order_le_of_coeff_ne_zero (right_ne_zero_of_mul hn)

private theorem twist_leadingCoeff (g : ZMod 2) {x : L} (hx : x ≠ 0) :
    (twist g x).leadingCoeff = phase (g * (x.order : ZMod 2)) * x.leadingCoeff := by
  rw [HahnSeries.leadingCoeff_eq (x := twist g x), twist_order g hx, twist_coeff,
    ← HahnSeries.leadingCoeff_eq]

private def galUnit {D E : Type*} [Field D] [Field E] [Algebra D E]
    (σ : E ≃ₐ[D] E) : Eˣ →* Eˣ := Units.map σ.toRingHom.toMonoidHom

private theorem gal_symbol {D E : Type*} [Field D] [Field E] [Algebra D E]
    (σ : E ≃ₐ[D] E) (a b : Eˣ) :
    galoisRep D E σ (symbol a b) = symbol (galUnit σ a) (galUnit σ b) := by
  let φ := Representation.ofMulDistribMulAction (E ≃ₐ[D] E) Eˣ σ
  change (steinbergRelations E).mkQ
    (TensorProduct.map φ φ (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b)) = _
  rw [TensorProduct.map_tmul]
  rfl

private theorem galUnit_coe (g : C₂) (a : Lˣ) :
    (galUnit (galEquiv g) a : L) = twist g.toAdd (a : L) := rfl

private theorem pair_phase_invariant : ∀ (g m n u v : ZMod 2),
    m * n + (g * m + u) * n + m * (g * n + v) = m * n + u * n + m * v := by
  decide

private theorem tamePair_invariant (g : C₂) (a b : Lˣ) :
    tamePair (galUnit (galEquiv g) a) (galUnit (galEquiv g) b) = tamePair a b := by
  simp only [tamePair, ord₂, lc₂, galUnit_coe, twist_order _ a.ne_zero,
    twist_order _ b.ne_zero, twist_leadingCoeff _ a.ne_zero, twist_leadingCoeff _ b.ne_zero,
    bit_phase _ _ (HahnSeries.leadingCoeff_ne_zero.mpr a.ne_zero),
    bit_phase _ _ (HahnSeries.leadingCoeff_ne_zero.mpr b.ne_zero)]
  exact pair_phase_invariant _ _ _ _ _

private theorem symbol_hom_ext {E M : Type*} [Field E] [AddCommGroup M] [Module ℤ M]
    {f g : K₂ E →ₗ[ℤ] M} (h : ∀ a b : Eˣ, f (symbol a b) = g (symbol a b)) : f = g := by
  apply LinearMap.ext
  intro z
  refine Submodule.Quotient.induction_on (steinbergRelations E) z fun x => ?_
  change f ((steinbergRelations E).mkQ x) = g ((steinbergRelations E).mkQ x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact h a.toMul b.toMul
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem tame_invariant (σ : L ≃ₐ[K] L) (z : K₂ L) :
    tame (galoisRep K L σ z) = tame z := by
  obtain ⟨g, rfl⟩ := galEquiv.surjective σ
  have he : tame.comp (galoisRep K L (galEquiv g)) = tame := by
    apply symbol_hom_ext
    intro a b
    simp only [LinearMap.comp_apply, gal_symbol, tame_symbol, tamePair_invariant]
  exact LinearMap.congr_fun he z

-- The fixed symbol supplies a cocycle with nonzero tame residue.
private def tUnit : Lˣ := Units.mk0 uniformizer uniformizer_ne
private def witness : K₂ L := symbol (-1) tUnit

private theorem symbol_mul_left (a b c : Lˣ) :
    symbol (a * b) c = symbol a c + symbol b c := by
  change (steinbergRelations L).mkQ ((Additive.ofMul a + Additive.ofMul b) ⊗ₜ[ℤ]
      Additive.ofMul c) = _
  rw [TensorProduct.add_tmul, map_add]
  rfl

private theorem symbol_mul_right (a b c : Lˣ) :
    symbol a (b * c) = symbol a b + symbol a c := by
  change (steinbergRelations L).mkQ (Additive.ofMul a ⊗ₜ[ℤ]
      (Additive.ofMul b + Additive.ofMul c)) = _
  rw [TensorProduct.tmul_add, map_add]
  rfl

private theorem witness_add_self : witness + witness = 0 := by
  unfold witness
  rw [← symbol_mul_left]
  have hh : (-1 : Lˣ) * (-1) = 1 := by
    apply Units.ext
    simp
  rw [hh]
  change (steinbergRelations L).mkQ ((0 : Additive Lˣ) ⊗ₜ[ℤ] Additive.ofMul tUnit) = 0
  simp

private theorem symbol_neg_one_neg_one : symbol (-1 : Lˣ) (-1) = 0 := by
  change Submodule.Quotient.mk (Additive.ofMul (-1 : Lˣ) ⊗ₜ[ℤ] Additive.ofMul (-1)) =
    (0 : K₂ L)
  rw [Submodule.Quotient.mk_eq_zero]
  apply Submodule.subset_span
  refine ⟨-1, -1, ?_, rfl⟩
  change (-1 : L) + (-1 : L) = 1
  ext n
  by_cases h : n = 0
  · simpa only [HahnSeries.coeff_add, HahnSeries.coeff_neg, HahnSeries.coeff_one, if_pos h]
      using (show (-1 : F) + (-1 : F) = 1 by decide)
  · simp [HahnSeries.coeff_add, HahnSeries.coeff_neg, HahnSeries.coeff_one, h]

private theorem zmod_two_cases : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide

private theorem twist_zero (x : L) : twist 0 x = x := by
  ext n
  simp [twist_coeff, phase]

private theorem twist_uniformizer : twist 1 uniformizer = -uniformizer := by
  ext n
  by_cases h : n = 1
  · subst n
    simp [twist_coeff, uniformizer, HahnSeries.coeff_neg, phase]
  · simp [twist_coeff, uniformizer, HahnSeries.coeff_neg, h]

private theorem witness_fixed (g : C₂) : galoisRep K L (galEquiv g) witness = witness := by
  have ha : galUnit (galEquiv g) (-1) = -1 := by
    apply Units.ext
    change galEquiv g (-1) = -1
    simp
  unfold witness
  rw [gal_symbol, ha]
  rcases zmod_two_cases g.toAdd with hg | hg
  · have ht : galUnit (galEquiv g) tUnit = tUnit := by
      apply Units.ext
      rw [galUnit_coe, hg, twist_zero]
    rw [ht]
  · have ht : galUnit (galEquiv g) tUnit = (-1) * tUnit := by
      apply Units.ext
      rw [galUnit_coe, hg]
      simpa [tUnit] using twist_uniformizer
    rw [ht, symbol_mul_right, symbol_neg_one_neg_one, zero_add]

private theorem tame_witness : tame witness = 1 := by
  change tame (symbol (-1 : Lˣ) tUnit) = 1
  rw [tame_symbol]
  have hu : (tUnit : L).order = 1 := HahnSeries.order_single one_ne_zero
  have hl : (tUnit : L).leadingCoeff = 1 := HahnSeries.leadingCoeff_of_single
  simp only [tamePair, ord₂, lc₂, Units.coe_neg_one, HahnSeries.order_neg,
    HahnSeries.order_one, HahnSeries.leadingCoeff_neg, HahnSeries.leadingCoeff_one, hu, hl]
  decide

private def valueHom : ZMod 2 →+ K₂ L :=
  ZMod.lift 2 ⟨zmultiplesHom (K₂ L) witness, by
    change (2 : ℤ) • witness = 0
    simpa only [two_zsmul] using witness_add_self⟩

private theorem valueHom_one : valueHom 1 = witness := by
  change valueHom ((1 : ℤ) : ZMod 2) = witness
  rw [valueHom, ZMod.lift_coe]
  exact one_zsmul _

private def cocycle (σ : L ≃ₐ[K] L) : K₂ L :=
  valueHom (galEquiv.symm σ).toAdd

private theorem cocycle_mul (σ τ : L ≃ₐ[K] L) :
    cocycle (σ * τ) = galoisRep K L σ (cocycle τ) + cocycle σ := by
  have hfix : galoisRep K L σ (cocycle τ) = cocycle τ := by
    obtain ⟨g, rfl⟩ := galEquiv.surjective σ
    unfold cocycle
    rcases zmod_two_cases (galEquiv.symm τ).toAdd with he | he
    · rw [he, map_zero, map_zero]
    · rw [he, valueHom_one, witness_fixed]
  rw [hfix]
  unfold cocycle
  rw [map_mul]
  change valueHom ((galEquiv.symm σ).toAdd + (galEquiv.symm τ).toAdd) = _
  rw [map_add, add_comm]

-- Transport symbols along the field isomorphisms used for universe lifting.
private def mapK₂ {E E' : Type*} [Field E] [Field E'] (f : E →+* E') :
    K₂ E →ₗ[ℤ] K₂ E' := by
  let φ := (Units.map f.toMonoidHom).toAdditive.toIntLinearMap
  refine Submodule.mapQ _ _ (TensorProduct.map φ φ) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, hab, rfl⟩
  change TensorProduct.map φ φ (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b) ∈ steinbergRelations E'
  rw [TensorProduct.map_tmul]
  apply Submodule.subset_span
  refine ⟨Units.map f.toMonoidHom a, Units.map f.toMonoidHom b, ?_, rfl⟩
  change f (a : E) + f (b : E) = 1
  rw [← map_add, hab, map_one]

private theorem mapK₂_symbol {E E' : Type*} [Field E] [Field E'] (f : E →+* E') (a b : Eˣ) :
    mapK₂ f (symbol a b) = symbol (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) := by
  change (steinbergRelations E').mkQ
    (TensorProduct.map (Units.map f.toMonoidHom).toAdditive.toIntLinearMap
      (Units.map f.toMonoidHom).toAdditive.toIntLinearMap
      (Additive.ofMul a ⊗ₜ[ℤ] Additive.ofMul b)) = _
  rw [TensorProduct.map_tmul]
  rfl

private theorem mapK₂_action {D E D' E' : Type*}
    [Field D] [Field E] [Algebra D E] [Field D'] [Field E'] [Algebra D' E']
    (f : E →+* E') (σ : E ≃ₐ[D] E) (τ : E' ≃ₐ[D'] E')
    (hf : ∀ x, f (σ x) = τ (f x)) (z : K₂ E) :
    mapK₂ f (galoisRep D E σ z) = galoisRep D' E' τ (mapK₂ f z) := by
  have he : (mapK₂ f).comp (galoisRep D E σ) =
      (galoisRep D' E' τ).comp (mapK₂ f) := by
    apply symbol_hom_ext
    intro a b
    simp only [LinearMap.comp_apply, gal_symbol, mapK₂_symbol]
    apply congrArg₂ symbol
    · apply Units.ext
      exact hf (a : E)
    · apply Units.ext
      exact hf (b : E)
  exact LinearMap.congr_fun he z

universe u v

private abbrev LiftK := ULift.{u} K
private abbrev LiftL := ULift.{v} L

private def downK : LiftK.{u} ≃+* K := ULift.ringEquiv
private def downL : LiftL.{v} ≃+* L := ULift.ringEquiv

private instance liftedAlgebra : Algebra LiftK.{u} LiftL.{v} :=
  ((downL.symm.toRingHom.comp (algebraMap K L)).comp downK.toRingHom).toAlgebra

private instance liftedFinite : FiniteDimensional LiftK.{u} LiftL.{v} := by
  apply RingHom.finite_algebraMap.mp
  change ((downL.symm.toRingHom.comp (algebraMap K L)).comp downK.toRingHom).Finite
  have hfin : (algebraMap K L).Finite := RingHom.finite_algebraMap.mpr inferInstance
  exact (downL.symm.finite.comp hfin).comp downK.finite

private instance liftedGalois : IsGalois LiftK.{u} LiftL.{v} :=
  IsGalois.of_equiv_equiv (f := downK.symm) (g := downL.symm) (by ext x; rfl)

private def downAut : (LiftL.{v} ≃ₐ[LiftK.{u}] LiftL.{v}) →* (L ≃ₐ[K] L) where
  toFun σ := AlgEquiv.ofRingEquiv
    (f := downL.symm.trans (σ.toRingEquiv.trans downL))
    (fun a => congrArg ULift.down (σ.commutes (ULift.up a)))
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

private def upAut (σ : L ≃ₐ[K] L) : LiftL.{v} ≃ₐ[LiftK.{u}] LiftL.{v} :=
  AlgEquiv.ofRingEquiv
    (f := downL.trans (σ.toRingEquiv.trans downL.symm))
    (fun a => congrArg ULift.up (σ.commutes a.down))

private def liftedCocycle (σ : LiftL.{v} ≃ₐ[LiftK.{u}] LiftL.{v}) : K₂ LiftL.{v} :=
  mapK₂ downL.symm.toRingHom (cocycle (downAut σ))

private theorem liftedCocycle_isCocycle :
    letI : SMul (LiftL.{v} ≃ₐ[LiftK.{u}] LiftL.{v}) (K₂ LiftL.{v}) :=
      ⟨fun σ z => galoisRep LiftK LiftL σ z⟩
    groupCohomology.IsCocycle₁ (fun σ : LiftL.{v} ≃ₐ[LiftK.{u}] LiftL.{v} => liftedCocycle σ) := by
  intro σ τ
  change liftedCocycle (σ * τ) =
    galoisRep LiftK LiftL σ (liftedCocycle τ) + liftedCocycle σ
  unfold liftedCocycle
  rw [map_mul, cocycle_mul, map_add, mapK₂_action _ (downAut σ) σ (fun _ => rfl)]

private theorem liftedCocycle_notCoboundary :
    letI : SMul (LiftL.{v} ≃ₐ[LiftK.{u}] LiftL.{v}) (K₂ LiftL.{v}) :=
      ⟨fun σ z => galoisRep LiftK LiftL σ z⟩
    ¬ groupCohomology.IsCoboundary₁
      (fun σ : LiftL.{v} ≃ₐ[LiftK.{u}] LiftL.{v} => liftedCocycle σ) := by
  rintro ⟨x, hx⟩
  let g : C₂ := Multiplicative.ofAdd 1
  let σ := galEquiv g
  let σUp : LiftL.{v} ≃ₐ[LiftK.{u}] LiftL.{v} := upAut σ
  have hh := congrArg (fun z => tame (mapK₂ downL.toRingHom z)) (hx σUp)
  change tame (mapK₂ downL.toRingHom (galoisRep LiftK.{u} LiftL.{v} σUp x - x)) =
    tame (mapK₂ downL.toRingHom (liftedCocycle σUp)) at hh
  rw [map_sub, mapK₂_action _ σUp σ (fun _ => rfl), map_sub, tame_invariant, sub_self] at hh
  have hσ : downAut σUp = σ := by ext x; rfl
  rw [liftedCocycle, hσ, cocycle, MulEquiv.symm_apply_apply] at hh
  change 0 = tame (mapK₂ downL.toRingHom (mapK₂ downL.symm.toRingHom (valueHom 1))) at hh
  rw [valueHom_one] at hh
  have hw : mapK₂ downL.toRingHom (mapK₂ downL.symm.toRingHom witness) = witness := by
    unfold witness
    rw [mapK₂_symbol, mapK₂_symbol]
    apply congrArg₂ symbol <;> (apply Units.ext; rfl)
  rw [hw, tame_witness] at hh
  exact zero_ne_one hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300655.main) := by
  intro h
  have hc := @h LiftK LiftL inferInstance inferInstance liftedAlgebra liftedFinite liftedGalois
    liftedCocycle liftedCocycle_isCocycle
  exact liftedCocycle_notCoboundary hc

import OMAStatements.S_mo_129993

/- For every algebraically closed field k of characteristic zero and every
finite extension K of k(t) with the compatible k-algebra and k[t]-algebra
structures, assume K admits no k-algebra isomorphism from k(t) or from the
function field of any elliptic Weierstrass curve over k. For every place w
of K over k such that t belongs to the valuation ring of every place v ≠ w,
every p ∈ ℕ with p = 2 or p = 3, and every B ∈ ℕ, let R be the integral
closure of k[t] in K. The crux is that the ideal classes of all nonzero
ideals I of R with dim_k(R/I) ≤ B and I^p principal form a finite set. -/


open WeierstrassCurve

namespace OMA.S_mo_129993

private theorem finite_changes {L : Type*} [Field L] [CharZero L]
    (W V : WeierstrassCurve L) (hW : W.Δ ≠ 0) :
    Finite {C : VariableChange L // C • W = V} := by
  classical
  let f (C : {C : VariableChange L // C • W = V}) :
      Polynomial.nthRootsFinset 12 (V.Δ / W.Δ) :=
    ⟨↑C.val.u⁻¹, (Polynomial.mem_nthRootsFinset (by decide) _).mpr <|
        (eq_div_iff hW).mpr ((W.variableChange_Δ C.val).symm.trans (congrArg WeierstrassCurve.Δ C.property))⟩
  refine Finite.of_injective f ?_
  intro C D h
  have hi : (↑C.val.u⁻¹ : L) = ↑D.val.u⁻¹ := congrArg Subtype.val h
  have hu : C.val.u = D.val.u := inv_injective (Units.ext hi)
  have hCD := C.property.trans D.property.symm
  have h1 := congrArg WeierstrassCurve.a₁ hCD
  have h2 := congrArg WeierstrassCurve.a₂ hCD
  have h3 := congrArg WeierstrassCurve.a₃ hCD
  simp only [variableChange_a₁, hu, mul_right_inj' (Units.ne_zero _)] at h1
  have hs : C.val.s = D.val.s := by linear_combination h1 / 2
  simp only [variableChange_a₂, hu, hs, mul_right_inj' (pow_ne_zero _ (Units.ne_zero _))] at h2
  have hr : C.val.r = D.val.r := by linear_combination h2 / 3
  simp only [variableChange_a₃, hu, hr, mul_right_inj' (pow_ne_zero _ (Units.ne_zero _))] at h3
  have ht : C.val.t = D.val.t := by linear_combination h3 / 2
  exact Subtype.ext (VariableChange.ext hu hr hs ht)

private theorem descends_change {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (C : VariableChange L)
    (h : ∀ σ : L ≃ₐ[K] L, C.map σ.toRingEquiv.toRingHom = C) :
    ∃ B : VariableChange K, B.map (algebraMap K L) = C := by
  have desc (f : VariableChange L → L)
      (hf : ∀ σ : L ≃ₐ[K] L, f (C.map σ.toRingEquiv.toRingHom) = σ (f C)) :
      ∃ x : K, algebraMap K L x = f C :=
    (IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ =>
      (hf σ).symm.trans (congrArg f (h σ))
  obtain ⟨u, hu⟩ := desc (fun B => (B.u : L)) (fun _ => rfl)
  obtain ⟨r, hr⟩ := desc VariableChange.r (fun _ => rfl)
  obtain ⟨s, hs⟩ := desc VariableChange.s (fun _ => rfl)
  obtain ⟨t, ht⟩ := desc VariableChange.t (fun _ => rfl)
  have hne : u ≠ 0 := fun h0 => C.u.ne_zero (by simpa [h0] using hu.symm)
  exact ⟨⟨Units.mk0 u hne, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

private abbrev isoClass {K : Type*} [Field K] (E : WeierstrassCurve K) :=
  Quotient.mk (MulAction.orbitRel (VariableChange K) (WeierstrassCurve K)) E

private theorem finite_forms {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (W : WeierstrassCurve L) (hW : W.Δ ≠ 0) :
    (isoClass '' {E : WeierstrassCurve K | ∃ C : VariableChange L,
      C • E.map (algebraMap K L) = W}).Finite := by
  classical
  let A := isoClass '' {E : WeierstrassCurve K | ∃ C : VariableChange L,
      C • E.map (algebraMap K L) = W}
  have pick (x : A) : ∃ (E : WeierstrassCurve K) (C : VariableChange L),
      isoClass E = x.val ∧ C • E.map (algebraMap K L) = W := by
    obtain ⟨E, ⟨C, hc⟩, he⟩ := x.property
    exact ⟨E, C, he, hc⟩
  choose E C he hc using pick
  let g (σ : L ≃ₐ[K] L) := VariableChange.mapHom σ.toRingEquiv.toRingHom
  let T (σ : L ≃ₐ[K] L) := {B : VariableChange L // B • W = W.map σ.toRingEquiv.toRingHom}
  haveI (σ : L ≃ₐ[K] L) : Finite (T σ) := finite_changes W _ hW
  let f (x : A) (σ : L ≃ₐ[K] L) : T σ :=
    ⟨g σ (C x) * (C x)⁻¹, by
      rw [mul_smul, ← hc x, inv_smul_smul]
      change ((C x).map _) • ((E x).map (algebraMap K L)) = _
      have hE : ((E x).map (algebraMap K L)).map σ.toRingEquiv.toRingHom =
          (E x).map (algebraMap K L) := (E x).map_baseChange σ.toAlgHom
      rw [← WeierstrassCurve.map_variableChange, hE]⟩
  refine Finite.of_injective f ?_
  intro x y hxy
  have hfix (σ : L ≃ₐ[K] L) :
      ((C x)⁻¹ * C y).map σ.toRingEquiv.toRingHom = (C x)⁻¹ * C y := by
    have eq : g σ (C x) * (C x)⁻¹ = g σ (C y) * (C y)⁻¹ :=
      congrArg Subtype.val (congrFun hxy σ)
    change g σ ((C x)⁻¹ * C y) = _
    rw [map_mul, map_inv]
    calc
      (g σ (C x))⁻¹ * g σ (C y) =
          (g σ (C x))⁻¹ * (g σ (C y) * (C y)⁻¹) * C y := by group
      _ = _ := by rw [← eq]; group
  obtain ⟨B, hB⟩ := descends_change _ hfix
  have hB' : B • E y = E x := by
    apply WeierstrassCurve.map_injective (algebraMap K L).injective
    change (B • E y).map (algebraMap K L) = (E x).map (algebraMap K L)
    rw [← WeierstrassCurve.map_variableChange, hB, mul_smul, hc y, ← hc x, inv_smul_smul]
  apply Subtype.ext
  rw [← he x, ← he y]
  exact Quotient.sound ⟨B, hB'⟩

private def regularOutside {k K : Type*} [Field k] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (z : K) : Prop :=
  ∀ v : Place k K, v ∉ S → z ∈ v.val

private def locallyTwelfth {k K : Type*} [Field k] [Field K] [Algebra k K]
    (S : Finset (Place k K)) (d : K) : Prop :=
  ∀ v : Place k K, v ∉ S → ∃ (u : Kˣ) (b : v.valˣ), (↑u : K) ^ 12 * d = v.val.subtype b.val

private theorem good_invariants {K : Type*} [Field K] (E : WeierstrassCurve K)
    [E.IsElliptic] (R : ValuationSubring K) (h : GoodAt E R) :
    E.j ∈ R ∧ ∃ (u : Kˣ) (b : Rˣ), (↑u : K) ^ 12 * E.Δ = R.subtype b.val := by
  obtain ⟨W, C, hW, hC⟩ := h
  letI : W.IsElliptic := ⟨hW⟩
  constructor
  · have hj : (C • E).j = (W.map R.subtype).j := by
      generalize_proofs at *
      congr
    rw [variableChange_j, map_j] at hj
    exact hj ▸ W.j.property
  · exact ⟨C.u⁻¹, hW.unit, (E.variableChange_Δ C).symm.trans
        ((congrArg WeierstrassCurve.Δ hC).trans (W.map_Δ R.subtype))⟩

private def mordellModel {L : Type*} [Field L] (p : L × L) : WeierstrassCurve L :=
  ⟨0, 0, 0, -p.1 / 48, -p.2 / 864⟩

private theorem normalized_model {K L : Type*} [Field K] [Field L] [CharZero L]
    [Algebra K L] (E : WeierstrassCurve K) [E.IsElliptic] (u : Lˣ)
    (hu : (↑u : L) ^ 12 = algebraMap K L E.Δ) :
    ∃ (p : L × L) (C : VariableChange L), p.1 ^ 3 - p.2 ^ 2 = 1728 ∧
      p.1 ^ 3 = algebraMap K L E.j ∧ C • E.map (algebraMap K L) = mordellModel p ∧
      (mordellModel p).Δ = 1 := by
  let F := E.map (algebraMap K L)
  let D : VariableChange L := ⟨u, 0, 0, 0⟩
  let V := D • F
  letI : Invertible (2 : L) := invertibleOfNonzero (by norm_num)
  letI : Invertible (3 : L) := invertibleOfNonzero (by norm_num)
  let W := V.toShortNF • V
  have hD : V.Δ = 1 := by
    change (D • F).Δ = 1
    rw [variableChange_Δ, show F.Δ = (u : L)^12 from (E.map_Δ _).trans hu.symm]
    change (↑u⁻¹ : L)^12 * (u : L)^12 = 1
    rw [← mul_pow, u.inv_mul, one_pow]
  have hu₁ : V.toShortNF.u = 1 := by change (1 : Lˣ) * 1 = 1; simp
  have hΔ : W.Δ = 1 := by
    change (V.toShortNF • V).Δ = 1
    rw [variableChange_Δ, hu₁, hD]
    simp
  have heq : W = mordellModel (W.c₄, W.c₆) := by
    ext
    · exact W.a₁_of_isShortNF
    · exact W.a₂_of_isShortNF
    · exact W.a₃_of_isShortNF
    · change W.a₄ = -W.c₄ / 48
      rw [c₄_of_isShortNF]; ring
    · change W.a₆ = -W.c₆ / 864
      rw [c₆_of_isShortNF]; ring
  refine ⟨(W.c₄, W.c₆), V.toShortNF * D, ?_, ?_, ?_, heq ▸ hΔ⟩
  · simpa only [hΔ, mul_one] using W.c_relation.symm
  · have hj : W.j = algebraMap K L E.j := by
      dsimp only [W, V, F]
      rw [variableChange_j, variableChange_j, map_j]
    simpa only [j, Units.val_inv_eq_inv_val, coe_Δ', hΔ, inv_one, one_mul] using hj
  · rw [mul_smul]
    exact heq

private def mordellPoints {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] (S : Finset (Place k K)) : Set (L × L) :=
  {p | p.1 ^ 3 - p.2 ^ 2 = 1728 ∧ ∃ z : K, z ∉ Set.range (algebraMap k K) ∧
    regularOutside S z ∧ p.1 ^ 3 = algebraMap K L z}

private def integersOutside {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) : Subalgebra k F where
  carrier := {x | regularOutside S x}
  zero_mem' := fun v _ => v.val.zero_mem
  one_mem' := fun v _ => v.val.one_mem
  add_mem' ha hb := fun v hv => v.val.add_mem _ _ (ha v hv) (hb v hv)
  mul_mem' ha hb := fun v hv => v.val.mul_mem _ _ (ha v hv) (hb v hv)
  algebraMap_mem' c := fun v _ => v.property.2 c

private theorem regular_of_pow {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) {x : F} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ integersOutside S) : x ∈ integersOutside S := by
  intro v hv
  apply (v.val.valuation_le_one_iff _).mp
  have hle := (v.val.valuation_le_one_iff _).mpr (h v hv)
  rw [map_pow] at hle
  exact le_of_not_gt fun hgt => (not_lt_of_ge hle) (one_lt_pow₀ hgt hn.ne')

private def localPower {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) (n : ℕ) (d : F) : Prop :=
  ∀ v : Place k F, v ∉ S → ∃ (u : Fˣ) (b : v.valˣ), (↑u : F) ^ n * d = v.val.subtype b.val

private def exceptional {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) : Set F :=
  {x | x ∉ Set.range (algebraMap k F) ∧ ∃ r : integersOutside S,
    r.val = x ∧ IsUnit r ∧ IsUnit (1-r)}

private theorem local_factor {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) (t z : F) (ht : t ∈ integersOutside S) (hz : z ≠ 0)
    (h : t * (1-t) = z^3) : localPower S 3 t := by
  intro v hv
  let a : v.val := ⟨t, ht v hv⟩
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with ha | hb
  · exact ⟨1, ha.unit, by simp [a]⟩
  · refine ⟨(Units.mk0 z hz)⁻¹, hb.unit⁻¹, ?_⟩
    have hb0 : 1-t ≠ 0 := by
      intro he
      rw [he, mul_zero] at h
      exact hz (pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp h.symm)
    have hval : (v.val.subtype hb.unit.val : F) = 1-t := rfl
    have hinv : (v.val.subtype (↑(hb.unit⁻¹) : v.val) : F) = (1-t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hval, ← map_mul, hb.unit.inv_mul, map_one]
    rw [hinv]
    change (z⁻¹)^3 * t = (1-t)⁻¹
    rw [inv_pow, ← h, mul_inv_rev]
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (h ▸ pow_ne_zero 3 hz)
    field_simp [ht0]

private theorem fermat_parameter {k F : Type*} [Field k] [Field F] [Algebra k F]
    [CharZero k] (A : Subalgebra k F) (ζ : k) (hz : ζ^2 + ζ + 1 = 0)
    (a b : A) (hab : a^3 + b^3 = 1) :
    ∃ r : A, IsUnit r ∧ IsUnit (1-r) ∧
      (a : F)^3 = ((r : F) + algebraMap k F ζ ^ 2)^3 /
        (((r : F) + algebraMap k F ζ ^ 2)^3 - ((r : F) + algebraMap k F ζ)^3) := by
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let e : A := algebraMap k A ζ
  have he : e^2 + e + 1 = 0 := by simpa [e] using congrArg (algebraMap k A) hz
  have he3 : e^3 = 1 := by linear_combination (e-1)*he
  let u := a+b
  let v := a+e*b
  let w := a+e^2*b
  have prod : u*v*w = 1 := by
    dsimp [u,v,w]
    linear_combination hab + (a^2*b+a*b^2*e)*he + b^3*he3
  have hUnits := IsUnit.mul_iff.mp ((IsUnit.mul_iff.mp (prod ▸ isUnit_one)).1)
  have hu : IsUnit u := hUnits.1
  have hv : IsUnit v := hUnits.2
  have hw : IsUnit w := (IsUnit.mul_iff.mp (prod ▸ isUnit_one)).2
  have ee : IsUnit e := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (he3 ▸ isUnit_one)
  let r : A := -e*v*↑hu.unit⁻¹
  have hru : r*u = -e*v := by
    change -e*v* ↑hu.unit⁻¹ * ↑hu.unit = -e*v
    rw [mul_assoc, hu.unit.inv_mul, mul_one]
  have hsum : u + e*v + e^2*w = 0 := by
    dsimp [u,v,w]
    linear_combination (a+b)*he + b*e*he3
  refine ⟨r, (ee.neg.mul hv).mul hu.unit⁻¹.isUnit, ?_, ?_⟩
  · suffices H : IsUnit ((1-r)*u) from (IsUnit.mul_iff.mp H).1
    have : (1-r)*u = -(e^2)*w := by linear_combination hsum - hru
    rw [this]
    exact (ee.pow 2).neg.mul hw
  · let e' := algebraMap k F ζ
    have he' : e'^2 + e' + 1 = 0 := by simpa [e'] using congrArg (algebraMap k F) hz
    have hd : e'^2-e' ≠ 0 := by
      intro h
      have : e' * (e'-1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h0 | h1
      · simp [h0] at he'
      · have h1' : e' = 1 := sub_eq_zero.mp h1
        norm_num [h1'] at he'
    have hu0 : (u : F) ≠ 0 := by exact_mod_cast hu.ne_zero
    have ce : (e : F) = e' := rfl
    have hru' : (r : F)*(u : F) = -e' * ((a : F)+e'*(b : F)) := congrArg Subtype.val hru
    have hab' : (a : F)^3 + (b : F)^3 = 1 := congrArg Subtype.val hab
    have h1 : ((r : F)+e'^2)*(u : F) = (e'^2-e')*(a : F) := by
      change ((r : F)+e'^2)*((a : F)+(b : F)) = _
      change (r : F)*((a : F)+(b : F)) = _ at hru'
      linear_combination hru'
    have h2 : ((r : F)+e')*(u : F) = -(e'^2-e')*(b : F) := by
      change ((r : F)+e')*((a : F)+(b : F)) = _
      change (r : F)*((a : F)+(b : F)) = _ at hru'
      linear_combination hru'
    have hden : (((r : F)+e'^2)^3-((r : F)+e')^3)*(u : F)^3 = (e'^2-e')^3 := by
      rw [sub_mul, ← mul_pow, ← mul_pow, h1, h2]
      linear_combination (e'^2-e')^3 * hab'
    have hne := left_ne_zero_of_mul (hden ▸ pow_ne_zero 3 hd)
    apply (eq_div_iff hne).mpr
    apply mul_right_cancel₀ (pow_ne_zero 3 hu0)
    rw [mul_assoc, hden]
    change (a : F)^3 * (e'^2-e')^3 = ((r : F)+e'^2)^3*(u : F)^3
    rw [← mul_pow, ← mul_pow, h1, mul_comm]



private def cubicParameters {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) : Set F :=
  {t | t ∉ Set.range (algebraMap k F) ∧ t ∈ integersOutside S ∧
    ∃ z : F, z ≠ 0 ∧ t*(1-t) = z^3}

private theorem finite_parameters {k F L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    (S : Finset (Place k F)) (T : Finset (Place k L))
    (hreg : ∀ x ∈ integersOutside S, algebraMap F L x ∈ integersOutside T)
    (hroot : ∀ d : F, d ≠ 0 → localPower S 3 d → ∃ u : Lˣ, (u : L)^3 = algebraMap F L d)
    (hexc : (exceptional T).Finite) : (cubicParameters S).Finite := by
  classical
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : k) (by decide : 0 < 2)
  let ζ := (s-1)/2
  have hz : ζ^2 + ζ + 1 = 0 := by dsimp [ζ]; linear_combination hs / 4
  let param (r : L) :=
    (r+algebraMap k L ζ^2)^3 / ((r+algebraMap k L ζ^2)^3-(r+algebraMap k L ζ)^3)
  apply (Set.Finite.of_finite_image (f := algebraMap F L) ?_ (algebraMap F L).injective.injOn)
  apply (hexc.image param).subset
  rintro _ ⟨t, ⟨ht, htreg, z, hz0, he⟩, rfl⟩
  have ht0 := left_ne_zero_of_mul (he ▸ pow_ne_zero 3 hz0)
  have ht1 := right_ne_zero_of_mul (he ▸ pow_ne_zero 3 hz0)
  obtain ⟨a, ha⟩ := hroot t ht0 (local_factor S t z htreg hz0 he)
  have hreg1 := (integersOutside S).sub_mem (integersOutside S).one_mem htreg
  obtain ⟨b, hb⟩ := hroot (1-t) ht1 (local_factor S (1-t) z hreg1 hz0 (by
    rw [sub_sub_cancel, mul_comm]; exact he))
  let a' : integersOutside T := ⟨(a : L), regular_of_pow T (by decide : 0 < 3) (ha ▸ hreg t htreg)⟩
  let b' : integersOutside T := ⟨(b : L), regular_of_pow T (by decide : 0 < 3) (hb ▸ hreg _ hreg1)⟩
  have hab : a'^3+b'^3 = 1 := by
    apply Subtype.ext
    change (a : L)^3+(b : L)^3=1
    rw [ha, hb, ← map_add, add_sub_cancel, map_one]
  obtain ⟨r, hr, hr1, hpar⟩ := fermat_parameter _ ζ hz a' b' hab
  change (a : L)^3 = param (r : L) at hpar
  rw [ha] at hpar
  refine ⟨r.val, ⟨?_, r, rfl, hr, hr1⟩, hpar.symm⟩
  rintro ⟨c, hc⟩
  apply ht
  let val := (c+ζ^2)^3 / ((c+ζ^2)^3-(c+ζ)^3)
  refine ⟨val, (algebraMap F L).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply, hpar, ← hc]
  simp [param, val]

private def integralMordell {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) : Set (F × F) :=
  {p | p.1^3-p.2^2=1728 ∧ p.2 ∉ Set.range (algebraMap k F) ∧
    p.1 ∈ integersOutside S ∧ p.2 ∈ integersOutside S}

private theorem finite_integralMordell {k F : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field F] [Algebra k F] (S : Finset (Place k F)) (hp : (cubicParameters S).Finite) :
    (integralMordell S).Finite := by
  classical
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (-1728 : k) (by decide : 0 < 2)
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq (6912 : k) (by decide : 0 < 3)
  let D := algebraMap k F d
  let Q := algebraMap k F q
  have hD : D^2 = -1728 := by simpa [D, map_ofNat] using congrArg (algebraMap k F) hd
  have hQ : Q^3 = 6912 := by simpa [Q, map_ofNat] using congrArg (algebraMap k F) hq
  have hd0 : D ≠ 0 := by intro h; norm_num [h] at hD
  have hq0 : Q ≠ 0 := by intro h; norm_num [h] at hQ
  apply Set.Finite.of_finite_fibers (fun p : F × F => p.2)
  · apply (hp.image fun t => D*(2*t-1)).subset
    rintro _ ⟨⟨x,y⟩, ⟨hxy, hy, hxreg, hyreg⟩, rfl⟩
    change x^3-y^2=1728 at hxy
    let t := (1+y/D)/2
    have hty : D*(2*t-1)=y := by dsimp [t]; field_simp [hd0] <;> ring
    refine ⟨t, ⟨?_, ?_, x/Q, ?_, ?_⟩, hty⟩
    · rintro ⟨c, hc⟩
      exact hy ⟨d*(2*c-1), by simpa [D, hc, map_ofNat] using hty⟩
    · have hi : D⁻¹ ∈ integersOutside S := by
        simpa [D] using (integersOutside S).algebraMap_mem d⁻¹
      have hi2 : (2 : F)⁻¹ ∈ integersOutside S := by
        simpa [map_ofNat] using (integersOutside S).algebraMap_mem (2 : k)⁻¹
      simpa only [t, div_eq_mul_inv] using
        (integersOutside S).mul_mem ((integersOutside S).add_mem (integersOutside S).one_mem
          ((integersOutside S).mul_mem hyreg hi)) hi2
    · apply div_ne_zero _ hq0
      intro h
      have : y^2 = D^2 := by linear_combination -hxy - hD + x^2*h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with e|e
      · exact hy ⟨d, e.symm⟩
      · exact hy ⟨-d, by rw [map_neg]; exact e.symm⟩
    · calc
        t*(1-t) = (D^2-y^2)/(4*D^2) := by dsimp [t]; field_simp [hd0] <;> ring
        _ = (x/Q)^3 := by rw [div_pow, hQ, hD]; linear_combination hxy / (-6912)
  · rintro y ⟨⟨x,z⟩, _, rfl⟩
    apply (((Polynomial.nthRootsFinset 3 (1728+z^2)).finite_toSet).prod
      (Set.finite_singleton z)).subset
    rintro ⟨a,b⟩ ⟨h, hb⟩
    change b = z at hb
    subst b
    exact ⟨(Polynomial.mem_nthRootsFinset (by decide) _).mpr (by linear_combination h.1), rfl⟩


private theorem finite_valuation_image {k F : Type*} [Field k] [Field F] [Algebra k F]
    (R : Place k F) (V : Submodule k F) [FiniteDimensional k V] :
    (R.val.valuation '' (V : Set F)).Finite := by
  classical
  let w := R.val.valuation
  let S := {γ : R.val.ValueGroup | γ ≠ 0 ∧ ∃ x : V, w x = γ}
  let U (γ : S) : Submodule k V :=
    { carrier := {x | w x < γ.val}
      zero_mem' := by simpa [w] using pos_iff_ne_zero.mpr γ.property.1
      add_mem' := fun hx hy => (w.map_add _ _).trans_lt (max_lt hx hy)
      smul_mem' := by
        intro c x hx
        change w (c • (x:F)) < γ.val
        rw [Algebra.smul_def]
        rw [map_mul]
        have hc : w (algebraMap k F c) ≤ 1 := (R.val.valuation_le_one_iff _).mpr (R.property.2 c)
        exact (mul_le_of_le_one_left' hc).trans_lt hx }
  let f (γ : S) : Fin (Module.finrank k V + 1) :=
    ⟨Module.finrank k (U γ), Nat.lt_succ_of_le (U γ).finrank_le⟩
  have hlt (γ δ : S) (h : γ.val < δ.val) : f γ < f δ := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (fun x hx => lt_trans hx h) ?_
    obtain ⟨x, hx⟩ := γ.property.2
    intro H
    have hxδ : w x < δ.val := hx ▸ h
    have hxγ : w x < γ.val := H hxδ
    exact hxγ.ne hx
  have hfin : S.Finite := Finite.of_injective f (fun a b he => by
    apply Subtype.ext
    exact le_antisymm (le_of_not_gt fun h => (hlt b a h).ne he.symm)
      (le_of_not_gt fun h => (hlt a b h).ne he))
  apply (hfin.insert 0).subset
  rintro _ ⟨x, hx, rfl⟩
  by_cases hz : w x = 0
  · exact Or.inl hz
  · exact Or.inr ⟨hz, ⟨x,hx⟩, rfl⟩

private theorem exceptional_of_logarithms {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) (D : Derivation k F F)
    (hD : ∀ x, D x = 0 → x ∈ Set.range (algebraMap k F))
    (V : Submodule k F) [FiniteDimensional k V]
    (hlog : ∀ u : (integersOutside S)ˣ, D ((u : integersOutside S) : F) /
      ((u : integersOutside S) : F) ∈ V)
    (hc : ∀ (a b : (integersOutside S)ˣ),
      (∀ v ∈ S, v.val.valuation ((a : integersOutside S) : F) =
        v.val.valuation ((b : integersOutside S) : F)) →
      ∃ c : k, ((a : integersOutside S) : F) = algebraMap k F c * ((b : integersOutside S) : F)) :
    (exceptional S).Finite := by
  classical
  let values (v : S) := v.val.val.valuation '' (V : Set F)
  let ratios (v : S) := Set.image2 (· / ·) (values v) (values v)
  haveI (v : S) : Finite (ratios v) := (finite_valuation_image v.val V).image2 _ (finite_valuation_image v.val V)
  have repr (x : exceptional S) : ∃ A ∈ V, ∃ B ∈ V, x.val = B/(B-A) ∧ 1-x.val = -A/(B-A) := by
    obtain ⟨hn, r, hr, h1, h2⟩ := x.property
    let t := x.val
    have ht : t ≠ 0 := fun h => hn ⟨0, (map_zero _).trans h.symm⟩
    have ht1 : 1-t ≠ 0 := by
      intro h; exact hn ⟨1, (map_one _).trans (sub_eq_zero.mp h)⟩
    have hd : D t ≠ 0 := fun h => hn (hD _ h)
    let A := D t/t
    let B := D (1-t)/(1-t)
    have hA : A ∈ V := by simpa only [A, t, IsUnit.unit_spec, hr] using hlog h1.unit
    have hB : B ∈ V := by simpa only [B, t, IsUnit.unit_spec, Subalgebra.coe_sub,
      Subalgebra.coe_one, hr] using hlog h2.unit
    refine ⟨A,hA,B,hB,?_⟩
    have hdiff : B-A = -D t/(t*(1-t)) := by
      dsimp [A,B]; rw [map_sub, D.map_one_eq_zero]; field_simp; ring
    change t = B/(B-A) ∧ 1-t = -A/(B-A)
    rw [hdiff]
    dsimp [A,B]; rw [map_sub, D.map_one_eq_zero]
    constructor <;> field_simp [ht,ht1,hd] <;> ring
  have hmem (v : S) {a b : F} (ha : a ∈ V) (hb : b ∈ V) :
      v.val.val.valuation (a/b) ∈ ratios v :=
    ⟨_, ⟨a,ha,rfl⟩, _, ⟨b,hb,rfl⟩, (map_div₀ _ _ _).symm⟩
  have hpair (x : exceptional S) (v : S) : v.val.val.valuation x.val ∈ ratios v ∧
      v.val.val.valuation (1-x.val) ∈ ratios v := by
    obtain ⟨A,hA,B,hB,hx,hy⟩ := repr x
    exact ⟨hx ▸ hmem v hB (V.sub_mem hB hA), hy ▸ hmem v (V.neg_mem hA) (V.sub_mem hB hA)⟩
  let f (x : exceptional S) (v : S) : ratios v × ratios v :=
    (⟨v.val.val.valuation x.val, (hpair x v).1⟩,
      ⟨v.val.val.valuation (1-x.val), (hpair x v).2⟩)
  refine Finite.of_injective f ?_
  intro x y he
  obtain ⟨hnx, a, ha, hua, hva⟩ := x.property
  obtain ⟨hny, b, hb, hub, hvb⟩ := y.property
  have prof (v : Place k F) (hv : v ∈ S) :
      v.val.valuation x.val = v.val.valuation y.val ∧
        v.val.valuation (1-x.val) = v.val.valuation (1-y.val) :=
    ⟨congrArg (fun z => (z.1 : v.val.ValueGroup)) (congrFun he ⟨v,hv⟩),
     congrArg (fun z => (z.2 : v.val.ValueGroup)) (congrFun he ⟨v,hv⟩)⟩
  obtain ⟨c,hc'⟩ := hc hua.unit hub.unit (by simpa [ha,hb] using fun v hv => (prof v hv).1)
  obtain ⟨d,hd'⟩ := hc hva.unit hvb.unit (by simpa [ha,hb] using fun v hv => (prof v hv).2)
  change (a : F) = algebraMap k F c * (b : F) at hc'
  change 1-(a : F) = algebraMap k F d * (1-(b : F)) at hd'
  rw [ha,hb] at hc' hd'
  apply Subtype.ext
  by_cases hcd : c=d
  · rw [hcd] at hc'
    have hd1 : algebraMap k F d = 1 := by linear_combination -hd' - hc'
    simpa [hd1] using hc'
  · exfalso
    apply hny
    refine ⟨(1-d)/(c-d), ?_⟩
    rw [map_div₀, map_sub, map_one, map_sub]
    apply (div_eq_iff (sub_ne_zero.mpr ((algebraMap k F).injective.ne hcd))).mpr
    linear_combination hd' + hc'



private theorem exceptional_of_generators {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F)) (D : Derivation k F F)
    (hD : ∀ x, D x = 0 → x ∈ Set.range (algebraMap k F))
    (hglob : ∀ x : F, (∀ v : Place k F, x ∈ v.val) → x ∈ Set.range (algebraMap k F))
    (G : Finset (integersOutside S)ˣ)
    (hg : ∀ a : (integersOutside S)ˣ, ∃ b ∈ Subgroup.closure (G : Set (integersOutside S)ˣ), ∃ c : k,
      ((a : integersOutside S) : F) = algebraMap k F c * ((b : integersOutside S) : F)) :
    (exceptional S).Finite := by
  classical
  let A := integersOutside S
  let i : Aˣ →* Fˣ := Units.map (A.val.toRingHom.toMonoidHom)
  let f (u : Aˣ) : F := (i u).val
  have hf (a : Aˣ) : f a ≠ 0 := (i a).ne_zero
  let log (a : Aˣ) := D (f a) / f a
  let V := Submodule.span k (log '' (G : Set _))
  letI : FiniteDimensional k V := Module.Finite.span_of_finite _ (G.finite_toSet.image log)
  have hm (a b : Aˣ) : log (a*b) = log a + log b := by
    change D (f a*f b)/(f a*f b) = D (f a)/f a + D (f b)/f b
    rw [D.leibniz]; simp only [smul_eq_mul]; field_simp [hf]; ring
  have h1 : log 1 = 0 := by change D 1 / 1 = 0; rw [D.map_one_eq_zero,zero_div]
  apply exceptional_of_logarithms S D hD V
  · intro u
    obtain ⟨b,hb,c,hc⟩ := hg u
    change f u = algebraMap k F c * f b at hc
    have h0 : algebraMap k F c ≠ 0 := left_ne_zero_of_mul (hc ▸ hf u)
    have hlog : log u = log b := by
      change D (f u) / f u = D (f b) / f b
      rw [hc,D.leibniz,D.map_algebraMap]; simp only [smul_eq_mul,mul_zero,add_zero,zero_add]
      field_simp [h0,hf]
    change log u ∈ V
    rw [hlog]
    clear hc hlog
    induction hb using Subgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x,hx,rfl⟩
    | one => rw [h1]; exact V.zero_mem
    | mul x y _ _ hx hy => rw [hm]; exact V.add_mem hx hy
    | inv x _ hx =>
      have h := hm x x⁻¹
      rw [mul_inv_cancel,h1] at h
      rw [show log x⁻¹ = -log x by linear_combination -h]
      exact V.neg_mem hx
  · intro a b he
    have hreg (v : Place k F) : f a / f b ∈ v.val := by
      by_cases hv : v ∈ S
      · apply (v.val.valuation_le_one_iff _).mp
        rw [map_div₀, show v.val.valuation (f a) = v.val.valuation (f b) from he v hv,
          div_self ((map_ne_zero v.val.valuation).mpr (hf b))]
      · have h := (a*b⁻¹).val.property v hv
        change f (a*b⁻¹) ∈ v.val at h
        simpa [f,map_mul,map_inv,div_eq_mul_inv] using h
    obtain ⟨c,hc⟩ := hglob _ hreg
    exact ⟨c,(div_eq_iff (hf b)).mp hc.symm⟩



private theorem finite_profile_generators {U P : Type*} [Group U] [CommGroup P] [Group.FG P]
    (p : U →* P) : ∃ G : Finset U, ∀ a : U, ∃ b ∈ Subgroup.closure (G : Set U), p b = p a := by
  classical
  letI : Module.Finite ℤ (Additive P) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have hfg : p.range.FG := by
    rw [Subgroup.fg_iff_add_fg, ← AddSubgroup.toIntSubmodule_toAddSubgroup p.range.toAddSubgroup,
      ← Submodule.fg_iff_addSubgroup_fg]
    exact IsNoetherian.noetherian _
  obtain ⟨s,hs⟩ := hfg
  have hpre (x : s) : ∃ b, p b = x.val := by
    change x.val ∈ p.range
    rw [← hs]
    exact Subgroup.subset_closure x.property
  choose pre H using hpre
  let G := Finset.univ.image pre
  use G
  intro a
  have hle : p.range ≤ (Subgroup.closure (G : Set U)).map p := by
    rw [← hs, Subgroup.closure_le]
    intro x hx
    exact ⟨pre ⟨x,hx⟩,Subgroup.subset_closure (Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_univ _,rfl⟩),
      H ⟨x,hx⟩⟩
  exact hle (show p a ∈ p.range from ⟨a,rfl⟩)

private theorem unit_generators {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : Finset (Place k F))
    (hglob : ∀ x : F, (∀ v : Place k F, x ∈ v.val) → x ∈ Set.range (algebraMap k F)) :
    ∃ G : Finset (integersOutside S)ˣ,
    ∀ a : (integersOutside S)ˣ, ∃ b ∈ Subgroup.closure (G : Set (integersOutside S)ˣ), ∃ c : k,
      ((a : integersOutside S) : F) = algebraMap k F c * ((b : integersOutside S) : F) := by
  classical
  let A := integersOutside S
  let i := Units.map A.val.toRingHom.toMonoidHom
  let f (u : Aˣ) : F := (i u).val
  letI (v : S) : IsDiscreteValuationRing v.val.val := v.val.property.1
  let w (v : S) := (IsDiscreteValuationRing.maximalIdeal v.val.val).valuation F
  let p : Aˣ →* (S → Multiplicative ℤ) := MonoidHom.pi fun v =>
    WithZero.unitsWithZeroEquiv.toMonoidHom.comp ((Units.map (w v).toMonoidWithZeroHom.toMonoidHom).comp i)
  obtain ⟨G,hG⟩ := finite_profile_generators p
  refine ⟨G,fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := hG a
  refine ⟨b,hb,?_⟩
  have hreg (v : Place k F) : f a / f b ∈ v.val := by
    by_cases hv : v ∈ S
    · let v' : S := ⟨v,hv⟩
      have H := WithZero.unitsWithZeroEquiv.injective (congrFun he v')
      have H' : w v' (f b) = w v' (f a) := congrArg Units.val H
      obtain ⟨u,hu⟩ := IsDiscreteValuationRing.associated_of_valuation_eq (A := v'.val.val) (K := F) _ _ H'
      have heq : f a / f b = (u.val : F) := by
        apply (div_eq_iff (i b).ne_zero).mpr
        exact hu.symm
      rw [heq]
      exact u.val.property
    · have h := (a*b⁻¹).val.property v hv
      change f (a*b⁻¹) ∈ v.val at h
      simpa [f,map_mul,map_inv,div_eq_mul_inv] using h
  obtain ⟨c,hc⟩ := hglob _ hreg
  exact ⟨c,(div_eq_iff (i b).ne_zero).mp hc.symm⟩



private theorem common_roots.{v} {K : Type v} [Field K] [CharZero K] (G : Finset K) (n : ℕ) (hn : 0<n) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      ∀ d : K, d ≠ 0 → (∃ g ∈ G, ∃ b : K, d = g*b^n) →
      ∃ u : Lˣ, (u:L)^n = algebraMap K L d := by
  classical
  let f (g : K) := Polynomial.X ^ n - Polynomial.C g
  let P := ∏ g ∈ G, f g
  let L := P.SplittingField
  have split := Polynomial.SplittingField.splits P
  have sf (g : K) (hg : g ∈ G) : ((f g).map (algebraMap K L)).Splits := by
    apply (Polynomial.splits_prod_iff (s := G) (f := fun g => (f g).map (algebraMap K L)) ?_).mp _ g hg
    · intro i hi
      apply (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr
      exact Polynomial.X_pow_sub_C_ne_zero hn _ 
    · rw [← Polynomial.map_prod]; exact split
  refine ⟨L,inferInstance,inferInstance,inferInstance,{},?_⟩
  intro d hd h
  obtain ⟨g,hg,b,rfl⟩ := h
  obtain ⟨x,hx⟩ := (sf g hg).exists_eval_eq_zero (by
    apply Polynomial.degree_ne_of_natDegree_ne (n := 0)
    simpa [f, Polynomial.natDegree_X_pow_sub_C] using hn.ne')
  have hx' : x^n = algebraMap K L g := by simpa [f,sub_eq_zero] using hx
  have he : (x*algebraMap K L b)^n = algebraMap K L (g*b^n) := by simp [mul_pow,hx']
  have h0 : x*algebraMap K L b ≠ 0 := by
    intro hz
    rw [hz,zero_pow hn.ne'] at he
    exact ((map_ne_zero (algebraMap K L)).mpr hd) he.symm
  exact ⟨Units.mk0 _ h0, he⟩


private theorem transcendental_of_nonconstant {k L : Type*} [Field k] [Field L] [Algebra k L]
    [IsAlgClosed k] (x : L) (h : x ∉ Set.range (algebraMap k L)) : Transcendental k x := by
  intro hi
  haveI := IntermediateField.adjoin.finiteDimensional hi.isIntegral
  have he := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin k {x})
  exact h (he ▸ IntermediateField.subset_adjoin k {x} (Set.mem_singleton x) : x ∈ (⊥ : IntermediateField k L))

section
open IsDedekindDomain
private theorem downstairs_regular {k F L : Type*} [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (v : Place k F) (x : F) (hx : ∀ w : Place k L, algebraMap F L x ∈ w.val) :
    x ∈ v.val := by
  classical
  letI : IsDiscreteValuationRing v.val := v.property.1
  letI : Algebra v.val L := ((algebraMap F L).comp v.val.subtype).toAlgebra
  letI : IsScalarTower v.val F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let A := integralClosure v.val L
  letI : IsFractionRing A L := integralClosure.isFractionRing_of_finite_extension F L
  letI : IsDedekindDomain A := integralClosure.isDedekindDomain v.val F L
  have H (p : HeightOneSpectrum A) : p.valuation L (algebraMap F L x) ≤ 1 := by
    apply hx ⟨(p.valuation L).valuationSubring, inferInstance, ?_⟩
    intro c
    let b : v.val := ⟨algebraMap k F c,v.property.2 c⟩
    let a : A := algebraMap v.val A b
    change p.valuation L (algebraMap k L c) ≤ 1
    rw [IsScalarTower.algebraMap_apply k F L c]
    change p.valuation L (algebraMap A L a) ≤ 1
    exact p.valuation_le_one a
  obtain ⟨a,ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := A) L _ H
  have hi : IsIntegral v.val (algebraMap F L x) := ha ▸ a.property
  have hi' := (isIntegral_algebraMap_iff (R := v.val) (algebraMap F L).injective).mp hi
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi'
  exact hb ▸ b.property

private theorem valuation_above_dedekind {A L : Type*} [CommRing A] [IsDomain A]
    [IsDedekindDomain A] [Field L] [Algebra A L] [IsFractionRing A L]
    (w : ValuationSubring L) (hw : w ≠ ⊤) (h : ∀ a : A, algebraMap A L a ∈ w) :
    ∃ p : HeightOneSpectrum A, w = (p.valuation L).valuationSubring := by
  classical
  let f : A →+* w := (algebraMap A L).codRestrict w.toSubring h
  let P := (IsLocalRing.maximalIdeal w).comap f
  have unit_den (d : A) (hd : d ∉ P) : IsUnit (f d) := by
    simpa [P,Ideal.mem_comap,IsLocalRing.mem_maximalIdeal] using hd
  have divide (x : L) (a d : A) (hd : d ∉ P) (he : x * algebraMap A L d = algebraMap A L a) :
      x ∈ w := by
    obtain ⟨u,hu⟩ := unit_den d hd
    have hh : algebraMap A L d = ((u.val : w) : L) := congrArg Subtype.val hu.symm
    have hne : (u.val : L) ≠ 0 := (Units.map w.subtype.toMonoidHom u).ne_zero
    have hx : x = (f a : L) * (u⁻¹.val : L) := by
      change x = algebraMap A L a * (↑((Units.map w.subtype.toMonoidHom u)⁻¹) : L)
      rw [Units.val_inv_eq_inv_val, ← he, hh]
      change x = x * (u.val : L) * (u.val : L)⁻¹
      field_simp
    rw [hx]
    exact w.mul_mem _ _ (f a).property u⁻¹.val.property
  have hP : P ≠ ⊥ := by
    intro hb
    apply hw
    apply top_unique
    intro x _
    obtain ⟨a,d,hd,he⟩ := IsFractionRing.div_surjective A x
    have hne := nonZeroDivisors.ne_zero hd
    apply divide x a d (by simpa [hb] using hne)
    exact (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective A L)).mpr hne)).mp he.symm
  let p : HeightOneSpectrum A := ⟨P,inferInstance,hP⟩
  refine ⟨p,(ValuationSubring.eq_of_le_of_ne_top _ ?_ hw).symm⟩
  intro x hx
  obtain ⟨a,d,he⟩ := p.exists_primeCompl_mul_eq_of_integer x hx
  exact divide x a d d.property he

private theorem finite_above {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (v : Place k K) :
    {w : Place k L | ∀ a : v.val, algebraMap K L a ∈ w.val}.Finite := by
  classical
  letI : IsDiscreteValuationRing v.val := v.property.1
  letI : Algebra v.val L := ((algebraMap K L).comp v.val.subtype).toAlgebra
  letI : IsScalarTower v.val K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let A := integralClosure v.val L
  letI : IsFractionRing A L := integralClosure.isFractionRing_of_finite_extension K L
  letI : IsDedekindDomain A := integralClosure.isDedekindDomain v.val K L
  let m := IsLocalRing.maximalIdeal v.val
  have covers (p : HeightOneSpectrum A) : p.asIdeal ∈ m.primesOver A := by
    refine ⟨p.isPrime,⟨?_⟩⟩
    have hm : (p.under v.val).asIdeal.IsMaximal := inferInstance
    exact (IsLocalRing.eq_maximalIdeal hm).symm
  haveI : m.IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
  haveI : Module.IsTorsionFree v.val A := Module.isTorsionFree_iff_algebraMap_injective.mpr (by
    intro a b he
    exact Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val he)))
  haveI : Finite (m.primesOver A) := (IsDedekindDomain.primesOver_finite m A).to_subtype
  letI : Finite (HeightOneSpectrum A) := by
    let f (p : HeightOneSpectrum A) : m.primesOver A := ⟨p.asIdeal,covers p⟩
    apply Finite.of_injective f
    intro p q he; exact HeightOneSpectrum.ext (congrArg Subtype.val he)
  have hs := Set.finite_range (fun p : HeightOneSpectrum A => (p.valuation L).valuationSubring)
  apply (hs.preimage (f := fun w : Place k L => w.val) Subtype.val_injective.injOn).subset
  intro w hw
  have hn : w.val ≠ ⊤ := by
    rcases w with ⟨W,hW⟩
    change W ≠ ⊤
    rintro rfl
    exact hW.1.not_a_field' IsLocalRing.maximalIdeal_eq_bot
  have hA (a : A) : algebraMap A L a ∈ w.val := by
    letI : Algebra v.val w.val := ((algebraMap v.val L).codRestrict w.val.toSubring hw).toAlgebra
    letI : IsScalarTower v.val w.val L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hi : IsIntegral w.val (a.val : L) := a.property.tower_top
    obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    change a.val ∈ w.val
    rw [← hb]
    exact b.property
  obtain ⟨p,hp⟩ := valuation_above_dedekind w.val hn hA
  exact ⟨p,hp.symm⟩
private theorem lift_exceptional_places {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsScalarTower k K L] (S : Finset (Place k K)) :
    ∃ T : Finset (Place k L), ∀ x : K, (∀ v : Place k K, v ∉ S → x ∈ v.val) →
      ∀ w : Place k L, w ∉ T → algebraMap K L x ∈ w.val := by
  classical
  let T := S.biUnion fun v => (finite_above (L := L) v).toFinset
  refine ⟨T,?_⟩
  intro x hx w hw
  by_contra hn
  letI : IsDiscreteValuationRing w.val := w.property.1
  let W := (IsDiscreteValuationRing.maximalIdeal w.val).valuation L
  have hW (a : L) : W a ≤ 1 ↔ a ∈ w.val := by
    constructor
    · intro h
      obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
      exact hb ▸ b.property
    · intro h
      exact (IsDiscreteValuationRing.maximalIdeal w.val).valuation_le_one (⟨a,h⟩ : w.val)
  let V := W.comap (algebraMap K L)
  have hgt : 1 < V x := lt_of_not_ge fun h => hn ((hW _).mp h)
  letI : V.IsNontrivial := ⟨x,ne_of_gt (zero_lt_one.trans hgt),hgt.ne'⟩
  let v : Place k K := ⟨V.valuationSubring,inferInstance,fun c =>
    (hW _).mpr (by rw [← IsScalarTower.algebraMap_apply]; exact w.property.2 c)⟩
  have hv : v ∈ S := by
    by_contra hv
    exact (not_le_of_gt hgt) (hx v hv)
  apply hw
  apply Finset.mem_biUnion.mpr
  refine ⟨v,hv,((finite_above (L := L) v).mem_toFinset).mpr ?_⟩
  exact fun a => (hW _).mp a.property

private theorem poles_of_nonconstant {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
    (x : L) (h : x ∉ Set.range (algebraMap k L)) :
    {v : Place k L | x ∉ v.val}.Nonempty ∧ {v : Place k L | x ∉ v.val}.Finite := by
  classical
  have ht := transcendental_of_nonconstant x h
  let F := IntermediateField.adjoin k ({x} : Set L)
  let e : RatFunc k ≃ₐ[k] F := RatFunc.algEquivOfTranscendental x ht
  let y := IntermediateField.AdjoinSimple.gen k x
  let w := (RatFunc.inftyValuation k).comap e.symm.toRingHom
  have hy : w y = WithZero.exp 1 := by
    change RatFunc.inftyValuation k ((RatFunc.algEquivOfTranscendental x ht).symm _) = _
    rw [RatFunc.algEquivOfTranscendental_symm_gen,RatFunc.inftyValuation.X]
  letI : w.IsNontrivial := ⟨y,by rw [hy]; simp⟩
  let v : Place k F := ⟨w.valuationSubring,inferInstance,by
    intro c
    change RatFunc.inftyValuation k (e.symm (algebraMap k F c)) ≤ 1
    rw [AlgEquiv.commutes]
    obtain rfl | hc := eq_or_ne c 0
    · simp
    · change RatFunc.inftyValuation k (RatFunc.C c) ≤ 1
      rw [RatFunc.inftyValuation.C _ hc]⟩
  letI : FiniteDimensional F L := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  constructor
  · by_contra noPole
    have hx (w : Place k L) : x ∈ w.val := by
      by_contra hw
      exact noPole ⟨w,hw⟩
    have hmem := downstairs_regular v y hx
    change w y ≤ 1 at hmem
    rw [hy, ← WithZero.exp_zero, WithZero.exp_le_exp] at hmem
    omega
  · apply (finite_above (L := L) v).subset
    intro u hu a
    let φ := (algebraMap F L).comp e.toRingHom
    let V := u.val.valuation.comap φ
    have hconst (c : k) : V (algebraMap k (RatFunc k) c) ≤ 1 := by
      change u.val.valuation (algebraMap F L (e (algebraMap k (RatFunc k) c))) ≤ 1
      rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
      exact (u.val.valuation_le_one_iff _).mpr (u.property.2 c)
    letI : V.IsTrivialOn k := ⟨fun c hc => by
      apply le_antisymm (hconst c)
      have hh := hconst c⁻¹
      rw [map_inv₀,map_inv₀] at hh
      exact (inv_le_one₀ (pos_of_ne_zero (V.ne_zero_iff.mpr ((map_ne_zero _).mpr hc)))).mp hh⟩
    have hlt : 1 < V RatFunc.X := by
      change 1 < u.val.valuation (((RatFunc.algEquivOfTranscendental x ht) RatFunc.X : F) : L)
      rw [RatFunc.algEquivOfTranscendental_X]
      exact lt_of_not_ge fun hh => hu ((u.val.valuation_le_one_iff x).mp hh)
    have heq := RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hlt
    have ha : RatFunc.inftyValuation k (e.symm a.val) ≤ 1 := a.property
    have hb := (Valuation.isEquiv_iff_val_le_one.mp heq).mpr ha
    apply (u.val.valuation_le_one_iff _).mp
    change u.val.valuation (algebraMap F L (e (e.symm a.val))) ≤ 1 at hb
    rwa [e.apply_symm_apply] at hb

private theorem finite_poles {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
    (x : L) : {v : Place k L | x ∉ v.val}.Finite := by
  classical
  by_cases h : x ∈ Set.range (algebraMap k L)
  · obtain ⟨a,rfl⟩ := h
    exact Set.Finite.subset Set.finite_empty fun v hv => hv (v.property.2 a)
  exact (poles_of_nonconstant x h).2

private theorem global_regular {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L]
    (x : L) (hx : ∀ w : Place k L, x ∈ w.val) : x ∈ Set.range (algebraMap k L) := by
  by_contra h
  obtain ⟨v,hv⟩ := (poles_of_nonconstant x h).1
  exact hv (hx v)

end

section
open Polynomial
private theorem rational_derivative (k : Type*) [Field k] :
    ∃ d : Derivation k (RatFunc k) (RatFunc k), d RatFunc.X = 1 := by
  classical
  let F := RatFunc k
  let t : F := RatFunc.X
  let U := TrivSqZeroExt F F
  let z : U := TrivSqZeroExt.inl t + TrivSqZeroExt.inr 1
  let f : k[X] →ₐ[k] U := aeval z
  let π := TrivSqZeroExt.fstHom k F F
  have hπ (p : k[X]) : π (f p) = algebraMap k[X] F p := by
    change π (aeval z p) = _
    rw [← aeval_algHom_apply]
    change aeval (t + 0) p = _
    rw [add_zero]; exact RatFunc.aeval_X_left_eq_algebraMap p
  have hunit (p : nonZeroDivisors k[X]) : IsUnit (f.toRingHom p) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (π (f p))
    rw [hπ,isUnit_iff_ne_zero]
    exact RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero p.property)
  let g : F →+* U := IsLocalization.lift hunit
  have hg (p : k[X]) : g (algebraMap k[X] F p) = f p := IsLocalization.lift_eq _ _
  have hid : π.toRingHom.comp g = RingHom.id F :=
    IsFractionRing.ringHom_ext fun p : k[X] => (congrArg π (hg p)).trans (hπ p)
  have hf (a : F) : (g a).fst = a := RingHom.congr_fun hid a
  have hc (c : k) : g (algebraMap k F c) = TrivSqZeroExt.inl (algebraMap k F c) := by
    change g (algebraMap k[X] F (C c)) = _
    rw [hg]; exact aeval_C _ _
  let d : Derivation k F F := Derivation.mk' {
    toFun := fun a => (g a).snd
    map_add' := fun a b => by rw [map_add,TrivSqZeroExt.snd_add]
    map_smul' := fun c a => by
      rw [Algebra.smul_def, map_mul,hc,TrivSqZeroExt.snd_mul]
      simp [Algebra.smul_def] } (fun a b => by
        change (g (a*b)).snd = a • (g b).snd + b • (g a).snd
        rw [map_mul,TrivSqZeroExt.snd_mul,hf,hf]; change a * _ + _ * b = a * _ + b * _; rw [mul_comm _ b])
  refine ⟨d,?_⟩
  change (g (algebraMap k[X] F X)).snd = 1
  rw [hg]; change ((aeval z) X).snd = 1; rw [aeval_X]; change (0 : F) + 1 = 1; exact zero_add _

private def relativeDeriv {F L : Type*} [Field F] [Field L] [Algebra F L]
    (d : Derivation ℤ L L) (h : ∀ c, d (algebraMap F L c) = 0) : Derivation F L L :=
  Derivation.mk' {
    toFun := d
    map_add' := d.map_add
    map_smul' := fun c x => by simp [Algebra.smul_def,d.leibniz,h] } d.leibniz

private theorem function_derivation {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L] [FunctionField k L] :
    ∃ D : Derivation k L L, ∀ x, D x = 0 → x ∈ Set.range (algebraMap k L) := by
  classical
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨d,hd⟩ := rational_derivative k
  letI : Algebra ℤ (RatFunc k) := Ring.toIntAlgebra _
  letI : Differential (RatFunc k) := ⟨Derivation.mk' d.toLinearMap.toAddMonoidHom.toIntLinearMap d.leibniz⟩
  letI := Differential.differentialFiniteDimensional (RatFunc k) L
  letI := Differential.differentialAlgebraFiniteDimensional (F := RatFunc k) (K := L)
  let δ := Differential.deriv (R := L)
  have hbase (c : k) : δ (algebraMap k L c) = 0 := by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) L c]
    change Differential.deriv _ = _
    rw [deriv_algebraMap]
    change algebraMap (RatFunc k) L (d (algebraMap k (RatFunc k) c)) = _
    rw [d.map_algebraMap,map_zero]
  refine ⟨relativeDeriv δ hbase,?_⟩
  intro x hx
  change δ x = 0 at hx
  by_contra h
  have ht := transcendental_of_nonconstant x h
  let F := IntermediateField.adjoin k ({x} : Set L)
  letI : FiniteDimensional F L := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  have hF (a : F) : δ (algebraMap F L a) = 0 := by
    apply IntermediateField.adjoin_induction k (p := fun y _ => δ y = 0) _ _ _ _ _ a.property
    · rintro y (rfl : y = x); exact hx
    · exact hbase
    · intro a b _ _ ha hb; rw [map_add,ha,hb,add_zero]
    · intro a _ ha; rw [δ.leibniz_inv,ha,smul_zero]
    · intro a b _ _ ha hb; simp [δ.leibniz,ha,hb]
  let D := relativeDeriv δ hF
  let t := algebraMap (RatFunc k) L RatFunc.X
  have ht1 : D t = 1 := by
    change Differential.deriv (algebraMap (RatFunc k) L RatFunc.X) = _
    rw [deriv_algebraMap]
    change algebraMap (RatFunc k) L (d RatFunc.X) = _
    rw [hd,map_one]
  have he := D.map_aeval (minpoly F t) t
  rw [minpoly.aeval,map_zero,ht1,smul_eq_mul,mul_one] at he
  exact (Algebra.IsSeparable.isSeparable F t).aeval_derivative_ne_zero (minpoly.aeval F t) he.symm
end

private noncomputable def placeOrder {k K : Type*} [Field k] [Field K] [Algebra k K]
    (v : Place k K) : Additive Kˣ →+ ℤ := by
  letI : IsDiscreteValuationRing v.val := v.property.1
  let w := (IsDiscreteValuationRing.maximalIdeal v.val).valuation K
  exact (WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map w.toMonoidWithZeroHom.toMonoidHom)).toAdditive

private theorem order_zero_iff {k K : Type*} [Field k] [Field K] [Algebra k K]
    (v : Place k K) (a : Kˣ) : placeOrder v (Additive.ofMul a) = 0 ↔
      ∃ b : v.valˣ, (a : K) = v.val.subtype b.val := by
  letI : IsDiscreteValuationRing v.val := v.property.1
  let w := (IsDiscreteValuationRing.maximalIdeal v.val).valuation K
  change (WithZero.unitsWithZeroEquiv (Units.map w.toMonoidWithZeroHom.toMonoidHom a)) = (1 : Multiplicative ℤ) ↔ _
  rw [← map_one WithZero.unitsWithZeroEquiv, WithZero.unitsWithZeroEquiv.injective.eq_iff, Units.ext_iff]
  change w (a : K) = 1 ↔ _
  change (a : K) ∈ MonoidHom.mker w ↔ _
  rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid]
  constructor
  · rintro ⟨b, hb, he⟩
    exact ⟨hb.unit, he.symm⟩
  · rintro ⟨b, he⟩
    exact ⟨b.val,b.isUnit,he.symm⟩

section
variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]

private theorem finite_order_support (a : Additive Kˣ) :
    (Function.support (fun v : Place k K => placeOrder v a)).Finite := by
  apply ((finite_poles (k := k) (a.toMul : K)).union (finite_poles (k := k) (a.toMul⁻¹ : K))).subset
  intro v hv
  by_contra h
  have hp : (a.toMul : K) ∈ v.val := by simpa using fun h' => h (Or.inl h')
  have hm : (a.toMul⁻¹ : K) ∈ v.val := by simpa using fun h' => h (Or.inr h')
  let b : v.valˣ := ⟨⟨_,hp⟩,⟨_,hm⟩,Subtype.ext (mul_inv_cancel₀ a.toMul.ne_zero),Subtype.ext (inv_mul_cancel₀ a.toMul.ne_zero)⟩
  exact hv ((order_zero_iff v a.toMul).mpr ⟨b,rfl⟩)

variable (k K) in
private noncomputable def principalOrders : Additive Kˣ →+ (Place k K →₀ ℤ) where
  toFun a := Finsupp.ofSupportFinite _ (finite_order_support a)
  map_zero' := by ext v; exact (placeOrder v).map_zero
  map_add' a b := by ext v; exact (placeOrder v).map_add a b

variable (k K) in
private abbrev OrderClass := (Place k K →₀ ℤ) ⧸ (principalOrders k K).range
end

private theorem finite_local_powers {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (S : Finset (Place k K)) (n : ℕ) (hn : 0 < n)
    (hglob : ∀ x : K, (∀ v : Place k K, x ∈ v.val) → x ∈ Set.range (algebraMap k K))
    (htors : Finite {c : OrderClass k K // n • c = 0}) :
    ∃ G : Finset K, ∀ d : K, d ≠ 0 → localPower S n d → ∃ g ∈ G, ∃ b : K, d = g*b^n := by
  classical
  let D := Place k K →₀ ℤ
  let p := principalOrders k K
  let m : D →+ OrderClass k K := QuotientAddGroup.mk' p.range
  let A := {a : Additive Kˣ // localPower S n (a.toMul : K)}
  let q (a : A) : D := Finsupp.mapRange (fun z => z / (n : ℤ)) (Int.zero_ediv _) (p a.val)
  let r (a : A) : D := Finsupp.mapRange (fun z => z % (n : ℤ)) (Int.zero_emod _) (p a.val)
  have hr (a : A) (v : Place k K) (hv : v ∉ S) : r a v = 0 := by
    obtain ⟨u,b,hb⟩ := a.property v hv
    have h0 := (order_zero_iff v (u^n * a.val.toMul)).mpr ⟨b,hb⟩
    change placeOrder v (n • Additive.ofMul u + a.val) = 0 at h0
    rw [map_add,map_nsmul, nsmul_eq_mul] at h0
    apply Int.emod_eq_zero_of_dvd
    exact ⟨-placeOrder v (Additive.ofMul u),by change placeOrder v a.val = _; linarith⟩
  have hdiv (a : A) : p a.val = n • q a + r a := by
    ext v
    exact (Int.mul_ediv_add_emod _ _).symm
  let res (a : A) (v : S) : Fin n := ⟨(r a v).toNat, by
    have hpos : (0:ℤ) < n := by exact_mod_cast hn
    change (p a.val v % (n:ℤ)).toNat < n
    simpa using (Int.toNat_lt_toNat hpos).mpr (Int.emod_lt_of_pos (p a.val v) hpos)⟩
  have same {a b : A} (h : res a = res b) : r a = r b := by
    ext v
    by_cases hv : v ∈ S
    · have he := congrArg (fun z : Fin n => z.val) (congrFun h ⟨v,hv⟩)
      change (p a.val v % (n:ℤ)).toNat = (p b.val v % (n:ℤ)).toNat at he
      change p a.val v % (n:ℤ) = p b.val v % (n:ℤ)
      have hpos : (n:ℤ) ≠ 0 := by positivity
      simpa [Int.toNat_of_nonneg (Int.emod_nonneg _ hpos)] using congrArg Int.ofNat he
    · rw [hr a v hv,hr b v hv]
  let R := Set.range res
  let rep (t : R) : A := t.property.choose
  have hrep (a : A) : res (rep ⟨res a, ⟨a,rfl⟩⟩) = res a := (Set.mem_range_self a).choose_spec
  let diff (a : A) := q a - q (rep ⟨res a,⟨a,rfl⟩⟩)
  have hd (a : A) : n • diff a = p (a.val - (rep ⟨res a,⟨a,rfl⟩⟩).val) := by
    rw [map_sub, hdiv a,hdiv (rep _),same (hrep a)]
    simp only [diff,nsmul_sub]; abel
  let c (a : A) : {x : OrderClass k K // n • x = 0} := ⟨m (diff a), by
    rw [← map_nsmul,hd]; exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩⟩
  let key (a : A) := (res a,c a)
  let B := Set.range key
  let b (x : B) : A := x.property.choose
  have hb (x : B) : key (b x) = x.val := x.property.choose_spec
  let t (x : B) : K := (b x).val.toMul
  letI : Fintype B := Fintype.ofFinite B
  use Finset.univ.image t
  intro d hne hlocal
  let a : A := ⟨Additive.ofMul (Units.mk0 d hne),hlocal⟩
  let i : B := ⟨key a,⟨a,rfl⟩⟩
  let z := b i
  have he : key z = key a := hb i
  have hres : res z = res a := congrArg Prod.fst he
  have hclass : m (diff z) = m (diff a) := congrArg (fun y => y.2.val) he
  have hcenter : rep ⟨res z,⟨z,rfl⟩⟩ = rep ⟨res a,⟨a,rfl⟩⟩ := congrArg rep (Subtype.ext hres)
  have hmem : q a - q z ∈ p.range := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change m (q a - q z) = 0
    have hh : diff a - diff z = q a - q z := by dsimp [diff]; rw [hcenter]; abel
    rw [← hh,map_sub,hclass,sub_self]
  obtain ⟨f,hf⟩ := hmem
  have hz : p (a.val - z.val - n • f) = 0 := by
    rw [map_sub,map_sub,map_nsmul,hf,hdiv a,hdiv z,same hres,nsmul_sub]; abel
  let e := a.val - z.val - n • f
  obtain ⟨u,hu⟩ := hglob (e.toMul : K) fun v => by
    have h0 : placeOrder v e = 0 := DFunLike.congr_fun hz v
    obtain ⟨j,hj⟩ := (order_zero_iff v e.toMul).mp h0
    rw [hj]; exact j.val.property
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  refine ⟨t i,Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩,algebraMap k K s * (f.toMul : K),?_⟩
  change algebraMap k K u = ((a.val.toMul / z.val.toMul / f.toMul^n : Kˣ) : K) at hu
  push_cast at hu
  change algebraMap k K u = d / t i / (f.toMul : K)^n at hu
  rw [mul_pow,← map_pow,hs,hu]
  field_simp [f.toMul.ne_zero, show t i ≠ 0 from (b i).val.toMul.ne_zero]

private abbrev killed (A : Type*) [AddCommGroup A] (n : ℕ) := {x : A // n • x = 0}

private theorem finite_by_differences {A I J : Type*} [AddCommGroup A] [Finite J]
    (val : I → A) (hinj : Function.Injective val) (key : I → J) (H : AddSubgroup A)
    [Finite H] (hd : ∀ x y, key x = key y → val x - val y ∈ H) : Finite I := by
  classical
  let R := Set.range key
  let c (t : R) : I := t.property.choose
  let i (x : I) : R := ⟨key x,⟨x,rfl⟩⟩
  have hc (x : I) : key (c (i x)) = key x := (i x).property.choose_spec
  let d (x : I) : H := ⟨val x - val (c (i x)),hd _ _ (hc x).symm⟩
  apply Finite.of_injective (fun x => (i x,d x))
  intro x y he
  have hr : i x = i y := congrArg Prod.fst he
  have h : val x - val (c (i x)) = val y - val (c (i y)) := congrArg (fun z => (z.2 : A)) he
  rw [hr] at h
  exact hinj (sub_left_inj.mp h)

private theorem finite_killed_mul {A : Type*} [AddCommGroup A] (n m : ℕ)
    [Finite (killed A n)] [Finite (killed A m)] : Finite (killed A (n*m)) := by
  let f (x : killed A (n*m)) : killed A n := ⟨m • x.val,by rw [← mul_smul]; exact x.property⟩
  let H := (nsmulAddMonoidHom (α := A) m).ker
  letI : Finite H := inferInstanceAs (Finite (killed A m))
  apply finite_by_differences Subtype.val Subtype.val_injective f H
  intro x y he
  change m • (x.val - y.val) = 0
  rw [nsmul_sub,sub_eq_zero]
  exact congrArg Subtype.val he

private theorem finite_killed_cyclic (A : Type*) [AddCommGroup A] [IsAddCyclic A]
    (n : ℕ) (hn : 0 < n) : Finite (killed A n) := by
  cases finite_or_infinite A with
  | inl h => infer_instance
  | inr h =>
    let e := (intCyclicAddEquiv (G := A)).symm
    have h0 (x : killed A n) : e x.val = 0 := by
      have he := congrArg e x.property
      rw [map_nsmul,map_zero,nsmul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hn.ne')
    apply Finite.of_injective (fun _ : killed A n => ())
    intro x y _
    exact Subtype.ext (e.injective ((h0 x).trans (h0 y).symm))

private noncomputable def totalDegree (P : Type*) : (P →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ

private noncomputable abbrev degreeZeroClass {P : Type*} (H : AddSubgroup (P →₀ ℤ)) :=
  (totalDegree P).ker.map (QuotientAddGroup.mk' H)

private theorem finite_killed_of_degree_zero {P : Type*} (H : AddSubgroup (P →₀ ℤ)) (n : ℕ)
    (hn : 0 < n) [Finite (killed (degreeZeroClass H) n)] :
    Finite (killed ((P →₀ ℤ) ⧸ H) n) := by
  let deg := totalDegree P
  let Q := ℤ ⧸ H.map deg
  let d : ((P →₀ ℤ) ⧸ H) →+ Q := QuotientAddGroup.map H (H.map deg) deg fun x hx => ⟨x,hx,rfl⟩
  have hker (a : (P →₀ ℤ) ⧸ H) (ha : d a = 0) : a ∈ degreeZeroClass H := by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective H a
    obtain ⟨b,hb,he⟩ := (QuotientAddGroup.eq_zero_iff _).mp ha
    refine ⟨a-b,?_,?_⟩
    · change deg (a-b) = 0
      rw [map_sub,he,sub_self]
    · have hb0 : (QuotientAddGroup.mk' H) b = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hb
      rw [map_sub,hb0,sub_zero]
  let f (a : killed ((P →₀ ℤ) ⧸ H) n) : killed Q n := ⟨d a.val,by rw [← map_nsmul,a.property,map_zero]⟩
  let T := degreeZeroClass H ⊓ (nsmulAddMonoidHom (α := ((P →₀ ℤ) ⧸ H)) n).ker
  let into (x : T) : killed (degreeZeroClass H) n := ⟨⟨x.val,x.property.1⟩,Subtype.ext x.property.2⟩
  haveI : Finite T := Finite.of_injective into fun a b he => Subtype.ext (congrArg (fun z => z.val.val) he)
  haveI : IsAddCyclic Q := isAddCyclic_of_surjective (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _)
  haveI : Finite (killed Q n) := finite_killed_cyclic _ n hn
  apply finite_by_differences Subtype.val Subtype.val_injective f T
  intro x y he
  refine ⟨hker _ ?_,?_⟩
  · rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val he
  · change n • (x.val-y.val) = 0; rw [nsmul_sub,x.property,y.property,sub_zero]

section
open IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors
private theorem principal_count {R F : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (v : HeightOneSpectrum R) (x : F) (hx : x ≠ 0) :
    v.valuation F x = WithZero.exp (- count F v (spanSingleton R⁰ x)) := by
  classical
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R x
  have ha : a ≠ 0 := by rintro rfl; simp [← he] at hx
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have haI : Ideal.span {a} ≠ (0 : Ideal R) := mt Ideal.span_singleton_eq_bot.mp ha
  have hbI : Ideal.span {b} ≠ (0 : Ideal R) := mt Ideal.span_singleton_eq_bot.mp hb'
  rw [← he, map_div₀, ← spanSingleton_div_spanSingleton, ← coeIdeal_span_singleton,
    ← coeIdeal_span_singleton, div_eq_mul_inv (↑(Ideal.span {a}) : FractionalIdeal R⁰ F),
    count_mul F v (coeIdeal_ne_zero.mpr haI) (inv_ne_zero (coeIdeal_ne_zero.mpr hbI)),
    count_inv,count_coe F v haI,count_coe F v hbI,v.valuation_of_algebraMap,v.valuation_of_algebraMap,
    v.intValuation_if_neg ha,v.intValuation_if_neg hb', ← WithZero.exp_sub]
  congr 1
  ring

private theorem fractional_root {R F : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (I : FractionalIdeal R⁰ F) (hI : I ≠ 0)
    (n : ℕ) (hn : 0 < n) (h : ∀ v, (n : ℤ) ∣ count F v I) :
    ∃ J : FractionalIdeal R⁰ F, J^n = I := by
  classical
  let e := Finsupp.ofSupportFinite (fun v => count F v I) (finite_factors I)
  let d := Finsupp.mapRange (fun x => x / (n : ℤ)) (Int.zero_ediv _) e
  let J : FractionalIdeal R⁰ F := d.prod (fun v i => (v.asIdeal : FractionalIdeal R⁰ F)^i)
  have hJ : J ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    exact zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
  use J
  rw [← finprod_heightOneSpectrum_factorization' F (pow_ne_zero n hJ),
    ← finprod_heightOneSpectrum_factorization' F hI]
  apply finprod_congr
  intro v
  congr 1
  rw [count_pow,show count F v J = d v from count_finsuppProd F v d]
  change (n:ℤ) * (count F v I / n) = count F v I
  exact Int.mul_ediv_cancel' (h v)

private theorem affine_ideal_root {R F : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ) (hn : 0 < n)
    (x : F) (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, ∃ b : F, b ≠ 0 ∧ v.valuation F x = (v.valuation F b)^n) :
    ∃ J : FractionalIdeal R⁰ F, J^n = spanSingleton R⁰ x := by
  classical
  let I := spanSingleton R⁰ x
  have hI : I ≠ 0 := mt spanSingleton_eq_zero_iff.mp hx
  apply fractional_root I hI n hn
  intro v
  obtain ⟨b,hb,he⟩ := h v
  rw [principal_count v x hx,principal_count v b hb,← WithZero.exp_nsmul] at he
  have hh := WithZero.exp_injective he
  exact ⟨count F v (spanSingleton R⁰ b),by change count F v (spanSingleton R⁰ x) = _; simpa [nsmul_eq_mul] using congrArg Neg.neg hh⟩

private theorem root_over_pid {R F : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Field F] [Algebra R F] [IsFractionRing R F] (n : ℕ) (hn : 0 < n)
    (hu : ∀ u : Rˣ, ∃ a : F, a^n = algebraMap R F (u:R)) (x : F) (hx : x ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, ∃ b : F, b ≠ 0 ∧ v.valuation F x = (v.valuation F b)^n) :
    ∃ a : F, a^n = x := by
  classical
  obtain ⟨J,hJ⟩ := affine_ideal_root n hn x hx h
  obtain ⟨b,hb⟩ := (isPrincipal_iff J).mp J.isPrincipal
  rw [hb,spanSingleton_pow] at hJ
  obtain ⟨u,he⟩ := spanSingleton_eq_spanSingleton.mp hJ
  obtain ⟨a,ha⟩ := hu u
  exact ⟨a*b,by rw [mul_pow,ha]; simpa only [Units.smul_def,Algebra.smul_def] using he⟩

private theorem placeOrder_surjective {k K : Type*} [Field k] [Field K] [Algebra k K]
    (v : Place k K) : Function.Surjective (placeOrder v) := by
  letI : IsDiscreteValuationRing v.val := v.property.1
  let w := (IsDiscreteValuationRing.maximalIdeal v.val).valuation K
  intro z
  obtain ⟨b,hb⟩ := (IsDiscreteValuationRing.maximalIdeal v.val).valuation_surjective K (WithZero.exp z)
  have hb0 : b ≠ 0 := by rintro rfl; rw [map_zero] at hb; exact WithZero.coe_ne_zero hb.symm
  let u := Units.mk0 b hb0
  refine ⟨Additive.ofMul u,?_⟩
  apply WithZero.exp_injective
  change (↑(WithZero.unitsWithZeroEquiv (Units.map w.toMonoidWithZeroHom.toMonoidHom u)) : WithZero (Multiplicative ℤ)) = _
  rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
  exact hb

private theorem affine_power_values {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (R : Type*) [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K]
    (const : ∀ c : k, ∃ r : R, algebraMap R K r = algebraMap k K c)
    (n : ℕ) (f : Place k K →₀ ℤ) (a : Additive Kˣ) (ha : principalOrders k K a = n • f)
    (p : HeightOneSpectrum R) :
    ∃ b : K, b ≠ 0 ∧ p.valuation K (a.toMul : K) = (p.valuation K b)^n := by
  let V := p.valuation K
  let v : Place k K := ⟨V.valuationSubring,inferInstance,fun c => by
    change V (algebraMap k K c) ≤ 1
    obtain ⟨r,hr⟩ := const c
    rw [← hr]
    exact p.valuation_le_one r⟩
  obtain ⟨g,hg⟩ := placeOrder_surjective v (f v)
  have h0 : placeOrder v (a - n • g) = 0 := by
    rw [map_sub,map_nsmul,hg,sub_eq_zero]; exact DFunLike.congr_fun ha v
  obtain ⟨s,hs⟩ := (order_zero_iff v (a - n • g).toMul).mp h0
  have hone : V (v.val.subtype s.val) = 1 := by
    apply le_antisymm s.val.property
    have hinv : V ((v.val.subtype s.val)⁻¹) ≤ 1 := by
      have h := s.inv.property
      change V (v.val.subtype s.inv) ≤ 1 at h
      convert h using 2
      exact (Units.val_inv_eq_inv_val (Units.map v.val.subtype.toMonoidHom s)).symm
    rw [map_inv₀] at hinv
    exact (inv_le_one₀ (pos_of_ne_zero ((V.ne_zero_iff).mpr (Units.map v.val.subtype.toMonoidHom s).ne_zero))).mp hinv
  refine ⟨g.toMul,g.toMul.ne_zero,?_⟩
  change ((a.toMul / g.toMul^n : Kˣ) : K) = _ at hs
  push_cast at hs
  have hval := congrArg V hs
  rw [map_div₀,map_pow,hone,div_eq_one_iff_eq] at hval
  exact hval
  exact pow_ne_zero n (V.ne_zero_iff.mpr g.toMul.ne_zero)


private theorem root_class_torsion {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (I : (FractionalIdeal R⁰ K)ˣ)
    (a : Kˣ) (n : ℕ) (hI : (I.val)^n = spanSingleton R⁰ (a:K)) :
    (ClassGroup.mk K I)^n = 1 := by
  rw [← map_pow, ClassGroup.mk_eq_one_iff]
  apply (isPrincipal_iff _).mpr
  exact ⟨a,hI⟩

private theorem compare_root_classes {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (I J : (FractionalIdeal R⁰ K)ˣ)
    (a b : Kˣ) (n : ℕ) (hn : 0 < n)
    (hI : I.val^n = spanSingleton R⁰ (a:K)) (hJ : J.val^n = spanSingleton R⁰ (b:K))
    (he : ClassGroup.mk K I = ClassGroup.mk K J) :
    ∃ (c : Kˣ) (u : Rˣ), a / b = Units.map (algebraMap R K).toMonoidHom u * c^n := by
  have hc : ClassGroup.mk K (I/J) = 1 := by simp [map_div,he]
  obtain ⟨d,hd⟩ := (isPrincipal_iff _).mp (ClassGroup.mk_eq_one_iff.mp hc)
  have eq : spanSingleton R⁰ (d^n) = spanSingleton R⁰ ((a:K)/(b:K)) := by
    rw [← spanSingleton_pow,← hd, Units.val_div_eq_div_val, div_pow,hI,hJ,spanSingleton_div_spanSingleton]
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.mp eq
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact (div_ne_zero a.ne_zero b.ne_zero) (by simpa [zero_pow hn.ne'] using hu.symm)
  exact ⟨Units.mk0 d hd0,u,Units.ext (by simpa [Units.smul_def,Algebra.smul_def] using hu.symm)⟩

private theorem boundary_torsion {P A : Type*} [AddCommGroup A]
    (S : Finset P) (q : (P →₀ ℤ) →+ A) (n : ℕ) (hn : 0 < n) :
    ∃ H : AddSubgroup A, Finite H ∧ ∀ f : P →₀ ℤ,
      (∀ v, v ∉ S → f v = 0) → n • q f = 0 → q f ∈ H := by
  classical
  let i : (S →₀ ℤ) →+ A := q.comp (Finsupp.mapDomain.addMonoidHom Subtype.val)
  let B := i.range
  let T := (nsmulAddMonoidHom (α := B) n).ker
  haveI : Module.Finite ℤ B :=
    Module.Finite.of_surjective i.rangeRestrict.toIntLinearMap i.rangeRestrict_surjective
  haveI : Module.Finite ℤ T := inferInstanceAs (Module.Finite ℤ T.toIntSubmodule)
  haveI : AddGroup.FG T := Module.Finite.iff_addGroup_fg.mp inferInstance
  haveI : Finite T := AddCommGroup.finite_of_fg_isAddTorsion T fun x =>
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,hn,Subtype.ext x.property⟩
  let j := B.subtype.comp T.subtype
  refine ⟨j.range,Finite.of_surjective j.rangeRestrict j.rangeRestrict_surjective,?_⟩
  intro f hf ht
  let g := f.subtypeDomain (· ∈ S)
  have hfg : Finsupp.mapDomain (Subtype.val : S → P) g = f := by
    ext v
    by_cases hv : v ∈ S
    · exact Finsupp.mapDomain_apply Subtype.val_injective g ⟨v,hv⟩
    · rw [Finsupp.mapDomain_notin_range g v (by simpa using hv),hf v hv]
  have hi : i g = q f := congrArg q hfg
  let z : B := ⟨q f,⟨g,hi⟩⟩
  exact ⟨⟨z,Subtype.ext ht⟩,rfl⟩
private theorem affine_reduction {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (R : Type*) [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K]
    (const : ∀ c : k, ∃ r : R, algebraMap R K r = algebraMap k K c)
    (S : Finset (Place k K)) (hS : ∀ v : Place k K, v ∉ S → ∀ r : R, algebraMap R K r ∈ v.val)
    (n : ℕ) (hn : 0 < n) [Finite {C : ClassGroup R // C^n = 1}] :
    Finite (killed (OrderClass k K) n) := by
  classical
  let P := principalOrders k K
  let q := QuotientAddGroup.mk' P.range
  let A := killed (OrderClass k K) n
  have pick (x : A) : ∃ (f : Place k K →₀ ℤ) (a : Additive Kˣ),
      q f = x.val ∧ P a = n • f := by
    obtain ⟨f,hf⟩ := QuotientAddGroup.mk'_surjective P.range x.val
    have h0 : q (n • f) = 0 := by rw [map_nsmul,show q f = x.val from hf,x.property]
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp h0
    exact ⟨f,a,hf,ha⟩
  choose f a hf ha using pick
  have roots (x : A) : ∃ I : (FractionalIdeal R⁰ K)ˣ, I.val^n = spanSingleton R⁰ ((a x).toMul:K) := by
    obtain ⟨J,hJ⟩ := affine_ideal_root n hn ((a x).toMul : K) (a x).toMul.ne_zero
      (affine_power_values R const n (f x) (a x) (ha x))
    have hJ0 : J ≠ 0 := by
      rintro rfl
      exact (a x).toMul.ne_zero (spanSingleton_eq_zero_iff.mp (by simpa [zero_pow hn.ne'] using hJ.symm))
    exact ⟨Units.mk0 J hJ0,hJ⟩
  choose I hI using roots
  let key (x : A) : {C : ClassGroup R // C^n = 1} :=
    ⟨ClassGroup.mk K (I x),root_class_torsion _ _ _ (hI x)⟩
  obtain ⟨H,hH,hbound⟩ := boundary_torsion S q n hn
  apply finite_by_differences Subtype.val Subtype.val_injective key H
  intro x y he
  obtain ⟨b,u,hu⟩ := compare_root_classes (I x) (I y) (a x).toMul (a y).toMul n hn
    (hI x) (hI y) (congrArg Subtype.val he)
  let b' := Additive.ofMul b
  let u' := Additive.ofMul (Units.map (algebraMap R K).toMonoidHom u)
  have hu' : a x - a y = u' + n • b' := hu
  let d := f x - f y - P b'
  have hq : q d = x.val - y.val := by
    have hb0 : q (P b') = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨b',rfl⟩
    simp only [d,map_sub,hf,hb0,sub_zero]
  have hd : n • d = P u' := by
    simp only [d,nsmul_sub,← ha,← map_nsmul,← map_sub,hu',add_sub_cancel_right]
  rw [← hq]
  apply hbound d
  · intro v hv
    let m := (algebraMap R K).codRestrict v.val.toSubring (hS v hv)
    have h0 : placeOrder v u' = 0 :=
      (order_zero_iff v u'.toMul).mpr ⟨Units.map m.toMonoidHom u,rfl⟩
    have h := DFunLike.congr_fun hd v
    change (n:ℤ) * d v = placeOrder v u' at h
    exact (mul_eq_zero.mp (h.trans h0)).resolve_left (by exact_mod_cast hn.ne')
  · rw [hq,nsmul_sub,x.property,y.property,sub_self]

private theorem affine_infinity {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [Algebra (Polynomial k) K]
    (hc : ∀ c : k, algebraMap (Polynomial k) K (Polynomial.C c) = algebraMap k K c) :
    ∃ S : Finset (Place k K), ∀ v : Place k K, v ∉ S →
      ∀ r : FunctionField.ringOfIntegers k K, (r : K) ∈ v.val := by
  classical
  let t := algebraMap (Polynomial k) K Polynomial.X
  let S := (finite_poles (k := k) t).toFinset
  refine ⟨S,?_⟩
  intro v hv r
  have ht : t ∈ v.val := by simpa [S] using hv
  have hpoly (p : Polynomial k) : algebraMap (Polynomial k) K p ∈ v.val := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact v.val.add_mem _ _ hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc]
      exact v.val.mul_mem _ _ (v.property.2 c) (v.val.toSubring.pow_mem ht n)
  letI : Algebra (Polynomial k) v.val :=
    ((algebraMap (Polynomial k) K).codRestrict v.val.toSubring hpoly).toAlgebra
  letI : IsScalarTower (Polynomial k) v.val K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : IsIntegral v.val (r:K) := r.property.tower_top
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
  exact hb ▸ b.property

private theorem affine_order_bound {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [Algebra (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    (n : ℕ) (hn : 0 < n) [Finite {C : ClassGroup (FunctionField.ringOfIntegers k K) // C ^ n = 1}] :
    Finite (killed (OrderClass k K) n) := by
  let R := FunctionField.ringOfIntegers k K
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : IsFractionRing R K := integralClosure.isFractionRing_of_finite_extension (RatFunc k) K
  letI : IsDedekindDomain R := integralClosure.isDedekindDomain (Polynomial k) (RatFunc k) K
  have hc (c : k) : algebraMap (Polynomial k) K (Polynomial.C c) = algebraMap k K c := by
    rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) K,IsScalarTower.algebraMap_apply k (RatFunc k) K]
    rfl
  obtain ⟨S,hS⟩ := affine_infinity hc
  apply affine_reduction R _ S hS n hn
  intro c
  exact ⟨algebraMap (Polynomial k) R (Polynomial.C c),hc c⟩

private theorem rational_torsion {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (e : RatFunc k ≃ₐ[k] K) (n : ℕ) (hn : 0 < n) :
    Finite (killed (degreeZeroClass (principalOrders k K).range) n) := by
  classical
  let R := Polynomial k
  letI : Algebra R K := (e.toRingHom.comp (algebraMap R (RatFunc k))).toAlgebra
  let eR : RatFunc k ≃ₐ[R] K := { e.toRingEquiv with commutes' := fun _ => rfl }
  letI : IsFractionRing R K := IsFractionRing.of_algEquiv eR
  have const (c : k) : algebraMap R K (Polynomial.C c) = algebraMap k K c := e.commutes c
  have unitroot (u : Rˣ) : ∃ a : K, a ^ n = algebraMap R K (u:R) := by
    have hu := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit u.isUnit)
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq ((u : Polynomial k).coeff 0) hn
    refine ⟨algebraMap k K b,?_⟩
    rw [← map_pow,hb,← const,← hu]
  have hall (c : OrderClass k K) (hc : n • c = 0) : c = 0 := by
    let P := principalOrders k K
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective P.range c
    rw [← map_nsmul] at hc
    obtain ⟨a,ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hc
    obtain ⟨b,hb⟩ := root_over_pid (R := R) n hn unitroot (a.toMul : K) a.toMul.ne_zero
      (affine_power_values R (fun c => ⟨Polynomial.C c,const c⟩) n f a ha)
    have b0 : b ≠ 0 := by rintro rfl; rw [zero_pow hn.ne'] at hb; exact a.toMul.ne_zero hb.symm
    let t := Additive.ofMul (Units.mk0 b b0)
    have hat : n • t = a := Units.ext hb
    have he : n • P t = n • f := by rw [← map_nsmul,hat]; exact ha
    have hf : P t = f := by
      ext v
      have h := DFunLike.congr_fun he v
      change (n : ℤ) * (P t v) = (n : ℤ) * (f v) at h
      exact mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:ℤ) ≠ 0) h
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨t,hf⟩
  apply Finite.of_injective (fun _ : killed (degreeZeroClass (principalOrders k K).range) n => ())
  intro a b _
  exact Subtype.ext (Subtype.ext ((hall a.val.val (congrArg Subtype.val a.property)).trans
    (hall b.val.val (congrArg Subtype.val b.property)).symm))

end


section
open WeierstrassCurve.Affine Polynomial WeierstrassCurve.Affine.CoordinateRing FractionalIdeal
open scoped nonZeroDivisors


private theorem dedekind_of_maximal_invertible {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [IsNoetherianRing R]
    (h : ∀ M : Ideal R, M.IsMaximal → IsUnit (M : FractionalIdeal R⁰ F)) :
    IsDedekindDomain R := by
  have hi (I : Ideal R) : I ≠ ⊥ → IsUnit (I : FractionalIdeal R⁰ F) := by
    have wf : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := wellFounded_gt
    induction I using wf.induction with
    | h I ih =>
      intro hI
      by_cases ht : I = ⊤
      · simp [ht]
      obtain ⟨M,hM,hIM⟩ := Ideal.exists_le_maximal I ht
      obtain ⟨u,hu⟩ := h M hM
      let V : FractionalIdeal R⁰ F := ↑u⁻¹ * I
      have hV : V ≤ 1 := calc
        _ ≤ (↑u⁻¹ : FractionalIdeal R⁰ F) * u := by
          change (↑u⁻¹ : FractionalIdeal R⁰ F) * ↑I ≤ ↑u⁻¹ * ↑u
          rw [hu]
          apply mul_le_mul_right
          exact (coeIdeal_le_coeIdeal F).mpr hIM
        _ = _ := u.inv_mul
      obtain ⟨J,hJ⟩ := le_one_iff_exists_coeIdeal.mp hV
      have eqI : I = M*J := by
        apply coeIdeal_injective (K := F)
        change (I : FractionalIdeal R⁰ F) = ↑(M*J)
        rw [coeIdeal_mul,← hu,hJ]
        simp [V,← mul_assoc]
      have hJ0 : J ≠ ⊥ := by rintro rfl; simp_all
      have hlt : I < J := by
        refine lt_of_le_of_ne (eqI ▸ Ideal.mul_le_right) ?_
        intro hsame
        have hle : I ≤ M • I := by
          change I ≤ M * I
          simpa only [← hsame] using eqI.le
        obtain ⟨r,hr,hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul M I (IsNoetherian.noetherian I) hle
        obtain ⟨z,hzI,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
        obtain rfl : r = 0 := (mul_eq_zero.mp (hz z hzI)).resolve_right hz0
        have hone : (1:R) ∈ M := by simpa using M.neg_mem hr
        exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hone isUnit_one)
      rw [eqI,coeIdeal_mul]
      exact (h M hM).mul (ih J hlt hJ0)
  apply (isDedekindDomain_iff_mul_inv_cancel (K := F)).mpr
  intro I hI
  obtain ⟨a,J,ha,hJ⟩ := exists_eq_spanSingleton_mul I
  rw [hJ] at hI ⊢
  apply (mul_inv_cancel_iff_isUnit F).mpr
  have hJ0 : J ≠ ⊥ := by rintro rfl; simp at hI
  have ha0 : algebraMap R F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr ha
  exact (show IsUnit (spanSingleton R⁰ (algebraMap R F a)⁻¹) from
    ⟨toPrincipalIdeal R F (Units.mk0 _ (inv_ne_zero ha0)),coe_toPrincipalIdeal _⟩).mul (hi J hJ0)



private theorem elliptic_maximal_ideal {k : Type*} [Field k] [IsAlgClosed k]
    (W : Affine k) [W.IsElliptic] (I : Ideal W.CoordinateRing) [hI : I.IsMaximal] :
    ∃ x y : k, W.Nonsingular x y ∧ I = XYIdeal W x (C y) := by
  classical
  let R := W.CoordinateRing
  let Q := W.CoordinateRing ⧸ I
  letI : Field Q := Ideal.Quotient.field I
  haveI : Module.Finite (Polynomial k) W.CoordinateRing := Module.Finite.of_basis (CoordinateRing.basis W)
  haveI : Algebra.FiniteType k W.CoordinateRing := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (Polynomial k)) inferInstance
  haveI : Module.Finite k Q := finite_of_finite_type_of_isJacobsonRing k Q
  let e := AlgEquiv.ofBijective (Algebra.ofId k Q) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let φ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k I)
  let x := φ (mk W (C X))
  let y := φ (mk W X)
  have hc (c : k) : φ (mk W (C (C c))) = c := φ.commutes c
  have he : W.Equation x y := by
    apply (equation_iff' ..).mpr
    have h := congrArg φ (AdjoinRoot.mk_self (f := W.polynomial))
    change φ (mk W W.polynomial) = φ 0 at h
    simpa only [polynomial,map_add,map_sub,map_mul,map_pow,map_zero,hc,x,y,add_mul,add_assoc] using h
  refine ⟨x,y,equation_iff_nonsingular.mp he,?_⟩
  have hh : (W.polynomial.eval (C y)).eval x = 0 := he
  let J := XYIdeal W x (C y)
  have hm : J.IsMaximal := Ideal.Quotient.maximal_of_isField J
    ((quotientXYIdealEquiv hh).toRingEquiv.isField (Field.toIsField k))
  apply Eq.symm
  apply hm.eq_of_le hI.ne_top
  refine Ideal.span_le.mpr ?_
  intro z hz
  change z ∈ ({XClass W x, YClass W (C y)} : Set _) at hz
  rcases hz with (rfl | hz)
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.symm.injective
    change φ (XClass W x) = e.symm 0
    simp only [XClass,map_sub,hc,x,map_zero,sub_self]
  · obtain rfl : z = YClass W (C y) := hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.symm.injective
    change φ (YClass W (C y)) = e.symm 0
    simp only [YClass,map_sub,hc,y,map_zero,sub_self]


private theorem elliptic_dedekind {k : Type*} [Field k] [IsAlgClosed k]
    (W : Affine k) [W.IsElliptic] : IsDedekindDomain W.CoordinateRing := by
  haveI : Module.Finite (Polynomial k) W.CoordinateRing := Module.Finite.of_basis (CoordinateRing.basis W)
  apply dedekind_of_maximal_invertible (F := W.FunctionField)
  intro M hM
  obtain ⟨x,y,h,rfl⟩ := elliptic_maximal_ideal W M
  exact ⟨XYIdeal' h,XYIdeal'_eq h⟩


private theorem finite_point_abscissa {k : Type*} [Field k] (W : Affine k) (x : k) :
    {P : W.Point | ∃ (y : k) (h : W.Nonsingular x y), P = .some x y h}.Finite := by
  classical
  by_cases hex : ∃ y, W.Nonsingular x y
  · obtain ⟨b,hb⟩ := hex
    let Q := Point.some x b hb
    apply (Set.toFinite ({Q,-Q} : Set W.Point)).subset
    rintro P ⟨y,h,rfl⟩
    exact (Point.X_eq_iff (h₁ := h) (h₂ := hb)).mp rfl
  · apply Set.finite_empty.subset
    rintro P ⟨y,h,_⟩
    exact hex ⟨y,h⟩

private theorem elliptic_killed_of_poly {k : Type*} [Field k] [DecidableEq k] (W : Affine k)
    (n : ℕ) (f : Polynomial k) (hf : f ≠ 0)
    (hr : ∀ x y (h : W.Nonsingular x y), n • Point.some x y h = 0 → f.eval x = 0) :
    Finite {P : W.Point // n • P = 0} := by
  classical
  let A (x : k) := {P : W.Point | ∃ (y : k) (h : W.Nonsingular x y), P = .some x y h}
  have hf' := f.roots.toFinset.finite_toSet.biUnion (fun x _ => finite_point_abscissa W x)
  apply Set.Finite.to_subtype
  apply (hf'.insert (0 : W.Point)).subset
  rintro (_ | ⟨x,y,h⟩) hp
  · exact Or.inl rfl
  · apply Or.inr
    apply Set.mem_iUnion₂.mpr
    exact ⟨x,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr (hr _ _ _ hp)),y,h,rfl⟩

private theorem elliptic_prime_points {k : Type*} [Field k] [CharZero k] [DecidableEq k]
    (W : Affine k) (p : ℕ) (hp : p = 2 ∨ p = 3) : Finite {P : W.Point // p • P = 0} := by
  rcases hp with rfl | rfl
  · apply elliptic_killed_of_poly W 2 W.Ψ₂Sq (W.Ψ₂Sq_ne_zero (by norm_num))
    intro x y h ht
    have hn : Point.some x y h = -Point.some x y h := eq_neg_of_add_eq_zero_left (by simpa [two_nsmul] using ht)
    have hy := (Point.some.inj (hn.trans (Point.neg_some h))).2
    change y = -y - W.a₁*x - W.a₃ at hy
    have he := (equation_iff ..).mp h.1
    simp [Ψ₂Sq,b₂,b₄,b₆]
    linear_combination (2*y+W.a₁*x+W.a₃)*hy - 4*he
  · apply elliptic_killed_of_poly W 3 W.Ψ₃ (W.Ψ₃_ne_zero (by norm_num))
    intro x y h ht
    let P := Point.some x y h
    have hn : P+P = -P := eq_neg_of_add_eq_zero_left (by simpa [P,three_nsmul,add_assoc] using ht)
    have hy : y ≠ W.negY x y := by
      intro he
      have h0 : P+P = 0 := Point.add_self_of_Y_eq he
      have hnot := Point.some_ne_zero h
      apply hnot
      change P = 0
      simpa using (hn.symm.trans h0)
    have heq := (equation_iff ..).mp h.1
    have hx := (Point.some.inj ((Point.add_self_of_Y_ne (h₁ := h) hy).symm.trans (hn.trans (Point.neg_some h)))).1
    change W.addX x x (W.slope x x y y) = x at hx
    rw [addX,W.slope_of_Y_ne rfl hy] at hx
    field_simp [sub_ne_zero.mpr hy] at hx
    simp only [negY] at hx
    simp [Ψ₃,b₂,b₄,b₆,b₈]
    linear_combination -hx - (W.a₁^2 + 12*x + 4*W.a₂)*heq


private theorem elliptic_class_surj {k : Type*} [Field k] [IsAlgClosed k] [DecidableEq k]
    (W : Affine k) [W.IsElliptic] [IsDedekindDomain W.CoordinateRing] :
    Function.Surjective (Point.toClass (W := W)) := by
  let D := (Point.toClass (W := W)).range
  have whole (I : Ideal W.CoordinateRing) (hi : I ∈ (Ideal W.CoordinateRing)⁰) :
      Additive.ofMul (ClassGroup.mk0 ⟨I,hi⟩) ∈ D := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact False.elim (nonZeroDivisors.ne_zero hi rfl)
    | h₂ I hI =>
      obtain rfl : I = ⊤ := by simpa using hI
      have he : (⟨⊤,hi⟩ : (Ideal W.CoordinateRing)⁰) = 1 := Subtype.ext Ideal.one_eq_top.symm
      rw [he,map_one]
      exact D.zero_mem
    | h₃ I M hI hM ih =>
      haveI : M.IsMaximal := (Ideal.isPrime_of_prime hM).isMaximal hM.ne_zero
      obtain ⟨x,y,hn,hxy⟩ := elliptic_maximal_ideal W M
      let M' : (Ideal W.CoordinateRing)⁰ := ⟨M,mem_nonZeroDivisors_of_ne_zero hM.ne_zero⟩
      let I' : (Ideal W.CoordinateRing)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩
      have hm : Additive.ofMul (ClassGroup.mk0 M') ∈ D := by
        refine ⟨.some x y hn,?_⟩
        change ClassGroup.mk W.FunctionField (XYIdeal' (W := W) hn) = ClassGroup.mk0 M'
        rw [← ClassGroup.mk_mk0 W.FunctionField]
        apply congrArg (ClassGroup.mk W.FunctionField)
        apply Units.ext
        rw [XYIdeal'_eq,FractionalIdeal.coe_mk0]
        exact congrArg (fun J : Ideal W.CoordinateRing => (J : FractionalIdeal W.CoordinateRing⁰ W.FunctionField)) hxy.symm
      change Additive.ofMul (ClassGroup.mk0 (M'*I')) ∈ D
      rw [map_mul]
      exact D.add_mem hm (ih I'.property)
  intro C
  obtain ⟨⟨I,hI⟩,he⟩ := ClassGroup.mk0_surjective C.toMul
  have h := whole I hI
  rw [he] at h
  exact h

private theorem elliptic_prime_classes {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (W : Affine k) [W.IsElliptic] [IsDedekindDomain W.CoordinateRing]
    (p : ℕ) (hp : p = 2 ∨ p = 3) : Finite {C : ClassGroup W.CoordinateRing // C ^ p = 1} := by
  classical
  haveI := elliptic_prime_points W p hp
  let f := Point.toClass (W := W)
  choose g hg using elliptic_class_surj W
  let lift (C : {C : ClassGroup W.CoordinateRing // C^p = 1}) : {P : W.Point // p • P = 0} :=
    ⟨g (Additive.ofMul C.val),Point.toClass_injective (by
      rw [map_nsmul,hg,map_zero]
      exact congrArg Additive.ofMul C.property)⟩
  apply Finite.of_injective lift
  intro C B h
  have he := congrArg (fun Q : {P : W.Point // p • P = 0} => f Q.val) h
  change f (g (Additive.ofMul C.val)) = f (g (Additive.ofMul B.val)) at he
  exact Subtype.ext (congrArg Additive.toMul ((hg _).symm.trans (he.trans (hg _))))

private theorem finite_type_poles {k K R : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra R K] [IsScalarTower k R K] :
    ∃ S : Finset (Place k K), ∀ v : Place k K, v ∉ S → ∀ r : R, algebraMap R K r ∈ v.val := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let poles (r : R) := (finite_poles (k := k) (algebraMap R K r)).toFinset
  refine ⟨s.biUnion poles,?_⟩
  intro v hv
  let B : Subalgebra k R :=
    { v.val.toSubring.comap (algebraMap R K) with
      algebraMap_mem' := fun c => by
        change algebraMap R K (algebraMap k R c) ∈ v.val
        rw [← IsScalarTower.algebraMap_apply]
        exact v.property.2 c }
  have hb : Algebra.adjoin k (s : Set R) ≤ B := by
    apply Algebra.adjoin_le
    intro r hr
    change algebraMap R K r ∈ v.val
    by_contra hh
    exact hv (Finset.mem_biUnion.mpr ⟨r,hr,by simpa [poles] using hh⟩)
  rw [hs] at hb
  exact fun r => hb (Algebra.mem_top)
  
private theorem elliptic_field_torsion {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (W : Affine k) [W.IsElliptic] (e : W.FunctionField ≃ₐ[k] K)
    (p : ℕ) (hp : p = 2 ∨ p = 3) : Finite (killed (OrderClass k K) p) := by
  classical
  let R := W.CoordinateRing
  letI : Algebra R K := (e.toRingHom.comp (algebraMap R W.FunctionField)).toAlgebra
  let eR : W.FunctionField ≃ₐ[R] K := { e.toRingEquiv with commutes' := fun _ => rfl }
  letI : IsFractionRing R K := IsFractionRing.of_algEquiv eR
  have hc (c : k) : algebraMap R K (algebraMap k R c) = algebraMap k K c := by
    change e (algebraMap R W.FunctionField (algebraMap k R c)) = _
    rw [← IsScalarTower.algebraMap_apply,e.commutes]
  letI : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun c => (hc c).symm
  haveI : Module.Finite (Polynomial k) R := Module.Finite.of_basis (CoordinateRing.basis W)
  haveI : Algebra.FiniteType k R := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k (Polynomial k)) inferInstance
  haveI : IsDedekindDomain R := elliptic_dedekind W
  haveI := elliptic_prime_classes W p hp
  obtain ⟨S,hS⟩ := finite_type_poles (k := k) (K := K) (R := R)
  exact affine_reduction R (fun c => ⟨algebraMap k R c,hc c⟩) S hS p (by rcases hp with rfl | rfl <;> decide)

end

section

open Module Ideal Polynomial Matrix
open scoped nonZeroDivisors


private theorem colength_mul_eq {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [Algebra k R] (I J : Ideal R) (hI : I ≠ 0) (hJ : J ≠ 0)
    [Module.Finite k (R ⧸ I*J)] :
    finrank k (R ⧸ I) + finrank k (R ⧸ J) = finrank k (R ⧸ I*J) := by
  classical
  let M := I*J
  obtain ⟨x,hx⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left (I := I) (J := J)) (mul_ne_zero hI hJ)
  have hxI : x ∈ I := hx ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton x))
  have hker (r : R) : r*x ∈ M ↔ r ∈ J := by
    constructor
    · intro hr
      apply J.span_singleton_le_iff_mem.mp
      apply (mul_le_mul_iff_right₀ (a := I) (pos_iff_ne_zero.mpr hI)).mp
      rw [← hx]
      conv_rhs => rw [hx]
      rw [Ideal.sup_mul]
      apply sup_le
      · exact Ideal.mul_le_left
      · rw [Ideal.span_singleton_mul_span_singleton,mul_comm x r]
        exact M.span_singleton_le_iff_mem.mpr hr
    · intro hr
      rw [mul_comm]
      exact Ideal.mul_mem_mul hxI hr
  let m : R →ₗ[k] R ⧸ M := (Ideal.Quotient.mkₐ k M).toLinearMap.comp (LinearMap.mulRight k x)
  let f : (R ⧸ J) →ₗ[k] R ⧸ M := (J.restrictScalars k).liftQ m (by
    intro r hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker r).mpr hr))
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker r).mp (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  let g := (Ideal.Quotient.factorₐ k (show M ≤ I from Ideal.mul_le_left)).toLinearMap
  have hg : Function.Surjective g := Ideal.Quotient.factor_surjective (show M ≤ I from Ideal.mul_le_left)
  have hfg : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left r hxI)
  have hr : LinearMap.range f = LinearMap.ker g := by
    apply le_antisymm hfg
    intro z hz
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hrI : r ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hz
    rw [← hx] at hrI
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hrI
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp ht
    refine ⟨Ideal.Quotient.mk J a,?_⟩
    change Ideal.Quotient.mk M (a*x) = Ideal.Quotient.mk M (s+a*x)
    rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hs,zero_add]
  have hle := congrArg (fun H : Submodule k (R ⧸ M) => finrank k H) hr
  change finrank k (LinearMap.range f) = finrank k (LinearMap.ker g) at hle
  haveI : Module.Finite k (R ⧸ I) := Module.Finite.of_surjective g hg
  have he := g.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_of_inj hf] at hle
  rw [LinearMap.range_eq_top.mpr hg,finrank_top] at he
  change finrank k (R ⧸ I) + finrank k (R ⧸ J) = finrank k (R ⧸ M)
  omega


private theorem small_coordinates {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
    {d : ℕ} (hd : 0 < d) (b : Basis (Fin d) k[X] R) :
    ∀ (I : Ideal R) [Module.Finite k (R ⧸ I)], ∃ a : Fin d → k[X],
      (∑ i, a i • b i) ∈ I ∧ (∑ i, a i • b i) ≠ 0 ∧
      ∀ i, (a i).natDegree ≤ finrank k (R ⧸ I) / d := by
  classical
  intro I _
  let m := finrank k (R ⧸ I)
  let N := m / d
  let V := Fin d → degreeLT k (N+1)
  let coords : V →ₗ[k] (Fin d → k[X]) :=
    LinearMap.pi fun i => (degreeLT k (N+1)).subtype.comp (LinearMap.proj i)
  let v := ((b.equivFun.symm.restrictScalars k).toLinearMap).comp coords
  let f := (Ideal.Quotient.mkₐ k I).toLinearMap.comp v
  haveI : Module.Finite k (degreeLT k (N+1)) := Module.Finite.equiv (degreeLTEquiv k (N+1)).symm
  have hdim : finrank k V = d * (N+1) := by
    simp [V,Module.finrank_pi_fintype,(degreeLTEquiv k (N+1)).finrank_eq,Module.finrank_pi]
  have hni : ¬ Function.Injective f := by
    intro hf
    have hh := LinearMap.finrank_le_finrank_of_injective hf
    rw [hdim] at hh
    exact (Nat.lt_mul_div_succ m hd).not_ge (by simpa [N,m,mul_comm] using hh)
  obtain ⟨z,hz,hz0⟩ : ∃ z : V, f z = 0 ∧ z ≠ 0 := by
    by_contra! h
    exact hni ((injective_iff_map_eq_zero _).mpr h)
  have hv : v z ≠ 0 := by
    intro he
    have hc : coords z = 0 := b.equivFun.symm.injective (by simpa [v] using he)
    exact hz0 (funext fun i => Subtype.ext (congrFun hc i))
  refine ⟨coords z,?_,?_,?_⟩
  · have hm := Ideal.Quotient.eq_zero_iff_mem.mp hz
    change b.equivFun.symm (coords z) ∈ I at hm
    rwa [b.equivFun_symm_apply] at hm
  · change b.equivFun.symm (coords z) ≠ 0 at hv
    rwa [b.equivFun_symm_apply] at hv
  · intro i
    change (z i).val.natDegree ≤ N
    by_cases h0 : (z i).val = 0
    · simp [h0]
    · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp (z i).property))

private theorem norm_degree_bound {k R : Type*} [Field k] [CommRing R] [Algebra k[X] R]
    {d : ℕ} (b : Basis (Fin d) k[X] R) :
    ∃ C : ℕ, ∀ (a : Fin d → k[X]) (N : ℕ), (∀ i, (a i).natDegree ≤ N) →
      (Algebra.norm k[X] (∑ i, a i • b i)).natDegree ≤ d * (N+C) := by
  classical
  let weight := fun t : Fin d × Fin d × Fin d =>
    ((Algebra.leftMulMatrix b (b t.1)) t.2.1 t.2.2).natDegree
  let C := Finset.univ.sup weight
  have hconst (t i j : Fin d) : weight (t,i,j) ≤ C := Finset.le_sup (f := weight) (Finset.mem_univ _)
  refine ⟨C,?_⟩
  intro a N ha
  let A := Algebra.leftMulMatrix b (∑ i, a i • b i)
  have hA (i j : Fin d) : (A i j).natDegree ≤ N+C := by
    simp only [A,map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply natDegree_sum_le_of_forall_le
    intro t ht
    exact natDegree_mul_le_of_le (ha t) (hconst t i j)
  rw [Algebra.norm_eq_matrix_det b,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ hσ
  change (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natDegree ≤ _
  have he : (Equiv.Perm.sign σ • ∏ i, A (σ i) i).natDegree = (∏ i, A (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [he]
  apply (natDegree_prod_le _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hA (σ i) i))

private theorem small_norm_element {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
    {d : ℕ} (hd : 0 < d) (b : Basis (Fin d) k[X] R) :
    ∃ B : ℕ, ∀ (I : Ideal R) [Module.Finite k (R ⧸ I)], ∃ x ∈ I, x ≠ 0 ∧
      (Algebra.norm k[X] x).natDegree ≤ finrank k (R ⧸ I) + B := by
  classical
  obtain ⟨C,hC⟩ := norm_degree_bound b
  refine ⟨d*C,?_⟩
  intro I _
  obtain ⟨a,ha,h0,hdeg⟩ := small_coordinates hd b I
  refine ⟨_,ha,h0,(hC a _ hdeg).trans ?_⟩
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_div_le _ d) _

private theorem finite_ideal_quotient {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
    {d : ℕ} (b : Basis (Fin d) k[X] R) (I : Ideal R) (hI : I ≠ ⊥) :
    Module.Finite k (R ⧸ I) :=
  Module.Finite.equiv (Ideal.quotientEquivDirectSum k b hI).symm

private theorem colength_pow {k R : Type*} [Field k] [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
    {d : ℕ} (b : Basis (Fin d) k[X] R) (Q : Ideal R) (hQ : Q ≠ 0) (n : ℕ) :
    finrank k (R ⧸ Q^n) = n * finrank k (R ⧸ Q) := by
  induction n with
  | zero => rw [pow_zero,Ideal.one_eq_top,zero_mul]; exact Module.finrank_zero_of_subsingleton
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,← ih]
    haveI := finite_ideal_quotient b (Q^n*Q) (mul_ne_zero (pow_ne_zero n hQ) hQ)
    exact (colength_mul_eq (k := k) (Q^n) Q (pow_ne_zero n hQ) hQ).symm

private theorem one_pole_numerator {k R : Type*} [Field k] [CommRing R] [IsDomain R] [IsDedekindDomain R]
    [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
    {d : ℕ} (hd : 0 < d) (b : Basis (Fin d) k[X] R) (P Q : Ideal R) (hp : P ≠ ⊤)
    (h : P*Q = Ideal.span {algebraMap k[X] R X}) (C : ℕ) :
    ∃ (n : ℕ) (a : Fin d → k[X]), (∑ i, a i • b i) ∈ Q^n ∧
      (∑ i, a i • b i) ≠ 0 ∧ ∀ i, (a i).natDegree + C < n := by
  classical
  haveI := Module.Free.of_basis b
  haveI := Module.Finite.of_basis b
  have hX : algebraMap k[X] R X ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] R)).mpr X_ne_zero
  have hPQ : P*Q ≠ 0 := h ▸ Ideal.span_singleton_eq_bot.not.mpr hX
  have hP := left_ne_zero_of_mul hPQ
  have hQ := right_ne_zero_of_mul hPQ
  haveI := finite_ideal_quotient b (P*Q) hPQ
  haveI := finite_ideal_quotient b P hP
  haveI : Nontrivial (R ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hp
  have h1 := colength_mul_eq (k := k) P Q hP hQ
  rw [h,finrank_quotient_span_eq_natDegree_norm b hX,Algebra.norm_algebraMap,
    Module.finrank_eq_card_basis b, Fintype.card_fin,natDegree_X_pow] at h1
  have h2 := Module.finrank_pos (R := k) (M := R ⧸ P)
  let n := d*(C+1)
  haveI := finite_ideal_quotient b (Q^n) (pow_ne_zero _ hQ)
  obtain ⟨a,ha,h0,hdg⟩ := small_coordinates hd b (Q^n)
  refine ⟨n,a,ha,h0,?_⟩
  intro i
  have hi := hdg i
  rw [colength_pow b Q hQ] at hi
  dsimp [n] at hi
  rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ hd] at hi
  have hq : finrank k (R ⧸ Q) + 1 ≤ d := by omega
  have ht := Nat.mul_le_mul_right (C+1) hq
  dsimp [n]
  nlinarith

open IsDedekindDomain


private theorem absorb_pole {k K : Type*} [Field k] [Field K] [Algebra k K]
    (v : Place k K) {t : K} (ht : t ∉ v.val) (y : K) : ∃ n : ℕ, y/t^n ∈ v.val := by
  letI : IsDiscreteValuationRing v.val := v.property.1
  let w := (IsDiscreteValuationRing.maximalIdeal v.val).valuation K
  have hw (z : K) : w z ≤ 1 ↔ z ∈ v.val := by
    constructor
    · intro hh
      obtain ⟨b,hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hh
      exact hb ▸ b.property
    · intro hh
      exact (IsDiscreteValuationRing.maximalIdeal v.val).valuation_le_one (K := K) (⟨z,hh⟩ : v.val)
  have hwt : 1 < w t := lt_of_not_ge (fun h => ht ((hw t).mp h))
  obtain ⟨n,hn⟩ := MulArchimedean.arch (w y) hwt
  refine ⟨n,(hw _).mp ?_⟩
  rw [map_div₀,map_pow,div_le_one₀ (pow_pos (zero_lt_one.trans hwt) _)]
  exact hn

private theorem polynomial_at_infinity {k K : Type*} [Field k] [Field K] [Algebra k K]
    [Algebra k[X] K] (hc : ∀ c, algebraMap k[X] K (C c) = algebraMap k K c)
    (v : Place k K) (t : K) (he : algebraMap k[X] K X = t) (ht : t ∉ v.val)
    (a : k[X]) (y : K) {m n : ℕ} (hy : y/t^m ∈ v.val) (ha : a.natDegree+m ≤ n) :
    algebraMap k[X] K a * y / t^n ∈ v.val := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (v.val.zero_mem)
  have hinv := (v.val.mem_or_inv_mem t).resolve_left ht
  conv in algebraMap k[X] K a => rw [a.as_sum_range_C_mul_X_pow]
  rw [map_sum,Finset.sum_mul,Finset.sum_div]
  apply v.val.toSubring.sum_mem
  intro i hi
  have hi' : i + m ≤ n := by have := Finset.mem_range.mp hi; omega
  rw [map_mul,map_pow,he,hc]
  have eqn : algebraMap k K (a.coeff i) * t^i * y / t^n =
      algebraMap k K (a.coeff i) * (y/t^m) * (t⁻¹)^(n-(i+m)) := by
    set j := n-(i+m)
    have heq : n = i+m+j := (Nat.add_sub_of_le hi').symm
    conv_lhs => rw [heq,pow_add,pow_add]
    rw [inv_pow]
    field_simp
  rw [eqn]
  exact v.val.toSubring.mul_mem (v.val.toSubring.mul_mem (v.property.2 _) hy) (v.val.toSubring.pow_mem hinv _)

private theorem regular_quotient_off_prime {R K : Type*} [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (P p : HeightOneSpectrum R) (hp : p ≠ P) (Q : Ideal R) (t g : R)
    (h : P.asIdeal * Q = Ideal.span {t}) (n : ℕ) (hg : g ∈ Q^n) (ht : t ≠ 0) :
    p.valuation K (algebraMap R K g/(algebraMap R K t)^n) ≤ 1 := by
  classical
  have hh : ¬ P.asIdeal ≤ p.asIdeal := fun hle =>
    hp (HeightOneSpectrum.ext (P.isMaximal.eq_of_le p.isPrime.ne_top hle).symm)
  obtain ⟨a,ha,ha'⟩ := SetLike.not_le_iff_exists.mp hh
  have h1 : a^n*g ∈ (P.asIdeal * Q)^n := by
    rw [mul_pow]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha n) hg
  rw [h,Ideal.span_singleton_pow] at h1
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton'.mp h1
  have he := congrArg (algebraMap R K) hr
  simp only [map_mul,map_pow] at he
  let w := p.valuation K
  have ha1 : w (algebraMap R K a) = 1 := by
    rw [show w (algebraMap R K a) = p.intValuation a from p.valuation_of_algebraMap _]
    exact (p.intValuation_eq_one_iff_mem_primeCompl a).mpr ha'
  have ht0 : algebraMap R K t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ht
  have he' : algebraMap R K r = algebraMap R K a ^ n * (algebraMap R K g / algebraMap R K t ^ n) := by
    field_simp
    linear_combination he
  have hv := p.valuation_le_one (K := K) r
  change w (algebraMap R K r) ≤ 1 at hv
  rwa [he',map_mul,map_pow,ha1,one_pow,one_mul] at hv

private theorem single_pole_parameter {k K R : Type*} [Field k] [Field K] [Algebra k K]
    [CommRing R] [IsDomain R] [IsDedekindDomain R] [Algebra k R] [Algebra k[X] R]
    [IsScalarTower k k[X] R] [Algebra k[X] K] [Algebra R K] [IsFractionRing R K]
    [IsScalarTower k[X] R K] {d : ℕ} (hd : 0 < d) (b : Basis (Fin d) k[X] R)
    (hc : ∀ c, algebraMap k[X] K (C c) = algebraMap k K c)
    (P : HeightOneSpectrum R) (Q : Ideal R) (hPQ : P.asIdeal*Q = Ideal.span {algebraMap k[X] R X})
    (t : K) (he : algebraMap k[X] K X = t)
    (S : Finset (Place k K)) (hS : ∀ v : Place k K, v ∈ S ↔ t ∉ v.val) (hnS : S.Nonempty)
    (hA : ∀ v : Place k K, t ∈ v.val → ∃ p : HeightOneSpectrum R, v.val = (p.valuation K).valuationSubring) :
    ∃ x : K, x ∉ Set.range (algebraMap k K) ∧ ∀ v : Place k K,
      v.val ≠ (P.valuation K).valuationSubring → x ∈ v.val := by
  classical
  haveI := Module.Free.of_basis b
  have hX : algebraMap k[X] R X ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] R)).mpr X_ne_zero
  have hT : algebraMap R K (algebraMap k[X] R X) = t :=
    (IsScalarTower.algebraMap_apply k[X] R K X).symm.trans he
  have ht0 : t ≠ 0 := hT ▸ (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hX
  have hloc (v : S) (i : Fin d) := absorb_pole v.val ((hS v.val).mp v.property) (algebraMap R K (b i))
  choose m hm using hloc
  let B := Finset.univ.sup (fun z : S × Fin d => m z.1 z.2)
  have hb (v : S) (i : Fin d) : m v i ≤ B :=
    Finset.le_sup (f := fun z : S × Fin d => m z.1 z.2) (Finset.mem_univ (v,i))
  obtain ⟨n,a,ha,ha0,haN⟩ := one_pole_numerator hd b P.asIdeal Q P.isPrime.ne_top hPQ B
  let g := ∑ i, a i • b i
  let x := algebraMap R K g/t^n
  have hx0 : x ≠ 0 := div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha0) (pow_ne_zero _ ht0)
  have hn : n ≠ 0 := by have := haN ⟨0,hd⟩; omega
  have hreg (v : S) (j : ℕ) (hj : n-1 ≤ j) : algebraMap R K g/t^j ∈ v.val.val := by
    simp only [g,map_sum,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply,Finset.sum_div]
    apply v.val.val.toSubring.sum_mem
    intro i _
    apply polynomial_at_infinity hc v.val t he ((hS _).mp v.property) _ _ (hm v i)
    have := hb v i
    have := haN i
    omega
  refine ⟨x,?_,?_⟩
  · rintro ⟨c,hc'⟩
    obtain ⟨v,hv⟩ := hnS
    have h := hreg ⟨v,hv⟩ (n-1) le_rfl
    have heq : algebraMap R K g/t^(n-1) = x*t := by
      have hpow : t^n = t^(n-1)*t := by rw [← pow_succ]; congr 1; omega
      dsimp [x]
      rw [hpow]
      field_simp
    rw [heq,← hc'] at h
    have hc0 : c ≠ 0 := fun hh => hx0 (hc' ▸ (map_eq_zero _).mpr hh)
    have hu := v.val.toSubring.mul_mem (v.property.2 c⁻¹) h
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc0,map_one,one_mul] at hu
    exact (hS _).mp hv hu
  · intro v hv
    by_cases hs : v ∈ S
    · exact hreg ⟨v,hs⟩ n (Nat.sub_le _ _)
    obtain ⟨p,hp⟩ := hA v (Classical.not_not.mp (fun h => hs ((hS v).mpr h)))
    have hp' : p ≠ P := fun h => hv (h ▸ hp)
    rw [hp]
    change p.valuation K (algebraMap R K g/t^n) ≤ 1
    rw [← hT]
    exact regular_quotient_off_prime P p hp' Q _ _ hPQ n ha hX

private theorem one_pole_chart (k K : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    [Algebra k[X] K] [IsScalarTower k[X] (RatFunc k) K] :
    ∃ x : K, x ∉ Set.range (algebraMap k K) ∧ ∃ w : Place k K, ∀ v : Place k K, v ≠ w → x ∈ v.val := by
  classical
  let R := FunctionField.ringOfIntegers k K
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : Algebra k R := ((algebraMap k[X] R).comp (algebraMap k k[X])).toAlgebra
  letI : IsScalarTower k k[X] R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.IsTorsionFree k[X] R := Module.isTorsionFree_iff_algebraMap_injective.mpr (FunctionField.ringOfIntegers.algebraMap_injective k K)
  letI : IsFractionRing R K := integralClosure.isFractionRing_of_finite_extension (RatFunc k) K
  letI : IsDedekindDomain R := integralClosure.isDedekindDomain k[X] (RatFunc k) K
  let b := Module.finBasis k[X] R
  let t := algebraMap k[X] K X
  have hc (c : k) : algebraMap k[X] K (C c) = algebraMap k K c := by
    rw [IsScalarTower.algebraMap_apply k[X] (RatFunc k) K,IsScalarTower.algebraMap_apply k (RatFunc k) K]
    rfl
  have hX := (map_ne_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective k K)).mpr (X_ne_zero (R := k))
  have hn : Ideal.span {algebraMap k[X] R X} ≠ ⊤ := by
    intro hh
    have he := finrank_quotient_span_eq_natDegree_norm b hX
    rw [hh,Algebra.norm_algebraMap,natDegree_X_pow] at he
    have hz : finrank k (R ⧸ (⊤ : Ideal R)) = 0 := Module.finrank_zero_of_subsingleton
    have hd := Module.finrank_pos (R := k[X]) (M := R)
    omega
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal _ hn
  have hM0 : M ≠ ⊥ := fun h => hX (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp (h ▸ hle)))
  let P : HeightOneSpectrum R := ⟨M,hM.isPrime,hM0⟩
  obtain ⟨Q,hQ⟩ := Ideal.dvd_iff_le.mpr hle
  let S := (finite_poles (k := k) t).toFinset
  have hS (v : Place k K) : v ∈ S ↔ t ∉ v.val := (finite_poles (k := k) t).mem_toFinset
  have ht : t ∉ Set.range (algebraMap k K) := by
    rintro ⟨c,h⟩
    rw [← hc] at h
    have hh : Function.Injective (algebraMap k[X] K) := by
      rw [IsScalarTower.algebraMap_eq k[X] R K]
      exact (IsFractionRing.injective R K).comp (FunctionField.ringOfIntegers.algebraMap_injective k K)
    exact X_ne_C c (hh h).symm
  obtain ⟨v,hv⟩ := (poles_of_nonconstant t ht).1
  obtain ⟨x,hx,hreg⟩ := single_pole_parameter (Module.finrank_pos (R := k[X]) (M := R)) b hc P Q hQ.symm t rfl S hS ⟨v,(hS _).mpr hv⟩ (by
    intro w hwt
    apply valuation_above_dedekind
    · obtain ⟨W,hW⟩ := w
      change W ≠ ⊤
      rintro rfl
      exact hW.1.not_a_field' IsLocalRing.maximalIdeal_eq_bot
    · intro r
      have hpoly (a : k[X]) : algebraMap k[X] K a ∈ w.val := by
        induction a using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add]; exact w.val.add_mem _ _ hp hq
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc]
          exact w.val.mul_mem _ _ (w.property.2 c) (w.val.toSubring.pow_mem hwt n)
      letI : Algebra k[X] w.val := ((algebraMap k[X] K).codRestrict w.val.toSubring hpoly).toAlgebra
      letI : IsScalarTower k[X] w.val K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hi : IsIntegral w.val (r:K) := r.property.tower_top
      obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
      change (r : K) ∈ w.val
      rw [← hu]
      exact u.property)
  obtain ⟨w,hw⟩ := (poles_of_nonconstant x hx).1
  have he := Classical.not_not.mp (fun h => hw (hreg w h))
  exact ⟨x,hx,w,fun u h => hreg u fun hu => h (Subtype.ext (hu.trans he.symm))⟩

private theorem bounded_representatives {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R]
    {d : ℕ} (hd : 0 < d) (b : Basis (Fin d) k[X] R) :
    ∃ B : ℕ, ∀ C : ClassGroup R, ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = C ∧
      finrank k (R ⧸ I.val) ≤ B := by
  obtain ⟨B,hB⟩ := small_norm_element hd b
  refine ⟨B,?_⟩
  intro C
  obtain ⟨I,he⟩ := ClassGroup.mk0_surjective C⁻¹
  have hI : I.val ≠ 0 := nonZeroDivisors.ne_zero I.property
  haveI := finite_ideal_quotient b I.val hI
  obtain ⟨x,hx,hx0,hn⟩ := hB I.val
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (I.val.span_singleton_le_iff_mem.mpr hx)
  have hJ0 : J ≠ 0 := by
    rintro rfl
    apply hx0
    apply Ideal.span_singleton_eq_bot.mp
    simpa using hJ
  let J' : (Ideal R)⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hJ0⟩
  have hc : ClassGroup.mk0 J' = (ClassGroup.mk0 I)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨x,hx0,by change J * I.val = _; rw [mul_comm,hJ]⟩
  refine ⟨J',by simpa [he] using hc,?_⟩
  haveI := finite_ideal_quotient b (I.val*J) (mul_ne_zero hI hJ0)
  have hh := colength_mul_eq (k := k) I.val J hI hJ0
  rw [← hJ,finrank_quotient_span_eq_natDegree_norm b hx0] at hh
  change finrank k (R ⧸ J) ≤ B
  omega


end

section

open Module Ideal Polynomial
open scoped nonZeroDivisors

private theorem small_annihilator {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    [Algebra k[X] R] [IsScalarTower k k[X] R] (I : Ideal R) [Module.Finite k (R ⧸ I)] :
    ∃ q : k[X], q ≠ 0 ∧ q.natDegree ≤ finrank k (R ⧸ I) ∧ algebraMap k[X] R q ∈ I := by
  classical
  let n := finrank k (R ⧸ I)
  let l : degreeLT k (n+1) →ₗ[k] R ⧸ I :=
    (Ideal.Quotient.mkₐ k I).toLinearMap.comp
      (((IsScalarTower.toAlgHom k k[X] R).toLinearMap).comp (degreeLT k (n+1)).subtype)
  haveI : Module.Finite k (degreeLT k (n+1)) := Module.Finite.equiv (degreeLTEquiv k (n+1)).symm
  have h : ¬ Function.Injective l := by
    intro hi
    have le := LinearMap.finrank_le_finrank_of_injective hi
    rw [(degreeLTEquiv k (n+1)).finrank_eq,Module.finrank_pi] at le
    simp [n] at le
  obtain ⟨q,hq,hq0⟩ : ∃ q, l q = 0 ∧ q ≠ 0 := by
    by_contra! hn
    exact h ((injective_iff_map_eq_zero _).mpr hn)
  have hq' : (q : k[X]) ≠ 0 := by
    intro he
    exact hq0 (Subtype.ext he)
  exact ⟨q,hq',Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hq').mpr
    (mem_degreeLT.mp q.property)),Ideal.Quotient.eq_zero_iff_mem.mp hq⟩

private theorem residue_cancel {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (w : OMA.S_mo_129993.Place k K) (z : w.val) :
    ∃ c : k, z - ⟨algebraMap k K c,w.property.2 c⟩ ∈ IsLocalRing.maximalIdeal w.val := by
  classical
  let W := w.val
  letI : IsDiscreteValuationRing W := w.property.1
  let f : k →+* W := (algebraMap k K).codRestrict W.toSubring w.property.2
  letI : Algebra k W := f.toAlgebra
  letI : IsScalarTower k W K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let L := IsLocalRing.ResidueField W
  letI : Algebra k L := ((IsLocalRing.residue W).comp f).toAlgebra
  letI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let a : L := IsLocalRing.residue W z
  have ha : IsIntegral k a := by
    by_contra hn
    have ht : Transcendental k a := fun h => hn (isAlgebraic_iff_isIntegral.mp h)
    have hz : Transcendental k (z : K) := by
      rintro ⟨p,hp,he⟩
      apply ht
      refine ⟨p,hp,?_⟩
      have h1 : aeval z p = 0 := by
        apply Subtype.val_injective
        change (IsScalarTower.toAlgHom k W K) (aeval z p) = 0
        rwa [← aeval_algHom_apply]
      change aeval ((IsScalarTower.toAlgHom k W L) z) p = 0
      rw [aeval_algHom_apply,h1,map_zero]
    let F := IntermediateField.adjoin k ({(z:K)} : Set K)
    letI : FiniteDimensional F K := FunctionField.finiteDimensional_of_adjoin_transcendental hz
    let g : k[X] →+* W := (aeval z).toRingHom
    have hg (p : k[X]⁰) : IsUnit (g p) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      change IsLocalRing.residue W (aeval z (p : k[X])) ≠ 0
      change (IsScalarTower.toAlgHom k W L) (aeval z (p : k[X])) ≠ 0
      rw [← aeval_algHom_apply]
      exact fun h => ht ⟨p,nonZeroDivisors.ne_zero p.property,h⟩
    let l : RatFunc k →+* W := IsLocalization.lift hg
    have hl (p : k[X]) : l (algebraMap k[X] (RatFunc k) p) = g p :=
      IsLocalization.lift_eq _ _
    let e := RatFunc.algEquivOfTranscendental (z:K) hz
    have he : W.subtype.comp l = (algebraMap F K).comp e.toRingEquiv.toRingHom := by
      apply IsFractionRing.ringHom_ext (A := k[X])
      intro p
      change ((l (algebraMap k[X] (RatFunc k) p) : W) : K) = _
      rw [hl]
      change ((aeval z p : W) : K) = _
      rw [show ((aeval z p : W) : K) = aeval (z:K) p by
        exact (aeval_algHom_apply (IsScalarTower.toAlgHom k W K) z p).symm]
      rw [← RatFunc.aeval_X_left_eq_algebraMap]
      change aeval (z:K) p = (IsScalarTower.toAlgHom k F K) (e (aeval RatFunc.X p))
      rw [← aeval_algHom_apply,← aeval_algHom_apply]
      change aeval (z:K) p = aeval ((e RatFunc.X : F) : K) p
      rw [RatFunc.algEquivOfTranscendental_X]
    let j : F →+* W := l.comp e.symm.toRingEquiv.toRingHom
    letI : Algebra F W := j.toAlgebra
    letI : IsScalarTower F W K := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap F K x = (W.subtype.comp l) (e.symm x)
      rw [he]
      simp
    have hall (x : K) : x ∈ W := by
      have hx : IsIntegral W x := (Algebra.IsIntegral.isIntegral (R := F) x).tower_top
      obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx
      exact hy ▸ y.property
    apply w.property.1.not_a_field'
    rw [eq_bot_iff]
    intro u hu
    rw [Ideal.mem_bot]
    by_contra hu0
    have hu0' : (u:K) ≠ 0 := fun he => hu0 (Subtype.ext he)
    have hehe : IsUnit u := IsUnit.of_mul_eq_one ⟨(u:K)⁻¹,hall _⟩ (Subtype.ext (mul_inv_cancel₀ hu0'))
    exact hu hehe
  obtain ⟨c,hc'⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
    (⟨a,ha⟩ : integralClosure k L)
  have hc : algebraMap k L c = a := congrArg Subtype.val hc'
  refine ⟨c,?_⟩
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  change IsLocalRing.residue W (z - f c) = 0
  rw [map_sub,sub_eq_zero]
  exact hc.symm

private def poleBall {k R K : Type*} [Field k] [CommRing R] [Field K]
    [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (h : ∀ c : k, v (algebraMap k K c) ≤ 1)
    (q : WithZero (Multiplicative ℤ)) : Submodule k R where
  carrier := {r | v (algebraMap R K r) ≤ q}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [map_add]
    exact (v.map_add _ _).trans (max_le ha hb)
  smul_mem' := by
    intro c a ha
    change v (algebraMap R K (c • a)) ≤ q
    rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply,map_mul]
    exact (mul_le_mul_of_nonneg_right (h c) (zero_le : 0 ≤ v (algebraMap R K a))).trans (by simpa using ha)

private theorem poleBall_finite {k R K : Type*} [Field k] [CommRing R] [IsDomain R] [Field K]
    [Algebra k R] [Algebra R K] [Algebra k K] [IsScalarTower k R K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (h : ∀ c : k, v (algebraMap k K c) ≤ 1)
    (hv : ∀ r : R, r ≠ 0 → 1 ≤ v (algebraMap R K r)) (q : WithZero (Multiplicative ℤ))
    (t : R) (ht : q < v (algebraMap R K t)) [Module.Finite k (R ⧸ Ideal.span {t})] :
    Module.Finite k (poleBall (R := R) v h q) := by
  let l := (Ideal.Quotient.mkₐ k (Ideal.span {t})).toLinearMap.comp (poleBall (R := R) v h q).subtype
  apply Module.Finite.of_injective l
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  by_contra hn
  have hx0 : (x : R) ≠ 0 := fun e => hn (Subtype.ext e)
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (by simpa using hy.symm)
  have hh := x.property
  change v (algebraMap R K (x:R)) ≤ q at hh
  change y*t = (x:R) at hy
  rw [← hy,map_mul,map_mul] at hh
  have hvy := mul_le_mul_of_nonneg_right (hv y hy0) (zero_le : 0 ≤ v (algebraMap R K t))
  rw [one_mul] at hvy
  exact ht.not_ge (hvy.trans hh)


end

section

open Ideal Module
open scoped nonZeroDivisors

/- If a nonzero g has smaller pole order than f, the ideal (g)I/(f)
represents the same class as I and its p-th power has a generator with
smaller pole order. -/
private theorem minimal_tangent_strict {R K : Type*} [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (v : Valuation K (WithZero (Multiplicative ℤ)))
    (hv : ∀ r : R, r ≠ 0 → 1 ≤ v (algebraMap R K r))
    (p : ℕ) (hp : 0 < p) (I : (Ideal R)⁰) (f : R) (hf : f ≠ 0)
    (hI : I.val ^ p = Ideal.span {f})
    (hmin : ∀ (J : (Ideal R)⁰) (g : R), ClassGroup.mk0 J = ClassGroup.mk0 I →
      J.val ^ p = Ideal.span {g} → v (algebraMap R K f) ≤ v (algebraMap R K g))
    (g : R) (hg : g ∈ I.val ^ (p-1)) (hlt : v (algebraMap R K g) < v (algebraMap R K f)) :
    g = 0 := by
  classical
  by_contra hg0
  have hI0 := nonZeroDivisors.ne_zero I.property
  have hs : I.val * Ideal.span {g} ≤ Ideal.span {f} := by
    rw [← hI]
    have hh : Ideal.span {g} ≤ I.val ^ (p-1) := (Ideal.span_singleton_le_iff_mem _).mpr hg
    have hh' : I.val * Ideal.span {g} ≤ I.val * I.val ^ (p-1) := by
      exact Ideal.mul_le.mpr (fun a ha b hb => Ideal.mul_mem_mul ha (hh hb))
    rwa [← pow_succ',Nat.sub_add_cancel hp] at hh'
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hs
  have hJ0 : J ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hI0 (Ideal.span_singleton_eq_bot.not.mpr hg0)) (by simpa using hJ)
  let J' : (Ideal R)⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hJ0⟩
  have hcls : ClassGroup.mk0 J' = ClassGroup.mk0 I :=
    ClassGroup.mk0_eq_mk0_iff.mpr ⟨f,g,hf,hg0,by rw [mul_comm (Ideal.span {g}),hJ]⟩
  have hcp : (J^p).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem J'.property p)).mp
    change ClassGroup.mk0 (J'^p) = 1
    rw [map_pow,hcls,← map_pow]
    exact (ClassGroup.mk0_eq_one_iff (pow_mem I.property p)).mpr
      (hI.symm ▸ ⟨f,rfl⟩)
  letI : (J^p).IsPrincipal := hcp
  let r := Submodule.IsPrincipal.generator (J^p)
  have hr : J^p = Ideal.span {r} := (Ideal.span_singleton_generator _).symm
  have hval : v (algebraMap R K f) ≤ v (algebraMap R K r) := hmin J' r hcls hr
  have hr0 : r ≠ 0 := fun he => pow_ne_zero p hJ0 (by simpa [he] using hr)
  have hpow := congrArg (fun A : Ideal R => A ^ p) hJ
  rw [mul_pow,mul_pow,hI,Ideal.span_singleton_pow,Ideal.span_singleton_pow,hr,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton] at hpow
  have hm : f*g^p ∈ Ideal.span {f^p*r} := hpow ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨s,hs⟩ := Ideal.mem_span_singleton'.mp hm
  have hvpow := congrArg (fun x : R => v (algebraMap R K x)) hs
  simp only [map_mul,map_pow] at hvpow
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact (mul_ne_zero hf (pow_ne_zero p hg0)) (by simpa using hs.symm)
  have h0 := (v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hf))
  have hpos := bot_lt_iff_ne_bot.mpr h0
  have ht : v (algebraMap R K f) * v (algebraMap R K f)^p ≤
      v (algebraMap R K s) * (v (algebraMap R K f)^p * v (algebraMap R K r)) := by
    calc
      _ ≤ 1 * (v (algebraMap R K f)^p * v (algebraMap R K r)) := by
        rw [one_mul,mul_comm (v (algebraMap R K f))]
        exact mul_le_mul_of_nonneg_left hval zero_le
      _ ≤ _ := mul_le_mul_of_nonneg_right (hv s hs0) zero_le
  rw [hvpow] at ht
  exact ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt zero_le hp.ne') hpos).not_ge ht)


end

section

open scoped nonZeroDivisors
open Polynomial

/- The derivation on the rational subfield gives an algebra structure on
the ring of dual numbers. Formal smoothness lifts the residue map. -/
private theorem extend_rat_deriv {k L : Type*} [Field k] [CharZero k] [Field L] [Algebra k L]
    (x : L) (hx : Transcendental k x) (d : Derivation k (RatFunc k) (RatFunc k))
    (hd : d RatFunc.X = 1) : ∃ D : Derivation k L L, D x = 1 := by
  classical
  let F := RatFunc k
  let e := RatFunc.algEquivOfTranscendental x hx
  let h : F →ₐ[k] L := (IntermediateField.val _).comp e.toAlgHom
  letI : Algebra F L := h.toRingHom.toAlgebra
  letI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq fun c => (h.commutes c).symm
  letI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let U := TrivSqZeroExt L L
  let j : F →+* U :=
    { toFun := fun a => ⟨h a,h (d a)⟩
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun a b => by
        ext
        · exact map_add h a b
        · change h (d (a+b)) = h (d a) + h (d b)
          rw [map_add,map_add]
      map_mul' := fun a b => by
        ext
        · exact map_mul h a b
        · change h (d (a*b)) = h a * h (d b) + h (d a) * h b
          rw [d.leibniz]
          simp [smul_eq_mul,mul_comm] }
  letI : Algebra F U := j.toAlgebra
  let π : U →ₐ[F] L :=
    { (TrivSqZeroExt.fstHom k L L).toRingHom with commutes' := fun _ => rfl }
  have hp : Function.Surjective π := fun y => ⟨⟨y,0⟩,rfl⟩
  let I := RingHom.ker π.toRingHom
  have hi : I ^ 2 = ⊥ := by
    rw [pow_two,eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    have h1 : a.fst = 0 := ha
    have h2 : b.fst = 0 := hb
    rw [Ideal.mem_bot]
    ext
    · change a.fst * b.fst = 0
      rw [h1,zero_mul]
    · change a.fst * b.snd + a.snd * b.fst = 0
      rw [h1,h2,zero_mul,mul_zero,zero_add]
  let g := Ideal.quotientKerAlgEquivOfSurjective (f := π) hp
  obtain ⟨S,_,hS⟩ := exists_isTranscendenceBasis_superset (R := F) (s := (∅ : Set L)) (by
    change AlgebraicIndependent F (fun z : (∅ : Set L) => (z:L))
    exact algebraicIndependent_empty_type (K := F) (x := fun z : (∅ : Set L) => (z:L)))
  let M := IntermediateField.adjoin F (Set.range (fun z : S => (z:L)))
  letI : Algebra.IsAlgebraic M L := hS.isAlgebraic_field
  letI : Algebra.FormallySmooth F M := Algebra.FormallySmooth.adjoin_of_algebraicIndependent hS.1
  letI : Algebra.FormallyEtale M L := Algebra.FormallyEtale.of_isSeparable M L
  letI : Algebra.FormallySmooth F L := Algebra.FormallySmooth.comp F M L
  let l := Algebra.FormallySmooth.lift I (show IsNilpotent I from ⟨2,hi⟩) g.symm.toAlgHom
  have hl (y : L) : (l y).fst = y := by
    change π (l y) = y
    rw [show π (l y) = g (Ideal.Quotient.mk I (l y)) from rfl]
    dsimp only [l]
    have hh := Algebra.FormallySmooth.mk_lift I (show IsNilpotent I from ⟨2,hi⟩) g.symm.toAlgHom y
    exact (congrArg g hh).trans (g.apply_symm_apply y)
  let D : Derivation k L L := Derivation.mk'
    { toFun := fun y => (l y).snd
      map_add' := fun a b => by
        change (l (a+b)).snd = (l a).snd + (l b).snd
        rw [map_add,TrivSqZeroExt.snd_add]
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, Algebra.smul_def]
        rw [IsScalarTower.algebraMap_apply k F L c, map_mul,l.commutes]
        change h (algebraMap k F c) * (l a).snd + h (d (algebraMap k F c)) * (l a).fst = _
        rw [d.map_algebraMap,map_zero,zero_mul,add_zero]
        change h (algebraMap k F c) * (l a).snd = h (algebraMap k F c) * (l a).snd
        rfl }
    (fun a b => by
      change (l (a*b)).snd = a • (l b).snd + b • (l a).snd
      rw [map_mul,TrivSqZeroExt.snd_mul,hl,hl]
      change a * _ + _ * b = a * _ + b * _
      rw [mul_comm _ b])
  have hx' : algebraMap F L RatFunc.X = x := by
    change (e RatFunc.X : L) = x
    rw [RatFunc.algEquivOfTranscendental_X]
  refine ⟨D,?_⟩
  change (l x).snd = 1
  rw [← hx',l.commutes]
  change h (d RatFunc.X) = 1
  rw [hd,map_one]


end

section

open Module Ideal Polynomial
open scoped nonZeroDivisors

private noncomputable def wordProduct {R : Type*} [CommRing R] (a b : R) {n : ℕ}
    (e : Fin n → Bool) : R := ∏ i, if e i then a else b

private theorem two_generated_pow {R : Type*} [CommRing R] (a b : R) (p : ℕ) :
    (Ideal.span ({a,b} : Set R))^p = Ideal.span (Set.range (@wordProduct R _ a b p)) := by
  classical
  induction p with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top]
    have h : Set.range (@wordProduct R _ a b 0) = {1} := by
      ext x
      simp [wordProduct,eq_comm (a := (1 : R))]
    rw [h,Ideal.span_singleton_one]
  | succ n hn =>
    rw [pow_succ',hn,Ideal.span_mul_span]
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,z,⟨e,rfl⟩,rfl⟩
      rcases (by simpa using hy : y = a ∨ y = b) with rfl | rfl
      · exact ⟨Fin.cons true e,by simp [wordProduct,Fin.prod_univ_succ]⟩
      · exact ⟨Fin.cons false e,by simp [wordProduct,Fin.prod_univ_succ]⟩
    · rintro ⟨e,rfl⟩
      refine ⟨(if e 0 then a else b),by cases e 0 <;> simp,wordProduct a b (fun i => e i.succ),
        ⟨_,rfl⟩,?_⟩
      simp [wordProduct,Fin.prod_univ_succ]

private theorem polynomial_reduction {k R : Type*} [Field k] [CommRing R] [Algebra k[X] R]
    {d : ℕ} (b : Basis (Fin d) k[X] R) (q : k[X]) (hq : q ≠ 0) (r : R) :
    ∃ r₁ r₂ : R, r = r₁ + algebraMap k[X] R q * r₂ ∧
      ∃ a : Fin d → k[X], (∀ i, (a i).natDegree ≤ q.natDegree) ∧
        r₁ = ∑ i, a i • b i := by
  classical
  let a₁ (i : Fin d) := b.repr r i % q
  let a₂ (i : Fin d) := b.repr r i / q
  refine ⟨∑ i, a₁ i • b i,∑ i, a₂ i • b i,?_,a₁,?_,rfl⟩
  · rw [Finset.mul_sum,← Finset.sum_add_distrib]
    conv_lhs => rw [← b.sum_repr r]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Algebra.smul_def,smul_smul,← add_smul]
    congr 1
    exact (EuclideanDomain.mod_add_div _ _).symm
  · intro i
    by_cases he : a₁ i = 0
    · simp [he]
    · apply Nat.le_of_lt
      exact (natDegree_lt_natDegree_iff he).mpr (Polynomial.degree_mod_lt _ hq)

/- Reduce a second generator modulo q and the coefficients of a power
expression modulo q^p. The discarded terms combine into one multiple of q^p. -/
private theorem bounded_ideal_certificate {k R : Type*} [Field k] [CommRing R] [IsDomain R]
    [IsDedekindDomain R] [Algebra k[X] R] [FaithfulSMul k[X] R] {d : ℕ} (b : Basis (Fin d) k[X] R)
    (I : Ideal R) (hI : I ≠ 0) (q : k[X]) (hq : q ≠ 0) (hqI : algebraMap k[X] R q ∈ I)
    (p : ℕ) (f : R) (hf : f ∈ I^p) :
    ∃ (g c : R) (u : (Fin p → Bool) → R),
      g ∈ I ∧ f = (algebraMap k[X] R q)^p * c +
        ∑ e, u e * wordProduct (algebraMap k[X] R q) g e ∧
      (∃ a : Fin d → k[X], (∀ i, (a i).natDegree ≤ q.natDegree) ∧ g = ∑ i, a i • b i) ∧
      ∀ e, ∃ a : Fin d → k[X], (∀ i, (a i).natDegree ≤ p*q.natDegree) ∧
        u e = ∑ i, a i • b i := by
  classical
  let Q := algebraMap k[X] R q
  obtain ⟨g₀,hg₀⟩ := IsDedekindDomain.exists_sup_span_eq
    ((Ideal.span_singleton_le_iff_mem I).mpr hqI) (Ideal.span_singleton_eq_bot.not.mpr ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] R)).mpr hq))
  obtain ⟨g,g₂,hg,hgc⟩ := polynomial_reduction b q hq g₀
  have hgs : Ideal.span {Q} ⊔ Ideal.span {g} = I := by
    apply le_antisymm
    · apply sup_le ((Ideal.span_singleton_le_iff_mem I).mpr hqI)
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      have h0 : g₀ ∈ I := hg₀ ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
      rw [hg] at h0
      have := Ideal.sub_mem I h0 (I.mul_mem_right g₂ hqI)
      rwa [add_sub_cancel_right] at this
    · rw [← hg₀]
      apply sup_le le_sup_left
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [hg]
      exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
        (Ideal.mem_sup_left ((Ideal.span {Q}).mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))))
  have hgI : g ∈ I := hgs ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have hspan : I^p = Ideal.span (Set.range (@wordProduct R _ Q g p)) := by
    rw [← hgs,← Ideal.span_union]
    simp only [Set.singleton_union]
    exact two_generated_pow Q g p
  rw [hspan] at hf
  change f ∈ Submodule.span R (Set.range (@wordProduct R _ Q g p)) at hf
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  rw [Finsupp.sum_fintype _ _ (by simp)] at hw
  choose u v huv hu using fun e : Fin p → Bool => polynomial_reduction b (q^p) (pow_ne_zero _ hq) (w e)
  refine ⟨g,∑ e, v e * wordProduct Q g e,u,hgI,?_,hgc,?_⟩
  · rw [← hw,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [huv, map_pow]
    simp only [smul_eq_mul,add_mul]
    change u e * wordProduct Q g e + (Q^p * v e) * wordProduct Q g e =
      Q^p * (v e * wordProduct Q g e) + u e * wordProduct Q g e
    rw [mul_assoc,add_comm]
  · simpa [Polynomial.natDegree_pow,mul_comm] using hu


end

section

open Module
open MvPolynomial
open scoped nonZeroDivisors

private noncomputable def parameterIdeal {k σ : Type*} [Field k] (Z : Set (σ → k)) : Ideal (MvPolynomial σ k) :=
  ⨅ x : Z, RingHom.ker (aeval x.val).toRingHom

private theorem parameterIdeal_mem {k σ : Type*} [Field k] {Z : Set (σ → k)}
    {q : MvPolynomial σ k} : q ∈ parameterIdeal Z ↔ ∀ x ∈ Z, aeval x q = 0 := by
  simp [parameterIdeal,Ideal.mem_iInf]

private theorem deriv_eval {k σ L : Type*} [Field k] [Field L] [Algebra k L]
    (f : MvPolynomial σ k →ₐ[k] L) (D : Derivation k L L) (a : σ → MvPolynomial σ k) (c : L)
    (ha : ∀ i, f (a i) = c * D (f (X i))) (q : MvPolynomial σ k) :
    f (mkDerivation k a q) = c * D (f q) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [show C r = algebraMap k (MvPolynomial σ k) r from rfl]
  | add p q hp hq => simp [hp,hq,mul_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,mkDerivation_X,ha,hp,map_mul,D.leibniz]
    simp only [smul_eq_mul]
    ring

private def jetValue {R M : Type*} (a : R) (b : M) : TrivSqZeroExt R M := ⟨a,b⟩

private noncomputable def parameterEval {k σ : Type*} [Field k]
    (x y : σ → k) : MvPolynomial σ k →+* TrivSqZeroExt k k :=
  eval₂Hom (TrivSqZeroExt.inlAlgHom k k k).toRingHom (fun i => jetValue (x i) (y i))

private theorem deriv_point {k σ : Type*} [Field k] (x : σ → k) (a : σ → MvPolynomial σ k)
    (q : MvPolynomial σ k) :
    parameterEval x (fun i => aeval x (a i)) q
      = jetValue (aeval x q) (aeval x (mkDerivation k a q)) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    have hh : mkDerivation k a (C r) = 0 := (mkDerivation k a).map_algebraMap r
    unfold parameterEval
    rw [hh,map_zero,aeval_C,MvPolynomial.eval₂Hom_C] <;> rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq]
    rfl
  | mul_X p i hp =>
    rw [map_mul,hp,show parameterEval x (fun j => aeval x (a j)) (X i) = jetValue (x i) (aeval x (a i))
      from eval₂Hom_X' _ _ _,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    simp only [map_mul,map_add,aeval_X,mkDerivation_X]
    apply TrivSqZeroExt.ext
    · rfl
    · change aeval x p * aeval x (a i) + aeval x (mkDerivation k a p) * x i = _
      rw [mul_comm (aeval x (mkDerivation k a p))]
      rfl

set_option maxHeartbeats 1200000 in
-- A transcendental coordinate gives a derivation at the generic point. Clearing
-- its denominators produces tangent vectors at the points of the set.
private theorem parameter_finite {k : Type u} {σ : Type v} [Field k] [IsAlgClosed k] [Finite σ]
    (hDeriv : ∀ {L : Type (max u v)} [Field L] [Algebra k L] (x : L),
      Transcendental k x → ∃ D : Derivation k L L, D x ≠ 0)
    (Z : Set (σ → k)) (i : σ)
    (htan : ∀ x ∈ Z, ∀ y : σ → k,
      (∀ q ∈ parameterIdeal Z, parameterEval x y q = 0) →
      y i = 0) : ((fun x => x i) '' Z).Finite := by
  classical
  letI := Fintype.ofFinite σ
  let P := MvPolynomial σ k
  have hW : WellFounded ((· > ·) : Ideal P → Ideal P → Prop) := wellFounded_gt
  suffices h : ∀ J : Ideal P, ∀ Z : Set (σ → k), parameterIdeal Z = J →
      (∀ x ∈ Z, ∀ y : σ → k,
        (∀ q ∈ J, parameterEval x y q = 0) → y i = 0) →
      ((fun x => x i) '' Z).Finite from h _ Z rfl htan
  intro J
  induction J using hW.induction with
  | h J ih =>
    intro Z hJ hZ
    rcases Set.eq_empty_or_nonempty Z with rfl | hne
    · simp
    have htop : J ≠ ⊤ := by
      intro he
      obtain ⟨x,hx⟩ := hne
      have h1 : (1 : P) ∈ parameterIdeal Z := hJ.symm ▸ (he.symm ▸ Submodule.mem_top)
      have hzero := parameterIdeal_mem.mp h1 x hx
      rw [map_one] at hzero
      exact one_ne_zero hzero
    by_cases hpr : J.IsPrime
    · letI : J.IsPrime := hpr
      let A := P ⧸ J
      let L := FractionRing A
      let p : P →ₐ[k] A := Ideal.Quotient.mkₐ k J
      let f : P →ₐ[k] L := (IsScalarTower.toAlgHom k A L).comp p
      have hf (q : P) : f q = 0 ↔ q ∈ J :=
        (map_eq_zero_iff (algebraMap A L) (IsFractionRing.injective A L)).trans Ideal.Quotient.eq_zero_iff_mem
      have hInt : IsIntegral k (f (X i)) := by
        by_contra hn
        obtain ⟨D,hD⟩ := hDeriv (f (X i)) (fun h => hn (isAlgebraic_iff_isIntegral.mp h))
        let g (j : σ) : L := D (f (X j))
        let d := IsLocalization.commonDenom A⁰ Finset.univ g
        let a₀ (j : σ) := IsLocalization.integerMultiple A⁰ Finset.univ g ⟨j,Finset.mem_univ j⟩
        choose a ha using fun j => Ideal.Quotient.mkₐ_surjective k J (a₀ j)
        have he (j : σ) : f (a j) = algebraMap A L d * D (f (X j)) := by
          change algebraMap A L (p (a j)) = _
          rw [ha j]
          have hh := IsLocalization.map_integerMultiple A⁰ Finset.univ g ⟨j,Finset.mem_univ j⟩
          change algebraMap A L (a₀ j) = (d : A) • g j at hh
          exact hh.trans (Algebra.smul_def (d : A) (g j))
        have hzero (q : P) (hq : q ∈ J) : mkDerivation k a q ∈ J := by
          apply (hf _).mp
          rw [deriv_eval f D a _ he,(hf q).mpr hq,map_zero,mul_zero]
        have hxi : a i ∈ J := by
          rw [← hJ]
          apply parameterIdeal_mem.mpr
          intro x hx
          apply hZ x hx (fun j => aeval x (a j))
          intro q hq
          rw [deriv_point]
          have h1 := parameterIdeal_mem.mp (hJ.symm ▸ hq) x hx
          have h2 := parameterIdeal_mem.mp (hJ.symm ▸ hzero q hq) x hx
          rw [h1,h2]
          rfl
        have hne : algebraMap A L (d : A) ≠ 0 := fun hz =>
          nonZeroDivisors.ne_zero d.property ((IsFractionRing.injective A L) (hz.trans (map_zero _).symm))
        exact (mul_ne_zero hne hD) ((he i).symm.trans ((hf _).mpr hxi))
      obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2
        (⟨f (X i),hInt⟩ : integralClosure k L)
      have hc' : algebraMap k L c = f (X i) := congrArg Subtype.val hc
      have hh : X i - C c ∈ J := (hf _).mp (by rw [map_sub,show C c = algebraMap k P c from rfl,f.commutes,hc',sub_self])
      apply (Set.finite_singleton c).subset
      rintro _ ⟨x,hx,rfl⟩
      have he := parameterIdeal_mem.mp (hJ.symm ▸ hh) x hx
      rw [map_sub,aeval_X,aeval_C,sub_eq_zero] at he
      exact he
    · have hnp : ∃ a b : P, a*b ∈ J ∧ a ∉ J ∧ b ∉ J := by
        by_contra! h
        exact hpr (Ideal.isPrime_iff.mpr ⟨htop,fun {a b} hmem => or_iff_not_imp_left.mpr (h a b hmem)⟩)
      obtain ⟨a,b,hab,ha,hb⟩ := hnp
      let Z' (a : P) := {x ∈ Z | aeval x a = 0}
      have hsub (a : P) (ha : a ∉ J) : J < parameterIdeal (Z' a) := by
        apply lt_of_le_of_ne
        · intro q hq
          apply parameterIdeal_mem.mpr
          exact fun x hx => parameterIdeal_mem.mp (hJ.symm ▸ hq) x hx.1
        · intro he
          exact ha (he.symm ▸ parameterIdeal_mem.mpr (fun x hx => hx.2))
      have hfinite (q : P) (hnq : q ∉ J) : ((fun x => x i) '' Z' q).Finite :=
        ih _ (hsub q hnq) _ rfl (fun x hx y ht => hZ x hx.1 y
          (fun p hp => ht p ((hsub q hnq).le hp)))
      apply ((hfinite a ha).union (hfinite b hb)).subset
      rintro _ ⟨x,hx,rfl⟩
      have h0 := parameterIdeal_mem.mp (hJ.symm ▸ hab) x hx
      rw [map_mul,mul_eq_zero] at h0
      exact h0.elim (fun h => Or.inl ⟨x,⟨hx,h⟩,rfl⟩) (fun h => Or.inr ⟨x,⟨hx,h⟩,rfl⟩)


end

section

open Module MvPolynomial

private def liftJet {k R : Type*} [Field k] [CommRing R] [Algebra k R] :
    TrivSqZeroExt k k →+* TrivSqZeroExt R R where
  toFun a := jetValue (algebraMap k R a.fst) (algebraMap k R a.snd)
  map_one' := by ext <;> simp [jetValue]
  map_zero' := by ext <;> simp [jetValue]
  map_add' a b := by
    ext
    · exact map_add _ _ _
    · exact map_add _ _ _
  map_mul' a b := by
    ext
    · exact map_mul _ _ _
    · change algebraMap k R (a.fst*b.snd+a.snd*b.fst) =
        algebraMap k R a.fst * algebraMap k R b.snd + algebraMap k R a.snd * algebraMap k R b.fst
      simp

private theorem parameter_relation {k R σ : Type*} [Field k] [CommRing R] [Algebra k R]
    (Z : Set (σ → k)) (x y : σ → k)
    (h : ∀ q : MvPolynomial σ k, (∀ z ∈ Z, aeval z q = 0) →
      parameterEval x y q = 0)
    (P : MvPolynomial σ R)
    (hP : ∀ z ∈ Z, eval (fun i => algebraMap k R (z i)) P = 0) :
    eval₂ (TrivSqZeroExt.inlAlgHom R R R).toRingHom
      (fun i => jetValue (algebraMap k R (x i)) (algebraMap k R (y i))) P = 0 := by
  classical
  let z : σ → TrivSqZeroExt k k := fun i => jetValue (x i) (y i)
  let b := Basis.ofVectorSpace k R
  let q (i : Basis.ofVectorSpaceIndex k R) : MvPolynomial σ k :=
    ∑ m ∈ P.support, monomial m (b.repr (P.coeff m) i)
  have hq (i) (g : σ → k) : aeval g (q i) = b.repr (eval (fun j => algebraMap k R (g j)) P) i := by
    conv_rhs => rw [P.as_sum]
    simp only [q,map_sum,aeval_monomial,eval_monomial,Finsupp.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro m hm
    simp_rw [← map_pow]
    rw [← map_finsuppProd]
    change _ = b.repr (P.coeff m * algebraMap k R (m.prod fun a n => g a ^ n)) i
    rw [mul_comm (P.coeff m),← Algebra.smul_def (R := k) _ (P.coeff m),b.repr.map_smul,Finsupp.smul_apply]
    simp [smul_eq_mul,mul_comm]
  have hj (i) : parameterEval x y (q i) = 0 := h _ (fun g hg => by rw [hq,hP g hg,b.repr.map_zero,Finsupp.zero_apply])
  let e : MvPolynomial σ R →+* TrivSqZeroExt R R :=
    eval₂Hom (TrivSqZeroExt.inlAlgHom R R R).toRingHom (fun j => liftJet (z j))
  suffices he : e P = 0 from he
  have heq : P = ∑ i ∈ P.support.biUnion (fun m => (b.repr (P.coeff m)).support),
      C (b i) * MvPolynomial.map (algebraMap k R) (q i) := by
    conv_lhs => rw [P.as_sum]
    simp only [q,map_sum,Finset.mul_sum,MvPolynomial.map_monomial,C_mul_monomial]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    rw [← map_sum]
    congr 1
    simp_rw [mul_comm (b _),← Algebra.smul_def]
    have hb : ∑ i ∈ (b.repr (P.coeff m)).support, b.repr (P.coeff m) i • b i = P.coeff m :=
      b.linearCombination_repr (P.coeff m)
    refine hb.symm.trans ?_
    apply Finset.sum_subset
    · exact Finset.subset_biUnion_of_mem (fun m => (b.repr (P.coeff m)).support) hm
    · intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi,zero_smul]
  have hel (p : MvPolynomial σ k) : e (MvPolynomial.map (algebraMap k R) p) = liftJet (parameterEval x y p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C]
      unfold e parameterEval
      rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C]
      change jetValue (algebraMap k R c) (0 : R) =
        jetValue (algebraMap k R c) (algebraMap k R 0)
      rw [map_zero]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul,map_X]
      unfold e parameterEval
      rw [eval₂Hom_X',eval₂Hom_X',map_mul] <;> rfl
  rw [heq,map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_mul,hel,hj,map_zero,mul_zero]

private theorem jet_product {R ι : Type*} [CommRing R] (I : Ideal R)
    (s : Finset ι) (a : ι → TrivSqZeroExt R R) (ha : ∀ i ∈ s, (a i).fst ∈ I) :
    (∏ i ∈ s, a i).fst ∈ I ^ s.card ∧
      (∏ i ∈ s, a i).snd ∈ I ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert i s hi ih =>
    obtain ⟨h1,h2⟩ := ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hia := ha i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.add_sub_cancel]
    constructor
    · rw [TrivSqZeroExt.fst_mul,pow_succ']
      exact Ideal.mul_mem_mul hia h1
    · change (a i).fst * (∏ j ∈ s,a j).snd + (a i).snd * (∏ j ∈ s,a j).fst ∈ _
      apply Ideal.add_mem _ _ ((I ^ s.card).mul_mem_left _ h1)
      by_cases he : s = ∅
      · subst s
        simp
      · have hs : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
        have hh := Ideal.mul_mem_mul hia h2
        rwa [← pow_succ',Nat.sub_add_cancel hs] at hh


end

section

open Module MvPolynomial

private noncomputable def coordinatePoly {R σ ι : Type*} [CommRing R] [Fintype ι]
    (b : ι → R) (j : ι → σ) : MvPolynomial σ R :=
  ∑ i, C (b i) * X (j i)

private theorem coordinatePoly_eval {k R σ ι : Type*} [Field k] [CommRing R] [Algebra k R] [Fintype ι]
    (b : ι → R) (j : ι → σ) (x : σ → k) :
    eval (fun i => algebraMap k R (x i)) (coordinatePoly b j) = ∑ i, x (j i) • b i := by
  simp only [coordinatePoly,map_sum,map_mul,eval_C,eval_X,Algebra.smul_def,mul_comm]

private theorem coordinatePoly_jet {k R σ ι : Type*} [Field k] [CommRing R] [Algebra k R] [Fintype ι]
    (b : ι → R) (j : ι → σ) (x y : σ → k) :
    eval₂ (TrivSqZeroExt.inlAlgHom R R R).toRingHom
        (fun i => jetValue (algebraMap k R (x i)) (algebraMap k R (y i)))
        (coordinatePoly b j) =
      jetValue (∑ i, x (j i) • b i) (∑ i, y (j i) • b i) := by
  classical
  change eval₂Hom _ _ _ = _
  rw [coordinatePoly,map_sum]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,MvPolynomial.eval₂Hom_C,eval₂Hom_X']
    change b i * algebraMap k R (x (j i)) = _
    rw [Algebra.smul_def,mul_comm]
  · rw [TrivSqZeroExt.snd_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,MvPolynomial.eval₂Hom_C,eval₂Hom_X']
    change b i * algebraMap k R (y (j i)) + 0 * algebraMap k R (x (j i)) = _
    rw [zero_mul,add_zero,Algebra.smul_def,mul_comm]

private noncomputable def basisTuple {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {V : Submodule k R} {n : ℕ} (b : Basis (Fin n) k V) (x : Fin n → k) : V :=
  b.equivFun.symm x

private theorem basisTuple_apply {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    {V : Submodule k R} {n : ℕ} (b : Basis (Fin n) k V) (x : Fin n → k) :
    (basisTuple b x : R) = ∑ i, x i • (b i : R) := by
  change V.subtype (b.equivFun.symm x) = _
  rw [Basis.equivFun_symm_apply,map_sum]
  simp only [map_smul,Submodule.subtype_apply]

set_option maxHeartbeats 1800000 in
-- Differentiating the certificate places the tangent of the generator in I^(p-1).
-- The line condition and the fixed coordinate then force this tangent to vanish.
private theorem finite_certified_generators {k : Type u} {R : Type v}
    [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
    (hDeriv : ∀ {L : Type u} [Field L] [Algebra k L] (x : L),
      Transcendental k x → ∃ D : Derivation k L L, D x ≠ 0)
    {V U : Submodule k R} {m n : ℕ} (bV : Basis (Fin m) k V) (bU : Basis (Fin n) k U)
    (p : ℕ) (i₀ : Fin m) :
    ({f : V | bV.equivFun f i₀ = 1 ∧
      ∃ (I : Ideal R) (q g c : U) (a : (Fin p → Bool) → U),
      (q : R) ∈ I ∧ (g : R) ∈ I ∧
      (f : R) = (q : R)^p * c + ∑ e, (a e : R) * wordProduct (q : R) (g : R) e ∧
      ∀ r : V, (r : R) ∈ I^(p-1) → ∃ s : k, r = s • f}).Finite := by
  classical
  let τ := Option (Option (Option (Fin p → Bool)))
  let σ := Fin m ⊕ (τ × Fin n)
  let f (x : σ → k) : V := basisTuple bV (x ∘ Sum.inl)
  let r (x : σ → k) (e : τ) : U := basisTuple bU (fun j => x (Sum.inr (e,j)))
  let q : τ := none
  let g : τ := some none
  let c : τ := some (some none)
  let a (i : Fin p → Bool) : τ := some (some (some i))
  let Z : Set (σ → k) := {x | x (Sum.inl i₀) = 1 ∧ ∃ I : Ideal R,
    (r x q : R) ∈ I ∧ (r x g : R) ∈ I ∧
    (f x : R) = (r x q : R)^p * r x c + ∑ e, (r x (a e) : R) * wordProduct (r x q : R) (r x g : R) e ∧
    ∀ b : V, (b : R) ∈ I^(p-1) → ∃ s : k, b = s • f x}
  let F := coordinatePoly (fun i => (bV i : R)) (Sum.inl : Fin m → σ)
  let G (e : τ) := coordinatePoly (fun i => (bU i : R)) (fun j => (Sum.inr (e,j) : σ))
  let P := F - ((G q)^p * G c + ∑ e, G (a e) * wordProduct (G q) (G g) e)
  have ht (i : Fin m) : ((fun x : σ → k => x (Sum.inl i)) '' Z).Finite := by
    apply parameter_finite hDeriv Z (Sum.inl i)
    intro x hx y hy
    obtain ⟨hi,I,hq,hg,hrel,hmin⟩ := hx
    have h₀ : y (Sum.inl i₀) = 0 := by
      have hz : X (Sum.inl i₀) - C (1 : k) ∈ parameterIdeal Z :=
        parameterIdeal_mem.mpr (fun z hz => by
          rw [map_sub,aeval_X,aeval_C,map_one,show z (Sum.inl i₀) = 1 from hz.1,sub_self])
      have hh := hy _ hz
      unfold parameterEval at hh
      rw [map_sub,MvPolynomial.eval₂Hom_C,eval₂Hom_X'] at hh
      have he := congrArg TrivSqZeroExt.snd hh
      change y (Sum.inl i₀) - 0 = 0 at he
      rwa [sub_zero] at he
    let ev : MvPolynomial σ R →+* TrivSqZeroExt R R :=
      eval₂Hom (TrivSqZeroExt.inlAlgHom R R R).toRingHom
        (fun j => jetValue (algebraMap k R (x j)) (algebraMap k R (y j)))
    have hF : ev F = jetValue (f x : R) (f y : R) := by
      change eval₂ _ _ (coordinatePoly _ _) = _
      rw [coordinatePoly_jet,basisTuple_apply,basisTuple_apply]
      rfl
    have hG (e : τ) : ev (G e) = jetValue (r x e : R) (r y e : R) := by
      change eval₂ _ _ (coordinatePoly _ _) = _
      rw [coordinatePoly_jet,basisTuple_apply,basisTuple_apply]
    have hP : ev P = 0 := by
      apply parameter_relation Z x y (fun q hq => hy q (parameterIdeal_mem.mpr hq))
      intro z hz
      obtain ⟨_,Iz,_,_,hr,_⟩ := hz
      have h1 : eval (fun j => algebraMap k R (z j)) F = f z := by
        rw [coordinatePoly_eval,basisTuple_apply]
        rfl
      have h2 (e : τ) : eval (fun j => algebraMap k R (z j)) (G e) = r z e := by
        rw [coordinatePoly_eval,basisTuple_apply]
      unfold P wordProduct
      simp only [map_sub,map_add,map_mul,map_pow,map_sum,map_prod,h1,h2]
      rw [sub_eq_zero]
      simpa only [wordProduct,apply_ite,h2] using hr
    have hpowers (e : Fin p → Bool) :
        ((ev (G q))^p).fst ∈ I^p ∧ ((ev (G q))^p).snd ∈ I^(p-1) ∧
        (ev (wordProduct (G q) (G g) e)).fst ∈ I^p ∧
        (ev (wordProduct (G q) (G g) e)).snd ∈ I^(p-1) := by
      have hq' := jet_product I (Finset.univ : Finset (Fin p)) (fun _ => ev (G q))
        (fun _ _ => by rw [hG]; exact hq)
      have hg' := jet_product I (Finset.univ : Finset (Fin p))
        (fun j => ev (if e j then G q else G g)) (fun j _ => by
          split_ifs
          · rw [hG]
            exact hq
          · rw [hG]
            exact hg)
      rw [wordProduct,map_prod]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hq' hg'
      exact ⟨hq'.1,hq'.2,hg'.1,hg'.2⟩
    have hmul (B A : TrivSqZeroExt R R) (h1 : A.fst ∈ I^p) (h2 : A.snd ∈ I^(p-1)) :
        (A*B).snd ∈ I^(p-1) := by
      have hl : I^p ≤ I^(p-1) := I.pow_le_pow_right (Nat.sub_le p 1)
      change A.fst * B.snd + A.snd * B.fst ∈ _
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hl h1)) (Ideal.mul_mem_right _ _ h2)
    have eq := sub_eq_zero.mp (show ev F - _ = 0 from by
      simpa only [P,map_sub,map_add,map_mul,map_pow,map_sum] using hP)
    have hmem : (f y : R) ∈ I^(p-1) := by
      have he := congrArg TrivSqZeroExt.snd eq
      rw [hF,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_sum] at he
      change (f y : R) = _ at he
      rw [he]
      refine Ideal.add_mem _ (hmul _ _ (hpowers (fun _ => true)).1 (hpowers (fun _ => true)).2.1) ?_
      apply Ideal.sum_mem
      intro e _
      rw [mul_comm]
      exact hmul _ _ (hpowers e).2.2.1 (hpowers e).2.2.2
    obtain ⟨s,hs⟩ := hmin (f y) hmem
    have hs' : ∀ j : Fin m, y (Sum.inl j) = s * x (Sum.inl j) := by
      intro j
      have h := congrArg bV.equivFun hs
      change bV.equivFun (bV.equivFun.symm (y ∘ Sum.inl)) =
        bV.equivFun (s • bV.equivFun.symm (x ∘ Sum.inl)) at h
      rw [map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
      exact congrFun h j
    have hsz : s = 0 := by simpa [hi,h₀] using (hs' i₀).symm
    simp [hs',hsz]
  let C₀ : Set (Fin m → k) := {u | ∀ i, u i ∈ (fun x : σ → k => x (Sum.inl i)) '' Z}
  have hc₀ : C₀.Finite := Set.Finite.pi' ht
  apply (hc₀.image (basisTuple bV)).subset
  rintro v ⟨hv,I,q₁,g₁,c₁,a₁,hq,hg,he,hmin⟩
  let A (i : τ) : U := match i with
    | none => q₁
    | some none => g₁
    | some (some none) => c₁
    | some (some (some j)) => a₁ j
  let x : σ → k := Sum.elim (bV.equivFun v) (fun ej => bU.equivFun (A ej.1) ej.2)
  have hfx : f x = v := bV.equivFun.symm_apply_apply _
  have hrx (i : τ) : r x i = A i := by
    change bU.equivFun.symm (bU.equivFun (A i)) = A i
    exact bU.equivFun.symm_apply_apply _
  have hx : x ∈ Z := by
    refine ⟨hv,I,?_,?_,?_,?_⟩
    · simpa [hrx,q,A] using hq
    · simpa [hrx,g,A] using hg
    · simpa [hrx,q,g,c,a,A,hfx] using he
    · simpa [hfx] using hmin
  exact ⟨x ∘ Sum.inl,fun i => ⟨x,hx,rfl⟩,hfx⟩

end

section
open Module Ideal Polynomial IsDedekindDomain FractionalIdeal
open scoped nonZeroDivisors

private theorem minimal_pole_line {k R K : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra k K] [Algebra k R]
    [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
    (w : Place k K) [IsDiscreteValuationRing w.val]
    (p : ℕ) (hp : 0 < p) (I : (Ideal R)⁰) (f : R) (hI : I.val^p = Ideal.span {f}) :
    let v := (IsDiscreteValuationRing.maximalIdeal w.val).valuation K
    (∀ z : K, v z ≤ 1 ↔ z ∈ w.val) →
    (∀ r : R, r ≠ 0 → 1 ≤ v (algebraMap R K r)) →
    (∀ (J : (Ideal R)⁰) (g : R), ClassGroup.mk0 J = ClassGroup.mk0 I →
      J.val ^ p = Ideal.span {g} → v (algebraMap R K f) ≤ v (algebraMap R K g)) →
    ∀ r : R, r ∈ I.val^(p-1) → v (algebraMap R K r) ≤ v (algebraMap R K f) →
      ∃ c : k, r = c • f := by
  intro v hv hR hmin r hr hle
  let ι := algebraMap R K
  have hf : f ≠ 0 := fun he => pow_ne_zero p (nonZeroDivisors.ne_zero I.property) (by simpa [he] using hI)
  have hf0 : ι f ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hf
  have hpos := bot_lt_iff_ne_bot.mpr (v.ne_zero_iff.mpr hf0)
  let z : w.val := ⟨ι r / ι f,(hv _).mp (by rw [map_div₀,div_le_one₀ hpos]; exact hle)⟩
  obtain ⟨c,hc⟩ := residue_cancel w z
  have hlt := ((IsDiscreteValuationRing.maximalIdeal w.val).valuation_lt_one_iff_mem (K := K) _).mpr hc
  change v (ι r / ι f - algebraMap k K c) < 1 at hlt
  have he : ι r / ι f - algebraMap k K c = ι (r - c • f) / ι f := by
    rw [map_sub,Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply]
    field_simp
  rw [he,map_div₀,div_lt_one₀ hpos] at hlt
  have hfm : f ∈ I.val^(p-1) := by
    apply (Ideal.pow_le_pow_right (Nat.sub_le p 1) : I.val^p ≤ I.val^(p-1))
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hm := Ideal.sub_mem (I.val^(p-1)) hr (show c • f ∈ I.val^(p-1) by
    rw [Algebra.smul_def]
    exact (I.val^(p-1)).mul_mem_left _ hfm)
  exact ⟨c,sub_eq_zero.mp (minimal_tangent_strict v hR p hp I f hf hI hmin _ hm hlt)⟩

private theorem nonzero_ideal_pow_injective {R : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    {p : ℕ} (hp : 0 < p) (I J : (Ideal R)⁰) (h : I.val^p = J.val^p) : I = J := by
  apply Subtype.ext
  apply FractionalIdeal.coeIdeal_injective (K := K)
  let a : FractionalIdeal R⁰ K := I.val
  let b : FractionalIdeal R⁰ K := J.val
  have ha : a ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero I.property)
  have hb : b ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero J.property)
  change a = b
  have hh : a^p = b^p := by
    have he := congrArg (FractionalIdeal.coeIdealHom R⁰ K) h
    rw [map_pow,map_pow] at he
    exact he
  rw [← finprod_heightOneSpectrum_factorization' K ha,← finprod_heightOneSpectrum_factorization' K hb]
  apply finprod_congr
  intro v
  congr 1
  have he := congrArg (count K v) hh
  rw [count_pow,count_pow] at he
  exact mul_left_cancel₀ (Int.ofNat_ne_zero.mpr hp.ne') he

end

section
open Module Polynomial IsDedekindDomain
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 100000 in
open scoped nonZeroDivisors in
private theorem bounded_principal_powers (k : Type u) (K : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] [Algebra (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    [CharZero K] [Algebra k (FunctionField.ringOfIntegers k K)]
    [IsScalarTower k (Polynomial k) (FunctionField.ringOfIntegers k K)]
    (hnr : ¬ Nonempty (RatFunc k ≃ₐ[k] K))
    (hne : ¬ ∃ W : Affine k, W.IsElliptic ∧ Nonempty (W.FunctionField ≃ₐ[k] K)) (w : Place k K) (hw : ∀ v : Place k K, v ≠ w → algebraMap (Polynomial k) K Polynomial.X ∈ v.val) (p : ℕ) (hp : p = 2 ∨ p = 3) (B : ℕ) :
    let R := FunctionField.ringOfIntegers k K
    (ClassGroup.mk0 '' {I : (Ideal R)⁰ | Module.finrank k (R ⧸ I.val) ≤ B ∧
      (I.val ^ p).IsPrincipal}).Finite := by
  classical
  dsimp only
  let R := FunctionField.ringOfIntegers k K
  letI : Module.IsTorsionFree (Polynomial k) R := Module.isTorsionFree_iff_algebraMap_injective.mpr (FunctionField.ringOfIntegers.algebraMap_injective k K)
  letI : IsFractionRing R K := integralClosure.isFractionRing_of_finite_extension (RatFunc k) K
  letI : IsDedekindDomain R := integralClosure.isDedekindDomain (Polynomial k) (RatFunc k) K
  letI : IsDiscreteValuationRing w.val := w.property.1
  letI : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k (Polynomial k) R,← IsScalarTower.algebraMap_apply (Polynomial k) R K]
    rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) K,IsScalarTower.algebraMap_apply k (RatFunc k) K]
    rfl
  let d := finrank (Polynomial k) R
  let b := Module.finBasis (Polynomial k) R
  let t := algebraMap (Polynomial k) K Polynomial.X
  let T := algebraMap (Polynomial k) R Polynomial.X
  let ι := algebraMap R K
  let v := (IsDiscreteValuationRing.maximalIdeal w.val).valuation K
  have hp0 : 0 < p := by omega
  have hT : ι T = t := (IsScalarTower.algebraMap_apply (Polynomial k) R K _).symm
  have hc (c : k) : algebraMap (Polynomial k) K (Polynomial.C c) = algebraMap k K c := by
    rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) K,IsScalarTower.algebraMap_apply k (RatFunc k) K]
    rfl
  have hreg (z : K) : v z ≤ 1 ↔ z ∈ w.val := by
    constructor
    · intro h
      obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
      exact ha ▸ a.property
    · intro h
      exact (IsDiscreteValuationRing.maximalIdeal w.val).valuation_le_one (K := K) (⟨z,h⟩ : w.val)
  have hk (c : k) : v (algebraMap k K c) ≤ 1 := (hreg _).mpr (w.property.2 _)
  have hk' (c : k) (hc0 : c ≠ 0) : v (algebraMap k K c) = 1 := by
    refine le_antisymm (hk _) ?_
    have h := hk c⁻¹
    have hcK := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hc0
    rw [map_inv₀,map_inv₀,inv_le_one₀ (bot_lt_iff_ne_bot.mpr (v.ne_zero_iff.mpr hcK))] at h
    exact h
  have ht : t ∉ w.val := by
    have ht' : t ∉ Set.range (algebraMap k K) := by
      rintro ⟨c,h⟩
      rw [← hc] at h
      have hi : Function.Injective (algebraMap (Polynomial k) K) := by
        rw [IsScalarTower.algebraMap_eq (Polynomial k) R K]
        exact (IsFractionRing.injective R K).comp (FunctionField.ringOfIntegers.algebraMap_injective k K)
      exact Polynomial.X_ne_C c (hi h).symm
    obtain ⟨u,hu⟩ := (poles_of_nonconstant t ht').1
    have he : u = w := Classical.not_not.mp (fun h => hu (hw u h))
    exact he ▸ hu
  have ht' : 1 < v t := lt_of_not_ge fun h => ht ((hreg _).mp h)
  have hR (a : R) (ha : a ≠ 0) : 1 ≤ v (ι a) := by
    by_contra! h
    have hr : ∀ u : Place k K, ι a ∈ u.val := by
      intro u
      by_cases hu : u = w
      · simpa [hu] using (hreg _).mp h.le
      have hx := hw u hu
      have hpoly (P : Polynomial k) : algebraMap (Polynomial k) K P ∈ u.val := by
        induction P using Polynomial.induction_on' with
        | add P Q hP hQ => rw [map_add]; exact u.val.add_mem _ _ hP hQ
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc]
          exact u.val.mul_mem _ _ (u.property.2 c) (u.val.toSubring.pow_mem hx n)
      letI : Algebra (Polynomial k) u.val := ((algebraMap (Polynomial k) K).codRestrict u.val.toSubring hpoly).toAlgebra
      letI : IsScalarTower (Polynomial k) u.val K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hi : IsIntegral u.val (a : K) := a.property.tower_top
      obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
      change (z : K) = ι a at hz
      exact hz ▸ z.property
    obtain ⟨c,hca⟩ := global_regular (ι a) hr
    have hc0 : c ≠ 0 := fun he => ha ((map_eq_zero_iff _ (IsFractionRing.injective R K)).mp (hca.symm.trans (he ▸ map_zero _)))
    exact h.not_ge (hca ▸ (hk' c hc0).ge)
  have hT0 : T ≠ 0 := (map_ne_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective k K)).mpr Polynomial.X_ne_zero
  have hVfin (N : ℕ) (q : WithZero (Multiplicative ℤ)) (hq : q ≤ (v t)^N) :
      Module.Finite k (poleBall (R := R) v hk q) := by
    letI := finite_ideal_quotient b (Ideal.span {T^(N+1)}) (Ideal.span_singleton_eq_bot.not.mpr (pow_ne_zero _ hT0))
    apply poleBall_finite v hk hR _ (T^(N+1))
    rw [map_pow,hT,map_pow]
    exact hq.trans_lt (pow_lt_pow_right₀ ht' (Nat.lt_succ_self _))
  have hpoly (P : Polynomial k) (N : ℕ) (hP : P.natDegree ≤ N) : v (algebraMap (Polynomial k) K P) ≤ (v t)^N := by
    have hh := (hreg _).mpr (polynomial_at_infinity hc w t rfl ht P 1 (m := 0) (n := N) (by simp) (by simpa using hP))
    rw [mul_one,map_div₀,map_pow,div_le_one₀ (pow_pos (zero_lt_one.trans ht') _)] at hh
    exact hh
  have hord (a : R) (ha : a ≠ 0) : ∃ n : ℕ, v (ι a) = WithZero.exp (n : ℤ) := by
    have hnz : v (ι a) ≠ 0 := v.ne_zero_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha)
    let n := Multiplicative.toAdd (WithZero.unzero hnz)
    have hn : 0 ≤ n := (WithZero.le_unzero_iff hnz).mpr (hR a ha)
    refine ⟨n.toNat,?_⟩
    rw [Int.toNat_of_nonneg hn]
    exact (WithZero.coe_unzero hnz).symm
  let M := p * B
  let A := ClassGroup.mk0 '' {I : (Ideal R)⁰ | finrank k (R ⧸ I.val) ≤ B ∧ (I.val^p).IsPrincipal}
  -- Minimize the pole order among all integral representatives of the class.
  have hmin (C : A) : ∃ (I : (Ideal R)⁰) (f : R) (n : ℕ), ClassGroup.mk0 I = C.val ∧
      I.val^p = Ideal.span {f} ∧ v (ι f) = WithZero.exp (n : ℤ) ∧ v (ι f) ≤ (v t)^M ∧
      ∀ (J : (Ideal R)⁰) (g : R), ClassGroup.mk0 J = C.val → J.val^p = Ideal.span {g} → v (ι f) ≤ v (ι g) := by
    obtain ⟨I,⟨hI,hP⟩,hC⟩ := C.property
    letI : (I.val^p).IsPrincipal := hP
    let f := Submodule.IsPrincipal.generator (I.val^p)
    have hf : I.val^p = Ideal.span {f} := (Ideal.span_singleton_generator _).symm
    have h0 (J : (Ideal R)⁰) (g : R) (hg : J.val^p = Ideal.span {g}) : g ≠ 0 :=
      fun he => pow_ne_zero p (nonZeroDivisors.ne_zero J.property) (by simpa [he] using hg)
    letI := finite_ideal_quotient b I.val (nonZeroDivisors.ne_zero I.property)
    obtain ⟨q,hq,hdeg,hqI⟩ := small_annihilator (k := k) I.val
    have hbound : v (ι f) ≤ (v t)^M := by
      have hqP := Ideal.pow_mem_pow hqI p
      rw [hf] at hqP
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hqP
      have ha0 : a ≠ 0 := by
        intro he
        exact pow_ne_zero p ((map_ne_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective k K)).mpr hq) (by simpa [he] using ha.symm)
      have he := congrArg (fun z : R => v (ι z)) ha
      simp only [map_mul,map_pow,← IsScalarTower.algebraMap_apply] at he
      have hlow := mul_le_mul_of_nonneg_right (hR a ha0) (zero_le : 0 ≤ v (ι f))
      rw [one_mul,he] at hlow
      apply hlow.trans
      change _ ≤ (v t)^(p*B)
      rw [Nat.mul_comm p B,pow_mul]
      exact pow_le_pow_left₀ zero_le (hpoly q B (hdeg.trans hI)) _
    let E (n : ℕ) := ∃ (J : (Ideal R)⁰) (g : R), ClassGroup.mk0 J = C.val ∧
      J.val^p = Ideal.span {g} ∧ v (ι g) = WithZero.exp (n : ℤ)
    obtain ⟨m,hm⟩ := hord f (h0 I f hf)
    have hex : ∃ n, E n := ⟨m,I,f,hC,hf,hm⟩
    obtain ⟨J,g,hJC,hg,hn⟩ := Nat.find_spec hex
    have hmin' (J' : (Ideal R)⁰) (f' : R) (hc' : ClassGroup.mk0 J' = C.val)
        (hf' : J'.val^p = Ideal.span {f'}) : v (ι g) ≤ v (ι f') := by
      obtain ⟨m',hm'⟩ := hord f' (h0 J' f' hf')
      rw [hn,hm']
      exact WithZero.exp_le_exp.mpr (Int.ofNat_le.mpr (Nat.find_min' hex (show E m' from ⟨J',f',hc',hf',hm'⟩)))
    exact ⟨J,g,Nat.find hex,hJC,hg,hn,(hmin' I f hC hf).trans hbound,hmin'⟩
  let V := poleBall (R := R) v hk ((v t)^M)
  letI : Module.Finite k V := hVfin M _ le_rfl
  letI : Module.Free k V := Module.Free.of_divisionRing k V
  let bV := Module.finBasis k V
  let D := Finset.univ.sup fun z : Fin (finrank k V) × Fin d => (b.repr (bV z.1 : R) z.2).natDegree
  obtain ⟨L,hL⟩ := norm_degree_bound b
  let E := d*(D+L)
  -- The norm of the generator bounds the colength of the minimizing representative.
  have hlen (I : (Ideal R)⁰) (f : R) (hI : I.val^p = Ideal.span {f}) (hf : f ∈ V) :
      finrank k (R ⧸ I.val) ≤ E := by
    let a := b.equivFun f
    have hsum : (∑ i, a i • b i) = f := b.sum_repr f
    have hf0 : f ≠ 0 := fun he => pow_ne_zero p (nonZeroDivisors.ne_zero I.property) (by simpa [he] using hI)
    have ha (i : Fin d) : (a i).natDegree ≤ D := by
      have hb : f = ∑ j, (bV.repr ⟨f,hf⟩ j) • (bV j : R) := by
        simpa only [map_sum,map_smul,Submodule.subtype_apply] using
          congrArg V.subtype (bV.sum_repr ⟨f,hf⟩).symm
      change (b.repr f i).natDegree ≤ D
      rw [hb,map_sum,Finsupp.finset_sum_apply]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro j _
      have he : b.repr ((bV.repr ⟨f,hf⟩ j) • (bV j : R)) i =
          Polynomial.C (bV.repr ⟨f,hf⟩ j) * b.repr (bV j : R) i := by
        rw [Algebra.smul_def,IsScalarTower.algebraMap_apply k (Polynomial k) R,← Algebra.smul_def,
          map_smul,Finsupp.smul_apply,smul_eq_mul]
        rfl
      rw [he]
      exact (Polynomial.natDegree_mul_le_of_le (m := 0) (by simp)
        (Finset.le_sup (f := fun z : Fin (finrank k V) × Fin d =>
          (b.repr (bV z.1 : R) z.2).natDegree) (Finset.mem_univ (j,i)))).trans (zero_add _).le
    have h := hL a D ha
    rw [hsum,← finrank_quotient_span_eq_natDegree_norm b hf0,← hI,
      colength_pow b I.val (nonZeroDivisors.ne_zero I.property)] at h
    exact (Nat.le_mul_of_pos_left _ hp0).trans h
  have hloc (i : Fin d) := absorb_pole w ht (ι (b i))
  choose m hm using hloc
  let N₀ := Finset.univ.sup m
  have hcoord (a : Fin d → Polynomial k) (n : ℕ) (ha : ∀ i, (a i).natDegree ≤ n) :
      v (ι (∑ i, a i • b i)) ≤ (v t)^(n+N₀) := by
    apply (div_le_one₀ (pow_pos (zero_lt_one.trans ht') _)).mp
    rw [← map_pow,← map_div₀,hreg,map_sum,Finset.sum_div]
    apply w.val.toSubring.sum_mem
    intro i _
    rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply]
    exact polynomial_at_infinity hc w t rfl ht _ _ (hm i)
      (Nat.add_le_add (ha i) (Finset.le_sup (f := m) (Finset.mem_univ i)))
  let N := max M (p*E+N₀ + p*(E+N₀))
  let U := poleBall (R := R) v hk ((v t)^N)
  letI : Module.Finite k U := hVfin N _ le_rfl
  letI : Module.Free k U := Module.Free.of_divisionRing k U
  let bU := Module.finBasis k U
  obtain ⟨δ,hδ⟩ := rational_derivative k
  have hDeriv {F : Type u} [Field F] [Algebra k F] (x : F) (hx : Transcendental k x) :
      ∃ D : Derivation k F F, D x ≠ 0 := by
    obtain ⟨D,hD⟩ := extend_rat_deriv x hx δ hδ
    exact ⟨D,hD.trans_ne one_ne_zero⟩
  let H (n : ℕ) := poleBall (R := R) v hk (WithZero.exp (n : ℤ))
  have hN (n : ℕ) (hn : WithZero.exp (n : ℤ) ≤ (v t)^M) : Module.Finite k (H n) :=
    hVfin M _ hn
  obtain ⟨nT,hnT⟩ := hord (T^M) (pow_ne_zero _ hT0)
  rw [map_pow,hT,map_pow] at hnT
  -- Use one finite family for each pole order and each choice of normalized coordinate.
  let P := {n : Fin (nT+1) // WithZero.exp (n.val : ℤ) ≤ (v t)^M}
  letI (n : P) : Module.Finite k (H n.val.val) := hN _ n.property
  letI (n : P) : Module.Free k (H n.val.val) := Module.Free.of_divisionRing k (H n.val.val)
  let bH (n : P) := Module.finBasis k (H n.val.val)
  let G (n : P) (i : Fin (finrank k (H n.val.val))) :=
    {f : H n.val.val | (bH n).equivFun f i = 1 ∧
      ∃ (I : Ideal R) (q g c : U) (a : (Fin p → Bool) → U),
      (q : R) ∈ I ∧ (g : R) ∈ I ∧
      (f : R) = (q : R)^p * c + ∑ e, (a e : R) * wordProduct (q : R) (g : R) e ∧
      ∀ r : H n.val.val, (r : R) ∈ I^(p-1) → ∃ s : k, r = s • f}
  have hG (n : P) (i : Fin (finrank k (H n.val.val))) : (G n i).Finite :=
    finite_certified_generators hDeriv (bH n) bU p i
  let S : Set R := ⋃ n : P, ⋃ i : Fin (finrank k (H n.val.val)), Subtype.val '' G n i
  have hS : S.Finite := Set.finite_iUnion fun n => Set.finite_iUnion fun i => (hG n i).image _
  have hcover (C : A) : ∃ (f : S) (I : (Ideal R)⁰), ClassGroup.mk0 I = C.val ∧ I.val^p = Ideal.span {f.val} := by
    obtain ⟨I,f,n,hC,hI,hn,hbound,hminI⟩ := hmin C
    have hf0 : f ≠ 0 := fun he => pow_ne_zero p (nonZeroDivisors.ne_zero I.property) (by simpa [he] using hI)
    let nn : P := ⟨⟨n,Nat.lt_succ_iff.mpr (Int.ofNat_le.mp (WithZero.exp_le_exp.mp (hn ▸ hnT ▸ hbound)))⟩, hn ▸ hbound⟩
    let z : H n := ⟨f,hn.le⟩
    obtain ⟨i,hi⟩ : ∃ i, (bH nn).equivFun z i ≠ 0 := by
      by_contra! hh
      apply hf0
      have hz : z = 0 := (bH nn).equivFun.injective (funext fun i => by simpa using hh i)
      exact congrArg Subtype.val hz
    let s := ((bH nn).equivFun z i)⁻¹
    have hs : s ≠ 0 := inv_ne_zero hi
    let z' := s • z
    have hspan : I.val^p = Ideal.span {(z' : R)} := by
      rw [hI,show (z' : R) = algebraMap k R s * f from Algebra.smul_def _ _,
        Ideal.span_singleton_mul_left_unit ((IsUnit.mk0 s hs).map _) f]
    have hf'val : v (ι (z' : R)) = v (ι f) := by
      rw [show (z' : R) = algebraMap k R s * f from Algebra.smul_def _ _,map_mul,map_mul,
        ← IsScalarTower.algebraMap_apply,hk' s hs,one_mul]
    letI := finite_ideal_quotient b I.val (nonZeroDivisors.ne_zero I.property)
    obtain ⟨q,hq,hqd,hqI⟩ := small_annihilator (k := k) I.val
    have hdq := hqd.trans (hlen I f hI hbound)
    let Q := algebraMap (Polynomial k) R q
    have hQ : v (ι Q) ≤ (v t)^E := by
      change v (algebraMap R K (algebraMap (Polynomial k) R q)) ≤ _
      rw [← IsScalarTower.algebraMap_apply]
      exact hpoly q E hdq
    obtain ⟨g,c,a,hg,hcert,hgc,hac⟩ := bounded_ideal_certificate b I.val (nonZeroDivisors.ne_zero I.property)
      q hq hqI p (z' : R) (hspan.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    have hgb : v (ι g) ≤ (v t)^(E+N₀) := by
      obtain ⟨b',hb',rfl⟩ := hgc
      exact hcoord b' E (fun i => (hb' i).trans hdq)
    have hab (e) : v (ι (a e)) ≤ (v t)^(p*E+N₀) := by
      obtain ⟨b',hb',he⟩ := hac e
      rw [he]
      exact hcoord b' (p*E) (fun i => (hb' i).trans (Nat.mul_le_mul_left _ hdq))
    have hwprod (e : Fin p → Bool) : v (ι (wordProduct Q g e)) ≤ (v t)^(p*(E+N₀)) := by
      rw [wordProduct,map_prod,map_prod]
      calc
        _ ≤ ∏ j : Fin p, (v t)^(E+N₀) := by
          apply Finset.prod_le_prod' (fun j _ => ?_)
          cases h : e j
          · simpa [h] using hgb
          · simpa [h] using hQ.trans (pow_le_pow_right₀ ht'.le (Nat.le_add_right E N₀))
        _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,Nat.mul_comm]
    have hb' (j : ℕ) (hj : j ≤ N) : (v t)^j ≤ (v t)^N := pow_le_pow_right₀ ht'.le hj
    have hcb : v (ι c) ≤ (v t)^N := by
      have h1 : v (ι ((z' : R) - ∑ e, a e * wordProduct Q g e)) ≤ (v t)^N := by
        rw [map_sub]
        apply (v.map_sub _ _).trans
        apply max_le
        · exact hf'val.trans_le (hbound.trans (hb' _ (le_max_left _ _)))
        · rw [map_sum]
          apply v.map_sum_le
          intro e he
          rw [map_mul,map_mul]
          have h₁ := mul_le_mul_of_nonneg_right (hab e) (zero_le : 0 ≤ v (ι (wordProduct Q g e)))
          have h₂ := mul_le_mul_of_nonneg_left (hwprod e) (zero_le : 0 ≤ (v t)^(p*E+N₀))
          exact (h₁.trans h₂).trans (by rw [← pow_add]; exact hb' _ (le_max_right _ _))
      have he : (z' : R) - ∑ e, a e * wordProduct Q g e = Q^p*c := sub_eq_iff_eq_add.mpr hcert
      rw [he,map_mul,map_mul,map_pow,map_pow] at h1
      have hQ0 : Q ≠ 0 := (map_ne_zero_iff _ (FunctionField.ringOfIntegers.algebraMap_injective k K)).mpr hq
      have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ (hR _ hQ0) (n := p))
        (zero_le : 0 ≤ v (ι c))
      rw [one_mul] at hl
      exact hl.trans h1
    have htangent (r : H n) (hr : (r : R) ∈ I.val^(p-1)) : ∃ a : k, r = a • z' := by
      obtain ⟨a,ha⟩ := minimal_pole_line w p hp0 I (z' : R) hspan hreg hR
        (fun J g hJ hg => hf'val.trans_le (hminI J g (hJ.trans hC) hg)) r hr
        (r.property.trans_eq (hn.symm.trans hf'val.symm))
      exact ⟨a,Subtype.ext ha⟩
    refine ⟨⟨z',Set.mem_iUnion.mpr ⟨nn,Set.mem_iUnion.mpr ⟨i,z',?_,rfl⟩⟩⟩,I,hC,hspan⟩
    have hNg : E + N₀ ≤ N :=
      ((Nat.le_mul_of_pos_left _ hp0).trans (Nat.le_add_left _ _)).trans (le_max_right _ _)
    have hNa : p * E + N₀ ≤ N := (Nat.le_add_right _ _).trans (le_max_right _ _)
    refine ⟨?_,I.val,⟨Q,hQ.trans (hb' _ ((Nat.le_add_right _ _).trans hNg))⟩,
      ⟨g,hgb.trans (hb' _ hNg)⟩,⟨c,hcb⟩,
      (fun e => ⟨a e,(hab e).trans (hb' _ hNa)⟩),hqI,hg,hcert,htangent⟩
    simpa [z',s] using inv_mul_cancel₀ hi
  choose f I hI hP using hcover
  letI : Finite S := hS
  change Finite A
  apply Finite.of_injective f
  intro C C' h
  apply Subtype.ext
  rw [← hI C,← hI C']
  have he : (I C).val^p = (I C').val^p := by rw [hP C,hP C',h]
  exact congrArg ClassGroup.mk0 (nonzero_ideal_pow_injective K hp0 _ _ he)


end

private theorem nonrational_affine_torsion (k K : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] [Algebra (Polynomial k) K] [IsScalarTower (Polynomial k) (RatFunc k) K]
    (hnr : ¬ Nonempty (RatFunc k ≃ₐ[k] K))
    (hne : ¬ ∃ W : Affine k, W.IsElliptic ∧ Nonempty (W.FunctionField ≃ₐ[k] K)) (w : Place k K) (hw : ∀ v : Place k K, v ≠ w → algebraMap (Polynomial k) K Polynomial.X ∈ v.val) (p : ℕ) (hp : p = 2 ∨ p = 3) :
    Finite {C : ClassGroup (FunctionField.ringOfIntegers k K) // C ^ p = 1} := by
  classical
  let R := FunctionField.ringOfIntegers k K
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : Algebra k R := ((algebraMap (Polynomial k) R).comp (algebraMap k (Polynomial k))).toAlgebra
  letI : IsScalarTower k (Polynomial k) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Module.IsTorsionFree (Polynomial k) R := Module.isTorsionFree_iff_algebraMap_injective.mpr (FunctionField.ringOfIntegers.algebraMap_injective k K)
  let b := Module.finBasis (Polynomial k) R
  obtain ⟨B,hB⟩ := bounded_representatives (k := k) (Module.finrank_pos (R := Polynomial k) (M := R)) b
  have hf := bounded_principal_powers k K hnr hne w hw p hp B
  apply Set.Finite.to_subtype
  apply hf.subset
  intro C hc
  obtain ⟨I,hI,hdeg⟩ := hB C
  refine ⟨I,⟨hdeg,?_⟩,hI⟩
  apply (ClassGroup.mk0_eq_one_iff (pow_mem I.property p)).mp
  change ClassGroup.mk0 (I ^ p) = 1
  rw [map_pow,hI]
  exact hc

private theorem nonrational_prime_torsion (k K : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (hnr : ¬ Nonempty (RatFunc k ≃ₐ[k] K)) (p : ℕ) (hp : p = 2 ∨ p = 3) :
    Finite (killed (degreeZeroClass (principalOrders k K).range) p) := by
  letI : Algebra (Polynomial k) K :=
    ((algebraMap (RatFunc k) K).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  letI : IsScalarTower (Polynomial k) (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Finite (killed (OrderClass k K) p) := by
    classical
    by_cases he : ∃ W : Affine k, W.IsElliptic ∧ Nonempty (W.FunctionField ≃ₐ[k] K)
    · obtain ⟨W,hW,⟨e⟩⟩ := he
      exact elliptic_field_torsion W e p hp
    · obtain ⟨x,hx,w,hw⟩ := one_pole_chart k K
      have ht := transcendental_of_nonconstant x hx
      let F := IntermediateField.adjoin k ({x} : Set K)
      let e : RatFunc k ≃ₐ[k] F := RatFunc.algEquivOfTranscendental x ht
      letI : FiniteDimensional F K := FunctionField.finiteDimensional_of_adjoin_transcendental ht
      letI : Algebra (RatFunc k) F := e.toRingHom.toAlgebra
      letI : Algebra (RatFunc k) K := ((algebraMap F K).comp e.toRingHom).toAlgebra
      letI : IsScalarTower (RatFunc k) F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      letI : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun c => by
        change algebraMap k K c = algebraMap F K (e (algebraMap k (RatFunc k) c))
        rw [e.commutes,← IsScalarTower.algebraMap_apply]
      letI : Module.Finite (RatFunc k) F := Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) F) e.surjective
      letI : FunctionField k K := Module.Finite.trans F K
      letI : Algebra (Polynomial k) K := ((algebraMap (RatFunc k) K).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
      letI : IsScalarTower (Polynomial k) (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have hX : algebraMap (Polynomial k) K Polynomial.X = x := by
        change ((RatFunc.algEquivOfTranscendental x ht) RatFunc.X : K) = x
        rw [RatFunc.algEquivOfTranscendental_X]
      haveI := nonrational_affine_torsion k K hnr he w (hX ▸ hw) p hp
      exact affine_order_bound (k := k) (K := K) p (by rcases hp with rfl | rfl <;> decide)
  let into (x : killed (degreeZeroClass (principalOrders k K).range) p) : killed (OrderClass k K) p :=
    ⟨x.val.val,congrArg Subtype.val x.property⟩
  exact Finite.of_injective into fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : killed (OrderClass k K) p => z.val) h))

private theorem prime_torsion_degree_zero (k K : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (p : ℕ) (hp : p = 2 ∨ p = 3) :
    Finite (killed (degreeZeroClass (principalOrders k K).range) p) := by
  classical
  by_cases h : Nonempty (RatFunc k ≃ₐ[k] K)
  · exact rational_torsion h.some p (by rcases hp with rfl | rfl <;> decide)
  · exact nonrational_prime_torsion k K h p hp

private theorem needed_order_torsion (k K : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Field K] [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (n : ℕ) (hn : n = 12 ∨ n = 3) : Finite (killed (OrderClass k K) n) := by
  let A := degreeZeroClass (principalOrders k K).range
  haveI : Finite (killed A 3) := prime_torsion_degree_zero k K 3 (Or.inr rfl)
  rcases hn with rfl | rfl
  · haveI : Finite (killed A 2) := prime_torsion_degree_zero k K 2 (Or.inl rfl)
    haveI : Finite (killed A 4) := finite_killed_mul 2 2
    haveI : Finite (killed A 12) := finite_killed_mul 4 3
    exact finite_killed_of_degree_zero _ 12 (by decide)
  · exact finite_killed_of_degree_zero _ 3 (by decide)

private theorem divisor_geometry.{u,v} (k : Type u) (K : Type v)
    [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (S : Finset (Place k K)) (n : ℕ) (hn : 0 < n) (hused : n = 12 ∨ n = 3) :
    (∃ G : Finset K, ∀ d : K, d ≠ 0 → localPower S n d →
      ∃ g ∈ G, ∃ b : K, d = g*b^n) ∧
    ∀ (L : Type v) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
      [Algebra k L] [IsScalarTower k K L] [Algebra (RatFunc k) L]
      [IsScalarTower k (RatFunc k) L] [FunctionField k L],
      ∃ T : Finset (Place k L),
      (∀ x ∈ integersOutside S, algebraMap K L x ∈ integersOutside T) ∧
      (∀ x : L, (∀ w : Place k L, x ∈ w.val) → x ∈ Set.range (algebraMap k L)) ∧
      ∃ D : Derivation k L L, ∀ x, D x = 0 → x ∈ Set.range (algebraMap k L) := by
  refine ⟨finite_local_powers S n hn global_regular (needed_order_torsion k K n hused), ?_⟩
  intro L _ _ _ _ _ _ _ _ _
  obtain ⟨T,hT⟩ := lift_exceptional_places (L := L) S
  exact ⟨T,hT,global_regular,function_derivation⟩

private theorem cover_geometry.{u,v} (k : Type u) (K : Type v)
    [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (S : Finset (Place k K)) (n : ℕ) (hn : 0 < n) (hused : n = 12 ∨ n = 3) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (_ : Algebra (RatFunc k) L) (_ : IsScalarTower k (RatFunc k) L) (_ : FunctionField k L)
      (T : Finset (Place k L)),
      (∀ d : K, d ≠ 0 → localPower S n d → ∃ u : Lˣ, (↑u : L)^n = algebraMap K L d) ∧
      (∀ x ∈ integersOutside S, algebraMap K L x ∈ integersOutside T) ∧
      (∀ x : L, (∀ w : Place k L, x ∈ w.val) → x ∈ Set.range (algebraMap k L)) ∧
      ∃ D : Derivation k L L, ∀ x, D x = 0 → x ∈ Set.range (algebraMap k L) := by
  classical
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨⟨G,hG⟩,hgeom⟩ := divisor_geometry k K S n hn hused
  obtain ⟨L,iL,aKL,finL,galL,hr⟩ := common_roots G n hn
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  letI : Algebra (RatFunc k) L := ((algebraMap K L).comp (algebraMap (RatFunc k) K)).toAlgebra
  letI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower (RatFunc k) K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K L (algebraMap k K x) = algebraMap K L (algebraMap (RatFunc k) K (algebraMap k (RatFunc k) x))
    exact congrArg (algebraMap K L) (IsScalarTower.algebraMap_apply k (RatFunc k) K x)
  letI : FunctionField k L := FiniteDimensional.trans (RatFunc k) K L
  obtain ⟨T,hreg,hglob,D,hD⟩ := hgeom L
  exact ⟨L,iL,aKL,finL,galL,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,T,
    fun d hd h => hr d hd (hG d hd h), hreg,hglob,D,hD⟩

private theorem arithmetic_cover.{u,v} (k : Type u) (K : Type v)
    [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (S : Finset (Place k K)) (n : ℕ) (hn : 0 < n) (hused : n = 12 ∨ n = 3) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (_ : Algebra (RatFunc k) L) (_ : IsScalarTower k (RatFunc k) L) (_ : FunctionField k L)
      (T : Finset (Place k L)),
      (∀ d : K, d ≠ 0 → localPower S n d → ∃ u : Lˣ, (↑u : L)^n = algebraMap K L d) ∧
      (∀ x ∈ integersOutside S, algebraMap K L x ∈ integersOutside T) ∧
      (exceptional T).Finite := by
  obtain ⟨L,iL,aKL,finL,galL,akL,trL,rtL,trRt,ffL,T,hroot,hreg,hglob,D,hD⟩ :=
    cover_geometry k K S n hn hused
  obtain ⟨G,hG⟩ := unit_generators T hglob
  exact ⟨L,iL,aKL,finL,galL,akL,trL,rtL,trRt,ffL,T,hroot,hreg,
    exceptional_of_generators T D hD hglob G hG⟩

private theorem kummer_and_mordell.{u,v} (k : Type u) (K : Type v)
    [Field k] [IsAlgClosed k] [CharZero k] [Field K]
    [Algebra k K] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] (S : Finset (Place k K)) :
    ∃ (L : Type v) (_ : Field L) (_ : Algebra K L)
      (_ : FiniteDimensional K L) (_ : IsGalois K L),
      (∀ d : K, d ≠ 0 → locallyTwelfth S d →
        ∃ u : Lˣ, (↑u : L) ^ 12 = algebraMap K L d) ∧
      (mordellPoints (L := L) S).Finite := by

  obtain ⟨L, iL, aKL, finL, galL, akL, towerL, ratL, ratTowerL, ffL, T, hroot, hreg, _⟩ :=
    arithmetic_cover k K S 12 (by decide) (Or.inl rfl)
  obtain ⟨N, iN, aLN, finN, galN, akN, towerN, ratN, ratTowerN, ffN, U, hcube, hregN, hexc⟩ :=
    arithmetic_cover k L T 3 (by decide) (Or.inr rfl)
  refine ⟨L, iL, aKL, finL, galL, hroot, ?_⟩
  apply (finite_integralMordell T (finite_parameters T U hregN hcube hexc)).subset
  rintro ⟨x,y⟩ ⟨he, z, hz, hzreg, hzx⟩
  change x^3-y^2=1728 at he
  change x^3 = algebraMap K L z at hzx
  have hxreg : x^3 ∈ integersOutside T := hzx ▸ hreg z hzreg
  refine ⟨he, ?_, regular_of_pow T (by decide : 0 < 3) hxreg,
    regular_of_pow T (by decide : 0 < 2) ?_⟩
  · rintro ⟨c, hc⟩
    apply hz
    refine ⟨c^2+1728, (algebraMap K L).injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, map_add, map_pow, map_ofNat, hc, ← hzx]
    linear_combination -he
  · have hy : y^2 = x^3-1728 := by linear_combination -he
    rw [hy]
    exact (integersOutside T).sub_mem hxreg ((integersOutside T).natCast_mem 1728)



end OMA.S_mo_129993

open OMA.S_mo_129993

theorem OMA.solution : type_of% @OMA.S_mo_129993.main := by
  intro k K _ _ _ _ _ _ _ _ S
  classical
  obtain ⟨L, iL, aKL, hfin, hgal, hroots, hpoints⟩ := kummer_and_mordell k K S
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let B (p : L × L) := isoClass '' {E : WeierstrassCurve K |
      ∃ C : VariableChange L, C • E.map (algebraMap K L) = mordellModel p}
  let P := {p ∈ mordellPoints (L := L) S | (mordellModel p).Δ = 1}
  have hP : P.Finite := hpoints.subset fun _ h => h.1
  have hB (p) (hp : p ∈ P) : (B p).Finite :=
    finite_forms _ (hp.2 ▸ one_ne_zero)
  apply (hP.biUnion hB).subset
  rintro x ⟨E, ⟨hE, hj, hg⟩, rfl⟩
  have hloc (v : Place k K) (hv : v ∉ S) := good_invariants E _ (hg v hv)
  obtain ⟨u, hu⟩ := hroots E.Δ E.isUnit_Δ.ne_zero fun v hv => (hloc v hv).2
  obtain ⟨p, C, heq, hc, hC, hΔ⟩ := normalized_model E u hu
  have hp : p ∈ P := ⟨⟨heq, E.j, hj, fun v hv => (hloc v hv).1, hc⟩, hΔ⟩
  exact Set.mem_iUnion₂.mpr ⟨p, hp, E, ⟨C, hC⟩, rfl⟩


import OMAStatements.S_mo_215764

/- The crux is the following regularity statement.
For every ℚ-field F, squarefree p : ℚ[X] of degree at least six, and
x, z, y : F with y ≠ 0 and y ^ 2 = p(x) * p(z), the following holds.
For every ℚ-subalgebra R of F that is a discrete valuation ring with
fraction field F and every j, k : ℕ with j ≤ 1 and k ≤ 1, there are
c, u, v : R with (x ^ j * z ^ k / y) • (dx ∧ dz) = c • (du ∧ dv)
in the second exterior power of the Kähler differentials of F over ℚ.
The local factorization and inversion identities were tested numerically. -/

open Polynomial KaehlerDifferential
open scoped Matrix

noncomputable section

variable {F : Type} [Field F] [Algebra ℚ F]

private abbrev Diff (F : Type) [Field F] [Algebra ℚ F] := KaehlerDifferential ℚ F
private abbrev Wg (F : Type) [Field F] [Algebra ℚ F] := ⋀[F]^2 (Diff F)

private def wedge (a b : Diff F) : Wg F := exteriorPower.ιMulti F 2 ![a, b]

private theorem wedge_add_right (a b c : Diff F) :
    wedge a (b + c) = wedge a b + wedge a c := by
  have h (x : Diff F) : Function.update ![a, b] (1 : Fin 2) x = ![a, x] := by
    ext i
    fin_cases i <;> simp
  simpa only [wedge, h] using (exteriorPower.ιMulti F 2).map_update_add ![a, b] 1 b c

private theorem wedge_smul_right (a b : Diff F) (c : F) :
    wedge a (c • b) = c • wedge a b := by
  have h (x : Diff F) : Function.update ![a, b] (1 : Fin 2) x = ![a, x] := by
    ext i
    fin_cases i <;> simp
  simpa only [wedge, h] using (exteriorPower.ιMulti F 2).map_update_smul ![a, b] 1 c b

private theorem wedge_swap (a b : Diff F) : wedge b a = -wedge a b := by
  have h : ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] := by
    ext i
    fin_cases i <;> simp [Function.comp_apply]
  simpa only [wedge, h] using (exteriorPower.ιMulti F 2).map_swap ![a, b]
    (show (0 : Fin 2) ≠ 1 by decide)

private theorem wedge_smul_left (a b : Diff F) (c : F) :
    wedge (c • a) b = c • wedge a b := by
  rw [wedge_swap b (c • a), wedge_smul_right]
  exact (smul_neg c (wedge b a)).symm.trans (congrArg (c • ·) (wedge_swap b a).symm)

private theorem wedge_self (a : Diff F) : wedge a a = 0 :=
  (exteriorPower.ιMulti F 2).map_eq_zero_of_eq ![a, a]
    (show (![a, a] : Fin 2 → Diff F) 0 = ![a, a] 1 by simp)
    (show (0 : Fin 2) ≠ 1 by decide)

private theorem coe_unit_inv (R : Subalgebra ℚ F) (e : Rˣ) :
    ((↑e⁻¹ : R) : F) = ((↑e : R) : F)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  change R.val (↑e⁻¹ : R) * R.val (↑e : R) = 1
  rw [← map_mul]
  simp

private theorem half_chart (R : Subalgebra ℚ F) (t s a b a' b' w y : R)
    (ha : D ℚ F (a : F) = (a' : F) • D ℚ F (t : F))
    (hb : D ℚ F (b : F) = (b' : F) • D ℚ F (s : F))
    (hw : b = a * w ^ 2) (hwy : y = a * w)
    (hy : (y : F) ≠ 0) (hb' : IsUnit b') :
    ∃ c u v : R, (y : F)⁻¹ • wedge (D ℚ F (t : F)) (D ℚ F (s : F)) =
      (c : F) • wedge (D ℚ F (u : F)) (D ℚ F (v : F)) := by
  obtain ⟨e, rfl⟩ := hb'
  have heu : ((e : R) : F) ≠ 0 := (e.isUnit.map R.val.toMonoidHom).ne_zero
  have hwd : (b : F) = (a : F) * (w : F) ^ 2 := by exact_mod_cast congrArg Subtype.val hw
  have hyw : (y : F) = (a : F) * (w : F) := by exact_mod_cast congrArg Subtype.val hwy
  refine ⟨2 * (↑e⁻¹ : R), t, w, ?_⟩
  have hcalc :
      ((e : R) : F) • wedge (D ℚ F (t : F)) (D ℚ F (s : F)) =
      (2 * (y : F)) • wedge (D ℚ F (t : F)) (D ℚ F (w : F)) := by
    rw [← wedge_smul_right, ← hb, hwd, pow_two, Derivation.leibniz,
      Derivation.leibniz, ha]
    simp only [wedge_add_right, wedge_smul_right, wedge_self, smul_zero, add_zero,
      smul_smul, ← add_smul]
    congr 1
    rw [hyw]
    ring
  rw [show ((↑(2 * (↑e⁻¹ : R)) : F)) = 2 * ((e : R) : F)⁻¹ by
    change R.val (2 * (↑e⁻¹ : R)) = _
    rw [map_mul, map_ofNat]
    exact congrArg (2 * ·) (coe_unit_inv R e)]
  calc
    _ = ((y : F)⁻¹ * ((e : R) : F)⁻¹) •
          (((e : R) : F) • wedge (D ℚ F (t : F)) (D ℚ F (s : F))) := by
        rw [smul_smul]
        congr 1
        field_simp
    _ = _ := by
      rw [hcalc, smul_smul]
      congr 1
      field_simp


private theorem square_mem (R : Subalgebra ℚ F) [IsDiscreteValuationRing R]
    [IsFractionRing R F] {y : F} {a : R} (h : y ^ 2 = (a : F)) : y ∈ R := by
  have ha : IsIntegral R (y ^ 2) := by
    rw [h]
    exact isIntegral_algebraMap (x := a)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.of_pow (by decide : 0 < 2) ha)
  exact hb ▸ b.property

private theorem left_chart (R : Subalgebra ℚ F) [IsDiscreteValuationRing R]
    [IsFractionRing R F] (t s a b a' b' y : R)
    (ha : D ℚ F (a : F) = (a' : F) • D ℚ F (t : F))
    (hb : D ℚ F (b : F) = (b' : F) • D ℚ F (s : F))
    (hy : (y : F) ≠ 0) (hy2 : y ^ 2 = a * b) (hyu : ¬ IsUnit y)
    (hb' : IsUnit b ∨ IsUnit b') (hab : a ∣ b) :
    ∃ c u v : R, (y : F)⁻¹ • wedge (D ℚ F (t : F)) (D ℚ F (s : F)) =
      (c : F) • wedge (D ℚ F (u : F)) (D ℚ F (v : F)) := by
  obtain ⟨k, hk⟩ := hab
  have hy2F : (y : F) ^ 2 = (a : F) * (b : F) := congrArg R.val hy2
  have hkF : (b : F) = (a : F) * (k : F) := congrArg R.val hk
  have hane : (a : F) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hy2F
    exact pow_ne_zero 2 hy hy2F
  have hw2 : ((y : F) / (a : F)) ^ 2 = (k : F) := by
    rw [div_pow, hy2F, hkF, ← mul_assoc, ← pow_two]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hane)
  let w : R := ⟨(y : F) / (a : F), square_mem R hw2⟩
  have hw : b = a * w ^ 2 := by
    apply Subtype.ext
    change (b : F) = (a : F) * ((y : F) / (a : F)) ^ 2
    rw [hw2, hkF]
  have hwy : y = a * w := by
    apply Subtype.ext
    change (y : F) = (a : F) * ((y : F) / (a : F))
    field_simp
  have hbu : ¬ IsUnit b := by
    intro h
    rw [hw, IsUnit.mul_iff, isUnit_pow_iff (by decide : 2 ≠ 0)] at h
    exact hyu (hwy ▸ h.1.mul h.2)
  exact half_chart R t s a b a' b' w y ha hb hw hwy hy (hb'.resolve_left hbu)

private theorem local_chart (R : Subalgebra ℚ F) [IsDiscreteValuationRing R]
    [IsFractionRing R F] (t s a b a' b' y : R)
    (ha : D ℚ F (a : F) = (a' : F) • D ℚ F (t : F))
    (hb : D ℚ F (b : F) = (b' : F) • D ℚ F (s : F))
    (hy : (y : F) ≠ 0) (hy2 : y ^ 2 = a * b)
    (ha' : IsUnit a ∨ IsUnit a') (hb' : IsUnit b ∨ IsUnit b') :
    ∃ c u v : R, (y : F)⁻¹ • wedge (D ℚ F (t : F)) (D ℚ F (s : F)) =
      (c : F) • wedge (D ℚ F (u : F)) (D ℚ F (v : F)) := by
  by_cases hu : IsUnit y
  · obtain ⟨e, rfl⟩ := hu
    exact ⟨↑e⁻¹, t, s, by rw [coe_unit_inv]⟩
  rcases ValuationRing.dvd_total a b with hab | hba
  · exact left_chart R t s a b a' b' y ha hb hy hy2 hu hb' hab
  · obtain ⟨c, u, v, hc⟩ :=
      left_chart R s t b a b' a' y hb ha hy (hy2.trans (mul_comm a b)) hu ha' hba
    refine ⟨-c, u, v, ?_⟩
    rw [wedge_swap (D ℚ F (s : F)), smul_neg, hc, Subalgebra.coe_neg]
    exact (neg_smul (c : F) (wedge (D ℚ F (u : F)) (D ℚ F (v : F)))).symm

private theorem valuation_choice (R : Subalgebra ℚ F) [IsDiscreteValuationRing R]
    [IsFractionRing R F] (x : F) : x ∈ R ∨ x⁻¹ ∈ R := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R x
  change (a : F) / (b : F) ∈ R ∨ ((a : F) / (b : F))⁻¹ ∈ R
  have hbF : (b : F) ≠ 0 := by
    exact fun h => nonZeroDivisors.ne_zero hb (Subtype.ext h)
  by_cases ha : a = 0
  · left
    simp [ha]
  have haF : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
  rcases ValuationRing.dvd_total b a with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    have hcF : (a : F) = (b : F) * (c : F) := congrArg R.val hc
    rw [hcF, mul_div_cancel_left₀ _ hbF]
    exact c.property
  · right
    rw [inv_div]
    have hcF : (b : F) = (a : F) * (c : F) := congrArg R.val hc
    rw [hcF, mul_div_cancel_left₀ _ haF]
    exact c.property

private theorem unit_eval_of_constant (R : Subalgebra ℚ F) [IsLocalRing R]
    (t : R) (ht : ¬ IsUnit t) (p : ℚ[X]) (hp : p.coeff 0 ≠ 0) :
    IsUnit (aeval t p) := by
  have h : t * aeval t p.divX + algebraMap ℚ R (p.coeff 0) = aeval t p := by
    simpa only [map_add, map_mul, aeval_X, aeval_C] using
      congrArg (aeval t : ℚ[X] →ₐ[ℚ] R) p.X_mul_divX_add
  have hu : IsUnit (aeval t p + -(t * aeval t p.divX)) := by
    rw [← h]
    convert (isUnit_iff_ne_zero.mpr hp).map (algebraMap ℚ R) using 1
    abel
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).resolve_right
    (fun h => ht ((IsUnit.mul_iff.mp (by simpa only [neg_neg] using h.neg)).1))

private theorem units_eval_of_separable (R : Subalgebra ℚ F) [IsLocalRing R]
    (t : R) (p : ℚ[X]) (hp : p.Separable) :
    IsUnit (aeval t p) ∨ IsUnit (aeval t p.derivative) := by
  obtain ⟨a, b, hab⟩ := hp
  have h : aeval t a * aeval t p + aeval t b * aeval t p.derivative = 1 := by
    simpa using congrArg (aeval t : ℚ[X] →ₐ[ℚ] R) hab
  have hu : IsUnit (aeval t a * aeval t p + aeval t b * aeval t p.derivative) :=
    h ▸ isUnit_one
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).imp
    (fun h => (IsUnit.mul_iff.mp h).2) (fun h => (IsUnit.mul_iff.mp h).2)

private structure Chart (R : Subalgebra ℚ F) (p : ℚ[X]) (x : F) where
  t : R
  a : R
  da : R
  scale : F
  scale_ne : scale ≠ 0
  value : (a : F) = scale ^ 2 * aeval x p
  deriv : D ℚ F (a : F) = (da : F) • D ℚ F (t : F)
  unit : IsUnit a ∨ IsUnit da
  differential : ∀ j : ℕ, j ≤ 1 → ∃ c : R,
    (x ^ j * scale) • D ℚ F x = (c : F) • D ℚ F (t : F)

private theorem make_chart (R : Subalgebra ℚ F) [IsDiscreteValuationRing R]
    [IsFractionRing R F] (p : ℚ[X]) (hp : p.Separable) (hn : 6 ≤ p.natDegree) (x : F) :
    Nonempty (Chart R p x) := by
  by_cases hx : x ∈ R
  · let t : R := ⟨x, hx⟩
    refine ⟨⟨t, aeval t p, aeval t p.derivative, 1, one_ne_zero, ?_, ?_,
      units_eval_of_separable R t p hp, ?_⟩⟩
    · change R.val (aeval t p) = _
      rw [← Polynomial.aeval_algHom_apply, one_pow, one_mul]
      rfl
    · change D ℚ F (R.val (aeval t p)) = R.val (aeval t p.derivative) • _
      rw [← Polynomial.aeval_algHom_apply R.val t p,
        ← Polynomial.aeval_algHom_apply R.val t p.derivative, Derivation.map_aeval]
      rfl
    · intro j hj
      exact ⟨t ^ j, by simp [t, Subalgebra.coe_pow]⟩
  · let r := (p.natDegree + 1) / 2
    have hr : 3 ≤ r := by dsimp [r]; omega
    have hn' : 2 * r = p.natDegree ∨ 2 * r = p.natDegree + 1 := by dsimp [r]; omega
    have hdeg : p.natDegree ≤ 2 * r := by omega
    have hx0 : x ≠ 0 := fun h => hx (h ▸ R.zero_mem)
    let t : R := ⟨x⁻¹, (valuation_choice R x).resolve_left hx⟩
    have ht : ¬ IsUnit t := by
      rintro ⟨e, he⟩
      have h : ((↑e⁻¹ : R) : F) = x := by rw [coe_unit_inv, he]; exact inv_inv x
      exact hx (h ▸ (↑e⁻¹ : R).property)
    let g := reflect (2 * r) p
    have hg0 : p.leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hn)
    have hu : IsUnit (aeval t g) ∨ IsUnit (aeval t g.derivative) := by
      rcases hn' with h | h
      · left
        apply unit_eval_of_constant R t ht
        simpa only [g, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, h, coeff_natDegree] using hg0
      · right
        apply unit_eval_of_constant R t ht
        rw [coeff_derivative]
        have h1 : 1 ≤ 2 * r := by omega
        change g.coeff 1 * ((0 : ℚ) + 1) ≠ 0
        rw [zero_add, mul_one]
        change (reflect (2 * r) p).coeff 1 ≠ 0
        rw [coeff_reflect, revAt_le h1, h, Nat.add_sub_cancel, coeff_natDegree]
        exact hg0
    refine ⟨⟨t, aeval t g, aeval t g.derivative, x⁻¹ ^ r, pow_ne_zero _ (inv_ne_zero hx0),
      ?_, ?_, hu, ?_⟩⟩
    · change R.val (aeval t g) = _
      rw [← Polynomial.aeval_algHom_apply]
      change aeval x⁻¹ g = _
      letI := invertibleOfNonzero hx0
      have h := eval₂_reflect_mul_pow (algebraMap ℚ F) x (2 * r) p hdeg
      rw [invOf_eq_inv, ← Polynomial.aeval_def, ← Polynomial.aeval_def, ← show g = reflect (2 * r) p from rfl] at h
      rw [← h, ← pow_mul, inv_pow]
      field_simp <;> ring
    · change D ℚ F (R.val (aeval t g)) = R.val (aeval t g.derivative) • _
      rw [← Polynomial.aeval_algHom_apply R.val t g,
        ← Polynomial.aeval_algHom_apply R.val t g.derivative, Derivation.map_aeval]
      rfl
    · intro j hj
      refine ⟨-(t ^ (r - 2 - j)), ?_⟩
      have hD : D ℚ F x = -(x ^ 2) • D ℚ F (t : F) := by
        simpa only [t, inv_inv] using (D ℚ F).leibniz_inv x⁻¹
      rw [hD, smul_smul, Subalgebra.coe_neg, Subalgebra.coe_pow]
      congr 1
      change x ^ j * x⁻¹ ^ r * -(x ^ 2) = -(x⁻¹ ^ (r - 2 - j))
      calc
        _ = -(x⁻¹ ^ (r - 2 - j) * (x⁻¹ ^ j * x ^ j) * (x⁻¹ ^ 2 * x ^ 2)) := by
          conv_lhs => rw [show r = (r - 2 - j) + j + 2 by omega, pow_add, pow_add]
          ring
        _ = _ := by simp [← mul_pow, hx0]


private theorem regular_wedge (p : ℚ[X]) (hp : p.Separable) (hn : 6 ≤ p.natDegree)
    (x z y : F) (hy0 : y ≠ 0) (hy : y ^ 2 = aeval x p * aeval z p)
    (R : Subalgebra ℚ F) [IsDiscreteValuationRing R] [IsFractionRing R F]
    (j k : ℕ) (hj : j ≤ 1) (hk : k ≤ 1) :
    ∃ c u v : R, (x ^ j * z ^ k * y⁻¹) • wedge (D ℚ F x) (D ℚ F z) =
      (c : F) • wedge (D ℚ F (u : F)) (D ℚ F (v : F)) := by
  obtain ⟨X⟩ := make_chart R p hp hn x
  obtain ⟨Z⟩ := make_chart R p hp hn z
  let y' := y * X.scale * Z.scale
  have hy' : y' ≠ 0 := mul_ne_zero (mul_ne_zero hy0 X.scale_ne) Z.scale_ne
  have hy'2 : y' ^ 2 = (X.a : F) * (Z.a : F) := by
    dsimp [y']
    rw [X.value, Z.value, mul_pow, mul_pow, hy]
    ring
  let Y : R := ⟨y', square_mem R (a := X.a * Z.a) hy'2⟩
  obtain ⟨c, u, v, hc⟩ :=
    local_chart R X.t Z.t X.a Z.a X.da Z.da Y X.deriv Z.deriv hy' (Subtype.ext hy'2) X.unit Z.unit
  obtain ⟨cx, hcx⟩ := X.differential j hj
  obtain ⟨cz, hcz⟩ := Z.differential k hk
  have hW :
      (x ^ j * X.scale * (z ^ k * Z.scale)) • wedge (D ℚ F x) (D ℚ F z) =
      ((cx : F) * (cz : F)) • wedge (D ℚ F (X.t : F)) (D ℚ F (Z.t : F)) := by
    calc
      _ = wedge ((x ^ j * X.scale) • D ℚ F x) ((z ^ k * Z.scale) • D ℚ F z) := by
        rw [wedge_smul_left, wedge_smul_right, smul_smul]
      _ = _ := by rw [hcx, hcz, wedge_smul_left, wedge_smul_right, smul_smul]
  refine ⟨cx * cz * c, u, v, ?_⟩
  calc
    _ = y'⁻¹ • ((x ^ j * X.scale * (z ^ k * Z.scale)) • wedge (D ℚ F x) (D ℚ F z)) := by
      rw [smul_smul]
      congr 1
      dsimp [y']
      field_simp [hy0, X.scale_ne, Z.scale_ne] <;> ring
    _ = ((cx : F) * (cz : F)) • (y'⁻¹ • wedge (D ℚ F (X.t : F)) (D ℚ F (Z.t : F))) := by
      rw [hW, smul_smul, smul_smul, mul_comm y'⁻¹]
    _ = _ := by
      change _ • ((Y : F)⁻¹ • _) = _
      rw [hc, smul_smul, Subalgebra.coe_mul, Subalgebra.coe_mul]

private def tensorOne : Wg F ≃ₗ[F] OMA.S_mo_215764.Pluricanonical ℚ F 2 1 :=
  (PiTensorProduct.subsingletonEquiv (s := fun _ : Fin 1 => Wg F) (0 : Fin 1)).symm

private theorem regular_simple (R : Subalgebra ℚ F) (c u v : R) :
    tensorOne ((c : F) • wedge (D ℚ F (u : F)) (D ℚ F (v : F))) ∈
      OMA.S_mo_215764.regularForms ℚ F 2 1 R := by
  rw [map_smul]
  change c • tensorOne (wedge (D ℚ F (u : F)) (D ℚ F (v : F))) ∈ _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨fun _ => ![u, v], ?_⟩
  unfold tensorOne
  rw [PiTensorProduct.subsingletonEquiv_symm_apply]
  apply congrArg (fun a : Fin 1 → Wg F => PiTensorProduct.tprod F a)
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp only [Function.update, dif_pos rfl]
  unfold wedge
  apply congrArg (fun a : Fin 2 → Diff F => exteriorPower.ιMulti F 2 a)
  funext j
  fin_cases j <;> rfl

private theorem surface_generalType (p : ℚ[X]) (hp : p.Separable) (hn : 6 ≤ p.natDegree)
    (x z y : F) (hy0 : y ≠ 0) (hy : y ^ 2 = aeval x p * aeval z p)
    (hb : IsTranscendenceBasis ℚ (![x, z] : Fin 2 → F))
    (hw : wedge (D ℚ F x) (D ℚ F z) ≠ 0) : OMA.S_mo_215764.generalType ℚ F := by
  let s := tensorOne (y⁻¹ • wedge (D ℚ F x) (D ℚ F z))
  refine ⟨2, 1, by decide, by decide, ![x, z], s, hb, ?_, ?_⟩
  · exact fun h => (smul_ne_zero (inv_ne_zero hy0) hw) (tensorOne.injective (h.trans tensorOne.map_zero.symm))
  · intro R _ _
    have reg (j k : ℕ) (hj : j ≤ 1) (hk : k ≤ 1) :
        tensorOne ((x ^ j * z ^ k * y⁻¹) • wedge (D ℚ F x) (D ℚ F z)) ∈
          OMA.S_mo_215764.regularForms ℚ F 2 1 R := by
      obtain ⟨c, u, v, h⟩ := regular_wedge p hp hn x z y hy0 hy R j k hj hk
      rw [h]
      exact regular_simple R c u v
    refine ⟨?_, ?_⟩
    · simpa only [pow_zero, one_mul, s] using reg 0 0 (by decide) (by decide)
    · intro i
      fin_cases i
      · change x • s ∈ _
        simp only [s, ← map_smul, smul_smul]
        simpa only [pow_one, pow_zero, mul_one] using reg 1 0 (by decide) (by decide)
      · change z • s ∈ _
        simp only [s, ← map_smul, smul_smul]
        simpa only [pow_one, pow_zero, one_mul] using reg 0 1 (by decide) (by decide)

private abbrev B := MvPolynomial (Fin 2) ℚ

private def inputValue (p : ℚ[X]) (i : Fin 2) : B := aeval (MvPolynomial.X i) p

private def rhsPoly (p : ℚ[X]) : B := inputValue p 0 * inputValue p 1

private theorem inputValue_map {S : Type} [CommRing S] [Algebra ℚ S]
    (p : ℚ[X]) (i : Fin 2) (e : B →ₐ[ℚ] S) :
    e (inputValue p i) = aeval (e (MvPolynomial.X i)) p :=
  (Polynomial.aeval_algHom_apply e (MvPolynomial.X i) p).symm

private theorem nonsquare_rhs (p : ℚ[X]) (hp : p.Separable) (hn : 0 < p.natDegree)
    (q : FractionRing B) : q ^ 2 ≠ algebraMap B (FractionRing B) (rhsPoly p) := by
  intro h
  have hq : IsIntegral B (q ^ 2) := h.symm ▸ isIntegral_algebraMap
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (IsIntegral.of_pow (by decide : 0 < 2) hq)
  have hb2 : b ^ 2 = rhsPoly p := by
    apply IsFractionRing.injective B (FractionRing B)
    rw [map_pow, hb, h]
  let E := FractionRing ℚ[X]
  let eC : E →ₐ[ℚ] E[X] := IsScalarTower.toAlgHom ℚ E E[X]
  let z : E := algebraMap ℚ[X] E X
  let e : B →ₐ[ℚ] E[X] := MvPolynomial.aeval ![X, eC z]
  let p' := p.map (algebraMap ℚ E)
  let c : E := algebraMap ℚ[X] E p
  have h0 : e (inputValue p 0) = p' := by
    rw [inputValue_map]
    change aeval (e (MvPolynomial.X 0)) p = _
    rw [show e (MvPolynomial.X 0) = X by simp [e]]
    rw [Polynomial.aeval_def, IsScalarTower.algebraMap_eq ℚ E E[X], ← Polynomial.eval₂_map]
    change aeval (X : E[X]) p' = _
    rw [Polynomial.aeval_X_left]
    rfl
  have h1 : e (inputValue p 1) = C c := by
    rw [inputValue_map, show e (MvPolynomial.X 1) = eC z by simp [e],
      Polynomial.aeval_algHom_apply]
    change C (aeval z p) = C c
    congr 1
    change aeval ((IsScalarTower.toAlgHom ℚ ℚ[X] E) X) p = _
    rw [Polynomial.aeval_algHom_apply]
    simp [c]
  have hc : c ≠ 0 := fun h => (Nat.ne_of_gt hn)
    (by rw [show p = 0 from IsFractionRing.injective ℚ[X] E (by simpa [c] using h), natDegree_zero])
  have hp' : Squarefree p' := hp.map.squarefree
  have hn' : 0 < p'.natDegree := by simpa [p', Polynomial.natDegree_map] using hn
  have hb' : (e b) ^ 2 = p' * C c := by
    simpa only [rhsPoly, map_pow, map_mul, h0, h1] using congrArg e hb2
  have hu : IsUnit (e b) := hp' (e b) ⟨C c⁻¹, by
    rw [← pow_two, hb', mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, mul_one]⟩
  have hu' : IsUnit (p' * C c) := hb' ▸ hu.pow 2
  exact (not_isUnit_of_natDegree_pos p' hn') (IsUnit.mul_iff.mp hu').1

private theorem quad_norm_zero {g : B}
    (hg : ∀ q : FractionRing B, q ^ 2 ≠ algebraMap B (FractionRing B) g)
    (a : QuadraticAlgebra B g 0) (ha : a.norm = 0) : a = 0 := by
  have hsq : a.re ^ 2 = g * a.im ^ 2 := by
    rw [QuadraticAlgebra.norm_def] at ha
    rw [pow_two, pow_two]
    linear_combination ha
  by_cases hi : a.im = 0
  · have hr : a.re = 0 := by
      by_contra h
      simpa [hi, pow_ne_zero 2 h] using hsq
    exact QuadraticAlgebra.ext hr hi
  · exfalso
    let E := FractionRing B
    let ι : B →+* E := algebraMap B E
    have hi' : ι a.im ≠ 0 := fun h => hi (IsFractionRing.injective B E (by simpa [ι] using h))
    apply hg (ι a.re / ι a.im)
    have hh : (ι a.re) ^ 2 = ι g * (ι a.im) ^ 2 := by
      simpa only [map_pow, map_mul] using congrArg ι hsq
    change (ι a.re / ι a.im) ^ 2 = ι g
    rw [div_pow, hh, mul_div_cancel_right₀ _ (pow_ne_zero _ hi')]

private theorem quad_domain {g : B}
    (hg : ∀ q : FractionRing B, q ^ 2 ≠ algebraMap B (FractionRing B) g) :
    IsDomain (QuadraticAlgebra B g 0) := by
  letI : NoZeroDivisors (QuadraticAlgebra B g 0) := ⟨by
    intro a b hab
    have hn : a.norm * b.norm = 0 := by
      rw [← map_mul, hab, QuadraticAlgebra.norm_zero]
    exact (mul_eq_zero.mp hn).imp (quad_norm_zero hg a) (quad_norm_zero hg b)⟩
  exact NoZeroDivisors.to_isDomain _

private def pointEval {g : B} (e : B →ₐ[ℚ] ℚ) (w : ℚ) (hw : e g = w ^ 2) :
    QuadraticAlgebra B g 0 →ₐ[ℚ] ℚ where
  toFun a := e a.re + w * e a.im
  map_one' := by
    change e 1 + w * e 0 = 1
    simp
  map_zero' := by simp
  map_add' a b := by simp [map_add]; ring
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero, map_add, map_mul, hw]
    ring
  commutes' r := by
    change e (algebraMap ℚ B r) + w * e 0 = algebraMap ℚ ℚ r
    simp

private theorem eval_norm {g : B} (e : B →ₐ[ℚ] ℚ) (w : ℚ) (hw : e g = w ^ 2)
    (a : QuadraticAlgebra B g 0) (ha : pointEval e w hw a = 0) : e a.norm = 0 := by
  change e a.re + w * e a.im = 0 at ha
  rw [QuadraticAlgebra.norm_def]
  simp only [zero_mul, add_zero, map_sub, map_mul, hw]
  linear_combination (e a.re - w * e a.im) * ha


private theorem coordinates_basis {F : Type} [Field F] [Algebra ℚ F] [Algebra B F]
    [IsScalarTower ℚ B F] [Algebra.IsAlgebraic B F]
    (hinj : Function.Injective (algebraMap B F)) :
    IsTranscendenceBasis ℚ (fun i : Fin 2 => algebraMap B F (MvPolynomial.X i)) := by
  let u : Fin 2 → F := fun i => algebraMap B F (MvPolynomial.X i)
  let e : B →ₐ[ℚ] F := IsScalarTower.toAlgHom ℚ B F
  have hae : MvPolynomial.aeval u = e := by
    ext i
    simp [u, e]
  have hu : AlgebraicIndependent ℚ u :=
    algebraicIndependent_iff_injective_aeval.mpr (hae.symm ▸ hinj)
  refine hu.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  let S := Algebra.adjoin ℚ (Set.range u)
  have hS : S = e.range := (Algebra.adjoin_range_eq_range_aeval ℚ u).trans (congrArg AlgHom.range hae)
  let e' : B →ₐ[ℚ] S := e.codRestrict S (fun b => hS.symm ▸ ⟨b, rfl⟩)
  letI : Algebra B S := e'.toRingHom.toAlgebra
  letI : IsScalarTower B S F := IsScalarTower.of_algebraMap_eq' rfl
  exact Algebra.IsAlgebraic.extendScalars (R := B)
    (fun x y hxy => hinj (congrArg Subtype.val hxy))

private theorem differential_basis {F : Type} [Field F] [Algebra ℚ F] [Algebra B F]
    [IsScalarTower ℚ B F] [Algebra.IsAlgebraic B F]
    (hinj : Function.Injective (algebraMap B F)) :
    ∃ b : Module.Basis (Fin 2) F (KaehlerDifferential ℚ F),
      ∀ i, b i = D ℚ F (algebraMap B F (MvPolynomial.X i)) := by
  let E := FractionRing B
  letI : Algebra E F := (IsFractionRing.lift hinj).toAlgebra
  letI : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a =>
    (IsFractionRing.lift_algebraMap hinj a).symm)
  letI : Algebra.IsAlgebraic E F :=
    Algebra.IsAlgebraic.extendScalars (R := B) (IsFractionRing.injective B E)
  letI : Algebra.FormallyEtale E F := Algebra.FormallyEtale.of_isSeparable E F
  letI : Algebra.FormallyEtale B E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors B)
  letI : Algebra.FormallyEtale B F := Algebra.FormallyEtale.comp B E F
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ B F
  refine ⟨((KaehlerDifferential.mvPolynomialBasis ℚ (Fin 2)).baseChange F).map e, ?_⟩
  intro i
  apply e.symm.injective
  rw [Module.Basis.map_apply, LinearEquiv.symm_apply_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

private theorem wedge_basis_ne_zero {F : Type} [Field F] [Algebra ℚ F]
    (b : Module.Basis (Fin 2) F (Diff F)) : wedge (b 0) (b 1) ≠ 0 := by
  let L : Wg F →ₗ[F] F := exteriorPower.alternatingMapLinearEquiv b.det
  have he : (![b 0, b 1] : Fin 2 → Diff F) = b := by
    funext i
    fin_cases i <;> rfl
  have h : L (wedge (b 0) (b 1)) = 1 := by
    unfold wedge
    rw [he]
    calc
      _ = (exteriorPower.alternatingMapLinearEquiv.symm L) b :=
        (exteriorPower.alternatingMapLinearEquiv_symm_apply L b).symm
      _ = 1 := by rw [show L = exteriorPower.alternatingMapLinearEquiv b.det from rfl,
        LinearEquiv.symm_apply_apply, Module.Basis.det_self]
  intro hz
  rw [hz, map_zero] at h
  exact zero_ne_one h

set_option maxHeartbeats 500000 in
private theorem quad_generalType (p : ℚ[X]) (hp : p.Separable) (hn : 6 ≤ p.natDegree)
    [IsDomain (QuadraticAlgebra B (rhsPoly p) 0)] :
    OMA.S_mo_215764.generalType ℚ (FractionRing (QuadraticAlgebra B (rhsPoly p) 0)) := by
  let g := rhsPoly p
  let A := QuadraticAlgebra B g 0
  letI : Module.Finite B A := Module.Finite.of_basis (QuadraticAlgebra.basis g 0)
  let F := FractionRing A
  letI : Algebra.IsIntegral B A := Algebra.IsIntegral.of_finite B A
  letI : Algebra.IsAlgebraic A F := IsLocalization.isAlgebraic F (nonZeroDivisors A)
  letI : Algebra.IsAlgebraic B F := Algebra.IsAlgebraic.trans B A F
  let x : F := algebraMap B F (MvPolynomial.X 0)
  let z : F := algebraMap B F (MvPolynomial.X 1)
  let w : A := QuadraticAlgebra.omega
  let y : F := algebraMap A F w
  have hw0 : w ≠ 0 := by
    intro h
    have h' := congrArg QuadraticAlgebra.im h
    change (1 : B) = 0 at h'
    exact one_ne_zero h'
  have hy0 : y ≠ 0 := fun h => hw0 (IsFractionRing.injective A F (by simpa [y] using h))
  have hw2 : w ^ 2 = algebraMap B A g := by
    rw [pow_two]
    apply QuadraticAlgebra.ext
    · change (0 : B) * 0 + g * 1 * 1 = g
      simp
    · change (0 : B) * 1 + 1 * 0 + 0 * 1 * 1 = 0
      simp
  have hy2 : y ^ 2 = aeval x p * aeval z p := by
    calc
      _ = algebraMap A F (w ^ 2) := (map_pow _ _ _).symm
      _ = algebraMap B F g := by rw [hw2, ← IsScalarTower.algebraMap_apply]
      _ = _ := by
        change (IsScalarTower.toAlgHom ℚ B F) (rhsPoly p) = _
        simp only [rhsPoly, map_mul, inputValue_map]
        rfl
  have hi : Function.Injective (algebraMap B F) := by
    rw [IsScalarTower.algebraMap_eq B A F]
    exact (IsFractionRing.injective A F).comp QuadraticAlgebra.algebraMap_injective
  have hu : (fun i : Fin 2 => algebraMap B F (MvPolynomial.X i)) = ![x, z] := by
    funext i
    fin_cases i <;> rfl
  have hb : IsTranscendenceBasis ℚ (![x, z] : Fin 2 → F) := hu ▸ coordinates_basis (F := F) hi
  have hbasis : ∃ b : Module.Basis (Fin 2) F (Diff F),
      ∀ i : Fin 2, b i = D ℚ F (algebraMap B F (MvPolynomial.X i)) :=
    differential_basis (F := F) hi
  obtain ⟨b, hdb⟩ := hbasis
  have hwg : wedge (D ℚ F x) (D ℚ F z) ≠ 0 := by
    have h := wedge_basis_ne_zero b
    rw [hdb 0, hdb 1] at h
    exact h
  exact surface_generalType p hp hn x z y hy0 hy2 hb hwg

set_option maxHeartbeats 500000 in
theorem OMA.solution : type_of% @OMA.S_mo_215764.main := by
  intro bl f hsf hf
  let p := f.map (Int.castRingHom ℚ)
  have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr hsf
  have hn : 6 ≤ p.natDegree := by
    have hi : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
    change 6 ≤ (f.map (Int.castRingHom ℚ)).natDegree
    rwa [f.natDegree_map_eq_of_injective hi]
  let g := rhsPoly p
  let A := QuadraticAlgebra B g 0
  have ng : ∀ q : FractionRing B, q ^ 2 ≠ algebraMap B (FractionRing B) g :=
    nonsquare_rhs p hp (by omega)
  letI : IsDomain A := quad_domain ng
  letI : Module.Finite B A := Module.Finite.of_basis (QuadraticAlgebra.basis g 0)
  letI : Algebra.FiniteType ℚ A :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℚ B)
      (inferInstance : Algebra.FiniteType B A)
  have hgt : OMA.S_mo_215764.generalType ℚ (FractionRing A) := quad_generalType p hp hn
  have hAlg : (DivisionRing.toRatAlgebra : Algebra ℚ (FractionRing A)) =
      (OreLocalization.instAlgebra : Algebra ℚ (FractionRing A)) :=
    Subsingleton.elim _ _
  have hgt' : @OMA.S_mo_215764.generalType ℚ (FractionRing A) _ _
      (OreLocalization.instAlgebra : Algebra ℚ (FractionRing A)) := hAlg ▸ hgt
  have hbl : ∃ a : A, a ≠ 0 ∧ ∀ e : A →ₐ[ℚ] ℚ, e a = 0 := bl ℚ A hgt'
  obtain ⟨a, ha, hvanish⟩ := hbl
  refine ⟨a.norm, fun h => ha (quad_norm_zero ng a h), ?_⟩
  intro d x₁ y₁ x₂ y₂ _ h₁ h₂
  let e : B →ₐ[ℚ] ℚ := MvPolynomial.aeval ![x₁, x₂]
  have heval (r : ℚ) : aeval r p = f.eval₂ (Int.castRingHom ℚ) r := by
    change (f.map (Int.castRingHom ℚ)).eval r = _
    exact Polynomial.eval_map _ _
  have he : e g = (d * y₁ * y₂) ^ 2 := by
    change e (rhsPoly p) = _
    simp only [rhsPoly, map_mul, inputValue_map]
    have he₀ : e (MvPolynomial.X 0) = x₁ := by simp [e]
    have he₁ : e (MvPolynomial.X 1) = x₂ := by simp [e]
    rw [he₀, he₁, heval, heval, ← h₁, ← h₂]
    ring
  change e a.norm = 0
  exact eval_norm e _ he a (hvanish (pointEval e _ he))

end

import OMAStatements.S_mo_471913

-- Crux: For every n : ℕ, x : Alg n, complex vector space V : Type and
-- representation ρ : Representation ℂ (Sym n) V, taking the identity
-- coefficient after each intertwiner V → leftIdeal x induces a linear
-- equivalence from ρ.IntertwiningMap (leftRep x) to
-- ((ρ.asAlgebraHom x).dualMap).range.

open OMA.S_mo_471913
open scoped BigOperators

namespace OMA.Mo471913

private theorem elt_mul {n : ℕ} (g h : Sym n) :
    elt g * elt h = elt (g * h) :=
  ((MonoidAlgebra.of ℂ (Sym n)).map_mul g h).symm

private theorem elt_one {n : ℕ} : elt (1 : Sym n) = 1 :=
  (MonoidAlgebra.of ℂ (Sym n)).map_one

private theorem coeff_elt_mul {n : ℕ} (g h : Sym n) (x : Alg n) :
    (elt g * x).coeff h = x.coeff (g⁻¹ * h) := by
  simp [elt, MonoidAlgebra.of_apply]

private theorem coeff_mul_elt {n : ℕ} (g h : Sym n) (x : Alg n) :
    (x * elt g).coeff h = x.coeff (h * g⁻¹) := by
  simp [elt, MonoidAlgebra.of_apply]

private theorem exists_inner_inverse {n : ℕ} (x : Alg n) :
    ∃ y : Alg n, x * y * x = x := by
  classical
  letI : NeZero (Nat.card (Sym n) : ℂ) :=
    ⟨by exact_mod_cast Nat.card_pos (α := Sym n).ne'⟩
  obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent
    (Ideal.span ({x} : Set (Alg n)))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp
    (hspan.symm ▸ Ideal.mem_span_singleton_self e)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
    (hspan ▸ Ideal.mem_span_singleton_self x)
  refine ⟨y, ?_⟩
  calc
    x * y * x = x * e := by rw [mul_assoc, hy]
    _ = x := by rw [← ha, mul_assoc, he.eq]

private noncomputable def averageLinear (n : ℕ) : Alg n →ₗ[ℂ] Alg n where
  toFun := average
  map_add' x y := by
    simp [average, mul_add, add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' a x := by
    simp only [average, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, RingHom.id_apply]
    exact smul_comm _ _ _

private theorem average_elt_coeff {n : ℕ} (u g : Sym n) :
    (average (elt u)).coeff g =
      (Fintype.card (Sym n) : ℂ)⁻¹ * (conjugators u g : ℂ) := by
  classical
  simp only [average, elt_mul, MonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [elt, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_boole, conjugators]

private theorem weight_mul {n : ℕ} (signed : Bool) (g h : Sym n) :
    weight signed g * weight signed h = weight signed (g * h) := by
  cases signed <;> simp [weight, map_mul]

private theorem coefficient_formula {n : ℕ} (R C : Subgroup (Sym n)) (signed : Bool)
    (g : Sym n) :
    (average (subgroupSum R signed * subgroupSum C signed)).coeff g =
      coeffFormula R C signed g := by
  classical
  letI := Fintype.ofFinite R
  letI := Fintype.ofFinite C
  change ((averageLinear n) ((∑ r : R, weight signed r.val • elt r.val) *
    (∑ c : C, weight signed c.val • elt c.val))).coeff g = _
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    elt_mul, map_sum, map_smul, MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
    MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  change (∑ r : R, ∑ c : C, (weight signed c.val * weight signed r.val) *
    (average (elt (r.val * c.val))).coeff g) = _
  simp only [coeffFormula, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm (weight signed c.val) (weight signed r.val), weight_mul, average_elt_coeff]
  ring

section Multiplicity

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ (Sym n) V)

private noncomputable def liftFunctional (f : Module.Dual ℂ V) : V →ₗ[ℂ] Alg n where
  toFun v := MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm (fun g => f (ρ g⁻¹ v)))
  map_add' v w := by
    ext g
    change f (ρ g⁻¹ (v + w)) = f (ρ g⁻¹ v) + f (ρ g⁻¹ w)
    simp
  map_smul' c v := by
    ext g
    change f (ρ g⁻¹ (c • v)) = c • f (ρ g⁻¹ v)
    simp

private theorem liftFunctional_coeff (f : Module.Dual ℂ V) (v : V) (g : Sym n) :
    (liftFunctional ρ f v).coeff g = f (ρ g⁻¹ v) := rfl

private theorem liftFunctional_intertwines (f : Module.Dual ℂ V) (g : Sym n) (v : V) :
    liftFunctional ρ f (ρ g v) = elt g * liftFunctional ρ f v := by
  ext h
  simp only [coeff_elt_mul, liftFunctional_coeff, mul_inv_rev, inv_inv, map_mul,
    Module.End.mul_apply]

private theorem liftFunctional_mul (f : Module.Dual ℂ V) (x : Alg n) (v : V) :
    liftFunctional ρ ((ρ.asAlgebraHom x).dualMap f) v = liftFunctional ρ f v * x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    ext h
    rw [show MonoidAlgebra.of ℂ (Sym n) g = elt g from rfl, coeff_mul_elt]
    simp only [liftFunctional_coeff, LinearMap.dualMap_apply, elt,
      Representation.asAlgebraHom_of, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]
  | add x y hx hy =>
    ext h
    have hx' := congrArg (fun a : Alg n => a.coeff h) hx
    have hy' := congrArg (fun a : Alg n => a.coeff h) hy
    simp only [liftFunctional_coeff, LinearMap.dualMap_apply] at hx' hy' ⊢
    simp [mul_add, hx', hy']
  | smul c x hx =>
    ext h
    have hx' := congrArg (fun a : Alg n => a.coeff h) hx
    simp only [liftFunctional_coeff, LinearMap.dualMap_apply] at hx' ⊢
    simp [mul_smul_comm, hx']

private noncomputable def observe (x : Alg n) :
    ρ.IntertwiningMap (leftRep x) →ₗ[ℂ] Module.Dual ℂ V where
  toFun F :=
    ((Finsupp.lapply (1 : Sym n)).comp (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap).comp
      ((leftIdeal x).subtype.comp F.toLinearMap)
  map_add' F G := by ext v; rfl
  map_smul' c F := by ext v; rfl

private theorem observe_apply (x : Alg n) (F : ρ.IntertwiningMap (leftRep x)) (v : V) :
    observe ρ x F v = (F v).val.coeff 1 := rfl

private theorem reconstruct (x : Alg n) (F : ρ.IntertwiningMap (leftRep x)) (v : V) :
    liftFunctional ρ (observe ρ x F) v = (F v).val := by
  ext g
  rw [liftFunctional_coeff, observe_apply, F.isIntertwining]
  change (elt g⁻¹ * (F v).val).coeff 1 = (F v).val.coeff g
  simp [coeff_elt_mul]

private theorem observe_injective (x : Alg n) : Function.Injective (observe ρ x) := by
  intro F G h
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (F v).val = (G v).val
  rw [← reconstruct ρ x F v, ← reconstruct ρ x G v, h]

private theorem observe_range (x : Alg n) :
    (observe ρ x).range = (ρ.asAlgebraHom x).dualMap.range := by
  classical
  obtain ⟨y, hy⟩ := exists_inner_inverse x
  ext f
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨(ρ.asAlgebraHom y).dualMap (observe ρ x F), ?_⟩
    ext v
    have hfix : (F v).val * y * x = (F v).val := by
      obtain ⟨a, ha⟩ := (F v).property
      change a * x = (F v).val at ha
      rw [← ha, mul_assoc a x y, mul_assoc a (x * y) x, hy]
    have h := congrArg (fun a : Alg n => a.coeff 1)
      ((liftFunctional_mul ρ ((ρ.asAlgebraHom y).dualMap (observe ρ x F)) x v).trans
        (by rw [liftFunctional_mul, reconstruct, hfix]))
    simpa only [liftFunctional_coeff, inv_one, map_one, Module.End.one_apply, observe_apply] using h
  · rintro ⟨f, rfl⟩
    let L : V →ₗ[ℂ] leftIdeal x :=
      (LinearMap.mulRight ℂ x).rangeRestrict.comp (liftFunctional ρ f)
    let F : ρ.IntertwiningMap (leftRep x) :=
      L.intertwiningMap_of_isIntertwiningMap ρ (leftRep x) (by
        intro g v
        apply Subtype.ext
        change liftFunctional ρ f (ρ g v) * x = elt g * (liftFunctional ρ f v * x)
        rw [liftFunctional_intertwines, mul_assoc])
    refine ⟨F, ?_⟩
    ext v
    change (liftFunctional ρ f v * x).coeff 1 = _
    rw [← liftFunctional_mul, liftFunctional_coeff]
    simp

private theorem multiplicity [FiniteDimensional ℂ V] (x : Alg n) :
    Module.finrank ℂ (ρ.IntertwiningMap (leftRep x)) =
      Module.finrank ℂ (ρ.asAlgebraHom x).range := by
  calc
    _ = Module.finrank ℂ (observe ρ x).range :=
      (LinearEquiv.ofInjective (observe ρ x) (observe_injective ρ x)).finrank_eq
    _ = Module.finrank ℂ (ρ.asAlgebraHom x).range := by
      rw [observe_range, LinearMap.finrank_range_dualMap_eq_finrank_range]

end Multiplicity

private theorem char_product (n : ℕ) (a b : Alg n) (haa : a * a = 1)
    (hab : (a * b)^3 = 1) :
    (leftRep ((1 + a) * (1 + b))).character = (leftRep (1 + a)).character := by
  let y : Alg n := 1 + a
  let x : Alg n := y * (1 + b)
  let L : leftIdeal y →ₗ[ℂ] leftIdeal x :=
    ((LinearMap.mulRight ℂ (1 + b)).comp (leftIdeal y).subtype).codRestrict (leftIdeal x)
      (by
        intro w
        obtain ⟨t, ht⟩ := w.property
        change t * y = w.val at ht
        refine ⟨t, ?_⟩
        change t * x = w.val * (1 + b)
        rw [← ht, mul_assoc])
  let F : (leftRep y).IntertwiningMap (leftRep x) :=
    L.intertwiningMap_of_isIntertwiningMap (leftRep y) (leftRep x) (by
      intro g w
      apply Subtype.ext
      change (elt g * w.val) * (1 + b) = elt g * (w.val * (1 + b))
      rw [mul_assoc])
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro w hw
    have hya : y * a = y := by change (1 + a) * a = 1 + a; rw [add_mul, one_mul, haa, add_comm]
    have hwa : w.val * a = w.val := by
      obtain ⟨t, ht⟩ := w.property
      change t * y = w.val at ht
      rw [← ht, mul_assoc, hya]
    have hw0 := congrArg Subtype.val hw
    change w.val * (1 + b) = 0 at hw0
    have hwb : w.val * b = -w.val :=
      eq_neg_of_add_eq_zero_right (by simpa only [mul_add, mul_one] using hw0)
    have hop : w.val * (a * b) = -w.val := by rw [← mul_assoc, hwa, hwb]
    have hneg : w.val = -w.val := calc
      w.val = w.val * (a * b)^3 := by rw [hab, mul_one]
      _ = (w.val * (a * b) * (a * b)) * (a * b) := by simp [pow_succ, mul_assoc]
      _ = -w.val := by rw [hop, neg_mul, hop, neg_neg, hop]
    apply Subtype.ext
    change w.val = 0
    have hz : (2 : ℂ) • w.val = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  have hsurj : Function.Surjective F := by
    intro w
    obtain ⟨t, ht⟩ := w.property
    change t * x = w.val at ht
    refine ⟨⟨t * y, ⟨t, rfl⟩⟩, Subtype.ext ?_⟩
    change (t * y) * (1 + b) = w.val
    rw [mul_assoc]
    exact ht
  exact (Representation.char_iso (F.ofBijective ⟨hinj, hsurj⟩)).symm

private theorem char_row_zero {n : ℕ} (r d : Sym n) (a : ℂ)
    (hr : r * r = 1) (ha : a * a = 1)
    (hd : ∀ h : Sym n, (d * h)⁻¹ * h ≠ 1 ∧ (d * h)⁻¹ * h ≠ r) :
    (leftRep (1 + a • elt r)).character d = 0 := by
  classical
  let y : Alg n := 1 + a • elt r
  have hsq : (a • elt r) * (a • elt r) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ha, one_smul, elt_mul, hr, elt_one]
  have hyy : y * y = y + y := by
    change (1 + a • elt r) * (1 + a • elt r) = _
    rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hsq]
    simp only [y, add_comm (a • elt r) 1]
  let P : Alg n →ₗ[ℂ] leftIdeal y :=
    (1 / 2 : ℂ) • (LinearMap.mulRight ℂ y).rangeRestrict
  let Q : leftIdeal y →ₗ[ℂ] Alg n :=
    (LinearMap.mulLeft ℂ (elt d)).comp (leftIdeal y).subtype
  have hpq : P.comp Q = leftRep y d := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (1 / 2 : ℂ) • ((elt d * w.val) * y) = elt d * w.val
    obtain ⟨t, ht⟩ := w.property
    change t * y = w.val at ht
    rw [← ht, mul_assoc (elt d), mul_assoc t y y, hyy, mul_add, mul_add, ← two_smul ℂ,
      smul_smul]
    norm_num
  change LinearMap.trace ℂ (leftIdeal y) (leftRep y d) = 0
  rw [← hpq, LinearMap.trace_comp_comm' Q P,
    LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis (Sym n) ℂ)]
  unfold Matrix.trace
  refine Finset.sum_eq_zero fun h _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change ((elt d * ((1 / 2 : ℂ) • (elt h * y)))).coeff h = 0
  rw [mul_smul_comm, ← mul_assoc, elt_mul, MonoidAlgebra.coeff_smul_apply, coeff_elt_mul]
  change (1 / 2 : ℂ) • ((1 + a • elt r : Alg n).coeff ((d * h)⁻¹ * h)) = 0
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_smul_apply, elt, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, if_neg (Ne.symm (hd h).1), if_neg (Ne.symm (hd h).2),
    smul_zero, add_zero]

private theorem no_conjugator {n : ℕ} {u d : Sym n} (hu : u * u = 1) (hd : d * d ≠ 1)
    (h : Sym n) : h * u * h⁻¹ ≠ d := by
  intro he
  apply hd
  calc
    d * d = h * (u * u) * h⁻¹ := by rw [← he]; group
    _ = 1 := by simp [hu]

private theorem shifted_ne {n : ℕ} {u d : Sym n} (hu : u * u = 1) (hd : d * d ≠ 1)
    (h : Sym n) : (d * h)⁻¹ * h ≠ u := by
  intro he
  have hui : u⁻¹ = u := (inv_eq_of_mul_eq_one_right hu)
  apply no_conjugator hu hd h
  calc
    h * u * h⁻¹ = h * u⁻¹ * h⁻¹ := by rw [hui]
    _ = d := by rw [← he]; group

private theorem conjugators_zero {n : ℕ} {u d : Sym n} (h : ∀ t, t * u * t⁻¹ ≠ d) :
    conjugators u d = 0 := by
  classical
  unfold conjugators
  have he : (Finset.univ.filter fun t : Sym n => t * u * t⁻¹ = d) = ∅ := by
    ext t
    simp [h t]
  rw [he, Finset.card_empty]

private def rowSwap : Sym 3 := Equiv.swap 0 1

private def colSwap : Sym 3 := Equiv.swap 0 2

private def threeCycle : Sym 3 := rowSwap * colSwap

private theorem rowSwap_sq : rowSwap * rowSwap = 1 := by decide

private theorem colSwap_sq : colSwap * colSwap = 1 := by decide

private theorem threeCycle_cube : threeCycle^3 = 1 := by decide

private theorem threeCycle_sq_ne : threeCycle * threeCycle ≠ 1 := by decide

private theorem example_counterexample (signed : Bool) :
    ¬ ∃ z : ℂ, ∀ g : Sym 3,
      (average (exampleProduct signed)).coeff g = z * (leftRep (exampleProduct signed)).character g := by
  classical
  let a : ℂ := if signed then -1 else 1
  have ha : a * a = 1 := by cases signed <;> norm_num [a]
  have wr : weight signed rowSwap = a := by
    cases signed <;> norm_num [a, weight, rowSwap, Equiv.Perm.sign_swap]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have wc : weight signed colSwap = a := by
    cases signed <;> norm_num [a, weight, colSwap, Equiv.Perm.sign_swap, h02]
  have hx : exampleProduct signed = (1 + a • elt rowSwap) * (1 + a • elt colSwap) := by
    change (1 + weight signed rowSwap • elt rowSwap) *
      (1 + weight signed colSwap • elt colSwap) = _
    rw [wr, wc]
  have haa : (a • elt rowSwap) * (a • elt rowSwap) = 1 := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ha, one_smul, elt_mul, rowSwap_sq, elt_one]
  have hab : (a • elt rowSwap) * (a • elt colSwap) = elt threeCycle := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ha, one_smul, elt_mul]
    rfl
  have hcube : ((a • elt rowSwap) * (a • elt colSwap))^3 = 1 := by
    rw [hab]
    change (MonoidAlgebra.of ℂ (Sym 3) threeCycle)^3 = 1
    rw [← map_pow, threeCycle_cube, map_one]
  have hχ : (leftRep (exampleProduct signed)).character threeCycle = 0 := by
    rw [hx, char_product 3 _ _ haa hcube]
    exact char_row_zero rowSwap threeCycle a rowSwap_sq ha
      (fun h => ⟨shifted_ne (one_mul 1) threeCycle_sq_ne h,
        shifted_ne rowSwap_sq threeCycle_sq_ne h⟩)
  have h1 : conjugators 1 threeCycle = 0 :=
    conjugators_zero (no_conjugator (one_mul 1) threeCycle_sq_ne)
  have hr : conjugators rowSwap threeCycle = 0 :=
    conjugators_zero (no_conjugator rowSwap_sq threeCycle_sq_ne)
  have hc : conjugators colSwap threeCycle = 0 :=
    conjugators_zero (no_conjugator colSwap_sq threeCycle_sq_ne)
  have hcoef : (average (exampleProduct signed)).coeff threeCycle =
      (Fintype.card (Sym 3) : ℂ)⁻¹ * (conjugators threeCycle threeCycle : ℂ) := by
    rw [hx, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hab, ← elt_one]
    change ((averageLinear 3)
      (elt 1 + a • elt colSwap + (a • elt rowSwap + elt threeCycle))).coeff threeCycle = _
    simp only [map_add, map_smul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.coeff_smul_apply]
    change (average (elt 1)).coeff threeCycle + a • (average (elt colSwap)).coeff threeCycle +
      (a • (average (elt rowSwap)).coeff threeCycle + (average (elt threeCycle)).coeff threeCycle) = _
    simp only [average_elt_coeff, h1, hc, hr, Nat.cast_zero, mul_zero, smul_zero, zero_add, add_zero]
  have hpos : 0 < conjugators threeCycle threeCycle := by
    unfold conjugators
    exact Finset.card_pos.mpr ⟨1, by simp⟩
  have hne : (average (exampleProduct signed)).coeff threeCycle ≠ 0 := by
    rw [hcoef]
    apply mul_ne_zero
    · apply inv_ne_zero
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Sym 3) ≠ 0)
    · exact_mod_cast hpos.ne'
  rintro ⟨z, hz⟩
  apply hne
  simpa [hχ] using hz threeCycle

end OMA.Mo471913

theorem OMA.solution : type_of% @OMA.S_mo_471913.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n R C signed g
    exact OMA.Mo471913.coefficient_formula R C signed g
  · intro n x V _ _ _ ρ _
    exact OMA.Mo471913.multiplicity ρ x
  · exact OMA.Mo471913.example_counterexample

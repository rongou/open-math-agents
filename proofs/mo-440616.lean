import OMAStatements.S_mo_440616

/- References:
Mohan, comment on Derivations and ideals, 2023 (power-series counterexample), https://mathoverflow.net/questions/440616/derivations-and-ideals
-/

-- Problem: mo-440616 (statement written in this run, statements/mo-440616.lean)
-- Credit: @julianibarz
open scoped BigOperators
open OMA.S_mo_440616

private theorem apply_toCotangent {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (I : Ideal R) (D : Derivation k R R) (x : I) :
    derivationToCotangentHom k R I D (I.toCotangent x) = Ideal.Quotient.mk I (D x.1) := by
  rfl

private theorem cotangent_ext_span {R : Type*} [CommRing R] {s : Set R}
    {φ ψ : (Ideal.span s).Cotangent →ₗ[R ⧸ Ideal.span s] R ⧸ Ideal.span s}
    (h : ∀ x (hx : x ∈ s), φ ((Ideal.span s).toCotangent ⟨x, Ideal.subset_span hx⟩) =
      ψ ((Ideal.span s).toCotangent ⟨x, Ideal.subset_span hx⟩)) : φ = ψ := by
  apply LinearMap.ext
  intro m
  obtain ⟨x, rfl⟩ := (Ideal.span s).toCotangent_surjective m
  obtain ⟨x, hx⟩ := x
  refine Submodule.span_induction (p := fun y hy =>
    φ ((Ideal.span s).toCotangent ⟨y, hy⟩) = ψ ((Ideal.span s).toCotangent ⟨y, hy⟩))
    h ?_ ?_ ?_ hx
  · change φ ((Ideal.span s).toCotangent 0) = ψ ((Ideal.span s).toCotangent 0)
    simp
  · intro x y hx hy ex ey
    change φ ((Ideal.span s).toCotangent (⟨x, hx⟩ + ⟨y, hy⟩)) =
      ψ ((Ideal.span s).toCotangent (⟨x, hx⟩ + ⟨y, hy⟩))
    rw [map_add, map_add, map_add, ex, ey]
  · intro a x hx ex
    change φ ((Ideal.span s).toCotangent (a • (⟨x, hx⟩ : Ideal.span s))) =
      ψ ((Ideal.span s).toCotangent (a • (⟨x, hx⟩ : Ideal.span s)))
    rw [map_smul]
    change φ (Ideal.Quotient.mk (Ideal.span s) a • (Ideal.span s).toCotangent ⟨x, hx⟩) =
      ψ (Ideal.Quotient.mk (Ideal.span s) a • (Ideal.span s).toCotangent ⟨x, hx⟩)
    rw [map_smul, map_smul, ex]

private def derivationEval {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (f : R) : Derivation k R R →ₗ[R] R where
  toFun D := D f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def weightedPartials {k : Type*} [CommRing k] {n : ℕ}
    (w : Fin n → MvPolynomial (Fin n) k) : Derivation k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin n) k) :=
  ∑ i, w i • MvPolynomial.pderiv i

private theorem weightedPartials_apply {k : Type*} [CommRing k] {n : ℕ}
    (w : Fin n → MvPolynomial (Fin n) k) (f : MvPolynomial (Fin n) k) :
    weightedPartials w f = ∑ i, w i * MvPolynomial.pderiv i f := by
  exact map_sum (derivationEval (k := k) f) (fun i => w i • MvPolynomial.pderiv i) Finset.univ

private theorem weightedPartials_X {k : Type*} [CommRing k] {n : ℕ}
    (w : Fin n → MvPolynomial (Fin n) k) (j : Fin n) :
    weightedPartials w (MvPolynomial.X j) = w j := by
  rw [weightedPartials_apply, Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_X_self, mul_one]
  · intro i _ hij
    rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), mul_zero]
  · simp

private theorem derivation_expansion {k : Type*} [CommRing k] {n : ℕ}
    (D : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k))
    (f : MvPolynomial (Fin n) k) :
    D f = ∑ i, D (MvPolynomial.X i) * MvPolynomial.pderiv i f := by
  have h : weightedPartials (fun i => D (MvPolynomial.X i)) = D :=
    MvPolynomial.derivation_ext (weightedPartials_X _)
  rw [← weightedPartials_apply, h]

private theorem jacobian_criterion {k : Type*} [CommRing k] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) k)) :
    Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I) ↔
      ∀ φ : I.Cotangent →ₗ[MvPolynomial (Fin n) k ⧸ I] MvPolynomial (Fin n) k ⧸ I,
        ∃ v : Fin n → MvPolynomial (Fin n) k ⧸ I,
          ∀ (f : MvPolynomial (Fin n) k) (hf : f ∈ I),
            φ (I.toCotangent ⟨f, hf⟩) =
              ∑ i : Fin n, v i * Ideal.Quotient.mk I (MvPolynomial.pderiv i f) := by
  constructor
  · intro h φ
    obtain ⟨D, rfl⟩ := h φ
    refine ⟨fun i => Ideal.Quotient.mk I (D (MvPolynomial.X i)), fun f hf => ?_⟩
    rw [apply_toCotangent, derivation_expansion D f, map_sum]
    simp only [map_mul]
  · intro h φ
    obtain ⟨v, hv⟩ := h φ
    choose w hw using fun i => Ideal.Quotient.mk_surjective (I := I) (v i)
    refine ⟨weightedPartials w, LinearMap.ext fun m => ?_⟩
    obtain ⟨⟨f, hf⟩, rfl⟩ := I.toCotangent_surjective m
    rw [apply_toCotangent, weightedPartials_apply, map_sum, hv f hf]
    simp only [map_mul, hw]

private theorem coordinate_surjective {k : Type*} [CommRing k] (n : ℕ) (S : Set (Fin n)) :
    let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span (MvPolynomial.X '' S)
    Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I) := by
  classical
  intro I φ
  let v : Fin n → MvPolynomial (Fin n) k ⧸ I := fun i =>
    if hi : i ∈ S then φ (I.toCotangent ⟨MvPolynomial.X i,
      Ideal.subset_span ⟨i, hi, rfl⟩⟩) else 0
  choose w hw using fun i => Ideal.Quotient.mk_surjective (I := I) (v i)
  refine ⟨weightedPartials w, cotangent_ext_span ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  rw [apply_toCotangent, weightedPartials_X, hw]
  rw [show v i = φ (I.toCotangent ⟨MvPolynomial.X i,
    Ideal.subset_span ⟨i, hi, rfl⟩⟩) from dif_pos hi]

private theorem exists_principal_dual {R : Type*} [CommRing R] (a : R)
    (ha : ∀ r : R, r * a = 0 → r = 0) :
    let I : Ideal R := Ideal.span {a}
    ∃ φ : I.Cotangent →ₗ[R ⧸ I] R ⧸ I,
      φ (I.toCotangent ⟨a, Ideal.subset_span (by simp)⟩) = 1 := by
  intro I
  let x : I := ⟨a, Ideal.subset_span (by simp)⟩
  let pack : R →ₗ[R] I :=
    { toFun := fun r => ⟨r * a, I.mul_mem_left r x.2⟩
      map_add' := fun r s => Subtype.ext (add_mul r s a)
      map_smul' := fun r s => Subtype.ext (mul_assoc r s a) }
  have hinj : Function.Injective pack := by
    intro r s hrs
    have he : r * a = s * a := congrArg Subtype.val hrs
    apply sub_eq_zero.mp
    apply ha
    rw [sub_mul, he, sub_self]
  have hsur : Function.Surjective pack := by
    intro y
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp y.2
    exact ⟨r, Subtype.ext (by change r * a = y.1; rw [hr, mul_comm])⟩
  let e : R ≃ₗ[R] I := LinearEquiv.ofBijective pack ⟨hinj, hsur⟩
  let coeff : I →ₗ[R] (R ⧸ I) := (Algebra.linearMap R (R ⧸ I)).comp e.symm.toLinearMap
  have hprod (u v : I) : coeff (u * v) = 0 := by
    change Ideal.Quotient.mk I (e.symm (u.1 • v)) = 0
    rw [map_smul, Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right _ u.2
  let base : I.Cotangent →ₗ[R] (R ⧸ I) := Ideal.Cotangent.lift coeff hprod
  refine ⟨{ toFun := base
            map_add' := base.map_add'
            map_smul' := fun q m => by
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
              exact base.map_smul r m }, ?_⟩
  change (Ideal.Cotangent.lift coeff hprod) (I.toCotangent x) = 1
  rw [Ideal.Cotangent.lift_toCotangent]
  change Ideal.Quotient.mk I (e.symm x) = 1
  have hx : e 1 = x := Subtype.ext (one_mul a)
  rw [← hx, LinearEquiv.symm_apply_apply, map_one]

private theorem principal_criterion {k : Type*} [CommRing k] (n : ℕ)
    (f : MvPolynomial (Fin n) k)
    (hf : ∀ g : MvPolynomial (Fin n) k, g * f = 0 → g = 0) :
    let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {f}
    Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I) ↔
      I ⊔ Ideal.span (Set.range (fun i : Fin n => MvPolynomial.pderiv i f)) = ⊤ := by
  intro I
  let R := MvPolynomial (Fin n) k
  let J : Ideal R := Ideal.span (Set.range (fun i : Fin n => MvPolynomial.pderiv i f))
  let x : I := ⟨f, Ideal.subset_span (by simp)⟩
  have hrange : J ≤ (derivationEval (k := k) f).range := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.pderiv i, rfl⟩
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_principal_dual f hf
    obtain ⟨D, hD⟩ := h φ
    have hq : Ideal.Quotient.mk I (D f) = 1 := by
      rw [← apply_toCotangent I D x, hD]
      exact hφ
    have hd : D f ∈ J := by
      rw [derivation_expansion D f]
      exact J.sum_mem fun i _ => J.mul_mem_left _ (Ideal.subset_span ⟨i, rfl⟩)
    have hdiff : 1 - D f ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub, map_one, hq, sub_self]
    apply (Ideal.eq_top_iff_one _).mpr
    exact Submodule.mem_sup.mpr ⟨1 - D f, hdiff, D f, hd, sub_add_cancel 1 (D f)⟩
  · intro h φ
    have hone : (1 : R) ∈ I ⊔ J := (Ideal.eq_top_iff_one _).mp h
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hone
    obtain ⟨D, hD⟩ := hrange hb
    have hq : Ideal.Quotient.mk I (D f) = 1 := by
      change D f = b at hD
      have he := congrArg (Ideal.Quotient.mk I) hab
      rwa [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_one, ← hD] at he
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (φ (I.toCotangent x))
    refine ⟨r • D, cotangent_ext_span ?_⟩
    intro y hy
    have hyf : y = f := Set.mem_singleton_iff.mp hy
    subst y
    rw [apply_toCotangent]
    change Ideal.Quotient.mk I (r * D f) = φ (I.toCotangent x)
    rw [map_mul, hq, mul_one, hr]

private theorem powerseries_square_obstruction (k : Type*) [CommRing k] [Algebra k (PowerSeries ℚ)] :
    ¬ Function.Surjective (derivationToCotangentHom k (PowerSeries ℚ)
      (Ideal.span {(PowerSeries.X : PowerSeries ℚ) * PowerSeries.X})) := by
  let R := PowerSeries ℚ
  let t : R := PowerSeries.X
  let a : R := t * t
  let I : Ideal R := Ideal.span {a}
  let x : I := ⟨a, Ideal.subset_span (by simp)⟩
  intro h
  have ht : t ≠ 0 := PowerSeries.X_ne_zero
  have ha : a ≠ 0 := mul_ne_zero ht ht
  obtain ⟨φ, hφ⟩ := exists_principal_dual a fun r hr => (mul_eq_zero.mp hr).resolve_right ha
  obtain ⟨D, hD⟩ := h φ
  have hq : Ideal.Quotient.mk I (D a) = Ideal.Quotient.mk I 1 := by
    rw [map_one, ← apply_toCotangent I D x, hD]
    exact hφ
  have hI : I ≤ RingHom.ker (PowerSeries.constantCoeff (R := ℚ)) := by
    apply Ideal.span_le.mpr
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    change PowerSeries.constantCoeff (t * t) = 0
    rw [map_mul, show PowerSeries.constantCoeff t = 0 from PowerSeries.constantCoeff_X, mul_zero]
  have hzero : PowerSeries.constantCoeff (D a - 1) = 0 :=
    hI ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hq)
  change PowerSeries.constantCoeff (D (t * t) - 1) = 0 at hzero
  simp [t, D.leibniz, smul_eq_mul, PowerSeries.constantCoeff_X] at hzero

private theorem regular_local_obstruction :
    ∃ (R : Type) (_ : CommRing R) (_ : IsRegularLocalRing R) (_ : Algebra ℚ R)
      (a : R),
      RingTheory.Sequence.IsRegular R [a] ∧
        ¬ Function.Surjective (derivationToCotangentHom ℤ R (Ideal.span {a})) ∧
        ¬ Function.Surjective (derivationToCotangentHom ℚ R (Ideal.span {a})) := by
  let t : PowerSeries ℚ := PowerSeries.X
  refine ⟨PowerSeries ℚ, inferInstance, inferInstance, inferInstance, t * t, ?_,
    @powerseries_square_obstruction ℤ _ (Ring.toIntAlgebra (PowerSeries ℚ)),
    powerseries_square_obstruction ℚ⟩
  apply RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    have ht : t ∈ IsLocalRing.maximalIdeal (PowerSeries ℚ) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
      simp [t, PowerSeries.constantCoeff_X]
    exact (IsLocalRing.maximalIdeal (PowerSeries ℚ)).mul_mem_left _ ht
  · apply (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr
    exact IsSMulRegular.of_ne_zero (mul_ne_zero PowerSeries.X_ne_zero PowerSeries.X_ne_zero)

theorem OMA.solution : type_of% @OMA.S_mo_440616.main := by
  exact ⟨jacobian_criterion, principal_criterion, regular_local_obstruction, coordinate_surjective⟩

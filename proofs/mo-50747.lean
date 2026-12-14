import OMAStatements.S_mo_50747

open Polynomial OMA.S_mo_50747
open scoped LaurentPolynomial PowerSeries

noncomputable section

namespace OMA.QuadraticDescent

variable {R : Type*} [CommRing R]

private theorem chart_glues (u : Rˣ) (n : ℕ) :
    Glues (chart u n) (chart u⁻¹ n) := by
  let t : R[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T (R := R) 1).unit
  have ht : (t : R[T;T⁻¹]) = LaurentPolynomial.T 1 := (LaurentPolynomial.isUnit_T 1).unit_spec
  let z : R[T;T⁻¹]ˣ := Units.map LaurentPolynomial.C.toMonoidHom u * t ^ n
  have hz : (z : R[T;T⁻¹]) = LaurentPolynomial.C (u : R) * LaurentPolynomial.T 1 ^ n := by
    simp [z, ht]
  have hti : (↑t⁻¹ : R[T;T⁻¹]) = LaurentPolynomial.T (-1) := by
    calc
      (↑t⁻¹ : R[T;T⁻¹]) = ↑t⁻¹ * (↑t * LaurentPolynomial.T (-1)) := by
        rw [ht, ← LaurentPolynomial.T_add]; norm_num
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hzi : (↑z⁻¹ : R[T;T⁻¹]) =
      LaurentPolynomial.C (↑u⁻¹ : R) * LaurentPolynomial.T (-1) ^ n := by
    rw [show z⁻¹ = Units.map LaurentPolynomial.C.toMonoidHom u⁻¹ * (t⁻¹) ^ n by
      simp [z, mul_inv_rev, mul_comm]]
    simp [hti]
  refine ⟨LaurentPolynomial.eval₂ LaurentPolynomial.C z, ?_, ?_⟩
  · apply Polynomial.ringHom_ext
    · intro r
      simp [chart, LaurentPolynomial.eval₂_C]
    · simp [chart, hz]
  · apply Polynomial.ringHom_ext
    · intro r
      simp [atInfinity, chart, LaurentPolynomial.eval₂_C]
    · simp [atInfinity, chart, hzi]

private theorem scale_inverse (s : Rˣ) :
    (chart s 1).comp (chart s⁻¹ 1) = AlgHom.id R R[X] := by
  apply Polynomial.algHom_ext
  simp only [chart, AlgHom.comp_apply, aeval_X, pow_one, map_mul, aeval_C, AlgHom.id_apply,
    algebraMap_eq]
  rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

private def scale (s : Rˣ) : R[X] ≃ₐ[R] R[X] :=
  AlgEquiv.ofAlgHom (chart s 1) (chart s⁻¹ 1) (scale_inverse s) (by
    simpa only [inv_inv] using scale_inverse s⁻¹)

private theorem scale_over {u v s : Rˣ} (h : v * s ^ 2 = u) :
    (scale s).toAlgHom.comp (chart v 2) = chart u 2 := by
  apply Polynomial.algHom_ext
  change chart s 1 (chart v 2 X) = chart u 2 X
  simp only [chart, aeval_X, pow_one, map_mul, map_pow, aeval_C, algebraMap_eq, mul_pow]
  rw [← mul_assoc, ← map_pow, ← map_mul]
  exact congrArg (fun w : Rˣ => C (w : R) * X ^ 2) h

private theorem make_iso {u v s : Rˣ} (h : v * s ^ 2 = u) : CoverIso u v := by
  have hi : v⁻¹ * (s⁻¹) ^ 2 = u⁻¹ := by
    simpa [mul_inv_rev, mul_comm] using congrArg Inv.inv h
  exact ⟨scale s, scale s⁻¹, chart_glues s 1, scale_over h, scale_over hi⟩

private theorem read_iso [IsDomain R] {u v : Rˣ} (h : CoverIso u v) :
    ∃ s : Rˣ, v * s ^ 2 = u := by
  obtain ⟨e, _, _, he, _⟩ := h
  have hsq : C (v : R) * e X ^ 2 = C (u : R) * X ^ 2 := by
    have heC : e (C (v : R)) = C (v : R) := e.commutes (v : R)
    simpa [chart, heC] using congrArg (fun f : R[X] →ₐ[R] R[X] => f X) he
  have hzero : (e X).coeff 0 = 0 := by
    have h0 := congrArg (fun f : R[X] => f.eval 0) hsq
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow (by decide : 2 ≠ 0),
      mul_zero, ← coeff_zero_eq_eval_zero] at h0
    have hh := (mul_eq_zero.mp h0).resolve_left v.ne_zero
    exact (mul_eq_zero.mp (by simpa only [pow_two] using hh)).elim id id
  obtain ⟨p, hp⟩ := X_dvd_iff.mpr hzero
  have hp' : C (v : R) * p ^ 2 = C (u : R) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 X_ne_zero)
    rw [hp, mul_pow] at hsq
    convert hsq using 1; ring
  have hd := congrArg natDegree hp'
  have hv : (C (v : R) : R[X]) ≠ 0 := C_ne_zero.mpr v.ne_zero
  have hp0 : p ≠ 0 := by
    intro hh
    exact (C_ne_zero.mpr u.ne_zero) (by simpa [hh] using hp'.symm)
  rw [natDegree_mul hv (pow_ne_zero _ hp0), natDegree_C, zero_add, natDegree_pow,
    natDegree_C] at hd
  have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
  have hcoef : (v : R) * p.coeff 0 ^ 2 = u := by
    have hC : C ((v : R) * p.coeff 0 ^ 2) = C (u : R) := by
      rw [map_mul, map_pow, ← hpC]
      exact hp'
    exact C_injective hC
  have hunit : IsUnit (p.coeff 0) := by
    have hh : IsUnit ((v : R) * p.coeff 0 ^ 2) := hcoef.symm ▸ u.isUnit
    rw [pow_two, ← mul_assoc] at hh
    exact isUnit_of_mul_isUnit_right hh
  exact ⟨hunit.unit, Units.ext (by simpa [hunit.unit_spec] using hcoef)⟩

private theorem chart_deck [IsDomain R] {w : Rˣ} {e : R[X] ≃ₐ[R] R[X]}
    (h : e.toAlgHom.comp (chart w 2) = chart w 2) : e X = X ∨ e X = -X := by
  have heC : e (C (w : R)) = C (w : R) := e.commutes (w : R)
  have hs : C (w : R) * e X ^ 2 = C (w : R) * X ^ 2 := by
    simpa [chart, heC] using congrArg (fun f : R[X] →ₐ[R] R[X] => f X) h
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ (C_ne_zero.mpr w.ne_zero) hs)

private theorem exact_deck [IsDomain R] (h₂ : (2 : R) ≠ 0) (w : Rˣ)
    (e₀ eInf : R[X] ≃ₐ[R] R[X]) :
    Deck w e₀ eInf ↔ (e₀ X = X ∧ eInf X = X) ∨ (e₀ X = -X ∧ eInf X = -X) := by
  constructor
  · rintro ⟨⟨g, hg₀, hgInf⟩, h₀, hInf⟩
    have ht : (LaurentPolynomial.T 1 : R[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
      rw [← LaurentPolynomial.T_add]
      norm_num
    have hp : g (LaurentPolynomial.T 1) * g (LaurentPolynomial.T (-1)) = 1 := by
      rw [← map_mul, ht, map_one]
    have hg₀' : g (LaurentPolynomial.T 1) = toLaurent (e₀ X) := by
      simpa using congrArg (fun f : R[X] →+* R[T;T⁻¹] => f X) hg₀
    have hgInf' : g (LaurentPolynomial.T (-1)) = atInfinity (eInf X) := by
      simpa [atInfinity] using congrArg (fun f : R[X] →+* R[T;T⁻¹] => f X) hgInf
    have hne : (-1 : R[T;T⁻¹]) ≠ 1 := by
      intro hh
      have hc : (-1 : R) = 1 := by
        simpa using congrArg (fun p : R[T;T⁻¹] => p.coeff 0) hh
      apply h₂
      linear_combination -hc
    rw [hg₀', hgInf'] at hp
    rcases chart_deck h₀ with h₀' | h₀' <;> rcases chart_deck hInf with hInf' | hInf'
    · exact Or.inl ⟨h₀', hInf'⟩
    · exfalso
      apply hne
      simpa [h₀', hInf', atInfinity, ht] using hp
    · exfalso
      apply hne
      simpa [h₀', hInf', atInfinity, ht] using hp
    · exact Or.inr ⟨h₀', hInf'⟩
  · intro h
    obtain ⟨s, hs, he₀, heInf⟩ : ∃ s : Rˣ, s ^ 2 = 1 ∧
        e₀.toAlgHom = chart s 1 ∧ eInf.toAlgHom = chart s⁻¹ 1 := by
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨1, by simp, Polynomial.algHom_ext ?_, Polynomial.algHom_ext ?_⟩
        · simpa [chart] using ha
        · simpa [chart] using hb
      · refine ⟨-1, by simp, Polynomial.algHom_ext ?_, Polynomial.algHom_ext ?_⟩
        · simpa [chart] using ha
        · simpa [chart] using hb
    have hsi : (s⁻¹) ^ 2 = 1 := by rw [inv_pow, hs, inv_one]
    unfold Deck
    rw [he₀, heInf]
    exact ⟨chart_glues s 1, scale_over (by rw [hs, mul_one]),
      scale_over (by rw [hsi, mul_one])⟩

private theorem has_negation [IsDomain R] (h₂ : (2 : R) ≠ 0) (w : Rˣ) :
    ∃ e₀ eInf : R[X] ≃ₐ[R] R[X], Deck w e₀ eInf ∧ e₀ X = -X ∧ eInf X = -X := by
  let e : R[X] ≃ₐ[R] R[X] := scale (-1)
  have he : e X = -X := by
    change chart (-1 : Rˣ) 1 X = -X
    simp [chart]
  exact ⟨e, e, (exact_deck h₂ w e e).mpr (.inr ⟨he, he⟩), he, he⟩

private theorem presents_chart (u : Rˣ) : PresentsChart u := by
  let A := QuadraticChart u
  let y : A := QuadraticAlgebra.omega
  let g : R[X] →ₐ[R] A := aeval y
  have hCg (r : R) : g (C r) = algebraMap R[X] A (C r) := by
    exact (g.commutes r).trans (by rfl)
  have htarget : g.toRingHom.comp (chart u 2).toRingHom = algebraMap R[X] A := by
    apply Polynomial.ringHom_ext
    · intro r
      change g (chart u 2 (C r)) = _
      rw [show chart u 2 (C r) = C r by simp [chart]]
      exact hCg r
    · have hy : y ^ 2 = algebraMap R[X] A (C (↑u⁻¹ : R) * X) := by
        simpa only [y, pow_two, map_zero, zero_mul, add_zero] using
          (QuadraticAlgebra.omega_mul_omega_eq_algebraMap
            (R := R[X]) (a := C (↑u⁻¹ : R) * X) (b := 0))
      change g (chart u 2 X) = algebraMap R[X] A X
      rw [show chart u 2 X = C (u : R) * X ^ 2 by simp [chart],
        map_mul, map_pow, show g X = y by simp [g], hy]
      rw [hCg]
      rw [← map_mul, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  have hrel : chart u 2 (C (↑u⁻¹ : R) * X) = X ^ 2 := by
    simp only [chart, map_mul, aeval_C, algebraMap_eq, aeval_X]
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  let F (z : A) : R[X] := chart u 2 z.re + chart u 2 z.im * X
  let f : A →+* R[X] :=
    { toFun := F
      map_zero' := by
        change chart u 2 0 + chart u 2 0 * X = 0
        simp
      map_one' := by
        change chart u 2 1 + chart u 2 0 * X = 1
        simp
      map_add' x z := by
        change chart u 2 (x.re + z.re) + chart u 2 (x.im + z.im) * X = F x + F z
        simp only [map_add, F]
        ring
      map_mul' x z := by
        change chart u 2 (x.re * z.re + (C (↑u⁻¹ : R) * X) * x.im * z.im) +
          chart u 2 (x.re * z.im + x.im * z.re + 0 * x.im * z.im) * X = F x * F z
        simp only [zero_mul, add_zero, map_add, F]
        rw [map_mul (chart u 2) ((C (↑u⁻¹ : R) * X) * x.im) z.im,
          map_mul (chart u 2) (C (↑u⁻¹ : R) * X) x.im, hrel]
        simp only [map_mul]
        ring }
  have hf (z : A) : f z = chart u 2 z.re + chart u 2 z.im * X := rfl
  have hfy : f y = X := by
    simp [hf, y]
  have hfA (x : R[X]) : f (algebraMap R[X] A x) = chart u 2 x := by
    change chart u 2 x + chart u 2 0 * X = chart u 2 x
    simp
  have hgf : Function.LeftInverse g f := by
    intro z
    have hcoord : z = algebraMap R[X] A z.re + algebraMap R[X] A z.im * y := by
      simpa [Algebra.smul_def, y] using QuadraticAlgebra.mk_eq_add_smul_omega z.re z.im
    nth_rw 1 [hcoord]
    rw [map_add, map_mul, hfA, hfA, hfy, map_add, map_mul]
    change (g.toRingHom.comp (chart u 2).toRingHom) z.re +
      (g.toRingHom.comp (chart u 2).toRingHom) z.im * g X = z
    rw [htarget, show g X = y by simp [g]]
    exact hcoord.symm
  have hfg : Function.RightInverse g f := by
    have hcomp : f.comp g.toRingHom = RingHom.id R[X] := by
      apply Polynomial.ringHom_ext
      · intro r
        change f (g (C r)) = C r
        rw [hCg, hfA]
        simp [chart]
      · simpa [g] using hfy
    exact fun x => congrArg (fun h : R[X] →+* R[X] => h x) hcomp
  let e : A ≃+* R[X] :=
    { f with invFun := g, left_inv := hgf, right_inv := hfg }
  exact ⟨e, RingHom.ext hfA, hfy⟩

private theorem inverse_image_overlap (u : Rˣ) (p : Ideal R[X]) (hp : p.IsPrime) :
    chart u 2 X ∈ p ↔ X ∈ p := by
  have hcu : IsUnit (C (u : R)) := IsUnit.map C u.isUnit
  rw [show chart u 2 X = C (u : R) * X ^ 2 by simp [chart], pow_two]
  constructor
  · intro h
    have hnot : C (u : R) ∉ p := fun hx => hp.ne_top (p.eq_top_of_isUnit_mem hx hcu)
    exact (hp.mem_or_mem ((hp.mem_or_mem h).resolve_left hnot)).elim id id
  · intro h
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ h)

private theorem basis_zero (u : Rˣ) : chartBasis u 0 = 1 := by
  apply (chartBasis u).repr.injective
  rw [Module.Basis.repr_self]
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [chartBasis, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private theorem basis_one (u : Rˣ) : chartBasis u 1 = QuadraticAlgebra.omega := by
  apply (chartBasis u).repr.injective
  rw [Module.Basis.repr_self]
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [chartBasis]

private theorem trace_agrees (u : Rˣ) (z : QuadraticChart u) :
    Algebra.trace R[X] (QuadraticChart u) z = QuadraticAlgebra.trace z := by
  rw [Algebra.trace_eq_matrix_trace (chartBasis u), Matrix.trace, Fin.sum_univ_two,
    Algebra.leftMulMatrix_apply]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply', basis_zero, basis_one, mul_one]
  simp [chartBasis, QuadraticAlgebra.trace_def, two_mul]

private theorem discriminant (u : Rˣ) (h : IsUnit (2 : R)) :
    Ideal.span {chartDiscriminant u} = Ideal.span {(X : R[X])} := by
  have hd : chartDiscriminant u = C (2 * (2 : R) * (↑u⁻¹ : R)) * X := by
    rw [chartDiscriminant, Algebra.discr_def, Matrix.det_fin_two]
    simp [Algebra.traceForm_apply, basis_zero, basis_one, trace_agrees,
      QuadraticAlgebra.trace_def, QuadraticAlgebra.omega_mul_omega_eq_mk,
      QuadraticAlgebra.re_one, ← map_ofNat C, mul_assoc]
  rw [hd]
  have hu : IsUnit (C (2 * (2 : R) * (↑u⁻¹ : R)) : R[X]) :=
    IsUnit.map C ((h.mul h).mul u⁻¹.isUnit)
  apply le_antisymm
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))))
  · apply Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have hh := Ideal.mul_mem_left (Ideal.span {C (2 * (2 : R) * (↑u⁻¹ : R)) * X})
      (↑hu.unit⁻¹ : R[X]) (Ideal.subset_span (Set.mem_singleton _))
    have hh₁ : (↑hu.unit⁻¹ : R[X]) * C (2 * (2 : R) * (↑u⁻¹ : R)) = 1 := by
      trans (↑hu.unit⁻¹ : R[X]) * ↑hu.unit
      · exact congrArg _ hu.unit_spec.symm
      · exact Units.inv_mul _
    rwa [← mul_assoc, hh₁, one_mul] at hh

private theorem completion_chart {k : Type*} [Field k] (v : kˣ) (n : ℕ) :
    (mapRingHom (completionMap k)).comp
        (chart (Units.map (C (R := k)).toMonoidHom v) n).toRingHom =
      (chart (constUnit v) n).toRingHom.comp (mapRingHom (completionMap k)) := by
  apply Polynomial.ringHom_ext
  · intro r
    simp [chart]
  · simp [chart, completionMap, constUnit, PowerSeries.algebraMap_eq]

private theorem residue_test {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    (u : (PowerSeries k)ˣ) (v : kˣ) :
    (∃ s : (PowerSeries k)ˣ, constUnit v * s ^ 2 = u) ↔
    (∃ b : kˣ, v * b ^ 2 = Units.map
      (PowerSeries.constantCoeff (R := k)).toMonoidHom u) := by
  let cc : (PowerSeries k)ˣ →* kˣ := Units.map (PowerSeries.constantCoeff (R := k)).toMonoidHom
  have hcc : cc (constUnit v) = v := Units.ext (by simp [cc, constUnit])
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨cc s, ?_⟩
    change v * cc s ^ 2 = cc u
    simpa [hcc] using congrArg cc hs
  · rintro ⟨b, hb⟩
    let a := constUnit v
    let p : Polynomial (PowerSeries k) := X ^ 2 - C (↑(a⁻¹ * u) : PowerSeries k)
    let b₀ : PowerSeries k := PowerSeries.C (b : k)
    let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
    have hb' : (b : k) ^ 2 = (↑(cc (a⁻¹ * u)) : k) := by
      have hh : v * b ^ 2 = cc u := hb
      rw [map_mul, map_inv, show cc a = v from hcc, ← hh]
      simp [Units.val_pow_eq_pow_val]
    have hm : p.Monic := monic_X_pow_sub_C _ (by decide : 2 ≠ 0)
    have he : p.eval b₀ ∈ I := by
      change p.eval b₀ ∈ Ideal.span {PowerSeries.X}
      rw [← PowerSeries.maximalIdeal_eq_span_X, ← PowerSeries.ker_coeff_eq_max_ideal]
      simpa [p, b₀, cc, RingHom.mem_ker, sub_eq_zero] using hb'
    have hd : IsUnit (Ideal.Quotient.mk I (p.derivative.eval b₀)) := by
      apply IsUnit.map (Ideal.Quotient.mk I)
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      have htwo : PowerSeries.constantCoeff (2 : PowerSeries k) = 2 :=
        map_ofNat PowerSeries.constantCoeff 2
      simpa [p, b₀, derivative_pow, isUnit_iff_ne_zero, b.ne_zero, htwo] using h2
    obtain ⟨s, hs, _⟩ := HenselianRing.is_henselian (I := I) p hm b₀ he hd
    have hs' : s ^ 2 = (↑(a⁻¹ * u) : PowerSeries k) := by
      simpa [p, Polynomial.IsRoot, sub_eq_zero] using hs
    have hsu : IsUnit s := by
      have hh : IsUnit (s * s) := by rw [← pow_two, hs']; exact (a⁻¹ * u).isUnit
      exact isUnit_of_mul_isUnit_right hh
    refine ⟨hsu.unit, ?_⟩
    have hsU : hsu.unit ^ 2 = a⁻¹ * u := Units.ext (by simpa [hsu.unit_spec] using hs')
    change a * hsu.unit ^ 2 = u
    rw [hsU, ← mul_assoc, mul_inv_cancel, one_mul]

end OMA.QuadraticDescent

open OMA.QuadraticDescent in
theorem OMA.solution : type_of% @OMA.S_mo_50747.main := by
  intro k _ h₂ u
  have hi : ∀ (R : Type) [CommRing R] [IsDomain R] (w z : Rˣ),
      CoverIso w z ↔ ∃ s : Rˣ, z * s ^ 2 = w :=
    fun _ _ _ _ _ => ⟨read_iso, fun ⟨_, h⟩ => make_iso h⟩
  have hc : ∀ v : kˣ, CoverIso u (constUnit v) ↔
      ∃ b : kˣ, v * b ^ 2 = Units.map
        (PowerSeries.constantCoeff (R := k)).toMonoidHom u :=
    fun v => (hi _ u (constUnit v)).trans (residue_test h₂ u v)
  exact ⟨fun _ _ w => ⟨chart_glues w 2, presents_chart w, inverse_image_overlap w, discriminant w⟩,
    completion_chart, hi, (fun _ _ _ h w e₀ eInf => exact_deck h w e₀ eInf),
    (fun _ _ _ h w => has_negation h w), hc, (hc _).mpr ⟨1, by simp⟩⟩

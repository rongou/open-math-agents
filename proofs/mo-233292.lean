import OMAStatements.S_mo_233292

/- Crux. Let K = ℚ[X]/(X³ − X² − 66X − 59), let R be its ring of
integers, and let P = (3) in R. For every unit u of R, if u − 1 ∈ P,
then u − 1 ∈ P². The proof tests two explicit units modulo 9 and
uses their independent cube classes at two primes above 61. -/

noncomputable section

open Polynomial NumberField
open scoped nonZeroDivisors

namespace MO233292

private def fZ : ℤ[X] := X ^ 3 - X ^ 2 - C 66 * X - C 59
private def f : ℚ[X] := fZ.map (algebraMap ℤ ℚ)

private theorem degree_fZ : fZ.natDegree = 3 := by
  unfold fZ
  compute_degree <;> norm_num

private theorem monic_fZ : fZ.Monic := by
  change fZ.leadingCoeff = 1
  rw [Polynomial.leadingCoeff, degree_fZ]
  norm_num [fZ, pow_succ, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_X]

private theorem irreducible_f : Irreducible f := by
  apply (monic_fZ.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let φ : ℤ →+* ZMod 2 := Int.castRingHom _
  apply monic_fZ.irreducible_of_irreducible_map φ
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(monic_fZ.natDegree_map φ), degree_fZ]
    decide
  · intro a
    change ¬ (fZ.map φ).eval a = 0
    simp only [fZ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
      eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    fin_cases a <;> decide

private instance : Fact (Irreducible f) := ⟨irreducible_f⟩

private abbrev K := AdjoinRoot f

private def x : K := AdjoinRoot.root f
private def y : K := (x ^ 2 - 5 * x - 41) / 5

private theorem hdegree : f.natDegree = 3 := by
  exact (monic_fZ.natDegree_map _).trans degree_fZ

private theorem Kdim : Module.finrank ℚ K = 3 := by
  exact finrank_quotient_span_eq_natDegree.trans hdegree

private instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := (AdjoinRoot.powerBasis irreducible_f.ne_zero).finite

private theorem x_relation : x ^ 3 - x ^ 2 - 66 * x - 59 = 0 := by
  have h := AdjoinRoot.eval₂_root f
  change f.eval₂ (algebraMap ℚ K) x = 0 at h
  simpa [f, fZ, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using h

private theorem xx : x * x = 41 + 5 * x + 5 * y := by
  unfold y
  ring

private theorem xy : x * y = -21 + x - 4 * y := by
  unfold y
  linear_combination (1 / 5 : K) * x_relation

private theorem yy : y * y = 46 - 5 * x := by
  unfold y
  linear_combination ((x - 9) / 25) * x_relation

private theorem factors :
    f.map (algebraMap ℚ K) =
      (X - C x) * (X - C y) * (X - C (1 - x - y)) := by
  let z : K := 1 - x - y
  change f.map (algebraMap ℚ K) = (X - C x) * (X - C y) * (X - C z)
  have hs : x + y + z = 1 := by dsimp [z]; ring
  have hp : x * y + x * z + y * z = -66 := by
    dsimp [z]
    linear_combination -xx - xy - yy
  have ht : x * y * z = 59 := by
    rw [xy]
    dsimp [z]
    linear_combination -xx + 3 * xy + 4 * yy
  calc
    _ = X ^ 3 - C (1 : K) * X ^ 2 + C (-66 : K) * X - C (59 : K) := by
      simp [f, fZ, sub_eq_add_neg, Polynomial.C_ofNat]
    _ = X ^ 3 - C (x + y + z) * X ^ 2 + C (x * y + x * z + y * z) * X -
          C (x * y * z) := by rw [hs, hp, ht]
    _ = _ := by
      simp only [map_add, map_mul]
      ring

private instance : IsGalois ℚ K := by
  haveI : f.IsSplittingField ℚ K := by
    constructor
    · rw [factors]
      exact ((Splits.X_sub_C x).mul (Splits.X_sub_C y)).mul (Splits.X_sub_C _)
    · apply top_unique
      have htop : Algebra.adjoin ℚ ({x} : Set K) = ⊤ := AdjoinRoot.adjoinRoot_eq_top
      refine htop.ge.trans (Algebra.adjoin_mono ?_)
      rw [Set.singleton_subset_iff, Polynomial.mem_rootSet_of_ne irreducible_f.ne_zero]
      exact AdjoinRoot.eval₂_root f
  exact IsGalois.of_separable_splitting_field irreducible_f.separable

private abbrev R := RingOfIntegers K

private theorem y_relation : y ^ 3 - y ^ 2 - 66 * y - 59 = 0 := by
  rw [pow_succ y 2, pow_two, yy]
  linear_combination -5 * xy

private def xi : R := ⟨x, fZ, monic_fZ, by
  simpa [fZ, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using x_relation⟩

private def yi : R := ⟨y, fZ, monic_fZ, by
  simpa [fZ, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using y_relation⟩

private theorem xx_i : xi * xi = 41 + 5 * xi + 5 * yi := by
  apply Subtype.ext
  exact xx

private theorem xy_i : xi * yi = -21 + xi - 4 * yi := by
  apply Subtype.ext
  exact xy

private theorem yy_i : yi * yi = 46 - 5 * xi := by
  apply Subtype.ext
  exact yy

private theorem trace_x : Algebra.trace ℚ K x = 1 := by
  let b := AdjoinRoot.powerBasis irreducible_f.ne_zero
  change Algebra.trace ℚ K b.gen = 1
  have hm : f.Monic := monic_fZ.map _
  have hb : Algebra.trace ℚ K b.gen = -(minpoly ℚ b.gen).nextCoeff :=
    b.trace_gen_eq_nextCoeff_minpoly
  rw [hb]
  change -(minpoly ℚ (AdjoinRoot.root f)).nextCoeff = 1
  have hm' : minpoly ℚ (AdjoinRoot.root f : K) = f * C (f.leadingCoeff⁻¹) :=
    AdjoinRoot.minpoly_root irreducible_f.ne_zero
  rw [hm', hm.leadingCoeff, inv_one, C_1, mul_one,
    Polynomial.nextCoeff_of_natDegree_pos (show 0 < f.natDegree by rw [hdegree]; decide),
    hdegree]
  norm_num [f, fZ, Polynomial.coeff_X, pow_succ, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul]

private theorem trace_y : Algebra.trace ℚ K y = 1 := by
  have hy : f.eval₂ (Algebra.ofId ℚ K) y = 0 := by
    simpa [f, fZ, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow] using y_relation
  let φ : K →ₐ[ℚ] K := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ K) y hy
  let e := AlgEquiv.ofBijective φ φ.bijective
  have h : e x = y := AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ K) y hy
  rw [← h, Algebra.trace_eq_of_algEquiv, trace_x]

private theorem trace_int (a : R) :
    ((Algebra.trace ℤ R a : ℤ) : ℚ) = Algebra.trace ℚ K (algebraMap R K a) :=
  (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) (Rₘ := ℚ) (Sₘ := K) a).symm

private def candidate : Fin 3 → R := ![1, xi, yi]

private theorem candidate_discr : Algebra.discr ℤ candidate = 39601 := by
  have h1 : Algebra.trace ℤ R 1 = 3 := by
    apply (Int.cast_injective (α := ℚ))
    rw [trace_int, map_one, ← (algebraMap ℚ K).map_one, Algebra.trace_algebraMap, Kdim]
    norm_num
  have hx : Algebra.trace ℤ R xi = 1 := by
    apply (Int.cast_injective (α := ℚ))
    rw [trace_int]
    exact trace_x
  have hy : Algebra.trace ℤ R yi = 1 := by
    apply (Int.cast_injective (α := ℚ))
    rw [trace_int]
    exact trace_y
  have ht (r : R) (n : ℕ) : Algebra.trace ℤ R ((n : R) * r) = n * Algebra.trace ℤ R r := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have ht' (n : ℕ) : Algebra.trace ℤ R (n : R) = n * 3 := by
    simpa [h1] using ht 1 n
  have h21 : Algebra.trace ℤ R 21 = 63 := by exact ht' 21
  have h41 : Algebra.trace ℤ R 41 = 123 := by exact ht' 41
  have h46 : Algebra.trace ℤ R 46 = 138 := by exact ht' 46
  have h5x : Algebra.trace ℤ R (5 * xi) = 5 := by simpa [hx] using ht xi 5
  have h5y : Algebra.trace ℤ R (5 * yi) = 5 := by simpa [hy] using ht yi 5
  have h4y : Algebra.trace ℤ R (4 * yi) = 4 := by simpa [hy] using ht yi 4
  have hmatrix : Algebra.traceMatrix ℤ candidate =
      (!![3, 1, 1; 1, 133, -66; 1, -66, 133] : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [candidate, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        xx_i, xy_i, mul_comm yi xi, yy_i, h1, hx, hy, Algebra.trace_algebraMap,
        RingOfIntegers.rank, Kdim, map_sub, map_add, h21, h41, h46, h5x, h5y, h4y]
  rw [Algebra.discr_def, hmatrix, Matrix.det_fin_three]
  decide

private theorem integral_coordinates :
    ∃ b : Module.Basis (Fin 3) ℤ R, (fun i => b i) = candidate ∧ discr K = 39601 := by
  classical
  let e := (Module.finBasis ℤ R).reindex (finCongr ((RingOfIntegers.rank K).trans Kdim))
  let m := e.toMatrix candidate
  have he : m.det ^ 2 * discr K = 39601 := by
    rw [← NumberField.discr_eq_discr K e, ← Algebra.discr_of_matrix_vecMul, e.toMatrix_map_vecMul,
      candidate_discr]
  have hnat := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hnat
  change m.det.natAbs ^ 2 * (discr K).natAbs = 39601 at hnat
  have hd : m.det.natAbs ∣ 199 := by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
    exact ⟨(discr K).natAbs, hnat.symm⟩
  have hunit : IsUnit m.det := by
    rcases (show Nat.Prime 199 by norm_num).eq_one_or_self_of_dvd _ hd with h | h
    · exact Int.isUnit_iff_natAbs_eq.mpr h
    · rw [h] at hnat
      norm_num at hnat
      have habs := NumberField.abs_discr_gt_two (K := K) (by rw [Kdim]; decide)
      rw [Int.abs_eq_natAbs] at habs
      omega
  have hb := (e.is_basis_iff_det (v := candidate)).mpr (by simpa [Module.Basis.det_apply, m])
  refine ⟨Module.Basis.mk hb.1 hb.2.ge, Module.Basis.coe_mk _ _, ?_⟩
  rw [Int.isUnit_iff_natAbs_eq.mp hunit] at hnat
  rcases Int.isUnit_iff.mp hunit with h | h <;> simpa [h] using he

private def bR : Module.Basis (Fin 3) ℤ R := integral_coordinates.choose

private theorem bR_eq : (fun i => bR i) = candidate := integral_coordinates.choose_spec.1

private theorem disc_K : discr K = 39601 := integral_coordinates.choose_spec.2

private def coords (a b c : ℤ) : R := (a : R) + (b : R) * xi + (c : R) * yi

private theorem coords_sum (a b c : ℤ) :
    coords a b c = ∑ i : Fin 3, (![a, b, c] : Fin 3 → ℤ) i • bR i := by
  simp [coords, Fin.sum_univ_three, bR_eq, candidate, zsmul_eq_mul]

private theorem repr_coords (a b c : ℤ) (i : Fin 3) :
    bR.repr (coords a b c) i = (![a, b, c] : Fin 3 → ℤ) i := by
  rw [coords_sum, bR.repr_sum_self]

private theorem coords_repr (r : R) :
    coords (bR.repr r 0) (bR.repr r 1) (bR.repr r 2) = r := by
  apply bR.repr.injective
  ext i
  fin_cases i <;> simp [repr_coords]

private theorem coords_mul (a b c d e g : ℤ) :
    coords a b c * coords d e g =
      coords (a*d + 41*b*e - 21*(b*g+c*e) + 46*c*g)
        (a*e+b*d+5*b*e+(b*g+c*e)-5*c*g) (a*g+c*d+5*b*e-4*(b*g+c*e)) := by
  simp only [coords, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  linear_combination ((b : R) * e) * xx_i +
    ((b : R) * g + (c : R) * e) * xy_i + ((c : R) * g) * yy_i

private theorem coords_one : coords 1 0 0 = 1 := by simp [coords]

private def evalCoords {A : Type*} [CommRing A] (X Y : A)
    (hxx : X*X = 41+5*X+5*Y) (hxy : X*Y = -21+X-4*Y) (hyy : Y*Y = 46-5*X) :
    R →+* A where
  toFun r := (bR.repr r 0 : A) + (bR.repr r 1 : A) * X + (bR.repr r 2 : A) * Y
  map_zero' := by simp
  map_one' := by rw [← coords_one]; simp [repr_coords]
  map_add' a b := by simp only [map_add, Finsupp.add_apply, Int.cast_add]; ring
  map_mul' r s := by
    obtain ⟨a,b,c,rfl⟩ : ∃ a b c, coords a b c = r :=
      ⟨_,_,_,coords_repr r⟩
    obtain ⟨d,e,g,rfl⟩ : ∃ d e g, coords d e g = s :=
      ⟨_,_,_,coords_repr s⟩
    rw [coords_mul]
    simp only [repr_coords, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((b : A)*e)*hxx -
      ((b : A)*g+(c : A)*e)*hxy - ((c : A)*g)*hyy

private theorem eval_coords {A : Type*} [CommRing A] (X Y : A)
    (hxx hxy hyy) (a b c : ℤ) :
    evalCoords X Y hxx hxy hyy (coords a b c) = (a : A) + b*X + c*Y := by
  simp [evalCoords, repr_coords]

private def u0 : Rˣ where
  val := coords 39 (-4) 6
  inv := coords (-121) 16 26
  val_inv := by rw [coords_mul, ← coords_one]; congr 1 <;> norm_num
  inv_val := by rw [mul_comm, coords_mul, ← coords_one]; congr 1 <;> norm_num

private def v0 : Rˣ where
  val := coords (-35) (-10) (-4)
  inv := coords 105 (-10) 16
  val_inv := by rw [coords_mul, ← coords_one]; congr 1 <;> norm_num
  inv_val := by rw [mul_comm, coords_mul, ← coords_one]; congr 1 <;> norm_num

private theorem nrComplex_zero : InfinitePlace.nrComplexPlaces K = 0 := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [Kdim] at h
  by_contra hn
  have hc : InfinitePlace.nrComplexPlaces K = 1 := by omega
  have hs := sign_discr K
  rw [disc_K, hc] at hs
  norm_num at hs

private theorem rank_units : Units.rank K = 2 := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [Kdim, nrComplex_zero] at h
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, nrComplex_zero]
  omega

private theorem gen_units (w : Rˣ) :
    ∃ (t : Rˣ) (i j : ℤ), t ^ 2 = 1 ∧
      w = t * Units.fundSystem K ((finCongr rank_units).symm 0) ^ i *
        Units.fundSystem K ((finCongr rank_units).symm 1) ^ j := by
  obtain ⟨⟨t,e⟩, he, _⟩ := Units.exist_unique_eq_mul_prod K w
  have ht : (t : Rˣ) ^ 2 = 1 := by
    rcases Units.torsion_eq_one_or_neg_one_of_odd_finrank (K := K)
        (by rw [Kdim]; decide) t with h | h <;> rw [h] <;> simp
  refine ⟨t, e ((finCongr rank_units).symm 0), e ((finCongr rank_units).symm 1), ht, ?_⟩
  have he' : (∏ i, Units.fundSystem K i ^ e i) =
      ∏ i : Fin 2, Units.fundSystem K ((finCongr rank_units).symm i) ^
        e ((finCongr rank_units).symm i) := by
    apply Finset.prod_equiv (finCongr rank_units)
    · simp
    · simp
  simpa [he', Fin.prod_univ_two, mul_assoc] using he

private def pIdeal (p : ℕ) : Ideal R := Ideal.span {(p : R)}
private abbrev P : Ideal R := pIdeal 3

private theorem pIdeal_ne_top {p : ℕ} (hp : p.Prime) : pIdeal p ≠ ⊤ := by
  intro h
  have h1 : (1 : R) ∈ pIdeal p := by rw [h]; trivial
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp h1
  have he : bR.repr (1 : R) 0 = 1 := by rw [← coords_one, repr_coords]; rfl
  have hrepr : bR.repr ((p : R) * r) 0 = (p : ℤ) * bR.repr r 0 := by
    rw [← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
  rw [hr, hrepr] at he
  exact hp.not_dvd_one (by exact_mod_cast (show (p : ℤ) ∣ 1 from ⟨_, he.symm⟩))

private theorem over_of_mem {p : ℕ} (hp : p.Prime) {I : Ideal R} (hI : I.IsPrime)
    (hm : (p : R) ∈ I) : I.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) := by
  constructor
  have hmax := (Nat.prime_iff_prime_int.mp hp).isMaximal_span_singleton
  refine hmax.eq_of_le ((hI.comap (algebraMap ℤ R)).ne_top) ?_
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  simpa [Ideal.under, Ideal.mem_comap] using hm

private theorem pIdeal_over {p : ℕ} (hp : p.Prime) (hP : (pIdeal p).IsPrime) :
    (pIdeal p).LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
  over_of_mem hp hP (Ideal.subset_span (Set.mem_singleton _))

private theorem fp_irred {p : ℕ} [Fact p.Prime]
    (hh : ∀ a : ZMod p, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0) :
    Irreducible (fZ.map (Int.castRingHom (ZMod p))) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [monic_fZ.natDegree_map, degree_fZ]
    decide
  · intro a
    simpa [IsRoot, fZ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow] using hh a

private theorem inert_equiv {p : ℕ} [hp : Fact p.Prime] (h5 : p ≠ 5)
    (hh : ∀ a : ZMod p, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0) :
    Nonempty (AdjoinRoot (fZ.map (Int.castRingHom (ZMod p))) ≃+* R ⧸ pIdeal p) := by
  let A := R ⧸ pIdeal p
  let mk : R →+* A := Ideal.Quotient.mk _
  haveI : Nontrivial A := Ideal.Quotient.nontrivial_iff.mpr (pIdeal_ne_top hp.out)
  have hz : (p : A) = 0 := by
    rw [← map_natCast mk p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  letI : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  let φ : ZMod p →+* A := ZMod.castHom (dvd_refl p) A
  let F := fZ.map (Int.castRingHom (ZMod p))
  haveI : Fact (Irreducible F) := ⟨fp_irred hh⟩
  have hx : xi ^ 3 - xi ^ 2 - 66 * xi - 59 = 0 := by
    apply Subtype.ext
    exact x_relation
  have hf : F.eval₂ φ (mk xi) = 0 := by
    have h := congrArg mk hx
    simpa [F, fZ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow, map_sub,
      map_pow, map_mul, map_ofNat] using h
  let ψ := AdjoinRoot.lift φ (mk xi) hf
  have hxi : mk xi ∈ ψ.range :=
    ⟨AdjoinRoot.root F, AdjoinRoot.lift_root hf⟩
  have h5z : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 5 := (CharP.cast_eq_zero_iff (ZMod p) p 5).mp h
    exact (hp.out.ne_one ((Nat.prime_five.eq_one_or_self_of_dvd p hd).resolve_right h5))
  have hyi : mk yi ∈ ψ.range := by
    have hs : mk yi = φ ((5 : ZMod p)⁻¹) * (mk xi * mk xi - 41 - 5 * mk xi) := by
      have h := congrArg mk xx_i
      simp only [map_mul, map_add, map_ofNat] at h
      have hc : φ ((5 : ZMod p)⁻¹) * 5 = 1 := by
        rw [← map_ofNat φ 5, ← map_mul, inv_mul_cancel₀ h5z, map_one]
      rw [h]
      linear_combination -(mk yi) * hc
    rw [hs]
    apply ψ.range.mul_mem ⟨AdjoinRoot.of F ((5 : ZMod p)⁻¹), AdjoinRoot.lift_of hf⟩
    exact ψ.range.sub_mem (ψ.range.sub_mem (ψ.range.mul_mem hxi hxi)
      (natCast_mem ψ.range 41)) (ψ.range.mul_mem (natCast_mem ψ.range 5) hxi)
  refine ⟨RingEquiv.ofBijective ψ ⟨ψ.injective, ?_⟩⟩
  intro z
  obtain ⟨r,rfl⟩ := (Ideal.Quotient.mk_surjective (I := pIdeal p)) z
  change mk r ∈ ψ.range
  rw [← coords_repr r]
  simp only [coords, map_add, map_mul, map_intCast]
  exact ψ.range.add_mem (ψ.range.add_mem (intCast_mem ψ.range _)
    (ψ.range.mul_mem (intCast_mem ψ.range _) hxi))
    (ψ.range.mul_mem (intCast_mem ψ.range _) hyi)

private theorem inert_prime {p : ℕ} [Fact p.Prime] (h5 : p ≠ 5)
    (hh : ∀ a : ZMod p, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0) : (pIdeal p).IsPrime := by
  letI := Fact.mk (fp_irred hh)
  obtain ⟨e⟩ := inert_equiv h5 hh
  haveI : IsDomain (R ⧸ pIdeal p) := Function.Injective.isDomain e.symm e.symm.injective
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

private theorem irreducible_at_three : ∀ a : ZMod 3, a^3-a^2-66*a-59 ≠ 0 := by
  intro a
  fin_cases a <;> decide

private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem prime_P : P.IsPrime := inert_prime (by decide) irreducible_at_three

private theorem liesOver_P : P.LiesOver (Ideal.span ({(3 : ℤ)} : Set ℤ)) :=
  pIdeal_over Nat.prime_three prime_P

private theorem norm_coords (a b c : ℤ) :
    Algebra.norm ℤ (coords a b c) =
      (!![a, 41*b-21*c, -21*b+46*c;
          b, a+5*b+c, b-5*c;
          c, 5*b-4*c, a-4*b] : Matrix (Fin 3) (Fin 3) ℤ).det := by
  rw [Algebra.norm_eq_matrix_det bR]
  congr 1
  have h0 : bR 0 = coords 1 0 0 := by
    rw [show bR 0 = candidate 0 from congrFun bR_eq 0, coords_one]
    rfl
  have h1 : bR 1 = coords 0 1 0 := by
    rw [show bR 1 = candidate 1 from congrFun bR_eq 1]
    simp [candidate, coords]
  have h2 : bR 2 = coords 0 0 1 := by
    rw [show bR 2 = candidate 2 from congrFun bR_eq 2]
    simp [candidate, coords]
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, coords_mul, repr_coords] <;> ring

private theorem principal_norm_prime {p : ℕ} (hp : p.Prime) (r : R)
    (hr : (Algebra.norm ℤ r).natAbs = p) :
    ∃ I ∈ Ideal.primesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) R,
      Submodule.IsPrincipal I := by
  let I : Ideal R := Ideal.span {r}
  have hI : Ideal.absNorm I = p := (Ideal.absNorm_span_singleton r).trans hr
  have hpr : (Ideal.absNorm I).Prime := hI ▸ hp
  refine ⟨I, ⟨Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr hpr), ⟨?_⟩⟩, ⟨r, rfl⟩⟩
  simpa only [hI] using Ideal.span_singleton_absNorm hpr

private theorem principal_inert {p : ℕ} [hp : Fact p.Prime] (h5 : p ≠ 5)
    (hh : ∀ a : ZMod p, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0) :
    ∃ I ∈ Ideal.primesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) R,
      Submodule.IsPrincipal I := by
  have h := inert_prime h5 hh
  exact ⟨pIdeal p, ⟨h, pIdeal_over hp.out h⟩, ⟨(p : R), rfl⟩⟩

private theorem class_primes (p : ℕ) (hp : p.Prime) (h : p ≤ 44) :
    ∃ I ∈ Ideal.primesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) R,
      Submodule.IsPrincipal I := by
  have hp2 := hp.two_le
  have hc : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨
      p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 := by
    interval_cases p <;> norm_num at hp <;> norm_num
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hr : ∀ a : ZMod 2, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 2) (by decide) hr
  · have hr : ∀ a : ZMod 3, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 3) (by decide) hr
  · apply principal_norm_prime hp (coords (-9) 1 0)
    rw [norm_coords, Matrix.det_fin_three]
    decide
  · have hr : ∀ a : ZMod 7, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 7) (by decide) hr
  · apply principal_norm_prime hp (coords (-8) 1 1)
    rw [norm_coords, Matrix.det_fin_three]
    decide
  · have hr : ∀ a : ZMod 13, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 13) (by decide) hr
  · apply principal_norm_prime hp (coords 5 2 1)
    rw [norm_coords, Matrix.det_fin_three]
    decide
  · have hr : ∀ a : ZMod 19, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 19) (by decide) hr
  · have hr : ∀ a : ZMod 23, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 23) (by decide) hr
  · have hr : ∀ a : ZMod 29, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 29) (by decide) hr
  · have hr : ∀ a : ZMod 31, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 31) (by decide) hr
  · have hr : ∀ a : ZMod 37, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 37) (by decide) hr
  · have hr : ∀ a : ZMod 41, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 41) (by decide) hr
  · have hr : ∀ a : ZMod 43, a ^ 3 - a ^ 2 - 66 * a - 59 ≠ 0 := by
      intro a
      fin_cases a <;> decide
    letI := Fact.mk hp
    exact principal_inert (p := 43) (by decide) hr

private theorem class_one : classNumber K = 1 := by
  apply classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
  intro p h hp
  have hr : Real.sqrt (39601 : ℝ) = 199 := by
    rw [show (39601 : ℝ) = (199 : ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Finset.mem_Icc, Kdim, nrComplex_zero, disc_K, pow_zero, one_mul] at h
  norm_num [hr, Nat.factorial] at h
  have h44 : p ≤ 44 := h.2
  obtain ⟨I,hI,hpr⟩ := class_primes p hp h44
  exact ⟨I, hI, Or.inr hpr⟩

private theorem exponent_three {U G H : Type*}
    [CommGroup U] [CommGroup G] [CommGroup H]
    (φ : U →* G) (ψ : U →* H)
    (hφ : ∀ w, φ w ^ 3 = 1) (hψ : ∀ w, ψ w ^ 3 = 1)
    (a b u v : U)
    (hgen : ∀ w : U, ∃ (t : U) (i j : ℤ), t ^ 2 = 1 ∧ w = t * a ^ i * b ^ j)
    (hu : φ u = 1) (hv : φ v = 1)
    (hind : Function.Injective (fun ij : Fin 3 × Fin 3 =>
      ψ u ^ ij.1.val * ψ v ^ ij.2.val)) :
    ∀ w, φ w = 1 := by
  classical
  let F : U →* G × H := φ.prod ψ
  have hF (w : U) : F w ^ 3 = 1 := Prod.ext (hφ w) (hψ w)
  let D (ij : Fin 3 × Fin 3) : G × H := F a ^ ij.1.val * F b ^ ij.2.val
  have cover (w : U) : ∃ ij, F w = D ij := by
    obtain ⟨t, i, j, ht, rfl⟩ := hgen w
    have ht' : F t ^ 2 = 1 := by rw [← map_pow, ht, map_one]
    have ht'' : F t = 1 := by
      simpa [pow_succ, ht'] using hF t
    let m : Fin 3 := ⟨(i % 3).toNat, by omega⟩
    let n : Fin 3 := ⟨(j % 3).toNat, by omega⟩
    refine ⟨(m, n), ?_⟩
    simp only [map_mul, map_zpow, ht'', one_mul, D]
    rw [zpow_eq_zpow_emod' i (hF a), zpow_eq_zpow_emod' j (hF b)]
    have hm : (m.val : ℤ) = i % 3 := by dsimp [m]; omega
    have hn : (n.val : ℤ) = j % 3 := by dsimp [n]; omega
    change F a ^ (i % (3 : ℤ)) * F b ^ (j % (3 : ℤ)) = _
    rw [← hm, ← hn, zpow_natCast, zpow_natCast]
  choose pick hpick using cover
  let S (ij : Fin 3 × Fin 3) : U := u ^ ij.1.val * v ^ ij.2.val
  have hinj : Function.Injective (fun ij => pick (S ij)) := by
    intro i j h
    apply hind
    have he : F (S i) = F (S j) :=
      (hpick (S i)).trans ((congrArg D h).trans (hpick (S j)).symm)
    simpa [S, F, MonoidHom.prod_apply] using
      congrArg Prod.snd he
  intro w
  obtain ⟨ij, hij⟩ := (Finite.injective_iff_surjective.mp hinj) (pick w)
  have h : F w = F (S ij) :=
    (hpick w).trans ((congrArg D hij.symm).trans (hpick (S ij)).symm)
  simpa [S, F, MonoidHom.prod_apply, hu, hv] using
    congrArg Prod.fst h

private instance : Fact (Nat.Prime 61) := ⟨by norm_num⟩

private def res61a : R →+* ZMod 61 := evalCoords 19 45 (by decide) (by decide) (by decide)
private def res61b : R →+* ZMod 61 := evalCoords (-2) 19 (by decide) (by decide) (by decide)

private def ψ0 : Rˣ →* (ZMod 61)ˣ × (ZMod 61)ˣ :=
  (powMonoidHom 20).comp ((Units.map res61a.toMonoidHom).prod (Units.map res61b.toMonoidHom))

private theorem ψ0_cube (w : Rˣ) : ψ0 w ^ 3 = 1 := by
  apply Prod.ext
  · change (Units.map res61a.toMonoidHom w ^ (20 : ℕ)) ^ (3 : ℕ) = 1
    rw [← pow_mul]
    exact ZMod.units_pow_card_sub_one_eq_one 61 (Units.map res61a.toMonoidHom w)
  · change (Units.map res61b.toMonoidHom w ^ (20 : ℕ)) ^ (3 : ℕ) = 1
    rw [← pow_mul]
    exact ZMod.units_pow_card_sub_one_eq_one 61 (Units.map res61b.toMonoidHom w)

private theorem ψ0u_a : ((ψ0 u0).1 : ZMod 61) = 1 := by
  change (res61a (coords 39 (-4) 6)) ^ 20 = 1
  rw [res61a, eval_coords]
  decide

private theorem ψ0u_b : ((ψ0 u0).2 : ZMod 61) = 47 := by
  change (res61b (coords 39 (-4) 6)) ^ 20 = 47
  rw [res61b, eval_coords]
  decide

private theorem ψ0v_a : ((ψ0 v0).1 : ZMod 61) = 47 := by
  change (res61a (coords (-35) (-10) (-4))) ^ 20 = 47
  rw [res61a, eval_coords]
  decide

private theorem ψ0v_b : ((ψ0 v0).2 : ZMod 61) = 13 := by
  change (res61b (coords (-35) (-10) (-4))) ^ 20 = 13
  rw [res61b, eval_coords]
  decide

private theorem distinct_ψ0 :
    Function.Injective (fun ij : Fin 3 × Fin 3 => ψ0 u0 ^ ij.1.val * ψ0 v0 ^ ij.2.val) := by
  intro ⟨i,j⟩ ⟨k,l⟩ h
  let A := (Units.coeHom (ZMod 61)).comp (MonoidHom.fst (ZMod 61)ˣ (ZMod 61)ˣ)
  let B := (Units.coeHom (ZMod 61)).comp (MonoidHom.snd (ZMod 61)ˣ (ZMod 61)ˣ)
  have h1 : (47 : ZMod 61) ^ j.val = 47 ^ l.val := by
    have H := congrArg A h
    simp only [map_mul, map_pow] at H
    change ((ψ0 u0).1 : ZMod 61) ^ i.val * ((ψ0 v0).1 : ZMod 61) ^ j.val =
      ((ψ0 u0).1 : ZMod 61) ^ k.val * ((ψ0 v0).1 : ZMod 61) ^ l.val at H
    simpa only [ψ0u_a, ψ0v_a, one_pow, one_mul] using H
  have h2 : (47 : ZMod 61) ^ i.val * 13 ^ j.val = 47 ^ k.val * 13 ^ l.val := by
    have H := congrArg B h
    simp only [map_mul, map_pow] at H
    change ((ψ0 u0).2 : ZMod 61) ^ i.val * ((ψ0 v0).2 : ZMod 61) ^ j.val =
      ((ψ0 u0).2 : ZMod 61) ^ k.val * ((ψ0 v0).2 : ZMod 61) ^ l.val at H
    simpa only [ψ0u_b, ψ0v_b] using H
  have hj : j = l := by
    fin_cases j <;> fin_cases l <;> first | rfl | exact False.elim ((by decide : _ ≠ _) h1)
  subst l
  have hn : (13 : ZMod 61) ^ j.val ≠ 0 := pow_ne_zero _ (by decide)
  have hi := mul_right_cancel₀ hn h2
  have hik : i = k := by
    fin_cases i <;> fin_cases k <;> first | rfl | exact False.elim ((by decide : _ ≠ _) hi)
  subst k
  rfl

private abbrev A9 := R ⧸ (P ^ 2)

private def mk9 : R →+* A9 := Ideal.Quotient.mk _

private theorem nine_zero : (9 : A9) = 0 := by
  rw [← map_ofNat mk9 9]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change (9 : R) ∈ (Ideal.span {(3 : R)})^2
  rw [show (9 : R) = (3 : R)^2 by norm_num, Ideal.span_singleton_pow]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem coords_mod9 (a b c d e g i j k : ℤ)
    (ha : a = d + 9*i) (hb : b = e + 9*j) (hc : c = g + 9*k) :
    mk9 (coords a b c) = mk9 (coords d e g) := by
  rw [ha, hb, hc]
  simp [coords, Int.cast_add, Int.cast_mul, map_ofNat, nine_zero]

private theorem φ_pow (w : Rˣ) (hw : (w : R) - 1 ∈ P) :
    Units.map mk9.toMonoidHom w ^ 3 = 1 := by
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hw
  have h : (w : R) = 1 + 3*r := by linear_combination hr
  apply Units.ext
  change (mk9 (w : R)) ^ 3 = 1
  rw [h, map_add, map_mul, map_one, map_ofNat]
  linear_combination (mk9 r + 3*(mk9 r)^2 + 3*(mk9 r)^3) * nine_zero

private def φ0 : Rˣ →* A9ˣ := (powMonoidHom 26).comp (Units.map mk9.toMonoidHom)

private theorem pow26_mod_three (w : Rˣ) : ((w ^ 26 : Rˣ) : R) - 1 ∈ P := by
  let F := fZ.map (Int.castRingHom (ZMod 3))
  letI : Fact (Irreducible F) := ⟨fp_irred irreducible_at_three⟩
  have hm : F.Monic := monic_fZ.map _
  let b := (AdjoinRoot.powerBasis hm.ne_zero).basis
  letI : Fintype (AdjoinRoot F) := Fintype.ofEquiv _ b.equivFun.symm.toEquiv
  obtain ⟨e⟩ := inert_equiv (p := 3) (by decide) irreducible_at_three
  have hd : Module.finrank (ZMod 3) (AdjoinRoot F) = 3 :=
    finrank_quotient_span_eq_natDegree.trans ((monic_fZ.natDegree_map _).trans degree_fZ)
  have hc : Fintype.card (AdjoinRoot F) = 27 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := AdjoinRoot F), hd, ZMod.card]
    decide
  let w' := Units.map (e.symm.toRingHom.comp (Ideal.Quotient.mk P)).toMonoidHom w
  have hw := FiniteField.pow_card_sub_one_eq_one (w' : AdjoinRoot F) w'.ne_zero
  rw [hc] at hw
  rw [← Ideal.Quotient.eq]
  rw [map_one]
  apply e.symm.injective
  change (e.symm (Ideal.Quotient.mk P (w : R))) ^ 26 = 1 at hw
  simpa only [Units.val_pow_eq_pow_val, map_pow, map_one] using hw

private theorem φ0u : φ0 u0 = 1 := by
  apply Units.ext
  change (mk9 (coords 39 (-4) 6)) ^ 26 = 1
  have h2 : mk9 (coords 39 (-4) 6) ^ 2 = mk9 (coords 8 8 2) := by
    change mk9 (coords 39 (-4) 6) ^ (1 + 1 : ℕ) = _
    rw [pow_add, pow_one, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 537 (-52) 82 <;> norm_num
  have h4 : mk9 (coords 39 (-4) 6) ^ 4 = mk9 (coords 4 1 8) := by
    change mk9 (coords 39 (-4) 6) ^ (2 + 2 : ℕ) = _
    rw [pow_add, h2, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 244 51 24 <;> norm_num
  have h8 : mk9 (coords 39 (-4) 6) ^ 8 = mk9 (coords 1 6 5) := by
    change mk9 (coords 39 (-4) 6) ^ (4 + 4 : ℕ) = _
    rw [pow_add, h4, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 296 (-33) 0 <;> norm_num
  have h16 : mk9 (coords 39 (-4) 6) ^ 16 = mk9 (coords 8 1 4) := by
    change mk9 (coords 39 (-4) 6) ^ (8 + 8 : ℕ) = _
    rw [pow_add, h8, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 151 14 (-6) <;> norm_num
  have h10 : mk9 (coords 39 (-4) 6) ^ 10 = mk9 (coords 3 1 2) := by
    change mk9 (coords 39 (-4) 6) ^ (2 + 8 : ℕ) = _
    rw [pow_add, h2, h8, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 149 33 8 <;> norm_num
  have h26 : mk9 (coords 39 (-4) 6) ^ 26 = mk9 (coords 1 0 0) := by
    change mk9 (coords 39 (-4) 6) ^ (10 + 16 : ℕ) = _
    rw [pow_add, h10, h16, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 34 (-2) 1 <;> norm_num
  simpa [coords_one] using h26

private theorem φ0v : φ0 v0 = 1 := by
  apply Units.ext
  change (mk9 (coords (-35) (-10) (-4))) ^ 26 = 1
  have h2 : mk9 (coords (-35) (-10) (-4)) ^ 2 = mk9 (coords 7 3 1) := by
    change mk9 (coords (-35) (-10) (-4)) ^ (1 + 1 : ℕ) = _
    rw [pow_add, pow_one, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 486 133 51 <;> norm_num
  have h4 : mk9 (coords (-35) (-10) (-4)) ^ 4 = mk9 (coords 5 7 8) := by
    change mk9 (coords (-35) (-10) (-4)) ^ (2 + 2 : ℕ) = _
    rw [pow_add, h2, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 37 9 3 <;> norm_num
  have h8 : mk9 (coords (-35) (-10) (-4)) ^ 8 = mk9 (coords 7 8 3) := by
    change mk9 (coords (-35) (-10) (-4)) ^ (4 + 4 : ℕ) = _
    rw [pow_add, h4, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 291 11 (-14) <;> norm_num
  have h16 : mk9 (coords (-35) (-10) (-4)) ^ 16 = mk9 (coords 0 3 8) := by
    change mk9 (coords (-35) (-10) (-4)) ^ (8 + 8 : ℕ) = _
    rw [pow_add, h8, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 231 48 18 <;> norm_num
  have h10 : mk9 (coords (-35) (-10) (-4)) ^ 10 = mk9 (coords 4 1 8) := by
    change mk9 (coords (-35) (-10) (-4)) ^ (2 + 8 : ℕ) = _
    rw [pow_add, h2, h8, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 90 22 8 <;> norm_num
  have h26 : mk9 (coords (-35) (-10) (-4)) ^ 26 = mk9 (coords 1 0 0) := by
    change mk9 (coords (-35) (-10) (-4)) ^ (10 + 16 : ℕ) = _
    rw [pow_add, h10, h16, ← map_mul, coords_mul]
    apply coords_mod9 _ _ _ _ _ _ 266 (-29) (-9) <;> norm_num
  simpa [coords_one] using h26

private theorem unit_congruence (w : Rˣ)
    (h : (w : R) - 1 ∈ P) : (w : R) - 1 ∈ P ^ 2 := by
  have hφ (v : Rˣ) : φ0 v ^ 3 = 1 := by
    simpa only [φ0, MonoidHom.comp_apply, powMonoidHom_apply, map_pow] using
      φ_pow (v ^ 26) (pow26_mod_three v)
  have h1 := exponent_three φ0 ψ0 hφ ψ0_cube _ _ u0 v0 gen_units φ0u φ0v distinct_ψ0 w
  let z : A9ˣ := Units.map mk9.toMonoidHom w
  change z ^ (26 : ℕ) = 1 at h1
  have h3 : z ^ (3 : ℕ) = 1 := φ_pow w h
  have he : z = 1 := by
    calc
      z = z ^ (26 : ℕ) * z := by rw [h1, one_mul]
      _ = z ^ (3 * 9 : ℕ) := (pow_succ z 26).symm
      _ = 1 := by rw [pow_mul, h3, one_pow]
  apply Ideal.Quotient.eq.mp
  rw [map_one]
  exact congrArg Units.val he

end MO233292

open MO233292 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233292.main) := by
  intro h
  let e : K ≃ₐ[ℚ] ULift K := ULift.algEquiv.symm
  haveI : NumberField (ULift K) := NumberField.of_ringEquiv K (ULift K) e.toRingEquiv
  haveI : IsGalois ℚ (ULift K) := IsGalois.of_algEquiv e
  let E := RingOfIntegers.mapRingEquiv e.toRingEquiv
  have hd : Module.finrank ℚ (ULift K) = 3 := e.toLinearEquiv.finrank_eq.symm.trans Kdim
  have hc : classNumber (ULift K) = 1 := by
    haveI : IsPrincipalIdealRing (RingOfIntegers K) := classNumber_eq_one_iff.mp class_one
    exact classNumber_eq_one_iff.mpr (IsPrincipalIdealRing.of_surjective E.toRingHom E.surjective)
  have hdisc : ¬ (3 : ℤ) ∣ discr (ULift K) := by
    obtain ⟨_, _, hd'⟩ := integral_coordinates
    rw [← NumberField.discr_eq_discr_of_algEquiv K e, hd']
    decide
  let Q := P.map E.toRingHom
  have hcomap : Q.comap E.toRingHom = P := P.comap_map_of_bijective _ E.bijective
  have hQ : Q.IsPrime := by
    haveI := prime_P
    exact Ideal.map_isPrime_of_surjective E.surjective (by
      intro a ha
      have hz : E a = 0 := ha
      have ha0 : a = 0 := E.injective (hz.trans E.map_zero.symm)
      simpa [ha0])
  have hQover : Q.LiesOver (Ideal.span ({(3 : ℤ)} : Set ℤ)) := by
    constructor
    rw [liesOver_P.over, Ideal.under, ← hcomap, Ideal.comap_comap]
    rfl
  obtain ⟨ε, hε, hnε⟩ := h (ULift K) hd hc 3 (by decide) hdisc Q hQ hQover
  let v := Units.map E.symm.toMonoidHom ε
  have he : E ((v : RingOfIntegers K) - 1) = (ε : RingOfIntegers (ULift K)) - 1 := by
    simp [v]
  have hm : (v : RingOfIntegers K) - 1 ∈ P := by
    rw [← hcomap, Ideal.mem_comap]
    change E ((v : RingOfIntegers K) - 1) ∈ Q
    rw [he]
    exact (Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hε)
  apply hnε
  apply Ideal.dvd_iff_le.mpr
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  rw [← he, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem E.toRingHom (unit_congruence v hm)

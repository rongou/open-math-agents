import OMAStatements.S_mo_131637

open OMA.S_mo_131637
open scoped Matrix

section

private def lineIndex {d : ℕ} (r : Fin (5 * d)) : Fin d :=
  ⟨r.val / 5, by omega⟩

/-- After the initial endpoint, each line contributes four samples p + tq and its right endpoint. -/
private def lineSample {R : Type*} [CommRing R] {d : ℕ}
    (p : Fin (d + 1) → Fin 3 → R) (r : Fin (5 * d)) : Fin 4 → R :=
  let i := lineIndex r
  if r.val % 5 = 4 then lift (p i.succ)
  else fun k => lift (p i.castSucc) k +
    ((r.val % 5 + 1 : ℕ) : R) * lift (p i.succ) k

private def sample {R : Type*} [CommRing R] {d : ℕ} (p : Fin (d + 1) → Fin 3 → R)
    (r : Fin (5 * d + 1)) : Fin 4 → R :=
  if h : r.val = 0 then lift (p 0)
  else lineSample p ⟨r.val - 1, by omega⟩

private theorem map_lift {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Fin 3 → R) (k : Fin 4) :
    f (lift p k) = lift (fun j => f (p j)) k := by
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [lift]
  · simp [lift]

private theorem map_sample {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Fin 12 → Fin 3 → R) (r : Fin 56) (k : Fin 4) :
    f (sample p r k) = sample (fun i j => f (p i j)) r k := by
  by_cases hr : r.val = 0
  · simpa only [sample, dif_pos hr] using map_lift f (p 0) k
  · simp only [sample, dif_neg hr, lineSample]
    split
    · exact map_lift f _ _
    · simp only [map_add, map_mul, map_natCast, map_lift]

/-- Exponent vectors, ordered lexicographically. -/
private def exponentData : Array (Array ℕ) := #[
  #[0, 0, 0, 5],
  #[0, 0, 1, 4],
  #[0, 0, 2, 3],
  #[0, 0, 3, 2],
  #[0, 0, 4, 1],
  #[0, 0, 5, 0],
  #[0, 1, 0, 4],
  #[0, 1, 1, 3],
  #[0, 1, 2, 2],
  #[0, 1, 3, 1],
  #[0, 1, 4, 0],
  #[0, 2, 0, 3],
  #[0, 2, 1, 2],
  #[0, 2, 2, 1],
  #[0, 2, 3, 0],
  #[0, 3, 0, 2],
  #[0, 3, 1, 1],
  #[0, 3, 2, 0],
  #[0, 4, 0, 1],
  #[0, 4, 1, 0],
  #[0, 5, 0, 0],
  #[1, 0, 0, 4],
  #[1, 0, 1, 3],
  #[1, 0, 2, 2],
  #[1, 0, 3, 1],
  #[1, 0, 4, 0],
  #[1, 1, 0, 3],
  #[1, 1, 1, 2],
  #[1, 1, 2, 1],
  #[1, 1, 3, 0],
  #[1, 2, 0, 2],
  #[1, 2, 1, 1],
  #[1, 2, 2, 0],
  #[1, 3, 0, 1],
  #[1, 3, 1, 0],
  #[1, 4, 0, 0],
  #[2, 0, 0, 3],
  #[2, 0, 1, 2],
  #[2, 0, 2, 1],
  #[2, 0, 3, 0],
  #[2, 1, 0, 2],
  #[2, 1, 1, 1],
  #[2, 1, 2, 0],
  #[2, 2, 0, 1],
  #[2, 2, 1, 0],
  #[2, 3, 0, 0],
  #[3, 0, 0, 2],
  #[3, 0, 1, 1],
  #[3, 0, 2, 0],
  #[3, 1, 0, 1],
  #[3, 1, 1, 0],
  #[3, 2, 0, 0],
  #[4, 0, 0, 1],
  #[4, 0, 1, 0],
  #[4, 1, 0, 0],
  #[5, 0, 0, 0]
]

private def exponents (j : Fin 56) (k : Fin 4) : ℕ :=
  (exponentData.getD j.val #[]).getD k.val 0

private def exponentCode (j : Fin 56) : ℕ :=
  ((exponents j 0 * 6 + exponents j 1) * 6 + exponents j 2) * 6 + exponents j 3

set_option maxRecDepth 2000 in
private theorem exponentCode_injective : Function.Injective exponentCode := by
  change ∀ i j : Fin 56, exponentCode i = exponentCode j → i = j
  decide +kernel

private theorem exponents_degree (j : Fin 56) : ∑ k, exponents j k = 5 := by
  have h : ∀ j : Fin 56,
      exponents j 0 + exponents j 1 + exponents j 2 + exponents j 3 = 5 := by decide
  simpa [Fin.sum_univ_four] using h j

private noncomputable def monomialIndex (j : Fin 56) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (exponents j)

private theorem monomialIndex_injective : Function.Injective monomialIndex := by
  intro i j h
  have hv : exponents i = exponents j := Finsupp.equivFunOnFinite.symm.injective h
  apply exponentCode_injective
  simp only [exponentCode, hv]

private theorem monomialIndex_covers (d : Fin 4 →₀ ℕ) (hd : d.degree = 5) :
    ∃ j, monomialIndex j = d := by
  rw [Finsupp.degree_eq_sum] at hd
  let equiv := Sym.equivNatSumOfFintype (Fin 4) 5
  let place : Fin 56 → Sym (Fin 4) 5 :=
    fun j => equiv.symm ⟨exponents j, exponents_degree j⟩
  have hinj : Function.Injective place := by
    intro i j hij
    have he := congrArg Subtype.val (equiv.symm.injective hij)
    exact monomialIndex_injective (congrArg Finsupp.equivFunOnFinite.symm he)
  have hcard : Fintype.card (Sym (Fin 4) 5) = 56 := by
    rw [Sym.card_sym_eq_choose]
    decide
  let index := Fintype.equivFinOfCardEq hcard
  obtain ⟨j, hj⟩ :=
    Finite.surjective_of_injective (index.injective.comp hinj) (index (equiv.symm ⟨d, hd⟩))
  refine ⟨j, Finsupp.ext fun k => ?_⟩
  exact congrFun (congrArg Subtype.val (equiv.symm.injective (index.injective hj))) k

private def monomialValue {R : Type*} [CommRing R] (v : Fin 4 → R) (j : Fin 56) : R :=
  v 0 ^ exponents j 0 * v 1 ^ exponents j 1 *
    v 2 ^ exponents j 2 * v 3 ^ exponents j 3

private theorem monomialValue_eq_prod {R : Type*} [CommRing R] (v : Fin 4 → R) (j : Fin 56) :
    monomialValue v j = ∏ k, v k ^ monomialIndex j k := by
  simp [monomialValue, monomialIndex, Fin.prod_univ_four, mul_assoc]

private def evaluationMatrix {R : Type*} [CommRing R] (p : Fin 12 → Fin 3 → R) :
    Matrix (Fin 56) (Fin 56) R :=
  Matrix.of fun r j => monomialValue (sample p r) j

private theorem map_evaluationMatrix {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Fin 12 → Fin 3 → R) :
    (evaluationMatrix p).map f = evaluationMatrix (fun i j => f (p i j)) := by
  ext r j
  simp only [Matrix.map_apply, evaluationMatrix, Matrix.of_apply, monomialValue,
    map_mul, map_pow, map_sample]

private theorem map_evaluationDet {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Fin 12 → Fin 3 → R) :
    f (evaluationMatrix p).det = (evaluationMatrix (fun i j => f (p i j))).det := by
  rw [RingHom.map_det]
  change ((evaluationMatrix p).map f).det = _
  rw [map_evaluationMatrix]

private theorem evaluation_eq_sum (v : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℂ)
    (hF : F.IsHomogeneous 5) :
    MvPolynomial.eval v F = ∑ j, monomialValue v j * F.coeff (monomialIndex j) := by
  classical
  simp only [MvPolynomial.eval_eq', monomialValue_eq_prod, mul_comm]
  calc
    _ = ∑ d ∈ Finset.univ.image monomialIndex, F.coeff d * ∏ k, v k ^ d k := by
      apply Finset.sum_subset
      · intro d hd
        have hdeg : d.degree = 5 := by
          by_contra hne
          exact (MvPolynomial.mem_support_iff.mp hd) (hF.coeff_eq_zero hne)
        obtain ⟨j, hj⟩ := monomialIndex_covers d hdeg
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
      · intro d _ hd
        simp [MvPolynomial.notMem_support_iff.mp hd]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => monomialIndex_injective h)

/-- These integer endpoints give the full-rank example. -/
private def points : Fin 12 → Fin 3 → ℤ :=
  ![![2, -2, 7], ![7, 5, -5], ![-7, -4, 5], ![8, -3, 2],
    ![3, 4, -9], ![-7, 0, 8], ![-8, 4, -4], ![6, -1, 1],
    ![-5, -7, 9], ![-8, 8, -7], ![-6, 4, -6], ![1, 0, -1]]

private def reduction : Matrix (Fin 56) (Fin 56) (ZMod 17) :=
  evaluationMatrix fun i j => (points i j : ZMod 17)

/-- A proposed left inverse over the residue ring, in row-major order. -/
private def inverseData : Array (Array ℕ) := #[
  #[7, 12, 7, 5, 8, 3, 16, 3, 15, 0, 13, 16, 9, 10, 2, 5, 2, 2, 15, 13, 16, 15, 15, 15, 1, 8, 12, 7, 5, 0, 14, 9, 14, 1, 7, 7, 12, 5, 12, 8, 10, 3, 14, 13, 1, 5, 15, 8, 12, 9, 10, 15, 16, 16, 15, 1],
  #[5, 8, 11, 7, 6, 8, 14, 2, 15, 5, 11, 13, 16, 4, 4, 5, 10, 5, 14, 9, 16, 12, 15, 14, 0, 6, 7, 1, 13, 6, 15, 16, 6, 12, 15, 13, 5, 6, 0, 11, 12, 15, 14, 2, 14, 9, 12, 10, 8, 11, 16, 3, 8, 12, 10, 6],
  #[16, 11, 13, 0, 16, 5, 9, 3, 7, 1, 14, 5, 12, 8, 12, 4, 3, 11, 16, 10, 7, 16, 2, 2, 14, 0, 5, 1, 4, 4, 1, 10, 4, 15, 9, 0, 15, 16, 1, 13, 1, 2, 10, 7, 0, 4, 3, 9, 16, 0, 12, 2, 11, 10, 7, 11],
  #[4, 10, 11, 8, 3, 12, 15, 2, 15, 11, 5, 14, 10, 4, 4, 15, 16, 7, 0, 16, 0, 12, 3, 9, 8, 13, 10, 11, 7, 1, 11, 16, 7, 4, 1, 5, 15, 9, 2, 1, 4, 13, 0, 11, 3, 3, 1, 3, 15, 9, 13, 11, 5, 11, 13, 13],
  #[5, 13, 14, 3, 9, 3, 13, 15, 2, 7, 15, 12, 9, 10, 5, 15, 8, 2, 16, 16, 11, 13, 12, 14, 12, 16, 10, 9, 0, 0, 0, 10, 4, 11, 0, 16, 2, 4, 1, 16, 13, 1, 1, 7, 12, 5, 15, 9, 11, 5, 1, 0, 16, 1, 7, 7],
  #[3, 0, 6, 15, 2, 10, 7, 14, 16, 11, 10, 3, 13, 3, 0, 4, 1, 15, 10, 15, 1, 11, 1, 14, 16, 5, 16, 14, 0, 4, 2, 12, 12, 0, 0, 2, 0, 8, 9, 11, 8, 6, 3, 5, 3, 11, 5, 8, 6, 7, 8, 6, 6, 2, 8, 8],
  #[8, 6, 2, 1, 6, 12, 3, 12, 10, 7, 11, 11, 10, 9, 1, 7, 6, 11, 1, 14, 7, 8, 8, 9, 4, 4, 9, 0, 15, 1, 13, 13, 5, 6, 8, 11, 5, 8, 15, 1, 6, 5, 6, 10, 2, 1, 8, 10, 15, 0, 5, 16, 3, 7, 14, 12],
  #[2, 7, 1, 7, 4, 13, 12, 12, 7, 3, 7, 16, 8, 5, 14, 9, 9, 0, 14, 14, 7, 11, 16, 12, 12, 2, 11, 2, 9, 0, 7, 13, 5, 9, 7, 16, 0, 2, 9, 8, 5, 15, 0, 0, 7, 5, 3, 1, 15, 0, 3, 14, 16, 4, 16, 11],
  #[5, 7, 11, 4, 6, 11, 0, 10, 6, 5, 11, 3, 9, 16, 11, 16, 13, 0, 4, 4, 9, 7, 6, 4, 12, 11, 5, 8, 9, 14, 2, 3, 11, 14, 14, 2, 10, 12, 7, 10, 4, 10, 3, 15, 0, 8, 12, 11, 7, 13, 2, 16, 16, 0, 8, 12],
  #[15, 0, 14, 13, 13, 9, 3, 12, 5, 11, 10, 1, 6, 4, 0, 9, 7, 14, 3, 15, 15, 9, 15, 11, 0, 9, 2, 15, 1, 5, 2, 2, 8, 14, 15, 12, 4, 3, 1, 1, 10, 11, 4, 16, 13, 16, 15, 4, 3, 10, 6, 4, 3, 11, 9, 5],
  #[3, 5, 0, 2, 15, 16, 10, 13, 15, 14, 1, 10, 0, 13, 10, 12, 12, 8, 5, 7, 14, 8, 14, 2, 1, 6, 14, 6, 15, 4, 3, 12, 9, 12, 5, 5, 11, 11, 9, 7, 0, 16, 11, 13, 1, 6, 16, 2, 7, 3, 12, 5, 10, 15, 13, 7],
  #[7, 4, 4, 5, 12, 15, 14, 3, 15, 10, 10, 0, 15, 16, 5, 16, 11, 5, 13, 8, 0, 12, 14, 11, 4, 8, 13, 7, 16, 3, 0, 10, 6, 4, 0, 14, 7, 6, 15, 6, 0, 9, 10, 10, 0, 6, 10, 12, 5, 5, 4, 10, 16, 5, 7, 13],
  #[8, 11, 1, 9, 15, 14, 8, 15, 1, 14, 5, 11, 16, 5, 11, 3, 6, 3, 6, 3, 10, 2, 5, 3, 4, 1, 15, 15, 7, 5, 16, 1, 5, 10, 13, 6, 16, 0, 7, 16, 5, 14, 0, 3, 6, 15, 11, 8, 15, 5, 16, 7, 4, 16, 1, 2],
  #[7, 1, 11, 8, 14, 16, 4, 2, 9, 16, 4, 14, 15, 6, 13, 9, 14, 3, 0, 4, 3, 5, 7, 14, 9, 3, 15, 11, 16, 7, 4, 16, 16, 15, 7, 5, 7, 0, 0, 7, 4, 11, 10, 2, 15, 2, 8, 15, 1, 11, 5, 12, 10, 7, 9, 16],
  #[8, 6, 4, 0, 12, 7, 6, 0, 2, 15, 5, 5, 16, 8, 0, 2, 13, 9, 6, 9, 1, 14, 12, 11, 6, 2, 16, 7, 7, 8, 1, 9, 15, 11, 1, 14, 11, 4, 16, 16, 0, 6, 10, 3, 11, 3, 12, 10, 12, 8, 5, 1, 1, 4, 12, 7],
  #[8, 15, 9, 8, 7, 13, 5, 12, 12, 10, 11, 0, 0, 1, 15, 0, 16, 12, 5, 13, 14, 3, 12, 8, 5, 7, 1, 3, 16, 1, 12, 13, 2, 11, 13, 6, 0, 10, 4, 10, 1, 7, 16, 0, 7, 1, 10, 11, 11, 9, 1, 6, 13, 12, 3, 15],
  #[13, 15, 3, 12, 15, 0, 9, 2, 13, 12, 2, 6, 0, 14, 11, 2, 12, 14, 0, 0, 14, 16, 16, 8, 12, 8, 6, 12, 13, 4, 14, 0, 10, 7, 6, 14, 7, 13, 9, 3, 14, 13, 9, 7, 10, 2, 1, 0, 13, 10, 13, 1, 2, 15, 16, 0],
  #[16, 2, 15, 16, 12, 7, 16, 7, 1, 11, 3, 2, 13, 10, 4, 12, 6, 16, 4, 16, 6, 14, 13, 1, 8, 4, 16, 1, 9, 14, 6, 7, 2, 10, 2, 8, 16, 4, 11, 11, 15, 13, 5, 14, 1, 16, 0, 13, 7, 11, 11, 6, 3, 2, 7, 8],
  #[2, 3, 7, 13, 6, 10, 4, 9, 5, 12, 15, 5, 9, 13, 1, 10, 7, 3, 8, 7, 2, 6, 15, 0, 6, 14, 4, 0, 10, 2, 9, 16, 2, 9, 12, 1, 8, 3, 7, 16, 8, 2, 4, 3, 7, 9, 13, 3, 5, 12, 6, 9, 9, 0, 15, 16],
  #[14, 16, 9, 15, 0, 8, 2, 5, 1, 13, 9, 2, 6, 3, 7, 15, 14, 7, 11, 6, 6, 10, 13, 2, 1, 10, 7, 4, 7, 2, 1, 2, 11, 16, 9, 13, 7, 6, 8, 8, 2, 16, 7, 3, 11, 1, 10, 4, 10, 8, 15, 16, 12, 4, 1, 10],
  #[5, 8, 13, 1, 14, 9, 14, 6, 1, 14, 2, 8, 7, 15, 8, 8, 1, 6, 8, 16, 16, 16, 14, 0, 10, 9, 3, 14, 2, 13, 15, 5, 6, 14, 5, 1, 14, 4, 13, 15, 13, 0, 16, 7, 0, 2, 1, 9, 9, 1, 16, 3, 4, 2, 16, 11],
  #[6, 6, 0, 12, 2, 6, 3, 1, 5, 4, 0, 3, 5, 7, 4, 3, 12, 12, 4, 1, 11, 6, 11, 6, 0, 13, 14, 9, 1, 10, 14, 15, 6, 11, 13, 3, 5, 11, 13, 5, 0, 16, 6, 16, 3, 14, 10, 3, 15, 11, 0, 12, 6, 13, 3, 16],
  #[8, 0, 4, 9, 0, 13, 9, 2, 15, 4, 14, 5, 8, 5, 11, 16, 10, 13, 1, 12, 7, 11, 6, 12, 4, 9, 1, 10, 3, 7, 12, 16, 5, 5, 2, 8, 11, 1, 11, 3, 13, 8, 2, 7, 9, 14, 1, 5, 4, 11, 6, 12, 2, 12, 11, 1],
  #[14, 6, 8, 7, 12, 0, 4, 1, 8, 11, 6, 11, 2, 10, 10, 2, 9, 10, 12, 9, 7, 14, 9, 14, 4, 0, 11, 13, 12, 14, 2, 6, 4, 12, 8, 15, 12, 1, 5, 9, 15, 11, 4, 3, 8, 5, 10, 6, 12, 14, 3, 3, 11, 9, 14, 9],
  #[3, 8, 16, 9, 0, 8, 11, 10, 8, 10, 7, 7, 7, 1, 12, 4, 11, 12, 16, 15, 4, 3, 3, 9, 1, 8, 11, 5, 7, 4, 8, 15, 15, 3, 10, 11, 5, 4, 12, 8, 14, 12, 2, 13, 11, 0, 1, 11, 12, 7, 16, 12, 12, 7, 6, 15],
  #[12, 5, 13, 3, 16, 6, 13, 7, 0, 13, 7, 9, 12, 2, 7, 13, 6, 5, 8, 15, 12, 8, 13, 12, 7, 1, 15, 6, 15, 9, 3, 12, 10, 7, 6, 2, 16, 4, 0, 10, 2, 12, 5, 5, 1, 7, 4, 0, 15, 16, 4, 6, 15, 1, 7, 14],
  #[16, 9, 10, 0, 14, 3, 4, 11, 13, 12, 8, 7, 16, 8, 13, 5, 14, 15, 12, 14, 6, 5, 5, 10, 5, 0, 11, 16, 14, 2, 0, 9, 16, 3, 16, 14, 4, 9, 2, 7, 1, 0, 15, 0, 2, 2, 1, 6, 12, 3, 1, 5, 5, 16, 16, 9],
  #[2, 8, 6, 11, 7, 2, 15, 8, 7, 16, 1, 8, 15, 8, 7, 4, 1, 4, 12, 8, 7, 5, 6, 6, 0, 3, 16, 6, 15, 16, 3, 11, 6, 6, 4, 7, 12, 4, 10, 7, 12, 5, 5, 14, 13, 2, 16, 16, 11, 3, 0, 10, 5, 14, 16, 9],
  #[1, 14, 6, 9, 11, 15, 5, 5, 8, 0, 9, 15, 4, 13, 13, 5, 15, 9, 1, 13, 16, 4, 7, 4, 12, 8, 14, 7, 2, 0, 13, 13, 8, 7, 10, 8, 9, 3, 11, 15, 11, 1, 12, 8, 16, 16, 14, 4, 4, 11, 16, 5, 8, 16, 13, 0],
  #[1, 8, 5, 2, 1, 4, 8, 7, 2, 14, 1, 12, 8, 3, 6, 2, 11, 1, 2, 7, 4, 3, 11, 12, 7, 1, 8, 15, 8, 15, 13, 15, 5, 9, 2, 11, 5, 6, 6, 6, 8, 14, 3, 8, 4, 10, 0, 2, 5, 0, 14, 7, 9, 15, 12, 10],
  #[15, 0, 4, 6, 1, 6, 6, 10, 12, 13, 12, 3, 3, 3, 4, 0, 15, 9, 13, 6, 14, 1, 12, 9, 9, 6, 1, 0, 1, 3, 12, 12, 3, 6, 2, 3, 11, 14, 14, 7, 11, 0, 6, 11, 3, 10, 2, 9, 13, 11, 9, 16, 0, 10, 13, 3],
  #[0, 5, 16, 14, 8, 7, 14, 0, 5, 9, 16, 2, 4, 7, 7, 6, 8, 3, 5, 8, 10, 5, 16, 10, 11, 2, 16, 1, 8, 7, 12, 10, 6, 2, 8, 11, 12, 2, 15, 16, 8, 10, 15, 4, 15, 6, 6, 0, 16, 16, 14, 6, 13, 15, 14, 9],
  #[4, 0, 11, 3, 14, 6, 4, 11, 11, 3, 5, 1, 10, 0, 15, 9, 3, 6, 13, 7, 16, 8, 10, 13, 4, 1, 7, 8, 13, 10, 8, 14, 16, 0, 13, 13, 10, 8, 3, 11, 14, 11, 0, 14, 10, 0, 4, 13, 6, 15, 2, 15, 16, 3, 0, 14],
  #[12, 7, 14, 14, 9, 9, 8, 3, 8, 13, 1, 6, 14, 2, 12, 3, 15, 12, 3, 0, 10, 11, 2, 4, 16, 2, 7, 13, 4, 5, 8, 12, 3, 13, 6, 1, 3, 5, 10, 13, 16, 9, 2, 4, 13, 4, 3, 2, 3, 2, 9, 14, 12, 12, 6, 5],
  #[1, 5, 4, 14, 8, 6, 5, 12, 16, 4, 16, 13, 2, 7, 3, 13, 12, 1, 5, 11, 15, 11, 6, 3, 13, 11, 2, 3, 13, 7, 8, 14, 10, 16, 13, 11, 14, 11, 13, 4, 0, 11, 13, 4, 11, 1, 3, 6, 7, 3, 16, 4, 4, 14, 1, 9],
  #[7, 13, 10, 1, 4, 0, 16, 16, 7, 3, 12, 4, 9, 5, 1, 15, 9, 7, 8, 15, 11, 16, 3, 16, 15, 8, 14, 1, 8, 9, 0, 0, 1, 1, 6, 16, 6, 13, 3, 0, 0, 6, 15, 13, 14, 0, 1, 14, 12, 12, 10, 14, 2, 1, 7, 13],
  #[13, 14, 12, 16, 16, 13, 15, 10, 2, 12, 6, 5, 15, 8, 6, 11, 13, 3, 13, 7, 16, 6, 11, 7, 12, 4, 1, 15, 14, 14, 0, 1, 15, 16, 11, 10, 14, 11, 16, 4, 2, 16, 8, 3, 3, 0, 3, 6, 7, 5, 13, 6, 12, 2, 5, 8],
  #[11, 6, 10, 0, 9, 0, 9, 12, 9, 3, 3, 16, 7, 6, 2, 1, 13, 2, 6, 0, 12, 1, 9, 11, 0, 16, 12, 13, 14, 10, 6, 3, 9, 12, 6, 2, 13, 9, 0, 1, 8, 14, 4, 15, 10, 10, 13, 13, 3, 6, 14, 12, 15, 11, 13, 2],
  #[6, 5, 8, 2, 1, 1, 16, 4, 3, 8, 12, 6, 0, 2, 15, 7, 13, 0, 0, 4, 3, 2, 14, 9, 15, 2, 15, 4, 4, 0, 6, 14, 12, 10, 1, 3, 16, 14, 4, 5, 12, 13, 15, 1, 8, 10, 12, 4, 13, 0, 14, 1, 15, 8, 3, 13],
  #[10, 11, 9, 15, 13, 3, 6, 11, 11, 12, 15, 16, 5, 5, 7, 2, 3, 10, 4, 7, 6, 0, 0, 13, 0, 7, 4, 4, 14, 10, 1, 9, 5, 11, 16, 10, 9, 10, 6, 0, 7, 13, 6, 14, 0, 16, 7, 10, 4, 6, 6, 15, 7, 5, 14, 7],
  #[14, 7, 13, 14, 6, 15, 15, 1, 7, 12, 4, 10, 2, 5, 16, 11, 16, 2, 5, 13, 16, 1, 13, 16, 11, 9, 8, 15, 6, 0, 2, 2, 2, 12, 3, 16, 3, 13, 8, 4, 3, 12, 4, 6, 11, 7, 9, 9, 12, 8, 7, 7, 12, 8, 4, 7],
  #[10, 11, 2, 2, 6, 14, 1, 12, 0, 12, 2, 3, 13, 2, 0, 6, 6, 11, 15, 10, 8, 1, 13, 6, 7, 2, 10, 0, 8, 7, 6, 8, 6, 10, 1, 7, 10, 11, 2, 4, 13, 4, 15, 8, 11, 8, 15, 14, 7, 15, 12, 0, 16, 1, 11, 3],
  #[3, 4, 14, 5, 4, 6, 15, 10, 5, 10, 10, 7, 13, 3, 16, 10, 1, 15, 15, 3, 9, 15, 0, 6, 13, 14, 15, 6, 7, 3, 12, 5, 6, 14, 3, 9, 12, 8, 1, 1, 10, 8, 9, 10, 14, 12, 10, 13, 15, 0, 5, 2, 1, 16, 3, 13],
  #[0, 14, 1, 9, 15, 0, 11, 2, 16, 14, 0, 7, 8, 3, 9, 6, 15, 6, 3, 3, 15, 7, 4, 7, 10, 7, 16, 2, 16, 3, 1, 14, 3, 11, 8, 14, 12, 7, 2, 0, 2, 14, 12, 3, 13, 11, 15, 10, 0, 10, 1, 1, 9, 1, 7, 3],
  #[11, 12, 4, 1, 4, 10, 13, 15, 14, 10, 9, 8, 11, 8, 6, 9, 13, 12, 7, 5, 4, 6, 13, 2, 16, 16, 4, 13, 11, 15, 13, 6, 2, 13, 14, 7, 7, 1, 16, 0, 13, 2, 1, 9, 9, 10, 4, 6, 8, 16, 4, 16, 0, 4, 12, 9],
  #[13, 9, 7, 10, 12, 13, 8, 15, 12, 0, 2, 7, 4, 6, 3, 12, 0, 1, 15, 11, 11, 7, 7, 12, 5, 7, 4, 3, 3, 13, 9, 14, 13, 5, 11, 8, 16, 9, 9, 13, 10, 7, 4, 2, 7, 11, 10, 15, 4, 6, 3, 1, 5, 5, 16, 2],
  #[7, 10, 7, 12, 14, 4, 14, 1, 0, 9, 0, 5, 11, 5, 12, 6, 2, 8, 6, 3, 13, 4, 10, 5, 7, 6, 6, 10, 3, 16, 9, 13, 13, 14, 3, 6, 1, 13, 16, 5, 1, 8, 12, 15, 3, 11, 10, 9, 3, 11, 2, 9, 10, 16, 9, 2],
  #[15, 15, 16, 4, 13, 3, 10, 15, 12, 12, 6, 1, 7, 13, 0, 3, 15, 9, 15, 9, 15, 2, 13, 1, 2, 16, 15, 2, 8, 6, 6, 8, 2, 11, 16, 12, 13, 2, 12, 4, 4, 16, 13, 12, 11, 1, 4, 10, 1, 14, 9, 6, 16, 0, 13, 15],
  #[7, 16, 11, 4, 15, 9, 2, 3, 11, 2, 11, 10, 1, 4, 14, 5, 14, 5, 13, 15, 15, 9, 4, 2, 8, 15, 3, 11, 4, 5, 13, 11, 5, 12, 7, 9, 2, 12, 13, 1, 5, 2, 7, 3, 4, 1, 5, 11, 3, 9, 3, 14, 5, 12, 16, 12],
  #[6, 2, 3, 7, 15, 1, 15, 9, 0, 12, 15, 5, 5, 1, 2, 13, 6, 2, 7, 7, 13, 13, 14, 5, 3, 11, 15, 1, 13, 1, 0, 13, 3, 4, 11, 9, 13, 2, 1, 11, 8, 15, 2, 9, 12, 16, 16, 3, 16, 1, 11, 11, 11, 13, 13, 0],
  #[14, 6, 2, 5, 10, 1, 0, 16, 2, 16, 13, 7, 3, 16, 7, 4, 1, 8, 2, 12, 16, 6, 5, 0, 13, 10, 8, 2, 2, 16, 14, 7, 9, 11, 2, 15, 16, 3, 6, 6, 8, 13, 14, 15, 12, 1, 11, 12, 3, 15, 3, 6, 2, 16, 10, 0],
  #[0, 16, 4, 4, 9, 8, 7, 2, 8, 4, 4, 15, 14, 16, 15, 8, 10, 9, 13, 11, 9, 6, 8, 6, 12, 7, 15, 0, 10, 7, 8, 9, 11, 0, 8, 6, 15, 2, 0, 16, 6, 5, 16, 0, 14, 12, 13, 10, 16, 6, 4, 10, 6, 12, 15, 9],
  #[1, 1, 12, 15, 6, 10, 15, 5, 16, 6, 3, 8, 15, 13, 15, 3, 3, 10, 4, 0, 4, 10, 6, 5, 6, 1, 12, 2, 12, 2, 15, 11, 6, 15, 7, 5, 14, 6, 6, 15, 0, 9, 16, 4, 7, 9, 7, 12, 11, 8, 1, 8, 9, 12, 12, 10],
  #[8, 9, 15, 16, 2, 4, 8, 1, 5, 16, 12, 2, 7, 11, 16, 12, 4, 13, 8, 2, 2, 16, 14, 10, 13, 9, 15, 4, 11, 2, 6, 14, 4, 5, 1, 5, 0, 9, 12, 7, 11, 9, 8, 14, 11, 13, 7, 8, 10, 6, 2, 8, 9, 11, 12, 13],
  #[0, 0, 7, 9, 9, 12, 13, 8, 4, 15, 1, 5, 12, 12, 2, 3, 9, 3, 16, 5, 4, 1, 8, 14, 4, 8, 6, 13, 11, 11, 0, 11, 13, 15, 0, 2, 3, 13, 7, 5, 4, 9, 16, 5, 15, 2, 6, 1, 13, 9, 2, 13, 16, 13, 1, 13],
  #[15, 10, 11, 6, 0, 0, 15, 5, 12, 0, 12, 5, 12, 7, 1, 16, 7, 12, 1, 2, 7, 16, 14, 14, 15, 5, 10, 12, 11, 16, 4, 5, 10, 15, 6, 14, 8, 12, 3, 16, 9, 2, 0, 15, 13, 8, 3, 13, 16, 5, 14, 6, 5, 12, 12, 14]
]

private def leftInverse : Matrix (Fin 56) (Fin 56) (ZMod 17) :=
  Matrix.of fun i j => (((inverseData.getD i.val #[]).getD j.val 0 : ℕ) : ZMod 17)

private def productEntry (i j : Fin 56) : ZMod 17 :=
  (List.ofFn fun k : Fin 56 => leftInverse i k * reduction k j).sum

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private theorem inverse_certificate :
    ∀ i j : Fin 56, productEntry i j = if i = j then 1 else 0 := by
  -- Check each row separately to limit the kernel's peak memory.
  intro i
  fin_cases i <;> decide +kernel

private theorem reduction_det_ne_zero : reduction.det ≠ 0 := by
  let : Fact (1 < (17 : ℕ)) := ⟨by decide⟩
  apply Matrix.det_ne_zero_of_left_inverse (B := leftInverse)
  ext i j
  simpa only [productEntry, List.sum_ofFn, Matrix.mul_apply, Matrix.one_apply]
    using inverse_certificate i j

private theorem int_det_ne_zero : (evaluationMatrix points).det ≠ 0 := by
  intro h
  have h' := congrArg (Int.castRingHom (ZMod 17)) h
  rw [map_zero, map_evaluationDet] at h'
  exact reduction_det_ne_zero h'

private def complexPoints : Endpoints 11 :=
  fun i j => (points i j : ℂ)

private theorem complex_det_ne_zero : (evaluationMatrix complexPoints).det ≠ 0 := by
  change (evaluationMatrix fun i j => Int.castRingHom ℂ (points i j)).det ≠ 0
  rw [← map_evaluationDet]
  exact Int.cast_ne_zero.mpr int_det_ne_zero

private theorem degree_of_supported (F : MvPolynomial (Fin 4) ℂ)
    (hF : F.IsHomogeneous 5) (e : Fin 4 →₀ ℕ) (he : e ∈ F.support) : ∑ i, e i = 5 := by
  rw [← Finsupp.degree_eq_sum]
  by_contra hne
  exact MvPolynomial.mem_support_iff.mp he (hF.coeff_eq_zero hne)

private theorem eval_scale (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 5)
    (a : ℂ) (v : Fin 4 → ℂ) :
    MvPolynomial.eval (a • v) F = a ^ 5 * MvPolynomial.eval v F := by
  classical
  simp only [MvPolynomial.eval_eq', Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.prod_pow_eq_pow_sum, degree_of_supported F hF e he]
  ring

private noncomputable def affineFactor (a b : ℂ) : Polynomial ℂ :=
  Polynomial.C a + Polynomial.C b * Polynomial.X

private theorem affineFactor_degree (a b : ℂ) : (affineFactor a b).natDegree ≤ 1 := by
  apply Polynomial.natDegree_add_le_of_degree_le
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

private theorem affineFactor_coeff (a b : ℂ) : (affineFactor a b).coeff 1 = b := by
  simp [affineFactor]

private theorem product_top_coeff (s : Finset (Fin 4))
    (q : Fin 4 → Polynomial ℂ) (e : Fin 4 → ℕ)
    (hd : ∀ i, (q i).natDegree ≤ e i) :
    (∏ i ∈ s, q i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (q i).coeff (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (hd i), ih]
    exact (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => hd j)

private noncomputable def restriction (F : MvPolynomial (Fin 4) ℂ) (u v : Fin 4 → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C (fun i => affineFactor (u i) (v i)) F

private theorem restriction_expansion (F : MvPolynomial (Fin 4) ℂ) (u v : Fin 4 → ℂ) :
    restriction F u v = ∑ e ∈ F.support,
      Polynomial.C (F.coeff e) * ∏ i, affineFactor (u i) (v i) ^ e i := by
  exact MvPolynomial.eval₂_eq' _ _ _

private theorem restriction_degree (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 5)
    (u v : Fin 4 → ℂ) : (restriction F u v).natDegree ≤ 5 := by
  rw [restriction_expansion]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  rw [← degree_of_supported F hF e he]
  apply Finset.sum_le_sum
  intro i _
  simpa using Polynomial.natDegree_pow_le_of_le (e i) (affineFactor_degree (u i) (v i))

private theorem restriction_coeff (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 5)
    (u v : Fin 4 → ℂ) : (restriction F u v).coeff 5 = MvPolynomial.eval v F := by
  rw [restriction_expansion, MvPolynomial.eval_eq', Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e he
  rw [Polynomial.coeff_C_mul]
  congr 1
  rw [← degree_of_supported F hF e he]
  rw [product_top_coeff]
  · apply Finset.prod_congr rfl
    intro i _
    simpa [affineFactor_coeff] using
      Polynomial.coeff_pow_of_natDegree_le (affineFactor_degree (u i) (v i)) (m := e i)
  · intro i
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (affineFactor_degree (u i) (v i))

private theorem eval_restriction (F : MvPolynomial (Fin 4) ℂ) (u v : Fin 4 → ℂ) (a : ℂ) :
    (restriction F u v).eval a = MvPolynomial.eval (fun i => u i + a * v i) F := by
  rw [restriction_expansion, MvPolynomial.eval_eq']
  simp [Polynomial.eval_finsetSum, Polynomial.eval_prod, affineFactor, mul_comm a]

/-- The value at the right endpoint is the top coefficient of the affine restriction.
The left endpoint and the four other samples then force that restriction to vanish. -/
private theorem line_interpolation (F : MvPolynomial (Fin 4) ℂ) (hF : F.IsHomogeneous 5)
    (u v : Fin 4 → ℂ) (hv : MvPolynomial.eval v F = 0)
    (h : ∀ r : Fin 5, MvPolynomial.eval (fun i => u i + (r.val : ℂ) * v i) F = 0)
    (s t : ℂ) : MvPolynomial.eval (s • u + t • v) F = 0 := by
  have hz : restriction F u v = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun r : Fin 5 => (r.val : ℂ)) (Nat.cast_injective.comp Fin.val_injective)
    · intro r
      rw [eval_restriction]
      exact h r
    · rw [Fintype.card_fin]
      have hd := restriction_degree F hF u v
      have hc : (restriction F u v).coeff 5 = 0 := (restriction_coeff F hF u v).trans hv
      by_contra hn
      have he : (restriction F u v).natDegree = 5 := by omega
      rw [← he, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at hc
      exact hn (by simp [hc])
  by_cases hs : s = 0
  · rw [hs, zero_smul, zero_add, eval_scale _ hF, hv, mul_zero]
  · have heq : s • u + t • v = s • (fun i => u i + (t / s) * v i) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [heq, eval_scale _ hF, ← eval_restriction, hz, Polynomial.eval_zero, mul_zero]

private def lineRow {d : ℕ} (i : Fin d) (a : Fin 5) : Fin (5 * d + 1) :=
  ⟨5 * i.val + a.val + 1, by omega⟩

private theorem sample_lineRow {d : ℕ} (p : Endpoints d) (i : Fin d) (a : Fin 5) :
    sample p (lineRow i a) =
      if a.val = 4 then lift (p i.succ)
      else fun k => lift (p i.castSucc) k + ((a.val + 1 : ℕ) : ℂ) * lift (p i.succ) k := by
  have hh : 5 * i.val + a.val + 1 ≠ 0 := by omega
  simp only [sample, lineRow, dif_neg hh, lineSample, Nat.add_sub_cancel]
  have hi : (5 * i.val + a.val) / 5 = i.val := by omega
  have ha : (5 * i.val + a.val) % 5 = a.val := by omega
  have hidx : lineIndex (⟨5 * i.val + a.val, by omega⟩ : Fin (5 * d)) = i :=
    Fin.ext hi
  simp only [hidx, ha]

private theorem vanishes_at_sample {d : ℕ} (hd : 0 < d) (p : Endpoints d)
    (F : MvPolynomial (Fin 4) ℂ) (h : VanishesOnChain p F) (r : Fin (5 * d + 1)) :
    MvPolynomial.eval (sample p r) F = 0 := by
  by_cases hr : r.val = 0
  · simpa [sample, hr] using h ⟨0, hd⟩ 1 0
  · simp only [sample, dif_neg hr, lineSample]
    split
    · simpa using h (lineIndex ⟨r.val - 1, by omega⟩) 0 1
    · let i : Fin d := lineIndex ⟨r.val - 1, by omega⟩
      let t : ℂ := ((r.val - 1) % 5 + 1 : ℕ)
      have hv : (fun k => lift (p i.castSucc) k + t * lift (p i.succ) k) =
          (1 : ℂ) • lift (p i.castSucc) + t • lift (p i.succ) := by
        funext k
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change MvPolynomial.eval (fun k => lift (p i.castSucc) k + t * lift (p i.succ) k) F = 0
      rw [hv]
      exact h i 1 t

private theorem eval_endpoint_of_samples {d : ℕ} (p : Endpoints d)
    (F : MvPolynomial (Fin 4) ℂ)
    (h : ∀ r : Fin (5 * d + 1), MvPolynomial.eval (sample p r) F = 0) (j : Fin (d + 1)) :
    MvPolynomial.eval (lift (p j)) F = 0 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa [sample] using h 0
  · simpa [sample_lineRow] using h (lineRow i 4)

private theorem vanishes_of_samples {d : ℕ} (p : Endpoints d) (F : MvPolynomial (Fin 4) ℂ)
    (hF : F.IsHomogeneous 5)
    (h : ∀ r : Fin (5 * d + 1), MvPolynomial.eval (sample p r) F = 0) :
    VanishesOnChain p F := by
  intro i s t
  apply line_interpolation F hF _ _ (eval_endpoint_of_samples p F h i.succ) _ s t
  intro a
  refine Fin.cases ?_ (fun b => ?_) a
  · simpa using eval_endpoint_of_samples p F h i.castSucc
  · have hh : b.val ≠ 4 := Nat.ne_of_lt b.isLt
    simpa [sample_lineRow, hh, Fin.val_succ] using h (lineRow i b.castSucc)

private noncomputable def coefficientMap : Quintics →ₗ[ℂ] (Fin 56 → ℂ) :=
  LinearMap.pi fun j => (MvPolynomial.lcoeff ℂ (monomialIndex j)).comp Quintics.subtype

private theorem coefficientMap_apply (F : Quintics) (j : Fin 56) :
    coefficientMap F j = (F : MvPolynomial (Fin 4) ℂ).coeff (monomialIndex j) :=
  rfl

private theorem coefficientMap_injective : Function.Injective coefficientMap := by
  intro F G h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro e
  by_cases he : e.degree = 5
  · obtain ⟨j, rfl⟩ := monomialIndex_covers e he
    exact congrFun h j
  · have hF : (F : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 := F.property
    have hG : (G : MvPolynomial (Fin 4) ℂ).IsHomogeneous 5 := G.property
    rw [hF.coeff_eq_zero he, hG.coeff_eq_zero he]

private theorem monomialIndex_degree (j : Fin 56) : (monomialIndex j).degree = 5 := by
  rw [Finsupp.degree_eq_sum]
  exact exponents_degree j

private theorem coefficientMap_surjective : Function.Surjective coefficientMap := by
  classical
  intro c
  let F := ∑ j : Fin 56, MvPolynomial.monomial (monomialIndex j) (c j)
  have hF : F ∈ Quintics := by
    apply Submodule.sum_mem
    intro j _
    exact MvPolynomial.isHomogeneous_monomial (c j) (monomialIndex_degree j)
  refine ⟨⟨F, hF⟩, ?_⟩
  funext j
  simp [coefficientMap_apply, F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    monomialIndex_injective.eq_iff]

private noncomputable def sampleMap {d : ℕ} (p : Endpoints d) :
    Quintics →ₗ[ℂ] (Fin (5 * d + 1) → ℂ) :=
  LinearMap.pi fun r => (MvPolynomial.aeval (sample p r)).toLinearMap.comp Quintics.subtype

private theorem sampleMap_apply {d : ℕ} (p : Endpoints d) (F : Quintics)
    (r : Fin (5 * d + 1)) : sampleMap p F r = MvPolynomial.eval (sample p r) F :=
  rfl

private theorem containing_eq_ker {d : ℕ} (hd : 0 < d) (p : Endpoints d) :
    ContainingQuintics p = LinearMap.ker (sampleMap p) := by
  ext F
  simp only [ContainingQuintics, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Submodule.subtype_apply, MvPolynomial.aeval_eq_eval]
  change (VanishesOnChain p F) ↔ sampleMap p F = 0
  constructor
  · intro h
    funext r
    exact vanishes_at_sample hd p F h r
  · intro h
    exact vanishes_of_samples p F F.property (congrFun h)

private theorem sampleMap_mulVec (p : Endpoints 11) (F : Quintics) :
    sampleMap p F = (evaluationMatrix p) *ᵥ (coefficientMap F) := by
  funext r
  exact evaluation_eq_sum (sample p r) F F.property

/-- At an invertible evaluation matrix, the full list of samples prescribes a unique quintic. -/
private theorem sampleMap_bijective (p : Endpoints 11) (hp : (evaluationMatrix p).det ≠ 0) :
    Function.Bijective (sampleMap p) := by
  have h : (sampleMap p : Quintics → Fin 56 → ℂ) =
      (evaluationMatrix p).mulVec ∘ coefficientMap :=
    funext (sampleMap_mulVec p)
  rw [h]
  exact ⟨(Matrix.mulVec_injective_of_det_ne_zero hp).comp coefficientMap_injective,
    (Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det (evaluationMatrix p)).mpr (isUnit_iff_ne_zero.mpr hp))).comp
      coefficientMap_surjective⟩

/-- Fill in any endpoints beyond the available prefix with a fixed witness. -/
private def pad {R : Type*} {d : ℕ} (p : Fin (d + 1) → Fin 3 → R)
    (fallback : Fin 12 → Fin 3 → R) (i : Fin 12) : Fin 3 → R :=
  if hi : i.val < d + 1 then p ⟨i.val, hi⟩ else fallback i

private noncomputable def genericDet (d : ℕ) : MvPolynomial (Fin (d + 1) × Fin 3) ℂ :=
  (evaluationMatrix (pad (fun i j => MvPolynomial.X (i, j))
    (fun i j => MvPolynomial.C (complexPoints i j)))).det

private theorem eval_genericDet {d : ℕ} (p : Endpoints d) :
    MvPolynomial.eval (fun ij : Fin (d + 1) × Fin 3 => p ij.1 ij.2) (genericDet d) =
      (evaluationMatrix (pad p complexPoints)).det := by
  rw [genericDet, map_evaluationDet]
  apply congrArg (fun q : Endpoints 11 => (evaluationMatrix q).det)
  funext i j
  by_cases hi : i.val < d + 1
  · simp [pad, hi]
  · simp [pad, hi]

private def witnessPoint (r : ℕ) : Fin 3 → ℤ :=
  if h : r < 12 then points ⟨r, h⟩ else fun _ => (r : ℤ)

private theorem witness_adjacent (r : ℕ) : witnessPoint r 0 ≠ witnessPoint (r + 1) 0 := by
  by_cases h : r < 11
  · have base : ∀ i : Fin 11, points i.castSucc 0 ≠ points i.succ 0 := by decide
    have hleft : r < 12 := by omega
    have hright : r + 1 < 12 := by omega
    simp only [witnessPoint, dif_pos hleft, dif_pos hright]
    exact base ⟨r, h⟩
  · by_cases heq : r = 11
    · subst r
      decide
    · have hleft : ¬ r < 12 := by omega
      have hright : ¬ r + 1 < 12 := by omega
      simp only [witnessPoint, dif_neg hleft, dif_neg hright]
      omega

private def witnessEndpoints (d : ℕ) (i : Fin (d + 1)) (j : Fin 3) : ℂ :=
  (witnessPoint i.val j : ℂ)

private theorem pad_witness (d : ℕ) : pad (witnessEndpoints d) complexPoints = complexPoints := by
  funext i j
  by_cases hi : i.val < d + 1
  · simp [pad, hi, witnessEndpoints, witnessPoint, i.isLt, complexPoints]
  · simp [pad, hi]

/-- Samples inside the common prefix are unchanged by filling in or dropping later endpoints. -/
private theorem sample_pad {d : ℕ} (p : Endpoints d)
    (r : Fin (5 * d + 1)) (r' : Fin 56) (hr : r.val = r'.val) :
    sample p r = sample (pad p complexPoints) r' := by
  have hpoint (i : Fin (d + 1)) (i' : Fin 12) (h : i.val = i'.val) :
      p i = pad p complexPoints i' := by
    have hi : i'.val < d + 1 := h ▸ i.isLt
    rw [pad, dif_pos hi]
    congr 1
    exact Fin.ext h
  by_cases hz : r.val = 0
  · simpa only [sample, dif_pos hz, dif_pos (hr.symm.trans hz)] using
      congrArg lift (hpoint 0 0 rfl)
  · have hz' : r'.val ≠ 0 := by omega
    simp only [sample, dif_neg hz, dif_neg hz', lineSample]
    let i : Fin d := lineIndex ⟨r.val - 1, by omega⟩
    let i' : Fin 11 := lineIndex ⟨r'.val - 1, by omega⟩
    have hi : i.val = i'.val := by simp [i, i', lineIndex, hr]
    have hl := hpoint i.castSucc i'.castSucc (by simpa using hi)
    have ht := hpoint i.succ i'.succ (by simpa using congrArg Nat.succ hi)
    change (if (r.val - 1) % 5 = 4 then lift (p i.succ)
      else fun k => lift (p i.castSucc) k + (((r.val - 1) % 5 + 1 : ℕ) : ℂ) * lift (p i.succ) k) =
      (if (r'.val - 1) % 5 = 4 then lift (pad p complexPoints i'.succ)
      else fun k => lift (pad p complexPoints i'.castSucc) k +
        (((r'.val - 1) % 5 + 1 : ℕ) : ℂ) * lift (pad p complexPoints i'.succ) k)
    rw [hl, ht, hr]

private theorem sampleMap_surj_short {d : ℕ} (hd : d ≤ 11) (p : Endpoints d)
    (hp : (evaluationMatrix (pad p complexPoints)).det ≠ 0) :
    Function.Surjective (sampleMap p) := by
  intro g
  let extend (r : Fin 56) : ℂ := if h : r.val < 5 * d + 1 then g ⟨r.val, h⟩ else 0
  obtain ⟨F, hF⟩ := (sampleMap_bijective _ hp).2 extend
  refine ⟨F, funext fun r => ?_⟩
  let r' : Fin 56 := ⟨r.val, by omega⟩
  have he : sample p r = sample (pad p complexPoints) r' := sample_pad p r r' rfl
  rw [sampleMap_apply, he, ← sampleMap_apply, hF]
  exact dif_pos r.isLt

private theorem sampleMap_inj_long {d : ℕ} (hd : 11 ≤ d) (p : Endpoints d)
    (hp : (evaluationMatrix (pad p complexPoints)).det ≠ 0) :
    Function.Injective (sampleMap p) := by
  intro F G h
  apply (sampleMap_bijective _ hp).1
  funext r'
  let r : Fin (5 * d + 1) := ⟨r'.val, by omega⟩
  have he : sample p r = sample (pad p complexPoints) r' := sample_pad p r r' rfl
  simpa only [sampleMap_apply, he] using congrFun h r

end

theorem OMA.solution : type_of% @OMA.S_mo_131637.main := by
  intro d hd
  refine ⟨genericDet d, ⟨witnessEndpoints d, ?_, ?_⟩, ?_⟩
  · intro i h
    exact witness_adjacent i.val (Int.cast_injective (congrFun h 0))
  · rw [eval_genericDet, pad_witness]
    exact complex_det_ne_zero
  · intro p _ hp
    rw [eval_genericDet] at hp
    rw [containing_eq_ker hd]
    by_cases h : d ≤ 11
    · let : FiniteDimensional ℂ Quintics :=
        FiniteDimensional.of_injective coefficientMap coefficientMap_injective
      have hdim : Module.finrank ℂ Quintics = 56 := by
        rw [(LinearEquiv.ofBijective coefficientMap
          ⟨coefficientMap_injective, coefficientMap_surjective⟩).finrank_eq,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hrank := (sampleMap p).finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr (sampleMap_surj_short h p hp), finrank_top,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hdim] at hrank
      omega
    · rw [LinearMap.ker_eq_bot.mpr (sampleMap_inj_long (by omega) p hp), finrank_bot]
      omega

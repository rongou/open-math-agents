import OMAStatements.S_mo_356010

open Module Polynomial OMA.S_mo_356010
open scoped Matrix BigOperators

namespace OMA.Mo356010

noncomputable section

variable {k : Type*} [Field k] {f : k[X]} {m : ℕ}

private theorem power_apply (hf : f.Monic) (hd : f.natDegree = m + 1)
    (i : Fin (m + 1)) :
    powerCoordinates f hf m hd i = AdjoinRoot.root f ^ (i : ℕ) := by
  simp [powerCoordinates, Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private theorem coeff_mk (hf : f.Monic) (p : k[X]) (d : ℕ) :
    coeffFunctional hf d (AdjoinRoot.mk f p) = (p %ₘ f).coeff d := by
  simp [coeffFunctional, AdjoinRoot.modByMonicHom_mk]

private theorem coeff_root (hf : f.Monic) {n d : ℕ} (h : n < f.natDegree) :
    coeffFunctional hf d (AdjoinRoot.root f ^ n) = if d = n then 1 else 0 := by
  change coeffFunctional hf d ((AdjoinRoot.mk f X) ^ n) = _
  rw [← map_pow, coeff_mk, (modByMonic_eq_self_iff hf).2]
  · simp [coeff_X_pow, eq_comm]
  · rw [degree_X_pow, degree_eq_natDegree hf.ne_zero]
    exact_mod_cast h

private def pairing (hf : f.Monic) (r : AdjoinRoot f) :
    LinearMap.BilinForm k (AdjoinRoot f) where
  toFun x := (coeffFunctional hf m).comp (Algebra.lmul k _ (r * x))
  map_add' x y := by
    ext z
    simp [mul_add]
  map_smul' c x := by
    ext z
    simp

private theorem pairing_apply (hf : f.Monic) (r x y : AdjoinRoot f) :
    pairing (m := m) hf r x y = coeffFunctional hf m (r * x * y) := rfl

private theorem gram_matrix (hf : f.Monic) (r : AdjoinRoot f)
    (v : Basis (Fin (m + 1)) k (AdjoinRoot f)) :
    gram hf r v = (pairing (m := m) hf r).toMatrix₂ v v := by
  ext i j
  simp [gram, pairing_apply, LinearMap.toMatrix₂_apply]

private theorem gram_symm (hf : f.Monic) (r : AdjoinRoot f)
    (v : Basis (Fin (m + 1)) k (AdjoinRoot f)) : (gram hf r v).IsSymm := by
  ext i j
  simp [gram, mul_right_comm]

private theorem gram_mul (hf : f.Monic) (r s : AdjoinRoot f)
    (v : Basis (Fin (m + 1)) k (AdjoinRoot f)) :
    gram hf (r * s) v = gram hf r v * Algebra.leftMulMatrix v s := by
  simp only [gram_matrix]
  have h : pairing (m := m) hf (r * s) =
      (pairing (m := m) hf r).compRight (Algebra.lmul k _ s) := by
    ext x y
    simp [pairing_apply, mul_assoc, mul_left_comm]
  rw [h]
  exact LinearMap.BilinForm.toMatrix_compRight _ _ _

private theorem gram_change (hf : f.Monic) (r : AdjoinRoot f)
    (v w : Basis (Fin (m + 1)) k (AdjoinRoot f)) :
    gram hf r w = (v.toMatrix w).transpose * gram hf r v * v.toMatrix w := by
  simp only [gram_matrix]
  simpa only [LinearMap.compl₁₂_id_id, LinearMap.toMatrix_id_eq_basis_toMatrix] using
    (LinearMap.toMatrix₂_compl₁₂ v v w w (pairing (m := m) hf r)
      LinearMap.id LinearMap.id)

private theorem gram_standard_ne (hf : f.Monic) (hd : f.natDegree = m + 1) :
    (gram hf 1 (powerCoordinates f hf m hd)).det ≠ 0 := by
  let G := gram hf 1 (powerCoordinates f hf m hd)
  let J : Matrix (Fin (m + 1)) (Fin (m + 1)) k := G.submatrix id Fin.rev
  have hJ (i j : Fin (m + 1)) (h : i ≤ j) :
      J i j = if i = j then 1 else 0 := by
    have hij : (i : ℕ) ≤ (j : ℕ) := h
    have hrev : (j.rev : ℕ) = m - (j : ℕ) := by simp [Fin.val_rev]
    have hj : (j : ℕ) ≤ m := by omega
    have hn : (i : ℕ) + (j.rev : ℕ) < f.natDegree := by omega
    simp only [J, G, gram, Matrix.submatrix_apply, id_eq, Matrix.of_apply, one_mul,
      power_apply, ← pow_add, coeff_root hf hn]
    have hh : m = (i : ℕ) + (j.rev : ℕ) ↔ i = j := by
      rw [Fin.ext_iff, hrev]
      omega
    simp only [hh]
  have ht : J.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simpa only [if_neg (ne_of_lt hij)] using hJ i j (le_of_lt hij)
  have he : J.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular J ht]
    simp [hJ]
  intro hg
  have hh : J.det = 0 := by
    change (G.submatrix id Fin.revPerm).det = 0
    rw [Matrix.det_permute']
    simp [G, hg]
  rw [he] at hh
  exact one_ne_zero hh

private theorem mul_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hf : f.Monic) (v : Basis ι k (AdjoinRoot f)) :
    (Algebra.leftMulMatrix v (AdjoinRoot.root f)).charpoly = f := by
  let p := AdjoinRoot.powerBasis' hf
  let _ : Module.Free k (AdjoinRoot f) := Module.Free.of_basis v
  let _ : Module.Finite k (AdjoinRoot f) := Module.Finite.of_basis v
  have he : (Algebra.leftMulMatrix v (AdjoinRoot.root f)).charpoly =
      (Algebra.leftMulMatrix p.basis p.gen).charpoly := by
    change (LinearMap.toMatrix v v (Algebra.lmul k _ (AdjoinRoot.root f))).charpoly =
      (LinearMap.toMatrix p.basis p.basis (Algebra.lmul k _ (AdjoinRoot.root f))).charpoly
    rw [LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
  rw [he, charpoly_leftMulMatrix]
  change minpoly k (AdjoinRoot.root f) = f
  simp [AdjoinRoot.minpoly_root hf.ne_zero, hf.leadingCoeff]

private theorem norm_sub (hf : f.Monic) (x : k) :
    Algebra.norm k (AdjoinRoot.of f x - AdjoinRoot.root f) = f.eval x := by
  let b := (AdjoinRoot.powerBasis' hf).basis
  rw [Algebra.norm_eq_matrix_det b]
  calc
    _ = (Algebra.leftMulMatrix b (AdjoinRoot.root f)).charpoly.eval x := by
      rw [Matrix.eval_charpoly]
      congr 1
      change Algebra.leftMulMatrix b (algebraMap k _ x - AdjoinRoot.root f) = _
      rw [map_sub, AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      rfl
    _ = _ := congrArg (eval x) (mul_charpoly hf b)

private theorem model_det (hf : f.Monic)
    (u : (AdjoinRoot f)ˣ) (v : Basis (Fin (m + 1)) k (AdjoinRoot f)) :
    pencilDeterminant (modelPencil hf u v) =
      C ((gram hf (↑u⁻¹) v).det) * f := by
  let G := gram hf (↑u⁻¹) v
  let R := Algebra.leftMulMatrix v (AdjoinRoot.root f)
  have he : gram hf (AdjoinRoot.root f * ↑u⁻¹) v = G * R := by
    rw [mul_comm, gram_mul]
  change ((X : k[X]) • G.map C - (gram hf (AdjoinRoot.root f * ↑u⁻¹) v).map C).det = _
  rw [he]
  have h : (X : k[X]) • G.map C - (G * R).map C = G.map C * R.charmatrix := by
    have hX : Matrix.scalar (Fin (m + 1)) (X : k[X]) = (X : k[X]) • 1 := by
      ext i j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_ite]
    rw [Matrix.charmatrix, hX]
    change (X : k[X]) • C.mapMatrix G - C.mapMatrix (G * R) =
      C.mapMatrix G * ((X : k[X]) • 1 - C.mapMatrix R)
    rw [map_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [h, Matrix.det_mul, ← Matrix.charpoly, mul_charpoly hf]
  change (C.mapMatrix G).det * f = C G.det * f
  rw [← RingHom.map_det]

private theorem model_normal (hf : f.Monic) (hd : f.natDegree = m + 1)
    (u : (AdjoinRoot f)ˣ) (v : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (h : (powerCoordinates f hf m hd).det v ^ 2 = Algebra.norm k (u : AdjoinRoot f)) :
    (gram hf (↑u⁻¹) v).det = (gram hf 1 (powerCoordinates f hf m hd)).det := by
  rw [← one_mul (↑u⁻¹ : AdjoinRoot f), gram_mul, Matrix.det_mul,
    ← Algebra.norm_eq_matrix_det, gram_change hf 1 (powerCoordinates f hf m hd) v,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Basis.det_apply]
  calc
    _ = (gram hf 1 (powerCoordinates f hf m hd)).det *
        ((powerCoordinates f hf m hd).det v ^ 2 * Algebra.norm k (↑u⁻¹ : AdjoinRoot f)) := by ring
    _ = _ := by
      rw [h, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, mul_one]

private theorem projective (u v : (AdjoinRoot f)ˣ) :
    projectiveClass u = projectiveClass v ↔
      ∃ a : kˣ, ∃ t : (AdjoinRoot f)ˣ, v = scalarUnit f a * t ^ 2 * u := by
  change QuotientGroup.mk' _ u = QuotientGroup.mk' _ v ↔ _
  rw [QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨w, ⟨⟨a,t⟩, rfl⟩, hw⟩
    exact ⟨a,t, by simpa [MonoidHom.mul_apply, mul_comm u _] using hw.symm⟩
  · rintro ⟨a,t,rfl⟩
    exact ⟨_, ⟨(a,t), rfl⟩, mul_comm _ _⟩

private theorem norm_scalar (hf : f.Monic) (hd : f.natDegree = m + 1)
    (a : kˣ) (u : (AdjoinRoot f)ˣ) :
    Algebra.norm k ((scalarUnit f a * u : (AdjoinRoot f)ˣ) : AdjoinRoot f) =
      (a : k) ^ (m + 1) * Algebra.norm k (u : AdjoinRoot f) := by
  let b := powerCoordinates f hf m hd
  let _ : Module.Free k (AdjoinRoot f) := Module.Free.of_basis b
  let _ : Module.Finite k (AdjoinRoot f) := Module.Finite.of_basis b
  change Algebra.norm k (algebraMap k (AdjoinRoot f) (a : k) * u.val) = _
  rw [map_mul, Algebra.norm_algebraMap, Module.finrank_eq_card_basis b, Fintype.card_fin]

private theorem even_scalar (hf : f.Monic) (hd : f.natDegree = m + 1)
    (h : Even (m + 1)) (a : kˣ) (u : (AdjoinRoot f)ˣ) :
    (∃ z : k, Algebra.norm k (u : AdjoinRoot f) = z ^ 2) ↔
    ∃ z : k, Algebra.norm k ((scalarUnit f a * u : (AdjoinRoot f)ˣ) : AdjoinRoot f) = z ^ 2 := by
  obtain ⟨r, hr⟩ := h
  have ha : (a : k) ^ r ≠ 0 := pow_ne_zero _ (Units.ne_zero a)
  rw [norm_scalar hf hd, hr, pow_add, ← pow_two]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(a : k)^r * z, by rw [hz, mul_pow]⟩
  · rintro ⟨z, hz⟩
    refine ⟨z / (a : k)^r, ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero _ ha), mul_comm, hz]

private theorem basis_of_matrix (b : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (S : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (hS : S.det ≠ 0) :
    ∃ w : Basis (Fin (m + 1)) k (AdjoinRoot f), b.toMatrix w = S := by
  let e := S.toLinearEquiv b (Ne.isUnit hS)
  refine ⟨b.map e, ?_⟩
  have h : LinearMap.toMatrix b b e.toLinearMap = S := LinearMap.toMatrix_toLin _ _ _
  rw [← h]
  ext i j
  simp [Basis.toMatrix_apply, LinearMap.toMatrix_apply]

private theorem basis_of_family (b : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (v : Fin (m + 1) → AdjoinRoot f) (h : (b.toMatrix v).det ≠ 0) :
    ∃ w : Basis (Fin (m + 1)) k (AdjoinRoot f), (w : Fin (m + 1) → AdjoinRoot f) = v := by
  obtain ⟨w, hw⟩ := basis_of_matrix b (b.toMatrix v) h
  refine ⟨w, funext fun j => b.repr.injective ?_⟩
  ext i
  exact congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) k => M i j) hw

private theorem det_basis_chain (b v w : Basis (Fin (m + 1)) k (AdjoinRoot f)) :
    b.det w = b.det v * v.det w := by
  simp only [Basis.det_apply, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix]

private theorem matrix_cancel {A B C : Matrix (Fin (m + 1)) (Fin (m + 1)) k}
    (hA : A.det ≠ 0) (h : A * B = A * C) : B = C := by
  simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ (Ne.isUnit hA)] using
    congrArg (fun M => A⁻¹ * M) h

private theorem gram_inj (hf : f.Monic) (hd : f.natDegree = m + 1)
    (b : Basis (Fin (m + 1)) k (AdjoinRoot f)) {r s : AdjoinRoot f}
    (h : gram hf r b = gram hf s b) : r = s := by
  let p := powerCoordinates f hf m hd
  have hp : gram hf r p = gram hf s p := by
    rw [gram_change hf r b p, gram_change hf s b p, h]
  rw [← one_mul r, gram_mul, ← one_mul s, gram_mul] at hp
  have he := matrix_cancel (gram_standard_ne hf hd) hp
  have he' := (LinearMap.toMatrix p p).injective he
  simpa using LinearMap.congr_fun he' (1 : AdjoinRoot f)

private theorem model_unique (hf : f.Monic) (hd : f.natDegree = m + 1)
    (u t : (AdjoinRoot f)ˣ) (v w : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (hn : (gram hf (↑u⁻¹) v).det ≠ 0)
    (h : modelPencil hf u v = modelPencil hf t w) : squareClass u = squareClass t := by
  have hA : gram hf (↑u⁻¹) v = gram hf (↑t⁻¹) w := congrArg Prod.fst h
  have hB : gram hf (AdjoinRoot.root f * ↑u⁻¹) v =
      gram hf (AdjoinRoot.root f * ↑t⁻¹) w := congrArg Prod.snd h
  rw [mul_comm (AdjoinRoot.root f), gram_mul, mul_comm (AdjoinRoot.root f), gram_mul, ← hA] at hB
  have hL := matrix_cancel hn hB
  let e := v.equiv w (Equiv.refl _)
  have he (i : Fin (m + 1)) : e (v i) = w i := by simp [e]
  have hI : LinearMap.toMatrix v w e.toLinearMap = 1 := by
    ext i j
    simp [LinearMap.toMatrix_apply, he, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  let L := Algebra.lmul k (AdjoinRoot f) (AdjoinRoot.root f)
  have hcomm : e.toLinearMap.comp L = L.comp e.toLinearMap := by
    apply (LinearMap.toMatrix v w).injective
    rw [LinearMap.toMatrix_comp v v w, LinearMap.toMatrix_comp v w w, hI, Matrix.one_mul,
      Matrix.mul_one]
    exact hL
  have hθ (z : AdjoinRoot f) :
      e (AdjoinRoot.root f * z) = AdjoinRoot.root f * e z :=
    LinearMap.congr_fun hcomm z
  have hpow (n : ℕ) : e (AdjoinRoot.root f ^ n) = AdjoinRoot.root f ^ n * e 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', hθ, ih, mul_assoc]
  have hmul : e.toLinearMap = Algebra.lmul k (AdjoinRoot f) (e 1) := by
    apply (powerCoordinates f hf m hd).ext
    intro i
    simp [power_apply, hpow, mul_comm]
  have hm (z : AdjoinRoot f) : e z = e 1 * z := LinearMap.congr_fun hmul z
  let a : (AdjoinRoot f)ˣ :=
    ⟨e 1, e.symm 1, by rw [← hm, e.apply_symm_apply],
      by rw [mul_comm, ← hm, e.apply_symm_apply]⟩
  have hW (i : Fin (m + 1)) : w i = (a : AdjoinRoot f) * v i :=
    (he i).symm.trans (hm (v i))
  have hG : gram hf ((↑t⁻¹ : AdjoinRoot f) * (a : AdjoinRoot f) ^ 2) v =
      gram hf (↑u⁻¹) v := by
    rw [hA]
    ext i j
    simp only [gram, Matrix.of_apply, hW]
    congr 1
    ring
  have ha := gram_inj hf hd v hG
  change QuotientGroup.mk' _ u = QuotientGroup.mk' _ t
  rw [QuotientGroup.mk'_eq_mk']
  refine ⟨a ^ 2, ⟨a, rfl⟩, ?_⟩
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  calc
    (u : AdjoinRoot f) * (a : AdjoinRoot f)^2 =
        (t : AdjoinRoot f) * (u : AdjoinRoot f) * ((↑t⁻¹ : AdjoinRoot f) * (a : AdjoinRoot f)^2) := by
      rw [mul_assoc, mul_left_comm (↑t : AdjoinRoot f), ← mul_assoc (↑t : AdjoinRoot f),
        Units.mul_inv, one_mul]
    _ = _ := by rw [ha, mul_assoc, Units.mul_inv, mul_one]

private theorem represents_main (hf : f.Monic) (hd : f.natDegree = m + 1)
    (P : Pencil k m) (u : (AdjoinRoot f)ˣ) (h : Represents hf hd P u) :
    InvariantFiber hf hd P ∧ ∀ c, OrbitRecovers hf hd P c ↔ c = squareClass u := by
  obtain ⟨v, hv, rfl⟩ := h
  have hn := gram_standard_ne hf hd
  have hdet := model_normal hf hd u v hv
  refine ⟨⟨gram_symm _ _ _, gram_symm _ _ _, hn, by rw [model_det, hdet]⟩, ?_⟩
  intro c
  constructor
  · rintro ⟨Q, ⟨S,hS,hA,hB⟩, t, ⟨w, _, rfl⟩, rfl⟩
    have hs : S.det ≠ 0 := by
      intro hz
      simp [hz] at hS
    obtain ⟨b,hb⟩ := basis_of_matrix v S hs
    have hbdet : (powerCoordinates f hf m hd).det b ^ 2 = Algebra.norm k (u : AdjoinRoot f) := by
      rw [det_basis_chain _ v b, Basis.det_apply v, hb, mul_pow, hv, hS, mul_one]
    have hbA : (gram hf (↑u⁻¹) b).det ≠ 0 := by
      rw [model_normal hf hd u b hbdet]
      exact hn
    have he : modelPencil hf u b = modelPencil hf t w := by
      apply Prod.ext
      · change gram hf (↑u⁻¹) b = _
        rw [gram_change hf _ v b, hb]
        exact hA.symm
      · change gram hf (AdjoinRoot.root f * ↑u⁻¹) b = _
        rw [gram_change hf _ v b, hb]
        exact hB.symm
    exact (model_unique hf hd u t b w hbA he).symm
  · rintro rfl
    exact ⟨_, ⟨1, by simp, by simp, by simp⟩, u, ⟨v, hv, rfl⟩, rfl⟩

private theorem scalar_eval {A : Type*} [CommRing A] [Algebra k A]
    (l : A →ₗ[k] k) (p : A[X]) (x : k) :
    (p.sum fun i z => monomial i (l z)).eval x =
      l (p.eval (algebraMap k A x)) := by
  rw [eval_eq_sum (p := p)]
  change (evalRingHom x) (∑ i ∈ p.support, monomial i (l (p.coeff i))) =
    l (∑ i ∈ p.support, p.coeff i * algebraMap k A x ^ i)
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [coe_evalRingHom, eval_monomial, ← map_pow, mul_comm (p.coeff i), ← Algebra.smul_def',
    map_smul, smul_eq_mul, mul_comm]

private theorem specialize_scalar (l : AdjoinRoot f →ₗ[k] k)
    (p : ((AdjoinRoot f)[X])[X]) (x y : k) :
    ((scalarPolynomial l p).eval (C y)).eval x = l (specialize x y p) := by
  rw [scalarPolynomial, specialize, eval_eq_sum (p := p)]
  change (evalRingHom x) ((evalRingHom (C y))
    (∑ i ∈ p.support, monomial i ((p.coeff i).sum fun j v => monomial j (l v)))) =
    l ((evalRingHom (AdjoinRoot.of f x))
      (∑ i ∈ p.support, p.coeff i * C (AdjoinRoot.of f y) ^ i))
  rw [map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [coe_evalRingHom, eval_monomial, eval_mul, eval_pow, eval_C]
  rw [scalar_eval]
  change _ = l ((p.coeff i).eval (algebraMap k (AdjoinRoot f) x) *
    algebraMap k (AdjoinRoot f) y ^ i)
  rw [← map_pow, mul_comm ((p.coeff i).eval _), ← Algebra.smul_def', map_smul,
    smul_eq_mul, mul_comm]

private theorem eval_quotient (f : k[X]) (x : k) :
    ((universalQuotient f).eval₂ (Polynomial.mapRingHom (AdjoinRoot.of f))
      (C (AdjoinRoot.root f))).eval (AdjoinRoot.of f x) =
        AdjoinRoot.mk f (quotientAt f x) := by
  let e := evalRingHom (AdjoinRoot.of f x)
  change e ((universalQuotient f).eval₂ _ _) = _
  rw [hom_eval₂]
  have hc : e.comp (Polynomial.mapRingHom (AdjoinRoot.of f)) =
      (AdjoinRoot.of f).comp (evalRingHom x) := by
    apply RingHom.ext
    intro p
    change (p.map (AdjoinRoot.of f)).eval (AdjoinRoot.of f x) =
      AdjoinRoot.of f (p.eval x)
    rw [eval_map, eval₂_hom]
  rw [hc, ← eval₂_map]
  simp only [e, coe_evalRingHom, eval_C]
  change ((universalQuotient f).map (evalRingHom x)).eval₂ (AdjoinRoot.of f)
    (AdjoinRoot.root f) = _
  rw [universalQuotient, map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map]
  have hh : (evalRingHom x).comp (C : k →+* k[X]) = RingHom.id k := by
    ext i
    exact eval_C
  rw [hh, Polynomial.map_id]
  simp only [Polynomial.map_sub, map_X, map_C, coe_evalRingHom, eval_X]
  exact AdjoinRoot.aeval_eq _

private theorem quotient_relation (f : k[X]) (x : k) :
    (X - C x) * quotientAt f x = f - C (f.eval x) := by
  rw [quotientAt, X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval]

private theorem coeff_shift (hf : f.Monic) (hd : f.natDegree = m + 1)
    (hm : 1 ≤ m) (z : AdjoinRoot f) :
    (coeffFunctional hf (m - 1) - f.coeff m • coeffFunctional hf m) z =
      coeffFunctional hf m (AdjoinRoot.root f * z) := by
  obtain ⟨p, hp, rfl⟩ : ∃ p : k[X], p.degree < f.degree ∧ AdjoinRoot.mk f p = z := by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
    refine ⟨p %ₘ f, degree_modByMonic_lt _ hf, ?_⟩
    have h := congrArg (AdjoinRoot.mk f) (modByMonic_add_div p f)
    simpa [AdjoinRoot.mk_self] using h
  have hc : ∀ n : ℕ, m < n → p.coeff n = 0 := by
    rw [degree_eq_natDegree hf.ne_zero, hd, degree_lt_iff_coeff_zero] at hp
    intro n hn
    exact hp n (by exact_mod_cast (show m + 1 ≤ n by omega))
  let r := p * X - C (p.coeff m) * f
  have hr : r.degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero, hd, degree_lt_iff_coeff_zero]
    intro n hn
    have hn' : m + 1 ≤ n := by exact_mod_cast hn
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [r, coeff_sub, coeff_mul_X, coeff_C_mul]
    by_cases hj : j = m
    · subst j
      change _ - _ * f.coeff (m + 1) = _
      rw [← hd, hf.coeff_natDegree, mul_one, sub_self]
    · have hfj : f.coeff (j + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hc j (by omega), hfj, mul_zero, sub_zero]
  have hmk : AdjoinRoot.mk f r = AdjoinRoot.root f * AdjoinRoot.mk f p := by
    simp [r, AdjoinRoot.mk_self, mul_comm]
  rw [← hmk]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, coeff_mk,
    (modByMonic_eq_self_iff hf).2 hp, (modByMonic_eq_self_iff hf).2 hr, r, coeff_sub,
    coeff_C_mul]
  have he : (p * X).coeff m = p.coeff (m - 1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp
  rw [he, mul_comm (f.coeff m)]

private theorem specialize_table (f : k[X]) (m : ℕ) (x y : k) (i j : Fin (m + 1)) :
    specialize x y (table f m i j) =
      Fin.cases
        (Fin.cases (-AdjoinRoot.mk f (quotientAt f x))
          (fun j' => AdjoinRoot.of f y * (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (j' : ℕ)))
        (fun i' => Fin.cases
          (AdjoinRoot.of f y * (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (i' : ℕ))
          (fun j' => (AdjoinRoot.root f - AdjoinRoot.of f x) ^ ((i' : ℕ) + (j' : ℕ) + 1)))
        i j := by
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [table, specialize, eval_quotient]

private theorem neg_eval_eq (hf : f.Monic) (hd : f.natDegree = m + 1)
    (hm : 1 ≤ m) (x y : k) (u : (AdjoinRoot f)ˣ)
    (v : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (h : ∀ i j, v i * v j = (u : AdjoinRoot f) * -specialize x y (table f m i j)) :
    negPencil (evalPencil (polynomialPencil hf m) x y) = modelPencil hf u v := by
  have hh (i j : Fin (m + 1)) :
      (↑u⁻¹ : AdjoinRoot f) * v i * v j = -specialize x y (table f m i j) := by
    rw [mul_assoc, h, ← mul_assoc, Units.inv_mul, one_mul]
  apply Prod.ext
  · ext i j
    simp [negPencil, evalPencil, polynomialPencil, modelPencil, gram, specialize_scalar, hh]
  · ext i j
    simp only [negPencil, evalPencil, polynomialPencil, modelPencil, gram,
      Matrix.neg_apply, Matrix.map_apply, Matrix.of_apply, specialize_scalar]
    rw [coeff_shift hf hd hm, ← map_neg, ← mul_neg, ← hh i j]
    congr 1
    ring

private theorem neg_model (hf : f.Monic) (u : (AdjoinRoot f)ˣ)
    (v : Basis (Fin (m + 1)) k (AdjoinRoot f)) :
    negPencil (modelPencil hf u v) = modelPencil hf (-u) v := by
  apply Prod.ext <;> ext i j <;>
    simp [negPencil, modelPencil, gram, ← map_neg]

private theorem even_norm_neg (hf : f.Monic) (hd : f.natDegree = m + 1)
    (heven : Even (m + 1)) (u : (AdjoinRoot f)ˣ) :
    Algebra.norm k ((-u : (AdjoinRoot f)ˣ) : AdjoinRoot f) =
      Algebra.norm k (u : AdjoinRoot f) := by
  have h1 : (-u : (AdjoinRoot f)ˣ) = scalarUnit f (-1) * u := by
    ext
    simp [scalarUnit]
  rw [h1, norm_scalar hf hd]
  simp [heven.neg_one_pow]

private theorem repr_coeff (hf : f.Monic) (hd : f.natDegree = m + 1)
    (z : AdjoinRoot f) (i : Fin (m + 1)) :
    (powerCoordinates f hf m hd).repr z i = coeffFunctional hf i z := by
  let b := powerCoordinates f hf m hd
  have hh : b.coord i = coeffFunctional hf i := by
    apply b.ext
    intro j
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    change _ = coeffFunctional hf i (powerCoordinates f hf m hd j)
    rw [power_apply, coeff_root hf (by omega)]
    simp [Fin.ext_iff, eq_comm]
  exact LinearMap.congr_fun hh z

private theorem shifted_basis (hf : f.Monic) (hd : f.natDegree = m + 1) (x : k) :
    ∃ b : Basis (Fin (m + 1)) k (AdjoinRoot f),
      (∀ i, b i = (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (i : ℕ)) ∧
      (powerCoordinates f hf m hd).det b = 1 := by
  let v : Fin (m + 1) → AdjoinRoot f :=
    fun i => (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (i : ℕ)
  let b := powerCoordinates f hf m hd
  have hentry (i j : Fin (m + 1)) (hle : j ≤ i) :
      b.toMatrix v i j = if i = j then 1 else 0 := by
    let p : k[X] := (X - C x) ^ (j : ℕ)
    have hmon : p.Monic := (monic_X_sub_C x).pow _
    have hdg : p.natDegree = (j : ℕ) := by
      simp [p, (monic_X_sub_C x).natDegree_pow]
    have hlt : p.degree < f.degree := by
      rw [degree_eq_natDegree hmon.ne_zero, degree_eq_natDegree hf.ne_zero, hdg, hd]
      exact_mod_cast j.isLt
    have hv : v j = AdjoinRoot.mk f p := by
      simp [p, v, AdjoinRoot.mk_C]
    rw [Basis.toMatrix_apply, repr_coeff hf hd, hv, coeff_mk, (modByMonic_eq_self_iff hf).2 hlt]
    split_ifs with h
    · subst i
      simpa [hdg] using hmon.coeff_natDegree
    · exact coeff_eq_zero_of_natDegree_lt
        (by rw [hdg]; exact lt_of_le_of_ne hle (fun e => h (Fin.ext e.symm)))
  have ht : (b.toMatrix v).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simpa only [if_neg (ne_of_gt h)] using hentry i j (le_of_lt h)
  have he : (b.toMatrix v).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hentry]
  obtain ⟨w, hw⟩ := basis_of_family b v (he.symm ▸ one_ne_zero)
  exact ⟨w, congrFun hw, by rw [Basis.det_apply, hw]; exact he⟩

private theorem replace_first (b : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (z : AdjoinRoot f) (c : k) (hc : b.repr z 0 = c) (hn : c ≠ 0) :
    ∃ v : Basis (Fin (m + 1)) k (AdjoinRoot f),
      v 0 = z ∧ (∀ i : Fin m, v i.succ = b i.succ) ∧ b.det v = c := by
  let w : Fin (m + 1) → AdjoinRoot f := Fin.cases z (fun i => b i.succ)
  have ht : (b.toMatrix w).IsLowerTriangular := by
    intro i j
    change i < j → _
    refine Fin.cases ?_ (fun j h => ?_) j
    · simp
    · simp [w, Basis.toMatrix_apply, ne_of_gt h]
  have he : (b.toMatrix w).det = c := by
    rw [Matrix.det_of_isLowerTriangular _ ht, Fin.prod_univ_succ]
    simp [w, Basis.toMatrix_apply, hc]
  obtain ⟨v,hv⟩ := basis_of_family b w (he.symm ▸ hn)
  refine ⟨v, congrFun hv 0, fun i => congrFun hv i.succ, ?_⟩
  rw [Basis.det_apply, hv, he]

private theorem branch_data (hf : f.Monic) (hs : f.Separable)
    (x : k) (hx : f.eval x = 0) :
    let q := quotientAt f x
    q.Monic ∧ q.eval x = f.derivative.eval x ∧ q.eval x ≠ 0 ∧
      ∃ e : AdjoinRoot f ≃ₐ[k] k × AdjoinRoot q,
        ∀ p : k[X], e (AdjoinRoot.mk f p) = (p.eval x, AdjoinRoot.mk q p) := by
  intro q
  let D : k[X] := X - C x
  have hfq : D * q = f := by simpa [D, q, hx] using quotient_relation f x
  have hq : q.Monic := by
    change q.leadingCoeff = 1
    have hh := hf.leadingCoeff
    rw [← hfq] at hh
    simpa [D, leadingCoeff_mul] using hh
  have hder : q.eval x = f.derivative.eval x := by
    rw [← hfq, derivative_mul]
    simp [D]
  have hne : q.eval x ≠ 0 := by
    rw [hder]
    exact hs.eval₂_derivative_ne_zero (RingHom.id k) (by simpa using hx)
  have hsep : (D * q).Separable := hfq ▸ hs
  have hc : IsCoprime D q := hsep.isCoprime
  let F : AdjoinRoot f →ₐ[k] k :=
    AdjoinRoot.liftAlgHom f (AlgHom.id k k) x (by simpa using hx)
  let G : AdjoinRoot f →ₐ[k] AdjoinRoot q :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId k (AdjoinRoot q)) (AdjoinRoot.root q) (by
      change aeval (AdjoinRoot.root q) f = 0
      rw [AdjoinRoot.aeval_eq, ← hfq, map_mul, AdjoinRoot.mk_self, mul_zero])
  let H : AdjoinRoot f →ₐ[k] k × AdjoinRoot q := F.prod G
  have Hmk (p : k[X]) : H (AdjoinRoot.mk f p) = (p.eval x, AdjoinRoot.mk q p) := by
    apply Prod.ext
    · change F (AdjoinRoot.mk f p) = _
      simp [F, AdjoinRoot.liftAlgHom_mk]
    · change G (AdjoinRoot.mk f p) = _
      exact (AdjoinRoot.liftAlgHom_mk _ _ _ _ _).trans (AdjoinRoot.aeval_eq _)
  have hinj : Function.Injective H := by
    intro z w hz
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
    obtain ⟨r,rfl⟩ := AdjoinRoot.mk_surjective w
    rw [Hmk, Hmk] at hz
    apply AdjoinRoot.mk_eq_mk.mpr
    rw [← hfq]
    apply hc.mul_dvd
    · exact dvd_iff_isRoot.mpr (by
        change (p-r).eval x = 0
        rw [eval_sub]
        exact sub_eq_zero.mpr (congrArg Prod.fst hz))
    · exact AdjoinRoot.mk_eq_mk.mp (congrArg Prod.snd hz)
  have hsurj : Function.Surjective H := by
    rintro ⟨a,b⟩
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective b
    obtain ⟨s,t,ht⟩ := hc
    have h1 : t.eval x * q.eval x = 1 := by
      simpa [D, eval_add, eval_mul, eval_sub] using congrArg (evalRingHom x) ht
    have h2 : AdjoinRoot.mk q s * AdjoinRoot.mk q D = 1 := by
      simpa [AdjoinRoot.mk_self] using congrArg (AdjoinRoot.mk q) ht
    refine ⟨AdjoinRoot.mk f (C a * (t * q) + p * (s * D)), ?_⟩
    rw [Hmk]
    apply Prod.ext
    · simp [D, eval_add, eval_mul, eval_sub, h1]
    · simp [AdjoinRoot.mk_self, h2]
  exact ⟨hq,hder,hne,AlgEquiv.ofBijective H ⟨hinj,hsurj⟩,Hmk⟩

private theorem norm_pair {q : k[X]} (hq : q.Monic) (a : k) (b : AdjoinRoot q) :
    Algebra.norm k (a,b) = a * Algebra.norm k b := by
  let _ : Module.Free k (AdjoinRoot q) := Module.Free.of_basis (AdjoinRoot.powerBasis' hq).basis
  let _ : Module.Finite k (AdjoinRoot q) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hq).basis
  change LinearMap.det (Algebra.lmul k _ (a,b)) = _
  have he : Algebra.lmul k _ (a,b) =
      (Algebra.lmul k k a).prodMap (Algebra.lmul k (AdjoinRoot q) b) := by
    ext z <;> rfl
  rw [he, LinearMap.det_prodMap]
  change Algebra.norm k a * Algebra.norm k b = _
  rw [Algebra.norm_self, MonoidHom.id_apply]

private theorem root_sub_mul_quotient (f : k[X]) (x : k) :
    (AdjoinRoot.of f x - AdjoinRoot.root f) * AdjoinRoot.mk f (quotientAt f x) =
      AdjoinRoot.of f (f.eval x) := by
  have he := congrArg (AdjoinRoot.mk f) (quotient_relation f x)
  simp only [map_mul, map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_self,
    zero_sub] at he
  rw [← neg_sub, neg_mul, he, neg_neg]

private theorem root_sub_unit (f : k[X]) (x : k) (hx : f.eval x ≠ 0) :
    IsUnit (AdjoinRoot.of f x - AdjoinRoot.root f) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨AdjoinRoot.mk f (quotientAt f x) * AdjoinRoot.of f (f.eval x)⁻¹, ?_⟩
  rw [← mul_assoc, root_sub_mul_quotient, ← map_mul, mul_inv_cancel₀ hx, map_one]

private theorem shifted_coord (b : Basis (Fin (m + 1)) k (AdjoinRoot f))
    {α : AdjoinRoot f} (hb : ∀ i, b i = α ^ (i : ℕ))
    (F : AdjoinRoot f →ₐ[k] k) (hα : F α = 0) : b.coord 0 = F.toLinearMap := by
  apply b.ext
  intro i
  rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hb]
  change (if i = 0 then 1 else 0) = F (α ^ (i : ℕ))
  rw [map_pow, hα]
  by_cases hi : i = 0
  · subst i
    simp
  · have hin : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi, zero_pow hin]

private theorem point_rep (hf : f.Monic) (hd : f.natDegree = m + 1) (hm : 1 ≤ m)
    (x y : k) (u : (AdjoinRoot f)ˣ)
    (b : Basis (Fin (m + 1)) k (AdjoinRoot f))
    (hb : ∀ i, b i = (AdjoinRoot.root f - AdjoinRoot.of f x) ^ (i : ℕ))
    (hdet : (powerCoordinates f hf m hd).det b = 1)
    (z : AdjoinRoot f) (c : k) (hc : b.repr z 0 = c) (hn : c ≠ 0)
    (hnorm : Algebra.norm k (u : AdjoinRoot f) = c ^ 2)
    (h0 : z * z = (u : AdjoinRoot f) * AdjoinRoot.mk f (quotientAt f x))
    (h1 : z * (AdjoinRoot.root f - AdjoinRoot.of f x) =
      (u : AdjoinRoot f) * -AdjoinRoot.of f y)
    (h2 : (u : AdjoinRoot f) * -(AdjoinRoot.root f - AdjoinRoot.of f x) =
      (AdjoinRoot.root f - AdjoinRoot.of f x) ^ 2) :
    Represents hf hd (negPencil (evalPencil (polynomialPencil hf m) x y)) u := by
  obtain ⟨v,hv0,hvs,hvdet⟩ := replace_first b z c hc hn
  refine ⟨v, by rw [det_basis_chain _ b v, hdet, one_mul, hvdet, hnorm], ?_⟩
  apply neg_eval_eq hf hd hm
  let α := AdjoinRoot.root f - AdjoinRoot.of f x
  have hvs' (i : Fin m) : v i.succ = α ^ ((i : ℕ) + 1) := (hvs i).trans (hb i.succ)
  change z * α = (u : AdjoinRoot f) * -AdjoinRoot.of f y at h1
  change (u : AdjoinRoot f) * -α = α ^ 2 at h2
  intro i j
  rw [specialize_table]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simpa only [Fin.cases_zero, hv0, neg_neg] using h0
  · change v 0 * v j'.succ = (u : AdjoinRoot f) * -(AdjoinRoot.of f y * α ^ (j' : ℕ))
    rw [hv0, hvs', pow_succ', ← mul_assoc, h1, mul_assoc, neg_mul]
  · change v i'.succ * v 0 = (u : AdjoinRoot f) * -(AdjoinRoot.of f y * α ^ (i' : ℕ))
    rw [mul_comm _ (v 0), hv0, hvs', pow_succ', ← mul_assoc, h1, mul_assoc, neg_mul]
  · change v i'.succ * v j'.succ = (u : AdjoinRoot f) * -α ^ ((i' : ℕ) + (j' : ℕ) + 1)
    rw [hvs', hvs', pow_succ' (n := (i' : ℕ) + (j' : ℕ)), ← neg_mul, ← mul_assoc,
      h2, ← pow_add, ← pow_add]
    congr 1
    omega

private theorem point_data (hf : f.Monic) (hs : f.Separable)
    (hd : f.natDegree = m + 1) (hm : 1 ≤ m) (x y : k) (hy : y ^ 2 = f.eval x) :
    ∃ u : (AdjoinRoot f)ˣ,
      Represents hf hd (negPencil (evalPencil (polynomialPencil hf m) x y)) u ∧
      (y ≠ 0 → (u : AdjoinRoot f) = AdjoinRoot.of f x - AdjoinRoot.root f) ∧
      (y = 0 → ∃ e : AdjoinRoot f ≃ₐ[k] k × AdjoinRoot (quotientAt f x),
        e (AdjoinRoot.root f) = (x, AdjoinRoot.root (quotientAt f x)) ∧
        e u = (f.derivative.eval x,
          AdjoinRoot.of (quotientAt f x) x - AdjoinRoot.root (quotientAt f x))) := by
  obtain ⟨b,hb,hdet⟩ := shifted_basis hf hd x
  let δ := AdjoinRoot.of f x - AdjoinRoot.root f
  let Q := AdjoinRoot.mk f (quotientAt f x)
  let Y := AdjoinRoot.of f y
  let α := AdjoinRoot.root f - AdjoinRoot.of f x
  have hdα : δ = -α := (neg_sub _ _).symm
  have hY : Y * Y = δ * Q := by
    change AdjoinRoot.of f y * AdjoinRoot.of f y =
      (AdjoinRoot.of f x - AdjoinRoot.root f) * AdjoinRoot.mk f (quotientAt f x)
    rw [root_sub_mul_quotient, ← map_mul, ← sq, hy]
  by_cases hy0 : y = 0
  · have hx : f.eval x = 0 := by simpa [hy0] using hy.symm
    obtain ⟨hq,hder,hne,e,he⟩ := branch_data hf hs x hx
    let q := quotientAt f x
    have hθ : e (AdjoinRoot.root f) = (x, AdjoinRoot.root q) := by simpa using he X
    have hC : e (AdjoinRoot.of f x) = (x, AdjoinRoot.of q x) := by
      simpa [AdjoinRoot.mk_C] using he (C x)
    have hQ : e Q = (q.eval x, 0) := by
      have hh := he q
      change e (AdjoinRoot.mk f q) = (q.eval x, AdjoinRoot.mk q q) at hh
      simpa only [AdjoinRoot.mk_self] using hh
    have hE : e (δ + Q) = (q.eval x, AdjoinRoot.of q x - AdjoinRoot.root q) := by
      simp only [δ, map_add, map_sub, hC, hθ, hQ]
      ext <;> simp
    have hu : IsUnit (e (δ + Q)) := by
      rw [hE]
      exact Prod.isUnit_iff.mpr ⟨Ne.isUnit hne, root_sub_unit q x hne⟩
    obtain ⟨u,hu⟩ := (e.symm_apply_apply (δ + Q)) ▸ hu.map e.symm.toMonoidHom
    have hn : Algebra.norm k (u : AdjoinRoot f) = q.eval x ^ 2 := by
      rw [hu, ← Algebra.norm_eq_of_algEquiv e, hE, norm_pair hq, norm_sub hq, sq]
    let F : AdjoinRoot f →ₐ[k] k := (AlgHom.fst k k (AdjoinRoot q)).comp e.toAlgHom
    have hα : F α = 0 := by
      change (e (AdjoinRoot.root f - AdjoinRoot.of f x)).1 = 0
      rw [map_sub, hθ, hC]
      exact sub_self x
    have hc : b.repr Q 0 = q.eval x := by
      have hh := LinearMap.congr_fun (shifted_coord b hb F hα) Q
      exact hh.trans (congrArg Prod.fst hQ)
    have hδQ : δ * Q = 0 := by
      change (AdjoinRoot.of f x - AdjoinRoot.root f) * AdjoinRoot.mk f (quotientAt f x) = 0
      rw [root_sub_mul_quotient, hx, map_zero]
    have hQα : Q * α = 0 := by rw [hdα, neg_mul] at hδQ; simpa [mul_comm] using hδQ
    refine ⟨u, point_rep hf hd hm x y u b hb hdet Q (q.eval x) hc hne hn ?_ ?_ ?_,
      fun h => (h hy0).elim, fun _ => ⟨e, hθ, by simpa [hu, ← hder] using hE⟩⟩
    · rw [hu, add_mul, hδQ, zero_add]
    · rw [hQα, hy0, map_zero, neg_zero, mul_zero]
    · rw [hu, add_mul, hdα, mul_neg Q, hQα, neg_zero, add_zero, neg_mul_neg, sq]
  · have hx : f.eval x ≠ 0 := hy ▸ pow_ne_zero 2 hy0
    obtain ⟨u,hu⟩ := root_sub_unit f x hx
    have huδ : (u : AdjoinRoot f) = δ := hu
    have hn : Algebra.norm k (u : AdjoinRoot f) = y ^ 2 := (congrArg (Algebra.norm k) hu).trans
      ((norm_sub hf x).trans hy.symm)
    have hc : b.repr Y 0 = y := by
      have hb0 : b 0 = 1 := by simp [hb]
      have hY' : Y = y • b 0 := by rw [hb0, Algebra.smul_def, mul_one]; rfl
      rw [hY', map_smul, Basis.repr_self]
      simp
    refine ⟨u, point_rep hf hd hm x y u b hb hdet Y y hc hy0 hn ?_ ?_ ?_,
      fun _ => hu, fun h => (hy0 h).elim⟩
    · exact hY.trans (by rw [huδ])
    · change Y * α = (u : AdjoinRoot f) * -Y
      rw [huδ, hdα, neg_mul_neg, mul_comm]
    · rw [huδ, hdα, neg_mul_neg, sq]

end

end OMA.Mo356010

theorem OMA.solution : type_of% @OMA.S_mo_356010.main := by
  intro k _ _ f hf hs m hd hm
  refine ⟨fun P u h => OMA.Mo356010.represents_main hf hd P u h,
    OMA.Mo356010.projective, OMA.Mo356010.even_scalar hf hd, ?_⟩
  intro x y hy
  let P := evalPencil (polynomialPencil hf m) x y
  obtain ⟨u, hrep, hnon, hbranch⟩ := OMA.Mo356010.point_data hf hs hd (by omega) x y hy
  obtain ⟨hinv, horb⟩ := OMA.Mo356010.represents_main hf hd (negPencil P) u hrep
  refine ⟨u, hinv, (horb _).2 rfl, fun c hc => (horb c).1 hc, hnon, hbranch, ?_⟩
  intro heven
  obtain ⟨v, hv, hP⟩ := hrep
  have hP' : P = modelPencil hf (-u) v := by
    have hh : P = negPencil (negPencil P) := by
      apply Prod.ext <;> simp [negPencil]
    rw [hh, hP, OMA.Mo356010.neg_model]
  have hrep' : Represents hf hd P (-u) :=
    ⟨v, by rw [hv, OMA.Mo356010.even_norm_neg hf hd heven u], hP'⟩
  obtain ⟨hinv', horb'⟩ := OMA.Mo356010.represents_main hf hd P (-u) hrep'
  refine ⟨hinv', -u, (horb' _).2 rfl, fun c hc => (horb' c).1 hc, ?_⟩
  symm
  apply (OMA.Mo356010.projective u (-u)).2
  refine ⟨-1, 1, ?_⟩
  ext
  simp [scalarUnit]

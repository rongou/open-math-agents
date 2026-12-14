import OMAStatements.S_mo_269090

open OMA.S_mo_269090 Matrix
open scoped Matrix BigOperators

namespace OMA
abbrev HSpace := Fin 24 → ℤ
abbrev BMat := Matrix (Fin 24) (Fin 18) ℤ
abbrev LMat := Matrix (Fin 18) (Fin 24) ℤ
abbrev TMat := Matrix (Fin 18) (Fin 18) ℤ
abbrev rmat {m n : Type} (A : Matrix m n ℤ) : Matrix m n ℝ := A.map (Int.castRingHom ℝ)
abbrev rvec {n : Type} (v : n → ℤ) : n → ℝ := fun i => (v i : ℝ)

lemma det_rect_aux {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (B : Matrix n m R) (L : Matrix m n R) :
    (B * L).det = ∑ s : n → m, (∏ j, L (s j) j) * (B.submatrix id s).det := by
  classical
  simp only [det_apply', Matrix.mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro σ _
  simp only [submatrix_apply, id_eq, Finset.prod_mul_distrib]
  ring

lemma det_rect {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (L : Matrix n m R) (B : Matrix m n R) :
    (L * B).det = ∑ s : n → m, (∏ j, L j (s j)) * (B.submatrix s id).det := by
  rw [← det_transpose (L * B), transpose_mul, det_rect_aux]
  congr 1
  funext s
  rw [← det_transpose (B.submatrix s id)]
  rfl

lemma gram_real {n : Type} [Fintype n] [DecidableEq n] (G : AmbientGram)
    (B : Matrix (Fin 24) n ℤ) :
    (columnGramDet G B : ℝ) = ((rmat B).transpose * rmat G * rmat B).det := by
  change Int.castRingHom ℝ ((B.transpose * G * B).det) = _
  rw [RingHom.map_det]
  change (((B.transpose * G * B).map (Int.castRingHom ℝ))).det = _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]

lemma gram_nonzero {n : Type} [Fintype n] [DecidableEq n] (G : AmbientGram)
    (h : IsNiemeierGram G) (B : Matrix (Fin 24) n ℤ) :
    columnGramDet G B ≠ 0 ↔ Function.Injective (rmat B).mulVec := by
  have hH : (rmat G).PosDef := h.1
  constructor
  · intro hp x y hxy
    let Q := (rmat B).transpose * rmat G * rmat B
    have hn : Q.det ≠ 0 := by
      change ((rmat B).transpose * rmat G * rmat B).det ≠ 0
      rw [← gram_real]
      exact_mod_cast hp
    have hu := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hn)
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    simpa only [Q, Function.comp_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc] using
      congrArg ((rmat B).transpose.mulVec ∘ (rmat G).mulVec) hxy
  · intro hb
    have hh := hH.conjTranspose_mul_mul_same hb
    have hr := hh.det_pos.ne'
    rw [conjTranspose_eq_transpose_of_trivial, ← gram_real] at hr
    exact_mod_cast hr

lemma gram_pos {n : Type} [Fintype n] [DecidableEq n] (G : AmbientGram)
    (h : IsNiemeierGram G) (B : Matrix (Fin 24) n ℤ)
    (hb : Function.Injective (rmat B).mulVec) : 0 < columnGramDet G B := by
  rw [← Int.cast_pos (R := ℝ), gram_real]
  have hH : (rmat G).PosDef := h.1
  simpa only [conjTranspose_eq_transpose_of_trivial] using (hH.conjTranspose_mul_mul_same hb).det_pos

lemma gram_prod (G : AmbientGram) (A : BMat) (T : TMat) :
    columnGramDet G (A * T) = columnGramDet G A * T.det ^ 2 := by
  unfold columnGramDet
  rw [show (A * T)ᵀ * G * (A * T) = Tᵀ * (Aᵀ * G * A) * T from by simp only [transpose_mul, Matrix.mul_assoc]]
  rw [det_mul, det_mul, det_transpose]
  ring

lemma gram_basis (G : AmbientGram) (W : Submodule ℤ HSpace)
    (b : Module.Basis (Fin 18) ℤ W) :
    LinearMap.BilinForm.toMatrixAux (fun i => W.subtype (b i)) (Matrix.toBilin' G) =
      let B := Matrix.of (fun a j => (b j : HSpace) a)
      B.transpose * G * B := by
  ext i j
  simp only [LinearMap.BilinForm.toMatrixAux_apply, Matrix.toBilin'_apply, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Submodule.subtype_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

lemma cast_mulVec {m n : Type} [Fintype n] (A : Matrix m n ℤ) (x : n → ℤ) :
    rvec (A *ᵥ x) = rmat A *ᵥ rvec x := by
  ext i
  simp [rvec, rmat, mulVec, dotProduct]

lemma cast_bilin (G : AmbientGram) (x : HSpace) :
    (Matrix.toBilin' G x x : ℝ) = rvec x ⬝ᵥ (rmat G *ᵥ rvec x) := by
  rw [Matrix.toBilin'_apply]
  simp [dotProduct, mulVec, Finset.mul_sum, rvec, rmat]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma mat_cs {n : Type} [Fintype n] {H : Matrix n n ℝ} (hH : H.PosDef)
    (x v : n → ℝ) (hv : v ≠ 0) :
    (x ⬝ᵥ (H *ᵥ v)) ^ 2 ≤ (v ⬝ᵥ (H *ᵥ v)) * (x ⬝ᵥ (H *ᵥ x)) := by
  let a := v ⬝ᵥ (H *ᵥ v)
  let b := x ⬝ᵥ (H *ᵥ v)
  have ha : 0 < a := by simpa only [star_trivial] using hH.dotProduct_mulVec_pos hv
  have hs : v ⬝ᵥ (H *ᵥ x) = b := by
    have ht : H.transpose = H := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hH.1.eq
    change v ⬝ᵥ (H *ᵥ x) = x ⬝ᵥ (H *ᵥ v)
    rw [dotProduct_mulVec v, ← mulVec_transpose, ht, dotProduct_comm]
  have hh := hH.posSemidef.dotProduct_mulVec_nonneg (a • x - b • v)
  simp only [star_trivial, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hs] at hh
  change 0 ≤ a * (a * (x ⬝ᵥ H *ᵥ x) - b * b) - b * (a * b - b * a) at hh
  have hh' : 0 ≤ a * (a * (x ⬝ᵥ H *ᵥ x) - b^2) := by linarith only [hh]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh' ha)

lemma adj_inv (G : AmbientGram) (h : IsNiemeierGram G) : (rmat G)⁻¹ = rmat G.adjugate := by
  have hd : (rmat G).det = 1 := by
    change ((Int.castRingHom ℝ).mapMatrix G).det = 1
    rw [← RingHom.map_det, h.2.1, map_one]
  rw [Matrix.inv_def, hd]
  simp only [Ring.inverse_one, one_smul]
  exact (RingHom.map_adjugate (Int.castRingHom ℝ) G).symm

lemma coord_sq (G : AmbientGram) (h : IsNiemeierGram G) (x : Fin 24 → ℝ) (i : Fin 24) :
    (x i)^2 ≤ (G.adjugate i i : ℝ) * (x ⬝ᵥ (rmat G *ᵥ x)) := by
  let H := rmat G
  have hp : H.PosDef := h.1
  let e : Fin 24 → ℝ := Pi.single i 1
  let v := H⁻¹ *ᵥ e
  have hv : H *ᵥ v = e := by
    rw [show v = H⁻¹ *ᵥ e from rfl, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), one_mulVec]
  have hvi : v i = (G.adjugate i i : ℝ) := by
    change (H⁻¹ *ᵥ Pi.single i 1) i = _
    rw [show H⁻¹ = rmat G.adjugate from adj_inv G h]
    simp [Matrix.mulVec_single, rmat]
  have hvne : v ≠ 0 := by
    intro he
    rw [he, mulVec_zero] at hv
    have hvi := congrFun hv i
    simp [e] at hvi
  have hc := mat_cs hp x v hvne
  rw [hv, show e = Pi.single i 1 from rfl, dotProduct_single_one, dotProduct_single_one, hvi] at hc
  exact hc

set_option maxHeartbeats 1000000 in
lemma root_box (G : AmbientGram) (h : IsNiemeierGram G) (x : HSpace)
    (hx : Matrix.toBilin' G x x = 2) (i : Fin 24) : |x i| ≤ (rootBound G : ℤ) := by
  have hq := coord_sq G h (rvec x) i
  rw [← cast_bilin, hx] at hq
  let S := inverseTraceBound G
  have hb : (G.adjugate i i).natAbs ≤ S := by
    change _ ≤ 1 + ∑ j : Fin 24, (G.adjugate j j).natAbs
    have := Finset.single_le_sum (f := fun j => (G.adjugate j j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hc : (G.adjugate i i : ℝ) ≤ (S : ℝ) := by
    have hz : G.adjugate i i ≤ ((G.adjugate i i).natAbs : ℤ) := by omega
    exact_mod_cast hz.trans (by exact_mod_cast hb)
  have hr : (1 : ℝ) ≤ (S : ℝ) := by
    have : 1 ≤ S := by change 1 ≤ 1 + _; omega
    exact_mod_cast this
  have hbig : |(x i : ℝ)| ≤ 2 * (S : ℝ) := by
    by_contra! hh
    have habs := sq_abs (x i : ℝ)
    change (x i : ℝ)^2 ≤ _ at hq
    norm_num at hq
    nlinarith only [hr, hc, hq, habs, mul_pos (sub_pos.mpr hh) (show 0 < |(x i : ℝ)| + 2 * S by positivity), mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ (S : ℝ) by positivity)]
  have hi : |x i| ≤ 2 * (S : ℤ) := by exact_mod_cast hbig
  simpa only [rootBound, Nat.cast_mul, Nat.cast_ofNat] using hi

lemma det_ge_one {n : Type} [Fintype n] [DecidableEq n] {K : Matrix n n ℝ}
    (hk : K.IsHermitian) (h : ∀ x, x ⬝ᵥ x ≤ x ⬝ᵥ (K *ᵥ x)) : 1 ≤ K.det := by
  rw [hk.det_eq_prod_eigenvalues, ← Finset.prod_const_one (s := (Finset.univ : Finset n))]
  apply Finset.prod_le_prod (fun _ _ => zero_le_one)
  intro i _
  let v := (hk.eigenvectorBasis i).ofLp
  have he : K *ᵥ v = hk.eigenvalues i • v := hk.mulVec_eigenvectorBasis i
  have hn : v ≠ 0 := by
    intro hz
    have heq : hk.eigenvectorBasis i = 0 := (WithLp.ofLp_injective 2) hz
    exact hk.eigenvectorBasis.toBasis.ne_zero i heq
  have hpos : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, one_mulVec] using (Matrix.PosDef.one (n := n) (R := ℝ)).dotProduct_mulVec_pos hn
  have hh := h v
  rw [he, dotProduct_smul, smul_eq_mul] at hh
  exact le_of_mul_le_mul_right (by simpa [RCLike.ofReal_real_eq_id, one_mul] using hh) hpos

lemma cast_adj (G : AmbientGram) (i : Fin 24) : (G.adjugate i i : ℝ) ≤ ((G.adjugate i i).natAbs : ℝ) := by
  rw [← Int.cast_natCast]
  exact Int.cast_le.mpr (by omega)

lemma cast_abs_oma (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma sum_comp_le (G : AmbientGram) (s : Fin 18 → Fin 24) (hinj : Function.Injective s) :
    (∑ i : Fin 18, (G.adjugate (s i) (s i)).natAbs) ≤ ∑ i : Fin 24, (G.adjugate i i).natAbs := by
  let w := fun i => (G.adjugate i i).natAbs
  change ∑ i, w (s i) ≤ ∑ i, w i
  rw [← Finset.sum_image (fun x _ y _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

set_option maxHeartbeats 1500000 in
lemma minor_bound (G : AmbientGram) (h : IsNiemeierGram G) (A : BMat) (s : Fin 18 → Fin 24)
    (d : ℕ) (hd : (columnGramDet G A : ℝ) ≤ (d : ℝ)) :
    (A.submatrix s id).det.natAbs ≤ d * inverseTraceBound G ^ 18 := by
  classical
  let S := inverseTraceBound G
  let H := rmat G
  let P := (rmat A).submatrix s id
  have hg : H.PosDef := h.1
  have hp : P.det = ((A.submatrix s id).det : ℝ) := (RingHom.map_det (Int.castRingHom ℝ) _).symm
  by_cases hP : P.det = 0
  · have hzero : (A.submatrix s id).det = 0 := by exact_mod_cast hp.symm.trans hP
    simp only [hzero, Int.natAbs_zero, Nat.zero_le]
  have hinj : Function.Injective s := by
    intro i j hij
    by_contra hne
    apply hP
    exact det_zero_of_row_eq hne (funext fun k => congrArg (fun z => rmat A z k) hij)
  let M := rmat A * P⁻¹
  let K := (S : ℝ) • (M.transpose * H * M)
  have hk : K.IsHermitian := by
    have hh := (hg.posSemidef.conjTranspose_mul_mul_same M).1
    rw [conjTranspose_eq_transpose_of_trivial] at hh
    exact hh.smul (star_trivial _)
  have hpu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hpi : P * P⁻¹ = 1 := mul_nonsing_inv P hpu
  have hM (x : Fin 18 → ℝ) (i : Fin 18) : (M *ᵥ x) (s i) = x i := by
    dsimp only [M]
    rw [← mulVec_mulVec]
    change (P *ᵥ (P⁻¹ *ᵥ x)) i = x i
    rw [mulVec_mulVec, hpi, one_mulVec]
  have hK (x : Fin 18 → ℝ) : x ⬝ᵥ x ≤ x ⬝ᵥ (K *ᵥ x) := by
    let v := M *ᵥ x
    let q := v ⬝ᵥ (H *ᵥ v)
    have hq : 0 ≤ q := by simpa only [star_trivial] using hg.posSemidef.dotProduct_mulVec_nonneg v
    have hval : x ⬝ᵥ (K *ᵥ x) = (S : ℝ) * q := by
      dsimp only [K, q, v]
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x, ← mulVec_transpose, transpose_transpose]
    have Hs : ∑ i : Fin 18, ((G.adjugate (s i) (s i)).natAbs : ℝ) ≤ (S : ℝ) := by
      have hsum := sum_comp_le G s hinj
      have : (∑ i : Fin 18, (G.adjugate (s i) (s i)).natAbs) ≤ S := by
        change _ ≤ 1 + ∑ i : Fin 24, (G.adjugate i i).natAbs
        omega
      exact_mod_cast this
    rw [hval]
    calc
      x ⬝ᵥ x = ∑ i, (x i)^2 := by simp only [dotProduct, pow_two]
      _ ≤ ∑ i, ((G.adjugate (s i) (s i)).natAbs : ℝ) * q := by
        apply Finset.sum_le_sum
        intro i _
        have hh := coord_sq G h v (s i)
        change (M *ᵥ x) (s i) ^ 2 ≤ (G.adjugate (s i) (s i) : ℝ) * q at hh
        rw [hM x i] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (cast_adj G (s i)) hq)
      _ ≤ (S : ℝ) * q := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right Hs hq
  have hb := det_ge_one hk hK
  have hdet : K.det = (S : ℝ)^18 * (columnGramDet G A : ℝ) * (P⁻¹).det ^ 2 := by
    rw [gram_real]
    unfold K M
    rw [det_smul, Fintype.card_fin, transpose_mul]
    have he : (P⁻¹)ᵀ * (rmat A)ᵀ * H * (rmat A * P⁻¹) =
        (P⁻¹)ᵀ * ((rmat A)ᵀ * H * rmat A) * P⁻¹ := by simp only [Matrix.mul_assoc]
    rw [he, det_mul, det_mul, det_transpose]
    ring
  have hj : (P⁻¹).det * P.det = 1 := by
    rw [← det_mul, nonsing_inv_mul P hpu, det_one]
  have hb' := mul_le_mul_of_nonneg_right hb (sq_nonneg P.det)
  rw [one_mul, hdet, mul_assoc, ← mul_pow, hj, one_pow, mul_one] at hb'
  have hnS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg _
  have hb'' := hb'.trans (mul_le_mul_of_nonneg_left hd (pow_nonneg hnS 18))
  have habs : ((A.submatrix s id).det.natAbs : ℝ) ^ 2 ≤ (d : ℝ) * (S : ℝ)^18 := by
    rw [cast_abs_oma, ← hp, sq_abs, mul_comm]
    exact hb''
  have hn : (A.submatrix s id).det.natAbs ^ 2 ≤ d * S^18 := by exact_mod_cast habs
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hn

lemma digits_zero (R : ℕ) (n : ℕ) (x : Fin n → ℤ)
    (hx : ∀ i, |x i| ≤ (R : ℤ))
    (hs : ∑ i, ((2 * (R : ℤ) + 1) ^ i.val) * x i = 0) : x = 0 := by
  induction n with
  | zero => ext i; exact i.elim0
  | succ n ih =>
    let t : ℤ := 2 * (R : ℤ) + 1
    let z : ℤ := ∑ i : Fin n, t ^ i.val * x i.succ
    change ∑ i, t ^ i.val * x i = 0 at hs
    rw [Fin.sum_univ_succ] at hs
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at hs
    have hsum : x 0 + t * z = 0 := by
      rw [← hs, add_right_inj]
      dsimp only [z]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have ht : 0 < t := by dsimp [t]; omega
    have hz : z = 0 := by
      have hp := (abs_le.mp (hx 0)).2
      have hn := (abs_le.mp (hx 0)).1
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : z ≤ -1 := by omega
        have := mul_le_mul_of_nonneg_left h' ht.le
        dsimp only [t] at this
        linarith
      · have h' : 1 ≤ z := by omega
        have := mul_le_mul_of_nonneg_left h' ht.le
        dsimp only [t] at this
        linarith
    have hx0 : x 0 = 0 := by simpa [hz] using hsum
    have htail := ih (fun i => x i.succ) (fun i => hx i.succ) hz
    funext i
    exact Fin.cases hx0 (fun j => congrFun htail j) i

lemma initial_row (G : AmbientGram) (j k : Fin 18) :
    initialColumns G ⟨j.val + 1, by omega⟩ k = if j = k then 1 else 0 := by
  simp only [initialColumns, Matrix.of_apply, Nat.add_one_ne_zero, if_false, Nat.add_right_cancel_iff, Fin.ext_iff]

set_option maxHeartbeats 700000 in
lemma initial_functional (G : AmbientGram) (j : Fin 18) :
    ∑ i : Fin 24, ((2 * (rootBound G : ℤ) + 1) ^ i.val) * initialColumns G i j = 0 := by
  let t : ℤ := 2 * (rootBound G : ℤ) + 1
  have h1 : (((2 * rootBound G + 1 : ℕ) : ℤ)) = t := by push_cast; rfl
  simp only [initialColumns, h1, Matrix.of_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, if_true, Fin.val_succ, Nat.add_one_ne_zero,
    if_false, mul_ite, mul_one, mul_zero, Nat.add_right_cancel_iff]
  rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin 23)]
  · simp only [if_true]
    change -t ^ (j.val + 1) + t ^ (j.val + 1) = 0
    exact neg_add_cancel _
  · intro k _ hk
    have hh : k.val ≠ j.val := fun he => hk (Fin.ext he)
    simp only [hh, if_false]
  · exact fun h => (h (Finset.mem_univ _)).elim

noncomputable def basisMat {W : Submodule ℤ HSpace} (b : Module.Basis (Fin 18) ℤ W) : BMat :=
  Matrix.of fun i j => (b j : HSpace) i

lemma basis_repr {W : Submodule ℤ HSpace} (b : Module.Basis (Fin 18) ℤ W) (x : W) :
    basisMat b *ᵥ (fun j => b.repr x j) = (x : HSpace) := by
  ext i
  let f : W →ₗ[ℤ] ℤ := (LinearMap.proj i).comp W.subtype
  have h := congrArg f (b.sum_repr x)
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  change (∑ j, b.repr x j * (b j : HSpace) i) = (x : HSpace) i at h
  simpa only [basisMat, mulVec, dotProduct, Matrix.of_apply, mul_comm] using h

lemma basis_span {W : Submodule ℤ HSpace} (b : Module.Basis (Fin 18) ℤ W) (x : HSpace) :
    (∃ y, basisMat b *ᵥ y = x) ↔ x ∈ W := by
  constructor
  · rintro ⟨y, rfl⟩
    let z := b.equivFun.symm y
    have he : (fun j => b.repr z j) = y := b.equivFun.apply_symm_apply y
    rw [← he, basis_repr]
    exact z.property
  · intro hx
    exact ⟨_, basis_repr b ⟨x, hx⟩⟩

lemma factor_sat (B : BMat) (W : Submodule ℤ HSpace) (b : Module.Basis (Fin 18) ℤ W)
    (hB : ∀ j, B.col j ∈ W) : ∃ T : TMat, B = basisMat b * T := by
  let T : TMat := Matrix.of fun i j => b.repr ⟨B.col j, hB j⟩ i
  refine ⟨T, ?_⟩
  ext i j
  exact (congrFun (basis_repr b ⟨B.col j, hB j⟩) i).symm

lemma split_submodule (W : Submodule ℤ HSpace) (ht : Module.IsTorsionFree ℤ (HSpace ⧸ W)) :
    ∃ r : HSpace →ₗ[ℤ] W, r.comp W.subtype = LinearMap.id := by
  classical
  let e := Module.Free.chooseBasis ℤ (HSpace ⧸ W)
  choose g hg using fun i => W.mkQ_surjective (e i)
  let s : (HSpace ⧸ W) →ₗ[ℤ] HSpace := e.constr ℤ g
  have hs : W.mkQ.comp s = LinearMap.id := by
    apply e.ext
    intro i
    simp [s, hg]
  let f := LinearMap.id - s.comp W.mkQ
  have hf (x : HSpace) : f x ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change W.mkQ (f x) = 0
    have h := LinearMap.congr_fun hs (W.mkQ x)
    change W.mkQ (s (W.mkQ x)) = W.mkQ x at h
    change W.mkQ (x - s (W.mkQ x)) = 0
    rw [map_sub, h, sub_self]
  refine ⟨f.codRestrict W hf, ?_⟩
  ext x i
  have hx : W.mkQ (x : HSpace) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr x.property
  simp [f, hx]

lemma sat_primitive (f : HSpace →ₗ[ℤ] HSpace) : Module.IsTorsionFree ℤ (HSpace ⧸ f.ker) := by
  let e := f.quotKerEquivRange
  constructor
  intro a ha x y h
  apply e.injective
  apply smul_right_injective (↥f.range) ha.ne_zero
  simpa only [map_smul] using congrArg e h

lemma left_of_primitive (W : Submodule ℤ HSpace) (b : Module.Basis (Fin 18) ℤ W)
    (ht : Module.IsTorsionFree ℤ (HSpace ⧸ W)) : ∃ L : LMat, L * basisMat b = 1 := by
  obtain ⟨r, hr⟩ := split_submodule W ht
  let e := Pi.basisFun ℤ (Fin 24)
  let L := LinearMap.toMatrix e b r
  refine ⟨L, ?_⟩
  have hb : basisMat b = LinearMap.toMatrix b e W.subtype := by
    ext i j
    simp [basisMat, e, LinearMap.toMatrix_apply]
  rw [hb, ← LinearMap.toMatrix_comp, hr, LinearMap.toMatrix_id]

lemma basis_range (A : BMat) (L : LMat) (hl : L * A = 1) :
    ∃ (W : Submodule ℤ HSpace) (b : Module.Basis (Fin 18) ℤ W),
      Module.IsTorsionFree ℤ (HSpace ⧸ W) ∧ basisMat b = A := by
  let H := LinearMap.range A.mulVecLin
  have hi : Function.Injective A.mulVecLin := by
    intro x y h
    have h' := congrArg L.mulVec h
    change L *ᵥ (A *ᵥ x) = L *ᵥ (A *ᵥ y) at h'
    simpa only [mulVec_mulVec, hl, one_mulVec] using h'
  let e := LinearEquiv.ofInjective A.mulVecLin hi
  let b := (Pi.basisFun ℤ (Fin 18)).map e
  refine ⟨H, b, ?_, ?_⟩
  · let f := (LinearMap.id : HSpace →ₗ[ℤ] HSpace) - (A * L).mulVecLin
    have hf : f.ker = H := by
      ext x
      change x - (A * L) *ᵥ x = 0 ↔ ∃ y, A *ᵥ y = x
      rw [sub_eq_zero, ← mulVec_mulVec]
      constructor
      · intro h
        exact ⟨L *ᵥ x, h.symm⟩
      · rintro ⟨y, rfl⟩
        have he : L *ᵥ (A *ᵥ y) = y := by rw [mulVec_mulVec, hl, one_mulVec]
        rw [he]
    rw [← hf]
    exact sat_primitive f
  · ext i j
    simp [basisMat, b, e, Pi.basisFun_apply, Matrix.mulVec_single]

lemma sat_basis (B : BMat) (s : Fin 18 → Fin 24) (hp : (B.submatrix s id).det ≠ 0) :
    ∃ (W : Submodule ℤ HSpace) (b : Module.Basis (Fin 18) ℤ W),
      Module.IsTorsionFree ℤ (HSpace ⧸ W) ∧ ∀ j, B.col j ∈ W := by
  let P := B.submatrix s id
  let sel : HSpace →ₗ[ℤ] (Fin 18 → ℤ) := LinearMap.funLeft ℤ ℤ s
  let f : HSpace →ₗ[ℤ] HSpace := P.det • LinearMap.id - (B * P.adjugate).mulVecLin.comp sel
  let W := f.ker
  have hsel : sel.comp B.mulVecLin = P.mulVecLin := by
    ext x i
    rfl
  have hB : ∀ x, B *ᵥ x ∈ W := by
    intro x
    change P.det • (B *ᵥ x) - (B * P.adjugate) *ᵥ sel (B *ᵥ x) = 0
    have h := LinearMap.congr_fun hsel x
    change sel (B *ᵥ x) = P *ᵥ x at h
    rw [h, mulVec_mulVec, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, sub_self]
  have hi : Function.Injective (sel.comp W.subtype) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hs : sel (x : HSpace) = 0 := hx
    have he : P.det • (x : HSpace) - (B * P.adjugate) *ᵥ sel (x : HSpace) = 0 := x.property
    rw [hs, mulVec_zero, sub_zero] at he
    exact Subtype.ext ((smul_eq_zero.mp he).resolve_left hp)
  have hj : Function.Injective (B.mulVecLin.codRestrict W hB) := by
    intro x y hxy
    have h := congrArg (fun z : W => sel (z : HSpace)) hxy
    have hs (z : Fin 18 → ℤ) : sel (B *ᵥ z) = P *ᵥ z := LinearMap.congr_fun hsel z
    change sel (B *ᵥ x) = sel (B *ᵥ y) at h
    rw [hs, hs] at h
    have hh := congrArg P.adjugate.mulVec h
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at hh
    exact (smul_right_injective _ hp) hh
  have hdim : Module.finrank ℤ W = 18 := by
    have h₁ := LinearMap.finrank_le_finrank_of_injective hi
    have h₂ := LinearMap.finrank_le_finrank_of_injective hj
    simp only [Module.finrank_pi, Fintype.card_fin] at h₁ h₂
    omega
  let b := Module.finBasis ℤ W
  refine ⟨W, b.reindex (finCongr hdim), sat_primitive f, ?_⟩
  intro j
  simpa only [mulVec_single_one] using hB (Pi.single j 1)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
lemma gcd_split (A : BMat) (L : LMat) (hl : L * A = 1) : maximalMinorGcd A = 1 := by
  let k := maximalMinorGcd A
  have hk (s : Fin 18 → Fin 24) : (k : ℤ) ∣ (A.submatrix s id).det := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact Finset.gcd_dvd (Finset.mem_univ s)
  have hdet := det_rect L A
  have h1 : (k : ℤ) ∣ (1 : ℤ) := by
    rw [hl, det_one] at hdet
    rw [hdet]
    exact Finset.dvd_sum (fun s _ => dvd_mul_of_dvd_right (hk s) _)
  exact Nat.dvd_one.mp (by exact_mod_cast h1)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
lemma gcd_mul (A : BMat) (T : TMat) : maximalMinorGcd (A * T) = maximalMinorGcd A * T.det.natAbs := by
  classical
  unfold maximalMinorGcd
  have hs (s : Fin 18 → Fin 24) : (submatrix (A * T) s id).det.natAbs =
      (A.submatrix s id).det.natAbs * T.det.natAbs := by
    rw [show (A * T).submatrix s id = A.submatrix s id * T from rfl, det_mul, Int.natAbs_mul]
  simp_rw [hs]
  rw [Finset.gcd_mul_right, normalize_eq]

lemma cast_left (A : BMat) (L : LMat) (hl : L * A = 1) : rmat L * rmat A = 1 := by
  rw [← Matrix.map_mul, hl]
  exact (Int.castRingHom ℝ).mapMatrix.map_one

lemma inj_cast (A : BMat) (L : LMat) (hl : L * A = 1) : Function.Injective (rmat A).mulVec := by
  intro x y h
  have hh := congrArg (rmat L).mulVec h
  simpa only [mulVec_mulVec, cast_left A L hl, one_mulVec] using hh

lemma some_minor (G : AmbientGram) (B : BMat) (hp : columnGramDet G B ≠ 0) :
    ∃ s : Fin 18 → Fin 24, (B.submatrix s id).det ≠ 0 := by
  by_contra! hh
  apply hp
  unfold columnGramDet
  rw [det_rect]
  simp only [hh, mul_zero, Finset.sum_const_zero]

def extend (B : BMat) (x : HSpace) : Matrix (Fin 24) (Option (Fin 18)) ℤ :=
  Matrix.of fun i j => match j with | none => x i | some k => B i k

def rootFree (G : AmbientGram) (A : BMat) : Prop :=
  ∀ (x : HSpace), (∃ y, A *ᵥ y = x) → Matrix.toBilin' G x x ≠ 2

lemma real_ext_mul (B : BMat) (x : HSpace) (v : Option (Fin 18) → ℝ) :
    rmat (extend B x) *ᵥ v = v none • rvec x + rmat B *ᵥ (fun j => v (some j)) := by
  ext i
  simp only [mulVec, dotProduct, Fintype.sum_option, rmat, Matrix.map_apply, extend, of_apply,
    rvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (v none)]
  rfl

lemma extended_det (G : AmbientGram) (hG : IsNiemeierGram G) (B : BMat) (x : HSpace)
    (hB : Function.Injective (rmat B).mulVec) :
    columnGramDet G (extend B x) = 0 ↔ ∃ y, rmat B *ᵥ y = rvec x := by
  have gram := gram_nonzero G hG (extend B x)
  constructor
  · intro he
    have h := mt gram.mpr (not_not_intro he)
    have h' : ¬ Function.Injective (rmat (extend B x)).mulVecLin := h
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at h'
    push Not at h'
    obtain ⟨v, hv, hvne⟩ := h'
    change rmat (extend B x) *ᵥ v = 0 at hv
    rw [real_ext_mul, add_eq_zero_iff_neg_eq] at hv
    have hn : v none ≠ 0 := by
      intro hz
      rw [hz, zero_smul, neg_zero] at hv
      have ht := hB (hv.symm.trans (mulVec_zero _).symm)
      apply hvne
      funext j
      cases j with
      | none => exact hz
      | some j => exact congrFun ht j
    refine ⟨(-(v none)⁻¹) • (fun j => v (some j)), ?_⟩
    rw [mulVec_smul, ← hv, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hn, one_smul]
  · rintro ⟨y, hy⟩
    let v : Option (Fin 18) → ℝ := fun j => j.elim (-1) y
    have hv : rmat (extend B x) *ᵥ v = 0 := by
      rw [real_ext_mul]
      change (-1 : ℝ) • rvec x + rmat B *ᵥ y = 0
      rw [hy, neg_one_smul, neg_add_cancel]
    by_contra hc
    have hh := gram.mp hc (hv.trans (mulVec_zero _).symm)
    have hh' := congrFun hh none
    change (-1 : ℝ) = 0 at hh'
    norm_num at hh'

lemma real_rep (A : BMat) (L : LMat) (T : TMat) (hl : L * A = 1) (ht : T.det ≠ 0)
    (x : HSpace) : (∃ y, rmat (A * T) *ᵥ y = rvec x) ↔ ∃ y, A *ᵥ y = x := by
  have hmul : rmat (A * T) = rmat A * rmat T := Matrix.map_mul
  have hl' := cast_left A L hl
  constructor
  · rintro ⟨y, hy⟩
    rw [hmul, ← mulVec_mulVec] at hy
    refine ⟨L *ᵥ x, ?_⟩
    have he := congrArg (rmat L).mulVec hy
    rw [mulVec_mulVec, hl', one_mulVec] at he
    have h' : rvec (A *ᵥ L *ᵥ x) = rvec x := by rw [cast_mulVec, cast_mulVec, ← he, hy]
    funext i
    exact_mod_cast congrFun h' i
  · rintro ⟨y, rfl⟩
    have ht' : IsUnit (rmat T).det := by
      rw [isUnit_iff_ne_zero]
      have h' := RingHom.map_det (Int.castRingHom ℝ) T
      change (T.det : ℝ) = (rmat T).det at h'
      rw [← h']
      exact_mod_cast ht
    refine ⟨(rmat T)⁻¹ *ᵥ rvec y, ?_⟩
    have he : rmat T *ᵥ ((rmat T)⁻¹ *ᵥ rvec y) = rvec y := by
      rw [mulVec_mulVec, mul_nonsing_inv _ ht', one_mulVec]
    rw [hmul, ← mulVec_mulVec, he, cast_mulVec]

lemma initial_left (G : AmbientGram) : ∃ L : LMat, L * initialColumns G = 1 := by
  let s (j : Fin 18) : Fin 24 := ⟨j.val + 1, by omega⟩
  let L : LMat := Matrix.of fun j i => if i = s j then 1 else 0
  refine ⟨L, ?_⟩
  ext j k
  have hh : (L * initialColumns G) j k = initialColumns G (s j) k := by
    simp only [Matrix.mul_apply, L, of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hh, initial_row, Matrix.one_apply]

lemma initial_rootFree (G : AmbientGram) (h : IsNiemeierGram G) : rootFree G (initialColumns G) := by
  rintro x ⟨y, rfl⟩ hx
  let A := initialColumns G
  let x := A *ᵥ y
  have he : (∑ i : Fin 24, (2 * (rootBound G : ℤ) + 1)^i.val * x i) = 0 := by
    dsimp only [x]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, initial_functional G j, zero_mul]
  have hz := digits_zero (rootBound G) 24 x (root_box G h x hx) he
  change Matrix.toBilin' G x x = 2 at hx
  rw [hz, map_zero] at hx
  omega

lemma basis_det (G : AmbientGram) {W : Submodule ℤ HSpace} (b : Module.Basis (Fin 18) ℤ W) :
    (LinearMap.BilinForm.toMatrixAux (fun i => W.subtype (b i)) (Matrix.toBilin' G)).det = columnGramDet G (basisMat b) := by
  rw [gram_basis]
  rfl

lemma witness (G : AmbientGram) {W : Submodule ℤ HSpace} (b : Module.Basis (Fin 18) ℤ W)
    (ht : Module.IsTorsionFree ℤ (HSpace ⧸ W)) (hf : rootFree G (basisMat b)) :
    columnGramDet G (basisMat b) ∈ admissibleDeterminants G := by
  exact ⟨W, b, ht, fun x => hf _ ((basis_span b _).mpr x.property), basis_det G b⟩

lemma initial_ok (G : AmbientGram) (h : IsNiemeierGram G) :
    ((columnGramDet G (initialColumns G)).natAbs : ℤ) ∈ admissibleDeterminants G := by
  obtain ⟨L, hL⟩ := initial_left G
  obtain ⟨W, b, ht, hb⟩ := basis_range _ L hL
  have hd := gram_pos G h _ (inj_cast _ L hL)
  rw [Int.natAbs_of_nonneg hd.le, ← hb]
  apply witness G b ht
  rw [hb]
  exact initial_rootFree G h

lemma pack_box (C : ℕ) (z : ℤ) (hz : |z| ≤ (C : ℤ)) :
    ∃ a : Fin (2 * C + 1), (a.val : ℤ) - C = z := by
  have hn : 0 ≤ z + (C : ℤ) := by have := (abs_le.mp hz).1; omega
  let k := (z + (C : ℤ)).toNat
  have hk : (k : ℤ) = z + C := Int.toNat_of_nonneg hn
  have ht : k < 2 * C + 1 := by have := (abs_le.mp hz).2; omega
  exact ⟨⟨k, ht⟩, by change (k : ℤ) - C = z; omega⟩

abbrev unpack (C : ℕ) {ι : Type} (a : ι → Fin (2 * C + 1)) : ι → ℤ := fun i => (a i).val - (C : ℤ)
noncomputable def rejectedRoots (G : AmbientGram) (B : BMat) : Finset (Fin 24 → Fin (2 * rootBound G + 1)) := by
  classical
  exact Finset.univ.filter fun r => Matrix.toBilin' G (unpack (rootBound G) r) (unpack (rootBound G) r) = 2 ∧
    columnGramDet G (extend B (unpack (rootBound G) r)) = 0

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
lemma cand_split (G : AmbientGram) (U : ℕ) (B : BMat) :
    candidateDet G U B = if 0 < columnGramDet G B ∧ (rejectedRoots G B).card = 0 then
      (columnGramDet G B).natAbs / (maximalMinorGcd B)^2 else U := by
  classical
  unfold candidateDet rejectedRoots
  rfl

lemma no_flags {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = 0 ↔ ∀ a ∈ s, ¬ p a := by
  simp only [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter]
  exact forall_congr' fun a => not_and

lemma check_box {ι : Type} [Fintype ι] [DecidableEq ι] (R : ℕ) (p : (ι → ℤ) → Prop)
    [DecidablePred (fun r => p (unpack R r))]
    (hpack : ∀ x, p x → ∃ r, unpack R r = x) :
    (Finset.univ.filter (fun r => p (unpack R r))).card = 0 ↔ ∀ x, ¬ p x := by
  rw [no_flags]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h x hx
    obtain ⟨r, hr⟩ := hpack x hx
    exact h r (hr.symm ▸ hx)
  · intro h r
    exact h _

set_option maxHeartbeats 1500000 in
lemma reject_iff (G : AmbientGram) (hG : IsNiemeierGram G) (A B : BMat)
    (hr : ∀ x, columnGramDet G (extend B x) = 0 ↔ ∃ y, A *ᵥ y = x) :
    (rejectedRoots G B).card = 0 ↔ rootFree G A := by
  classical
  let p (x : HSpace) := Matrix.toBilin' G x x = 2 ∧ columnGramDet G (extend B x) = 0
  have hpack (x : HSpace) (hx : p x) : ∃ r, unpack (rootBound G) r = x := by
    choose r h using fun i => pack_box _ _ (root_box G hG x hx.1 i)
    exact ⟨r, funext h⟩
  have he : (rejectedRoots G B).card = 0 ↔ ∀ x, ¬ p x := by
    unfold rejectedRoots
    exact check_box (rootBound G) p hpack
  rw [he]
  simp only [p, hr, rootFree, not_and]
  constructor <;> intro h x hx hy <;> exact h x hy hx

lemma factored_reject (G : AmbientGram) (h : IsNiemeierGram G) (A : BMat) (L : LMat) (T : TMat)
    (hl : L * A = 1) (hb : 0 < columnGramDet G (A * T)) (ht : T.det ≠ 0) :
    (rejectedRoots G (A * T)).card = 0 ↔ rootFree G A := by
  apply reject_iff G h
  intro x
  exact (extended_det G h _ x ((gram_nonzero G h _).mp hb.ne')).trans (real_rep A L T hl ht x)

lemma candidate_div (G : AmbientGram) (U : ℕ) (A : BMat) (L : LMat) (T : TMat)
    (hl : L * A = 1)
    (hgood : 0 < columnGramDet G (A * T) ∧ (rejectedRoots G (A * T)).card = 0)
    (ht : T.det ≠ 0) :
    candidateDet G U (A * T) = (columnGramDet G A).natAbs := by
  rw [cand_split, if_pos hgood, gram_prod, gcd_mul, gcd_split A L hl, one_mul, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_div_cancel _ (pow_pos (Int.natAbs_pos.mpr ht) _)

lemma candidate_ok (G : AmbientGram) (h : IsNiemeierGram G) (B : BMat) :
    (candidateDet G (columnGramDet G (initialColumns G)).natAbs B : ℤ) ∈ admissibleDeterminants G := by
  classical
  by_cases hgood : 0 < columnGramDet G B ∧ (rejectedRoots G B).card = 0
  · obtain ⟨s, hs⟩ := some_minor G B hgood.1.ne'
    obtain ⟨W, b, ht, hw⟩ := sat_basis B s hs
    obtain ⟨T, rfl⟩ := factor_sat B W b hw
    obtain ⟨L, hl⟩ := left_of_primitive W b ht
    have hT : T.det ≠ 0 := by
      intro he
      have hh := hgood.1
      rw [gram_prod, he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hh
      exact (lt_irrefl _ hh)
    rw [candidate_div G _ _ L T hl hgood hT, Int.natAbs_of_nonneg (gram_pos G h _ (inj_cast _ L hl)).le]
    exact witness G b ht ((factored_reject G h _ L T hl hgood.1 hT).mp hgood.2)
  · rw [cand_split, if_neg hgood]
    exact initial_ok G h

lemma bound_cramer (A : BMat) (s : Fin 18 → Fin 24) (i : Fin 24) (j : Fin 18) :
    (A * (A.submatrix s id).adjugate) i j =
      (A.submatrix (Function.update s j i) id).det := by
  let P := A.submatrix s id
  change (A * P.adjugate) i j = _
  have h : (A * P.adjugate) i j = (P.transpose.cramer (A i)) j := by
    rw [cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose, ← Matrix.mul_apply_eq_vecMul]
  rw [h, Matrix.cramer_transpose_apply]
  congr 1
  ext a b
  by_cases hj : a = j
  · subst a
    simp only [updateRow_self, submatrix_apply, Function.update_self, id_eq]
  · simp only [updateRow_ne hj, submatrix_apply, Function.update_of_ne hj, id_eq]
    rfl

set_option maxHeartbeats 1200000 in
lemma find_candidate (G : AmbientGram) (h : IsNiemeierGram G) (d : ℤ)
    (hd : d ∈ admissibleDeterminants G)
    (hle : d ≤ (columnGramDet G (initialColumns G)).natAbs) :
    ∃ a : Fin 24 → Fin 18 → Fin (2 * ((columnGramDet G (initialColumns G)).natAbs * inverseTraceBound G ^ 18) + 1),
      (candidateDet G (columnGramDet G (initialColumns G)).natAbs
        (Matrix.of fun i j => ((a i j).val : ℤ) - (((columnGramDet G (initialColumns G)).natAbs * inverseTraceBound G ^ 18 : ℕ) : ℤ)) : ℤ) = d := by
  classical
  let U := (columnGramDet G (initialColumns G)).natAbs
  let C := U * inverseTraceBound G ^ 18
  obtain ⟨W, b, ht, hf, hb⟩ := hd
  let A := basisMat b
  have hh : columnGramDet G A = d := (basis_det G b).symm.trans hb
  obtain ⟨L, hl⟩ := left_of_primitive W b ht
  have hp := gram_pos G h A (inj_cast A L hl)
  obtain ⟨s, hs⟩ := some_minor G A hp.ne'
  let T := (A.submatrix s id).adjugate
  have hT : T.det ≠ 0 := by
    dsimp only [T]
    rw [det_adjugate]
    exact pow_ne_zero _ hs
  have hbox (i : Fin 24) (j : Fin 18) : |(A * T) i j| ≤ (C : ℤ) := by
    dsimp only [T]
    rw [bound_cramer]
    have hle' : (columnGramDet G A : ℝ) ≤ (U : ℝ) := by
      rw [hh, ← Int.cast_natCast]
      exact Int.cast_le.mpr hle
    have hn := minor_bound G h A (Function.update s j i) U hle'
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr hn
  have hB : 0 < columnGramDet G (A * T) := by
    rw [gram_prod]
    exact mul_pos hp (sq_pos_of_ne_zero hT)
  have hgood : (rejectedRoots G (A * T)).card = 0 :=
    (factored_reject G h A L T hl hB hT).mpr (fun x hx => hf ⟨x, (basis_span b x).mp hx⟩)
  choose a ha using fun i j => pack_box C ((A * T) i j) (hbox i j)
  refine ⟨a, ?_⟩
  have he : (Matrix.of fun i j => ((a i j).val : ℤ) - (C : ℤ)) = A * T := by
    ext i j
    exact ha i j
  change (candidateDet G U (Matrix.of fun i j => ((a i j).val : ℤ) - (C : ℤ)) : ℤ) = d
  rw [he, candidate_div G U A L T hl ⟨hB, hgood⟩ hT, Int.natAbs_of_nonneg hp.le, hh]

lemma min_assembly {ι : Type} [Fintype ι] (E : Set ℤ) (U : ℕ) (f : ι → ℕ)
    (hu : (U : ℤ) ∈ E) (hf : ∀ a, (f a : ℤ) ∈ E)
    (hs : ∀ d ∈ E, d ≤ (U : ℤ) → ∃ a, (f a : ℤ) = d) :
    IsLeast E (((insert U (Finset.univ.image f)).min' ⟨U, Finset.mem_insert_self _ _⟩ : ℕ) : ℤ) := by
  let S := insert U (Finset.univ.image f)
  have hU : U ∈ S := Finset.mem_insert_self _ _
  let m := S.min' ⟨U, hU⟩
  change IsLeast E (m : ℤ)
  constructor
  · have hm := Finset.min'_mem S ⟨U, hU⟩
    change m ∈ insert U (Finset.univ.image f) at hm
    rcases Finset.mem_insert.mp hm with hm | hm
    · rw [hm]
      exact hu
    · rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
      rw [← ha]
      exact hf a
  · intro d hd
    by_cases hdu : d ≤ (U : ℤ)
    · obtain ⟨a, ha⟩ := hs d hd hdu
      rw [← ha]
      exact Int.ofNat_le.mpr (Finset.min'_le S (f a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ a))))
    · exact (Int.ofNat_le.mpr (Finset.min'_le S U hU)).trans (le_of_not_ge hdu)

end OMA

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_269090.main := by
  intro G h
  let U := (columnGramDet G (initialColumns G)).natAbs
  let C := U * inverseTraceBound G ^ 18
  let f (a : Fin 24 → Fin 18 → Fin (2 * C + 1)) :=
    candidateDet G U (Matrix.of fun i j => ((a i j).val : ℤ) - (C : ℤ))
  have hf (a : Fin 24 → Fin 18 → Fin (2 * C + 1)) : (f a : ℤ) ∈ admissibleDeterminants G := OMA.candidate_ok G h _
  exact OMA.min_assembly (admissibleDeterminants G) U f (OMA.initial_ok G h) hf (OMA.find_candidate G h)

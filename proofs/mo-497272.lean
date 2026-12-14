import OMAStatements.S_mo_497272

namespace OMA.P_mo_497272

open Matrix Set S_mo_497272
open scoped Matrix

private abbrev Mat (n d : ℕ) := Matrix (Fin n) (Fin d) ℝ

private def unitSolutions {k n : ℕ} (d : ℕ) (A : Mat k n) : Set (Mat n d) :=
  {Y | A * Y = 0 ∧ ∀ i, (∑ j, (Y i j) ^ 2) = 1}

private def gram {n d : ℕ} (Y : Mat n d) : Mat n n := Y * Yᵀ

private def orient {n d : ℕ} (Y : Mat n d) (I : Fin d → Fin n) : ℝ :=
  (Y.submatrix I id).det

private lemma gram_apply {n d : ℕ} (Y : Mat n d) (i j : Fin n) :
    gram Y i j = Y i ⬝ᵥ Y j := rfl

private lemma gram_diag {n d : ℕ} (Y : Mat n d) (i : Fin n) :
    gram Y i i = ∑ j, (Y i j) ^ 2 := by
  simp [gram_apply, dotProduct, pow_two]

private lemma gram_mul {n d : ℕ} (Y : Mat n d) (Q : Mat d d) (hQ : Q * Qᵀ = 1) :
    gram (Y * Q) = gram Y := by
  rw [gram, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Y Q, hQ, Matrix.mul_one]
  rfl

private lemma orient_mul {n d : ℕ} (Y : Mat n d) (Q : Mat d d) (I : Fin d → Fin n) :
    orient (Y * Q) I = orient Y I * Q.det := by
  unfold orient
  rw [← det_mul]
  rfl

private lemma gram_minor {n d : ℕ} (Y : Mat n d) (I J : Fin d → Fin n) :
    ((gram Y).submatrix I J).det = orient Y I * orient Y J := by
  have h : (gram Y).submatrix I J = Y.submatrix I id * (Y.submatrix J id)ᵀ := rfl
  rw [h, det_mul, det_transpose]
  rfl

-- Pack the nonzero spectral coordinates into the available columns.
private lemma gram_factor {n d : ℕ} {G : Mat n n} (hG : G.PosSemidef) (hr : G.rank ≤ d) :
    ∃ Y : Mat n d, gram Y = G := by
  classical
  let e := hG.1.eigenvalues
  let U : Mat n n := hG.1.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    simpa only [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
      using Unitary.mul_star_self_of_mem hG.1.eigenvectorUnitary.property
  have hspec : G = U * diagonal e * Uᵀ := by
    simpa [U, e, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hG.1.spectral_theorem
  have he : ∀ i, 0 ≤ e i := hG.eigenvalues_nonneg
  have hdet : IsUnit U.det := by
    have hh := congrArg Matrix.det hU
    rw [det_mul, det_transpose, det_one] at hh
    exact isUnit_iff_ne_zero.mpr (by intro h; simp [h] at hh)
  have hc : Fintype.card {i // e i ≠ 0} ≤ Fintype.card (Fin d) := by
    rw [← Matrix.rank_diagonal, Fintype.card_fin]
    rw [hspec, Matrix.rank_mul_eq_left_of_isUnit_det Uᵀ _ (by simpa using hdet),
      Matrix.rank_mul_eq_right_of_isUnit_det U _ hdet] at hr
    exact hr
  let f : {i // e i ≠ 0} ↪ Fin d := (Function.Embedding.nonempty_of_card_le hc).some
  let B : Mat n d := of fun i j =>
    if hi : e i ≠ 0 then (if j = f ⟨i, hi⟩ then Real.sqrt (e i) else 0) else 0
  have hB : gram B = diagonal e := by
    ext i j
    by_cases hi : e i = 0
    · simp [gram, Matrix.mul_apply, B, hi, diagonal_apply]
    by_cases hj : e j = 0
    · simp [gram, Matrix.mul_apply, B, hj, diagonal_apply]
      rintro rfl
      exact (hi hj).elim
    by_cases hij : i = j
    · subst j
      simp [gram, Matrix.mul_apply, B, hi, ← pow_two, Real.sq_sqrt (he i)]
    · have hf : f ⟨i, hi⟩ ≠ f ⟨j, hj⟩ :=
        fun h ↦ hij (congrArg Subtype.val (f.injective h))
      rw [gram, Matrix.mul_apply, diagonal_apply_ne _ hij]
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x = f ⟨i, hi⟩
      · subst x
        simp [B, hi, hj, hf]
      · simp [B, hi, hx]
  refine ⟨U * B, ?_⟩
  rw [gram, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U B, ← gram, hB, ← hspec]

private lemma gram_zero {n d : ℕ} {Y : Mat n d} (h : gram Y = 0) : Y = 0 := by
  ext i j
  have hi : Y i ⬝ᵥ Y i = 0 := by
    rw [← gram_apply, h, Matrix.zero_apply]
  exact congrFun (dotProduct_self_eq_zero.mp hi) j

private lemma unit_of_gram {k n d : ℕ} {A : Mat k n} {Y : Mat n d}
    (h : gramFeasible A (gram Y)) : Y ∈ unitSolutions d A := by
  constructor
  · apply gram_zero
    rw [gram, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A Y, ← gram, h.2.2, Matrix.zero_mul]
  · intro i
    rw [← gram_diag]
    exact h.2.1 i

private lemma counterexample :
    ∃ (k n d : ℕ) (A : Mat k n), 0 < n ∧ 0 < d ∧
      (∃ G, gramFeasible A G) ∧ solutions d A = ∅ := by
  let A : Mat 1 3 := of ![![1, 1, 1]]
  refine ⟨1, 3, 1, A, by decide, by decide, ?_, ?_⟩
  · let G : Mat 3 3 := of ![![1, -1/2, -1/2], ![-1/2, 1, -1/2], ![-1/2, -1/2, 1]]
    refine ⟨G, ?_, ?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun v ↦ ?_)
      · ext i j
        fin_cases i <;> fin_cases j <;> norm_num [G, IsHermitian]
      · simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1 - v 2), sq_nonneg (v 2 - v 0)]
    · intro i
      fin_cases i <;> norm_num [G]
    · ext i j
      fin_cases i; fin_cases j <;> norm_num [A, G, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ]
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro X hX
    obtain ⟨hX, s, hs, hsq⟩ := hX
    have hsum : X 0 0 + X 1 0 + X 2 0 = 0 := by
      simpa [A, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hX 0) 0
    have h0 : X 0 0 ^ 2 = s := by simpa using hsq 0
    have h1 : X 1 0 ^ 2 = s := by simpa using hsq 1
    have h2 : X 2 0 ^ 2 = s := by simpa using hsq 2
    have hz : X 2 0 = -(X 0 0 + X 1 0) := by linarith
    rw [hz] at h2
    have hxy : 2 * X 0 0 * X 1 0 = -s := by nlinarith
    have hss : 4 * s ^ 2 = s ^ 2 := by
      calc
        4 * s ^ 2 = 4 * (X 0 0 ^ 2) * (X 1 0 ^ 2) := by rw [h0, h1]; ring
        _ = (2 * X 0 0 * X 1 0) ^ 2 := by ring
        _ = s ^ 2 := by rw [hxy]; ring
    nlinarith [sq_pos_of_pos hs]


private abbrev Vec (d : ℕ) := Fin d → ℝ

private noncomputable def reflection {d : ℕ} (u : Vec d) : Mat d d :=
  1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u

private lemma dot_pos {d : ℕ} {u : Vec d} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hu

private lemma vecMul_reflection {d : ℕ} (u x : Vec d) :
    x ᵥ* reflection u = x - ((2 / (u ⬝ᵥ u)) * (x ⬝ᵥ u)) • u := by
  simp [reflection, vecMul_sub, vecMul_smul, vecMul_vecMulVec, smul_smul]

private lemma reflection_transpose {d : ℕ} (u : Vec d) :
    (reflection u)ᵀ = reflection u := by
  ext i j
  simp [reflection, vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm (u j) (u i)]

private lemma reflection_neg {d : ℕ} (u : Vec d) : reflection (-u) = reflection u := by
  ext i j
  simp [reflection, vecMulVec_apply]

private lemma reflection_action_eq {d : ℕ} (u x : Vec d) (h : x ⬝ᵥ u = 0) :
    x ᵥ* reflection u = x := by rw [vecMul_reflection, h, mul_zero, zero_smul, sub_zero]

private lemma reflection_action {d : ℕ} (x y : Vec d) (h : x ⬝ᵥ x = y ⬝ᵥ y)
    (hxy : x ≠ y) : x ᵥ* reflection (x - y) = y := by
  have hn := (dot_pos (sub_ne_zero.mpr hxy)).ne'
  have he : (x - y) ⬝ᵥ (x - y) = 2 * (x ⬝ᵥ (x - y)) := by
    simp only [sub_dotProduct, dotProduct_sub, h, dotProduct_comm y x]
    ring
  have hc : (2 / ((x - y) ⬝ᵥ (x - y))) * (x ⬝ᵥ (x - y)) = 1 := by
    field_simp
    exact he.symm
  rw [vecMul_reflection, hc, one_smul, sub_sub_cancel]

private lemma reflection_sq {d : ℕ} {u : Vec d} (hu : u ≠ 0) :
    reflection u * reflection u = 1 := by
  apply ext_iff_vecMul.mpr
  intro x
  rw [← vecMul_vecMul, vecMul_reflection u x, vecMul_reflection, vecMul_one]
  have h := (dot_pos hu).ne'
  have he : (2 / (u ⬝ᵥ u)) * ((x - ((2 / (u ⬝ᵥ u)) * (x ⬝ᵥ u)) • u) ⬝ᵥ u) =
      -((2 / (u ⬝ᵥ u)) * (x ⬝ᵥ u)) := by
    have hc : (2 / (u ⬝ᵥ u)) * (u ⬝ᵥ u) = 2 := div_mul_cancel₀ _ h
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    calc
      _ = (2 / (u ⬝ᵥ u)) * ((x ⬝ᵥ u) - (x ⬝ᵥ u) * ((2 / (u ⬝ᵥ u)) * (u ⬝ᵥ u))) := by ring
      _ = _ := by rw [hc]; ring
  rw [he, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma reflection_det {d : ℕ} {u : Vec d} (hu : u ≠ 0) :
    (reflection u).det = -1 := by
  let C : Matrix (Fin d) Unit ℝ := (2 / (u ⬝ᵥ u)) • replicateCol Unit u
  let D : Matrix Unit (Fin d) ℝ := replicateRow Unit u
  have hCD : C * D = (2 / (u ⬝ᵥ u)) • vecMulVec u u := by
    dsimp only [C, D]
    rw [smul_mul, vecMulVec_eq Unit]
  have hDC : (D * C) () () = 2 := by
    dsimp only [C, D]
    rw [Matrix.mul_smul, Matrix.smul_apply, replicateRow_mul_replicateCol_apply, smul_eq_mul]
    field_simp [(dot_pos hu).ne']
  rw [reflection, ← hCD, det_one_sub_mul_comm, det_unique]
  change ((1 : Matrix Unit Unit ℝ) - D * C) () () = -1
  rw [Matrix.sub_apply, one_apply_eq, hDC]
  norm_num

private def orth {d : ℕ} (s : ℝ) : Set (Mat d d) := {Q | Q * Qᵀ = 1 ∧ Q.det = s}

private lemma orth_one {d : ℕ} : (1 : Mat d d) ∈ orth 1 := by simp [orth]

private lemma orth_mul {d : ℕ} {a b : ℝ} {P Q : Mat d d}
    (hP : P ∈ orth a) (hQ : Q ∈ orth b) : P * Q ∈ orth (a * b) := by
  refine ⟨?_, by rw [det_mul, hP.2, hQ.2]⟩
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc P Q, hQ.1, Matrix.mul_one, hP.1]

private lemma reflection_mem {d : ℕ} {u : Vec d} (hu : u ≠ 0) :
    reflection u ∈ orth (-1) :=
  ⟨by rw [reflection_transpose, reflection_sq hu], reflection_det hu⟩

private lemma continuousOn_reflection {d : ℕ} :
    ContinuousOn (reflection (d := d)) {u | u ≠ 0} := by
  have hd : Continuous (fun u : Vec d ↦ u ⬝ᵥ u) := by
    unfold dotProduct
    fun_prop
  have hf : ContinuousOn (fun u : Vec d ↦ 2 / (u ⬝ᵥ u)) {u | u ≠ 0} :=
    continuousOn_const.div hd.continuousOn (fun _ hu ↦ (dot_pos hu).ne')
  have hm : Continuous (fun u : Vec d ↦ vecMulVec u u) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun u : Vec d ↦ u i * u j)
    fun_prop
  exact continuousOn_const.sub (hf.smul hm.continuousOn)

-- Changing the sign of a normal keeps the reflection fixed. After choosing the sign,
-- the sum of the normals lies in both open half-spaces and joins them by two segments.
private lemma reflection_join {d : ℕ} {u v : Vec d} (hu : u ≠ 0) (hv : v ≠ 0) :
    JoinedIn (orth (-1)) (reflection u) (reflection v) := by
  have join {x y z : Vec d} (hx : 0 < z ⬝ᵥ x) (hy : 0 < z ⬝ᵥ y) :
      JoinedIn (orth (-1)) (reflection x) (reflection y) := by
    have hc : Convex ℝ {w : Vec d | 0 < z ⬝ᵥ w} :=
      convex_halfSpace_gt ⟨dotProduct_add _, fun a b ↦ dotProduct_smul a z b⟩ 0
    have hn : {w : Vec d | 0 < z ⬝ᵥ w} ⊆ {w | w ≠ 0} := by
      intro w hw h
      simp [h] at hw
    exact (((hc.isPathConnected ⟨x, hx⟩).joinedIn x hx y hy).mono hn
      |>.map_continuousOn continuousOn_reflection).mono
        (by rintro _ ⟨w, hw, rfl⟩; exact reflection_mem hw)
  have join_nonneg {w : Vec d} (hw : w ≠ 0) (h : 0 ≤ u ⬝ᵥ w) :
      JoinedIn (orth (-1)) (reflection u) (reflection w) := by
    have h' : 0 ≤ w ⬝ᵥ u := by rwa [dotProduct_comm]
    refine (join (dot_pos hu) (z := u) (y := u + w) ?_).trans
      (join (z := w) ?_ (dot_pos hw))
    · rw [dotProduct_add]
      exact add_pos_of_pos_of_nonneg (dot_pos hu) h
    · rw [dotProduct_add]
      exact add_pos_of_nonneg_of_pos h' (dot_pos hw)
  by_cases h : 0 ≤ u ⬝ᵥ v
  · exact join_nonneg hv h
  · rw [← reflection_neg v]
    exact join_nonneg (neg_ne_zero.mpr hv) (by rw [dotProduct_neg]; linarith)

private lemma join_mul {d : ℕ} {a b : ℝ} {P P' Q Q' : Mat d d}
    (hP : JoinedIn (orth a) P P') (hQ : JoinedIn (orth b) Q Q') :
    JoinedIn (orth (a * b)) (P * Q) (P' * Q') :=
  (hP.mul hQ).mono (by rintro _ ⟨p, hp, q, hq, rfl⟩; exact orth_mul hp hq)

-- The difference of the next pair of rows is orthogonal to every row already aligned.
private lemma align_rows {n d : ℕ} (u : Vec d) (hu : u ≠ 0) (Y Z : Mat n d)
    (hg : gram Y = gram Z) :
    ∃ Q : Mat d d, (JoinedIn (orth 1) 1 Q ∨ JoinedIn (orth (-1)) (reflection u) Q) ∧ Y * Q = Z := by
  classical
  suffices h : ∀ s : Finset (Fin n), ∃ Q : Mat d d,
      (JoinedIn (orth 1) 1 Q ∨ JoinedIn (orth (-1)) (reflection u) Q) ∧
        ∀ i ∈ s, (Y * Q) i = Z i by
    obtain ⟨Q, hQ, he⟩ := h Finset.univ
    exact ⟨Q, hQ, Matrix.ext fun i j ↦ congrFun (he i (Finset.mem_univ i)) j⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Or.inl (JoinedIn.refl orth_one), by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Q, hQ, hrows⟩ := ih
    have horth : Q * Qᵀ = 1 := hQ.elim (fun h ↦ h.target_mem.1) (fun h ↦ h.target_mem.1)
    let W := Y * Q
    have hdot (a b : Fin n) : W a ⬝ᵥ W b = Z a ⬝ᵥ Z b := by
      change gram (Y * Q) a b = gram Z a b
      rw [gram_mul _ _ horth, hg]
    by_cases he : W i = Z i
    · refine ⟨Q, hQ, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact he
      · exact hrows j hj
    let v := W i - Z i
    have hv : v ≠ 0 := sub_ne_zero.mpr he
    have hpath := reflection_join hu hv
    refine ⟨Q * reflection v, ?_, ?_⟩
    · rcases hQ with hQ | hQ
      · exact Or.inr (by simpa using join_mul hQ hpath)
      · exact Or.inl (by simpa [reflection_sq hu] using join_mul hQ hpath)
    · intro j hj
      rw [← Matrix.mul_assoc, mul_apply_eq_vecMul]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact reflection_action _ _ (hdot j j) he
      · have hz : W j = Z j := hrows j hj
        rw [reflection_action_eq]
        · exact hz
        · change W j ⬝ᵥ (W i - Z i) = 0
          rw [dotProduct_sub, hdot, hz, sub_self]

private lemma orth_join {d : ℕ} (u : Vec d) (hu : u ≠ 0) {Q : Mat d d} (hQ : Q ∈ orth 1) :
    JoinedIn (orth 1) 1 Q := by
  have hg : gram (1 : Mat d d) = gram Q := by simpa [gram] using hQ.1.symm
  obtain ⟨P, hp, he⟩ := align_rows u hu 1 Q hg
  rw [Matrix.one_mul] at he
  subst P
  rcases hp with hp | hp
  · exact hp
  · have h := hp.target_mem.2
    rw [hQ.2] at h
    norm_num at h


private lemma kernel_of_minors {n d : ℕ} (Y : Mat n d) (hY : ∀ I, orient Y I = 0) :
    ∃ v : Vec d, v ≠ 0 ∧ Y *ᵥ v = 0 := by
  classical
  by_contra! h
  have hinj : Function.Injective Y.mulVecLin :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hv ↦ by
      by_contra hn
      exact h v hn hv)
  have hr : Y.rank = d := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hspan : Submodule.span ℝ (range Y.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_row, hr, Module.finrank_fin_fun]
  obtain ⟨ι, f, hf, hs, hli⟩ := exists_linearIndependent' ℝ Y.row
  let : Finite ι := Finite.of_injective f hf
  let : Fintype ι := Fintype.ofFinite ι
  have hc : Fintype.card (Fin d) = Fintype.card ι := by
    rw [← finrank_span_eq_card hli, hs, hspan, finrank_top, Module.finrank_fin_fun, Fintype.card_fin]
  let e : Fin d ≃ ι := Fintype.equivOfCardEq hc
  let I := f ∘ e
  have hL : LinearIndependent ℝ (Y.submatrix I id).row := hli.comp e e.injective
  have hdet := ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp hL)).ne_zero
  exact hdet (hY I)

private lemma same_orbit {n d : ℕ} {u : Vec d} (hu : u ≠ 0) {Y Z : Mat n d}
    (hg : gram Y = gram Z) (ho : orient Y = orient Z) :
    ∃ Q ∈ orth 1, Y * Q = Z := by
  obtain ⟨Q, hQ, hYZ⟩ := align_rows u hu Y Z hg
  rcases hQ with hp | hp
  · exact ⟨Q, hp.target_mem, hYZ⟩
  have hQ := hp.target_mem
  have hzero (I : Fin d → Fin n) : orient Y I = 0 := by
    have h := congrFun ho I
    rw [← hYZ, orient_mul, hQ.2] at h
    linarith
  -- A reflection in a kernel direction fixes all the rows and switches the determinant.
  obtain ⟨v, hv, hYv⟩ := kernel_of_minors Y hzero
  have hfix : Y * reflection v = Y := by
    ext i j
    rw [mul_apply_eq_vecMul, reflection_action_eq]
    exact congrFun hYv i
  refine ⟨reflection v * Q, ?_, ?_⟩
  · simpa using orth_mul (reflection_mem hv) hQ
  · exact (Matrix.mul_assoc Y (reflection v) Q).symm.trans
      ((congrArg (fun W : Mat n d ↦ W * Q) hfix).trans hYZ)

private noncomputable def gramMap {k n d : ℕ} (A : Mat k n) :
    unitSolutions d A → orientedGrams d A := fun Y ↦
  ⟨(gram Y.val, orient Y.val), by
    have hY : A * Y.val = 0 ∧ ∀ i, ∑ j, (Y.val i j) ^ 2 = 1 := Y.property
    refine ⟨⟨?_, ?_, ?_⟩, ?_, fun I J ↦ (gram_minor Y.val I J).symm⟩
    · simpa only [gram, conjTranspose_eq_transpose_of_trivial] using
        posSemidef_self_mul_conjTranspose Y.val
    · intro i
      change gram Y.val i i = 1
      rw [gram_diag, hY.2]
    · change A * gram Y.val = 0
      rw [gram, ← Matrix.mul_assoc, hY.1, Matrix.zero_mul]
    · exact (rank_mul_le_left _ _).trans Y.val.rank_le_width⟩

private lemma continuous_gramMap {k n d : ℕ} (A : Mat k n) :
    Continuous (gramMap (d := d) A) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · unfold gram
    fun_prop
  · apply continuous_pi
    intro I
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact continuous_subtype_val.matrix_elem (I i) j

private lemma gramMap_surj {k n d : ℕ} (A : Mat k n) {u : Vec d} (hu : u ≠ 0) :
    Function.Surjective (gramMap (d := d) A) := by
  classical
  intro v
  obtain ⟨hG, hr, hω⟩ := v.property
  obtain ⟨Y, hY⟩ := gram_factor hG.1 hr
  have hprod (I J) : v.val.2 I * v.val.2 J = orient Y I * orient Y J := by
    rw [hω, ← hY, gram_minor]
  have present {Z : Mat n d} (hZ : gram Z = v.val.1) (ho : orient Z = v.val.2) :
      ∃ z, gramMap A z = v := by
    refine ⟨⟨Z, unit_of_gram (hZ.symm ▸ hG)⟩, Subtype.ext (Prod.ext hZ ho)⟩
  by_cases h : ∃ I, orient Y I ≠ 0
  · obtain ⟨I, hI⟩ := h
    rcases mul_self_eq_mul_self_iff.mp (hprod I I) with hpos | hneg
    · apply present hY
      funext J
      have h := hprod I J
      rw [hpos] at h
      exact (mul_left_cancel₀ hI h).symm
    · have hR := reflection_mem hu
      apply present (Z := Y * reflection u) ((gram_mul _ _ hR.1).trans hY)
      funext J
      rw [orient_mul, hR.2, mul_neg_one]
      have h := hprod I J
      rw [hneg, neg_mul, ← mul_neg] at h
      exact (neg_eq_iff_eq_neg.mpr (mul_left_cancel₀ hI h).symm)
  · apply present hY
    funext J
    have hz : orient Y J = 0 := not_ne_iff.mp (fun hJ ↦ h ⟨J, hJ⟩)
    have h := hprod J J
    rw [hz, zero_mul, mul_eq_zero] at h
    exact hz.trans (h.elim id id).symm

private lemma gramMap_fiber {k n d : ℕ} (A : Mat k n) {u : Vec d} (hu : u ≠ 0)
    (v : orientedGrams d A) : IsConnected (gramMap A ⁻¹' {v}) := by
  obtain ⟨Y, hY⟩ := gramMap_surj A hu v
  have hmap (Q : orth (d := d) 1) :
      Y.val * Q.val ∈ unitSolutions d A := by
    apply unit_of_gram
    rw [gram_mul _ _ Q.property.1]
    exact (gramMap A Y).property.1
  let f (Q : orth (d := d) 1) : unitSolutions d A := ⟨Y.val * Q.val, hmap Q⟩
  have hf : Continuous f :=
    Continuous.subtype_mk (by fun_prop) _
  have hconn : IsPathConnected (orth (d := d) 1) :=
    ⟨1, orth_one, fun _ h ↦ orth_join u hu h⟩
  have he : range f = gramMap A ⁻¹' {v} := by
    ext Z
    constructor
    · rintro ⟨Q, rfl⟩
      change gramMap A (f Q) = v
      rw [← hY]
      apply Subtype.ext
      refine Prod.ext (gram_mul _ _ Q.property.1) ?_
      funext I
      change orient (Y.val * Q.val) I = orient Y.val I
      rw [orient_mul, Q.property.2, mul_one]
    · intro hZ
      have h : gramMap A Y = gramMap A Z := hY.trans hZ.symm
      have hg := congrArg (fun X : orientedGrams d A ↦ X.val.1) h
      have ho := congrArg (fun X : orientedGrams d A ↦ X.val.2) h
      obtain ⟨Q, hQ, h⟩ := same_orbit hu hg ho
      exact ⟨⟨Q, hQ⟩, Subtype.ext h⟩
  rw [← he, ← image_univ]
  let := isPathConnected_iff_pathConnectedSpace.mp hconn
  exact (isPathConnected_univ.image hf).isConnected

private lemma compact_unitSolutions {k n d : ℕ} (A : Mat k n) :
    IsCompact (unitSolutions d A) := by
  have hc : IsClosed (unitSolutions d A) := by
    have he : unitSolutions d A = {Y : Mat n d | A * Y = 0} ∩
        ⋂ i : Fin n, {Y : Mat n d | ∑ j, (Y i j) ^ 2 = 1} := by
      ext Y
      simp [unitSolutions]
    rw [he]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_eq (by
        exact continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).pow 2)
        continuous_const)
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset hc ?_
  intro Y hY i j
  have hy : (Y i j) ^ 2 ≤ 1 := by
    exact (Finset.single_le_sum (fun k _ ↦ sq_nonneg (Y i k)) (Finset.mem_univ j)).trans
      (le_of_eq (hY.2 i))
  constructor <;> nlinarith

private lemma unit_equiv {k n d : ℕ} (A : Mat k n) (hd : 0 < d) :
    Nonempty (ConnectedComponents (unitSolutions d A) ≃ ConnectedComponents (orientedGrams d A)) := by
  let u : Vec d := fun _ ↦ 1
  have hu : u ≠ 0 := by
    intro h
    have h' := congrFun h (⟨0, hd⟩ : Fin d)
    norm_num [u] at h'
  let := isCompact_iff_compactSpace.mp (compact_unitSolutions (d := d) A)
  have hc := continuous_gramMap (d := d) A
  have hq := (hc.isClosedMap.isQuotientMap hc (gramMap_surj A hu)).isCoinducing
  exact ⟨Equiv.ofBijective _ (hq.connectedComponentsMap_bijective (gramMap_fiber A hu))⟩


private lemma sum_smul_sq {n d : ℕ} (r : ℝ) (Y : Mat n d) (i : Fin n) :
    ∑ j, ((r • Y) i j) ^ 2 = r ^ 2 * ∑ j, (Y i j) ^ 2 := by
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private noncomputable def radius {k n d : ℕ} {A : Mat k n} (hn : 0 < n)
    (X : solutions d A) : ℝ :=
  Real.sqrt (∑ j, (X.val ⟨0, hn⟩ j) ^ 2)

private lemma radius_spec {k n d : ℕ} {A : Mat k n} (hn : 0 < n) (X : solutions d A) :
    0 < radius hn X ∧ ∀ i, ∑ j, (X.val i j) ^ 2 = (radius hn X) ^ 2 := by
  obtain ⟨_, s, hs, he⟩ := X.property
  rw [radius, he]
  exact ⟨Real.sqrt_pos.2 hs, fun i ↦ (he i).trans (Real.sq_sqrt hs.le).symm⟩

private noncomputable def normalize {k n d : ℕ} {A : Mat k n} (hn : 0 < n)
    (X : solutions d A) : unitSolutions d A := by
  have hX : A * X.val = 0 := X.property.1
  have hr := radius_spec hn X
  refine ⟨(radius hn X)⁻¹ • X.val, ?_, fun i ↦ ?_⟩
  · rw [Matrix.mul_smul, hX, smul_zero]
  · rw [sum_smul_sq, hr.2, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.1.ne')]

private def scale {k n d : ℕ} {A : Mat k n} (r : Ioi (0 : ℝ)) (Y : unitSolutions d A) :
    solutions d A := by
  have hY : A * Y.val = 0 ∧ ∀ i, ∑ j, (Y.val i j) ^ 2 = 1 := Y.property
  refine ⟨r.val • Y.val, ?_, r.val ^ 2, sq_pos_of_pos r.property, fun i ↦ ?_⟩
  · rw [Matrix.mul_smul, hY.1, smul_zero]
  · rw [sum_smul_sq, hY.2, mul_one]

private lemma normalize_scale {k n d : ℕ} {A : Mat k n} (hn : 0 < n)
    (r : Ioi (0 : ℝ)) (Y : unitSolutions d A) : normalize hn (scale r Y) = Y := by
  have hY : ∀ i, ∑ j, (Y.val i j) ^ 2 = 1 := Y.property.2
  have h : radius hn (scale r Y) = r.val := by
    change Real.sqrt (∑ j, ((r.val • Y.val) ⟨0, hn⟩ j) ^ 2) = r.val
    rw [sum_smul_sq, hY, mul_one, Real.sqrt_sq (le_of_lt r.property)]
  apply Subtype.ext
  change (radius hn (scale r Y))⁻¹ • (r.val • Y.val) = Y.val
  rw [h, smul_smul, inv_mul_cancel₀ (ne_of_gt r.property), one_smul]

private lemma continuous_normalize {k n d : ℕ} {A : Mat k n} (hn : 0 < n) :
    Continuous (normalize (d := d) (A := A) hn) := by
  have hc : Continuous (radius (d := d) (A := A) hn) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ ↦
      ((continuous_subtype_val : Continuous (Subtype.val : solutions d A → Mat n d)).matrix_elem
        ⟨0, hn⟩ j).pow 2)
  exact Continuous.subtype_mk
    ((hc.inv₀ fun X ↦ (radius_spec hn X).1.ne').smul continuous_subtype_val) _

private lemma normalize_fiber {k n d : ℕ} {A : Mat k n} (hn : 0 < n)
    (Y : unitSolutions d A) : IsConnected (normalize hn ⁻¹' {Y}) := by
  have he : range (fun r : Ioi (0 : ℝ) ↦ scale r Y) = normalize hn ⁻¹' {Y} := by
    ext X
    constructor
    · rintro ⟨r, rfl⟩
      exact normalize_scale hn r Y
    · intro h
      change normalize hn X = Y at h
      refine ⟨⟨radius hn X, (radius_spec hn X).1⟩, ?_⟩
      rw [← h]
      apply Subtype.ext
      change radius hn X • ((radius hn X)⁻¹ • X.val) = X.val
      rw [smul_smul, mul_inv_cancel₀ (radius_spec hn X).1.ne', one_smul]
  rw [← he, ← image_univ]
  let := isConnected_iff_connectedSpace.mp (isConnected_Ioi (a := (0 : ℝ)))
  exact isConnected_univ.image _ (Continuous.subtype_mk (by fun_prop) _).continuousOn

private lemma normalize_equiv {k n d : ℕ} (A : Mat k n) (hn : 0 < n) :
    Nonempty (ConnectedComponents (solutions d A) ≃ ConnectedComponents (unitSolutions d A)) := by
  let f := normalize (d := d) (A := A) hn
  let g := scale (d := d) (A := A) ⟨1, by exact zero_lt_one' ℝ⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  -- The unit-scale section recovers closed sets from their preimages under normalization.
  have hq : Topology.IsCoinducing f := by
    apply Topology.isCoinducing_iff_isClosed.mpr
    intro s
    refine ⟨fun hs ↦ ?_, fun hs ↦ hs.preimage (continuous_normalize hn)⟩
    have h : g ⁻¹' (f ⁻¹' s) = s := by
      ext Y
      change f (g Y) ∈ s ↔ Y ∈ s
      have hy : f (g Y) = Y := normalize_scale hn _ Y
      rw [hy]
    rw [← h]
    exact hs.preimage hg
  exact ⟨Equiv.ofBijective _ (hq.connectedComponentsMap_bijective (normalize_fiber hn))⟩

private theorem component_equiv {k n d : ℕ} (A : Mat k n) (hn : 0 < n) (hd : 0 < d) :
    Nonempty (ConnectedComponents (solutions d A) ≃ ConnectedComponents (orientedGrams d A)) := by
  obtain ⟨e⟩ := normalize_equiv (d := d) A hn
  obtain ⟨f⟩ := unit_equiv A hd
  exact ⟨e.trans f⟩

end OMA.P_mo_497272

theorem OMA.solution : type_of% @OMA.S_mo_497272.main := by
  exact ⟨fun _ _ _ A hn hd ↦ OMA.P_mo_497272.component_equiv A hn hd,
    OMA.P_mo_497272.counterexample⟩

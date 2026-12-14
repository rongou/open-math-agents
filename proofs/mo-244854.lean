import OMAStatements.S_mo_244854
-- Credit: @dynamicwebpaige

namespace MO244854_Part1


open Matrix Polynomial Filter Topology

open OMA.S_mo_244854 (eigenvalueModulus)

/-- Spectral radius of a complex matrix, defined directly from sorted root moduli. -/
noncomputable def specRad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((M.charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)).getD 0 0

lemma charpoly_splits {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : M.charpoly.Splits :=
  IsAlgClosed.splits M.charpoly

lemma card_roots_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.charpoly.roots.card = n := by
  rw [← (charpoly_splits M).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

lemma specRad_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ specRad M := by
  unfold specRad
  set L := (M.charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  cases hL : L with
  | nil => simp
  | cons a t =>
    simp only [List.getD_cons_zero]
    have ha : a ∈ L := hL ▸ List.mem_cons_self
    rw [Multiset.mem_sort, Multiset.mem_map] at ha
    rcases ha with ⟨z, _, rfl⟩
    exact norm_nonneg z

lemma norm_le_specRad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {z : ℂ}
    (hz : z ∈ M.charpoly.roots) : ‖z‖ ≤ specRad M := by
  unfold specRad
  set s := M.charpoly.roots.map (fun w : ℂ => ‖w‖)
  have hmem : ‖z‖ ∈ s.sort (· ≥ ·) := by
    rw [Multiset.mem_sort]
    exact Multiset.mem_map_of_mem _ hz
  have hpair : (s.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort s (· ≥ ·)
  cases hL : s.sort (· ≥ ·) with
  | nil => rw [hL] at hmem; simp at hmem
  | cons a t =>
    simp only [List.getD_cons_zero]
    rw [hL] at hmem hpair
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpair).1 _ ht

lemma exists_root_norm_eq_specRad {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z ∈ M.charpoly.roots, ‖z‖ = specRad M := by
  unfold specRad
  set s := M.charpoly.roots.map (fun w : ℂ => ‖w‖)
  have hlen : (s.sort (· ≥ ·)).length = n := by
    rw [Multiset.length_sort, Multiset.card_map, card_roots_charpoly]
  cases hL : s.sort (· ≥ ·) with
  | nil => rw [hL] at hlen; simp at hlen; omega
  | cons a t =>
    simp only [List.getD_cons_zero]
    have ha : a ∈ s.sort (· ≥ ·) := hL ▸ List.mem_cons_self
    rw [Multiset.mem_sort, Multiset.mem_map] at ha
    exact ha

lemma specRad_eq_of_charpoly_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : A.charpoly = B.charpoly) : specRad A = specRad B := by
  simp [specRad, h]

lemma specRad_mul_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    specRad (A * B) = specRad (B * A) :=
  specRad_eq_of_charpoly_eq (Matrix.charpoly_mul_comm A B)

lemma charpoly_conj {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hQP : Q * P = 1) (M : Matrix (Fin n) (Fin n) ℂ) :
    (P * M * Q).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]

lemma specRad_conj {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hQP : Q * P = 1) (M : Matrix (Fin n) (Fin n) ℂ) :
    specRad (P * M * Q) = specRad M :=
  specRad_eq_of_charpoly_eq (charpoly_conj hQP M)

lemma det_scalar_sub_eq_zero_of_root {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {μ : ℂ}
    (hμ : μ ∈ M.charpoly.roots) : (Matrix.scalar (Fin n) μ - M).det = 0 := by
  have hroot : M.charpoly.IsRoot μ := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hμ
  have heval : (Polynomial.evalRingHom μ) M.charpoly = 0 := Polynomial.IsRoot.def.mp hroot
  rw [Matrix.charpoly, RingHom.map_det] at heval
  have hmap : (Polynomial.evalRingHom μ).mapMatrix (Matrix.charmatrix M) =
      Matrix.scalar (Fin n) μ - M := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_C]
    split_ifs <;> simp
  rwa [hmap] at heval

/-- Upper-triangular predicate on square matrices indexed by `Fin n`. -/
def IsUpperTri {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j : Fin n, j < i → U i j = 0

/-- Every complex square matrix is similar to an upper-triangular matrix. -/
theorem exists_conj_upperTri {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (P Q U : Matrix (Fin n) (Fin n) ℂ),
      P * Q = 1 ∧ Q * P = 1 ∧ P * M * Q = U ∧ IsUpperTri U := by
  induction n with
  | zero =>
    exact ⟨1, 1, M, by simp, by simp, by simp, fun i => Fin.elim0 i⟩
  | succ k ih =>
    have hcard : M.charpoly.roots.card = k + 1 := card_roots_charpoly M
    have hne : M.charpoly.roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero hne
    have hdet : (Matrix.scalar (Fin (k + 1)) μ - M).det = 0 :=
      det_scalar_sub_eq_zero_of_root M hμ
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_eig : M.mulVec v = μ • v := by
      have hsub := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv_eq)
      simpa [mulVec_diagonal] using hsub.symm
    obtain ⟨i₀, hvi0⟩ := Function.ne_iff.mp hv_ne
    let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
    let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      Matrix.of fun i j => if j = 0 then v i else if i = σ j then 1 else 0
    have hB_det : B.det ≠ 0 := by
      let B' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := B.submatrix σ id
      have hdet_eq : B'.det = Equiv.Perm.sign σ * B.det := Matrix.det_permute σ B
      have hB'_tri : B'.transpose.BlockTriangular id := by
        intro i j hij
        change B (σ j) i = 0
        have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hij)
        simp only [B, Matrix.of_apply, hi, ↓reduceIte]
        have hne_ji : σ j ≠ σ i := fun h => ne_of_lt hij (σ.injective h)
        simp [hne_ji]
      have hB'_det : B'.det = ∏ i : Fin (k + 1), B' i i := by
        rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hB'_tri]
        rfl
      have hprod : ∏ i : Fin (k + 1), B' i i = v i₀ := by
        rw [Fin.prod_univ_succ]
        have h0 : B' 0 0 = v i₀ := by simp [B', B, σ]
        have hrest : ∀ j : Fin k, B' j.succ j.succ = 1 := fun j => by
          simp [B', B, Fin.succ_ne_zero]
        simp [h0, hrest]
      rw [hB'_det, hprod] at hdet_eq
      intro h0
      rw [h0, mul_zero] at hdet_eq
      exact hvi0 hdet_eq
    have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hB_det
    let Binv : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := B⁻¹
    have hBBinv : B * Binv = 1 := Matrix.mul_nonsing_inv B hB_unit
    have hBinvB : Binv * B = 1 := Matrix.nonsing_inv_mul B hB_unit
    let M1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Binv * M * B
    have hM1_col0 : ∀ i : Fin (k + 1), M1 i 0 = if i = 0 then μ else 0 := by
      have hBe0 : B.mulVec (Pi.single 0 1) = v := by
        ext i
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hM1e0 : M1.mulVec (Pi.single 0 1) = μ • Pi.single 0 1 := by
        calc M1.mulVec (Pi.single 0 1)
            = ((Binv * M) * B).mulVec (Pi.single 0 1) := rfl
          _ = (Binv * M).mulVec (B.mulVec (Pi.single 0 1)) := by rw [Matrix.mulVec_mulVec]
          _ = Binv.mulVec (M.mulVec v) := by rw [hBe0, Matrix.mulVec_mulVec]
          _ = Binv.mulVec (μ • v) := by rw [hv_eig]
          _ = μ • Binv.mulVec (B.mulVec (Pi.single 0 1)) := by rw [Matrix.mulVec_smul, hBe0]
          _ = μ • (Binv * B).mulVec (Pi.single 0 1) := by rw [Matrix.mulVec_mulVec]
          _ = μ • Pi.single 0 1 := by rw [hBinvB, Matrix.one_mulVec]
      intro i
      have hi := congr_fun hM1e0 i
      have hcol : M1.mulVec (Pi.single 0 1) i = M1 i 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ 0) h
      rw [hcol] at hi
      simpa [Pi.single_apply] using hi
    let M2 : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => M1 i.succ j.succ
    obtain ⟨P2, Q2, U2, hP2Q2, hQ2P2, hPMQ2, hU2⟩ := ih M2
    let liftMat : Matrix (Fin k) (Fin k) ℂ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
      fun X => Matrix.of fun i j =>
        Fin.cases (Fin.cases 1 (fun _ => 0) j)
          (fun i' => Fin.cases 0 (fun j' => X i' j') j) i
    have hlift_mul : ∀ X Y : Matrix (Fin k) (Fin k) ℂ,
        liftMat X * liftMat Y = liftMat (X * Y) := by
      intro X Y
      ext i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
      · intro j'; simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
      · intro i'; simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
      · intro i' j'; simp [liftMat, Matrix.mul_apply, Fin.sum_univ_succ]
    have hlift_one : liftMat 1 = 1 := by
      ext i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · simp [liftMat]
      · intro j'; simp [liftMat, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero j')]
      · intro i'; simp [liftMat, Matrix.one_apply, Fin.succ_ne_zero i']
      · intro i' j'; simp [liftMat, Matrix.one_apply]
    let P := liftMat P2 * Binv
    let Q := B * liftMat Q2
    have hPQ : P * Q = 1 := by
      calc P * Q = liftMat P2 * (Binv * B) * liftMat Q2 := by simp [P, Q, Matrix.mul_assoc]
        _ = liftMat P2 * liftMat Q2 := by rw [hBinvB, Matrix.mul_one]
        _ = liftMat (P2 * Q2) := hlift_mul P2 Q2
        _ = 1 := by rw [hP2Q2, hlift_one]
    have hQP : Q * P = 1 := by
      calc Q * P = B * (liftMat Q2 * liftMat P2) * Binv := by simp [P, Q, Matrix.mul_assoc]
        _ = B * liftMat (Q2 * P2) * Binv := by rw [hlift_mul]
        _ = B * Binv := by rw [hQ2P2, hlift_one, Matrix.mul_one]
        _ = 1 := hBBinv
    let U := P * M * Q
    have hU_eq : U = liftMat P2 * M1 * liftMat Q2 := by
      simp [U, P, Q, M1, Matrix.mul_assoc]
    have hU_tri : IsUpperTri U := by
      intro i j
      rw [hU_eq]
      refine Fin.cases ?_ ?_ i
      · intro hij; exact absurd hij (Fin.not_lt_zero j)
      · intro i'
        refine Fin.cases ?_ ?_ j
        · intro _
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftMat, Matrix.of_apply,
            Fin.cases_zero, Fin.cases_succ, mul_one, mul_zero, zero_mul, zero_add]
          have hcol0 : ∑ r : Fin k, P2 i' r * M1 r.succ 0 = 0 := by
            refine Finset.sum_eq_zero fun r _ => ?_
            rw [hM1_col0 r.succ]
            simp [Fin.succ_ne_zero]
          simp [hcol0]
        · intro j' hij
          have hlt : j' < i' := Fin.succ_lt_succ_iff.mp hij
          have hentry : (liftMat P2 * M1 * liftMat Q2) i'.succ j'.succ = (P2 * M2 * Q2) i' j' := by
            simp only [Matrix.mul_apply, Fin.sum_univ_succ, liftMat, Matrix.of_apply,
              Fin.cases_zero, Fin.cases_succ, mul_zero, zero_mul, zero_add, M2]
          rw [hentry, hPMQ2]
          exact hU2 i' j' hlt
    exact ⟨P, Q, U, hPQ, hQP, rfl, hU_tri⟩

lemma charpoly_of_isUpperTri {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUpperTri U) :
    U.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (U i i)) := by
  have hbt : (Matrix.charmatrix U).BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.charmatrix, Matrix.scalar_apply, hne, hU i j hij]
  rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular hbt]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Matrix.charmatrix, Matrix.scalar_apply]

lemma roots_of_isUpperTri {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUpperTri U) :
    U.charpoly.roots = Finset.univ.val.map (fun i : Fin n => U i i) := by
  rw [charpoly_of_isUpperTri hU]
  have hne : (∏ i : Fin n, (Polynomial.X - Polynomial.C (U i i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (U i i)
  rw [Polynomial.roots_prod _ _ hne]
  simp [Polynomial.roots_X_sub_C]

lemma isUpperTri_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUpperTri A) (hB : IsUpperTri B) : IsUpperTri (A * B) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hij (le_of_not_gt hki)
    rw [hB k j hjk, mul_zero]

lemma isUpperTri_mul_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUpperTri A) (hB : IsUpperTri B) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hA i k hlt, zero_mul]
    · rw [hB k i hgt, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma isUpperTri_pow {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUpperTri U) (k : ℕ) :
    IsUpperTri (U ^ k) ∧ ∀ i : Fin n, (U ^ k) i i = (U i i) ^ k := by
  induction k with
  | zero =>
    refine ⟨fun i j hij => ?_, fun i => by simp⟩
    simp [ne_of_gt hij]
  | succ m ih =>
    rw [pow_succ]
    refine ⟨isUpperTri_mul ih.1 hU, fun i => ?_⟩
    rw [isUpperTri_mul_diag ih.1 hU i, ih.2 i, pow_succ]

lemma specRad_of_isUpperTri {n : ℕ} (hn : 0 < n) {U : Matrix (Fin n) (Fin n) ℂ} (hU : IsUpperTri U) :
    specRad U = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖U i i‖) := by
  apply le_antisymm
  · obtain ⟨z, hz, hzn⟩ := exists_root_norm_eq_specRad hn U
    rw [← hzn]
    rw [roots_of_isUpperTri hU, Multiset.mem_map] at hz
    rcases hz with ⟨i, _, rfl⟩
    exact Finset.le_sup' (fun i : Fin n => ‖U i i‖) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ => ?_
    apply norm_le_specRad U
    rw [roots_of_isUpperTri hU]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)

lemma conj_pow {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℂ} (hQP : Q * P = 1)
    (M : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 0 < k) :
    P * M ^ k * Q = (P * M * Q) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [pow_succ, pow_succ, ← ih hm]
      calc P * (M ^ m * M) * Q
          = P * M ^ m * (Q * P) * M * Q := by rw [hQP, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = (P * M ^ m * Q) * (P * M * Q) := by simp [Matrix.mul_assoc]

lemma specRad_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 0 < k) :
    specRad (M ^ k) = specRad M ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [specRad, zero_pow (Nat.ne_of_gt hk)]
  · obtain ⟨P, Q, U, _, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
    have hpow : P * M ^ k * Q = U ^ k := by rw [conj_pow hQP M hk, hPMQ]
    rw [← specRad_conj hQP (M ^ k), hpow, ← specRad_conj hQP M, hPMQ]
    rw [specRad_of_isUpperTri hn (isUpperTri_pow hU k).1, specRad_of_isUpperTri hn hU]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      rw [(isUpperTri_pow hU k).2 i, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (Finset.le_sup' (fun j : Fin n => ‖U j j‖) (Finset.mem_univ i)) k
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n => ‖U i i‖)
      rw [hi₀]
      have hle := Finset.le_sup' (fun i : Fin n => ‖(U ^ k) i i‖) (Finset.mem_univ i₀)
      rwa [(isUpperTri_pow hU k).2 i₀, norm_pow] at hle

lemma specRad_smul {n : ℕ} (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    specRad (c • M) = ‖c‖ * specRad M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [specRad]
  · obtain ⟨P, Q, U, _, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
    have hsmul : P * (c • M) * Q = c • U := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hPMQ]
    have hcU : IsUpperTri (c • U) := fun i j hij => by simp [hU i j hij]
    rw [← specRad_conj hQP (c • M), hsmul, ← specRad_conj hQP M, hPMQ]
    rw [specRad_of_isUpperTri hn hcU, specRad_of_isUpperTri hn hU]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin n => ‖U j j‖) (Finset.mem_univ i)) (norm_nonneg c)
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun i : Fin n => ‖U i i‖)
      rw [hi₀]
      have hle := Finset.le_sup' (fun i : Fin n => ‖(c • U) i i‖) (Finset.mem_univ i₀)
      simpa [norm_mul] using hle

lemma trace_eq_sum_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.trace = M.charpoly.roots.sum := by
  obtain ⟨P, Q, U, _, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
  have htr : U.trace = M.trace := by
    rw [← hPMQ, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [← htr, ← charpoly_conj hQP M, hPMQ, roots_of_isUpperTri hU]
  simp [Matrix.trace, Finset.sum]

lemma norm_trace_le_mul_specRad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M.trace‖ ≤ (n : ℝ) * specRad M := by
  obtain ⟨P, Q, U, _, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
  have htr : M.trace = ∑ i : Fin n, U i i := by
    rw [← Matrix.one_mul M, ← hQP, Matrix.mul_assoc, Matrix.trace_mul_comm, hPMQ]
    rfl
  rw [htr, ← specRad_conj hQP M, hPMQ]
  calc ‖∑ i : Fin n, U i i‖
      ≤ ∑ i : Fin n, ‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, specRad U := Finset.sum_le_sum fun i _ => by
        apply norm_le_specRad U
        rw [roots_of_isUpperTri hU]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    _ = (n : ℝ) * specRad U := by simp

lemma det_eq_prod_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    M.det = M.charpoly.roots.prod := by
  obtain ⟨P, Q, U, _, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
  have hdet : U.det = M.det := by
    rw [← hPMQ, Matrix.det_mul, Matrix.det_mul, mul_comm (P.det * M.det), ← mul_assoc,
      ← Matrix.det_mul, hQP, Matrix.det_one, one_mul]
  have hbt : U.BlockTriangular id := fun i j hij => hU i j hij
  rw [← hdet, ← charpoly_conj hQP M, hPMQ, roots_of_isUpperTri hU,
    Matrix.det_of_isUpperTriangular hbt]
  simp [Finset.prod]

/-- Entrywise l1 norm on complex matrices. -/
noncomputable def matNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖

lemma matNorm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ matNorm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_entry_le_matNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ matNorm M := by
  calc ‖M i j‖ ≤ ∑ j' : Fin n, ‖M i j'‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i' : Fin n, ∑ j' : Fin n, ‖M i' j'‖ :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma matNorm_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matNorm (A * B) ≤ matNorm A * matNorm B := by
  unfold matNorm
  calc ∑ i, ∑ j, ‖(A * B) i j‖
      ≤ ∑ i, ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
    _ = ∑ k, (∑ i, ‖A i k‖) * (∑ j, ‖B k j‖) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ ≤ ∑ k, (∑ i, ∑ k', ‖A i k'‖) * (∑ j, ‖B k j‖) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        exact Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    _ = (∑ i, ∑ k', ‖A i k'‖) * (∑ k, ∑ j, ‖B k j‖) := by rw [← Finset.mul_sum]

/-- Row-sum operator norm (l_infinity) on matrices. -/
noncomputable def opNormInf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  if hn : 0 < n then
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => ∑ j : Fin n, ‖M i j‖)
  else 0

lemma opNormInf_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ opNormInf M := by
  unfold opNormInf
  split_ifs with hn
  · exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.le_sup' (fun i : Fin n => ∑ j : Fin n, ‖M i j‖) (Finset.mem_univ ⟨0, hn⟩))
  · exact le_rfl

lemma row_sum_le_opNormInf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    ∑ j : Fin n, ‖M i j‖ ≤ opNormInf M := by
  have hn : 0 < n := Fin.pos i
  simp only [opNormInf, hn, ↓reduceDIte]
  exact Finset.le_sup' (fun i' : Fin n => ∑ j : Fin n, ‖M i' j‖) (Finset.mem_univ i)

lemma opNormInf_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    opNormInf (A * B) ≤ opNormInf A * opNormInf B := by
  unfold opNormInf
  split_ifs with hn
  · refine Finset.sup'_le _ _ fun i _ => ?_
    calc ∑ j, ‖(A * B) i j‖
        ≤ ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.mul_apply]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_mul])
      _ = ∑ k, ‖A i k‖ * (∑ j, ‖B k j‖) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
      _ ≤ ∑ k, ‖A i k‖ * (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun i' : Fin n => ∑ j : Fin n, ‖B i' j‖)) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun i' : Fin n => ∑ j : Fin n, ‖B i' j‖) (Finset.mem_univ k))
            (norm_nonneg _)
      _ = (∑ k, ‖A i k‖) * _ := by rw [← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun i' : Fin n => ∑ j : Fin n, ‖A i' j‖) (Finset.mem_univ i))
            (le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (Finset.le_sup' (fun i' : Fin n => ∑ j : Fin n, ‖B i' j‖) (Finset.mem_univ ⟨0, hn⟩)))
  · simp

lemma opNormInf_pow_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : 0 < k) :
    opNormInf (M ^ k) ≤ opNormInf M ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [pow_succ, pow_succ]
      exact (opNormInf_mul (M ^ m) M).trans
        (mul_le_mul_of_nonneg_right (ih hm) (opNormInf_nonneg M))

lemma matNorm_le_mul_opNormInf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    matNorm M ≤ (n : ℝ) * opNormInf M := by
  calc matNorm M = ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖ := rfl
    _ ≤ ∑ _i : Fin n, opNormInf M := Finset.sum_le_sum fun i _ => row_sum_le_opNormInf M i
    _ = (n : ℝ) * opNormInf M := by simp

lemma specRad_le_opNormInf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    specRad M ≤ opNormInf M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [specRad, opNormInf]
  · obtain ⟨μ, hμ, hμn⟩ := exists_root_norm_eq_specRad hn M
    rw [← hμn]
    have hdet : (Matrix.scalar (Fin n) μ - M).det = 0 := det_scalar_sub_eq_zero_of_root M hμ
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_eig : M.mulVec v = μ • v := by
      have hsub := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv_eq)
      simpa [mulVec_diagonal] using hsub.symm
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun i : Fin n => ‖v i‖)
    have hvi0_pos : 0 < ‖v i₀‖ := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
      have hle : ‖v j‖ ≤ ‖v i₀‖ := by
        rw [← hi₀]
        exact Finset.le_sup' (fun i : Fin n => ‖v i‖) (Finset.mem_univ j)
      exact lt_of_lt_of_le (norm_pos_iff.mpr hj) hle
    have hstep : ‖μ‖ * ‖v i₀‖ ≤ opNormInf M * ‖v i₀‖ := by
      calc ‖μ‖ * ‖v i₀‖ = ‖(μ • v) i₀‖ := by simp
        _ = ‖(M.mulVec v) i₀‖ := by rw [hv_eig]
        _ = ‖∑ j, M i₀ j * v j‖ := rfl
        _ ≤ ∑ j, ‖M i₀ j‖ * ‖v j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_mul])
        _ ≤ ∑ j, ‖M i₀ j‖ * ‖v i₀‖ := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [← hi₀]
            exact Finset.le_sup' (fun i : Fin n => ‖v i‖) (Finset.mem_univ j)
        _ = (∑ j, ‖M i₀ j‖) * ‖v i₀‖ := by rw [← Finset.sum_mul]
        _ ≤ opNormInf M * ‖v i₀‖ :=
            mul_le_mul_of_nonneg_right (row_sum_le_opNormInf M i₀) (norm_nonneg _)
    exact le_of_mul_le_mul_right hstep hvi0_pos

lemma specRad_le_matNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    specRad M ≤ matNorm M := by
  refine (specRad_le_opNormInf M).trans ?_
  unfold opNormInf
  split_ifs with hn
  · refine Finset.sup'_le _ _ fun i _ => ?_
    exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  · exact matNorm_nonneg M

/-- Gelfand's upper bound: for every `ε > 0`, `matNorm (M ^ k) ≤ C * (specRad M + ε) ^ k`. -/
theorem exists_matNorm_pow_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → matNorm (M ^ k) ≤ C * (specRad M + ε) ^ k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_lt_one, fun k _ => ?_⟩
    simp [matNorm, specRad]
    exact pow_nonneg hε.le k
  · obtain ⟨P, Q, U, hPQ, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
    let B : ℝ := matNorm U + 1
    have hB : 0 < B := by linarith [matNorm_nonneg U]
    let δ : ℝ := min 1 (ε / B)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hB)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le : δ ≤ ε / B := min_le_right _ _
    let dvec : Fin n → ℂ := fun i => (δ : ℂ) ^ (i : ℕ)
    have hdvec_ne : ∀ i : Fin n, dvec i ≠ 0 := fun i =>
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hδ_pos.ne')
    let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal dvec
    let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (dvec i)⁻¹)
    have hDDinv : D * Dinv = 1 := by
      ext i j
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · exact mul_inv_cancel₀ (hdvec_ne i)
      · rfl
    have hDinvD : Dinv * D = 1 := by
      ext i j
      simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with h
      · exact inv_mul_cancel₀ (hdvec_ne i)
      · rfl
    let V : Matrix (Fin n) (Fin n) ℂ := Dinv * U * D
    have hV_entry : ∀ i j : Fin n, V i j = (dvec i)⁻¹ * U i j * dvec j := by
      intro i j
      simp [V, D, Dinv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hV_norm : opNormInf V ≤ specRad M + ε := by
      simp only [opNormInf, hn, ↓reduceDIte]
      refine Finset.sup'_le _ _ fun i _ => ?_
      have hsplit : ∑ j : Fin n, ‖V i j‖ = ‖V i i‖ + ∑ j ∈ Finset.univ.erase i, ‖V i j‖ :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
      rw [hsplit]
      have hdiag : ‖V i i‖ ≤ specRad M := by
        have hVii : V i i = U i i := by
          rw [hV_entry i i, mul_comm ((dvec i)⁻¹) (U i i), mul_assoc,
            inv_mul_cancel₀ (hdvec_ne i), mul_one]
        rw [hVii, ← specRad_conj hQP M, hPMQ]
        apply norm_le_specRad U
        rw [roots_of_isUpperTri hU]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      have hoff : ∑ j ∈ Finset.univ.erase i, ‖V i j‖ ≤ ε := by
        calc ∑ j ∈ Finset.univ.erase i, ‖V i j‖
            ≤ ∑ j ∈ Finset.univ.erase i, δ * ‖U i j‖ := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hne_ji : j ≠ i := (Finset.mem_erase.mp hj).1
              rcases lt_or_gt_of_ne hne_ji with hlt | hgt
              · rw [hV_entry i j, hU i j hlt, mul_zero, zero_mul, norm_zero, mul_zero]
              · have hVij : V i j = (δ : ℂ) ^ ((j : ℕ) - (i : ℕ)) * U i j := by
                  rw [hV_entry i j]
                  have hsub : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) :=
                    Nat.add_sub_of_le (le_of_lt hgt)
                  have hd_split : dvec j = dvec i * (δ : ℂ) ^ ((j : ℕ) - (i : ℕ)) := by
                    simp only [dvec, ← pow_add, hsub]
                  rw [hd_split]
                  have hinv : (dvec i)⁻¹ * dvec i = 1 := inv_mul_cancel₀ (hdvec_ne i)
                  calc (dvec i)⁻¹ * U i j * (dvec i * (δ : ℂ) ^ ((j : ℕ) - (i : ℕ)))
                      = ((dvec i)⁻¹ * dvec i) * ((δ : ℂ) ^ ((j : ℕ) - (i : ℕ)) * U i j) := by ring
                    _ = (δ : ℂ) ^ ((j : ℕ) - (i : ℕ)) * U i j := by rw [hinv, one_mul]
                rw [hVij, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
                refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                have hpos_diff : 1 ≤ (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hgt
                calc δ ^ ((j : ℕ) - (i : ℕ)) ≤ δ ^ 1 :=
                      pow_le_pow_of_le_one hδ_pos.le hδ_le1 hpos_diff
                  _ = δ := pow_one δ
          _ = δ * ∑ j ∈ Finset.univ.erase i, ‖U i j‖ := by rw [← Finset.mul_sum]
          _ ≤ δ * matNorm U := by
              refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
              calc ∑ j ∈ Finset.univ.erase i, ‖U i j‖
                  ≤ ∑ j : Fin n, ‖U i j‖ :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ => norm_nonneg _
                _ ≤ matNorm U :=
                    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
                      (Finset.mem_univ i)
          _ ≤ δ * B := mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
          _ ≤ (ε / B) * B := mul_le_mul_of_nonneg_right hδ_le hB.le
          _ = ε := div_mul_cancel₀ ε hB.ne'
      linarith
    let C : ℝ := matNorm (Q * D) * (n : ℝ) * matNorm (Dinv * P) + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ matNorm (Q * D) * (n : ℝ) * matNorm (Dinv * P) :=
        mul_nonneg (mul_nonneg (matNorm_nonneg _) (Nat.cast_nonneg n)) (matNorm_nonneg _)
      linarith
    refine ⟨C, hC_pos, fun k hk => ?_⟩
    have hM_eq : (Q * D) * V * (Dinv * P) = M := by
      calc (Q * D) * V * (Dinv * P)
          = Q * (D * Dinv) * U * (D * Dinv) * P := by simp [V, Matrix.mul_assoc]
        _ = Q * U * P := by rw [hDDinv, Matrix.mul_one, Matrix.mul_one]
        _ = Q * (P * M * Q) * P := by rw [hPMQ]
        _ = (Q * P) * M * (Q * P) := by simp [Matrix.mul_assoc]
        _ = M := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
    have hinv1 : (Dinv * P) * (Q * D) = 1 := by
      calc Dinv * P * (Q * D) = Dinv * (P * Q) * D := by simp [Matrix.mul_assoc]
        _ = Dinv * D := by rw [hPQ, Matrix.mul_one]
        _ = 1 := hDinvD
    have hMpow : M ^ k = (Q * D) * V ^ k * (Dinv * P) := by
      rw [← hM_eq, ← conj_pow hinv1 V hk]
    rw [hMpow]
    calc matNorm (Q * D * V ^ k * (Dinv * P))
        ≤ matNorm (Q * D) * matNorm (V ^ k) * matNorm (Dinv * P) :=
          (matNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (matNorm_mul _ _) (matNorm_nonneg _))
      _ ≤ matNorm (Q * D) * ((n : ℝ) * opNormInf (V ^ k)) * matNorm (Dinv * P) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (matNorm_le_mul_opNormInf _) (matNorm_nonneg _))
            (matNorm_nonneg _)
      _ = (matNorm (Q * D) * (n : ℝ) * matNorm (Dinv * P)) * opNormInf (V ^ k) := by ring
      _ ≤ C * opNormInf (V ^ k) := by
          refine mul_le_mul_of_nonneg_right ?_ (opNormInf_nonneg _)
          linarith
      _ ≤ C * (opNormInf V) ^ k :=
          mul_le_mul_of_nonneg_left (opNormInf_pow_le V hk) hC_pos.le
      _ ≤ C * (specRad M + ε) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (opNormInf_nonneg V) hV_norm k) hC_pos.le

/-- Continuity of characteristic polynomial coefficients as a function of matrix entries. -/
lemma continuous_charpoly_coeff {n : ℕ} (j : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.coeff j) := by
  have heq : (fun M : Matrix (Fin n) (Fin n) ℂ => M.charpoly.coeff j) =
      fun M => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ i : Fin n, (Matrix.charmatrix M) (σ i) i).coeff j := by
    ext M
    rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Polynomial.coeff_smul, zsmul_eq_mul]
  rw [heq]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  suffices ∀ (s : Finset (Fin n)) (m : ℕ),
      Continuous (fun M : Matrix (Fin n) (Fin n) ℂ =>
        (∏ i ∈ s, (Matrix.charmatrix M) (σ i) i).coeff m) from this Finset.univ j
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro m; simp only [Finset.prod_empty]; exact continuous_const
  | @insert a s' ha ih =>
    intro m
    have hprod : (fun M : Matrix (Fin n) (Fin n) ℂ =>
        (∏ i ∈ insert a s', (Matrix.charmatrix M) (σ i) i).coeff m) =
        fun M => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((Matrix.charmatrix M) (σ a) a).coeff p.1 *
          (∏ i ∈ s', (Matrix.charmatrix M) (σ i) i).coeff p.2 := by
      ext M
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hprod]
    refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (ih p.2)
    have hcm : (fun M : Matrix (Fin n) (Fin n) ℂ =>
        ((Matrix.charmatrix M) (σ a) a).coeff p.1) =
        fun M => (if σ a = a then Polynomial.X.coeff p.1 else 0) -
          (if p.1 = 0 then M (σ a) a else 0) := by
      ext M
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Polynomial.coeff_sub]
      split_ifs with h1 h2 h3
      · simp [h2]
      · simp [Polynomial.coeff_C, h2]
      · simp [h3]
      · simp [Polynomial.coeff_C, h3]
    rw [hcm]
    refine continuous_const.sub ?_
    by_cases hp : p.1 = 0
    · simp only [hp, ↓reduceIte]
      exact (continuous_apply a).comp (continuous_apply (σ a))
    · simp only [hp, ↓reduceIte]
      exact continuous_const

/-- Continuity of `specRad` along a convergent sequence of complex matrices. -/
theorem specRad_tendsto {n : ℕ} {M : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {L : Matrix (Fin n) (Fin n) ℂ} (hM : Tendsto M atTop (nhds L)) :
    Tendsto (fun k => specRad (M k)) atTop (nhds (specRad L)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [specRad]
  have hB : ∃ B : ℝ, ∀ k, specRad (M k) ≤ B := by
    have hmat : Tendsto (fun k => matNorm (M k)) atTop (nhds (matNorm L)) := by
      unfold matNorm
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp hM).norm
    have hbdd := Metric.isBounded_range_of_tendsto _ hmat
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    refine ⟨R, fun k => ?_⟩
    have hk : matNorm (M k) ∈ Metric.closedBall (0 : ℝ) R := hR ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (matNorm_nonneg _)] at hk
    exact (specRad_le_matNorm (M k)).trans hk
  have hroots : ∀ k, ∃ r : Fin n → ℂ, (M k).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
    intro k
    obtain ⟨_, _, U, _, hQP, hPMQ, hU⟩ := exists_conj_upperTri (M k)
    refine ⟨fun i => U i i, ?_⟩
    rw [← charpoly_conj hQP (M k), hPMQ, charpoly_of_isUpperTri hU]
  choose r hr using hroots
  have hr_spec : ∀ k, specRad (M k) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖r k i‖) := by
    intro k
    have hrt : (M k).charpoly.roots = Finset.univ.val.map (r k) := by
      rw [hr k, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    apply le_antisymm
    · obtain ⟨z, hz, hzn⟩ := exists_root_norm_eq_specRad hn (M k)
      rw [← hzn]; rw [hrt, Multiset.mem_map] at hz
      rcases hz with ⟨i, _, rfl⟩
      exact Finset.le_sup' (fun i : Fin n => ‖r k i‖) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ => ?_
      apply norm_le_specRad (M k)
      rw [hrt]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨B, hB⟩ := hB
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  choose next hnext_ge hnext_dist using hbad
  let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (hnext_ge (φ k + 1))
  have hφ_dist : ∀ k, ε ≤ dist (specRad (M (φ k))) (specRad L) := by
    intro k; cases k with
    | zero => exact hnext_dist 0
    | succ m => exact hnext_dist (φ m + 1)
  let K : Set (Fin n → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) B
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall 0 B
  have hr_mem : ∀ k, r (φ k) ∈ K := by
    intro k i _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖r (φ k) i‖ ≤ specRad (M (φ k)) := by
      rw [hr_spec (φ k)]
      exact Finset.le_sup' (fun j : Fin n => ‖r (φ k) j‖) (Finset.mem_univ i)
    exact hle.trans (hB (φ k))
  obtain ⟨w, _, ψ, hψ_strict, hψ_tendsto⟩ := hK_compact.tendsto_subseq hr_mem
  have hcoeff_prod : ∀ j : ℕ,
      Tendsto (fun k => (∏ i : Fin n, (Polynomial.X - Polynomial.C (r (φ (ψ k)) i))).coeff j)
        atTop (nhds ((∏ i : Fin n, (Polynomial.X - Polynomial.C (w i))).coeff j)) := by
    have hcont : ∀ (s : Finset (Fin n)) (m : ℕ),
        Continuous (fun v : Fin n → ℂ => (∏ i ∈ s, (Polynomial.X - Polynomial.C (v i))).coeff m) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro m; simp; exact continuous_const
      | @insert a s' ha ih =>
        intro m
        have hEq : (fun v : Fin n → ℂ => (∏ i ∈ insert a s', (Polynomial.X - Polynomial.C (v i))).coeff m) =
            fun v => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
              (Polynomial.X - Polynomial.C (v a)).coeff p.1 *
              (∏ i ∈ s', (Polynomial.X - Polynomial.C (v i))).coeff p.2 := by
          ext v; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
        rw [hEq]
        refine continuous_finsetSum _ fun p _ => Continuous.mul ?_ (ih p.2)
        have hlin : (fun v : Fin n → ℂ => (Polynomial.X - Polynomial.C (v a)).coeff p.1) =
            fun v => Polynomial.X.coeff p.1 - (if p.1 = 0 then v a else 0) := by
          ext v; simp [Polynomial.coeff_C]
        rw [hlin]
        refine continuous_const.sub ?_
        by_cases hp : p.1 = 0
        · simp [hp]; exact continuous_apply a
        · simp [hp]; exact continuous_const
    intro j
    exact (hcont Finset.univ j).continuousAt.tendsto.comp hψ_tendsto
  have hcoeff_L : ∀ j : ℕ,
      Tendsto (fun k => (M (φ (ψ k))).charpoly.coeff j) atTop (nhds (L.charpoly.coeff j)) := by
    intro j
    exact (continuous_charpoly_coeff j).continuousAt.tendsto.comp
      (hM.comp (hφ_strict.comp hψ_strict).tendsto_atTop)
  have hL_eq : L.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (w i)) := by
    ext j
    have h1 := hcoeff_prod j
    simp_rw [← hr (φ (ψ _))] at h1
    exact tendsto_nhds_unique (hcoeff_L j) h1
  have hspecL : specRad L = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖w i‖) := by
    have hrt : L.charpoly.roots = Finset.univ.val.map w := by
      rw [hL_eq, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Polynomial.X_sub_C_ne_zero _)]
      simp [Polynomial.roots_X_sub_C]
    apply le_antisymm
    · obtain ⟨z, hz, hzn⟩ := exists_root_norm_eq_specRad hn L
      rw [← hzn]; rw [hrt, Multiset.mem_map] at hz
      rcases hz with ⟨i, _, rfl⟩
      exact Finset.le_sup' (fun i : Fin n => ‖w i‖) (Finset.mem_univ i)
    · refine Finset.sup'_le _ _ fun i _ => ?_
      apply norm_le_specRad L
      rw [hrt]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hspec_tendsto : Tendsto (fun k => specRad (M (φ (ψ k)))) atTop (nhds (specRad L)) := by
    simp_rw [hr_spec, hspecL]
    have hcont_sup : Continuous (fun v : Fin n → ℂ =>
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => ‖v i‖)) := by
      have haux : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
          Continuous (fun v : Fin n → ℂ => s.sup' hs (fun i : Fin n => ‖v i‖)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
        | @insert a s' ha ih =>
          intro hs
          by_cases hs' : s'.Nonempty
          · have hEq : (fun v : Fin n → ℂ => (insert a s').sup' hs (fun i => ‖v i‖)) =
                fun v => max ‖v a‖ (s'.sup' hs' (fun i => ‖v i‖)) := by
              ext v; exact Finset.sup'_insert hs' _
            rw [hEq]
            exact ((continuous_apply a).norm).max (ih hs')
          · have hse : s' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs'
            subst hse
            have hEq : (fun v : Fin n → ℂ => (insert a (∅ : Finset (Fin n))).sup' hs (fun i => ‖v i‖)) =
                fun v => ‖v a‖ := by
              ext v; simp
            rw [hEq]
            exact (continuous_apply a).norm
      exact haux Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact hcont_sup.continuousAt.tendsto.comp hψ_tendsto
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hspec_tendsto) ε hε
  linarith [hK K le_rfl, hφ_dist (ψ K)]

/-- 2nd compound matrix index type: strictly increasing pairs `(i, j)` in `Fin d`. -/
abbrev Pair2 (d : ℕ) := { p : Fin d × Fin d // p.1 < p.2 }

noncomputable def pair2ToLex {d : ℕ} (p : Pair2 d) : Fin d ×ₗ Fin d :=
  toLex p.1

lemma pair2ToLex_injective {d : ℕ} : Function.Injective (@pair2ToLex d) := by
  intro p q h
  apply Subtype.ext
  exact toLex.injective h

/-- 2nd compound matrix `C₂(M)` indexed by `Pair2 d`. -/
def compound2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Matrix (Pair2 d) (Pair2 d) ℂ :=
  Matrix.of fun p q => M p.1.1 q.1.1 * M p.1.2 q.1.2 - M p.1.1 q.1.2 * M p.1.2 q.1.1

lemma compound2_one {d : ℕ} : compound2 (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext ⟨⟨i1, i2⟩, hi⟩ ⟨⟨j1, j2⟩, hj⟩
  simp only [compound2, Matrix.of_apply, Matrix.one_apply, Subtype.mk.injEq, Prod.mk.injEq]
  have hzero : (if i1 = j2 then (1 : ℂ) else 0) * (if i2 = j1 then (1 : ℂ) else 0) = 0 := by
    by_cases h1 : i1 = j2
    · by_cases h2 : i2 = j1
      · subst h1; subst h2
        exact absurd (lt_trans hi hj) (lt_irrefl _)
      · simp [h1, h2]
    · simp [h1]
  rw [hzero, sub_zero]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

/-- Cauchy-Binet for 2×2 minors: `compound2 (A * B) = compound2 A * compound2 B`. -/
lemma compound2_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    compound2 (A * B) = compound2 A * compound2 B := by
  ext ⟨⟨i1, i2⟩, hi⟩ ⟨⟨j1, j2⟩, hj⟩
  simp only [compound2, Matrix.of_apply, Matrix.mul_apply]
  have hLHS : (∑ k, A i1 k * B k j1) * (∑ l, A i2 l * B l j2) -
      (∑ k, A i1 k * B k j2) * (∑ l, A i2 l * B l j1) =
      ∑ k : Fin d, ∑ l : Fin d,
        A i1 k * A i2 l * (B k j1 * B l j2 - B k j2 * B l j1) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hLHS]
  let f : Fin d → Fin d → ℂ := fun k l => A i1 k * A i2 l * (B k j1 * B l j2 - B k j2 * B l j1)
  have h2 : ∑ k : Fin d, ∑ l : Fin d, f k l =
      ∑ p : Pair2 d, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by
    rw [← Fintype.sum_prod_type']
    let Slt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2
    let Sgt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.2 < p.1
    let Seq : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 = p.2
    have hdisj1 : Disjoint Slt Sgt := Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1 h2
    have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_filter.mpr fun p _ h1 h2 => ne_of_lt h1 h2,
        Finset.disjoint_filter.mpr fun p _ h1 h2 => ne_of_gt h1 h2⟩
    have huniv : Finset.univ = (Slt ∪ Sgt) ∪ Seq := by
      ext ⟨k, l⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Slt, Sgt, Seq, true_and,
        true_iff]
      rcases lt_trichotomy k l with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hSeq0 : ∑ p ∈ Seq, f p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      dsimp only [f]
      rw [heq]; ring
    rw [hSeq0, add_zero]
    have hSgt : ∑ p ∈ Sgt, f p.1 p.2 = ∑ p ∈ Slt, f p.2 p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp [Slt, Sgt] at hp ⊢; exact hp
      · intro p1 _ p2 _ h; cases p1; cases p2; simp_all
      · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩; simp [Slt, Sgt] at hq ⊢; exact hq
      · intro p _; rfl
    rw [hSgt, ← Finset.sum_add_distrib]
    exact Finset.sum_subtype Slt (fun p => by simp [Slt]) (fun p => f p.1 p.2 + f p.2 p.1)
  rw [h2]
  refine Finset.sum_congr rfl fun ⟨⟨k, l⟩, hkl⟩ _ => ?_
  dsimp only [f]
  ring

/-- Order-preserving bijection `Fin (Fintype.card (Pair2 d)) ≃ Pair2 d` ordered by `pair2ToLex`. -/
noncomputable def pair2LexSet (d : ℕ) : Finset (Fin d ×ₗ Fin d) :=
  Finset.univ.image (@pair2ToLex d)

lemma pair2LexSet_card (d : ℕ) : (pair2LexSet d).card = Fintype.card (Pair2 d) := by
  rw [pair2LexSet, Finset.card_image_of_injective _ pair2ToLex_injective, Finset.card_univ]

noncomputable def pair2EquivLexSet (d : ℕ) : Pair2 d ≃ pair2LexSet d :=
  Equiv.ofBijective (fun p => ⟨pair2ToLex p, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩)
    ⟨fun _ _ h => pair2ToLex_injective (Subtype.mk.inj h),
     fun ⟨y, hy⟩ => by
       rcases Finset.mem_image.mp hy with ⟨p, _, rfl⟩
       exact ⟨p, rfl⟩⟩

noncomputable def pair2OrderIso (d : ℕ) :
    Fin (Fintype.card (Pair2 d)) ≃ Pair2 d :=
  ((pair2LexSet d).orderIsoOfFin (pair2LexSet_card d)).toEquiv.trans (pair2EquivLexSet d).symm

lemma pair2OrderIso_mono {d : ℕ} {a b : Fin (Fintype.card (Pair2 d))} (h : a < b) :
    pair2ToLex (pair2OrderIso d a) < pair2ToLex (pair2OrderIso d b) := by
  have h1 : ((pair2LexSet d).orderIsoOfFin (pair2LexSet_card d) a : Fin d ×ₗ Fin d) <
      ((pair2LexSet d).orderIsoOfFin (pair2LexSet_card d) b : Fin d ×ₗ Fin d) :=
    ((pair2LexSet d).orderIsoOfFin (pair2LexSet_card d)).strictMono h
  have hval : ∀ x : Fin (Fintype.card (Pair2 d)),
      pair2ToLex (pair2OrderIso d x) =
      ((pair2LexSet d).orderIsoOfFin (pair2LexSet_card d) x : Fin d ×ₗ Fin d) := by
    intro x
    have h2 := (pair2EquivLexSet d).apply_symm_apply
      ((pair2LexSet d).orderIsoOfFin (pair2LexSet_card d) x)
    exact congr_arg Subtype.val h2
  rwa [hval a, hval b]

noncomputable def compound2Fin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (Fintype.card (Pair2 d))) (Fin (Fintype.card (Pair2 d))) ℂ :=
  (compound2 M).submatrix (pair2OrderIso d) (pair2OrderIso d)

lemma compound2Fin_one {d : ℕ} :
    compound2Fin (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  unfold compound2Fin
  rw [compound2_one]
  ext i j
  simp [Matrix.one_apply, (pair2OrderIso d).injective.eq_iff]

lemma compound2Fin_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    compound2Fin (A * B) = compound2Fin A * compound2Fin B := by
  unfold compound2Fin
  rw [compound2_mul]
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (pair2OrderIso d) _).symm

lemma compound2Fin_pow {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    compound2Fin (A ^ k) = compound2Fin A ^ k := by
  induction k with
  | zero => exact compound2Fin_one
  | succ m ih => rw [pow_succ, pow_succ, compound2Fin_mul, ih]

lemma card_pair2_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Fintype.card (Pair2 d) := by
  rw [Fintype.card_pos_iff]
  exact ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩⟩

lemma isUpperTri_compound2Fin {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : IsUpperTri U) :
    IsUpperTri (compound2Fin U) ∧
      ∀ a : Fin (Fintype.card (Pair2 d)),
        compound2Fin U a a = U (pair2OrderIso d a).1.1 (pair2OrderIso d a).1.1 *
          U (pair2OrderIso d a).1.2 (pair2OrderIso d a).1.2 := by
  constructor
  · intro a b hba
    have hlex : pair2ToLex (pair2OrderIso d b) < pair2ToLex (pair2OrderIso d a) :=
      pair2OrderIso_mono hba
    set p := pair2OrderIso d a
    set q := pair2OrderIso d b
    change U p.1.1 q.1.1 * U p.1.2 q.1.2 - U p.1.1 q.1.2 * U p.1.2 q.1.1 = 0
    have hlex' := Prod.Lex.lt_iff.mp hlex
    rcases hlex' with hq1_lt_p1 | ⟨hq1_eq_p1, hq2_lt_p2⟩
    · have h1 : U p.1.1 q.1.1 = 0 := hU p.1.1 q.1.1 hq1_lt_p1
      have h2 : U p.1.2 q.1.1 = 0 := hU p.1.2 q.1.1 (lt_trans hq1_lt_p1 p.2)
      rw [h1, h2]; ring
    · have h1 : U p.1.2 q.1.2 = 0 := hU p.1.2 q.1.2 hq2_lt_p2
      have h2 : U p.1.2 q.1.1 = 0 := hU p.1.2 q.1.1 (hq1_eq_p1 ▸ p.2)
      rw [h1, h2]; ring
  · intro a
    set p := pair2OrderIso d a
    change U p.1.1 p.1.1 * U p.1.2 p.1.2 - U p.1.1 p.1.2 * U p.1.2 p.1.1 =
      U p.1.1 p.1.1 * U p.1.2 p.1.2
    rw [hU p.1.2 p.1.1 p.2, mul_zero, sub_zero]

/-- `specRad (compound2Fin M_ℂ) = eigenvalueModulus M 0 * eigenvalueModulus M 1`. -/
theorem specRad_compound2Fin_eq {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    specRad (compound2Fin (A.map Complex.ofReal)) =
      eigenvalueModulus A 0 * eigenvalueModulus A 1 := by
  let M : Matrix (Fin d) (Fin d) ℂ := A.map Complex.ofReal
  obtain ⟨P, Q, U, hPQ, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
  have hC_conj : compound2Fin P * compound2Fin M * compound2Fin Q = compound2Fin U := by
    rw [← compound2Fin_mul, ← compound2Fin_mul, hPMQ]
  have hCQP : compound2Fin Q * compound2Fin P = 1 := by
    rw [← compound2Fin_mul, hQP, compound2Fin_one]
  have hm : 0 < Fintype.card (Pair2 d) := card_pair2_pos hd
  have ⟨hCU_tri, hCU_diag⟩ := isUpperTri_compound2Fin hU
  rw [← specRad_conj hCQP (compound2Fin M), hC_conj, specRad_of_isUpperTri hm hCU_tri]
  set L : List ℝ := (M.charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  have hroots : M.charpoly.roots = Finset.univ.val.map (fun i : Fin d => U i i) := by
    rw [← charpoly_conj hQP M, hPMQ, roots_of_isUpperTri hU]
  have hL_perm : (L : Multiset ℝ) = Finset.univ.val.map (fun i : Fin d => ‖U i i‖) := by
    calc (L : Multiset ℝ)
        = M.charpoly.roots.map (fun z : ℂ => ‖z‖) := Multiset.sort_eq _ _
      _ = Finset.univ.val.map (fun i : Fin d => ‖U i i‖) := by
          rw [hroots, Multiset.map_map]; rfl
  have hL_len : L.length = d := by
    have := congr_arg Multiset.card hL_perm
    simpa using this
  have hL_pair : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ (· ≥ ·)
  have hL_nonneg : ∀ x ∈ L, 0 ≤ x := by
    intro x hx
    have : x ∈ (L : Multiset ℝ) := hx
    rw [hL_perm, Multiset.mem_map] at this
    rcases this with ⟨i, _, rfl⟩
    exact norm_nonneg _
  cases hLc : L with
  | nil => simp [hLc] at hL_len; omega
  | cons a0 t =>
    cases htc : t with
    | nil => simp [hLc, htc] at hL_len; omega
    | cons a1 t' =>
      have he0 : eigenvalueModulus A 0 = a0 := by
        change L.getD 0 0 = a0; rw [hLc]; rfl
      have he1 : eigenvalueModulus A 1 = a1 := by
        change L.getD 1 0 = a1; rw [hLc, htc]; rfl
      rw [he0, he1]
      rw [hLc, htc] at hL_perm hL_pair hL_nonneg
      have ha0_ge : ∀ x ∈ a1 :: t', x ≤ a0 := (List.pairwise_cons.mp hL_pair).1
      have ha1_ge : ∀ x ∈ t', x ≤ a1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_pair).2).1
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun a _ => ?_
        rw [hCU_diag a, norm_mul]
        set p := pair2OrderIso d a
        have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
        have hpair_le : ({p.1.1, p.1.2} : Multiset (Fin d)) ≤ Finset.univ.val := by
          have hsub : ({p.1.1, p.1.2} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.val_le_iff.mpr hsub
          have hval : ({p.1.1, p.1.2} : Finset (Fin d)).val = ({p.1.1, p.1.2} : Multiset (Fin d)) := by
            rw [Finset.insert_val_of_notMem (by simp [hne])]
            rfl
          rwa [hval] at hle
        have hsub : ({‖U p.1.1 p.1.1‖, ‖U p.1.2 p.1.2‖} : Multiset ℝ) ≤
            (a0 :: a1 :: t' : Multiset ℝ) := by
          rw [hL_perm]
          simpa using Multiset.map_le_map (f := fun i : Fin d => ‖U i i‖) hpair_le
        set x := ‖U p.1.1 p.1.1‖
        set y := ‖U p.1.2 p.1.2‖
        have hy0 : 0 ≤ y := norm_nonneg _
        have hxa0 : x ≤ a0 := by
          have hxm : x ∈ (a0 :: a1 :: t' : Multiset ℝ) := Multiset.mem_of_le hsub (by simp)
          rcases List.mem_cons.mp hxm with rfl | hrest
          · exact le_rfl
          · exact ha0_ge x hrest
        have hya0 : y ≤ a0 := by
          have hym : y ∈ (a0 :: a1 :: t' : Multiset ℝ) := Multiset.mem_of_le hsub (by simp)
          rcases List.mem_cons.mp hym with rfl | hrest
          · exact le_rfl
          · exact ha0_ge y hrest
        have hmin_le : x ≤ a1 ∨ y ≤ a1 := by
          by_contra hboth
          push Not at hboth
          have hnot : ∀ z ∈ (a1 :: t'), z ≠ x ∧ z ≠ y := fun z hz => by
            have hza1 : z ≤ a1 := by
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact le_rfl
              · exact ha1_ge z hz'
            exact ⟨ne_of_lt (lt_of_le_of_lt hza1 hboth.1), ne_of_lt (lt_of_le_of_lt hza1 hboth.2)⟩
          have hxa0_eq : x = a0 := by
            have hxm : x ∈ (a0 :: a1 :: t' : Multiset ℝ) := Multiset.mem_of_le hsub (by simp)
            rcases List.mem_cons.mp hxm with rfl | hrest
            · rfl
            · exact absurd rfl (hnot x hrest).1
          have hya0_eq : y = a0 := by
            have hym : y ∈ (a0 :: a1 :: t' : Multiset ℝ) := Multiset.mem_of_le hsub (by simp)
            rcases List.mem_cons.mp hym with rfl | hrest
            · rfl
            · exact absurd rfl (hnot y hrest).2
          have hc := Multiset.le_iff_count.mp hsub a0
          have hc1 : Multiset.count a0 ({x, y} : Multiset ℝ) = 2 := by simp [hxa0_eq, hya0_eq]
          have hc2 : Multiset.count a0 (a0 :: a1 :: t' : Multiset ℝ) = 1 := by
            rw [← Multiset.cons_coe, Multiset.count_cons_self]
            have hnotin : a0 ∉ (a1 :: t') := fun hm => (hnot a0 hm).1 hxa0_eq.symm
            rw [Multiset.count_eq_zero.mpr (by simpa using hnotin)]
          omega
        rcases hmin_le with hxa1 | hya1
        · calc x * y ≤ a1 * a0 := mul_le_mul hxa1 hya0 hy0 (hL_nonneg a1 (by simp))
            _ = a0 * a1 := mul_comm _ _
        · exact mul_le_mul hxa0 hya1 hy0 (hL_nonneg a0 (by simp))
      · have hsub2 : ({a0, a1} : Multiset ℝ) ≤ Finset.univ.val.map (fun i : Fin d => ‖U i i‖) := by
          rw [← hL_perm]
          rw [Multiset.le_iff_count]
          intro z
          simp only [← Multiset.cons_coe, Multiset.insert_eq_cons, Multiset.count_cons,
            Multiset.count_singleton]
          omega
        have hmem0 : a0 ∈ Finset.univ.val.map (fun i : Fin d => ‖U i i‖) :=
          Multiset.mem_of_le hsub2 (by simp)
        rw [Multiset.mem_map] at hmem0
        obtain ⟨i0, _, hi0⟩ := hmem0
        have hsub1 : ({a1} : Multiset ℝ) ≤
            (Finset.univ.erase i0).val.map (fun i : Fin d => ‖U i i‖) := by
          have herase : Finset.univ.val = i0 ::ₘ (Finset.univ.erase i0).val := by
            exact (Multiset.cons_erase (Finset.mem_univ i0)).symm
          rw [herase, Multiset.map_cons, hi0] at hsub2
          exact (Multiset.cons_le_cons_iff a0).mp (by simpa using hsub2)
        have hmem1 : a1 ∈ (Finset.univ.erase i0).val.map (fun i : Fin d => ‖U i i‖) :=
          Multiset.mem_of_le hsub1 (by simp)
        rw [Multiset.mem_map] at hmem1
        obtain ⟨i1, hi1_mem, hi1⟩ := hmem1
        have hne : i1 ≠ i0 := (Finset.mem_erase.mp (Finset.mem_def.mpr hi1_mem)).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let p : Pair2 d := ⟨(i1, i0), hlt⟩
          let a := (pair2OrderIso d).symm p
          have hle := Finset.le_sup' (fun x : Fin (Fintype.card (Pair2 d)) => ‖compound2Fin U x x‖)
            (Finset.mem_univ a)
          rw [hCU_diag a, Equiv.apply_symm_apply] at hle
          simpa [p, norm_mul, hi0, hi1, mul_comm] using hle
        · let p : Pair2 d := ⟨(i0, i1), hgt⟩
          let a := (pair2OrderIso d).symm p
          have hle := Finset.le_sup' (fun x : Fin (Fintype.card (Pair2 d)) => ‖compound2Fin U x x‖)
            (Finset.mem_univ a)
          rw [hCU_diag a, Equiv.apply_symm_apply] at hle
          simpa [p, norm_mul, hi0, hi1] using hle

end MO244854_Part1

namespace MO244854_Part2


open Matrix Polynomial Filter Topology

/-- Irreducibility of a set of complex `r × r` matrices acting on `Fin r → ℂ`. -/
def IsIrred {r : ℕ} (S : Set (Matrix (Fin r) (Fin r) ℂ)) : Prop :=
  0 < r ∧ ∀ V : Submodule ℂ (Fin r → ℂ),
    (∀ M ∈ S, ∀ v ∈ V, M.mulVec v ∈ V) → V = ⊥ ∨ V = ⊤

/-- Block upper-triangular reduction from a proper nonzero `S`-invariant subspace `V`. -/
lemma exists_block_upper_of_invariant {N : ℕ} {S : Set (Matrix (Fin N) (Fin N) ℂ)}
    {V : Submodule ℂ (Fin N → ℂ)} (hV_ne_bot : V ≠ ⊥) (hV_ne_top : V ≠ ⊤)
    (hV_inv : ∀ M ∈ S, ∀ v ∈ V, M.mulVec v ∈ V) :
    ∃ (k₁ k₂ : ℕ) (_ : k₁ + k₂ = N) (_ : 0 < k₁) (_ : 0 < k₂)
      (A : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin k₁) (Fin k₁) ℂ)
      (D : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin k₂) (Fin k₂) ℂ),
      (∀ M ∈ S, ∀ M' ∈ S, A (M * M') = A M * A M') ∧
      (∀ M ∈ S, ∀ M' ∈ S, D (M * M') = D M * D M') ∧
      (∀ M ∈ S, M.charpoly = (A M).charpoly * (D M).charpoly) := by
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  let k₁ : ℕ := Module.finrank ℂ V
  let k₂ : ℕ := Module.finrank ℂ W
  have hk1_pos : 0 < k₁ :=
    Nat.pos_of_ne_zero (fun h0 => hV_ne_bot (Submodule.finrank_eq_zero.mp h0))
  have hW_ne_bot : W ≠ ⊥ := by
    intro h0
    rw [h0] at hVW
    exact hV_ne_top (eq_top_iff.mpr (by simpa using hVW.sup_eq_top.ge))
  have hk2_pos : 0 < k₂ :=
    Nat.pos_of_ne_zero (fun h0 => hW_ne_bot (Submodule.finrank_eq_zero.mp h0))
  have hsum_dim : k₁ + k₂ = N := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hVW
    simpa [k₁, k₂, Module.finrank_pi] using h1
  let bV : Module.Basis (Fin k₁) ℂ V := Module.finBasis ℂ V
  let bW : Module.Basis (Fin k₂) ℂ W := Module.finBasis ℂ W
  let eProd : (V × W) ≃ₗ[ℂ] (Fin N → ℂ) := Submodule.prodEquivOfIsCompl V W hVW
  let bSum : Module.Basis (Fin k₁ ⊕ Fin k₂) ℂ (Fin N → ℂ) := (bV.prod bW).map eProd
  let Φ : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin k₁ ⊕ Fin k₂) (Fin k₁ ⊕ Fin k₂) ℂ :=
    fun M => LinearMap.toMatrix bSum bSum M.mulVecLin
  have hΦ_mul : ∀ M M' : Matrix (Fin N) (Fin N) ℂ, Φ (M * M') = Φ M * Φ M' := by
    intro M M'
    simp only [Φ, Matrix.mulVecLin_mul]
    exact LinearMap.toMatrix_comp bSum bSum bSum M.mulVecLin M'.mulVecLin
  have heProd_apply : ∀ p : V × W, eProd p = (p.1 : Fin N → ℂ) + (p.2 : Fin N → ℂ) := fun _ => rfl
  have hΦ_zero21 : ∀ M ∈ S, Matrix.toBlocks₂₁ (Φ M) = 0 := by
    intro M hM
    ext i j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply, Φ, LinearMap.toMatrix_apply,
      Matrix.mulVecLin_apply]
    have hbj : bSum (Sum.inl j) ∈ V := by
      have h1 : bSum (Sum.inl j) = (bV j : Fin N → ℂ) := by
        simp only [bSum, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
          Function.comp_apply, LinearMap.coe_inl, heProd_apply, Submodule.coe_zero, add_zero]
      rw [h1]
      exact (bV j).property
    have hMv : M.mulVec (bSum (Sum.inl j)) ∈ V := hV_inv M hM _ hbj
    have hesymm : eProd.symm (M.mulVec (bSum (Sum.inl j))) = (⟨M.mulVec (bSum (Sum.inl j)), hMv⟩, 0) := by
      apply eProd.injective
      rw [eProd.apply_symm_apply, heProd_apply]
      simp
    simp only [bSum, Module.Basis.map_repr, LinearEquiv.trans_apply, hesymm,
      Module.Basis.prod_repr_inr, map_zero, Finsupp.zero_apply]
  have hΦ_charpoly : ∀ M : Matrix (Fin N) (Fin N) ℂ, (Φ M).charpoly = M.charpoly := by
    intro M
    let eFin : Fin k₁ ⊕ Fin k₂ ≃ Fin N := finSumFinEquiv.trans (finCongr hsum_dim)
    let P : Matrix (Fin N) (Fin N) ℂ := fun i j => bSum (eFin.symm j) i
    let Q : Matrix (Fin N) (Fin N) ℂ := fun i j => bSum.repr (Pi.single j 1) (eFin.symm i)
    have hQP : Q * P = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Q, P, Matrix.one_apply]
      have hv : bSum (eFin.symm j) = ∑ k : Fin N, bSum (eFin.symm j) k • Pi.single k (1 : ℂ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hrep := congr_arg (fun w => bSum.repr w (eFin.symm i)) hv
      rw [bSum.repr_self, map_sum] at hrep
      simp only [Finsupp.single_apply, Finsupp.coe_finsetSum, Finset.sum_apply, map_smul,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrep
      have hsum_eq : ∑ k : Fin N, bSum.repr (Pi.single k 1) (eFin.symm i) * bSum (eFin.symm j) k =
          ∑ k : Fin N, bSum (eFin.symm j) k * bSum.repr (Pi.single k 1) (eFin.symm i) :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hsum_eq, ← hrep]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : eFin.symm j ≠ eFin.symm i := fun h => hij (eFin.symm.injective h).symm
        simp [hij, hne]
    have hPQ : P * Q = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [P, Q, Matrix.one_apply]
      have hsum := bSum.sum_repr (Pi.single j (1 : ℂ))
      have hi := congr_fun hsum i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hi
      rw [← hi]
      exact Fintype.sum_equiv eFin.symm
        (fun k => bSum (eFin.symm k) i * bSum.repr (Pi.single j 1) (eFin.symm k))
        (fun s => bSum.repr (Pi.single j 1) s * bSum s i)
        (fun k => mul_comm _ _)
    have hreind : (Φ M).reindex eFin eFin = Q * M * P := by
      ext i j
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      simp only [Φ, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, Q, P]
      have hMv : M.mulVec (bSum (eFin.symm j)) =
          ∑ k : Fin N, (M.mulVec (bSum (eFin.symm j))) k • Pi.single k (1 : ℂ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hMv]
      rw [map_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      calc ∑ k : Fin N, (∑ l : Fin N, M k l * bSum (eFin.symm j) l) *
              bSum.repr (Pi.single k 1) (eFin.symm i)
          = ∑ k : Fin N, ∑ l : Fin N, bSum.repr (Pi.single k 1) (eFin.symm i) * M k l *
              bSum (eFin.symm j) l := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = ∑ l : Fin N, (∑ k : Fin N, bSum.repr (Pi.single k 1) (eFin.symm i) * M k l) *
              bSum (eFin.symm j) l := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    have hcp_reind : ((Φ M).reindex eFin eFin).charpoly = (Φ M).charpoly := by
      unfold Matrix.charpoly
      have hcm : Matrix.charmatrix ((Φ M).reindex eFin eFin) =
          (Matrix.charmatrix (Φ M)).reindex eFin eFin := by
        ext i j
        simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
          Matrix.reindex_apply, Matrix.submatrix_apply]
        have hiff : eFin.symm i = eFin.symm j ↔ i = j := eFin.symm.injective.eq_iff
        simp [hiff]
      rw [hcm, Matrix.det_reindex_self]
    rw [← hcp_reind, hreind, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
  let A : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin k₁) (Fin k₁) ℂ := fun M => Matrix.toBlocks₁₁ (Φ M)
  let D : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin k₂) (Fin k₂) ℂ := fun M => Matrix.toBlocks₂₂ (Φ M)
  refine ⟨k₁, k₂, hsum_dim, hk1_pos, hk2_pos, A, D, ?_, ?_, ?_⟩
  · intro M hM M' hM'
    have h1 := congr_arg Matrix.toBlocks₁₁ (hΦ_mul M M')
    rw [← Matrix.fromBlocks_toBlocks (Φ M), ← Matrix.fromBlocks_toBlocks (Φ M'),
      hΦ_zero21 M hM, hΦ_zero21 M' hM', Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁] at h1
    simpa [A] using h1
  · intro M hM M' hM'
    have h1 := congr_arg Matrix.toBlocks₂₂ (hΦ_mul M M')
    rw [← Matrix.fromBlocks_toBlocks (Φ M), ← Matrix.fromBlocks_toBlocks (Φ M'),
      hΦ_zero21 M hM, hΦ_zero21 M' hM', Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂] at h1
    simpa [D] using h1
  · intro M hM
    rw [← hΦ_charpoly M, ← Matrix.fromBlocks_toBlocks (Φ M), hΦ_zero21 M hM,
      Matrix.charpoly_fromBlocks_zero₂₁]

/-- Jordan-Hölder irreducible composition series for any matrix semigroup over `ℂ`. -/
theorem exists_irred_factors : ∀ (N : ℕ), 0 < N →
    ∀ (S : Set (Matrix (Fin N) (Fin N) ℂ)),
    (∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) →
    ∃ (q : ℕ) (dims : Fin q → ℕ)
      (τ : ∀ j : Fin q, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (dims j)) (Fin (dims j)) ℂ),
      0 < q ∧
      (∀ j : Fin q, IsIrred ((τ j) '' S)) ∧
      (∀ j : Fin q, ∀ A ∈ S, ∀ B ∈ S, τ j (A * B) = τ j A * τ j B) ∧
      (∀ M ∈ S, M.charpoly = ∏ j : Fin q, (τ j M).charpoly) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN S hSmul
    by_cases hirr : IsIrred S
    · refine ⟨1, fun _ => N, fun _ => id, zero_lt_one, ?_, ?_, ?_⟩
      · intro _; simpa using hirr
      · intro _ _ _ _ _; rfl
      · intro M _; simp
    · have hnot : ¬ ∀ V : Submodule ℂ (Fin N → ℂ),
          (∀ M ∈ S, ∀ v ∈ V, M.mulVec v ∈ V) → V = ⊥ ∨ V = ⊤ :=
        fun hall => hirr ⟨hN, hall⟩
      push Not at hnot
      obtain ⟨V, hV_inv, hV_bot, hV_top⟩ := hnot
      obtain ⟨k₁, k₂, hsum, hk1, hk2, A, D, hAmul, hDmul, hcp⟩ :=
        exists_block_upper_of_invariant hV_bot hV_top hV_inv
      have hk1_lt : k₁ < N := by omega
      have hk2_lt : k₂ < N := by omega
      have hAS_mul : ∀ X ∈ A '' S, ∀ Y ∈ A '' S, X * Y ∈ A '' S := by
        rintro _ ⟨M, hM, rfl⟩ _ ⟨M', hM', rfl⟩
        exact ⟨M * M', hSmul M hM M' hM', hAmul M hM M' hM'⟩
      have hDS_mul : ∀ X ∈ D '' S, ∀ Y ∈ D '' S, X * Y ∈ D '' S := by
        rintro _ ⟨M, hM, rfl⟩ _ ⟨M', hM', rfl⟩
        exact ⟨M * M', hSmul M hM M' hM', hDmul M hM M' hM'⟩
      obtain ⟨q₁, dims₁, τ₁, hq1, hirr1, hmul1, hcp1⟩ := ih k₁ hk1_lt hk1 (A '' S) hAS_mul
      obtain ⟨q₂, dims₂, τ₂, hq2, hirr2, hmul2, hcp2⟩ := ih k₂ hk2_lt hk2 (D '' S) hDS_mul
      let e : Fin q₁ ⊕ Fin q₂ ≃ Fin (q₁ + q₂) := finSumFinEquiv
      let dims_sum : Fin q₁ ⊕ Fin q₂ → ℕ := Sum.elim dims₁ dims₂
      let τ_sum : ∀ s : Fin q₁ ⊕ Fin q₂, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (dims_sum s)) (Fin (dims_sum s)) ℂ :=
        fun s => match s with
          | Sum.inl j₁ => fun M => τ₁ j₁ (A M)
          | Sum.inr j₂ => fun M => τ₂ j₂ (D M)
      let dims : Fin (q₁ + q₂) → ℕ := fun j => dims_sum (e.symm j)
      let τ : ∀ j : Fin (q₁ + q₂), Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (dims j)) (Fin (dims j)) ℂ :=
        fun j => τ_sum (e.symm j)
      have hirr_sum : ∀ s : Fin q₁ ⊕ Fin q₂, IsIrred ((τ_sum s) '' S) := by
        intro s
        cases s with
        | inl j₁ =>
          have himg : (τ_sum (Sum.inl j₁)) '' S = (τ₁ j₁) '' (A '' S) :=
            Set.image_comp (τ₁ j₁) A S
          rw [himg]; exact hirr1 j₁
        | inr j₂ =>
          have himg : (τ_sum (Sum.inr j₂)) '' S = (τ₂ j₂) '' (D '' S) :=
            Set.image_comp (τ₂ j₂) D S
          rw [himg]; exact hirr2 j₂
      have hmul_sum : ∀ s : Fin q₁ ⊕ Fin q₂, ∀ M ∈ S, ∀ M' ∈ S,
          τ_sum s (M * M') = τ_sum s M * τ_sum s M' := by
        intro s M hM M' hM'
        cases s with
        | inl j₁ =>
          change τ₁ j₁ (A (M * M')) = τ₁ j₁ (A M) * τ₁ j₁ (A M')
          rw [hAmul M hM M' hM', hmul1 j₁ (A M) ⟨M, hM, rfl⟩ (A M') ⟨M', hM', rfl⟩]
        | inr j₂ =>
          change τ₂ j₂ (D (M * M')) = τ₂ j₂ (D M) * τ₂ j₂ (D M')
          rw [hDmul M hM M' hM', hmul2 j₂ (D M) ⟨M, hM, rfl⟩ (D M') ⟨M', hM', rfl⟩]
      refine ⟨q₁ + q₂, dims, τ, by omega, fun j => hirr_sum (e.symm j),
        fun j M hM M' hM' => hmul_sum (e.symm j) M hM M' hM', ?_⟩
      intro M hM
      rw [hcp M hM, hcp1 (A M) ⟨M, hM, rfl⟩, hcp2 (D M) ⟨M, hM, rfl⟩]
      rw [← Fintype.prod_equiv e (fun s => (τ_sum s M).charpoly) (fun j => (τ j M).charpoly)
        (fun s => congr_arg (fun t => (τ_sum t M).charpoly) (e.symm_apply_apply s).symm)]
      rw [Fintype.prod_sum_type]
      rfl

/-- Transpose of an irreducible matrix set is irreducible. -/
lemma isIrred_transpose {r : ℕ} {S : Set (Matrix (Fin r) (Fin r) ℂ)} (hS : IsIrred S) :
    IsIrred (Matrix.transpose '' S) := by
  refine ⟨hS.1, fun U hU_inv => ?_⟩
  -- Define the bilinear annihilator V = {v : Fin r → ℂ | ∀ u ∈ U, dotProduct u v = 0}
  let V : Submodule ℂ (Fin r → ℂ) :=
    { carrier := { v | ∀ u ∈ U, dotProduct u v = 0 }
      add_mem' := fun {v₁ v₂} h₁ h₂ u hu => by rw [dotProduct_add, h₁ u hu, h₂ u hu, add_zero]
      zero_mem' := fun u _ => dotProduct_zero u
      smul_mem' := fun c {v} hv u hu => by rw [dotProduct_smul, hv u hu, smul_zero] }
  have hV_inv : ∀ M ∈ S, ∀ v ∈ V, M.mulVec v ∈ V := by
    intro M hM v hv u hu
    have htu : M.transpose.mulVec u ∈ U := hU_inv M.transpose ⟨M, hM, rfl⟩ u hu
    have hdot : dotProduct u (M.mulVec v) = dotProduct (M.transpose.mulVec u) v := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hdot, hv _ htu]
  -- Compute dimension relation: finrank V + finrank U = r via linear map v ↦ (u ↦ dotProduct u v)
  let φ : (Fin r → ℂ) →ₗ[ℂ] Module.Dual ℂ U :=
    { toFun := fun v =>
        { toFun := fun u => dotProduct u.1 v
          map_add' := fun u₁ u₂ => add_dotProduct u₁.1 u₂.1 v
          map_smul' := fun c u => by simp [smul_dotProduct] }
      map_add' := fun v₁ v₂ => by ext u; exact dotProduct_add u.1 v₁ v₂
      map_smul' := fun c v => by ext u; simp [dotProduct_smul] }
  have hker : LinearMap.ker φ = V := by
    ext v
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, φ, LinearMap.coe_mk,
      AddHom.coe_mk, Subtype.forall]
    rfl
  have hsurj : Function.Surjective φ := by
    -- Extend any functional f : U →ₗ[ℂ] ℂ to Fin r → ℂ via complement of U
    intro f
    obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
    let e : (U × W) ≃ₗ[ℂ] (Fin r → ℂ) := Submodule.prodEquivOfIsCompl U W hUW
    let F : (Fin r → ℂ) →ₗ[ℂ] ℂ := (f.comp (LinearMap.fst ℂ U W)).comp e.symm.toLinearMap
    refine ⟨fun i => F (Pi.single i 1), ?_⟩
    ext ⟨u, hu⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
    have hu_sum : u = ∑ i : Fin r, u i • Pi.single i (1 : ℂ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hFu : F u = f ⟨u, hu⟩ := by
      have he_apply : ∀ p : U × W, e p = (p.1 : Fin r → ℂ) + (p.2 : Fin r → ℂ) := fun _ => rfl
      have hes : e.symm u = (⟨u, hu⟩, 0) := by
        apply e.injective
        rw [e.apply_symm_apply, he_apply]
        simp
      simp [F, hes]
    rw [← hFu]
    conv_rhs => rw [hu_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_pi,
    Subspace.dual_finrank_eq] at hrk
  rcases hS.2 V hV_inv with hVbot | hVtop
  · right
    rw [hVbot, finrank_bot, add_zero] at hrk
    exact Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using hrk)
  · left
    rw [hVtop, finrank_top, Module.finrank_pi] at hrk
    have hU0 : Module.finrank ℂ U = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hU0

/-- Burnside's theorem for complex matrix semigroups: an irreducible semigroup containing
a nonzero matrix spans the entire matrix algebra `M_r(ℂ)`. -/
theorem burnside_span_eq_top {r : ℕ} {S : Set (Matrix (Fin r) (Fin r) ℂ)}
    (hS_nz : ∃ M ∈ S, M ≠ 0) (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (hIrred : IsIrred S) :
    Submodule.span ℂ S = ⊤ := by
  classical
  let A : Submodule ℂ (Matrix (Fin r) (Fin r) ℂ) := Submodule.span ℂ S
  have hA_mul : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A := by
    intro X hX Y hY
    refine Submodule.span_induction (p := fun X _ => X * Y ∈ A) ?_ ?_ ?_ ?_ hX
    · intro M hM
      refine Submodule.span_induction (p := fun Y _ => M * Y ∈ A) ?_ ?_ ?_ ?_ hY
      · intro N hN; exact Submodule.subset_span (hS_mul M hM N hN)
      · rw [Matrix.mul_zero]; exact A.zero_mem
      · intro Y₁ Y₂ _ _ h1 h2; rw [Matrix.mul_add]; exact A.add_mem h1 h2
      · intro c Y₁ _ h1; rw [Matrix.mul_smul]; exact A.smul_mem c h1
    · rw [Matrix.zero_mul]; exact A.zero_mem
    · intro X₁ X₂ _ _ h1 h2; rw [Matrix.add_mul]; exact A.add_mem h1 h2
    · intro c X₁ _ h1; rw [Matrix.smul_mul]; exact A.smul_mem c h1
  have hA_nz : ∃ M ∈ A, M ≠ 0 := by
    obtain ⟨M, hM, hM0⟩ := hS_nz
    exact ⟨M, Submodule.subset_span hM, hM0⟩
  -- Transitivity: for every v ≠ 0 and every u, ∃ X ∈ A with X *ᵥ v = u
  have htrans : ∀ (v : Fin r → ℂ), v ≠ 0 → ∀ u : Fin r → ℂ, ∃ X ∈ A, X.mulVec v = u := by
    intro v hv
    let Av : Submodule ℂ (Fin r → ℂ) :=
      { carrier := { w | ∃ X ∈ A, X.mulVec v = w }
        add_mem' := fun ⟨X₁, hX₁, h1⟩ ⟨X₂, hX₂, h2⟩ =>
          ⟨X₁ + X₂, A.add_mem hX₁ hX₂, by rw [Matrix.add_mulVec, h1, h2]⟩
        zero_mem' := ⟨0, A.zero_mem, Matrix.zero_mulVec v⟩
        smul_mem' := fun c _ ⟨X, hX, h1⟩ =>
          ⟨c • X, A.smul_mem c hX, by rw [Matrix.smul_mulVec, h1]⟩ }
    have hAv_inv : ∀ M ∈ S, ∀ w ∈ Av, M.mulVec w ∈ Av := by
      rintro M hM _ ⟨X, hX, rfl⟩
      exact ⟨M * X, hA_mul M (Submodule.subset_span hM) X hX, by rw [Matrix.mulVec_mulVec]⟩
    have hAv_ne_bot : Av ≠ ⊥ := by
      intro hbot
      let K : Submodule ℂ (Fin r → ℂ) :=
        { carrier := { w | ∀ X ∈ A, X.mulVec w = 0 }
          add_mem' := fun h1 h2 X hX => by rw [Matrix.mulVec_add, h1 X hX, h2 X hX, add_zero]
          zero_mem' := fun X _ => Matrix.mulVec_zero X
          smul_mem' := fun c _ h1 X hX => by rw [Matrix.mulVec_smul, h1 X hX, smul_zero] }
      have hK_inv : ∀ M ∈ S, ∀ w ∈ K, M.mulVec w ∈ K := by
        intro M hM w hw X hX
        rw [Matrix.mulVec_mulVec]
        exact hw (X * M) (hA_mul X hX M (Submodule.subset_span hM))
      have hv_K : v ∈ K := by
        intro X hX
        have hmem : X.mulVec v ∈ Av := ⟨X, hX, rfl⟩
        rw [hbot] at hmem
        exact hmem
      have hK_ne_bot : K ≠ ⊥ := fun h0 => hv (by rw [h0] at hv_K; exact hv_K)
      have hK_top : K = ⊤ := (hIrred.2 K hK_inv).resolve_left hK_ne_bot
      obtain ⟨M, hM, hM0⟩ := hA_nz
      apply hM0
      ext i j
      have hej : Pi.single j (1 : ℂ) ∈ K := hK_top.symm ▸ Submodule.mem_top
      have h0 := congr_fun (hej M hM) i
      simpa [Matrix.mulVec_single] using h0
    have hAv_top : Av = ⊤ := (hIrred.2 Av hAv_inv).resolve_left hAv_ne_bot
    intro u
    have hu : u ∈ Av := hAv_top.symm ▸ Submodule.mem_top
    exact hu
  -- Minimal-rank nonzero element R ∈ A
  let rk : Matrix (Fin r) (Fin r) ℂ → ℕ := fun X => Module.finrank ℂ (LinearMap.range X.mulVecLin)
  have hex_rk : ∃ k : ℕ, ∃ R ∈ A, R ≠ 0 ∧ rk R = k := by
    obtain ⟨M, hM, hM0⟩ := hA_nz
    exact ⟨rk M, M, hM, hM0, rfl⟩
  let k₀ : ℕ := Nat.find hex_rk
  obtain ⟨R, hR_mem, hR_nz, hR_rk⟩ := Nat.find_spec hex_rk
  have hk0_pos : 0 < k₀ := by
    dsimp only [k₀]
    rw [← hR_rk]
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hbot : LinearMap.range R.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
    apply hR_nz
    ext i j
    have hmem : R.mulVec (Pi.single j 1) ∈ LinearMap.range R.mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hbot] at hmem
    have h0' := congr_fun hmem i
    simpa [Matrix.mulVec_single] using h0'
  -- Prove k₀ = 1
  have hk0_eq_one : k₀ = 1 := by
    by_contra hne1
    have hk0_ge2 : 2 ≤ k₀ := by omega
    -- Pick two linearly independent vectors in range R.mulVecLin
    let W : Submodule ℂ (Fin r → ℂ) := LinearMap.range R.mulVecLin
    have hW_dim : Module.finrank ℂ W = k₀ := hR_rk
    let bW : Module.Basis (Fin k₀) ℂ W := (Module.finBasis ℂ W).reindex (finCongr hW_dim)
    let w1 : W := bW ⟨0, by omega⟩
    let w2 : W := bW ⟨1, by omega⟩
    have hw1_ne : (w1 : Fin r → ℂ) ≠ 0 := by
      have h := bW.ne_zero ⟨0, by omega⟩
      exact fun h0 => h (Subtype.ext h0)
    have hlinind : ∀ c : ℂ, (w2 : Fin r → ℂ) ≠ c • (w1 : Fin r → ℂ) := by
      intro c heq
      have hsub : w2 = c • w1 := Subtype.ext heq
      have hcoord := congr_arg (fun x => bW.repr x ⟨1, by omega⟩) hsub
      simp only [w2, w1, Module.Basis.repr_self, map_smul, Finsupp.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul] at hcoord
      have hne01 : (⟨0, by omega⟩ : Fin k₀) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [Finsupp.single_eq_of_ne hne01.symm, mul_zero] at hcoord
      exact one_ne_zero hcoord
    obtain ⟨u1, hu1⟩ := w1.property
    obtain ⟨u2, hu2⟩ := w2.property
    obtain ⟨B, hB_mem, hB_eq⟩ := htrans (w1 : Fin r → ℂ) hw1_ne u2
    -- Consider the endomorphism (R * B) restricted to W
    let fW : W →ₗ[ℂ] W :=
      { toFun := fun x => ⟨(R * B).mulVec x.1, by
          rw [← Matrix.mulVec_mulVec]
          exact LinearMap.mem_range_self R.mulVecLin (B.mulVec x.1)⟩
        map_add' := fun x y => Subtype.ext (by simpa using Matrix.mulVec_add (R * B) x.1 y.1)
        map_smul' := fun c x => Subtype.ext (by simpa using Matrix.mulVec_smul (R * B) c x.1) }
    -- Since dim W = k₀ ≥ 1 and ℂ is algebraically closed, Mf = toMatrix bW bW fW has an eigenvalue μ
    let Mf : Matrix (Fin k₀) (Fin k₀) ℂ := LinearMap.toMatrix bW bW fW
    have hcp_deg : Mf.charpoly.natDegree = k₀ := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hcp_card : Mf.charpoly.roots.card = k₀ := by
      rw [← (IsAlgClosed.splits Mf.charpoly).natDegree_eq_card_roots, hcp_deg]
    have hcp_ne : Mf.charpoly.roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcp_card; omega
    obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero hcp_ne
    have hμ_root : Mf.charpoly.IsRoot μ := (Polynomial.mem_roots Mf.charpoly_monic.ne_zero).mp hμ
    have hker_ne : LinearMap.ker (fW - μ • LinearMap.id) ≠ ⊥ := by
      have hdet : (Matrix.scalar (Fin k₀) μ - Mf).det = 0 := by
        have heval : (Polynomial.evalRingHom μ) Mf.charpoly = 0 :=
          Polynomial.IsRoot.def.mp hμ_root
        rw [Matrix.charpoly, RingHom.map_det] at heval
        have hmap : (Polynomial.evalRingHom μ).mapMatrix (Matrix.charmatrix Mf) =
            Matrix.scalar (Fin k₀) μ - Mf := by
          ext i j
          simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
            Matrix.scalar_apply, Matrix.diagonal_apply, Polynomial.coe_evalRingHom,
            Polynomial.eval_sub, Polynomial.eval_C]
          split_ifs <;> simp
        rwa [hmap] at heval
      obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hv_eig : Mf.mulVec v = μ • v := by
        have hsub := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv_eq)
        simpa [mulVec_diagonal] using hsub.symm
      let y : W := bW.equivFun.symm v
      have hy_ne : y ≠ 0 := fun h0 => hv_ne (by
        have h := congr_arg bW.equivFun h0
        dsimp only [y] at h
        rw [bW.equivFun.apply_symm_apply, map_zero] at h
        exact h)
      have hy_ker : y ∈ LinearMap.ker (fW - μ • LinearMap.id) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        apply bW.equivFun.injective
        have h1 : bW.equivFun (fW y) = Mf.mulVec v := by
          have h := LinearMap.toMatrix_mulVec_repr bW bW fW y
          have hy_rep : (bW.repr y : Fin k₀ → ℂ) = v := by
            change bW.equivFun (bW.equivFun.symm v) = v
            exact bW.equivFun.apply_symm_apply v
          rw [hy_rep] at h
          exact h.symm
        rw [h1, hv_eig, map_smul]
        dsimp only [y]
        rw [bW.equivFun.apply_symm_apply]
      intro hbot
      rw [hbot] at hy_ker
      exact hy_ne hy_ker
    obtain ⟨y, hy_ker, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hy_eig : (R * B).mulVec y.1 = μ • y.1 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hy_ker
      exact congr_arg Subtype.val hy_ker
    obtain ⟨z, hz⟩ := y.property
    -- Define R' = R * B * R - μ • R ∈ A
    let R' : Matrix (Fin r) (Fin r) ℂ := R * B * R - μ • R
    have hR'_mem : R' ∈ A := A.sub_mem (hA_mul (R * B) (hA_mul R hR_mem B hB_mem) R hR_mem)
      (A.smul_mem μ hR_mem)
    have hR'_nz : R' ≠ 0 := by
      intro h0
      have hvec : R'.mulVec u1 = (w2 : Fin r → ℂ) - μ • (w1 : Fin r → ℂ) := by
        simp only [R', Matrix.sub_mulVec, Matrix.smul_mulVec]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change R.mulVec (B.mulVec (R.mulVecLin u1)) - μ • R.mulVecLin u1 = _
        rw [hu1, hB_eq]
        change R.mulVecLin u2 - μ • (w1 : Fin r → ℂ) = _
        rw [hu2]
      have hzero : R'.mulVec u1 = 0 := by rw [h0, Matrix.zero_mulVec]
      rw [hvec, sub_eq_zero] at hzero
      exact hlinind μ hzero
    -- Show rk R' < k₀ via strict inclusion of kernels ker R ⊊ ker R'
    have hker_le : LinearMap.ker R.mulVecLin ≤ LinearMap.ker R'.mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
      simp only [R', Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero, smul_zero, sub_zero]
    have hz_in : z ∈ LinearMap.ker R'.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      simp only [R', Matrix.sub_mulVec, Matrix.smul_mulVec]
      rw [← Matrix.mulVec_mulVec]
      change (R * B).mulVec (R.mulVecLin z) - μ • R.mulVecLin z = 0
      rw [hz, hy_eig, sub_self]
    have hz_notin : z ∉ LinearMap.ker R.mulVecLin := by
      rw [LinearMap.mem_ker]
      intro h0
      rw [hz] at h0
      exact hy_ne (Subtype.ext h0)
    have hker_lt : LinearMap.ker R.mulVecLin < LinearMap.ker R'.mulVecLin :=
      lt_of_le_of_ne hker_le fun heq => hz_notin (heq ▸ hz_in)
    have hfin_ker_lt : Module.finrank ℂ (LinearMap.ker R.mulVecLin) <
        Module.finrank ℂ (LinearMap.ker R'.mulVecLin) :=
      Submodule.finrank_lt_finrank_of_lt hker_lt
    have hrn1 := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    have hrn2 := LinearMap.finrank_range_add_finrank_ker R'.mulVecLin
    have hrk_lt : rk R' < k₀ := by
      dsimp only [k₀]
      rw [← hR_rk]; dsimp [rk]; omega
    exact Nat.find_min hex_rk hrk_lt ⟨R', hR'_mem, hR'_nz, rfl⟩
  -- Since rk R = 1, R = vecMulVec v₀ w₀ for some v₀ ≠ 0, w₀ ≠ 0
  have hR_rank1 : ∃ (v₀ w₀ : Fin r → ℂ), v₀ ≠ 0 ∧ w₀ ≠ 0 ∧ R = Matrix.vecMulVec v₀ w₀ := by
    have hdim1 : Module.finrank ℂ (LinearMap.range R.mulVecLin) = 1 := hR_rk.trans hk0_eq_one
    let b1 : Module.Basis (Fin 1) ℂ (LinearMap.range R.mulVecLin) :=
      (Module.finBasis ℂ (LinearMap.range R.mulVecLin)).reindex (finCongr hdim1)
    let v₀ : Fin r → ℂ := (b1 0).1
    have hv0_ne : v₀ ≠ 0 := fun h0 => b1.ne_zero 0 (Subtype.ext h0)
    let w₀ : Fin r → ℂ := fun j => b1.repr ⟨R.mulVec (Pi.single j 1), LinearMap.mem_range_self _ _⟩ 0
    have hR_eq : R = Matrix.vecMulVec v₀ w₀ := by
      ext i j
      have hcol : R.mulVec (Pi.single j 1) = w₀ j • v₀ := by
        have hrep := b1.sum_repr ⟨R.mulVec (Pi.single j 1), LinearMap.mem_range_self _ _⟩
        rw [Fin.sum_univ_one] at hrep
        exact (congr_arg Subtype.val hrep).symm
      have hi := congr_fun hcol i
      simpa [Matrix.mulVec_single, Matrix.vecMulVec_apply, smul_eq_mul, mul_comm] using hi
    have hw0_ne : w₀ ≠ 0 := by
      intro h0
      apply hR_nz
      rw [hR_eq, h0]
      ext i j; simp [Matrix.vecMulVec_apply]
    exact ⟨v₀, w₀, hv0_ne, hw0_ne, hR_eq⟩
  obtain ⟨v₀, w₀, hv0_ne, hw0_ne, hR_eq⟩ := hR_rank1
  -- Transitivity on the transpose semigroup gives: ∀ f, ∃ Y ∈ A, Yᵀ *ᵥ w₀ = f
  have htrans_t : ∀ f : Fin r → ℂ, ∃ Y ∈ A, Y.transpose.mulVec w₀ = f := by
    have hIrredT := isIrred_transpose hIrred
    let At : Submodule ℂ (Matrix (Fin r) (Fin r) ℂ) := Submodule.span ℂ (Matrix.transpose '' S)
    have hAt_eq : ∀ Z, Z ∈ At ↔ Z.transpose ∈ A := by
      intro Z
      constructor
      · intro hZ
        refine Submodule.span_induction (p := fun Z _ => Z.transpose ∈ A) ?_ ?_ ?_ ?_ hZ
        · rintro _ ⟨M, hM, rfl⟩; simpa using Submodule.subset_span hM
        · simp [A.zero_mem]
        · intro X Y _ _ h1 h2; rw [Matrix.transpose_add]; exact A.add_mem h1 h2
        · intro c X _ h1; rw [Matrix.transpose_smul]; exact A.smul_mem c h1
      · intro hZt
        have hZ : Z = Z.transpose.transpose := (Matrix.transpose_transpose Z).symm
        rw [hZ]
        refine Submodule.span_induction (p := fun X _ => X.transpose ∈ At) ?_ ?_ ?_ ?_ hZt
        · intro M hM; exact Submodule.subset_span ⟨M, hM, rfl⟩
        · simp [At.zero_mem]
        · intro X Y _ _ h1 h2; rw [Matrix.transpose_add]; exact At.add_mem h1 h2
        · intro c X _ h1; rw [Matrix.transpose_smul]; exact At.smul_mem c h1
    have hAt_mul : ∀ X ∈ At, ∀ Y ∈ At, X * Y ∈ At := by
      intro X hX Y hY
      rw [hAt_eq, Matrix.transpose_mul]
      exact hA_mul Y.transpose ((hAt_eq Y).mp hY) X.transpose ((hAt_eq X).mp hX)
    let Av : Submodule ℂ (Fin r → ℂ) :=
      { carrier := { u | ∃ Z ∈ At, Z.mulVec w₀ = u }
        add_mem' := fun ⟨Z₁, h1, e1⟩ ⟨Z₂, h2, e2⟩ =>
          ⟨Z₁ + Z₂, At.add_mem h1 h2, by rw [Matrix.add_mulVec, e1, e2]⟩
        zero_mem' := ⟨0, At.zero_mem, Matrix.zero_mulVec w₀⟩
        smul_mem' := fun c _ ⟨Z, hZ, e1⟩ =>
          ⟨c • Z, At.smul_mem c hZ, by rw [Matrix.smul_mulVec, e1]⟩ }
    have hAv_inv : ∀ M ∈ Matrix.transpose '' S, ∀ u ∈ Av, M.mulVec u ∈ Av := by
      rintro M hM _ ⟨Z, hZ, rfl⟩
      exact ⟨M * Z, hAt_mul M (Submodule.subset_span hM) Z hZ, by rw [Matrix.mulVec_mulVec]⟩
    have hAv_ne_bot : Av ≠ ⊥ := by
      intro hbot
      let K : Submodule ℂ (Fin r → ℂ) :=
        { carrier := { u | ∀ Z ∈ At, Z.mulVec u = 0 }
          add_mem' := fun h1 h2 Z hZ => by rw [Matrix.mulVec_add, h1 Z hZ, h2 Z hZ, add_zero]
          zero_mem' := fun Z _ => Matrix.mulVec_zero Z
          smul_mem' := fun c _ h1 Z hZ => by rw [Matrix.mulVec_smul, h1 Z hZ, smul_zero] }
      have hK_inv : ∀ M ∈ Matrix.transpose '' S, ∀ u ∈ K, M.mulVec u ∈ K := by
        intro M hM u hu Z hZ
        rw [Matrix.mulVec_mulVec]
        exact hu (Z * M) (hAt_mul Z hZ M (Submodule.subset_span hM))
      have hw0_K : w₀ ∈ K := by
        intro Z hZ
        have hmem : Z.mulVec w₀ ∈ Av := ⟨Z, hZ, rfl⟩
        rw [hbot] at hmem; exact hmem
      have hK_top : K = ⊤ := (hIrredT.2 K hK_inv).resolve_left fun h0 =>
        hw0_ne (by rw [h0] at hw0_K; exact hw0_K)
      obtain ⟨M, hM, hM0⟩ := hA_nz
      apply hM0
      have hMt : M.transpose ∈ At := (hAt_eq M.transpose).mpr (by simpa using hM)
      ext i j
      have hei : Pi.single i (1 : ℂ) ∈ K := hK_top.symm ▸ Submodule.mem_top
      have h0 := congr_fun (hei M.transpose hMt) j
      simpa [Matrix.mulVec_single, Matrix.transpose_apply] using h0
    have hAv_top : Av = ⊤ := (hIrredT.2 Av hAv_inv).resolve_left hAv_ne_bot
    intro f
    obtain ⟨Z, hZ, hZf⟩ := (show f ∈ Av from hAv_top.symm ▸ Submodule.mem_top)
    exact ⟨Z.transpose, (hAt_eq Z).mp hZ, by simpa using hZf⟩
  -- Every rank-1 matrix vecMulVec u f lies in A
  have hrank1_mem : ∀ u f : Fin r → ℂ, Matrix.vecMulVec u f ∈ A := by
    intro u f
    obtain ⟨X, hX, hXu⟩ := htrans v₀ hv0_ne u
    obtain ⟨Y, hY, hYf⟩ := htrans_t f
    have heq : X * R * Y = Matrix.vecMulVec u f := by
      ext i j
      rw [hR_eq]
      have h1 : (X * Matrix.vecMulVec v₀ w₀ * Y) i j =
          (X.mulVec v₀ i) * (Y.transpose.mulVec w₀ j) := by
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h1, hXu, hYf, Matrix.vecMulVec_apply]
    rw [← heq]
    exact hA_mul (X * R) (hA_mul X hX R hR_mem) Y hY
  -- Hence every matrix M = ∑ i, ∑ j, M i j • vecMulVec (e_i) (e_j) lies in A!
  rw [eq_top_iff]
  intro M _
  have hdecomp : M = ∑ i : Fin r, ∑ j : Fin r,
      M i j • Matrix.vecMulVec (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [Ne.symm hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hdecomp]
  exact Submodule.sum_mem A fun i _ => Submodule.sum_mem A fun j _ =>
    A.smul_mem (M i j) (hrank1_mem _ _)

/-- Bézout decomposition for pairwise coprime polynomials `q μ = (X - C μ) ^ (e μ)`. -/
lemma exists_bezout_decomp (Λ : Finset ℂ) (hΛ : Λ.Nonempty) (e : ℂ → ℕ) :
    ∃ a : ℂ → Polynomial ℂ,
      ∑ μ ∈ Λ, a μ * (∏ ν ∈ Λ.erase μ, (Polynomial.X - Polynomial.C ν) ^ (e ν)) = 1 := by
  induction Λ using Finset.induction_on with
  | empty => exact absurd hΛ Finset.not_nonempty_empty
  | @insert μ s hμ ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a', ha'⟩ := ih hs
      let q : ℂ → Polynomial ℂ := fun ν => (Polynomial.X - Polynomial.C ν) ^ (e ν)
      let Qs : Polynomial ℂ := ∏ ν ∈ s, q ν
      have hcop : IsCoprime (q μ) Qs := by
        refine IsCoprime.prod_right fun ν hν => ?_
        have hne : μ ≠ ν := fun h => hμ (h ▸ hν)
        have hcop1 : IsCoprime (Polynomial.X - Polynomial.C μ) (Polynomial.X - Polynomial.C ν) := by
          refine ⟨Polynomial.C ((ν - μ)⁻¹), -Polynomial.C ((ν - μ)⁻¹), ?_⟩
          have hsub : ν - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          have h1 : Polynomial.C ((ν - μ)⁻¹) * (Polynomial.X - Polynomial.C μ) +
              -Polynomial.C ((ν - μ)⁻¹) * (Polynomial.X - Polynomial.C ν) =
              Polynomial.C ((ν - μ)⁻¹ * (ν - μ)) := by
            rw [map_mul, map_sub]; ring
          rw [h1, inv_mul_cancel₀ hsub, map_one]
        exact (hcop1.pow_left).pow_right
      obtain ⟨u, v, huv⟩ := hcop
      let a : ℂ → Polynomial ℂ := fun ν => if ν = μ then v else u * a' ν
      refine ⟨a, ?_⟩
      rw [Finset.sum_insert hμ]
      have hμ_term : a μ * (∏ ν ∈ (insert μ s).erase μ, q ν) = v * Qs := by
        simp [a, Finset.erase_insert hμ, Qs]
      have hs_terms : ∑ ν ∈ s, a ν * (∏ ρ ∈ (insert μ s).erase ν, q ρ) = u * q μ := by
        have hterm : ∀ ν ∈ s, a ν * (∏ ρ ∈ (insert μ s).erase ν, q ρ) =
            (u * q μ) * (a' ν * (∏ ρ ∈ s.erase ν, q ρ)) := by
          intro ν hν
          have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
          have herase : (insert μ s).erase ν = insert μ (s.erase ν) :=
            Finset.erase_insert_of_ne (Ne.symm hne)
          have hμ_notin : μ ∉ s.erase ν := fun h => hμ (Finset.mem_of_mem_erase h)
          rw [herase, Finset.prod_insert hμ_notin]
          simp only [a, hne, ↓reduceIte]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ha', mul_one]
      change a μ * (∏ ν ∈ (insert μ s).erase μ, q ν) +
        ∑ ν ∈ s, a ν * (∏ ρ ∈ (insert μ s).erase ν, q ρ) = 1
      rw [hμ_term, hs_terms, add_comm]
      exact huv
    · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hse
      exact ⟨fun _ => 1, by simp⟩

/-- Falling factorial polynomial `fallPoly k` satisfying `(fallPoly k).eval (m : ℂ) = Nat.choose m k`. -/
noncomputable def fallPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | k + 1 => Polynomial.C (((k + 1 : ℕ) : ℂ)⁻¹) * (fallPoly k * (Polynomial.X - Polynomial.C (k : ℂ)))

lemma eval_fallPoly (k m : ℕ) : (fallPoly k).eval (m : ℂ) = (Nat.choose m k : ℂ) := by
  induction k with
  | zero => simp [fallPoly]
  | succ k ih =>
    simp only [fallPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, ih]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    by_cases hkm : k < m
    · have hnat : Nat.choose m (k + 1) * (k + 1) = Nat.choose m k * (m - k) := by
        have := Nat.choose_succ_right_eq m k
        linarith
      have hcast : (Nat.choose m (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) =
          (Nat.choose m k : ℂ) * ((m : ℂ) - (k : ℂ)) := by
        have hsub : ((m - k : ℕ) : ℂ) = (m : ℂ) - (k : ℂ) := Nat.cast_sub (le_of_lt hkm)
        rw [← hsub]
        exact_mod_cast hnat
      calc (((k + 1 : ℕ) : ℂ)⁻¹) * ((Nat.choose m k : ℂ) * ((m : ℂ) - (k : ℂ)))
          = (((k + 1 : ℕ) : ℂ)⁻¹) * ((Nat.choose m (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ)) := by rw [hcast]
        _ = (Nat.choose m (k + 1) : ℂ) := by field_simp [hk1]
    · have hmk : m ≤ k := Nat.le_of_not_lt hkm
      have hch1 : Nat.choose m (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch1, Nat.cast_zero]
      rcases eq_or_lt_of_le hmk with rfl | hmlt
      · simp
      · rw [Nat.choose_eq_zero_of_lt hmlt]; simp

/-- Generalized eigenspace spectral decomposition and exact matrix power formula
holding for ALL `m : ℕ` (including `m = 0`). -/
theorem exists_spectral_decomp {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℂ) :
    let Λ := M.charpoly.roots.toFinset
    let e := fun μ => M.charpoly.roots.count μ
    ∃ (E : ℂ → Matrix (Fin n) (Fin n) ℂ),
      (∑ μ ∈ Λ, E μ = 1) ∧
      (∀ μ ∈ Λ, ∀ ν ∈ Λ, μ ≠ ν → E μ * E ν = 0) ∧
      (∀ μ ∈ Λ, E μ * E μ = E μ) ∧
      (∀ μ ∈ Λ, E μ * M = M * E μ) ∧
      (∀ μ ∈ Λ, (M - μ • 1) ^ (e μ) * E μ = 0) ∧
      (∀ μ ∈ Λ, ∀ m : ℕ, E μ * M ^ m =
        ∑ r ∈ Finset.range (e μ),
          ((Nat.choose m r : ℂ) * μ ^ (m - r)) • (if r = 0 then E μ else ((M - μ • 1) * E μ) ^ r)) := by
  intro Λ e
  have hcard : M.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hΛ_ne : Λ.Nonempty := by
    have hne : M.charpoly.roots ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hcard; omega
    obtain ⟨μ, hμ⟩ := Multiset.exists_mem_of_ne_zero hne
    exact ⟨μ, Multiset.mem_toFinset.mpr hμ⟩
  -- Factor M.charpoly = ∏ μ ∈ Λ, (X - C μ) ^ (e μ)
  have hcp_prod : M.charpoly = ∏ μ ∈ Λ, (Polynomial.X - Polynomial.C μ) ^ (e μ) := by
    have h1 := Polynomial.Splits.eq_prod_roots_of_monic (IsAlgClosed.splits M.charpoly) M.charpoly_monic
    rw [h1]
    -- Group Multiset.map (fun μ => X - C μ) M.charpoly.roots by distinct elements in Λ
    have hms : M.charpoly.roots = ∑ μ ∈ Λ, Multiset.replicate (e μ) μ := by
      ext μ
      rw [Multiset.count_sum']
      by_cases hμ : μ ∈ Λ
      · rw [Finset.sum_eq_single μ]
        · simp [e]
        · intro ν _ hν; simp [Multiset.count_replicate, hν]
        · intro h; exact absurd hμ h
      · have h0 : M.charpoly.roots.count μ = 0 :=
          Multiset.count_eq_zero.mpr (fun hm => hμ (Multiset.mem_toFinset.mpr hm))
        rw [h0]
        symm
        refine Finset.sum_eq_zero fun ν hν => ?_
        have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
        simp [Multiset.count_replicate, hne]
    conv_lhs => rw [hms]
    have hprod_sum : ∀ (S : Finset ℂ) (f : ℂ → Multiset ℂ),
        (Multiset.map (fun x => Polynomial.X - Polynomial.C x) (∑ μ ∈ S, f μ)).prod =
        ∏ μ ∈ S, (Multiset.map (fun x => Polynomial.X - Polynomial.C x) (f μ)).prod := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.map_add, Multiset.prod_add, ih]
    rw [hprod_sum]
    refine Finset.prod_congr rfl fun μ _ => by simp
  obtain ⟨a, ha⟩ := exists_bezout_decomp Λ hΛ_ne e
  let q : ℂ → Polynomial ℂ := fun μ => (Polynomial.X - Polynomial.C μ) ^ (e μ)
  let g : ℂ → Polynomial ℂ := fun μ => ∏ ν ∈ Λ.erase μ, q ν
  let E : ℂ → Matrix (Fin n) (Fin n) ℂ := fun μ => Polynomial.aeval M (a μ * g μ)
  have hsumE : ∑ μ ∈ Λ, E μ = 1 := by
    simp only [E, ← map_sum]
    change Polynomial.aeval M (∑ μ ∈ Λ, a μ * ∏ ν ∈ Λ.erase μ, (Polynomial.X - Polynomial.C ν) ^ (e ν)) = 1
    rw [ha, map_one]
  have hcp_split : ∀ μ ∈ Λ, q μ * g μ = M.charpoly := fun μ hμ => by
    rw [hcp_prod]; exact Finset.mul_prod_erase Λ q hμ
  have horth : ∀ μ ∈ Λ, ∀ ν ∈ Λ, μ ≠ ν → E μ * E ν = 0 := by
    intro μ hμ ν hν hne
    simp only [E, ← map_mul]
    have hdiv : M.charpoly ∣ g μ * g ν := by
      have hν_in : ν ∈ Λ.erase μ := Finset.mem_erase.mpr ⟨Ne.symm hne, hν⟩
      have hgμ : g μ = q ν * ∏ ρ ∈ (Λ.erase μ).erase ν, q ρ :=
        (Finset.mul_prod_erase (Λ.erase μ) q hν_in).symm
      rw [hgμ]
      refine ⟨∏ ρ ∈ (Λ.erase μ).erase ν, q ρ, ?_⟩
      calc q ν * (∏ ρ ∈ (Λ.erase μ).erase ν, q ρ) * g ν
          = (q ν * g ν) * ∏ ρ ∈ (Λ.erase μ).erase ν, q ρ := by ring
        _ = M.charpoly * ∏ ρ ∈ (Λ.erase μ).erase ν, q ρ := by rw [hcp_split ν hν]
    obtain ⟨w, hw⟩ := hdiv
    have hprod : a μ * g μ * (a ν * g ν) = (a μ * a ν * w) * M.charpoly := by
      calc a μ * g μ * (a ν * g ν) = a μ * a ν * (g μ * g ν) := by ring
        _ = a μ * a ν * (M.charpoly * w) := by rw [hw]
        _ = (a μ * a ν * w) * M.charpoly := by ring
    rw [hprod, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  have hidem : ∀ μ ∈ Λ, E μ * E μ = E μ := by
    intro μ hμ
    calc E μ * E μ = E μ * (∑ ν ∈ Λ, E ν) := by
          rw [Finset.mul_sum, Finset.sum_eq_single μ]
          · intro ν hν hne; exact horth μ hμ ν hν (Ne.symm hne)
          · intro h; exact absurd hμ h
      _ = E μ * 1 := by rw [hsumE]
      _ = E μ := Matrix.mul_one _
  have hcomm : ∀ μ ∈ Λ, E μ * M = M * E μ := by
    intro μ _
    simp only [E]
    have hX : M = Polynomial.aeval M (Polynomial.X : Polynomial ℂ) := by simp
    conv_lhs => rhs; rw [hX]
    conv_rhs => lhs; rw [hX]
    rw [← map_mul, ← map_mul, mul_comm]
  have hnilp : ∀ μ ∈ Λ, (M - μ • 1) ^ (e μ) * E μ = 0 := by
    intro μ hμ
    have hpoly : (M - μ • 1) ^ (e μ) = Polynomial.aeval M (q μ) := by
      simp [q, Algebra.algebraMap_eq_smul_one]
    rw [hpoly]
    simp only [E, ← map_mul]
    have hrew : q μ * (a μ * g μ) = a μ * M.charpoly := by
      rw [← hcp_split μ hμ]; ring
    rw [hrew, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  refine ⟨E, hsumE, horth, hidem, hcomm, hnilp, fun μ hμ m => ?_⟩
  let N : Matrix (Fin n) (Fin n) ℂ := (M - μ • 1) * E μ
  have hEN : E μ * N = N := by
    simp only [N, ← Matrix.mul_assoc]
    have hcm : E μ * (M - μ • 1) = (M - μ • 1) * E μ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hcomm μ hμ, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul]
    rw [hcm, Matrix.mul_assoc, hidem μ hμ]
  have hNE : N * E μ = N := by simp only [N, Matrix.mul_assoc, hidem μ hμ]
  have hNpow_eq : ∀ r : ℕ, 1 ≤ r → N ^ r = (M - μ • 1) ^ r * E μ := by
    intro r hr
    induction r with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [N]
      · rw [pow_succ, pow_succ, ih hk]
        simp only [N]
        have hcm : E μ * (M - μ • 1) = (M - μ • 1) * E μ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, hcomm μ hμ, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.one_mul]
        calc (M - μ • 1) ^ k * E μ * ((M - μ • 1) * E μ)
            = (M - μ • 1) ^ k * (E μ * (M - μ • 1)) * E μ := by simp [Matrix.mul_assoc]
          _ = (M - μ • 1) ^ k * ((M - μ • 1) * E μ) * E μ := by rw [hcm]
          _ = (M - μ • 1) ^ k * (M - μ • 1) * (E μ * E μ) := by simp [Matrix.mul_assoc]
          _ = (M - μ • 1) ^ k * (M - μ • 1) * E μ := by rw [hidem μ hμ]
  have hN_zero : ∀ r : ℕ, e μ ≤ r → N ^ r = 0 := by
    intro r hr
    have he_pos : 1 ≤ e μ := Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hμ))
    have hsplit : r = e μ + (r - e μ) := (Nat.add_sub_of_le hr).symm
    rw [hsplit, pow_add, hNpow_eq (e μ) he_pos, hnilp μ hμ, Matrix.zero_mul]
  -- Binomial expansion of E μ * M^m = E μ * (μ • 1 + (M - μ • 1))^m
  have hM_split : M = μ • 1 + (M - μ • 1) := by abel
  have hcomm_add : Commute (μ • (1 : Matrix (Fin n) (Fin n) ℂ)) (M - μ • 1) := by
    simp [Commute, SemiconjBy]
  have hbinom : M ^ m = ∑ r ∈ Finset.range (m + 1),
      (Nat.choose m r : ℂ) • ((M - μ • 1) ^ r * (μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (m - r)) := by
    conv_lhs => rw [hM_split]
    rw [add_comm, hcomm_add.symm.add_pow m]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul_nat : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ),
        A * (k : Matrix (Fin n) (Fin n) ℂ) = (k : ℂ) • A := by
      intro A k
      ext i j
      simp [Matrix.mul_apply, Matrix.natCast_apply, mul_comm]
    exact hmul_nat _ _
  have hEM : E μ * M ^ m = ∑ r ∈ Finset.range (m + 1),
      ((Nat.choose m r : ℂ) * μ ^ (m - r)) • (if r = 0 then E μ else N ^ r) := by
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpow_smul : (μ • (1 : Matrix (Fin n) (Fin n) ℂ)) ^ (m - r) = μ ^ (m - r) • 1 := by
      rw [_root_.smul_pow, one_pow]
    rw [hpow_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    congr 1
    by_cases hr0 : r = 0
    · subst hr0; simp
    · simp only [hr0, ↓reduceIte]
      rw [hNpow_eq r (Nat.pos_of_ne_zero hr0)]
      have hcm : E μ * (M - μ • 1) ^ r = (M - μ • 1) ^ r * E μ := by
        have h1 : Commute (E μ) (M - μ • 1) := by
          simp [Commute, SemiconjBy, Matrix.mul_sub, Matrix.sub_mul, hcomm μ hμ]
        exact h1.pow_right r
      exact hcm
  rw [hEM]
  -- Both sums agree: terms with r ≥ e μ vanish because N^r = 0, and terms with r > m vanish because choose m r = 0!
  let F : ℕ → Matrix (Fin n) (Fin n) ℂ :=
    fun r => ((Nat.choose m r : ℂ) * μ ^ (m - r)) • (if r = 0 then E μ else N ^ r)
  have hF_zero_ge_e : ∀ r, e μ ≤ r → F r = 0 := by
    intro r hr
    have he_pos : 1 ≤ e μ := Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hμ))
    have hr0 : r ≠ 0 := by omega
    simp [F, hr0, hN_zero r hr]
  have hF_zero_gt_m : ∀ r, m + 1 ≤ r → F r = 0 := by
    intro r hr
    have hch : Nat.choose m r = 0 := Nat.choose_eq_zero_of_lt (by omega : m < r)
    simp [F, hch]
  have heq1 : ∑ r ∈ Finset.range (m + 1), F r = ∑ r ∈ Finset.range (max (m + 1) (e μ)), F r := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun r _ hr => ?_
    exact hF_zero_gt_m r (Nat.le_of_not_lt (by simpa using hr))
  have heq2 : ∑ r ∈ Finset.range (e μ), F r = ∑ r ∈ Finset.range (max (m + 1) (e μ)), F r := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun r _ hr => ?_
    exact hF_zero_ge_e r (Nat.le_of_not_lt (by simpa using hr))
  exact heq1.trans heq2.symm

end MO244854_Part2

namespace MO244854_Part3


open Filter Topology Complex Real MeasureTheory

/-- Helper: compose a complex derivative with `u : ℝ ↦ (u : ℂ) * z`. -/
lemma hasDerivAt_comp_ofReal_mul {g : ℂ → ℂ} {g' z : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' ((t : ℂ) * z)) :
    HasDerivAt (fun u : ℝ => g ((u : ℂ) * z)) (g' * z) t := by
  have hc : HasDerivAt (fun w : ℂ => g (w * z)) (g' * z) (t : ℂ) := by
    have hmul : HasDerivAt (fun w : ℂ => w * z) z (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const z
    exact hg.comp (t : ℂ) hmul
  exact hc.comp_ofReal

/-- Helper: compose a complex derivative with `u : ℝ ↦ c + (u : ℂ)`. -/
lemma hasDerivAt_comp_add_ofReal {g : ℂ → ℂ} {g' c : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' (c + (t : ℂ))) :
    HasDerivAt (fun u : ℝ => g (c + (u : ℂ))) g' t := by
  have hc : HasDerivAt (fun w : ℂ => g (c + w)) g' (t : ℂ) := by
    have hadd : HasDerivAt (fun w : ℂ => c + w) 1 (t : ℂ) := (hasDerivAt_id (t : ℂ)).const_add c
    have h := hg.comp (t : ℂ) hadd
    rw [mul_one] at h
    exact h
  exact hc.comp_ofReal

/-- Generalized binomial coefficients `τ (τ - 1) ... (τ - n + 1) / n!`. -/
noncomputable def binomCoeff (τ : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => binomCoeff τ n * (τ - n) / (n + 1 : ℂ)

lemma binomCoeff_succ_mul (τ : ℂ) (n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) = binomCoeff τ n * (τ - n) := by
  simp only [binomCoeff, Nat.cast_add, Nat.cast_one]
  have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hne]

lemma summable_norm_binomCoeff_mul_pow (τ : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ‖binomCoeff τ n‖ * r ^ n) := by
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · set q : ℝ := (r + 1) / 2
    have hq_gt : r < q := by dsimp [q]; linarith
    have hq_lt : q < 1 := by dsimp [q]; linarith
    have hq_pos : 0 < q := lt_trans hrpos hq_gt
    have hlim : Tendsto (fun n : ℕ => (‖τ‖ + (n : ℝ)) / ((n : ℝ) + 1) * r) atTop (nhds r) := by
      have h1 : Tendsto (fun n : ℕ => (‖τ‖ + (n : ℝ)) / ((n : ℝ) + 1)) atTop (nhds 1) := by
        have hrew : (fun n : ℕ => (‖τ‖ + (n : ℝ)) / ((n : ℝ) + 1)) =
            fun n : ℕ => 1 + (‖τ‖ - 1) / ((n : ℝ) + 1) := by
          ext n
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          field_simp [hpos.ne']
          ring
        rw [hrew]
        have h0 : Tendsto (fun n : ℕ => (‖τ‖ - 1) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h0
      simpa using h1.mul_const r
    have hev : ∀ᶠ n : ℕ in atTop, (‖τ‖ + (n : ℝ)) / ((n : ℝ) + 1) * r ≤ q :=
      hlim.eventually (ge_mem_nhds hq_gt)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    set C : ℝ := ‖binomCoeff τ N‖ * r ^ N / q ^ N
    have hC_ge : ∀ n : ℕ, N ≤ n → ‖binomCoeff τ n‖ * r ^ n ≤ C * q ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        dsimp [C]
        rw [div_mul_cancel₀ _ (pow_ne_zero N hq_pos.ne')]
      | succ m hm ih =>
        have hstep : ‖binomCoeff τ (m + 1)‖ * r ^ (m + 1) ≤
            (‖binomCoeff τ m‖ * r ^ m) * ((‖τ‖ + (m : ℝ)) / ((m : ℝ) + 1) * r) := by
          simp only [binomCoeff, norm_div, norm_mul, pow_succ]
          have htri : ‖τ - (m : ℂ)‖ ≤ ‖τ‖ + (m : ℝ) := by
            calc ‖τ - (m : ℂ)‖ ≤ ‖τ‖ + ‖(m : ℂ)‖ := norm_sub_le _ _
              _ = ‖τ‖ + (m : ℝ) := by simp
          have hden : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
            have : (m : ℂ) + 1 = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hden]
          calc ‖binomCoeff τ m‖ * ‖τ - (m : ℂ)‖ / ((m : ℝ) + 1) * (r ^ m * r)
              ≤ ‖binomCoeff τ m‖ * (‖τ‖ + (m : ℝ)) / ((m : ℝ) + 1) * (r ^ m * r) := by gcongr
            _ = (‖binomCoeff τ m‖ * r ^ m) * ((‖τ‖ + (m : ℝ)) / ((m : ℝ) + 1) * r) := by ring
        calc ‖binomCoeff τ (m + 1)‖ * r ^ (m + 1)
            ≤ (‖binomCoeff τ m‖ * r ^ m) * ((‖τ‖ + (m : ℝ)) / ((m : ℝ) + 1) * r) := hstep
          _ ≤ (C * q ^ m) * q := by
              refine mul_le_mul ih (hN m hm) (by positivity) ?_
              have hC0 : 0 ≤ C := by dsimp [C]; positivity
              exact mul_nonneg hC0 (pow_nonneg hq_pos.le m)
          _ = C * q ^ (m + 1) := by rw [pow_succ]; ring
    have hgeom : Summable (fun n : ℕ => C * q ^ n) :=
      (summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left C
    rw [← summable_nat_add_iff N] at hgeom ⊢
    refine Summable.of_nonneg_of_le (fun n => by positivity)
      (fun n => hC_ge (n + N) (Nat.le_add_left N n)) hgeom

lemma summable_binomCoeff_mul_pow (τ z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => binomCoeff τ n * z ^ n) := by
  refine Summable.of_norm ?_
  simpa only [norm_mul, norm_pow] using summable_norm_binomCoeff_mul_pow τ (norm_nonneg z) hz

/-- Term-by-term derivative of a 1D complex power series on an open disk centered at `0`. -/
lemma hasDerivAt_tsum_pow_series {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ => ‖a n‖ * r ^ n))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, a n * w ^ n)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) z := by
  set r₀ : ℝ := (‖z‖ + R) / 2
  have hz_lt_r0 : ‖z‖ < r₀ := by dsimp [r₀]; linarith
  have hr0_lt_R : r₀ < R := by dsimp [r₀]; linarith
  have hr0_pos : 0 < r₀ := lt_of_le_of_lt (norm_nonneg z) hz_lt_r0
  set r₁ : ℝ := (r₀ + R) / 2
  have hr0_lt_r1 : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr1_lt_R : r₁ < R := by dsimp [r₁]; linarith
  have hr1_pos : 0 < r₁ := lt_trans hr0_pos hr0_lt_r1
  have hratio_lt : r₀ / r₁ < 1 := (div_lt_one hr1_pos).mpr hr0_lt_r1
  have hderiv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * r₀ ^ n ≤ C * r₁ ^ (n + 1) := by
    have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r₀ / r₁) ^ n) atTop (nhds 0) := by
      have h1 := tendsto_self_mul_const_pow_of_lt_one (div_nonneg hr0_pos.le hr1_pos.le) hratio_lt
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr0_pos.le hr1_pos.le) hratio_lt
      have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (r₀ / r₁) ^ n) =
          fun n : ℕ => (n : ℝ) * (r₀ / r₁) ^ n + (r₀ / r₁) ^ n := by
        ext n; push_cast; ring
      rw [heq]; simpa using h1.add h2
    have hbdd := Metric.isBounded_range_of_tendsto _ hlim
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall 0
    refine ⟨max M 0 / r₁, by positivity, fun n => ?_⟩
    have hn : ((n + 1 : ℕ) : ℝ) * (r₀ / r₁) ^ n ≤ M := by
      have hmem := hM ⟨n, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hmem
      exact hmem
    have hn' : ((n + 1 : ℕ) : ℝ) * (r₀ / r₁) ^ n ≤ max M 0 := hn.trans (le_max_left _ _)
    have hr0_eq : r₀ ^ n = (r₀ / r₁) ^ n * r₁ ^ n := by
      conv_rhs => rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr1_pos.ne')]
    calc ((n + 1 : ℕ) : ℝ) * r₀ ^ n
        = (((n + 1 : ℕ) : ℝ) * (r₀ / r₁) ^ n) * r₁ ^ n := by rw [hr0_eq]; ring
      _ ≤ max M 0 * r₁ ^ n := mul_le_mul_of_nonneg_right hn' (pow_nonneg hr1_pos.le n)
      _ = (max M 0 / r₁) * r₁ ^ (n + 1) := by
          rw [pow_succ]; field_simp [hr1_pos.ne']
  obtain ⟨C, _, hC⟩ := hderiv_bound
  have hsum_r1 : Summable (fun n : ℕ => ‖a n‖ * r₁ ^ n) := hsum r₁ hr1_pos.le hr1_lt_R
  have hsum_deriv : Summable (fun n : ℕ => ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n) := by
    have hshift : Summable (fun n : ℕ => C * (‖a (n + 1)‖ * r₁ ^ (n + 1))) :=
      ((summable_nat_add_iff 1).mpr hsum_r1).mul_left C
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hshift
    calc ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n
        = ‖a (n + 1)‖ * (((n + 1 : ℕ) : ℝ) * r₀ ^ n) := by ring
      _ ≤ ‖a (n + 1)‖ * (C * r₁ ^ (n + 1)) := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
      _ = C * (‖a (n + 1)‖ * r₁ ^ (n + 1)) := by ring
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hball : Metric.ball (0 : ℂ) (r₀ - ‖z‖) ∈ nhds (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (sub_pos.mpr hz_lt_r0)
  have hslope_eq : ∀ t : ℂ, t ≠ 0 → ‖t‖ < r₀ - ‖z‖ →
      t⁻¹ • ((∑' n : ℕ, a n * (z + t) ^ n) - (∑' n : ℕ, a n * z ^ n)) -
        (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) =
      ∑' n : ℕ, a (n + 1) * (t⁻¹ * ((z + t) ^ (n + 1) - z ^ (n + 1)) -
        ((n + 1 : ℕ) : ℂ) * z ^ n) := by
    intro t _ ht
    have hzt : ‖z + t‖ < r₀ := by
      have := norm_add_le z t; linarith
    have hs1 : Summable (fun n : ℕ => a n * (z + t) ^ n) := by
      refine Summable.of_norm ?_
      simpa [norm_mul, norm_pow] using hsum ‖z + t‖ (norm_nonneg _) (lt_trans hzt hr0_lt_R)
    have hs2 : Summable (fun n : ℕ => a n * z ^ n) := by
      refine Summable.of_norm ?_
      simpa [norm_mul, norm_pow] using hsum ‖z‖ (norm_nonneg _) hz
    have hs3 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * a (n + 1) * z ^ n) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_deriv
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      calc ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ * ‖z‖ ^ n
          ≤ ((n + 1 : ℕ) : ℝ) * ‖a (n + 1)‖ * r₀ ^ n := by gcongr
        _ = ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by ring
    rw [← hs1.tsum_sub hs2, smul_eq_mul, ← tsum_mul_left]
    have hshift : (∑' n : ℕ, t⁻¹ * (a n * (z + t) ^ n - a n * z ^ n)) =
        ∑' n : ℕ, t⁻¹ * (a (n + 1) * (z + t) ^ (n + 1) - a (n + 1) * z ^ (n + 1)) := by
      rw [Summable.tsum_eq_zero_add ((hs1.sub hs2).mul_left t⁻¹)]
      simp
    rw [hshift, ← ((summable_nat_add_iff 1).mpr ((hs1.sub hs2).mul_left t⁻¹)).tsum_sub hs3]
    refine tsum_congr fun n => ?_
    ring
  have hterm_bound : ∀ (n : ℕ) (t : ℂ), t ≠ 0 → ‖t‖ < r₀ - ‖z‖ →
      ‖a (n + 1) * (t⁻¹ * ((z + t) ^ (n + 1) - z ^ (n + 1)) - ((n + 1 : ℕ) : ℂ) * z ^ n)‖ ≤
        2 * (‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n) := by
    intro n t ht0 ht
    have hzt : ‖z + t‖ ≤ r₀ := by
      have := norm_add_le z t; linarith
    have hpow_diff : (z + t) ^ (n + 1) - z ^ (n + 1) =
        t * ∑ k ∈ Finset.range (n + 1), (z + t) ^ k * z ^ (n - k) := by
      have h := geom_sum₂_mul (z + t) z (n + 1)
      have hsub : z + t - z = t := by ring
      rw [hsub, mul_comm] at h
      exact h.symm
    rw [hpow_diff, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul, norm_mul]
    have hsum_le : ‖∑ k ∈ Finset.range (n + 1), (z + t) ^ k * z ^ (n - k)‖ ≤
        ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by
      calc ‖∑ k ∈ Finset.range (n + 1), (z + t) ^ k * z ^ (n - k)‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖(z + t) ^ k * z ^ (n - k)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range (n + 1), r₀ ^ n := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [norm_mul, norm_pow, norm_pow]
            calc ‖z + t‖ ^ k * ‖z‖ ^ (n - k)
                ≤ r₀ ^ k * r₀ ^ (n - k) := by gcongr
              _ = r₀ ^ (k + (n - k)) := (pow_add r₀ k (n - k)).symm
              _ = r₀ ^ n := by rw [Nat.add_sub_of_le hk']
        _ = ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by simp
    have hsub_le : ‖(∑ k ∈ Finset.range (n + 1), (z + t) ^ k * z ^ (n - k)) -
        ((n + 1 : ℕ) : ℂ) * z ^ n‖ ≤ 2 * (((n + 1 : ℕ) : ℝ) * r₀ ^ n) := by
      calc ‖(∑ k ∈ Finset.range (n + 1), (z + t) ^ k * z ^ (n - k)) - ((n + 1 : ℕ) : ℂ) * z ^ n‖
          ≤ ‖∑ k ∈ Finset.range (n + 1), (z + t) ^ k * z ^ (n - k)‖ + ‖((n + 1 : ℕ) : ℂ) * z ^ n‖ :=
            norm_sub_le _ _
        _ ≤ ((n + 1 : ℕ) : ℝ) * r₀ ^ n + ((n + 1 : ℕ) : ℝ) * r₀ ^ n := by
            refine add_le_add hsum_le ?_
            rw [norm_mul, norm_pow, Complex.norm_natCast]
            gcongr
        _ = 2 * (((n + 1 : ℕ) : ℝ) * r₀ ^ n) := by ring
    calc ‖a (n + 1)‖ * ‖(∑ k ∈ Finset.range (n + 1), (z + t) ^ k * z ^ (n - k)) -
            ((n + 1 : ℕ) : ℂ) * z ^ n‖
        ≤ ‖a (n + 1)‖ * (2 * (((n + 1 : ℕ) : ℝ) * r₀ ^ n)) :=
          mul_le_mul_of_nonneg_left hsub_le (norm_nonneg _)
      _ = 2 * (‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n) := by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2sum : Summable (fun n : ℕ => 2 * (‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n)) :=
    hsum_deriv.mul_left 2
  have htail_lim : Tendsto (fun M : ℕ =>
      ∑' n : ℕ, 2 * (‖a (n + M + 1)‖ * ((n + M + 1 : ℕ) : ℝ) * r₀ ^ (n + M)))
      atTop (nhds 0) := by
    have hsum_eq : ∀ M : ℕ,
        (∑' n : ℕ, 2 * (‖a (n + M + 1)‖ * ((n + M + 1 : ℕ) : ℝ) * r₀ ^ (n + M))) =
        (∑' n : ℕ, 2 * (‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n)) -
        ∑ n ∈ Finset.range M, 2 * (‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n) := by
      intro M
      have hsplit := h2sum.sum_add_tsum_nat_add M
      linarith
    simp_rw [hsum_eq]
    have hsub_lim := (tendsto_const_nhds (x := ∑' n : ℕ, 2 * (‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) * r₀ ^ n))).sub
      h2sum.hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub_lim
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (half_pos hε)))
  have htail_M : ∑' n : ℕ, 2 * (‖a (n + M + 1)‖ * ((n + M + 1 : ℕ) : ℝ) * r₀ ^ (n + M)) < ε / 2 :=
    hM M le_rfl
  let term : ℕ → ℂ → ℂ := fun n t =>
    a (n + 1) * (t⁻¹ * ((z + t) ^ (n + 1) - z ^ (n + 1)) - ((n + 1 : ℕ) : ℂ) * z ^ n)
  have hfin_lim : Tendsto (fun t : ℂ => ∑ n ∈ Finset.range M, term n t)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h0 : (0 : ℂ) = ∑ _n ∈ Finset.range M, (0 : ℂ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_finsetSum _ fun n _ => ?_
    have hd : HasDerivAt (fun w : ℂ => w ^ (n + 1)) (((n + 1 : ℕ) : ℂ) * z ^ n) z := by
      simpa using hasDerivAt_pow (n + 1) z
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hd).sub_const (((n + 1 : ℕ) : ℂ) * z ^ n)
    simp only [sub_self, smul_eq_mul] at hslope
    have hm := hslope.const_mul (a (n + 1))
    rw [mul_zero] at hm
    exact hm
  have hfin_ev : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ,
      ‖∑ n ∈ Finset.range M, term n t‖ < ε / 2 := by
    have h := (Metric.tendsto_nhds.mp hfin_lim) (ε / 2) (half_pos hε)
    filter_upwards [h] with t ht
    simpa [dist_zero_right] using ht
  have hball_ev : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t ≠ 0 ∧ ‖t‖ < r₀ - ‖z‖ := by
    have h1 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, t ≠ 0 := self_mem_nhdsWithin
    have h2 : ∀ᶠ t : ℂ in nhdsWithin 0 {0}ᶜ, ‖t‖ < r₀ - ‖z‖ :=
      nhdsWithin_le_nhds (by simpa [Metric.ball, dist_zero_right] using hball)
    exact h1.and h2
  filter_upwards [hball_ev, hfin_ev] with t ⟨ht0, ht_lt⟩ hfin_lt
  rw [dist_eq_norm, hslope_eq t ht0 ht_lt]
  have hsummable_t : Summable (fun n : ℕ => term n t) := by
    refine Summable.of_norm ?_
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => hterm_bound n t ht0 ht_lt) h2sum
  have hsp := hsummable_t.sum_add_tsum_nat_add M
  have hnorm_split : ‖∑' n : ℕ, term n t‖ ≤
      ‖∑ n ∈ Finset.range M, term n t‖ + ‖∑' n : ℕ, term (n + M) t‖ := by
    rw [← hsp]
    exact norm_add_le _ _
  have htail_le : ‖∑' n : ℕ, term (n + M) t‖ ≤
      ∑' n : ℕ, 2 * (‖a (n + M + 1)‖ * ((n + M + 1 : ℕ) : ℝ) * r₀ ^ (n + M)) := by
    have hnorm_sum : Summable (fun n : ℕ => ‖term (n + M) t‖) :=
      (summable_nat_add_iff M).mpr hsummable_t.norm
    have h2shift : Summable (fun n : ℕ => 2 * (‖a (n + M + 1)‖ * ((n + M + 1 : ℕ) : ℝ) * r₀ ^ (n + M))) :=
      (summable_nat_add_iff M).mpr h2sum
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (Summable.tsum_le_tsum (fun n => hterm_bound (n + M) t ht0 ht_lt) hnorm_sum h2shift)
  linarith

/-- Complex generalized binomial series: for `‖z‖ < 1`,
`∑' n, binomCoeff τ n * z ^ n = Complex.exp (τ * Complex.log (1 + z))`. -/
theorem tsum_binomCoeff_mul_pow_eq (τ z : ℂ) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, binomCoeff τ n * z ^ n) = Complex.exp (τ * Complex.log (1 + z)) := by
  let g : ℂ → ℂ := fun w => ∑' n : ℕ, binomCoeff τ n * w ^ n
  have hg_deriv : ∀ w : ℂ, ‖w‖ < 1 →
      HasDerivAt g (τ * g w / (1 + w)) w := by
    intro w hw
    have hd := hasDerivAt_tsum_pow_series (a := binomCoeff τ) zero_lt_one
      (fun r hr0 hr1 => summable_norm_binomCoeff_mul_pow τ hr0 hr1) hw
    have hw_ne : 1 + w ≠ 0 := by
      intro h0
      have : w = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one] at hw
      exact lt_irrefl 1 hw
    have hsum_dg : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) * w ^ n) := by
      set r₀ : ℝ := (‖w‖ + 1) / 2
      have hwr : ‖w‖ < r₀ := by dsimp [r₀]; linarith
      have hr1 : r₀ < 1 := by dsimp [r₀]; linarith
      have hr0 : 0 < r₀ := lt_of_le_of_lt (norm_nonneg w) hwr
      have hratio : ‖w‖ / r₀ < 1 := (div_lt_one hr0).mpr hwr
      have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (‖w‖ / r₀) ^ n) atTop (nhds 0) := by
        have h1 := tendsto_self_mul_const_pow_of_lt_one (div_nonneg (norm_nonneg w) hr0.le) hratio
        have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg w) hr0.le) hratio
        have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (‖w‖ / r₀) ^ n) =
            fun n : ℕ => (n : ℝ) * (‖w‖ / r₀) ^ n + (‖w‖ / r₀) ^ n := by
          ext n; push_cast; ring
        rw [heq]; simpa using h1.add h2
      obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
      refine Summable.of_norm ?_
      have hs := ((summable_nat_add_iff 1).mpr
        (summable_norm_binomCoeff_mul_pow τ hr0.le hr1)).mul_left (max M 0 / r₀)
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
      simp only [norm_mul, norm_pow, Complex.norm_natCast]
      have hnM : ((n + 1 : ℕ) : ℝ) * (‖w‖ / r₀) ^ n ≤ max M 0 := by
        have hm := hM ⟨n, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hm
        exact hm.trans (le_max_left _ _)
      have hwn : ‖w‖ ^ n = (‖w‖ / r₀) ^ n * r₀ ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr0.ne')]
      calc ((n + 1 : ℕ) : ℝ) * ‖binomCoeff τ (n + 1)‖ * ‖w‖ ^ n
          = ‖binomCoeff τ (n + 1)‖ * ((((n + 1 : ℕ) : ℝ) * (‖w‖ / r₀) ^ n) * r₀ ^ n) := by
            rw [hwn]; ring
        _ ≤ ‖binomCoeff τ (n + 1)‖ * (max M 0 * r₀ ^ n) := by gcongr
        _ = max M 0 / r₀ * (‖binomCoeff τ (n + 1)‖ * r₀ ^ (n + 1)) := by
            rw [pow_succ]; field_simp [hr0.ne']
    have hmul_eq : (1 + w) * (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) * w ^ n) = τ * g w := by
      rw [add_mul, one_mul, ← tsum_mul_left]
      have hterm1 : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) * w ^ n) =
          ∑' n : ℕ, binomCoeff τ n * (τ - n) * w ^ n := by
        refine tsum_congr fun n => ?_; rw [binomCoeff_succ_mul]
      have hsum1 : Summable (fun n : ℕ => binomCoeff τ n * (τ - n) * w ^ n) := by
        have heq : (fun n : ℕ => binomCoeff τ n * (τ - n) * w ^ n) =
            fun n : ℕ => ((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) * w ^ n := by
          ext n; rw [binomCoeff_succ_mul]
        rw [heq]; exact hsum_dg
      have hsum2 : Summable (fun n : ℕ => ((n : ℕ) : ℂ) * binomCoeff τ n * w ^ n) := by
        rw [← summable_nat_add_iff 1]
        have hrew : (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) * w ^ (n + 1)) =
            fun n : ℕ => w * (((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) * w ^ n) := by
          ext n; rw [pow_succ]; ring
        rw [hrew]
        exact hsum_dg.mul_left w
      have hterm2 : (∑' n : ℕ, w * (((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) * w ^ n)) =
          ∑' n : ℕ, ((n : ℕ) : ℂ) * binomCoeff τ n * w ^ n := by
        rw [hsum2.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        refine tsum_congr fun n => ?_
        rw [pow_succ]; ring
      rw [hterm1, hterm2, ← hsum1.tsum_add hsum2, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      ring
    have hdiv : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * binomCoeff τ (n + 1) * w ^ n) = τ * g w / (1 + w) :=
      eq_div_of_mul_eq hw_ne (by rw [mul_comm]; exact hmul_eq)
    rwa [hdiv] at hd
  let F_c : ℂ → ℂ := fun w => Complex.exp (-τ * Complex.log (1 + w)) * g w
  let F : ℝ → ℂ := fun s => F_c ((s : ℂ) * z)
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 s := by
    intro s hs
    have hsz_lt : ‖(s : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ < 1 := hz
    have hslit : 1 + (s : ℂ) * z ∈ Complex.slitPlane := by
      left
      have hre : -((s : ℂ) * z).re ≤ ‖(s : ℂ) * z‖ :=
        (neg_le_abs _).trans (Complex.abs_re_le_norm _)
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hFc : HasDerivAt F_c 0 ((s : ℂ) * z) := by
      have hadd : HasDerivAt (fun w : ℂ => 1 + w) 1 ((s : ℂ) * z) :=
        (hasDerivAt_id ((s : ℂ) * z)).const_add 1
      have hlog : HasDerivAt (fun w : ℂ => Complex.log (1 + w)) ((1 + (s : ℂ) * z)⁻¹) ((s : ℂ) * z) := by
        have h := (Complex.hasDerivAt_log hslit).comp ((s : ℂ) * z) hadd
        rw [mul_one] at h
        exact h
      have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-τ * Complex.log (1 + w)))
          (Complex.exp (-τ * Complex.log (1 + (s : ℂ) * z)) * (-τ * (1 + (s : ℂ) * z)⁻¹))
          ((s : ℂ) * z) :=
        (Complex.hasDerivAt_exp _).comp ((s : ℂ) * z) (hlog.const_mul (-τ))
      have hprod := hexp.mul (hg_deriv ((s : ℂ) * z) hsz_lt)
      have hzero : Complex.exp (-τ * Complex.log (1 + (s : ℂ) * z)) *
          (-τ * (1 + (s : ℂ) * z)⁻¹) * g ((s : ℂ) * z) +
          Complex.exp (-τ * Complex.log (1 + (s : ℂ) * z)) *
          (τ * g ((s : ℂ) * z) / (1 + (s : ℂ) * z)) = 0 := by
        rw [div_eq_mul_inv]; ring
      rwa [hzero] at hprod
    simpa [F] using hasDerivAt_comp_ofReal_mul hFc
  have hF_const : F 1 = F 0 := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (f := F) (f' := fun _ => 0)
      (fun x hx => hF_deriv x (by simpa [Set.uIcc_of_le zero_le_one] using hx))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hsub
    exact sub_eq_zero.mp hsub.symm
  have hF0 : F 0 = 1 := by
    simp only [F, F_c, Complex.ofReal_zero, zero_mul, add_zero, Complex.log_one, mul_zero,
      Complex.exp_zero, one_mul, g]
    rw [tsum_eq_single 0]
    · simp [binomCoeff]
    · intro n hn; simp [zero_pow hn]
  have hF1 : F 1 = Complex.exp (-τ * Complex.log (1 + z)) * g z := by
    simp [F, F_c]
  rw [hF1, hF0] at hF_const
  calc g z = Complex.exp (τ * Complex.log (1 + z)) *
        (Complex.exp (-τ * Complex.log (1 + z)) * g z) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have : τ * Complex.log (1 + z) + -τ * Complex.log (1 + z) = 0 := by ring
        rw [this, Complex.exp_zero, one_mul]
    _ = Complex.exp (τ * Complex.log (1 + z)) := by rw [hF_const, mul_one]

/-- Cesàro vanishing: a finite linear combination of unit-circle exponentials tending to 0
must have all zero coefficients. -/
theorem cesaro_unit_circle_eq_zero {F : Finset ℂ} (hF : ∀ γ ∈ F, ‖γ‖ = 1)
    {a : ℂ → ℂ} (hlim : Tendsto (fun m : ℕ => ∑ γ ∈ F, a γ * γ ^ m) atTop (nhds 0)) :
    ∀ γ ∈ F, a γ = 0 := by
  intro γ₀ hγ₀
  have hγ₀_norm : ‖γ₀‖ = 1 := hF γ₀ hγ₀
  have hγ₀_ne : γ₀ ≠ 0 := by intro h; rw [h, norm_zero] at hγ₀_norm; norm_num at hγ₀_norm
  let x : ℕ → ℂ := fun m => ∑ γ ∈ F, a γ * γ ^ m
  have hces0 : Tendsto (fun M : ℕ => ((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, x m * (γ₀⁻¹) ^ m)
      atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hxn : Tendsto (fun m : ℕ => ‖x m‖) atTop (nhds 0) := by
      simpa using hlim.norm
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hxn.eventually (gt_mem_nhds (half_pos hε)))
    let S : ℝ := ∑ m ∈ Finset.range N, ‖x m‖
    have hM_lim : Tendsto (fun M : ℕ => S / (M : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hM_lim.eventually (gt_mem_nhds (half_pos hε)))
    filter_upwards [eventually_ge_atTop (max (max N M₁) 1)] with M hM
    have hMN : N ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have hMM1 : M₁ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    have hMpos : (0 : ℝ) < M := by
      have : 1 ≤ M := le_trans (le_max_right _ _) hM
      exact_mod_cast this
    rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast]
    have hsplit : ∑ m ∈ Finset.range M, x m * (γ₀⁻¹) ^ m =
        (∑ m ∈ Finset.range N, x m * (γ₀⁻¹) ^ m) +
        (∑ m ∈ Finset.Ico N M, x m * (γ₀⁻¹) ^ m) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun m hm1 hm2 => by
        rw [Finset.mem_range] at hm1; rw [Finset.mem_Ico] at hm2; omega)]
      congr 1
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hnorm_term : ∀ m, ‖x m * (γ₀⁻¹) ^ m‖ = ‖x m‖ := fun m => by
      rw [norm_mul, norm_pow, norm_inv, hγ₀_norm, inv_one, one_pow, mul_one]
    have hle1 : ‖∑ m ∈ Finset.range N, x m * (γ₀⁻¹) ^ m‖ ≤ S := by
      calc ‖∑ m ∈ Finset.range N, x m * (γ₀⁻¹) ^ m‖
          ≤ ∑ m ∈ Finset.range N, ‖x m * (γ₀⁻¹) ^ m‖ := norm_sum_le _ _
        _ = S := Finset.sum_congr rfl fun m _ => hnorm_term m
    have hle2 : ‖∑ m ∈ Finset.Ico N M, x m * (γ₀⁻¹) ^ m‖ ≤ ((M : ℝ) * (ε / 2)) := by
      calc ‖∑ m ∈ Finset.Ico N M, x m * (γ₀⁻¹) ^ m‖
          ≤ ∑ m ∈ Finset.Ico N M, ‖x m * (γ₀⁻¹) ^ m‖ := norm_sum_le _ _
        _ = ∑ m ∈ Finset.Ico N M, ‖x m‖ := Finset.sum_congr rfl fun m _ => hnorm_term m
        _ ≤ ∑ _m ∈ Finset.Ico N M, (ε / 2) :=
            Finset.sum_le_sum fun m hm => (hN m (Finset.mem_Ico.mp hm).1).le
        _ = ((M - N : ℕ) : ℝ) * (ε / 2) := by simp [Nat.card_Ico]
        _ ≤ (M : ℝ) * (ε / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
            exact_mod_cast Nat.sub_le M N
    have hSM : S / (M : ℝ) < ε / 2 := hM₁ M hMM1
    calc (M : ℝ)⁻¹ * ‖∑ m ∈ Finset.range M, x m * (γ₀⁻¹) ^ m‖
        ≤ (M : ℝ)⁻¹ * (S + (M : ℝ) * (ε / 2)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hle1 hle2))
            (inv_nonneg.mpr hMpos.le)
      _ = S / (M : ℝ) + ε / 2 := by field_simp [hMpos.ne']
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hces1 : Tendsto (fun M : ℕ => ((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, x m * (γ₀⁻¹) ^ m)
      atTop (nhds (a γ₀)) := by
    have hrew : ∀ M : ℕ, ((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, x m * (γ₀⁻¹) ^ m =
        ∑ γ ∈ F, a γ * (((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, (γ * γ₀⁻¹) ^ m) := by
      intro M
      simp only [x, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]; ring
    simp_rw [hrew]
    have htarget : a γ₀ = ∑ γ ∈ F, if γ = γ₀ then a γ * 1 else a γ * 0 := by
      rw [Finset.sum_eq_single γ₀]
      · simp
      · intro γ _ hne; simp [hne]
      · intro h; exact absurd hγ₀ h
    rw [htarget]
    refine tendsto_finsetSum _ fun γ hγ => ?_
    by_cases hEq : γ = γ₀
    · subst hEq
      simp only [↓reduceIte]
      refine Tendsto.const_mul (a γ) ?_
      have hev : ∀ᶠ M : ℕ in atTop,
          ((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, (γ * γ⁻¹) ^ m = 1 := by
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
        simp [mul_inv_cancel₀ hγ₀_ne, hMne]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    · simp only [hEq, ↓reduceIte]
      refine Tendsto.const_mul (a γ) ?_
      set r : ℂ := γ * γ₀⁻¹
      have hr_ne1 : r ≠ 1 := by
        intro h1
        have : γ = γ₀ := by
          calc γ = r * γ₀ := by dsimp [r]; rw [mul_assoc, inv_mul_cancel₀ hγ₀_ne, mul_one]
            _ = 1 * γ₀ := by rw [h1]
            _ = γ₀ := one_mul _
        exact hEq this
      have hr_norm : ‖r‖ = 1 := by rw [norm_mul, norm_inv, hF γ hγ, hγ₀_norm, inv_one, mul_one]
      have hgeom : ∀ M : ℕ, ‖((M : ℂ)⁻¹) * ∑ m ∈ Finset.range M, r ^ m‖ ≤
          (2 / ‖r - 1‖) / (M : ℝ) := by
        intro M
        rcases Nat.eq_zero_or_pos M with rfl | hMpos
        · simp
        · rw [geom_sum_eq hr_ne1, norm_mul, norm_inv, Complex.norm_natCast, norm_div]
          have hnum : ‖r ^ M - 1‖ ≤ 2 := by
            calc ‖r ^ M - 1‖ ≤ ‖r ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 1 + 1 := by rw [norm_pow, hr_norm, one_pow, norm_one]
              _ = 2 := by norm_num
          have hden : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr_ne1)
          calc (M : ℝ)⁻¹ * (‖r ^ M - 1‖ / ‖r - 1‖)
              ≤ (M : ℝ)⁻¹ * (2 / ‖r - 1‖) := by gcongr
            _ = (2 / ‖r - 1‖) / (M : ℝ) := by ring
      have h0 : Tendsto (fun M : ℕ => (2 / ‖r - 1‖) / (M : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact squeeze_zero_norm hgeom h0
  exact tendsto_nhds_unique hces1 hces0

/-- Extract a 1D complex power series from a `HasFPowerSeriesOnBall` at center `c` of radius `R`. -/
lemma exists_pow_series_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c R)) :
    ∃ (a : ℕ → ℂ),
      (∀ r : ℝ, 0 ≤ r → r < R → Summable (fun n : ℕ => ‖a n‖ * r ^ n)) ∧
      (∀ z : ℂ, ‖z - c‖ < R → f z = ∑' n : ℕ, a n * (z - c) ^ n) := by
  let Rnn : NNReal := ⟨R, hR.le⟩
  have hRnn : (0 : NNReal) < Rnn := hR
  have hps := hf.hasFPowerSeriesOnBall (R := Rnn) hRnn
  let p := cauchyPowerSeries f c Rnn
  let a : ℕ → ℂ := fun n => p n (fun _ => 1)
  have hp_eval : ∀ (n : ℕ) (w : ℂ), p n (fun _ => w) = a n * w ^ n := by
    intro n w
    have h1 : (fun _ : Fin n => w) = fun _ => w • (1 : ℂ) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp [a, Finset.prod_const, smul_eq_mul, mul_comm]
  refine ⟨a, ?_, ?_⟩
  · intro r hr0 hrR
    let rnn : NNReal := ⟨r, hr0⟩
    have hr_lt : (rnn : ENNReal) < p.radius := by
      have hlt : (rnn : ENNReal) < (Rnn : ENNReal) := by exact_mod_cast hrR
      exact lt_of_lt_of_le hlt hps.r_le
    have hsum := p.summable_norm_mul_pow hr_lt
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum
    have hle : ‖a n‖ ≤ ‖p n‖ := by
      have h := (p n).le_opNorm (fun _ : Fin n => (1 : ℂ))
      simp only [norm_one, Finset.prod_const_one, mul_one] at h
      exact h
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 n)
  · intro z hz
    have hmem : z - c ∈ Metric.eball (0 : ℂ) (Rnn : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
      exact_mod_cast hz
    have hs := hps.hasSum hmem
    have hts := hs.tsum_eq
    simp only [add_sub_cancel] at hts
    rw [← hts]
    exact tsum_congr fun n => hp_eval n (z - c)

/-- Global power series antiderivative of an entire function `h : ℂ → ℂ`. -/
lemma exists_entire_antideriv {h : ℂ → ℂ} (hh : Differentiable ℂ h) :
    ∃ (b : ℕ → ℂ),
      (∀ r : ℝ, 0 ≤ r → Summable (fun n : ℕ => ‖b n‖ * r ^ n)) ∧
      (∀ z : ℂ, HasDerivAt (fun w : ℂ => ∑' n : ℕ, b n * w ^ n) (h z) z) ∧
      b 0 = 0 := by
  have hps := hh.hasFPowerSeriesOnBall (0 : ℂ) (R := (1 : NNReal)) zero_lt_one
  let p := cauchyPowerSeries h 0 (1 : NNReal)
  let a : ℕ → ℂ := fun n => p n (fun _ => 1)
  have hp_eval : ∀ (n : ℕ) (w : ℂ), p n (fun _ => w) = a n * w ^ n := by
    intro n w
    have h1 : (fun _ : Fin n => w) = fun _ => w • (1 : ℂ) := by ext; simp
    rw [h1, ContinuousMultilinearMap.map_smul_univ]
    simp [a, Finset.prod_const, smul_eq_mul, mul_comm]
  have ha_sum : ∀ r : ℝ, 0 ≤ r → Summable (fun n : ℕ => ‖a n‖ * r ^ n) := by
    intro r hr0
    let rnn : NNReal := ⟨r, hr0⟩
    have hr_lt : (rnn : ENNReal) < p.radius := by
      have htop : p.radius = ⊤ := top_le_iff.mp hps.r_le
      rw [htop]; exact ENNReal.coe_lt_top
    have hsum := p.summable_norm_mul_pow hr_lt
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hsum
    have hle : ‖a n‖ ≤ ‖p n‖ := by
      have h := (p n).le_opNorm (fun _ : Fin n => (1 : ℂ))
      simp only [norm_one, Finset.prod_const_one, mul_one] at h
      exact h
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 n)
  have hh_eq : ∀ z : ℂ, h z = ∑' n : ℕ, a n * z ^ n := by
    intro z
    have hmem : z ∈ Metric.eball (0 : ℂ) ⊤ := by
      rw [Metric.mem_eball]; exact edist_lt_top z 0
    have hts := (hps.hasSum hmem).tsum_eq
    simp only [zero_add] at hts
    rw [← hts]
    exact tsum_congr fun n => hp_eval n z
  let b : ℕ → ℂ := fun n => match n with | 0 => 0 | k + 1 => a k / ((k + 1 : ℕ) : ℂ)
  have hb_sum : ∀ r : ℝ, 0 ≤ r → Summable (fun n : ℕ => ‖b n‖ * r ^ n) := by
    intro r hr0
    rw [← summable_nat_add_iff 1]
    have hs := (ha_sum r hr0).mul_right r
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hs
    simp only [b, norm_div, Complex.norm_natCast, pow_succ]
    have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
    have hdiv : ‖a k‖ / ((k + 1 : ℕ) : ℝ) ≤ ‖a k‖ := div_le_self (norm_nonneg _) h1
    calc ‖a k‖ / ((k + 1 : ℕ) : ℝ) * (r ^ k * r)
        ≤ ‖a k‖ * (r ^ k * r) := by gcongr
      _ = ‖a k‖ * r ^ k * r := by ring
  refine ⟨b, hb_sum, fun z => ?_, rfl⟩
  have hR : 0 < ‖z‖ + 1 := by positivity
  have hd := hasDerivAt_tsum_pow_series (a := b) hR (fun r hr0 _ => hb_sum r hr0)
    (by linarith : ‖z‖ < ‖z‖ + 1)
  have heq : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b (n + 1) * z ^ n) = h z := by
    rw [hh_eq z]
    refine tsum_congr fun n => ?_
    simp only [b]
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [mul_div_cancel₀ _ hne]
  rwa [heq] at hd

/-- Integral of `exp (I * m * θ)` over `[0, 2π]` for integer `m`. -/
lemma integral_exp_I_mul_int (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp [intervalIntegral.integral_const]
  · have hmne : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    let F : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / (Complex.I * (m : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have hc : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * (m : ℂ) * w) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) (θ : ℂ) := by
        have h1 : HasDerivAt (fun w : ℂ => Complex.I * (m : ℂ) * w) (Complex.I * (m : ℂ)) (θ : ℂ) := by
          simpa using (hasDerivAt_id (θ : ℂ)).const_mul (Complex.I * (m : ℂ))
        have h2 := ((Complex.hasDerivAt_exp _).comp (θ : ℂ) h1).div_const (Complex.I * (m : ℂ))
        rwa [mul_div_cancel_right₀ _ hmne] at h2
      exact hc.comp_ofReal
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hper : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have hrew : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, sub_self]

/-- Helper: `s ↦ 1 + ∑ γ ∈ K, a γ * exp (-γ * s)` is entire. -/
lemma differentiable_expSum (K : Finset ℝ) (a : ℝ → ℂ) :
    Differentiable ℂ (fun s : ℂ => 1 + ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s)) := by
  have hsum : Differentiable ℂ (fun s : ℂ => ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s)) := by
    induction K using Finset.induction_on with
    | empty => simp [differentiable_const]
    | @insert γ s' hγ ih =>
      have heq : (fun s : ℂ => ∑ x ∈ insert γ s', a x * Complex.exp (-(x : ℂ) * s)) =
          fun s : ℂ => a γ * Complex.exp (-(γ : ℂ) * s) +
            ∑ x ∈ s', a x * Complex.exp (-(x : ℂ) * s) := by
        ext s; exact Finset.sum_insert hγ
      rw [heq]
      exact ((differentiable_const (a γ)).mul
        (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))).add ih
  exact (differentiable_const 1).add hsum

/-- Borel-Carathéodory zero-existence lemma: a non-constant finite sum `1 + ∑ γ ∈ K, a γ * exp (-γ * s)`
with `γ > 0` must have a zero in `ℂ`. -/
theorem exists_zero_of_expSum_ne_one {K : Finset ℝ} (hK : ∀ γ ∈ K, 0 < γ)
    {a : ℝ → ℂ} (hne : ∃ γ ∈ K, a γ ≠ 0) :
    ∃ s₀ : ℂ, 1 + ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s₀) = 0 := by
  let U : ℂ → ℂ := fun s => 1 + ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s)
  have hU_diff : Differentiable ℂ U := differentiable_expSum K a
  by_contra hnozero
  push Not at hnozero
  have hU_ne : ∀ z : ℂ, U z ≠ 0 := hnozero
  let q : ℂ → ℂ := fun s => deriv U s / U s
  have hq_diff : Differentiable ℂ q := hU_diff.deriv.div hU_diff hU_ne
  obtain ⟨b, hb_sum, hb_deriv, hb0⟩ := exists_entire_antideriv hq_diff
  let H : ℂ → ℂ := fun w => ∑' n : ℕ, b n * w ^ n
  have hH0 : H 0 = 0 := by
    simp only [H]
    rw [tsum_eq_single 0]
    · simp [hb0]
    · intro n hn; simp [zero_pow hn]
  have hexp_eq : ∀ z : ℂ, Complex.exp (Complex.log (U 0) + H z) = U z := by
    intro z
    let φ_c : ℂ → ℂ := fun w => Complex.exp (-(Complex.log (U 0) + H w)) * U w
    let φ : ℝ → ℂ := fun t => φ_c ((t : ℂ) * z)
    have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ 0 t := by
      intro t _
      have hφc : HasDerivAt φ_c 0 ((t : ℂ) * z) := by
        have hH_d : HasDerivAt H (q ((t : ℂ) * z)) ((t : ℂ) * z) := hb_deriv ((t : ℂ) * z)
        have hU_d : HasDerivAt U (deriv U ((t : ℂ) * z)) ((t : ℂ) * z) := (hU_diff ((t : ℂ) * z)).hasDerivAt
        have hexp_d : HasDerivAt (fun w : ℂ => Complex.exp (-(Complex.log (U 0) + H w)))
            (Complex.exp (-(Complex.log (U 0) + H ((t : ℂ) * z))) * -q ((t : ℂ) * z)) ((t : ℂ) * z) :=
          (Complex.hasDerivAt_exp _).comp ((t : ℂ) * z) ((hH_d.const_add (Complex.log (U 0))).neg)
        have hprod := hexp_d.mul hU_d
        have hzero : Complex.exp (-(Complex.log (U 0) + H ((t : ℂ) * z))) *
            -q ((t : ℂ) * z) * U ((t : ℂ) * z) +
            Complex.exp (-(Complex.log (U 0) + H ((t : ℂ) * z))) *
            deriv U ((t : ℂ) * z) = 0 := by
          simp only [q]
          have hne_u := hU_ne ((t : ℂ) * z)
          field_simp [hne_u]
          ring
        rwa [hzero] at hprod
      simpa [φ] using hasDerivAt_comp_ofReal_mul hφc
    have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hconst
    have h10 : φ 1 = φ 0 := sub_eq_zero.mp hconst.symm
    have hφ0 : φ 0 = 1 := by
      simp only [φ, φ_c, Complex.ofReal_zero, zero_mul, hH0, add_zero, Complex.exp_neg]
      rw [Complex.exp_log (hU_ne 0), inv_mul_cancel₀ (hU_ne 0)]
    have hφ1 : φ 1 = Complex.exp (-(Complex.log (U 0) + H z)) * U z := by simp [φ, φ_c]
    rw [hφ1, hφ0] at h10
    calc Complex.exp (Complex.log (U 0) + H z)
        = Complex.exp (Complex.log (U 0) + H z) *
          (Complex.exp (-(Complex.log (U 0) + H z)) * U z) := by rw [h10, mul_one]
      _ = U z := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  let Γ : ℝ := K.sup' (let ⟨γ, hγ, _⟩ := hne; ⟨γ, hγ⟩) id
  have hΓ_pos : 0 < Γ := by
    obtain ⟨γ, hγ, _⟩ := hne
    exact lt_of_lt_of_le (hK γ hγ) (Finset.le_sup' id hγ)
  let A_sum : ℝ := 1 + ∑ γ ∈ K, ‖a γ‖
  have hA_pos : 0 < A_sum := by
    have : 0 ≤ ∑ γ ∈ K, ‖a γ‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [A_sum]; linarith
  let C₀ : ℝ := Real.log A_sum - (Complex.log (U 0)).re
  have hReH_le : ∀ z : ℂ, (H z).re ≤ C₀ + Γ * ‖z‖ := by
    intro z
    have hU_bound : ‖U z‖ ≤ A_sum * Real.exp (Γ * ‖z‖) := by
      have h1 : ‖U z‖ ≤ 1 + ∑ γ ∈ K, ‖a γ * Complex.exp (-(γ : ℂ) * z)‖ := by
        have htri := norm_add_le (1 : ℂ) (∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * z))
        have hsum := norm_sum_le K (fun γ => a γ * Complex.exp (-(γ : ℂ) * z))
        rw [norm_one] at htri
        linarith
      have h2 : ∑ γ ∈ K, ‖a γ * Complex.exp (-(γ : ℂ) * z)‖ ≤
          (∑ γ ∈ K, ‖a γ‖) * Real.exp (Γ * ‖z‖) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul, Complex.norm_exp]
        have hre : (-(γ : ℂ) * z).re = -γ * z.re := by simp
        rw [hre]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
        have hγle : γ ≤ Γ := Finset.le_sup' id hγ
        have hγ0 : 0 ≤ γ := (hK γ hγ).le
        calc -γ * z.re = γ * (-z.re) := by ring
          _ ≤ γ * ‖z‖ := mul_le_mul_of_nonneg_left
                ((neg_le_abs z.re).trans (Complex.abs_re_le_norm z)) hγ0
          _ ≤ Γ * ‖z‖ := mul_le_mul_of_nonneg_right hγle (norm_nonneg z)
      have h3 : (1 : ℝ) ≤ Real.exp (Γ * ‖z‖) :=
        Real.one_le_exp (mul_nonneg hΓ_pos.le (norm_nonneg z))
      have h4 : A_sum * Real.exp (Γ * ‖z‖) =
          Real.exp (Γ * ‖z‖) + (∑ γ ∈ K, ‖a γ‖) * Real.exp (Γ * ‖z‖) := by
        dsimp [A_sum]; ring
      linarith
    have hexp_norm : Real.exp ((Complex.log (U 0)).re + (H z).re) = ‖U z‖ := by
      rw [← Complex.add_re, ← Complex.norm_exp, hexp_eq z]
    have hle_exp : Real.exp ((Complex.log (U 0)).re + (H z).re) ≤
        Real.exp (Real.log A_sum + Γ * ‖z‖) := by
      rw [hexp_norm, Real.exp_add, Real.exp_log hA_pos]
      exact hU_bound
    have hlin := Real.exp_le_exp.mp hle_exp
    dsimp [C₀]; linarith
  have hBC : ∀ (n : ℕ), 1 ≤ n → ∀ (r : ℝ), 0 < r →
      ‖b n‖ * r ^ n ≤ 2 * (max C₀ 0 + Γ * r) := by
    intro n hn r hr
    set M : ℝ := max C₀ 0 + Γ * r
    have hM_ge : ∀ θ : ℝ, (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re ≤ M := by
      intro θ
      have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp]
        simp
      have h1 := hReH_le ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      rw [hnorm] at h1
      have : C₀ ≤ max C₀ 0 := le_max_left _ _
      dsimp [M]; linarith
    have hint_H : ∀ (k : ℤ),
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        ∑' m : ℕ, b m * (r : ℂ) ^ m *
          (if (m : ℤ) + k = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro k
      have hsum_fn : ∀ θ : ℝ,
          H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
          ∑' m : ℕ, (b m * (r : ℂ) ^ m *
            Complex.exp (Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ))) := by
        intro θ
        simp only [H, ← tsum_mul_right]
        refine tsum_congr fun m => ?_
        rw [mul_pow, ← Complex.exp_nat_mul]
        have hexp_mul : Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ))) *
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        calc b m * ((r : ℂ) ^ m * Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ)))) *
              Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
            = b m * (r : ℂ) ^ m *
              (Complex.exp ((m : ℂ) * (Complex.I * (θ : ℂ))) *
                Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
          _ = b m * (r : ℂ) ^ m * Complex.exp (Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ)) := by
              rw [hexp_mul]
      simp_rw [hsum_fn]
      have hswap : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑' m : ℕ, (b m * (r : ℂ) ^ m *
            Complex.exp (Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ))) =
          ∑' m : ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi),
            b m * (r : ℂ) ^ m *
              Complex.exp (Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        refine MeasureTheory.integral_tsum ?_ ?_
        · intro m
          exact (continuous_const.mul
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
        · have hbd : ∀ m : ℕ, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ‖b m * (r : ℂ) ^ m *
                Complex.exp (Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ))‖ₑ =
              ENNReal.ofReal (2 * Real.pi * (‖b m‖ * r ^ m)) := by
            intro m
            have hnorm_c : ∀ θ : ℝ,
                ‖b m * (r : ℂ) ^ m *
                  Complex.exp (Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ))‖ₑ =
                ENNReal.ofReal (‖b m‖ * r ^ m) := by
              intro θ
              rw [← ofReal_norm, norm_mul, norm_mul, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg hr.le, Complex.norm_exp]
              have hre0 : (Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ)).re = 0 := by
                have : Complex.I * (((m : ℤ) + k : ℤ) : ℂ) * (θ : ℂ) =
                    ((((m : ℤ) + k : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
                rw [this]; simp
              rw [hre0, Real.exp_zero, mul_one]
            simp_rw [hnorm_c, MeasureTheory.setLIntegral_const, Real.volume_Ioc, sub_zero]
            rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ ‖b m‖ * r ^ m), mul_comm]
          simp_rw [hbd]
          have hsum_real := (hb_sum r hr.le).mul_left (2 * Real.pi)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real]
          exact ENNReal.ofReal_ne_top
      rw [hswap]
      refine tsum_congr fun m => ?_
      rw [intervalIntegral.integral_const_mul, integral_exp_I_mul_int ((m : ℤ) + k)]
    have hH_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0 := by
      have h0 := hint_H 0
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, add_zero,
        Nat.cast_eq_zero] at h0
      rw [h0, tsum_eq_single 0]
      · simp [hb0]
      · intro m hm; simp [hm]
    let eNeg : ℝ → ℂ := fun θ => Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ))
    let ePos : ℝ → ℂ := fun θ => Complex.exp (Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ))
    have hH_neg_n : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * eNeg θ =
        b n * (r : ℂ) ^ n * (2 * Real.pi : ℂ) := by
      have hn' := hint_H (-(n : ℤ))
      change ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ)) = _
      rw [hn', tsum_eq_single n]
      · simp
      · intro m hm
        have hne0 : (m : ℤ) + -(n : ℤ) ≠ 0 := by omega
        simp [hne0]
    have hH_pos_n : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * ePos θ = 0 := by
      have hn' := hint_H (n : ℤ)
      change ∫ θ in (0 : ℝ)..(2 * Real.pi),
        H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (Complex.I * ((n : ℤ) : ℂ) * (θ : ℂ)) = 0
      rw [hn']
      have hall : ∀ m : ℕ, b m * (r : ℂ) ^ m * (if (m : ℤ) + (n : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) = 0 := by
        intro m
        have hne0 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
        simp [hne0]
      simp [hall]
    have hH_conj_neg_n : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        starRingEnd ℂ (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) * eNeg θ = 0 := by
      have hconj := (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ : ℝ => H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * ePos θ)
        (((show Differentiable ℂ H from fun w => (hb_deriv w).differentiableAt).continuous.comp
          (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
          |>.intervalIntegrable _ _))
      have hzero_conj : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          starRingEnd ℂ (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * ePos θ) = 0 := by
        simpa [hH_pos_n] using hconj
      rw [← hzero_conj]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [map_mul]
      congr 1
      simp only [eNeg, ePos, ← Complex.exp_conj]
      congr 1
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hH_cont : Continuous (fun θ : ℝ => H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
      (show Differentiable ℂ H from fun w => (hb_deriv w).differentiableAt).continuous.comp
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    have he_cont : Continuous eNeg :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hRe_neg_n : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) * eNeg θ =
        b n * (r : ℂ) ^ n * (Real.pi : ℂ) := by
      have hre_id : ∀ θ : ℝ,
          ((H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) * eNeg θ =
          (2 : ℂ)⁻¹ * (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * eNeg θ +
            starRingEnd ℂ (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) * eNeg θ) := by
        intro θ
        have h1 := Complex.add_conj (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        have h2 : ((H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) =
            (2 : ℂ)⁻¹ * (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) +
              starRingEnd ℂ (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) := by
          rw [h1]; push_cast; ring
        rw [h2]; ring
      simp_rw [hre_id]
      rw [intervalIntegral.integral_const_mul]
      have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ : ℝ => H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * eNeg θ)
        (g := fun θ : ℝ => starRingEnd ℂ (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) * eNeg θ)
        ((hH_cont.mul he_cont).intervalIntegrable _ _)
        (((Complex.continuous_conj.comp hH_cont).mul he_cont).intervalIntegrable _ _)
      rw [hadd, hH_neg_n, hH_conj_neg_n, add_zero]
      ring
    have hM_neg_n : ∫ θ in (0 : ℝ)..(2 * Real.pi), (M : ℂ) * eNeg θ = 0 := by
      rw [intervalIntegral.integral_const_mul]
      have hi := integral_exp_I_mul_int (-(n : ℤ))
      have hne0 : (-(n : ℤ)) ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at hi
      change (M : ℂ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ))) = 0
      rw [hi, mul_zero]
    have hdiff_int : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((M - (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℝ) : ℂ) * eNeg θ =
        -(b n * (r : ℂ) ^ n * (Real.pi : ℂ)) := by
      have hsub_eq : ∀ θ : ℝ,
          ((M - (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℝ) : ℂ) * eNeg θ =
          (M : ℂ) * eNeg θ -
          ((H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) * eNeg θ := by
        intro θ; push_cast; ring
      simp_rw [hsub_eq]
      have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ : ℝ => (M : ℂ) * eNeg θ)
        (g := fun θ : ℝ => ((H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℂ) * eNeg θ)
        ((continuous_const.mul he_cont).intervalIntegrable _ _)
        (((Complex.continuous_ofReal.comp (Complex.continuous_re.comp hH_cont)).mul he_cont).intervalIntegrable _ _)
      rw [hsub, hM_neg_n, hRe_neg_n, zero_sub]
    have hRe_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re = 0 := by
      have hcomm := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ : ℝ => H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (hH_cont.intervalIntegrable _ _)
      simpa [hH_zero] using hcomm
    have hM_sub_Re : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (M - (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) = 2 * Real.pi * M := by
      have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun _ : ℝ => M)
        (g := fun θ : ℝ => (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re)
        intervalIntegrable_const ((Complex.continuous_re.comp hH_cont).intervalIntegrable _ _)
      rw [hsub, intervalIntegral.integral_const, hRe_zero, sub_zero, sub_zero, smul_eq_mul]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hbound : ‖b n * (r : ℂ) ^ n * (Real.pi : ℂ)‖ ≤ 2 * Real.pi * M := by
      rw [← norm_neg, ← hdiff_int]
      calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((M - (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℝ) : ℂ) * eNeg θ‖
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖((M - (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re : ℝ) : ℂ) * eNeg θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity)
        _ = ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (M - (H ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))).re) := by
            refine intervalIntegral.integral_congr fun θ _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hM_ge θ))]
            simp only [eNeg, Complex.norm_exp]
            have hre0 : (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ)).re = 0 := by
              have : Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (θ : ℂ) =
                  (((-(n : ℝ) * θ : ℝ)) : ℂ) * Complex.I := by push_cast; ring
              rw [this]; simp
            rw [hre0, Real.exp_zero, mul_one]
        _ = 2 * Real.pi * M := hM_sub_Re
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hpi_pos.le] at hbound
    have hbound' : (‖b n‖ * r ^ n) * Real.pi ≤ (2 * M) * Real.pi := by linarith
    exact le_of_mul_le_mul_right hbound' hpi_pos
  have hb_ge2 : ∀ n : ℕ, 2 ≤ n → b n = 0 := by
    intro n hn
    have hlim_rhs : Tendsto (fun r : ℝ => 2 * (max C₀ 0 + Γ * r) / r ^ n) atTop (nhds 0) := by
      have hrew : ∀ r : ℝ, r ≠ 0 →
          2 * (max C₀ 0 + Γ * r) / r ^ n =
          (2 * max C₀ 0) / r ^ n + (2 * Γ) / r ^ (n - 1) := by
        intro r hr
        have hns : n = (n - 1) + 1 := by omega
        have hpow : r ^ n = r ^ (n - 1) * r := by conv_lhs => rw [hns, pow_succ]
        rw [hpow]
        field_simp [hr, pow_ne_zero (n - 1) hr]
      have hlim1 : Tendsto (fun r : ℝ => (2 * max C₀ 0) / r ^ n) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
      have hlim2 : Tendsto (fun r : ℝ => (2 * Γ) / r ^ (n - 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega))
      have hlim : Tendsto (fun r : ℝ => (2 * max C₀ 0) / r ^ n + (2 * Γ) / r ^ (n - 1))
          atTop (nhds 0) := by simpa using hlim1.add hlim2
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (hrew r hr.ne').symm
    have hnorm0 : ‖b n‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      exact (le_div_iff₀ (pow_pos hr n)).mpr (hBC n (by omega) r hr)
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))
  have hH_lin : ∀ z : ℂ, H z = b 1 * z := by
    intro z
    simp only [H]
    rw [tsum_eq_single 1]
    · simp
    · intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [hb0]
      · have hn2 : 2 ≤ n := by omega
        simp [hb_ge2 n hn2]
  have hU_exp : ∀ z : ℂ, U z = U 0 * Complex.exp (b 1 * z) := by
    intro z
    rw [← hexp_eq z, Complex.exp_add, Complex.exp_log (hU_ne 0), hH_lin z]
  have hU_tendsto : Tendsto (fun x : ℝ => U (x : ℂ)) atTop (nhds 1) := by
    have hsum0 : Tendsto (fun x : ℝ => ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * (x : ℂ)))
        atTop (nhds 0) := by
      have h0 : (0 : ℂ) = ∑ _γ ∈ K, (0 : ℂ) := by simp
      rw [h0]
      refine tendsto_finsetSum _ fun γ hγ => ?_
      have hexp0 : Tendsto (fun x : ℝ => ‖a γ * Complex.exp (-(γ : ℂ) * (x : ℂ))‖)
          atTop (nhds 0) := by
        have heq : (fun x : ℝ => ‖a γ * Complex.exp (-(γ : ℂ) * (x : ℂ))‖) =
            fun x : ℝ => ‖a γ‖ * Real.exp (-γ * x) := by
          ext x
          rw [norm_mul, Complex.norm_exp]
          have : (-(γ : ℂ) * (x : ℂ)).re = -γ * x := by simp
          rw [this]
        rw [heq]
        have hlin : Tendsto (fun x : ℝ => -γ * x) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (hK γ hγ)) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul ‖a γ‖
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hexp0
    simpa [U] using tendsto_const_nhds.add hsum0
  have hb1_zero : b 1 = 0 := by
    have hexp_one : ∀ δ : ℝ, Complex.exp (b 1 * (δ : ℂ)) = 1 := by
      intro δ
      have hlim_d : Tendsto (fun x : ℝ => U ((x + δ : ℝ) : ℂ) / U (x : ℂ)) atTop (nhds (1 / 1)) :=
        (hU_tendsto.comp (tendsto_id.atTop_add tendsto_const_nhds)).div hU_tendsto one_ne_zero
      have hconst_d : ∀ x : ℝ, U ((x + δ : ℝ) : ℂ) / U (x : ℂ) = Complex.exp (b 1 * (δ : ℂ)) := by
        intro x
        rw [hU_exp ((x + δ : ℝ) : ℂ), hU_exp (x : ℂ)]
        push_cast
        rw [mul_add, Complex.exp_add]
        have hne1 : U 0 ≠ 0 := hU_ne 0
        have hne2 : Complex.exp (b 1 * (x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hne1, hne2]
      simp_rw [hconst_d, div_one] at hlim_d
      exact tendsto_nhds_unique tendsto_const_nhds hlim_d
    have hd1 : HasDerivAt (fun δ : ℝ => Complex.exp (b 1 * (δ : ℂ))) (b 1) 0 := by
      have hc : HasDerivAt (fun w : ℂ => Complex.exp (b 1 * w)) (b 1) (0 : ℂ) := by
        have hl : HasDerivAt (fun w : ℂ => b 1 * w) (b 1) (0 : ℂ) := by
          have h := (hasDerivAt_id (0 : ℂ)).const_mul (b 1)
          rw [mul_one] at h; exact h
        have h := (Complex.hasDerivAt_exp (b 1 * (0 : ℂ))).comp (0 : ℂ) hl
        rw [mul_zero, Complex.exp_zero, one_mul] at h
        exact h
      exact hc.comp_ofReal
    have hd0 : HasDerivAt (fun δ : ℝ => Complex.exp (b 1 * (δ : ℂ))) 0 0 := by
      have heq : (fun δ : ℝ => Complex.exp (b 1 * (δ : ℂ))) = fun _ => 1 := funext hexp_one
      rw [heq]; exact hasDerivAt_const 0 1
    exact hd1.unique hd0
  have hU_one : ∀ z : ℂ, U z = 1 := by
    have hU0 : U 0 = 1 := by
      have hconst : (fun x : ℝ => U (x : ℂ)) = fun _ => U 0 := by
        ext x; rw [hU_exp, hb1_zero, zero_mul, Complex.exp_zero, mul_one]
      rw [hconst] at hU_tendsto
      exact tendsto_nhds_unique tendsto_const_nhds hU_tendsto
    intro z
    rw [hU_exp z, hb1_zero, zero_mul, Complex.exp_zero, mul_one, hU0]
  let K' : Finset ℝ := K.filter (fun γ => a γ ≠ 0)
  have hK'_ne : K'.Nonempty := by
    obtain ⟨γ, hγ, ha⟩ := hne
    exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, ha⟩⟩
  let γ₀ : ℝ := K'.min' hK'_ne
  have hγ₀_mem : γ₀ ∈ K' := Finset.min'_mem K' hK'_ne
  have hγ₀_ne : a γ₀ ≠ 0 := (Finset.mem_filter.mp hγ₀_mem).2
  have hsum_zero : ∀ x : ℝ, ∑ γ ∈ K', a γ * Complex.exp (-(γ : ℂ) * (x : ℂ)) = 0 := by
    intro x
    have h1 := hU_one (x : ℂ)
    simp only [U] at h1
    have h0 : ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * (x : ℂ)) = 0 := by
      simpa using sub_eq_zero.mpr h1
    rw [← h0]
    exact Finset.sum_filter_of_ne fun γ _ h => by
      intro ha0; simp [ha0] at h
  have hlim_a : Tendsto (fun x : ℝ =>
      Complex.exp ((γ₀ : ℂ) * (x : ℂ)) * ∑ γ ∈ K', a γ * Complex.exp (-(γ : ℂ) * (x : ℂ)))
      atTop (nhds (a γ₀)) := by
    have hrew : ∀ x : ℝ,
        Complex.exp ((γ₀ : ℂ) * (x : ℂ)) * ∑ γ ∈ K', a γ * Complex.exp (-(γ : ℂ) * (x : ℂ)) =
        ∑ γ ∈ K', a γ * Complex.exp (((γ₀ - γ : ℝ) : ℂ) * (x : ℂ)) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, mul_comm (Complex.exp _) (a γ), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hrew]
    have htarget : a γ₀ = ∑ γ ∈ K', if γ = γ₀ then a γ else 0 := by
      rw [Finset.sum_eq_single γ₀]
      · simp
      · intro γ _ hne; simp [hne]
      · intro h; exact absurd hγ₀_mem h
    rw [htarget]
    refine tendsto_finsetSum _ fun γ hγ => ?_
    by_cases hEq : γ = γ₀
    · subst hEq
      simp only [↓reduceIte, sub_self, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      exact tendsto_const_nhds
    · simp only [hEq, ↓reduceIte]
      have hlt : γ₀ < γ := lt_of_le_of_ne (Finset.min'_le K' γ hγ) (Ne.symm hEq)
      have hneg : γ₀ - γ < 0 := sub_neg.mpr hlt
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have heq : (fun x : ℝ => ‖a γ * Complex.exp (((γ₀ - γ : ℝ) : ℂ) * (x : ℂ))‖) =
          fun x : ℝ => ‖a γ‖ * Real.exp ((γ₀ - γ) * x) := by
        ext x
        rw [norm_mul, Complex.norm_exp]
        simp
      rw [heq]
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)).const_mul ‖a γ‖
  have hlim_zero : Tendsto (fun x : ℝ =>
      Complex.exp ((γ₀ : ℂ) * (x : ℂ)) * ∑ γ ∈ K', a γ * Complex.exp (-(γ : ℂ) * (x : ℂ)))
      atTop (nhds 0) := by
    simp_rw [hsum_zero, mul_zero]
    exact tendsto_const_nhds
  exact hγ₀_ne (tendsto_nhds_unique hlim_a hlim_zero)

/-- Cauchy root bound for monic polynomials over `ℂ`. -/
lemma norm_le_cauchy_bound {N : ℕ} (hN : 1 ≤ N) {C : Fin N → ℂ} {μ : ℂ}
    (hroot : μ ^ N + ∑ k : Fin N, C k * μ ^ (k : ℕ) = 0) :
    ‖μ‖ ≤ max 1 (∑ k : Fin N, ‖C k‖) := by
  by_cases h1 : ‖μ‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    have hpos : 0 < ‖μ‖ := lt_trans zero_lt_one h1
    have hpow_pos : 0 < ‖μ‖ ^ (N - 1) := pow_pos hpos (N - 1)
    have hle : ‖μ‖ ^ N ≤ (∑ k : Fin N, ‖C k‖) * ‖μ‖ ^ (N - 1) := by
      have heq : μ ^ N = -(∑ k : Fin N, C k * μ ^ (k : ℕ)) := eq_neg_of_add_eq_zero_left hroot
      rw [← norm_pow, heq, norm_neg]
      calc ‖∑ k : Fin N, C k * μ ^ (k : ℕ)‖
          ≤ ∑ k : Fin N, ‖C k * μ ^ (k : ℕ)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin N, ‖C k‖ * ‖μ‖ ^ (N - 1) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_pow]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact pow_le_pow_right₀ h1.le (Nat.le_sub_one_of_lt k.isLt)
        _ = (∑ k : Fin N, ‖C k‖) * ‖μ‖ ^ (N - 1) := by rw [← Finset.sum_mul]
    have hpow_eq : ‖μ‖ ^ N = ‖μ‖ * ‖μ‖ ^ (N - 1) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, pow_succ']
    rw [hpow_eq] at hle
    exact (le_of_mul_le_mul_right hle hpow_pos).trans (le_max_right _ _)

/-- Main analytic contradiction: if `U(s) = 1 + ∑ γ ∈ K, a γ * exp (-γ * s)` (`γ > 0`) satisfies
a monic polynomial equation in `c * exp (-α * log (U s))` (`α > 0`, `c > 0`) with entire
coefficients for `Re s ≥ S₀`, then `U(s) = 1` identically. -/
theorem expSum_eq_one_of_monic_poly {K : Finset ℝ} (hK : ∀ γ ∈ K, 0 < γ)
    {a : ℝ → ℂ} {N : ℕ} (hN : 1 ≤ N) {C : Fin N → ℂ → ℂ}
    (hC_diff : ∀ k : Fin N, Differentiable ℂ (C k))
    {α c S₀ : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hsmall : ∀ s : ℂ, S₀ ≤ s.re →
      ‖∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s)‖ ≤ 1 / 2)
    (hpoly : ∀ s : ℂ, S₀ ≤ s.re →
      let μ := (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log
        (1 + ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s)))
      μ ^ N + ∑ k : Fin N, C k s * μ ^ (k : ℕ) = 0) :
    ∀ s : ℂ, 1 + ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s) = 1 := by
  let U : ℂ → ℂ := fun s => 1 + ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s)
  have hU_diff : Differentiable ℂ U := differentiable_expSum K a
  suffices hzero : ∀ γ ∈ K, a γ = 0 by
    intro s
    have h0 : ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s) = 0 :=
      Finset.sum_eq_zero fun γ hγ => by rw [hzero γ hγ, zero_mul]
    rw [h0, add_zero]
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀⟩ := exists_zero_of_expSum_ne_one hK hne
  set R₁ : ℝ := max 1 (S₀ + 1 - s₀.re)
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR₁_re : S₀ + 1 ≤ s₀.re + R₁ := by
    have := le_max_right (1 : ℝ) (S₀ + 1 - s₀.re); dsimp [R₁]; linarith
  let Z₀ : Set ℝ := { τ ∈ Set.Icc (0 : ℝ) R₁ | U (s₀ + (τ : ℂ)) = 0 }
  have hZ₀_compact : IsCompact Z₀ := by
    have hclosed : IsClosed { τ : ℝ | U (s₀ + (τ : ℂ)) = 0 } :=
      isClosed_eq (hU_diff.continuous.comp (continuous_const.add Complex.continuous_ofReal))
        continuous_const
    exact isCompact_Icc.inter_right hclosed
  have hZ₀_nonempty : Z₀.Nonempty := ⟨0, ⟨le_rfl, hR₁_pos.le⟩, by simpa [U] using hs₀⟩
  set τstar : ℝ := sSup Z₀
  have hτ_mem : τstar ∈ Z₀ := hZ₀_compact.sSup_mem hZ₀_nonempty
  have hτ_Icc : τstar ∈ Set.Icc (0 : ℝ) R₁ := hτ_mem.1
  have hτ_zero : U (s₀ + (τstar : ℂ)) = 0 := hτ_mem.2
  have hU_ne_ge : ∀ s : ℂ, S₀ ≤ s.re → U s ≠ 0 := by
    intro s hs h0
    have hle := hsmall s hs
    have h1 : ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s) = -1 :=
      eq_neg_of_add_eq_zero_right h0
    rw [h1, norm_neg, norm_one] at hle
    norm_num at hle
  have hτ_lt : τstar < R₁ := by
    refine lt_of_le_of_ne hτ_Icc.2 fun heq => ?_
    rw [heq] at hτ_zero
    exact hU_ne_ge (s₀ + (R₁ : ℂ)) (by simp; linarith) hτ_zero
  set sstar : ℂ := s₀ + (τstar : ℂ)
  set x₁ : ℝ := R₁ - τstar
  have hx₁_pos : 0 < x₁ := sub_pos.mpr hτ_lt
  have hsstar_zero : U sstar = 0 := hτ_zero
  have hf_ne : ∀ x : ℝ, 0 < x → U (sstar + (x : ℂ)) ≠ 0 := by
    intro x hx
    by_cases hle : x ≤ x₁
    · intro h0
      have hmem : τstar + x ∈ Z₀ := by
        refine ⟨⟨by linarith [hτ_Icc.1], by dsimp [x₁] at hle; linarith⟩, ?_⟩
        have heq : s₀ + ((τstar + x : ℝ) : ℂ) = sstar + (x : ℂ) := by
          dsimp [sstar]; push_cast; ring
        rwa [heq]
      have hle_sup : τstar + x ≤ τstar := le_csSup hZ₀_compact.bddAbove hmem
      linarith
    · push Not at hle
      have hre : S₀ ≤ (sstar + (x : ℂ)).re := by
        simp only [sstar, Complex.add_re, Complex.ofReal_re]
        dsimp [x₁] at hle; linarith
      exact hU_ne_ge _ hre
  let q : ℂ → ℂ := fun z => deriv U z / U z
  let f : ℝ → ℂ := fun x => U (sstar + (x : ℂ))
  let L : ℝ → ℂ := fun x => Complex.log (f x₁) + ∫ u in x₁..x, q (sstar + (u : ℂ))
  have hq_contOn : ContinuousOn (fun u : ℝ => q (sstar + (u : ℂ))) (Set.Ioi 0) := by
    intro u hu
    have hdU : ContinuousAt (fun x : ℝ => deriv U (sstar + (x : ℂ))) u :=
      hU_diff.deriv.continuous.continuousAt.comp
        ((continuous_const.add Complex.continuous_ofReal).continuousAt)
    have hU_c : ContinuousAt (fun x : ℝ => U (sstar + (x : ℂ))) u :=
      hU_diff.continuous.continuousAt.comp
        ((continuous_const.add Complex.continuous_ofReal).continuousAt)
    exact (hdU.div hU_c (hf_ne u hu)).continuousWithinAt
  have hL_local : ∀ x₀ : ℝ, 0 < x₀ →
      ∃ (δ : ℝ) (L_loc : ℂ → ℂ), 0 < δ ∧
        DifferentiableOn ℂ L_loc (Metric.ball (x₀ : ℂ) δ) ∧
        (∀ w ∈ Metric.ball (x₀ : ℂ) δ, HasDerivAt L_loc (q (sstar + w)) w) ∧
        (∀ x : ℝ, |x - x₀| < δ → L x = L_loc (x : ℂ)) := by
    intro x₀ hx₀
    have hU_cont : Continuous (fun w : ℂ => U (sstar + w)) :=
      hU_diff.continuous.comp (continuous_const.add continuous_id)
    have hopen : IsOpen { w : ℂ | U (sstar + w) ≠ 0 } :=
      isOpen_ne.preimage hU_cont
    have hmem : (x₀ : ℂ) ∈ { w : ℂ | U (sstar + w) ≠ 0 } := hf_ne x₀ hx₀
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen (x₀ : ℂ) hmem
    set δ : ℝ := min (ρ / 2) (x₀ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hρ_pos) (half_pos hx₀)
    have hδ_lt_ρ : δ < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos)
    have hδ_lt_x0 : δ < x₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hx₀)
    have hq_diff_cb : DifferentiableOn ℂ (fun w : ℂ => q (sstar + w)) (Metric.closedBall (x₀ : ℂ) δ) := by
      intro w hw
      have hne_w : U (sstar + w) ≠ 0 :=
        hρ_sub (Metric.closedBall_subset_ball hδ_lt_ρ hw)
      have h1 : DifferentiableAt ℂ (fun z : ℂ => deriv U (sstar + z)) w :=
        hU_diff.deriv.differentiableAt.comp w ((differentiableAt_const sstar).add differentiableAt_id)
      have h2 : DifferentiableAt ℂ (fun z : ℂ => U (sstar + z)) w :=
        hU_diff.differentiableAt.comp w ((differentiableAt_const sstar).add differentiableAt_id)
      exact (h1.div h2 hne_w).differentiableWithinAt
    obtain ⟨a_loc, ha_sum, ha_eq⟩ := exists_pow_series_on_ball hδ_pos hq_diff_cb
    let b_loc : ℕ → ℂ := fun n => match n with | 0 => 0 | k + 1 => a_loc k / ((k + 1 : ℕ) : ℂ)
    have hb_sum : ∀ r : ℝ, 0 ≤ r → r < δ → Summable (fun n : ℕ => ‖b_loc n‖ * r ^ n) := by
      intro r hr0 hrδ
      rw [← summable_nat_add_iff 1]
      have hs := (ha_sum r hr0 hrδ).mul_right r
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hs
      simp only [b_loc, norm_div, Complex.norm_natCast, pow_succ]
      have h1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hdiv : ‖a_loc k‖ / ((k + 1 : ℕ) : ℝ) ≤ ‖a_loc k‖ := div_le_self (norm_nonneg _) h1
      calc ‖a_loc k‖ / ((k + 1 : ℕ) : ℝ) * (r ^ k * r)
          ≤ ‖a_loc k‖ * (r ^ k * r) := by gcongr
        _ = ‖a_loc k‖ * r ^ k * r := by ring
    let L_loc : ℂ → ℂ := fun w => L x₀ + ∑' n : ℕ, b_loc n * (w - (x₀ : ℂ)) ^ n
    have hLloc_deriv : ∀ w ∈ Metric.ball (x₀ : ℂ) δ, HasDerivAt L_loc (q (sstar + w)) w := by
      intro w hw
      have hw' : ‖w - (x₀ : ℂ)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hd0 := hasDerivAt_tsum_pow_series (a := b_loc) hδ_pos hb_sum hw'
      have hd1 : HasDerivAt (fun z : ℂ => ∑' n : ℕ, b_loc n * (z - (x₀ : ℂ)) ^ n)
          (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b_loc (n + 1) * (w - (x₀ : ℂ)) ^ n) w := by
        have h := hd0.comp w ((hasDerivAt_id w).sub_const (x₀ : ℂ))
        rw [mul_one] at h
        exact h
      have hsum_eq : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * b_loc (n + 1) * (w - (x₀ : ℂ)) ^ n) =
          q (sstar + w) := by
        rw [ha_eq w hw']
        refine tsum_congr fun n => ?_
        simp only [b_loc]
        have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        rw [mul_div_cancel₀ _ hne]
      rw [hsum_eq] at hd1
      exact hd1.const_add (L x₀)
    refine ⟨δ, L_loc, hδ_pos, fun w hw => (hLloc_deriv w hw).differentiableAt.differentiableWithinAt,
      hLloc_deriv, fun x hx => ?_⟩
    have hx_pos : 0 < x := by
      have : -(x - x₀) < δ := (neg_le_abs _).trans_lt hx
      linarith
    have hsub_x1_x0 : Set.uIcc x₁ x₀ ⊆ Set.Ioi (0 : ℝ) := fun u hu => by
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le hx₁_pos h1
      · exact lt_of_lt_of_le hx₀ h1
    have hsub_x0_x : Set.uIcc x₀ x ⊆ Set.Ioi (0 : ℝ) := fun u hu => by
      rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact lt_of_lt_of_le hx₀ h1
      · exact lt_of_lt_of_le hx_pos h1
    have hint1 : IntervalIntegrable (fun u : ℝ => q (sstar + (u : ℂ))) volume x₁ x₀ :=
      (hq_contOn.mono hsub_x1_x0).intervalIntegrable
    have hint2 : IntervalIntegrable (fun u : ℝ => q (sstar + (u : ℂ))) volume x₀ x :=
      (hq_contOn.mono hsub_x0_x).intervalIntegrable
    have hftc : ∫ u in x₀..x, q (sstar + (u : ℂ)) = L_loc (x : ℂ) - L_loc (x₀ : ℂ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => L_loc (u : ℂ))
        (fun u hu => ?_) hint2
      have hu_dist : |u - x₀| < δ := by
        rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
          exact lt_of_le_of_lt (sub_le_sub_right h2 x₀) ((le_abs_self _).trans_lt hx)
        · rw [abs_of_nonpos (sub_nonpos.mpr h2)]
          have : -(x - x₀) < δ := (neg_le_abs _).trans_lt hx
          linarith
      have hu_ball : (u : ℂ) ∈ Metric.ball (x₀ : ℂ) δ := by
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hu_dist
      exact (hLloc_deriv (u : ℂ) hu_ball).comp_ofReal
    have hLloc_x0 : L_loc (x₀ : ℂ) = L x₀ := by
      simp only [L_loc, sub_self]
      have h0 : (∑' n : ℕ, b_loc n * (0 : ℂ) ^ n) = 0 := by
        rw [tsum_eq_single 0]
        · simp [b_loc]
        · intro n hn; simp [zero_pow hn]
      rw [h0, add_zero]
    calc L x = Complex.log (f x₁) + ((∫ u in x₁..x₀, q (sstar + (u : ℂ))) +
          (∫ u in x₀..x, q (sstar + (u : ℂ)))) := by
          simp only [L]
          rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      _ = L x₀ + (L_loc (x : ℂ) - L x₀) := by simp only [L, hftc, hLloc_x0]; ring
      _ = L_loc (x : ℂ) := by ring
  have hL_deriv : ∀ x : ℝ, 0 < x → HasDerivAt L (q (sstar + (x : ℂ))) x := by
    intro x hx
    obtain ⟨δ, L_loc, hδ_pos, _, hderiv, heq⟩ := hL_local x hx
    have hloc : L =ᶠ[nhds x] fun u : ℝ => L_loc (u : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds x hδ_pos] with u hu
      exact heq u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
    have hd : HasDerivAt (fun u : ℝ => L_loc (u : ℂ)) (q (sstar + (x : ℂ))) x :=
      (hderiv (x : ℂ) (Metric.mem_ball_self hδ_pos)).comp_ofReal
    exact hd.congr_of_eventuallyEq hloc
  have hL_analytic : AnalyticOnNhd ℝ L (Set.Ioi 0) := by
    intro x hx
    obtain ⟨δ, L_loc, hδ_pos, hdiff, _, heq⟩ := hL_local x hx
    have hloc : L =ᶠ[nhds x] fun u : ℝ => L_loc (u : ℂ) := by
      filter_upwards [Metric.ball_mem_nhds x hδ_pos] with u hu
      exact heq u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
    have ha_c : AnalyticAt ℂ L_loc (x : ℂ) :=
      hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    have ha_r : AnalyticAt ℝ (fun u : ℝ => L_loc (u : ℂ)) x :=
      (ha_c.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)
    exact ha_r.congr hloc.symm
  have hexp_L : ∀ x : ℝ, 0 < x → Complex.exp (L x) = f x := by
    intro x hx
    let φ : ℝ → ℂ := fun u => Complex.exp (-L u) * f u
    have hφ_deriv : ∀ u ∈ Set.uIcc x₁ x, HasDerivAt φ 0 u := by
      intro u hu
      have hu_pos : 0 < u := by
        rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact lt_of_lt_of_le hx₁_pos h1
        · exact lt_of_lt_of_le hx h1
      have hLd := hL_deriv u hu_pos
      have hfd : HasDerivAt f (deriv U (sstar + (u : ℂ))) u :=
        hasDerivAt_comp_add_ofReal (hU_diff (sstar + (u : ℂ))).hasDerivAt
      have hexp_d : HasDerivAt (fun t : ℝ => Complex.exp (-L t))
          (Complex.exp (-L u) * -q (sstar + (u : ℂ))) u :=
        (Complex.hasDerivAt_exp (-L u)).comp u hLd.neg
      have hprod := hexp_d.mul hfd
      have hzero : Complex.exp (-L u) * -q (sstar + (u : ℂ)) * f u +
          Complex.exp (-L u) * deriv U (sstar + (u : ℂ)) = 0 := by
        simp only [q, f]
        have hne_u := hf_ne u hu_pos
        field_simp [hne_u]
        ring
      rwa [hzero] at hprod
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hsub
    have hEq : φ x = φ x₁ := sub_eq_zero.mp hsub.symm
    have hφx1 : φ x₁ = 1 := by
      have hLx1 : L x₁ = Complex.log (f x₁) := by simp [L]
      have hfx1_ne : f x₁ ≠ 0 := hf_ne x₁ hx₁_pos
      simp only [φ, hLx1, Complex.exp_neg]
      rw [Complex.exp_log hfx1_ne, inv_mul_cancel₀ hfx1_ne]
    rw [hφx1] at hEq
    have hEq' : Complex.exp (-L x) * f x = 1 := hEq
    calc Complex.exp (L x) = Complex.exp (L x) * (Complex.exp (-L x) * f x) := by rw [hEq', mul_one]
      _ = f x := by rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hL_eq_log : ∀ x : ℝ, x₁ ≤ x → L x = Complex.log (f x) := by
    intro x hx
    have hderiv_diff : ∀ u ∈ Set.uIcc x₁ x, HasDerivAt (fun t : ℝ => L t - Complex.log (f t)) 0 u := by
      intro u hu
      have hu_ge : x₁ ≤ u := by
        rw [Set.uIcc_of_le hx] at hu; exact hu.1
      have hu_pos : 0 < u := lt_of_lt_of_le hx₁_pos hu_ge
      have hu_re : S₀ ≤ (sstar + (u : ℂ)).re := by
        simp only [sstar, Complex.add_re, Complex.ofReal_re]
        dsimp [x₁] at hu_ge; linarith
      have hslit : f u ∈ Complex.slitPlane := by
        left
        have hsm := hsmall (sstar + (u : ℂ)) hu_re
        have hre : -(∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * (sstar + (u : ℂ)))).re ≤
            ‖∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * (sstar + (u : ℂ)))‖ :=
          (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        simp only [f, U, Complex.add_re, Complex.one_re]
        linarith
      have hlog_c : HasDerivAt (fun z : ℂ => Complex.log (U z)) (q (sstar + (u : ℂ))) (sstar + (u : ℂ)) := by
        have h1 := (Complex.hasDerivAt_log hslit).comp (sstar + (u : ℂ)) (hU_diff (sstar + (u : ℂ))).hasDerivAt
        have h2 : (U (sstar + (u : ℂ)))⁻¹ * deriv U (sstar + (u : ℂ)) = q (sstar + (u : ℂ)) := by
          dsimp only [q]
          rw [div_eq_mul_inv, mul_comm]
        rw [h2] at h1
        exact h1
      have hlogd : HasDerivAt (fun t : ℝ => Complex.log (f t)) (q (sstar + (u : ℂ))) u :=
        hasDerivAt_comp_add_ofReal hlog_c
      have hsubd := (hL_deriv u hu_pos).sub hlogd
      rw [sub_self] at hsubd
      exact hsubd
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_diff intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hsub
    have hLx1 : L x₁ = Complex.log (f x₁) := by simp [L]
    have hEq := sub_eq_zero.mp hsub.symm
    rw [hLx1, sub_self, sub_eq_zero] at hEq
    exact hEq
  let μ : ℝ → ℂ := fun x => (c : ℂ) * Complex.exp (-(α : ℂ) * L x)
  let H : ℝ → ℂ := fun x => μ x ^ N + ∑ k : Fin N, C k (sstar + (x : ℂ)) * μ x ^ (k : ℕ)
  have hμ_analytic : AnalyticOnNhd ℝ μ (Set.Ioi 0) := by
    intro x hx
    have h1 : AnalyticAt ℝ (fun u : ℝ => -(α : ℂ) * L u) x :=
      analyticAt_const.mul (hL_analytic x hx)
    have h2 : AnalyticAt ℝ (fun u : ℝ => Complex.exp (-(α : ℂ) * L u)) x :=
      ((Complex.differentiable_exp.analyticAt _).restrictScalars (𝕜 := ℝ)).comp h1
    exact analyticAt_const.mul h2
  have hH_analytic : AnalyticOnNhd ℝ H (Set.Ioi 0) := by
    intro x hx
    refine ((hμ_analytic x hx).pow N).add (Finset.analyticAt_fun_sum _ fun k _ => ?_)
    have hCk : AnalyticAt ℝ (fun u : ℝ => C k (sstar + (u : ℂ))) x :=
      (((hC_diff k).analyticAt _).restrictScalars (𝕜 := ℝ)).comp
        (analyticAt_const.add (Complex.ofRealCLM.analyticAt x))
    exact hCk.mul ((hμ_analytic x hx).pow (k : ℕ))
  have hH_ev0 : H =ᶠ[nhds (x₁ + 1)] 0 := by
    have hmem : Set.Ioi x₁ ∈ nhds (x₁ + 1) := isOpen_Ioi.mem_nhds (lt_add_one x₁)
    filter_upwards [hmem] with x hx
    have hx_ge : x₁ ≤ x := le_of_lt hx
    have hre : S₀ ≤ (sstar + (x : ℂ)).re := by
      simp only [sstar, Complex.add_re, Complex.ofReal_re]
      dsimp [x₁] at hx_ge; linarith
    have hμ_eq : μ x = (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (f x)) := by
      simp only [μ, hL_eq_log x hx_ge]
    simpa [H, hμ_eq, f, U] using hpoly (sstar + (x : ℂ)) hre
  have hH_zero : ∀ x : ℝ, 0 < x → H x = 0 := fun x hx =>
    hH_analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_Ioi (0 : ℝ)).isPreconnected (by linarith : (0 : ℝ) < x₁ + 1) hH_ev0 hx
  have hC_bdd : ∃ B : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) x₁, ∑ k : Fin N, ‖C k (sstar + (x : ℂ))‖ ≤ B := by
    have hcont : Continuous (fun x : ℝ => ∑ k : Fin N, ‖C k (sstar + (x : ℂ))‖) :=
      continuous_finsetSum _ fun k _ =>
        ((hC_diff k).continuous.comp (continuous_const.add Complex.continuous_ofReal)).norm
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨B, fun x hx => ?_⟩
    have h := hB x hx
    rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
  obtain ⟨B, hB⟩ := hC_bdd
  have hμ_bdd : ∀ x : ℝ, 0 < x → x ≤ x₁ → ‖μ x‖ ≤ max 1 B := by
    intro x hx0 hxx1
    have hcb := norm_le_cauchy_bound hN (hH_zero x hx0)
    exact hcb.trans (max_le_max_left 1 (hB x ⟨hx0.le, hxx1⟩))
  have hf_lim0 : Tendsto (fun x : ℝ => ‖f x‖) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hcont : Continuous f := hU_diff.continuous.comp (continuous_const.add Complex.continuous_ofReal)
    have h0 : f 0 = 0 := by simpa [f] using hsstar_zero
    have h1 : Tendsto (fun x : ℝ => ‖f x‖) (nhds 0) (nhds 0) := by
      simpa [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.norm
    exact h1.mono_left nhdsWithin_le_nhds
  let M_target : ℝ := max 1 B + 1
  have hM_pos : 0 < M_target := by dsimp [M_target]; linarith [le_max_left (1 : ℝ) B]
  let ε : ℝ := (c / M_target) ^ (1 / α)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos hc hM_pos) (1 / α)
  have hev_lt : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), ‖f x‖ < ε :=
    hf_lim0.eventually (gt_mem_nhds hε_pos)
  have hev_Ioo : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x ∧ x ≤ x₁ := by
    have h1 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < x := self_mem_nhdsWithin
    have h2 : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0), x < x₁ :=
      nhdsWithin_le_nhds (gt_mem_nhds hx₁_pos)
    exact h1.and (h2.mono fun _ h => h.le)
  obtain ⟨x, ⟨hx0, hxx1⟩, hfx_lt⟩ := (hev_Ioo.and hev_lt).exists
  have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.mpr (hf_ne x hx0)
  have hnorm_μ : ‖μ x‖ = c * ‖f x‖ ^ (-α) := by
    simp only [μ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.norm_exp]
    have hre_eq : (-(α : ℂ) * L x).re = -α * (L x).re := by simp
    have hLre : (L x).re = Real.log ‖f x‖ := by
      have h1 : Real.exp (L x).re = ‖f x‖ := by rw [← Complex.norm_exp, hexp_L x hx0]
      rw [← h1, Real.log_exp]
    rw [hre_eq, hLre, Real.rpow_def_of_pos hfx_pos, mul_comm (-α)]
  have hμ_gt : M_target < ‖μ x‖ := by
    rw [hnorm_μ]
    have hpow_lt : ‖f x‖ ^ α < c / M_target := by
      calc ‖f x‖ ^ α < ε ^ α := Real.rpow_lt_rpow hfx_pos.le hfx_lt hα
        _ = (c / M_target) ^ ((1 / α) * α) := by
            simp only [ε, ← Real.rpow_mul (div_pos hc hM_pos).le]
        _ = c / M_target := by rw [one_div_mul_cancel hα.ne', Real.rpow_one]
    have hpos_pow : 0 < ‖f x‖ ^ α := Real.rpow_pos_of_pos hfx_pos α
    rw [Real.rpow_neg hfx_pos.le, ← div_eq_mul_inv, lt_div_iff₀ hpos_pow]
    have h1 := (lt_div_iff₀ hM_pos).mp hpow_lt
    linarith
  dsimp [M_target] at hμ_gt
  linarith [hμ_bdd x hx0 hxx1]

end MO244854_Part3

namespace MO244854_Part4A

open scoped BigOperators Matrix
open Filter Topology MO244854_Part1 MO244854_Part2

/-! ## Section 4A.1: Dominant irreducible composition factor -/

lemma roots_dvd_of_dvd_monic {p q : Polynomial ℂ} (hp : p ≠ 0) (hdvd : q ∣ p) :
    q.roots ≤ p.roots := by
  obtain ⟨r, rfl⟩ := hdvd
  have hq : q ≠ 0 := left_ne_zero_of_mul hp
  have hr : r ≠ 0 := right_ne_zero_of_mul hp
  rw [Polynomial.roots_mul (mul_ne_zero hq hr)]
  exact Multiset.le_add_right _ _

lemma specRad_le_of_dvd_charpoly {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hdvd : A.charpoly ∣ B.charpoly) :
    specRad A ≤ specRad B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : specRad A = 0 := by
      have hc := card_roots_charpoly A
      have hmt : A.charpoly.roots = 0 := Multiset.card_eq_zero.mp hc
      simp [specRad]
    rw [h0]
    exact specRad_nonneg B
  · obtain ⟨μ, hμ, hμn⟩ := exists_root_norm_eq_specRad hn A
    rw [← hμn]
    have hle := roots_dvd_of_dvd_monic B.charpoly_monic.ne_zero hdvd
    exact norm_le_specRad B (Multiset.mem_of_le hle hμ)

lemma specRad_eq_sup_of_charpoly_prod {N q : ℕ} (hq : 0 < q) (dims : Fin q → ℕ)
    (hdims : ∀ j, 0 < dims j) (M : Matrix (Fin N) (Fin N) ℂ)
    (τ : ∀ j : Fin q, Matrix (Fin (dims j)) (Fin (dims j)) ℂ)
    (hcp : M.charpoly = ∏ j : Fin q, (τ j).charpoly) :
    (∀ j : Fin q, specRad (τ j) ≤ specRad M) ∧
    (∃ j : Fin q, specRad (τ j) = specRad M) := by
  have hle : ∀ j : Fin q, specRad (τ j) ≤ specRad M := by
    intro j
    apply specRad_le_of_dvd_charpoly
    rw [hcp]
    exact Finset.dvd_prod_of_mem (fun i => (τ i).charpoly) (Finset.mem_univ j)
  refine ⟨hle, ?_⟩
  have hprod_ne : (∏ j : Fin q, (τ j).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => (τ j).charpoly_monic.ne_zero
  have hroots : M.charpoly.roots = ∑ j : Fin q, (τ j).charpoly.roots := by
    rw [hcp, Polynomial.roots_prod _ _ hprod_ne]
    suffices ∀ (s : Finset (Fin q)),
        s.val.bind (fun i => (τ i).charpoly.roots) = ∑ j ∈ s, (τ j).charpoly.roots from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Finset.sum_insert ha, ih]
  have hN : 0 < N := by
    have hcard := card_roots_charpoly M
    rw [hroots, Multiset.card_sum] at hcard
    have h0 : 0 < (τ ⟨0, hq⟩).charpoly.roots.card := by
      rw [card_roots_charpoly]; exact hdims ⟨0, hq⟩
    have hle_sum : (τ ⟨0, hq⟩).charpoly.roots.card ≤ ∑ j : Fin q, (τ j).charpoly.roots.card :=
      Finset.single_le_sum (f := fun j : Fin q => (τ j).charpoly.roots.card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hq⟩ : Fin q))
    omega
  obtain ⟨μ, hμ, hμn⟩ := exists_root_norm_eq_specRad hN M
  rw [hroots] at hμ
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hμ
  refine ⟨j, le_antisymm (hle j) ?_⟩
  rw [← hμn]
  exact norm_le_specRad (τ j) hj

lemma opNormInf_one {n : ℕ} (hn : 0 < n) :
    opNormInf (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp only [opNormInf, hn, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    have hsum : ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ = 1 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    exact le_of_eq hsum
  · have hle := Finset.le_sup' (fun i : Fin n => ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖)
      (Finset.mem_univ (⟨0, hn⟩ : Fin n))
    have hsum : ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn⟩ j‖ = 1 := by
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    rwa [hsum] at hle

lemma opNormInf_le_matNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    opNormInf M ≤ matNorm M := by
  unfold opNormInf
  split_ifs with hn
  · refine Finset.sup'_le _ _ fun i _ => ?_
    exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  · exact matNorm_nonneg M

lemma opNormInf_list_prod_le {n : ℕ} (hn : 0 < n) (L : List (Matrix (Fin n) (Fin n) ℂ)) :
    opNormInf L.prod ≤ (L.map opNormInf).prod := by
  induction L with
  | nil => simp [opNormInf_one hn]
  | cons A t ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (opNormInf_mul A t.prod).trans
      (mul_le_mul_of_nonneg_left ih (opNormInf_nonneg A))

lemma list_prod_mem_of_mul {α : Type*} [Monoid α] {S : Set α}
    (hSmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (L : List α) (hLne : L ≠ []) (hL : ∀ A ∈ L, A ∈ S) :
    L.prod ∈ S := by
  induction L with
  | nil => exact absurd rfl hLne
  | cons A t ih =>
    cases t with
    | nil => simpa using hL A (by simp)
    | cons B t' =>
      rw [List.prod_cons]
      exact hSmul A (hL A (by simp)) _ (ih (List.cons_ne_nil _ _) fun X hX => hL X (by simp [hX]))

lemma map_list_prod_of_mul {α β : Type*} [Monoid α] [Monoid β] {S : Set α}
    (hSmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) {φ : α → β}
    (hφ : ∀ A ∈ S, ∀ B ∈ S, φ (A * B) = φ A * φ B)
    (L : List α) (hLne : L ≠ []) (hL : ∀ A ∈ L, A ∈ S) :
    φ L.prod = (L.map φ).prod := by
  induction L with
  | nil => exact absurd rfl hLne
  | cons A t ih =>
    cases t with
    | nil => simp
    | cons B t' =>
      have ht_mem : (B :: t').prod ∈ S :=
        list_prod_mem_of_mul hSmul (B :: t') (List.cons_ne_nil _ _) fun X hX => hL X (by simp [hX])
      calc φ (A :: B :: t').prod = φ (A * (B :: t').prod) := by rw [List.prod_cons]
        _ = φ A * φ (B :: t').prod := hφ A (hL A (by simp)) _ ht_mem
        _ = φ A * ((B :: t').map φ).prod := by
            rw [ih (List.cons_ne_nil _ _) fun X hX => hL X (by simp [hX])]
        _ = ((A :: B :: t').map φ).prod := by conv_rhs => rw [List.map_cons, List.prod_cons]

lemma pow_mem_of_mul {α : Type*} [Monoid α] {S : Set α}
    (hSmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) {A : α} (hA : A ∈ S) {k : ℕ} (hk : 0 < k) :
    A ^ k ∈ S := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hA
    · rw [pow_succ]; exact hSmul _ (ih hm) A hA

lemma map_pow_of_mul {α β : Type*} [Monoid α] [Monoid β] {S : Set α}
    (hSmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) {φ : α → β}
    (hφ : ∀ A ∈ S, ∀ B ∈ S, φ (A * B) = φ A * φ B)
    {A : α} (hA : A ∈ S) {k : ℕ} (hk : 0 < k) :
    φ (A ^ k) = (φ A) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [pow_succ, pow_succ, hφ _ (pow_mem_of_mul hSmul hA hm) A hA, ih hm]

lemma list_finRange_map_prod {r : ℕ} (g : Fin r → ℝ) :
    ((List.finRange r).map g).prod = ∏ i : Fin r, g i := by
  have hnodup : (List.finRange r).Nodup := List.nodup_finRange r
  have h1 : ∏ i : Fin r, g i = ((Finset.univ : Finset (Fin r)).val.map g).prod := rfl
  rw [h1]
  have hval : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := by
    ext i
    rw [Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_val.mpr (Finset.mem_univ i))]
    symm
    exact Multiset.count_eq_one_of_mem (by simpa using hnodup) (by simp)
  rw [hval, Multiset.map_coe, Multiset.prod_coe]

/-- Upper bound for the spectral radius of a finite product of powers `f_0^k * ... * f_{r-1}^k`. -/
lemma exists_list_prod_pow_upper {n r : ℕ} (hn : 0 < n) (f : Fin r → Matrix (Fin n) (Fin n) ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      specRad (((List.finRange r).map (fun i => (f i) ^ k)).prod) ≤
        C * (∏ i : Fin r, (specRad (f i) + ε)) ^ k := by
  have hex : ∀ i : Fin r, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      matNorm ((f i) ^ k) ≤ C * (specRad (f i) + ε) ^ k :=
    fun i => exists_matNorm_pow_le (f i) hε
  choose C hC_pos hC_le using hex
  refine ⟨∏ i : Fin r, C i, Finset.prod_pos fun i _ => hC_pos i, fun k hk => ?_⟩
  have hstep1 : specRad (((List.finRange r).map (fun i => (f i) ^ k)).prod) ≤
      (((List.finRange r).map (fun i => (f i) ^ k)).map opNormInf).prod :=
    (specRad_le_opNormInf _).trans (opNormInf_list_prod_le hn _)
  rw [List.map_map] at hstep1
  change specRad (((List.finRange r).map (fun i => (f i) ^ k)).prod) ≤
      ((List.finRange r).map (fun i => opNormInf ((f i) ^ k))).prod at hstep1
  rw [list_finRange_map_prod] at hstep1
  calc specRad (((List.finRange r).map (fun i => (f i) ^ k)).prod)
      ≤ ∏ i : Fin r, opNormInf ((f i) ^ k) := hstep1
    _ ≤ ∏ i : Fin r, (C i * (specRad (f i) + ε) ^ k) := by
        refine Finset.prod_le_prod (fun i _ => opNormInf_nonneg _) fun i _ => ?_
        exact (opNormInf_le_matNorm _).trans (hC_le i k hk)
    _ = (∏ i : Fin r, C i) * (∏ i : Fin r, (specRad (f i) + ε) ^ k) := Finset.prod_mul_distrib
    _ = (∏ i : Fin r, C i) * (∏ i : Fin r, (specRad (f i) + ε)) ^ k := by
        rw [Finset.prod_pow]

/-- If finite products of powers in a matrix semigroup achieve the asymptotic product of spectral
radii, then a single irreducible composition factor achieves `specRad` on the entire semigroup. -/
theorem exists_dominant_irred {N : ℕ} (hN : 0 < N)
    {S : Set (Matrix (Fin N) (Fin N) ℂ)}
    (hSmul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (hSpos : ∀ M ∈ S, 0 < specRad M)
    (hprod_lb : ∀ (r : ℕ) (_ : 0 < r) (f : Fin r → Matrix (Fin N) (Fin N) ℂ),
      (∀ i, f i ∈ S) → ∀ c : ℝ, 0 < c → c < ∏ i : Fin r, specRad (f i) →
      ∃ K : ℕ, ∀ k ≥ K, c ^ k < specRad (((List.finRange r).map (fun i => (f i) ^ k)).prod)) :
    ∃ (m : ℕ) (π : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin m) (Fin m) ℂ),
      0 < m ∧
      IsIrred (π '' S) ∧
      (∀ A ∈ S, ∀ B ∈ S, π (A * B) = π A * π B) ∧
      (∀ M ∈ S, (π M).charpoly ∣ M.charpoly) ∧
      (∀ M ∈ S, specRad (π M) = specRad M) := by
  obtain ⟨q, dims, τ, hq, hirr, hτ_mul, hcp⟩ := exists_irred_factors N hN S hSmul
  have hdims : ∀ j : Fin q, 0 < dims j := fun j => (hirr j).1
  have hle_all : ∀ j : Fin q, ∀ M ∈ S, specRad (τ j M) ≤ specRad M := by
    intro j M hM
    exact (specRad_eq_sup_of_charpoly_prod hq dims hdims M (fun i => τ i M) (hcp M hM)).1 j
  by_contra hno
  push Not at hno
  have hlt_each : ∀ j : Fin q, ∃ M ∈ S, specRad (τ j M) < specRad M := by
    intro j
    by_contra hall
    push Not at hall
    have heq : ∀ M ∈ S, specRad (τ j M) = specRad M := fun M hM =>
      le_antisymm (hle_all j M hM) (hall M hM)
    have hdvd : ∀ M ∈ S, (τ j M).charpoly ∣ M.charpoly := fun M hM => by
      rw [hcp M hM]
      exact Finset.dvd_prod_of_mem (fun i => (τ i M).charpoly) (Finset.mem_univ j)
    obtain ⟨M, hM, hne⟩ := hno (dims j) (τ j) (hdims j) (hirr j) (hτ_mul j) hdvd
    exact hne (heq M hM)
  choose f hf_mem hf_lt using hlt_each
  set P : ℝ := ∏ i : Fin q, specRad (f i)
  have hP_pos : 0 < P := Finset.prod_pos fun i _ => hSpos (f i) (hf_mem i)
  have hprod_lt : ∀ j : Fin q, ∏ i : Fin q, specRad (τ j (f i)) < P := by
    intro j
    rw [← Finset.mul_prod_erase Finset.univ (fun i => specRad (τ j (f i))) (Finset.mem_univ j)]
    dsimp only [P]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => specRad (f i)) (Finset.mem_univ j)]
    have hrest_le : ∏ i ∈ Finset.univ.erase j, specRad (τ j (f i)) ≤
        ∏ i ∈ Finset.univ.erase j, specRad (f i) :=
      Finset.prod_le_prod (fun i _ => specRad_nonneg _) (fun i _ => hle_all j (f i) (hf_mem i))
    have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase j, specRad (f i) :=
      Finset.prod_pos fun i _ => hSpos (f i) (hf_mem i)
    have hrest_nn : 0 ≤ ∏ i ∈ Finset.univ.erase j, specRad (τ j (f i)) :=
      Finset.prod_nonneg fun i _ => specRad_nonneg _
    have hfj_lt : specRad (τ j (f j)) < specRad (f j) := hf_lt j
    have hfj_nn : 0 ≤ specRad (τ j (f j)) := specRad_nonneg _
    calc specRad (τ j (f j)) * ∏ i ∈ Finset.univ.erase j, specRad (τ j (f i))
        ≤ specRad (τ j (f j)) * ∏ i ∈ Finset.univ.erase j, specRad (f i) :=
          mul_le_mul_of_nonneg_left hrest_le hfj_nn
      _ < specRad (f j) * ∏ i ∈ Finset.univ.erase j, specRad (f i) :=
          mul_lt_mul_of_pos_right hfj_lt hrest_pos
  -- Pick a single ε > 0 such that ∀ j, ∏ i, (specRad (τ j (f i)) + ε) < P
  have hex_eps : ∀ j : Fin q, ∃ ε : ℝ, 0 < ε ∧ ∏ i : Fin q, (specRad (τ j (f i)) + ε) < P := by
    intro j
    let g : ℝ → ℝ := fun x => ∏ i : Fin q, (specRad (τ j (f i)) + x)
    have hcont : Continuous g :=
      continuous_finsetProd _ fun i _ => continuous_const.add continuous_id
    have hg0 : g 0 < P := by simpa [g] using hprod_lt j
    have hev : ∀ᶠ x in nhds (0 : ℝ), g x < P :=
      hcont.continuousAt.eventually (gt_mem_nhds hg0)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    refine ⟨δ / 2, half_pos hδ, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  choose εj hεj_pos hεj_lt using hex_eps
  have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hex_eps_all : ∃ ε : ℝ, 0 < ε ∧ ∀ j : Fin q, ε ≤ εj j := by
    refine ⟨Finset.univ.inf' hq_ne εj, ?_,
      fun j => Finset.inf'_le εj (Finset.mem_univ j)⟩
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hq_ne εj
    rw [hj]; exact hεj_pos j
  obtain ⟨ε, hε_pos, hε_le⟩ := hex_eps_all
  let cj : Fin q → ℝ := fun j => ∏ i : Fin q, (specRad (τ j (f i)) + ε)
  have hcj_pos : ∀ j : Fin q, 0 < cj j := fun j =>
    Finset.prod_pos fun i _ => by linarith [specRad_nonneg (τ j (f i))]
  have hcj_lt : ∀ j : Fin q, cj j < P := by
    intro j
    calc cj j ≤ ∏ i : Fin q, (specRad (τ j (f i)) + εj j) :=
          Finset.prod_le_prod (fun i _ => by linarith [specRad_nonneg (τ j (f i))])
            (fun i _ => by linarith [hε_le j])
      _ < P := hεj_lt j
  have hex_c : ∃ c : ℝ, 0 < c ∧ c < P ∧ ∀ j : Fin q, cj j ≤ c := by
    refine ⟨Finset.univ.sup' hq_ne cj, ?_, ?_,
      fun j => Finset.le_sup' cj (Finset.mem_univ j)⟩
    · exact lt_of_lt_of_le (hcj_pos ⟨0, hq⟩) (Finset.le_sup' cj (Finset.mem_univ (⟨0, hq⟩ : Fin q)))
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hq_ne cj
      rw [hj]; exact hcj_lt j
  obtain ⟨c, hc_pos, hc_lt, hcj_le_c⟩ := hex_c
  set c' : ℝ := (c + P) / 2
  have hc_lt_c' : c < c' := by dsimp [c']; linarith
  have hc'_lt_P : c' < P := by dsimp [c']; linarith
  have hc'_pos : 0 < c' := lt_trans hc_pos hc_lt_c'
  have hupper : ∀ j : Fin q, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k →
      specRad (((List.finRange q).map (fun i => (τ j (f i)) ^ k)).prod) ≤ C * cj j ^ k :=
    fun j => exists_list_prod_pow_upper (hdims j) (fun i => τ j (f i)) hε_pos
  choose Cj hCj_pos hCj_le using hupper
  have hex_Cmax : ∃ Cmax : ℝ, 0 < Cmax ∧ ∀ j : Fin q, Cj j ≤ Cmax :=
    ⟨Finset.univ.sup' hq_ne Cj,
      lt_of_lt_of_le (hCj_pos ⟨0, hq⟩) (Finset.le_sup' Cj (Finset.mem_univ (⟨0, hq⟩ : Fin q))),
      fun j => Finset.le_sup' Cj (Finset.mem_univ j)⟩
  obtain ⟨Cmax, hCmax_pos, hCj_le_max⟩ := hex_Cmax
  have hratio_lt : c / c' < 1 := (div_lt_one hc'_pos).mpr hc_lt_c'
  have hratio_lim : Tendsto (fun k : ℕ => Cmax * (c / c') ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hc_pos.le hc'_pos.le)
      hratio_lt).const_mul Cmax
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hratio_lim) 1 zero_lt_one
  obtain ⟨K₂, hK₂⟩ := hprod_lb q hq f hf_mem c' hc'_pos hc'_lt_P
  set k : ℕ := max (max K₁ K₂) 1
  have hk_pos : 0 < k := by omega
  have hk_K1 : K₁ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_K2 : K₂ ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  set Lk : List (Matrix (Fin N) (Fin N) ℂ) := (List.finRange q).map (fun i => (f i) ^ k)
  have hLk_ne : Lk ≠ [] := by
    simp only [Lk, ne_eq, List.map_eq_nil_iff]
    intro h0
    have := congr_arg List.length h0
    simp at this; omega
  have hLk_mem : ∀ X ∈ Lk, X ∈ S := by
    intro X hX
    simp only [Lk, List.mem_map] at hX
    rcases hX with ⟨i, _, rfl⟩
    exact pow_mem_of_mul hSmul (hf_mem i) hk_pos
  have hPk_mem : Lk.prod ∈ S := list_prod_mem_of_mul hSmul Lk hLk_ne hLk_mem
  have hτ_Pk : ∀ j : Fin q, τ j Lk.prod =
      ((List.finRange q).map (fun i => (τ j (f i)) ^ k)).prod := by
    intro j
    rw [map_list_prod_of_mul hSmul (hτ_mul j) Lk hLk_ne hLk_mem]
    simp only [Lk, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    exact map_pow_of_mul hSmul (hτ_mul j) (hf_mem i) hk_pos
  have hCmax_bound : Cmax * c ^ k ≤ c' ^ k := by
    have h1 := hK₁ k hk_K1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCmax_pos.le
      (pow_nonneg (div_nonneg hc_pos.le hc'_pos.le) k))] at h1
    rw [div_pow] at h1
    have h2 : Cmax * c ^ k / c' ^ k < 1 := by simpa [mul_div_assoc] using h1
    exact le_of_lt ((div_lt_one (pow_pos hc'_pos k)).mp h2)
  have hall_le : ∀ j : Fin q, specRad (τ j Lk.prod) ≤ c' ^ k := by
    intro j
    rw [hτ_Pk j]
    calc specRad (((List.finRange q).map (fun i => (τ j (f i)) ^ k)).prod)
        ≤ Cj j * cj j ^ k := hCj_le j k hk_pos
      _ ≤ Cmax * c ^ k := mul_le_mul (hCj_le_max j)
          (pow_le_pow_left₀ (hcj_pos j).le (hcj_le_c j) k)
          (pow_nonneg (hcj_pos j).le k) hCmax_pos.le
      _ ≤ c' ^ k := hCmax_bound
  obtain ⟨j₀, hj₀⟩ := (specRad_eq_sup_of_charpoly_prod hq dims hdims Lk.prod
    (fun i => τ i Lk.prod) (hcp Lk.prod hPk_mem)).2
  have hle_c' : specRad Lk.prod ≤ c' ^ k := by rw [← hj₀]; exact hall_le j₀
  have hgt_c' : c' ^ k < specRad Lk.prod := hK₂ k hk_K2
  linarith

/-! ## Section 4A.2: Synthetic division polynomial and simple top eigenvalue projection -/

/-- Explicit synthetic-division polynomial for dividing a degree `≤ n` polynomial by `X - C μ`. -/
noncomputable def quotPoly (n : ℕ) (p : Polynomial ℂ) (μ : ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range n,
    Polynomial.C (∑ k ∈ Finset.Ico (j + 1) (n + 1), p.coeff k * μ ^ (k - 1 - j)) *
      Polynomial.X ^ j

lemma quotPoly_coeff (n : ℕ) (p : Polynomial ℂ) (μ : ℂ) (m : ℕ) :
    (quotPoly n p μ).coeff m =
      if m < n then ∑ k ∈ Finset.Ico (m + 1) (n + 1), p.coeff k * μ ^ (k - 1 - m) else 0 := by
  unfold quotPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m < n
  · rw [if_pos hm, Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro j _ hjm; rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hjm)]
    · intro h; exact absurd (Finset.mem_range.mpr hm) h
  · rw [if_neg hm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have hne : m ≠ j := by omega
    rw [Polynomial.coeff_C_mul_X_pow, if_neg hne]

lemma X_sub_C_mul_quotPoly {n : ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ n) (μ : ℂ) :
    (Polynomial.X - Polynomial.C μ) * quotPoly n p μ = p - Polynomial.C (p.eval μ) := by
  ext m
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_C]
  cases m with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, if_pos rfl, zero_sub, quotPoly_coeff]
    have hp_eval : p.eval μ = ∑ k ∈ Finset.range (n + 1), p.coeff k * μ ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) μ
    rw [hp_eval]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [if_pos hn, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1)]
      simp only [pow_zero, mul_one, Finset.mul_sum]
      have hterm : ∑ k ∈ Finset.Ico 1 (n + 1), μ * (p.coeff k * μ ^ (k - 1 - 0)) =
          ∑ k ∈ Finset.Ico 1 (n + 1), p.coeff k * μ ^ k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hpow : μ * μ ^ (k - 1) = μ ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        simp only [Nat.sub_zero]
        calc μ * (p.coeff k * μ ^ (k - 1)) = p.coeff k * (μ * μ ^ (k - 1)) := by ring
          _ = p.coeff k * μ ^ k := by rw [hpow]
      rw [hterm]
      ring
  | succ m =>
    rw [Polynomial.coeff_X_mul, if_neg (Nat.succ_ne_zero m), sub_zero, quotPoly_coeff, quotPoly_coeff]
    by_cases hm : m + 1 < n
    · have hm' : m < n := by omega
      rw [if_pos hm', if_pos hm]
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m + 1 < n + 1)]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      have htail : ∑ k ∈ Finset.Ico (m + 2) (n + 1), p.coeff k * μ ^ (k - 1 - m) =
          ∑ k ∈ Finset.Ico (m + 2) (n + 1), μ * (p.coeff k * μ ^ (k - 1 - (m + 1))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk2 : m + 2 ≤ k := (Finset.mem_Ico.mp hk).1
        have hexp : k - 1 - m = (k - 1 - (m + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [htail]; ring
    · by_cases hm' : m < n
      · have hmn : m + 1 = n := by omega
        rw [if_pos hm', if_neg hm, mul_zero, sub_zero, hmn]
        have hsub0 : n - 1 - m = 0 := by omega
        simp [hsub0]
      · have hgt : p.natDegree < m + 1 := by omega
        rw [if_neg hm', if_neg hm, mul_zero, sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

lemma X_sub_C_mul_quotPoly_of_isRoot {n : ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ n)
    {μ : ℂ} (hroot : p.IsRoot μ) :
    (Polynomial.X - Polynomial.C μ) * quotPoly n p μ = p := by
  rw [X_sub_C_mul_quotPoly hdeg μ, Polynomial.IsRoot.def.mp hroot, map_zero, sub_zero]

/-- A matrix `M` has a unique simple dominant eigenvalue `μ` of positive modulus. -/
def HasSimpleTopEig {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Prop :=
  0 < ‖μ‖ ∧ M.charpoly.roots.count μ = 1 ∧
  ∀ ν ∈ M.charpoly.roots, ν ≠ μ → ‖ν‖ < ‖μ‖

lemma HasSimpleTopEig.specRad_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) : specRad M = ‖μ‖ := by
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hn : 0 < n := by
    have hcard := card_roots_charpoly M
    have hpos : 0 < M.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
    omega
  apply le_antisymm
  · obtain ⟨ν, hν, hνn⟩ := exists_root_norm_eq_specRad hn M
    rw [← hνn]
    by_cases heq : ν = μ
    · rw [heq]
    · exact le_of_lt (h.2.2 ν hν heq)
  · exact norm_le_specRad M hμ_mem

lemma HasSimpleTopEig.quotPoly_eval_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    (quotPoly n M.charpoly μ).eval μ ≠ 0 := by
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hroot : M.charpoly.IsRoot μ := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hμ_mem
  have hdeg : M.charpoly.natDegree ≤ n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfac := X_sub_C_mul_quotPoly_of_isRoot hdeg hroot
  intro h0
  have hdiv : (Polynomial.X - Polynomial.C μ) ∣ quotPoly n M.charpoly μ :=
    Polynomial.dvd_iff_isRoot.mpr h0
  obtain ⟨r, hr⟩ := hdiv
  have hfac2 : M.charpoly = (Polynomial.X - Polynomial.C μ) ^ 2 * r := by
    rw [← hfac, hr]; ring
  have hdiv2 : (Polynomial.X - Polynomial.C μ) ^ 2 ∣ M.charpoly := ⟨r, hfac2⟩
  have hle : 2 ≤ M.charpoly.roots.count μ := by
    rw [Polynomial.count_roots]
    exact (Polynomial.le_rootMultiplicity_iff M.charpoly_monic.ne_zero).mpr hdiv2
  have hc := h.2.1
  omega

/-- The rank-1 spectral projection onto the simple dominant eigenspace of `M`. -/
noncomputable def simpleTopProj {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((quotPoly n M.charpoly μ).eval μ)⁻¹ • Polynomial.aeval M (quotPoly n M.charpoly μ)

lemma simpleTopProj_mul_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    simpleTopProj M μ * M = μ • simpleTopProj M μ := by
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hroot : M.charpoly.IsRoot μ := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hμ_mem
  have hdeg : M.charpoly.natDegree ≤ n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfac := X_sub_C_mul_quotPoly_of_isRoot hdeg hroot
  have hsub : simpleTopProj M μ * (M - μ • 1) = 0 := by
    unfold simpleTopProj
    rw [Matrix.smul_mul]
    have h1 : Polynomial.aeval M (quotPoly n M.charpoly μ) * (M - μ • 1) =
        Polynomial.aeval M ((Polynomial.X - Polynomial.C μ) * quotPoly n M.charpoly μ) := by
      rw [mul_comm, map_mul]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [h1, hfac, Matrix.aeval_self_charpoly, smul_zero]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_eq_zero] at hsub
  exact hsub

lemma mul_simpleTopProj_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    M * simpleTopProj M μ = μ • simpleTopProj M μ := by
  have hcomm : M * simpleTopProj M μ = simpleTopProj M μ * M := by
    unfold simpleTopProj
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    have hX : M = Polynomial.aeval M (Polynomial.X : Polynomial ℂ) := by simp
    conv_lhs => lhs; rw [hX]
    conv_rhs => rhs; rw [hX]
    rw [← map_mul, ← map_mul, mul_comm]
  rw [hcomm, simpleTopProj_mul_eq h]

lemma simpleTopProj_mul_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    simpleTopProj M μ * simpleTopProj M μ = simpleTopProj M μ := by
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hroot : M.charpoly.IsRoot μ := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hμ_mem
  have hdeg : M.charpoly.natDegree ≤ n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfac := X_sub_C_mul_quotPoly_of_isRoot hdeg hroot
  set g := quotPoly n M.charpoly μ
  have hdiv : (Polynomial.X - Polynomial.C μ) ∣ (g - Polynomial.C (g.eval μ)) :=
    Polynomial.dvd_iff_isRoot.mpr (by simp)
  obtain ⟨r, hr⟩ := hdiv
  have hprod : g * (g - Polynomial.C (g.eval μ)) = M.charpoly * r := by
    rw [hr, ← hfac]; ring
  have haev : Polynomial.aeval M g * Polynomial.aeval M g =
      (g.eval μ) • Polynomial.aeval M g := by
    have h0 := congr_arg (Polynomial.aeval M) hprod
    rw [map_mul, map_sub, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      map_mul, Matrix.aeval_self_charpoly, zero_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one, sub_eq_zero] at h0
    exact h0
  have hne : g.eval μ ≠ 0 := h.quotPoly_eval_ne_zero
  unfold simpleTopProj
  change (g.eval μ)⁻¹ • Polynomial.aeval M g * ((g.eval μ)⁻¹ • Polynomial.aeval M g) =
      (g.eval μ)⁻¹ • Polynomial.aeval M g
  rw [Matrix.smul_mul, Matrix.mul_smul, haev, smul_smul, smul_smul]
  congr 1
  field_simp [hne]

lemma simpleTopProj_eq_spectral_proj {n : ℕ} (_hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ)
    {E : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hsumE : ∑ ν ∈ M.charpoly.roots.toFinset, E ν = 1)
    (_hcomm : ∀ ν ∈ M.charpoly.roots.toFinset, E ν * M = M * E ν)
    (hnilp : ∀ ν ∈ M.charpoly.roots.toFinset,
      (M - ν • 1) ^ (M.charpoly.roots.count ν) * E ν = 0) :
    E μ = simpleTopProj M μ := by
  let Λ := M.charpoly.roots.toFinset
  let e := fun ν => M.charpoly.roots.count ν
  have hμ_mem : μ ∈ Λ := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by have := h.2.1; omega))
  have hdeg : M.charpoly.natDegree ≤ n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hroot : M.charpoly.IsRoot μ :=
    (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ_mem)
  set g := quotPoly n M.charpoly μ
  have hfac : (Polynomial.X - Polynomial.C μ) * g = M.charpoly :=
    X_sub_C_mul_quotPoly_of_isRoot hdeg hroot
  -- For ν ∈ Λ with ν ≠ μ, (X - C ν)^(e ν) ∣ g, hence aeval M g * E ν = 0
  have hgE_zero : ∀ ν ∈ Λ, ν ≠ μ → Polynomial.aeval M g * E ν = 0 := by
    intro ν hν hne
    have hdiv_cp : (Polynomial.X - Polynomial.C ν) ^ (e ν) ∣ M.charpoly :=
      (Polynomial.le_rootMultiplicity_iff M.charpoly_monic.ne_zero).mp
        (by rw [← Polynomial.count_roots])
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C ν) ^ (e ν))
        (Polynomial.X - Polynomial.C μ) := by
      refine IsCoprime.pow_left ?_
      have hsub_ne : (μ - ν : ℂ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      refine ⟨Polynomial.C ((μ - ν)⁻¹), -Polynomial.C ((μ - ν)⁻¹), ?_⟩
      have h1 : Polynomial.C ((μ - ν)⁻¹) * (Polynomial.X - Polynomial.C ν) +
          -Polynomial.C ((μ - ν)⁻¹) * (Polynomial.X - Polynomial.C μ) =
          Polynomial.C ((μ - ν)⁻¹ * (μ - ν)) := by
        rw [map_mul, map_sub]; ring
      rw [h1, inv_mul_cancel₀ hsub_ne, map_one]
    rw [← hfac] at hdiv_cp
    have hdiv_g : (Polynomial.X - Polynomial.C ν) ^ (e ν) ∣ g :=
      hcop.dvd_of_dvd_mul_left hdiv_cp
    obtain ⟨w, hw⟩ := hdiv_g
    rw [hw, mul_comm, map_mul, Matrix.mul_assoc]
    have hpoly : Polynomial.aeval M ((Polynomial.X - Polynomial.C ν) ^ (e ν)) =
        (M - ν • 1) ^ (e ν) := by simp [Algebra.algebraMap_eq_smul_one]
    rw [hpoly, hnilp ν hν, Matrix.mul_zero]
  -- For μ, M * E μ = μ • E μ, hence aeval M g * E μ = (g.eval μ) • E μ
  have hMEμ : M * E μ = μ • E μ := by
    have h1 := hnilp μ hμ_mem
    rw [h.2.1, pow_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_eq_zero] at h1
    exact h1
  have hpowEμ : ∀ k : ℕ, M ^ k * E μ = μ ^ k • E μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, hMEμ, Matrix.mul_smul, ih, smul_smul, pow_succ']
  have haevEμ : ∀ p : Polynomial ℂ, Polynomial.aeval M p * E μ = (p.eval μ) • E μ := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, Matrix.add_mul, ih₁, ih₂, Polynomial.eval_add, add_smul]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hpowEμ k, smul_smul]
  have h1 : Polynomial.aeval M g = (g.eval μ) • E μ := by
    calc Polynomial.aeval M g = Polynomial.aeval M g * 1 := (Matrix.mul_one _).symm
      _ = Polynomial.aeval M g * ∑ ν ∈ Λ, E ν := by rw [hsumE]
      _ = ∑ ν ∈ Λ, Polynomial.aeval M g * E ν := Finset.mul_sum _ _ _
      _ = Polynomial.aeval M g * E μ := by
          rw [Finset.sum_eq_single μ]
          · intro ν hν hne; exact hgE_zero ν hν hne
          · intro h0; exact absurd hμ_mem h0
      _ = (g.eval μ) • E μ := haevEμ g
  unfold simpleTopProj
  rw [h1, smul_smul, inv_mul_cancel₀ h.quotPoly_eval_ne_zero, one_smul]

lemma simpleTopProj_conj {n : ℕ} {M P Q : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    simpleTopProj (P * M * Q) μ = P * simpleTopProj M μ * Q := by
  have hcp : (P * M * Q).charpoly = M.charpoly := charpoly_conj hQP M
  unfold simpleTopProj
  rw [hcp, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have haev_conj : ∀ p : Polynomial ℂ,
      Polynomial.aeval (P * M * Q) p = P * Polynomial.aeval M p * Q := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, map_add, ih₁, ih₂, Matrix.mul_add, Matrix.add_mul]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [hPQ]
      · exact (MO244854_Part1.conj_pow hQP M hk).symm
  exact haev_conj _

lemma simpleTopProj_trace {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    (simpleTopProj M μ).trace = 1 := by
  obtain ⟨P, Q, U, hPQ, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
  have hcpU : U.charpoly = M.charpoly := by rw [← hPMQ]; exact charpoly_conj hQP M
  have hU_top : HasSimpleTopEig U μ :=
    ⟨h.1, by rw [hcpU]; exact h.2.1, by rw [hcpU]; exact h.2.2⟩
  have hproj_conj : simpleTopProj U μ = P * simpleTopProj M μ * Q := by
    rw [← hPMQ]; exact simpleTopProj_conj hPQ hQP
  have htr_eq : (simpleTopProj M μ).trace = (simpleTopProj U μ).trace := by
    rw [hproj_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
  rw [htr_eq]
  -- U is upper triangular, so aeval U g is upper triangular with diagonal g.eval (U i i)
  set g := quotPoly n U.charpoly μ
  have haev_tri : ∀ (p : Polynomial ℂ),
      IsUpperTri (Polynomial.aeval U p) ∧
      ∀ i : Fin n, (Polynomial.aeval U p) i i = p.eval (U i i) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      refine ⟨fun i j hij => by rw [map_add, Matrix.add_apply, ih₁.1 i j hij, ih₂.1 i j hij, add_zero],
        fun i => by rw [map_add, Matrix.add_apply, ih₁.2 i, ih₂.2 i, Polynomial.eval_add]⟩
    | monomial k a =>
      have hpow_tri := isUpperTri_pow hU k
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_apply, hpow_tri.1 i j hij, smul_zero]
      · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_apply, hpow_tri.2 i, Polynomial.eval_monomial, smul_eq_mul]
  have hrootsU : U.charpoly.roots = Finset.univ.val.map (fun i : Fin n => U i i) :=
    roots_of_isUpperTri hU
  have hdeg : U.charpoly.natDegree ≤ n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hμ_mem : μ ∈ U.charpoly.roots := Multiset.count_pos.mp (by have := hU_top.2.1; omega)
  have hfac := X_sub_C_mul_quotPoly_of_isRoot hdeg
    ((Polynomial.mem_roots U.charpoly_monic.ne_zero).mp hμ_mem)
  -- Exactly one i₀ has U i₀ i₀ = μ, and for i ≠ i₀, g.eval (U i i) = 0
  have hcnt1 : (Finset.univ.filter (fun i : Fin n => U i i = μ)).card = 1 := by
    have h1 := hU_top.2.1
    rw [hrootsU, Multiset.count_map] at h1
    have h2 : (Finset.univ.val.filter (fun i : Fin n => μ = U i i)).card = 1 := h1
    simpa [Finset.card, eq_comm] using h2
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcnt1
  have hUi0 : U i₀ i₀ = μ := by
    have hm : i₀ ∈ Finset.univ.filter (fun i : Fin n => U i i = μ) := by rw [hi₀]; simp
    exact (Finset.mem_filter.mp hm).2
  have hUne : ∀ i : Fin n, i ≠ i₀ → U i i ≠ μ := by
    intro i hne heq
    have hm : i ∈ Finset.univ.filter (fun j : Fin n => U j j = μ) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
    rw [hi₀, Finset.mem_singleton] at hm
    exact hne hm
  have hg_zero : ∀ i : Fin n, i ≠ i₀ → g.eval (U i i) = 0 := by
    intro i hne
    have hroot_i : U.charpoly.eval (U i i) = 0 := by
      have hm : U i i ∈ U.charpoly.roots := by
        rw [hrootsU]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      exact (Polynomial.mem_roots U.charpoly_monic.ne_zero).mp hm
    have hev := congr_arg (Polynomial.eval (U i i)) hfac
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      hroot_i] at hev
    exact (mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr (hUne i hne))
  unfold simpleTopProj
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.sum_eq_single i₀]
  · rw [(haev_tri g).2 i₀, hUi0, inv_mul_cancel₀ hU_top.quotPoly_eval_ne_zero]
  · intro i _ hne; rw [(haev_tri g).2 i, hg_zero i hne]
  · intro h0; exact absurd (Finset.mem_univ i₀) h0

lemma simpleTopProj_charpoly {n : ℕ} (_hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    (simpleTopProj M μ).charpoly = Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C 1) := by
  obtain ⟨P, Q, U, hPQ, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
  have hcpU : U.charpoly = M.charpoly := by rw [← hPMQ]; exact charpoly_conj hQP M
  have hU_top : HasSimpleTopEig U μ :=
    ⟨h.1, by rw [hcpU]; exact h.2.1, by rw [hcpU]; exact h.2.2⟩
  have hproj_conj : simpleTopProj U μ = P * simpleTopProj M μ * Q := by
    rw [← hPMQ]; exact simpleTopProj_conj hPQ hQP
  rw [← charpoly_conj hQP (simpleTopProj M μ), ← hproj_conj]
  set g := quotPoly n U.charpoly μ
  have haev_tri : ∀ (p : Polynomial ℂ),
      IsUpperTri (Polynomial.aeval U p) ∧
      ∀ i : Fin n, (Polynomial.aeval U p) i i = p.eval (U i i) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      refine ⟨fun i j hij => by rw [map_add, Matrix.add_apply, ih₁.1 i j hij, ih₂.1 i j hij, add_zero],
        fun i => by rw [map_add, Matrix.add_apply, ih₁.2 i, ih₂.2 i, Polynomial.eval_add]⟩
    | monomial k a =>
      have hpow_tri := isUpperTri_pow hU k
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_apply, hpow_tri.1 i j hij, smul_zero]
      · rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul, Matrix.smul_apply, hpow_tri.2 i, Polynomial.eval_monomial, smul_eq_mul]
  have hPU_tri : IsUpperTri (simpleTopProj U μ) := by
    intro i j hij
    unfold simpleTopProj
    rw [Matrix.smul_apply, (haev_tri g).1 i j hij, smul_zero]
  rw [charpoly_of_isUpperTri hPU_tri]
  have hrootsU : U.charpoly.roots = Finset.univ.val.map (fun i : Fin n => U i i) :=
    roots_of_isUpperTri hU
  have hdeg : U.charpoly.natDegree ≤ n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hμ_mem : μ ∈ U.charpoly.roots := Multiset.count_pos.mp (by have := hU_top.2.1; omega)
  have hfac := X_sub_C_mul_quotPoly_of_isRoot hdeg
    ((Polynomial.mem_roots U.charpoly_monic.ne_zero).mp hμ_mem)
  have hcnt1 : (Finset.univ.filter (fun i : Fin n => U i i = μ)).card = 1 := by
    have h1 := hU_top.2.1
    rw [hrootsU, Multiset.count_map] at h1
    simpa [Finset.card, eq_comm] using h1
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcnt1
  have hUi0 : U i₀ i₀ = μ := by
    have hm : i₀ ∈ Finset.univ.filter (fun i : Fin n => U i i = μ) := by rw [hi₀]; simp
    exact (Finset.mem_filter.mp hm).2
  have hUne : ∀ i : Fin n, i ≠ i₀ → U i i ≠ μ := by
    intro i hne heq
    have hm : i ∈ Finset.univ.filter (fun j : Fin n => U j j = μ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
    rw [hi₀, Finset.mem_singleton] at hm
    exact hne hm
  have hdiag : ∀ i : Fin n, simpleTopProj U μ i i = if i = i₀ then 1 else 0 := by
    intro i
    unfold simpleTopProj
    rw [Matrix.smul_apply, (haev_tri g).2 i, smul_eq_mul]
    split_ifs with hEq
    · rw [hEq, hUi0, inv_mul_cancel₀ hU_top.quotPoly_eval_ne_zero]
    · have hroot_i : U.charpoly.eval (U i i) = 0 := by
        have hm : U i i ∈ U.charpoly.roots := by
          rw [hrootsU]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
        exact (Polynomial.mem_roots U.charpoly_monic.ne_zero).mp hm
      have hev := congr_arg (Polynomial.eval (U i i)) hfac
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        hroot_i] at hev
      rw [(mul_eq_zero.mp hev).resolve_left (sub_ne_zero.mpr (hUne i hEq)), mul_zero]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hdiag i₀, if_pos rfl]
  rw [mul_comm]
  congr 1
  have hprod0 : ∏ x ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (simpleTopProj U μ x x)) =
      ∏ _x ∈ Finset.univ.erase i₀, Polynomial.X := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [hdiag x, if_neg (Finset.mem_erase.mp hx).1, map_zero, sub_zero]
  rw [hprod0, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]

lemma simpleTopProj_rank1 {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    ∃ (v w : Fin n → ℂ), simpleTopProj M μ = Matrix.vecMulVec v w ∧ dotProduct w v = 1 := by
  set P := simpleTopProj M μ
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hn : 0 < n := by
    have hc := card_roots_charpoly M
    have hp : 0 < M.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
    omega
  have hP2 : P * P = P := simpleTopProj_mul_self h
  have hPtr : P.trace = 1 := simpleTopProj_trace h
  have hPcp : P.charpoly = Polynomial.X ^ (n - 1) * (Polynomial.X - Polynomial.C 1) :=
    simpleTopProj_charpoly hn h
  let V : Submodule ℂ (Fin n → ℂ) := LinearMap.range P.mulVecLin
  have hP_on_V : ∀ x ∈ V, P.mulVec x = x := by
    rintro _ ⟨y, rfl⟩
    change P.mulVec (P.mulVec y) = P.mulVec y
    rw [Matrix.mulVec_mulVec, hP2]
  have hV_ne_bot : V ≠ ⊥ := by
    intro h0
    have hP0 : P = 0 := by
      ext i j
      have hm : P.mulVec (Pi.single j 1) ∈ V := LinearMap.mem_range_self _ _
      rw [h0] at hm
      simpa [Matrix.mulVec_single] using congr_fun hm i
    rw [hP0, Matrix.trace_zero] at hPtr
    exact zero_ne_one hPtr
  have hV_dim_pos : 0 < Module.finrank ℂ V :=
    Nat.pos_of_ne_zero fun h0 => hV_ne_bot (Submodule.finrank_eq_zero.mp h0)
  have hV_dim_le1 : Module.finrank ℂ V ≤ 1 := by
    by_contra hgt
    push Not at hgt
    by_cases hVtop : V = ⊤
    · have hP1 : P = 1 := by
        ext i j
        have hm : Pi.single j (1 : ℂ) ∈ V := hVtop.symm ▸ Submodule.mem_top
        have h1 := congr_fun (hP_on_V _ hm) i
        simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using h1
      have htr : P.trace = (n : ℂ) := by simp [hP1, Matrix.trace]
      rw [hPtr] at htr
      have hn1 : n = 1 := by exact_mod_cast htr.symm
      have hdim : Module.finrank ℂ V = n := by
        rw [hVtop, finrank_top, Module.finrank_pi, Fintype.card_fin]
      omega
    · let bV := Module.finBasis ℂ V
      obtain ⟨U, hVU⟩ := Submodule.exists_isCompl V
      let kV := Module.finrank ℂ V
      let kU := Module.finrank ℂ U
      have hsumVU : kV + kU = n := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hVU
        simpa [kV, kU, Module.finrank_pi] using h1
      let bU := Module.finBasis ℂ U
      let eProd := Submodule.prodEquivOfIsCompl V U hVU
      let bSum : Module.Basis (Fin kV ⊕ Fin kU) ℂ (Fin n → ℂ) := (bV.prod bU).map eProd
      let ΦP := LinearMap.toMatrix bSum bSum P.mulVecLin
      have heProd_apply : ∀ p : V × U, eProd p = (p.1 : Fin n → ℂ) + (p.2 : Fin n → ℂ) := fun _ => rfl
      have hΦ_inl : ∀ j : Fin kV, P.mulVec (bSum (Sum.inl j)) = bSum (Sum.inl j) := by
        intro j
        have hbj : bSum (Sum.inl j) ∈ V := by
          have h1 : bSum (Sum.inl j) = (bV j : Fin n → ℂ) := by
            simp only [bSum, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
              Function.comp_apply, LinearMap.coe_inl, heProd_apply, Submodule.coe_zero, add_zero]
          rw [h1]; exact (bV j).property
        exact hP_on_V _ hbj
      have hΦ11 : Matrix.toBlocks₁₁ ΦP = 1 := by
        ext i j
        simp only [Matrix.toBlocks₁₁, Matrix.of_apply, ΦP, LinearMap.toMatrix_apply,
          Matrix.mulVecLin_apply, hΦ_inl j, bSum.repr_self, Finsupp.single_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      have hΦ21 : Matrix.toBlocks₂₁ ΦP = 0 := by
        ext i j
        simp only [Matrix.toBlocks₂₁, Matrix.of_apply, ΦP, LinearMap.toMatrix_apply,
          Matrix.mulVecLin_apply, hΦ_inl j, bSum.repr_self, Finsupp.single_apply, Matrix.zero_apply]
        simp
      -- Compute charpoly of ΦP via reindex to Fin n
      have hΦ_cp : ΦP.charpoly = P.charpoly := by
        let eFin : Fin kV ⊕ Fin kU ≃ Fin n := finSumFinEquiv.trans (finCongr hsumVU)
        let Pmat : Matrix (Fin n) (Fin n) ℂ := fun i j => bSum (eFin.symm j) i
        let Qmat : Matrix (Fin n) (Fin n) ℂ := fun i j => bSum.repr (Pi.single j 1) (eFin.symm i)
        have hPQ' : Pmat * Qmat = 1 := by
          ext i j
          rw [Matrix.mul_apply]; simp only [Pmat, Qmat, Matrix.one_apply]
          have hi := congr_fun (bSum.sum_repr (Pi.single j (1 : ℂ))) i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hi
          rw [← hi]
          exact Fintype.sum_equiv eFin.symm
            (fun k => bSum (eFin.symm k) i * bSum.repr (Pi.single j 1) (eFin.symm k))
            (fun s => bSum.repr (Pi.single j 1) s * bSum s i) (fun _ => mul_comm _ _)
        have hreind : ΦP.reindex eFin eFin = Qmat * P * Pmat := by
          ext i j
          rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
          simp_rw [Matrix.mul_apply]
          simp only [ΦP, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, Qmat, Pmat]
          have hPv : P.mulVec (bSum (eFin.symm j)) =
              ∑ k : Fin n, (P.mulVec (bSum (eFin.symm j))) k • Pi.single k (1 : ℂ) := by
            ext r; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hPv]
          rw [map_sum]
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul,
            Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
          calc ∑ k : Fin n, (∑ l : Fin n, P k l * bSum (eFin.symm j) l) *
                  bSum.repr (Pi.single k 1) (eFin.symm i)
              = ∑ k : Fin n, ∑ l : Fin n, bSum.repr (Pi.single k 1) (eFin.symm i) * P k l *
                  bSum (eFin.symm j) l := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => by ring
            _ = ∑ l : Fin n, (∑ k : Fin n, bSum.repr (Pi.single k 1) (eFin.symm i) * P k l) *
                  bSum (eFin.symm j) l := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
        have hcp_r : (ΦP.reindex eFin eFin).charpoly = ΦP.charpoly := by
          unfold Matrix.charpoly
          have hcm : Matrix.charmatrix (ΦP.reindex eFin eFin) =
              (Matrix.charmatrix ΦP).reindex eFin eFin := by
            ext i j
            simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
              Matrix.diagonal_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
            simp [eFin.symm.injective.eq_iff]
          rw [hcm, Matrix.det_reindex_self]
        rw [← hcp_r, hreind, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPQ', Matrix.one_mul]
      have hcp_split : P.charpoly = (1 : Matrix (Fin kV) (Fin kV) ℂ).charpoly *
          (Matrix.toBlocks₂₂ ΦP).charpoly := by
        rw [← hΦ_cp]
        conv_lhs => rw [← Matrix.fromBlocks_toBlocks ΦP, hΦ21, hΦ11]
        rw [Matrix.charpoly_fromBlocks_zero₂₁]
      have h1cp : (1 : Matrix (Fin kV) (Fin kV) ℂ).charpoly =
          (Polynomial.X - Polynomial.C 1) ^ kV := by
        have htri : IsUpperTri (1 : Matrix (Fin kV) (Fin kV) ℂ) := fun i j hij => by
          simp [ne_of_gt hij]
        rw [charpoly_of_isUpperTri htri]
        simp
      have hdiv_kV : (Polynomial.X - Polynomial.C 1) ^ kV ∣ P.charpoly :=
        ⟨(Matrix.toBlocks₂₂ ΦP).charpoly, by rw [hcp_split, h1cp]⟩
      have hle_cnt : kV ≤ P.charpoly.roots.count 1 := by
        rw [Polynomial.count_roots]
        exact (Polynomial.le_rootMultiplicity_iff P.charpoly_monic.ne_zero).mpr hdiv_kV
      have hcnt_P : P.charpoly.roots.count 1 = 1 := by
        rw [hPcp, Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
          (Polynomial.X_sub_C_ne_zero 1)), Multiset.count_add, Polynomial.roots_pow,
          Polynomial.roots_X, Polynomial.roots_X_sub_C]
        simp
      have hkV_gt : 1 < kV := hgt
      omega
  have hV_dim1 : Module.finrank ℂ V = 1 := le_antisymm hV_dim_le1 hV_dim_pos
  let b1 : Module.Basis (Fin 1) ℂ V := (Module.finBasis ℂ V).reindex (finCongr hV_dim1)
  let v : Fin n → ℂ := (b1 0).1
  let w : Fin n → ℂ := fun j => b1.repr ⟨P.mulVec (Pi.single j 1), LinearMap.mem_range_self _ _⟩ 0
  have hP_eq : P = Matrix.vecMulVec v w := by
    ext i j
    have hsum := b1.sum_repr ⟨P.mulVec (Pi.single j 1), LinearMap.mem_range_self _ _⟩
    rw [Finset.univ_unique, Finset.sum_singleton] at hsum
    have hi := congr_fun (congr_arg Subtype.val hsum) i
    simpa [v, w, Matrix.mulVec_single, Matrix.vecMulVec_apply, mul_comm] using hi.symm
  refine ⟨v, w, hP_eq, ?_⟩
  have htr : P.trace = dotProduct w v := by
    rw [hP_eq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← htr, hPtr]

lemma simpleTopProj_mul_proj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    simpleTopProj M μ * Y * simpleTopProj M μ =
      (simpleTopProj M μ * Y).trace • simpleTopProj M μ := by
  obtain ⟨v, w, hP, hwv⟩ := simpleTopProj_rank1 h
  have htr : (simpleTopProj M μ * Y).trace = dotProduct w (Y.mulVec v) := by
    rw [hP, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
      Matrix.mulVec]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [htr, hP]
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => by ring

lemma simpleTopProj_mul_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    (simpleTopProj M μ * Y) * (simpleTopProj M μ * Y) =
      (simpleTopProj M μ * Y).trace • (simpleTopProj M μ * Y) := by
  calc simpleTopProj M μ * Y * (simpleTopProj M μ * Y)
      = (simpleTopProj M μ * Y * simpleTopProj M μ) * Y := by simp [Matrix.mul_assoc]
    _ = ((simpleTopProj M μ * Y).trace • simpleTopProj M μ) * Y := by rw [simpleTopProj_mul_proj h Y]
    _ = (simpleTopProj M μ * Y).trace • (simpleTopProj M μ * Y) := Matrix.smul_mul _ _ _

lemma specRad_simpleTopProj_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    specRad (simpleTopProj M μ * Y) = ‖(simpleTopProj M μ * Y).trace‖ := by
  set R := simpleTopProj M μ * Y
  set u := R.trace
  have hR2 : R * R = u • R := simpleTopProj_mul_sq h Y
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hn : 0 < n := by
    have hc := card_roots_charpoly M
    have hp : 0 < M.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
    omega
  -- Every root z of R.charpoly satisfies z = 0 ∨ z = u
  have hroot_cases : ∀ z ∈ R.charpoly.roots, z = 0 ∨ z = u := by
    intro z hz
    have hdet := det_scalar_sub_eq_zero_of_root R hz
    obtain ⟨x, hx_ne, hx_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hx_eig : R.mulVec x = z • x := by
      have hsub := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hx_eq)
      simpa [Matrix.mulVec_diagonal] using hsub.symm
    have h2 : (z * z) • x = (u * z) • x := by
      calc (z * z) • x = z • (z • x) := by rw [smul_smul]
        _ = z • (R.mulVec x) := by rw [hx_eig]
        _ = R.mulVec (z • x) := (Matrix.mulVec_smul R z x).symm
        _ = R.mulVec (R.mulVec x) := by rw [hx_eig]
        _ = (R * R).mulVec x := Matrix.mulVec_mulVec x R R
        _ = (u • R).mulVec x := by rw [hR2]
        _ = u • (R.mulVec x) := Matrix.smul_mulVec u R x
        _ = u • (z • x) := by rw [hx_eig]
        _ = (u * z) • x := by rw [smul_smul]
    have hsub0 : (z * z - u * z) • x = 0 := by rw [sub_smul, h2, sub_self]
    have hsc0 : z * z - u * z = 0 := (smul_eq_zero.mp hsub0).resolve_right hx_ne
    have hfac : z * (z - u) = 0 := by linear_combination hsc0
    rcases mul_eq_zero.mp hfac with rfl | hzu
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp hzu)
  apply le_antisymm
  · obtain ⟨z, hz, hzn⟩ := exists_root_norm_eq_specRad hn R
    rw [← hzn]
    rcases hroot_cases z hz with rfl | rfl
    · simp
    · exact le_rfl
  · by_cases hu : u = 0
    · rw [hu, norm_zero]; exact specRad_nonneg R
    · -- Since u ≠ 0 and u = R.trace = R.charpoly.roots.sum, u must be in R.charpoly.roots!
      have hu_mem : u ∈ R.charpoly.roots := by
        by_contra hnotin
        have hall0 : ∀ z ∈ R.charpoly.roots, z = 0 := fun z hz =>
          (hroot_cases z hz).resolve_right (fun heq => hnotin (heq ▸ hz))
        have hsum0 : R.charpoly.roots.sum = 0 := by
          have heq : R.charpoly.roots.map (fun _ : ℂ => (0 : ℂ)) = R.charpoly.roots := by
            conv_rhs => rw [← Multiset.map_id R.charpoly.roots]
            exact Multiset.map_congr rfl fun z hz => (hall0 z hz).symm
          rw [← heq]; simp
        have htr := trace_eq_sum_roots R
        rw [hsum0] at htr
        exact hu htr
      exact norm_le_specRad R hu_mem

lemma hasSimpleTopEig_simpleTopProj_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hu : (simpleTopProj M μ * Y).trace ≠ 0) :
    HasSimpleTopEig (simpleTopProj M μ * Y) (simpleTopProj M μ * Y).trace ∧
    simpleTopProj (simpleTopProj M μ * Y) (simpleTopProj M μ * Y).trace =
      ((simpleTopProj M μ * Y).trace)⁻¹ • (simpleTopProj M μ * Y) := by
  set R := simpleTopProj M μ * Y
  set u := R.trace
  have hR2 : R * R = u • R := simpleTopProj_mul_sq h Y
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hn : 0 < n := by
    have hc := card_roots_charpoly M
    have hp : 0 < M.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
    omega
  have hroot_cases : ∀ z ∈ R.charpoly.roots, z = 0 ∨ z = u := by
    intro z hz
    have hdet := det_scalar_sub_eq_zero_of_root R hz
    obtain ⟨x, hx_ne, hx_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hx_eig : R.mulVec x = z • x := by
      have hsub := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hx_eq)
      simpa [Matrix.mulVec_diagonal] using hsub.symm
    have h2 : (z * z) • x = (u * z) • x := by
      calc (z * z) • x = z • (z • x) := by rw [smul_smul]
        _ = z • (R.mulVec x) := by rw [hx_eig]
        _ = R.mulVec (R.mulVec x) := by rw [← Matrix.mulVec_smul, hx_eig]
        _ = (u • R).mulVec x := by rw [Matrix.mulVec_mulVec, hR2]
        _ = (u * z) • x := by rw [Matrix.smul_mulVec, hx_eig, smul_smul]
    have hsc0 : z * z - u * z = 0 :=
      (smul_eq_zero.mp (by rw [sub_smul, h2, sub_self])).resolve_right hx_ne
    have hfac : z * (z - u) = 0 := by linear_combination hsc0
    rcases mul_eq_zero.mp hfac with rfl | hzu
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp hzu)
  -- Sum of roots = (count u) * u, and sum of roots = trace R = u, so count u = 1!
  have hsum_eq : R.charpoly.roots.sum = (R.charpoly.roots.count u : ℂ) * u := by
    have hfilt : R.charpoly.roots =
        R.charpoly.roots.filter (· = u) + R.charpoly.roots.filter (· ≠ u) :=
      (Multiset.filter_add_not (· = u) R.charpoly.roots).symm
    have h1 : (R.charpoly.roots.filter (· = u)).sum = (R.charpoly.roots.count u : ℂ) * u := by
      have hrep : R.charpoly.roots.filter (· = u) = Multiset.replicate (R.charpoly.roots.count u) u := by
        ext z
        by_cases hz : z = u
        · subst hz; simp
        · simp [Multiset.count_replicate, hz, Ne.symm hz]
      rw [hrep, Multiset.sum_replicate, nsmul_eq_mul]
    have h2 : (R.charpoly.roots.filter (· ≠ u)).sum = 0 := by
      have hall0 : ∀ z ∈ R.charpoly.roots.filter (· ≠ u), z = 0 := by
        intro z hz
        obtain ⟨hz_m, hz_ne⟩ := Multiset.mem_filter.mp hz
        exact (hroot_cases z hz_m).resolve_right hz_ne
      have hmap : (R.charpoly.roots.filter (· ≠ u)).map (fun _ : ℂ => (0 : ℂ)) =
          R.charpoly.roots.filter (· ≠ u) := by
        conv_rhs => rw [← Multiset.map_id (R.charpoly.roots.filter (· ≠ u))]
        exact Multiset.map_congr rfl fun z hz => (hall0 z hz).symm
      rw [← hmap]; simp
    conv_lhs => rw [hfilt]
    rw [Multiset.sum_add, h1, h2, add_zero]
  have hcnt_u : R.charpoly.roots.count u = 1 := by
    have htr := trace_eq_sum_roots R
    rw [hsum_eq] at htr
    have h1 : ((R.charpoly.roots.count u : ℂ) - 1) * u = 0 := by linear_combination -htr
    have h2 : (R.charpoly.roots.count u : ℂ) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hu)
    exact_mod_cast h2
  have hsimple : HasSimpleTopEig R u := by
    refine ⟨norm_pos_iff.mpr hu, hcnt_u, fun ν hν hne => ?_⟩
    have hν0 : ν = 0 := (hroot_cases ν hν).resolve_right hne
    rw [hν0, norm_zero]
    exact norm_pos_iff.mpr hu
  refine ⟨hsimple, ?_⟩
  -- Explicit charpoly of R = X^(n-1) * (X - C u), so quotPoly = X^(n-1)
  have hR_cp : R.charpoly = (Polynomial.X - Polynomial.C u) * Polynomial.X ^ (n - 1) := by
    have h1 := Polynomial.Splits.eq_prod_roots_of_monic (charpoly_splits R) R.charpoly_monic
    rw [h1]
    have hroots_eq : R.charpoly.roots = u ::ₘ Multiset.replicate (n - 1) (0 : ℂ) := by
      have hcard := card_roots_charpoly R
      have hmem : u ∈ R.charpoly.roots := Multiset.count_pos.mp (by omega)
      have her := Multiset.cons_erase hmem
      have hrem_zero : ∀ z ∈ R.charpoly.roots.erase u, z = 0 := by
        intro z hz
        have hzm : z ∈ R.charpoly.roots := Multiset.mem_of_mem_erase hz
        have hne : z ≠ u := by
          intro heq; subst heq
          have hc := Multiset.count_erase_self u R.charpoly.roots
          rw [hcnt_u] at hc
          exact absurd (Multiset.count_pos.mpr hz) (by omega)
        exact (hroot_cases z hzm).resolve_right hne
      have hrem_eq : R.charpoly.roots.erase u = Multiset.replicate (n - 1) (0 : ℂ) := by
        have hcard_er : (R.charpoly.roots.erase u).card = n - 1 := by
          rw [Multiset.card_erase_of_mem hmem, hcard, Nat.pred_eq_sub_one]
        rw [← hcard_er]
        exact Multiset.eq_replicate_card.mpr hrem_zero
      rw [← hrem_eq, her]
    rw [hroots_eq, Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate,
      Multiset.prod_replicate, map_zero, sub_zero]
  have hdeg : R.charpoly.natDegree ≤ n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hu_root : R.charpoly.IsRoot u :=
    (Polynomial.mem_roots R.charpoly_monic.ne_zero).mp
      (Multiset.count_pos.mp (by rw [hcnt_u]; exact Nat.zero_lt_one))
  have hfac := X_sub_C_mul_quotPoly_of_isRoot hdeg hu_root
  have hq_eq : quotPoly n R.charpoly u = Polynomial.X ^ (n - 1) := by
    have hprod_eq : (Polynomial.X - Polynomial.C u) * quotPoly n R.charpoly u =
        (Polynomial.X - Polynomial.C u) * Polynomial.X ^ (n - 1) := hfac.trans hR_cp
    exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero u) hprod_eq
  have hR_pow : ∀ k : ℕ, 1 ≤ k → R ^ k = u ^ (k - 1) • R := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simp
      · rw [pow_succ, ih hk', Matrix.smul_mul, hR2, smul_smul, Nat.add_sub_cancel]
        have heq : u ^ (k - 1) * u = u ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        rw [heq]
  unfold simpleTopProj
  rw [hq_eq, Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X]
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.sub_self, pow_zero, inv_one, one_smul]
    -- For n = 1, R = u • 1, so u⁻¹ • R = 1!
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi; subst hj
    have hu_eq : u = R 0 0 := by simp [u, Matrix.trace]
    simp [hu_eq, inv_mul_cancel₀ (hu_eq ▸ hu)]
  · have hge1 : 1 ≤ n - 1 := by omega
    rw [hR_pow (n - 1) hge1, smul_smul]
    congr 1
    have hpow_ne : u ^ (n - 1) ≠ 0 := pow_ne_zero _ hu
    have hsplit : u ^ (n - 1) = u ^ (n - 1 - 1) * u := by
      conv_lhs => rw [show n - 1 = (n - 1 - 1) + 1 by omega, pow_succ]
    rw [hsplit]
    field_simp [hu, pow_ne_zero (n - 1 - 1) hu]

lemma simpleTopProj_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ c : ℂ}
    (hc : c ≠ 0) (h : HasSimpleTopEig M μ) :
    HasSimpleTopEig (c • M) (c * μ) ∧ simpleTopProj (c • M) (c * μ) = simpleTopProj M μ := by
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hn : 0 < n := by
    have hc' := card_roots_charpoly M
    have hp : 0 < M.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
    omega
  -- Conjugate M to upper triangular U, then c • U is upper triangular with diag c * U i i
  obtain ⟨P, Q, U, hPQ, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
  have hU_roots : M.charpoly.roots = Finset.univ.val.map (fun i : Fin n => U i i) := by
    rw [← charpoly_conj hQP M, hPMQ, roots_of_isUpperTri hU]
  have hcU_tri : IsUpperTri (c • U) := fun i j hij => by rw [Matrix.smul_apply, hU i j hij, smul_zero]
  have hcU_conj : P * (c • M) * Q = c • U := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hPMQ]
  have hcM_roots : (c • M).charpoly.roots = Finset.univ.val.map (fun i : Fin n => c * U i i) := by
    rw [← charpoly_conj hQP (c • M), hcU_conj, roots_of_isUpperTri hcU_tri]
    rfl
  have hcM_roots_map : (c • M).charpoly.roots = M.charpoly.roots.map (fun z => c * z) := by
    rw [hcM_roots, hU_roots, Multiset.map_map]; rfl
  have hsimple : HasSimpleTopEig (c • M) (c * μ) := by
    refine ⟨by rw [norm_mul]; exact mul_pos (norm_pos_iff.mpr hc) h.1, ?_, ?_⟩
    · rw [hcM_roots_map, Multiset.count_map_eq_count' (fun z => c * z) _ (mul_right_injective₀ hc)]
      exact h.2.1
    · intro ν hν hne
      rw [hcM_roots_map, Multiset.mem_map] at hν
      rcases hν with ⟨z, hz, rfl⟩
      have hzne : z ≠ μ := fun heq => hne (by rw [heq])
      rw [norm_mul, norm_mul]
      exact mul_lt_mul_of_pos_left (h.2.2 z hz hzne) (norm_pos_iff.mpr hc)
  refine ⟨hsimple, ?_⟩
  -- Use uniqueness of spectral projection via exists_spectral_decomp on M!
  obtain ⟨E, hsumE, _, _, hcomm, hnilp, _⟩ := exists_spectral_decomp hn M
  have hEμ : E μ = simpleTopProj M μ :=
    simpleTopProj_eq_spectral_proj hn h hsumE hcomm hnilp
  -- Define Ec ν := E (c⁻¹ * ν) on (c • M).charpoly.roots.toFinset
  let Ec : ℂ → Matrix (Fin n) (Fin n) ℂ := fun ν => E (c⁻¹ * ν)
  have hfinset : (c • M).charpoly.roots.toFinset = M.charpoly.roots.toFinset.image (fun z => c * z) := by
    ext ν; simp [hcM_roots_map]
  have hsumEc : ∑ ν ∈ (c • M).charpoly.roots.toFinset, Ec ν = 1 := by
    rw [hfinset, Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hc hab)]
    simpa [Ec, inv_mul_cancel_left₀ hc] using hsumE
  have hcommEc : ∀ ν ∈ (c • M).charpoly.roots.toFinset, Ec ν * (c • M) = (c • M) * Ec ν := by
    intro ν hν
    rw [hfinset, Finset.mem_image] at hν
    rcases hν with ⟨z, hz, rfl⟩
    simp only [Ec, inv_mul_cancel_left₀ hc, Matrix.mul_smul, Matrix.smul_mul, hcomm z hz]
  have hnilpEc : ∀ ν ∈ (c • M).charpoly.roots.toFinset,
      (c • M - ν • 1) ^ ((c • M).charpoly.roots.count ν) * Ec ν = 0 := by
    intro ν hν
    rw [hfinset, Finset.mem_image] at hν
    rcases hν with ⟨z, hz, rfl⟩
    have hcnt : (c • M).charpoly.roots.count (c * z) = M.charpoly.roots.count z := by
      rw [hcM_roots_map, Multiset.count_map_eq_count' (fun x => c * x) _ (mul_right_injective₀ hc)]
    rw [hcnt]
    have hsm : c • M - (c * z) • (1 : Matrix (Fin n) (Fin n) ℂ) = c • (M - z • 1) := by
      rw [smul_sub, smul_smul]
    rw [hsm, smul_pow, Matrix.smul_mul]
    simp only [Ec, inv_mul_cancel_left₀ hc, hnilp z hz, smul_zero]
  have hEc_eq := simpleTopProj_eq_spectral_proj hn hsimple hsumEc hcommEc hnilpEc
  rw [← hEc_eq]
  simpa [Ec, inv_mul_cancel_left₀ hc] using hEμ

/-- Helper: `(choose m r : ℝ) * ρ ^ (m - r) → 0` when `0 ≤ ρ < 1`. -/
lemma tendsto_choose_mul_pow_zero (r : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Tendsto (fun m : ℕ => (Nat.choose m r : ℝ) * ρ ^ (m - r)) atTop (nhds 0) := by
  have hle : ∀ m : ℕ, r ≤ m → (Nat.choose m r : ℝ) * ρ ^ (m - r) ≤
      ((m : ℝ) ^ r) * ρ ^ (m - r) := by
    intro m _
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ0 _)
    exact (Nat.choose_le_pow_div r m).trans
      (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
  -- Compare with (m : ℝ)^r * ρ^(m - r) = ρ^(-r) * (m^r * ρ^m) (if ρ > 0; trivial if ρ = 0)
  by_cases hρz : ρ = 0
  · subst hρz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (r + 1)] with m hm
    have hpos : 0 < m - r := by omega
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hpos), mul_zero]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
    have hlim : Tendsto (fun m : ℕ => (ρ ^ r)⁻¹ * ((m : ℝ) ^ r * ρ ^ m)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ r * ρ ^ m) atTop (nhds 0) := by
        simpa [mul_comm] using tendsto_pow_const_mul_const_pow_of_abs_lt_one r
          (by rwa [abs_of_pos hρ_pos])
      simpa using h1.const_mul (ρ ^ r)⁻¹
    refine squeeze_zero' (Eventually.of_forall fun m =>
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ0 _)) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop r] with m hm
    have hsplit : ρ ^ (m - r) = (ρ ^ r)⁻¹ * ρ ^ m := by
      have h1 : ρ ^ r * ρ ^ (m - r) = ρ ^ m := by rw [← pow_add, Nat.add_sub_of_le hm]
      rw [← h1, inv_mul_cancel_left₀ (pow_ne_zero r hρ_pos.ne')]
    calc (Nat.choose m r : ℝ) * ρ ^ (m - r)
        ≤ (m : ℝ) ^ r * ρ ^ (m - r) := hle m hm
      _ = (ρ ^ r)⁻¹ * ((m : ℝ) ^ r * ρ ^ m) := by rw [hsplit]; ring

/-- Normalized powers `(μ ^ k)⁻¹ • M ^ k` converge to `simpleTopProj M μ`. -/
lemma tendsto_pow_div_topEig {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    Tendsto (fun k : ℕ => (μ ^ k)⁻¹ • M ^ k) atTop (nhds (simpleTopProj M μ)) := by
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hn : 0 < n := by
    have hc := card_roots_charpoly M
    have hp : 0 < M.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
    omega
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp h.1
  obtain ⟨E, hsumE, _, _, hcomm, hnilp, hpow⟩ := exists_spectral_decomp hn M
  let Λ := M.charpoly.roots.toFinset
  let e := fun ν => M.charpoly.roots.count ν
  have hμ_Λ : μ ∈ Λ := Multiset.mem_toFinset.mpr hμ_mem
  have hEμ : E μ = simpleTopProj M μ := simpleTopProj_eq_spectral_proj hn h hsumE hcomm hnilp
  have hsplit : ∀ k : ℕ, (μ ^ k)⁻¹ • M ^ k =
      simpleTopProj M μ + ∑ ν ∈ Λ.erase μ, (μ ^ k)⁻¹ • (E ν * M ^ k) := by
    intro k
    have hMk : M ^ k = ∑ ν ∈ Λ, E ν * M ^ k := by
      rw [← Finset.sum_mul, hsumE, Matrix.one_mul]
    conv_lhs => rw [hMk]
    rw [Finset.smul_sum, ← Finset.add_sum_erase Λ _ hμ_Λ]
    congr 1
    have hEμ_pow := hpow μ hμ_Λ k
    dsimp only at hEμ_pow
    rw [h.2.1, Finset.range_one, Finset.sum_singleton] at hEμ_pow
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, ↓reduceIte] at hEμ_pow
    rw [hEμ_pow, smul_smul, inv_mul_cancel₀ (pow_ne_zero k hμ_ne), one_smul, hEμ]
  simp_rw [hsplit]
  have hzero : Tendsto (fun k : ℕ => ∑ ν ∈ Λ.erase μ, (μ ^ k)⁻¹ • (E ν * M ^ k))
      atTop (nhds (0 : Matrix (Fin n) (Fin n) ℂ)) := by
    have hsum0 : (0 : Matrix (Fin n) (Fin n) ℂ) = ∑ _ν ∈ Λ.erase μ, (0 : Matrix (Fin n) (Fin n) ℂ) := by
      simp
    rw [hsum0]
    refine tendsto_finsetSum _ fun ν hν => ?_
    have hν_Λ : ν ∈ Λ := (Finset.mem_erase.mp hν).2
    have hν_ne : ν ≠ μ := (Finset.mem_erase.mp hν).1
    have hν_lt : ‖ν‖ < ‖μ‖ := h.2.2 ν (Multiset.mem_toFinset.mp hν_Λ) hν_ne
    have hterm : ∀ k : ℕ, (μ ^ k)⁻¹ • (E ν * M ^ k) =
        ∑ r ∈ Finset.range (e ν),
          ((μ ^ k)⁻¹ * ((Nat.choose k r : ℂ) * ν ^ (k - r))) •
            (if r = 0 then E ν else ((M - ν • 1) * E ν) ^ r) := by
      intro k
      rw [hpow ν hν_Λ k, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
    simp_rw [hterm]
    have hs0 : (0 : Matrix (Fin n) (Fin n) ℂ) = ∑ _r ∈ Finset.range (e ν), (0 : Matrix (Fin n) (Fin n) ℂ) := by
      simp
    rw [hs0]
    refine tendsto_finsetSum _ fun r _ => ?_
    have hsc : Tendsto (fun k : ℕ => (μ ^ k)⁻¹ * ((Nat.choose k r : ℂ) * ν ^ (k - r)))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hρ_lt : ‖ν‖ / ‖μ‖ < 1 := (div_lt_one h.1).mpr hν_lt
      have hlim := (tendsto_choose_mul_pow_zero r (div_nonneg (norm_nonneg ν) h.1.le) hρ_lt).const_mul
        ((‖μ‖ ^ r)⁻¹)
      simp only [mul_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop r] with k hk
      simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, div_pow]
      have hpow_μ : ‖μ‖ ^ k = ‖μ‖ ^ r * ‖μ‖ ^ (k - r) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hpow_μ, mul_inv]
      ring
    simpa using hsc.smul_const (if r = 0 then E ν else ((M - ν • 1) * E ν) ^ r)
  simpa using tendsto_const_nhds.add hzero

/-- Continuity of the simple dominant eigenvalue and its spectral projection along a convergent
sequence of matrices. -/
theorem tendsto_simpleTopProj {n : ℕ} {X : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {L : Matrix (Fin n) (Fin n) ℂ} {μs : ℕ → ℂ} {μ : ℂ}
    (hX : Tendsto X atTop (nhds L))
    (hL : HasSimpleTopEig L μ)
    (hμs : ∀ᶠ k in atTop, HasSimpleTopEig (X k) (μs k)) :
    Tendsto μs atTop (nhds μ) ∧
    Tendsto (fun k => simpleTopProj (X k) (μs k)) atTop (nhds (simpleTopProj L μ)) := by
  have hnorm_lim : Tendsto (fun k => ‖μs k‖) atTop (nhds ‖μ‖) := by
    have h1 := specRad_tendsto hX
    rw [hL.specRad_eq] at h1
    refine h1.congr' ?_
    filter_upwards [hμs] with k hk
    exact hk.specRad_eq
  -- First prove μs → μ by Bolzano-Weierstrass
  have hμ_tendsto : Tendsto μs atTop (nhds μ) := by
    have hbdd := Metric.isBounded_range_of_tendsto _ hnorm_lim
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    have hμs_le : ∀ k, ‖μs k‖ ≤ R := fun k => by
      have hk : ‖μs k‖ ∈ Metric.closedBall (0 : ℝ) R := hR ⟨k, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hk
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    choose next hnext_ge hnext_dist using hbad
    let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hnext_ge (φ k + 1))
    have hφ_dist : ∀ k, ε ≤ dist (μs (φ k)) μ := fun k => by
      cases k with
      | zero => exact hnext_dist 0
      | succ m => exact hnext_dist (φ m + 1)
    have hmem : ∀ k, μs (φ k) ∈ Metric.closedBall (0 : ℂ) R := fun k => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hμs_le (φ k)
    obtain ⟨ν, _, ψ, hψ_strict, hψ_lim⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hmem
    have hν_ne : ν ≠ μ := by
      have hdist_lim : Tendsto (fun k => dist (μs (φ (ψ k))) μ) atTop (nhds (dist ν μ)) :=
        hψ_lim.dist tendsto_const_nhds
      have hle : ε ≤ dist ν μ :=
        ge_of_tendsto hdist_lim (Eventually.of_forall fun k => hφ_dist (ψ k))
      intro heq; rw [heq, dist_self] at hle; linarith
    have hν_norm : ‖ν‖ = ‖μ‖ :=
      tendsto_nhds_unique hψ_lim.norm (hnorm_lim.comp (hφ_strict.comp hψ_strict).tendsto_atTop)
    -- Show L.charpoly.eval ν = 0
    have hcp_lim : Tendsto (fun k => (X (φ (ψ k))).charpoly.eval (μs (φ (ψ k))))
        atTop (nhds (L.charpoly.eval ν)) := by
      have hev_eq : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ),
          M.charpoly.eval z = ∑ j ∈ Finset.range (n + 1), M.charpoly.coeff j * z ^ j := by
        intro M z
        have hdeg : M.charpoly.natDegree < n + 1 := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
        exact Polynomial.eval_eq_sum_range' hdeg z
      simp_rw [hev_eq]
      refine tendsto_finsetSum _ fun j _ => ?_
      have hc := (continuous_charpoly_coeff j).continuousAt.tendsto.comp
        (hX.comp (hφ_strict.comp hψ_strict).tendsto_atTop)
      exact hc.mul (hψ_lim.pow j)
    have hev0 : ∀ᶠ k in atTop, (X (φ (ψ k))).charpoly.eval (μs (φ (ψ k))) = 0 := by
      filter_upwards [(hφ_strict.comp hψ_strict).tendsto_atTop.eventually hμs] with k hk
      have hk' : HasSimpleTopEig (X (φ (ψ k))) (μs (φ (ψ k))) := hk
      have hm : μs (φ (ψ k)) ∈ (X (φ (ψ k))).charpoly.roots :=
        Multiset.count_pos.mp (by rw [hk'.2.1]; exact Nat.zero_lt_one)
      exact (Polynomial.mem_roots (X (φ (ψ k))).charpoly_monic.ne_zero).mp hm
    have hL_root : L.charpoly.eval ν = 0 :=
      tendsto_nhds_unique hcp_lim (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
    have hν_mem : ν ∈ L.charpoly.roots :=
      (Polynomial.mem_roots L.charpoly_monic.ne_zero).mpr hL_root
    have hlt := hL.2.2 ν hν_mem hν_ne
    linarith
  refine ⟨hμ_tendsto, ?_⟩
  -- Continuity of quotPoly coefficients, eval, and aeval
  have hqc_lim : ∀ j : ℕ,
      Tendsto (fun k => (quotPoly n (X k).charpoly (μs k)).coeff j)
        atTop (nhds ((quotPoly n L.charpoly μ).coeff j)) := by
    intro j
    simp_rw [quotPoly_coeff]
    by_cases hj : j < n
    · simp only [hj, ↓reduceIte]
      refine tendsto_finsetSum _ fun r _ => ?_
      have hc := (continuous_charpoly_coeff r).continuousAt.tendsto.comp hX
      exact hc.mul (hμ_tendsto.pow (r - 1 - j))
    · simp only [hj, ↓reduceIte]; exact tendsto_const_nhds
  have hq_eval_lim : Tendsto (fun k => (quotPoly n (X k).charpoly (μs k)).eval (μs k))
      atTop (nhds ((quotPoly n L.charpoly μ).eval μ)) := by
    have hev : ∀ (p : Polynomial ℂ) (z w : ℂ),
        (quotPoly n p z).eval w = ∑ j ∈ Finset.range n, (quotPoly n p z).coeff j * w ^ j := by
      intro p z w
      conv_lhs => unfold quotPoly
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        quotPoly_coeff, if_pos (Finset.mem_range.mp hj)]
    simp_rw [hev]
    refine tendsto_finsetSum _ fun j _ => (hqc_lim j).mul (hμ_tendsto.pow j)
  have hq_aev_lim : Tendsto (fun k => Polynomial.aeval (X k) (quotPoly n (X k).charpoly (μs k)))
      atTop (nhds (Polynomial.aeval L (quotPoly n L.charpoly μ))) := by
    have haev : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (z : ℂ),
        Polynomial.aeval M (quotPoly n M.charpoly z) =
        ∑ j ∈ Finset.range n, (quotPoly n M.charpoly z).coeff j • M ^ j := by
      intro M z
      conv_lhs => unfold quotPoly
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_pow,
        Polynomial.aeval_X, Matrix.smul_mul, Matrix.one_mul,
        quotPoly_coeff, if_pos (Finset.mem_range.mp hj)]
    simp_rw [haev]
    refine tendsto_finsetSum _ fun j _ => (hqc_lim j).smul (hX.pow j)
  unfold simpleTopProj
  exact (hq_eval_lim.inv₀ hL.quotPoly_eval_ne_zero).smul hq_aev_lim

/-! ## Section 4A.3: Nonvanishing of `tr(P_A M)` via basis-free diagonal rescaling -/

/-- If `A` has simple dominant eigenvalue `μ` with `‖μ‖ > 1` and all other eigenvalues `≤ r` where
`‖μ‖ * r < 1`, and `specRad (A^k * M) ≥ 1` for all `k ≥ 1`, then `tr(P_A * M) ≠ 0`. -/
theorem trace_simpleTopProj_mul_ne_zero {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ} {r : ℝ}
    (hA : HasSimpleTopEig A μ) (hμ_gt1 : 1 < ‖μ‖) (hr_pos : 0 < r) (hμr : ‖μ‖ * r < 1)
    (hsub : ∀ ν ∈ A.charpoly.roots, ν ≠ μ → ‖ν‖ ≤ r)
    (hlb : ∀ k : ℕ, 0 < k → 1 ≤ specRad (A ^ k * M)) :
    (simpleTopProj A μ * M).trace ≠ 0 := by
  intro htr0
  set P := simpleTopProj A μ
  set Q := (1 : Matrix (Fin n) (Fin n) ℂ) - P
  have hP2 : P * P = P := simpleTopProj_mul_self hA
  have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hP2]
  have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP2]
  have hQ2 : Q * Q = Q := by simp [Q, Matrix.sub_mul, Matrix.mul_sub, hP2]
  have hPMP : P * M * P = 0 := by rw [simpleTopProj_mul_proj hA M, htr0, zero_smul]
  have hPAk : ∀ k : ℕ, P * A ^ k = μ ^ k • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, simpleTopProj_mul_eq hA, smul_smul,
        pow_succ]
  -- Bound matNorm (Q * A ^ k) ≤ C_Q * (r + ε) ^ k for ε > 0 with ‖μ‖ * (r + ε) < 1
  let ε : ℝ := (1 - ‖μ‖ * r) / (2 * ‖μ‖)
  have hε_pos : 0 < ε := div_pos (by linarith) (by positivity)
  have hμrε : ‖μ‖ * (r + ε) < 1 := by
    have h1 : ‖μ‖ * ε = (1 - ‖μ‖ * r) / 2 := by
      dsimp only [ε]; field_simp [hA.1.ne']
    linarith
  have hrε_pos : 0 < r + ε := by linarith
  have hrε_lt1 : r + ε < 1 := by nlinarith
  have hμ_mem : μ ∈ A.charpoly.roots := Multiset.count_pos.mp (by have := hA.2.1; omega)
  have hn : 0 < n := by
    have hc := card_roots_charpoly A
    have hp : 0 < A.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
    omega
  obtain ⟨E, hsumE, _, _, hcomm, hnilp, hpow⟩ := exists_spectral_decomp hn A
  let Λ := A.charpoly.roots.toFinset
  let e := fun ν => A.charpoly.roots.count ν
  have hμ_Λ : μ ∈ Λ := Multiset.mem_toFinset.mpr hμ_mem
  have hEμ : E μ = P := simpleTopProj_eq_spectral_proj hn hA hsumE hcomm hnilp
  have hQ_eq : Q = ∑ ν ∈ Λ.erase μ, E ν := by
    have h1 := Finset.add_sum_erase Λ E hμ_Λ
    rw [hsumE, hEμ] at h1
    exact (eq_sub_of_add_eq' h1).symm
  have hQAk_bound : ∃ C_Q : ℝ, 0 < C_Q ∧ ∀ k : ℕ, 0 < k →
      matNorm (Q * A ^ k) ≤ C_Q * (r + ε) ^ k := by
    -- For each ν ∈ Λ.erase μ and s < e ν, choose k s * ‖ν‖^(k-s) / (r+ε)^k → 0, hence bounded!
    have hterm_bdd : ∀ ν ∈ Λ.erase μ, ∃ Cν : ℝ, 0 < Cν ∧ ∀ k : ℕ, 0 < k →
        matNorm (E ν * A ^ k) ≤ Cν * (r + ε) ^ k := by
      intro ν hν
      have hν_Λ : ν ∈ Λ := (Finset.mem_erase.mp hν).2
      have hν_ne : ν ≠ μ := (Finset.mem_erase.mp hν).1
      have hν_le : ‖ν‖ ≤ r := hsub ν (Multiset.mem_toFinset.mp hν_Λ) hν_ne
      have hratio_lt : ‖ν‖ / (r + ε) < 1 := (div_lt_one hrε_pos).mpr (by linarith)
      have hEach : ∀ s : ℕ, ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ k : ℕ,
          ‖(Nat.choose k s : ℂ) * ν ^ (k - s)‖ ≤ Cs * (r + ε) ^ k := by
        intro s
        have hlim := (tendsto_choose_mul_pow_zero s (div_nonneg (norm_nonneg ν) hrε_pos.le)
          hratio_lt).const_mul ((r + ε) ^ s)⁻¹
        have hbdd := Metric.isBounded_range_of_tendsto _ hlim
        obtain ⟨B, hB⟩ := hbdd.subset_closedBall 0
        have hB0 : 0 ≤ B := by
          have := hB ⟨0, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact (norm_nonneg _).trans this
        refine ⟨max B 1, by linarith [le_max_right B 1], fun k => ?_⟩
        by_cases hks : k < s
        · rw [Nat.choose_eq_zero_of_lt hks, Nat.cast_zero, zero_mul, norm_zero]
          exact mul_nonneg (by linarith [le_max_right B 1]) (pow_nonneg hrε_pos.le k)
        · have hge : s ≤ k := Nat.le_of_not_lt hks
          have hmemB : ((r + ε) ^ s)⁻¹ * ((Nat.choose k s : ℝ) * (‖ν‖ / (r + ε)) ^ (k - s)) ∈
              Metric.closedBall (0 : ℝ) B := hB ⟨k, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hmemB
          have hpow_eq : (r + ε) ^ k = (r + ε) ^ s * (r + ε) ^ (k - s) := by
            rw [← pow_add, Nat.add_sub_of_le hge]
          simp only [norm_mul, Complex.norm_natCast, norm_pow]
          have hdiv_le : (Nat.choose k s : ℝ) * ‖ν‖ ^ (k - s) / (r + ε) ^ k ≤ max B 1 := by
            refine le_trans ?_ (le_max_left B 1)
            rw [hpow_eq]
            have heq : (Nat.choose k s : ℝ) * ‖ν‖ ^ (k - s) / ((r + ε) ^ s * (r + ε) ^ (k - s)) =
                ((r + ε) ^ s)⁻¹ * ((Nat.choose k s : ℝ) * (‖ν‖ / (r + ε)) ^ (k - s)) := by
              rw [div_pow]; field_simp [pow_ne_zero s hrε_pos.ne', pow_ne_zero (k - s) hrε_pos.ne']
            rwa [heq]
          exact (div_le_iff₀ (pow_pos hrε_pos k)).mp hdiv_le
      choose Cs hCs0 hCs_le using hEach
      let M_s : ℕ → Matrix (Fin n) (Fin n) ℂ := fun s =>
        if s = 0 then E ν else ((A - ν • 1) * E ν) ^ s
      let Cν : ℝ := (∑ s ∈ Finset.range (e ν), Cs s * matNorm (M_s s)) + 1
      have hCν_pos : 0 < Cν := by
        have hnn : 0 ≤ ∑ s ∈ Finset.range (e ν), Cs s * matNorm (M_s s) :=
          Finset.sum_nonneg fun s _ => mul_nonneg (hCs0 s) (matNorm_nonneg _)
        linarith
      refine ⟨Cν, hCν_pos, fun k _ => ?_⟩
      rw [hpow ν hν_Λ k]
      have hmat_sum : ∀ (S : Finset ℕ) (f : ℕ → Matrix (Fin n) (Fin n) ℂ),
          matNorm (∑ s ∈ S, f s) ≤ ∑ s ∈ S, matNorm (f s) := by
        intro S f
        unfold matNorm
        calc ∑ i : Fin n, ∑ j : Fin n, ‖(∑ s ∈ S, f s) i j‖
            ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ s ∈ S, ‖f s i j‖ := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [Matrix.sum_apply]; exact norm_sum_le _ _
          _ = ∑ s ∈ S, ∑ i : Fin n, ∑ j : Fin n, ‖f s i j‖ := by
              simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
      have hmat_smul : ∀ (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ), matNorm (c • X) = ‖c‖ * matNorm X := by
        intro c X; unfold matNorm
        simp only [Matrix.smul_apply, norm_smul, ← Finset.mul_sum]
      calc matNorm (∑ s ∈ Finset.range (e ν), ((Nat.choose k s : ℂ) * ν ^ (k - s)) • M_s s)
          ≤ ∑ s ∈ Finset.range (e ν), matNorm (((Nat.choose k s : ℂ) * ν ^ (k - s)) • M_s s) :=
            hmat_sum _ _
        _ = ∑ s ∈ Finset.range (e ν), ‖(Nat.choose k s : ℂ) * ν ^ (k - s)‖ * matNorm (M_s s) := by
            refine Finset.sum_congr rfl fun s _ => hmat_smul _ _
        _ ≤ ∑ s ∈ Finset.range (e ν), (Cs s * (r + ε) ^ k) * matNorm (M_s s) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hCs_le s k) (matNorm_nonneg _)
        _ = (∑ s ∈ Finset.range (e ν), Cs s * matNorm (M_s s)) * (r + ε) ^ k := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
        _ ≤ Cν * (r + ε) ^ k := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrε_pos.le k)
            dsimp [Cν]; linarith
    choose Cν hCν_pos hCν_le using hterm_bdd
    let C_Q : ℝ := (∑ ν ∈ Λ.erase μ, if hν : ν ∈ Λ.erase μ then Cν ν hν else 0) + 1
    have hCQ_pos : 0 < C_Q := by
      have hnn : 0 ≤ ∑ ν ∈ Λ.erase μ, if hν : ν ∈ Λ.erase μ then Cν ν hν else 0 := by
        refine Finset.sum_nonneg fun ν hν => ?_
        rw [dif_pos hν]; exact (hCν_pos ν hν).le
      linarith
    refine ⟨C_Q, hCQ_pos, fun k hk => ?_⟩
    rw [hQ_eq, Finset.sum_mul]
    have hmat_sum : ∀ (S : Finset ℂ) (f : ℂ → Matrix (Fin n) (Fin n) ℂ),
        matNorm (∑ ν ∈ S, f ν) ≤ ∑ ν ∈ S, matNorm (f ν) := by
      intro S f; unfold matNorm
      calc ∑ i : Fin n, ∑ j : Fin n, ‖(∑ ν ∈ S, f ν) i j‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ ν ∈ S, ‖f ν i j‖ := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [Matrix.sum_apply]; exact norm_sum_le _ _
        _ = ∑ ν ∈ S, ∑ i : Fin n, ∑ j : Fin n, ‖f ν i j‖ := by
            simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
    calc matNorm (∑ ν ∈ Λ.erase μ, E ν * A ^ k)
        ≤ ∑ ν ∈ Λ.erase μ, matNorm (E ν * A ^ k) := hmat_sum _ _
      _ ≤ ∑ ν ∈ Λ.erase μ, (if hν : ν ∈ Λ.erase μ then Cν ν hν else 0) * (r + ε) ^ k := by
          refine Finset.sum_le_sum fun ν hν => ?_
          rw [dif_pos hν]; exact hCν_le ν hν k hk
      _ = (∑ ν ∈ Λ.erase μ, if hν : ν ∈ Λ.erase μ then Cν ν hν else 0) * (r + ε) ^ k := by
          rw [Finset.sum_mul]
      _ ≤ C_Q * (r + ε) ^ k :=
          mul_le_mul_of_nonneg_right (by dsimp [C_Q]; linarith) (pow_nonneg hrε_pos.le k)
  obtain ⟨C_Q, hCQ_pos, hQAk_le⟩ := hQAk_bound
  -- Basis-free diagonal rescaling D_k = α^k • P + Q where α = sqrt(‖μ‖ / (r + ε))
  set α : ℝ := Real.sqrt (‖μ‖ / (r + ε))
  set θ : ℝ := Real.sqrt (‖μ‖ * (r + ε))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hA.1 hrε_pos)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (mul_pos hA.1 hrε_pos)
  have hθ_lt1 : θ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (mul_pos hA.1 hrε_pos).le hμrε
  have hα_mul : α * (r + ε) = θ := by
    dsimp only [α, θ]
    conv_lhs => rhs; rw [← Real.sqrt_sq hrε_pos.le]
    rw [← Real.sqrt_mul (div_pos hA.1 hrε_pos).le]
    congr 1; field_simp [hrε_pos.ne']
  have hα_inv_mul : α⁻¹ * ‖μ‖ = θ := by
    dsimp only [α, θ]
    rw [← Real.sqrt_inv]
    conv_lhs => rhs; rw [← Real.sqrt_sq hA.1.le]
    rw [← Real.sqrt_mul (inv_nonneg.mpr (div_pos hA.1 hrε_pos).le)]
    congr 1; field_simp [hrε_pos.ne', hA.1.ne']
  have hmat_add : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, matNorm (X + Y) ≤ matNorm X + matNorm Y := by
    intro X Y; unfold matNorm
    calc ∑ i : Fin n, ∑ j : Fin n, ‖X i j + Y i j‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, (‖X i j‖ + ‖Y i j‖) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_add_le _ _
      _ = (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖) + (∑ i : Fin n, ∑ j : Fin n, ‖Y i j‖) := by
          simp_rw [Finset.sum_add_distrib]
  have hmat_smul : ∀ (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ), matNorm (c • X) = ‖c‖ * matNorm X := by
    intro c X; unfold matNorm
    simp only [Matrix.smul_apply, norm_smul, ← Finset.mul_sum]
  have hspec_bound : ∀ k : ℕ, 0 < k →
      specRad (A ^ k * M) ≤
        (matNorm (P * M * Q) + C_Q * matNorm (M * P)) * θ ^ k +
        (C_Q * matNorm (M * Q)) * (r + ε) ^ k := by
    intro k hk
    set ak : ℂ := ((α ^ k : ℝ) : ℂ)
    have hak_ne : ak ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero k hα_pos.ne')
    set Dk : Matrix (Fin n) (Fin n) ℂ := ak • P + Q
    set Dkinv : Matrix (Fin n) (Fin n) ℂ := ak⁻¹ • P + Q
    have hDD' : Dk * Dkinv = 1 := by
      simp only [Dkinv, Dk, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        hP2, hPQ, hQP, hQ2, smul_zero, add_zero, zero_add, smul_smul]
      rw [inv_mul_cancel₀ hak_ne, one_smul]
      simp [Q]
    have hconj : Dkinv * (A ^ k * M) * Dk =
        (ak⁻¹ * μ ^ k) • (P * M * Q) + ak • ((Q * A ^ k) * (M * P)) + (Q * A ^ k) * (M * Q) := by
      have hterm1 : P * (A ^ k * M) * P = 0 := by
        rw [← Matrix.mul_assoc, hPAk k, Matrix.smul_mul, Matrix.smul_mul, hPMP, smul_zero]
      have hterm2 : P * (A ^ k * M) * Q = μ ^ k • (P * M * Q) := by
        rw [← Matrix.mul_assoc, hPAk k, Matrix.smul_mul, Matrix.smul_mul]
      have hterm3 : Q * (A ^ k * M) * P = (Q * A ^ k) * (M * P) := by
        simp [Matrix.mul_assoc]
      have hterm4 : Q * (A ^ k * M) * Q = (Q * A ^ k) * (M * Q) := by
        simp [Matrix.mul_assoc]
      simp only [Dkinv, Dk, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
      rw [hterm1, hterm2, hterm3, hterm4, smul_zero, zero_add, smul_smul]
      abel
    have hnorm_ak : ‖ak‖ = α ^ k := by
      simp [ak, abs_of_pos hα_pos]
    have hnorm1 : ‖ak⁻¹ * μ ^ k‖ = θ ^ k := by
      rw [norm_mul, norm_inv, hnorm_ak, norm_pow, ← inv_pow, ← mul_pow, hα_inv_mul]
    have hspec_eq : specRad (A ^ k * M) = specRad (Dkinv * (A ^ k * M) * Dk) :=
      (specRad_conj hDD' (A ^ k * M)).symm
    set T1 : Matrix (Fin n) (Fin n) ℂ := (ak⁻¹ * μ ^ k) • (P * M * Q)
    set T2 : Matrix (Fin n) (Fin n) ℂ := ak • ((Q * A ^ k) * (M * P))
    set T3 : Matrix (Fin n) (Fin n) ℂ := (Q * A ^ k) * (M * Q)
    have h1 : specRad (Dkinv * (A ^ k * M) * Dk) ≤ matNorm T1 + matNorm T2 + matNorm T3 := by
      rw [hconj]
      exact (specRad_le_matNorm (T1 + T2 + T3)).trans
        ((hmat_add (T1 + T2) T3).trans (add_le_add (hmat_add T1 T2) le_rfl))
    have ht1 : matNorm T1 = θ ^ k * matNorm (P * M * Q) := by
      dsimp only [T1]; rw [hmat_smul, hnorm1]
    have ht2 : matNorm T2 ≤ C_Q * matNorm (M * P) * θ ^ k := by
      dsimp only [T2]; rw [hmat_smul, hnorm_ak]
      have hmul := (matNorm_mul (Q * A ^ k) (M * P)).trans
        (mul_le_mul_of_nonneg_right (hQAk_le k hk) (matNorm_nonneg _))
      have hle := mul_le_mul_of_nonneg_left hmul (pow_nonneg hα_pos.le k)
      have hαr : α ^ k * (r + ε) ^ k = θ ^ k := by rw [← mul_pow, hα_mul]
      calc α ^ k * matNorm (Q * A ^ k * (M * P))
          ≤ α ^ k * (C_Q * (r + ε) ^ k * matNorm (M * P)) := hle
        _ = C_Q * matNorm (M * P) * (α ^ k * (r + ε) ^ k) := by ring
        _ = C_Q * matNorm (M * P) * θ ^ k := by rw [hαr]
    have ht3 : matNorm T3 ≤ C_Q * matNorm (M * Q) * (r + ε) ^ k := by
      dsimp only [T3]
      have hmul := (matNorm_mul (Q * A ^ k) (M * Q)).trans
        (mul_le_mul_of_nonneg_right (hQAk_le k hk) (matNorm_nonneg _))
      calc matNorm ((Q * A ^ k) * (M * Q))
          ≤ C_Q * (r + ε) ^ k * matNorm (M * Q) := hmul
        _ = C_Q * matNorm (M * Q) * (r + ε) ^ k := by ring
    rw [hspec_eq]
    have hsum_le : specRad (Dkinv * (A ^ k * M) * Dk) ≤
        θ ^ k * matNorm (P * M * Q) + C_Q * matNorm (M * P) * θ ^ k +
        C_Q * matNorm (M * Q) * (r + ε) ^ k := by
      linarith only [h1, ht1, ht2, ht3]
    calc specRad (Dkinv * (A ^ k * M) * Dk)
        ≤ θ ^ k * matNorm (P * M * Q) + C_Q * matNorm (M * P) * θ ^ k +
            C_Q * matNorm (M * Q) * (r + ε) ^ k := hsum_le
      _ = (matNorm (P * M * Q) + C_Q * matNorm (M * P)) * θ ^ k +
            (C_Q * matNorm (M * Q)) * (r + ε) ^ k := by ring
  have hlim0 : Tendsto (fun k : ℕ =>
      (matNorm (P * M * Q) + C_Q * matNorm (M * P)) * θ ^ k +
      (C_Q * matNorm (M * Q)) * (r + ε) ^ k) atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_pos.le hθ_lt1).const_mul
      (matNorm (P * M * Q) + C_Q * matNorm (M * P))
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hrε_pos.le hrε_lt1).const_mul
      (C_Q * matNorm (M * Q))
    simpa using h1.add h2
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim0) (1 / 2) (by norm_num)
  set k := max K 1
  have hk_ge : K ≤ k := le_max_left _ _
  have hk_pos : 0 < k := by omega
  have hlt := hK k hk_ge
  have hnn_k : 0 ≤ (matNorm (P * M * Q) + C_Q * matNorm (M * P)) * θ ^ k +
      (C_Q * matNorm (M * Q)) * (r + ε) ^ k :=
    add_nonneg
      (mul_nonneg (add_nonneg (matNorm_nonneg _) (mul_nonneg hCQ_pos.le (matNorm_nonneg _)))
        (pow_nonneg hθ_pos.le k))
      (mul_nonneg (mul_nonneg hCQ_pos.le (matNorm_nonneg _)) (pow_nonneg hrε_pos.le k))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_k] at hlt
  have h1 := hlb k hk_pos
  have h2 := hspec_bound k hk_pos
  linarith

/-! ## Section 4A.4: Burnside power-boundedness and finite-torus limit projection -/

/-- If `S` is an irreducible complex matrix semigroup containing a nonzero matrix, and
`tr(T^k M)` is bounded in `k` for every `M ∈ S`, then `matNorm (T^k)` is bounded in `k`. -/
theorem bounded_pow_of_irred_trace_bounded {r : ℕ} {S : Set (Matrix (Fin r) (Fin r) ℂ)}
    (hS_nz : ∃ M ∈ S, M ≠ 0) (hS_mul : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S) (hIrred : IsIrred S)
    (T : Matrix (Fin r) (Fin r) ℂ)
    (htr : ∀ M ∈ S, ∃ C : ℝ, ∀ k : ℕ, 0 < k → ‖(T ^ k * M).trace‖ ≤ C) :
    ∃ B : ℝ, ∀ k : ℕ, 0 < k → matNorm (T ^ k) ≤ B := by
  have hspan : Submodule.span ℂ S = ⊤ := burnside_span_eq_top hS_nz hS_mul hIrred
  -- For each (i, j), E_{j,i} = single j i 1 lies in span S, so (T^k) i j = tr(T^k * E_{j,i}) is bounded
  have hentry : ∀ i j : Fin r, ∃ Bij : ℝ, ∀ k : ℕ, 0 < k → ‖(T ^ k) i j‖ ≤ Bij := by
    intro i j
    let Eji : Matrix (Fin r) (Fin r) ℂ := Matrix.single j i (1 : ℂ)
    have hmem : Eji ∈ Submodule.span ℂ S := hspan.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_set] at hmem
    obtain ⟨c, hc_supp, hc_sum⟩ := hmem
    have hbound : ∀ M ∈ c.support, ∃ CM : ℝ, 0 ≤ CM ∧ ∀ k : ℕ, 0 < k → ‖(T ^ k * M).trace‖ ≤ CM := by
      intro M hM
      obtain ⟨C, hC⟩ := htr M (hc_supp hM)
      exact ⟨max C 0, le_max_right _ _, fun k hk => (hC k hk).trans (le_max_left _ _)⟩
    choose CM hCM0 hCM_le using hbound
    refine ⟨∑ M ∈ c.support, ‖c M‖ * (if hM : M ∈ c.support then CM M hM else 0), fun k hk => ?_⟩
    have htr_eq : (T ^ k) i j = (T ^ k * Eji).trace := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Eji, Matrix.single]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hlj; simp [Ne.symm hlj]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro l _ hli
        refine Finset.sum_eq_zero fun m _ => ?_
        simp [Ne.symm hli]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [htr_eq, ← hc_sum, Finsupp.sum, Finset.mul_sum]
    have htr_sum : (∑ M ∈ c.support, T ^ k * (c M • M)).trace =
        ∑ M ∈ c.support, (T ^ k * (c M • M)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
      rw [Finset.sum_comm]
    rw [htr_sum]
    calc ‖∑ M ∈ c.support, (T ^ k * (c M • M)).trace‖
        ≤ ∑ M ∈ c.support, ‖(T ^ k * (c M • M)).trace‖ := norm_sum_le _ _
      _ = ∑ M ∈ c.support, ‖c M‖ * ‖(T ^ k * M).trace‖ := by
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, norm_smul]
      _ ≤ ∑ M ∈ c.support, ‖c M‖ * (if hM : M ∈ c.support then CM M hM else 0) := by
          refine Finset.sum_le_sum fun M hM => ?_
          rw [dif_pos hM]
          exact mul_le_mul_of_nonneg_left (hCM_le M hM k hk) (norm_nonneg _)
  choose Bij hBij using hentry
  refine ⟨∑ i : Fin r, ∑ j : Fin r, Bij i j, fun k hk => ?_⟩
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hBij i j k hk

lemma strictMono_sub_ge {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∀ a b : ℕ, a ≤ b → b - a ≤ φ b - φ a := by
  intro a b hab
  have h1 : ∀ d : ℕ, φ a + d ≤ φ (a + d) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hlt : φ (a + d) < φ (a + d + 1) := hφ (Nat.lt_succ_self _)
      have heq : a + (d + 1) = a + d + 1 := by omega
      rw [heq]; omega
  have h2 := h1 (b - a)
  rw [Nat.add_sub_of_le hab] at h2
  omega

/-- If `specRad T = 1` and `{T^k : k ≥ 1}` is bounded, then `T` has no Jordan blocks on the unit
circle, and there exists a sequence `d k → ∞` such that `T ^ (d k)` converges to the spectral
projection `P_lim` onto the unit-circle eigenspaces. -/
theorem exists_torus_limit_proj {n : ℕ} (hn : 0 < n) (T : Matrix (Fin n) (Fin n) ℂ)
    (hspec : specRad T = 1) (hbdd : ∃ B : ℝ, ∀ k : ℕ, 0 < k → matNorm (T ^ k) ≤ B) :
    ∃ (P_lim : Matrix (Fin n) (Fin n) ℂ) (d : ℕ → ℕ),
      P_lim * P_lim = P_lim ∧ P_lim * T = T * P_lim ∧
      Tendsto d atTop atTop ∧
      Tendsto (fun k => T ^ (d k)) atTop (nhds P_lim) := by
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨E, hsumE, horth, hidem, hcomm, hnilp, hpow⟩ := exists_spectral_decomp hn T
  let Λ := T.charpoly.roots.toFinset
  let e := fun μ => T.charpoly.roots.count μ
  let Λ₁ := Λ.filter (fun μ => ‖μ‖ = 1)
  -- Step 1: For every μ ∈ Λ₁, the nilpotent part N_μ = (T - μ•1) * E μ vanishes!
  have hN_zero : ∀ μ ∈ Λ₁, (T - μ • 1) * E μ = 0 := by
    intro μ hμ1
    have hμ : μ ∈ Λ := (Finset.mem_filter.mp hμ1).1
    have hμ_norm : ‖μ‖ = 1 := (Finset.mem_filter.mp hμ1).2
    set N := (T - μ • 1) * E μ
    by_contra hN_ne
    have hNpow_eq : ∀ s : ℕ, 1 ≤ s → N ^ s = (T - μ • 1) ^ s * E μ := by
      intro s hs
      induction s with
      | zero => omega
      | succ k ih =>
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp [N]
        · rw [pow_succ, pow_succ, ih hk]
          have hcm : E μ * (T - μ • 1) = (T - μ • 1) * E μ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, hcomm μ hμ, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.one_mul]
          calc (T - μ • 1) ^ k * E μ * ((T - μ • 1) * E μ)
              = (T - μ • 1) ^ k * (E μ * (T - μ • 1)) * E μ := by simp [Matrix.mul_assoc]
            _ = (T - μ • 1) ^ k * ((T - μ • 1) * E μ) * E μ := by rw [hcm]
            _ = (T - μ • 1) ^ k * (T - μ • 1) * (E μ * E μ) := by simp [Matrix.mul_assoc]
            _ = (T - μ • 1) ^ k * (T - μ • 1) * E μ := by rw [hidem μ hμ]
    have hN_ge_e : ∀ s : ℕ, e μ ≤ s → N ^ s = 0 := by
      intro s hs
      have he_pos : 1 ≤ e μ := Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hμ))
      have hsplit : s = e μ + (s - e μ) := (Nat.add_sub_of_le hs).symm
      rw [hsplit, pow_add, hNpow_eq (e μ) he_pos, hnilp μ hμ, Matrix.zero_mul]
    -- Let r₀ be the largest s < e μ such that N^s ≠ 0 (1 ≤ r₀, N^r₀ ≠ 0, N^(r₀+1) = 0)
    have hnonempty : (Finset.Ico 1 (e μ)).filter (fun s => N ^ s ≠ 0) |>.Nonempty := by
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩, by simpa using hN_ne⟩⟩
      by_contra hle
      push Not at hle
      have h0 := hN_ge_e 1 hle
      rw [pow_one] at h0
      exact hN_ne h0
    let r₀ := ((Finset.Ico 1 (e μ)).filter (fun s => N ^ s ≠ 0)).max' hnonempty
    have hr0_mem := Finset.max'_mem _ hnonempty
    have hr0_ge1 : 1 ≤ r₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr0_mem).1).1
    have hr0_ne : N ^ r₀ ≠ 0 := (Finset.mem_filter.mp hr0_mem).2
    have hr0_succ_zero : N ^ (r₀ + 1) = 0 := by
      by_cases hlt : r₀ + 1 < e μ
      · by_contra hne
        have hm : r₀ + 1 ∈ (Finset.Ico 1 (e μ)).filter (fun s => N ^ s ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hne⟩
        have hle := Finset.le_max' _ _ hm
        omega
      · exact hN_ge_e (r₀ + 1) (by omega)
    have hr0_gt_zero : ∀ s : ℕ, r₀ + 1 ≤ s → N ^ s = 0 := by
      intro s hs
      rw [show s = (r₀ + 1) + (s - (r₀ + 1)) by omega, pow_add, hr0_succ_zero, Matrix.zero_mul]
    let K : Matrix (Fin n) (Fin n) ℂ := if r₀ = 1 then E μ else N ^ (r₀ - 1)
    have hEK : E μ * K = K := by
      dsimp only [K]
      split_ifs with h1
      · exact hidem μ hμ
      · have hge1 : 1 ≤ r₀ - 1 := by omega
        rw [hNpow_eq (r₀ - 1) hge1]
        have hcm : Commute (E μ) (T - μ • 1) := by
          simp [Commute, SemiconjBy, Matrix.mul_sub, Matrix.sub_mul, hcomm μ hμ]
        rw [← Matrix.mul_assoc, (hcm.pow_right (r₀ - 1)).eq, Matrix.mul_assoc, hidem μ hμ]
    have hNK : N * K = N ^ r₀ := by
      dsimp only [K]
      split_ifs with h1
      · rw [h1, pow_one]; simp [N, Matrix.mul_assoc, hidem μ hμ]
      · rw [← pow_succ', Nat.sub_add_cancel hr0_ge1]
    have hNpowK_zero : ∀ s : ℕ, 2 ≤ s → N ^ s * K = 0 := by
      intro s hs
      dsimp only [K]
      split_ifs with h1
      · have hs' : r₀ + 1 ≤ s := by omega
        rw [hr0_gt_zero s hs', Matrix.zero_mul]
      · rw [← pow_add]
        exact hr0_gt_zero (s + (r₀ - 1)) (by omega)
    have hlin : ∀ m : ℕ, 1 ≤ m →
        E μ * T ^ m * K = μ ^ m • K + ((m : ℂ) * μ ^ (m - 1)) • N ^ r₀ := by
      intro m hm
      rw [hpow μ hμ m, Finset.sum_mul]
      have he_ge2 : 2 ≤ e μ := by
        have hlt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr0_mem).1).2
        by_cases h1 : r₀ = 1
        · omega
        · omega
      -- Actually if e μ = 1 then N = 0 already! So 2 ≤ e μ is automatic from hr0_mem!
      -- Wait: hr0_mem has r₀ < e μ and 1 ≤ r₀, so 2 ≤ e μ!
      have hterm0 : ((Nat.choose m 0 : ℂ) * μ ^ (m - 0)) • (if (0 : ℕ) = 0 then E μ else N ^ 0) * K =
          μ ^ m • K := by simp [hEK]
      have hterm1 : ((Nat.choose m 1 : ℂ) * μ ^ (m - 1)) • (if (1 : ℕ) = 0 then E μ else N ^ 1) * K =
          ((m : ℂ) * μ ^ (m - 1)) • N ^ r₀ := by
        simp [hNK]
      have hrest : ∀ s ∈ Finset.range (e μ), s ≠ 0 → s ≠ 1 →
          ((Nat.choose m s : ℂ) * μ ^ (m - s)) • (if s = 0 then E μ else N ^ s) * K = 0 := by
        intro s _ hs0 hs1
        rw [if_neg hs0, Matrix.smul_mul, hNpowK_zero s (by omega), smul_zero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < e μ)), hterm0]
      congr 1
      rw [Finset.sum_eq_single 1]
      · exact hterm1
      · intro s hs hne1
        exact hrest s (Finset.mem_erase.mp hs).2 (Finset.mem_erase.mp hs).1 hne1
      · intro h0
        exact absurd (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega : 1 < e μ)⟩) h0
    have hNr0_pos : 0 < matNorm (N ^ r₀) := by
      by_contra hle; push Not at hle
      have h0 : matNorm (N ^ r₀) = 0 := le_antisymm hle (matNorm_nonneg _)
      apply hr0_ne
      ext i j
      have hij : ‖(N ^ r₀) i j‖ ≤ matNorm (N ^ r₀) := by
        calc ‖(N ^ r₀) i j‖ ≤ ∑ l : Fin n, ‖(N ^ r₀) i l‖ :=
              Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
          _ ≤ matNorm (N ^ r₀) :=
              Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
                (Finset.mem_univ i)
      rw [h0] at hij
      exact norm_eq_zero.mp (le_antisymm hij (norm_nonneg _))
    have hmat_add : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, matNorm (X + Y) ≤ matNorm X + matNorm Y := by
      intro X Y; unfold matNorm
      calc ∑ i : Fin n, ∑ j : Fin n, ‖X i j + Y i j‖
          ≤ ∑ i : Fin n, ∑ j : Fin n, (‖X i j‖ + ‖Y i j‖) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_add_le _ _
        _ = (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖) + (∑ i : Fin n, ∑ j : Fin n, ‖Y i j‖) := by
            simp_rw [Finset.sum_add_distrib]
    have hmat_smul : ∀ (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ), matNorm (c • X) = ‖c‖ * matNorm X := by
      intro c X; unfold matNorm
      simp only [Matrix.smul_apply, norm_smul, ← Finset.mul_sum]
    have hmat_neg : ∀ X : Matrix (Fin n) (Fin n) ℂ, matNorm (-X) = matNorm X := by
      intro X; unfold matNorm; simp
    have hbound_m : ∀ m : ℕ, 1 ≤ m →
        (m : ℝ) * matNorm (N ^ r₀) ≤ matNorm (E μ) * B * matNorm K + matNorm K := by
      intro m hm
      have h1 : ((m : ℂ) * μ ^ (m - 1)) • N ^ r₀ = E μ * T ^ m * K + -(μ ^ m • K) := by
        rw [hlin m hm]; abel
      have hnorm_lhs : matNorm (((m : ℂ) * μ ^ (m - 1)) • N ^ r₀) = (m : ℝ) * matNorm (N ^ r₀) := by
        rw [hmat_smul, norm_mul, Complex.norm_natCast, norm_pow, hμ_norm, one_pow, mul_one]
      rw [← hnorm_lhs, h1]
      calc matNorm (E μ * T ^ m * K + -(μ ^ m • K))
          ≤ matNorm (E μ * T ^ m * K) + matNorm (-(μ ^ m • K)) := hmat_add _ _
        _ = matNorm (E μ * T ^ m * K) + matNorm K := by
            rw [hmat_neg, hmat_smul, norm_pow, hμ_norm, one_pow, one_mul]
        _ ≤ matNorm (E μ) * matNorm (T ^ m) * matNorm K + matNorm K := by
            gcongr
            exact (matNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (matNorm_mul _ _) (matNorm_nonneg _))
        _ ≤ matNorm (E μ) * B * matNorm K + matNorm K := by
            refine add_le_add ?_ le_rfl
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hB m hm) (matNorm_nonneg _)) (matNorm_nonneg _)
    obtain ⟨m, hm⟩ := exists_nat_gt ((matNorm (E μ) * B * matNorm K + matNorm K) / matNorm (N ^ r₀))
    have hm1 := hbound_m (max m 1) (le_max_right _ _)
    have hlt : matNorm (E μ) * B * matNorm K + matNorm K < ((max m 1 : ℕ) : ℝ) * matNorm (N ^ r₀) := by
      have hle_m : (m : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left m 1
      have := (div_lt_iff₀ hNr0_pos).mp hm
      nlinarith
    linarith
  -- Step 2: Define P_lim = ∑ μ ∈ Λ₁, E μ and use finite-torus compactness!
  let P_lim : Matrix (Fin n) (Fin n) ℂ := ∑ μ ∈ Λ₁, E μ
  have hP_lim2 : P_lim * P_lim = P_lim := by
    simp only [P_lim, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ hμ1 => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single μ]
    · exact hidem μ (Finset.mem_filter.mp hμ1).1
    · intro ν hν1 hne
      exact horth μ (Finset.mem_filter.mp hμ1).1 ν (Finset.mem_filter.mp hν1).1 (Ne.symm hne)
    · intro h0; exact absurd hμ1 h0
  have hP_lim_comm : P_lim * T = T * P_lim := by
    simp only [P_lim, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ hμ1 => hcomm μ (Finset.mem_filter.mp hμ1).1
  -- Compactness on the finite torus (Λ₁ → closedBall 0 1)
  let Ktor : Set (Λ₁ → ℂ) := Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) 1
  have hKtor_compact : IsCompact Ktor := isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  have htor_mem : ∀ m : ℕ, (fun μ : Λ₁ => (μ.1 : ℂ) ^ m) ∈ Ktor := by
    intro m μ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow, (Finset.mem_filter.mp μ.2).2, one_pow]
  obtain ⟨L, _, φ, hφ_strict, hφ_lim⟩ := hKtor_compact.tendsto_subseq htor_mem
  have hL_ne : ∀ μ : Λ₁, L μ ≠ 0 := by
    intro μ
    have hnorm : Tendsto (fun k : ℕ => ‖(μ.1 : ℂ) ^ (φ k)‖) atTop (nhds ‖L μ‖) :=
      ((continuous_apply μ).continuousAt.tendsto.comp hφ_lim).norm
    have hconst : (fun k : ℕ => ‖(μ.1 : ℂ) ^ (φ k)‖) = fun _ => (1 : ℝ) := by
      ext k; rw [norm_pow, (Finset.mem_filter.mp μ.2).2, one_pow]
    rw [hconst] at hnorm
    have h1 : ‖L μ‖ = 1 := tendsto_nhds_unique hnorm tendsto_const_nhds
    exact norm_pos_iff.mp (by linarith)
  let d : ℕ → ℕ := fun k => φ (2 * k + 1) - φ k
  have hd_tendsto : Tendsto d atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun k hk => ?_⟩
    have h := strictMono_sub_ge hφ_strict k (2 * k + 1) (by omega)
    dsimp [d]; omega
  have htor_one : ∀ μ : Λ₁, Tendsto (fun k => (μ.1 : ℂ) ^ (d k)) atTop (nhds 1) := by
    intro μ
    have hμ_ne : (μ.1 : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [(Finset.mem_filter.mp μ.2).2]; norm_num)
    have h1 : Tendsto (fun k => (μ.1 : ℂ) ^ (φ (2 * k + 1))) atTop (nhds (L μ)) :=
      ((continuous_apply μ).continuousAt.tendsto.comp hφ_lim).comp
        (strictMono_nat_of_lt_succ (fun k => by omega)).tendsto_atTop
    have h2 : Tendsto (fun k => (μ.1 : ℂ) ^ (φ k)) atTop (nhds (L μ)) :=
      (continuous_apply μ).continuousAt.tendsto.comp hφ_lim
    have hdiv : Tendsto (fun k => (μ.1 : ℂ) ^ (φ (2 * k + 1)) * ((μ.1 : ℂ) ^ (φ k))⁻¹)
        atTop (nhds (L μ * (L μ)⁻¹)) := h1.mul (h2.inv₀ (hL_ne μ))
    rw [mul_inv_cancel₀ (hL_ne μ)] at hdiv
    refine hdiv.congr fun k => ?_
    have hle : φ k ≤ φ (2 * k + 1) := hφ_strict.monotone (by omega)
    have hsplit : (μ.1 : ℂ) ^ (φ (2 * k + 1)) = (μ.1 : ℂ) ^ (d k) * (μ.1 : ℂ) ^ (φ k) := by
      rw [← pow_add, show d k + φ k = φ (2 * k + 1) by dsimp [d]; omega]
    rw [hsplit, mul_inv_cancel_right₀ (pow_ne_zero _ hμ_ne)]
  -- Show T ^ (d k) → P_lim!
  have hT_split : ∀ m : ℕ, T ^ m =
      (∑ μ ∈ Λ₁, μ ^ m • E μ) + (∑ ν ∈ Λ \ Λ₁, E ν * T ^ m) := by
    intro m
    have h1 : T ^ m = ∑ μ ∈ Λ, E μ * T ^ m := by
      rw [← Finset.sum_mul, hsumE, Matrix.one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun μ => ‖μ‖ = 1) Λ), add_comm]
    congr 1
    refine Finset.sum_congr rfl fun μ hμ1 => ?_
    have hμ : μ ∈ Λ := (Finset.mem_filter.mp hμ1).1
    rw [hpow μ hμ m]
    have he_pos : 0 < e μ := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hμ)
    rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs0
      rw [if_neg hs0]
      have hN0 : ((T - μ • 1) * E μ) ^ s = 0 := by
        rw [hN_zero μ hμ1, zero_pow hs0]
      rw [hN0, smul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr he_pos) h0
  have hpart1 : Tendsto (fun k => ∑ μ ∈ Λ₁, μ ^ (d k) • E μ) atTop (nhds P_lim) := by
    have hP_lim_eq : P_lim = ∑ μ ∈ Λ₁, (1 : ℂ) • E μ := by simp [P_lim]
    rw [hP_lim_eq]
    refine tendsto_finsetSum _ fun μ hμ1 => ?_
    exact (htor_one ⟨μ, hμ1⟩).smul_const (E μ)
  have hpart2 : Tendsto (fun k => ∑ ν ∈ Λ \ Λ₁, E ν * T ^ (d k)) atTop (nhds 0) := by
    have h0_eq : (0 : Matrix (Fin n) (Fin n) ℂ) = ∑ _ν ∈ Λ \ Λ₁, (0 : Matrix (Fin n) (Fin n) ℂ) := by
      simp
    rw [h0_eq]
    refine tendsto_finsetSum _ fun ν hν => ?_
    have hν_Λ : ν ∈ Λ := (Finset.mem_sdiff.mp hν).1
    have hν_not1 : ‖ν‖ ≠ 1 := by
      intro heq
      exact (Finset.mem_sdiff.mp hν).2 (Finset.mem_filter.mpr ⟨hν_Λ, heq⟩)
    have hν_le1 : ‖ν‖ ≤ 1 := by
      rw [← hspec]; exact norm_le_specRad T (Multiset.mem_toFinset.mp hν_Λ)
    have hν_lt1 : ‖ν‖ < 1 := lt_of_le_of_ne hν_le1 hν_not1
    have hterm : ∀ m : ℕ, E ν * T ^ m =
        ∑ r ∈ Finset.range (e ν), ((Nat.choose m r : ℂ) * ν ^ (m - r)) •
          (if r = 0 then E ν else ((T - ν • 1) * E ν) ^ r) := fun m => hpow ν hν_Λ m
    simp_rw [hterm]
    have hs0 : (0 : Matrix (Fin n) (Fin n) ℂ) = ∑ _r ∈ Finset.range (e ν), (0 : Matrix (Fin n) (Fin n) ℂ) := by
      simp
    rw [hs0]
    refine tendsto_finsetSum _ fun r _ => ?_
    have hsc : Tendsto (fun m : ℕ => (Nat.choose m r : ℂ) * ν ^ (m - r)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim := tendsto_choose_mul_pow_zero r (norm_nonneg ν) hν_lt1
      refine hlim.congr fun m => by simp [norm_pow]
    simpa using (hsc.comp hd_tendsto).smul_const (if r = 0 then E ν else ((T - ν • 1) * E ν) ^ r)
  refine ⟨P_lim, d, hP_lim2, hP_lim_comm, hd_tendsto, ?_⟩
  have hEq : (fun k => T ^ (d k)) = fun k =>
      (∑ μ ∈ Λ₁, μ ^ (d k) • E μ) + (∑ ν ∈ Λ \ Λ₁, E ν * T ^ (d k)) :=
    funext fun k => hT_split (d k)
  rw [hEq]
  simpa using hpart1.add hpart2

end MO244854_Part4A

namespace MO244854_Part4B

open scoped BigOperators Matrix
open Filter Topology MO244854_Part1 MO244854_Part2 MO244854_Part3 MO244854_Part4A

/-! ## Section 4B.1: Polynomial Cesàro vanishing on the unit circle -/

lemma tendsto_poly_eval_div_pow (p : Polynomial ℂ) (D : ℕ) (hdeg : p.natDegree ≤ D) :
    Tendsto (fun m : ℕ => p.eval (m : ℂ) / ((m : ℂ) ^ D)) atTop (nhds (p.coeff D)) := by
  have heq : ∀ m : ℕ, 1 ≤ m →
      p.eval (m : ℂ) / ((m : ℂ) ^ D) =
      p.coeff D + ∑ j ∈ Finset.range D, p.coeff j * (((m : ℂ) ^ (D - j))⁻¹) := by
    intro m hm
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (m : ℂ), Finset.sum_range_succ,
      add_comm, add_div, mul_div_cancel_right₀ _ (pow_ne_zero D hm0), Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < D := Finset.mem_range.mp hj
    have hpow : (m : ℂ) ^ D = (m : ℂ) ^ j * (m : ℂ) ^ (D - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
    rw [hpow, div_eq_mul_inv, mul_inv]
    have hcancel : (m : ℂ) ^ j * ((m : ℂ) ^ j)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero j hm0)
    calc p.coeff j * (m : ℂ) ^ j * (((m : ℂ) ^ j)⁻¹ * ((m : ℂ) ^ (D - j))⁻¹)
        = p.coeff j * ((m : ℂ) ^ j * ((m : ℂ) ^ j)⁻¹) * ((m : ℂ) ^ (D - j))⁻¹ := by ring
      _ = p.coeff j * ((m : ℂ) ^ (D - j))⁻¹ := by rw [hcancel, mul_one]
  have hsum_lim : Tendsto (fun m : ℕ =>
      p.coeff D + ∑ j ∈ Finset.range D, p.coeff j * (((m : ℂ) ^ (D - j))⁻¹))
      atTop (nhds (p.coeff D)) := by
    have h0 : (0 : ℂ) = ∑ _j ∈ Finset.range D, (0 : ℂ) := by simp
    have htail : Tendsto (fun m : ℕ =>
        ∑ j ∈ Finset.range D, p.coeff j * (((m : ℂ) ^ (D - j))⁻¹)) atTop (nhds 0) := by
      rw [h0]
      refine tendsto_finsetSum _ fun j hj => ?_
      have hj_lt : j < D := Finset.mem_range.mp hj
      have hpos : 0 < D - j := by omega
      have hinv : Tendsto (fun m : ℕ => (((m : ℂ) ^ (D - j))⁻¹)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun m : ℕ => ((m : ℝ) ^ (D - j))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hpos.ne').comp tendsto_natCast_atTop_atTop)
        refine h1.congr fun m => by simp [norm_inv, norm_pow]
      simpa using hinv.const_mul (p.coeff j)
    simpa using tendsto_const_nhds.add htail
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (heq m hm).symm

/-- Polynomial Cesàro vanishing: if `∑ γ ∈ F, (P γ).eval m * γ ^ m → 0` with `‖γ‖ = 1`, then
every polynomial `P γ` is identically zero. -/
theorem cesaro_poly_unit_circle_eq_zero {F : Finset ℂ} (hF : ∀ γ ∈ F, ‖γ‖ = 1)
    {P : ℂ → Polynomial ℂ}
    (hlim : Tendsto (fun m : ℕ => ∑ γ ∈ F, (P γ).eval (m : ℂ) * γ ^ m) atTop (nhds 0)) :
    ∀ γ ∈ F, P γ = 0 := by
  by_contra hnot
  push Not at hnot
  let Fnz := F.filter (fun γ => P γ ≠ 0)
  have hFnz_ne : Fnz.Nonempty := by
    obtain ⟨γ, hγ, hne⟩ := hnot
    exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, hne⟩⟩
  set D : ℕ := Fnz.sup' hFnz_ne (fun γ => (P γ).natDegree)
  have hdeg_le : ∀ γ ∈ F, (P γ).natDegree ≤ D := by
    intro γ hγ
    by_cases h0 : P γ = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le D
    · exact Finset.le_sup' (fun x => (P x).natDegree) (Finset.mem_filter.mpr ⟨hγ, h0⟩)
  have hdiv_lim : Tendsto (fun m : ℕ =>
      (∑ γ ∈ F, (P γ).eval (m : ℂ) * γ ^ m) / ((m : ℂ) ^ D)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm0 : Tendsto (fun m : ℕ => ‖∑ γ ∈ F, (P γ).eval (m : ℂ) * γ ^ m‖) atTop (nhds 0) := by
      simpa using hlim.norm
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hnorm0
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ D := one_le_pow₀ (by exact_mod_cast hm)
    exact div_le_self (norm_nonneg _) hge1
  have hdiff_lim : Tendsto (fun m : ℕ =>
      (∑ γ ∈ F, (P γ).eval (m : ℂ) * γ ^ m) / ((m : ℂ) ^ D) -
      ∑ γ ∈ F, (P γ).coeff D * γ ^ m) atTop (nhds 0) := by
    have heq : ∀ m : ℕ,
        (∑ γ ∈ F, (P γ).eval (m : ℂ) * γ ^ m) / ((m : ℂ) ^ D) -
        ∑ γ ∈ F, (P γ).coeff D * γ ^ m =
        ∑ γ ∈ F, ((P γ).eval (m : ℂ) / ((m : ℂ) ^ D) - (P γ).coeff D) * γ ^ m := by
      intro m
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ => by ring
    simp_rw [heq]
    have h0 : (0 : ℂ) = ∑ _γ ∈ F, (0 : ℂ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun γ hγ => ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (tendsto_poly_eval_div_pow (P γ) D (hdeg_le γ hγ)).sub
      (tendsto_const_nhds (x := (P γ).coeff D))
    simp only [sub_self] at h1
    rw [tendsto_zero_iff_norm_tendsto_zero] at h1
    refine h1.congr fun m => by rw [norm_mul, norm_pow, hF γ hγ, one_pow, mul_one]
  have hconst_lim : Tendsto (fun m : ℕ => ∑ γ ∈ F, (P γ).coeff D * γ ^ m) atTop (nhds 0) := by
    have h1 := hdiv_lim.sub hdiff_lim
    simp only [sub_self] at h1
    refine h1.congr fun m => by ring
  have hall0 := cesaro_unit_circle_eq_zero hF hconst_lim
  obtain ⟨γ₀, hγ₀_mem, hγ₀_eq⟩ := Finset.exists_mem_eq_sup' hFnz_ne (fun γ => (P γ).natDegree)
  have hγ₀_F : γ₀ ∈ F := (Finset.mem_filter.mp hγ₀_mem).1
  have hγ₀_ne : P γ₀ ≠ 0 := (Finset.mem_filter.mp hγ₀_mem).2
  have hlc : (P γ₀).leadingCoeff = 0 := by
    rw [Polynomial.leadingCoeff, hγ₀_eq.symm]
    exact hall0 γ₀ hγ₀_F
  exact hγ₀_ne (Polynomial.leadingCoeff_eq_zero.mp hlc)

/-! ## Section 4B.2: Algebra of finite exponential polynomials -/

/-- A sequence `f : ℕ → ℂ` is a finite exponential polynomial with bases in `{0 < ‖w‖ ≤ 1}`. -/
def HasExpPolyUnit (f : ℕ → ℂ) : Prop :=
  ∃ (W : Finset ℂ) (p : ℂ → Polynomial ℂ),
    (∀ w ∈ W, 0 < ‖w‖ ∧ ‖w‖ ≤ 1) ∧
    ∀ m : ℕ, f m = ∑ w ∈ W, (p w).eval (m : ℂ) * w ^ m

lemma hasExpPolyUnit_const (c : ℂ) : HasExpPolyUnit (fun _ => c) := by
  refine ⟨{1}, fun _ => Polynomial.C c, ?_, fun m => by simp⟩
  intro w hw
  rw [Finset.mem_singleton.mp hw]
  simp

lemma hasExpPolyUnit_add {f g : ℕ → ℂ} (hf : HasExpPolyUnit f) (hg : HasExpPolyUnit g) :
    HasExpPolyUnit (fun m => f m + g m) := by
  classical
  obtain ⟨W₁, p₁, hW₁, hf_eq⟩ := hf
  obtain ⟨W₂, p₂, hW₂, hg_eq⟩ := hg
  refine ⟨W₁ ∪ W₂, fun w => (if w ∈ W₁ then p₁ w else 0) + (if w ∈ W₂ then p₂ w else 0), ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact hW₁ w h1
    · exact hW₂ w h2
  · intro m
    dsimp only
    rw [hf_eq m, hg_eq m]
    have h1 : ∑ w ∈ W₁, (p₁ w).eval (m : ℂ) * w ^ m =
        ∑ w ∈ W₁ ∪ W₂, (if w ∈ W₁ then p₁ w else 0).eval (m : ℂ) * w ^ m := by
      rw [← Finset.sum_subset Finset.subset_union_left]
      · refine Finset.sum_congr rfl fun w hw => by simp [hw]
      · intro w _ hw; simp [hw]
    have h2 : ∑ w ∈ W₂, (p₂ w).eval (m : ℂ) * w ^ m =
        ∑ w ∈ W₁ ∪ W₂, (if w ∈ W₂ then p₂ w else 0).eval (m : ℂ) * w ^ m := by
      rw [← Finset.sum_subset Finset.subset_union_right]
      · refine Finset.sum_congr rfl fun w hw => by simp [hw]
      · intro w _ hw; simp [hw]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by rw [Polynomial.eval_add, add_mul]

lemma hasExpPolyUnit_neg {f : ℕ → ℂ} (hf : HasExpPolyUnit f) :
    HasExpPolyUnit (fun m => -f m) := by
  obtain ⟨W, p, hW, hf_eq⟩ := hf
  refine ⟨W, fun w => -p w, hW, fun m => ?_⟩
  dsimp only
  rw [hf_eq m, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => by simp

lemma hasExpPolyUnit_sub {f g : ℕ → ℂ} (hf : HasExpPolyUnit f) (hg : HasExpPolyUnit g) :
    HasExpPolyUnit (fun m => f m - g m) := by
  simpa [sub_eq_add_neg] using hasExpPolyUnit_add hf (hasExpPolyUnit_neg hg)

lemma hasExpPolyUnit_mul {f g : ℕ → ℂ} (hf : HasExpPolyUnit f) (hg : HasExpPolyUnit g) :
    HasExpPolyUnit (fun m => f m * g m) := by
  classical
  obtain ⟨W₁, p₁, hW₁, hf_eq⟩ := hf
  obtain ⟨W₂, p₂, hW₂, hg_eq⟩ := hg
  let W : Finset ℂ := Finset.image₂ (· * ·) W₁ W₂
  let p : ℂ → Polynomial ℂ := fun w =>
    ∑ ab ∈ (W₁ ×ˢ W₂).filter (fun ab => ab.1 * ab.2 = w), p₁ ab.1 * p₂ ab.2
  refine ⟨W, p, ?_, ?_⟩
  · intro w hw
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_image₂.mp hw
    rw [norm_mul]
    exact ⟨mul_pos (hW₁ w₁ hw₁).1 (hW₂ w₂ hw₂).1,
      mul_le_one₀ (hW₁ w₁ hw₁).2 (hW₂ w₂ hw₂).1.le (hW₂ w₂ hw₂).2⟩
  · intro m
    dsimp only
    rw [hf_eq m, hg_eq m, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have himg : ∀ ab ∈ W₁ ×ˢ W₂, ab.1 * ab.2 ∈ W := fun ab hab =>
      Finset.mem_image₂.mpr ⟨ab.1, (Finset.mem_product.mp hab).1, ab.2, (Finset.mem_product.mp hab).2, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to himg]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [p, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    have hprod : ab.1 * ab.2 = w := (Finset.mem_filter.mp hab).2
    rw [← hprod, mul_pow, Polynomial.eval_mul]
    ring

lemma hasExpPolyUnit_conj {f : ℕ → ℂ} (hf : HasExpPolyUnit f) :
    HasExpPolyUnit (fun m => starRingEnd ℂ (f m)) := by
  classical
  obtain ⟨W, p, hW, hf_eq⟩ := hf
  let W' : Finset ℂ := W.image (starRingEnd ℂ)
  let p' : ℂ → Polynomial ℂ := fun w => (p (starRingEnd ℂ w)).map (starRingEnd ℂ)
  refine ⟨W', p', ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
    simpa [Complex.norm_conj] using hW z hz
  · intro m
    dsimp only
    rw [hf_eq m, map_sum]
    have hinj : Set.InjOn (starRingEnd ℂ) W := fun a _ b _ hab =>
      (starRingEnd ℂ).injective hab
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [p', map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
    have hconj_eval : starRingEnd ℂ ((p z).eval (m : ℂ)) =
        ((p z).map (starRingEnd ℂ)).eval (m : ℂ) := by
      have h1 := Polynomial.eval₂_hom (starRingEnd ℂ) (p := p z) (x := (m : ℂ))
      rw [map_natCast] at h1
      rw [Polynomial.eval_map, ← h1]
    rw [hconj_eval]

lemma hasExpPolyUnit_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, HasExpPolyUnit (f i)) :
    HasExpPolyUnit (fun m => ∑ i ∈ s, f i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasExpPolyUnit_const 0
  | insert a s' ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun m => ∑ i ∈ insert a s', f i m) = fun m => f a m + ∑ i ∈ s', f i m := by
      ext m; exact Finset.sum_insert ha
    rw [heq]
    exact hasExpPolyUnit_add h1 h2

lemma hasExpPolyUnit_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (hf : ∀ i ∈ s, HasExpPolyUnit (f i)) :
    HasExpPolyUnit (fun m => ∏ i ∈ s, f i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasExpPolyUnit_const 1
  | insert a s' ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun m => ∏ i ∈ insert a s', f i m) = fun m => f a m * ∏ i ∈ s', f i m := by
      ext m; exact Finset.prod_insert ha
    rw [heq]
    exact hasExpPolyUnit_mul h1 h2

lemma hasExpPolyUnit_fin_merge {N : ℕ} {f : Fin N → ℕ → ℂ}
    (hf : ∀ k : Fin N, HasExpPolyUnit (f k)) :
    ∃ (W : Finset ℂ) (c : Fin N → ℂ → Polynomial ℂ),
      (∀ w ∈ W, 0 < ‖w‖ ∧ ‖w‖ ≤ 1) ∧
      ∀ (k : Fin N) (m : ℕ), f k m = ∑ w ∈ W, (c k w).eval (m : ℂ) * w ^ m := by
  classical
  choose Wk pk hWk hfk using hf
  let W : Finset ℂ := Finset.univ.biUnion Wk
  refine ⟨W, fun k w => if w ∈ Wk k then pk k w else 0, ?_, ?_⟩
  · intro w hw
    obtain ⟨k, _, hwk⟩ := Finset.mem_biUnion.mp hw
    exact hWk k w hwk
  · intro k m
    rw [hfk k m]
    rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem Wk (Finset.mem_univ k))]
    · refine Finset.sum_congr rfl fun w hw => by simp [hw]
    · intro w _ hw; simp [hw]

/-- Entrywise exponential-polynomial representation of `(specRad M)^(-m) * (L * M ^ m)` for an
invertible matrix `M`. -/
lemma hasExpPolyUnit_of_invertible_pow {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hdet : M.det ≠ 0) (L : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    HasExpPolyUnit (fun m : ℕ => (((specRad M : ℂ) ^ m)⁻¹) * (L * M ^ m) i j) := by
  obtain ⟨E, hsumE, _, _, _, _, hpow⟩ := exists_spectral_decomp hn M
  let Λ := M.charpoly.roots.toFinset
  let e := fun μ => M.charpoly.roots.count μ
  have hroot_ne : ∀ μ ∈ Λ, μ ≠ 0 := by
    intro μ hμ h0
    subst h0
    have hdet0 : M.det = 0 := by
      rw [det_eq_prod_roots M]
      exact Multiset.prod_eq_zero (Multiset.mem_toFinset.mp hμ)
    exact hdet hdet0
  have hρ_pos : 0 < specRad M := by
    obtain ⟨μ, hμ, hμn⟩ := exists_root_norm_eq_specRad hn M
    rw [← hμn]
    exact norm_pos_iff.mpr (hroot_ne μ (Multiset.mem_toFinset.mpr hμ))
  have hρ_ne : (specRad M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
  -- Express (L * M^m) i j = ∑ μ ∈ Λ, ∑ r < e μ, ((fallPoly r).eval m * (μ⁻¹)^r * (L * N_{μ,r}) i j) * μ^m
  have hentry : ∀ m : ℕ, (((specRad M : ℂ) ^ m)⁻¹) * (L * M ^ m) i j =
      ∑ μ ∈ Λ, ∑ r ∈ Finset.range (e μ),
        ((Polynomial.C ((μ⁻¹) ^ r * (L * (if r = 0 then E μ else ((M - μ • 1) * E μ) ^ r)) i j) *
          fallPoly r).eval (m : ℂ)) * (μ / (specRad M : ℂ)) ^ m := by
    intro m
    have hMk : M ^ m = ∑ μ ∈ Λ, E μ * M ^ m := by
      rw [← Finset.sum_mul, hsumE, Matrix.one_mul]
    rw [hMk, Finset.mul_sum, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [hpow μ hμ m, Finset.mul_sum, Matrix.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
      eval_fallPoly r m, div_pow]
    by_cases hmr : m < r
    · rw [Nat.choose_eq_zero_of_lt hmr]; simp
    · have hge : r ≤ m := Nat.le_of_not_lt hmr
      have hμ_ne : μ ≠ 0 := hroot_ne μ hμ
      have hpow_μ : (μ⁻¹) ^ r * μ ^ m = μ ^ (m - r) := by
        have h1 : μ ^ r * μ ^ (m - r) = μ ^ m := by rw [← pow_add, Nat.add_sub_of_le hge]
        rw [← h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ_ne, one_pow, one_mul]
      rw [div_eq_mul_inv]
      calc ((specRad M : ℂ) ^ m)⁻¹ * ((Nat.choose m r : ℂ) * μ ^ (m - r) *
              (L * if r = 0 then E μ else ((M - μ • 1) * E μ) ^ r) i j)
          = ((specRad M : ℂ) ^ m)⁻¹ * ((Nat.choose m r : ℂ) * ((μ⁻¹) ^ r * μ ^ m) *
              (L * if r = 0 then E μ else ((M - μ • 1) * E μ) ^ r) i j) := by rw [hpow_μ]
        _ = (μ⁻¹) ^ r * (L * if r = 0 then E μ else ((M - μ • 1) * E μ) ^ r) i j *
              (Nat.choose m r : ℂ) * (μ ^ m * ((specRad M : ℂ) ^ m)⁻¹) := by ring
  rw [show (fun m : ℕ => (((specRad M : ℂ) ^ m)⁻¹) * (L * M ^ m) i j) =
      fun m : ℕ => ∑ μ ∈ Λ, ∑ r ∈ Finset.range (e μ),
        ((Polynomial.C ((μ⁻¹) ^ r * (L * (if r = 0 then E μ else ((M - μ • 1) * E μ) ^ r)) i j) *
          fallPoly r).eval (m : ℂ)) * (μ / (specRad M : ℂ)) ^ m from funext hentry]
  refine hasExpPolyUnit_finset_sum Λ _ fun μ hμ =>
    hasExpPolyUnit_finset_sum (Finset.range (e μ)) _ fun r _ => ?_
  refine ⟨{μ / (specRad M : ℂ)}, fun _ =>
    Polynomial.C ((μ⁻¹) ^ r * (L * (if r = 0 then E μ else ((M - μ • 1) * E μ) ^ r)) i j) *
      fallPoly r, ?_, fun m => by simp⟩
  intro w hw
  rw [Finset.mem_singleton.mp hw, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  refine ⟨div_pos (norm_pos_iff.mpr (hroot_ne μ hμ)) hρ_pos,
    (div_le_one hρ_pos).mpr (norm_le_specRad M (Multiset.mem_toFinset.mp hμ))⟩

/-! ## Section 4B.3: Kronecker-conjugate matrix and its characteristic polynomial -/

/-- The Kronecker product `R ⊗ conj(R)` on `Fin m × Fin m`. -/
def kroneckerConj {m : ℕ} (R : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℂ :=
  fun p q => R p.1 q.1 * starRingEnd ℂ (R p.2 q.2)

lemma det_kroneckerConj_specRad {m : ℕ} (hm : 0 < m) (R : Matrix (Fin m) (Fin m) ℂ) :
    (Matrix.scalar (Fin m × Fin m) ((specRad R ^ 2 : ℝ) : ℂ) - kroneckerConj R).det = 0 := by
  obtain ⟨z, hz, hzn⟩ := exists_root_norm_eq_specRad hm R
  have hdet := det_scalar_sub_eq_zero_of_root R hz
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eig : R.mulVec v = z • v := by
    have hsub := sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv_eq)
    simpa [Matrix.mulVec_diagonal] using hsub.symm
  let w : Fin m × Fin m → ℂ := fun p => v p.1 * starRingEnd ℂ (v p.2)
  have hw_ne : w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    intro h0
    have h1 := congr_fun h0 (i, i)
    simp only [w, Pi.zero_apply] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact hi h
    · exact hi ((map_eq_zero (starRingEnd ℂ)).mp h)
  have hw_eig : (kroneckerConj R).mulVec w = ((specRad R ^ 2 : ℝ) : ℂ) • w := by
    ext ⟨i₁, i₂⟩
    simp only [Matrix.mulVec, dotProduct, kroneckerConj, w, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hprod : (∑ j₁ : Fin m, ∑ j₂ : Fin m, R i₁ j₁ * starRingEnd ℂ (R i₂ j₂) *
        (v j₁ * starRingEnd ℂ (v j₂))) =
        (∑ j₁ : Fin m, R i₁ j₁ * v j₁) * starRingEnd ℂ (∑ j₂ : Fin m, R i₂ j₂ * v j₂) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by rw [map_mul]; ring
    rw [hprod]
    have h1 : ∑ j₁ : Fin m, R i₁ j₁ * v j₁ = z * v i₁ := by
      have := congr_fun hv_eig i₁
      simpa [Matrix.mulVec, dotProduct] using this
    have h2 : ∑ j₂ : Fin m, R i₂ j₂ * v j₂ = z * v i₂ := by
      have := congr_fun hv_eig i₂
      simpa [Matrix.mulVec, dotProduct] using this
    rw [h1, h2, map_mul]
    have hnorm : z * starRingEnd ℂ z = ((specRad R ^ 2 : ℝ) : ℂ) := by
      rw [← hzn, Complex.mul_conj']
      push_cast; ring
    calc z * v i₁ * (starRingEnd ℂ z * starRingEnd ℂ (v i₂))
        = (z * starRingEnd ℂ z) * (v i₁ * starRingEnd ℂ (v i₂)) := by ring
      _ = ((specRad R ^ 2 : ℝ) : ℂ) * (v i₁ * starRingEnd ℂ (v i₂)) := by rw [hnorm]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.scalar_apply, hw_eig]
  ext p; simp

lemma charpoly_coeff_hasExpPolyUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℕ → Matrix ι ι ℂ)
    (hT : ∀ i j : ι, HasExpPolyUnit (fun m => T m i j)) (k : ℕ) :
    HasExpPolyUnit (fun m => (T m).charpoly.coeff k) := by
  have heq : ∀ m : ℕ, (T m).charpoly.coeff k =
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ i : ι, (Matrix.charmatrix (T m)) (σ i) i).coeff k := by
    intro m
    rw [Matrix.charpoly, Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Polynomial.coeff_smul, zsmul_eq_mul]
  rw [show (fun m => (T m).charpoly.coeff k) =
      fun m => ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (∏ i : ι, (Matrix.charmatrix (T m)) (σ i) i).coeff k from funext heq]
  refine hasExpPolyUnit_finset_sum Finset.univ _ fun σ _ =>
    hasExpPolyUnit_mul (hasExpPolyUnit_const _) ?_
  suffices ∀ (s : Finset ι) (r : ℕ),
      HasExpPolyUnit (fun m => (∏ i ∈ s, (Matrix.charmatrix (T m)) (σ i) i).coeff r) from
    this Finset.univ k
  intro s
  induction s using Finset.induction_on with
  | empty => intro r; simpa using hasExpPolyUnit_const ((1 : Polynomial ℂ).coeff r)
  | @insert a s' ha ih =>
    intro r
    have hprod : (fun m => (∏ i ∈ insert a s', (Matrix.charmatrix (T m)) (σ i) i).coeff r) =
        fun m => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
          ((Matrix.charmatrix (T m)) (σ a) a).coeff p.1 *
          (∏ i ∈ s', (Matrix.charmatrix (T m)) (σ i) i).coeff p.2 := by
      ext m; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [hprod]
    refine hasExpPolyUnit_finset_sum _ _ fun p _ => hasExpPolyUnit_mul ?_ (ih p.2)
    have hcm : (fun m => ((Matrix.charmatrix (T m)) (σ a) a).coeff p.1) =
        fun m => (if σ a = a then (Polynomial.X : Polynomial ℂ).coeff p.1 else 0) -
          (if p.1 = 0 then T m (σ a) a else 0) := by
      ext m
      simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Polynomial.coeff_sub]
      split_ifs with h1 h2 h3
      · simp [h2]
      · simp [Polynomial.coeff_C, h2]
      · simp [h3]
      · simp [Polynomial.coeff_C, h3]
    rw [hcm]
    refine hasExpPolyUnit_sub (hasExpPolyUnit_const _) ?_
    by_cases hp : p.1 = 0
    · simp only [hp, ↓reduceIte]; exact hT (σ a) a
    · simp only [hp, ↓reduceIte]; exact hasExpPolyUnit_const 0

lemma eval_charpoly_eq_det_scalar_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x : ℂ) :
    M.charpoly.eval x = (Matrix.scalar ι x - M).det := by
  have heval : M.charpoly.eval x = (Polynomial.evalRingHom x) M.charpoly := rfl
  rw [heval, Matrix.charpoly, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.charmatrix, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
    Polynomial.eval_C]
  split_ifs <;> simp

lemma charpoly_eval_monic_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (x : ℂ) :
    M.charpoly.eval x = x ^ (Fintype.card ι) +
      ∑ k : Fin (Fintype.card ι), M.charpoly.coeff (k : ℕ) * x ^ (k : ℕ) := by
  have hdeg : M.charpoly.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  rw [Polynomial.eval_eq_sum_range' (by omega : M.charpoly.natDegree < Fintype.card ι + 1) x,
    Finset.sum_range_succ, add_comm]
  have hlead : M.charpoly.coeff (Fintype.card ι) = 1 := by
    rw [← hdeg]; exact M.charpoly_monic.leadingCoeff
  rw [hlead, one_mul, Fin.sum_univ_eq_sum_range (fun k => M.charpoly.coeff k * x ^ k)]

/-! ## Section 4B.4: Abstract binomial-exponential-polynomial rigidity -/

/-- If `HasSum T H` over a type `I` and the fibers of `base : I → ℂ` are finite with sum `0`,
then `H = 0`. -/
lemma eq_zero_of_hasSum_finite_fibers {I : Type*} [DecidableEq I] {T : I → ℂ} {H : ℂ}
    (hsum : HasSum T H) (base : I → ℂ)
    (hfib : ∀ ζ : ℂ, ∃ F : Finset I, (∀ x : I, base x = ζ ↔ x ∈ F) ∧ ∑ x ∈ F, T x = 0) :
    H = 0 := by
  classical
  choose F hF_mem hF_sum using hfib
  have hdist : ∀ ε : ℝ, 0 < ε → dist (0 : ℂ) H < ε := by
    intro ε hε
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum ε hε)
    let S₁ : Finset I := (S₀.image base).biUnion F
    have hsub : S₀ ⊆ S₁ := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨base x, Finset.mem_image_of_mem base hx, (hF_mem (base x) x).mp rfl⟩
    have hS1_sum : ∑ x ∈ S₁, T x = 0 := by
      rw [Finset.sum_biUnion]
      · exact Finset.sum_eq_zero fun ζ _ => hF_sum ζ
      · intro ζ₁ _ ζ₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact hne (((hF_mem ζ₁ x).mpr hx1).symm.trans ((hF_mem ζ₂ x).mpr hx2))
    have hlt := hS₀ S₁ hsub
    rwa [hS1_sum] at hlt
  by_contra hne
  have hpos : 0 < dist (0 : ℂ) H := dist_pos.mpr (Ne.symm hne)
  linarith [hdist (dist (0 : ℂ) H) hpos]

lemma tendsto_poly_mul_pow_zero (p : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun m : ℕ => p.eval (m : ℂ) * z ^ m) atTop (nhds 0) := by
  have heq : ∀ m : ℕ, p.eval (m : ℂ) * z ^ m =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * ((m : ℂ) ^ j * z ^ m) := by
    intro m
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [heq]
  have h0 : (0 : ℂ) = ∑ _j ∈ Finset.range (p.natDegree + 1), (0 : ℂ) := by simp
  rw [h0]
  refine tendsto_finsetSum _ fun j _ => ?_
  have hterm : Tendsto (fun m : ℕ => (m : ℂ) ^ j * z ^ m) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ j * ‖z‖ ^ m) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one j
        (by rwa [abs_of_nonneg (norm_nonneg z)])
    refine h1.congr fun m => by simp [norm_pow]
  simpa using hterm.const_mul (p.coeff j)

private abbrev bpJ (N : ℕ) (W' Z : Finset ℂ) (n : ℕ) : Type :=
  Fin (N + 1) × {w : ℂ // w ∈ W'} × (Fin n → {z : ℂ // z ∈ Z})

private noncomputable def bpPoly {N : ℕ} {W' Z : Finset ℂ} (c α : ℝ)
    (cExt : Fin (N + 1) → ℂ → Polynomial ℂ) (q : ℂ → Polynomial ℂ)
    (n : ℕ) (x : bpJ N W' Z n) : Polynomial ℂ :=
  Polynomial.C (((c : ℂ) ^ (x.1 : ℕ)) * binomCoeff (-(((x.1 : ℕ) : ℂ) * (α : ℂ))) n) *
    cExt x.1 x.2.1.1 * ∏ i : Fin n, q (x.2.2 i).1

private def bpBase {N : ℕ} {W' Z : Finset ℂ} (n : ℕ) (x : bpJ N W' Z n) : ℂ :=
  x.2.1.1 * ∏ i : Fin n, (x.2.2 i).1

private lemma bp_head_expand {N : ℕ} {W' Z : Finset ℂ} (c α : ℝ)
    (cExt : Fin (N + 1) → ℂ → Polynomial ℂ) (q : ℂ → Polynomial ℂ) (m n : ℕ) :
    ∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) *
      ((c : ℂ) ^ (k : ℕ) * (binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n *
        (∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m) ^ n)) =
    ∑ x : bpJ N W' Z n, (bpPoly c α cExt q n x).eval (m : ℂ) * (bpBase n x) ^ m := by
  have hEpow : (∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m) ^ n =
      ∑ f : Fin n → {z : ℂ // z ∈ Z},
        (∏ i : Fin n, (q (f i).1).eval (m : ℂ)) * (∏ i : Fin n, (f i).1) ^ m := by
    have hsum_sub : ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m =
        ∑ z : {z : ℂ // z ∈ Z}, (q z.1).eval (m : ℂ) * z.1 ^ m :=
      (Finset.sum_attach Z (fun z => (q z).eval (m : ℂ) * z ^ m)).symm
    rw [hsum_sub, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
  have hW_sub : ∀ k : Fin (N + 1),
      ∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m =
      ∑ w : {w : ℂ // w ∈ W'}, (cExt k w.1).eval (m : ℂ) * w.1 ^ m := fun k =>
    (Finset.sum_attach W' (fun w => (cExt k w).eval (m : ℂ) * w ^ m)).symm
  simp_rw [hW_sub, hEpow]
  calc ∑ k : Fin (N + 1), (∑ w : {w : ℂ // w ∈ W'}, (cExt k w.1).eval (m : ℂ) * w.1 ^ m) *
          ((c : ℂ) ^ (k : ℕ) * (binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n *
            ∑ f : Fin n → {z : ℂ // z ∈ Z},
              (∏ i : Fin n, (q (f i).1).eval (m : ℂ)) * (∏ i : Fin n, (f i).1) ^ m))
      = ∑ k : Fin (N + 1), ∑ w : {w : ℂ // w ∈ W'}, ∑ f : Fin n → {z : ℂ // z ∈ Z},
          ((bpPoly c α cExt q n (k, w, f)).eval (m : ℂ) * (bpBase n (k, w, f)) ^ m) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        simp only [bpPoly, bpBase, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
          mul_pow]
        ring
    _ = ∑ x : bpJ N W' Z n, (bpPoly c α cExt q n x).eval (m : ℂ) * (bpBase n x) ^ m := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ =>
          (Fintype.sum_prod_type (fun y : {w : ℂ // w ∈ W'} × (Fin n → {z : ℂ // z ∈ Z}) =>
            (bpPoly c α cExt q n (k, y)).eval (m : ℂ) * (bpBase n (k, y)) ^ m)).symm

private lemma bp_tail_lim {N : ℕ} {W' : Finset ℂ} (hW' : ∀ w ∈ W', 0 < ‖w‖ ∧ ‖w‖ ≤ 1)
    (cExt : Fin (N + 1) → ℂ → Polynomial ℂ) {c α C_E r₁ R : ℝ}
    (hc : 0 < c) (hCE_pos : 0 < C_E) (hr1_pos : 0 < r₁) (hR_pos : 0 < R)
    (Efun : ℕ → ℂ) (hCE_le : ∀ m : ℕ, ‖Efun m‖ ≤ C_E * r₁ ^ m)
    {n_max m₀ : ℕ} (hr1_nmax : r₁ ^ n_max < R)
    (hE_half_all : ∀ m ≥ m₀, ‖Efun m‖ ≤ 1 / 2) :
    Tendsto (fun m : ℕ =>
      (∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) * ((c : ℂ) ^ (k : ℕ)) *
        ∑' j : ℕ, binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) (n_max + j) * Efun m ^ (n_max + j)) /
      ((R : ℂ) ^ m)) atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hterm_lim : ∀ k : Fin (N + 1), Tendsto (fun m : ℕ =>
      ‖(∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) * ((c : ℂ) ^ (k : ℕ)) *
        (∑' j : ℕ, binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) (n_max + j) *
          Efun m ^ (n_max + j))‖ / R ^ m) atTop (nhds 0) := by
    intro k
    let τ : ℂ := -(((k : ℕ) : ℂ) * (α : ℂ))
    have hsum_half : Summable (fun n : ℕ => ‖binomCoeff τ n‖ * ((1 / 2 : ℝ) ^ n)) :=
      summable_norm_binomCoeff_mul_pow τ (by norm_num) (by norm_num)
    set S_half : ℝ := ∑' n : ℕ, ‖binomCoeff τ n‖ * ((1 / 2 : ℝ) ^ n)
    have hS_half_nn : 0 ≤ S_half := tsum_nonneg fun n => by positivity
    have htail_bd : ∀ m ≥ m₀,
        ‖∑' j : ℕ, binomCoeff τ (n_max + j) * Efun m ^ (n_max + j)‖ ≤
        ((2 * C_E) ^ n_max * S_half) * (r₁ ^ n_max) ^ m := by
      intro m hm
      have hE_half : ‖Efun m‖ ≤ 1 / 2 := hE_half_all m hm
      have hE_lt1 : ‖Efun m‖ < 1 := by linarith
      have hsum_tail : Summable (fun j : ℕ => ‖binomCoeff τ (n_max + j) * Efun m ^ (n_max + j)‖) := by
        have h1 := summable_norm_binomCoeff_mul_pow τ (norm_nonneg (Efun m)) hE_lt1
        have h2 := (summable_nat_add_iff n_max).mpr h1
        exact h2.congr fun j => by rw [add_comm, norm_mul, norm_pow]
      have hbound_j : ∀ j : ℕ,
          ‖binomCoeff τ (n_max + j) * Efun m ^ (n_max + j)‖ ≤
          (2 * ‖Efun m‖) ^ n_max * (‖binomCoeff τ (n_max + j)‖ * (1 / 2 : ℝ) ^ (n_max + j)) := by
        intro j
        rw [norm_mul, norm_pow, pow_add, pow_add]
        have hpow_j : ‖Efun m‖ ^ j ≤ (1 / 2 : ℝ) ^ j :=
          pow_le_pow_left₀ (norm_nonneg _) hE_half j
        have h2half : (2 * ‖Efun m‖) ^ n_max * (1 / 2 : ℝ) ^ n_max = ‖Efun m‖ ^ n_max := by
          rw [← mul_pow]; ring_nf
        calc ‖binomCoeff τ (n_max + j)‖ * (‖Efun m‖ ^ n_max * ‖Efun m‖ ^ j)
            ≤ ‖binomCoeff τ (n_max + j)‖ * (‖Efun m‖ ^ n_max * (1 / 2 : ℝ) ^ j) := by gcongr
          _ = ‖binomCoeff τ (n_max + j)‖ * (((2 * ‖Efun m‖) ^ n_max * (1 / 2 : ℝ) ^ n_max) *
                (1 / 2 : ℝ) ^ j) := by rw [h2half]
          _ = (2 * ‖Efun m‖) ^ n_max *
                (‖binomCoeff τ (n_max + j)‖ * ((1 / 2 : ℝ) ^ n_max * (1 / 2 : ℝ) ^ j)) := by ring
      have hsum_shift : Summable (fun j : ℕ =>
          ‖binomCoeff τ (n_max + j)‖ * (1 / 2 : ℝ) ^ (n_max + j)) :=
        ((summable_nat_add_iff n_max).mpr hsum_half).congr fun j => by rw [add_comm]
      have hshift_le : ∑' j : ℕ, ‖binomCoeff τ (n_max + j)‖ * (1 / 2 : ℝ) ^ (n_max + j) ≤ S_half := by
        have hsp := hsum_half.sum_add_tsum_nat_add n_max
        have htsum_eq : (∑' j : ℕ, ‖binomCoeff τ (n_max + j)‖ * (1 / 2 : ℝ) ^ (n_max + j)) =
            ∑' j : ℕ, ‖binomCoeff τ (j + n_max)‖ * (1 / 2 : ℝ) ^ (j + n_max) :=
          tsum_congr fun j => by rw [add_comm]
        have hnn : 0 ≤ ∑ n ∈ Finset.range n_max, ‖binomCoeff τ n‖ * (1 / 2 : ℝ) ^ n :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      calc ‖∑' j : ℕ, binomCoeff τ (n_max + j) * Efun m ^ (n_max + j)‖
          ≤ ∑' j : ℕ, ‖binomCoeff τ (n_max + j) * Efun m ^ (n_max + j)‖ :=
            norm_tsum_le_tsum_norm hsum_tail
        _ ≤ ∑' j : ℕ, (2 * ‖Efun m‖) ^ n_max *
              (‖binomCoeff τ (n_max + j)‖ * (1 / 2 : ℝ) ^ (n_max + j)) :=
            hsum_tail.tsum_le_tsum hbound_j (hsum_shift.mul_left _)
        _ = (2 * ‖Efun m‖) ^ n_max *
              ∑' j : ℕ, ‖binomCoeff τ (n_max + j)‖ * (1 / 2 : ℝ) ^ (n_max + j) := tsum_mul_left
        _ ≤ (2 * (C_E * r₁ ^ m)) ^ n_max * S_half := by
            refine mul_le_mul ?_ hshift_le (tsum_nonneg fun _ => by positivity) (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by linarith [hCE_le m]) n_max
        _ = ((2 * C_E) ^ n_max * S_half) * (r₁ ^ n_max) ^ m := by
            rw [show 2 * (C_E * r₁ ^ m) = (2 * C_E) * r₁ ^ m by ring, mul_pow,
              ← pow_mul, ← pow_mul, mul_comm m n_max]
            ring
    have hratio_lt : r₁ ^ n_max / R < 1 := (div_lt_one hR_pos).mpr hr1_nmax
    have hpoly_lim : Tendsto (fun m : ℕ =>
        (∑ w ∈ W', ‖(cExt k w).eval (m : ℂ)‖) * (r₁ ^ n_max / R) ^ m) atTop (nhds 0) := by
      have heq : ∀ m : ℕ, (∑ w ∈ W', ‖(cExt k w).eval (m : ℂ)‖) * (r₁ ^ n_max / R) ^ m =
          ∑ w ∈ W', ‖(cExt k w).eval (m : ℂ) * (((r₁ ^ n_max / R : ℝ) : ℂ)) ^ m‖ := by
        intro m
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      simp_rw [heq]
      have h0 : (0 : ℝ) = ∑ _w ∈ W', (0 : ℝ) := (Finset.sum_const_zero).symm
      rw [h0]
      refine tendsto_finsetSum _ fun w _ => ?_
      have h1 := tendsto_poly_mul_pow_zero (cExt k w) (z := ((r₁ ^ n_max / R : ℝ) : ℂ))
        (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hratio_lt)
      have h2 := h1.norm
      rw [norm_zero] at h2
      exact h2
    have hmul_lim : Tendsto (fun m : ℕ =>
        (c ^ (k : ℕ) * ((2 * C_E) ^ n_max * S_half)) *
        ((∑ w ∈ W', ‖(cExt k w).eval (m : ℂ)‖) * (r₁ ^ n_max / R) ^ m)) atTop (nhds 0) := by
      rw [← mul_zero (c ^ (k : ℕ) * ((2 * C_E) ^ n_max * S_half))]
      exact hpoly_lim.const_mul _
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hmul_lim
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have hW_le : ‖∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m‖ ≤
        ∑ w ∈ W', ‖(cExt k w).eval (m : ℂ)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
      rw [norm_mul, norm_pow]
      have hle1 : ‖w‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg w) (hW' w hw).2
      exact (mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)).trans_eq (mul_one _)
    have hc_norm : ‖(c : ℂ) ^ (k : ℕ)‖ = c ^ (k : ℕ) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [norm_mul, norm_mul, hc_norm]
    calc ‖∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m‖ * c ^ (k : ℕ) *
            ‖∑' j : ℕ, binomCoeff τ (n_max + j) * Efun m ^ (n_max + j)‖ / R ^ m
        ≤ (∑ w ∈ W', ‖(cExt k w).eval (m : ℂ)‖) * c ^ (k : ℕ) *
            (((2 * C_E) ^ n_max * S_half) * (r₁ ^ n_max) ^ m) / R ^ m := by
          gcongr
          exact htail_bd m hm
      _ = (c ^ (k : ℕ) * ((2 * C_E) ^ n_max * S_half)) *
            ((∑ w ∈ W', ‖(cExt k w).eval (m : ℂ)‖) * (r₁ ^ n_max / R) ^ m) := by
          rw [div_pow]; ring
  have hsum_lim : Tendsto (fun m : ℕ =>
      ∑ k : Fin (N + 1), ‖(∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) * ((c : ℂ) ^ (k : ℕ)) *
        (∑' j : ℕ, binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) (n_max + j) *
          Efun m ^ (n_max + j))‖ / R ^ m) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _k : Fin (N + 1), (0 : ℝ) := (Finset.sum_const_zero).symm
    rw [h0]; exact tendsto_finsetSum _ fun k _ => hterm_lim k
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsum_lim
  filter_upwards with m
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hR_pos.le m)

private lemma bp_step1_vanish {N : ℕ} {W' Z : Finset ℂ}
    (hW' : ∀ w ∈ W', 0 < ‖w‖ ∧ ‖w‖ ≤ 1)
    (hZne : Z.Nonempty) (hZ : ∀ z ∈ Z, 0 < ‖z‖ ∧ ‖z‖ < 1)
    (cExt : Fin (N + 1) → ℂ → Polynomial ℂ) (q : ℂ → Polynomial ℂ)
    {c α : ℝ} (hc : 0 < c)
    (fib : ℂ → Finset (Σ n : ℕ, bpJ N W' Z n))
    (hfib_iff : ∀ (ζ : ℂ) (y : Σ n : ℕ, bpJ N W' Z n), bpBase y.1 y.2 = ζ ↔ y ∈ fib ζ)
    (hrel_ext : ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let E := ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m
      ‖E‖ ≤ 1 / 2 ∧
      let μ := (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + E))
      ∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) * μ ^ (k : ℕ) = 0) :
    ∀ ζ : ℂ, ∑ y ∈ fib ζ, bpPoly c α cExt q y.1 y.2 = 0 := by
  classical
  let Efun : ℕ → ℂ := fun m => ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m
  let P_comb : ℂ → Polynomial ℂ := fun ζ => ∑ y ∈ fib ζ, bpPoly c α cExt q y.1 y.2
  have hbase_ne : ∀ (n : ℕ) (x : bpJ N W' Z n), bpBase n x ≠ 0 := by
    intro n x
    refine mul_ne_zero (norm_pos_iff.mp (hW' x.2.1.1 x.2.1.2).1) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => norm_pos_iff.mp (hZ (x.2.2 i).1 (x.2.2 i).2).1
  set r_max : ℝ := Z.sup' hZne (fun z => ‖z‖)
  have hr_max_pos : 0 < r_max := by
    obtain ⟨z₀, hz₀⟩ := hZne
    exact lt_of_lt_of_le (hZ z₀ hz₀).1 (Finset.le_sup' (fun z => ‖z‖) hz₀)
  have hr_max_lt1 : r_max < 1 := by
    obtain ⟨z₀, hz₀, heq⟩ := Finset.exists_mem_eq_sup' hZne (fun z => ‖z‖)
    rw [show r_max = ‖z₀‖ from heq]; exact (hZ z₀ hz₀).2
  have hbase_norm_le : ∀ (n : ℕ) (x : bpJ N W' Z n), ‖bpBase n x‖ ≤ r_max ^ n := by
    intro n x
    simp only [bpBase, norm_mul, norm_prod]
    calc ‖x.2.1.1‖ * ∏ i : Fin n, ‖(x.2.2 i).1‖
        ≤ 1 * ∏ _i : Fin n, r_max := by
          refine mul_le_mul (hW' x.2.1.1 x.2.1.2).2 ?_
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            fun i _ => Finset.le_sup' (fun z => ‖z‖) (x.2.2 i).2
      _ = r_max ^ n := by simp
  by_contra hnot
  push Not at hnot
  obtain ⟨ζ₀, hζ₀_ne⟩ := hnot
  have hζ₀_nz : ζ₀ ≠ 0 := by
    intro h0; subst h0
    apply hζ₀_ne
    refine Finset.sum_eq_zero fun y hy => ?_
    exact absurd ((hfib_iff 0 y).mpr hy) (hbase_ne y.1 y.2)
  set δ : ℝ := ‖ζ₀‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr hζ₀_nz
  set r₁ : ℝ := (r_max + 1) / 2
  have hr1_gt : r_max < r₁ := by dsimp [r₁]; linarith
  have hr1_lt1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hr1_pos : 0 < r₁ := lt_trans hr_max_pos hr1_gt
  have hE_bound : ∃ C_E : ℝ, 0 < C_E ∧ ∀ m : ℕ, ‖Efun m‖ ≤ C_E * r₁ ^ m := by
    have hlim : Tendsto (fun m : ℕ => Efun m / ((r₁ : ℂ) ^ m)) atTop (nhds 0) := by
      have heq : ∀ m : ℕ, Efun m / ((r₁ : ℂ) ^ m) =
          ∑ z ∈ Z, (q z).eval (m : ℂ) * (z / (r₁ : ℂ)) ^ m := by
        intro m; simp only [Efun, Finset.sum_div, div_pow, mul_div_assoc]
      simp_rw [heq]
      have h0 : (0 : ℂ) = ∑ _z ∈ Z, (0 : ℂ) := (Finset.sum_const_zero).symm
      rw [h0]
      refine tendsto_finsetSum _ fun z hz => ?_
      apply tendsto_poly_mul_pow_zero
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le, div_lt_one hr1_pos]
      exact (Finset.le_sup' (fun w => ‖w‖) hz).trans_lt hr1_gt
    have hbdd := Metric.isBounded_range_of_tendsto _ hlim
    obtain ⟨B, hB⟩ := hbdd.subset_closedBall 0
    have hB0 : 0 ≤ B := by
      have := hB ⟨0, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right] at this
      exact (norm_nonneg _).trans this
    refine ⟨B + 1, by linarith, fun m => ?_⟩
    have hm := hB ⟨m, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr1_pos.le] at hm
    have hle := (div_le_iff₀ (pow_pos hr1_pos m)).mp hm
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr1_pos.le m))
  obtain ⟨C_E, hCE_pos, hCE_le⟩ := hE_bound
  have hex_nmax : ∃ n_max : ℕ, r₁ ^ n_max < δ := by
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr1_pos.le hr1_lt1
    obtain ⟨n_max, hn⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ_pos
    have hlt := hn n_max le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr1_pos.le n_max)] at hlt
    exact ⟨n_max, hlt⟩
  obtain ⟨n_max, hr1_nmax⟩ := hex_nmax
  have hbase_ge_lt : ∀ n ≥ n_max, ∀ x : bpJ N W' Z n, ‖bpBase n x‖ < δ := by
    intro n hn x
    calc ‖bpBase n x‖ ≤ r_max ^ n := hbase_norm_le n x
      _ ≤ r₁ ^ n := pow_le_pow_left₀ hr_max_pos.le hr1_gt.le n
      _ ≤ r₁ ^ n_max := pow_le_pow_of_le_one hr1_pos.le hr1_lt1.le hn
      _ < δ := hr1_nmax
  let allBelow : Finset (Σ n : ℕ, bpJ N W' Z n) :=
    (Finset.range n_max).sigma (fun n => (Finset.univ : Finset (bpJ N W' Z n)))
  let D_fin : Finset ℂ := allBelow.image (fun y => bpBase y.1 y.2)
  have hfib_sub : ∀ ζ : ℂ, δ ≤ ‖ζ‖ → fib ζ ⊆ allBelow := by
    intro ζ hζ y hy
    have heq : bpBase y.1 y.2 = ζ := (hfib_iff ζ y).mpr hy
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
    by_contra hge
    have hlt := hbase_ge_lt y.1 (Nat.le_of_not_lt hge) y.2
    rw [heq] at hlt
    linarith
  have hζ0_in : ζ₀ ∈ D_fin := by
    have hfib_ne : (fib ζ₀).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      exact hζ₀_ne (by simp [h0])
    obtain ⟨y, hy⟩ := hfib_ne
    exact Finset.mem_image.mpr ⟨y, hfib_sub ζ₀ le_rfl hy, (hfib_iff ζ₀ y).mpr hy⟩
  let D_nz : Finset ℂ := D_fin.filter (fun ζ => δ ≤ ‖ζ‖ ∧ P_comb ζ ≠ 0)
  have hDnz_ne : D_nz.Nonempty := ⟨ζ₀, Finset.mem_filter.mpr ⟨hζ0_in, le_rfl, hζ₀_ne⟩⟩
  set R : ℝ := D_nz.sup' hDnz_ne (fun ζ => ‖ζ‖)
  have hR_ge_δ : δ ≤ R := by
    have hmem : ζ₀ ∈ D_nz := Finset.mem_filter.mpr ⟨hζ0_in, le_rfl, hζ₀_ne⟩
    exact Finset.le_sup' (fun ζ => ‖ζ‖) hmem
  have hR_pos : 0 < R := lt_of_lt_of_le hδ_pos hR_ge_δ
  have hP_gt_zero : ∀ ζ ∈ D_fin, R < ‖ζ‖ → P_comb ζ = 0 := by
    intro ζ hζ hgt
    by_contra hne
    have hm : ζ ∈ D_nz := Finset.mem_filter.mpr ⟨hζ, by linarith, hne⟩
    have hle := Finset.le_sup' (fun w => ‖w‖) hm
    linarith
  let F_top : Finset ℂ := D_nz.filter (fun ζ => ‖ζ‖ = R)
  have hFtop_ne : F_top.Nonempty := by
    obtain ⟨ζ, hζ, hζR⟩ := Finset.exists_mem_eq_sup' hDnz_ne (fun ζ => ‖ζ‖)
    exact ⟨ζ, Finset.mem_filter.mpr ⟨hζ, hζR.symm⟩⟩
  obtain ⟨m₀, hm₀⟩ := hrel_ext
  have hsplit_eq : ∀ m ≥ m₀,
      (∑ ζ ∈ D_fin, (∑ y ∈ allBelow.filter (fun y => bpBase y.1 y.2 = ζ),
          (bpPoly c α cExt q y.1 y.2).eval (m : ℂ)) * ζ ^ m) +
      (∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) * ((c : ℂ) ^ (k : ℕ)) *
        ∑' j : ℕ, binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) (n_max + j) * Efun m ^ (n_max + j)) = 0 := by
    intro m hm
    have ⟨hE_half, hpoly_m⟩ := hm₀ m hm
    dsimp only at hE_half hpoly_m
    have hE_lt1 : ‖Efun m‖ < 1 := by linarith
    have hbinom_k : ∀ k : Fin (N + 1),
        ((c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + Efun m))) ^ (k : ℕ) =
        (c : ℂ) ^ (k : ℕ) *
          ((∑ n ∈ Finset.range n_max, binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n * Efun m ^ n) +
           ∑' j : ℕ, binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) (n_max + j) * Efun m ^ (n_max + j)) := by
      intro k
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp_eq : ((k : ℕ) : ℂ) * (-(α : ℂ) * Complex.log (1 + Efun m)) =
          (-(((k : ℕ) : ℂ) * (α : ℂ))) * Complex.log (1 + Efun m) := by ring
      rw [hexp_eq, ← tsum_binomCoeff_mul_pow_eq _ _ hE_lt1]
      congr 1
      exact ((summable_binomCoeff_mul_pow _ _ hE_lt1).sum_add_tsum_nat_add n_max).symm.trans (by
        congr 1; exact tsum_congr fun j => by rw [Nat.add_comm j n_max])
    change ∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) *
      ((c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + Efun m))) ^ (k : ℕ) = 0 at hpoly_m
    simp_rw [hbinom_k, mul_add, Finset.sum_add_distrib] at hpoly_m
    rw [← hpoly_m]
    congr 1
    · have hhead : ∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) *
          ((c : ℂ) ^ (k : ℕ) * ∑ n ∈ Finset.range n_max,
            binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n * Efun m ^ n) =
          ∑ y ∈ allBelow, (bpPoly c α cExt q y.1 y.2).eval (m : ℂ) * (bpBase y.1 y.2) ^ m := by
        calc ∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) *
              ((c : ℂ) ^ (k : ℕ) * ∑ n ∈ Finset.range n_max,
                binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n * Efun m ^ n)
            = ∑ n ∈ Finset.range n_max, ∑ k : Fin (N + 1),
                (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) *
                ((c : ℂ) ^ (k : ℕ) * (binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n * Efun m ^ n)) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          _ = ∑ n ∈ Finset.range n_max, ∑ x : bpJ N W' Z n,
                (bpPoly c α cExt q n x).eval (m : ℂ) * (bpBase n x) ^ m :=
              Finset.sum_congr rfl fun n _ => bp_head_expand c α cExt q m n
          _ = ∑ y ∈ allBelow, (bpPoly c α cExt q y.1 y.2).eval (m : ℂ) * (bpBase y.1 y.2) ^ m := by
              rw [Finset.sum_sigma]
      rw [hhead]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Σ n : ℕ, bpJ N W' Z n => bpBase y.1 y.2)
        (t := D_fin) (fun y hy => Finset.mem_image_of_mem _ hy)]
      refine Finset.sum_congr rfl fun ζ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [(Finset.mem_filter.mp hy).2]
    · refine Finset.sum_congr rfl fun k _ => by ring
  have hfilt_eq_fib : ∀ ζ ∈ D_fin, δ ≤ ‖ζ‖ →
      allBelow.filter (fun y => bpBase y.1 y.2 = ζ) = fib ζ := by
    intro ζ _ hζ
    ext y
    simp only [Finset.mem_filter, ← hfib_iff ζ y, and_iff_right_iff_imp]
    intro hy; exact hfib_sub ζ hζ ((hfib_iff ζ y).mp hy)
  have htail_lim := bp_tail_lim (α := α) hW' cExt hc hCE_pos hr1_pos hR_pos Efun hCE_le
    (hr1_nmax.trans_le hR_ge_δ) (fun m hm => (hm₀ m hm).1)
  have hhead_lim : Tendsto (fun m : ℕ =>
      (∑ ζ ∈ D_fin, (∑ y ∈ allBelow.filter (fun y => bpBase y.1 y.2 = ζ),
          (bpPoly c α cExt q y.1 y.2).eval (m : ℂ)) * ζ ^ m) / ((R : ℂ) ^ m)) atTop (nhds 0) := by
    have hneg := htail_lim.neg
    simp only [neg_zero] at hneg
    refine hneg.congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with m hm
    have h0 := hsplit_eq m hm
    have heq : (∑ ζ ∈ D_fin, (∑ y ∈ allBelow.filter (fun y => bpBase y.1 y.2 = ζ),
          (bpPoly c α cExt q y.1 y.2).eval (m : ℂ)) * ζ ^ m) =
        -(∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) * ((c : ℂ) ^ (k : ℕ)) *
          ∑' j : ℕ, binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) (n_max + j) * Efun m ^ (n_max + j)) :=
      eq_neg_of_add_eq_zero_left h0
    rw [heq, neg_div]
  have hlower_lim : Tendsto (fun m : ℕ =>
      ∑ ζ ∈ D_fin.filter (fun ζ => ‖ζ‖ < R),
        (∑ y ∈ allBelow.filter (fun y => bpBase y.1 y.2 = ζ), (bpPoly c α cExt q y.1 y.2)).eval (m : ℂ) *
          (ζ / (R : ℂ)) ^ m) atTop (nhds 0) := by
    have h0 : (0 : ℂ) = ∑ _ζ ∈ D_fin.filter (fun ζ => ‖ζ‖ < R), (0 : ℂ) := (Finset.sum_const_zero).symm
    rw [h0]
    refine tendsto_finsetSum _ fun ζ hζ => ?_
    apply tendsto_poly_mul_pow_zero
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, div_lt_one hR_pos]
    exact (Finset.mem_filter.mp hζ).2
  have htop_lim : Tendsto (fun m : ℕ =>
      ∑ ζ ∈ F_top, (P_comb ζ).eval (m : ℂ) * (ζ / (R : ℂ)) ^ m) atTop (nhds 0) := by
    have hsub := hhead_lim.sub hlower_lim
    simp only [sub_zero] at hsub
    refine hsub.congr fun m => ?_
    rw [Finset.sum_div]
    have hpart : ∑ ζ ∈ D_fin,
        (∑ y ∈ allBelow.filter (fun y => bpBase y.1 y.2 = ζ), (bpPoly c α cExt q y.1 y.2).eval (m : ℂ)) *
          ζ ^ m / ((R : ℂ) ^ m) =
        (∑ ζ ∈ D_fin.filter (fun ζ => ‖ζ‖ = R),
          (P_comb ζ).eval (m : ℂ) * (ζ / (R : ℂ)) ^ m) +
        (∑ ζ ∈ D_fin.filter (fun ζ => ‖ζ‖ < R),
          (∑ y ∈ allBelow.filter (fun y => bpBase y.1 y.2 = ζ), (bpPoly c α cExt q y.1 y.2)).eval (m : ℂ) *
            (ζ / (R : ℂ)) ^ m) := by
      rw [← Finset.sum_filter_add_sum_filter_not D_fin (fun ζ => ‖ζ‖ < R), add_comm]
      congr 1
      · rw [← Finset.sum_filter_add_sum_filter_not (D_fin.filter (fun ζ => ¬ ‖ζ‖ < R))
            (fun ζ => ‖ζ‖ = R)]
        have hgt0 : ∑ ζ ∈ (D_fin.filter (fun ζ => ¬ ‖ζ‖ < R)).filter (fun ζ => ¬ ‖ζ‖ = R),
            (∑ y ∈ allBelow.filter (fun y => bpBase y.1 y.2 = ζ), (bpPoly c α cExt q y.1 y.2).eval (m : ℂ)) *
              ζ ^ m / ((R : ℂ) ^ m) = 0 := by
          refine Finset.sum_eq_zero fun ζ hζ => ?_
          have h1 := Finset.mem_filter.mp hζ
          have h2 := Finset.mem_filter.mp h1.1
          have hgt : R < ‖ζ‖ := lt_of_le_of_ne (le_of_not_gt h2.2) (Ne.symm h1.2)
          rw [hfilt_eq_fib ζ h2.1 (by linarith), ← Polynomial.eval_finsetSum,
            show ∑ y ∈ fib ζ, bpPoly c α cExt q y.1 y.2 = P_comb ζ from rfl,
            hP_gt_zero ζ h2.1 hgt, Polynomial.eval_zero, zero_mul, zero_div]
        rw [hgt0, add_zero]
        have hfeq : (D_fin.filter (fun ζ => ¬ ‖ζ‖ < R)).filter (fun ζ => ‖ζ‖ = R) =
            D_fin.filter (fun ζ => ‖ζ‖ = R) := by
          ext ζ; simp only [Finset.mem_filter]; constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
        rw [hfeq]
        refine Finset.sum_congr rfl fun ζ hζ => ?_
        have h1 := Finset.mem_filter.mp hζ
        rw [hfilt_eq_fib ζ h1.1 (by linarith), ← Polynomial.eval_finsetSum,
          mul_div_assoc, div_pow]
      · refine Finset.sum_congr rfl fun ζ _ => ?_
        rw [Polynomial.eval_finsetSum, mul_div_assoc, div_pow]
    rw [hpart, add_sub_cancel_right]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro ζ hζ
      have h1 := Finset.mem_filter.mp hζ
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨h2.1, h1.2⟩
    · intro ζ hζ hnot_top
      have h1 := Finset.mem_filter.mp hζ
      have hP0 : P_comb ζ = 0 := by
        by_contra hne
        exact hnot_top (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1.1, by linarith, hne⟩, h1.2⟩)
      rw [hP0, Polynomial.eval_zero, zero_mul]
  let G_top : Finset ℂ := F_top.image (fun ζ => ζ / (R : ℂ))
  have hG_unit : ∀ γ ∈ G_top, ‖γ‖ = 1 := by
    intro γ hγ
    obtain ⟨ζ, hζ, rfl⟩ := Finset.mem_image.mp hγ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      (Finset.mem_filter.mp hζ).2, div_self hR_pos.ne']
  have hG_lim : Tendsto (fun m : ℕ =>
      ∑ γ ∈ G_top, (P_comb (γ * (R : ℂ))).eval (m : ℂ) * γ ^ m) atTop (nhds 0) := by
    refine htop_lim.congr fun m => ?_
    have hinj : Set.InjOn (fun ζ : ℂ => ζ / (R : ℂ)) F_top := fun a _ b _ hab =>
      (div_left_inj' (Complex.ofReal_ne_zero.mpr hR_pos.ne')).mp hab
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun ζ _ => ?_
    rw [div_mul_cancel₀ ζ (Complex.ofReal_ne_zero.mpr hR_pos.ne')]
  have hall_G0 := cesaro_poly_unit_circle_eq_zero hG_unit hG_lim
  obtain ⟨ζ₁, hζ₁⟩ := hFtop_ne
  have hγ₁ : ζ₁ / (R : ℂ) ∈ G_top := Finset.mem_image_of_mem _ hζ₁
  have hPζ₁ := hall_G0 (ζ₁ / (R : ℂ)) hγ₁
  rw [div_mul_cancel₀ ζ₁ (Complex.ofReal_ne_zero.mpr hR_pos.ne')] at hPζ₁
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hζ₁).1).2.2 hPζ₁

private lemma bp_step2_poly {N : ℕ} {W' Z : Finset ℂ}
    (hW' : ∀ w ∈ W', 0 < ‖w‖ ∧ ‖w‖ ≤ 1) (hZ : ∀ z ∈ Z, 0 < ‖z‖ ∧ ‖z‖ < 1)
    (cExt : Fin (N + 1) → ℂ → Polynomial ℂ) (q : ℂ → Polynomial ℂ)
    {c α : ℝ} (hc : 0 < c)
    (fib : ℂ → Finset (Σ n : ℕ, bpJ N W' Z n))
    (hfib_iff : ∀ (ζ : ℂ) (y : Σ n : ℕ, bpJ N W' Z n), bpBase y.1 y.2 = ζ ↔ y ∈ fib ζ)
    (hP_zero : ∀ ζ : ℂ, ∑ y ∈ fib ζ, bpPoly c α cExt q y.1 y.2 = 0)
    (m : ℕ) (s : ℂ)
    (hL1 : ∑ z ∈ Z, ‖(q z).eval (m : ℂ) * z ^ m‖ * Real.exp (Real.log ‖z‖ * s.re) ≤ 1 / 2) :
    let Es := ∑ z ∈ Z, ((q z).eval (m : ℂ) * z ^ m) * Complex.exp ((Real.log ‖z‖ : ℂ) * s)
    let μs := (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + Es))
    ∑ k : Fin (N + 1),
      (∑ w ∈ W', ((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)) *
        μs ^ (k : ℕ) = 0 := by
  classical
  dsimp only
  set Es := ∑ z ∈ Z, ((q z).eval (m : ℂ) * z ^ m) * Complex.exp ((Real.log ‖z‖ : ℂ) * s)
  set μs := (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + Es))
  set H := ∑ k : Fin (N + 1),
      (∑ w ∈ W', ((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)) *
        μs ^ (k : ℕ)
  have hEs_le : ‖Es‖ ≤ 1 / 2 := by
    calc ‖Es‖
        ≤ ∑ z ∈ Z, ‖((q z).eval (m : ℂ) * z ^ m) * Complex.exp ((Real.log ‖z‖ : ℂ) * s)‖ :=
          norm_sum_le _ _
      _ = ∑ z ∈ Z, ‖(q z).eval (m : ℂ) * z ^ m‖ * Real.exp (Real.log ‖z‖ * s.re) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
      _ ≤ 1 / 2 := hL1
  have hEs_lt1 : ‖Es‖ < 1 := by linarith
  let T : (Σ n : ℕ, bpJ N W' Z n) → ℂ := fun y =>
    (bpPoly c α cExt q y.1 y.2).eval (m : ℂ) * (bpBase y.1 y.2) ^ m *
      Complex.exp ((Real.log ‖bpBase y.1 y.2‖ : ℂ) * s)
  have hlog_base : ∀ (n : ℕ) (k : Fin (N + 1)) (w : {w : ℂ // w ∈ W'})
      (f : Fin n → {z : ℂ // z ∈ Z}),
      Real.log ‖bpBase n (k, w, f)‖ = Real.log ‖w.1‖ + ∑ i : Fin n, Real.log ‖(f i).1‖ := by
    intro n k w f
    simp only [bpBase, norm_mul, norm_prod]
    have hw_pos : 0 < ‖w.1‖ := (hW' w.1 w.2).1
    have hprod_pos : 0 < ∏ i : Fin n, ‖(f i).1‖ :=
      Finset.prod_pos fun i _ => (hZ (f i).1 (f i).2).1
    rw [Real.log_mul hw_pos.ne' hprod_pos.ne', Real.log_prod]
    intro i _; exact (hZ (f i).1 (f i).2).1.ne'
  have hslice : ∀ n : ℕ, ∑ x : bpJ N W' Z n, T ⟨n, x⟩ =
      ∑ k : Fin (N + 1),
        (∑ w ∈ W', ((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)) *
          ((c : ℂ) ^ (k : ℕ) * (binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n * Es ^ n)) := by
    intro n
    have hEspow : Es ^ n =
        ∑ f : Fin n → {z : ℂ // z ∈ Z},
          (∏ i : Fin n, (q (f i).1).eval (m : ℂ)) * (∏ i : Fin n, (f i).1) ^ m *
            Complex.exp ((∑ i : Fin n, Real.log ‖(f i).1‖ : ℝ) * s) := by
      have hEs_eq : Es = ∑ z : {z : ℂ // z ∈ Z},
          ((q z.1).eval (m : ℂ) * z.1 ^ m) * Complex.exp ((Real.log ‖z.1‖ : ℂ) * s) :=
        (Finset.sum_attach Z _).symm
      rw [hEs_eq, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, ← Complex.exp_sum]
      congr 1
      rw [Complex.ofReal_sum, Finset.sum_mul]
    have hW_sub : ∀ k : Fin (N + 1),
        ∑ w ∈ W', ((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s) =
        ∑ w : {w : ℂ // w ∈ W'},
          ((cExt k w.1).eval (m : ℂ) * w.1 ^ m) * Complex.exp ((Real.log ‖w.1‖ : ℂ) * s) :=
      fun k => (Finset.sum_attach W' _).symm
    symm
    simp_rw [hW_sub, hEspow]
    calc ∑ k : Fin (N + 1),
            (∑ w : {w : ℂ // w ∈ W'},
              ((cExt k w.1).eval (m : ℂ) * w.1 ^ m) * Complex.exp ((Real.log ‖w.1‖ : ℂ) * s)) *
            ((c : ℂ) ^ (k : ℕ) * (binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n *
              ∑ f : Fin n → {z : ℂ // z ∈ Z},
                (∏ i : Fin n, (q (f i).1).eval (m : ℂ)) * (∏ i : Fin n, (f i).1) ^ m *
                  Complex.exp ((∑ i : Fin n, Real.log ‖(f i).1‖ : ℝ) * s)))
        = ∑ k : Fin (N + 1), ∑ w : {w : ℂ // w ∈ W'}, ∑ f : Fin n → {z : ℂ // z ∈ Z},
            T ⟨n, (k, w, f)⟩ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [T, bpPoly, bpBase, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_prod, mul_pow]
          rw [show ‖w.1 * ∏ i : Fin n, (f i).1‖ = ‖bpBase n (k, w, f)‖ from rfl,
            hlog_base n k w f, Complex.ofReal_add, add_mul, Complex.exp_add]
          ring
      _ = ∑ x : bpJ N W' Z n, T ⟨n, x⟩ := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ =>
            (Fintype.sum_prod_type (fun y : {w : ℂ // w ∈ W'} × (Fin n → {z : ℂ // z ∈ Z}) =>
              T ⟨n, (k, y)⟩)).symm
  have hnorm_slice : ∀ n : ℕ, ∑ x : bpJ N W' Z n, ‖T ⟨n, x⟩‖ ≤
      (∑ k : Fin (N + 1),
        (∑ w ∈ W', ‖((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)‖) *
          c ^ (k : ℕ) * ‖binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n‖) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hL1_pow : (∑ z : {z : ℂ // z ∈ Z}, ‖(q z.1).eval (m : ℂ) * z.1 ^ m‖ *
        Real.exp (Real.log ‖z.1‖ * s.re)) ^ n ≤ (1 / 2 : ℝ) ^ n := by
      have h1 : ∑ z : {z : ℂ // z ∈ Z}, ‖(q z.1).eval (m : ℂ) * z.1 ^ m‖ *
          Real.exp (Real.log ‖z.1‖ * s.re) =
          ∑ z ∈ Z, ‖(q z).eval (m : ℂ) * z ^ m‖ * Real.exp (Real.log ‖z‖ * s.re) :=
        Finset.sum_attach Z (fun z => ‖(q z).eval (m : ℂ) * z ^ m‖ * Real.exp (Real.log ‖z‖ * s.re))
      rw [h1]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hL1 n
    have hsum_eq : ∑ x : bpJ N W' Z n, ‖T ⟨n, x⟩‖ =
        (∑ k : Fin (N + 1),
          (∑ w ∈ W', ‖((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)‖) *
            c ^ (k : ℕ) * ‖binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n‖) *
        (∑ z : {z : ℂ // z ∈ Z}, ‖(q z.1).eval (m : ℂ) * z.1 ^ m‖ *
          Real.exp (Real.log ‖z.1‖ * s.re)) ^ n := by
      rw [Fintype.sum_pow, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_prod_type, ← Finset.sum_attach W' (fun w => ‖((cExt k w).eval (m : ℂ) * w ^ m) *
        Complex.exp ((Real.log ‖w‖ : ℂ) * s)‖), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [T]
      rw [hlog_base n k w f]
      simp only [bpPoly, bpBase, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        norm_mul, norm_pow, norm_prod, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg hc.le, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_mul, Real.exp_add, Real.exp_sum, Finset.sum_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hL1_pow (Finset.sum_nonneg fun _ _ => by positivity)
  have hsumm_norm_n : Summable (fun n : ℕ => ∑ x : bpJ N W' Z n, ‖T ⟨n, x⟩‖) := by
    have hdom : Summable (fun n : ℕ =>
        (∑ k : Fin (N + 1),
          (∑ w ∈ W', ‖((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)‖) *
            c ^ (k : ℕ) * ‖binomCoeff (-(((k : ℕ) : ℂ) * (α : ℂ))) n‖) * (1 / 2 : ℝ) ^ n) := by
      refine (summable_sum (s := Finset.univ) fun k _ => ?_).congr fun n => (Finset.sum_mul _ _ _).symm
      have h1 := (summable_norm_binomCoeff_mul_pow (-(((k : ℕ) : ℂ) * (α : ℂ)))
        (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        ((∑ w ∈ W', ‖((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)‖) *
          c ^ (k : ℕ))
      exact h1.congr fun n => (mul_assoc _ _ _).symm
    exact Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      hnorm_slice hdom
  have hsumm_norm : Summable (fun y : Σ n : ℕ, bpJ N W' Z n => ‖T y‖) := by
    rw [summable_sigma_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    exact hsumm_norm_n.congr fun n => (tsum_fintype _).symm
  have hsumm_T : Summable T := hsumm_norm.of_norm
  have htsum_H : ∑' y : Σ n : ℕ, bpJ N W' Z n, T y = H := by
    rw [hsumm_T.tsum_sigma' (fun n => (hasSum_fintype _).summable)]
    simp_rw [tsum_fintype, hslice]
    rw [Summable.tsum_finsetSum]
    · dsimp only [H]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tsum_mul_left, tsum_mul_left, tsum_binomCoeff_mul_pow_eq _ _ hEs_lt1]
      dsimp only [μs]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hexp_eq : ((k : ℕ) : ℂ) * (-(α : ℂ) * Complex.log (1 + Es)) =
          (-(((k : ℕ) : ℂ) * (α : ℂ))) * Complex.log (1 + Es) := by ring
      rw [hexp_eq]
    · intro k _
      exact ((summable_binomCoeff_mul_pow _ _ hEs_lt1).mul_left _).mul_left _
  have hHasSum : HasSum T H := htsum_H ▸ hsumm_T.hasSum
  refine eq_zero_of_hasSum_finite_fibers hHasSum (fun y => bpBase y.1 y.2) fun ζ => ?_
  refine ⟨fib ζ, hfib_iff ζ, ?_⟩
  have hfactor : ∑ y ∈ fib ζ, T y =
      (∑ y ∈ fib ζ, bpPoly c α cExt q y.1 y.2).eval (m : ℂ) * ζ ^ m *
        Complex.exp ((Real.log ‖ζ‖ : ℂ) * s) := by
    simp only [Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    have heq := (hfib_iff ζ y).mpr hy
    simp only [T, heq]
  rw [hfactor, hP_zero ζ, Polynomial.eval_zero, zero_mul, zero_mul]

/-- Key rigidity theorem: if `E(m) = ∑ z ∈ Z, q_z(m) z^m` (`0 < ‖z‖ < 1`) and
`C_k(m) = ∑ w ∈ W, c_{k,w}(m) w^m` (`0 < ‖w‖ ≤ 1`) satisfy a monic degree-`N` polynomial
relation in `μ(m) = c * exp(-α * log(1 + E(m)))` for all large `m`, then `E(m) = 0` for ALL `m : ℕ`
(including `m = 0` and `m = 1`). -/
theorem expPoly_binom_eq_one {Z : Finset ℂ} (hZ : ∀ z ∈ Z, 0 < ‖z‖ ∧ ‖z‖ < 1)
    {q : ℂ → Polynomial ℂ} {W : Finset ℂ} (hW : ∀ w ∈ W, 0 < ‖w‖ ∧ ‖w‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {c_poly : Fin N → ℂ → Polynomial ℂ}
    {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hrel : ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let E := ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m
      ‖E‖ ≤ 1 / 2 ∧
      let μ := (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + E))
      μ ^ N + ∑ k : Fin N, (∑ w ∈ W, (c_poly k w).eval (m : ℂ) * w ^ m) * μ ^ (k : ℕ) = 0) :
    ∀ m : ℕ, 1 + ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m = 1 := by
  classical
  by_cases hZne : Z.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZne]; intro m; simp
  let W' : Finset ℂ := insert 1 W
  have hW' : ∀ w ∈ W', 0 < ‖w‖ ∧ ‖w‖ ≤ 1 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwW
    · simp
    · exact hW w hwW
  let cExt : Fin (N + 1) → ℂ → Polynomial ℂ := fun k w =>
    if hk : (k : ℕ) < N then (if w ∈ W then c_poly ⟨k, hk⟩ w else 0)
    else (if w = 1 then 1 else 0)
  have hsum_ext : ∀ (m : ℕ) (μ : ℂ),
      μ ^ N + ∑ k : Fin N, (∑ w ∈ W, (c_poly k w).eval (m : ℂ) * w ^ m) * μ ^ (k : ℕ) =
      ∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) * μ ^ (k : ℕ) := by
    intro m μ
    rw [Fin.sum_univ_castSucc, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [← Finset.sum_subset (Finset.subset_insert 1 W)]
      · refine Finset.sum_congr rfl fun w hw => by simp [cExt, k.isLt, hw]
      · intro w _ hw; simp [cExt, k.isLt, hw]
    · have h1 : ∑ w ∈ W', (cExt (Fin.last N) w).eval (m : ℂ) * w ^ m = 1 := by
        rw [Finset.sum_eq_single (1 : ℂ)]
        · simp [cExt]
        · intro w _ hw1; simp [cExt, hw1]
        · intro h0; exact absurd (Finset.mem_insert_self 1 W) h0
      simp [h1]
  have hbase_ne : ∀ (n : ℕ) (x : bpJ N W' Z n), bpBase n x ≠ 0 := by
    intro n x
    refine mul_ne_zero (norm_pos_iff.mp (hW' x.2.1.1 x.2.1.2).1) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => norm_pos_iff.mp (hZ (x.2.2 i).1 (x.2.2 i).2).1
  set r_max : ℝ := Z.sup' hZne (fun z => ‖z‖)
  have hr_max_pos : 0 < r_max := by
    obtain ⟨z₀, hz₀⟩ := hZne
    exact lt_of_lt_of_le (hZ z₀ hz₀).1 (Finset.le_sup' (fun z => ‖z‖) hz₀)
  have hr_max_lt1 : r_max < 1 := by
    obtain ⟨z₀, hz₀, heq⟩ := Finset.exists_mem_eq_sup' hZne (fun z => ‖z‖)
    rw [show r_max = ‖z₀‖ from heq]; exact (hZ z₀ hz₀).2
  have hbase_norm_le : ∀ (n : ℕ) (x : bpJ N W' Z n), ‖bpBase n x‖ ≤ r_max ^ n := by
    intro n x
    simp only [bpBase, norm_mul, norm_prod]
    calc ‖x.2.1.1‖ * ∏ i : Fin n, ‖(x.2.2 i).1‖
        ≤ 1 * ∏ _i : Fin n, r_max := by
          refine mul_le_mul (hW' x.2.1.1 x.2.1.2).2 ?_
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
            fun i _ => Finset.le_sup' (fun z => ‖z‖) (x.2.2 i).2
      _ = r_max ^ n := by simp
  have hfin_bound : ∀ δ : ℝ, 0 < δ → ∃ n_max : ℕ, ∀ n ≥ n_max, ∀ x : bpJ N W' Z n, ‖bpBase n x‖ < δ := by
    intro δ hδ
    have hlim : Tendsto (fun n : ℕ => r_max ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_max_pos.le hr_max_lt1
    obtain ⟨n_max, hn_max⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
    refine ⟨n_max, fun n hn x => ?_⟩
    have hlt := hn_max n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_max_pos.le n)] at hlt
    exact (hbase_norm_le n x).trans_lt hlt
  have hfiber_exists : ∀ ζ : ℂ, ∃ F : Finset (Σ n : ℕ, bpJ N W' Z n),
      ∀ y : Σ n : ℕ, bpJ N W' Z n, bpBase y.1 y.2 = ζ ↔ y ∈ F := by
    intro ζ
    by_cases hζ0 : ζ = 0
    · refine ⟨∅, fun y => ?_⟩
      simp only [Finset.notMem_empty, iff_false, hζ0]
      exact hbase_ne y.1 y.2
    · have hδ : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      obtain ⟨n_max, hn_max⟩ := hfin_bound ‖ζ‖ hδ
      let allBelow : Finset (Σ n : ℕ, bpJ N W' Z n) :=
        (Finset.range n_max).sigma (fun n => (Finset.univ : Finset (bpJ N W' Z n)))
      refine ⟨allBelow.filter (fun y => bpBase y.1 y.2 = ζ), fun y => ?_⟩
      simp only [Finset.mem_filter, allBelow, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ,
        and_true]
      constructor
      · intro heq
        refine ⟨?_, heq⟩
        by_contra hge
        have hlt := hn_max y.1 (Nat.le_of_not_lt hge) y.2
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      · exact And.right
  choose fib hfib_iff using hfiber_exists
  have hrel_ext : ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let E := ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m
      ‖E‖ ≤ 1 / 2 ∧
      let μ := (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + E))
      ∑ k : Fin (N + 1), (∑ w ∈ W', (cExt k w).eval (m : ℂ) * w ^ m) * μ ^ (k : ℕ) = 0 := by
    obtain ⟨m₀, hm₀⟩ := hrel
    refine ⟨m₀, fun m hm => ?_⟩
    have ⟨h1, h2⟩ := hm₀ m hm
    dsimp only at h1 h2 ⊢
    rw [hsum_ext m _] at h2
    exact ⟨h1, h2⟩
  have hP_zero := bp_step1_vanish hW' hZne hZ cExt q hc fib hfib_iff hrel_ext
  intro m
  let K : Finset ℝ := Z.image (fun z => -Real.log ‖z‖)
  have hK : ∀ γ ∈ K, 0 < γ := by
    intro γ hγ
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hγ
    have := Real.log_neg (hZ z hz).1 (hZ z hz).2
    linarith
  let a : ℝ → ℂ := fun γ =>
    ∑ z ∈ Z.filter (fun z => -Real.log ‖z‖ = γ), (q z).eval (m : ℂ) * z ^ m
  have ha_sum : ∀ s : ℂ,
      ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s) =
      ∑ z ∈ Z, ((q z).eval (m : ℂ) * z ^ m) * Complex.exp ((Real.log ‖z‖ : ℂ) * s) := by
    intro s
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z => -Real.log ‖z‖) (t := K)
      (fun z hz => Finset.mem_image_of_mem _ hz)]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hγz : -Real.log ‖z‖ = γ := (Finset.mem_filter.mp hz).2
    rw [← hγz]; push_cast; ring_nf
  let C_s : Fin N → ℂ → ℂ := fun k s =>
    ∑ w ∈ W, ((c_poly k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)
  have hC_diff : ∀ k : Fin N, Differentiable ℂ (C_s k) := by
    intro k
    refine Differentiable.fun_sum fun w _ => ?_
    exact (differentiable_const _).mul
      (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))
  have hex_S0 : ∃ S₀ : ℝ, ∀ s : ℂ, S₀ ≤ s.re →
      ∑ z ∈ Z, ‖(q z).eval (m : ℂ) * z ^ m‖ * Real.exp (Real.log ‖z‖ * s.re) ≤ 1 / 2 := by
    have hlim : Tendsto (fun x : ℝ =>
        ∑ z ∈ Z, ‖(q z).eval (m : ℂ) * z ^ m‖ * Real.exp (Real.log ‖z‖ * x)) atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∑ _z ∈ Z, (0 : ℝ) := (Finset.sum_const_zero).symm
      rw [h0]
      refine tendsto_finsetSum _ fun z hz => ?_
      have hlog_neg : Real.log ‖z‖ < 0 := Real.log_neg (hZ z hz).1 (hZ z hz).2
      have hexp0 : Tendsto (fun x : ℝ => Real.exp (Real.log ‖z‖ * x)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hlog_neg tendsto_id)
      rw [← mul_zero ‖(q z).eval (m : ℂ) * z ^ m‖]
      exact hexp0.const_mul _
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨S₀, fun s hs => le_of_lt (hS₀ s.re hs)⟩
  obtain ⟨S₀, hS₀⟩ := hex_S0
  have hsmall : ∀ s : ℂ, S₀ ≤ s.re →
      ‖∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s)‖ ≤ 1 / 2 := by
    intro s hs
    rw [ha_sum s]
    calc ‖∑ z ∈ Z, ((q z).eval (m : ℂ) * z ^ m) * Complex.exp ((Real.log ‖z‖ : ℂ) * s)‖
        ≤ ∑ z ∈ Z, ‖((q z).eval (m : ℂ) * z ^ m) * Complex.exp ((Real.log ‖z‖ : ℂ) * s)‖ :=
          norm_sum_le _ _
      _ = ∑ z ∈ Z, ‖(q z).eval (m : ℂ) * z ^ m‖ * Real.exp (Real.log ‖z‖ * s.re) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
      _ ≤ 1 / 2 := hS₀ s hs
  have hpoly : ∀ s : ℂ, S₀ ≤ s.re →
      let μ := (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log
        (1 + ∑ γ ∈ K, a γ * Complex.exp (-(γ : ℂ) * s)))
      μ ^ N + ∑ k : Fin N, C_s k s * μ ^ (k : ℕ) = 0 := by
    intro s hs
    dsimp only
    rw [ha_sum s]
    set μs := (c : ℂ) * Complex.exp (-(α : ℂ) * Complex.log
      (1 + ∑ z ∈ Z, ((q z).eval (m : ℂ) * z ^ m) * Complex.exp ((Real.log ‖z‖ : ℂ) * s)))
    have hH_ext : μs ^ N + ∑ k : Fin N, C_s k s * μs ^ (k : ℕ) =
        ∑ k : Fin (N + 1),
          (∑ w ∈ W', ((cExt k w).eval (m : ℂ) * w ^ m) * Complex.exp ((Real.log ‖w‖ : ℂ) * s)) *
            μs ^ (k : ℕ) := by
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        dsimp only [C_s]
        rw [← Finset.sum_subset (Finset.subset_insert 1 W)]
        · refine Finset.sum_congr rfl fun w hw => by simp [cExt, k.isLt, hw]
        · intro w _ hw; simp [cExt, k.isLt, hw]
      · have h1 : ∑ w ∈ W', ((cExt (Fin.last N) w).eval (m : ℂ) * w ^ m) *
            Complex.exp ((Real.log ‖w‖ : ℂ) * s) = 1 := by
          rw [Finset.sum_eq_single (1 : ℂ)]
          · simp [cExt]
          · intro w _ hw1; simp [cExt, hw1]
          · intro h0; exact absurd (Finset.mem_insert_self 1 W) h0
        simp [h1]
    rw [hH_ext]
    exact bp_step2_poly hW' hZ cExt q hc fib hfib_iff hP_zero m s (hS₀ s hs)
  have hident := expSum_eq_one_of_monic_poly hK hN hC_diff hα hc hsmall hpoly 0
  rw [ha_sum 0] at hident
  simp only [mul_zero, Complex.exp_zero, mul_one] at hident
  exact hident

/-! ## Section 4B.5: Key Identity `(⋆⋆)` -/

/-- Key Identity `(⋆⋆)`: under the asymptotic relation between irreducible representations `π` and `σ`,
`‖tr(P_A * B₁)‖ = ‖μ₀‖` (i.e., `‖tr(P_A π(B))‖ = λ₀(B)`). -/
theorem norm_trace_proj_eq_specRad {m₁ m₂ : ℕ} (hm1 : 0 < m₁) (hm2 : 0 < m₂)
    {P_A B₁ : Matrix (Fin m₁) (Fin m₁) ℂ} {P_lim B₂ : Matrix (Fin m₂) (Fin m₂) ℂ}
    {μ₀ : ℂ} {α : ℝ} (hα : 0 < α)
    (hPA_tr : P_A.trace = 1)
    (hB1_top : HasSimpleTopEig B₁ μ₀)
    (hB1_det : B₁.det ≠ 0) (hB2_det : B₂.det ≠ 0)
    (hc0_ne : (P_A * simpleTopProj B₁ μ₀).trace ≠ 0)
    (hspec_B2 : specRad B₂ = ‖μ₀‖ ^ (-α))
    (hrel : ∀ m : ℕ, 0 < m →
      (P_A * B₁ ^ m).trace ≠ 0 ∧ specRad (P_lim * B₂ ^ m) = ‖(P_A * B₁ ^ m).trace‖ ^ (-α)) :
    ‖(P_A * B₁).trace‖ = ‖μ₀‖ := by
  classical
  have hμ0_pos : 0 < ‖μ₀‖ := hB1_top.1
  have hμ0_ne : μ₀ ≠ 0 := norm_pos_iff.mp hμ0_pos
  set c₀ : ℂ := (P_A * simpleTopProj B₁ μ₀).trace
  -- Step 1: Express v(m) = (P_A * B₁^m).trace / (c₀ * μ₀^m) = 1 + ∑ z ∈ S₁, p₁ z m * z^m (0 < ‖z‖ < 1)
  obtain ⟨E₁, hsumE1, _, _, hcomm1, hnilp1, hpow1⟩ := exists_spectral_decomp hm1 B₁
  let Λ₁ := B₁.charpoly.roots.toFinset
  let e₁ := fun ν => B₁.charpoly.roots.count ν
  have hμ0_mem : μ₀ ∈ Λ₁ := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by have := hB1_top.2.1; omega))
  have hE1_μ0 : E₁ μ₀ = simpleTopProj B₁ μ₀ :=
    simpleTopProj_eq_spectral_proj hm1 hB1_top hsumE1 hcomm1 hnilp1
  have hroot1_ne : ∀ ν ∈ Λ₁, ν ≠ 0 := by
    intro ν hν h0; subst h0
    exact hB1_det (by rw [det_eq_prod_roots B₁]; exact Multiset.prod_eq_zero (Multiset.mem_toFinset.mp hν))
  let S₁ : Finset ℂ := (Λ₁.erase μ₀).image (fun ν => ν / μ₀)
  have hS1 : ∀ z ∈ S₁, 0 < ‖z‖ ∧ ‖z‖ < 1 := by
    intro z hz
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hz
    have hν_Λ := (Finset.mem_erase.mp hν).2
    have hν_ne := (Finset.mem_erase.mp hν).1
    rw [norm_div]
    exact ⟨div_pos (norm_pos_iff.mpr (hroot1_ne ν hν_Λ)) hμ0_pos,
      (div_lt_one hμ0_pos).mpr (hB1_top.2.2 ν (Multiset.mem_toFinset.mp hν_Λ) hν_ne)⟩
  let p₁ : ℂ → Polynomial ℂ := fun z =>
    ∑ r ∈ Finset.range (e₁ (z * μ₀)),
      Polynomial.C (c₀⁻¹ * ((z * μ₀)⁻¹) ^ r *
        (P_A * (if r = 0 then E₁ (z * μ₀) else ((B₁ - (z * μ₀) • 1) * E₁ (z * μ₀)) ^ r)).trace) *
      fallPoly r
  let v : ℕ → ℂ := fun m => (P_A * B₁ ^ m).trace / (c₀ * μ₀ ^ m)
  have hv_eq : ∀ m : ℕ, v m = 1 + ∑ z ∈ S₁, (p₁ z).eval (m : ℂ) * z ^ m := by
    intro m
    have hB1m : B₁ ^ m = ∑ ν ∈ Λ₁, E₁ ν * B₁ ^ m := by
      rw [← Finset.sum_mul, hsumE1, Matrix.one_mul]
    have htr_sum : (P_A * B₁ ^ m).trace = ∑ ν ∈ Λ₁, (P_A * (E₁ ν * B₁ ^ m)).trace := by
      conv_lhs => rw [hB1m]
      rw [Finset.mul_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
      rw [Finset.sum_comm]
    dsimp only [v]
    rw [htr_sum, ← Finset.add_sum_erase Λ₁ _ hμ0_mem, add_div]
    congr 1
    · have hEμ_pow := hpow1 μ₀ hμ0_mem m
      dsimp only at hEμ_pow
      rw [hB1_top.2.1, Finset.range_one, Finset.sum_singleton] at hEμ_pow
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, ↓reduceIte] at hEμ_pow
      rw [hEμ_pow, hE1_μ0, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm,
        div_self (mul_ne_zero hc0_ne (pow_ne_zero m hμ0_ne))]
    · rw [Finset.sum_div]
      have hinj : Set.InjOn (fun ν : ℂ => ν / μ₀) (Λ₁.erase μ₀) := fun a _ b _ hab =>
        (div_left_inj' hμ0_ne).mp hab
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ν hν => ?_
      have hν_Λ := (Finset.mem_erase.mp hν).2
      have hν_ne := hroot1_ne ν hν_Λ
      have hcancel : ν / μ₀ * μ₀ = ν := div_mul_cancel₀ ν hμ0_ne
      simp only [p₁, hcancel, Polynomial.eval_finsetSum, Finset.sum_mul]
      rw [hpow1 ν hν_Λ m]
      have htr_s : (P_A * ∑ r ∈ Finset.range (e₁ ν),
          ((Nat.choose m r : ℂ) * ν ^ (m - r)) •
            if r = 0 then E₁ ν else ((B₁ - ν • 1) * E₁ ν) ^ r).trace =
          ∑ r ∈ Finset.range (e₁ ν),
            ((Nat.choose m r : ℂ) * ν ^ (m - r)) *
              (P_A * if r = 0 then E₁ ν else ((B₁ - ν • 1) * E₁ ν) ^ r).trace := by
        rw [Finset.mul_sum]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.mul_smul,
          Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]
      rw [htr_s, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, eval_fallPoly r m, div_pow]
      by_cases hmr : m < r
      · rw [Nat.choose_eq_zero_of_lt hmr]; simp
      · have hge : r ≤ m := Nat.le_of_not_lt hmr
        have hpow_ν : (ν⁻¹) ^ r * ν ^ m = ν ^ (m - r) := by
          have h1 : ν ^ r * ν ^ (m - r) = ν ^ m := by rw [← pow_add, Nat.add_sub_of_le hge]
          rw [← h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hν_ne, one_pow, one_mul]
        rw [← hpow_ν]
        field_simp [hc0_ne, pow_ne_zero m hμ0_ne]
  -- Step 2: Expand U(m) = v(m) * conj(v(m)) = 1 + ∑ z ∈ Z, (q z).eval m * z^m with 0 < ‖z‖ < 1
  let S₁c : Finset ℂ := S₁.image (starRingEnd ℂ)
  let S₁prod : Finset ℂ := Finset.image₂ (· * ·) S₁ S₁c
  let Z : Finset ℂ := S₁ ∪ S₁c ∪ S₁prod
  have hZ : ∀ z ∈ Z, 0 < ‖z‖ ∧ ‖z‖ < 1 := by
    intro z hz
    rcases Finset.mem_union.mp hz with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hS1 z h1
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
        simpa [Complex.norm_conj] using hS1 w hw
    · obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_image₂.mp h3
      obtain ⟨w₂', hw₂', rfl⟩ := Finset.mem_image.mp hw₂
      rw [norm_mul, Complex.norm_conj]
      exact ⟨mul_pos (hS1 w₁ hw₁).1 (hS1 w₂' hw₂').1,
        mul_lt_one_of_nonneg_of_lt_one_left (hS1 w₁ hw₁).1.le (hS1 w₁ hw₁).2 (hS1 w₂' hw₂').2.le⟩
  let p₁c : ℂ → Polynomial ℂ := fun z => (p₁ (starRingEnd ℂ z)).map (starRingEnd ℂ)
  let q : ℂ → Polynomial ℂ := fun z =>
    (if z ∈ S₁ then p₁ z else 0) +
    (if z ∈ S₁c then p₁c z else 0) +
    ∑ ab ∈ (S₁ ×ˢ S₁c).filter (fun ab => ab.1 * ab.2 = z), p₁ ab.1 * p₁c ab.2
  have hU_eq : ∀ m : ℕ, v m * starRingEnd ℂ (v m) =
      1 + ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m := by
    intro m
    have hvc : starRingEnd ℂ (v m) = 1 + ∑ z ∈ S₁c, (p₁c z).eval (m : ℂ) * z ^ m := by
      rw [hv_eq m, map_add, map_one, map_sum]
      have hinj : Set.InjOn (starRingEnd ℂ) S₁ := fun a _ b _ hab => (starRingEnd ℂ).injective hab
      rw [Finset.sum_image hinj]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [p₁c, map_mul, map_pow, Complex.conj_conj]
      have hce : starRingEnd ℂ ((p₁ z).eval (m : ℂ)) =
          ((p₁ z).map (starRingEnd ℂ)).eval (m : ℂ) := by
        have h1 := Polynomial.eval₂_hom (starRingEnd ℂ) (p := p₁ z) (x := (m : ℂ))
        rw [map_natCast] at h1
        rw [Polynomial.eval_map, ← h1]
      rw [hce]
    rw [hvc, hv_eq m]
    have hmul : (1 + ∑ z ∈ S₁, (p₁ z).eval (m : ℂ) * z ^ m) *
        (1 + ∑ z ∈ S₁c, (p₁c z).eval (m : ℂ) * z ^ m) =
        1 + ((∑ z ∈ S₁, (p₁ z).eval (m : ℂ) * z ^ m) +
             (∑ z ∈ S₁c, (p₁c z).eval (m : ℂ) * z ^ m) +
             (∑ z ∈ S₁, (p₁ z).eval (m : ℂ) * z ^ m) *
             (∑ z ∈ S₁c, (p₁c z).eval (m : ℂ) * z ^ m)) := by ring
    rw [hmul]
    congr 1
    have ht1 : ∑ z ∈ S₁, (p₁ z).eval (m : ℂ) * z ^ m =
        ∑ z ∈ Z, (if z ∈ S₁ then p₁ z else 0).eval (m : ℂ) * z ^ m := by
      rw [← Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)]
      · refine Finset.sum_congr rfl fun z hz => by simp [hz]
      · intro z _ hz; simp [hz]
    have ht2 : ∑ z ∈ S₁c, (p₁c z).eval (m : ℂ) * z ^ m =
        ∑ z ∈ Z, (if z ∈ S₁c then p₁c z else 0).eval (m : ℂ) * z ^ m := by
      rw [← Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_left)]
      · refine Finset.sum_congr rfl fun z hz => by simp [hz]
      · intro z _ hz; simp [hz]
    have ht3 : (∑ z ∈ S₁, (p₁ z).eval (m : ℂ) * z ^ m) *
        (∑ z ∈ S₁c, (p₁c z).eval (m : ℂ) * z ^ m) =
        ∑ z ∈ Z, (∑ ab ∈ (S₁ ×ˢ S₁c).filter (fun ab => ab.1 * ab.2 = z),
          p₁ ab.1 * p₁c ab.2).eval (m : ℂ) * z ^ m := by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
      have himg : ∀ ab ∈ S₁ ×ˢ S₁c, ab.1 * ab.2 ∈ Z := fun ab hab =>
        Finset.mem_union_right _ (Finset.mem_image₂.mpr
          ⟨ab.1, (Finset.mem_product.mp hab).1, ab.2, (Finset.mem_product.mp hab).2, rfl⟩)
      rw [← Finset.sum_fiberwise_of_maps_to himg]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Polynomial.eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [← (Finset.mem_filter.mp hab).2, mul_pow, Polynomial.eval_mul]; ring
    rw [ht3, ht1, ht2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by simp [q, Polynomial.eval_add, add_mul]
  -- Step 3: Build T(m) = (ρ₂^(2*m))⁻¹ • kroneckerConj (P_lim * B₂^m) and its charpoly coefficients
  set ρ₂ : ℝ := specRad B₂
  have hρ2_pos : 0 < ρ₂ := by rw [show ρ₂ = ‖μ₀‖ ^ (-α) from hspec_B2]; exact Real.rpow_pos_of_pos hμ0_pos _
  let T : ℕ → Matrix (Fin m₂ × Fin m₂) (Fin m₂ × Fin m₂) ℂ := fun m =>
    ((((ρ₂ : ℂ) ^ (2 * m))⁻¹)) • kroneckerConj (P_lim * B₂ ^ m)
  have hT_exp : ∀ p q' : Fin m₂ × Fin m₂, HasExpPolyUnit (fun m => T m p q') := by
    intro p q'
    have h1 := hasExpPolyUnit_of_invertible_pow hm2 hB2_det P_lim p.1 q'.1
    have h2 := hasExpPolyUnit_conj (hasExpPolyUnit_of_invertible_pow hm2 hB2_det P_lim p.2 q'.2)
    have hmul := hasExpPolyUnit_mul h1 h2
    have heq : (fun m => T m p q') = fun m =>
        ((((specRad B₂ : ℂ) ^ m)⁻¹) * (P_lim * B₂ ^ m) p.1 q'.1) *
        starRingEnd ℂ ((((specRad B₂ : ℂ) ^ m)⁻¹) * (P_lim * B₂ ^ m) p.2 q'.2) := by
      ext m
      simp only [T, kroneckerConj, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, map_pow,
        Complex.conj_ofReal]
      have hpow2 : ((ρ₂ : ℂ) ^ (2 * m))⁻¹ = ((ρ₂ : ℂ) ^ m)⁻¹ * ((ρ₂ : ℂ) ^ m)⁻¹ := by
        rw [two_mul, pow_add, mul_inv]
      rw [hpow2]; ring
    rw [heq]; exact hmul
  let N : ℕ := m₂ * m₂
  have hN : 1 ≤ N := Nat.mul_pos hm2 hm2
  have hcard : Fintype.card (Fin m₂ × Fin m₂) = N := by simp [N]
  have hcoeff_exp : ∀ k : Fin N, HasExpPolyUnit (fun m => (T m).charpoly.coeff (k : ℕ)) :=
    fun k => charpoly_coeff_hasExpPolyUnit T hT_exp (k : ℕ)
  obtain ⟨W, c_poly, hW, hc_eq⟩ := hasExpPolyUnit_fin_merge hcoeff_exp
  -- Step 4: Verify the monic polynomial relation for all large m!
  set c₂ : ℝ := ‖c₀‖ ^ (-2 * α)
  have hc2_pos : 0 < c₂ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc0_ne) _
  have hE_lim0 : Tendsto (fun m : ℕ => ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m) atTop (nhds 0) := by
    have h0 : (0 : ℂ) = ∑ _z ∈ Z, (0 : ℂ) := by simp
    rw [h0]
    exact tendsto_finsetSum _ fun z hz => tendsto_poly_mul_pow_zero (q z) (hZ z hz).2
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp hE_lim0) (1 / 2) (by norm_num)
  have hrel_poly : ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let E := ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m
      ‖E‖ ≤ 1 / 2 ∧
      let μ := (c₂ : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + E))
      μ ^ N + ∑ k : Fin N, (∑ w ∈ W, (c_poly k w).eval (m : ℂ) * w ^ m) * μ ^ (k : ℕ) = 0 := by
    refine ⟨max m₁ 1, fun m hm => ?_⟩
    have hm_pos : 0 < m := by omega
    have hE_half : ‖∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m‖ ≤ 1 / 2 := by
      have h := hm₁ m (le_trans (le_max_left _ _) hm)
      rw [dist_zero_right] at h; exact le_of_lt h
    refine ⟨hE_half, ?_⟩
    -- Compute μ = ((specRad (P_lim * B₂^m) ^ 2 / ρ₂ ^ (2 * m) : ℝ) : ℂ)
    set Um_real : ℝ := ‖(P_A * B₁ ^ m).trace‖ ^ 2 / (‖c₀‖ ^ 2 * ‖μ₀‖ ^ (2 * m))
    have hUm_pos : 0 < Um_real := by
      have htr_ne := (hrel m hm_pos).1
      exact div_pos (pow_pos (norm_pos_iff.mpr htr_ne) 2)
        (mul_pos (pow_pos (norm_pos_iff.mpr hc0_ne) 2) (pow_pos hμ0_pos (2 * m)))
    have hUm_eq : (1 : ℂ) + ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m = (Um_real : ℂ) := by
      rw [← hU_eq m]
      dsimp only [v, Um_real]
      rw [Complex.mul_conj', norm_div, norm_mul, norm_pow, ← Complex.ofReal_pow,
        div_pow, mul_pow, ← pow_mul, mul_comm m 2]
    have hμ_eq : (c₂ : ℂ) * Complex.exp (-(α : ℂ) * Complex.log (1 + ∑ z ∈ Z, (q z).eval (m : ℂ) * z ^ m)) =
        (((specRad (P_lim * B₂ ^ m) ^ 2 / ρ₂ ^ (2 * m) : ℝ)) : ℂ) := by
      rw [hUm_eq, ← Complex.ofReal_log hUm_pos.le]
      have h1 : -(α : ℂ) * ((Real.log Um_real : ℝ) : ℂ) = (((-α * Real.log Um_real : ℝ)) : ℂ) := by
        push_cast; ring
      rw [h1, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      congr 1
      rw [mul_comm (-α), ← Real.rpow_def_of_pos hUm_pos]
      have htr_pos : 0 < ‖(P_A * B₁ ^ m).trace‖ := norm_pos_iff.mpr (hrel m hm_pos).1
      have hc0_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc0_ne
      have hspec_m : specRad (P_lim * B₂ ^ m) = ‖(P_A * B₁ ^ m).trace‖ ^ (-α) := (hrel m hm_pos).2
      rw [hspec_m, hspec_B2]
      have hLHS : c₂ * Um_real ^ (-α) =
          ‖(P_A * B₁ ^ m).trace‖ ^ (-2 * α) / ‖μ₀‖ ^ (-2 * α * (m : ℝ)) := by
        dsimp only [c₂, Um_real]
        rw [Real.div_rpow (pow_nonneg htr_pos.le 2) (mul_nonneg (pow_nonneg hc0_pos.le 2) (pow_nonneg hμ0_pos.le (2 * m))),
          Real.mul_rpow (pow_nonneg hc0_pos.le 2) (pow_nonneg hμ0_pos.le (2 * m)),
          ← Real.rpow_natCast ‖(P_A * B₁ ^ m).trace‖ 2, ← Real.rpow_mul htr_pos.le,
          ← Real.rpow_natCast ‖c₀‖ 2, ← Real.rpow_mul hc0_pos.le,
          ← Real.rpow_natCast ‖μ₀‖ (2 * m), ← Real.rpow_mul hμ0_pos.le]
        have h2a : ((2 : ℕ) : ℝ) * -α = -2 * α := by push_cast; ring
        have h2ma : ((2 * m : ℕ) : ℝ) * -α = -2 * α * (m : ℝ) := by push_cast; ring
        rw [h2a, h2ma]
        have hne : ‖c₀‖ ^ (-2 * α) ≠ 0 := (Real.rpow_pos_of_pos hc0_pos _).ne'
        field_simp [hne]
      have hRHS : (‖(P_A * B₁ ^ m).trace‖ ^ (-α)) ^ 2 / (‖μ₀‖ ^ (-α)) ^ (2 * m) =
          ‖(P_A * B₁ ^ m).trace‖ ^ (-2 * α) / ‖μ₀‖ ^ (-2 * α * (m : ℝ)) := by
        rw [← Real.rpow_natCast (‖(P_A * B₁ ^ m).trace‖ ^ (-α)) 2,
          ← Real.rpow_mul htr_pos.le,
          ← Real.rpow_natCast (‖μ₀‖ ^ (-α)) (2 * m),
          ← Real.rpow_mul hμ0_pos.le]
        have h1' : -α * ((2 : ℕ) : ℝ) = -2 * α := by push_cast; ring
        have h2' : -α * ((2 * m : ℕ) : ℝ) = -2 * α * (m : ℝ) := by push_cast; ring
        rw [h1', h2']
      rw [hLHS, hRHS]
    rw [hμ_eq]
    -- Relate to (T m).charpoly.eval (specRad^2 / ρ₂^(2m)) = 0!
    set xm : ℂ := (((specRad (P_lim * B₂ ^ m) ^ 2 / ρ₂ ^ (2 * m) : ℝ)) : ℂ)
    have heval_eq : xm ^ N + ∑ k : Fin N, (∑ w ∈ W, (c_poly k w).eval (m : ℂ) * w ^ m) * xm ^ (k : ℕ) =
        (T m).charpoly.eval xm := by
      have hsplit := charpoly_eval_monic_split (T m) xm
      rw [hsplit]
      have h1 : xm ^ (Fintype.card (Fin m₂ × Fin m₂)) = xm ^ N := by rw [hcard]
      rw [h1]
      congr 1
      have hfin : ∑ k : Fin (Fintype.card (Fin m₂ × Fin m₂)),
          (T m).charpoly.coeff (k : ℕ) * xm ^ (k : ℕ) =
          ∑ k : Fin N, (T m).charpoly.coeff (k : ℕ) * xm ^ (k : ℕ) := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (T m).charpoly.coeff k * xm ^ k),
          Fin.sum_univ_eq_sum_range (fun k => (T m).charpoly.coeff k * xm ^ k), hcard]
      rw [hfin]
      refine Finset.sum_congr rfl fun k _ => by rw [← hc_eq k m]
    dsimp only
    rw [heval_eq, eval_charpoly_eq_det_scalar_sub]
    have hsmul_mat : Matrix.scalar (Fin m₂ × Fin m₂) xm - T m =
        ((((ρ₂ : ℂ) ^ (2 * m))⁻¹)) •
          (Matrix.scalar (Fin m₂ × Fin m₂) ((specRad (P_lim * B₂ ^ m) ^ 2 : ℝ) : ℂ) -
            kroneckerConj (P_lim * B₂ ^ m)) := by
      ext p q'
      simp only [T, xm, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, smul_eq_mul]
      split_ifs with hEq
      · push_cast; rw [div_eq_mul_inv]; ring
      · simp
    rw [hsmul_mat, Matrix.det_smul, det_kroneckerConj_specRad hm2 (P_lim * B₂ ^ m), mul_zero]
  -- Step 5: Apply expPoly_binom_eq_one to get U(0) = 1 and U(1) = 1!
  have hU_one := expPoly_binom_eq_one hZ hW hN hα hc2_pos hrel_poly
  have hU0 : ‖v 0‖ ^ 2 = 1 := by
    have h0 := hU_one 0
    rw [← hU_eq 0, Complex.mul_conj'] at h0
    exact_mod_cast h0
  have hU1 : ‖v 1‖ ^ 2 = 1 := by
    have h1 := hU_one 1
    rw [← hU_eq 1, Complex.mul_conj'] at h1
    exact_mod_cast h1
  have hc0_norm : ‖c₀‖ = 1 := by
    have hv0 : v 0 = c₀⁻¹ := by simp [v, hPA_tr]
    rw [hv0, norm_inv, inv_pow, inv_eq_one] at hU0
    have hsq : ‖c₀‖ ^ 2 = 1 ^ 2 := by simpa using hU0
    nlinarith [norm_nonneg c₀]
  have hv1 : ‖v 1‖ = ‖(P_A * B₁).trace‖ / ‖μ₀‖ := by
    simp [v, hc0_norm]
  rw [hv1, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hμ0_pos.ne')] at hU1
  nlinarith [norm_nonneg (P_A * B₁).trace, hμ0_pos]

end MO244854_Part4B

namespace MO244854_Part5

open scoped BigOperators Matrix
open Filter Topology MO244854_Part1 MO244854_Part2 MO244854_Part3 MO244854_Part4A MO244854_Part4B
open OMA.S_mo_244854 (eigenvalueModulus)

/-! ## Section 5.1: Basic eigenvalueModulus properties -/

private lemma map_ofReal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

lemma eigenvalueModulus_zero_eq_specRad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    eigenvalueModulus A 0 = specRad (A.map Complex.ofReal) := rfl

lemma eigenvalueModulus_one_le_zero {d : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    eigenvalueModulus A 1 ≤ eigenvalueModulus A 0 := by
  unfold eigenvalueModulus
  set L : List ℝ := ((A.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  have hlen : L.length = d := by
    have h1 : (L : Multiset ℝ) = (A.map Complex.ofReal).charpoly.roots.map (fun z : ℂ => ‖z‖) :=
      Multiset.sort_eq _ _
    have h2 := congr_arg Multiset.card h1
    rw [Multiset.coe_card, Multiset.card_map, card_roots_charpoly] at h2
    exact h2
  have hpair : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ (· ≥ ·)
  cases hLc : L with
  | nil => simp [hLc] at hlen; omega
  | cons a0 t =>
    cases htc : t with
    | nil => simp [hLc, htc] at hlen; omega
    | cons a1 t' =>
      rw [hLc, htc] at hpair
      change L.getD 1 0 ≤ L.getD 0 0
      rw [hLc, htc]
      exact (List.pairwise_cons.mp hpair).1 a1 List.mem_cons_self

lemma eigenvalueModulus_pos_of_det_ne_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hdet : A.det ≠ 0) {i : ℕ} (hi : i < d) :
    0 < eigenvalueModulus A i := by
  unfold eigenvalueModulus
  set M := A.map Complex.ofReal
  set L : List ℝ := (M.charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  have hperm : (L : Multiset ℝ) = M.charpoly.roots.map (fun z : ℂ => ‖z‖) := Multiset.sort_eq _ _
  have hlen : L.length = d := by
    have h := congr_arg Multiset.card hperm
    rw [Multiset.coe_card, Multiset.card_map, card_roots_charpoly] at h
    exact h
  change 0 < L.getD i 0
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < L.length), Option.getD_some]
  have hmem : L[i]'(by omega) ∈ (L : Multiset ℝ) := List.getElem_mem (by omega)
  rw [hperm, Multiset.mem_map] at hmem
  obtain ⟨z, hz, hzn⟩ := hmem
  rw [← hzn]
  refine norm_pos_iff.mpr fun hz0 => ?_
  subst hz0
  have hMdet : M.det = 0 := by
    rw [det_eq_prod_roots M]; exact Multiset.prod_eq_zero hz
  have hcast : M.det = (A.det : ℂ) := by
    dsimp only [M]
    exact (RingHom.map_det Complex.ofRealHom A).symm
  rw [hcast] at hMdet
  exact hdet (Complex.ofReal_eq_zero.mp hMdet)

lemma eigenvalueModulus_smul_pos {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 < c)
    {i : ℕ} (hi : i < d) :
    eigenvalueModulus (c • A) i = c * eigenvalueModulus A i := by
  unfold eigenvalueModulus
  set M := A.map Complex.ofReal
  set cM := (c • A).map Complex.ofReal
  have hcM_eq : cM = (c : ℂ) • M := by
    ext r s; simp [cM, M]
  -- Show cM.charpoly.roots = M.charpoly.roots.map (fun z => (c : ℂ) * z)
  obtain ⟨P, Q, U, _, hQP, hPMQ, hU⟩ := exists_conj_upperTri M
  have hU_roots : M.charpoly.roots = Finset.univ.val.map (fun j : Fin d => U j j) := by
    rw [← charpoly_conj hQP M, hPMQ, roots_of_isUpperTri hU]
  have hcU_tri : IsUpperTri ((c : ℂ) • U) := fun r s hrs => by
    rw [Matrix.smul_apply, hU r s hrs, smul_zero]
  have hcU_conj : P * cM * Q = (c : ℂ) • U := by
    rw [hcM_eq, Matrix.mul_smul, Matrix.smul_mul, hPMQ]
  have hcM_roots : cM.charpoly.roots = M.charpoly.roots.map (fun z => (c : ℂ) * z) := by
    rw [← charpoly_conj hQP cM, hcU_conj, roots_of_isUpperTri hcU_tri, hU_roots, Multiset.map_map]
    rfl
  have hnorms : cM.charpoly.roots.map (fun z : ℂ => ‖z‖) =
      (M.charpoly.roots.map (fun z : ℂ => ‖z‖)).map (fun x => c * x) := by
    rw [hcM_roots, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp [Real.norm_of_nonneg hc.le]
  set L := (M.charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  set Lc := (cM.charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  have hLc_eq : Lc = L.map (fun x => c * x) := by
    have hperm : Lc.Perm (L.map (fun x => c * x)) := by
      rw [← Multiset.coe_eq_coe]
      calc (Lc : Multiset ℝ) = cM.charpoly.roots.map (fun z : ℂ => ‖z‖) := Multiset.sort_eq _ _
        _ = (M.charpoly.roots.map (fun z : ℂ => ‖z‖)).map (fun x => c * x) := hnorms
        _ = (L : Multiset ℝ).map (fun x => c * x) := by rw [Multiset.sort_eq]
        _ = ((L.map (fun x => c * x)) : Multiset ℝ) := rfl
    have hp1 : Lc.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ (· ≥ ·)
    have hp2 : (L.map (fun x => c * x)).Pairwise (· ≥ ·) := by
      rw [List.pairwise_map]
      exact (Multiset.pairwise_sort _ (· ≥ ·)).imp fun {a b} hab =>
        mul_le_mul_of_nonneg_left hab hc.le
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hp1 hp2
  have hlen : L.length = d := by
    have h := congr_arg Multiset.card (Multiset.sort_eq (M.charpoly.roots.map (fun z : ℂ => ‖z‖)) (· ≥ ·))
    rw [Multiset.coe_card, Multiset.card_map, card_roots_charpoly] at h
    exact h
  change Lc.getD i 0 = c * L.getD i 0
  rw [hLc_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [hlen, hi]), List.getElem?_eq_getElem (by omega),
    Option.getD_some, Option.getD_some, List.getElem_map]

/-- If `A` has `λ₁(A) < λ₀(A)` and `πM.charpoly ∣ A_ℂ.charpoly` with `specRad πM = λ₀(A)`,
then `πM` has a unique simple dominant eigenvalue `μ` with `‖μ‖ = λ₀(A)` and all other eigenvalues
bounded by `λ₁(A)`. -/
lemma hasSimpleTopEig_of_mod_gt {d m : ℕ} (hd : 2 ≤ d) (hm : 0 < m)
    {A : Matrix (Fin d) (Fin d) ℝ} {πM : Matrix (Fin m) (Fin m) ℂ}
    (hdet : A.det ≠ 0) (hlt : eigenvalueModulus A 1 < eigenvalueModulus A 0)
    (hdvd : πM.charpoly ∣ (A.map Complex.ofReal).charpoly)
    (hspec : specRad πM = eigenvalueModulus A 0) :
    ∃ μ : ℂ, ‖μ‖ = eigenvalueModulus A 0 ∧ HasSimpleTopEig πM μ ∧
      ∀ ν ∈ πM.charpoly.roots, ν ≠ μ → ‖ν‖ ≤ eigenvalueModulus A 1 := by
  set M := A.map Complex.ofReal
  have hle_roots : πM.charpoly.roots ≤ M.charpoly.roots :=
    roots_dvd_of_dvd_monic M.charpoly_monic.ne_zero hdvd
  obtain ⟨μ, hμ_mem, hμ_norm⟩ := exists_root_norm_eq_specRad hm πM
  rw [hspec] at hμ_norm
  have hlam0_pos : 0 < eigenvalueModulus A 0 := eigenvalueModulus_pos_of_det_ne_zero hdet (by omega)
  -- Examine the sorted list of norms of M.charpoly.roots
  set L := (M.charpoly.roots.map (fun z : ℂ => ‖z‖)).sort (· ≥ ·)
  have hL_perm : (L : Multiset ℝ) = M.charpoly.roots.map (fun z : ℂ => ‖z‖) := Multiset.sort_eq _ _
  have hL_len : L.length = d := by
    have h := congr_arg Multiset.card hL_perm
    rw [Multiset.coe_card, Multiset.card_map, card_roots_charpoly] at h
    exact h
  have hL_pair : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ (· ≥ ·)
  cases hLc : L with
  | nil => simp [hLc] at hL_len; omega
  | cons a0 t =>
    cases htc : t with
    | nil => simp [hLc, htc] at hL_len; omega
    | cons a1 t' =>
      have ha0 : eigenvalueModulus A 0 = a0 := by
        change L.getD 0 0 = a0; rw [hLc]; rfl
      have ha1 : eigenvalueModulus A 1 = a1 := by
        change L.getD 1 0 = a1; rw [hLc, htc]; rfl
      rw [hLc, htc] at hL_perm hL_pair
      have ha1_ge : ∀ x ∈ t', x ≤ a1 :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hL_pair).2).1
      -- Every element in a1 :: t' is ≤ a1 < a0
      have hrest_le : ∀ x ∈ a1 :: t', x ≤ a1 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_rfl
        · exact ha1_ge x hx'
      have hcnt_a0 : Multiset.count a0 (M.charpoly.roots.map (fun z : ℂ => ‖z‖)) = 1 := by
        rw [← hL_perm]
        change Multiset.count a0 (a0 ::ₘ (a1 :: t' : Multiset ℝ)) = 1
        rw [Multiset.count_cons_self]
        have hnot : a0 ∉ (a1 :: t') := fun hm' => by
          have := hrest_le a0 hm'; linarith
        rw [Multiset.count_eq_zero.mpr (by simpa using hnot)]
      have hcnt_μ : πM.charpoly.roots.count μ = 1 := by
        have hge1 : 1 ≤ πM.charpoly.roots.count μ := Multiset.count_pos.mpr hμ_mem
        have hcnt_map : ∀ s : Multiset ℂ, s.count μ ≤ (s.map (fun z : ℂ => ‖z‖)).count ‖μ‖ := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | cons x t ih =>
            rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons]
            split_ifs with h1 h2 h2
            · omega
            · exact absurd (congr_arg norm h1) h2
            · omega
            · exact ih
        have hle1 : πM.charpoly.roots.count μ ≤ 1 := by
          calc πM.charpoly.roots.count μ
              ≤ M.charpoly.roots.count μ := Multiset.le_iff_count.mp hle_roots μ
            _ ≤ Multiset.count ‖μ‖ (M.charpoly.roots.map (fun z : ℂ => ‖z‖)) :=
                hcnt_map M.charpoly.roots
            _ = 1 := by rw [hμ_norm, ha0, hcnt_a0]
        omega
      have hother_le : ∀ ν ∈ πM.charpoly.roots, ν ≠ μ → ‖ν‖ ≤ eigenvalueModulus A 1 := by
        intro ν hν hne
        have hpair_le : ({μ, ν} : Multiset ℂ) ≤ πM.charpoly.roots := by
          rw [Multiset.le_iff_count]
          intro z
          by_cases hzμ : z = μ
          · subst hzμ
            have h1 : Multiset.count z ({z, ν} : Multiset ℂ) = 1 := by
              simp [Multiset.insert_eq_cons, Ne.symm hne]
            rw [h1]; omega
          · by_cases hzν : z = ν
            · subst hzν
              have h1 : Multiset.count z ({μ, z} : Multiset ℂ) = 1 := by
                simp [Multiset.insert_eq_cons, hne]
              rw [h1]; exact Multiset.count_pos.mpr hν
            · have h0 : Multiset.count z ({μ, ν} : Multiset ℂ) = 0 := by
                simp [Multiset.insert_eq_cons, hzμ, hzν]
              rw [h0]; exact Nat.zero_le _
        have hmap_le : ({‖μ‖, ‖ν‖} : Multiset ℝ) ≤ (a0 :: a1 :: t' : Multiset ℝ) := by
          rw [hL_perm]
          have h := Multiset.map_le_map (f := fun z : ℂ => ‖z‖) (hpair_le.trans hle_roots)
          simpa using h
        rw [hμ_norm, ha0] at hmap_le
        have hν_in : ‖ν‖ ∈ (a1 :: t' : Multiset ℝ) := by
          have h1 : ({‖ν‖} : Multiset ℝ) ≤ (a1 :: t' : Multiset ℝ) :=
            (Multiset.cons_le_cons_iff a0).mp (by simpa [Multiset.insert_eq_cons] using hmap_le)
          exact Multiset.mem_of_le h1 (by simp)
        rw [ha1]
        exact hrest_le ‖ν‖ hν_in
      refine ⟨μ, hμ_norm, ⟨by linarith, hcnt_μ, fun ν hν hne => ?_⟩, hother_le⟩
      exact (hother_le ν hν hne).trans_lt (by linarith)

lemma det_compound2Fin_ne_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hdet : A.det ≠ 0) :
    (compound2Fin (A.map Complex.ofReal)).det ≠ 0 := by
  let M := A.map Complex.ofReal
  have hMdet : M.det ≠ 0 := by
    have hcast : M.det = (A.det : ℂ) := (RingHom.map_det Complex.ofRealHom A).symm
    rw [hcast]; exact Complex.ofReal_ne_zero.mpr hdet
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hMdet)
  have hc_inv : compound2Fin M * compound2Fin M⁻¹ = 1 := by
    rw [← compound2Fin_mul, hinv, compound2Fin_one]
  intro h0
  have h1 := congr_arg Matrix.det hc_inv
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

lemma det_ne_zero_of_dvd_charpoly {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.det ≠ 0) (hdvd : A.charpoly ∣ B.charpoly) :
    A.det ≠ 0 := by
  intro h0
  rw [det_eq_prod_roots A, Multiset.prod_eq_zero_iff] at h0
  have hle := roots_dvd_of_dvd_monic B.charpoly_monic.ne_zero hdvd
  have h0B : (0 : ℂ) ∈ B.charpoly.roots := Multiset.mem_of_le hle h0
  exact hB (by rw [det_eq_prod_roots B]; exact Multiset.prod_eq_zero h0B)

/-! ## Section 5.2: Quantitative convergence to `simpleTopProj` and `tr(P_A P_B) ≠ 0` -/

lemma exists_norm_pow_div_sub_proj_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {μ : ℂ}
    (h : HasSimpleTopEig M μ) :
    ∃ (θ C : ℝ), 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ k : ℕ, 0 < k → matNorm ((μ ^ k)⁻¹ • M ^ k - simpleTopProj M μ) ≤ C * θ ^ k := by
  have hμ_mem : μ ∈ M.charpoly.roots := Multiset.count_pos.mp (by have := h.2.1; omega)
  have hn : 0 < n := by
    have hc := card_roots_charpoly M
    have hp : 0 < M.charpoly.roots.card := Multiset.card_pos_iff_exists_mem.mpr ⟨μ, hμ_mem⟩
    omega
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp h.1
  obtain ⟨E, hsumE, _, _, hcomm, hnilp, hpow⟩ := exists_spectral_decomp hn M
  let Λ := M.charpoly.roots.toFinset
  let e := fun ν => M.charpoly.roots.count ν
  have hμ_Λ : μ ∈ Λ := Multiset.mem_toFinset.mpr hμ_mem
  have hEμ : E μ = simpleTopProj M μ := simpleTopProj_eq_spectral_proj hn h hsumE hcomm hnilp
  have hdiff : ∀ k : ℕ, (μ ^ k)⁻¹ • M ^ k - simpleTopProj M μ =
      ∑ ν ∈ Λ.erase μ, (μ ^ k)⁻¹ • (E ν * M ^ k) := by
    intro k
    have hMk : M ^ k = ∑ ν ∈ Λ, E ν * M ^ k := by
      rw [← Finset.sum_mul, hsumE, Matrix.one_mul]
    have h1 : (μ ^ k)⁻¹ • M ^ k = simpleTopProj M μ + ∑ ν ∈ Λ.erase μ, (μ ^ k)⁻¹ • (E ν * M ^ k) := by
      conv_lhs => rw [hMk]
      rw [Finset.smul_sum, ← Finset.add_sum_erase Λ _ hμ_Λ]
      congr 1
      have hEμ_pow := hpow μ hμ_Λ k
      dsimp only at hEμ_pow
      rw [h.2.1, Finset.range_one, Finset.sum_singleton] at hEμ_pow
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, ↓reduceIte] at hEμ_pow
      rw [hEμ_pow, smul_smul, inv_mul_cancel₀ (pow_ne_zero k hμ_ne), one_smul, hEμ]
    rw [h1, add_sub_cancel_left]
  -- Pick r_sub = max_{ν ∈ Λ.erase μ} ‖ν‖ / ‖μ‖ < 1 (or 0 if empty), then θ = (r_sub + 1) / 2
  by_cases hempty : (Λ.erase μ).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hdiff
    refine ⟨1 / 2, 1, by norm_num, by norm_num, zero_lt_one, fun k _ => ?_⟩
    rw [hdiff k, Finset.sum_empty]
    have h0 : matNorm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [matNorm]
    rw [h0]; positivity
  set r_sub : ℝ := (Λ.erase μ).sup' hempty (fun ν => ‖ν‖ / ‖μ‖)
  have hr_nn : 0 ≤ r_sub := by
    obtain ⟨ν₀, hν₀⟩ := hempty
    exact le_trans (div_nonneg (norm_nonneg _) h.1.le) (Finset.le_sup' (fun ν => ‖ν‖ / ‖μ‖) hν₀)
  have hr_lt1 : r_sub < 1 := by
    obtain ⟨ν₀, hν₀, hEq⟩ := Finset.exists_mem_eq_sup' hempty (fun ν => ‖ν‖ / ‖μ‖)
    rw [show r_sub = ‖ν₀‖ / ‖μ‖ from hEq, div_lt_one h.1]
    exact h.2.2 ν₀ (Multiset.mem_toFinset.mp (Finset.mem_erase.mp hν₀).2) (Finset.mem_erase.mp hν₀).1
  set θ : ℝ := (r_sub + 1) / 2
  have hθ_pos : 0 < θ := by dsimp [θ]; linarith
  have hθ_lt1 : θ < 1 := by dsimp [θ]; linarith
  have hθ_gt : r_sub < θ := by dsimp [θ]; linarith
  have hmat_sum : ∀ (S : Finset ℂ) (f : ℂ → Matrix (Fin n) (Fin n) ℂ),
      matNorm (∑ x ∈ S, f x) ≤ ∑ x ∈ S, matNorm (f x) := by
    intro S f; unfold matNorm
    calc ∑ i : Fin n, ∑ j : Fin n, ‖(∑ x ∈ S, f x) i j‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ S, ‖f x i j‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [Matrix.sum_apply]; exact norm_sum_le _ _
      _ = ∑ x ∈ S, ∑ i : Fin n, ∑ j : Fin n, ‖f x i j‖ := by
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  have hmat_sum_nat : ∀ (S : Finset ℕ) (f : ℕ → Matrix (Fin n) (Fin n) ℂ),
      matNorm (∑ x ∈ S, f x) ≤ ∑ x ∈ S, matNorm (f x) := by
    intro S f; unfold matNorm
    calc ∑ i : Fin n, ∑ j : Fin n, ‖(∑ x ∈ S, f x) i j‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ S, ‖f x i j‖ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [Matrix.sum_apply]; exact norm_sum_le _ _
      _ = ∑ x ∈ S, ∑ i : Fin n, ∑ j : Fin n, ‖f x i j‖ := by
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
  have hmat_smul : ∀ (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ), matNorm (c • X) = ‖c‖ * matNorm X := by
    intro c X; unfold matNorm
    simp only [Matrix.smul_apply, norm_smul, ← Finset.mul_sum]
  have hterm_bd : ∀ ν ∈ Λ.erase μ, ∃ Cν : ℝ, 0 < Cν ∧ ∀ k : ℕ, 0 < k →
      matNorm ((μ ^ k)⁻¹ • (E ν * M ^ k)) ≤ Cν * θ ^ k := by
    intro ν hν
    have hν_Λ := (Finset.mem_erase.mp hν).2
    have hν_le : ‖ν‖ / ‖μ‖ ≤ r_sub := Finset.le_sup' (fun x => ‖x‖ / ‖μ‖) hν
    have hratio : ‖ν‖ / (‖μ‖ * θ) < 1 := by
      rw [div_lt_one (mul_pos h.1 hθ_pos)]
      have h1 : ‖ν‖ ≤ r_sub * ‖μ‖ := (div_le_iff₀ h.1).mp hν_le
      nlinarith [h.1]
    have hEach : ∀ s : ℕ, ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ k : ℕ,
        ‖(μ ^ k)⁻¹ * ((Nat.choose k s : ℂ) * ν ^ (k - s))‖ ≤ Cs * θ ^ k := by
      intro s
      have hlim := (tendsto_choose_mul_pow_zero s (div_nonneg (norm_nonneg ν) (mul_pos h.1 hθ_pos).le)
        hratio).const_mul ((‖μ‖ * θ) ^ s)⁻¹
      have hbdd := Metric.isBounded_range_of_tendsto _ hlim
      obtain ⟨B, hB⟩ := hbdd.subset_closedBall 0
      refine ⟨max B 1, by linarith [le_max_right B 1], fun k => ?_⟩
      by_cases hks : k < s
      · rw [Nat.choose_eq_zero_of_lt hks]; simp; positivity
      · have hge : s ≤ k := Nat.le_of_not_lt hks
        have hmem := hB ⟨k, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hmem
        simp only [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
        have hdiv : (‖μ‖ ^ k)⁻¹ * ((Nat.choose k s : ℝ) * ‖ν‖ ^ (k - s)) / θ ^ k =
            ((‖μ‖ * θ) ^ s)⁻¹ * ((Nat.choose k s : ℝ) * (‖ν‖ / (‖μ‖ * θ)) ^ (k - s)) := by
          have hne1 : ‖μ‖ ^ s ≠ 0 := pow_ne_zero s h.1.ne'
          have hne2 : θ ^ s ≠ 0 := pow_ne_zero s hθ_pos.ne'
          have hne3 : ‖μ‖ ^ (k - s) ≠ 0 := pow_ne_zero (k - s) h.1.ne'
          have hne4 : θ ^ (k - s) ≠ 0 := pow_ne_zero (k - s) hθ_pos.ne'
          have hpk1 : ‖μ‖ ^ k = ‖μ‖ ^ s * ‖μ‖ ^ (k - s) := by rw [← pow_add, Nat.add_sub_of_le hge]
          have hpk2 : θ ^ k = θ ^ s * θ ^ (k - s) := by rw [← pow_add, Nat.add_sub_of_le hge]
          rw [hpk1, hpk2, div_pow ‖ν‖ (‖μ‖ * θ) (k - s), mul_pow ‖μ‖ θ s, mul_pow ‖μ‖ θ (k - s)]
          field_simp [hne1, hne2, hne3, hne4]
        rw [← div_le_iff₀ (pow_pos hθ_pos k), hdiv]
        exact hmem.trans (le_max_left B 1)
    choose Cs hCs0 hCs_le using hEach
    let Ms : ℕ → Matrix (Fin n) (Fin n) ℂ := fun s =>
      if s = 0 then E ν else ((M - ν • 1) * E ν) ^ s
    refine ⟨(∑ s ∈ Finset.range (e ν), Cs s * matNorm (Ms s)) + 1,
      by linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.range (e ν)) => mul_nonneg (hCs0 s) (matNorm_nonneg (Ms s))],
      fun k _ => ?_⟩
    rw [hpow ν hν_Λ k, Finset.smul_sum]
    simp_rw [smul_smul]
    change matNorm (∑ s ∈ Finset.range (e ν), ((μ ^ k)⁻¹ * ((Nat.choose k s : ℂ) * ν ^ (k - s))) • Ms s) ≤ _
    calc matNorm (∑ s ∈ Finset.range (e ν), ((μ ^ k)⁻¹ * ((Nat.choose k s : ℂ) * ν ^ (k - s))) • Ms s)
        ≤ ∑ s ∈ Finset.range (e ν), matNorm (((μ ^ k)⁻¹ * ((Nat.choose k s : ℂ) * ν ^ (k - s))) • Ms s) :=
          hmat_sum_nat _ _
      _ = ∑ s ∈ Finset.range (e ν), ‖(μ ^ k)⁻¹ * ((Nat.choose k s : ℂ) * ν ^ (k - s))‖ * matNorm (Ms s) := by
          refine Finset.sum_congr rfl fun s _ => hmat_smul _ _
      _ ≤ ∑ s ∈ Finset.range (e ν), (Cs s * θ ^ k) * matNorm (Ms s) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hCs_le s k) (matNorm_nonneg _)
      _ = (∑ s ∈ Finset.range (e ν), Cs s * matNorm (Ms s)) * θ ^ k := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
      _ ≤ ((∑ s ∈ Finset.range (e ν), Cs s * matNorm (Ms s)) + 1) * θ ^ k := by
          refine mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ_pos.le k)
  choose Cν hCν_pos hCν_le using hterm_bd
  set C : ℝ := (∑ ν ∈ Λ.erase μ, if hν : ν ∈ Λ.erase μ then Cν ν hν else 0) + 1
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ ν ∈ Λ.erase μ, if hν : ν ∈ Λ.erase μ then Cν ν hν else 0 :=
      Finset.sum_nonneg fun ν hν => by rw [dif_pos hν]; exact (hCν_pos ν hν).le
    dsimp [C]; linarith
  refine ⟨θ, C, hθ_pos, hθ_lt1, hC_pos, fun k hk => ?_⟩
  rw [hdiff k]
  calc matNorm (∑ ν ∈ Λ.erase μ, (μ ^ k)⁻¹ • (E ν * M ^ k))
      ≤ ∑ ν ∈ Λ.erase μ, matNorm ((μ ^ k)⁻¹ • (E ν * M ^ k)) := hmat_sum _ _
    _ ≤ ∑ ν ∈ Λ.erase μ, (if hν : ν ∈ Λ.erase μ then Cν ν hν else 0) * θ ^ k :=
        Finset.sum_le_sum fun ν hν => by rw [dif_pos hν]; exact hCν_le ν hν k hk
    _ = (∑ ν ∈ Λ.erase μ, if hν : ν ∈ Λ.erase μ then Cν ν hν else 0) * θ ^ k := by
        rw [Finset.sum_mul]
    _ ≤ C * θ ^ k := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (pow_nonneg hθ_pos.le k)

/-- If `A` and `B` have simple top eigenvalues `μ_A`, `μ_B` and `specRad (A^k B^k)` achieves
asymptotic growth `(‖μ_A‖ ‖μ_B‖)^k`, then `tr(P_A * P_B) ≠ 0`. -/
lemma trace_proj_mul_proj_ne_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} {μA μB : ℂ}
    (hA : HasSimpleTopEig A μA) (hB : HasSimpleTopEig B μB)
    (hlb2 : ∀ c : ℝ, 0 < c → c < ‖μA‖ * ‖μB‖ → ∃ K : ℕ, ∀ k ≥ K, c ^ k < specRad (A ^ k * B ^ k)) :
    (simpleTopProj A μA * simpleTopProj B μB).trace ≠ 0 := by
  intro htr0
  set PA := simpleTopProj A μA
  set PB := simpleTopProj B μB
  have hPAPB_sq : (PA * PB) * (PA * PB) = 0 := by
    rw [simpleTopProj_mul_sq hA PB, htr0, zero_smul]
  obtain ⟨θA, CA, hθA0, hθA1, hCA0, hRA⟩ := exists_norm_pow_div_sub_proj_le hA
  obtain ⟨θB, CB, hθB0, hθB1, hCB0, hRB⟩ := exists_norm_pow_div_sub_proj_le hB
  set θ : ℝ := max θA θB
  have hθ0 : 0 < θ := lt_of_lt_of_le hθA0 (le_max_left _ _)
  have hθ1 : θ < 1 := max_lt hθA1 hθB1
  have hmat_add : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, matNorm (X + Y) ≤ matNorm X + matNorm Y := by
    intro X Y; unfold matNorm
    calc ∑ i : Fin n, ∑ j : Fin n, ‖X i j + Y i j‖
        ≤ ∑ i : Fin n, ∑ j : Fin n, (‖X i j‖ + ‖Y i j‖) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_add_le _ _
      _ = (∑ i : Fin n, ∑ j : Fin n, ‖X i j‖) + (∑ i : Fin n, ∑ j : Fin n, ‖Y i j‖) := by
          simp_rw [Finset.sum_add_distrib]
  set C1 : ℝ := matNorm PA * CB + CA * matNorm PB + CA * CB
  have hC1_nn : 0 ≤ C1 := by
    have := matNorm_nonneg PA
    have := matNorm_nonneg PB
    dsimp [C1]; positivity
  set C2 : ℝ := (2 * matNorm (PA * PB) * C1 + C1 * C1) + 1
  have hC2_pos : 0 < C2 := by
    have := matNorm_nonneg (PA * PB)
    have hnn : 0 ≤ 2 * matNorm (PA * PB) * C1 + C1 * C1 := by positivity
    dsimp [C2]; linarith
  have hspec_sq_le : ∀ k : ℕ, 0 < k →
      specRad (((μA ^ k)⁻¹ • A ^ k) * ((μB ^ k)⁻¹ • B ^ k)) ^ 2 ≤ C2 * θ ^ k := by
    intro k hk
    set X := (μA ^ k)⁻¹ • A ^ k
    set Y := (μB ^ k)⁻¹ • B ^ k
    set RA := X - PA
    set RB := Y - PB
    have hRA_le : matNorm RA ≤ CA * θ ^ k :=
      (hRA k hk).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hθA0.le (le_max_left _ _) k) hCA0.le)
    have hRB_le : matNorm RB ≤ CB * θ ^ k :=
      (hRB k hk).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hθB0.le (le_max_right _ _) k) hCB0.le)
    have hX_eq : X = PA + RA := (add_sub_cancel PA X).symm
    have hY_eq : Y = PB + RB := (add_sub_cancel PB Y).symm
    set D := PA * RB + RA * PB + RA * RB
    have hXY : X * Y = PA * PB + D := by
      rw [hX_eq, hY_eq]
      simp only [D, Matrix.add_mul, Matrix.mul_add]
      abel
    have hθ_pow_le1 : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    have hD_le : matNorm D ≤ C1 * θ ^ k := by
      have h1 : matNorm D ≤ matNorm (PA * RB) + matNorm (RA * PB) + matNorm (RA * RB) :=
        (hmat_add (PA * RB + RA * PB) (RA * RB)).trans (add_le_add (hmat_add (PA * RB) (RA * PB)) le_rfl)
      have h2 : matNorm (PA * RB) ≤ matNorm PA * (CB * θ ^ k) :=
        (matNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hRB_le (matNorm_nonneg _))
      have h3 : matNorm (RA * PB) ≤ (CA * θ ^ k) * matNorm PB :=
        (matNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hRA_le (matNorm_nonneg _))
      have h4 : matNorm (RA * RB) ≤ (CA * CB) * θ ^ k := by
        have hm := (matNorm_mul RA RB).trans
          (mul_le_mul hRA_le hRB_le (matNorm_nonneg _) (mul_nonneg hCA0.le (pow_nonneg hθ0.le k)))
        have hsq : θ ^ k * θ ^ k ≤ θ ^ k := by
          simpa using mul_le_mul_of_nonneg_left hθ_pow_le1 (pow_nonneg hθ0.le k)
        calc matNorm (RA * RB) ≤ (CA * θ ^ k) * (CB * θ ^ k) := hm
          _ = (CA * CB) * (θ ^ k * θ ^ k) := by ring
          _ ≤ (CA * CB) * θ ^ k := mul_le_mul_of_nonneg_left hsq (mul_nonneg hCA0.le hCB0.le)
      dsimp only [C1]
      linarith only [h1, h2, h3, h4]
    have hXY2 : (X * Y) ^ 2 = (PA * PB) * D + D * (PA * PB) + D * D := by
      rw [pow_two, hXY]
      simp only [Matrix.add_mul, Matrix.mul_add, hPAPB_sq, zero_add]
      abel
    have hmat_sq : matNorm ((X * Y) ^ 2) ≤ C2 * θ ^ k := by
      rw [hXY2]
      have h1 : matNorm ((PA * PB) * D + D * (PA * PB) + D * D) ≤
          matNorm ((PA * PB) * D) + matNorm (D * (PA * PB)) + matNorm (D * D) :=
        (hmat_add ((PA * PB) * D + D * (PA * PB)) (D * D)).trans
          (add_le_add (hmat_add ((PA * PB) * D) (D * (PA * PB))) le_rfl)
      have h2 : matNorm ((PA * PB) * D) ≤ matNorm (PA * PB) * (C1 * θ ^ k) :=
        (matNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hD_le (matNorm_nonneg _))
      have h3 : matNorm (D * (PA * PB)) ≤ (C1 * θ ^ k) * matNorm (PA * PB) :=
        (matNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hD_le (matNorm_nonneg _))
      have h4 : matNorm (D * D) ≤ (C1 * C1) * θ ^ k := by
        have hm := (matNorm_mul D D).trans
          (mul_le_mul hD_le hD_le (matNorm_nonneg _) (mul_nonneg hC1_nn (pow_nonneg hθ0.le k)))
        have hsq : θ ^ k * θ ^ k ≤ θ ^ k := by
          simpa using mul_le_mul_of_nonneg_left hθ_pow_le1 (pow_nonneg hθ0.le k)
        calc matNorm (D * D) ≤ (C1 * θ ^ k) * (C1 * θ ^ k) := hm
          _ = (C1 * C1) * (θ ^ k * θ ^ k) := by ring
          _ ≤ (C1 * C1) * θ ^ k := mul_le_mul_of_nonneg_left hsq (mul_nonneg hC1_nn hC1_nn)
      have h5 : (2 * matNorm (PA * PB) * C1 + C1 * C1) * θ ^ k ≤ C2 * θ ^ k :=
        mul_le_mul_of_nonneg_right (by dsimp [C2]; linarith) (pow_nonneg hθ0.le k)
      linarith only [h1, h2, h3, h4, h5]
    rw [← specRad_pow (X * Y) (by norm_num : 0 < 2)]
    exact (specRad_le_matNorm _).trans hmat_sq
  -- Take square roots to contradict hlb2!
  set sθ : ℝ := Real.sqrt θ
  have hsθ0 : 0 < sθ := Real.sqrt_pos.mpr hθ0
  have hsθ1 : sθ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hθ0.le hθ1
  set c : ℝ := ((1 + sθ) / 2) * (‖μA‖ * ‖μB‖)
  have hc_lt : c < ‖μA‖ * ‖μB‖ := by
    have hmul := mul_pos hA.1 hB.1
    dsimp [c]; nlinarith
  have hc_pos : 0 < c := by
    have hmul := mul_pos hA.1 hB.1
    dsimp [c]; positivity
  obtain ⟨K₁, hK₁⟩ := hlb2 c hc_pos hc_lt
  have hratio_lt : sθ / ((1 + sθ) / 2) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hlim0 : Tendsto (fun k : ℕ => Real.sqrt C2 * (sθ / ((1 + sθ) / 2)) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hsθ0.le (by linarith))
      hratio_lt).const_mul (Real.sqrt C2)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hlim0) 1 zero_lt_one
  set k : ℕ := max (max K₁ K₂) 1
  have hk_pos : 0 < k := by omega
  have hgt := hK₁ k (le_trans (le_max_left _ _) (le_max_left _ _))
  have hlt1 := hK₂ k (le_trans (le_max_right _ _) (le_max_left _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
  have hspec_eq : specRad (((μA ^ k)⁻¹ • A ^ k) * ((μB ^ k)⁻¹ • B ^ k)) =
      specRad (A ^ k * B ^ k) / (‖μA‖ * ‖μB‖) ^ k := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, specRad_smul, norm_mul, norm_inv, norm_inv,
      norm_pow, norm_pow, mul_pow, ← mul_inv, div_eq_inv_mul]
  have hsq := hspec_sq_le k hk_pos
  rw [hspec_eq] at hsq
  have hsqrt_le : specRad (A ^ k * B ^ k) / (‖μA‖ * ‖μB‖) ^ k ≤ Real.sqrt C2 * sθ ^ k := by
    have h1 := Real.sqrt_le_sqrt hsq
    have hsp : Real.sqrt (θ ^ k) = sθ ^ k := by
      induction k with
      | zero => simp
      | succ m ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hθ0.le m), ih, pow_succ]
    rw [Real.sqrt_sq (div_nonneg (specRad_nonneg _) (pow_nonneg (mul_pos hA.1 hB.1).le k)),
      Real.sqrt_mul hC2_pos.le, hsp] at h1
    exact h1
  have hle_c : specRad (A ^ k * B ^ k) ≤ c ^ k := by
    have hsc : Real.sqrt C2 * sθ ^ k ≤ ((1 + sθ) / 2) ^ k := by
      rw [div_pow] at hlt1
      have h2 : Real.sqrt C2 * sθ ^ k / ((1 + sθ) / 2) ^ k < 1 := by simpa [mul_div_assoc] using hlt1
      exact le_of_lt ((div_lt_one (pow_pos (by linarith) k)).mp h2)
    have hle1 : specRad (A ^ k * B ^ k) / (‖μA‖ * ‖μB‖) ^ k ≤ ((1 + sθ) / 2) ^ k :=
      hsqrt_le.trans hsc
    have hpos_den : 0 < (‖μA‖ * ‖μB‖) ^ k := pow_pos (mul_pos hA.1 hB.1) k
    have h2 := (div_le_iff₀ hpos_den).mp hle1
    simpa [c, mul_pow] using h2
  linarith

/-! ## Section 5.3: Main Theorem -/

private lemma main_prod_lb_real {d : ℕ} (hd : 2 ≤ d)
    {Sn : Set (Matrix (Fin d) (Fin d) ℝ)} {α : ℝ} (hα_pos : 0 < α)
    (hSn_mul : ∀ M ∈ Sn, ∀ N ∈ Sn, M * N ∈ Sn)
    (hSn_ge1 : ∀ M ∈ Sn, 1 ≤ eigenvalueModulus M 0)
    (hSn_comp2 : ∀ M ∈ Sn, specRad (compound2Fin (M.map Complex.ofReal)) = eigenvalueModulus M 0 ^ (-α))
    (r : ℕ) (hr : 0 < r) (g : Fin r → Matrix (Fin d) (Fin d) ℝ) (hg : ∀ i, g i ∈ Sn) :
    (∀ c : ℝ, 0 < c → c < ∏ i : Fin r, eigenvalueModulus (g i) 0 →
      ∃ K : ℕ, ∀ k ≥ K,
        c ^ k < eigenvalueModulus (((List.finRange r).map (fun i => (g i) ^ k)).prod) 0) ∧
    (∀ c : ℝ, 0 < c → c < ∏ i : Fin r, specRad (compound2Fin ((g i).map Complex.ofReal)) →
      ∃ K : ℕ, ∀ k ≥ K,
        c ^ k < specRad (compound2Fin ((((List.finRange r).map (fun i => (g i) ^ k)).prod).map Complex.ofReal))) := by
  let P_prod : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k =>
    ((List.finRange r).map (fun i => (g i) ^ k)).prod
  have hPk_mem : ∀ k : ℕ, 0 < k → P_prod k ∈ Sn := by
    intro k hk
    refine list_prod_mem_of_mul hSn_mul _ ?_ ?_
    · simp only [ne_eq, List.map_eq_nil_iff]
      intro h0; have := congr_arg List.length h0; simp at this; omega
    · intro X hX
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hX
      exact pow_mem_of_mul hSn_mul (hg i) hk
  have hPk_mapC : ∀ k : ℕ, 0 < k →
      (P_prod k).map Complex.ofReal =
      ((List.finRange r).map (fun i => ((g i).map Complex.ofReal) ^ k)).prod := by
    intro k hk
    let mapC : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℂ := fun X => X.map Complex.ofReal
    have hmapC_mul : ∀ X Y, mapC (X * Y) = mapC X * mapC Y := fun X Y =>
      Matrix.map_mul (f := Complex.ofRealHom)
    have hmapC_pow : ∀ X, mapC (X ^ k) = (mapC X) ^ k := fun X =>
      map_pow_of_mul (S := Set.univ) (fun _ _ _ _ => trivial) (fun X _ Y _ => hmapC_mul X Y) trivial hk
    have hne : ((List.finRange r).map (fun i => (g i) ^ k)) ≠ [] := by
      simp only [ne_eq, List.map_eq_nil_iff]
      intro h0; have := congr_arg List.length h0; simp at this; omega
    change mapC ((List.finRange r).map (fun i => (g i) ^ k)).prod = _
    rw [map_list_prod_of_mul (S := Set.univ) (fun _ _ _ _ => trivial)
      (fun X _ Y _ => hmapC_mul X Y) _ hne (fun _ _ => trivial), List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => hmapC_pow (g i)
  have hPk_comp2 : ∀ k : ℕ, 0 < k →
      compound2Fin ((P_prod k).map Complex.ofReal) =
      ((List.finRange r).map (fun i => (compound2Fin ((g i).map Complex.ofReal)) ^ k)).prod := by
    intro k hk
    rw [hPk_mapC k hk]
    have hne : ((List.finRange r).map (fun i => ((g i).map Complex.ofReal) ^ k)) ≠ [] := by
      simp only [ne_eq, List.map_eq_nil_iff]
      intro h0; have := congr_arg List.length h0; simp at this; omega
    rw [map_list_prod_of_mul (S := Set.univ) (fun _ _ _ _ => trivial)
      (fun X _ Y _ => compound2Fin_mul X Y) _ hne (fun _ _ => trivial), List.map_map]
    congr 1
    exact List.map_congr_left fun i _ => compound2Fin_pow _ k
  set L0 : ℝ := ∏ i : Fin r, eigenvalueModulus (g i) 0
  set L2 : ℝ := ∏ i : Fin r, specRad (compound2Fin ((g i).map Complex.ofReal))
  have hL0_pos : 0 < L0 := Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (hSn_ge1 (g i) (hg i))
  have hL2_eq : L2 = L0 ^ (-α) := by
    have hprod_rpow : ∀ (s : Finset (Fin r)),
        (∏ i ∈ s, eigenvalueModulus (g i) 0) ^ (-α) = ∏ i ∈ s, eigenvalueModulus (g i) 0 ^ (-α) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha,
          Real.mul_rpow (lt_of_lt_of_le zero_lt_one (hSn_ge1 (g a) (hg a))).le
            (Finset.prod_nonneg fun i _ => (lt_of_lt_of_le zero_lt_one (hSn_ge1 (g i) (hg i))).le), ih]
    dsimp only [L2, L0]
    rw [hprod_rpow Finset.univ]
    exact Finset.prod_congr rfl fun i _ => hSn_comp2 (g i) (hg i)
  have hL2_pos : 0 < L2 := by rw [hL2_eq]; exact Real.rpow_pos_of_pos hL0_pos _
  constructor
  · intro c hc_pos hc_lt
    have htarget : L2 < c ^ (-α) := by
      rw [hL2_eq]
      exact Real.rpow_lt_rpow_of_neg hc_pos hc_lt (neg_lt_zero.mpr hα_pos)
    let φ₂ : ℝ → ℝ := fun x => ∏ i : Fin r, (specRad (compound2Fin ((g i).map Complex.ofReal)) + x)
    have hφ₂_cont : Continuous φ₂ :=
      continuous_finsetProd _ fun i _ => continuous_const.add continuous_id
    have hφ₂_0 : φ₂ 0 < c ^ (-α) := by simpa [φ₂, L2] using htarget
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hφ₂_cont.continuousAt.eventually (gt_mem_nhds hφ₂_0))
    set ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ
    have hR2_lt : φ₂ ε < c ^ (-α) := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)
    have hR2_pos : 0 < φ₂ ε := Finset.prod_pos fun i _ => by linarith [specRad_nonneg (compound2Fin ((g i).map Complex.ofReal))]
    obtain ⟨C₂, hC2_pos, hC2_le⟩ :=
      exists_list_prod_pow_upper (card_pair2_pos hd) (fun i => compound2Fin ((g i).map Complex.ofReal)) hε_pos
    have hratio_lt : φ₂ ε / c ^ (-α) < 1 := (div_lt_one (Real.rpow_pos_of_pos hc_pos _)).mpr hR2_lt
    have hlim0 : Tendsto (fun k : ℕ => C₂ * (φ₂ ε / c ^ (-α)) ^ k) atTop (nhds 0) := by
      rw [← mul_zero C₂]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hR2_pos.le (Real.rpow_pos_of_pos hc_pos _).le) hratio_lt).const_mul C₂
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim0) 1 zero_lt_one
    refine ⟨max K 1, fun k hk => ?_⟩
    have hk_pos : 0 < k := by omega
    have h1 := hK k (le_trans (le_max_left _ _) hk)
    have hnn1 : 0 ≤ C₂ * (φ₂ ε / c ^ (-α)) ^ k :=
      mul_nonneg hC2_pos.le (pow_nonneg (div_nonneg hR2_pos.le (Real.rpow_pos_of_pos hc_pos _).le) k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn1, div_pow] at h1
    have h2 : C₂ * (φ₂ ε) ^ k < (c ^ (-α)) ^ k := by
      have h' : C₂ * (φ₂ ε) ^ k / (c ^ (-α)) ^ k < 1 := by rwa [mul_div_assoc]
      exact (div_lt_one (pow_pos (Real.rpow_pos_of_pos hc_pos _) k)).mp h'
    have hcomp_lt : eigenvalueModulus (P_prod k) 0 ^ (-α) < (c ^ k) ^ (-α) := by
      rw [← hSn_comp2 (P_prod k) (hPk_mem k hk_pos), hPk_comp2 k hk_pos]
      have hpow_eq : (c ^ (-α)) ^ k = (c ^ k) ^ (-α) := by
        rw [← Real.rpow_natCast (c ^ (-α)) k, ← Real.rpow_mul hc_pos.le,
          ← Real.rpow_natCast c k, ← Real.rpow_mul hc_pos.le, mul_comm]
      rw [← hpow_eq]
      exact (hC2_le k hk_pos).trans_lt h2
    by_contra hle
    push Not at hle
    have hge := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (hSn_ge1 _ (hPk_mem k hk_pos)))
      hle (neg_nonpos.mpr hα_pos.le)
    linarith
  · intro c hc_pos hc_lt
    have hL0_eq : L0 = L2 ^ (-(1 / α)) := by
      rw [hL2_eq, ← Real.rpow_mul hL0_pos.le]
      have hexp : -α * -(1 / α) = 1 := by field_simp [hα_pos.ne']
      rw [hexp, Real.rpow_one]
    have htarget : L0 < c ^ (-(1 / α)) := by
      rw [hL0_eq]
      exact Real.rpow_lt_rpow_of_neg hc_pos hc_lt (neg_lt_zero.mpr (div_pos zero_lt_one hα_pos))
    let φ₀ : ℝ → ℝ := fun x => ∏ i : Fin r, (specRad ((g i).map Complex.ofReal) + x)
    have hφ₀_cont : Continuous φ₀ :=
      continuous_finsetProd _ fun i _ => continuous_const.add continuous_id
    have hφ₀_0 : φ₀ 0 < c ^ (-(1 / α)) := by simpa [φ₀, L0, eigenvalueModulus_zero_eq_specRad] using htarget
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hφ₀_cont.continuousAt.eventually (gt_mem_nhds hφ₀_0))
    set ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ
    have hR0_lt : φ₀ ε < c ^ (-(1 / α)) := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)
    have hR0_pos : 0 < φ₀ ε := Finset.prod_pos fun i _ => by linarith [specRad_nonneg ((g i).map Complex.ofReal)]
    obtain ⟨C₀, hC0_pos, hC0_le⟩ :=
      exists_list_prod_pow_upper (by omega : 0 < d) (fun i => (g i).map Complex.ofReal) hε_pos
    have hratio_lt : φ₀ ε / c ^ (-(1 / α)) < 1 := (div_lt_one (Real.rpow_pos_of_pos hc_pos _)).mpr hR0_lt
    have hlim0 : Tendsto (fun k : ℕ => C₀ * (φ₀ ε / c ^ (-(1 / α))) ^ k) atTop (nhds 0) := by
      rw [← mul_zero C₀]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hR0_pos.le (Real.rpow_pos_of_pos hc_pos _).le) hratio_lt).const_mul C₀
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim0) 1 zero_lt_one
    refine ⟨max K 1, fun k hk => ?_⟩
    have hk_pos : 0 < k := by omega
    have h1 := hK k (le_trans (le_max_left _ _) hk)
    have hnn1 : 0 ≤ C₀ * (φ₀ ε / c ^ (-(1 / α))) ^ k :=
      mul_nonneg hC0_pos.le (pow_nonneg (div_nonneg hR0_pos.le (Real.rpow_pos_of_pos hc_pos _).le) k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn1, div_pow] at h1
    have h2 : C₀ * (φ₀ ε) ^ k < (c ^ (-(1 / α))) ^ k := by
      have h' : C₀ * (φ₀ ε) ^ k / (c ^ (-(1 / α))) ^ k < 1 := by rwa [mul_div_assoc]
      exact (div_lt_one (pow_pos (Real.rpow_pos_of_pos hc_pos _) k)).mp h'
    have hlam_lt : eigenvalueModulus (P_prod k) 0 < (c ^ k) ^ (-(1 / α)) := by
      rw [eigenvalueModulus_zero_eq_specRad, hPk_mapC k hk_pos]
      have hpow_eq : (c ^ (-(1 / α))) ^ k = (c ^ k) ^ (-(1 / α)) := by
        rw [← Real.rpow_natCast (c ^ (-(1 / α))) k, ← Real.rpow_mul hc_pos.le,
          ← Real.rpow_natCast c k, ← Real.rpow_mul hc_pos.le, mul_comm]
      rw [← hpow_eq]
      exact (hC0_le k hk_pos).trans_lt h2
    rw [hSn_comp2 (P_prod k) (hPk_mem k hk_pos)]
    have hck_eq : c ^ k = ((c ^ k) ^ (-(1 / α))) ^ (-α) := by
      rw [← Real.rpow_mul (pow_pos hc_pos k).le]
      have hexp : -(1 / α) * -α = 1 := by field_simp [hα_pos.ne']
      rw [hexp, Real.rpow_one]
    rw [hck_eq]
    exact Real.rpow_lt_rpow_of_neg (lt_of_lt_of_le zero_lt_one (hSn_ge1 _ (hPk_mem k hk_pos)))
      hlam_lt (neg_lt_zero.mpr hα_pos)

private lemma main_extract_pi {d : ℕ} (hd : 2 ≤ d)
    {Sn : Set (Matrix (Fin d) (Fin d) ℝ)} {α : ℝ} (hα_pos : 0 < α)
    (hSn_mul : ∀ M ∈ Sn, ∀ N ∈ Sn, M * N ∈ Sn)
    (hSn_det : ∀ M ∈ Sn, M.det ≠ 0)
    (hSn_ge1 : ∀ M ∈ Sn, 1 ≤ eigenvalueModulus M 0)
    (hSn_comp2 : ∀ M ∈ Sn, specRad (compound2Fin (M.map Complex.ofReal)) = eigenvalueModulus M 0 ^ (-α)) :
    ∃ (m₁ : ℕ) (π : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m₁) (Fin m₁) ℂ),
      0 < m₁ ∧ IsIrred (π '' Sn) ∧
      (∀ A ∈ Sn, ∀ B ∈ Sn, π (A * B) = π A * π B) ∧
      (∀ M ∈ Sn, (π M).charpoly ∣ (M.map Complex.ofReal).charpoly) ∧
      (∀ M ∈ Sn, specRad (π M) = eigenvalueModulus M 0) ∧
      (∀ M ∈ Sn, (π M).det ≠ 0) := by
  let mapC : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℂ := fun X => X.map Complex.ofReal
  have hmapC_mul : ∀ X Y, mapC (X * Y) = mapC X * mapC Y := fun X Y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have hS1_irred : ∃ (m₁ : ℕ) (π₀ : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin m₁) (Fin m₁) ℂ),
      0 < m₁ ∧ IsIrred (π₀ '' (mapC '' Sn)) ∧
      (∀ A ∈ mapC '' Sn, ∀ B ∈ mapC '' Sn, π₀ (A * B) = π₀ A * π₀ B) ∧
      (∀ M ∈ mapC '' Sn, (π₀ M).charpoly ∣ M.charpoly) ∧
      (∀ M ∈ mapC '' Sn, specRad (π₀ M) = specRad M) := by
    refine exists_dominant_irred (by omega : 0 < d) ?_ ?_ ?_
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      exact ⟨A * B, hSn_mul A hA B hB, hmapC_mul A B⟩
    · rintro _ ⟨M, hM, rfl⟩
      exact lt_of_lt_of_le zero_lt_one (hSn_ge1 M hM)
    · intro r hr gC hgC c hc_pos hc_lt
      have hex : ∀ i : Fin r, ∃ M ∈ Sn, mapC M = gC i := fun i => hgC i
      choose g hg_Sn hg_eq using hex
      have hlt' : c < ∏ i : Fin r, eigenvalueModulus (g i) 0 := by
        simpa only [eigenvalueModulus_zero_eq_specRad, mapC, hg_eq] using hc_lt
      obtain ⟨K, hK⟩ := (main_prod_lb_real hd hα_pos hSn_mul hSn_ge1 hSn_comp2 r hr g hg_Sn).1 c hc_pos hlt'
      refine ⟨max K 1, fun k hk => ?_⟩
      have hk_pos : 0 < k := by omega
      have hlt_k := hK k (le_trans (le_max_left _ _) hk)
      have hprod_eq : mapC (((List.finRange r).map (fun i => (g i) ^ k)).prod) =
          ((List.finRange r).map (fun i => (gC i) ^ k)).prod := by
        have hne : ((List.finRange r).map (fun i => (g i) ^ k)) ≠ [] := by
          simp only [ne_eq, List.map_eq_nil_iff]
          intro h0; have := congr_arg List.length h0; simp at this; omega
        rw [map_list_prod_of_mul (S := Set.univ) (fun _ _ _ _ => trivial)
          (fun X _ Y _ => hmapC_mul X Y) _ hne (fun _ _ => trivial), List.map_map]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        dsimp only [Function.comp_apply]
        rw [map_pow_of_mul (S := Set.univ) (fun _ _ _ _ => trivial)
          (fun X _ Y _ => hmapC_mul X Y) trivial hk_pos, hg_eq i]
      rw [eigenvalueModulus_zero_eq_specRad] at hlt_k
      rwa [← hprod_eq]
  obtain ⟨m₁, π₀, hm1, hπ_irr0, hπ_mul0, hπ_dvd0, hπ_spec0⟩ := hS1_irred
  refine ⟨m₁, fun M => π₀ (mapC M), hm1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun M => π₀ (mapC M)) '' Sn = π₀ '' (mapC '' Sn) from Set.image_comp _ _ _]
    exact hπ_irr0
  · intro A hA B hB; dsimp only; rw [hmapC_mul, hπ_mul0 _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩]
  · intro M hM; exact hπ_dvd0 (mapC M) ⟨M, hM, rfl⟩
  · intro M hM; exact hπ_spec0 (mapC M) ⟨M, hM, rfl⟩
  · intro M hM
    have hMdet : (mapC M).det ≠ 0 := by
      have hc : (mapC M).det = (M.det : ℂ) := (RingHom.map_det Complex.ofRealHom M).symm
      rw [hc]; exact Complex.ofReal_ne_zero.mpr (hSn_det M hM)
    exact det_ne_zero_of_dvd_charpoly hMdet (hπ_dvd0 (mapC M) ⟨M, hM, rfl⟩)

private lemma main_extract_sigma {d : ℕ} (hd : 2 ≤ d)
    {Sn : Set (Matrix (Fin d) (Fin d) ℝ)} {α : ℝ} (hα_pos : 0 < α)
    (hSn_mul : ∀ M ∈ Sn, ∀ N ∈ Sn, M * N ∈ Sn)
    (hSn_det : ∀ M ∈ Sn, M.det ≠ 0)
    (hSn_ge1 : ∀ M ∈ Sn, 1 ≤ eigenvalueModulus M 0)
    (hSn_comp2 : ∀ M ∈ Sn, specRad (compound2Fin (M.map Complex.ofReal)) = eigenvalueModulus M 0 ^ (-α)) :
    ∃ (m₂ : ℕ) (σ : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m₂) (Fin m₂) ℂ),
      0 < m₂ ∧ IsIrred (σ '' Sn) ∧
      (∀ A ∈ Sn, ∀ B ∈ Sn, σ (A * B) = σ A * σ B) ∧
      (∀ M ∈ Sn, specRad (σ M) = eigenvalueModulus M 0 ^ (-α)) ∧
      (∀ M ∈ Sn, (σ M).det ≠ 0) := by
  let mapC2 : Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin (Fintype.card (Pair2 d))) (Fin (Fintype.card (Pair2 d))) ℂ :=
    fun X => compound2Fin (X.map Complex.ofReal)
  have hmapC2_mul : ∀ X Y, mapC2 (X * Y) = mapC2 X * mapC2 Y := fun X Y => by
    dsimp only [mapC2]; rw [map_ofReal_mul, compound2Fin_mul]
  have hS2_irred : ∃ (m₂ : ℕ) (σ₀ : Matrix (Fin (Fintype.card (Pair2 d))) (Fin (Fintype.card (Pair2 d))) ℂ →
      Matrix (Fin m₂) (Fin m₂) ℂ),
      0 < m₂ ∧ IsIrred (σ₀ '' (mapC2 '' Sn)) ∧
      (∀ A ∈ mapC2 '' Sn, ∀ B ∈ mapC2 '' Sn, σ₀ (A * B) = σ₀ A * σ₀ B) ∧
      (∀ M ∈ mapC2 '' Sn, (σ₀ M).charpoly ∣ M.charpoly) ∧
      (∀ M ∈ mapC2 '' Sn, specRad (σ₀ M) = specRad M) := by
    refine exists_dominant_irred (card_pair2_pos hd) ?_ ?_ ?_
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      exact ⟨A * B, hSn_mul A hA B hB, hmapC2_mul A B⟩
    · rintro _ ⟨M, hM, rfl⟩
      rw [show specRad (mapC2 M) = eigenvalueModulus M 0 ^ (-α) from hSn_comp2 M hM]
      exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hSn_ge1 M hM)) _
    · intro r hr gC hgC c hc_pos hc_lt
      have hex : ∀ i : Fin r, ∃ M ∈ Sn, mapC2 M = gC i := fun i => hgC i
      choose g hg_Sn hg_eq using hex
      have hlt' : c < ∏ i : Fin r, specRad (compound2Fin ((g i).map Complex.ofReal)) := by
        simpa only [mapC2, hg_eq] using hc_lt
      obtain ⟨K, hK⟩ := (main_prod_lb_real hd hα_pos hSn_mul hSn_ge1 hSn_comp2 r hr g hg_Sn).2 c hc_pos hlt'
      refine ⟨max K 1, fun k hk => ?_⟩
      have hk_pos : 0 < k := by omega
      have hlt_k := hK k (le_trans (le_max_left _ _) hk)
      have hprod_eq : mapC2 (((List.finRange r).map (fun i => (g i) ^ k)).prod) =
          ((List.finRange r).map (fun i => (gC i) ^ k)).prod := by
        have hne : ((List.finRange r).map (fun i => (g i) ^ k)) ≠ [] := by
          simp only [ne_eq, List.map_eq_nil_iff]
          intro h0; have := congr_arg List.length h0; simp at this; omega
        rw [map_list_prod_of_mul (S := Set.univ) (fun _ _ _ _ => trivial)
          (fun X _ Y _ => hmapC2_mul X Y) _ hne (fun _ _ => trivial), List.map_map]
        congr 1
        refine List.map_congr_left fun i _ => ?_
        dsimp only [Function.comp_apply]
        rw [map_pow_of_mul (S := Set.univ) (fun _ _ _ _ => trivial)
          (fun X _ Y _ => hmapC2_mul X Y) trivial hk_pos, hg_eq i]
      rwa [← hprod_eq]
  obtain ⟨m₂, σ₀, hm2, hσ_irr0, hσ_mul0, hσ_dvd0, hσ_spec0⟩ := hS2_irred
  refine ⟨m₂, fun M => σ₀ (mapC2 M), hm2, ?_, ?_, ?_, ?_⟩
  · rw [show (fun M => σ₀ (mapC2 M)) '' Sn = σ₀ '' (mapC2 '' Sn) from Set.image_comp _ _ _]
    exact hσ_irr0
  · intro A hA B hB; dsimp only; rw [hmapC2_mul, hσ_mul0 _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩]
  · intro M hM; rw [hσ_spec0 (mapC2 M) ⟨M, hM, rfl⟩]; exact hSn_comp2 M hM
  · intro M hM
    exact det_ne_zero_of_dvd_charpoly (det_compound2Fin_ne_zero (hSn_det M hM))
      (hσ_dvd0 (mapC2 M) ⟨M, hM, rfl⟩)

private lemma main_step3_key_identity {d m₁ m₂ : ℕ} (hd : 2 ≤ d) (hm1 : 0 < m₁) (hm2 : 0 < m₂)
    {Sn : Set (Matrix (Fin d) (Fin d) ℝ)} {t α : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hα_pos : 0 < α)
    (hSn_mul : ∀ M ∈ Sn, ∀ N ∈ Sn, M * N ∈ Sn)
    (hSn_det : ∀ M ∈ Sn, M.det ≠ 0)
    (hSn_ge1 : ∀ M ∈ Sn, 1 ≤ eigenvalueModulus M 0)
    (hSn_lam1 : ∀ M ∈ Sn, eigenvalueModulus M 1 = eigenvalueModulus M 0 ^ (-(1 / t)))
    (hSn_comp2 : ∀ M ∈ Sn, specRad (compound2Fin (M.map Complex.ofReal)) = eigenvalueModulus M 0 ^ (-α))
    {π : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m₁) (Fin m₁) ℂ}
    {σ : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m₂) (Fin m₂) ℂ}
    (hσ_irr : IsIrred (σ '' Sn)) (hσ_nz : ∃ X ∈ σ '' Sn, X ≠ 0)
    (hπ_mul : ∀ A ∈ Sn, ∀ B ∈ Sn, π (A * B) = π A * π B)
    (hσ_mul : ∀ A ∈ Sn, ∀ B ∈ Sn, σ (A * B) = σ A * σ B)
    (hπ_dvd : ∀ M ∈ Sn, (π M).charpoly ∣ (M.map Complex.ofReal).charpoly)
    (hπ_spec : ∀ M ∈ Sn, specRad (π M) = eigenvalueModulus M 0)
    (hσ_spec : ∀ M ∈ Sn, specRad (σ M) = eigenvalueModulus M 0 ^ (-α))
    (hπ_det : ∀ M ∈ Sn, (π M).det ≠ 0) (hσ_det : ∀ M ∈ Sn, (σ M).det ≠ 0)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ∈ Sn) {μA : ℂ}
    (hμA_norm : ‖μA‖ = eigenvalueModulus A 0) (hA_gt1 : 1 < eigenvalueModulus A 0)
    (hA_top : HasSimpleTopEig (π A) μA)
    (hA_sub : ∀ ν ∈ (π A).charpoly.roots, ν ≠ μA → ‖ν‖ ≤ eigenvalueModulus A 1) :
    (∀ M ∈ Sn, (simpleTopProj (π A) μA * π M).trace ≠ 0 ∧
      Tendsto (fun k : ℕ => eigenvalueModulus (A ^ k * M) 0 / eigenvalueModulus A 0 ^ k)
        atTop (nhds ‖(simpleTopProj (π A) μA * π M).trace‖)) ∧
    (∀ B ∈ Sn, 1 < eigenvalueModulus B 0 →
      ‖(simpleTopProj (π A) μA * π B).trace‖ = eigenvalueModulus B 0) := by
  have hπ_pow : ∀ M ∈ Sn, ∀ k : ℕ, 0 < k → π (M ^ k) = (π M) ^ k :=
    fun M hM k hk => map_pow_of_mul hSn_mul hπ_mul hM hk
  have hσ_pow : ∀ M ∈ Sn, ∀ k : ℕ, 0 < k → σ (M ^ k) = (σ M) ^ k :=
    fun M hM k hk => map_pow_of_mul hSn_mul hσ_mul hM hk
  set PA := simpleTopProj (π A) μA
  have hA_lam1_pos : 0 < eigenvalueModulus A 1 :=
    eigenvalueModulus_pos_of_det_ne_zero (hSn_det A hA) (by omega)
  have hμr_lt1 : ‖μA‖ * eigenvalueModulus A 1 < 1 := by
    rw [hμA_norm, hSn_lam1 A hA]
    conv_lhs => lhs; rw [← Real.rpow_one (eigenvalueModulus A 0)]
    rw [← Real.rpow_add (by linarith)]
    have hexp_neg : 1 + -(1 / t) < 0 := by
      have h1 : 1 < 1 / t := (one_lt_div ht0).mpr ht1
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hA_gt1 hexp_neg
  have hnonvan_lim : ∀ M ∈ Sn, (PA * π M).trace ≠ 0 ∧
      Tendsto (fun k : ℕ => eigenvalueModulus (A ^ k * M) 0 / eigenvalueModulus A 0 ^ k)
        atTop (nhds ‖(PA * π M).trace‖) := by
    intro M hM
    have hne : (PA * π M).trace ≠ 0 := by
      refine trace_simpleTopProj_mul_ne_zero hA_top (by linarith) hA_lam1_pos hμr_lt1 hA_sub ?_
      intro k hk
      rw [← hπ_pow A hA k hk, ← hπ_mul _ (pow_mem_of_mul hSn_mul hA hk) M hM,
        hπ_spec _ (hSn_mul _ (pow_mem_of_mul hSn_mul hA hk) M hM)]
      exact hSn_ge1 _ (hSn_mul _ (pow_mem_of_mul hSn_mul hA hk) M hM)
    refine ⟨hne, ?_⟩
    have hmat_lim : Tendsto (fun k : ℕ => ((μA ^ k)⁻¹ • (π A) ^ k) * π M)
        atTop (nhds (PA * π M)) :=
      (tendsto_pow_div_topEig hA_top).mul tendsto_const_nhds
    have hspec_lim := specRad_tendsto hmat_lim
    rw [specRad_simpleTopProj_mul hA_top (π M)] at hspec_lim
    refine hspec_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Matrix.smul_mul, specRad_smul, norm_inv, norm_pow, hμA_norm,
      ← hπ_pow A hA k hk, ← hπ_mul _ (pow_mem_of_mul hSn_mul hA hk) M hM,
      hπ_spec _ (hSn_mul _ (pow_mem_of_mul hSn_mul hA hk) M hM), div_eq_inv_mul]
  refine ⟨hnonvan_lim, ?_⟩
  set ρA2 : ℝ := specRad (σ A)
  have hρA2_pos : 0 < ρA2 := by
    dsimp only [ρA2]; rw [hσ_spec A hA]; exact Real.rpow_pos_of_pos (by linarith) _
  set TA : Matrix (Fin m₂) (Fin m₂) ℂ := ((ρA2 : ℂ)⁻¹) • σ A
  have hTA_spec : specRad TA = 1 := by
    dsimp only [TA]
    rw [specRad_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρA2_pos.le,
      inv_mul_cancel₀ hρA2_pos.ne']
  have hTA_lim : ∀ M ∈ Sn, Tendsto (fun k : ℕ => specRad (TA ^ k * σ M))
      atTop (nhds (‖(PA * π M).trace‖ ^ (-α))) := by
    intro M hM
    have ⟨hne, hlim⟩ := hnonvan_lim M hM
    have hcont : ContinuousAt (fun x : ℝ => x ^ (-α)) ‖(PA * π M).trace‖ :=
      Real.continuousAt_rpow_const _ _ (Or.inl (norm_pos_iff.mpr hne).ne')
    have hcomp := hcont.tendsto.comp hlim
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    dsimp only [TA]
    rw [smul_pow, Matrix.smul_mul, specRad_smul, norm_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hρA2_pos.le, ← hσ_pow A hA k hk,
      ← hσ_mul _ (pow_mem_of_mul hSn_mul hA hk) M hM,
      hσ_spec _ (hSn_mul _ (pow_mem_of_mul hSn_mul hA hk) M hM),
      show ρA2 = eigenvalueModulus A 0 ^ (-α) from hσ_spec A hA]
    have hpos1 : 0 < eigenvalueModulus (A ^ k * M) 0 :=
      lt_of_lt_of_le zero_lt_one (hSn_ge1 _ (hSn_mul _ (pow_mem_of_mul hSn_mul hA hk) M hM))
    have hpos2 : 0 < eigenvalueModulus A 0 ^ k := pow_pos (by linarith) k
    dsimp only [Function.comp_apply]
    rw [Real.div_rpow hpos1.le hpos2.le, div_eq_inv_mul]
    congr 1
    rw [inv_pow]
    congr 1
    rw [← Real.rpow_natCast (eigenvalueModulus A 0 ^ (-α)) k, ← Real.rpow_mul (by linarith),
      ← Real.rpow_natCast (eigenvalueModulus A 0) k, ← Real.rpow_mul (by linarith), mul_comm]
  have hTA_tr_bdd : ∀ X ∈ σ '' Sn, ∃ C : ℝ, ∀ k : ℕ, 0 < k → ‖(TA ^ k * X).trace‖ ≤ C := by
    rintro _ ⟨M, hM, rfl⟩
    have hbdd := Metric.isBounded_range_of_tendsto _ (hTA_lim M hM)
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
    refine ⟨(m₂ : ℝ) * R, fun k _ => ?_⟩
    have h1 := norm_trace_le_mul_specRad (TA ^ k * σ M)
    have h2 : specRad (TA ^ k * σ M) ≤ R := by
      have hm := hR ⟨k, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (specRad_nonneg _)] at hm
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m₂))
  have hσS_mul : ∀ X ∈ σ '' Sn, ∀ Y ∈ σ '' Sn, X * Y ∈ σ '' Sn := by
    rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩
    exact ⟨M * N, hSn_mul M hM N hN, hσ_mul M hM N hN⟩
  have hTA_bdd := bounded_pow_of_irred_trace_bounded hσ_nz hσS_mul hσ_irr TA hTA_tr_bdd
  obtain ⟨P_lim, dk, _, _, hdk_top, hTA_dk⟩ := exists_torus_limit_proj hm2 TA hTA_spec hTA_bdd
  have hPlim_spec : ∀ M ∈ Sn, specRad (P_lim * σ M) = ‖(PA * π M).trace‖ ^ (-α) := by
    intro M hM
    have h1 := specRad_tendsto (hTA_dk.mul (tendsto_const_nhds (x := σ M)))
    have h2 := (hTA_lim M hM).comp hdk_top
    exact tendsto_nhds_unique h1 h2
  intro B hB hB_gt1
  have hB_lt : eigenvalueModulus B 1 < eigenvalueModulus B 0 := by
    rw [hSn_lam1 B hB]
    have h1 : eigenvalueModulus B 0 ^ (-(1 / t)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hB_gt1 (neg_lt_zero.mpr (div_pos zero_lt_one ht0))
    linarith
  obtain ⟨μB, hμB_norm, hB_top, _⟩ :=
    hasSimpleTopEig_of_mod_gt hd hm1 (hSn_det B hB) hB_lt (hπ_dvd B hB) (hπ_spec B hB)
  have hc0_ne : (PA * simpleTopProj (π B) μB).trace ≠ 0 := by
    refine trace_proj_mul_proj_ne_zero hA_top hB_top fun c hc_pos hc_lt => ?_
    let g2 : Fin 2 → Matrix (Fin d) (Fin d) ℝ := fun i => if i = 0 then A else B
    have hg2 : ∀ i : Fin 2, g2 i ∈ Sn := fun i => by fin_cases i <;> simp [g2, hA, hB]
    have hprod_eq : ∏ i : Fin 2, eigenvalueModulus (g2 i) 0 = ‖μA‖ * ‖μB‖ := by
      rw [Fin.prod_univ_two]; simp [g2, hμA_norm, hμB_norm]
    obtain ⟨K, hK⟩ := (main_prod_lb_real hd hα_pos hSn_mul hSn_ge1 hSn_comp2 2 (by norm_num) g2 hg2).1
      c hc_pos (hprod_eq ▸ hc_lt)
    refine ⟨max K 1, fun k hk => ?_⟩
    have hk_pos : 0 < k := by omega
    have hlt_k := hK k (le_trans (le_max_left _ _) hk)
    have hlist : ((List.finRange 2).map (fun i => (g2 i) ^ k)).prod = A ^ k * B ^ k := by
      simp [List.finRange_succ, g2]
    rw [hlist, ← hπ_spec _ (hSn_mul _ (pow_mem_of_mul hSn_mul hA hk_pos) _
      (pow_mem_of_mul hSn_mul hB hk_pos)),
      hπ_mul _ (pow_mem_of_mul hSn_mul hA hk_pos) _ (pow_mem_of_mul hSn_mul hB hk_pos),
      hπ_pow A hA k hk_pos, hπ_pow B hB k hk_pos] at hlt_k
    exact hlt_k
  have hkey := norm_trace_proj_eq_specRad hm1 hm2 hα_pos (simpleTopProj_trace hA_top) hB_top
    (hπ_det B hB) (hσ_det B hB) hc0_ne (by rw [hσ_spec B hB, hμB_norm]) (fun m hm => by
      have hBm : B ^ m ∈ Sn := pow_mem_of_mul hSn_mul hB hm
      rw [← hπ_pow B hB m hm, ← hσ_pow B hB m hm]
      exact ⟨(hnonvan_lim (B ^ m) hBm).1, hPlim_spec (B ^ m) hBm⟩)
  rwa [hμB_norm] at hkey

private lemma main_step4_mult_on_Sn {d m₁ : ℕ} (hd : 2 ≤ d) (hm1 : 0 < m₁)
    {Sn : Set (Matrix (Fin d) (Fin d) ℝ)} {t α : ℝ} (ht0 : 0 < t) (hα_pos : 0 < α)
    (hSn_mul : ∀ M ∈ Sn, ∀ N ∈ Sn, M * N ∈ Sn)
    (hSn_det : ∀ M ∈ Sn, M.det ≠ 0)
    (hSn_ge1 : ∀ M ∈ Sn, 1 ≤ eigenvalueModulus M 0)
    (hSn_lam1 : ∀ M ∈ Sn, eigenvalueModulus M 1 = eigenvalueModulus M 0 ^ (-(1 / t)))
    (hSn_comp2 : ∀ M ∈ Sn, specRad (compound2Fin (M.map Complex.ofReal)) = eigenvalueModulus M 0 ^ (-α))
    {π : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin m₁) (Fin m₁) ℂ}
    (hπ_mul : ∀ A ∈ Sn, ∀ B ∈ Sn, π (A * B) = π A * π B)
    (hπ_dvd : ∀ M ∈ Sn, (π M).charpoly ∣ (M.map Complex.ofReal).charpoly)
    (hπ_spec : ∀ M ∈ Sn, specRad (π M) = eigenvalueModulus M 0)
    (hstep3 : ∀ A ∈ Sn, ∀ μA : ℂ, ‖μA‖ = eigenvalueModulus A 0 → 1 < eigenvalueModulus A 0 →
      HasSimpleTopEig (π A) μA →
      (∀ ν ∈ (π A).charpoly.roots, ν ≠ μA → ‖ν‖ ≤ eigenvalueModulus A 1) →
      (∀ M ∈ Sn, (simpleTopProj (π A) μA * π M).trace ≠ 0 ∧
        Tendsto (fun k : ℕ => eigenvalueModulus (A ^ k * M) 0 / eigenvalueModulus A 0 ^ k)
          atTop (nhds ‖(simpleTopProj (π A) μA * π M).trace‖)) ∧
      (∀ B ∈ Sn, 1 < eigenvalueModulus B 0 →
        ‖(simpleTopProj (π A) μA * π B).trace‖ = eigenvalueModulus B 0))
    {A₀ : Matrix (Fin d) (Fin d) ℝ} (hA0_Sn : A₀ ∈ Sn) (hA0_gt1 : 1 < eigenvalueModulus A₀ 0) :
    ∀ M ∈ Sn, ∀ N ∈ Sn, eigenvalueModulus (M * N) 0 = eigenvalueModulus M 0 * eigenvalueModulus N 0 := by
  have hπ_pow : ∀ M ∈ Sn, ∀ k : ℕ, 0 < k → π (M ^ k) = (π M) ^ k :=
    fun M hM k hk => map_pow_of_mul hSn_mul hπ_mul hM hk
  have hex_top : ∀ A ∈ Sn, 1 < eigenvalueModulus A 0 →
      ∃ μ : ℂ, ‖μ‖ = eigenvalueModulus A 0 ∧ HasSimpleTopEig (π A) μ ∧
        ∀ ν ∈ (π A).charpoly.roots, ν ≠ μ → ‖ν‖ ≤ eigenvalueModulus A 1 := by
    intro A hA hgt1
    have hlt : eigenvalueModulus A 1 < eigenvalueModulus A 0 := by
      rw [hSn_lam1 A hA]
      have h1 : eigenvalueModulus A 0 ^ (-(1 / t)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hgt1 (neg_lt_zero.mpr (div_pos zero_lt_one ht0))
      linarith
    exact hasSimpleTopEig_of_mod_gt hd hm1 (hSn_det A hA) hlt (hπ_dvd A hA) (hπ_spec A hA)
  obtain ⟨μ₀, hμ0_norm, hA0_top, hA0_sub⟩ := hex_top A₀ hA0_Sn hA0_gt1
  set P₀ := simpleTopProj (π A₀) μ₀
  have ⟨hA0_lim, hA0_key⟩ := hstep3 A₀ hA0_Sn μ₀ hμ0_norm hA0_gt1 hA0_top hA0_sub
  let φ : Matrix (Fin d) (Fin d) ℝ → ℝ := fun M => ‖(P₀ * π M).trace‖
  have hφ_pos : ∀ M ∈ Sn, 0 < φ M := fun M hM => norm_pos_iff.mpr (hA0_lim M hM).1
  have hφ_eq_gt1 : ∀ M ∈ Sn, 1 < eigenvalueModulus M 0 → φ M = eigenvalueModulus M 0 :=
    fun M hM hgt1 => hA0_key M hM hgt1
  have hP0_pow_right : ∀ k : ℕ, (π A₀) ^ k * P₀ = μ₀ ^ k • P₀ := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, mul_simpleTopProj_eq hA0_top,
        smul_smul, mul_comm, pow_succ']
  have hφ_mul_A0_right : ∀ M ∈ Sn, ∀ k : ℕ, 0 < k →
      φ (M * A₀ ^ k) = eigenvalueModulus A₀ 0 ^ k * φ M := by
    intro M hM k hk
    dsimp only [φ]
    rw [hπ_mul M hM _ (pow_mem_of_mul hSn_mul hA0_Sn hk), hπ_pow A₀ hA0_Sn k hk,
      Matrix.trace_mul_comm, Matrix.mul_assoc, hP0_pow_right k,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, norm_smul, norm_pow, hμ0_norm]
  have hφ_mul_gt1 : ∀ M ∈ Sn, ∀ N ∈ Sn, 1 < eigenvalueModulus N 0 → φ (M * N) = φ M * φ N := by
    intro M hM N hN hN_gt1
    have hlim_Ak : Tendsto (fun k : ℕ => eigenvalueModulus (A₀ ^ k * M) 0) atTop atTop := by
      have hratio := (hA0_lim M hM).2
      have hpow_top : Tendsto (fun k : ℕ => eigenvalueModulus A₀ 0 ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hA0_gt1
      have hmul_top : Tendsto (fun k : ℕ =>
          (eigenvalueModulus (A₀ ^ k * M) 0 / eigenvalueModulus A₀ 0 ^ k) *
            eigenvalueModulus A₀ 0 ^ k) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop (hφ_pos M hM) hratio hpow_top
      refine hmul_top.congr fun k => ?_
      exact div_mul_cancel₀ _ (pow_ne_zero k (by linarith))
    have hev_gt1 : ∀ᶠ k : ℕ in atTop, 1 < eigenvalueModulus (A₀ ^ k * M) 0 :=
      hlim_Ak.eventually (Filter.eventually_gt_atTop 1)
    have hAk_mem : ∀ k : ℕ, 1 ≤ k → A₀ ^ k * M ∈ Sn := fun k hk =>
      hSn_mul _ (pow_mem_of_mul hSn_mul hA0_Sn hk) M hM
    let Xseq : ℕ → Matrix (Fin m₁) (Fin m₁) ℂ := fun k =>
      ((μ₀ ^ k)⁻¹ • (π A₀) ^ k) * π M
    have hXseq_lim : Tendsto Xseq atTop (nhds (P₀ * π M)) :=
      (tendsto_pow_div_topEig hA0_top).mul tendsto_const_nhds
    have hR_top := hasSimpleTopEig_simpleTopProj_mul hA0_top (π M) (hA0_lim M hM).1
    have hex_μs : ∀ k : ℕ, ∃ ν : ℂ,
        (1 ≤ k ∧ 1 < eigenvalueModulus (A₀ ^ k * M) 0) →
        HasSimpleTopEig (Xseq k) ν ∧
        ‖(simpleTopProj (Xseq k) ν * π N).trace‖ = eigenvalueModulus N 0 := by
      intro k
      by_cases hcond : 1 ≤ k ∧ 1 < eigenvalueModulus (A₀ ^ k * M) 0
      · obtain ⟨μk, hμk_norm, hμk_top, hμk_sub⟩ := hex_top (A₀ ^ k * M) (hAk_mem k hcond.1) hcond.2
        have hμ0k_ne : (μ₀ ^ k)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero k (norm_pos_iff.mp hA0_top.1))
        have hXeq : Xseq k = (μ₀ ^ k)⁻¹ • π (A₀ ^ k * M) := by
          dsimp only [Xseq]
          rw [Matrix.smul_mul, ← hπ_pow A₀ hA0_Sn k hcond.1,
            ← hπ_mul _ (pow_mem_of_mul hSn_mul hA0_Sn hcond.1) M hM]
        have ⟨hsmul_top, hsmul_proj⟩ := simpleTopProj_smul hμ0k_ne hμk_top
        have hkey_k := (hstep3 (A₀ ^ k * M) (hAk_mem k hcond.1) μk hμk_norm hcond.2 hμk_top hμk_sub).2
          N hN hN_gt1
        refine ⟨(μ₀ ^ k)⁻¹ * μk, fun _ => ?_⟩
        rw [hXeq, hsmul_proj]
        exact ⟨hsmul_top, hkey_k⟩
      · exact ⟨0, fun h => absurd h hcond⟩
    choose νs hνs using hex_μs
    have hνs_ev : ∀ᶠ k : ℕ in atTop, HasSimpleTopEig (Xseq k) (νs k) := by
      filter_upwards [eventually_ge_atTop 1, hev_gt1] with k hk1 hk2
      exact (hνs k ⟨hk1, hk2⟩).1
    have hproj_lim := (tendsto_simpleTopProj hXseq_lim hR_top.1 hνs_ev).2
    rw [hR_top.2] at hproj_lim
    have htr_lim : Tendsto (fun k : ℕ => ‖(simpleTopProj (Xseq k) (νs k) * π N).trace‖)
        atTop (nhds ‖(((P₀ * π M).trace)⁻¹ • (P₀ * π M) * π N).trace‖) := by
      have hmul_lim := hproj_lim.mul (tendsto_const_nhds (x := π N))
      have htr_cont : Continuous (fun X : Matrix (Fin m₁) (Fin m₁) ℂ => X.trace) :=
        continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact (htr_cont.continuousAt.tendsto.comp hmul_lim).norm
    have hconst_ev : ∀ᶠ k : ℕ in atTop,
        ‖(simpleTopProj (Xseq k) (νs k) * π N).trace‖ = eigenvalueModulus N 0 := by
      filter_upwards [eventually_ge_atTop 1, hev_gt1] with k hk1 hk2
      exact (hνs k ⟨hk1, hk2⟩).2
    have hlim_eq : ‖(((P₀ * π M).trace)⁻¹ • (P₀ * π M) * π N).trace‖ = eigenvalueModulus N 0 :=
      tendsto_nhds_unique htr_lim (tendsto_const_nhds.congr' (hconst_ev.mono fun _ h => h.symm))
    rw [Matrix.smul_mul, Matrix.trace_smul, norm_smul, norm_inv, Matrix.mul_assoc,
      ← hπ_mul M hM N hN] at hlim_eq
    have hφN : φ N = eigenvalueModulus N 0 := hφ_eq_gt1 N hN hN_gt1
    change (φ M)⁻¹ * φ (M * N) = eigenvalueModulus N 0 at hlim_eq
    rw [← hφN] at hlim_eq
    calc φ (M * N) = φ M * ((φ M)⁻¹ * φ (M * N)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hφ_pos M hM).ne', one_mul]
      _ = φ M * φ N := by rw [hlim_eq]
  have hφ_mul_all : ∀ M ∈ Sn, ∀ N ∈ Sn, φ (M * N) = φ M * φ N := by
    intro M hM N hN
    have hlim_Nk : Tendsto (fun k : ℕ => eigenvalueModulus (N * A₀ ^ k) 0) atTop atTop := by
      have hcomm_eq : ∀ k : ℕ, eigenvalueModulus (N * A₀ ^ k) 0 = eigenvalueModulus (A₀ ^ k * N) 0 := by
        intro k
        rw [eigenvalueModulus_zero_eq_specRad, eigenvalueModulus_zero_eq_specRad,
          map_ofReal_mul, map_ofReal_mul]
        exact specRad_mul_comm _ _
      simp_rw [hcomm_eq]
      have hratio := (hA0_lim N hN).2
      have hpow_top : Tendsto (fun k : ℕ => eigenvalueModulus A₀ 0 ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hA0_gt1
      have hmul_top := Filter.Tendsto.pos_mul_atTop (hφ_pos N hN) hratio hpow_top
      refine hmul_top.congr fun k => div_mul_cancel₀ _ (pow_ne_zero k (by linarith))
    obtain ⟨k, hk1, hk_gt1⟩ := ((eventually_ge_atTop 1).and
      (hlim_Nk.eventually (Filter.eventually_gt_atTop 1))).exists
    have hNAk : N * A₀ ^ k ∈ Sn := hSn_mul N hN _ (pow_mem_of_mul hSn_mul hA0_Sn hk1)
    have h1 := hφ_mul_gt1 M hM (N * A₀ ^ k) hNAk hk_gt1
    rw [← Matrix.mul_assoc, hφ_mul_A0_right (M * N) (hSn_mul M hM N hN) k hk1,
      hφ_mul_A0_right N hN k hk1] at h1
    have hpos : 0 < eigenvalueModulus A₀ 0 ^ k := pow_pos (by linarith) k
    have h2 : eigenvalueModulus A₀ 0 ^ k * φ (M * N) =
        eigenvalueModulus A₀ 0 ^ k * (φ M * φ N) := by linarith
    exact mul_left_cancel₀ hpos.ne' h2
  have hφ_pow : ∀ M ∈ Sn, ∀ k : ℕ, 0 < k → φ (M ^ k) = φ M ^ k :=
    fun M hM k hk => map_pow_of_mul hSn_mul hφ_mul_all hM hk
  have hlam_eq_φ : ∀ M ∈ Sn, eigenvalueModulus M 0 = φ M := by
    intro M hM
    let g2 : Fin 2 → Matrix (Fin d) (Fin d) ℝ := fun i => if i = 0 then A₀ else M
    have hg2 : ∀ i : Fin 2, g2 i ∈ Sn := fun i => by fin_cases i <;> simp [g2, hA0_Sn, hM]
    have hprod2 : ∏ i : Fin 2, eigenvalueModulus (g2 i) 0 =
        eigenvalueModulus A₀ 0 * eigenvalueModulus M 0 := by
      rw [Fin.prod_univ_two]; simp [g2]
    have hgt1_prod : 1 < eigenvalueModulus A₀ 0 * eigenvalueModulus M 0 := by
      have hge1 := hSn_ge1 M hM
      nlinarith
    set c1 : ℝ := (1 + eigenvalueModulus A₀ 0 * eigenvalueModulus M 0) / 2
    have hc1_gt1 : 1 < c1 := by dsimp [c1]; linarith
    have hc1_lt : c1 < ∏ i : Fin 2, eigenvalueModulus (g2 i) 0 := by
      rw [hprod2]; dsimp [c1]; linarith
    obtain ⟨K0, hK0⟩ := (main_prod_lb_real hd hα_pos hSn_mul hSn_ge1 hSn_comp2 2 (by norm_num) g2 hg2).1
      c1 (by linarith) hc1_lt
    have hEq_k : ∀ k ≥ max K0 1,
        eigenvalueModulus (A₀ ^ k * M ^ k) 0 = (eigenvalueModulus A₀ 0 * φ M) ^ k := by
      intro k hk
      have hk_pos : 0 < k := by omega
      have hlt_k := hK0 k (le_trans (le_max_left _ _) hk)
      have hlist : ((List.finRange 2).map (fun i => (g2 i) ^ k)).prod = A₀ ^ k * M ^ k := by
        simp [List.finRange_succ, g2]
      rw [hlist] at hlt_k
      have h1_lt : 1 < eigenvalueModulus (A₀ ^ k * M ^ k) 0 :=
        (one_le_pow₀ hc1_gt1.le).trans_lt hlt_k
      have hmem := hSn_mul _ (pow_mem_of_mul hSn_mul hA0_Sn hk_pos) _ (pow_mem_of_mul hSn_mul hM hk_pos)
      rw [← hφ_eq_gt1 _ hmem h1_lt,
        hφ_mul_all _ (pow_mem_of_mul hSn_mul hA0_Sn hk_pos) _ (pow_mem_of_mul hSn_mul hM hk_pos),
        hφ_pow A₀ hA0_Sn k hk_pos, hφ_pow M hM k hk_pos,
        hφ_eq_gt1 A₀ hA0_Sn hA0_gt1, mul_pow]
    have hle1 : eigenvalueModulus A₀ 0 * φ M ≤ eigenvalueModulus A₀ 0 * eigenvalueModulus M 0 := by
      by_contra hgt
      push Not at hgt
      let ψ : ℝ → ℝ := fun x => (eigenvalueModulus A₀ 0 + x) * (eigenvalueModulus M 0 + x)
      have hψ_cont : Continuous ψ := (continuous_const.add continuous_id).mul (continuous_const.add continuous_id)
      have hψ0 : ψ 0 < eigenvalueModulus A₀ 0 * φ M := by simpa [ψ] using hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hψ_cont.continuousAt.eventually (gt_mem_nhds hψ0))
      set ε : ℝ := δ / 2
      have hε_pos : 0 < ε := half_pos hδ
      have hψ_lt : ψ ε < eigenvalueModulus A₀ 0 * φ M :=
        hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; dsimp [ε]; linarith)
      have hψ_pos : 0 < ψ ε := mul_pos (by linarith) (by linarith [hSn_ge1 M hM])
      obtain ⟨C, hC_pos, hC_le⟩ :=
        exists_list_prod_pow_upper (by omega : 0 < d) (fun i => (g2 i).map Complex.ofReal) hε_pos
      have hratio_lt : ψ ε / (eigenvalueModulus A₀ 0 * φ M) < 1 :=
        (div_lt_one (mul_pos (by linarith) (hφ_pos M hM))).mpr hψ_lt
      have hlim0 : Tendsto (fun k : ℕ => C * (ψ ε / (eigenvalueModulus A₀ 0 * φ M)) ^ k) atTop (nhds 0) := by
        rw [← mul_zero C]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg hψ_pos.le (mul_pos (by linarith) (hφ_pos M hM)).le) hratio_lt).const_mul C
      obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.mp hlim0) 1 zero_lt_one
      set k : ℕ := max (max K0 K1) 1
      have hk_pos : 0 < k := by omega
      have h1 := hK1 k (le_trans (le_max_right _ _) (le_max_left _ _))
      have hnn1 : 0 ≤ C * (ψ ε / (eigenvalueModulus A₀ 0 * φ M)) ^ k :=
        mul_nonneg hC_pos.le (pow_nonneg (div_nonneg hψ_pos.le (mul_pos (by linarith) (hφ_pos M hM)).le) k)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn1, div_pow] at h1
      have h2 : C * (ψ ε) ^ k < (eigenvalueModulus A₀ 0 * φ M) ^ k := by
        have h' : C * (ψ ε) ^ k / (eigenvalueModulus A₀ 0 * φ M) ^ k < 1 := by rwa [mul_div_assoc]
        exact (div_lt_one (pow_pos (mul_pos (by linarith) (hφ_pos M hM)) k)).mp h'
      have hup := hC_le k hk_pos
      have hpow_map : ∀ X : Matrix (Fin d) (Fin d) ℝ,
          (X ^ k).map Complex.ofReal = (X.map Complex.ofReal) ^ k := fun X =>
        map_pow_of_mul (S := Set.univ) (φ := fun U : Matrix (Fin d) (Fin d) ℝ => U.map Complex.ofReal)
          (fun _ _ _ _ => trivial) (fun U _ V _ => map_ofReal_mul U V) trivial hk_pos
      have hlistC : ((List.finRange 2).map (fun i => ((g2 i).map Complex.ofReal) ^ k)).prod =
          (A₀ ^ k * M ^ k).map Complex.ofReal := by
        rw [List.finRange_succ, List.finRange_succ, List.finRange_zero]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, g2,
          ↓reduceIte, Fin.succ_ne_zero, map_ofReal_mul, hpow_map]
      have hprod_ψ : ∏ i : Fin 2, (specRad ((g2 i).map Complex.ofReal) + ε) = ψ ε := by
        rw [Fin.prod_univ_two]; simp [g2, ψ, eigenvalueModulus_zero_eq_specRad]
      rw [hlistC, hprod_ψ] at hup
      have heq := hEq_k k (by omega)
      rw [eigenvalueModulus_zero_eq_specRad] at heq
      linarith
    have hle2 : eigenvalueModulus A₀ 0 * eigenvalueModulus M 0 ≤ eigenvalueModulus A₀ 0 * φ M := by
      by_contra hlt
      push Not at hlt
      set c2 : ℝ := (eigenvalueModulus A₀ 0 * φ M + eigenvalueModulus A₀ 0 * eigenvalueModulus M 0) / 2
      have hc2_gt : eigenvalueModulus A₀ 0 * φ M < c2 := by dsimp [c2]; linarith
      have hc2_lt : c2 < ∏ i : Fin 2, eigenvalueModulus (g2 i) 0 := by
        rw [hprod2]; dsimp [c2]; linarith
      have hc2_pos : 0 < c2 := lt_trans (mul_pos (by linarith) (hφ_pos M hM)) hc2_gt
      obtain ⟨K2, hK2⟩ := (main_prod_lb_real hd hα_pos hSn_mul hSn_ge1 hSn_comp2 2 (by norm_num) g2 hg2).1
        c2 hc2_pos hc2_lt
      set k : ℕ := max (max K0 K2) 1
      have hlt_k := hK2 k (le_trans (le_max_right _ _) (le_max_left _ _))
      have hlist : ((List.finRange 2).map (fun i => (g2 i) ^ k)).prod = A₀ ^ k * M ^ k := by
        simp [List.finRange_succ, g2]
      rw [hlist, hEq_k k (by omega)] at hlt_k
      have hpow_le : (eigenvalueModulus A₀ 0 * φ M) ^ k ≤ c2 ^ k :=
        pow_le_pow_left₀ (mul_pos (by linarith) (hφ_pos M hM)).le hc2_gt.le k
      linarith
    have heq_prod : eigenvalueModulus A₀ 0 * eigenvalueModulus M 0 = eigenvalueModulus A₀ 0 * φ M :=
      le_antisymm hle2 hle1
    exact mul_left_cancel₀ (by linarith) heq_prod
  intro M hM N hN
  rw [hlam_eq_φ (M * N) (hSn_mul M hM N hN), hlam_eq_φ M hM, hlam_eq_φ N hN]
  exact hφ_mul_all M hM N hN

theorem main_proof :
    ∀ (d : ℕ), 2 ≤ d → ∀ (S : Subsemigroup (Matrix (Fin d) (Fin d) ℝ)),
    (∀ A ∈ S, A.det ≠ 0) → ∀ (t : ℝ), t ∈ Set.Ioo 0 1 →
    (∀ A ∈ S, ∀ B ∈ S,
      eigenvalueModulus (A * B) 0 * eigenvalueModulus (A * B) 1 ^ t =
        (eigenvalueModulus A 0 * eigenvalueModulus A 1 ^ t) *
        (eigenvalueModulus B 0 * eigenvalueModulus B 1 ^ t)) →
    ∀ A ∈ S, ∀ B ∈ S, ∀ i < 2,
      eigenvalueModulus (A * B) i = eigenvalueModulus A i * eigenvalueModulus B i := by
  intro d hd S hdet t ht hmult
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  set α : ℝ := (1 - t) / t
  have hα_pos : 0 < α := div_pos h1mt ht0
  let f : Matrix (Fin d) (Fin d) ℝ → ℝ :=
    fun A => eigenvalueModulus A 0 * eigenvalueModulus A 1 ^ t
  have hf_pos : ∀ A ∈ S, 0 < f A := fun A hA =>
    mul_pos (eigenvalueModulus_pos_of_det_ne_zero (hdet A hA) (by omega))
      (Real.rpow_pos_of_pos (eigenvalueModulus_pos_of_det_ne_zero (hdet A hA) (by omega)) t)
  let scale : Matrix (Fin d) (Fin d) ℝ → ℝ := fun A => (f A) ^ (-(1 / (1 + t)))
  have hscale_pos : ∀ A ∈ S, 0 < scale A := fun A hA =>
    Real.rpow_pos_of_pos (hf_pos A hA) _
  let normMat : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun A => scale A • A
  have hnormMat_mul : ∀ A ∈ S, ∀ B ∈ S, normMat (A * B) = normMat A * normMat B := by
    intro A hA B hB
    simp only [normMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    dsimp only [scale]
    rw [show f (A * B) = f A * f B from hmult A hA B hB,
      Real.mul_rpow (hf_pos A hA).le (hf_pos B hB).le, mul_comm]
  let Sn : Set (Matrix (Fin d) (Fin d) ℝ) := normMat '' (S : Set _)
  have hSn_mul : ∀ M ∈ Sn, ∀ N ∈ Sn, M * N ∈ Sn := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    exact ⟨A * B, S.mul_mem hA hB, hnormMat_mul A hA B hB⟩
  have hSn_det : ∀ M ∈ Sn, M.det ≠ 0 := by
    rintro _ ⟨A, hA, rfl⟩
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero d (hscale_pos A hA).ne') (hdet A hA)
  have hSn_f1 : ∀ M ∈ Sn, eigenvalueModulus M 0 * eigenvalueModulus M 1 ^ t = 1 := by
    rintro _ ⟨A, hA, rfl⟩
    rw [eigenvalueModulus_smul_pos A (hscale_pos A hA) (by omega),
      eigenvalueModulus_smul_pos A (hscale_pos A hA) (by omega),
      Real.mul_rpow (hscale_pos A hA).le (eigenvalueModulus_pos_of_det_ne_zero (hdet A hA) (by omega)).le]
    have hpow : scale A * scale A ^ t = (f A)⁻¹ := by
      have h1 : scale A * scale A ^ t = scale A ^ (1 + t) := by
        rw [Real.rpow_add (hscale_pos A hA), Real.rpow_one]
      rw [h1]
      dsimp only [scale]
      rw [← Real.rpow_mul (hf_pos A hA).le]
      have hexp : -(1 / (1 + t)) * (1 + t) = -1 := by field_simp [h1pt.ne']
      rw [hexp, Real.rpow_neg_one]
    calc scale A * eigenvalueModulus A 0 * (scale A ^ t * eigenvalueModulus A 1 ^ t)
        = (scale A * scale A ^ t) * f A := by dsimp [f]; ring
      _ = (f A)⁻¹ * f A := by rw [hpow]
      _ = 1 := inv_mul_cancel₀ (hf_pos A hA).ne'
  have hSn_ge1 : ∀ M ∈ Sn, 1 ≤ eigenvalueModulus M 0 := by
    intro M hM
    have hpos1 : 0 < eigenvalueModulus M 1 := eigenvalueModulus_pos_of_det_ne_zero (hSn_det M hM) (by omega)
    have hle : eigenvalueModulus M 1 ≤ eigenvalueModulus M 0 := eigenvalueModulus_one_le_zero hd M
    by_contra hlt1
    push Not at hlt1
    have h1 : eigenvalueModulus M 1 ^ t < 1 := Real.rpow_lt_one hpos1.le (hlt1.trans_le' hle) ht0
    have hprod : eigenvalueModulus M 0 * eigenvalueModulus M 1 ^ t < 1 := by
      calc eigenvalueModulus M 0 * eigenvalueModulus M 1 ^ t
          < eigenvalueModulus M 0 * 1 :=
            mul_lt_mul_of_pos_left h1 (eigenvalueModulus_pos_of_det_ne_zero (hSn_det M hM) (by omega))
        _ < 1 := by linarith
    linarith [hSn_f1 M hM]
  have hSn_lam1 : ∀ M ∈ Sn, eigenvalueModulus M 1 = eigenvalueModulus M 0 ^ (-(1 / t)) := by
    intro M hM
    have hpos0 : 0 < eigenvalueModulus M 0 := lt_of_lt_of_le zero_lt_one (hSn_ge1 M hM)
    have hpos1 : 0 < eigenvalueModulus M 1 := eigenvalueModulus_pos_of_det_ne_zero (hSn_det M hM) (by omega)
    have hf1 := hSn_f1 M hM
    have h1 : eigenvalueModulus M 1 ^ t = (eigenvalueModulus M 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right hf1
    have h2 := congr_arg (fun x : ℝ => x ^ (1 / t)) h1
    rw [← Real.rpow_mul hpos1.le, mul_one_div_cancel ht0.ne', Real.rpow_one,
      ← Real.rpow_neg_one, ← Real.rpow_mul hpos0.le] at h2
    simpa [neg_one_mul] using h2
  have hSn_comp2 : ∀ M ∈ Sn,
      specRad (compound2Fin (M.map Complex.ofReal)) = eigenvalueModulus M 0 ^ (-α) := by
    intro M hM
    have hpos0 : 0 < eigenvalueModulus M 0 := lt_of_lt_of_le zero_lt_one (hSn_ge1 M hM)
    rw [specRad_compound2Fin_eq hd M, hSn_lam1 M hM]
    conv_lhs => lhs; rw [← Real.rpow_one (eigenvalueModulus M 0)]
    rw [← Real.rpow_add hpos0]
    congr 1
    dsimp only [α]; field_simp [ht0.ne']; ring
  suffices hSn_mult0 : ∀ M ∈ Sn, ∀ N ∈ Sn,
      eigenvalueModulus (M * N) 0 = eigenvalueModulus M 0 * eigenvalueModulus N 0 by
    intro A hA B hB i hi
    have hMA : normMat A ∈ Sn := ⟨A, hA, rfl⟩
    have hMB : normMat B ∈ Sn := ⟨B, hB, rfl⟩
    have hMAB : normMat (A * B) = normMat A * normMat B := hnormMat_mul A hA B hB
    have h0_norm : eigenvalueModulus (normMat (A * B)) 0 =
        eigenvalueModulus (normMat A) 0 * eigenvalueModulus (normMat B) 0 := by
      rw [hMAB]; exact hSn_mult0 _ hMA _ hMB
    have h1_norm : eigenvalueModulus (normMat (A * B)) 1 =
        eigenvalueModulus (normMat A) 1 * eigenvalueModulus (normMat B) 1 := by
      rw [hSn_lam1 _ ⟨A * B, S.mul_mem hA hB, rfl⟩, hSn_lam1 _ hMA, hSn_lam1 _ hMB, h0_norm,
        Real.mul_rpow (lt_of_lt_of_le zero_lt_one (hSn_ge1 _ hMA)).le
          (lt_of_lt_of_le zero_lt_one (hSn_ge1 _ hMB)).le]
    have hsc_mul : scale (A * B) = scale A * scale B := by
      dsimp only [scale]
      rw [show f (A * B) = f A * f B from hmult A hA B hB]
      exact Real.mul_rpow (hf_pos A hA).le (hf_pos B hB).le
    have hsc_pos := hscale_pos (A * B) (S.mul_mem hA hB)
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · rw [eigenvalueModulus_smul_pos (A * B) hsc_pos (by omega),
        eigenvalueModulus_smul_pos A (hscale_pos A hA) (by omega),
        eigenvalueModulus_smul_pos B (hscale_pos B hB) (by omega)] at h0_norm
      have hmul : scale (A * B) * eigenvalueModulus (A * B) 0 =
          scale (A * B) * (eigenvalueModulus A 0 * eigenvalueModulus B 0) := by
        rw [h0_norm, hsc_mul]; ring
      exact mul_left_cancel₀ hsc_pos.ne' hmul
    · rw [eigenvalueModulus_smul_pos (A * B) hsc_pos (by omega),
        eigenvalueModulus_smul_pos A (hscale_pos A hA) (by omega),
        eigenvalueModulus_smul_pos B (hscale_pos B hB) (by omega)] at h1_norm
      have hmul : scale (A * B) * eigenvalueModulus (A * B) 1 =
          scale (A * B) * (eigenvalueModulus A 1 * eigenvalueModulus B 1) := by
        rw [h1_norm, hsc_mul]; ring
      exact mul_left_cancel₀ hsc_pos.ne' hmul
  by_cases hex_gt1 : ∃ A₀ ∈ Sn, 1 < eigenvalueModulus A₀ 0
  swap
  · push Not at hex_gt1
    intro M hM N hN
    have h1 : eigenvalueModulus (M * N) 0 = 1 :=
      le_antisymm (hex_gt1 (M * N) (hSn_mul M hM N hN)) (hSn_ge1 (M * N) (hSn_mul M hM N hN))
    have h2 : eigenvalueModulus M 0 = 1 := le_antisymm (hex_gt1 M hM) (hSn_ge1 M hM)
    have h3 : eigenvalueModulus N 0 = 1 := le_antisymm (hex_gt1 N hN) (hSn_ge1 N hN)
    rw [h1, h2, h3, one_mul]
  obtain ⟨A₀, hA0_Sn, hA0_gt1⟩ := hex_gt1
  obtain ⟨m₁, π, hm1, _, hπ_mul, hπ_dvd, hπ_spec, hπ_det⟩ :=
    main_extract_pi hd hα_pos hSn_mul hSn_det hSn_ge1 hSn_comp2
  obtain ⟨m₂, σ, hm2, hσ_irr, hσ_mul, hσ_spec, hσ_det⟩ :=
    main_extract_sigma hd hα_pos hSn_mul hSn_det hSn_ge1 hSn_comp2
  have hσ_nz : ∃ X ∈ σ '' Sn, X ≠ 0 := by
    refine ⟨σ A₀, ⟨A₀, hA0_Sn, rfl⟩, fun h0 => ?_⟩
    have hdet0 := hσ_det A₀ hA0_Sn
    rw [h0] at hdet0
    have : Nonempty (Fin m₂) := ⟨⟨0, hm2⟩⟩
    exact hdet0 Matrix.det_zero
  exact main_step4_mult_on_Sn hd hm1 ht0 hα_pos hSn_mul hSn_det hSn_ge1 hSn_lam1 hSn_comp2
    hπ_mul hπ_dvd hπ_spec
    (fun A hA μA hμA_norm hA_gt1 hA_top hA_sub =>
      main_step3_key_identity hd hm1 hm2 ht0 ht1 hα_pos hSn_mul hSn_det hSn_ge1 hSn_lam1 hSn_comp2
        hσ_irr hσ_nz hπ_mul hσ_mul hπ_dvd hπ_spec hσ_spec hπ_det hσ_det hA hμA_norm hA_gt1 hA_top hA_sub)
    hA0_Sn hA0_gt1

end MO244854_Part5

theorem OMA.solution : type_of% @OMA.S_mo_244854.main :=
  MO244854_Part5.main_proof

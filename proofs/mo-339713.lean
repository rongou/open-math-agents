import OMAStatements.S_mo_339713
/-!
# Diagonal rank and complementary minors
Harald A. Helfgott asked for a complementary cut of rank at least n - k
over ZMod 2. The certificate below holds over every field and improves
the bound to n - k / 2.
The paired rank-cost proof follows Geelen and Iwata, Theorem 4.4, and
the representable matroid parity theorem of Lovász. The diagonal reduction
uses the resulting matching certificate for [I | A].
Source: https://mathoverflow.net/questions/339713
-/
section
/-!
# Principal ranks of alternating matrices
These are characteristic-independent ingredients for the mixed skew-symmetric
rank method of Geelen and Iwata. The zero diagonal is an explicit hypothesis
to include characteristic two.
-/
open Finset Function Matrix Module
namespace MatchingRank
variable {F : Type*} [Field F] {n m : Type*} [Fintype m]
/-- A spanning independent family of columns of a skew-symmetric matrix restricts
to an independent family on the same row indices. -/
theorem independent_principal_cols_of_skew
    (A : Matrix n n F) (hs : ∀ i j, A i j = -A j i) (f : m → n)
    (hspan : Submodule.span F (Set.range (A.col ∘ f)) =
      Submodule.span F (Set.range A.col))
    (hind : LinearIndependent F (A.col ∘ f)) :
    LinearIndependent F (A.submatrix f f).col := by
  classical
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc
  let ell : (n → F) →ₗ[F] F := ∑ i, c i • LinearMap.proj (f i)
  have heval (x : n → F) : ell x = ∑ i, c i * x (f i) := by simp [ell]
  have hsk (j : n) :
      ell (A.col j) = -(∑ i, c i * A j (f i)) := by
    rw [heval, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_neg]
    exact congrArg (c i * ·) (hs (f i) j)
  have hzero (j : m) : ell (A.col (f j)) = 0 := by
    have hcj := congrArg (fun x : m → F => x j) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
    rw [hsk, show (∑ i, c i * A (f j) (f i)) = 0 from hcj, neg_zero]
  have hspan0 : Submodule.span F (Set.range A.col) ≤ LinearMap.ker ell := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hzero j
  apply hind c
  funext j
  have hj : ell (A.col j) = 0 := hspan0 (Submodule.subset_span ⟨j, rfl⟩)
  rw [hsk, neg_eq_zero] at hj
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact hj
/-- The rank of a skew-symmetric matrix is attained by a principal square submatrix.
The statement does not require a characteristic restriction. -/
theorem exists_full_rank_principal_submatrix [Fintype n] (A : Matrix n n F)
    (hs : ∀ i j, A i j = -A j i) :
    ∃ f : Fin A.rank ↪ n, (A.submatrix f f).rank = A.rank := by
  classical
  obtain ⟨P, g, hg, hsp, hli⟩ := exists_linearIndependent' F A.col
  let : Fintype P := Fintype.ofInjective g hg
  have hcard : Fintype.card P = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin A.rank ↪ n := e.toEmbedding.trans ⟨g, hg⟩
  have hfspan : Submodule.span F (Set.range (A.col ∘ f)) =
      Submodule.span F (Set.range A.col) := by
    have hset : Set.range (A.col ∘ f) = Set.range (A.col ∘ g) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, rfl⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨j, rfl⟩ := e.surjective i
        exact ⟨j, rfl⟩
    rwa [hset]
  have hflin : LinearIndependent F (A.col ∘ f) := hli.comp e e.injective
  have hc := independent_principal_cols_of_skew A hs f hfspan hflin
  have hr := LinearIndependent.rank_matrix (M := (A.submatrix f f)ᵀ) hc
  rw [Matrix.rank_transpose, Fintype.card_fin] at hr
  exact ⟨f, hr⟩
/-- The determinant of an odd alternating matrix vanishes over every commutative ring.
A universal matrix over an integer polynomial ring makes the result valid also at 2. -/
theorem det_alternating_eq_zero_of_odd {R : Type*} [CommRing R]
    {k : ℕ} (A : Matrix (Fin k) (Fin k) R) (hk : Odd k)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) : A.det = 0 := by
  let S := MvPolynomial (Fin k × Fin k) ℤ
  let B : Matrix (Fin k) (Fin k) S := Matrix.of fun i j =>
    if i < j then MvPolynomial.X (i, j)
    else if j < i then -MvPolynomial.X (j, i) else 0
  have hB : Bᵀ = -B := by
    apply Matrix.ext
    intro i j
    rcases lt_trichotomy i j with (h | rfl | h)
    · simp [B, h, not_lt_of_gt h]
    · simp [B]
    · simp [B, h, not_lt_of_gt h]
      exact (neg_neg _).symm
  have hdet : B.det = -B.det := by
    have heq := congrArg Matrix.det hB
    rwa [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hk.neg_one_pow, neg_one_mul]
      at heq
  have hBzero : B.det = 0 := by
    have hz : (2 : S) * B.det = 0 := calc
      _ = B.det + B.det := two_mul _
      _ = -B.det + B.det := congrArg (· + B.det) hdet
      _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (show (2 : ℤ) ≠ 0 by decide))
  let e : S →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun ij => A ij.1 ij.2)
  have hmap : B.map e = A := by
    apply Matrix.ext
    intro i j
    rcases lt_trichotomy i j with (h | rfl | h)
    · change e (B i j) = A i j
      have hb : B i j = MvPolynomial.X (i, j) := if_pos h
      rw [hb]
      exact MvPolynomial.eval₂Hom_X' _ _ _
    · simp [B, e, hdiag]
    · change e (B i j) = A i j
      have hb : B i j = -MvPolynomial.X (j, i) := by simp [B, h, not_lt_of_gt h]
      rw [hb, map_neg, hskew i j]
      exact congrArg Neg.neg (MvPolynomial.eval₂Hom_X' _ _ _)
  rw [← hmap]
  change (e.mapMatrix B).det = 0
  rw [← e.map_det B, hBzero, map_zero]
/-- Every zero-diagonal skew-symmetric matrix has even rank, including in characteristic two. -/
theorem even_rank_of_alternating [Fintype n] (A : Matrix n n F) (hdiag : ∀ i, A i i = 0)
    (hskew : ∀ i j, A i j = -A j i) : Even A.rank := by
  classical
  by_contra h
  have hk := Nat.not_even_iff_odd.mp h
  obtain ⟨f, hr⟩ := exists_full_rank_principal_submatrix A hskew
  let B := A.submatrix f f
  have hB : B.det = 0 := det_alternating_eq_zero_of_odd B hk
    (fun i => hdiag (f i)) (fun i j => hskew (f i) (f j))
  have he := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  change B.rank + finrank F (LinearMap.ker B.mulVecLin) = finrank F (Fin A.rank → F) at he
  rw [Module.finrank_pi, Fintype.card_fin] at he
  change B.rank = A.rank at hr
  have hzero : finrank F (LinearMap.ker B.mulVecLin) = 0 := by omega
  have hker : LinearMap.ker B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hzero
  have hunit : IsUnit B := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hker)
  have hunitdet := (Matrix.isUnit_iff_isUnit_det B).mp hunit
  exact (isUnit_iff_ne_zero.mp hunitdet) hB
end MatchingRank
end
section
/-!
A two-row determinant pencil that stays alternating over the ground field cannot be
strictly linear in its parameter. The root of a putative linear determinant would
have even rank deficit, so the first-order determinant variation at that root vanishes.
-/
open Matrix
namespace MatchingRank
section Expansion
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
def twoRowPencil (A : Matrix ι ι R) (a b : ι) (u v : ι → R) (t : R) : Matrix ι ι R :=
  (A.updateRow a (A a + t • u)).updateRow b (A b + t • v)
theorem det_twoRowPencil (A : Matrix ι ι R) {a b : ι} (hab : a ≠ b) (u v : ι → R) (t : R) :
    (twoRowPencil A a b u v t).det =
      A.det + t * ((A.updateRow a u).det + (A.updateRow b v).det) +
        t ^ 2 * ((A.updateRow a u).updateRow b v).det := by
  unfold twoRowPencil
  rw [det_updateRow_add, det_updateRow_smul]
  have hbase : (A.updateRow a (A a + t • u)).updateRow b (A b) =
      A.updateRow a (A a + t • u) := by
    rw [Matrix.updateRow_comm _ hab, updateRow_eq_self]
  rw [hbase, Matrix.updateRow_comm _ hab (A a + t • u) v]
  rw [det_updateRow_add, det_updateRow_smul, det_updateRow_add, det_updateRow_smul,
    updateRow_eq_self]
  have hres : (A.updateRow b v).updateRow a (A a) = A.updateRow b v := by
    rw [Matrix.updateRow_comm _ hab.symm, updateRow_eq_self]
  rw [hres, ← Matrix.updateRow_comm _ hab u v]
  ring
end Expansion
section Rank
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
theorem det_polynomial_twoRowPencil (A : Matrix ι ι F) {a b : ι} (hab : a ≠ b)
    (u v : ι → F) :
    (twoRowPencil (A.map (Polynomial.C : F →+* Polynomial F)) a b
      (Polynomial.C ∘ u) (Polynomial.C ∘ v) Polynomial.X).det =
      Polynomial.C A.det +
        Polynomial.X * Polynomial.C ((A.updateRow a u).det + (A.updateRow b v).det) +
        Polynomial.X ^ 2 * Polynomial.C ((A.updateRow a u).updateRow b v).det := by
  rw [det_twoRowPencil _ hab]
  simp only [← Matrix.map_updateRow]
  simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_add]
private theorem rank_update_row_le (A : Matrix ι ι F) (a : ι) (u : ι → F) :
    (A.updateRow a u).rank ≤ A.rank + 1 := by
  let U := Submodule.span F (Set.range A.row)
  let V := F ∙ u
  have hs : Submodule.span F (Set.range (A.updateRow a u).row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = a
    · subst i
      have he : (A.updateRow a u).row a = u := by ext j; simp [Matrix.row, updateRow_apply]
      rw [he]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))
    · have he : (A.updateRow a u).row i = A.row i := by ext j; simp [Matrix.row, updateRow_apply, hi]
      rw [he]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row A]
  have hh := (Submodule.finrank_mono hs).trans (Submodule.finrank_add_le_finrank_add_finrank U V)
  have hv : Module.finrank F V ≤ 1 := by
    simpa [V] using (finrank_span_le_card ({u} : Set (ι → F)))
  exact hh.trans (Nat.add_le_add_left hv _)
private theorem rank_lt_of_det_zero (A : Matrix ι ι F) (h : A.det = 0) :
    A.rank < Fintype.card ι := by
  have he := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) = Module.finrank F (ι → F) at he
  rw [Module.finrank_pi] at he
  by_contra! hk
  have hzero : Module.finrank F (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hker : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hzero
  have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hker)
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hunit)) h
/-- If the quadratic term of an alternating two-row pencil vanishes, then so
does the linear term. The two rows may be arbitrary provided the pencil is
alternating for every value of its parameter. -/
theorem alternating_two_row_linear_zero (A : Matrix ι ι F) {a b : ι} (hab : a ≠ b)
    (u v : ι → F)
    (hdiag : ∀ t i, twoRowPencil A a b u v t i i = 0)
    (hskew : ∀ t i j, twoRowPencil A a b u v t i j = -twoRowPencil A a b u v t j i)
    (hq : ((A.updateRow a u).updateRow b v).det = 0) :
    (A.updateRow a u).det + (A.updateRow b v).det = 0 := by
  let s := (A.updateRow a u).det + (A.updateRow b v).det
  change s = 0
  by_contra hs
  have hd (t : F) : (twoRowPencil A a b u v t).det = A.det + t * s := by
    rw [det_twoRowPencil _ hab, hq, mul_zero, add_zero]
  have he : Even (Fintype.card ι) := by
    by_contra hh
    have hodd := Nat.not_even_iff_odd.mp hh
    have hz (t : F) : (twoRowPencil A a b u v t).det = 0 := by
      let e := (Fintype.equivFin ι).symm
      rw [← Matrix.det_submatrix_equiv_self e]
      exact det_alternating_eq_zero_of_odd _ hodd (fun i => hdiag t (e i))
        (fun i j => hskew t (e i) (e j))
    have h0 := hz 0
    have h1 := hz 1
    rw [hd, zero_mul, add_zero] at h0
    rw [hd, h0, one_mul, zero_add] at h1
    exact hs h1
  let t := -A.det / s
  let B := twoRowPencil A a b u v t
  have hB0 : B.det = 0 := by
    change (twoRowPencil A a b u v t).det = 0
    rw [hd]
    dsimp only [t]
    field_simp
    ring
  have hrlt := rank_lt_of_det_zero B hB0
  obtain ⟨k, hk⟩ := even_rank_of_alternating B (hdiag t) (hskew t)
  obtain ⟨l, hl⟩ := he
  have hr : B.rank + 1 < Fintype.card ι := by omega
  have hu0 : (B.updateRow a u).det = 0 := by
    by_contra h
    have hb := rank_update_row_le B a u
    rw [Matrix.rank_of_det_ne_zero h] at hb
    omega
  have hv0 : (B.updateRow b v).det = 0 := by
    by_contra h
    have hb := rank_update_row_le B b v
    rw [Matrix.rank_of_det_ne_zero h] at hb
    omega
  have hu : (B.updateRow a u).det = (A.updateRow a u).det := by
    change (((A.updateRow a _).updateRow b _).updateRow a u).det = _
    rw [Matrix.updateRow_comm _ hab.symm, Matrix.updateRow_idem, det_updateRow_add,
      det_updateRow_smul, hq, mul_zero, add_zero]
    have hA : (A.updateRow a u).updateRow b (A b) = A.updateRow a u := by
      rw [Matrix.updateRow_comm _ hab, updateRow_eq_self]
    rw [hA]
  have hv : (B.updateRow b v).det = (A.updateRow b v).det := by
    change (((A.updateRow a _).updateRow b _).updateRow b v).det = _
    rw [Matrix.updateRow_idem, Matrix.updateRow_comm _ hab, det_updateRow_add,
      det_updateRow_smul, ← Matrix.updateRow_comm _ hab u v, hq, mul_zero, add_zero]
    have hA : (A.updateRow b v).updateRow a (A a) = A.updateRow b v := by
      rw [Matrix.updateRow_comm _ hab.symm, updateRow_eq_self]
    rw [hA]
  exact hs (by dsimp only [s]; rw [← hu, ← hv, hu0, hv0, add_zero])
end Rank
section Edge
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
private def edgeRow0 (F : Type*) [Zero F] [One F] (ι : Type*) [DecidableEq ι] :
    Fin 2 ⊕ ι → F := fun j => if j = Sum.inl 1 then 1 else 0
private def edgeRow1 (F : Type*) [Zero F] [One F] [Neg F] (ι : Type*) [DecidableEq ι] :
    Fin 2 ⊕ ι → F := fun j => if j = Sum.inl 0 then -1 else 0
private theorem edgeQuadratic (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) F) :
    ((A.updateRow (Sum.inl 0) (edgeRow0 F ι)).updateRow (Sum.inl 1) (edgeRow1 F ι)).det =
      A.toBlocks₂₂.det := by
  have hm :
      (A.updateRow (Sum.inl 0) (edgeRow0 F ι)).updateRow (Sum.inl 1) (edgeRow1 F ι) =
      Matrix.fromBlocks !![0, 1; -1, 0] 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply, edgeRow0, edgeRow1]
      · fin_cases i <;> simp [Matrix.updateRow_apply, edgeRow0, edgeRow1]
    · rcases j with j | j <;> simp [Matrix.updateRow_apply, Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂]
  rw [hm, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two_of]
  simp
omit [Fintype ι] in
private theorem edgePencil {R : Type*} [CommRing R] (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) R) (t : R) :
    twoRowPencil A (Sum.inl 0) (Sum.inl 1) (edgeRow0 R ι) (edgeRow1 R ι) t =
      Matrix.fromBlocks (A.toBlocks₁₁ + t • !![0, 1; -1, 0])
        A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ := by
  ext i j
  rcases i with i | i
  · rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [twoRowPencil, Matrix.updateRow_apply,
        Matrix.toBlocks₁₁, vecHead, vecTail, edgeRow0, edgeRow1]
    · fin_cases i <;> simp [twoRowPencil, Matrix.updateRow_apply, Matrix.toBlocks₁₂,
        edgeRow0, edgeRow1]
  · rcases j with j | j <;> simp [twoRowPencil, Matrix.updateRow_apply, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂]
/-- The coefficient of t² for a single skew edge is the principal determinant
obtained by deleting its endpoints. If this determinant is zero, the complete
determinant pencil is constant. -/
theorem alternating_edge_pencil (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) F)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    ∃ s : F, (A.toBlocks₂₂.det = 0 → s = 0) ∧
      ∀ t : F, (Matrix.fromBlocks (A.toBlocks₁₁ + t • !![0, 1; -1, 0])
        A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂).det =
        A.det + t * s + t^2 * A.toBlocks₂₂.det := by
  let u := edgeRow0 F ι
  let v := edgeRow1 F ι
  have hab : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ ι) ≠ Sum.inl 1 := by simp
  let s := (A.updateRow (Sum.inl 0) u).det + (A.updateRow (Sum.inl 1) v).det
  have hq : ((A.updateRow (Sum.inl 0) u).updateRow (Sum.inl 1) v).det =
      A.toBlocks₂₂.det := edgeQuadratic A
  refine ⟨s, ?_, ?_⟩
  · intro hbot
    apply alternating_two_row_linear_zero A hab u v _ _ (hq.trans hbot)
    · intro t i
      rw [show twoRowPencil A (Sum.inl 0) (Sum.inl 1) u v t = _ from edgePencil A t]
      rcases i with i | i
      · fin_cases i <;> simp [Matrix.toBlocks₁₁, vecHead, vecTail, hdiag]
      · exact hdiag (Sum.inr i)
    · intro t i j
      rw [show twoRowPencil A (Sum.inl 0) (Sum.inl 1) u v t = _ from edgePencil A t]
      rcases i with i | i <;> rcases j with j | j
      · fin_cases i <;> fin_cases j <;> simp [Matrix.toBlocks₁₁, vecHead, vecTail, hdiag]
        all_goals
          try rw [hskew]
          ring
      · exact hskew (Sum.inl i) (Sum.inr j)
      · exact hskew (Sum.inr i) (Sum.inl j)
      · exact hskew (Sum.inr i) (Sum.inr j)
  · intro t
    rw [← edgePencil A t, det_twoRowPencil A hab, edgeQuadratic]
/-- Over the polynomial ring itself, the same edge pencil has a nonzero
term involving the variable exactly when the complementary principal
determinant is nonzero. -/
theorem polynomial_alternating_edge_pencil (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) F)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    ∃ s : F, (A.toBlocks₂₂.det = 0 → s = 0) ∧
      (twoRowPencil (A.map (Polynomial.C : F →+* Polynomial F))
        (Sum.inl 0) (Sum.inl 1) (edgeRow0 (Polynomial F) ι)
        (edgeRow1 (Polynomial F) ι) Polynomial.X).det =
        Polynomial.C A.det + Polynomial.X * Polynomial.C s +
          Polynomial.X^2 * Polynomial.C A.toBlocks₂₂.det := by
  obtain ⟨s, hs, hp⟩ := alternating_edge_pencil A hdiag hskew
  let u := edgeRow0 F ι
  let v := edgeRow1 F ι
  have hab : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ ι) ≠ Sum.inl 1 := by simp
  have hc₀ : edgeRow0 (Polynomial F) ι = Polynomial.C ∘ u := by
    funext j
    by_cases hj : j = Sum.inl 1 <;> simp [edgeRow0, u, hj]
  have hc₁ : edgeRow1 (Polynomial F) ι = Polynomial.C ∘ v := by
    funext j
    by_cases hj : j = Sum.inl 0 <;> simp [edgeRow1, v, hj]
  have h₁ := hp 1
  rw [← edgePencil A 1, det_twoRowPencil A hab, edgeQuadratic] at h₁
  have hlinear : (A.updateRow (Sum.inl 0) u).det + (A.updateRow (Sum.inl 1) v).det = s := by
    simpa only [one_pow, one_mul, add_left_inj, add_right_inj, u, v] using h₁
  refine ⟨s, hs, ?_⟩
  rw [hc₀, hc₁, det_polynomial_twoRowPencil _ hab, hlinear, edgeQuadratic]
/-- A single skew edge survives in the determinant exactly when either the
determinant obtained by setting the variable to zero, or the complementary
principal determinant, is nonzero. -/
theorem polynomial_alternating_edge_nonzero_iff (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) F)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    let B := A.map (Polynomial.C : F →+* Polynomial F)
    (Matrix.fromBlocks (B.toBlocks₁₁ + (Polynomial.X : Polynomial F) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (Polynomial F)))
      B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂).det ≠ 0 ↔
      A.det ≠ 0 ∨ A.toBlocks₂₂.det ≠ 0 := by
  dsimp only
  rw [← edgePencil]
  obtain ⟨s, hs, hp⟩ := polynomial_alternating_edge_pencil A hdiag hskew
  rw [hp]
  constructor
  · intro hn
    by_contra! hh
    exact hn (by simp [hh.1, hh.2, hs hh.2])
  · rintro (ha | hb) he
    · apply ha
      simpa [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
        using congrArg (fun q : Polynomial F => q.coeff 0) he
    · apply hb
      simpa [Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
        using congrArg (fun q : Polynomial F => q.coeff 2) he
end Edge
end MatchingRank
end
section
open Matrix
namespace MatchingRank
private noncomputable def edgeMatrix {R ι : Type*} [CommRing R]
    (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) R) :
    Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) (Polynomial R) :=
  let B := A.map (Polynomial.C : R →+* Polynomial R)
  Matrix.fromBlocks
    (B.toBlocks₁₁ + (Polynomial.X : Polynomial R) •
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (Polynomial R)))
    B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
/-- The other edges may carry indeterminates in the coefficient domain.
The single-edge deletion recurrence holds without assuming a field there. -/
theorem domain_polynomial_alternating_edge_nonzero_iff {R ι : Type*}
    [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) R)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    (edgeMatrix A).det ≠ 0 ↔ A.det ≠ 0 ∨ A.toBlocks₂₂.det ≠ 0 := by
  let K := FractionRing R
  let j : R →+* K := algebraMap R K
  let A' := A.map j
  have hj : Function.Injective j := IsFractionRing.injective R K
  have hdiag' (u : Fin 2 ⊕ ι) : A' u u = 0 := by
    change j (A u u) = 0
    rw [hdiag, map_zero]
  have hskew' (u v : Fin 2 ⊕ ι) : A' u v = -A' v u := by
    change j (A u v) = -j (A v u)
    rw [hskew u v, map_neg]
  have hp : (edgeMatrix A).map (Polynomial.mapRingHom j) = edgeMatrix A' := by
    ext i k
    rcases i with i | i <;> rcases k with k | k
    · fin_cases i <;> fin_cases k <;> simp [edgeMatrix, A', Matrix.toBlocks₁₁,
        Matrix.vecHead, Matrix.vecTail]
    · simp [edgeMatrix, A', Matrix.toBlocks₁₂]
    · simp [edgeMatrix, A', Matrix.toBlocks₂₁]
    · simp [edgeMatrix, A', Matrix.toBlocks₂₂]
  have hpdet : ((edgeMatrix A).det).map j = (edgeMatrix A').det := by
    change (Polynomial.mapRingHom j) (edgeMatrix A).det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det hp
  have ha : A'.det = j A.det := (RingHom.map_det j A).symm
  have ha₂ : A'.toBlocks₂₂.det = j A.toBlocks₂₂.det := by
    change (A.toBlocks₂₂.map j).det = _
    exact (RingHom.map_det j A.toBlocks₂₂).symm
  rw [← Polynomial.map_ne_zero_iff (f := j) hj, hpdet]
  have hkey := polynomial_alternating_edge_nonzero_iff A' hdiag' hskew'
  change (edgeMatrix A').det ≠ 0 ↔ A'.det ≠ 0 ∨ A'.toBlocks₂₂.det ≠ 0 at hkey
  rw [hkey, ha, ha₂, map_ne_zero_iff j hj, map_ne_zero_iff j hj]
/-- One-step deletion recurrence for a genuinely independent indeterminate.
The remaining variables are arbitrary and can include other marked edges. -/
theorem mvPolynomial_alternating_edge_nonzero_iff {F σ ι : Type*}
    [Field F] [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) (MvPolynomial σ F))
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    let B := A.map (MvPolynomial.rename (Option.some : σ → Option σ))
    (Matrix.fromBlocks
      (B.toBlocks₁₁ + (MvPolynomial.X none : MvPolynomial (Option σ) F) •
        (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Option σ) F)))
      B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂).det ≠ 0 ↔
      A.det ≠ 0 ∨ A.toBlocks₂₂.det ≠ 0 := by
  classical
  let e := MvPolynomial.optionEquivLeft F σ
  have hrename (q : MvPolynomial σ F) :
      e (MvPolynomial.rename (Option.some : σ → Option σ) q) = Polynomial.C q := by
    induction q using MvPolynomial.induction_on with
    | C a => simp [e, MvPolynomial.optionEquivLeft_C]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, MvPolynomial.rename_X, hp, e,
        MvPolynomial.optionEquivLeft_X_some]
  let B := A.map (MvPolynomial.rename (Option.some : σ → Option σ))
  let P := Matrix.fromBlocks
    (B.toBlocks₁₁ + (MvPolynomial.X none : MvPolynomial (Option σ) F) •
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) (MvPolynomial (Option σ) F)))
    B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
  have hp : P.map e.toRingHom = edgeMatrix A := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> simp [P, B, edgeMatrix,
        Matrix.toBlocks₁₁, Matrix.vecHead, Matrix.vecTail, hrename,
        show e (MvPolynomial.X none) = Polynomial.X from MvPolynomial.optionEquivLeft_X_none F σ]
    · simp [P, B, edgeMatrix, Matrix.toBlocks₁₂, hrename]
    · simp [P, B, edgeMatrix, Matrix.toBlocks₂₁, hrename]
    · simp [P, B, edgeMatrix, Matrix.toBlocks₂₂, hrename]
  have hdet : e P.det = (edgeMatrix A).det := by
    change e.toRingHom P.det = _
    rw [RingHom.map_det]
    exact congrArg Matrix.det hp
  change P.det ≠ 0 ↔ _
  rw [← map_ne_zero_iff e.toRingHom e.injective, show e.toRingHom P.det = _ from hdet]
  exact domain_polynomial_alternating_edge_nonzero_iff A hdiag hskew
end MatchingRank
end
section
/-!
# Mixed alternating matrices with independently marked edges
A list of marked edges supplies one distinct indeterminate per list position.
Its endpoints need not be distinct across positions. Restricting to a set of
vertices simply removes edges with an endpoint outside the set.
-/
open Finset Matrix
namespace MatchingRank
abbrev EdgeVariables {α : Type*} : List α → Type
  | [] => PEmpty
  | _ :: es => Option (EdgeVariables es)
variable {n : Type*} [DecidableEq n]
/-- The elementary alternating matrix of a marked edge. A loop contributes zero. -/
def markedEdge (R : Type*) [Ring R] (a b : n) : Matrix n n R :=
  Matrix.of fun i j => (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)
theorem markedEdge_diag {R : Type*} [Ring R] (a b i : n) : markedEdge R a b i i = 0 := by
  simp [markedEdge, and_comm]
theorem markedEdge_skew {R : Type*} [Ring R] (a b i j : n) :
    markedEdge R a b i j = -markedEdge R a b j i := by
  simp only [markedEdge, Matrix.of_apply]
  simp only [and_comm (a := j = a), and_comm (a := j = b), neg_sub]
/-- Add independent alternating edge variables to a constant matrix. -/
noncomputable def mixedEdgeMatrix {F : Type*} [Field F] (A : Matrix n n F) :
    (es : List (n × n)) → Matrix n n (MvPolynomial (EdgeVariables es) F)
  | [] => A.map (MvPolynomial.C : F →+* MvPolynomial PEmpty F)
  | (a, b) :: es =>
    (mixedEdgeMatrix A es).map (MvPolynomial.rename Option.some) +
      (MvPolynomial.X none : MvPolynomial (Option (EdgeVariables es)) F) • markedEdge _ a b
/-- Principal restriction to a chosen finite set of vertices. -/
abbrev principal {R : Type*} (A : Matrix n n R) (s : Finset n) : Matrix s s R :=
  A.submatrix (Subtype.val : s → n) (Subtype.val : s → n)
/-- A marking certificate recursively discards an edge or uses it and deletes its two endpoints.
The remaining principal minor must be nonsingular. Taking edges this way selects a matching. -/
def EdgeDeletion {F : Type*} [Field F] (A : Matrix n n F) :
    List (n × n) → Finset n → Prop
  | [], s => (principal A s).det ≠ 0
  | (a, b) :: es, s => EdgeDeletion A es s ∨
    (a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ EdgeDeletion A es ((s.erase a).erase b))
theorem mixedEdgeMatrix_diag {F : Type*} [Field F] (A : Matrix n n F)
    (hA : ∀ i, A i i = 0) (es : List (n × n)) :
    ∀ i, mixedEdgeMatrix A es i i = 0 := by
  induction es with
  | nil =>
    intro i
    change (MvPolynomial.C (A i i) : MvPolynomial PEmpty F) = 0
    rw [hA i, map_zero]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    intro i
    change MvPolynomial.rename (Option.some : EdgeVariables ps → _) (mixedEdgeMatrix A ps i i) +
      MvPolynomial.X none * markedEdge (MvPolynomial (Option (EdgeVariables ps)) F) a b i i = 0
    rw [ih i, map_zero, markedEdge_diag, mul_zero, add_zero]
theorem mixedEdgeMatrix_skew {F : Type*} [Field F] (A : Matrix n n F)
    (hA : ∀ i j, A i j = -A j i) (es : List (n × n)) :
    ∀ i j, mixedEdgeMatrix A es i j = -mixedEdgeMatrix A es j i := by
  induction es with
  | nil =>
    intro i j
    change (MvPolynomial.C (A i j) : MvPolynomial PEmpty F) = -MvPolynomial.C (A j i)
    rw [hA i j, map_neg]
  | cons p ps ih =>
    rcases p with ⟨a, b⟩
    intro i j
    let R := MvPolynomial (Option (EdgeVariables ps)) F
    let r := MvPolynomial.rename (R := F) (Option.some : EdgeVariables ps → Option (EdgeVariables ps))
    change r (mixedEdgeMatrix A ps i j) +
      MvPolynomial.X none * markedEdge R a b i j =
      -(r (mixedEdgeMatrix A ps j i) + MvPolynomial.X none * markedEdge R a b j i)
    rw [ih i j, map_neg, markedEdge_skew a b i j]
    ring
theorem principal_markedEdge_eq_zero {R : Type*} [Ring R] (s : Finset n)
    (a b : n) (h : a = b ∨ a ∉ s ∨ b ∉ s) :
    principal (markedEdge R a b) s = 0 := by
  apply Matrix.ext
  intro i j
  rcases h with (rfl | ha | hb)
  · simp [markedEdge, Matrix.submatrix_apply]
  · have hi : i.val ≠ a := fun he => ha (he ▸ i.property)
    have hj : j.val ≠ a := fun he => ha (he ▸ j.property)
    simp [markedEdge, Matrix.submatrix_apply, hi, hj]
  · have hi : i.val ≠ b := fun he => hb (he ▸ i.property)
    have hj : j.val ≠ b := fun he => hb (he ▸ j.property)
    simp [markedEdge, Matrix.submatrix_apply, hi, hj]
private def endpointMap (s : Finset n) (a b : n) (ha : a ∈ s) (hb : b ∈ s) :
    Fin 2 ⊕ ↥((s.erase a).erase b) → ↥s :=
  Sum.elim
    (fun i => if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩)
    (fun i => ⟨i.val, Finset.mem_erase.mp (Finset.mem_erase.mp i.property).2 |>.2⟩)
/-- Put two distinct marked endpoints first and the remaining vertices afterward. -/
noncomputable def endpointEquiv (s : Finset n) (a b : n) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : (Fin 2 ⊕ ↥((s.erase a).erase b)) ≃ ↥s :=
  Equiv.ofBijective (endpointMap s a b ha hb) <| by
    constructor
    · intro x y h
      rcases x with i | i <;> rcases y with j | j
      · have he := congrArg Subtype.val h
        fin_cases i <;> fin_cases j <;> simp [endpointMap, hab, hab.symm] at he ⊢
      · have hea : j.val ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp j.property).2).1
        have heb : j.val ≠ b := (Finset.mem_erase.mp j.property).1
        have he := congrArg Subtype.val h
        fin_cases i <;> simp [endpointMap, hea.symm, heb.symm] at he
      · have hea : i.val ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp i.property).2).1
        have heb : i.val ≠ b := (Finset.mem_erase.mp i.property).1
        have he := congrArg Subtype.val h
        fin_cases j <;> simp [endpointMap, hea, heb] at he
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun w : ↥s => w.val) h))
    · intro x
      by_cases hxa : x.val = a
      · exact ⟨Sum.inl 0, Subtype.ext (by simp [endpointMap, hxa])⟩
      · by_cases hxb : x.val = b
        · exact ⟨Sum.inl 1, Subtype.ext (by simp [endpointMap, hxb])⟩
        · exact ⟨Sum.inr ⟨x.val, Finset.mem_erase.mpr ⟨hxb,
              Finset.mem_erase.mpr ⟨hxa, x.property⟩⟩⟩, rfl⟩
@[simp] theorem endpointEquiv_zero (s : Finset n) (a b : n) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : (endpointEquiv s a b ha hb hab (Sum.inl 0)).val = a := by
  simp [endpointEquiv, endpointMap]
@[simp] theorem endpointEquiv_one (s : Finset n) (a b : n) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : (endpointEquiv s a b ha hb hab (Sum.inl 1)).val = b := by
  simp [endpointEquiv, endpointMap]
@[simp] theorem endpointEquiv_inr (s : Finset n) (a b : n) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (i : ↥((s.erase a).erase b)) :
    (endpointEquiv s a b ha hb hab (Sum.inr i)).val = i.val := rfl
theorem principal_markedEdge_reindex {R : Type*} [Ring R] (s : Finset n)
    (a b : n) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    let e := endpointEquiv s a b ha hb hab
    (principal (markedEdge R a b) s).submatrix e e =
      Matrix.fromBlocks (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) R) 0 0 0 := by
  dsimp only
  apply Matrix.ext
  rintro (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;>
      simp [markedEdge, Matrix.submatrix_apply, hab, hab.symm]
  · have hja : j.val ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp j.property).2).1
    have hjb : j.val ≠ b := (Finset.mem_erase.mp j.property).1
    fin_cases i <;> simp [markedEdge, Matrix.submatrix_apply, hja, hjb]
  · have hia : i.val ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp i.property).2).1
    have hib : i.val ≠ b := (Finset.mem_erase.mp i.property).1
    fin_cases j <;> simp [markedEdge, Matrix.submatrix_apply, hia, hib]
  · have hia : i.val ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp i.property).2).1
    have hib : i.val ≠ b := (Finset.mem_erase.mp i.property).1
    simp [markedEdge, Matrix.submatrix_apply, hia, hib]
end MatchingRank
end
section
/-!
# The all-edge mixed determinant criterion
The determinant of a principal restriction of the mixed matrix is nonzero exactly
when one can choose a matching of the marked edges whose deletion leaves a nonsingular
constant principal restriction. This is the determinant criterion of Murota, as used in
Geelen–Iwata, Theorem 2.6, with explicit independent variables over an arbitrary field.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
private theorem principal_cons {A : Matrix n n F} (a b : n) (es : List (n × n))
    (s : Finset n) :
    principal (mixedEdgeMatrix A ((a,b)::es)) s =
    (principal (mixedEdgeMatrix A es) s).map (MvPolynomial.rename Option.some) +
      (MvPolynomial.X none : MvPolynomial (Option (EdgeVariables es)) F) •
        principal (markedEdge _ a b) s := rfl
private theorem inactive_edge_det {A : Matrix n n F} (a b : n) (es : List (n × n))
    (s : Finset n) (h : a = b ∨ a ∉ s ∨ b ∉ s) :
    (principal (mixedEdgeMatrix A ((a,b)::es)) s).det ≠ 0 ↔
      (principal (mixedEdgeMatrix A es) s).det ≠ 0 := by
  rw [principal_cons, principal_markedEdge_eq_zero s a b h, smul_zero, add_zero]
  let r := (MvPolynomial.rename (Option.some : EdgeVariables es → _)
    (R := F)).toRingHom
  change (r.mapMatrix (principal (mixedEdgeMatrix A es) s)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  exact map_ne_zero_iff r (MvPolynomial.rename_injective _ (Option.some_injective _))
private theorem active_edge_det {A : Matrix n n F} (a b : n) (es : List (n × n))
    (s : Finset n) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i) :
    (principal (mixedEdgeMatrix A ((a,b)::es)) s).det ≠ 0 ↔
      (principal (mixedEdgeMatrix A es) s).det ≠ 0 ∨
      (principal (mixedEdgeMatrix A es) ((s.erase a).erase b)).det ≠ 0 := by
  let T := MvPolynomial (Option (EdgeVariables es)) F
  let r := MvPolynomial.rename (Option.some : EdgeVariables es → Option (EdgeVariables es))
    (R := F)
  let t := (s.erase a).erase b
  let e := endpointEquiv s a b ha hb hab
  let M := principal (mixedEdgeMatrix A es) s
  let N := M.submatrix e e
  let B := N.map r
  let Q := Matrix.fromBlocks
    (B.toBlocks₁₁ + (MvPolynomial.X none : T) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) T))
    B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
  let D := principal (mixedEdgeMatrix A ((a,b)::es)) s
  have hD : D.submatrix e e = Q := by
    change (principal (mixedEdgeMatrix A ((a,b)::es)) s).submatrix e e = Q
    rw [principal_cons]
    change B + (MvPolynomial.X none : T) •
      (principal (markedEdge T a b) s).submatrix e e = Q
    have hEdge : (principal (markedEdge T a b) s).submatrix e e =
        Matrix.fromBlocks (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) T) 0 0 0 :=
      principal_markedEdge_reindex s a b ha hb hab
    rw [hEdge]
    apply Matrix.ext
    rintro (i | i) (j | j)
    · rfl
    · simp [Q, Matrix.toBlocks₁₂]
    · simp [Q, Matrix.toBlocks₂₁]
    · simp [Q, Matrix.toBlocks₂₂]
  have hbot : N.toBlocks₂₂ = principal (mixedEdgeMatrix A es) t := rfl
  have hdiag' (i : Fin 2 ⊕ ↥t) : N i i = 0 :=
    mixedEdgeMatrix_diag A hdiag es (e i).val
  have hskew' (i j : Fin 2 ⊕ ↥t) : N i j = -N j i :=
    mixedEdgeMatrix_skew A hskew es (e i).val (e j).val
  have hm := mvPolynomial_alternating_edge_nonzero_iff N hdiag' hskew'
  change Q.det ≠ 0 ↔ N.det ≠ 0 ∨ N.toBlocks₂₂.det ≠ 0 at hm
  have hDdet : (D.submatrix e e).det = D.det := Matrix.det_submatrix_equiv_self e D
  have hNdet : N.det = M.det := Matrix.det_submatrix_equiv_self e M
  rw [← hD, hDdet, hNdet, hbot] at hm
  exact hm
/-- The full determinant criterion, for every list of independent edge variables
and every principal restriction of the vertex set. -/
theorem mixed_edge_det_nonzero_iff (A : Matrix n n F)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (es : List (n × n)) (s : Finset n) :
    (principal (mixedEdgeMatrix A es) s).det ≠ 0 ↔ EdgeDeletion A es s := by
  induction es generalizing s with
  | nil =>
    let r : F →+* MvPolynomial PEmpty F := MvPolynomial.C
    change (r.mapMatrix (principal A s)).det ≠ 0 ↔ (principal A s).det ≠ 0
    rw [← RingHom.map_det]
    exact map_ne_zero_iff r (MvPolynomial.C_injective _ _)
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    by_cases hab : a = b
    · rw [inactive_edge_det a b es s (Or.inl hab), ih, EdgeDeletion]
      simp [hab]
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · rw [active_edge_det a b es s ha hb hab hdiag hskew, ih, ih, EdgeDeletion]
        simp [hab, ha, hb]
      · rw [inactive_edge_det a b es s (Or.inr (Or.inr hb)), ih, EdgeDeletion]
        simp [hb]
    · rw [inactive_edge_det a b es s (Or.inr (Or.inl ha)), ih, EdgeDeletion]
      simp [ha]
end MatchingRank
end
section
/-!
# Matchings selected by the mixed determinant criterion
This file expresses the recursive deletion criterion as a finite set of marked
edges with pairwise disjoint endpoints and a nonsingular remaining principal block.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
/-- The two endpoint vertices of a marked edge. -/
def markedEndpoints (e : n × n) : Finset n := {e.1, e.2}
/-- A selection of marked edges with disjoint endpoints in the given vertex set. -/
def IsMarkedMatching (es : List (n × n)) (s : Finset n) (M : Finset (n × n)) : Prop :=
  (∀ e ∈ M, e ∈ es ∧ e.1 ≠ e.2 ∧ markedEndpoints e ⊆ s) ∧
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (markedEndpoints e) (markedEndpoints f)
private theorem remaining_insert (s : Finset n) (a b : n) (M : Finset (n × n)) :
    s \ (insert (a,b) M).biUnion markedEndpoints =
      ((s.erase a).erase b) \ M.biUnion markedEndpoints := by
  ext x
  simp only [Finset.biUnion_insert, markedEndpoints, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
  tauto
private theorem disjoint_of_subset_erased {a b : n} {s t : Finset n}
    (h : t ⊆ (s.erase a).erase b) : Disjoint (markedEndpoints (a,b)) t := by
  rw [Finset.disjoint_left]
  intro x hx ht
  have hxb := (Finset.mem_erase.mp (h ht)).1
  have hxa := (Finset.mem_erase.mp (Finset.mem_erase.mp (h ht)).2).1
  have he : x = a ∨ x = b :=
    (Finset.mem_insert.mp hx).imp_right Finset.mem_singleton.mp
  exact he.elim hxa hxb
private theorem subset_erased_of_disjoint {a b : n} {s t : Finset n} (h : t ⊆ s)
    (hd : Disjoint (markedEndpoints (a,b)) t) : t ⊆ (s.erase a).erase b := by
  intro x hx
  have hxa : x ≠ a := by
    intro he
    exact Finset.disjoint_left.mp hd (Finset.mem_insert.mpr (Or.inl he)) hx
  have hxb : x ≠ b := by
    intro he
    exact Finset.disjoint_left.mp hd
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he))) hx
  exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, h hx⟩⟩
theorem edgeDeletion_iff_exists_markedMatching (A : Matrix n n F)
    (es : List (n × n)) (s : Finset n) :
    EdgeDeletion A es s ↔
      ∃ M : Finset (n × n), IsMarkedMatching es s M ∧
        (principal A (s \ M.biUnion markedEndpoints)).det ≠ 0 := by
  induction es generalizing s with
  | nil =>
    change (principal A s).det ≠ 0 ↔ _
    constructor
    · intro h
      refine ⟨∅, by simp [IsMarkedMatching], ?_⟩
      have he : s \ (∅ : Finset (n × n)).biUnion markedEndpoints = s := by simp
      rwa [he]
    · rintro ⟨M, hM, hd⟩
      have h0 : M = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he =>
        List.not_mem_nil (hM.1 e he).1
      subst M
      have he : s \ (∅ : Finset (n × n)).biUnion markedEndpoints = s := by simp
      rwa [he] at hd
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change (EdgeDeletion A es s ∨
      (a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ EdgeDeletion A es ((s.erase a).erase b))) ↔ _
    constructor
    · rintro (h | ⟨hab, ha, hb, h⟩)
      · obtain ⟨M, hM, hd⟩ := (ih s).mp h
        exact ⟨M, ⟨fun e he =>
          ⟨List.mem_cons_of_mem _ (hM.1 e he).1, (hM.1 e he).2⟩, hM.2⟩, hd⟩
      · obtain ⟨M, hM, hd⟩ := (ih ((s.erase a).erase b)).mp h
        have hss : (s.erase a).erase b ⊆ s := (Finset.erase_subset _ _).trans
          (Finset.erase_subset _ _)
        refine ⟨insert (a,b) M, ⟨?_, ?_⟩, ?_⟩
        · intro e he
          rcases Finset.mem_insert.mp he with (rfl | he)
          · refine ⟨List.mem_cons_self, hab, ?_⟩
            intro x hx
            rcases Finset.mem_insert.mp hx with (rfl | hx)
            · exact ha
            · rw [Finset.mem_singleton.mp hx]
              exact hb
          · have h := hM.1 e he
            exact ⟨List.mem_cons_of_mem _ h.1, h.2.1, h.2.2.trans hss⟩
        · intro e he f hf hne
          rcases Finset.mem_insert.mp he with (rfl | he) <;>
            rcases Finset.mem_insert.mp hf with (rfl | hf)
          · exact (hne rfl).elim
          · exact disjoint_of_subset_erased (hM.1 f hf).2.2
          · exact (disjoint_of_subset_erased (hM.1 e he).2.2).symm
          · exact hM.2 e he f hf hne
        · rwa [remaining_insert]
    · rintro ⟨M, hM, hd⟩
      by_cases he : (a,b) ∈ M
      · have hmark := hM.1 (a,b) he
        have ha : a ∈ s := hmark.2.2 (by simp [markedEndpoints])
        have hb : b ∈ s := hmark.2.2 (by simp [markedEndpoints])
        let T := M.erase (a,b)
        have hT : T ⊆ M := Finset.erase_subset _ _
        have hins : insert (a,b) T = M := Finset.insert_erase he
        refine Or.inr ⟨hmark.2.1, ha, hb, (ih ((s.erase a).erase b)).mpr ⟨T, ⟨?_, ?_⟩, ?_⟩⟩
        · intro f hf
          have hf' := hM.1 f (hT hf)
          have hfne : f ≠ (a,b) := (Finset.mem_erase.mp hf).1
          have hfes : f ∈ es := (List.mem_cons.mp hf'.1).resolve_left hfne
          refine ⟨hfes, hf'.2.1, ?_⟩
          exact subset_erased_of_disjoint hf'.2.2
            (hM.2 (a,b) he f (hT hf) hfne.symm)
        · intro e he f hf hne
          exact hM.2 e (hT he) f (hT hf) hne
        · rw [← remaining_insert, hins]
          exact hd
      · refine Or.inl ((ih s).mpr ⟨M, ⟨?_, hM.2⟩, hd⟩)
        intro f hf
        have hf' := hM.1 f hf
        exact ⟨(List.mem_cons.mp hf'.1).resolve_left (fun h => he (h ▸ hf)), hf'.2⟩
/-- Murota's full criterion over any field, with explicit independent edge variables. -/
theorem mixed_edge_det_nonzero_iff_exists_markedMatching (A : Matrix n n F)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (es : List (n × n)) (s : Finset n) :
    (principal (mixedEdgeMatrix A es) s).det ≠ 0 ↔
      ∃ M : Finset (n × n), IsMarkedMatching es s M ∧
        (principal A (s \ M.biUnion markedEndpoints)).det ≠ 0 :=
  (mixed_edge_det_nonzero_iff A hdiag hskew es s).trans
    (edgeDeletion_iff_exists_markedMatching A es s)
end MatchingRank
end
section
/-!
# Adding an even matched vertex set
An independent marking on an even clique can cover every vertex. Combining such a
marking with the determinant certificate for a disjoint principal block preserves
nonsingularity. These are the matching steps in Geelen–Iwata, Proposition 3.2.
-/
open Finset Matrix
namespace MatchingRank
variable {n : Type*} [DecidableEq n]
/-- Between each two different vertices there is an available marked edge,
in at least one orientation. -/
def MarkedClique (es : List (n × n)) (s : Finset n) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ((a,b) ∈ es ∨ (b,a) ∈ es)
private theorem insert_edge_of_disjoint_selection {es : List (n × n)} {s : Finset n}
    {p : n × n} {M : Finset (n × n)}
    (hp : p ∈ es) (hpne : p.1 ≠ p.2) (hps : markedEndpoints p ⊆ s)
    (hM : IsMarkedMatching es (s \ markedEndpoints p) M) :
    IsMarkedMatching es s (insert p M) := by
  constructor
  · intro e he
    rcases Finset.mem_insert.mp he with (rfl | he)
    · exact ⟨hp, hpne, hps⟩
    · have h := hM.1 e he
      exact ⟨h.1, h.2.1, h.2.2.trans Finset.sdiff_subset⟩
  · intro e he f hf hne
    rcases Finset.mem_insert.mp he with (hep | hem) <;>
      rcases Finset.mem_insert.mp hf with (hfp | hfm)
    · exact (hne (hep.trans hfp.symm)).elim
    · rw [hep]
      exact ((Finset.subset_sdiff.mp (hM.1 f hfm).2.2).2).symm
    · rw [hfp]
      exact (Finset.subset_sdiff.mp (hM.1 e hem).2.2).2
    · exact hM.2 e hem f hfm hne
/-- Every even clique in the marked graph has a full marked matching. -/
theorem exists_perfect_markedMatching_of_even_clique (es : List (n × n)) (s : Finset n)
    (hc : MarkedClique es s) (heven : Even s.card) :
    ∃ M : Finset (n × n), IsMarkedMatching es s M ∧ M.biUnion markedEndpoints = s := by
  induction s using Finset.strongInduction with
  | H s ih =>
    obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · exact ⟨∅, by simp [IsMarkedMatching], by simp⟩
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a,ha⟩
    have htwo : 2 ≤ s.card := by obtain ⟨k,hk⟩ := heven; omega
    have hs' : (s.erase a).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem ha]
      omega
    obtain ⟨b,hb⟩ := hs'
    have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hbs : b ∈ s := (Finset.mem_erase.mp hb).2
    have hp : ∃ p : n × n, p ∈ es ∧ p.1 ≠ p.2 ∧ markedEndpoints p = {a,b} := by
      rcases hc a ha b hbs hab with (hin | hin)
      · exact ⟨(a,b), hin, hab, rfl⟩
      · exact ⟨(b,a), hin, hab.symm, Finset.pair_comm _ _⟩
    obtain ⟨p,hp,hpne,hend⟩ := hp
    have hks : markedEndpoints p ⊆ s := by
      rw [hend]
      intro x hx
      rcases Finset.mem_insert.mp hx with (rfl | hx)
      · exact ha
      · rw [Finset.mem_singleton.mp hx]
        exact hbs
    let r := s \ markedEndpoints p
    have hsubset : r ⊆ s := Finset.sdiff_subset
    have hss : r ⊂ s := Finset.sdiff_ssubset hks (by rw [hend]; simp)
    have hrc : MarkedClique es r :=
      fun x hx y hy hxy => hc x (hsubset hx) y (hsubset hy) hxy
    have hre : Even r.card := by
      change Even (s \ markedEndpoints p).card
      rw [Finset.card_sdiff_of_subset hks, hend, Finset.card_pair hab]
      obtain ⟨k,hk⟩ := heven
      exact ⟨k-1, by omega⟩
    obtain ⟨M,hM,hcover⟩ := ih r hss hrc hre
    refine ⟨insert p M, insert_edge_of_disjoint_selection hp hpne hks hM, ?_⟩
    rw [Finset.biUnion_insert, hcover]
    ext v
    simp only [Finset.mem_union, r, Finset.mem_sdiff]
    exact ⟨fun h => h.elim (fun hv => hks hv) And.left,
      fun h => by by_cases hv : v ∈ markedEndpoints p
                  · exact Or.inl hv
                  · exact Or.inr ⟨h,hv⟩⟩
/-- Adjoining a disjoint fully matched set preserves the nonzero principal determinant
of a mixed alternating matrix. -/
theorem mixed_det_union_ne_zero_of_perfect_matching {F : Type*} [Field F]
    (A : Matrix n n F) (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (es : List (n × n)) (s t : Finset n) (hst : Disjoint s t)
    (hs : (principal (mixedEdgeMatrix A es) s).det ≠ 0)
    (M : Finset (n × n)) (hM : IsMarkedMatching es t M)
    (hcover : M.biUnion markedEndpoints = t) :
    (principal (mixedEdgeMatrix A es) (s ∪ t)).det ≠ 0 := by
  have hcriterion := mixed_edge_det_nonzero_iff_exists_markedMatching A hdiag hskew es
  obtain ⟨N,hN,hd⟩ := (hcriterion s).mp hs
  refine (hcriterion (s ∪ t)).mpr ⟨N ∪ M, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with (he | he)
    · have h := hN.1 e he
      exact ⟨h.1,h.2.1,h.2.2.trans Finset.subset_union_left⟩
    · have h := hM.1 e he
      exact ⟨h.1,h.2.1,h.2.2.trans Finset.subset_union_right⟩
  · intro e he f hf hne
    rcases Finset.mem_union.mp he with (he | he) <;>
      rcases Finset.mem_union.mp hf with (hf | hf)
    · exact hN.2 e he f hf hne
    · exact hst.mono (hN.1 e he).2.2 (hM.1 f hf).2.2
    · exact hst.symm.mono (hM.1 e he).2.2 (hN.1 f hf).2.2
    · exact hM.2 e he f hf hne
  · have hres : (s ∪ t) \ (N ∪ M).biUnion markedEndpoints =
        s \ N.biUnion markedEndpoints := by
      rw [Finset.union_biUnion, hcover]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      have h : ¬ (x ∈ s ∧ x ∈ t) := fun hxt => Finset.disjoint_left.mp hst hxt.1 hxt.2
      tauto
    rwa [hres]
end MatchingRank
end
section
/-!
# Principal augmentation by two vertices
If a nonsingular principal minor does not already attain the rank of a specified
bordered rectangular submatrix, one vertex from the row border and one from the
column border extend it to a nonsingular principal minor of an alternating matrix.
This is the rank step used in Geelen–Iwata, Proposition 3.2.
-/
open Matrix Module
namespace MatchingRank
variable {F : Type*} [Field F] {n y x z : Type*}
  [Fintype y] [Fintype x] [Fintype z] [DecidableEq y]
private theorem det_ne_zero_of_full_rank {i : Type*} [Fintype i] [DecidableEq i]
    (A : Matrix i i F) (h : A.rank = Fintype.card i) : A.det ≠ 0 := by
  have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + finrank F (LinearMap.ker A.mulVecLin) = finrank F (i → F) at hr
  rw [Module.finrank_pi] at hr
  have hk : finrank F (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hz : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk
  have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hz)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hu)
/-- A rectangular rank gain over a nonsingular principal minor of an alternating
matrix gives a principal rank gain of two. The row and column witnesses are taken
from the indicated borders. -/
theorem exists_principal_extension_of_bordered_rank (A : Matrix n n F)
    (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (f : y → n) (u : x → n) (v : z → n)
    (hf : (A.submatrix f f).det ≠ 0)
    (hr : Fintype.card y < (A.submatrix (Sum.elim f u) (Sum.elim f v)).rank) :
    ∃ (i : x) (j : z),
      (A.submatrix (Sum.elim f ![u i,v j]) (Sum.elim f ![u i,v j])).det ≠ 0 := by
  classical
  let K := A.submatrix f f
  let B := A.submatrix f v
  let C := A.submatrix u f
  let D := A.submatrix u v
  let E := C * K⁻¹
  have hk : IsUnit K.det := isUnit_iff_ne_zero.mpr hf
  have he : E * K = C := by
    rw [show E = C*K⁻¹ from rfl, Matrix.mul_assoc, Matrix.nonsing_inv_mul K hk, Matrix.mul_one]
  have hBord : A.submatrix (Sum.elim f u) (Sum.elim f v) =
      Matrix.fromBlocks K B C D := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  have hSchur : D ≠ E * B := by
    intro heq
    have hfac : Matrix.fromBlocks K B C D =
        (Matrix.fromRows (1 : Matrix y y F) E) * (Matrix.fromCols K B) := by
      rw [Matrix.fromRows_mul_fromCols, Matrix.one_mul, Matrix.one_mul, he, heq]
    rw [hBord, hfac] at hr
    have hle := Matrix.rank_mul_le_left
      (Matrix.fromRows (1 : Matrix y y F) E) (Matrix.fromCols K B)
    exact (not_lt_of_ge (hle.trans (Matrix.rank_le_card_width _))) hr
  have hEntry : ∃ (i : x) (j : z), D i j ≠ (E * B) i j := by
    by_contra! h
    exact hSchur (Matrix.ext h)
  obtain ⟨i,j,hij⟩ := hEntry
  let f₀ : y ⊕ Fin 1 → n := Sum.elim f (fun _ => u i)
  let f₁ : y ⊕ Fin 1 → n := Sum.elim f (fun _ => v j)
  let R := A.submatrix f₀ f₁
  have hR : R = Matrix.fromBlocks K (B.submatrix id (fun _ : Fin 1 => j))
      (C.submatrix (fun _ : Fin 1 => i) id)
      (D.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)) := by
    apply Matrix.ext
    rintro (a | a) (b | b) <;> rfl
  have hRdet : R.det ≠ 0 := by
    let : Invertible K := Matrix.invertibleOfIsUnitDet K hk
    rw [hR, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one]
    exact mul_ne_zero hf (sub_ne_zero.mpr hij)
  let g : y ⊕ Fin 2 → n := Sum.elim f ![u i,v j]
  let Q := A.submatrix g g
  let a : y ⊕ Fin 1 → y ⊕ Fin 2 := Sum.map id (fun _ => 0)
  let b : y ⊕ Fin 1 → y ⊕ Fin 2 := Sum.map id (fun _ => 1)
  have hQR : Q.submatrix a b = R := by
    apply Matrix.ext
    rintro (a | a) (b | b) <;> rfl
  have hlo := Matrix.rank_submatrix_le Q a b
  rw [hQR, Matrix.rank_of_det_ne_zero hRdet, Fintype.card_sum, Fintype.card_fin] at hlo
  have hhi := Matrix.rank_le_card_width Q
  rw [Fintype.card_sum, Fintype.card_fin] at hhi
  have hKpar := even_rank_of_alternating K
    (fun i => hdiag (f i)) (fun i j => hskew (f i) (f j))
  rw [Matrix.rank_of_det_ne_zero (show K.det ≠ 0 from hf)] at hKpar
  have hQpar := even_rank_of_alternating Q
    (fun i => hdiag (g i)) (fun i j => hskew (g i) (g j))
  refine ⟨i,j,det_ne_zero_of_full_rank Q ?_⟩
  rw [Fintype.card_sum, Fintype.card_fin]
  obtain ⟨a, ha⟩ := hKpar
  obtain ⟨b, hb⟩ := hQpar
  omega
end MatchingRank
end
section
/-!
# Finite-set principal minor augmentation
Convert the bordered rank argument to the finite-set indexing used in the
critical-series-class decomposition.
-/
open Finset Matrix Module
namespace MatchingRank
variable {n : Type*} [DecidableEq n]
/-- On disjoint sets, the subtype of their union is equivalent to their sum. -/
noncomputable def unionIndex (s t : Finset n) (h : Disjoint s t) : (↥s ⊕ ↥t) ≃ ↥(s ∪ t) :=
  Equiv.ofBijective (Sum.elim
    (fun i : ↥s => (⟨i.val, Finset.mem_union_left _ i.property⟩ : ↥(s ∪ t)))
    (fun j : ↥t => ⟨j.val, Finset.mem_union_right _ j.property⟩)) <| by
    constructor
    · intro p q he
      have hh := congrArg (fun w : ↥(s ∪ t) => w.val) he
      rcases p with i | i <;> rcases q with j | j
      · exact congrArg Sum.inl (Subtype.ext hh)
      · exact (Finset.disjoint_left.mp h i.property (hh ▸ j.property)).elim
      · exact (Finset.disjoint_left.mp h (hh ▸ j.property) i.property).elim
      · exact congrArg Sum.inr (Subtype.ext hh)
    · intro i
      rcases Finset.mem_union.mp i.property with (hi | hi)
      · exact ⟨Sum.inl ⟨i.val,hi⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i.val,hi⟩, rfl⟩
@[simp] theorem unionIndex_inl_val (s t : Finset n) (h : Disjoint s t) (i : ↥s) :
    (unionIndex s t h (Sum.inl i)).val = i.val := rfl
@[simp] theorem unionIndex_inr_val (s t : Finset n) (h : Disjoint s t) (i : ↥t) :
    (unionIndex s t h (Sum.inr i)).val = i.val := rfl
private noncomputable def pairIndex (a b : n) (h : a ≠ b) : Fin 2 ≃ ↥({a,b} : Finset n) :=
  Equiv.ofBijective
    (fun i => if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩) <| by
    constructor
    · intro i j he
      have hh := congrArg (fun v : ↥({a,b} : Finset n) => v.val) he
      fin_cases i <;> fin_cases j <;> simp [h,h.symm] at hh ⊢
    · intro v
      rcases Finset.mem_insert.mp v.property with (hv | hv)
      · exact ⟨0, Subtype.ext hv.symm⟩
      · exact ⟨1, Subtype.ext (Finset.mem_singleton.mp hv).symm⟩
/-- Bordered rank augmentation stated for three pairwise disjoint sets of vertices. -/
theorem exists_principal_extension_finset {F : Type*} [Field F]
    (A : Matrix n n F) (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (s u v : Finset n) (hsu : Disjoint s u) (hsv : Disjoint s v) (huv : Disjoint u v)
    (hs : (principal A s).det ≠ 0)
    (hr : s.card < (A.submatrix (Subtype.val : ↥(s∪u) → n)
      (Subtype.val : ↥(s∪v) → n)).rank) :
    ∃ i ∈ u, ∃ j ∈ v, (principal A (s ∪ {i,j})).det ≠ 0 := by
  let fu : ↥s ⊕ ↥u → n := Sum.elim Subtype.val Subtype.val
  let fv : ↥s ⊕ ↥v → n := Sum.elim Subtype.val Subtype.val
  let C := A.submatrix (Subtype.val : ↥(s∪u) → n) (Subtype.val : ↥(s∪v) → n)
  have he : A.submatrix fu fv = C.submatrix (unionIndex s u hsu) (unionIndex s v hsv) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  have hr' : Fintype.card ↥s < (A.submatrix fu fv).rank := by
    rw [he, Matrix.rank_submatrix, Fintype.card_coe]
    exact hr
  obtain ⟨i,j,hij⟩ := exists_principal_extension_of_bordered_rank A hdiag hskew
    (Subtype.val : ↥s → n) (Subtype.val : ↥u → n) (Subtype.val : ↥v → n) hs hr'
  have hne : i.val ≠ j.val := fun h =>
    Finset.disjoint_left.mp huv i.property (h ▸ j.property)
  let t : Finset n := {i.val,j.val}
  have hst : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro k hk ht
    rcases Finset.mem_insert.mp ht with (rfl | ht)
    · exact Finset.disjoint_left.mp hsu hk i.property
    · have he := Finset.mem_singleton.mp ht
      exact Finset.disjoint_left.mp hsv (he ▸ hk) j.property
  let e : (↥s ⊕ Fin 2) ≃ ↥(s ∪ t) :=
    (Equiv.sumCongr (Equiv.refl ↥s) (pairIndex i.val j.val hne)).trans (unionIndex s t hst)
  let f : ↥s ⊕ Fin 2 → n := Sum.elim Subtype.val ![i.val,j.val]
  have hf (x : ↥s ⊕ Fin 2) : f x = (e x).val := by
    rcases x with x | x
    · rfl
    · fin_cases x <;> rfl
  have hm : A.submatrix f f = (principal A (s ∪ t)).submatrix e e := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.submatrix_apply, hf]
  change (A.submatrix f f).det ≠ 0 at hij
  rw [hm, Matrix.det_submatrix_equiv_self] at hij
  exact ⟨i.val,i.property,j.val,j.property,hij⟩
/-- If the exterior rows indexed by a nonsingular principal set already account for
the border rows, deleting the latter rows preserves the exterior-column rank. -/
theorem exterior_rank_eq_of_border_rank_le {F : Type*} [Field F] [Fintype n]
    (A : Matrix n n F) (x s : Finset n) (hsx : s ⊆ xᶜ)
    (hs : (principal A s).det ≠ 0)
    (hr : (A.submatrix (Subtype.val : ↥(s∪x) → n) (Subtype.val : ↥xᶜ → n)).rank ≤ s.card) :
    (A.submatrix id (Subtype.val : ↥xᶜ → n)).rank = (principal A xᶜ).rank := by
  let B := A.submatrix id (Subtype.val : ↥xᶜ → n)
  let Bₛ := B.submatrix (Subtype.val : ↥s → n) id
  let Bₓ := B.submatrix (Subtype.val : ↥(s ∪ x) → n) id
  let Bs := Submodule.span F (Set.range Bₛ.row)
  let Bx := Submodule.span F (Set.range Bₓ.row)
  let bt := principal A xᶜ
  have hrs : s.card ≤ Bₛ.rank := by
    let e : ↥s → ↥xᶜ := fun i => ⟨i.val, hsx i.property⟩
    have hle := Matrix.rank_submatrix_le Bₛ id e
    change (principal A s).rank ≤ Bₛ.rank at hle
    rw [Matrix.rank_of_det_ne_zero hs, Fintype.card_coe] at hle
    exact hle
  have hle : Bs ≤ Bx := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i.val, Finset.mem_union_left _ i.property⟩, rfl⟩
  have he : Bs = Bx := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h₁ : s.card ≤ finrank F Bs := (Matrix.rank_eq_finrank_span_row Bₛ) ▸ hrs
    have h₂ : finrank F Bx ≤ s.card := (Matrix.rank_eq_finrank_span_row Bₓ) ▸ hr
    have h₃ := Submodule.finrank_mono hle
    omega
  have hst : Bs ≤ Submodule.span F (Set.range bt.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨⟨i.val, hsx i.property⟩, rfl⟩
  have hall : Submodule.span F (Set.range B.row) ≤ Submodule.span F (Set.range bt.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ x
    · apply hst
      rw [he]
      exact Submodule.subset_span ⟨⟨i, Finset.mem_union_right _ hi⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨i, Finset.mem_compl.mpr hi⟩, rfl⟩
  apply le_antisymm
  · rw [show (A.submatrix id (Subtype.val : ↥xᶜ → n)) = B from rfl,
      show principal A xᶜ = bt from rfl, Matrix.rank_eq_finrank_span_row B,
      Matrix.rank_eq_finrank_span_row bt]
    exact Submodule.finrank_mono hall
  · exact Matrix.rank_submatrix_le B Subtype.val id
end MatchingRank
end
section
/-!
# The maximal-class odd block for mixed alternating matrices
A partition of the vertices into marked cliques supplies the maximal odd-class
selection in Geelen–Iwata, Proposition 3.2. The ranks are taken over the fraction
field of the natural ring of independent edge indeterminates.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Fintype n] [Field F]
/-- Evaluate the mixed matrix in the fraction field of all its edge variables. -/
noncomputable def mixedFractionMatrix (A : Matrix n n F) (es : List (n × n)) :
    Matrix n n (FractionRing (MvPolynomial (EdgeVariables es) F)) :=
  (mixedEdgeMatrix A es).map (algebraMap _ _)
omit [Fintype n] in
private theorem mixed_fraction_principal_det_iff (A : Matrix n n F) (es : List (n × n))
    (s : Finset n) :
    (principal (mixedFractionMatrix A es) s).det ≠ 0 ↔
      (principal (mixedEdgeMatrix A es) s).det ≠ 0 := by
  let j : MvPolynomial (EdgeVariables es) F →+*
      FractionRing (MvPolynomial (EdgeVariables es) F) := algebraMap _ _
  change (j.mapMatrix (principal (mixedEdgeMatrix A es) s)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  exact map_ne_zero_iff j (IsFractionRing.injective (MvPolynomial (EdgeVariables es) F)
    (FractionRing (MvPolynomial (EdgeVariables es) F)))
omit [Fintype n] in
private theorem disjoint_pair_erase_left (s : Finset n) {a b : n} (hb : b ∉ s) :
    Disjoint ({a,b} : Finset n) (s.erase a) := by
  rw [Finset.disjoint_left]
  intro x hpair hxs
  rcases Finset.mem_insert.mp hpair with (rfl | hpair)
  · exact (Finset.mem_erase.mp hxs).1 rfl
  · exact hb ((Finset.mem_singleton.mp hpair) ▸ (Finset.mem_erase.mp hxs).2)
omit [Fintype n] in
private theorem even_card_erase_of_odd (s : Finset n) (a : n) (ha : a ∈ s)
    (h : Odd s.card) : Even (s.erase a).card := by
  rw [Finset.card_erase_of_mem ha]
  obtain ⟨k,hk⟩ := h
  exact ⟨k,by omega⟩
omit [Fintype n] in
private theorem union_pair_erase_eq (Y X Z : Finset n) {a b : n} (ha : a ∈ X) (hb : b ∈ Z) :
    ((Y ∪ {a,b}) ∪ X.erase a) ∪ Z.erase b = Y ∪ (X ∪ Z) := by
  have hs₁ : ({a} : Finset n) ∪ X.erase a = X := by rw [Finset.singleton_union, Finset.insert_erase ha]
  have hs₂ : ({b} : Finset n) ∪ Z.erase b = Z := by rw [Finset.singleton_union, Finset.insert_erase hb]
  calc
    ((Y ∪ {a,b}) ∪ X.erase a) ∪ Z.erase b =
        Y ∪ ((({a} : Finset n) ∪ X.erase a) ∪ (({b} : Finset n) ∪ Z.erase b)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    _ = _ := by rw [hs₁,hs₂]
set_option maxHeartbeats 950000 in
/-- Every class omitted by a largest nonsingular union of marked clique classes is odd,
and omitting that class's rows preserves the rank on the exterior columns. -/
theorem omitted_class_is_odd_and_preserves_exterior_rank
    {c : Type*} [DecidableEq c] (P : c → Finset n)
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : ∀ x : n, ∃ i, x ∈ P i)
    (A : Matrix n n F) (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (es : List (n × n)) (hclique : ∀ i, MarkedClique es (P i))
    (T : Finset c) (hT : (principal (mixedEdgeMatrix A es) (T.biUnion P)).det ≠ 0)
    (hmax : ∀ U : Finset c,
      (principal (mixedEdgeMatrix A es) (U.biUnion P)).det ≠ 0 → U.card ≤ T.card)
    (i : c) (hi : i ∉ T) :
    Odd (P i).card ∧
    ( (mixedFractionMatrix A es).submatrix id (Subtype.val : ↥(P i)ᶜ → n)).rank =
      (principal (mixedFractionMatrix A es) (P i)ᶜ).rank := by
  let Y := T.biUnion P
  let G := mixedFractionMatrix A es
  have hGY : (principal G Y).det ≠ 0 := (mixed_fraction_principal_det_iff A es Y).mpr hT
  have hout (j : c) (hj : j ∉ T) : Disjoint Y (P j) := by
    rw [Finset.disjoint_left]
    intro a ha hab
    obtain ⟨k,hk,hak⟩ := Finset.mem_biUnion.mp ha
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    exact Finset.disjoint_left.mp (hdis hkj) hak hab
  have hodd (j : c) (hj : j ∉ T) : Odd (P j).card := by
    by_contra! hnot
    have heven : Even (P j).card := Nat.not_odd_iff_even.mp hnot
    obtain ⟨M,hM,hcov⟩ := exists_perfect_markedMatching_of_even_clique es (P j)
      (hclique j) heven
    have hm := mixed_det_union_ne_zero_of_perfect_matching A hdiag hskew es Y (P j)
      (hout j hj) hT M hM hcov
    have hdet : (principal (mixedEdgeMatrix A es) ((insert j T).biUnion P)).det ≠ 0 := by
      rw [Finset.biUnion_insert, Finset.union_comm]
      exact hm
    have hh := hmax _ hdet
    rw [Finset.card_insert_of_notMem hj] at hh
    omega
  refine ⟨hodd i hi, ?_⟩
  have hYsub : Y ⊆ (P i)ᶜ := by
    intro x hx
    exact Finset.mem_compl.mpr fun h => Finset.disjoint_left.mp (hout i hi) hx h
  apply exterior_rank_eq_of_border_rank_le G (P i) Y hYsub hGY
  by_contra! hr
  let Z := (Y ∪ P i)ᶜ
  have hYZ : Y ∪ Z = (P i)ᶜ := by
    ext x
    simp only [Z, Finset.mem_union, Finset.mem_compl]
    have hd : ¬(x ∈ Y ∧ x ∈ P i) := fun h => Finset.disjoint_left.mp (hout i hi) h.1 h.2
    tauto
  have hb : Y.card <
      (G.submatrix (Subtype.val : ↥(Y∪P i) → n) (Subtype.val : ↥(Y∪Z) → n)).rank := by
    rwa [hYZ]
  have hdz : Disjoint (Y ∪ P i) Z :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => Finset.mem_compl.mp h₂ h₁
  have hGdiag (a : n) : G a a = 0 := by
    change algebraMap _ _ (mixedEdgeMatrix A es a a) = 0
    rw [mixedEdgeMatrix_diag A hdiag es a, map_zero]
  have hGskew (a b : n) : G a b = -G b a := by
    change algebraMap _ _ (mixedEdgeMatrix A es a b) = -algebraMap _ _ (mixedEdgeMatrix A es b a)
    rw [mixedEdgeMatrix_skew A hskew es a b, map_neg]
  obtain ⟨a,ha,b,hbZ,hdet⟩ := exists_principal_extension_finset G hGdiag hGskew
    Y (P i) Z (hout i hi) (Finset.disjoint_union_left.mp hdz).1
      (Finset.disjoint_union_left.mp hdz).2 hGY hb
  have hbY : b ∉ Y := fun hb => Finset.disjoint_left.mp hdz
    (Finset.mem_union_left _ hb) hbZ
  have hbi : b ∉ P i := fun hb => Finset.disjoint_left.mp hdz
    (Finset.mem_union_right _ hb) hbZ
  obtain ⟨j,hbj⟩ := hcover b
  have hji : j ≠ i := fun h => hbi (h ▸ hbj)
  have hj : j ∉ T := fun ht => hbY (Finset.mem_biUnion.mpr ⟨j,ht,hbj⟩)
  let Y' := Y ∪ ({a,b} : Finset n)
  let A' := (P i).erase a
  let B' := (P j).erase b
  have hY' : (principal (mixedEdgeMatrix A es) Y').det ≠ 0 :=
    (mixed_fraction_principal_det_iff A es Y').mp hdet
  have ha' : a ∉ P j := fun h => Finset.disjoint_left.mp (hdis hji.symm) ha h
  have hY'A : Disjoint Y' A' := Finset.disjoint_union_left.mpr
    ⟨(hout i hi).mono_right (Finset.erase_subset _ _), disjoint_pair_erase_left _ hbi⟩
  have hY'B : Disjoint Y' B' := Finset.disjoint_union_left.mpr
    ⟨(hout j hj).mono_right (Finset.erase_subset _ _), by
      rw [Finset.pair_comm a b]
      exact disjoint_pair_erase_left _ ha'⟩
  have hAB : Disjoint A' B' := (hdis hji.symm).mono
    (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hA'c : MarkedClique es A' := fun a ha b hb hab =>
    hclique i a ((Finset.mem_erase.mp ha).2) b ((Finset.mem_erase.mp hb).2) hab
  have hB'c : MarkedClique es B' := fun a ha b hb hab =>
    hclique j a ((Finset.mem_erase.mp ha).2) b ((Finset.mem_erase.mp hb).2) hab
  obtain ⟨M,hM,hMc⟩ := exists_perfect_markedMatching_of_even_clique es A'
    hA'c (even_card_erase_of_odd (P i) a ha (hodd i hi))
  obtain ⟨N,hN,hNc⟩ := exists_perfect_markedMatching_of_even_clique es B'
    hB'c (even_card_erase_of_odd (P j) b hbj (hodd j hj))
  have hfirst := mixed_det_union_ne_zero_of_perfect_matching A hdiag hskew es
    Y' A' hY'A hY' M hM hMc
  have hsecond := mixed_det_union_ne_zero_of_perfect_matching A hdiag hskew es
    (Y' ∪ A') B' (Finset.disjoint_union_left.mpr ⟨hY'B,hAB⟩) hfirst N hN hNc
  have hsets : (Y' ∪ A') ∪ B' = (insert i (insert j T)).biUnion P := by
    change ((Y ∪ {a,b}) ∪ (P i).erase a) ∪ (P j).erase b = _
    rw [union_pair_erase_eq Y (P i) (P j) ha hbj, Finset.biUnion_insert, Finset.biUnion_insert]
    change Y ∪ (P i ∪ P j) = P i ∪ (P j ∪ Y)
    ac_rfl
  have hd : (principal (mixedEdgeMatrix A es) ((insert i (insert j T)).biUnion P)).det ≠ 0 := by
    rw [← hsets]
    exact hsecond
  have hcontra := hmax _ hd
  have hijT : i ∉ insert j T := by simp [hi,hji.symm]
  rw [Finset.card_insert_of_notMem hijT, Finset.card_insert_of_notMem hj] at hcontra
  omega
/-- When the full mixed matrix is singular, a marked-clique partition always gives
an odd class with the exterior-rank equality. If there are no singleton classes,
that odd class has at least three vertices and hence gives a proper rank split. -/
theorem exists_odd_class_preserving_exterior_rank
    {c : Type*} [Fintype c] [DecidableEq c] (P : c → Finset n)
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : ∀ x : n, ∃ i, x ∈ P i)
    (A : Matrix n n F) (hdiag : ∀ i, A i i = 0) (hskew : ∀ i j, A i j = -A j i)
    (es : List (n × n)) (hclique : ∀ i, MarkedClique es (P i))
    (hsing : (principal (mixedEdgeMatrix A es) Finset.univ).det = 0) :
    ∃ i : c, Odd (P i).card ∧
      ((mixedFractionMatrix A es).submatrix id (Subtype.val : ↥(P i)ᶜ → n)).rank =
        (principal (mixedFractionMatrix A es) (P i)ᶜ).rank := by
  classical
  let Good := (Finset.univ : Finset (Finset c)).filter
    (fun U => (principal (mixedEdgeMatrix A es) (U.biUnion P)).det ≠ 0)
  have h₀ : (principal (mixedEdgeMatrix A es) ((∅ : Finset c).biUnion P)).det ≠ 0 := by
    have he : (∅ : Finset c).biUnion P = ∅ := by simp
    rw [he, Matrix.det_isEmpty]
    exact one_ne_zero
  have hG : Good.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₀⟩⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image Good Finset.card hG
  have hdT := (Finset.mem_filter.mp hT).2
  have hmax' (U : Finset c) (hU : (principal (mixedEdgeMatrix A es) (U.biUnion P)).det ≠ 0) :
      U.card ≤ T.card := hmax U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩)
  have hc : (Finset.univ : Finset c).biUnion P = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨j,hx⟩ := hcover x
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hx⟩
  have ho : ∃ i, i ∉ T := by
    by_contra! hall
    have hT' : T = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [hT',hc] at hdT
    exact hdT hsing
  obtain ⟨i,hi⟩ := ho
  exact ⟨i, omitted_class_is_odd_and_preserves_exterior_rank P hdis hcover A hdiag hskew
    es hclique T hdT hmax' i hi⟩
end MatchingRank
end
section
/-!
# Principal bases containing a prescribed nonsingular block
These finite-coordinate rank and basis-extension results are used to choose a
rank-realizing principal block containing all the marked pair vertices.
-/
open Finset Matrix Module Function
namespace MatchingRank
variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
/-- Full column rank is equivalent to independence of the columns. -/
theorem full_column_rank_iff_independent (A : Matrix m n F) :
    A.rank = Fintype.card n ↔ LinearIndependent F A.col := by
  constructor
  · intro h
    have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    change A.rank + finrank F (LinearMap.ker A.mulVecLin) = finrank F (n → F) at hr
    rw [Module.finrank_pi] at hr
    have hk : finrank F (LinearMap.ker A.mulVecLin) = 0 := by omega
    have hz : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk
    have hinj := LinearMap.ker_eq_bot.mp hz
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hmap : A.mulVecLin c = A.mulVecLin 0 := by
      rw [map_zero, Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum]
      simp only [op_smul_eq_smul]
      exact hc
    exact congrFun (hinj hmap) i
  · intro h
    have hr := LinearIndependent.rank_matrix (M := Aᵀ) h
    rwa [Matrix.rank_transpose] at hr
/-- Full rank of a square matrix implies its determinant is nonzero. -/
theorem det_ne_zero_of_rank_card [DecidableEq n] (A : Matrix n n F)
    (h : A.rank = Fintype.card n) : A.det ≠ 0 := by
  have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + finrank F (LinearMap.ker A.mulVecLin) = finrank F (n → F) at hr
  rw [Module.finrank_pi] at hr
  have hk : finrank F (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hz : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hk
  have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hz)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hu)
/-- Select rows making a full-column-rank rectangular matrix square and nonsingular. -/
theorem exists_nonsingular_row_restriction [DecidableEq n] (A : Matrix m n F)
    (h : A.rank = Fintype.card n) :
    ∃ g : n ↪ m, (A.submatrix g id).det ≠ 0 := by
  classical
  obtain ⟨P,a,ha,hspan,hlin⟩ := exists_linearIndependent' F A.row
  let : Fintype P := Fintype.ofInjective a ha
  have hcard : Fintype.card P = Fintype.card n := by
    rw [← h, Matrix.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hlin]
  let e := (Fintype.equivOfCardEq hcard).symm
  let g : n ↪ m := e.toEmbedding.trans ⟨a,ha⟩
  have hrows : LinearIndependent F (A.submatrix g id).row := hlin.comp e e.injective
  exact ⟨g,det_ne_zero_of_rank_card _ hrows.rank_matrix⟩
/-- Any nonsingular principal submatrix of a skew-symmetric matrix extends to a
nonsingular principal submatrix whose size equals the entire matrix rank. -/
theorem exists_full_rank_principal_superset [DecidableEq n] (A : Matrix n n F)
    (hs : ∀ i j, A i j = -A j i) (s : Finset n) (hd : (principal A s).det ≠ 0) :
    ∃ t : Finset n, s ⊆ t ∧ t.card = A.rank ∧ (principal A t).det ≠ 0 := by
  classical
  let r : (n → F) →ₗ[F] (↥s → F) := LinearMap.funLeft F F Subtype.val
  have hl : LinearIndepOn F A.col (s : Set n) :=
    (LinearIndependent.of_comp r (Matrix.linearIndependent_cols_of_det_ne_zero hd))
  obtain ⟨T,_,hst,hspan,hind⟩ := exists_linearIndepOn_extension hl (Set.subset_univ _)
  let t := T.toFinset
  have ht : (t : Set n) = T := Set.coe_toFinset T
  have hsub : s ⊆ t := fun i hi => Set.mem_toFinset.mpr (hst hi)
  have hspan' : Submodule.span F (Set.range (A.col ∘ (Subtype.val : ↥t → n))) =
      Submodule.span F (Set.range A.col) := by
    rw [Set.range_comp]
    have hrt : Set.range (Subtype.val : ↥t → n) = (t : Set n) := by
      ext x
      exact ⟨fun ⟨a,ha⟩ => ha ▸ a.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
    rw [hrt,ht]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,_,rfl⟩
      exact ⟨i,rfl⟩
    · apply Submodule.span_le.mpr
      simpa only [Set.image_univ] using hspan
  have hlin : LinearIndependent F (A.col ∘ (Subtype.val : ↥t → n)) := by
    change LinearIndepOn F A.col (t : Set n)
    rwa [ht]
  have hc : t.card = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan', finrank_span_eq_card hlin, Fintype.card_coe]
  have hrc := independent_principal_cols_of_skew A hs (Subtype.val : ↥t → n) hspan' hlin
  exact ⟨t,hsub,hc,det_ne_zero_of_rank_card _ ((full_column_rank_iff_independent _).mpr hrc)⟩
end MatchingRank
end
section
/-!
# Exact change of generic rank under a new marked edge
The two determinant branches give the exact maximum of the old rank and the
rank on the deleted-endpoint principal block plus two. All statements hold
over arbitrary fields and use genuinely fresh variable positions.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
omit [Fintype n] in
theorem mixed_fraction_det_iff_edgeDeletion (A : Matrix n n F)
    (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    (es : List (n × n)) (s : Finset n) :
    (principal (mixedFractionMatrix A es) s).det ≠ 0 ↔ EdgeDeletion A es s := by
  let j : MvPolynomial (EdgeVariables es) F →+*
      FractionRing (MvPolynomial (EdgeVariables es) F) := algebraMap _ _
  change (j.mapMatrix (principal (mixedEdgeMatrix A es) s)).det ≠ 0 ↔ _
  rw [← RingHom.map_det, map_ne_zero_iff j
    (IsFractionRing.injective (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F)))]
  exact mixed_edge_det_nonzero_iff A hd hs es s
omit [Fintype n] in
theorem mixed_fraction_matrix_skew (A : Matrix n n F) (hs : ∀ i j, A i j = -A j i)
    (es : List (n × n)) (i j : n) :
    mixedFractionMatrix A es i j = -mixedFractionMatrix A es j i := by
  change algebraMap _ _ (mixedEdgeMatrix A es i j) = -algebraMap _ _ (mixedEdgeMatrix A es j i)
  rw [mixedEdgeMatrix_skew A hs es i j,map_neg]
private theorem exists_principal_finset_full_rank {R : Type*} [Field R] (A : Matrix n n R)
    (hs : ∀ i j, A i j = -A j i) :
    ∃ s : Finset n, s.card = A.rank ∧ (principal A s).det ≠ 0 := by
  have he : (principal A ∅).det ≠ 0 := by
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  obtain ⟨s,_,hr,hd⟩ := exists_full_rank_principal_superset A hs ∅ he
  exact ⟨s,hr,hd⟩
omit [Fintype n] [DecidableEq n] in
private theorem principal_rank_mono {R : Type*} [Field R] (A : Matrix n n R)
    {s t : Finset n} (h : s ⊆ t) : (principal A s).rank ≤ (principal A t).rank := by
  let e : ↥s → ↥t := fun i => ⟨i.val,h i.property⟩
  exact Matrix.rank_submatrix_le (principal A t) e e
omit [Fintype n] in
private theorem exists_principal_finset_within_full_rank {R : Type*} [Field R] (A : Matrix n n R)
    (hs : ∀ i j, A i j = -A j i) (U : Finset n) :
    ∃ s : Finset n, s ⊆ U ∧ s.card = (principal A U).rank ∧ (principal A s).det ≠ 0 := by
  let H := principal A U
  obtain ⟨s,hr,hd⟩ := exists_principal_finset_full_rank H (fun i j => hs i.val j.val)
  let f : ↥U ↪ n := ⟨Subtype.val,Subtype.val_injective⟩
  let t := s.map f
  have hsub : t ⊆ U := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  let e : ↥s ≃ ↥t := Finset.equivMap f s
  have heq : (principal A t).submatrix e e = principal H s := by
    apply Matrix.ext
    intro i j
    rfl
  rw [← heq, Matrix.det_submatrix_equiv_self] at hd
  exact ⟨t,hsub,(Finset.card_map f).trans hr,hd⟩
/-- The exact rank recurrence for prepending an independent marked edge. -/
theorem mixed_fraction_rank_cons_edge (A : Matrix n n F)
    (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    (es : List (n × n)) {a b : n} (hab : a ≠ b) :
    (mixedFractionMatrix A ((a,b)::es)).rank =
      max (mixedFractionMatrix A es).rank
        ((principal (mixedFractionMatrix A es) ((Finset.univ.erase a).erase b)).rank+2) := by
  let P := mixedFractionMatrix A es
  let Q := mixedFractionMatrix A ((a,b)::es)
  let U := ((Finset.univ : Finset n).erase a).erase b
  let hP := mixed_fraction_det_iff_edgeDeletion A hd hs es
  let hQ := mixed_fraction_det_iff_edgeDeletion A hd hs ((a,b)::es)
  have hsP := mixed_fraction_matrix_skew A hs es
  have hsQ := mixed_fraction_matrix_skew A hs ((a,b)::es)
  change Q.rank = max P.rank ((principal P U).rank+2)
  apply le_antisymm
  · obtain ⟨s,hcard,hdet⟩ := exists_principal_finset_full_rank Q hsQ
    have h := (hQ s).mp hdet
    change EdgeDeletion A es s ∨ _ at h
    rcases h with (h | ⟨hne,ha,hb,h⟩)
    · have hr := Matrix.rank_submatrix_le P (Subtype.val : ↥s → n) (Subtype.val : ↥s → n)
      rw [Matrix.rank_of_det_ne_zero ((hP s).mpr h), Fintype.card_coe,hcard] at hr
      exact hr.trans (le_max_left _ _)
    · let t := (s.erase a).erase b
      have htu : t ⊆ U := by
        intro i hi
        have h₁ := Finset.mem_erase.mp hi
        have h₂ := Finset.mem_erase.mp h₁.2
        exact Finset.mem_erase.mpr ⟨h₁.1,Finset.mem_erase.mpr ⟨h₂.1,Finset.mem_univ _⟩⟩
      have ht : (principal P t).det ≠ 0 := (hP t).mpr h
      have hle := principal_rank_mono P htu
      rw [Matrix.rank_of_det_ne_zero ht,Fintype.card_coe] at hle
      have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
      have htcard : t.card = s.card-1-1 := by
        change ((s.erase a).erase b).card = _
        rw [Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha]
      have : Q.rank ≤ (principal P U).rank+2 := by omega
      exact this.trans (le_max_right _ _)
  · apply max_le
    · obtain ⟨s,hcard,hdet⟩ := exists_principal_finset_full_rank P hsP
      have h : (principal Q s).det ≠ 0 := (hQ s).mpr (Or.inl ((hP s).mp hdet))
      have hr := Matrix.rank_submatrix_le Q (Subtype.val : ↥s → n) (Subtype.val : ↥s → n)
      rw [Matrix.rank_of_det_ne_zero h,Fintype.card_coe,hcard] at hr
      exact hr
    · obtain ⟨t,ht,hcard,hdet⟩ := exists_principal_finset_within_full_rank P hsP U
      have ha : a ∉ t := fun ha =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (ht ha)).2).1 rfl
      have hb : b ∉ t := fun hb => (Finset.mem_erase.mp (ht hb)).1 rfl
      let s := insert a (insert b t)
      have ha' : a ∈ s := by simp [s]
      have hb' : b ∈ s := by simp [s]
      have he : (s.erase a).erase b = t := by
        ext x
        simp only [s, Finset.mem_erase, Finset.mem_insert]
        by_cases hx : x ∈ t
        · have hxa : x ≠ a := fun h => ha (h ▸ hx)
          have hxb : x ≠ b := fun h => hb (h ▸ hx)
          simp [hx,hxa,hxb]
        · by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp [hx,hxa,hxb,ha,hb]
      have h : (principal Q s).det ≠ 0 := by
        apply (hQ s).mpr
        change EdgeDeletion A es s ∨
          (a ≠ b ∧ a∈s ∧ b∈s ∧ EdgeDeletion A es ((s.erase a).erase b))
        exact Or.inr ⟨hab,ha',hb',by rw [he]; exact (hP t).mp hdet⟩
      have hr := Matrix.rank_submatrix_le Q (Subtype.val : ↥s → n) (Subtype.val : ↥s → n)
      have hna : a ∉ insert b t := by simp [ha,hab]
      have hc : s.card = t.card+2 := by
        change (insert a (insert b t)).card = _
        rw [Finset.card_insert_of_notMem hna,Finset.card_insert_of_notMem hb]
      rw [Matrix.rank_of_det_ne_zero h,Fintype.card_coe,hc,hcard] at hr
      exact hr
omit [Fintype n] in
/-- Adding eligible marked edges preserves nonvanishing of every mixed principal minor. -/
theorem mixed_principal_det_mono_of_edge_mem
    (A : Matrix n n F) (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    {es fs : List (n × n)} (hef : ∀ e, e ∈ es → e ∈ fs) (s : Finset n)
    (h : (principal (mixedFractionMatrix A es) s).det ≠ 0) :
    (principal (mixedFractionMatrix A fs) s).det ≠ 0 := by
  apply (mixed_fraction_det_iff_edgeDeletion A hd hs fs s).mpr
  apply (edgeDeletion_iff_exists_markedMatching A fs s).mpr
  obtain ⟨M,hM,hMdet⟩ := (edgeDeletion_iff_exists_markedMatching A es s).mp
    ((mixed_fraction_det_iff_edgeDeletion A hd hs es s).mp h)
  exact ⟨M,⟨fun e he => ⟨hef e (hM.1 e he).1,(hM.1 e he).2⟩,hM.2⟩,hMdet⟩
/-- The generic rank is monotone under inclusion of the available marked edges. -/
theorem mixed_fraction_rank_mono_of_edge_mem
    (A : Matrix n n F) (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    {es fs : List (n × n)} (hef : ∀ e, e ∈ es → e ∈ fs) :
    (mixedFractionMatrix A es).rank ≤ (mixedFractionMatrix A fs).rank := by
  obtain ⟨s,hcard,hdet⟩ := exists_principal_finset_full_rank (mixedFractionMatrix A es)
    (mixed_fraction_matrix_skew A hs es)
  have hfs := mixed_principal_det_mono_of_edge_mem A hd hs hef s hdet
  have hr := Matrix.rank_submatrix_le (mixedFractionMatrix A fs)
    (Subtype.val : ↥s → n) (Subtype.val : ↥s → n)
  rwa [Matrix.rank_of_det_ne_zero hfs,Fintype.card_coe,hcard] at hr
/-- The ordering and repetition of a marked edge list do not affect generic rank. -/
theorem mixed_fraction_rank_eq_of_edge_mem_iff
    (A : Matrix n n F) (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    {es fs : List (n × n)} (hef : ∀ e, e ∈ es ↔ e ∈ fs) :
    (mixedFractionMatrix A es).rank = (mixedFractionMatrix A fs).rank :=
  le_antisymm (mixed_fraction_rank_mono_of_edge_mem A hd hs fun e => (hef e).mp)
    (mixed_fraction_rank_mono_of_edge_mem A hd hs fun e => (hef e).mpr)
end MatchingRank
end
section
/-!
# Rank-preserving saturation of a mixed marked graph
Starting from any marked graph, complete a maximal collection of edges without
increasing the generic rank. The resulting graph contains exactly the distinct
endpoint pairs whose deletion lowers the rank by at least two.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
/-- A maximal rank-preserving marked edge set exists. In its generic matrix, a
nonloop edge is present exactly when deleting its endpoints loses at least two rank. -/
theorem exists_rank_saturated_edges (A : Matrix n n F)
    (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    (E : Finset (n × n)) :
    ∃ S : Finset (n × n), E ⊆ S ∧
      (mixedFractionMatrix A S.toList).rank = (mixedFractionMatrix A E.toList).rank ∧
      ∀ a b : n, a ≠ b →
        ((a,b) ∈ S ↔
          (principal (mixedFractionMatrix A S.toList) ((Finset.univ.erase a).erase b)).rank+2 ≤
            (mixedFractionMatrix A S.toList).rank) := by
  classical
  let f := fun T : Finset (n × n) => (mixedFractionMatrix A T.toList).rank
  let Good := (Finset.univ : Finset (Finset (n × n))).filter fun T => E ⊆ T ∧ f T = f E
  have hGood : Good.Nonempty := ⟨E,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,rfl⟩⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image Good Finset.card hGood
  have hSE := (Finset.mem_filter.mp hS).2
  refine ⟨S,hSE.1,hSE.2,fun a b hab => ?_⟩
  let A₀ := mixedFractionMatrix A S.toList
  have heq := mixed_fraction_rank_cons_edge A hd hs S.toList hab
  constructor
  · intro he
    have hm (e : n × n) : e ∈ ((a,b)::S.toList) ↔ e ∈ S.toList := by
      rw [List.mem_cons]
      exact ⟨fun h => h.elim (fun h => h.symm ▸ Finset.mem_toList.mpr he) id, Or.inr⟩
    have hr := mixed_fraction_rank_eq_of_edge_mem_iff A hd hs hm
    rw [hr] at heq
    exact le_max_right _ _ |>.trans_eq heq.symm
  · intro hr
    by_contra he
    let T := insert (a,b) S
    have hm (e : n × n) : e ∈ T.toList ↔ e ∈ ((a,b)::S.toList) := by
      simp [T]
    have hrT : f T = f S := by
      unfold f
      rw [mixed_fraction_rank_eq_of_edge_mem_iff A hd hs hm,heq,max_eq_left hr]
    have hET : E ⊆ T := hSE.1.trans (Finset.subset_insert _ _)
    have hTG : T ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hET,hrT.trans hSE.2⟩
    have hle := hmax T hTG
    change (insert (a,b) S).card ≤ S.card at hle
    rw [Finset.card_insert_of_notMem he] at hle
    omega
/-- Adding marked edges at unchanged rank preserves the existence of rank-realizing
principal minors avoiding any prescribed vertex. -/
theorem preserves_principal_avoidance_of_rank_preserving_mark_extension
    (A : Matrix n n F) (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    {es fs : List (n × n)} (hef : ∀ e, e ∈ es → e ∈ fs)
    (hr : (mixedFractionMatrix A es).rank = (mixedFractionMatrix A fs).rank)
    (h : ∀ a : n, ∃ s : Finset n, a ∉ s ∧ s.card = (mixedFractionMatrix A es).rank ∧
      (principal (mixedFractionMatrix A es) s).det ≠ 0) :
    ∀ a : n, ∃ s : Finset n, a ∉ s ∧ s.card = (mixedFractionMatrix A fs).rank ∧
      (principal (mixedFractionMatrix A fs) s).det ≠ 0 := by
  intro a
  obtain ⟨s,ha,hcard,hnz⟩ := h a
  exact ⟨s,ha,hcard.trans hr,mixed_principal_det_mono_of_edge_mem A hd hs hef s hnz⟩
end MatchingRank
end
section
/-!
# Rank lost under coordinated column deletion
The formula expresses the rank lost by deleting a set of columns in terms of the
projection of the original kernel to the deleted coordinates.
-/
open Finset Function Matrix Module
namespace MatchingRank
variable {F : Type*} [Field F]
/-- Restriction of either of two maps to the kernel of the other yields the same
rank difference. -/
theorem finrank_range_restrict_ker_add
    {V W U : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup U]
    [Module F V] [Module F W] [Module F U] [FiniteDimensional F V]
    (A : V →ₗ[F] W) (P : V →ₗ[F] U) :
    finrank F (LinearMap.range (A.domRestrict (LinearMap.ker P))) +
      finrank F (LinearMap.range P) =
    finrank F (LinearMap.range A) +
      finrank F (LinearMap.range (P.domRestrict (LinearMap.ker A))) := by
  let a := A.domRestrict (LinearMap.ker P)
  let p := P.domRestrict (LinearMap.ker A)
  let e : LinearMap.ker a ≃ₗ[F] LinearMap.ker p :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := e.finrank_eq
  have ha := LinearMap.finrank_range_add_finrank_ker A
  have hp := LinearMap.finrank_range_add_finrank_ker P
  have hka := LinearMap.finrank_range_add_finrank_ker a
  have hkp := LinearMap.finrank_range_add_finrank_ker p
  change finrank F (LinearMap.range a) + finrank F (LinearMap.range P) =
    finrank F (LinearMap.range A) + finrank F (LinearMap.range p)
  omega
variable {m n : Type*} [Fintype n] [DecidableEq n]
/-- Restrict a coordinate function to a finite set of coordinate indices. -/
def projectCoordinates (F : Type*) [Field F] (s : Finset n) :
    (n → F) →ₗ[F] ({i // i ∈ s} → F) where
  toFun := fun v i => v i.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
omit [Fintype n] in
private theorem projectCoordinates_surjective (s : Finset n) :
    Surjective (projectCoordinates F s) := by
  intro v
  refine ⟨fun i => if hi : i ∈ s then v ⟨i, hi⟩ else 0, ?_⟩
  funext i
  change (if hi : i.val ∈ s then v ⟨i.val, hi⟩ else 0) = v i
  rw [dif_pos i.property]
private def insertOutside (F : Type*) [Field F] (s : Finset n) :
    ({i // i ∉ s} → F) →ₗ[F] (n → F) where
  toFun := fun v i => if hi : i ∈ s then 0 else v ⟨i, hi⟩
  map_add' := by
    intro a b
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  map_smul' := by
    intro a b
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
private noncomputable def outsideEquivKer (F : Type*) [Field F] (s : Finset n) :
    ({i // i ∉ s} → F) ≃ₗ[F] LinearMap.ker (projectCoordinates F s) :=
  LinearEquiv.ofBijective
    ((insertOutside F s).codRestrict _ fun v => by
      rw [LinearMap.mem_ker]
      funext i
      change (if hi : i.val ∈ s then 0 else v ⟨i.val, hi⟩) = 0
      rw [dif_pos i.property])
    ⟨fun a b hab => by
      funext i
      have h := congrArg (fun x : LinearMap.ker (projectCoordinates F s) => x.val i.val) hab
      change (if hi : i.val ∈ s then 0 else a ⟨i.val, hi⟩) =
        (if hi : i.val ∈ s then 0 else b ⟨i.val, hi⟩) at h
      rwa [dif_neg i.property, dif_neg i.property] at h,
      fun v => by
        refine ⟨fun i => v.val i.val, ?_⟩
        apply Subtype.ext
        funext i
        change (if hi : i ∈ s then 0 else v.val i) = v.val i
        split
        · rename_i hi
          exact (congrFun v.property ⟨i, hi⟩).symm
        · rfl⟩
/-- Deleting columns indexed by s loses their cardinality minus the dimension of the
kernel's coordinate image on s. -/
theorem rank_omit_columns_add_card (A : Matrix m n F) (s : Finset n) :
    (A.submatrix id (Subtype.val : {i // i ∉ s} → n)).rank + s.card =
      A.rank + finrank F (LinearMap.range
        ((projectCoordinates F s).domRestrict (LinearMap.ker A.mulVecLin))) := by
  let P := projectCoordinates F s
  let E := outsideEquivKer F s
  let B := A.submatrix id (Subtype.val : {i // i ∉ s} → n)
  have hB : B.mulVecLin = (A.mulVecLin.domRestrict (LinearMap.ker P)).comp E.toLinearMap := by
    apply LinearMap.ext
    intro v
    funext j
    change (∑ i : {i // i ∉ s}, A j i.val * v i) =
      ∑ i : n, A j i * ((insertOutside F s) v) i
    have hval (i : {i // i ∉ s}) : (insertOutside F s) v i.val = v i := by
      change (if hi : i.val ∈ s then 0 else v ⟨i.val, hi⟩) = v i
      rw [dif_neg i.property]
    calc
      (∑ i : {i // i ∉ s}, A j i.val * v i) =
          ∑ i : {i // i ∉ s}, A j i.val * (insertOutside F s) v i.val := by
        simp only [hval]
      _ = ∑ i ∈ sᶜ, A j i * (insertOutside F s) v i :=
        (Finset.sum_subtype (p := fun i : n => i ∉ s) (F := inferInstance) sᶜ
          (fun _ => Finset.mem_compl) (fun i => A j i * (insertOutside F s) v i)).symm
      _ = ∑ i : n, A j i * (insertOutside F s) v i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        have hs : i ∈ s := by simpa only [Finset.mem_compl, not_not] using hi
        simp [insertOutside, hs]
  have hBr : B.rank = finrank F (LinearMap.range (A.mulVecLin.domRestrict (LinearMap.ker P))) := by
    rw [Matrix.rank, hB, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hPr : finrank F (LinearMap.range P) = s.card := by
    rw [LinearMap.range_eq_top.mpr (projectCoordinates_surjective s),
      finrank_top, Module.finrank_pi, Fintype.card_coe]
  have h := finrank_range_restrict_ker_add A.mulVecLin P
  change B.rank + s.card = A.rank + finrank F
    (LinearMap.range (P.domRestrict (LinearMap.ker A.mulVecLin)))
  rw [hBr, ← hPr]
  exact h
end MatchingRank
end
section
/-!
# Series pairs of a matrix from its kernel
A loss of rank upon deleting two columns is equivalent to proportional coordinate
functionals on the right kernel when the first functional is nonzero.
-/
open Finset Function Matrix Module
namespace MatchingRank
variable {F : Type*} [Field F] {m n : Type*} [Fintype n] [DecidableEq n]
/-- The coordinate functional at i on the matrix's right kernel. -/
def kernelCoordinate (A : Matrix m n F) (i : n) : LinearMap.ker A.mulVecLin →ₗ[F] F :=
  (LinearMap.proj i).domRestrict (LinearMap.ker A.mulVecLin)
/-- Two columns are a series pair when neither column is a coloop and deleting both
drops the rank. For nonzero coordinate functionals the condition is proportionality. -/
theorem kernel_coordinates_proportional_iff_omit_pair_rank_lt (A : Matrix m n F)
    {i j : n} (hij : i ≠ j) (hi : kernelCoordinate A i ≠ 0) :
    (∃ c : F, kernelCoordinate A j = c • kernelCoordinate A i) ↔
      (A.submatrix id (Subtype.val : {k // k ∉ ({i,j} : Finset n)} → n)).rank < A.rank := by
  let s : Finset n := {i,j}
  let X := LinearMap.ker A.mulVecLin
  let P : X →ₗ[F] ({k // k ∈ s} → F) := (projectCoordinates F s).domRestrict X
  let ai : {k // k ∈ s} := ⟨i, by simp [s]⟩
  let aj : {k // k ∈ s} := ⟨j, by simp [s]⟩
  let W := LinearMap.range P
  let B := A.submatrix id (Subtype.val : {k // k ∉ s} → n)
  have hident := rank_omit_columns_add_card A s
  change B.rank + s.card = A.rank + finrank F W at hident
  rw [show s.card = 2 from Finset.card_pair hij] at hident
  have hpro : ∀ x : X, P x ai = kernelCoordinate A i x ∧ P x aj = kernelCoordinate A j x :=
    fun _ => ⟨rfl, rfl⟩
  change (∃ c : F, kernelCoordinate A j = c • kernelCoordinate A i) ↔ B.rank < A.rank
  constructor
  · rintro ⟨c, hc⟩
    let v : {k // k ∈ s} → F := fun k => if k.val = i then 1 else c
    have hv : v ≠ 0 := by
      intro hz
      have h := congrFun hz ai
      have he : v ai = 1 := by simp [v, ai]
      exact one_ne_zero (he.symm.trans h)
    have hW : W ≤ Submodule.span F {v} := by
      rintro _ ⟨x, rfl⟩
      refine Submodule.mem_span_singleton.mpr ⟨kernelCoordinate A i x, ?_⟩
      funext k
      have hk : k.val = i ∨ k.val = j :=
        (Finset.mem_insert.mp k.property).imp_right Finset.mem_singleton.mp
      rcases hk with (hki | hkj)
      · have hke : k = ai := Subtype.ext hki
        subst k
        have hv1 : v ai = 1 := by simp [v, ai]
        change kernelCoordinate A i x * v ai = P x ai
        rw [hv1, mul_one, (hpro x).1]
      · have hke : k = aj := Subtype.ext hkj
        subst k
        have hv2 : v aj = c := by simp [v, aj, hij.symm]
        change kernelCoordinate A i x * v aj = P x aj
        rw [hv2, (hpro x).2, hc, LinearMap.smul_apply, smul_eq_mul, mul_comm]
    have hdim := Submodule.finrank_mono hW
    rw [finrank_span_singleton hv] at hdim
    omega
  · intro hdrop
    have hr : finrank F W ≤ 1 := by omega
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hi
    have hx' : kernelCoordinate A i x ≠ 0 := hx
    have hPx : P x ≠ 0 := by
      intro h0
      have h := congrFun h0 ai
      rw [(hpro x).1] at h
      exact hx' h
    let C := Submodule.span F {P x}
    have hC : finrank F C = 1 := finrank_span_singleton hPx
    have hCW : C ≤ W := Submodule.span_le.mpr (by simp [W])
    have hle := Submodule.finrank_mono hCW
    have hCW' : C = W := Submodule.eq_of_le_of_finrank_eq hCW (by omega)
    refine ⟨kernelCoordinate A j x / kernelCoordinate A i x, ?_⟩
    apply LinearMap.ext
    intro y
    have hy : P y ∈ C := by rw [hCW']; exact LinearMap.mem_range_self P y
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    have hei := congrFun hc ai
    have hej := congrFun hc aj
    change c * P x ai = P y ai at hei
    change c * P x aj = P y aj at hej
    rw [(hpro x).1, (hpro y).1] at hei
    rw [(hpro x).2, (hpro y).2] at hej
    rw [LinearMap.smul_apply, smul_eq_mul, ← hei, ← hej]
    field_simp [hx']
end MatchingRank
end
section
/-!
# Principal deletion and series coordinates
A skew-symmetric principal deletion preserves rank exactly when the
corresponding column deletion does. For alternating matrices, the loss
at a series pair is therefore at least two.
-/
open Finset Matrix Module Function
namespace MatchingRank
variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
/-- A skew-symmetric matrix has a full-rank principal block on s exactly
when its columns on s span the full column space. -/
theorem principal_rank_eq_full_iff_column_rank_eq_full
    (A : Matrix n n F) (hs : ∀ i j, A i j = -A j i) (s : Finset n) :
    (principal A s).rank = A.rank ↔
      (A.submatrix id (Subtype.val : ↥s → n)).rank = A.rank := by
  classical
  let f : ↥s → n := Subtype.val
  let B := A.submatrix id f
  have hPB : (principal A s).rank ≤ B.rank := Matrix.rank_submatrix_le B f id
  have hBA : B.rank ≤ A.rank := Matrix.rank_submatrix_le A id f
  constructor
  · intro h
    exact le_antisymm hBA (h ▸ hPB)
  · intro h
    change B.rank = A.rank at h
    let U := Submodule.span F (Set.range B.col)
    let V := Submodule.span F (Set.range A.col)
    have hUV : U = V := by
      have hsub : U ≤ V := by
        apply Submodule.span_mono
        rintro _ ⟨i,rfl⟩
        exact ⟨i.val,rfl⟩
      apply Submodule.eq_of_le_of_finrank_eq hsub
      exact (Matrix.rank_eq_finrank_span_cols B).symm.trans
        (h.trans (Matrix.rank_eq_finrank_span_cols A))
    obtain ⟨P,g,hg,hspan,hlin⟩ := exists_linearIndependent' F B.col
    let : Fintype P := Fintype.ofInjective g hg
    let k : P → n := f ∘ g
    have hkspan : Submodule.span F (Set.range (A.col ∘ k)) =
        Submodule.span F (Set.range A.col) := hspan.trans hUV
    have hkLin : LinearIndependent F (A.col ∘ k) := hlin
    have hcard : Fintype.card P = A.rank := by
      rw [Matrix.rank_eq_finrank_span_cols, ← hkspan, finrank_span_eq_card hkLin]
    have hminor := (full_column_rank_iff_independent (A.submatrix k k)).mpr
      (independent_principal_cols_of_skew A hs k hkspan hkLin)
    have hle := Matrix.rank_submatrix_le (principal A s) g g
    change (A.submatrix k k).rank ≤ (principal A s).rank at hle
    rw [hminor,hcard] at hle
    exact le_antisymm (hPB.trans hBA) hle
/-- A column is a coloop exactly when its coordinate vanishes identically
on the right kernel. -/
theorem kernelCoordinate_eq_zero_iff_column_deletion_rank_lt
    (A : Matrix n n F) (i : n) :
    kernelCoordinate A i = 0 ↔
      (A.submatrix id (Subtype.val : {j // j ∉ ({i} : Finset n)} → n)).rank < A.rank := by
  let P := (projectCoordinates F ({i} : Finset n)).domRestrict (LinearMap.ker A.mulVecLin)
  have h := rank_omit_columns_add_card A ({i} : Finset n)
  rw [Finset.card_singleton] at h
  change _ + 1 = A.rank + finrank F (LinearMap.range P) at h
  have hker : kernelCoordinate A i = 0 ↔ P = 0 := by
    constructor
    · intro hzero
      apply LinearMap.ext
      intro x
      funext j
      have hj : j.val = i := Finset.mem_singleton.mp j.property
      change x.val j.val = 0
      rw [hj]
      exact DFunLike.congr_fun hzero x
    · intro hzero
      apply LinearMap.ext
      intro x
      exact congrFun (DFunLike.congr_fun hzero x) ⟨i,by simp⟩
  rw [hker]
  constructor
  · intro hP
    rw [hP,LinearMap.range_zero,finrank_bot,add_zero] at h
    omega
  · intro hr
    have hz : finrank F (LinearMap.range P) = 0 := by omega
    exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
private def omittedIndex (s : Finset n) : {i // i ∉ s} ≃ ↥sᶜ where
  toFun i := ⟨i.val,Finset.mem_compl.mpr i.property⟩
  invFun i := ⟨i.val,Finset.mem_compl.mp i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- For an alternating matrix, a nonzero right-kernel coordinate is proportional
to another coordinate exactly at a loss of at least two principal rank after
deleting the two vertices. -/
theorem kernel_coordinates_proportional_iff_principal_drop
    (A : Matrix n n F) (hdiag : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    {i j : n} (hij : i ≠ j) (hi : kernelCoordinate A i ≠ 0) :
    (∃ c : F, kernelCoordinate A j = c • kernelCoordinate A i) ↔
      (principal A ({i,j} : Finset n)ᶜ).rank+2 ≤ A.rank := by
  let t : Finset n := {i,j}
  let B := A.submatrix id (Subtype.val : ↥tᶜ → n)
  let e := omittedIndex t
  have hB : (A.submatrix id (Subtype.val : {i // i ∉ t} → n)).rank = B.rank :=
    Matrix.rank_submatrix B (Equiv.refl n) e
  rw [kernel_coordinates_proportional_iff_omit_pair_rank_lt A hij hi]
  change (A.submatrix id (Subtype.val : {i // i ∉ t} → n)).rank < A.rank ↔
    (principal A tᶜ).rank+2 ≤ A.rank
  rw [hB]
  have he := principal_rank_eq_full_iff_column_rank_eq_full A hs tᶜ
  change (principal A tᶜ).rank = A.rank ↔ B.rank = A.rank at he
  have hBnd : B.rank ≤ A.rank := Matrix.rank_submatrix_le A id Subtype.val
  have hPnd : (principal A tᶜ).rank ≤ A.rank :=
    Matrix.rank_submatrix_le A Subtype.val Subtype.val
  have hpa := even_rank_of_alternating (principal A tᶜ)
    (fun a => hdiag a.val) (fun a b => hs a.val b.val)
  have ha := even_rank_of_alternating A hdiag hs
  obtain ⟨p,hp⟩ := hpa
  obtain ⟨q,hq⟩ := ha
  constructor
  · intro hlt
    have hne : (principal A tᶜ).rank ≠ A.rank := fun h => hlt.ne (he.mp h)
    omega
  · intro hlt
    have hne : B.rank ≠ A.rank := fun h => by have hp' := he.mpr h; omega
    omega
end MatchingRank
end
section
/-!
# Series classes of a rank-saturated mixed graph
For a mixed graph with no coordinate coloops, rank-preserving saturation gives
exactly the complete graphs on classes of proportional kernel coordinates.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
/-- Proportional kernel coordinates, using a nonzero scalar. -/
def kernelSeriesSetoid (A : Matrix n n F) : Setoid n where
  r a b := ∃ c : F, c ≠ 0 ∧ kernelCoordinate A b = c • kernelCoordinate A a
  iseqv :=
    ⟨fun a => ⟨1,one_ne_zero,by simp⟩,
      fun ⟨c,hc,he⟩ => ⟨c⁻¹,inv_ne_zero hc,by rw [he,smul_smul,inv_mul_cancel₀ hc,one_smul]⟩,
      fun ⟨c,hc,he⟩ ⟨d,hd,hf⟩ =>
        ⟨d*c,mul_ne_zero hd hc,by rw [hf,he,mul_smul]⟩⟩
private theorem kernelCoordinate_ne_zero_of_avoiding_principal
    (A : Matrix n n F) (i : n) (s : Finset n) (hi : i ∉ s)
    (hc : s.card = A.rank) (hd : (principal A s).det ≠ 0) :
    kernelCoordinate A i ≠ 0 := by
  intro h
  have hdrop := (kernelCoordinate_eq_zero_iff_column_deletion_rank_lt A i).mp h
  let j : ↥s → {x // x ∉ ({i} : Finset n)} := fun a =>
    ⟨a.val,fun ha => hi ((Finset.mem_singleton.mp ha) ▸ a.property)⟩
  let B := A.submatrix id (Subtype.val : {x // x ∉ ({i} : Finset n)} → n)
  have hle := Matrix.rank_submatrix_le B (Subtype.val : ↥s → n) j
  change (principal A s).rank ≤ B.rank at hle
  rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_coe,hc] at hle
  exact (not_lt_of_ge hle) hdrop
private theorem complement_pair_eq (a b : n) :
    ((Finset.univ : Finset n).erase a).erase b = ({a,b} : Finset n)ᶜ := by
  ext x
  simp only [Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_compl,
    Finset.mem_insert,Finset.mem_singleton]
  tauto
/-- Rank-preserving saturation completes the series classes of a mixed graph
with no coloops. The no-coloop hypothesis is stated by its principal-minor witnesses. -/
theorem exists_complete_series_mark_extension
    (A : Matrix n n F) (hd : ∀ a, A a a = 0) (hs : ∀ a b, A a b = -A b a)
    (E : Finset (n × n))
    (havoid : ∀ a : n, ∃ s : Finset n, a ∉ s ∧
      s.card = (mixedFractionMatrix A E.toList).rank ∧
      (principal (mixedFractionMatrix A E.toList) s).det ≠ 0) :
    ∃ S : Finset (n × n), E ⊆ S ∧
      (mixedFractionMatrix A S.toList).rank = (mixedFractionMatrix A E.toList).rank ∧
      (∀ a, kernelCoordinate (mixedFractionMatrix A S.toList) a ≠ 0) ∧
      ∀ a b : n, a ≠ b →
        ((a,b) ∈ S ↔
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) a =
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) b) := by
  obtain ⟨S,hsub,hr,hsat⟩ := exists_rank_saturated_edges A hd hs E
  let G := mixedFractionMatrix A S.toList
  have hmem (e : n × n) : e ∈ E.toList → e ∈ S.toList :=
    fun h => Finset.mem_toList.mpr (hsub (Finset.mem_toList.mp h))
  have hav := preserves_principal_avoidance_of_rank_preserving_mark_extension A hd hs hmem
    hr.symm havoid
  have hn (a : n) : kernelCoordinate G a ≠ 0 := by
    obtain ⟨s,ha,hc,hdet⟩ := hav a
    exact kernelCoordinate_ne_zero_of_avoiding_principal G a s ha hc hdet
  have hGdiag (a : n) : G a a = 0 := by
    change algebraMap _ _ (mixedEdgeMatrix A S.toList a a) = 0
    rw [mixedEdgeMatrix_diag A hd S.toList a,map_zero]
  refine ⟨S,hsub,hr,hn,fun a b hab => ?_⟩
  rw [hsat a b hab, complement_pair_eq,
    ← kernel_coordinates_proportional_iff_principal_drop G hGdiag
      (mixed_fraction_matrix_skew A hs S.toList) hab (hn a)]
  constructor
  · rintro ⟨c,hc⟩
    apply Quotient.sound
    refine ⟨c,?_,hc⟩
    intro hz
    rw [hz,zero_smul] at hc
    exact hn b hc
  · intro h
    obtain ⟨c,_,hc⟩ := Quotient.exact h
    exact ⟨c,hc⟩
end MatchingRank
end
section
/-!
# Odd kernel-coordinate series class of a mixed graph
A singular mixed alternating graph with no coordinate coloops has a
rank-preserving marked extension and an odd series class whose exterior
columns have the same rank as the exterior principal block.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
/-- The missing odd block in a saturated graph can be taken to be a full
proportionality class of the coordinate functions on its kernel. -/
theorem exists_odd_complete_series_mark_extension
    (A : Matrix n n F) (hd : ∀ a, A a a = 0) (hs : ∀ a b, A a b = -A b a)
    (E : Finset (n × n))
    (havoid : ∀ a : n, ∃ s : Finset n, a ∉ s ∧
      s.card = (mixedFractionMatrix A E.toList).rank ∧
      (principal (mixedFractionMatrix A E.toList) s).det ≠ 0)
    (hsing : (mixedFractionMatrix A E.toList).rank < Fintype.card n) :
    ∃ (S : Finset (n × n)) (x : n), E ⊆ S ∧
      (mixedFractionMatrix A S.toList).rank = (mixedFractionMatrix A E.toList).rank ∧
      (∀ a, kernelCoordinate (mixedFractionMatrix A S.toList) a ≠ 0) ∧
      (∀ a b : n, a ≠ b →
        ((a,b) ∈ S ↔
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) a =
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) b)) ∧
      ∃ X : Finset n,
        (∀ a, a ∈ X ↔
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) a =
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) x) ∧
        Odd X.card ∧
        ((mixedFractionMatrix A S.toList).submatrix id (Subtype.val : ↥Xᶜ → n)).rank =
          (principal (mixedFractionMatrix A S.toList) Xᶜ).rank := by
  classical
  obtain ⟨S,hsub,hr,hn,hmark⟩ := exists_complete_series_mark_extension A hd hs E havoid
  let G := mixedFractionMatrix A S.toList
  let k := kernelSeriesSetoid G
  let q : n → Quotient k := Quotient.mk k
  let : Fintype (Quotient k) := Fintype.ofSurjective q Quotient.mk_surjective
  let P (j : Quotient k) : Finset n := Finset.univ.filter (fun a => q a = j)
  have hmem (j : Quotient k) (a : n) : a ∈ P j ↔ q a = j := by simp [P]
  have hdis : Pairwise fun i j => Disjoint (P i) (P j) := by
    intro i j hij
    exact Finset.disjoint_left.mpr (fun a hi hj =>
      hij (((hmem i a).mp hi).symm.trans ((hmem j a).mp hj)))
  have hcover (a : n) : ∃ i, a ∈ P i := ⟨q a,(hmem _ _).mpr rfl⟩
  have hclique (i : Quotient k) : MarkedClique S.toList (P i) := by
    intro a ha b hb hab
    exact Or.inl (Finset.mem_toList.mpr ((hmark a b hab).mpr
      (((hmem i a).mp ha).trans ((hmem i b).mp hb).symm)))
  have hsg : (principal (mixedEdgeMatrix A S.toList) Finset.univ).det = 0 := by
    by_contra hnot
    have hdg := (mixed_fraction_det_iff_edgeDeletion A hd hs S.toList Finset.univ).mpr
      ((mixed_edge_det_nonzero_iff A hd hs S.toList Finset.univ).mp hnot)
    have hsubrank := Matrix.rank_submatrix_le G
      (Subtype.val : ↥(Finset.univ : Finset n) → n) (Subtype.val : ↥(Finset.univ : Finset n) → n)
    change (principal G Finset.univ).rank ≤ G.rank at hsubrank
    rw [Matrix.rank_of_det_ne_zero hdg,Fintype.card_coe,Finset.card_univ] at hsubrank
    exact (not_lt_of_ge hsubrank) (hr ▸ hsing)
  obtain ⟨i,hi,hout⟩ :=
    exists_odd_class_preserving_exterior_rank P hdis hcover A hd hs S.toList hclique hsg
  obtain ⟨x,hx⟩ := (Quotient.mk_surjective (s := k)) i
  refine ⟨S,x,hsub,hr,hn,hmark,P i,fun a => ?_,hi,hout⟩
  rw [hmem,hx]
end MatchingRank
end
section
/-!
# Exterior principal avoidance for a series class
Every outside vertex of a series class has a full-rank exterior principal
minor avoiding that vertex, provided no original vertex is a coloop.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
omit [DecidableEq n] in
private theorem exists_killed_of_nonproportional {V : Type*} [AddCommGroup V] [Module F V]
    (f g : V →ₗ[F] F) (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ¬∃ c : F, c ≠ 0 ∧ g = c • f) :
    ∃ v : V, f v = 0 ∧ g v ≠ 0 := by
  classical
  obtain ⟨u,hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! hh
    exact hf (LinearMap.ext hh)
  by_contra! hzero
  let c := g u / f u
  have he : g = c • f := by
    ext v
    have hh := hzero (v - (f v / f u) • u) (by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hu,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hh
    change g v = (g u / f u) * f v
    rw [hh]
    ring
  exact h ⟨c,fun hz => hg (by rw [he,hz,zero_smul]),he⟩
/-- A nonzero coordinate on the right kernel admits a full-rank principal
minor omitting that coordinate for a skew matrix. -/
theorem exists_avoiding_principal_of_kernelCoordinate_ne_zero
    (A : Matrix n n F) (hs : ∀ i j, A i j = -A j i)
    (y : n) (hy : kernelCoordinate A y ≠ 0) :
    ∃ s : Finset n, y ∉ s ∧ s.card = A.rank ∧ (principal A s).det ≠ 0 := by
  classical
  let P := ({y} : Finset n)ᶜ
  have hnr := mt (kernelCoordinate_eq_zero_iff_column_deletion_rank_lt A y).mpr hy
  let B := A.submatrix id (Subtype.val : ↥P → n)
  let e₀ : {i // i ∉ ({y} : Finset n)} ≃ ↥P :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
  have hEq : (A.submatrix id (Subtype.val : {i // i ∉ ({y} : Finset n)} → n)).rank =
      B.rank := Matrix.rank_submatrix B (Equiv.refl n) e₀
  have hB : B.rank = A.rank := le_antisymm (Matrix.rank_submatrix_le A id Subtype.val)
    (hEq ▸ (not_lt.mp hnr))
  have hC : (principal A P).rank = A.rank :=
    (principal_rank_eq_full_iff_column_rank_eq_full A hs P).mpr hB
  obtain ⟨s,_,hr,hd⟩ := exists_full_rank_principal_superset (principal A P)
    (fun i j => hs i.val j.val) ∅ (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
  let f : ↥P ↪ n := ⟨Subtype.val,Subtype.val_injective⟩
  let t := s.map f
  have hy' : y ∉ t := by
    intro hmem
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp hmem
    have hm : v.val ∉ ({y} : Finset n) := Finset.mem_compl.mp v.property
    exact hm (Finset.mem_singleton.mpr hv)
  let e : ↥s ≃ ↥t := Finset.equivMap f s
  have he : (principal A t).submatrix e e = principal (principal A P) s := by
    apply Matrix.ext
    intro i j
    rfl
  rw [← he, Matrix.det_submatrix_equiv_self] at hd
  exact ⟨t,hy',by rw [Finset.card_map,hr,hC],hd⟩
/-- A vertex outside a full proportionality class can be omitted in some
full-rank principal minor of the exterior block. -/
theorem exists_exterior_avoiding_principal_of_series_class
    (A : Matrix n n F) (hs : ∀ i j, A i j = -A j i)
    (x y : n) (hx : kernelCoordinate A x ≠ 0) (hy : kernelCoordinate A y ≠ 0)
    (X : Finset n)
    (hX : ∀ a, a ∈ X ↔ Quotient.mk (kernelSeriesSetoid A) a =
      Quotient.mk (kernelSeriesSetoid A) x) (hyX : y ∉ X) :
    ∃ s : Finset ↥Xᶜ, (⟨y,Finset.mem_compl.mpr hyX⟩ : ↥Xᶜ) ∉ s ∧
      s.card = (principal A Xᶜ).rank ∧
      (principal (principal A Xᶜ) s).det ≠ 0 := by
  have hyp : ¬∃ c : F, c ≠ 0 ∧
      kernelCoordinate A y = c • kernelCoordinate A x := by
    intro h
    exact hyX ((hX y).mpr (Quotient.sound (s := kernelSeriesSetoid A) h).symm)
  obtain ⟨v,hvx,hvy⟩ := exists_killed_of_nonproportional
    (kernelCoordinate A x) (kernelCoordinate A y) hx hy hyp
  have hvzero (a : n) (ha : a ∈ X) : v.val a = 0 := by
    obtain ⟨c,_,hc⟩ := Quotient.exact ((hX a).mp ha).symm
    change kernelCoordinate A a v = 0
    rw [hc]
    change c * kernelCoordinate A x v = 0
    rw [hvx,mul_zero]
  let C := principal A Xᶜ
  let b : ↥Xᶜ → F := fun i => v.val i.val
  have hb : b ∈ LinearMap.ker C.mulVecLin := by
    rw [LinearMap.mem_ker]
    funext i
    change (∑ j : ↥Xᶜ, A i.val j.val * v.val j.val) = 0
    calc
      _ = ∑ j ∈ Xᶜ, A i.val j * v.val j :=
        (Finset.sum_subtype Xᶜ (fun _ => Iff.rfl) (fun j => A i.val j * v.val j)).symm
      _ = ∑ j : n, A i.val j * v.val j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        rw [Finset.mem_compl,not_not] at hj
        rw [hvzero j hj,mul_zero]
      _ = 0 := congrFun (LinearMap.mem_ker.mp v.property) i.val
  let yi : ↥Xᶜ := ⟨y,Finset.mem_compl.mpr hyX⟩
  have hyi : kernelCoordinate C yi ≠ 0 := by
    intro he
    exact hvy (DFunLike.congr_fun he ⟨b,hb⟩)
  exact exists_avoiding_principal_of_kernelCoordinate_ne_zero C
    (fun i j => hs i.val j.val) yi hyi
end MatchingRank
end
section
/-!
# Alternating Schur completion of an odd block
The base-field construction is the linear-algebraic part of the splitting step in
Geelen–Iwata, Proposition 3.1. It applies to a singular bottom block as well.
-/
open Finset Function Matrix Module
namespace MatchingRank
variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [Fintype n]
private theorem rank_add_le_sum (A B : Matrix m n F) : (A + B).rank ≤ A.rank + B.rank := by
  let U := Submodule.span F (Set.range A.col)
  let V := Submodule.span F (Set.range B.col)
  have hspan : Submodule.span F (Set.range (A + B).col) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change A.col i + B.col i ∈ U ⊔ V
    exact (U ⊔ V).add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols A,
    Matrix.rank_eq_finrank_span_cols B]
  exact (Submodule.finrank_mono hspan).trans (Submodule.finrank_add_le_finrank_add_finrank U V)
private theorem exists_row_factor_of_rank {k : Type*} [Fintype k]
    (B : Matrix m n F) (C : Matrix k n F)
    (hr : (Matrix.fromRows B C).rank = C.rank) :
    ∃ H : Matrix m k F, H * C = B := by
  classical
  let U := Submodule.span F (Set.range C.row)
  let V := Submodule.span F (Set.range (Matrix.fromRows B C).row)
  have hle : U ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Sum.inr i, rfl⟩
  have hUV : U = V := Submodule.eq_of_le_of_finrank_eq hle (by
    simpa only [U, V, Matrix.rank_eq_finrank_span_row] using hr.symm)
  have hrow (i : m) : B.row i ∈ LinearMap.range C.vecMulLinear := by
    rw [range_vecMulLinear, show Submodule.span F (Set.range C.row) = V from hUV]
    exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  choose r hr using hrow
  refine ⟨Matrix.of r, ?_⟩
  ext i j
  exact congrFun (hr i) j
omit [Fintype m] in
private theorem sandwich_diag (H : Matrix m n F) (C : Matrix n n F)
    (hdiag : ∀ i, C i i = 0) (hs : ∀ i j, C i j = -C j i) (i : m) :
    (H * C * Hᵀ) i i = 0 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply]
  rw [← Fintype.sum_prod_type' (fun a b : n => H i b * C b a * H i a)]
  apply Finset.sum_ninvolution Prod.swap
  · rintro ⟨a, b⟩
    change H i b * C b a * H i a + H i a * C a b * H i b = 0
    rw [hs b a]
    ring
  · rintro ⟨a, b⟩ hn he
    have h : b = a := congrArg Prod.fst he
    subst b
    apply hn
    simp [hdiag]
  · intro x
    exact mem_univ _
  · intro x
    exact Prod.swap_swap x
private theorem fromBlocks_supported_rank_le (B : Matrix m m F) :
    (Matrix.fromBlocks B (0 : Matrix m n F) (0 : Matrix n m F) (0 : Matrix n n F)).rank ≤
      B.rank := by
  classical
  let L : Matrix (m ⊕ n) m F := Matrix.fromRows 1 0
  let R : Matrix m (m ⊕ n) F := Matrix.fromCols 1 0
  have heq : L * B * R =
      Matrix.fromBlocks B (0 : Matrix m n F) (0 : Matrix n m F) (0 : Matrix n n F) := by
    simp [L, R]
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  rw [← heq]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
/-- Complete the odd block preserving the bottom rank, and split off the residual
supported on the odd block. The rank equality is the series-class rank input. -/
theorem odd_alternating_rank_split (A : Matrix m m F) (B : Matrix m n F)
    (C : Matrix n n F)
    (hA0 : ∀ i, A i i = 0) (hAs : ∀ i j, A i j = -A j i)
    (hC0 : ∀ i, C i i = 0) (hCs : ∀ i j, C i j = -C j i)
    (hodd : Odd (Fintype.card m))
    (hborder : (Matrix.fromRows B C).rank = C.rank)
    (hr : (Matrix.fromBlocks A B (-Bᵀ) C).rank = C.rank + (Fintype.card m - 1)) :
    ∃ D : Matrix m m F,
      (∀ i, D i i = 0) ∧ (∀ i j, D i j = -D j i) ∧
      (Matrix.fromBlocks D B (-Bᵀ) C).rank = C.rank ∧ (A-D).rank = Fintype.card m-1 := by
  classical
  obtain ⟨H, hH⟩ := exists_row_factor_of_rank B C hborder
  let D := H * C * Hᵀ
  have hCT : Cᵀ = -C := by
    apply Matrix.ext
    intro i j
    exact hCs j i
  have hDT : Dᵀ = -D := by
    simp [D, Matrix.transpose_mul, hCT, Matrix.mul_assoc]
  have hD0 (i : m) : D i i = 0 := sandwich_diag H C hC0 hCs i
  have hDs (i j : m) : D i j = -D j i := congrFun (congrFun hDT j) i
  have hCH : C * Hᵀ = -Bᵀ := by
    rw [← hH, Matrix.transpose_mul, hCT, Matrix.neg_mul, neg_neg]
  let L : Matrix (m ⊕ n) n F := Matrix.fromRows H 1
  let R : Matrix n (m ⊕ n) F := Matrix.fromCols Hᵀ 1
  let Q := Matrix.fromBlocks D B (-Bᵀ) C
  have hQ : L * C * R = Q := by
    rw [show L = Matrix.fromRows H 1 from rfl, Matrix.fromRows_mul,
      show R = Matrix.fromCols Hᵀ 1 from rfl, Matrix.fromRows_mul_fromCols]
    simp [Q, D, hH, hCH]
  have hQr : Q.rank = C.rank := by
    apply le_antisymm
    · rw [← hQ]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    · exact Matrix.rank_submatrix_le Q Sum.inr Sum.inr
  let E : Matrix (m ⊕ n) (m ⊕ n) F :=
    Matrix.fromBlocks (A-D) 0 0 0
  have hsum : Q + E = Matrix.fromBlocks A B (-Bᵀ) C := by
    rw [show Q = Matrix.fromBlocks D B (-Bᵀ) C from rfl,
      show E = Matrix.fromBlocks (A-D) 0 0 0 from rfl, Matrix.fromBlocks_add]
    have ht : D + (A-D) = A := by abel
    simp [ht]
  have hE : E.rank ≤ (A-D).rank := fromBlocks_supported_rank_le _
  have hM := rank_add_le_sum Q E
  rw [hsum, hQr, hr] at hM
  have hlow : Fintype.card m-1 ≤ (A-D).rank := by omega
  have hdim : (A-D).rank ≤ Fintype.card m := Matrix.rank_le_card_width _
  have heven := even_rank_of_alternating (A-D)
    (fun i => by simp only [Matrix.sub_apply, hA0, hD0, sub_zero])
    (fun i j => by simp only [Matrix.sub_apply, hAs i j, hDs i j, neg_sub_neg, neg_sub])
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨l, hl⟩ := heven
  exact ⟨D, hD0, hDs, hQr, by omega⟩
/-- The bottom-preserving completion is unique. This makes it independent of the
principal submatrix used to compute it. -/
theorem top_eq_sandwich_of_rank (D : Matrix m m F) (B : Matrix m n F)
    (C : Matrix n n F) (H : Matrix m n F) (hH : H * C = B)
    (hskew : Cᵀ = -C) (hr : (Matrix.fromBlocks D B (-Bᵀ) C).rank = C.rank) :
    D = H * C * Hᵀ := by
  let P := Matrix.fromCols D B
  let Q := Matrix.fromCols (-Bᵀ) C
  have hQP : (Matrix.fromRows P Q).rank = C.rank := hr
  have hQ₁ : Q.rank ≤ C.rank := by
    rw [← hQP]
    exact Matrix.rank_submatrix_le (Matrix.fromRows P Q) Sum.inr id
  have hQ₂ : C.rank ≤ Q.rank := Matrix.rank_submatrix_le Q id Sum.inr
  obtain ⟨G, hG⟩ := exists_row_factor_of_rank P Q (hQP.trans (le_antisymm hQ₁ hQ₂).symm)
  rw [show Q = Matrix.fromCols (-Bᵀ) C from rfl, Matrix.mul_fromCols] at hG
  have h₁ : G * (-Bᵀ) = D :=
    congrArg (fun X : Matrix m (m ⊕ n) F => X.submatrix id Sum.inl) hG
  have h₂ : G * C = B :=
    congrArg (fun X : Matrix m (m ⊕ n) F => X.submatrix id Sum.inr) hG
  have hCH : C * Hᵀ = -Bᵀ := by
    rw [← hH, Matrix.transpose_mul, hskew, Matrix.neg_mul, neg_neg]
  rw [← h₁, ← hCH, ← Matrix.mul_assoc, h₂, hH]
end MatchingRank
end
section
/-!
# Subfield descent for a rank-preserving block completion
A full-rank nonsingular principal minor of the bottom block determines the upper
block. If the chosen minor and border are over a subfield, then so is the upper block.
This is the linear-algebraic input to the indeterminate avoidance in Geelen–Iwata 3.1.3.
-/
open Matrix
namespace MatchingRank
variable {F : Type*} [Field F] {m n k : Type*} [Fintype m] [Fintype n]
  [Fintype k] [DecidableEq k]
/-- A rank-preserving completed top block is defined over every subfield containing
a full-rank principal bottom minor and its border. -/
theorem top_entries_mem_subfield_of_principal_block
    (D : Matrix m m F) (B : Matrix m n F) (C : Matrix n n F)
    (g : k → n) (S : Subfield F)
    (hskew : ∀ i j, C i j = -C j i)
    (hfull : (C.submatrix g g).rank = C.rank)
    (hdet : (C.submatrix g g).det ≠ 0)
    (hr : (Matrix.fromBlocks D B (-Bᵀ) C).rank = C.rank)
    (hC : ∀ i j, C (g i) (g j) ∈ S) (hB : ∀ i j, B i (g j) ∈ S) :
    ∀ i j, D i j ∈ S := by
  let Cs := C.submatrix g g
  let Bs := B.submatrix id g
  let Q := Matrix.fromBlocks D B (-Bᵀ) C
  let R := Matrix.fromBlocks D Bs (-Bsᵀ) Cs
  let e : m ⊕ k → m ⊕ n := Sum.map id g
  have hsub : Q.submatrix e e = R := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  have hR : R.rank = Cs.rank := by
    apply le_antisymm
    · rw [← hsub, hfull, ← hr]
      exact Matrix.rank_submatrix_le Q e e
    · exact Matrix.rank_submatrix_le R Sum.inr Sum.inr
  have hCs : Csᵀ = -Cs := by
    apply Matrix.ext
    intro i j
    exact hskew (g j) (g i)
  let C₀ : Matrix k k S := Matrix.of fun i j => ⟨Cs i j, hC i j⟩
  let B₀ : Matrix m k S := Matrix.of fun i j => ⟨Bs i j, hB i j⟩
  have hCmap : C₀.map S.subtype = Cs := rfl
  have hBmap : B₀.map S.subtype = Bs := rfl
  have hdet₀ : C₀.det ≠ 0 := by
    intro h
    have he : S.subtype C₀.det = Cs.det := S.subtype.map_det C₀
    rw [h, map_zero] at he
    exact hdet he.symm
  let H₀ := B₀ * C₀⁻¹
  have hH₀ : H₀ * C₀ = B₀ := by
    rw [show H₀ = B₀ * C₀⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul C₀ (isUnit_iff_ne_zero.mpr hdet₀), Matrix.mul_one]
  let H := H₀.map S.subtype
  have hH : H * Cs = Bs := by
    have he := congrArg (fun X : Matrix m k S => X.map S.subtype) hH₀
    simpa only [Matrix.map_mul, hCmap, hBmap] using he
  have hD : D = H * Cs * Hᵀ := top_eq_sandwich_of_rank D Bs Cs H hH hCs hR
  have hv : (H₀ * C₀ * H₀ᵀ).map S.subtype = H * Cs * Hᵀ := by
    rw [Matrix.map_mul, Matrix.map_mul, hCmap]
    rfl
  intro i j
  rw [hD, ← hv]
  exact ((H₀ * C₀ * H₀ᵀ) i j).property
end MatchingRank
end
section
/-!
# Descent from the rational function field
If a rational function has a representation avoiding each variable individually, it is
a constant. This works over all fields, including finite fields. It is the descent used
in Geelen–Iwata, Proposition 3.1.3.
-/
namespace MatchingRank
open MvPolynomial
variable {F : Type*} [Field F] {σ : Type*}
private theorem vars_subset_of_dvd_nonzero {p q : MvPolynomial σ F}
    (h : p ∣ q) (hq : q ≠ 0) : p.vars ⊆ q.vars := by
  obtain ⟨r, rfl⟩ := h
  intro i hi
  rw [mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  have hp : p ≠ 0 := left_ne_zero_of_mul hq
  have hr : r ≠ 0 := right_ne_zero_of_mul hq
  rw [degreeOf_mul_eq hp hr]
  exact fun hsum => hi (Nat.eq_zero_of_add_eq_zero_right hsum)
/-- A fraction whose numerator and denominator can simultaneously avoid any given variable,
with the representatives allowed to vary with the variable, belongs to the base field. -/
theorem rational_constant_of_avoiding_each_variable
    {L : Type*} [Field L] [Algebra (MvPolynomial σ F) L]
    [IsFractionRing (MvPolynomial σ F) L] (x : L)
    (h : ∀ i : σ, ∃ (p q : MvPolynomial σ F), q ≠ 0 ∧ i ∉ p.vars ∧ i ∉ q.vars ∧
      x = algebraMap (MvPolynomial σ F) L p / algebraMap (MvPolynomial σ F) L q) :
    ∃ c : F, x = algebraMap (MvPolynomial σ F) L (C c) := by
  let P := MvPolynomial σ F
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  let a := IsFractionRing.num P x
  let b : P := IsFractionRing.den P x
  have ha : a ≠ 0 := fun ha => hx (IsFractionRing.eq_zero_of_num_eq_zero ha)
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den P x).property
  have hab : IsRelPrime a b := IsFractionRing.num_den_reduced P x
  have hrep : algebraMap P L a / algebraMap P L b = x := IsFractionRing.mk'_num_den' P x
  have hboth (i : σ) : i ∉ a.vars ∧ i ∉ b.vars := by
    obtain ⟨p, q, hq, hip, hiq, hfrac⟩ := h i
    have hmapinj : Function.Injective (algebraMap P L) := IsFractionRing.injective P L
    have hqb : algebraMap P L b ≠ 0 := fun h0 => hb (hmapinj (h0.trans (map_zero _).symm))
    have hqq : algebraMap P L q ≠ 0 := fun h0 => hq (hmapinj (h0.trans (map_zero _).symm))
    have he : a * q = p * b := by
      apply hmapinj
      simpa only [map_mul] using (div_eq_div_iff hqb hqq).mp (hrep.trans hfrac)
    have hp : p ≠ 0 := by
      intro hp
      rw [hp, zero_mul] at he
      exact mul_ne_zero ha hq he
    have hpa : a ∣ p := hab.dvd_of_dvd_mul_right (he ▸ dvd_mul_right a q)
    have hqb' : b ∣ q := hab.symm.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left b p)
    exact ⟨fun hm => hip (vars_subset_of_dvd_nonzero hpa hp hm),
      fun hm => hiq (vars_subset_of_dvd_nonzero hqb' hq hm)⟩
  have ha' : a = C (a.coeff 0) := vars_eq_empty_iff_eq_C.mp
    (Finset.eq_empty_iff_forall_notMem.mpr fun i => (hboth i).1)
  have hb' : b = C (b.coeff 0) := vars_eq_empty_iff_eq_C.mp
    (Finset.eq_empty_iff_forall_notMem.mpr fun i => (hboth i).2)
  refine ⟨a.coeff 0 / b.coeff 0, ?_⟩
  calc
    x = algebraMap P L a / algebraMap P L b := hrep.symm
    _ = algebraMap P L (C (a.coeff 0)) / algebraMap P L (C (b.coeff 0)) :=
      congrArg₂ (· / ·) (congrArg (algebraMap P L) ha') (congrArg (algebraMap P L) hb')
    _ = algebraMap P L (C (a.coeff 0 / b.coeff 0)) :=
      (map_div₀ ((algebraMap P L).comp C) _ _).symm
end MatchingRank
end
section
/-!
# Omitting a marked-edge variable
A mixed matrix entry avoids a specified mark variable unless its indices
are the two endpoints of that mark. Its image in the fraction field then
lies in the subfield generated by all the other mark variables.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
/-- Read the endpoints corresponding to a recursive variable index. -/
def edgeAt : (es : List (n × n)) → EdgeVariables es → n × n
  | [], v => v.elim
  | p :: _, none => p
  | _ :: es, some v => edgeAt es v
set_option maxHeartbeats 600000 in
/-- An entry avoiding either ordering of the endpoints does not use the
indeterminate corresponding to the given marked edge. -/
theorem edgeVariable_not_mem_entry_vars (A : Matrix n n F) (es : List (n × n))
    (v : EdgeVariables es) (i j : n)
    (h : (i,j) ≠ edgeAt es v ∧ (j,i) ≠ edgeAt es v) :
    v ∉ (mixedEdgeMatrix A es i j).vars := by
  classical
  induction es with
  | nil => exact v.elim
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let R := MvPolynomial (Option (EdgeVariables ps)) F
    let f : EdgeVariables ps → Option (EdgeVariables ps) := Option.some
    let t : R := MvPolynomial.rename f (mixedEdgeMatrix A ps i j)
    let e : R := markedEdge R a b i j
    let X₀ : R := MvPolynomial.X (none : Option (EdgeVariables ps))
    have hentry : mixedEdgeMatrix A ((a,b) :: ps) i j = t + X₀ * e := rfl
    rw [hentry]
    intro hv
    have hu := Finset.mem_union.mp (vars_add_subset _ _ hv)
    cases v with
    | none =>
      have he : e = 0 := by
        have h₁ : ¬(i = a ∧ j = b) := fun hp => h.1 (Prod.ext hp.1 hp.2)
        have h₂ : ¬(i = b ∧ j = a) := fun hp => h.2 (Prod.ext hp.2 hp.1)
        simp [e, markedEdge, h₁, h₂]
      rcases hu with ht | hz
      · obtain ⟨k,_,hk⟩ := mem_vars_rename f _ ht
        change some k = none at hk
        cases hk
      · simp [he,vars_0] at hz
    | some v =>
      rcases hu with ht | hz
      · obtain ⟨k,hk,he⟩ := mem_vars_rename f _ ht
        have hkv : k = v := Option.some.inj he
        exact ih v h (hkv ▸ hk)
      · let z : F :=
          (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0)
        have hz₀ : e = C z := by
          change (if i = a ∧ j = b then 1 else 0) -
            (if i = b ∧ j = a then 1 else 0) = C z
          simp only [z, map_sub, apply_ite, map_one, map_zero]
          split <;> rename_i hcase <;> simp [hcase]
        have he : (e : MvPolynomial (Option (EdgeVariables ps)) F).vars = ∅ := by
          rw [hz₀,vars_C]
        have hz' := Finset.mem_union.mp (vars_mul _ _ hz)
        simp [X₀,he,vars_X] at hz'
section MissingField
variable {σ : Type*}
/-- Include the polynomial algebra omitting one variable in the full rational
function field. -/
private noncomputable def avoidingMap (v : σ) :
    MvPolynomial {w // w ≠ v} F →+* FractionRing (MvPolynomial σ F) :=
  (algebraMap (MvPolynomial σ F) _).comp (MvPolynomial.rename Subtype.val).toRingHom
private theorem avoidingMap_injective (v : σ) :
    Function.Injective (avoidingMap (F := F) v) :=
  (IsFractionRing.injective _ _).comp (MvPolynomial.rename_injective _ Subtype.val_injective)
/-- The fraction subfield of polynomials that omit one variable. -/
noncomputable def avoidingSubfield (v : σ) : Subfield (FractionRing (MvPolynomial σ F)) :=
  (IsFractionRing.lift (K := FractionRing (MvPolynomial {w // w ≠ v} F))
    (avoidingMap_injective (F := F) v)).fieldRange
theorem algebraMap_mem_avoidingSubfield (v : σ) (p : MvPolynomial σ F) (hp : v ∉ p.vars) :
    algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)) p ∈ avoidingSubfield v := by
  have hsub : (↑p.vars : Set σ) ⊆ Set.range (Subtype.val : {w // w ≠ v} → σ) := by
    intro a ha
    exact ⟨⟨a,fun h => hp (h ▸ ha)⟩,rfl⟩
  obtain ⟨q,hq⟩ := exists_rename_eq_of_vars_subset_range p Subtype.val
    Subtype.val_injective hsub
  refine ⟨algebraMap _ _ q,?_⟩
  rw [IsFractionRing.lift_algebraMap]
  exact congrArg (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F))) hq
theorem avoidingSubfield_rep (v : σ) {x : FractionRing (MvPolynomial σ F)}
    (hx : x ∈ avoidingSubfield v) :
    ∃ p q : MvPolynomial σ F, q ≠ 0 ∧ v ∉ p.vars ∧ v ∉ q.vars ∧
      x = algebraMap _ _ p / algebraMap _ _ q := by
  obtain ⟨z,rfl⟩ := hx
  let P := MvPolynomial {w // w ≠ v} F
  let f := MvPolynomial.rename (R := F) (Subtype.val : {w // w ≠ v} → σ)
  let a := IsFractionRing.num P z
  let b := IsFractionRing.den P z
  have hb : f b ≠ 0 := by
    have h := mem_nonZeroDivisors_iff_ne_zero.mp b.property
    exact fun hz => h ((MvPolynomial.rename_eq_zero_iff_of_injective _ Subtype.val_injective).mp hz)
  have hv (p : P) : v ∉ (f p).vars := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_vars_rename (Subtype.val : {w // w ≠ v} → σ) p h
    exact i.property hi
  refine ⟨f a,f b,hb,hv a,hv b,?_⟩
  nth_rw 1 [← IsFractionRing.mk'_num_den' P z]
  rw [map_div₀,IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap]
  rfl
end MissingField
end MatchingRank
end
section
/-!
# Rank loss at a series class
On a full proportionality class of nonzero kernel coordinates, the coordinate
image is one-dimensional. Deleting the columns loses precisely the class
size minus one. When exterior column and principal ranks agree, the same
formula applies to the exterior principal block.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
/-- Deleting a nonempty class of proportional nonzero kernel coordinates
lowers column rank by precisely the size of that class minus one. -/
theorem rank_eq_exterior_add_series_card_sub_one
    (A : Matrix n n F) (x : n) (hx : kernelCoordinate A x ≠ 0) (X : Finset n)
    (hX : ∀ a, a ∈ X ↔ Quotient.mk (kernelSeriesSetoid A) a =
      Quotient.mk (kernelSeriesSetoid A) x)
    (hr : (A.submatrix id (Subtype.val : ↥Xᶜ → n)).rank = (principal A Xᶜ).rank) :
    A.rank = (principal A Xᶜ).rank + (X.card - 1) := by
  classical
  let P := (projectCoordinates F X).domRestrict (LinearMap.ker A.mulVecLin)
  let W := LinearMap.range P
  have hcoef (a : ↥X) : ∃ c : F, c ≠ 0 ∧
      kernelCoordinate A a.val = c • kernelCoordinate A x :=
    Quotient.exact ((hX a.val).mp a.property).symm
  choose c hc hcEq using hcoef
  let a₀ : ↥X := ⟨x,(hX x).mpr rfl⟩
  have hc0 : c ≠ 0 := fun hz => hc a₀ (congrFun hz a₀)
  have hW : W ≤ Submodule.span F {c} := by
    rintro _ ⟨v,rfl⟩
    refine Submodule.mem_span_singleton.mpr ⟨kernelCoordinate A x v,?_⟩
    funext a
    change kernelCoordinate A x v * c a = kernelCoordinate A a.val v
    rw [hcEq a,LinearMap.smul_apply,smul_eq_mul,mul_comm]
  have hd := Submodule.finrank_mono hW
  rw [finrank_span_singleton hc0] at hd
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hx
  have hPv : P v ≠ 0 := fun hz => hv (congrFun hz a₀)
  have hspan : Submodule.span F {P v} ≤ W := by
    apply Submodule.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact LinearMap.mem_range_self P v
  have hd' := Submodule.finrank_mono hspan
  rw [finrank_span_singleton hPv] at hd'
  have hdim : Module.finrank F W = 1 := le_antisymm hd hd'
  let e : {i // i ∉ X} ≃ ↥Xᶜ := Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
  have hEq : (A.submatrix id (Subtype.val : {i // i ∉ X} → n)).rank =
      (A.submatrix id (Subtype.val : ↥Xᶜ → n)).rank :=
    Matrix.rank_submatrix (A.submatrix id Subtype.val) (Equiv.refl n) e
  have h := rank_omit_columns_add_card A X
  change _ + X.card = A.rank + Module.finrank F W at h
  rw [hEq,hr,hdim] at h
  have hpos : 0 < X.card := Finset.card_pos.mpr ⟨x,a₀.property⟩
  omega
end MatchingRank
end
section
/-!
# Constant correction for an odd series block
The rank-preserving top block is rational in each choice of maximal
exterior principal minor. Avoiding one endpoint of each marked edge in
turn descends the unique correction to the base field.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
private noncomputable def sectionIndex (X : Finset n) : (↥X ⊕ ↥Xᶜ) ≃ n :=
  (Equiv.sumCongr (Equiv.refl ↥X)
    (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl : ∀ a : n, a ∈ Xᶜ ↔ a ∉ X))).trans
    (Equiv.sumCompl (fun a : n => a ∈ X))
/-- An odd full series class with exterior rank equality has an alternating
base-field correction. Substituting that top block gives the exterior rank,
and subtracting it from the original top block gives size minus one. -/
theorem exists_base_field_correction_of_odd_series_class
    (A : Matrix n n F) (hd : ∀ a, A a a = 0) (hs : ∀ a b, A a b = -A b a)
    (es : List (n × n)) (x : n) (X : Finset n)
    (havoid : ∀ a, kernelCoordinate (mixedFractionMatrix A es) a ≠ 0)
    (hX : ∀ a, a ∈ X ↔ Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A es)) a =
      Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A es)) x)
    (hodd : Odd X.card)
    (hborder : ((mixedFractionMatrix A es).submatrix id (Subtype.val : ↥Xᶜ → n)).rank =
      (principal (mixedFractionMatrix A es) Xᶜ).rank) :
    ∃ D : Matrix ↥X ↥X F, (∀ i, D i i = 0) ∧ (∀ i j, D i j = -D j i) ∧
      (Matrix.fromBlocks
        (D.map ((algebraMap (MvPolynomial (EdgeVariables es) F) _).comp C))
        ((mixedFractionMatrix A es).submatrix (Subtype.val : ↥X → n) (Subtype.val : ↥Xᶜ → n))
        ((mixedFractionMatrix A es).submatrix (Subtype.val : ↥Xᶜ → n) (Subtype.val : ↥X → n))
        (principal (mixedFractionMatrix A es) Xᶜ)).rank =
        (principal (mixedFractionMatrix A es) Xᶜ).rank ∧
      (principal (mixedFractionMatrix A es) X -
        D.map ((algebraMap (MvPolynomial (EdgeVariables es) F) _).comp C)).rank = X.card-1 := by
  classical
  let P := MvPolynomial (EdgeVariables es) F
  let L := FractionRing P
  let G := mixedFractionMatrix A es
  let U := principal G X
  let B := G.submatrix (Subtype.val : ↥X → n) (Subtype.val : ↥Xᶜ → n)
  let W := principal G Xᶜ
  let e := sectionIndex X
  let θ : F →+* L := (algebraMap (MvPolynomial (EdgeVariables es) F)
    (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
  have hθ : Function.Injective θ :=     (IsFractionRing.injective (MvPolynomial (EdgeVariables es) F) (FractionRing (MvPolynomial (EdgeVariables es) F))).comp (C_injective _ _)
  have hG0 (a : n) : G a a = 0 := by
    change algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F)) (mixedEdgeMatrix A es a a) = 0
    rw [mixedEdgeMatrix_diag A hd es a,map_zero]
  have hGs (a b : n) : G a b = -G b a := mixed_fraction_matrix_skew A hs es a b
  have hfrom : Matrix.fromBlocks U B (-Bᵀ) W = G.submatrix e e := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · rfl
    · rfl
    · change -G j.val i.val = G i.val j.val
      exact (hGs i.val j.val).symm
    · rfl
  have hcols : Matrix.fromRows B W = G.submatrix e (Subtype.val : ↥Xᶜ → n) := by
    apply Matrix.ext
    rintro (i | i) j <;> rfl
  have hQr : (Matrix.fromBlocks U B (-Bᵀ) W).rank =
      W.rank + (Fintype.card ↥X - 1) := by
    rw [hfrom,Matrix.rank_submatrix G e e,Fintype.card_coe]
    exact rank_eq_exterior_add_series_card_sub_one G x (havoid x) X hX hborder
  have hBr : (Matrix.fromRows B W).rank = W.rank := by
    rw [hcols]
    exact (Matrix.rank_submatrix
      (G.submatrix id (Subtype.val : ↥Xᶜ → n)) e (Equiv.refl ↥Xᶜ)).trans hborder
  have hodd' : Odd (Fintype.card ↥X) := by simpa only [Fintype.card_coe] using hodd
  obtain ⟨D,hD0,hDs,hDr,hres⟩ := odd_alternating_rank_split U B W
    (fun i => hG0 i.val) (fun i j => hGs i.val j.val)
    (fun i => hG0 i.val) (fun i j => hGs i.val j.val) hodd' hBr hQr
  have hav (v : EdgeVariables es) :
      ∃ s : Finset ↥Xᶜ, s.card = W.rank ∧ (principal W s).det ≠ 0 ∧
        ∀ (a : n) (b : ↥s), (a ∈ X ∨ ∃ w : ↥s, w.val.val = a) →
          (a,b.val.val) ≠ edgeAt es v ∧
          (b.val.val,a) ≠ edgeAt es v := by
    let p := edgeAt es v
    by_cases h : ∃ y : n, y ∉ X ∧ (y = p.1 ∨ y = p.2)
    · obtain ⟨y,hyX,hy⟩ := h
      obtain ⟨s,hy',hcard,hdet⟩ :=
        exists_exterior_avoiding_principal_of_series_class G hGs x y
          (havoid x) (havoid y) X hX hyX
      refine ⟨s,hcard,hdet,fun a b ha => ?_⟩
      have hz (w : ↥s) : w.val.val ≠ y := by
        intro he
        exact hy' ((Subtype.ext he : w.val = ⟨y,Finset.mem_compl.mpr hyX⟩) ▸ w.property)
      have hza : a ≠ y := by
        intro he
        rcases ha with (ha | ⟨w,hw⟩)
        · exact hyX (he ▸ ha)
        · exact hz w (hw.trans he)
      rcases hy with (hy | hy)
      · exact ⟨fun he => hza ((congrArg Prod.fst he).trans hy.symm),
          fun he => hz b ((congrArg Prod.fst he).trans hy.symm)⟩
      · exact ⟨fun he => hz b ((congrArg Prod.snd he).trans hy.symm),
          fun he => hza ((congrArg Prod.snd he).trans hy.symm)⟩
    · have hp₁ : p.1 ∈ X := by
        by_contra h₁
        exact h ⟨p.1,h₁,Or.inl rfl⟩
      have hp₂ : p.2 ∈ X := by
        by_contra h₂
        exact h ⟨p.2,h₂,Or.inr rfl⟩
      obtain ⟨s,_,hcard,hdet⟩ := exists_full_rank_principal_superset W
        (fun a b => hGs a.val b.val) ∅ (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
      refine ⟨s,hcard,hdet,fun a b _ => ⟨?_,?_⟩⟩
      · intro he
        have he' : b.val.val = p.2 := congrArg Prod.snd he
        exact (Finset.mem_compl.mp b.val.property) (he'.symm ▸ hp₂)
      · intro he
        have he' : b.val.val = p.1 := congrArg Prod.fst he
        exact (Finset.mem_compl.mp b.val.property) (he'.symm ▸ hp₁)
  have hconstant (i j : ↥X) : ∃ c : F, D i j = θ c := by
    change ∃ c : F, D i j = algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F)) (C c)
    apply rational_constant_of_avoiding_each_variable (σ := EdgeVariables es) (D i j)
    intro v
    obtain ⟨s,hcard,hdet,hentry⟩ := hav v
    let T := avoidingSubfield (F := F) v
    have hmem {a b : n} (he : (a,b) ≠ edgeAt es v ∧ (b,a) ≠ edgeAt es v) :
        G a b ∈ T :=
      algebraMap_mem_avoidingSubfield v _ (edgeVariable_not_mem_entry_vars A es v a b he)
    have hfull : (principal W s).rank = W.rank := by
      rw [Matrix.rank_of_det_ne_zero hdet,Fintype.card_coe,hcard]
    exact avoidingSubfield_rep v
      (top_entries_mem_subfield_of_principal_block D B W Subtype.val T
        (fun a b => hGs a.val b.val) hfull hdet hDr
        (fun a b => hmem (hentry a.val.val b (Or.inr ⟨a,rfl⟩)))
        (fun a b => hmem (hentry a.val b (Or.inl a.property))) i j)
  choose d hmap using hconstant
  let D₀ : Matrix ↥X ↥X F := Matrix.of d
  have hD : D₀.map θ = D := Matrix.ext fun i j => (hmap i j).symm
  refine ⟨D₀,fun i => ?_,fun i j => ?_,?_,?_⟩
  · apply hθ
    change θ (d i i) = θ 0
    rw [← hmap i i,map_zero]
    exact hD0 i
  · apply hθ
    change θ (d i j) = θ (-d j i)
    rw [map_neg,← hmap i j,← hmap j i]
    exact hDs i j
  · change (Matrix.fromBlocks (D₀.map θ) B _ W).rank = W.rank
    rw [hD,show G.submatrix (Subtype.val : ↥Xᶜ → n) (Subtype.val : ↥X → n) = -Bᵀ from
      Matrix.ext fun i j => hGs i.val j.val]
    exact hDr
  · change (U-D₀.map θ).rank = X.card-1
    rwa [hD, ← Fintype.card_coe]
end MatchingRank
end
section
/-!
# Base-field split of a singular no-coloop mixed graph
Rank-preserving saturation gives an odd series block. Its correction is
constant, and the residual top and exterior ranks add to the input rank.
-/
open Finset Matrix
end
section
/-!
# Masking internal marks without changing the variable count
Replacing marks internal to a vertex set by loops leaves one variable per
original list position. The resulting mixed matrix is constant on the
chosen block and agrees with the original mixed matrix on every other entry.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
/-- A map of edge labels retains the original variable indexing up to the
canonical equivalence obtained from the shape of the list. -/
def edgeVariablesMapEquiv {a b : Type*} (f : a → b) :
    (es : List a) → EdgeVariables (es.map f) ≃ EdgeVariables es
  | [] => Equiv.refl _
  | _ :: es => Equiv.optionCongr (edgeVariablesMapEquiv f es)
/-- Make an internal mark a loop, where its alternating contribution vanishes. -/
def maskInternalMark (X : Finset n) (e : n × n) : n × n :=
  if e.1 ∈ X ∧ e.2 ∈ X then (e.1,e.1) else e
private theorem markedEntry_zero_of_both_inside
    {R : Type*} [Ring R] (X : Finset n) (e : n × n) {i j : n}
    (h : i ∈ X ∧ j ∈ X) :
    markedEdge R (maskInternalMark X e).1 (maskInternalMark X e).2 i j = 0 := by
  classical
  rcases e with ⟨a,b⟩
  by_cases he : a ∈ X ∧ b ∈ X
  · simp [maskInternalMark,he,markedEdge]
  · have h₁ : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl,rfl⟩
      exact he h
    have h₂ : ¬(i = b ∧ j = a) := by
      rintro ⟨rfl,rfl⟩
      exact he h.symm
    simp [maskInternalMark,he,markedEdge,h₁,h₂]
private theorem markedEntry_eq_of_not_both_inside
    {R : Type*} [Ring R] (X : Finset n) (e : n × n) {i j : n}
    (h : ¬(i ∈ X ∧ j ∈ X)) :
    markedEdge R (maskInternalMark X e).1 (maskInternalMark X e).2 i j =
      markedEdge R e.1 e.2 i j := by
  classical
  rcases e with ⟨a,b⟩
  by_cases he : a ∈ X ∧ b ∈ X
  · have h₁ : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl,rfl⟩
      exact h he
    have h₂ : ¬(i = b ∧ j = a) := by
      rintro ⟨rfl,rfl⟩
      exact h he.symm
    simp [maskInternalMark,he,markedEdge,h₁,h₂]
  · simp [maskInternalMark,he]
/-- A variable rename commutes with a marked-entry constant. -/
private theorem rename_markedEntry {σ τ : Type*} (f : σ → τ) (e : n × n) (i j : n) :
    MvPolynomial.rename f (markedEdge (MvPolynomial σ F) e.1 e.2 i j) =
      markedEdge (MvPolynomial τ F) e.1 e.2 i j := by
  classical
  let p : Prop := i = e.1 ∧ j = e.2
  let q : Prop := i = e.2 ∧ j = e.1
  change MvPolynomial.rename f ((if p then (1 : MvPolynomial σ F) else 0) -
    (if q then 1 else 0)) = (if p then (1 : MvPolynomial τ F) else 0) -
      (if q then 1 else 0)
  have h (r : Prop) [Decidable r] :
      MvPolynomial.rename (R := F) f (if r then 1 else 0) = (if r then 1 else 0) := by
    split <;> simp
  rw [map_sub,h,h]
/-- Masking internal marks produces a constant selected block. On the
complementary entries, the base matrix can be replaced by any matrix that
agrees there. -/
theorem rename_mixedEdgeMatrix_mask_internal
    (A D : Matrix n n F) (X : Finset n) (es : List (n × n)) (i j : n)
    (hAD : ¬(i ∈ X ∧ j ∈ X) → D i j = A i j) :
    MvPolynomial.rename (edgeVariablesMapEquiv (maskInternalMark X) es)
      (mixedEdgeMatrix D (es.map (maskInternalMark X)) i j) =
        if i ∈ X ∧ j ∈ X then C (D i j) else mixedEdgeMatrix A es i j := by
  classical
  let f := maskInternalMark X
  induction es with
  | nil =>
    change MvPolynomial.rename (Equiv.refl PEmpty) (C (D i j)) =
      if i ∈ X ∧ j ∈ X then C (D i j) else C (A i j)
    rw [MvPolynomial.rename_C]
    split
    · rfl
    · rename_i h
      rw [hAD h]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let p := (a,b)
    let e := edgeVariablesMapEquiv f ps
    let e' := edgeVariablesMapEquiv f (p :: ps)
    let k : EdgeVariables ps → Option (EdgeVariables ps) := Option.some
    let k' : EdgeVariables (ps.map f) → Option (EdgeVariables (ps.map f)) := Option.some
    have h₁ : mixedEdgeMatrix D ((p :: ps).map f) i j =
        MvPolynomial.rename k' (mixedEdgeMatrix D (ps.map f) i j) +
          MvPolynomial.X (none : Option (EdgeVariables (ps.map f))) *
            markedEdge (MvPolynomial (Option (EdgeVariables (ps.map f))) F) (f p).1 (f p).2 i j := by
      have he (q : n × n) : mixedEdgeMatrix D (q :: ps.map f) i j =
          MvPolynomial.rename k' (mixedEdgeMatrix D (ps.map f) i j) +
            MvPolynomial.X (none : Option (EdgeVariables (ps.map f))) *
              markedEdge (MvPolynomial (Option (EdgeVariables (ps.map f))) F) q.1 q.2 i j := by
        rcases q with ⟨c,d⟩
        rfl
      exact he (f p)
    have h₂ : mixedEdgeMatrix A (p :: ps) i j =
        MvPolynomial.rename k (mixedEdgeMatrix A ps i j) +
          MvPolynomial.X (none : Option (EdgeVariables ps)) *
            markedEdge (MvPolynomial (Option (EdgeVariables ps)) F) a b i j := rfl
    have hcomp : (e' : _ → _) ∘ k' = k ∘ e := rfl
    have hnone : e' none = none := rfl
    have hmark : MvPolynomial.rename (edgeVariablesMapEquiv (maskInternalMark X) ((a,b) :: ps))
        (markedEdge (MvPolynomial (Option (EdgeVariables (ps.map f))) F) (f p).1 (f p).2 i j) =
        markedEdge (MvPolynomial (Option (EdgeVariables ps)) F) (f p).1 (f p).2 i j :=
      rename_markedEntry (F := F) (σ := Option (EdgeVariables (ps.map f)))
        (τ := Option (EdgeVariables ps)) e' (f p) i j
    rw [h₁,map_add,map_mul,MvPolynomial.rename_rename,hcomp,← MvPolynomial.rename_rename,
      ih,MvPolynomial.rename_X,hnone,hmark]
    by_cases h : i ∈ X ∧ j ∈ X
    · rw [if_pos h,if_pos h,MvPolynomial.rename_C,markedEntry_zero_of_both_inside X p h,
        mul_zero,add_zero]
    · rw [if_neg h,if_neg h,markedEntry_eq_of_not_both_inside X p h,h₂]
end MatchingRank
end
section
/-!
# A constant obstruction extracted from a rank-preserving correction
A maximum exterior principal minor yields a disjoint marked matching.
Reusing this matching after adjoining two internal vertices shows that
some nonsingular constant exterior principal block cannot be extended
to those two vertices in the constant correction.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
private noncomputable def splitIndex_CorrectedRankObstruction (X : Finset n) : (↥X ⊕ ↥Xᶜ) ≃ n :=
  (Equiv.sumCongr (Equiv.refl ↥X)
    (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl : ∀ a : n, a ∈ Xᶜ ↔ a ∉ X))).trans
    (Equiv.sumCompl (fun a : n => a ∈ X))
/-- Given a rank-preserving constant correction on a block, every distinct
internal vertex pair has a nonsingular constant exterior minor that becomes
singular after adjoining that pair in the corrected constant matrix. -/
theorem exists_constant_principal_obstruction_of_corrected_rank
    (A K : Matrix n n F)
    (hdA : ∀ a, A a a = 0) (hsA : ∀ a b, A a b = -A b a)
    (hdK : ∀ a, K a a = 0) (hsK : ∀ a b, K a b = -K b a)
    (es : List (n × n)) (X : Finset n)
    (hOff : ∀ a b, ¬(a ∈ X ∧ b ∈ X) → K a b = A a b)
    (hr :
      let G := mixedFractionMatrix A es
      let θ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
        (algebraMap (MvPolynomial (EdgeVariables es) F)
          (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
      (Matrix.fromBlocks ((principal K X).map θ)
        (G.submatrix (Subtype.val : ↥X → n) (Subtype.val : ↥Xᶜ → n))
        (G.submatrix (Subtype.val : ↥Xᶜ → n) (Subtype.val : ↥X → n))
        (principal G Xᶜ)).rank = (principal G Xᶜ).rank)
    (x y : n) (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    ∃ B : Finset n, B ⊆ Xᶜ ∧ (principal A B).det ≠ 0 ∧
      (principal K (insert x (insert y B))).det = 0 := by
  classical
  let G := mixedFractionMatrix A es
  let W := principal G Xᶜ
  let adj := maskInternalMark X
  let ms := es.map adj
  let er := edgeVariablesMapEquiv adj es
  let P := MvPolynomial (EdgeVariables es) F
  let L := FractionRing P
  let φ : MvPolynomial (EdgeVariables ms) F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
    (algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F))).comp (MvPolynomial.rename er).toRingHom
  let θ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
    (algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
  let Q := φ.mapMatrix (mixedEdgeMatrix K ms)
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F))).comp
      (MvPolynomial.rename_injective _ er.injective)
  have hQ (a b : n) : Q a b =
      if a ∈ X ∧ b ∈ X then θ (K a b) else G a b := by
    change algebraMap (MvPolynomial (EdgeVariables es) F) (FractionRing (MvPolynomial (EdgeVariables es) F))
      (MvPolynomial.rename er (mixedEdgeMatrix K ms a b)) = _
    rw [rename_mixedEdgeMatrix_mask_internal A K X es a b (hOff a b)]
    split <;> rfl
  let e := splitIndex_CorrectedRankObstruction X
  have hQr : Q.rank = W.rank := by
    have hRe : Q.submatrix e e = Matrix.fromBlocks ((principal K X).map θ)
        (G.submatrix (Subtype.val : ↥X → n) (Subtype.val : ↥Xᶜ → n))
        (G.submatrix (Subtype.val : ↥Xᶜ → n) (Subtype.val : ↥X → n)) W := by
      apply Matrix.ext
      rintro (i | i) (j | j)
      · change Q i.val j.val = θ (K i.val j.val)
        rw [hQ,if_pos ⟨i.property,j.property⟩]
      · change Q i.val j.val = G i.val j.val
        rw [hQ,if_neg (fun h => Finset.mem_compl.mp j.property h.2)]
      · change Q i.val j.val = G i.val j.val
        rw [hQ,if_neg (fun h => Finset.mem_compl.mp i.property h.1)]
      · change Q i.val j.val = G i.val j.val
        rw [hQ,if_neg (fun h => Finset.mem_compl.mp i.property h.1)]
    exact (Matrix.rank_submatrix Q e e).symm.trans (congrArg Matrix.rank hRe |>.trans hr)
  obtain ⟨s,_,hcard,hdet⟩ := exists_full_rank_principal_superset W
    (fun a b => mixed_fraction_matrix_skew A hsA es a.val b.val) ∅
    (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
  let f : ↥Xᶜ ↪ n := ⟨Subtype.val,Subtype.val_injective⟩
  let Y := s.map f
  have hY : Y ⊆ Xᶜ := by
    intro a ha
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp ha
    exact w.property
  let eY : ↥s ≃ ↥Y := Finset.equivMap f s
  have hYdet : (principal G Y).det ≠ 0 := by
    have heq : (principal G Y).submatrix eY eY = principal W s := by
      apply Matrix.ext
      intro i j
      rfl
    rwa [← heq, Matrix.det_submatrix_equiv_self] at hdet
  have hYcard : Y.card = W.rank := (Finset.card_map f).trans hcard
  have hdeletion := (mixed_fraction_det_iff_edgeDeletion A hdA hsA es Y).mp hYdet
  obtain ⟨M,hM,hdB⟩ := (edgeDeletion_iff_exists_markedMatching A es Y).mp hdeletion
  let U := M.biUnion markedEndpoints
  let B := Y \ U
  let Y₂ := insert x (insert y Y)
  have hU : U ⊆ Y := by
    intro a ha
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    exact (hM.1 p hp).2.2 ha
  have hxY : x ∉ Y := fun h => Finset.mem_compl.mp (hY h) hx
  have hyY : y ∉ Y := fun h => Finset.mem_compl.mp (hY h) hy
  refine ⟨B,(Finset.sdiff_subset).trans hY,hdB,?_⟩
  by_contra hbad
  have hm : IsMarkedMatching ms Y₂ M := by
    refine ⟨?_,hM.2⟩
    intro p hp
    obtain ⟨hpes,hpne,hpsub⟩ := hM.1 p hp
    have hpout : p.1 ∉ X :=
      Finset.mem_compl.mp (hY (hpsub (Finset.mem_insert_self _ _)))
    have he : adj p = p := if_neg (fun h => hpout h.1)
    exact ⟨List.mem_map.mpr ⟨p,hpes,he⟩,hpne,
      hpsub.trans (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
  have hxU : x ∉ U := fun h => hxY (hU h)
  have hyU : y ∉ U := fun h => hyY (hU h)
  have heq : Y₂ \ U = insert x (insert y B) := by
    ext a
    by_cases hax : a = x
    · subst a
      simp [Y₂,hxU]
    by_cases hay : a = y
    · subst a
      simp [Y₂,hyU]
    simp [Y₂,B,hax,hay]
  have hD : EdgeDeletion K ms Y₂ :=
    (edgeDeletion_iff_exists_markedMatching K ms Y₂).mpr ⟨M,hm,heq.symm ▸ hbad⟩
  have hdet₂ := (mixed_edge_det_nonzero_iff K hdK hsK ms Y₂).mpr hD
  have hqdet : (principal Q Y₂).det ≠ 0 := by
    change (φ.mapMatrix (principal (mixedEdgeMatrix K ms) Y₂)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun z => hdet₂ (hφ (z.trans (map_zero φ).symm))
  have hq := Matrix.rank_submatrix_le Q (Subtype.val : ↥Y₂ → n) (Subtype.val : ↥Y₂ → n)
  change (principal Q Y₂).rank ≤ Q.rank at hq
  rw [Matrix.rank_of_det_ne_zero hqdet,Fintype.card_coe,hQr,← hYcard] at hq
  rw [show Y₂.card = Y.card + 2 by
    rw [show Y₂ = insert x (insert y Y) from rfl,
      Finset.card_insert_of_notMem (by simp [hxy,hxY]),Finset.card_insert_of_notMem hyY]] at hq
  omega
end MatchingRank
end
section
open Matrix
namespace MatchingRank
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
private theorem rank_updateRow_bound {j : Type*} [Fintype j] [DecidableEq j]
    (A : Matrix j j F) (i : j) (u : j → F) : (A.updateRow i u).rank ≤ A.rank + 1 := by
  let U := Submodule.span F (Set.range A.row)
  let V := Submodule.span F {u}
  have hs : Submodule.span F (Set.range (A.updateRow i u).row) ≤ U ⊔ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    by_cases h : a = i
    · subst a
      have he : (A.updateRow i u).row i = u := by ext b; simp [Matrix.row, updateRow_apply]
      rw [he]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))
    · have he : (A.updateRow i u).row a = A.row a := by
        ext b
        simp [Matrix.row, updateRow_apply, h]
      rw [he]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨a,rfl⟩)
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row A]
  have hV : Module.finrank F V ≤ 1 := by
    simpa [V] using (finrank_span_le_card ({u} : Set (j → F)))
  exact (Submodule.finrank_mono hs).trans
    ((Submodule.finrank_add_le_finrank_add_finrank U V).trans (Nat.add_le_add_left hV _))
private def plusRow : Fin 2 ⊕ ι → F := fun j => if j = Sum.inl 1 then 1 else 0
private def minusRow : Fin 2 ⊕ ι → F := fun j => if j = Sum.inl 0 then -1 else 0
/-- Adding a skew edge between the first two coordinates of a square matrix
with rank deficit at least two has purely quadratic determinant. -/
theorem det_edge_of_rank_defect_two (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) F)
    (hr : A.rank + 1 < Fintype.card (Fin 2 ⊕ ι)) (t : F) :
    (Matrix.fromBlocks (A.toBlocks₁₁ + t • !![0,1;-1,0])
      A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂).det = t^2 * A.toBlocks₂₂.det := by
  let u : Fin 2 ⊕ ι → F := plusRow
  let v : Fin 2 ⊕ ι → F := minusRow
  have hne : (Sum.inl (0 : Fin 2) : Fin 2 ⊕ ι) ≠ Sum.inl 1 := by simp
  have h0 : A.det = 0 := by
    by_contra hz
    have hh := Matrix.rank_of_det_ne_zero hz
    omega
  have hu : (A.updateRow (Sum.inl 0) u).det = 0 := by
    by_contra hz
    have hh := rank_updateRow_bound A (Sum.inl 0) u
    rw [Matrix.rank_of_det_ne_zero hz] at hh
    omega
  have hv : (A.updateRow (Sum.inl 1) v).det = 0 := by
    by_contra hz
    have hh := rank_updateRow_bound A (Sum.inl 1) v
    rw [Matrix.rank_of_det_ne_zero hz] at hh
    omega
  have hquad :
      ((A.updateRow (Sum.inl 0) u).updateRow (Sum.inl 1) v).det = A.toBlocks₂₂.det := by
    have hm :
        (A.updateRow (Sum.inl 0) u).updateRow (Sum.inl 1) v =
        Matrix.fromBlocks !![0,1;-1,0] 0 A.toBlocks₂₁ A.toBlocks₂₂ := by
      ext i j
      rcases i with i | i
      · rcases j with j | j
        · fin_cases i <;> fin_cases j <;> simp [Matrix.updateRow_apply,u,v,plusRow,minusRow]
        · fin_cases i <;> simp [Matrix.updateRow_apply,u,v,plusRow,minusRow]
      · rcases j with j | j <;> simp [Matrix.updateRow_apply,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂]
    rw [hm,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fin_two_of]
    simp
  have he :
      twoRowPencil A (Sum.inl 0) (Sum.inl 1) u v t =
      Matrix.fromBlocks (A.toBlocks₁₁ + t • !![0,1;-1,0])
        A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ := by
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · fin_cases i <;> fin_cases j <;>
          simp [twoRowPencil,Matrix.updateRow_apply,Matrix.toBlocks₁₁,u,v,plusRow,minusRow,vecHead,vecTail]
      · fin_cases i <;> simp [twoRowPencil,Matrix.updateRow_apply,Matrix.toBlocks₁₂,u,v,plusRow,minusRow]
    · rcases j with j | j <;>
        simp [twoRowPencil,Matrix.updateRow_apply,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂]
  rw [← he,det_twoRowPencil A hne,h0,hu,hv,hquad]
  simp
end MatchingRank
end
section
/-!
# Ranks of alternating bipartite blocks
A bipartite alternating block has twice the rank of the rectangular
off-diagonal matrix. In particular a nonsingular such block has equally
many vertices on each side and a full-rank off-diagonal matrix.
-/
open Matrix Module
namespace MatchingRank
variable {F : Type*} [Field F] {a b c d : Type*}
  [Fintype a] [Fintype b] [Fintype c] [Fintype d]
omit [Fintype a] [Fintype c] in
/-- A rectangular block diagonal has the sum of the two ranks. -/
theorem rank_fromBlocks_rect_diagonal (A : Matrix a b F) (B : Matrix c d F) :
    (Matrix.fromBlocks A (0 : Matrix a d F) (0 : Matrix c b F) B).rank = A.rank + B.rank := by
  let G := Matrix.fromBlocks A (0 : Matrix a d F) (0 : Matrix c b F) B
  have happ (v : b ⊕ d → F) :
      G.mulVecLin v = Sum.elim (A.mulVecLin (v ∘ Sum.inl)) (B.mulVecLin (v ∘ Sum.inr)) := by
    change (Matrix.fromBlocks A (0 : Matrix a d F) (0 : Matrix c b F) B) *ᵥ v = _
    rw [Matrix.fromBlocks_mulVec]
    simp
  let e : LinearMap.ker G.mulVecLin ≃ₗ[F]
      (LinearMap.ker A.mulVecLin) × (LinearMap.ker B.mulVecLin) :=
    { toFun := fun v =>
        (⟨v.val ∘ Sum.inl, by
          have hv : G.mulVecLin v.val = 0 := v.property
          rw [happ] at hv
          exact funext fun i => congrFun hv (Sum.inl i)⟩,
        ⟨v.val ∘ Sum.inr, by
          have hv : G.mulVecLin v.val = 0 := v.property
          rw [happ] at hv
          exact funext fun i => congrFun hv (Sum.inr i)⟩)
      invFun := fun p => ⟨Sum.elim p.1.val p.2.val, by
        rw [LinearMap.mem_ker, happ]
        have h₁ : A.mulVecLin p.1.val = 0 := p.1.property
        have h₂ : B.mulVecLin p.2.val = 0 := p.2.property
        change Sum.elim (A.mulVecLin p.1.val) (B.mulVecLin p.2.val) = 0
        rw [h₁,h₂]
        funext i
        cases i <;> rfl⟩
      left_inv := fun v => Subtype.ext (funext (fun i => by cases i <;> rfl))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := e.finrank_eq
  rw [Module.finrank_prod] at he
  have ha := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hb := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hG := LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  change A.rank + finrank F (LinearMap.ker A.mulVecLin) = finrank F (b → F) at ha
  change B.rank + finrank F (LinearMap.ker B.mulVecLin) = finrank F (d → F) at hb
  change G.rank + finrank F (LinearMap.ker G.mulVecLin) = finrank F (b ⊕ d → F) at hG
  rw [Module.finrank_pi] at ha hb
  rw [Module.finrank_pi, Fintype.card_sum] at hG
  change G.rank = A.rank + B.rank
  omega
/-- The alternating matrix of a rectangular bipartite block has twice its rank. -/
theorem rank_bipartite_alternating (A : Matrix a b F) :
    (Matrix.fromBlocks (0 : Matrix a a F) A (-Aᵀ) (0 : Matrix b b F)).rank =
      2*A.rank := by
  let B := Matrix.fromBlocks (0 : Matrix a a F) A (-Aᵀ) (0 : Matrix b b F)
  let e : b ⊕ a ≃ a ⊕ b := Equiv.sumComm _ _
  have h := Matrix.rank_submatrix B (Equiv.refl (a ⊕ b)) e
  have hb : B.submatrix (Equiv.refl (a ⊕ b)) e =
      Matrix.fromBlocks A (0 : Matrix a a F) (0 : Matrix b b F) (-Aᵀ) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  rw [hb, rank_fromBlocks_rect_diagonal] at h
  have hneg : -Aᵀ = (-1 : F) • Aᵀ := by ext i j; simp [Matrix.smul_apply]
  rw [hneg, Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0))),
    Matrix.rank_transpose] at h
  change B.rank = 2*A.rank
  omega
end MatchingRank
end
section
open Matrix
namespace MatchingRank
variable {F : Type*} [Field F]
private theorem bipartite_rank_bound_by_color {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α F) (c : α → Bool) (s : Bool)
    (hzero : ∀ i j, c i = c j → A i j = 0)
    (hskew : ∀ i j, A i j = -A j i) :
    A.rank ≤ 2*Fintype.card {i // c i = s} ∧
      A.rank ≤ 2*Fintype.card {i // c i ≠ s} ∧
      Fintype.card {i // c i = s} + Fintype.card {i // c i ≠ s} = Fintype.card α := by
  let e : ({i // c i = s} ⊕ {i // c i ≠ s}) ≃ α := Equiv.sumCompl (fun i => c i = s)
  let B : Matrix {i // c i = s} {i // c i ≠ s} F := Matrix.of fun i j => A i.val j.val
  have heq {i j : α} (hi : c i ≠ s) (hj : c j ≠ s) : c i = c j := by
    exact (Bool.eq_not_of_ne hi).trans (Bool.eq_not_of_ne hj).symm
  have hB : A.submatrix e e = Matrix.fromBlocks 0 B (-Bᵀ) 0 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · exact hzero i.val j.val (i.property.trans j.property.symm)
    · rfl
    · exact hskew i.val j.val
    · exact hzero i.val j.val (heq i.property j.property)
  have hR := Matrix.rank_submatrix A e e
  rw [hB,rank_bipartite_alternating] at hR
  refine ⟨?_,?_,?_⟩
  · rw [← hR]
    exact Nat.mul_le_mul_left _ (Matrix.rank_le_card_height B)
  · rw [← hR]
    exact Nat.mul_le_mul_left _ (Matrix.rank_le_card_width B)
  · simpa only [Fintype.card_sum] using Fintype.card_congr e
/-- Adjacent alternating augmentation of a nonsingular bipartite block by two
indices of the same color is nonsingular once a nonzero edge joins those indices. -/
theorem det_ne_zero_of_added_same_side_edge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) F) (c : Fin 2 ⊕ ι → Bool)
    (hcolor : c (Sum.inl 0) = c (Sum.inl 1))
    (hzero : ∀ i j, c i = c j → A i j = 0)
    (hskew : ∀ i j, A i j = -A j i) (hbottom : A.toBlocks₂₂.det ≠ 0)
    (t : F) (ht : t ≠ 0) :
    (Matrix.fromBlocks (A.toBlocks₁₁ + t • !![0,1;-1,0])
      A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂).det ≠ 0 := by
  let s := c (Sum.inl 0)
  let d : ι → Bool := fun i => c (Sum.inr i)
  have htop (i : Fin 2) : c (Sum.inl i) = s := by
    fin_cases i
    · rfl
    · exact hcolor.symm
  have hbottomZero (i j : ι) (h : d i = d j) : A.toBlocks₂₂ i j = 0 :=
    hzero (Sum.inr i) (Sum.inr j) h
  have hbottomSkew (i j : ι) : A.toBlocks₂₂ i j = -A.toBlocks₂₂ j i :=
    hskew (Sum.inr i) (Sum.inr j)
  obtain ⟨hl,hr,hcard⟩ := bipartite_rank_bound_by_color _ d s hbottomZero hbottomSkew
  rw [Matrix.rank_of_det_ne_zero hbottom] at hl hr
  have hb : 2*Fintype.card {i // d i ≠ s} = Fintype.card ι := by omega
  let e : {i : Fin 2 ⊕ ι // c i ≠ s} ≃ {i : ι // d i ≠ s} := {
    toFun := fun ⟨i,hi⟩ => match i with
      | .inl i => False.elim (hi (htop i))
      | .inr i => ⟨i,hi⟩
    invFun i := ⟨Sum.inr i.val,i.property⟩
    left_inv := by
      rintro ⟨i,hi⟩
      rcases i with i | i
      · exact (hi (htop i)).elim
      · rfl
    right_inv := by
      intro i
      rfl
  }
  have he := Fintype.card_congr e
  have hfull := (bipartite_rank_bound_by_color A c s hzero hskew).2.1
  rw [he,hb] at hfull
  have hdef : A.rank + 1 < Fintype.card (Fin 2 ⊕ ι) := by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  rw [det_edge_of_rank_defect_two A hdef t]
  exact mul_ne_zero (pow_ne_zero _ ht) hbottom
end MatchingRank
end
section
/-!
# A rank-preserving correction preserves the bipartition
If the constant part of a mixed graph has no entries within either side
of a bipartition, neither does a constant rank-preserving correction.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
/-- A rank-preserving change to a constant block of a mixed graph cannot
introduce an entry within one side of an original bipartition. -/
theorem corrected_rank_preserves_bipartition
    (A K : Matrix n n F)
    (hdA : ∀ a, A a a = 0) (hsA : ∀ a b, A a b = -A b a)
    (hdK : ∀ a, K a a = 0) (hsK : ∀ a b, K a b = -K b a)
    (es : List (n × n)) (X : Finset n)
    (hOff : ∀ a b, ¬(a ∈ X ∧ b ∈ X) → K a b = A a b)
    (hr :
      let G := mixedFractionMatrix A es
      let θ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
        (algebraMap (MvPolynomial (EdgeVariables es) F)
          (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
      (Matrix.fromBlocks ((principal K X).map θ)
        (G.submatrix (Subtype.val : ↥X → n) (Subtype.val : ↥Xᶜ → n))
        (G.submatrix (Subtype.val : ↥Xᶜ → n) (Subtype.val : ↥X → n))
        (principal G Xᶜ)).rank = (principal G Xᶜ).rank)
    (c : n → Bool) (hc : ∀ a b, c a = c b → A a b = 0) :
    ∀ x y, c x = c y → K x y = 0 := by
  classical
  intro x y hxy
  by_cases heq : x = y
  · subst y
    exact hdK x
  by_cases hin : x ∈ X ∧ y ∈ X
  · by_contra ht
    obtain ⟨B,hB,hdB,hsing⟩ := exists_constant_principal_obstruction_of_corrected_rank
      A K hdA hsA hdK hsK es X hOff hr x y hin.1 hin.2 heq
    let Y := insert x (insert y B)
    have hxB : x ∉ B := fun hx => Finset.mem_compl.mp (hB hx) hin.1
    have hyB : y ∉ B := fun hy => Finset.mem_compl.mp (hB hy) hin.2
    have hxY : x ∈ Y := Finset.mem_insert_self _ _
    have hyY : y ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hrem : (Y.erase x).erase y = B := by
      simp [Y,heq,hxB,hyB]
    let re : ↥B ≃ ↥((Y.erase x).erase y) :=
      Equiv.subtypeEquivRight (fun _ => by rw [hrem])
    let e : (Fin 2 ⊕ ↥B) ≃ ↥Y :=
      (Equiv.sumCongr (Equiv.refl _) re).trans (endpointEquiv Y x y hxY hyY heq)
    have he₀ : (e (Sum.inl 0)).val = x := endpointEquiv_zero Y x y hxY hyY heq
    have he₁ : (e (Sum.inl 1)).val = y := endpointEquiv_one Y x y hxY hyY heq
    have heB (i : ↥B) : (e (Sum.inr i)).val = i.val :=
      endpointEquiv_inr Y x y hxY hyY heq (re i)
    have hb (i : ↥B) : (e (Sum.inr i)).val ∉ X := by
      rw [heB]
      exact Finset.mem_compl.mp (hB i.property)
    let H := (principal A Y).submatrix e e
    let d : Fin 2 ⊕ ↥B → Bool := fun u => c (e u).val
    have hd : d (Sum.inl 0) = d (Sum.inl 1) := by
      change c (e (Sum.inl 0)).val = c (e (Sum.inl 1)).val
      rwa [he₀,he₁]
    have hbottom : H.toBlocks₂₂ = principal A B := by
      ext i j
      change A (e (Sum.inr i)).val (e (Sum.inr j)).val = A i.val j.val
      rw [heB,heB]
    have hdet : H.toBlocks₂₂.det ≠ 0 := by rwa [hbottom]
    have htop : H.toBlocks₁₁ = 0 := by
      ext i j
      apply hc
      fin_cases i <;> fin_cases j
      · rfl
      · exact hd
      · exact hd.symm
      · rfl
    have hnew : (principal K Y).submatrix e e =
        Matrix.fromBlocks (H.toBlocks₁₁ + K x y • !![0,1;-1,0])
          H.toBlocks₁₂ H.toBlocks₂₁ H.toBlocks₂₂ := by
      apply Matrix.ext
      rintro (i | i) (j | j)
      · rw [Matrix.fromBlocks_apply₁₁,htop,zero_add]
        fin_cases i <;> fin_cases j
        · change K (e (Sum.inl 0)).val (e (Sum.inl 0)).val = K x y * 0
          rw [he₀,hdK x,mul_zero]
        · change K (e (Sum.inl 0)).val (e (Sum.inl 1)).val = K x y * 1
          rw [he₀,he₁,mul_one]
        · change K (e (Sum.inl 1)).val (e (Sum.inl 0)).val = K x y * (-1)
          rw [he₀,he₁,mul_neg,mul_one]
          exact hsK y x
        · change K (e (Sum.inl 1)).val (e (Sum.inl 1)).val = K x y * 0
          rw [he₁,hdK y,mul_zero]
      · exact hOff _ _ (fun h => hb j h.2)
      · exact hOff _ _ (fun h => hb i h.1)
      · exact hOff _ _ (fun h => hb i h.1)
    have hfull := det_ne_zero_of_added_same_side_edge H d hd
      (fun i j h => hc _ _ h) (fun i j => hsA _ _) hdet (K x y) ht
    rw [← hnew,Matrix.det_submatrix_equiv_self] at hfull
    exact hfull hsing
  · rw [hOff x y hin]
    exact hc x y hxy
end MatchingRank
end
section
/-!
# Bipartite rank split of a singular mixed graph
The odd series block of a rank-preserving saturation admits a correction
that keeps the original constant bipartition. No original or added mark
crosses between the class and its exterior.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
omit [Fintype n] in
/-- Change exactly the entries on a chosen principal block. -/
def replacePrincipalBlock (A : Matrix n n F) (X : Finset n) (D : Matrix ↥X ↥X F) :
    Matrix n n F :=
  Matrix.of fun i j => if hi : i ∈ X then if hj : j ∈ X
    then D ⟨i,hi⟩ ⟨j,hj⟩ else A i j else A i j
end MatchingRank
end
section
/-!
# A constant leaf forces a series partner in a saturated mixed graph
Adjoining a nonzero constant edge incident to a leaf preserves nonsingularity
after adjoining its two endpoints. The surviving exterior marked matching
therefore witnesses a two-unit principal rank drop.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {F : Type*} [Field F]
private theorem paired_det_of_leaf
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) F)
    (hd : ∀ u, A u u = 0) (hs : ∀ u v, A u v = -A v u)
    (hrow : ∀ j : ι, A (Sum.inl 1) (Sum.inr j) = 0)
    (hbot : A.toBlocks₂₂.det ≠ 0) (hxy : A (Sum.inl 0) (Sum.inl 1) ≠ 0) :
    A.det ≠ 0 := by
  let B := Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) F)
    A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂
  have hdB (i : Fin 2 ⊕ ι) : B i i = 0 := by
    rcases i with (i | i)
    · rfl
    · exact hd (Sum.inr i)
  have hsB (i j : Fin 2 ⊕ ι) : B i j = -B j i := by
    rcases i with (i | i) <;> rcases j with (j | j)
    · change (0 : F) = -0
      simp
    · exact hs _ _
    · exact hs _ _
    · exact hs _ _
  have hzero (j : Fin 2 ⊕ ι) : B (Sum.inl 1) j = 0 := by
    rcases j with (j | j)
    · rfl
    · exact hrow j
  have hds : B.det = 0 := Matrix.det_eq_zero_of_row_eq_zero (Sum.inl 1) hzero
  have hlu : B.rank < Fintype.card (Fin 2 ⊕ ι) :=
    lt_of_le_of_ne (Matrix.rank_le_card_width B)
      (fun he => det_ne_zero_of_rank_card B he hds)
  have heB := even_rank_of_alternating B hdB hsB
  have heC := even_rank_of_alternating A.toBlocks₂₂
    (fun i => hd (Sum.inr i)) (fun i j => hs (Sum.inr i) (Sum.inr j))
  rw [Matrix.rank_of_det_ne_zero hbot] at heC
  have hdef : B.rank + 1 < Fintype.card (Fin 2 ⊕ ι) := by
    obtain ⟨a,ha⟩ := heB
    obtain ⟨b,hb⟩ := heC
    rw [Fintype.card_sum,Fintype.card_fin] at hlu ⊢
    omega
  let t := A (Sum.inl 0) (Sum.inl 1)
  have he := det_edge_of_rank_defect_two B hdef t
  have hA₁₁ : A.toBlocks₁₁ = t • (!![0,1;-1,0] : Matrix (Fin 2) (Fin 2) F) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · change A (Sum.inl 0) (Sum.inl 0) = t * 0
      rw [hd,mul_zero]
    · change A (Sum.inl 0) (Sum.inl 1) = t * 1
      rw [mul_one]
    · change A (Sum.inl 1) (Sum.inl 0) = t * (-1)
      rw [mul_neg,mul_one]
      exact hs _ _
    · change A (Sum.inl 1) (Sum.inl 1) = t * 0
      rw [hd,mul_zero]
  change (Matrix.fromBlocks (0 + t • !![0,1;-1,0])
    A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂).det = t^2*A.toBlocks₂₂.det at he
  rw [zero_add,← hA₁₁,Matrix.fromBlocks_toBlocks] at he
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ hxy) hbot
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] in
/-- A nonsingular principal block extends across a disjoint nonzero
constant leaf and its neighbor. -/
theorem principal_det_ne_zero_insert_constant_leaf
    (A : Matrix n n F)
    (hd : ∀ u, A u u = 0) (hs : ∀ u v, A u v = -A v u)
    (x y : n) (hxy : x ≠ y)
    (hrow : ∀ z : n, z ≠ x → A y z = 0) (hedge : A x y ≠ 0)
    (B : Finset n) (hxB : x ∉ B) (hyB : y ∉ B)
    (hB : (principal A B).det ≠ 0) :
    (principal A (insert x (insert y B))).det ≠ 0 := by
  classical
  let Y := insert x (insert y B)
  have hxY : x ∈ Y := Finset.mem_insert_self _ _
  have hyY : y ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hrem : (Y.erase x).erase y = B := by simp [Y,hxy,hxB,hyB]
  let re : ↥B ≃ ↥((Y.erase x).erase y) :=
    Equiv.subtypeEquivRight (fun _ => by rw [hrem])
  let e : (Fin 2 ⊕ ↥B) ≃ ↥Y :=
    (Equiv.sumCongr (Equiv.refl _) re).trans (endpointEquiv Y x y hxY hyY hxy)
  have he₀ : (e (Sum.inl 0)).val = x := endpointEquiv_zero Y x y hxY hyY hxy
  have he₁ : (e (Sum.inl 1)).val = y := endpointEquiv_one Y x y hxY hyY hxy
  have heB (i : ↥B) : (e (Sum.inr i)).val = i.val :=
    endpointEquiv_inr Y x y hxY hyY hxy (re i)
  let H := (principal A Y).submatrix e e
  have hbottom : H.toBlocks₂₂ = principal A B := by
    ext i j
    change A (e (Sum.inr i)).val (e (Sum.inr j)).val = A i.val j.val
    rw [heB,heB]
  have hrow' (i : ↥B) : H (Sum.inl 1) (Sum.inr i) = 0 := by
    change A (e (Sum.inl 1)).val (e (Sum.inr i)).val = 0
    rw [he₁,heB]
    exact hrow i.val (fun h => hxB (h ▸ i.property))
  have ht : H (Sum.inl 0) (Sum.inl 1) ≠ 0 := by
    change A (e (Sum.inl 0)).val (e (Sum.inl 1)).val ≠ 0
    rwa [he₀,he₁]
  have hdet := paired_det_of_leaf H (fun i => hd _) (fun i j => hs _ _) hrow'
    (by rwa [hbottom]) ht
  change ((principal A Y).submatrix e e).det ≠ 0 at hdet
  rwa [Matrix.det_submatrix_equiv_self] at hdet
/-- In any marked alternating graph, deleting a nonzero constant leaf edge's
two endpoints lowers the principal rank by at least two. -/
theorem principal_rank_drop_of_constant_leaf
    (A : Matrix n n F)
    (hd : ∀ u, A u u = 0) (hs : ∀ u v, A u v = -A v u)
    (es : List (n × n)) (x y : n) (hxy : x ≠ y)
    (hrow : ∀ z : n, z ≠ x → A y z = 0) (hedge : A x y ≠ 0) :
    (principal (mixedFractionMatrix A es) ({x,y} : Finset n)ᶜ).rank + 2 ≤
      (mixedFractionMatrix A es).rank := by
  classical
  let G := mixedFractionMatrix A es
  let X := ({x,y} : Finset n)ᶜ
  let W := principal G X
  obtain ⟨s,_,hcard,hdet⟩ := exists_full_rank_principal_superset W
    (fun a b => mixed_fraction_matrix_skew A hs es a.val b.val) ∅
    (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
  let f : ↥X ↪ n := ⟨Subtype.val,Subtype.val_injective⟩
  let Y := s.map f
  have hY : Y ⊆ X := by
    intro a ha
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp ha
    exact w.property
  let e : ↥s ≃ ↥Y := Finset.equivMap f s
  have hYdet : (principal G Y).det ≠ 0 := by
    have he : (principal G Y).submatrix e e = principal W s := by
      apply Matrix.ext
      intro i j
      rfl
    rwa [← he,Matrix.det_submatrix_equiv_self] at hdet
  have hxY : x ∉ Y := fun ha => Finset.mem_compl.mp (hY ha) (by simp)
  have hyY : y ∉ Y := fun ha => Finset.mem_compl.mp (hY ha) (by simp)
  obtain ⟨M,hM,hdB⟩ := (edgeDeletion_iff_exists_markedMatching A es Y).mp
    ((mixed_fraction_det_iff_edgeDeletion A hd hs es Y).mp hYdet)
  let U := M.biUnion markedEndpoints
  let B := Y \ U
  let Y₂ := insert x (insert y Y)
  have hU : U ⊆ Y := by
    intro a ha
    obtain ⟨p,hp,ha⟩ := Finset.mem_biUnion.mp ha
    exact (hM.1 p hp).2.2 ha
  have hxU : x ∉ U := fun h => hxY (hU h)
  have hyU : y ∉ U := fun h => hyY (hU h)
  have heq : Y₂ \ U = insert x (insert y B) := by
    ext a
    by_cases hax : a = x
    · subst a
      simp [Y₂,hxU]
    by_cases hay : a = y
    · subst a
      simp [Y₂,hyU]
    simp [Y₂,B,hax,hay]
  have hm : IsMarkedMatching es Y₂ M := by
    constructor
    · intro p hp
      obtain ⟨hpes,hpne,hpsub⟩ := hM.1 p hp
      exact ⟨hpes,hpne,hpsub.trans
        (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))⟩
    · exact hM.2
  have hB := principal_det_ne_zero_insert_constant_leaf A hd hs x y hxy hrow hedge
    B (fun h => hxY (Finset.mem_sdiff.mp h).1) (fun h => hyY (Finset.mem_sdiff.mp h).1) hdB
  have hD := (edgeDeletion_iff_exists_markedMatching A es Y₂).mpr
    ⟨M,hm,heq.symm ▸ hB⟩
  have hdY₂ := (mixed_fraction_det_iff_edgeDeletion A hd hs es Y₂).mpr hD
  have hr := Matrix.rank_submatrix_le G (Subtype.val : ↥Y₂ → n) (Subtype.val : ↥Y₂ → n)
  change (principal G Y₂).rank ≤ G.rank at hr
  rw [Matrix.rank_of_det_ne_zero hdY₂,Fintype.card_coe,
    show Y₂.card = W.rank + 2 by
      rw [show Y₂ = insert x (insert y Y) from rfl,
        Finset.card_insert_of_notMem (by simp [hxy,hxY]),Finset.card_insert_of_notMem hyY,
        show Y.card = W.rank from (Finset.card_map f).trans hcard]] at hr
  exact hr
end MatchingRank
end
section
/-!
# Non-singleton series classes under a mark-or-leaf cover
For example, a paired representation in full-row-rank identity-column
normal form is covered by its original pair marks and its identity leaves.
Every series class in a saturation then contains at least two vertices.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
/-- An original marked pair, or a nonzero constant leaf and its neighbor,
supplies a second member of a saturated series class. -/
theorem series_class_card_ge_two_of_mark_or_leaf_cover
    (A : Matrix n n F) (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    (E S : Finset (n × n)) (hsub : E ⊆ S)
    (hn : ∀ a, kernelCoordinate (mixedFractionMatrix A S.toList) a ≠ 0)
    (hmark : ∀ a b : n, a ≠ b →
      ((a,b) ∈ S ↔
        Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) a =
        Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) b))
    (hcover : ∀ a : n, ∃ b : n, a ≠ b ∧
      ((a,b) ∈ E ∨ (b,a) ∈ E ∨ (A a b ≠ 0 ∧ ∀ z : n, z ≠ a → A b z = 0)))
    (x : n) (X : Finset n)
    (hX : ∀ a, a ∈ X ↔ Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) a =
      Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) x) :
    2 ≤ X.card := by
  obtain ⟨b,hxb,hb⟩ := hcover x
  let G := mixedFractionMatrix A S.toList
  have hG0 (a : n) : G a a = 0 := by
    change algebraMap _ _ (mixedEdgeMatrix A S.toList a a) = 0
    rw [mixedEdgeMatrix_diag A hd S.toList a,map_zero]
  have hbx : Quotient.mk (kernelSeriesSetoid G) b = Quotient.mk (kernelSeriesSetoid G) x := by
    rcases hb with h | h | ⟨h,hrow⟩
    · exact ((hmark x b hxb).mp (hsub h)).symm
    · exact (hmark b x hxb.symm).mp (hsub h)
    · have hr := principal_rank_drop_of_constant_leaf A hd hs S.toList x b hxb hrow h
      obtain ⟨c,hc⟩ := (kernel_coordinates_proportional_iff_principal_drop G hG0
        (mixed_fraction_matrix_skew A hs S.toList) hxb (hn x)).mpr hr
      have hc₀ : c ≠ 0 := by
        intro hz
        rw [hz,zero_smul] at hc
        exact hn b hc
      exact (Quotient.sound (s := kernelSeriesSetoid G) ⟨c,hc₀,hc⟩).symm
  have hpair : ({x,b} : Finset n) ⊆ X := by
    intro a ha
    rcases Finset.mem_insert.mp ha with (hx | hb)
    · rw [hx]
      exact (hX x).mpr rfl
    · rw [Finset.mem_singleton.mp hb]
      exact (hX b).mpr hbx
  simpa only [Finset.card_pair hxb] using Finset.card_le_card hpair
end MatchingRank
end
section
/-!
# A nontrivial odd class with exterior rank equality
A singular, no-coloop mixed graph covered by initial marks and constant
leaves has an odd saturated series class of cardinality at least three.
-/ 
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
/-- A mark-or-leaf cover rules out the singleton case of the odd-block
 theorem. -/
theorem exists_nontrivial_odd_series_class_of_mark_or_leaf_cover
    (A : Matrix n n F) (hd : ∀ a, A a a = 0) (hs : ∀ a b, A a b = -A b a)
    (E : Finset (n × n))
    (havoid : ∀ a, kernelCoordinate (mixedFractionMatrix A E.toList) a ≠ 0)
    (hsing : (mixedFractionMatrix A E.toList).rank < Fintype.card n)
    (hcover : ∀ a : n, ∃ b : n, a ≠ b ∧
      ((a,b) ∈ E ∨ (b,a) ∈ E ∨ (A a b ≠ 0 ∧ ∀ z : n, z ≠ a → A b z = 0))) :
    ∃ (S : Finset (n × n)) (x : n) (X : Finset n),
      E ⊆ S ∧
      (mixedFractionMatrix A S.toList).rank = (mixedFractionMatrix A E.toList).rank ∧
      (∀ a, kernelCoordinate (mixedFractionMatrix A S.toList) a ≠ 0) ∧
      (∀ a b : n, a ≠ b →
        ((a,b) ∈ S ↔
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) a =
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) b)) ∧
      (∀ a, a ∈ X ↔ Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) a =
        Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix A S.toList)) x) ∧
      Odd X.card ∧ 3 ≤ X.card ∧
      ((mixedFractionMatrix A S.toList).submatrix id (Subtype.val : ↥Xᶜ → n)).rank =
        (principal (mixedFractionMatrix A S.toList) Xᶜ).rank := by
  have hprincipal (a : n) :
      ∃ s : Finset n, a ∉ s ∧
        s.card = (mixedFractionMatrix A E.toList).rank ∧
        (principal (mixedFractionMatrix A E.toList) s).det ≠ 0 :=
    exists_avoiding_principal_of_kernelCoordinate_ne_zero (mixedFractionMatrix A E.toList)
      (mixed_fraction_matrix_skew A hs E.toList) a (havoid a)
  obtain ⟨S,x,hsub,hr,hn,hmark,X,hX,hodd,hborder⟩ :=
    exists_odd_complete_series_mark_extension A hd hs E hprincipal hsing
  have hlarge := series_class_card_ge_two_of_mark_or_leaf_cover A hd hs
    E S hsub hn hmark hcover x X hX
  refine ⟨S,x,X,hsub,hr,hn,hmark,hX,hodd,?_,hborder⟩
  obtain ⟨k,hk⟩ := hodd
  omega
end MatchingRank
end
section
/-!
# Bipartite paired representation for linear matroid matching
A pair label gives two column vertices, joined by its own independent marked edge.
The constant matrix couples the row vertices to the column vertices.
-/
open Finset Matrix Function
namespace MatchingRank
section SumParts
variable {r c : Type*} [Fintype r] [Fintype c] [DecidableEq r] [DecidableEq c]
def leftPart (s : Finset (r ⊕ c)) : Finset r :=
  Finset.univ.filter fun x => Sum.inl x ∈ s
def rightPart (s : Finset (r ⊕ c)) : Finset c :=
  Finset.univ.filter fun x => Sum.inr x ∈ s
omit [Fintype c] in
@[simp] theorem mem_leftPart (s : Finset (r ⊕ c)) (x : r) :
    x ∈ leftPart s ↔ Sum.inl x ∈ s := by simp [leftPart]
omit [Fintype r] in
@[simp] theorem mem_rightPart (s : Finset (r ⊕ c)) (x : c) :
    x ∈ rightPart s ↔ Sum.inr x ∈ s := by simp [rightPart]
/-- Decompose the subtype of a sum finset into its left and right parts. -/
noncomputable def sumPartIndex (s : Finset (r ⊕ c)) :
    (↥(leftPart s) ⊕ ↥(rightPart s)) ≃ ↥s :=
  Equiv.ofBijective (Sum.elim
    (fun i : ↥(leftPart s) => (⟨Sum.inl i.val, (mem_leftPart s _).mp i.property⟩ : ↥s))
    (fun j : ↥(rightPart s) => ⟨Sum.inr j.val, (mem_rightPart s _).mp j.property⟩)) <| by
    constructor
    · intro a b h
      have he := congrArg (fun w : ↥s => w.val) h
      rcases a with a | a <;> rcases b with b | b
      · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
      · exact (Sum.inl_ne_inr he).elim
      · exact (Sum.inr_ne_inl he).elim
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj he))
    · intro x
      rcases x with ⟨x,hx⟩
      rcases x with x | x
      · exact ⟨Sum.inl ⟨x,(mem_leftPart s x).mpr hx⟩,rfl⟩
      · exact ⟨Sum.inr ⟨x,(mem_rightPart s x).mpr hx⟩,rfl⟩
@[simp] theorem sumPartIndex_inl_val (s : Finset (r ⊕ c)) (x : ↥(leftPart s)) :
    (sumPartIndex s (Sum.inl x)).val = Sum.inl x.val := rfl
@[simp] theorem sumPartIndex_inr_val (s : Finset (r ⊕ c)) (x : ↥(rightPart s)) :
    (sumPartIndex s (Sum.inr x)).val = Sum.inr x.val := rfl
theorem card_sum_parts (s : Finset (r ⊕ c)) : s.card = (leftPart s).card + (rightPart s).card := by
  have h := Fintype.card_congr (sumPartIndex s)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at h
  exact h.symm
end SumParts
section PairData
variable {r l : Type*} [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l]
abbrev PairVertex (r l : Type*) := r ⊕ (l ⊕ l)
/-- The edge joining the two column occurrences of one pair label. -/
def pairEdge (r : Type*) (i : l) : PairVertex r l × PairVertex r l :=
  (Sum.inr (Sum.inl i), Sum.inr (Sum.inr i))
def pairEdgeEmbedding (r : Type*) : l ↪ (PairVertex r l × PairVertex r l) :=
  ⟨pairEdge r, fun _ _ h => Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst h))⟩
omit [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l] in
@[simp] theorem pairEdgeEmbedding_apply (i : l) :
    pairEdgeEmbedding r i = pairEdge r i := rfl
/-- All pair variables, once each and in an arbitrary fixed order. -/
noncomputable def pairEdgeList (r l : Type*) [Fintype l] [DecidableEq l] :
    List (PairVertex r l × PairVertex r l) :=
  (Finset.univ : Finset l).toList.map (pairEdge r)
omit [Fintype r] [DecidableEq r] in
theorem mem_pairEdgeList_iff (e : PairVertex r l × PairVertex r l) :
    e ∈ pairEdgeList r l ↔ ∃ i : l, pairEdge r i = e := by
  simp [pairEdgeList]
/-- The two copies of each selected label in the ambient vertex set. -/
def pairSupport (r : Type*) [DecidableEq r] (J : Finset l) : Finset (PairVertex r l) :=
  (J.map (pairEdgeEmbedding r)).biUnion markedEndpoints
omit [Fintype r] [Fintype l] in
@[simp] theorem mem_pairSupport_left (J : Finset l) (i : l) :
    Sum.inr (Sum.inl i) ∈ pairSupport r J ↔ i ∈ J := by
  simp [pairSupport, markedEndpoints, pairEdge, Finset.mem_biUnion]
omit [Fintype r] [Fintype l] in
@[simp] theorem mem_pairSupport_right (J : Finset l) (i : l) :
    Sum.inr (Sum.inr i) ∈ pairSupport r J ↔ i ∈ J := by
  simp [pairSupport, markedEndpoints, pairEdge, Finset.mem_biUnion]
omit [Fintype r] [Fintype l] in
@[simp] theorem not_mem_pairSupport_row (J : Finset l) (a : r) :
    Sum.inl a ∉ pairSupport r J := by
  simp [pairSupport, markedEndpoints, pairEdge, Finset.mem_biUnion]
omit [Fintype r] in
theorem pairSelection_is_perfect (J : Finset l) :
    IsMarkedMatching (pairEdgeList r l) (pairSupport r J) (J.map (pairEdgeEmbedding r)) ∧
      (J.map (pairEdgeEmbedding r)).biUnion markedEndpoints = pairSupport r J := by
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
    refine ⟨(mem_pairEdgeList_iff _).mpr ⟨i,rfl⟩, by simp [pairEdge], ?_⟩
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_map.mpr ⟨i,hi,rfl⟩,hx⟩
  · intro e he f hf hef
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hf
    have hne : i ≠ j := fun h => hef (congrArg (pairEdgeEmbedding r) h)
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [pairEdgeEmbedding_apply, pairEdge, markedEndpoints,
      Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with (rfl | rfl) <;> simp [hne] at hx'
/-- The constant alternating matrix for a matrix of paired columns. -/
def pairedConstant {F : Type*} [Field F] (A : Matrix r (l ⊕ l) F) :
    Matrix (PairVertex r l) (PairVertex r l) F :=
  Matrix.fromBlocks 0 A (-Aᵀ) 0
omit [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l] in
theorem pairedConstant_diag {F : Type*} [Field F] (A : Matrix r (l ⊕ l) F) (i : PairVertex r l) :
    pairedConstant A i i = 0 := by cases i <;> rfl
omit [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l] in
theorem pairedConstant_skew {F : Type*} [Field F] (A : Matrix r (l ⊕ l) F)
    (i j : PairVertex r l) : pairedConstant A i j = -pairedConstant A j i := by
  rcases i with i | i <;> rcases j with j | j <;> simp [pairedConstant]
/-- The rectangular submatrix of pair columns and rows specified by a vertex set. -/
abbrev pairedSlice {F : Type*} [Field F] (A : Matrix r (l ⊕ l) F)
    (s : Finset (PairVertex r l)) : Matrix ↥(leftPart s) ↥(rightPart s) F :=
  A.submatrix Subtype.val Subtype.val
theorem pairedConstant_principal_rank {F : Type*} [Field F] (A : Matrix r (l ⊕ l) F)
    (s : Finset (PairVertex r l)) :
    (principal (pairedConstant A) s).rank = 2*(pairedSlice A s).rank := by
  let E := sumPartIndex s
  have hR := Matrix.rank_submatrix (principal (pairedConstant A) s) E E
  have hblock : (principal (pairedConstant A) s).submatrix E E =
      Matrix.fromBlocks 0 (pairedSlice A s) (-(pairedSlice A s)ᵀ) 0 := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  rwa [hblock, rank_bipartite_alternating, eq_comm] at hR
theorem pairedConstant_principal_det_ne_zero_iff {F : Type*} [Field F] (A : Matrix r (l ⊕ l) F)
    (s : Finset (PairVertex r l)) :
    (principal (pairedConstant A) s).det ≠ 0 ↔
      (leftPart s).card = (rightPart s).card ∧ (pairedSlice A s).rank = (rightPart s).card := by
  have hr := pairedConstant_principal_rank A s
  have hc := card_sum_parts s
  constructor
  · intro h
    have hf := Matrix.rank_of_det_ne_zero h
    rw [Fintype.card_coe] at hf
    have hle₁ := Matrix.rank_le_card_height (pairedSlice A s)
    have hle₂ := Matrix.rank_le_card_width (pairedSlice A s)
    rw [Fintype.card_coe] at hle₁ hle₂
    omega
  · rintro ⟨heq,hfull⟩
    apply det_ne_zero_of_rank_card
    rw [hr,hfull,Fintype.card_coe]
    omega
end PairData
end MatchingRank
end
section
/-!
# Extracting an independent pair family from mixed rank
A rank-realizing principal block can be chosen to include all marked column
vertices. The mixed determinant criterion then extracts a family of independent
pairs whose cardinality accounts exactly for the rank beyond those vertices.
-/
open Finset Matrix
namespace MatchingRank
variable {F r l : Type*} [Field F] [Fintype r] [Fintype l]
  [DecidableEq r] [DecidableEq l]
/-- Restrict the columns to both members of each pair in J. -/
abbrev selectedPairColumns (A : Matrix r (l ⊕ l) F) (J : Finset l) :
    Matrix r (↥J ⊕ ↥J) F :=
  A.submatrix id (Sum.map Subtype.val Subtype.val)
/-- The mixed bipartite matrix over the generic field of the pair variables. -/
noncomputable def pairedMixedMatrix (A : Matrix r (l ⊕ l) F) :=
  mixedFractionMatrix (pairedConstant A) (pairEdgeList r l)
omit [Fintype r] in
private theorem mapped_det_iff (A : Matrix r (l ⊕ l) F) (s : Finset (PairVertex r l)) :
    (principal (pairedMixedMatrix A) s).det ≠ 0 ↔
      (principal (mixedEdgeMatrix (pairedConstant A) (pairEdgeList r l)) s).det ≠ 0 := by
  let j : MvPolynomial (EdgeVariables (pairEdgeList r l)) F →+*
      FractionRing (MvPolynomial (EdgeVariables (pairEdgeList r l)) F) := algebraMap _ _
  change (j.mapMatrix (principal (mixedEdgeMatrix (pairedConstant A) (pairEdgeList r l)) s)).det ≠ 0 ↔ _
  rw [← RingHom.map_det]
  exact map_ne_zero_iff j (IsFractionRing.injective (MvPolynomial (EdgeVariables (pairEdgeList r l)) F)
    (FractionRing (MvPolynomial (EdgeVariables (pairEdgeList r l)) F)))
omit [Fintype r] in
private theorem used_pair_left_iff
    (M : Finset (PairVertex r l × PairVertex r l))
    (hM : ∀ e ∈ M, e ∈ pairEdgeList r l) (i : l) :
    Sum.inr (Sum.inl i) ∈ M.biUnion markedEndpoints ↔ pairEdge r i ∈ M := by
  constructor
  · intro h
    obtain ⟨e,he,hend⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,rfl⟩ := (mem_pairEdgeList_iff e).mp (hM e he)
    have h' : i = j := by simpa [markedEndpoints,pairEdge] using hend
    rwa [h']
  · intro h
    exact Finset.mem_biUnion.mpr ⟨pairEdge r i,h,by simp [markedEndpoints,pairEdge]⟩
omit [Fintype r] in
private theorem used_pair_right_iff
    (M : Finset (PairVertex r l × PairVertex r l))
    (hM : ∀ e ∈ M, e ∈ pairEdgeList r l) (i : l) :
    Sum.inr (Sum.inr i) ∈ M.biUnion markedEndpoints ↔ pairEdge r i ∈ M := by
  constructor
  · intro h
    obtain ⟨e,he,hend⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j,rfl⟩ := (mem_pairEdgeList_iff e).mp (hM e he)
    have h' : i = j := by simpa [markedEndpoints,pairEdge] using hend
    rwa [h']
  · intro h
    exact Finset.mem_biUnion.mpr ⟨pairEdge r i,h,by simp [markedEndpoints,pairEdge]⟩
omit [Fintype r] in
private theorem row_not_in_used
    (M : Finset (PairVertex r l × PairVertex r l))
    (hM : ∀ e ∈ M, e ∈ pairEdgeList r l) (a : r) :
    Sum.inl a ∉ M.biUnion markedEndpoints := by
  intro h
  obtain ⟨e,he,hend⟩ := Finset.mem_biUnion.mp h
  obtain ⟨j,rfl⟩ := (mem_pairEdgeList_iff e).mp (hM e he)
  simp [markedEndpoints,pairEdge] at hend
private def finsetEqIndex {s t : Finset l} (h : s = t) : ↥s ≃ ↥t := by
  subst t
  exact Equiv.refl _
omit [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l] in
@[simp] private theorem finsetEqIndex_val {s t : Finset l} (h : s = t) (x : ↥s) :
    (finsetEqIndex h x).val = x.val := by subst t; rfl
private noncomputable def doubleIndex (S : Finset (l ⊕ l)) (J : Finset l)
    (hl : leftPart S = J) (hr : rightPart S = J) : (↥J ⊕ ↥J) ≃ ↥S :=
  (Equiv.sumCongr (finsetEqIndex hl.symm) (finsetEqIndex hr.symm)).trans (sumPartIndex S)
omit [Fintype r] [DecidableEq r] in
private theorem doubleIndex_val (S : Finset (l ⊕ l)) (J : Finset l)
    (hl : leftPart S = J) (hr : rightPart S = J) (x : ↥J ⊕ ↥J) :
    (doubleIndex S J hl hr x).val = Sum.map Subtype.val Subtype.val x := by
  cases x <;> simp [doubleIndex]
/-- The mixed rank equals the number of column vertices plus twice the size of
some independent family of pairs. -/
theorem paired_mixed_rank_has_independent_witness (A : Matrix r (l ⊕ l) F) :
    ∃ J : Finset l, (selectedPairColumns A J).rank = 2*J.card ∧
      (pairedMixedMatrix A).rank = 2*Fintype.card l+2*J.card := by
  classical
  let K := pairedConstant A
  let E := pairEdgeList r l
  let G := pairedMixedMatrix A
  let V := pairSupport r (Finset.univ : Finset l)
  have hKdiag : ∀ x, K x x = 0 := pairedConstant_diag A
  have hKskew : ∀ x y, K x y = -K y x := pairedConstant_skew A
  have hGskew (x y : PairVertex r l) : G x y = -G y x := by
    change algebraMap _ _ (mixedEdgeMatrix K E x y) = -algebraMap _ _ (mixedEdgeMatrix K E y x)
    rw [mixedEdgeMatrix_skew K hKskew E x y, map_neg]
  let criterion := mixed_edge_det_nonzero_iff_exists_markedMatching K hKdiag hKskew E
  have hV : (principal (mixedEdgeMatrix K E) V).det ≠ 0 := by
    apply (criterion V).mpr
    let N := (Finset.univ : Finset l).map (pairEdgeEmbedding r)
    have hN := pairSelection_is_perfect (r := r) (Finset.univ : Finset l)
    refine ⟨N,hN.1,?_⟩
    rw [hN.2, Finset.sdiff_self, Matrix.det_isEmpty]
    exact one_ne_zero
  obtain ⟨S,hVS,hcardS,hS⟩ := exists_full_rank_principal_superset G hGskew V
    ((mapped_det_iff A V).mpr hV)
  obtain ⟨M,hM,hdet⟩ := (criterion S).mp ((mapped_det_iff A S).mp hS)
  let W := S \ M.biUnion markedEndpoints
  let J : Finset l := Finset.univ.filter (fun i => pairEdge r i ∉ M)
  have hMl : ∀ e ∈ M, e ∈ pairEdgeList r l := fun e he => (hM.1 e he).1
  have hsCol (x : l ⊕ l) : Sum.inr x ∈ S := by
    apply hVS
    cases x <;> simp [V]
  have hScol : rightPart S = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    exact (mem_rightPart S x).2 (hsCol x)
  have hWrow : leftPart W = leftPart S := by
    ext a
    simp [W, row_not_in_used M hMl a]
  have hWcol₁ : leftPart (rightPart W) = J := by
    ext a
    simp [W,J,hsCol,used_pair_left_iff M hMl]
  have hWcol₂ : rightPart (rightPart W) = J := by
    ext a
    simp [W,J,hsCol,used_pair_right_iff M hMl]
  have hwcard : (rightPart W).card = 2*J.card := by
    rw [card_sum_parts (rightPart W), hWcol₁, hWcol₂]
    omega
  have hslice := (pairedConstant_principal_det_ne_zero_iff A W).mp hdet
  let e := doubleIndex (rightPart W) J hWcol₁ hWcol₂
  let B := pairedSlice A W
  let D := selectedPairColumns A J
  have hEq : B.submatrix id e = D.submatrix (Subtype.val : ↥(leftPart W) → r) id := by
    apply Matrix.ext
    intro i j
    exact congrArg (A i.val) (doubleIndex_val (rightPart W) J hWcol₁ hWcol₂ j)
  have hr := Matrix.rank_submatrix_le D (Subtype.val : ↥(leftPart W) → r) id
  have he : (B.submatrix id e).rank = B.rank := Matrix.rank_submatrix B (Equiv.refl _) e
  rw [← hEq, he] at hr
  have hlow : 2*J.card ≤ D.rank := by
    rw [← hwcard, ← hslice.2]
    exact hr
  have hhigh := Matrix.rank_le_card_width D
  rw [Fintype.card_sum, Fintype.card_coe] at hhigh
  have hDhigh : D.rank ≤ 2*J.card := by omega
  refine ⟨J, le_antisymm hDhigh hlow, ?_⟩
  have hfinal := card_sum_parts S
  rw [hScol, Finset.card_univ, Fintype.card_sum, ← hWrow, hslice.1, hwcard] at hfinal
  change G.rank = _
  omega
omit [Fintype r] [Fintype l] in
private def rowSupport (R : Finset r) : Finset (PairVertex r l) :=
  R.map ⟨Sum.inl,Sum.inl_injective⟩
omit [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l] in
@[simp] private theorem mem_rowSupport_inl (R : Finset r) (a : r) :
    Sum.inl a ∈ (rowSupport (l := l) R) ↔ a ∈ R := by
  simp [rowSupport]
omit [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l] in
@[simp] private theorem not_mem_rowSupport_inr (R : Finset r) (a : l ⊕ l) :
    Sum.inr a ∉ (rowSupport (l := l) R) := by
  simp [rowSupport]
/-- Every independent family of pairs contributes twice its cardinality beyond all
the column vertices to the rank of the mixed bipartite matrix. -/
theorem paired_mixed_rank_ge_of_full_pair_columns (A : Matrix r (l ⊕ l) F)
    (J : Finset l) (hJ : (selectedPairColumns A J).rank = 2*J.card) :
    2*Fintype.card l+2*J.card ≤ (pairedMixedMatrix A).rank := by
  classical
  let C := selectedPairColumns A J
  have hcols : Fintype.card (↥J ⊕ ↥J) = 2*J.card := by
    rw [Fintype.card_sum, Fintype.card_coe]
    omega
  obtain ⟨g,hg⟩ := exists_nonsingular_row_restriction C (hJ.trans hcols.symm)
  let R := Finset.univ.map g
  let V := pairSupport r (Finset.univ : Finset l)
  let S := rowSupport (l := l) R ∪ V
  let T := pairSupport r Jᶜ
  let W := S \ T
  have hSR : leftPart S = R := by
    ext a
    simp [S,V]
  have hsCol (a : l ⊕ l) : Sum.inr a ∈ S := by
    apply Finset.mem_union_right
    cases a <;> simp [V]
  have hSV : rightPart S = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro a
    exact (mem_rightPart S a).2 (hsCol a)
  have hWL : leftPart W = R := by
    ext a
    simp [W,T,S,V]
  have hWR₁ : leftPart (rightPart W) = J := by
    ext a
    simp [W,T,hsCol]
  have hWR₂ : rightPart (rightPart W) = J := by
    ext a
    simp [W,T,hsCol]
  have hRcard : R.card = 2*J.card := by
    rw [show R = Finset.univ.map g from rfl,Finset.card_map,Finset.card_univ,hcols]
  have hWright : (rightPart W).card = 2*J.card := by
    rw [card_sum_parts (rightPart W), hWR₁,hWR₂]
    omega
  let e₀ : (↥J ⊕ ↥J) ≃ ↥R :=
    Equiv.ofBijective (fun i => ⟨g i,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩) <| by
      constructor
      · intro a b h
        exact g.injective (congrArg (fun z : ↥R => z.val) h)
      · intro w
        obtain ⟨i,_,hi⟩ := Finset.mem_map.mp w.property
        exact ⟨i,Subtype.ext hi⟩
  let eR := e₀.trans (finsetEqIndex hWL.symm)
  let eC := doubleIndex (rightPart W) J hWR₁ hWR₂
  let B := pairedSlice A W
  have hER (a : ↥J ⊕ ↥J) : (eR a).val = g a := by simp [eR]; rfl
  have hB : B.submatrix eR eC = C.submatrix g id := by
    apply Matrix.ext
    intro i j
    change A (eR i).val (eC j).val = A (g i) (Sum.map Subtype.val Subtype.val j)
    rw [hER,doubleIndex_val]
  have hr := Matrix.rank_submatrix B eR eC
  rw [hB, Matrix.rank_of_det_ne_zero hg,hcols] at hr
  have hconst : (principal (pairedConstant A) W).det ≠ 0 := by
    apply (pairedConstant_principal_det_ne_zero_iff A W).mpr
    constructor
    · rw [hWL,hRcard,hWright]
    · change B.rank = (rightPart W).card
      rw [hWright]
      exact hr.symm
  let es := pairEdgeList r l
  let M := Jᶜ.map (pairEdgeEmbedding r)
  have hmark := pairSelection_is_perfect (r := r) Jᶜ
  have hT : T ⊆ S := by
    intro a ha
    rcases a with a | a
    · exact (not_mem_pairSupport_row Jᶜ a ha).elim
    · exact hsCol a
  have hM : IsMarkedMatching es S M := by
    refine ⟨fun e he => ?_,hmark.1.2⟩
    have h := hmark.1.1 e he
    exact ⟨h.1,h.2.1,h.2.2.trans hT⟩
  have hdet : (principal (mixedEdgeMatrix (pairedConstant A) es) S).det ≠ 0 := by
    apply (mixed_edge_det_nonzero_iff_exists_markedMatching (pairedConstant A)
      (pairedConstant_diag A) (pairedConstant_skew A) es S).mpr
    refine ⟨M,hM,?_⟩
    rw [hmark.2]
    exact hconst
  have hRank := Matrix.rank_submatrix_le (pairedMixedMatrix A)
    (Subtype.val : ↥S → PairVertex r l) (Subtype.val : ↥S → PairVertex r l)
  rw [Matrix.rank_of_det_ne_zero ((mapped_det_iff A S).mpr hdet), Fintype.card_coe] at hRank
  have hS := card_sum_parts S
  rw [hSR,hRcard,hSV,Finset.card_univ,Fintype.card_sum] at hS
  omega
/-- The rank formula for linear matroid matching, with an independent maximizer of
the selected pairs. This is Geelen–Iwata, Theorem 4.1. -/
theorem paired_mixed_rank_of_maximum_independent_pairs (A : Matrix r (l ⊕ l) F) :
    ∃ J : Finset l, LinearIndependent F (selectedPairColumns A J).col ∧
      (pairedMixedMatrix A).rank = 2*Fintype.card l+2*J.card ∧
      ∀ I : Finset l, LinearIndependent F (selectedPairColumns A I).col → I.card ≤ J.card := by
  obtain ⟨J,hJ,hR⟩ := paired_mixed_rank_has_independent_witness A
  have hcard (S : Finset l) : Fintype.card (↥S ⊕ ↥S) = 2*S.card := by
    rw [Fintype.card_sum,Fintype.card_coe]
    omega
  refine ⟨J,(full_column_rank_iff_independent _).mp (hJ.trans (hcard J).symm),hR,?_⟩
  intro I hI
  have hrank := (full_column_rank_iff_independent _).mpr hI
  rw [hcard I] at hrank
  have h := paired_mixed_rank_ge_of_full_pair_columns A I hrank
  rw [hR] at h
  omega
end MatchingRank
end
section
/-!
# Identity-column normal form supplies a mark-or-leaf cover
A full-row-rank matrix can be normalized by an invertible row operation.
Its unit columns represent the constant leaves needed for the
non-singleton series argument, while original pair marks cover all
column vertices.
-/
open Finset Matrix
namespace MatchingRank
variable {F r l n : Type*} [Field F]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
/-- An invertible row transformation makes some chosen columns the identity
when the input has full row rank. -/
theorem exists_identity_columns_of_full_row_rank (A : Matrix r n F)
    (hA : A.rank = Fintype.card r) :
    ∃ (R : Matrix r r F) (f : r ↪ n), R.det ≠ 0 ∧
      (R * A).submatrix id f = 1 := by
  have ht : Aᵀ.rank = Fintype.card r := by rwa [Matrix.rank_transpose]
  obtain ⟨f,hf⟩ := exists_nonsingular_row_restriction Aᵀ ht
  let B := A.submatrix id f
  have hBt : Bᵀ = Aᵀ.submatrix f id := rfl
  have hB : B.det ≠ 0 := by rw [← Matrix.det_transpose,hBt]; exact hf
  let R := B⁻¹
  have hRB : R * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB)
  have hR : R.det ≠ 0 := by
    intro hzero
    have he := congrArg Matrix.det hRB
    rw [Matrix.det_mul,hzero,zero_mul,Matrix.det_one] at he
    exact zero_ne_one he
  refine ⟨R,f,hR,?_⟩
  rw [← hRB]
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply,Matrix.mul_apply,B,id_eq]
variable [Fintype l] [DecidableEq l]
/-- The original finite mark set of a paired representation. -/
def pairedMarkSet : Finset (PairVertex r l × PairVertex r l) :=
  (Finset.univ : Finset l).map (pairEdgeEmbedding r)
omit [Fintype r] [DecidableEq l] in
/-- A paired representation in identity-column normal form has the
mark-or-leaf cover. -/
theorem paired_mark_or_leaf_cover_of_identity_columns
    (A : Matrix r (l ⊕ l) F) (f : r ↪ (l ⊕ l)) (hA : A.submatrix id f = 1) :
    ∀ a : PairVertex r l, ∃ b : PairVertex r l, a ≠ b ∧
      ((a,b) ∈ pairedMarkSet ∨ (b,a) ∈ pairedMarkSet ∨
        (pairedConstant A a b ≠ 0 ∧
          ∀ z : PairVertex r l, z ≠ a → pairedConstant A b z = 0)) := by
  classical
  have hcol (i j : r) : A i (f j) = (1 : Matrix r r F) i j :=
    congrFun (congrFun hA i) j
  have hpair (j : l) : pairEdge r j ∈ (pairedMarkSet : Finset (PairVertex r l × PairVertex r l)) :=
    Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  rintro (i | (j | j))
  · refine ⟨Sum.inr (f i),Sum.inl_ne_inr,Or.inr (Or.inr ⟨?_,?_⟩)⟩
    · change A i (f i) ≠ 0
      rw [hcol,Matrix.one_apply_eq]
      exact one_ne_zero
    · rintro (j | j) hj
      · have hji : j ≠ i := fun h => hj (congrArg Sum.inl h)
        change -A j (f i) = 0
        rw [hcol,Matrix.one_apply_ne hji,neg_zero]
      · rfl
  · refine ⟨Sum.inr (Sum.inr j),?_,Or.inl (hpair j)⟩
    exact fun h => Sum.inl_ne_inr (Sum.inr.inj h)
  · refine ⟨Sum.inr (Sum.inl j),?_,Or.inr (Or.inl (hpair j))⟩
    exact fun h => Sum.inr_ne_inl (Sum.inr.inj h)
end MatchingRank
end
section
/-!
# Paired kernel equations over the base field
A vanished mate coordinate in a generic kernel vector leaves only the
constant column functional in the opposite column-vertex equation.
-/ 
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
/-- A mixed entry equals its base coefficient if no nonloop mark joins
its two indices. -/
theorem mixedEdgeMatrix_entry_eq_C_of_no_live_mark
    (A : Matrix n n F) (es : List (n × n)) (i j : n)
    (h : ∀ p ∈ es, p.1 ≠ p.2 → (i,j) ≠ p ∧ (j,i) ≠ p) :
    mixedEdgeMatrix A es i j = C (A i j) := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let R := MvPolynomial (Option (EdgeVariables ps)) F
    have he : markedEdge R a b i j = 0 := by
      by_cases hab : a = b
      · subst b
        simp [markedEdge]
      · have hp := h (a,b) List.mem_cons_self hab
        have h₁ : ¬(i = a ∧ j = b) := fun q => hp.1 (Prod.ext q.1 q.2)
        have h₂ : ¬(i = b ∧ j = a) := fun q => hp.2 (Prod.ext q.2 q.1)
        simp [markedEdge,h₁,h₂]
    change MvPolynomial.rename (Option.some : EdgeVariables ps → Option (EdgeVariables ps))
      (mixedEdgeMatrix A ps i j) + MvPolynomial.X none * markedEdge R a b i j = _
    rw [ih (fun p hp => h p (List.mem_cons_of_mem _ hp)),MvPolynomial.rename_C,he,mul_zero,add_zero]
variable {r l : Type*} [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
/-- The other occurrence of a pair label. -/
def pairMate : l ⊕ l → l ⊕ l
  | Sum.inl i => Sum.inr i
  | Sum.inr i => Sum.inl i
omit [Fintype l] [DecidableEq l] in
@[simp] theorem pairMate_pairMate (i : l ⊕ l) : pairMate (pairMate i) = i := by
  cases i <;> rfl
omit [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l] in
private theorem pair_mates_of_incidence (i j : l ⊕ l) (a : l)
    (h : (Sum.inr i,Sum.inr j) = pairEdge r a ∨
      (Sum.inr j,Sum.inr i) = pairEdge r a) :
    j = pairMate i := by
  rcases i with i | i <;> rcases j with j | j
  all_goals simp [pairEdge,pairMate] at h ⊢
  · exact h.2.trans h.1.symm
  · exact h.1.trans h.2.symm
/-- A vanishing mate term reduces the generic column-vertex
equation to the ground-field column functional on row coordinates. -/
theorem paired_column_functional_eq_zero_of_mate_term_zero
    (A : Matrix r (l ⊕ l) F) (es : List (PairVertex r l × PairVertex r l))
    (hmarks : ∀ p ∈ es, p.1 ≠ p.2 → ∃ a : l, p = pairEdge r a)
    (i : l ⊕ l)
    (v : LinearMap.ker (mixedFractionMatrix (pairedConstant A) es).mulVecLin)
    (hv : mixedFractionMatrix (pairedConstant A) es (Sum.inr i) (Sum.inr (pairMate i)) *
      v.val (Sum.inr (pairMate i)) = 0) :
    (∑ a : r, algebraMap (MvPolynomial (EdgeVariables es) F)
        (FractionRing (MvPolynomial (EdgeVariables es) F)) (C (A a i)) *
        v.val (Sum.inl a)) = 0 := by
  let G := mixedFractionMatrix (pairedConstant A) es
  let θ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
    (algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
  have hrow (a : r) : G (Sum.inr i) (Sum.inl a) = -θ (A a i) := by
    change algebraMap _ _ (mixedEdgeMatrix (pairedConstant A) es
      (Sum.inr i) (Sum.inl a)) = _
    rw [mixedEdgeMatrix_entry_eq_C_of_no_live_mark]
    · change θ (-A a i) = -θ (A a i)
      rw [map_neg]
    · intro p hp hne
      obtain ⟨b,rfl⟩ := hmarks p hp hne
      constructor
      · exact fun he => Sum.inl_ne_inr (congrArg Prod.snd he)
      · exact fun he => Sum.inl_ne_inr (congrArg Prod.fst he)
  have hcol (j : l ⊕ l) (hj : j ≠ pairMate i) :
      G (Sum.inr i) (Sum.inr j) = 0 := by
    change algebraMap _ _ (mixedEdgeMatrix (pairedConstant A) es
      (Sum.inr i) (Sum.inr j)) = _
    rw [mixedEdgeMatrix_entry_eq_C_of_no_live_mark]
    · change θ 0 = 0
      exact map_zero θ
    · intro p hp hne
      obtain ⟨b,rfl⟩ := hmarks p hp hne
      exact ⟨fun he => hj (pair_mates_of_incidence i j b (Or.inl he)),
        fun he => hj (pair_mates_of_incidence i j b (Or.inr he))⟩
  have hright : (∑ j : l ⊕ l, G (Sum.inr i) (Sum.inr j) * v.val (Sum.inr j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = pairMate i
    · subst j
      exact hv
    · rw [hcol j hj,zero_mul]
  have h := congrFun (LinearMap.mem_ker.mp v.property) (Sum.inr i)
  change (∑ a : PairVertex r l, G (Sum.inr i) a * v.val a) = 0 at h
  rw [Fintype.sum_sum_type,hright,add_zero] at h
  simp_rw [hrow,neg_mul,Finset.sum_neg_distrib,neg_eq_zero] at h
  exact h
/-- Zero at the mate coordinate makes the column-vertex equation
equal to the original column functional on row coordinates. -/
theorem paired_column_functional_eq_zero_of_mate_coordinate_zero
    (A : Matrix r (l ⊕ l) F) (es : List (PairVertex r l × PairVertex r l))
    (hmarks : ∀ p ∈ es, p.1 ≠ p.2 → ∃ a : l, p = pairEdge r a)
    (i : l ⊕ l)
    (v : LinearMap.ker (mixedFractionMatrix (pairedConstant A) es).mulVecLin)
    (hv : v.val (Sum.inr (pairMate i)) = 0) :
    (∑ a : r, algebraMap (MvPolynomial (EdgeVariables es) F)
        (FractionRing (MvPolynomial (EdgeVariables es) F)) (C (A a i)) *
        v.val (Sum.inl a)) = 0 := by
  apply paired_column_functional_eq_zero_of_mate_term_zero A es hmarks i v
  rw [hv,mul_zero]
end MatchingRank
end
section
/-!
# Kernels in a rank-splitting decomposition
Equality in rank subadditivity forces the two ranges to be disjoint.
The kernel of the sum is their kernel intersection, as used in the
rank-splitting argument for paired matrices.
-/
open Module Function
namespace MatchingRank
/-- Equality in rank subadditivity makes the two ranges disjoint. -/
theorem range_inf_eq_bot_of_rank_split {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (f g : V →ₗ[F] W)
    (hr : finrank F (LinearMap.range (f+g)) =
      finrank F (LinearMap.range f) + finrank F (LinearMap.range g)) :
    LinearMap.range f ⊓ LinearMap.range g = ⊥ := by
  have hsub : LinearMap.range (f+g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨x,rfl⟩
    change f x + g x ∈ LinearMap.range f ⊔ LinearMap.range g
    exact Submodule.add_mem_sup (LinearMap.mem_range_self f x) (LinearMap.mem_range_self g x)
  have hle := Submodule.finrank_mono hsub
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  exact Submodule.finrank_eq_zero.mp (by omega)
/-- A rank-splitting sum has kernel equal to the intersection of the summand kernels. -/
theorem ker_add_eq_inf_of_rank_split {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (f g : V →ₗ[F] W)
    (hr : finrank F (LinearMap.range (f+g)) =
      finrank F (LinearMap.range f) + finrank F (LinearMap.range g)) :
    LinearMap.ker (f+g) = LinearMap.ker f ⊓ LinearMap.ker g := by
  have hb := range_inf_eq_bot_of_rank_split f g hr
  ext x
  change f x + g x = 0 ↔ f x = 0 ∧ g x = 0
  constructor
  · intro hx
    have he : f x = -g x := eq_neg_of_add_eq_zero_left hx
    have hf : f x ∈ LinearMap.range f ⊓ LinearMap.range g :=
      ⟨LinearMap.mem_range_self f x, he ▸ (LinearMap.range g).neg_mem (LinearMap.mem_range_self g x)⟩
    rw [hb] at hf
    have hzero : f x = 0 := hf
    exact ⟨hzero,by simpa [hzero] using hx⟩
  · rintro ⟨hf,hg⟩
    rw [hf,hg,add_zero]
end MatchingRank
end
section
/-!
# Nondegenerate kernel row coordinates
If no base-field row functional vanishes on every generic kernel vector,
then a paired graph with nonzero base columns has no coordinate coloops.
The same hypothesis forces a constant column of a rank-split summand to
vanish whenever that summand has no mark touching the column vertex.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {F K r c l : Type*} [Field F] [Field K]
  [Fintype r] [DecidableEq r] [Fintype c] [Fintype l] [DecidableEq l]
/-- No nonzero base-field linear row functional vanishes on the projection
of the right kernel to the row vertices. -/
def kernelRowNondegenerate (G : Matrix (r ⊕ c) (r ⊕ c) K) (f : F →+* K) : Prop :=
  ∀ u : r → F, u ≠ 0 →
    ∃ v : LinearMap.ker G.mulVecLin, (∑ a : r, f (u a) * v.val (Sum.inl a)) ≠ 0
/-- No coordinate of a paired mixed matrix is a coloop under kernel row
nondegeneracy and nonzero constant columns. -/
theorem paired_no_coloop_of_kernelRowNondegenerate
    (A : Matrix r (l ⊕ l) F) (es : List (PairVertex r l × PairVertex r l))
    (hmarks : ∀ p ∈ es, p.1 ≠ p.2 → ∃ a : l, p = pairEdge r a)
    (hcol : ∀ j : l ⊕ l, A.col j ≠ 0)
    (hrow : kernelRowNondegenerate (mixedFractionMatrix (pairedConstant A) es)
      ((algebraMap (MvPolynomial (EdgeVariables es) F)
        (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C)) :
    ∀ a : PairVertex r l, kernelCoordinate (mixedFractionMatrix (pairedConstant A) es) a ≠ 0 := by
  classical
  let G := mixedFractionMatrix (pairedConstant A) es
  let φ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
    (algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
  rintro (a | j) hz
  · let u : r → F := Pi.single a 1
    have hu : u ≠ 0 := by
      intro h
      have he : u a = 0 := congrFun h a
      rw [show u a = 1 from Pi.single_eq_same _ _] at he
      exact one_ne_zero he
    obtain ⟨v,hv⟩ := hrow u hu
    apply hv
    change (∑ b : r, φ (u b) * v.val (Sum.inl b)) = 0
    rw [Finset.sum_eq_single a]
    · have he : v.val (Sum.inl a) = 0 := DFunLike.congr_fun hz v
      rw [he,mul_zero]
    · intro b _ hb
      rw [show u b = 0 from Pi.single_eq_of_ne hb _,map_zero,zero_mul]
    · simp
  · let k := pairMate j
    obtain ⟨v,hv⟩ := hrow (A.col k) (hcol k)
    apply hv
    have hzero : v.val (Sum.inr j) = 0 := DFunLike.congr_fun hz v
    apply paired_column_functional_eq_zero_of_mate_coordinate_zero A es hmarks k v
    simpa only [k,pairMate_pairMate] using hzero
omit [DecidableEq r] in
/-- Absence of a summand's column-vertex marks implies its constant
column is zero in any rank-additive split of a matrix with nondegenerate
kernel row coordinates. The two row identities express absence of marks
and identify the coefficients of the constant column. -/
theorem constant_column_eq_zero_of_rank_split
    (G G₁ G₂ : Matrix (r ⊕ c) (r ⊕ c) K) (f : F →+* K)
    (hs : G = G₁ + G₂) (hr : G.rank = G₁.rank + G₂.rank)
    (h : kernelRowNondegenerate G f)
    (i : c) (u : r → F)
    (hrow : ∀ a, G₁ (Sum.inr i) (Sum.inl a) = f (u a))
    (hcol : ∀ j : c, G₁ (Sum.inr i) (Sum.inr j) = 0) :
    u = 0 := by
  classical
  by_contra hu
  obtain ⟨v,hv⟩ := h u hu
  apply hv
  have hG : G.mulVecLin = G₁.mulVecLin + G₂.mulVecLin := by
    rw [hs]
    exact Matrix.mulVecLin_add _ _
  have hGker := ker_add_eq_inf_of_rank_split G₁.mulVecLin G₂.mulVecLin
    (by rw [← hG]; exact hr)
  have hker : v.val ∈ LinearMap.ker G₁.mulVecLin := by
    let w : r ⊕ c → K := v.val
    have hv' : w ∈ LinearMap.ker G.mulVecLin := v.property
    rw [hG,hGker] at hv'
    exact hv'.1
  have he := congrFun (LinearMap.mem_ker.mp hker) (Sum.inr i)
  change (∑ j : r ⊕ c, G₁ (Sum.inr i) j * v.val j) = 0 at he
  rw [Fintype.sum_sum_type] at he
  simpa only [hrow,hcol,zero_mul,Finset.sum_const_zero,add_zero] using he
end MatchingRank
end
section
/-!
# Row congruence of paired mixed matrices
Marks supported on column vertices are unaffected by a congruence
acting only on the row vertices. This includes singular row projections.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
/-- A mixed entry depends only on the corresponding base coefficient. -/
theorem mixedEdgeMatrix_eq_of_base_entry_eq
    (A B : Matrix n n F) (es : List (n × n)) (i j : n)
    (h : A i j = B i j) :
    mixedEdgeMatrix A es i j = mixedEdgeMatrix B es i j := by
  induction es with
  | nil =>
    change C (A i j) = (C (B i j) : MvPolynomial PEmpty F)
    rw [h]
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    change MvPolynomial.rename (Option.some : EdgeVariables es → Option (EdgeVariables es))
      (mixedEdgeMatrix A es i j) + MvPolynomial.X none *
        markedEdge (MvPolynomial (Option (EdgeVariables es)) F) a b i j =
      MvPolynomial.rename (Option.some : EdgeVariables es → Option (EdgeVariables es))
      (mixedEdgeMatrix B es i j) + MvPolynomial.X none *
        markedEdge (MvPolynomial (Option (EdgeVariables es)) F) a b i j
    rw [ih]
variable {r c : Type*} [DecidableEq r] [DecidableEq c]
/-- The alternating bipartite matrix of a rectangular constant matrix. -/
def rectangularAlternating (A : Matrix r c F) : Matrix (r ⊕ c) (r ⊕ c) F :=
  Matrix.fromBlocks 0 A (-Aᵀ) 0
/-- The column block contributed by the marks, all other blocks zero. -/
noncomputable def columnMarkBlock (es : List ((r ⊕ c) × (r ⊕ c))) :
    Matrix c c (FractionRing (MvPolynomial (EdgeVariables es) F)) :=
  (mixedFractionMatrix (0 : Matrix (r ⊕ c) (r ⊕ c) F) es).submatrix Sum.inr Sum.inr
/-- Adding marks on column vertices only affects the lower right block. -/
theorem mixed_rectangularAlternating_blocks
    (A : Matrix r c F) (es : List ((r ⊕ c) × (r ⊕ c)))
    (hmarks : ∀ p ∈ es, p.1 ≠ p.2 → ∃ i j : c, p = (Sum.inr i,Sum.inr j)) :
    let φ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
      (algebraMap (MvPolynomial (EdgeVariables es) F)
        (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
    mixedFractionMatrix (rectangularAlternating A) es =
      Matrix.fromBlocks 0 (A.map φ) (-(A.map φ)ᵀ) (columnMarkBlock es) := by
  let φ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
    (algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
  change mixedFractionMatrix (rectangularAlternating A) es =
    Matrix.fromBlocks 0 (A.map φ) (-(A.map φ)ᵀ) (columnMarkBlock es)
  have hentry (i j : r ⊕ c)
      (h : ∀ a b : c, (i,j) ≠ (Sum.inr a,Sum.inr b)) :
      mixedFractionMatrix (rectangularAlternating A) es i j =
        φ (rectangularAlternating A i j) := by
    change algebraMap _ _ (mixedEdgeMatrix (rectangularAlternating A) es i j) = _
    rw [mixedEdgeMatrix_entry_eq_C_of_no_live_mark]
    · rfl
    · intro p hp hne
      obtain ⟨a,b,rfl⟩ := hmarks p hp hne
      exact ⟨h a b,fun he =>
        h b a (Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he))⟩
  apply Matrix.ext
  rintro (i | i) (j | j)
  · rw [hentry]
    · exact map_zero φ
    · intro a b he
      exact Sum.inl_ne_inr (congrArg Prod.fst he)
  · rw [hentry]
    · rfl
    · intro a b he
      exact Sum.inl_ne_inr (congrArg Prod.fst he)
  · rw [hentry]
    · exact map_neg φ _
    · intro a b he
      exact Sum.inl_ne_inr (congrArg Prod.snd he)
  · change algebraMap _ _
        (mixedEdgeMatrix (rectangularAlternating A) es (Sum.inr i) (Sum.inr j)) =
      algebraMap _ _ (mixedEdgeMatrix (0 : Matrix (r ⊕ c) (r ⊕ c) F) es (Sum.inr i) (Sum.inr j))
    exact congrArg (algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F)))
      (mixedEdgeMatrix_eq_of_base_entry_eq (rectangularAlternating A)
        (0 : Matrix (r ⊕ c) (r ⊕ c) F) es (Sum.inr i) (Sum.inr j) rfl)
variable [Fintype r] [Fintype c]
/-- Row multiplication corresponds to congruence by the transformed row
block and the identity column block, even for a singular row projection. -/
theorem mixed_rectangularAlternating_row_congruence
    (A : Matrix r c F) (R : Matrix r r F) (es : List ((r ⊕ c) × (r ⊕ c)))
    (hmarks : ∀ p ∈ es, p.1 ≠ p.2 → ∃ i j : c, p = (Sum.inr i,Sum.inr j)) :
    let φ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
      (algebraMap (MvPolynomial (EdgeVariables es) F)
        (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
    let E : Matrix (r ⊕ c) (r ⊕ c) (FractionRing (MvPolynomial (EdgeVariables es) F)) :=
      Matrix.fromBlocks (R.map φ) 0 0 1
    mixedFractionMatrix (rectangularAlternating (R*A)) es =
      E * mixedFractionMatrix (rectangularAlternating A) es * Eᵀ := by
  let φ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
    (algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
  change mixedFractionMatrix (rectangularAlternating (R*A)) es =
    Matrix.fromBlocks (R.map φ) 0 0 1 * mixedFractionMatrix (rectangularAlternating A) es *
      (Matrix.fromBlocks (R.map φ) 0 0 1)ᵀ
  rw [mixed_rectangularAlternating_blocks (R*A) es hmarks,
    mixed_rectangularAlternating_blocks A es hmarks,Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply,Matrix.map_mul]
  simp [Matrix.transpose_mul,φ]
end MatchingRank
end
section
/-!
# Rank-one row deletion along a base-field vector
An explicitly chosen coordinate normalization gives a projection which
kills the chosen row vector after any scalar extension. Its removed
constant summand has rank at most one.
-/
open Finset Matrix
namespace MatchingRank
variable {F K r c : Type*} [Field F] [Field K]
  [Fintype r] [DecidableEq r] [Fintype c]
/-- A projection killing a nonzero vector deletes a rank-at-most-one
constant summand from any rectangular matrix, and kills the same vector
in every field extension. -/
theorem exists_rank_one_row_projection
    (A : Matrix r c F) (b : r → F) (hb : b ≠ 0) (φ : F →+* K) :
    ∃ (P : Matrix r r F) (B : Matrix r c F),
      A = B + P*A ∧ B.rank ≤ 1 ∧ (P.map φ) *ᵥ (φ ∘ b) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  have hbi : b i ≠ 0 := hi
  let w : r → F := Pi.single i (b i)⁻¹
  have hw : w ⬝ᵥ b = 1 := by
    change Pi.single i (b i)⁻¹ ⬝ᵥ b = 1
    rw [dotProduct_comm,dotProduct_single,mul_inv_cancel₀ hbi]
  let U := Matrix.vecMulVec b w
  let P := 1 - U
  let B := U*A
  have hp : P *ᵥ b = 0 := by
    change (1 - Matrix.vecMulVec b w) *ᵥ b = 0
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.vecMulVec_mulVec,hw]
    simp
  refine ⟨P,B,?_,?_,?_⟩
  · change A = U*A + (1-U)*A
    rw [Matrix.sub_mul,Matrix.one_mul,add_sub_cancel]
  · exact (Matrix.rank_mul_le_left U A).trans (Matrix.rank_vecMulVec_le b w)
  · funext j
    rw [← RingHom.map_mulVec, hp]
    exact map_zero φ
omit [DecidableEq r] in
/-- The block projection which acts on row vertices kills the lifted
vector supported on those vertices. -/
theorem rowBlockProjection_kills_lift [DecidableEq c]
    (M : Matrix r r K) (v : r → K) (h : M *ᵥ v = 0) :
    let D : Matrix (r ⊕ c) (r ⊕ c) K := Matrix.fromBlocks M 0 0 1
    D.mulVecLin (Sum.elim v (0 : c → K)) = 0 := by
  change (Matrix.fromBlocks M 0 0 1 : Matrix (r ⊕ c) (r ⊕ c) K) *ᵥ
    Sum.elim v (0 : c → K) = 0
  rw [Matrix.fromBlocks_mulVec]
  funext i
  rcases i with (i | i)
  · change (M *ᵥ v + (0 : Matrix r c K) *ᵥ (0 : c → K)) i = 0
    simp [h]
  · change ((0 : Matrix c r K) *ᵥ v + (1 : Matrix c c K) *ᵥ (0 : c → K)) i = 0
    simp
end MatchingRank
end
section
open Matrix Module
namespace MatchingRank
variable {F : Type*} [Field F]
private theorem rank_of_field_mapped_matrix_le {L r c : Type*} [Field L] [Fintype r] [Fintype c]
    (A : Matrix r c F) (f : F →+* L) : (A.map f).rank ≤ A.rank := by
  classical
  let W := Submodule.span F (Set.range A.col)
  let d := finrank F W
  let b : Basis (Fin d) F W := Module.finBasis F W
  let column (j : c) : W := ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let P : Matrix r (Fin d) F := Matrix.of fun i k => (b k : r → F) i
  let Q : Matrix (Fin d) c F := Matrix.of fun k j => b.repr (column j) k
  have hA : P * Q = A := by
    ext i j
    have h := congrArg (fun x : W => (x : r → F) i) (b.sum_repr (column j))
    change (P * Q) i j = A.col j i
    change ((∑ k, b.repr (column j) k • b k : W) : r → F) i = A.col j i at h
    simpa only [Matrix.mul_apply,P,Q,Matrix.of_apply,Submodule.coe_sum,
      Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,mul_comm] using h
  have hmap := congrArg (fun M : Matrix r c F => M.map f) hA
  rw [Matrix.map_mul] at hmap
  have hr := (Matrix.rank_mul_le_left (P.map f) (Q.map f)).trans
    (Matrix.rank_le_card_width (P.map f))
  change ((P.map f) * (Q.map f)) = A.map f at hmap
  rw [hmap,Fintype.card_fin] at hr
  exact hr.trans_eq (Matrix.rank_eq_finrank_span_cols A).symm
private theorem rank_add_matrix_le {r c : Type*} [Fintype r] [Fintype c]
    (A B : Matrix r c F) : (A+B).rank ≤ A.rank+B.rank := by
  have hsub : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    change (A+B) *ᵥ v ∈ _
    rw [add_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self A.mulVecLin v)
      (LinearMap.mem_range_self B.mulVecLin v)
  exact (Submodule.finrank_mono hsub).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
private theorem mixedEdgeMatrix_add_constant {x : Type*} [DecidableEq x]
    (A B : Matrix x x F) (es : List (x × x)) :
    mixedEdgeMatrix (A+B) es = A.map MvPolynomial.C + mixedEdgeMatrix B es := by
  induction es with
  | nil => ext i j; simp [mixedEdgeMatrix]
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    simp only [mixedEdgeMatrix,ih]
    ext i j
    simp only [Matrix.add_apply,Matrix.map_apply,map_add,MvPolynomial.rename_C]
    ring
/-- Removing a rank-r constant summand can lose at most r in the maximum
number of independent column pairs. The statement uses the generic mixed ranks. -/
theorem paired_rank_subadditive_of_constant_summand {r l : Type*}
    [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l]
    (A B : Matrix r (l ⊕ l) F) :
    (pairedMixedMatrix (A+B)).rank ≤ 2*A.rank+(pairedMixedMatrix B).rank := by
  have hc : pairedConstant (A+B) = pairedConstant A + pairedConstant B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [pairedConstant,add_comm]
  let f : F →+* FractionRing (MvPolynomial (EdgeVariables (pairEdgeList r l)) F) :=
    (algebraMap (MvPolynomial (EdgeVariables (pairEdgeList r l)) F) _).comp MvPolynomial.C
  let C := (pairedConstant A).map f
  have hm : pairedMixedMatrix (A+B) = C + pairedMixedMatrix B := by
    unfold pairedMixedMatrix mixedFractionMatrix
    rw [hc,mixedEdgeMatrix_add_constant]
    ext i j
    simp [C,f]
  have hC : C.rank ≤ 2*A.rank := by
    have h := rank_of_field_mapped_matrix_le (pairedConstant A) f
    rw [pairedConstant,rank_bipartite_alternating] at h
    exact h
  rw [hm]
  exact (rank_add_matrix_le _ _).trans (Nat.add_le_add_right hC _)
end MatchingRank
end
section
open Matrix Module
namespace MatchingRank
variable {F r l : Type*} [Field F] [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l]
noncomputable def pairedMatchingCount (A : Matrix r (l ⊕ l) F) : ℕ :=
  ((pairedMixedMatrix A).rank - 2*Fintype.card l) / 2
theorem paired_mixed_rank_eq_matchingCount (A : Matrix r (l ⊕ l) F) :
    (pairedMixedMatrix A).rank = 2*Fintype.card l + 2*pairedMatchingCount A := by
  obtain ⟨J,_,h,_⟩ := paired_mixed_rank_of_maximum_independent_pairs A
  unfold pairedMatchingCount
  omega
theorem pairedMatchingCount_add_le (A B : Matrix r (l ⊕ l) F) :
    pairedMatchingCount (A+B) ≤ A.rank + pairedMatchingCount B := by
  have h := paired_rank_subadditive_of_constant_summand A B
  rw [paired_mixed_rank_eq_matchingCount (A+B),paired_mixed_rank_eq_matchingCount B] at h
  omega
private theorem constant_summand_rank_add_le (A B : Matrix r (l ⊕ l) F) :
    (A+B).rank ≤ A.rank+B.rank := by
  have hsub : LinearMap.range (A+B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    change (A+B) *ᵥ v ∈ _
    rw [add_mulVec]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self A.mulVecLin v)
      (LinearMap.mem_range_self B.mulVecLin v)
  exact (Submodule.finrank_mono hsub).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
/-- The reduction that strips off a constant summand accounting exactly for
its rank in the matching count. The remainder has no further positive-rank
summand with this property. -/
theorem exists_irreducible_constant_summand (A : Matrix r (l ⊕ l) F) :
    ∃ B C : Matrix r (l ⊕ l) F, A = B+C ∧
      pairedMatchingCount A = B.rank + pairedMatchingCount C ∧
      ∀ D E : Matrix r (l ⊕ l) F, C = D+E →
        pairedMatchingCount C = D.rank + pairedMatchingCount E → D.rank = 0 := by
  generalize hn : pairedMatchingCount A = n
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    by_cases hsplit : ∃ B C : Matrix r (l ⊕ l) F, A = B+C ∧
        pairedMatchingCount A = B.rank + pairedMatchingCount C ∧ 0 < B.rank
    · obtain ⟨B,C,hA,hcount,hpos⟩ := hsplit
      have hlt : pairedMatchingCount C < n := by omega
      obtain ⟨D,E,hC,hE,hfinal⟩ := ih _ hlt C rfl
      have hAs : A = (B+D)+E := by rw [hA,hC,add_assoc]
      have hu := pairedMatchingCount_add_le (B+D) E
      rw [← hAs] at hu
      have hb := constant_summand_rank_add_le B D
      refine ⟨B+D,E,hAs,?_,hfinal⟩
      omega
    · refine ⟨0,A,(zero_add A).symm,?_,?_⟩
      · simp [hn]
      · intro D E hEq hCount
        by_contra hD
        exact hsplit ⟨D,E,hEq,hCount,Nat.pos_of_ne_zero hD⟩
end MatchingRank
end
section
open Matrix Module
namespace MatchingRank
variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
/-- A vector paired to zero against a skew matrix's kernel belongs to its range. -/
theorem mem_range_of_annihilates_skew_kernel (G : Matrix ι ι F)
    (hskew : ∀ i j, G i j = -G j i) (b : ι → F)
    (hb : ∀ v ∈ LinearMap.ker G.mulVecLin, b ⬝ᵥ v = 0) :
    b ∈ LinearMap.range G.mulVecLin := by
  let f : (ι → F) →ₗ[F] F := ∑ i, b i • LinearMap.proj i
  have hf (v : ι → F) : f v = b ⬝ᵥ v := by simp [f,dotProduct]
  have ha : f ∈ (LinearMap.ker G.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    rw [hf]
    exact hb v hv
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at ha
  obtain ⟨φ,hφ⟩ := ha
  let x : ι → F := fun i => φ (Pi.single i 1)
  have hrepr (v : ι → F) : φ v = ∑ j, v j * x j := by
    have he := congrArg φ ((Pi.basisFun F ι).sum_repr v)
    simpa only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul,x] using he.symm
  refine ⟨-x, ?_⟩
  funext i
  have h := DFunLike.congr_fun hφ (Pi.single i 1)
  change φ (G *ᵥ Pi.single i 1) = f (Pi.single i 1) at h
  rw [Matrix.mulVec_single_one, hf, dotProduct_single, mul_one] at h
  rw [hrepr] at h
  rw [← h]
  change (∑ j, G i j * (-x j)) = ∑ j, G j i * x j
  apply Finset.sum_congr rfl
  intro j _
  rw [hskew i j,neg_mul_neg]
/-- Left multiplication strictly lowers rank if it kills a nonzero vector in
the image of the right factor. -/
theorem rank_mul_strict_of_kills_nonzero_range (D G : Matrix ι ι F)
    (b : ι → F) (hb : b ≠ 0) (hbG : b ∈ LinearMap.range G.mulVecLin)
    (hbD : D *ᵥ b = 0) : (D * G).rank < G.rank := by
  let W := LinearMap.range G.mulVecLin
  let f := D.mulVecLin.domRestrict W
  let u : W := ⟨b,hbG⟩
  have hu : u ∈ LinearMap.ker f := hbD
  have hnonzero : LinearMap.ker f ≠ ⊥ := by
    intro h
    rw [h] at hu
    exact hb (congrArg (fun w : W => w.val) ((Submodule.mem_bot F).mp hu))
  have hk : 0 < finrank F (LinearMap.ker f) :=
    Nat.pos_of_ne_zero (fun h => hnonzero (Submodule.finrank_eq_zero.mp h))
  have hrange : LinearMap.range f = LinearMap.range (D*G).mulVecLin := by
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨x,hx⟩ := w.property
      refine ⟨x,?_⟩
      change (D*G) *ᵥ x = D *ᵥ w.val
      rw [← mulVec_mulVec,show G *ᵥ x = w.val from hx]
    · rintro ⟨x,rfl⟩
      refine ⟨⟨G *ᵥ x,LinearMap.mem_range_self G.mulVecLin x⟩,?_⟩
      change D *ᵥ (G *ᵥ x) = (D*G) *ᵥ x
      exact mulVec_mulVec _ _ _
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange] at h
  change (D*G).rank + _ = G.rank at h
  omega
end MatchingRank
end
section
/-!
# Irreducibility forces nondegenerate kernel row coordinates
An annihilating ground-field row functional represents a nonzero vector
in the range of the generic skew matrix. Projecting it away strictly
reduces that rank while discarding a rank-at-most-one constant summand,
contradicting matching-count irreducibility.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {F r l : Type*} [Field F] [Fintype r] [DecidableEq r]
  [Fintype l] [DecidableEq l]
/-- All nonzero base-field row functionals are detected by the generic
paired kernel of a matching-count-irreducible representation. -/
theorem paired_kernelRowNondegenerate_of_irreducible (A : Matrix r (l ⊕ l) F)
    (hirr : ∀ B C : Matrix r (l ⊕ l) F, A = B+C →
      pairedMatchingCount A = B.rank + pairedMatchingCount C → B.rank = 0) :
    kernelRowNondegenerate (pairedMixedMatrix A)
      ((algebraMap (MvPolynomial (EdgeVariables (pairEdgeList r l)) F)
        (FractionRing (MvPolynomial (EdgeVariables (pairEdgeList r l)) F))).comp C) := by
  classical
  let es := pairEdgeList r l
  let G := pairedMixedMatrix A
  let φ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
    (algebraMap (MvPolynomial (EdgeVariables es) F)
      (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
  change kernelRowNondegenerate G φ
  intro b hb
  by_contra! hbad
  let z : PairVertex r l → FractionRing (MvPolynomial (EdgeVariables es) F) :=
    Sum.elim (φ ∘ b) 0
  have hz : z ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    intro he
    have hz' : φ (b i) = 0 := congrFun he (Sum.inl i)
    exact hi (φ.injective (hz'.trans (map_zero φ).symm))
  have hsG : ∀ i j, G i j = -G j i :=
    mixed_fraction_matrix_skew (pairedConstant A) (pairedConstant_skew A) es
  have hdot (v : PairVertex r l → FractionRing (MvPolynomial (EdgeVariables es) F))
      (hv : v ∈ LinearMap.ker G.mulVecLin) : z ⬝ᵥ v = 0 := by
    rw [dotProduct,Fintype.sum_sum_type]
    simpa only [z,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      Pi.zero_apply,zero_mul,sum_const_zero,add_zero] using hbad ⟨v,hv⟩
  have hmem := mem_range_of_annihilates_skew_kernel G hsG z hdot
  obtain ⟨P,B,hA,hB,hPb⟩ := exists_rank_one_row_projection A b hb φ
  let D : Matrix (PairVertex r l) (PairVertex r l)
      (FractionRing (MvPolynomial (EdgeVariables es) F)) :=
    Matrix.fromBlocks (P.map φ) 0 0 1
  have hzD : D *ᵥ z = 0 := rowBlockProjection_kills_lift
    (P.map φ) (φ ∘ b) hPb (c := l ⊕ l)
  have hstrict := rank_mul_strict_of_kills_nonzero_range D G z hz hmem hzD
  have hcong : pairedMixedMatrix (P*A) = D * G * Dᵀ := by
    apply mixed_rectangularAlternating_row_congruence A P es
    intro p hp _
    obtain ⟨i,rfl⟩ := (mem_pairEdgeList_iff p).mp hp
    exact ⟨Sum.inl i,Sum.inr i,rfl⟩
  have hdrop : (pairedMixedMatrix (P*A)).rank < (pairedMixedMatrix A).rank := by
    rw [hcong]
    exact (rank_mul_le_left _ _).trans_lt hstrict
  rw [paired_mixed_rank_eq_matchingCount (P*A),paired_mixed_rank_eq_matchingCount A] at hdrop
  have hle := pairedMatchingCount_add_le B (P*A)
  rw [← hA] at hle
  have heq : pairedMatchingCount A = B.rank + pairedMatchingCount (P*A) := by omega
  have hzer := hirr B (P*A) hA heq
  omega
/-- Matching-count irreducibility and nonzero base columns imply the
no-coloop condition for the original paired mixed matrix. -/
theorem paired_no_coloop_of_irreducible_nonzero_columns (A : Matrix r (l ⊕ l) F)
    (hirr : ∀ B C : Matrix r (l ⊕ l) F, A = B+C →
      pairedMatchingCount A = B.rank + pairedMatchingCount C → B.rank = 0)
    (hcol : ∀ j : l ⊕ l, A.col j ≠ 0) :
    ∀ a : PairVertex r l, kernelCoordinate (pairedMixedMatrix A) a ≠ 0 := by
  apply paired_no_coloop_of_kernelRowNondegenerate A (pairEdgeList r l) _ hcol
    (paired_kernelRowNondegenerate_of_irreducible A hirr)
  intro p hp _
  obtain ⟨i,hi⟩ := (mem_pairEdgeList_iff p).mp hp
  exact ⟨i,hi.symm⟩
end MatchingRank
end
section
/-!
# Removing isolated vertices from a mixed matrix
Reindexing by an embedding transports the all-edge determinant criterion.
Zero rows outside its image cannot occur in a maximal nonsingular
principal block, so the generic rank is preserved.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n d F : Type*} [DecidableEq n] [DecidableEq d] [Field F]
/-- Mapped edge deletion is equivalent to edge deletion before mapping
the vertex and principal index sets. -/
theorem edgeDeletion_map_vertices_iff
    (A : Matrix n n F) (g : d ↪ n) (es : List (d × d)) (s : Finset d) :
    EdgeDeletion A (es.map (Prod.map g g)) (s.map g) ↔
      EdgeDeletion (A.submatrix g g) es s := by
  induction es generalizing s with
  | nil =>
    change (principal A (s.map g)).det ≠ 0 ↔ (principal (A.submatrix g g) s).det ≠ 0
    let e : ↥s ≃ ↥(s.map g) := Finset.equivMap g s
    have he : (principal A (s.map g)).submatrix e e = principal (A.submatrix g g) s := by
      apply Matrix.ext
      intro i j
      rfl
    rw [← he, Matrix.det_submatrix_equiv_self]
  | cons p es ih =>
    rcases p with ⟨a,b⟩
    change (EdgeDeletion A (es.map (Prod.map g g)) (s.map g) ∨
      (g a ≠ g b ∧ g a ∈ s.map g ∧ g b ∈ s.map g ∧
        EdgeDeletion A (es.map (Prod.map g g)) (((s.map g).erase (g a)).erase (g b)))) ↔
      (EdgeDeletion (A.submatrix g g) es s ∨
        (a ≠ b ∧ a ∈ s ∧ b ∈ s ∧ EdgeDeletion (A.submatrix g g) es ((s.erase a).erase b)))
    have he : (((s.map g).erase (g a)).erase (g b)) = ((s.erase a).erase b).map g := by
      simp only [Finset.map_erase]
    rw [he,ih s,ih ((s.erase a).erase b)]
    simp only [g.injective.ne_iff,Finset.mem_map']
/-- Nonzero generic principal determinants are preserved under an
embedding of the complete marked input. -/
theorem mixed_fraction_det_map_vertices_iff
    (A : Matrix n n F) (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    (g : d ↪ n) (es : List (d × d)) (s : Finset d) :
    (principal (mixedFractionMatrix A (es.map (Prod.map g g))) (s.map g)).det ≠ 0 ↔
      (principal (mixedFractionMatrix (A.submatrix g g) es) s).det ≠ 0 := by
  rw [mixed_fraction_det_iff_edgeDeletion A hd hs,
    mixed_fraction_det_iff_edgeDeletion (A.submatrix g g)
      (fun i => hd (g i)) (fun i j => hs (g i) (g j)),
    edgeDeletion_map_vertices_iff]
variable [Fintype n] [Fintype d]
/-- Mapped marks and isolated complementary vertices have the same
generic rank as the restricted mixed matrix. -/
theorem mixed_fraction_rank_eq_of_isolated_outside_embedding
    (A : Matrix n n F) (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    (g : d ↪ n) (es : List (d × d))
    (hzero : ∀ i : n, i ∉ Set.range g → ∀ j : n, A i j = 0) :
    (mixedFractionMatrix A (es.map (Prod.map g g))).rank =
      (mixedFractionMatrix (A.submatrix g g) es).rank := by
  classical
  let E := es.map (Prod.map g g)
  let A' := A.submatrix g g
  let M := mixedFractionMatrix A E
  let N := mixedFractionMatrix A' es
  have hdM : ∀ i j, M i j = -M j i := mixed_fraction_matrix_skew _ hs E
  have hdN : ∀ i j, N i j = -N j i :=
    mixed_fraction_matrix_skew _ (fun i j => hs (g i) (g j)) es
  have hrow (i : n) (hi : i ∉ Set.range g) (j : n) : M i j = 0 := by
    change algebraMap _ _ (mixedEdgeMatrix A E i j) = 0
    rw [mixedEdgeMatrix_entry_eq_C_of_no_live_mark A E i j]
    · rw [hzero i hi j,map_zero,map_zero]
    · intro p hp _
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨fun he => hi ⟨q.1,(congrArg Prod.fst he).symm⟩,
        fun he => hi ⟨q.2,(congrArg Prod.snd he).symm⟩⟩
  change M.rank = N.rank
  apply le_antisymm
  · obtain ⟨T,_,hc,hdet⟩ := exists_full_rank_principal_superset M hdM ∅
      (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
    have hT (i : n) (hi : i ∈ T) : i ∈ Set.range g := by
      by_contra h
      exact hdet (Matrix.det_eq_zero_of_row_eq_zero ⟨i,hi⟩ (fun j => hrow i h j.val))
    let S := (Finset.univ : Finset d).filter (fun i => g i ∈ T)
    have hST : S.map g = T := by
      ext i
      constructor
      · intro hi
        obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
        exact (Finset.mem_filter.mp hj).2
      · intro hi
        obtain ⟨j,rfl⟩ := hT i hi
        exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
    have hSdet : (principal N S).det ≠ 0 := by
      apply (mixed_fraction_det_map_vertices_iff A hd hs g es S).mp
      change (principal M (S.map g)).det ≠ 0
      rwa [hST]
    have hS := Matrix.rank_submatrix_le N (Subtype.val : ↥S → d) (Subtype.val : ↥S → d)
    change (principal N S).rank ≤ N.rank at hS
    rw [Matrix.rank_of_det_ne_zero hSdet,Fintype.card_coe] at hS
    rwa [← hc,← hST,Finset.card_map]
  · obtain ⟨S,_,hc,hdet⟩ := exists_full_rank_principal_superset N hdN ∅
      (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
    let T := S.map g
    have hTdet : (principal M T).det ≠ 0 :=
      (mixed_fraction_det_map_vertices_iff A hd hs g es S).mpr hdet
    have hT := Matrix.rank_submatrix_le M (Subtype.val : ↥T → n) (Subtype.val : ↥T → n)
    change (principal M T).rank ≤ M.rank at hT
    rwa [Matrix.rank_of_det_ne_zero hTdet,Fintype.card_coe,Finset.card_map,hc] at hT
end MatchingRank
end
section
/-!
# Restricting the generic rank to a supported pair block
A constant matrix supported on a pair block, with exactly the original
marks on that block, has the generic rank of the smaller paired problem.
-/
open Finset Matrix
namespace MatchingRank
variable {F r l : Type*} [Field F] [Fintype r] [DecidableEq r]
  [Fintype l] [DecidableEq l]
/-- Generic rank localizes to a selected set of labels once both constant
columns and marks are supported on that set. -/
theorem paired_rank_eq_selected_of_exact_pair_marks
    (A : Matrix r (l ⊕ l) F) (J : Finset l)
    (es : List (PairVertex r l × PairVertex r l))
    (hmark : ∀ p, p ∈ es ↔ ∃ i ∈ J, p = pairEdge r i)
    (hzero : ∀ i : l, i ∉ J → ∀ a : r,
      A a (Sum.inl i) = 0 ∧ A a (Sum.inr i) = 0) :
    (mixedFractionMatrix (pairedConstant A) es).rank =
      (pairedMixedMatrix (selectedPairColumns A J)).rank := by
  classical
  let f : ↥J ↪ l := ⟨Subtype.val,Subtype.val_injective⟩
  let g : PairVertex r ↥J ↪ PairVertex r l :=
    (Function.Embedding.refl r).sumMap (f.sumMap f)
  let es' := pairEdgeList r ↥J
  let E := es'.map (Prod.map g g)
  have hmem (e : PairVertex r l × PairVertex r l) : e ∈ es ↔ e ∈ E := by
    rw [hmark e]
    constructor
    · rintro ⟨i,hi,rfl⟩
      apply List.mem_map.mpr
      refine ⟨pairEdge r (⟨i,hi⟩ : ↥J),?_,rfl⟩
      exact (mem_pairEdgeList_iff _).mpr ⟨_,rfl⟩
    · intro h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      obtain ⟨i,rfl⟩ := (mem_pairEdgeList_iff p).mp hp
      exact ⟨i.val,i.property,rfl⟩
  have hK : (pairedConstant A).submatrix g g = pairedConstant (selectedPairColumns A J) := by
    apply Matrix.ext
    rintro (i | i) (j | j) <;> rfl
  have hzr (i : PairVertex r l) (hi : i ∉ Set.range g)
      (j : PairVertex r l) : pairedConstant A i j = 0 := by
    rcases i with (i | (i | i))
    · exact (hi ⟨Sum.inl i,rfl⟩).elim
    · have hib : i ∉ J := fun h => hi ⟨Sum.inr (Sum.inl ⟨i,h⟩),rfl⟩
      rcases j with (j | j)
      · change -A j (Sum.inl i) = 0
        rw [(hzero i hib j).1,neg_zero]
      · rfl
    · have hib : i ∉ J := fun h => hi ⟨Sum.inr (Sum.inr ⟨i,h⟩),rfl⟩
      rcases j with (j | j)
      · change -A j (Sum.inr i) = 0
        rw [(hzero i hib j).2,neg_zero]
      · rfl
  have hEq :=
    mixed_fraction_rank_eq_of_edge_mem_iff (pairedConstant A)
      (pairedConstant_diag A) (pairedConstant_skew A) hmem
  rw [hEq]
  have hr := mixed_fraction_rank_eq_of_isolated_outside_embedding (pairedConstant A)
    (pairedConstant_diag A) (pairedConstant_skew A) g es' hzr
  rw [hK] at hr
  exact hr
end MatchingRank
end
section
/-!
# Excluding rank-deficient pairs
Every pair in an independent family has rank two. Restricting to the set
of pairs of rank two therefore preserves the maximum matching count.
-/
open Finset Matrix
namespace MatchingRank
variable {F r l : Type*} [Field F] [Fintype r] [DecidableEq r]
  [Fintype l] [DecidableEq l]
omit [DecidableEq r] [Fintype l] [DecidableEq l] in
/-- An independent paired family has full rank on each singleton pair
contained in the family. -/
theorem rank_singleton_pair_eq_two_of_mem_independent
    (A : Matrix r (l ⊕ l) F) (J : Finset l)
    (hJ : LinearIndependent F (selectedPairColumns A J).col)
    (i : l) (hi : i ∈ J) : (selectedPairColumns A {i}).rank = 2 := by
  let e₀ : ↥({i} : Finset l) ↪ ↥J :=
    ⟨fun a => ⟨a.val,by simpa only [Finset.mem_singleton.mp a.property] using hi⟩,
      fun a b h => Subtype.ext (congrArg (fun x : ↥J => x.val) h)⟩
  let e := e₀.sumMap e₀
  have h : LinearIndependent F (selectedPairColumns A {i}).col := by
    convert hJ.comp e e.injective using 1
    funext j a
    cases j <;> rfl
  have hr := (full_column_rank_iff_independent _).mpr h
  rwa [Fintype.card_sum,Fintype.card_coe,Finset.card_singleton] at hr
/-- There are no independent pairs exactly when each individual pair
has rank at most one. -/
theorem pairedMatchingCount_eq_zero_iff_singleton_rank_le_one
    (A : Matrix r (l ⊕ l) F) :
    pairedMatchingCount A = 0 ↔ ∀ i : l, (selectedPairColumns A {i}).rank ≤ 1 := by
  constructor
  · intro h i
    have hle := Matrix.rank_le_card_width (selectedPairColumns A {i})
    rw [Fintype.card_sum,Fintype.card_coe,Finset.card_singleton] at hle
    by_contra! hgt
    have he : (selectedPairColumns A {i}).rank = 2*({i} : Finset l).card := by
      rw [Finset.card_singleton]
      omega
    have hh := paired_mixed_rank_ge_of_full_pair_columns A {i} he
    rw [paired_mixed_rank_eq_matchingCount A,h,Finset.card_singleton] at hh
    omega
  · intro h
    obtain ⟨J,hJ,hr,_⟩ := paired_mixed_rank_of_maximum_independent_pairs A
    have hc : J.card = pairedMatchingCount A := by
      rw [paired_mixed_rank_eq_matchingCount A] at hr
      omega
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (hc.symm ▸ hp)
    have hrk := rank_singleton_pair_eq_two_of_mem_independent A J hJ i hi
    have hle := h i
    omega
/-- Removing pairs of rank at most one preserves the exact maximum
independent matching count. -/
theorem pairedMatchingCount_selectedPairColumns_eq_of_rank_bad_outside
    (A : Matrix r (l ⊕ l) F) (S : Finset l)
    (hbad : ∀ i : l, i ∉ S → (selectedPairColumns A {i}).rank ≤ 1) :
    pairedMatchingCount (selectedPairColumns A S) = pairedMatchingCount A := by
  classical
  let B := selectedPairColumns A S
  obtain ⟨J,hJ,hAmax,hAle⟩ := paired_mixed_rank_of_maximum_independent_pairs A
  obtain ⟨T,hT,hBmax,hBle⟩ := paired_mixed_rank_of_maximum_independent_pairs B
  have hJA : J.card = pairedMatchingCount A := by
    rw [paired_mixed_rank_eq_matchingCount A] at hAmax
    omega
  have hTB : T.card = pairedMatchingCount B := by
    rw [paired_mixed_rank_eq_matchingCount B] at hBmax
    omega
  have hJS : J ⊆ S := by
    intro i hi
    by_contra hx
    have h₂ := rank_singleton_pair_eq_two_of_mem_independent A J hJ i hi
    have h₁ := hbad i hx
    omega
  let J' : Finset ↥S := Finset.univ.filter (fun i : ↥S => i.val ∈ J)
  let ej : ↥J ≃ ↥J' :=
    { toFun := fun i => ⟨⟨i.val,hJS i.property⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩⟩
      invFun := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hJ' : LinearIndependent F (selectedPairColumns B J').col := by
    let e := Equiv.sumCongr ej.symm ej.symm
    convert hJ.comp e e.injective using 1
    funext j a
    cases j <;> rfl
  have hjc := Fintype.card_congr ej
  rw [Fintype.card_coe,Fintype.card_coe] at hjc
  let f : ↥S ↪ l := ⟨Subtype.val,Subtype.val_injective⟩
  let T' := T.map f
  let et : ↥T ≃ ↥T' := Finset.equivMap f T
  have hT' : LinearIndependent F (selectedPairColumns A T').col := by
    let e := Equiv.sumCongr et.symm et.symm
    convert hT.comp e e.injective using 1
    funext x a
    rcases x with (x | x)
    · have hx : (et.symm x).val.val = x.val :=
        congrArg Subtype.val (et.apply_symm_apply x)
      change A a (Sum.inl x.val) = A a (Sum.inl (et.symm x).val.val)
      rw [hx]
    · have hx : (et.symm x).val.val = x.val :=
        congrArg Subtype.val (et.apply_symm_apply x)
      change A a (Sum.inr x.val) = A a (Sum.inr (et.symm x).val.val)
      rw [hx]
  have hJ'le := hBle J' hJ'
  have hT'le := hAle T' hT'
  have ht'c : T'.card = T.card := Finset.card_map f
  change pairedMatchingCount B = pairedMatchingCount A
  omega
end MatchingRank
end
section
/-!
# Compressing a paired representation to basis rows
Selecting independent spanning rows preserves every paired column rank.
Decompositions and half-rank cost bounds lift back through the row
factor, which can only lower the summand and block ranks.
-/
open Finset Matrix Module
namespace MatchingRank
variable {F a r l c : Type*} [Field F] [Fintype a] [Fintype r]
  [Fintype l] [Fintype c] [DecidableEq a] [DecidableEq r] [DecidableEq l]
omit [Fintype a] [Fintype l] [DecidableEq a] [DecidableEq r] [DecidableEq l] in
/-- Selecting a basis among the rows gives a full-row-rank matrix and
a row factor that reconstructs every original row. -/
theorem exists_full_row_rank_basis_factor (A : Matrix r c F) :
    ∃ (k : ℕ) (g : Fin k ↪ r) (L : Matrix r (Fin k) F),
      (A.submatrix g id).rank = k ∧ A = L * (A.submatrix g id) := by
  classical
  obtain ⟨s,p,hp,hspan,hlin⟩ := exists_linearIndependent' F A.row
  let : Fintype s := Fintype.ofInjective p hp
  let k := Fintype.card s
  let e : Fin k ≃ s := (Fintype.equivFin s).symm
  let g : Fin k ↪ r := e.toEmbedding.trans ⟨p,hp⟩
  let C := A.submatrix g id
  have hC : LinearIndependent F C.row := hlin.comp e e.injective
  let b := Basis.span hC
  have hrange : Set.range C.row = Set.range (A.row ∘ p) := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e i,rfl⟩
    · rintro ⟨i,rfl⟩
      refine ⟨e.symm i,?_⟩
      change A.row (p (e (e.symm i))) = A.row (p i)
      rw [e.apply_symm_apply]
  let OrigRow (i : r) : Submodule.span F (Set.range C.row) :=
    ⟨A.row i,by rw [hrange,hspan]; exact Submodule.subset_span ⟨i,rfl⟩⟩
  let L : Matrix r (Fin k) F := Matrix.of (fun i j => b.repr (OrigRow i) j)
  refine ⟨k,g,L,?_ ,?_⟩
  · simpa only [Fintype.card_fin] using hC.rank_matrix
  · apply Matrix.ext
    intro i j
    have h := congrArg (Submodule.subtype (Submodule.span F (Set.range C.row)))
      (b.sum_repr (OrigRow i))
    have hbi (t : Fin k) : (b t : c → F) = C.row t := Basis.coe_span_apply hC t
    simp only [map_sum,map_smul,Submodule.subtype_apply,hbi] at h
    have hj := congrFun h j
    change A.row i j = (L*C) i j
    symm
    simpa only [Matrix.mul_apply,L,Matrix.of_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.row,OrigRow] using hj
omit [Fintype r] [Fintype l] [Fintype c] [DecidableEq a] [DecidableEq r] [DecidableEq l] in
/-- Multiplying rows commutes with restricting to a fixed collection of pairs. -/
theorem selectedPairColumns_left_mul
    (L : Matrix r a F) (A : Matrix a (l ⊕ l) F) (J : Finset l) :
    selectedPairColumns (L*A) J = L * selectedPairColumns A J := by
  ext i j
  rfl
omit [Fintype c] in
/-- A row map cannot increase the independent pair count. -/
theorem pairedMatchingCount_left_mul_le (L : Matrix r a F) (A : Matrix a (l ⊕ l) F) :
    pairedMatchingCount (L*A) ≤ pairedMatchingCount A := by
  obtain ⟨J,hJ,hmax,_⟩ := paired_mixed_rank_of_maximum_independent_pairs (L*A)
  obtain ⟨T,_,hT,hAle⟩ := paired_mixed_rank_of_maximum_independent_pairs A
  have hr := (full_column_rank_iff_independent _).mpr hJ
  rw [selectedPairColumns_left_mul L A J] at hr
  have hle := Matrix.rank_mul_le_right L (selectedPairColumns A J)
  have hup := Matrix.rank_le_card_width (selectedPairColumns A J)
  have he : (selectedPairColumns A J).rank = Fintype.card (↥J ⊕ ↥J) := by omega
  have hcmp := hAle J ((full_column_rank_iff_independent _).mp he)
  rw [paired_mixed_rank_eq_matchingCount] at hmax hT
  omega
omit [Fintype a] [Fintype r] [Fintype l] [Fintype c] [DecidableEq a] [DecidableEq r] [DecidableEq l] in
/-- A basis-row compression preserves every rank selected by pairs. -/
theorem rank_selectedPairColumns_eq_of_basis_factor (A : Matrix r (l ⊕ l) F)
    (k : ℕ) (g : Fin k ↪ r) (L : Matrix r (Fin k) F)
    (hA : A = L * (A.submatrix g id)) (J : Finset l) :
    (selectedPairColumns A J).rank = (selectedPairColumns (A.submatrix g id) J).rank := by
  apply le_antisymm
  · conv_lhs => rw [hA]
    rw [selectedPairColumns_left_mul]
    exact Matrix.rank_mul_le_right _ _
  · exact Matrix.rank_submatrix_le (selectedPairColumns A J) g id
omit [Fintype a] [DecidableEq a] [Fintype c] in
/-- Every basis-row compression preserves the exact matching count. -/
theorem pairedMatchingCount_eq_of_basis_factor (A : Matrix r (l ⊕ l) F)
    (k : ℕ) (g : Fin k ↪ r) (L : Matrix r (Fin k) F)
    (hA : A = L * (A.submatrix g id)) :
    pairedMatchingCount A = pairedMatchingCount (A.submatrix g id) := by
  have hlo : pairedMatchingCount A ≤ pairedMatchingCount (A.submatrix g id) := by
    conv_lhs => rw [hA]
    exact pairedMatchingCount_left_mul_le L (A.submatrix g id)
  obtain ⟨J,hJ,hmax,_⟩ := paired_mixed_rank_of_maximum_independent_pairs (A.submatrix g id)
  obtain ⟨T,_,hT,hAle⟩ := paired_mixed_rank_of_maximum_independent_pairs A
  have he := (full_column_rank_iff_independent _).mpr hJ
  rw [← rank_selectedPairColumns_eq_of_basis_factor A k g L hA J] at he
  have hcmp := hAle J ((full_column_rank_iff_independent _).mp he)
  rw [paired_mixed_rank_eq_matchingCount] at hmax hT
  omega
omit [Fintype c] in
/-- Matching-count irreducibility descends along any row factor with
equal matching count. -/
theorem paired_irreducible_of_row_factor
    (A : Matrix r (l ⊕ l) F) (C : Matrix a (l ⊕ l) F) (L : Matrix r a F)
    (hA : A = L*C) (hc : pairedMatchingCount A = pairedMatchingCount C)
    (hirr : ∀ B E : Matrix r (l ⊕ l) F, A = B+E →
      pairedMatchingCount A = B.rank + pairedMatchingCount E → B.rank = 0) :
    ∀ B E : Matrix a (l ⊕ l) F, C = B+E →
      pairedMatchingCount C = B.rank + pairedMatchingCount E → B.rank = 0 := by
  intro B E hC hs
  have h := pairedMatchingCount_add_le (L*B) (L*E)
  have hsum : A = L*B + L*E := by rw [hA,hC,Matrix.mul_add]
  rw [← hsum] at h
  have hr := Matrix.rank_mul_le_right L B
  have he := pairedMatchingCount_left_mul_le L E
  have hs' : pairedMatchingCount A = (L*B).rank + pairedMatchingCount (L*E) := by omega
  have hz := hirr (L*B) (L*E) hsum hs'
  omega
end MatchingRank
end
section
/-!
# Transporting a paired rank-cost certificate
The partition is a map to a finite type. Cost witnesses use a finite
standard indexing type so that they can be combined in a strong induction
over the number of paired labels.
-/
open Finset Matrix
namespace MatchingRank
variable {F a r l m : Type*} [Field F] [Fintype r] [Fintype a]
  [Fintype l] [DecidableEq r] [DecidableEq a] [DecidableEq l]
/-- The sum of half-ranks of the blocks of a partition of pair labels. -/
noncomputable def pairedPartitionCost {k : Type*} [Fintype k] [DecidableEq k]
    (A : Matrix r (l ⊕ l) F) (p : l → k) : ℕ :=
  ∑ j : k, (selectedPairColumns A (Finset.univ.filter fun i => p i = j)).rank / 2
/-- The cost inequality required for the paired matching certificate. -/
def PairedCostWitness (A : Matrix r (l ⊕ l) F) : Prop :=
  ∃ (B C : Matrix r (l ⊕ l) F) (m : ℕ) (p : l → Fin m),
    A = B+C ∧ B.rank + pairedPartitionCost C p ≤ pairedMatchingCount A
omit [Fintype a] [Fintype r] [DecidableEq a] [DecidableEq r] [DecidableEq l] in
/-- Renaming partition tags preserves the half-rank cost. -/
theorem pairedPartitionCost_equiv_comp {k q : Type*}
    [Fintype k] [DecidableEq k] [Fintype q] [DecidableEq q]
    (A : Matrix r (l ⊕ l) F) (p : l → k) (e : k ≃ q) :
    pairedPartitionCost A p = pairedPartitionCost A (e ∘ p) := by
  unfold pairedPartitionCost
  apply Fintype.sum_equiv e
  intro j
  have he : (Finset.univ.filter fun i : l => p i = j) =
      (Finset.univ.filter fun i : l => (e ∘ p) i = e j) := by
    ext i
    simp [Function.comp_apply]
  rw [he]
omit [Fintype a] [DecidableEq a] in
/-- A certificate may be assembled using any finite set of partition tags. -/
theorem pairedCostWitness_of_partition {k : Type*} [Fintype k] [DecidableEq k]
    (A B C : Matrix r (l ⊕ l) F) (p : l → k) (h : A = B+C)
    (hc : B.rank + pairedPartitionCost C p ≤ pairedMatchingCount A) :
    PairedCostWitness A := by
  classical
  let e := Fintype.equivFin k
  exact ⟨B,C,Fintype.card k,e ∘ p,h,(pairedPartitionCost_equiv_comp C p e) ▸ hc⟩
omit [Fintype a] [DecidableEq a] in
/-- With matching count zero, singleton blocks supply a zero-cost
certificate. -/
theorem pairedCostWitness_of_matchingCount_zero (A : Matrix r (l ⊕ l) F)
    (ha : pairedMatchingCount A = 0) : PairedCostWitness A := by
  classical
  apply pairedCostWitness_of_partition A 0 A id (by rw [zero_add])
  have hb := (pairedMatchingCount_eq_zero_iff_singleton_rank_le_one A).mp ha
  have hsum : pairedPartitionCost A id = 0 := by
    unfold pairedPartitionCost
    apply Finset.sum_eq_zero
    intro i _
    have hfilter : Finset.univ.filter (fun j : l => id j = i) = {i} := by
      ext j
      simp
    rw [hfilter]
    have hh := hb i
    omega
  simp [hsum,ha]
/-- A certificate for a row factor lifts without increasing any block rank. -/
theorem pairedCostWitness_of_row_factor
    (A : Matrix r (l ⊕ l) F) (C : Matrix a (l ⊕ l) F) (L : Matrix r a F)
    (hA : A = L*C) (hcount : pairedMatchingCount A = pairedMatchingCount C)
    (h : PairedCostWitness C) : PairedCostWitness A := by
  obtain ⟨B,D,m,p,hC,hbd⟩ := h
  have hsum : A = L*B + L*D := by rw [hA,hC,Matrix.mul_add]
  refine ⟨L*B,L*D,m,p,hsum,?_⟩
  have hcost : pairedPartitionCost (L*D) p ≤ pairedPartitionCost D p := by
    unfold pairedPartitionCost
    apply Finset.sum_le_sum
    intro k _
    rw [selectedPairColumns_left_mul]
    exact Nat.div_le_div_right (Matrix.rank_mul_le_right _ _)
  rw [hcount]
  exact (Nat.add_le_add (Matrix.rank_mul_le_right _ _) hcost).trans hbd
omit [Fintype a] [DecidableEq a] in
/-- A cost certificate for the remainder lifts through a constant
summand which accounts exactly for its rank in the matching count. -/
theorem pairedCostWitness_of_exact_constant_summand
    (A B C : Matrix r (l ⊕ l) F) (hA : A = B+C)
    (hcount : pairedMatchingCount A = B.rank + pairedMatchingCount C)
    (h : PairedCostWitness C) : PairedCostWitness A := by
  obtain ⟨D,E,m,p,hC,hDE⟩ := h
  refine ⟨B+D,E,m,p,by rw [hA,hC,add_assoc],?_⟩
  have hsub : (B+D).rank ≤ B.rank + D.rank := by
    have hsubspace : LinearMap.range (B+D).mulVecLin ≤
        LinearMap.range B.mulVecLin ⊔ LinearMap.range D.mulVecLin := by
      rintro _ ⟨v,rfl⟩
      change (B+D) *ᵥ v ∈ _
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self B.mulVecLin v)
        (LinearMap.mem_range_self D.mulVecLin v)
    exact (Submodule.finrank_mono hsubspace).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  omega
end MatchingRank
end
section
/-!
# Lifting a cost witness across deleted rank-deficient pairs
A zero extension lifts the first summand, and each omitted rank-at-most-one
pair is restored as its own zero-cost block.
-/
open Finset Matrix
namespace MatchingRank
variable {F r l : Type*} [Field F] [Fintype r] [DecidableEq r]
  [Fintype l] [DecidableEq l]
def zeroExtensionMatrix {u v : Type*} [DecidableEq v] (f : u ↪ v) :
    Matrix u v F :=
  Matrix.of fun i j => if f i = j then 1 else 0
omit [Fintype r] [DecidableEq r] in
theorem mul_zeroExtensionMatrix_apply_image {u v : Type*} [Fintype u] [DecidableEq v]
    (B : Matrix r u F) (f : u ↪ v) (i : r) (j : u) :
    (B * zeroExtensionMatrix (F := F) f) i (f j) = B i j := by
  classical
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp [zeroExtensionMatrix]
  · intro k _ hk
    have he : f k ≠ f j := fun h => hk (f.injective h)
    simp [zeroExtensionMatrix,he]
  · simp
omit [Fintype r] [DecidableEq r] in
theorem mul_zeroExtensionMatrix_apply_off_image {u v : Type*} [Fintype u] [DecidableEq v]
    (B : Matrix r u F) (f : u ↪ v) (i : r) (j : v) (h : ∀ k, f k ≠ j) :
    (B * zeroExtensionMatrix (F := F) f) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  simp [zeroExtensionMatrix,h k]
/-- A cost witness on the retained pairs lifts when all omitted pairs
have singleton rank at most one. -/
theorem pairedCostWitness_of_delete_rank_bad_pairs
    (A : Matrix r (l ⊕ l) F) (S : Finset l)
    (hbad : ∀ j : l, j ∉ S → (selectedPairColumns A {j}).rank ≤ 1)
    (h : PairedCostWitness (selectedPairColumns A S)) : PairedCostWitness A := by
  classical
  obtain ⟨B,C,m,p,hBC,hbudget⟩ := h
  let f₀ : ↥S ↪ l := ⟨Subtype.val,Subtype.val_injective⟩
  let f := f₀.sumMap f₀
  let P : Matrix r (l ⊕ l) F := B * zeroExtensionMatrix f
  let D := A - P
  let q (j : l) : Fin m ⊕ l :=
    if hj : j ∈ S then Sum.inl (p ⟨j,hj⟩) else Sum.inr j
  have hcount := pairedMatchingCount_selectedPairColumns_eq_of_rank_bad_outside A S hbad
  have hP : P.rank ≤ B.rank := Matrix.rank_mul_le_left _ _
  have hD : selectedPairColumns D S = C := by
    apply Matrix.ext
    intro i j
    change A i (f j) - P i (f j) = C i j
    rw [show P i (f j) = B i j from mul_zeroExtensionMatrix_apply_image B f i j]
    have he := congrFun (congrFun hBC i) j
    change A i (f j) = B i j + C i j at he
    rw [he,add_sub_cancel_left]
  have hinl (k : Fin m) :
      (selectedPairColumns D (Finset.univ.filter fun j : l => q j = Sum.inl k)).rank =
      (selectedPairColumns C (Finset.univ.filter fun j : ↥S => p j = k)).rank := by
    let L := (Finset.univ : Finset l).filter fun j => q j = Sum.inl k
    let V := (Finset.univ : Finset ↥S).filter fun j => p j = k
    have hL (j : l) : j ∈ L ↔ ∃ hj : j ∈ S, p ⟨j,hj⟩ = k := by
      by_cases hj : j ∈ S <;> simp [L,q,hj]
    let e₀ : ↥V ≃ ↥L :=
      { toFun := fun j => ⟨j.val.val,(hL _).mpr ⟨j.val.property,
          (Finset.mem_filter.mp j.property).2⟩⟩
        invFun := fun j =>
          ⟨⟨j.val,((hL _).mp j.property).choose⟩,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,((hL _).mp j.property).choose_spec⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e := Equiv.sumCongr e₀ e₀
    have hmat : (selectedPairColumns D L).submatrix id e = selectedPairColumns C V := by
      apply Matrix.ext
      rintro i (j | j)
      · exact congrFun (congrFun hD i) (Sum.inl j.val)
      · exact congrFun (congrFun hD i) (Sum.inr j.val)
    have hr := Matrix.rank_submatrix (selectedPairColumns D L) (Equiv.refl r) e
    change ((selectedPairColumns D L).submatrix id e).rank =
      (selectedPairColumns D L).rank at hr
    rw [hmat] at hr
    exact hr.symm
  have hinr (j : l) :
      (selectedPairColumns D (Finset.univ.filter fun i : l => q i = Sum.inr j)).rank / 2 = 0 := by
    let R := (Finset.univ : Finset l).filter fun i => q i = Sum.inr j
    have hR (i : l) : i ∈ R ↔ i = j ∧ i ∉ S := by
      by_cases hi : i ∈ S <;> simp [R,q,hi]
    change (selectedPairColumns D R).rank / 2 = 0
    by_cases hj : j ∈ S
    · have hempty : R = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨he,hn⟩ := (hR i).mp hi
        exact hn (he.symm ▸ hj)
      rw [hempty]
      have hle := Matrix.rank_le_card_width (selectedPairColumns D (∅ : Finset l))
      rw [Fintype.card_sum,Fintype.card_coe,Finset.card_empty] at hle
      omega
    · have hsingle : R = {j} := by
        ext i
        rw [hR,Finset.mem_singleton]
        exact ⟨And.left,fun hi => ⟨hi,hi.symm ▸ hj⟩⟩
      rw [hsingle]
      have hpadL (u : ↥S ⊕ ↥S) : f u ≠ Sum.inl j := by
        rcases u with (u | u)
        · intro he
          have hu : u.val = j := Sum.inl.inj he
          exact hj (hu ▸ u.property)
        · exact Sum.inr_ne_inl
      have hpadR (u : ↥S ⊕ ↥S) : f u ≠ Sum.inr j := by
        rcases u with (u | u)
        · exact Sum.inl_ne_inr
        · intro he
          have hu : u.val = j := Sum.inr.inj he
          exact hj (hu ▸ u.property)
      have hm : selectedPairColumns D {j} = selectedPairColumns A {j} := by
        apply Matrix.ext
        rintro i (a | a)
        · have ha : a.val = j := Finset.mem_singleton.mp a.property
          change A i (Sum.inl a.val) - P i (Sum.inl a.val) = A i (Sum.inl a.val)
          have hz : P i (Sum.inl j) = 0 := mul_zeroExtensionMatrix_apply_off_image B f i _ hpadL
          rw [ha,hz,sub_zero]
        · have ha : a.val = j := Finset.mem_singleton.mp a.property
          change A i (Sum.inr a.val) - P i (Sum.inr a.val) = A i (Sum.inr a.val)
          have hz : P i (Sum.inr j) = 0 := mul_zeroExtensionMatrix_apply_off_image B f i _ hpadR
          rw [ha,hz,sub_zero]
      rw [hm]
      have hb := hbad j hj
      omega
  have hc : pairedPartitionCost D q = pairedPartitionCost C p := by
    unfold pairedPartitionCost
    rw [Fintype.sum_sum_type]
    simp only [hinl,hinr,Finset.sum_const_zero,add_zero]
  refine pairedCostWitness_of_partition A P D q ?_ ?_
  · change A = P + (A-P)
    rw [add_sub_cancel]
  · rw [hc,← hcount]
    exact (Nat.add_le_add_right hP _).trans hbudget
end MatchingRank
end
section
/-!
# Adding a single block to a certificate on the complementary pairs
A recursive certificate can be extended by taking the next pair block as
one additional partition class, at the charge of its half-rank.
-/
open Finset Matrix
namespace MatchingRank
variable {F r l : Type*} [Field F] [Fintype r] [DecidableEq r]
  [Fintype l] [DecidableEq l]
/-- If one block's half-rank plus the complementary matching count fits
the original count, a cost certificate on the complementary block lifts. -/
theorem pairedCostWitness_of_complement_block
    (A : Matrix r (l ⊕ l) F) (X : Finset l)
    (hcost : pairedMatchingCount (selectedPairColumns A Xᶜ) +
      (selectedPairColumns A X).rank / 2 ≤ pairedMatchingCount A)
    (h : PairedCostWitness (selectedPairColumns A Xᶜ)) :
    PairedCostWitness A := by
  classical
  obtain ⟨B,C,m,p,hBC,hbudget⟩ := h
  let S := Xᶜ
  let f₀ : ↥S ↪ l := ⟨Subtype.val,Subtype.val_injective⟩
  let f := f₀.sumMap f₀
  let P : Matrix r (l ⊕ l) F := B * zeroExtensionMatrix f
  let D := A - P
  let q (j : l) : Fin m ⊕ Unit :=
    if hj : j ∈ S then Sum.inl (p ⟨j,hj⟩) else Sum.inr ()
  have hP : P.rank ≤ B.rank := Matrix.rank_mul_le_left _ _
  have hD : selectedPairColumns D S = C := by
    apply Matrix.ext
    intro i j
    change A i (f j) - P i (f j) = C i j
    rw [show P i (f j) = B i j from mul_zeroExtensionMatrix_apply_image B f i j]
    have he := congrFun (congrFun hBC i) j
    change A i (f j) = B i j + C i j at he
    rw [he,add_sub_cancel_left]
  have hinl (k : Fin m) :
      (selectedPairColumns D (Finset.univ.filter fun j : l => q j = Sum.inl k)).rank =
      (selectedPairColumns C (Finset.univ.filter fun j : ↥S => p j = k)).rank := by
    let L := (Finset.univ : Finset l).filter fun j => q j = Sum.inl k
    let V := (Finset.univ : Finset ↥S).filter fun j => p j = k
    have hL (j : l) : j ∈ L ↔ ∃ hj : j ∈ S, p ⟨j,hj⟩ = k := by
      by_cases hj : j ∈ S <;> simp [L,q,hj]
    let e₀ : ↥V ≃ ↥L :=
      { toFun := fun j => ⟨j.val.val,(hL _).mpr ⟨j.val.property,
          (Finset.mem_filter.mp j.property).2⟩⟩
        invFun := fun j =>
          ⟨⟨j.val,((hL _).mp j.property).choose⟩,Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,((hL _).mp j.property).choose_spec⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e := Equiv.sumCongr e₀ e₀
    have hmat : (selectedPairColumns D L).submatrix id e = selectedPairColumns C V := by
      apply Matrix.ext
      rintro i (j | j)
      · exact congrFun (congrFun hD i) (Sum.inl j.val)
      · exact congrFun (congrFun hD i) (Sum.inr j.val)
    have hr := Matrix.rank_submatrix (selectedPairColumns D L) (Equiv.refl r) e
    change ((selectedPairColumns D L).submatrix id e).rank =
      (selectedPairColumns D L).rank at hr
    rw [hmat] at hr
    exact hr.symm
  have hout : selectedPairColumns D X = selectedPairColumns A X := by
    apply Matrix.ext
    rintro i (a | a)
    · change A i (Sum.inl a.val) - P i (Sum.inl a.val) = A i (Sum.inl a.val)
      have ho (u : ↥S ⊕ ↥S) : f u ≠ Sum.inl a.val := by
        rcases u with (u | u)
        · intro he
          have hu : u.val = a.val := Sum.inl.inj he
          exact (Finset.mem_compl.mp u.property) (hu.symm ▸ a.property)
        · exact Sum.inr_ne_inl
      have hz : P i (Sum.inl a.val) = 0 := mul_zeroExtensionMatrix_apply_off_image B f i _ ho
      rw [hz,sub_zero]
    · change A i (Sum.inr a.val) - P i (Sum.inr a.val) = A i (Sum.inr a.val)
      have ho (u : ↥S ⊕ ↥S) : f u ≠ Sum.inr a.val := by
        rcases u with (u | u)
        · exact Sum.inl_ne_inr
        · intro he
          have hu : u.val = a.val := Sum.inr.inj he
          exact (Finset.mem_compl.mp u.property) (hu.symm ▸ a.property)
      have hz : P i (Sum.inr a.val) = 0 := mul_zeroExtensionMatrix_apply_off_image B f i _ ho
      rw [hz,sub_zero]
  have hfilter : (Finset.univ.filter fun i : l => q i = Sum.inr ()) = X := by
    ext i
    by_cases hi : i ∈ X <;> simp [q,S,hi]
  have hsum : pairedPartitionCost D q =
      pairedPartitionCost C p + (selectedPairColumns A X).rank / 2 := by
    unfold pairedPartitionCost
    rw [Fintype.sum_sum_type]
    have hright : (∑ j : Unit,
        (selectedPairColumns D (Finset.univ.filter fun i : l => q i = Sum.inr j)).rank / 2) =
        (selectedPairColumns D (Finset.univ.filter fun i : l => q i = Sum.inr ())).rank / 2 := by
      rw [Finset.sum_eq_single ()]
      · intro j _ hj
        exact (hj (Subsingleton.elim _ _)).elim
      · simp
    rw [hright,hfilter,hout]
    apply congrArg (fun t : ℕ => t + (selectedPairColumns A X).rank / 2)
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun t : ℕ => t / 2) (hinl j)
  refine pairedCostWitness_of_partition A P D q ?_ ?_
  · change A = P + (A-P)
    rw [add_sub_cancel]
  · rw [hsum]
    omega
end MatchingRank
end
section
/-!
# Strong induction from the reduced paired splitting step
This packages the ordinary rank and partition reductions around the
geometric splitting step. The premise is the nonempty cost block for
an irreducible representation with full row rank and rank-two pairs.
-/
open Finset Matrix
namespace MatchingRank
variable {F : Type*} [Field F]
/-- The reduced geometric splitting goal for a paired representation. -/
def PairedCostBlockSplit (r l : Type) [Fintype r] [DecidableEq r]
    [Fintype l] [DecidableEq l] (A : Matrix r (l ⊕ l) F) : Prop :=
  ∃ X : Finset l, X.Nonempty ∧
    pairedMatchingCount (selectedPairColumns A Xᶜ) +
      (selectedPairColumns A X).rank / 2 ≤ pairedMatchingCount A
/-- The reduced splitting statement suffices for the general rank-cost
certificate by strong induction on the number of pair labels. -/
theorem pairedCostWitness_of_reduced_split
    (step : ∀ (r l : Type) [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
      (A : Matrix r (l ⊕ l) F), A.rank = Fintype.card r →
      (∀ i : l, (selectedPairColumns A {i}).rank = 2) →
      0 < pairedMatchingCount A →
      (∀ B C : Matrix r (l ⊕ l) F, A = B+C →
        pairedMatchingCount A = B.rank + pairedMatchingCount C → B.rank = 0) →
      PairedCostBlockSplit r l A)
    (r l : Type) [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
    (A : Matrix r (l ⊕ l) F) :
    PairedCostWitness A := by
  classical
  suffices h : ∀ (n : ℕ) (R L : Type) [Fintype R] [DecidableEq R]
      [Fintype L] [DecidableEq L] (B : Matrix R (L ⊕ L) F),
      Fintype.card L = n → PairedCostWitness B from h _ r l A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R L _ _ _ _ A hcard
    obtain ⟨B,C,hA,hbudget,hirr⟩ := exists_irreducible_constant_summand A
    apply pairedCostWitness_of_exact_constant_summand A B C hA hbudget
    by_cases hz : pairedMatchingCount C = 0
    · exact pairedCostWitness_of_matchingCount_zero C hz
    let Good := (Finset.univ : Finset L).filter fun i => (selectedPairColumns C {i}).rank = 2
    by_cases hall : Good = Finset.univ
    · have htwo (i : L) : (selectedPairColumns C {i}).rank = 2 := by
        have hi : i ∈ Good := hall ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      obtain ⟨k,g,T,hfull,hfactor⟩ := exists_full_row_rank_basis_factor C
      let D := C.submatrix g id
      have heq := pairedMatchingCount_eq_of_basis_factor C k g T hfactor
      apply pairedCostWitness_of_row_factor C D T hfactor heq
      have hDfull : D.rank = Fintype.card (Fin k) := by
        rw [Fintype.card_fin]
        exact hfull
      have hDtwo (i : L) : (selectedPairColumns D {i}).rank = 2 :=
        (rank_selectedPairColumns_eq_of_basis_factor C k g T hfactor {i}).symm.trans (htwo i)
      have hDpos : 0 < pairedMatchingCount D := Nat.pos_of_ne_zero (fun h => hz (heq.trans h))
      have hDirr := paired_irreducible_of_row_factor C D T hfactor heq hirr
      obtain ⟨X,hX,hcost⟩ := step (Fin k) L D hDfull hDtwo hDpos hDirr
      have hXlt : Fintype.card ↥Xᶜ < n := by
        rw [Fintype.card_coe,Finset.card_compl,hcard]
        have hpos := Finset.card_pos.mpr hX
        have hle := Finset.card_le_univ X
        rw [hcard] at hle
        omega
      exact pairedCostWitness_of_complement_block D X hcost
        (ih _ hXlt (Fin k) ↥Xᶜ (selectedPairColumns D Xᶜ) rfl)
    · have hbad (i : L) (hi : i ∉ Good) : (selectedPairColumns C {i}).rank ≤ 1 := by
        have hb := Matrix.rank_le_card_width (selectedPairColumns C {i})
        rw [Fintype.card_sum,Fintype.card_coe,Finset.card_singleton] at hb
        have he : (selectedPairColumns C {i}).rank ≠ 2 :=
          fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        omega
      have hlt : Fintype.card ↥Good < n := by
        rw [Fintype.card_coe,← hcard,← Finset.card_univ]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _,hall⟩)
      exact pairedCostWitness_of_delete_rank_bad_pairs C Good hbad
        (ih _ hlt R ↥Good (selectedPairColumns C Good) rfl)
end MatchingRank
end
section
/-!
# The cost of an odd supported block
The generic mixed rank computes the exact contribution of a supported odd
block to the half-rank partition cost in Geelen--Iwata, Theorem 4.4.
-/
open Finset Matrix
namespace MatchingRank
variable {F r l : Type*} [Field F] [Fintype r] [Fintype l] [DecidableEq r] [DecidableEq l]
theorem pairedMatchingCount_le_half_rank (A : Matrix r (l ⊕ l) F) :
    pairedMatchingCount A ≤ A.rank / 2 := by
  obtain ⟨J, hJ, hRank, _⟩ := paired_mixed_rank_of_maximum_independent_pairs A
  have hJrank := (full_column_rank_iff_independent _).mpr hJ
  rw [Fintype.card_sum, Fintype.card_coe] at hJrank
  let j : ↥J ⊕ ↥J → l ⊕ l := Sum.map Subtype.val Subtype.val
  have hsub := Matrix.rank_submatrix_le A id j
  change (selectedPairColumns A J).rank ≤ A.rank at hsub
  rw [hJrank] at hsub
  unfold pairedMatchingCount
  omega
/-- A paired block of generic rank one below its supporting vertex count
contributes exactly the integer half of its constant rectangular rank. -/
theorem pairedMatchingCount_eq_half_rank_of_odd_row_support
    (A : Matrix r (l ⊕ l) F) (S : Finset r)
    (hs : Function.support A.row ⊆ S) (hodd : Odd S.card)
    (hmax : (pairedMixedMatrix A).rank + 1 = 2 * Fintype.card l + S.card) :
    pairedMatchingCount A = A.rank / 2 := by
  have hlow := pairedMatchingCount_le_half_rank A
  have hhigh := Matrix.rank_le_card_of_support_subset A S hs
  have hcounter := paired_mixed_rank_eq_matchingCount A
  obtain ⟨k,hk⟩ := hodd
  omega
end MatchingRank
end
section
/-!
# Finishing an odd paired cost block from its local ranks
The rank identity for the two restricted paired representations gives
additivity of matching counts. On the odd block, row support and its
realized mixed rank give matching count equal to half its ordinary rank.
-/
open Finset Matrix
namespace MatchingRank
variable {F : Type*} [Field F] {r l : Type}
  [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
omit [Fintype l] in
/-- A positive generic rank of a selected pair block implies that the
block contains at least one pair. -/
theorem nonempty_of_paired_selected_positive_rank
    (A : Matrix r (l ⊕ l) F) (J : Finset l)
    (h : 0 < (pairedMixedMatrix (selectedPairColumns A J)).rank) : J.Nonempty := by
  by_contra hn
  have hJ : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  rw [paired_mixed_rank_eq_matchingCount,Fintype.card_coe,hJ,Finset.card_empty] at h
  have hz : pairedMatchingCount (selectedPairColumns A (∅ : Finset l)) = 0 := by
    apply (pairedMatchingCount_eq_zero_iff_singleton_rank_le_one _).mpr
    intro i
    exact (Finset.notMem_empty _ i.property).elim
  omega
/-- Exact generic rank splitting and an odd top-block rank give the
nonempty cost block required by the general certificate induction. -/
theorem pairedCostBlockSplit_of_localized_ranks
    (A : Matrix r (l ⊕ l) F) (J : Finset l) (R : Finset r)
    (hsupp : Function.support (selectedPairColumns A J).row ⊆ R)
    (hodd : Odd R.card)
    (hpos : 0 < (pairedMixedMatrix (selectedPairColumns A J)).rank)
    (htop : (pairedMixedMatrix (selectedPairColumns A J)).rank + 1 =
      2*J.card + R.card)
    (hsum : (pairedMixedMatrix A).rank =
      (pairedMixedMatrix (selectedPairColumns A J)).rank +
      (pairedMixedMatrix (selectedPairColumns A Jᶜ)).rank) :
    PairedCostBlockSplit r l A := by
  refine ⟨J,nonempty_of_paired_selected_positive_rank A J hpos,?_⟩
  have hfloor := pairedMatchingCount_eq_half_rank_of_odd_row_support
    (selectedPairColumns A J) R hsupp hodd (by rwa [Fintype.card_coe])
  rw [← hfloor]
  have hcards := J.card_add_card_compl
  rw [paired_mixed_rank_eq_matchingCount A,
    paired_mixed_rank_eq_matchingCount (selectedPairColumns A J),
    paired_mixed_rank_eq_matchingCount (selectedPairColumns A Jᶜ),
    Fintype.card_coe,Fintype.card_coe] at hsum
  omega
end MatchingRank
end
section
/-!
# Normalizing paired row coordinates
An invertible row transformation preserves every selected pair rank,
the exact paired matching count, irreducibility and the reduced cost
split. Thus unit-column normalization loses no mathematical data.
-/
open Finset Matrix
namespace MatchingRank
variable {F : Type*} [Field F] {r l : Type}
  [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
omit [Fintype l] [DecidableEq l] in
/-- Invertible row multiplication preserves ordinary rank. -/
theorem rank_row_mul_eq_of_det_ne_zero {c : Type*} [Fintype c]
    (R : Matrix r r F) (A : Matrix r c F) (hR : R.det ≠ 0) :
    (R*A).rank = A.rank := by
  have hinv : R⁻¹ * (R*A) = A := by
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR),Matrix.one_mul]
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  have h := Matrix.rank_mul_le_right R⁻¹ (R*A)
  rwa [hinv] at h
omit [Fintype l] [DecidableEq l] in
/-- Invertible row multiplication preserves any selected pair rank. -/
theorem selectedPairRank_row_mul_eq
    (R : Matrix r r F) (A : Matrix r (l ⊕ l) F) (J : Finset l)
    (hR : R.det ≠ 0) :
    (selectedPairColumns (R*A) J).rank = (selectedPairColumns A J).rank := by
  rw [selectedPairColumns_left_mul]
  exact rank_row_mul_eq_of_det_ne_zero R _ hR
/-- Invertible row multiplication preserves the matching count. -/
theorem pairedMatchingCount_row_mul_eq
    (R : Matrix r r F) (A : Matrix r (l ⊕ l) F) (hR : R.det ≠ 0) :
    pairedMatchingCount (R*A) = pairedMatchingCount A := by
  have hinv : R⁻¹ * (R*A) = A := by
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR),Matrix.one_mul]
  refine le_antisymm (pairedMatchingCount_left_mul_le R A) ?_
  have h := pairedMatchingCount_left_mul_le R⁻¹ (R*A)
  rwa [hinv] at h
/-- Irreducibility is preserved by invertible row multiplication. -/
theorem paired_irreducible_row_mul
    (R : Matrix r r F) (A : Matrix r (l ⊕ l) F) (hR : R.det ≠ 0)
    (hirr : ∀ B C : Matrix r (l ⊕ l) F, A = B+C →
      pairedMatchingCount A = B.rank + pairedMatchingCount C → B.rank = 0) :
    ∀ B C : Matrix r (l ⊕ l) F, R*A = B+C →
      pairedMatchingCount (R*A) = B.rank + pairedMatchingCount C → B.rank = 0 := by
  have hinv : A = R⁻¹ * (R*A) := by
    rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR),Matrix.one_mul]
  exact paired_irreducible_of_row_factor A (R*A) R⁻¹ hinv
    (pairedMatchingCount_row_mul_eq R A hR).symm hirr
/-- A reduced cost split of an invertible row transform is a cost split
of the original matrix. -/
theorem pairedCostBlockSplit_of_invertible_row_mul
    (R : Matrix r r F) (A : Matrix r (l ⊕ l) F) (hR : R.det ≠ 0)
    (h : PairedCostBlockSplit r l (R*A)) : PairedCostBlockSplit r l A := by
  obtain ⟨J,hJ,hstep⟩ := h
  refine ⟨J,hJ,?_⟩
  rw [selectedPairColumns_left_mul,
    pairedMatchingCount_row_mul_eq R _ hR,
    selectedPairRank_row_mul_eq R A J hR,
    pairedMatchingCount_row_mul_eq R A hR] at hstep
  exact hstep
omit [Fintype l] [DecidableEq l] [DecidableEq r] in
/-- If each pair has rank two, every ordinary column is nonzero. -/
theorem paired_nonzero_columns_of_full_pair_ranks
    (A : Matrix r (l ⊕ l) F) (h : ∀ i : l, (selectedPairColumns A {i}).rank = 2) :
    ∀ j : l ⊕ l, A.col j ≠ 0 := by
  classical
  have hind (j : l) : LinearIndependent F (selectedPairColumns A {j}).col := by
    apply (full_column_rank_iff_independent _).mp
    rw [h,Fintype.card_sum,Fintype.card_coe,Finset.card_singleton]
  rintro (i | i)
  · exact LinearIndependent.ne_zero (Sum.inl ⟨i,Finset.mem_singleton_self i⟩) (hind i)
  · exact LinearIndependent.ne_zero (Sum.inr ⟨i,Finset.mem_singleton_self i⟩) (hind i)
end MatchingRank
end
section
/-!
# Odd-series data for an irreducible paired normal form
The original paired rank and principal avoidance are unchanged when
the original mark list is viewed as a finite set. This feeds the
non-singleton odd-class theorem using the identity-column leaves.
-/
open Finset Matrix
namespace MatchingRank
variable {F : Type*} [Field F] {r l : Type}
  [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
/-- A full-rank nonsingular principal minor avoiding a given vertex proves
that vertex is no coloop. -/
theorem kernelCoordinate_ne_zero_of_full_principal_avoidance
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (i : n) (s : Finset n) (hi : i ∉ s)
    (hcard : s.card = A.rank) (hdet : (principal A s).det ≠ 0) :
    kernelCoordinate A i ≠ 0 := by
  intro hz
  have hdrop := (kernelCoordinate_eq_zero_iff_column_deletion_rank_lt A i).mp hz
  let e : ↥s → {x // x ∉ ({i} : Finset n)} := fun a =>
    ⟨a.val,fun ha => hi (Finset.mem_singleton.mp ha ▸ a.property)⟩
  let B := A.submatrix id (Subtype.val : {x // x ∉ ({i} : Finset n)} → n)
  have hle := Matrix.rank_submatrix_le B (Subtype.val : ↥s → n) e
  change (principal A s).rank ≤ B.rank at hle
  rw [Matrix.rank_of_det_ne_zero hdet,Fintype.card_coe,hcard] at hle
  exact (not_lt_of_ge hle) hdrop
omit [Fintype r] [DecidableEq r] in
/-- The finite-set and enumerated-list forms of the original pair marks
have the same membership. -/
theorem mem_pairedMarkSet_toList_iff
    (p : PairVertex r l × PairVertex r l) :
    p ∈ (pairedMarkSet : Finset (PairVertex r l × PairVertex r l)).toList ↔
      p ∈ pairEdgeList r l := by
  simp [pairedMarkSet,Finset.mem_map,mem_pairEdgeList_iff]
/-- For an irreducible normalized matrix with rank-two pairs and positive
matching count, actual rank-saturated odd-series data exist. -/
theorem exists_paired_odd_series_of_identity_columns
    (A : Matrix r (l ⊕ l) F) (f : r ↪ (l ⊕ l)) (hA : A.submatrix id f = 1)
    (hpair : ∀ i : l, (selectedPairColumns A {i}).rank = 2)
    (hpos : 0 < pairedMatchingCount A)
    (hirr : ∀ B C : Matrix r (l ⊕ l) F, A = B+C →
      pairedMatchingCount A = B.rank + pairedMatchingCount C → B.rank = 0) :
    ∃ (S : Finset (PairVertex r l × PairVertex r l)) (x : PairVertex r l)
      (X : Finset (PairVertex r l)),
      pairedMarkSet ⊆ S ∧
      (mixedFractionMatrix (pairedConstant A) S.toList).rank = (pairedMixedMatrix A).rank ∧
      (∀ a, kernelCoordinate (mixedFractionMatrix (pairedConstant A) S.toList) a ≠ 0) ∧
      (∀ a b : PairVertex r l, a ≠ b →
        ((a,b) ∈ S ↔
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix (pairedConstant A) S.toList)) a =
          Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix (pairedConstant A) S.toList)) b)) ∧
      (∀ a, a ∈ X ↔
        Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix (pairedConstant A) S.toList)) a =
        Quotient.mk (kernelSeriesSetoid (mixedFractionMatrix (pairedConstant A) S.toList)) x) ∧
      Odd X.card ∧ 3 ≤ X.card ∧
      ((mixedFractionMatrix (pairedConstant A) S.toList).submatrix id
        (Subtype.val : ↥Xᶜ → PairVertex r l)).rank =
        (principal (mixedFractionMatrix (pairedConstant A) S.toList) Xᶜ).rank := by
  let E : Finset (PairVertex r l × PairVertex r l) := pairedMarkSet
  let M := pairedMixedMatrix A
  let U := mixedFractionMatrix (pairedConstant A) E.toList
  have hRank : U.rank = M.rank :=
    mixed_fraction_rank_eq_of_edge_mem_iff (pairedConstant A)
      (pairedConstant_diag A) (pairedConstant_skew A) mem_pairedMarkSet_toList_iff
  have hM : ∀ a, kernelCoordinate M a ≠ 0 :=
    paired_no_coloop_of_irreducible_nonzero_columns A hirr
      (paired_nonzero_columns_of_full_pair_ranks A hpair)
  have hs : ∀ a b, M a b = -M b a :=
    mixed_fraction_matrix_skew (pairedConstant A) (pairedConstant_skew A) (pairEdgeList r l)
  have havoidM (a : PairVertex r l) :
      ∃ s : Finset (PairVertex r l), a ∉ s ∧ s.card = M.rank ∧
        (principal M s).det ≠ 0 :=
    exists_avoiding_principal_of_kernelCoordinate_ne_zero M hs a (hM a)
  have havoidU := preserves_principal_avoidance_of_rank_preserving_mark_extension
    (pairedConstant A) (pairedConstant_diag A) (pairedConstant_skew A)
    (fun e => (mem_pairedMarkSet_toList_iff e).mpr) hRank.symm havoidM
  have hU (a : PairVertex r l) : kernelCoordinate U a ≠ 0 := by
    obtain ⟨s,ha,hcard,hdet⟩ := havoidU a
    exact kernelCoordinate_ne_zero_of_full_principal_avoidance U a s ha hcard hdet
  have hsing : U.rank < Fintype.card (PairVertex r l) := by
    obtain ⟨J,_,hr,_⟩ := paired_mixed_rank_of_maximum_independent_pairs A
    rw [paired_mixed_rank_eq_matchingCount] at hr
    have hc : 0 < J.card := by omega
    obtain ⟨j,_⟩ := Finset.card_pos.mp hc
    let u : PairVertex r l := Sum.inr (Sum.inl j)
    have hlt := Matrix.rank_le_card_width U
    refine lt_of_le_of_ne hlt (fun he => hU u ?_)
    have hd := det_ne_zero_of_rank_card U he
    have hker : LinearMap.ker U.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr
        (Matrix.mulVec_injective_iff_isUnit.mpr
          ((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hd)))
    apply LinearMap.ext
    intro v
    have hv : v.val = 0 := by
      let w : PairVertex r l → _ := v.val
      have hmem : w ∈ LinearMap.ker U.mulVecLin := v.property
      rw [hker] at hmem
      exact (Submodule.mem_bot _).mp hmem
    change v.val u = 0
    exact congrFun hv u
  obtain ⟨S,x,X,hES,hR,hno,hmark,hX,hodd,hlarge,hborder⟩ :=
    exists_nontrivial_odd_series_class_of_mark_or_leaf_cover
      (pairedConstant A) (pairedConstant_diag A) (pairedConstant_skew A) E hU hsing
      (paired_mark_or_leaf_cover_of_identity_columns A f hA)
  exact ⟨S,x,X,hES,hR.trans hRank,hno,hmark,hX,hodd,hlarge,hborder⟩
end MatchingRank
end
section
/-!
# Rank under specialization of an alternating polynomial matrix
-/
open Finset Matrix
namespace MatchingRank
variable {n P Q : Type*} [Fintype n] [DecidableEq n]
  [CommRing P] [IsDomain P] [CommRing Q] [IsDomain Q]
/-- A specialization into any domain cannot increase generic rank. -/
theorem fraction_rank_map_le_of_skew (A : Matrix n n P)
    (hskew : ∀ i j, A i j = -A j i) (φ : P →+* Q) :
    ((A.map φ).map (algebraMap Q (FractionRing Q))).rank ≤
      (A.map (algebraMap P (FractionRing P))).rank := by
  let u : P →+* FractionRing P := algebraMap P (FractionRing P)
  let v : P →+* FractionRing Q := (algebraMap Q (FractionRing Q)).comp φ
  let H := A.map v
  have hH (i j : n) : H i j = -H j i := by
    change v (A i j) = -v (A j i)
    rw [hskew i j, map_neg]
  have hnil : (principal H ∅).det ≠ 0 := by
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  obtain ⟨s, _, hc, hs⟩ := exists_full_rank_principal_superset H hH ∅ hnil
  have hvs : (principal H s).det = v (principal A s).det := by
    change (v.mapMatrix (principal A s)).det = _
    exact (RingHom.map_det v _).symm
  have hus : (principal (A.map u) s).det = u (principal A s).det := by
    change (u.mapMatrix (principal A s)).det = _
    exact (RingHom.map_det u _).symm
  have hsA : (principal A s).det ≠ 0 := by
    intro h
    rw [hvs, h, map_zero] at hs
    exact hs rfl
  have hsU : (principal (A.map u) s).det ≠ 0 := by
    rw [hus]
    exact map_ne_zero_iff u (IsFractionRing.injective P (FractionRing P)) |>.mpr hsA
  have hr := Matrix.rank_submatrix_le (A.map u) (Subtype.val : s → n) (Subtype.val : s → n)
  rw [Matrix.rank_of_det_ne_zero hsU, Fintype.card_coe, hc] at hr
  exact hr
/-- If specialization preserves the rank of a rank-additive alternating sum, it
preserves both summand ranks and their additivity. -/
theorem fraction_rank_pair_eq_of_sum_specialization
    (A B : Matrix n n P)
    (hsA : ∀ i j, A i j = -A j i) (hsB : ∀ i j, B i j = -B j i)
    (φ : P →+* Q) :
    let u := algebraMap P (FractionRing P)
    let v := (algebraMap Q (FractionRing Q)).comp φ
    (A.map u + B.map u).rank = (A.map u).rank + (B.map u).rank →
    (A.map v + B.map v).rank = (A.map u + B.map u).rank →
    (A.map v).rank = (A.map u).rank ∧ (B.map v).rank = (B.map u).rank ∧
      (A.map v + B.map v).rank = (A.map v).rank + (B.map v).rank := by
  intro u v hsum hspec
  have ha : (A.map v).rank ≤ (A.map u).rank := fraction_rank_map_le_of_skew A hsA φ
  have hb : (B.map v).rank ≤ (B.map u).rank := fraction_rank_map_le_of_skew B hsB φ
  let U := LinearMap.range (A.map v).mulVecLin
  let W := LinearMap.range (B.map v).mulVecLin
  have hsub : LinearMap.range (A.map v + B.map v).mulVecLin ≤ U ⊔ W := by
    rintro y ⟨x,hx⟩
    rw [← hx]
    change (A.map v + B.map v) *ᵥ x ∈ U ⊔ W
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  have hr : (A.map v + B.map v).rank ≤ (A.map v).rank + (B.map v).rank :=
    (Submodule.finrank_mono hsub).trans (Submodule.finrank_add_le_finrank_add_finrank U W)
  omega
end MatchingRank
end
section
/-!
# Removing extra edge marks by polynomial specialization
-/
open Finset Matrix MvPolynomial
end
section
/-!
# Specializing marks independently of their list order
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
local instance edgeVarsFintype : (es : List (n × n)) → Fintype (EdgeVariables es)
  | [] => inferInstanceAs (Fintype PEmpty)
  | _ :: es => by
    letI := edgeVarsFintype es
    exact inferInstanceAs (Fintype (Option (EdgeVariables es)))
omit [DecidableEq n] in
private theorem edgeAt_mem (es : List (n × n)) (v : EdgeVariables es) : edgeAt es v ∈ es := by
  induction es with
  | nil => exact v.elim
  | cons p ps ih =>
    cases v with
    | none => exact List.mem_cons_self
    | some u => exact List.mem_cons_of_mem _ (ih u)
omit [DecidableEq n] in
private theorem exists_edgeAt_of_mem (es : List (n × n)) {p : n × n} (hp : p ∈ es) :
    ∃ v : EdgeVariables es, edgeAt es v = p := by
  induction es with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨none,rfl⟩
    · obtain ⟨u,hu⟩ := ih hp
      exact ⟨some u,hu⟩
omit [DecidableEq n] in
private theorem edgeAt_injective (es : List (n × n)) (h : es.Nodup) :
    Function.Injective (edgeAt es) := by
  induction es with
  | nil =>
    intro v
    exact v.elim
  | cons p ps ih =>
    obtain ⟨hp, hs⟩ := List.nodup_cons.mp h
    intro v w eq
    cases v with
    | none =>
      cases w with
      | none => rfl
      | some w =>
        change p = edgeAt ps w at eq
        exact (hp (eq.symm ▸ edgeAt_mem ps w)).elim
    | some v =>
      cases w with
      | none =>
        change edgeAt ps v = p at eq
        exact (hp (eq ▸ edgeAt_mem ps v)).elim
      | some w => exact congrArg some (ih hs eq)
private theorem map_marked_entry {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (a b i j : n) : f (markedEdge R a b i j) = markedEdge S a b i j := by
  simp only [markedEdge, of_apply, map_sub]
  split <;> split <;> simp
private theorem mixedEdgeMatrix_entry_sum (A : Matrix n n F) (es : List (n × n)) (i j : n) :
    mixedEdgeMatrix A es i j = C (A i j) +
      ∑ v : EdgeVariables es, X v * markedEdge _ (edgeAt es v).1 (edgeAt es v).2 i j := by
  induction es with
  | nil => simp [mixedEdgeMatrix]
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let ρ := rename (Option.some : EdgeVariables ps → Option (EdgeVariables ps)) (R := F)
    change ρ (mixedEdgeMatrix A ps i j) + X none * markedEdge _ a b i j = _
    have hsum (k : EdgeVariables ((a,b)::ps) → MvPolynomial (Option (EdgeVariables ps)) F) :
        (∑ v, k v) = k none + ∑ v : EdgeVariables ps, k (some v) :=
      Fintype.sum_option k
    rw [ih, map_add, rename_C, map_sum, hsum]
    have hρX (v : EdgeVariables ps) : ρ (X v) = X (some v) := rename_X _ _
    have hρM (v : EdgeVariables ps) :
        ρ (markedEdge _ (edgeAt ps v).1 (edgeAt ps v).2 i j) =
          markedEdge _ (edgeAt ps v).1 (edgeAt ps v).2 i j :=
      map_marked_entry ρ.toRingHom _ _ _ _
    simp only [edgeAt, map_mul, hρX, hρM]
    abel
/-- Erase any extra mark variables, with no hypothesis on the order of the
two lists. Each requested mark must occur in the source, and the requested
list uses distinct labels. -/
theorem exists_mixedMarkSpecialization_of_mem {es fs : List (n × n)}
    (hd : es.Nodup) (h : ∀ e ∈ es, e ∈ fs) :
    ∃ φ : MvPolynomial (EdgeVariables fs) F →ₐ[F] MvPolynomial (EdgeVariables es) F,
      ∀ A : Matrix n n F, (mixedEdgeMatrix A fs).map φ = mixedEdgeMatrix A es := by
  classical
  have hv (v : EdgeVariables es) : ∃ w : EdgeVariables fs, edgeAt fs w = edgeAt es v :=
    exists_edgeAt_of_mem fs (h _ (edgeAt_mem es v))
  let f (v : EdgeVariables es) := (hv v).choose
  have hf (v : EdgeVariables es) : edgeAt fs (f v) = edgeAt es v := (hv v).choose_spec
  have hinj : Function.Injective f := by
    intro v w he
    apply edgeAt_injective es hd
    rw [← hf v, ← hf w, he]
  let t := (univ : Finset (EdgeVariables es)).image f
  have hpre (w : EdgeVariables fs) (hw : w ∈ t) : ∃ v, f v = w := by
    obtain ⟨v, _, e⟩ := Finset.mem_image.mp hw
    exact ⟨v,e⟩
  let g (w : EdgeVariables fs) : MvPolynomial (EdgeVariables es) F :=
    if hw : w ∈ t then X (hpre w hw).choose else 0
  have hgf (v : EdgeVariables es) : g (f v) = X v := by
    have ht : f v ∈ t := Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
    change (if hw : f v ∈ t then X (hpre (f v) hw).choose else 0) = X v
    rw [dif_pos ht]
    exact congrArg X (hinj (hpre (f v) ht).choose_spec)
  let φ := bind₁ g
  refine ⟨φ,?_⟩
  intro A
  apply Matrix.ext
  intro i j
  change φ (mixedEdgeMatrix A fs i j) = mixedEdgeMatrix A es i j
  rw [mixedEdgeMatrix_entry_sum, mixedEdgeMatrix_entry_sum, map_add, bind₁_C_right, map_sum]
  congr 1
  have hφX (w : EdgeVariables fs) : φ (X w) = g w := bind₁_X_right g w
  have hφMark (w : EdgeVariables fs) :
      φ (markedEdge _ (edgeAt fs w).1 (edgeAt fs w).2 i j) =
        markedEdge _ (edgeAt fs w).1 (edgeAt fs w).2 i j :=
    map_marked_entry φ.toRingHom _ _ _ _
  simp only [map_mul, hφX, hφMark]
  let p (w : EdgeVariables fs) :=
    g w * markedEdge (MvPolynomial (EdgeVariables es) F) (edgeAt fs w).1 (edgeAt fs w).2 i j
  change (∑ w, p w) = _
  have hzero (w : EdgeVariables fs) (_ : w ∈ Finset.univ) (hw : w ∉ t) : p w = 0 := by
    simp [p,g,hw]
  rw [← Finset.sum_subset (Finset.subset_univ t) hzero]
  change (∑ w ∈ (Finset.univ.image f), p w) = _
  rw [Finset.sum_image (fun _ _ _ _ eq => hinj eq)]
  exact Finset.sum_congr rfl (fun v _ => by simp [p,hgf,hf])
end MatchingRank
end
section
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
noncomputable def mixedCorrectionPolynomial
    (A K : Matrix n n F) (X : Finset n) (es : List (n × n)) :
    Matrix n n (MvPolynomial (EdgeVariables es) F) :=
  Matrix.of fun i j =>
    if i ∈ X ∧ j ∈ X then C (K i j) else mixedEdgeMatrix A es i j
noncomputable def mixedCorrectionFraction
    (A K : Matrix n n F) (X : Finset n) (es : List (n × n)) :
    Matrix n n (FractionRing (MvPolynomial (EdgeVariables es) F)) :=
  (mixedCorrectionPolynomial A K X es).map (algebraMap _ _)
/-- Removing extra marks at unchanged total rank preserves both ranks of a
rank-additive split obtained by correcting a constant principal block. -/
theorem mixedCorrection_rank_specializes
    (A K : Matrix n n F) (X : Finset n) {es fs : List (n × n)}
    (hm : ∃ φ : MvPolynomial (EdgeVariables fs) F →ₐ[F] MvPolynomial (EdgeVariables es) F,
      ∀ B : Matrix n n F, (mixedEdgeMatrix B fs).map φ = mixedEdgeMatrix B es)
    (hA : ∀ i j, A i j = -A j i) (hK : ∀ i j, K i j = -K j i)
    (hwhole : (mixedFractionMatrix A es).rank = (mixedFractionMatrix A fs).rank)
    (hadd : (mixedFractionMatrix A fs).rank =
      (mixedCorrectionFraction A K X fs).rank +
        (mixedFractionMatrix A fs - mixedCorrectionFraction A K X fs).rank) :
    (mixedCorrectionFraction A K X es).rank = (mixedCorrectionFraction A K X fs).rank ∧
    (mixedFractionMatrix A es - mixedCorrectionFraction A K X es).rank =
      (mixedFractionMatrix A fs - mixedCorrectionFraction A K X fs).rank ∧
    (mixedFractionMatrix A es).rank =
      (mixedCorrectionFraction A K X es).rank +
        (mixedFractionMatrix A es - mixedCorrectionFraction A K X es).rank := by
  obtain ⟨φ, hφ⟩ := hm
  let P := mixedEdgeMatrix A fs
  let Q := mixedCorrectionPolynomial A K X fs
  have hP : ∀ i j, P i j = -P j i := mixedEdgeMatrix_skew A hA fs
  have hQ (i j : n) : Q i j = -Q j i := by
    change (if i ∈ X ∧ j ∈ X then C (K i j) else P i j) =
      -(if j ∈ X ∧ i ∈ X then C (K j i) else P j i)
    by_cases hi : i ∈ X ∧ j ∈ X
    · rw [if_pos hi, if_pos hi.symm, hK i j, map_neg]
    · rw [if_neg hi, if_neg (fun hj => hi hj.symm), hP i j]
  have hPQ (i j : n) : (P - Q) i j = -(P - Q) j i := by
    simp only [Matrix.sub_apply, hP i j, hQ i j]
    abel
  have hmapQ : Q.map φ = mixedCorrectionPolynomial A K X es := by
    apply Matrix.ext
    intro i j
    change φ (if i ∈ X ∧ j ∈ X then C (K i j) else P i j) =
      if i ∈ X ∧ j ∈ X then C (K i j) else mixedEdgeMatrix A es i j
    split
    · exact algHom_C _ _
    · exact congrArg (fun B : Matrix n n (MvPolynomial (EdgeVariables es) F) => B i j) (hφ A)
  let u := algebraMap (MvPolynomial (EdgeVariables fs) F) (FractionRing (MvPolynomial (EdgeVariables fs) F))
  let v := algebraMap (MvPolynomial (EdgeVariables es) F) (FractionRing (MvPolynomial (EdgeVariables es) F))
  let w := v.comp φ.toRingHom
  have huP : P.map u = mixedFractionMatrix A fs := rfl
  have huQ : Q.map u = mixedCorrectionFraction A K X fs := rfl
  have hwP : P.map w = mixedFractionMatrix A es := by
    change (P.map φ).map v = _
    rw [show P.map φ = mixedEdgeMatrix A es from hφ A]
    rfl
  have hwQ : Q.map w = mixedCorrectionFraction A K X es := by
    change (Q.map φ).map v = _
    rw [hmapQ]
    rfl
  have hmapu : (P - Q).map u = P.map u - Q.map u := by
    apply Matrix.ext
    intro i j
    exact map_sub u (P i j) (Q i j)
  have hmapw : (P - Q).map w = P.map w - Q.map w := by
    apply Matrix.ext
    intro i j
    exact map_sub w (P i j) (Q i j)
  have hsumu : Q.map u + (P - Q).map u = P.map u := by
    rw [hmapu]
    abel
  have hsumw : Q.map w + (P - Q).map w = P.map w := by
    rw [hmapw]
    abel
  have hadd' : (Q.map u + (P - Q).map u).rank = (Q.map u).rank + ((P - Q).map u).rank := by
    rw [hsumu, hmapu, huP, huQ]
    exact hadd
  have hspec' : (Q.map w + (P - Q).map w).rank = (Q.map u + (P - Q).map u).rank := by
    rw [hsumw, hsumu, hwP, huP]
    exact hwhole
  have hout := fraction_rank_pair_eq_of_sum_specialization Q (P - Q) hQ hPQ φ.toRingHom hadd' hspec'
  change (Q.map w).rank = (Q.map u).rank ∧ ((P - Q).map w).rank = ((P - Q).map u).rank ∧
    (Q.map w + (P - Q).map w).rank = (Q.map w).rank + ((P - Q).map w).rank at hout
  rw [hsumw, hmapw, hmapu, hwP, hwQ, huP, huQ] at hout
  exact hout
end MatchingRank
end
section
/-!
# Identifying the two ranks of a corrected principal split
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
private noncomputable def splitIndex_MixedCorrectionBlocks (X : Finset n) : (↥X ⊕ ↥Xᶜ) ≃ n :=
  (Equiv.sumCongr (Equiv.refl ↥X)
    (Equiv.subtypeEquivRight (fun _ => Finset.mem_compl : ∀ i : n, i ∈ Xᶜ ↔ i ∉ X))).trans
    (Equiv.sumCompl (fun i : n => i ∈ X))
omit [Fintype n] in
theorem mixedCorrectionFraction_apply_inside
    (A K : Matrix n n F) (X : Finset n) (es : List (n × n)) (i j : ↥X) :
    mixedCorrectionFraction A K X es i.val j.val =
      ((algebraMap (MvPolynomial (EdgeVariables es) F)
        (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C) (K i.val j.val) := by
  change (algebraMap (MvPolynomial (EdgeVariables es) F) (FractionRing (MvPolynomial (EdgeVariables es) F))) (if i.val ∈ X ∧ j.val ∈ X then C (K i.val j.val) else mixedEdgeMatrix A es i.val j.val) = _
  rw [if_pos ⟨i.property,j.property⟩]
  rfl
omit [Fintype n] in
theorem mixedCorrectionFraction_apply_outside
    (A K : Matrix n n F) (X : Finset n) (es : List (n × n)) (i j : n)
    (hout : ¬(i ∈ X ∧ j ∈ X)) :
    mixedCorrectionFraction A K X es i j = mixedFractionMatrix A es i j := by
  change (algebraMap (MvPolynomial (EdgeVariables es) F) (FractionRing (MvPolynomial (EdgeVariables es) F))) (if i ∈ X ∧ j ∈ X then C (K i j) else mixedEdgeMatrix A es i j) = _
  rw [if_neg hout]
  rfl
/-- The rank of the corrected full matrix is the rank of the corresponding
four-block matrix. Its difference from the original has only the chosen
principal block, and has that block's rank. -/
theorem mixedCorrectionFraction_rank_blocks
    (A K : Matrix n n F) (X : Finset n) (es : List (n × n)) :
    let G := mixedFractionMatrix A es
    let Q := mixedCorrectionFraction A K X es
    let θ : F →+* FractionRing (MvPolynomial (EdgeVariables es) F) :=
      (algebraMap (MvPolynomial (EdgeVariables es) F)
        (FractionRing (MvPolynomial (EdgeVariables es) F))).comp C
    Q.rank =
      (Matrix.fromBlocks ((principal K X).map θ)
        (G.submatrix (Subtype.val : ↥X → n) (Subtype.val : ↥Xᶜ → n))
        (G.submatrix (Subtype.val : ↥Xᶜ → n) (Subtype.val : ↥X → n))
        (principal G Xᶜ)).rank ∧
    (G-Q).rank = (principal G X - (principal K X).map θ).rank := by
  intro G Q θ
  let e := splitIndex_MixedCorrectionBlocks X
  have hQ : Q.submatrix e e =
      Matrix.fromBlocks ((principal K X).map θ)
        (G.submatrix (Subtype.val : ↥X → n) (Subtype.val : ↥Xᶜ → n))
        (G.submatrix (Subtype.val : ↥Xᶜ → n) (Subtype.val : ↥X → n))
        (principal G Xᶜ) := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · exact mixedCorrectionFraction_apply_inside A K X es i j
    · exact mixedCorrectionFraction_apply_outside A K X es i.val j.val
        (fun h => (Finset.mem_compl.mp j.property) h.2)
    · exact mixedCorrectionFraction_apply_outside A K X es i.val j.val
        (fun h => (Finset.mem_compl.mp i.property) h.1)
    · exact mixedCorrectionFraction_apply_outside A K X es i.val j.val
        (fun h => (Finset.mem_compl.mp i.property) h.1)
  have hminus : (G-Q).submatrix e e =
      Matrix.fromBlocks (principal G X - (principal K X).map θ) 0 0
        (0 : Matrix ↥Xᶜ ↥Xᶜ _) := by
    apply Matrix.ext
    rintro (i | i) (j | j)
    · change G i.val j.val - Q i.val j.val = G i.val j.val - θ (K i.val j.val)
      have h : Q i.val j.val = θ (K i.val j.val) := mixedCorrectionFraction_apply_inside A K X es i j
      rw [h]
    · change G i.val j.val - Q i.val j.val = 0
      exact sub_eq_zero.mpr (mixedCorrectionFraction_apply_outside A K X es i.val j.val
        (fun h => (Finset.mem_compl.mp j.property) h.2)).symm
    · change G i.val j.val - Q i.val j.val = 0
      exact sub_eq_zero.mpr (mixedCorrectionFraction_apply_outside A K X es i.val j.val
        (fun h => (Finset.mem_compl.mp i.property) h.1)).symm
    · change G i.val j.val - Q i.val j.val = 0
      exact sub_eq_zero.mpr (mixedCorrectionFraction_apply_outside A K X es i.val j.val
        (fun h => (Finset.mem_compl.mp i.property) h.1)).symm
  constructor
  · rw [← hQ, Matrix.rank_submatrix Q e e]
  · rw [← Matrix.rank_submatrix (G-Q) e e, hminus,
      rank_fromBlocks_rect_diagonal, Matrix.rank_zero, add_zero]
end MatchingRank
end
section
/-!
# Mark descriptions of the corrected and residual polynomial matrices
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
private theorem mixed_sub_constant_entry (A K : Matrix n n F) (es : List (n × n)) (i j : n) :
    mixedEdgeMatrix A es i j - C (K i j) = mixedEdgeMatrix (A-K) es i j := by
  induction es with
  | nil => exact (map_sub C (A i j) (K i j)).symm
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    let f := rename (Option.some : EdgeVariables ps → Option (EdgeVariables ps)) (R := F)
    change f (mixedEdgeMatrix A ps i j) + X none * markedEdge _ a b i j - C (K i j) =
      f (mixedEdgeMatrix (A-K) ps i j) + X none * markedEdge _ a b i j
    have he : f (mixedEdgeMatrix A ps i j) - C (K i j) =
        f (mixedEdgeMatrix (A-K) ps i j) := by
      rw [← ih, map_sub, rename_C]
    rw [← he]
    abel
/-- Without crossing marks the two summands have complementary masked
lists. Each mask retains its variable indexing and makes omitted marks loops. -/
theorem mixedCorrectionPolynomial_eq_of_mask [Fintype n]
    (A K : Matrix n n F) (X : Finset n) (es : List (n × n))
    (he : ∀ a b : n, (a,b) ∈ es → (a ∈ X ↔ b ∈ X))
    (hK : ∀ i j : n, ¬(i ∈ X ∧ j ∈ X) → K i j = A i j) :
    mixedCorrectionPolynomial A K X es =
      (mixedEdgeMatrix K (es.map (maskInternalMark X))).map
        (rename (edgeVariablesMapEquiv (maskInternalMark X) es)) ∧
    mixedEdgeMatrix A es - mixedCorrectionPolynomial A K X es =
      (mixedEdgeMatrix (A-K) (es.map (maskInternalMark Xᶜ))).map
        (rename (edgeVariablesMapEquiv (maskInternalMark Xᶜ) es)) := by
  constructor
  · apply Matrix.ext
    intro i j
    exact (rename_mixedEdgeMatrix_mask_internal A K X es i j (hK i j)).symm
  · apply Matrix.ext
    intro i j
    let u := mixedEdgeMatrix A es i j
    change u - (if i ∈ X ∧ j ∈ X then C (K i j) else u) =
      rename (edgeVariablesMapEquiv (maskInternalMark Xᶜ) es)
        (mixedEdgeMatrix (A-K) (es.map (maskInternalMark Xᶜ)) i j)
    rw [rename_mixedEdgeMatrix_mask_internal (A-K) (A-K) Xᶜ es i j (fun _ => rfl)]
    by_cases h : i ∈ X ∧ j ∈ X
    · rw [if_pos h, if_neg (fun z => (Finset.mem_compl.mp z.1) h.1)]
      exact mixed_sub_constant_entry A K es i j
    · rw [if_neg h, sub_self]
      have hz : (A-K) i j = 0 := sub_eq_zero.mpr (hK i j h).symm
      by_cases hc : i ∈ Xᶜ ∧ j ∈ Xᶜ
      · rw [if_pos hc,hz,map_zero]
      · rw [if_neg hc]
        have hs : ¬(i ∈ X ↔ j ∈ X) := by
          intro hiff
          by_cases hi : i ∈ X
          · exact h ⟨hi,hiff.mp hi⟩
          · exact hc ⟨Finset.mem_compl.mpr hi,Finset.mem_compl.mpr (fun hj => hi (hiff.mpr hj))⟩
        rw [mixedEdgeMatrix_entry_eq_C_of_no_live_mark _ _ _ _ ?_,hz,map_zero]
        intro p hp _
        obtain ⟨a,b⟩ := p
        exact ⟨fun hij => hs (he i j (hij.symm ▸ hp)),
          fun hij => hs ((he j i (hij.symm ▸ hp)).symm)⟩
end MatchingRank
end
section
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {n F : Type*} [Fintype n] [DecidableEq n] [Field F]
private theorem fraction_rank_rename_of_skew {s t : Type*} (e : s ≃ t)
    (A : Matrix n n (MvPolynomial s F)) (h : ∀ i j, A i j = -A j i) :
    ((A.map (rename e)).map (algebraMap _ (FractionRing (MvPolynomial t F)))).rank =
      (A.map (algebraMap _ (FractionRing (MvPolynomial s F)))).rank := by
  let f := rename e (R := F)
  let g := rename e.symm (R := F)
  have hgf : g.comp f = AlgHom.id F _ := by
    ext v
    simp [f,g]
  have hA : (A.map f).map g = A := by
    apply Matrix.ext
    intro i j
    exact AlgHom.congr_fun hgf (A i j)
  have hB (i j : n) : (A.map f) i j = -(A.map f) j i := by
    change f (A i j) = -f (A j i)
    rw [h i j,map_neg]
  have hle := fraction_rank_map_le_of_skew A h f.toRingHom
  have hge := fraction_rank_map_le_of_skew (A.map f) hB g.toRingHom
  change (((A.map f).map g).map (algebraMap _ (FractionRing (MvPolynomial s F)))).rank ≤
    ((A.map f).map (algebraMap _ (FractionRing (MvPolynomial t F)))).rank at hge
  rw [hA] at hge
  exact le_antisymm hle hge
/-- The two generic ranks are computed by the independently marked lists
with the opposite side's marks replaced by loops. -/
theorem mixedCorrectionFraction_rank_masks
    (A K : Matrix n n F) (X : Finset n) (es : List (n × n))
    (he : ∀ a b : n, (a,b) ∈ es → (a ∈ X ↔ b ∈ X))
    (hK : ∀ i j : n, ¬(i ∈ X ∧ j ∈ X) → K i j = A i j)
    (hsA : ∀ i j, A i j = -A j i) (hsK : ∀ i j, K i j = -K j i) :
    (mixedCorrectionFraction A K X es).rank =
      (mixedFractionMatrix K (es.map (maskInternalMark X))).rank ∧
    (mixedFractionMatrix A es - mixedCorrectionFraction A K X es).rank =
      (mixedFractionMatrix (A-K) (es.map (maskInternalMark Xᶜ))).rank := by
  obtain ⟨hmQ,hmP⟩ := mixedCorrectionPolynomial_eq_of_mask A K X es he hK
  have hsD (i j : n) : (A-K) i j = -(A-K) j i := by
    simp only [Matrix.sub_apply, hsA i j, hsK i j]
    abel
  constructor
  · unfold mixedCorrectionFraction
    rw [hmQ]
    exact fraction_rank_rename_of_skew _ _ (mixedEdgeMatrix_skew K hsK _)
  · let u := algebraMap (MvPolynomial (EdgeVariables es) F) (FractionRing (MvPolynomial (EdgeVariables es) F))
    have hmap : (mixedEdgeMatrix A es - mixedCorrectionPolynomial A K X es).map u =
        mixedFractionMatrix A es - mixedCorrectionFraction A K X es := by
      apply Matrix.ext
      intro i j
      exact map_sub u _ _
    rw [← hmap,hmP]
    exact fraction_rank_rename_of_skew _ _ (mixedEdgeMatrix_skew (A-K) hsD _)
end MatchingRank
end
section
/-!
# Loop marks do not affect generic rank
A self-edge cannot be used by the all-edge determinant recurrence.
So loop marks can be dropped without changing any generic principal
nonsingularity or the resulting matrix rank.
-/
open Finset Matrix
namespace MatchingRank
variable {n F : Type*} [DecidableEq n] [Field F]
/-- Dropping all self-edges preserves the edge-deletion certificate. -/
theorem edgeDeletion_filter_nonloops_iff
    (A : Matrix n n F) (es : List (n × n)) (s : Finset n) :
    EdgeDeletion A (es.filter (fun e => decide (e.1 ≠ e.2))) s ↔
      EdgeDeletion A es s := by
  induction es generalizing s with
  | nil => rfl
  | cons p es ih =>
    rcases p with ⟨a,b⟩
    by_cases hab : a = b
    · simpa [List.filter_cons,EdgeDeletion,hab] using ih s
    · have hkeep : decide (a ≠ b) = true := decide_eq_true hab
      simp only [List.filter_cons,hkeep,if_true,EdgeDeletion,ih]
variable [Fintype n]
/-- Removing loop marks preserves the full generic rank. -/
theorem mixed_fraction_rank_filter_nonloops
    (A : Matrix n n F) (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    (es : List (n × n)) :
    (mixedFractionMatrix A (es.filter (fun e => decide (e.1 ≠ e.2)))).rank =
      (mixedFractionMatrix A es).rank := by
  let ts := es.filter (fun e => decide (e.1 ≠ e.2))
  let G := mixedFractionMatrix A ts
  let H := mixedFractionMatrix A es
  have hdet (s : Finset n) : (principal G s).det ≠ 0 ↔ (principal H s).det ≠ 0 :=
    (mixed_fraction_det_iff_edgeDeletion A hd hs ts s).trans
      ((edgeDeletion_filter_nonloops_iff A es s).trans
        (mixed_fraction_det_iff_edgeDeletion A hd hs es s).symm)
  change G.rank = H.rank
  apply le_antisymm
  · obtain ⟨s,_,hc,hD⟩ := exists_full_rank_principal_superset G
      (mixed_fraction_matrix_skew A hs ts) ∅ (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
    have hr := Matrix.rank_submatrix_le H (Subtype.val : ↥s → n) (Subtype.val : ↥s → n)
    change (principal H s).rank ≤ H.rank at hr
    rwa [Matrix.rank_of_det_ne_zero ((hdet s).mp hD),Fintype.card_coe,hc] at hr
  · obtain ⟨s,_,hc,hD⟩ := exists_full_rank_principal_superset H
      (mixed_fraction_matrix_skew A hs es) ∅ (by rw [Matrix.det_isEmpty]; exact one_ne_zero)
    have hr := Matrix.rank_submatrix_le G (Subtype.val : ↥s → n) (Subtype.val : ↥s → n)
    change (principal G s).rank ≤ G.rank at hr
    rwa [Matrix.rank_of_det_ne_zero ((hdet s).mpr hD),Fintype.card_coe,hc] at hr
variable {r l : Type*} [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
/-- The localized paired-rank theorem also permits unused loops in the
ambient mark list, since they do not change generic rank. -/
theorem paired_rank_eq_selected_of_exact_live_pair_marks
    (A : Matrix r (l ⊕ l) F) (J : Finset l)
    (es : List (PairVertex r l × PairVertex r l))
    (hmark : ∀ p, p.1 ≠ p.2 → (p ∈ es ↔ ∃ i ∈ J, p = pairEdge r i))
    (hzero : ∀ i : l, i ∉ J → ∀ a : r,
      A a (Sum.inl i) = 0 ∧ A a (Sum.inr i) = 0) :
    (mixedFractionMatrix (pairedConstant A) es).rank =
      (pairedMixedMatrix (selectedPairColumns A J)).rank := by
  rw [← mixed_fraction_rank_filter_nonloops (pairedConstant A)
    (pairedConstant_diag A) (pairedConstant_skew A) es]
  apply paired_rank_eq_selected_of_exact_pair_marks A J _ _ hzero
  intro p
  simp only [List.mem_filter,decide_eq_true_eq]
  constructor
  · exact fun ⟨h,hn⟩ => (hmark p hn).mp h
  · rintro ⟨i,hi,rfl⟩
    have hne : (pairEdge r i).1 ≠ (pairEdge r i).2 := by simp [pairEdge]
    exact ⟨(hmark _ hne).mpr ⟨i,hi,rfl⟩,hne⟩
end MatchingRank
end
section
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {r l F L : Type*} [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
  [Field F] [Field L]
/-- In a rank-splitting decomposition, an unmarked pair on one side has
zero constant columns on that side if the full kernel separates base-field
row functionals. The marks on the side may include inactive loops. -/
theorem paired_constant_columns_zero_off_live_mark_block
    (B : Matrix r (l ⊕ l) F) (J : Finset l)
    (es : List (PairVertex r l × PairVertex r l))
    (hmark : ∀ p ∈ es, p.1 ≠ p.2 → ∃ j ∈ J, p = pairEdge r j)
    (ψ : MvPolynomial (EdgeVariables es) F →+* L)
    (G H : Matrix (PairVertex r l) (PairVertex r l) L)
    (hG : G = (mixedEdgeMatrix (pairedConstant B) es).map ψ + H)
    (hRank : G.rank = ((mixedEdgeMatrix (pairedConstant B) es).map ψ).rank + H.rank)
    (hKernel : kernelRowNondegenerate G (ψ.comp C))
    (i : l) (hi : i ∉ J) :
    (∀ a : r, B a (Sum.inl i) = 0) ∧ (∀ a : r, B a (Sum.inr i) = 0) := by
  let U := (mixedEdgeMatrix (pairedConstant B) es).map ψ
  have hstep (t : l ⊕ l) (ht : t = Sum.inl i ∨ t = Sum.inr i) :
      ∀ a : r, B a t = 0 := by
    have hmarkfree (p : PairVertex r l × PairVertex r l) (hp : p ∈ es) (hn : p.1 ≠ p.2) :
        Sum.inr t ≠ p.1 ∧ Sum.inr t ≠ p.2 := by
      obtain ⟨j,hj,rfl⟩ := hmark p hp hn
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      rcases ht with rfl | rfl <;> simp [pairEdge,hij]
    have hv (v : PairVertex r l) (p : PairVertex r l × PairVertex r l) (hp : p ∈ es)
        (hn : p.1 ≠ p.2) : (Sum.inr t,v) ≠ p ∧ (v,Sum.inr t) ≠ p :=
      ⟨fun h => (hmarkfree p hp hn).1 (congrArg Prod.fst h),
        fun h => (hmarkfree p hp hn).2 (congrArg Prod.snd h)⟩
    have hrow (a : r) : U (Sum.inr t) (Sum.inl a) = (ψ.comp C) (-B a t) := by
      change ψ (mixedEdgeMatrix (pairedConstant B) es (Sum.inr t) (Sum.inl a)) = _
      rw [mixedEdgeMatrix_entry_eq_C_of_no_live_mark _ _ _ _ (hv _)]
      rfl
    have hcol (j : l ⊕ l) : U (Sum.inr t) (Sum.inr j) = 0 := by
      change ψ (mixedEdgeMatrix (pairedConstant B) es (Sum.inr t) (Sum.inr j)) = _
      rw [mixedEdgeMatrix_entry_eq_C_of_no_live_mark _ _ _ _ (hv _)]
      change ψ (C 0) = 0
      exact map_zero (ψ.comp C)
    have hz := constant_column_eq_zero_of_rank_split G U H (ψ.comp C) hG hRank
      hKernel t (fun a => -B a t) hrow hcol
    intro a
    exact neg_eq_zero.mp (congrFun hz a)
  exact ⟨hstep _ (Or.inl rfl), hstep _ (Or.inr rfl)⟩
end MatchingRank
end
section
open Finset Matrix
namespace MatchingRank
variable {r l F : Type*} [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l] [Field F]
def classPairedLabels (X : Finset (PairVertex r l)) : Finset l :=
  Finset.univ.filter (fun i => Sum.inr (Sum.inl i) ∈ X)
omit [Fintype r] in
@[simp] theorem mem_classPairedLabels (X : Finset (PairVertex r l)) (i : l) :
    i ∈ classPairedLabels X ↔ Sum.inr (Sum.inl i) ∈ X := by
  simp [classPairedLabels]
theorem classPairedLabels_compl (X : Finset (PairVertex r l)) :
    classPairedLabels Xᶜ = (classPairedLabels X)ᶜ := by
  ext i
  simp
theorem live_pairMark_mem_mask_iff (X : Finset (PairVertex r l))
    (hpair : ∀ i : l, Sum.inr (Sum.inl i) ∈ X ↔ Sum.inr (Sum.inr i) ∈ X)
    (p : PairVertex r l × PairVertex r l) (hp : p.1 ≠ p.2) :
    p ∈ (pairEdgeList r l).map (maskInternalMark X) ↔
      ∃ i ∈ (classPairedLabels X)ᶜ, p = pairEdge r i := by
  constructor
  · intro hm
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    obtain ⟨i,rfl⟩ := (mem_pairEdgeList_iff q).mp hq
    by_cases hi : Sum.inr (Sum.inl i) ∈ X
    · have hz : maskInternalMark X (pairEdge r i) =
          (Sum.inr (Sum.inl i),Sum.inr (Sum.inl i)) := by
        simp [maskInternalMark,pairEdge,hi,(hpair i).mp hi]
      rw [← he,hz] at hp
      exact (hp rfl).elim
    · have hz : maskInternalMark X (pairEdge r i) = pairEdge r i := by
        simp [maskInternalMark,pairEdge,hi]
      exact ⟨i,by simpa using hi,he.symm.trans hz⟩
  · rintro ⟨i,hi,rfl⟩
    have hn : Sum.inr (Sum.inl i) ∉ X := by simpa using hi
    exact List.mem_map.mpr ⟨pairEdge r i,(mem_pairEdgeList_iff _).mpr ⟨i,rfl⟩,
      by simp [maskInternalMark,pairEdge,hn]⟩
theorem card_of_class_paired (X : Finset (PairVertex r l))
    (hpair : ∀ i : l, Sum.inr (Sum.inl i) ∈ X ↔ Sum.inr (Sum.inr i) ∈ X) :
    X.card = (leftPart X).card + 2 * (classPairedLabels X).card := by
  have h₁ : leftPart (rightPart X) = classPairedLabels X := by ext i; simp
  have h₂ : rightPart (rightPart X) = classPairedLabels X := by ext i; simp [hpair]
  have h := card_sum_parts X
  rw [card_sum_parts (rightPart X),h₁,h₂] at h
  omega
theorem pairedConstant_sub (A B : Matrix r (l ⊕ l) F) :
    pairedConstant A - pairedConstant B = pairedConstant (A-B) := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> simp [pairedConstant,Matrix.sub_apply,sub_eq_add_neg,add_comm]
omit [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l] in
theorem exists_constant_of_bipartite_blocks (K : Matrix (PairVertex r l) (PairVertex r l) F)
    (hs : ∀ i j, K i j = -K j i) (hr : ∀ a b : r, K (Sum.inl a) (Sum.inl b) = 0)
    (hc : ∀ i j : l ⊕ l, K (Sum.inr i) (Sum.inr j) = 0) :
    ∃ B : Matrix r (l ⊕ l) F, K = pairedConstant B := by
  refine ⟨Matrix.of (fun a i => K (Sum.inl a) (Sum.inr i)),?_⟩
  apply Matrix.ext
  rintro (i | i) (j | j)
  · exact hr i j
  · rfl
  · exact hs _ _
  · exact hc i j
end MatchingRank
end
section
/-!
# The corrected odd-class data in a paired normal form
An irreducible identity-column representation with full-rank pairs has
a nontrivial odd series class. Its rank-preserving constant correction
is itself the alternating representation of a rectangular matrix.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {F : Type*} [Field F] {r l : Type}
  [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
/-- The full odd-block data with a base-field bipartite correction,
ready for specializing newly added mark variables to zero. -/
theorem exists_corrected_paired_odd_block_of_identity_columns
    (A : Matrix r (l ⊕ l) F) (f : r ↪ (l ⊕ l)) (hA : A.submatrix id f = 1)
    (hpair : ∀ i : l, (selectedPairColumns A {i}).rank = 2)
    (hpos : 0 < pairedMatchingCount A)
    (hirr : ∀ B C : Matrix r (l ⊕ l) F, A = B+C →
      pairedMatchingCount A = B.rank + pairedMatchingCount C → B.rank = 0) :
    ∃ (S : Finset (PairVertex r l × PairVertex r l))
      (X : Finset (PairVertex r l)) (B : Matrix r (l ⊕ l) F),
      (∀ e, e ∈ pairEdgeList r l → e ∈ S.toList) ∧
      (∀ a b, (a,b) ∈ S → (a ∈ X ↔ b ∈ X)) ∧
      Odd X.card ∧ 3 ≤ X.card ∧
      (∀ i j, ¬(i ∈ X ∧ j ∈ X) → pairedConstant B i j = pairedConstant A i j) ∧
      let G := mixedFractionMatrix (pairedConstant A) S.toList
      let Q := mixedCorrectionFraction (pairedConstant A) (pairedConstant B) X S.toList
      G.rank = (pairedMixedMatrix A).rank ∧
      Q.rank = (principal G Xᶜ).rank ∧
      (G-Q).rank = X.card-1 ∧ G.rank = Q.rank + (G-Q).rank := by
  classical
  obtain ⟨S,x,X,hsub,hr,hn,hmark,hX,hodd,hlarge,hborder⟩ :=
    exists_paired_odd_series_of_identity_columns A f hA hpair hpos hirr
  let L := pairedConstant A
  let es := S.toList
  let G := mixedFractionMatrix L es
  have hd : ∀ i, L i i = 0 := pairedConstant_diag A
  have hs : ∀ i j, L i j = -L j i := pairedConstant_skew A
  obtain ⟨D,hD0,hDs,hDr,hDsub⟩ :=
    exists_base_field_correction_of_odd_series_class L hd hs es x X hn hX hodd hborder
  let K := replacePrincipalBlock L X D
  have hK0 (i : PairVertex r l) : K i i = 0 := by
    by_cases hi : i ∈ X
    · simp [K,replacePrincipalBlock,hi,hD0]
    · simp [K,replacePrincipalBlock,hi,hd]
  have hKs (i j : PairVertex r l) : K i j = -K j i := by
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
    · simpa [K,replacePrincipalBlock,hi,hj] using hDs ⟨i,hi⟩ ⟨j,hj⟩
    all_goals simp [K,replacePrincipalBlock,hi,hj,hs i j]
  have hOff (i j : PairVertex r l) (h : ¬(i ∈ X ∧ j ∈ X)) : K i j = L i j := by
    by_cases hi : i ∈ X
    · have hj : j ∉ X := fun hj => h ⟨hi,hj⟩
      simp [K,replacePrincipalBlock,hi,hj]
    · simp [K,replacePrincipalBlock,hi]
  have hD : principal K X = D := by
    apply Matrix.ext
    intro i j
    change K i.val j.val = D i j
    simp [K,replacePrincipalBlock,i.property,j.property]
  let c : PairVertex r l → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hc (i j : PairVertex r l) (h : c i = c j) : L i j = 0 := by
    rcases i with (i | i) <;> rcases j with (j | j)
    · rfl
    · cases h
    · cases h
    · rfl
  have hcK := corrected_rank_preserves_bipartition L K hd hs hK0 hKs es X hOff
      (by rw [hD]; exact hDr) c hc
  obtain ⟨B,hK⟩ := exists_constant_of_bipartite_blocks K hKs
    (fun i j => hcK (Sum.inl i) (Sum.inl j) rfl)
    (fun i j => hcK (Sum.inr i) (Sum.inr j) rfl)
  have hsplit (a b : PairVertex r l) (hab : (a,b) ∈ S) : a ∈ X ↔ b ∈ X := by
    by_cases he : a = b
    · subst b
      rfl
    · rw [hX a,hX b,(hmark a b he).mp hab]
  have hE (e) (he : e ∈ pairEdgeList r l) : e ∈ S.toList :=
    Finset.mem_toList.mpr (hsub (Finset.mem_toList.mp
      ((mem_pairedMarkSet_toList_iff e).mpr he)))
  have hrs := rank_eq_exterior_add_series_card_sub_one G x (hn x) X hX hborder
  have hR := mixedCorrectionFraction_rank_blocks L K X es
  let Q := mixedCorrectionFraction L (pairedConstant B) X es
  have hQ : Q.rank = (principal G Xᶜ).rank := by
    change (mixedCorrectionFraction L (pairedConstant B) X es).rank = _
    rw [← hK]
    exact hR.1.trans (by rw [hD]; exact hDr)
  have hGQ : (G-Q).rank = X.card-1 := by
    change (G-mixedCorrectionFraction L (pairedConstant B) X es).rank = _
    rw [← hK]
    exact hR.2.trans (by rw [hD]; exact hDsub)
  refine ⟨S,X,B,hE,hsplit,hodd,hlarge,?_,hr,hQ,hGQ,?_⟩
  · simpa only [← hK] using hOff
  · change G.rank = Q.rank + (G-Q).rank
    rw [hQ,hGQ]
    exact hrs
end MatchingRank
end
section
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {r l : Type} {F : Type*} [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l] [Field F]
/-- Translate a rank-additive corrected odd class back to a nonempty block
of the original pair labels. -/
theorem pairedCostBlockSplit_of_corrected_odd_class
    (A : Matrix r (l ⊕ l) F) (X : Finset (PairVertex r l))
    (C : Matrix r (l ⊕ l) F)
    (hOff : ∀ i j, ¬(i ∈ X ∧ j ∈ X) → pairedConstant C i j = pairedConstant A i j)
    (hpair : ∀ k : l, Sum.inr (Sum.inl k) ∈ X ↔ Sum.inr (Sum.inr k) ∈ X)
    (hodd : Odd X.card) (hsize : 3 ≤ X.card)
    (hirr : ∀ B D : Matrix r (l ⊕ l) F, A = B+D →
      pairedMatchingCount A = B.rank + pairedMatchingCount D → B.rank = 0)
    (hsplit :
      let G := pairedMixedMatrix A
      let Q := mixedCorrectionFraction (pairedConstant A) (pairedConstant C) X (pairEdgeList r l)
      G.rank = Q.rank + (G-Q).rank ∧ (G-Q).rank = X.card - 1) :
    PairedCostBlockSplit r l A := by
  classical
  let D := A - C
  let P := pairedConstant A
  let K := pairedConstant C
  let J := classPairedLabels X
  let R := leftPart X
  let es := pairEdgeList r l
  let eC := es.map (maskInternalMark X)
  let eD := es.map (maskInternalMark Xᶜ)
  let G := pairedMixedMatrix A
  let Q := mixedCorrectionFraction P K X es
  let W := G - Q
  have hsw : G.rank = Q.rank + W.rank ∧ W.rank = X.card - 1 := hsplit
  have hcross (a b : PairVertex r l) (he : (a,b) ∈ es) : a ∈ X ↔ b ∈ X := by
    obtain ⟨k,hk⟩ := (mem_pairEdgeList_iff (a,b)).mp he
    have ha : Sum.inr (Sum.inl k) = a := congrArg Prod.fst hk
    have hb : Sum.inr (Sum.inr k) = b := congrArg Prod.snd hk
    rw [← ha, ← hb]
    exact hpair k
  have hmarkC (p : PairVertex r l × PairVertex r l) (hp : p.1 ≠ p.2) :
      p ∈ eC ↔ ∃ i ∈ Jᶜ, p = pairEdge r i :=
    live_pairMark_mem_mask_iff X hpair p hp
  have hmarkD (p : PairVertex r l × PairVertex r l) (hp : p.1 ≠ p.2) :
      p ∈ eD ↔ ∃ i ∈ J, p = pairEdge r i := by
    have hc (i : l) : Sum.inr (Sum.inl i) ∈ Xᶜ ↔ Sum.inr (Sum.inr i) ∈ Xᶜ := by
      simp [hpair i]
    have hm := live_pairMark_mem_mask_iff Xᶜ hc p hp
    rw [classPairedLabels_compl, compl_compl] at hm
    exact hm
  let L := FractionRing (MvPolynomial (EdgeVariables es) F)
  let u : MvPolynomial (EdgeVariables es) F →+* L := algebraMap _ _
  let ψC := u.comp (rename (edgeVariablesMapEquiv (maskInternalMark X) es)).toRingHom
  let ψD := u.comp (rename (edgeVariablesMapEquiv (maskInternalMark Xᶜ) es)).toRingHom
  have hθC : ψC.comp MvPolynomial.C = u.comp MvPolynomial.C := by
    apply RingHom.ext
    intro x
    change u (rename _ (MvPolynomial.C x)) = u (MvPolynomial.C x)
    rw [rename_C]
  have hθD : ψD.comp MvPolynomial.C = u.comp MvPolynomial.C := by
    apply RingHom.ext
    intro x
    change u (rename _ (MvPolynomial.C x)) = u (MvPolynomial.C x)
    rw [rename_C]
  obtain ⟨hmC,hmD⟩ := mixedCorrectionPolynomial_eq_of_mask P K X es hcross hOff
  have hQ : Q = (mixedEdgeMatrix K eC).map ψC := by
    change (mixedCorrectionPolynomial P K X es).map u = _
    rw [hmC]
    rfl
  have hW : W = (mixedEdgeMatrix (pairedConstant D) eD).map ψD := by
    have hD : pairedConstant D = P-K := (pairedConstant_sub A C).symm
    rw [hD]
    have hmap : (mixedEdgeMatrix P es - mixedCorrectionPolynomial P K X es).map u = W := by
      apply Matrix.ext
      intro i j
      exact map_sub u _ _
    rw [← hmap, hmD]
    rfl
  have hker : kernelRowNondegenerate G (u.comp MvPolynomial.C) :=
    paired_kernelRowNondegenerate_of_irreducible A hirr
  have hzeroC (i : l) (hi : i ∉ Jᶜ) :
      (∀ a : r, C a (Sum.inl i) = 0) ∧ (∀ a : r, C a (Sum.inr i) = 0) := by
    apply paired_constant_columns_zero_off_live_mark_block C Jᶜ eC
      (fun p hp hn => (hmarkC p hn).mp hp) ψC G W _ _ _ i hi
    · rw [← hQ]
      unfold W
      abel
    · rw [← hQ]
      exact hsw.1
    · rw [hθC]
      exact hker
  have hzeroD (i : l) (hi : i ∉ J) :
      (∀ a : r, D a (Sum.inl i) = 0) ∧ (∀ a : r, D a (Sum.inr i) = 0) := by
    apply paired_constant_columns_zero_off_live_mark_block D J eD
      (fun p hp hn => (hmarkD p hn).mp hp) ψD G Q _ _ _ i hi
    · rw [← hW]
      exact (sub_add_cancel G Q).symm
    · rw [← hW,add_comm]
      exact hsw.1
    · rw [hθD]
      exact hker
  have hselD : selectedPairColumns D J = selectedPairColumns A J := by
    apply Matrix.ext
    rintro a (j | j)
    · have hz := (hzeroC j.val (fun hj => (Finset.mem_compl.mp hj) j.property)).1 a
      change A a (Sum.inl j.val) - C a (Sum.inl j.val) = _
      rw [hz,sub_zero]
      rfl
    · have hz := (hzeroC j.val (fun hj => (Finset.mem_compl.mp hj) j.property)).2 a
      change A a (Sum.inr j.val) - C a (Sum.inr j.val) = _
      rw [hz,sub_zero]
      rfl
  have hselC : selectedPairColumns C Jᶜ = selectedPairColumns A Jᶜ := by
    apply Matrix.ext
    rintro a (j | j)
    · exact (sub_eq_zero.mp ((hzeroD j.val (Finset.mem_compl.mp j.property)).1 a)).symm
    · exact (sub_eq_zero.mp ((hzeroD j.val (Finset.mem_compl.mp j.property)).2 a)).symm
  have hCzero (i : l) (hi : i ∉ Jᶜ) (a : r) :
      C a (Sum.inl i) = 0 ∧ C a (Sum.inr i) = 0 := ⟨(hzeroC i hi).1 a,(hzeroC i hi).2 a⟩
  have hDzero (i : l) (hi : i ∉ J) (a : r) :
      D a (Sum.inl i) = 0 ∧ D a (Sum.inr i) = 0 := ⟨(hzeroD i hi).1 a,(hzeroD i hi).2 a⟩
  obtain ⟨hrC,hrD⟩ := mixedCorrectionFraction_rank_masks P K X es hcross hOff
    (pairedConstant_skew A) (pairedConstant_skew C)
  have hpKD : P - K = pairedConstant D := pairedConstant_sub A C
  have hQrank : Q.rank = (pairedMixedMatrix (selectedPairColumns A Jᶜ)).rank := by
    calc
      Q.rank = (mixedFractionMatrix K eC).rank := hrC
      _ = (pairedMixedMatrix (selectedPairColumns C Jᶜ)).rank :=
        paired_rank_eq_selected_of_exact_live_pair_marks C Jᶜ eC hmarkC hCzero
      _ = _ := by rw [hselC]
  have hWrank : W.rank = (pairedMixedMatrix (selectedPairColumns A J)).rank := by
    calc
      W.rank = (mixedFractionMatrix (P-K) eD).rank := hrD
      _ = (pairedMixedMatrix (selectedPairColumns D J)).rank := by
        rw [hpKD]
        exact paired_rank_eq_selected_of_exact_live_pair_marks D J eD hmarkD hDzero
      _ = _ := by rw [hselD]
  have hrows : Function.support (selectedPairColumns A J).row ⊆ R := by
    rw [← hselD,Function.support_subset_iff']
    intro a ha
    have hna : Sum.inl a ∉ X := fun hh => ha ((mem_leftPart X a).mpr hh)
    funext t
    have hv := hOff (Sum.inl a) (Sum.inr (Sum.map Subtype.val Subtype.val t))
      (fun he => hna he.1)
    change A a _ - C a _ = 0
    exact sub_eq_zero.mpr hv.symm
  have hcard := card_of_class_paired X hpair
  change X.card = R.card + 2*J.card at hcard
  have hRodd : Odd R.card := by obtain ⟨k,hk⟩ := hodd; exact ⟨k-J.card,by omega⟩
  apply pairedCostBlockSplit_of_localized_ranks A J R hrows hRodd
  · rw [← hWrank,hsw.2]
    omega
  · rw [← hWrank,hsw.2]
    omega
  · rw [← hWrank,← hQrank,add_comm]
    exact hsw.1
end MatchingRank
end
section
/-!
# Sharp examples for disjoint minors and diagonal rank completion
A directed path on the initial coordinates gives sharp examples for the rank bound from
MathOverflow 339713. All the statements below hold over every field.
-/
open Finset Function Matrix
namespace DiagonalRank
variable {F : Type*} [Field F] {N : ℕ}
/-- A submatrix on two selected sets of coordinate indices. -/
abbrev cut (A : Matrix (Fin N) (Fin N) F) (I J : Finset (Fin N)) :
    Matrix {i // i ∈ I} {j // j ∈ J} F :=
  A.submatrix Subtype.val Subtype.val
end DiagonalRank
end
section
/-!
# Diagonal rank and balanced cuts
A disjoint submatrix is unaffected by diagonal changes. Every square matrix of positive
size has a singular diagonal completion. A disjoint submatrix of a matrix of order 2n
can be replaced by a balanced cut of at least the same rank.
-/
open Finset Function Matrix
namespace DiagonalRank
variable {F : Type*} [Field F] {N : ℕ}
private theorem select_rows {M C : Type*} [Fintype M] [Fintype C]
    (A : Matrix M C F) (k : ℕ) (hk : k = A.rank) :
    ∃ f : Fin k ↪ M, (A.submatrix f id).rank = k := by
  classical
  obtain ⟨P, a, ha, hspan, hlin⟩ := exists_linearIndependent' F A.row
  let : Fintype P := Fintype.ofInjective a ha
  have hcard : Fintype.card P = k := by
    rw [hk, Matrix.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hlin]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin k ↪ M := e.toEmbedding.trans ⟨a, ha⟩
  refine ⟨f, ?_⟩
  have hrow : LinearIndependent F (A.submatrix f id).row := hlin.comp e e.injective
  simpa only [Fintype.card_fin] using hrow.rank_matrix
private theorem select_square {M C : Type*} [Fintype M] [Fintype C]
    (A : Matrix M C F) :
    ∃ f : Fin A.rank ↪ M, ∃ g : Fin A.rank ↪ C, (A.submatrix f g).rank = A.rank := by
  obtain ⟨f, hf⟩ := select_rows A A.rank rfl
  let X := A.submatrix f id
  obtain ⟨g, hg⟩ := select_rows Xᵀ A.rank (by rw [Matrix.rank_transpose]; exact hf.symm)
  refine ⟨f, g, ?_⟩
  rw [← Matrix.rank_transpose]
  exact hg
theorem exists_balanced_cut_ge (n : ℕ) (A : Matrix (Fin (2*n)) (Fin (2*n)) F)
    (I J : Finset (Fin (2*n))) (hIJ : Disjoint I J) :
    ∃ S : Finset (Fin (2*n)), S.card = n ∧ (cut A I J).rank ≤ (cut A S Sᶜ).rank := by
  classical
  let X := cut A I J
  obtain ⟨f, g, hfg⟩ := select_square X
  let φ : Fin X.rank ↪ Fin (2*n) := f.trans ⟨Subtype.val, Subtype.val_injective⟩
  let ψ : Fin X.rank ↪ Fin (2*n) := g.trans ⟨Subtype.val, Subtype.val_injective⟩
  let I' := univ.map φ
  let J' := univ.map ψ
  have hI' : I' ⊆ I := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact (f j).property
  have hJ' : J' ⊆ J := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact (g j).property
  have hd' : Disjoint I' J' := Finset.disjoint_left.mpr fun _ hi hj =>
    (Finset.disjoint_left.mp hIJ (hI' hi) (hJ' hj))
  have hIcard : I'.card = X.rank := by simp [I']
  have hJcard : J'.card = X.rank := by simp [J']
  have hsum := Finset.card_le_univ (I' ∪ J')
  rw [Finset.card_union_of_disjoint hd', hIcard, hJcard, Fintype.card_fin] at hsum
  have hr : X.rank ≤ n := by omega
  have hJcompl : n ≤ J'ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, hJcard]
    omega
  have hdisj : I' ⊆ J'ᶜ := by
    intro i hi
    exact mem_compl.mpr fun hj => Finset.disjoint_left.mp hd' hi hj
  obtain ⟨S, hIS, hSC, hS⟩ := Finset.exists_subsuperset_card_eq hdisj
    (hIcard.trans_le hr) hJcompl
  let f' : Fin X.rank → {x // x ∈ S} := fun i =>
    ⟨φ i, hIS (Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩)⟩
  let g' : Fin X.rank → {x // x ∈ Sᶜ} := fun j =>
    ⟨ψ j, mem_compl.mpr fun hj => (mem_compl.mp (hSC hj))
      (Finset.mem_map.mpr ⟨j, mem_univ _, rfl⟩)⟩
  have hk := Matrix.rank_submatrix_le (cut A S Sᶜ) f' g'
  change (X.submatrix f g).rank ≤ (cut A S Sᶜ).rank at hk
  rw [hfg] at hk
  exact ⟨S, hS, hk⟩
/-- A completion of rank at most twice the disjoint rank yields the balanced cut in
Helfgott's question, with the sharper rank threshold. -/
theorem exists_balanced_cut_ge_half_defect (n k : ℕ)
    (A : Matrix (Fin (2*n)) (Fin (2*n)) F)
    (h : ∀ d : Fin (2*n) → F, 2*n-k ≤ (A + Matrix.diagonal d).rank)
    (hD : ∃ (I J : Finset (Fin (2*n))) (d : Fin (2*n) → F),
      Disjoint I J ∧ (A + Matrix.diagonal d).rank ≤ 2*(cut A I J).rank) :
    ∃ S : Finset (Fin (2*n)), S.card = n ∧ n-k/2 ≤ (cut A S Sᶜ).rank := by
  obtain ⟨I, J, d, hIJ, hd⟩ := hD
  obtain ⟨S, hS, hcut⟩ := exists_balanced_cut_ge n A I J hIJ
  have hlow := h d
  exact ⟨S, hS, by omega⟩
end DiagonalRank
end
section
/-!
# Diagonal completion from a matroid matching certificate
The quotient-and-partition certificate used here is the one furnished classically by
Geelen and Iwata, Theorem 4.4. This module proves the implication from that certificate.
-/
open Finset Function Matrix Module
namespace DiagonalRank
variable {F : Type*} [Field F] {N : ℕ} {K : Type*}
private theorem exists_one_functional {I V : Type*} [Fintype I]
    [AddCommGroup V] [Module F V] (v : I → V) (hv : LinearIndependent F v) :
    ∃ ell : V →ₗ[F] F, ∀ i, ell (v i) = 1 := by
  classical
  let B := Pi.basisFun F I
  let f := B.constr F v
  let g := B.constr F (fun _ => (1 : F))
  have hf : Injective f := B.injective_constr_of_linearIndependent hv
  refine ⟨g.comp f.leftInverse, fun i => ?_⟩
  have hfi : f (B i) = v i := B.constr_basis F v i
  have hgi : g (B i) = 1 := B.constr_basis F _ i
  rw [LinearMap.comp_apply, ← hfi, f.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf)]
  exact hgi
private theorem exists_supported_in_quotient_ker (U : Submodule F (Fin N → F))
    (p : Fin N → K) (j : K)
    (hdep : ¬ LinearIndependent F
      (fun i : {i // p i = j} => U.mkQ (Pi.single i.val (1 : F)))) :
    ∃ (w : U) (k : Fin N), p k = j ∧ (w : Fin N → F) k ≠ 0 ∧
      ∀ i, p i ≠ j → (w : Fin N → F) i = 0 := by
  classical
  obtain ⟨a, ha, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let x : Fin N → F := ∑ i : {i // p i = j}, a i • Pi.single i.val (1 : F)
  have hx : x ∈ U := by
    rw [← U.ker_mkQ, LinearMap.mem_ker]
    simp only [x, map_sum, map_smul]
    exact ha
  have eval (i : Fin N) :
      x i = if hi : p i = j then a ⟨i, hi⟩ else 0 := by
    simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    split
    · rename_i hi
      rw [Finset.sum_eq_single (⟨i, hi⟩ : {x // p x = j})]
      · simp
      · intro b _ hb
        have hne : i ≠ b.val := fun h => hb (Subtype.ext h.symm)
        simp [hne]
      · simp
    · rename_i hi
      apply Finset.sum_eq_zero
      intro b _
      have hne : i ≠ b.val := fun h => hi (h.symm ▸ b.property)
      simp [hne]
  refine ⟨⟨x, hx⟩, k.val, k.property, ?_, ?_⟩
  · change x k.val ≠ 0
    rwa [eval, dif_pos k.property]
  · intro i hi
    change x i = 0
    rw [eval, dif_neg hi]
private theorem finrank_finset_sup_le {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (T : K → Submodule F V) (s : Finset K) :
    finrank F (s.sup T : Submodule F V) ≤ ∑ j ∈ s, finrank F (T j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)
private theorem finrank_le_map_quotient_add (X U : Submodule F (Fin N → F)) :
    finrank F X ≤ finrank F (X.map U.mkQ) + finrank F U := by
  let q := U.mkQ.domRestrict X
  let f : LinearMap.ker q →ₗ[F] U :=
    (X.subtype.comp (LinearMap.ker q).subtype).codRestrict U (fun x => by
      change x.val.val ∈ U
      have hx : x.val.val ∈ LinearMap.ker U.mkQ := x.property
      simpa only [U.ker_mkQ] using hx)
  have hf : Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : U => (x : Fin N → F)) h
  have h₁ := LinearMap.finrank_le_finrank_of_injective hf
  have h₂ := LinearMap.finrank_range_add_finrank_ker q
  rw [show LinearMap.range q = X.map U.mkQ from LinearMap.range_domRestrict _ _] at h₂
  omega
/-- The span in the quotient of all coordinate and matrix columns in one part. -/
def quotientBlockSpan (A : Matrix (Fin N) (Fin N) F) (U : Submodule F (Fin N → F))
    (p : Fin N → K) (j : K) : Submodule F ((Fin N → F) ⧸ U) :=
  Submodule.span F
    (Set.range (fun i : {i // p i = j} => U.mkQ (Pi.single i.val (1 : F))) ∪
     Set.range (fun i : {i // p i = j} => U.mkQ (A.col i.val)))
private theorem column_add_diagonal (A : Matrix (Fin N) (Fin N) F)
    (d : Fin N → F) (i : Fin N) :
    (A + Matrix.diagonal d).col i = A.col i + d i • Pi.single i (1 : F) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [Matrix.col]
  · simp [Matrix.col, h]
/-- Construct a completion of rank at most twice the cost of the given quotient-partition
certificate. The data U and p are explicit input, independently of how they are found. -/
theorem exists_completion_rank_le_twice_certificate [Fintype K]
    (A : Matrix (Fin N) (Fin N) F) (U : Submodule F (Fin N → F))
    (p : Fin N → K) :
    ∃ x : Fin N → F, (A + Matrix.diagonal x).rank ≤
      2 * (finrank F U + ∑ j, finrank F (quotientBlockSpan A U p j) / 2) := by
  classical
  let V := quotientBlockSpan A U p
  let d : K → ℕ := fun j => finrank F (V j)
  let v (j : K) (i : {i // p i = j}) := U.mkQ (Pi.single i.val (1 : F))
  let good (j : K) : Prop := LinearIndependent F (v j)
  let B : Finset K := univ.filter fun j => Odd (d j) ∧ ¬ good j
  have hbad (j : {j // j ∈ B}) : ¬ good j.val := ((mem_filter.mp j.property).2).2
  choose w pivot hpivot hnonzero hsupp using fun j : {j // j ∈ B} =>
    exists_supported_in_quotient_ker U p j.val (hbad j)
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    let eval : U →ₗ[F] F := (LinearMap.proj (pivot j)).comp U.subtype
    have he := congrArg eval ha
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
    rw [Finset.sum_eq_single j] at he
    · exact (mul_eq_zero.mp he).resolve_right (hnonzero j)
    · intro i _ hij
      have hn : p (pivot j) ≠ i.val := by
        rw [hpivot j]
        exact fun h => hij (Subtype.ext h.symm)
      have hz : eval (w i) = 0 := hsupp i _ hn
      rw [hz, mul_zero]
    · simp
  have hB : B.card ≤ finrank F U := by simpa using hli.fintype_card_le_finrank
  have hchoose (j : K) : ∃ ell : ((Fin N → F) ⧸ U) →ₗ[F] F,
      good j → ∀ i, ell (v j i) = 1 := by
    by_cases h : good j
    · obtain ⟨ell, hl⟩ := exists_one_functional (v j) h
      exact ⟨ell, fun _ => hl⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose ell hell using hchoose
  let x : Fin N → F := fun i => -ell (p i) (U.mkQ (A.col i))
  let C := A + Matrix.diagonal x
  let T (j : K) : Submodule F ((Fin N → F) ⧸ U) :=
    Submodule.span F (Set.range (fun i : {i // p i = j} => U.mkQ (C.col i.val)))
  have hV₁ (j : K) (i : {i // p i = j}) : v j i ∈ V j :=
    Submodule.subset_span (Or.inl ⟨i, rfl⟩)
  have hV₂ (j : K) (i : {i // p i = j}) : U.mkQ (A.col i.val) ∈ V j :=
    Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hTle (j : K) : T j ≤ V j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change U.mkQ ((A + Matrix.diagonal x).col i.val) ∈ V j
    rw [column_add_diagonal, map_add, map_smul]
    exact (V j).add_mem (hV₂ j i) ((V j).smul_mem _ (hV₁ j i))
  have hTker (j : K) (h : good j) : T j ≤ LinearMap.ker (ell j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change U.mkQ (C.col i.val) ∈ LinearMap.ker (ell j)
    rw [LinearMap.mem_ker]
    change ell j (U.mkQ ((A + Matrix.diagonal x).col i.val)) = 0
    rw [column_add_diagonal, map_add, map_smul, map_add, map_smul]
    change ell j (U.mkQ (A.col i.val)) + x i.val • ell j (v j i) = 0
    rw [hell j h i]
    simp [x, i.property]
  have hTlt (j : K) (hj : Odd (d j)) (h : good j) : T j < V j := by
    have hne : Nonempty {i // p i = j} := by
      by_contra! he
      have : IsEmpty {i // p i = j} := he
      have hb : V j = ⊥ := by simp [V, quotientBlockSpan]
      have hz : d j = 0 := by simp [d, hb]
      simp [hz] at hj
    obtain ⟨i⟩ := hne
    refine lt_of_le_not_ge (hTle j) (fun hle => ?_)
    have hz := hTker j h (hle (hV₁ j i))
    rw [LinearMap.mem_ker, hell j h i] at hz
    exact one_ne_zero hz
  have hTdim (j : K) : finrank F (T j) ≤ 2*(d j/2) + (if j ∈ B then 1 else 0) := by
    have hle : finrank F (T j) ≤ d j := Submodule.finrank_mono (hTle j)
    by_cases hodd : Odd (d j)
    · by_cases hg : good j
      · have hlt : finrank F (T j) < d j := Submodule.finrank_lt_finrank_of_lt (hTlt j hodd hg)
        have hmem : j ∉ B := by simp [B, hodd, hg]
        rw [if_neg hmem]
        obtain ⟨k, hk⟩ := hodd
        omega
      · have hmem : j ∈ B := by simp [B, hodd, hg]
        rw [if_pos hmem]
        omega
    · have hev : Even (d j) := Nat.not_odd_iff_even.mp hodd
      have hmem : j ∉ B := by simp [B, hodd]
      rw [if_neg hmem]
      obtain ⟨k, hk⟩ := hev
      omega
  let X := Submodule.span F (Set.range C.col)
  let Y : Submodule F ((Fin N → F) ⧸ U) := univ.sup T
  have hmap : X.map U.mkQ ≤ Y := by
    rw [show X = Submodule.span F (Set.range C.col) from rfl, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (Finset.le_sup (f := T) (mem_univ (p i)))
      (Submodule.subset_span ⟨⟨i, rfl⟩, rfl⟩)
  have hY : finrank F Y ≤ 2 * (∑ j, d j/2) + B.card := by
    have hsum : (∑ j : K, (if j ∈ B then 1 else 0)) = B.card := by simp
    calc
      finrank F Y ≤ ∑ j, finrank F (T j) := finrank_finset_sup_le T univ
      _ ≤ ∑ j, (2*(d j/2) + (if j ∈ B then 1 else 0)) :=
        Finset.sum_le_sum fun j _ => hTdim j
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
  have h₁ := finrank_le_map_quotient_add X U
  have h₂ := Submodule.finrank_mono hmap
  refine ⟨x, ?_⟩
  change C.rank ≤ 2 * (finrank F U + ∑ j, d j / 2)
  rw [Matrix.rank_eq_finrank_span_cols]
  change finrank F X ≤ 2 * (finrank F U + ∑ j, d j / 2)
  omega
/-- A certificate whose cost is at most the rank of a disjoint submatrix gives Helfgott's
balanced cut with the sharper half-defect lower bound. -/
theorem exists_balanced_cut_of_certificate [Fintype K] (n k : ℕ)
    (A : Matrix (Fin (2*n)) (Fin (2*n)) F)
    (h : ∀ d : Fin (2*n) → F, 2*n-k ≤ (A + Matrix.diagonal d).rank)
    (I J : Finset (Fin (2*n))) (hIJ : Disjoint I J)
    (U : Submodule F (Fin (2*n) → F)) (p : Fin (2*n) → K)
    (hcert : finrank F U + (∑ j, finrank F (quotientBlockSpan A U p j) / 2) ≤
      (cut A I J).rank) :
    ∃ S : Finset (Fin (2*n)), S.card = n ∧ n-k/2 ≤ (cut A S Sᶜ).rank := by
  obtain ⟨d, hd⟩ := exists_completion_rank_le_twice_certificate A U p
  exact exists_balanced_cut_ge_half_defect n k A h
    ⟨I, J, d, hIJ, hd.trans (Nat.mul_le_mul_left 2 hcert)⟩
end DiagonalRank
end
section
/-!
# Paired columns and complementary cuts
The pairs consist of a coordinate basis vector and the corresponding matrix column.
Independent pairs give full column rank in the complementary cut.
-/
open Finset Function Matrix Module
namespace DiagonalRank
variable {F : Type*} [Field F] {N : ℕ}
/-- Restrict the standard paired columns of the matrix [I | A] to a choice of pairs J. -/
def pairedColumns (A : Matrix (Fin N) (Fin N) F) (J : Finset (Fin N)) :
    ({i // i ∈ J} ⊕ {i // i ∈ J}) → (Fin N → F) :=
  Sum.elim (fun i => Pi.single i.val 1) (fun i => A.col i.val)
private theorem coordinate_sum_eval (J : Finset (Fin N)) (a : {i // i ∈ J} → F)
    (i : Fin N) :
    (∑ j : {i // i ∈ J}, a j • Pi.single j.val (1 : F)) i =
      if hi : i ∈ J then a ⟨i, hi⟩ else 0 := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split
  · rename_i hi
    rw [Finset.sum_eq_single (⟨i, hi⟩ : {x // x ∈ J})]
    · simp
    · intro j _ hj
      have hne : i ≠ j.val := fun h => hj (Subtype.ext h.symm)
      simp [hne]
    · simp
  · rename_i hi
    apply Finset.sum_eq_zero
    intro j _
    have hne : i ≠ j.val := fun h => hi (h.symm ▸ j.property)
    simp [hne]
/-- The pair selection J is independent exactly when the cut from Jᶜ to J has independent
columns. This is the elementary identification behind the matroid matching reduction. -/
theorem paired_columns_independent_iff (A : Matrix (Fin N) (Fin N) F)
    (J : Finset (Fin N)) :
    LinearIndependent F (pairedColumns A J) ↔
      LinearIndependent F (cut A Jᶜ J).col := by
  classical
  constructor
  · intro hl
    rw [Fintype.linearIndependent_iff] at hl ⊢
    intro a ha j
    let x : Fin N → F := ∑ k : {i // i ∈ J}, a k • A.col k.val
    let b : {i // i ∈ J} → F := fun i => -x i.val
    have hzero : (∑ i, (Sum.elim b a i) • pairedColumns A J i) = 0 := by
      rw [Fintype.sum_sum_type]
      funext i
      change (∑ k : {i // i ∈ J}, b k • Pi.single k.val (1 : F)) i + x i = 0
      rw [coordinate_sum_eval]
      by_cases hi : i ∈ J
      · simp [hi, b]
      · have hi' : i ∈ Jᶜ := mem_compl.mpr hi
        have hx : x i = 0 := by
          have h := congrArg (fun f : {i // i ∈ Jᶜ} → F => f ⟨i, hi'⟩) ha
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
          simpa [x, Matrix.col, cut, Finset.sum_apply] using h
        simp [hi, hx]
    exact hl _ hzero (Sum.inr j)
  · intro hl
    rw [Fintype.linearIndependent_iff] at hl ⊢
    intro a ha
    let x : Fin N → F := ∑ k : {i // i ∈ J}, a (Sum.inr k) • A.col k.val
    have he (i : Fin N) :
        (if hi : i ∈ J then a (Sum.inl ⟨i, hi⟩) else 0) + x i = 0 := by
      have h := congrArg (fun f : Fin N → F => f i) ha
      rw [Fintype.sum_sum_type] at h
      change (∑ k : {i // i ∈ J}, a (Sum.inl k) • Pi.single k.val (1 : F)) i + x i = 0 at h
      rwa [coordinate_sum_eval] at h
    have hright : ∀ j : {i // i ∈ J}, a (Sum.inr j) = 0 := by
      apply hl (a ∘ Sum.inr)
      funext i
      have hi : i.val ∉ J := mem_compl.mp i.property
      have hh := he i.val
      rw [dif_neg hi, zero_add] at hh
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simpa [x, Matrix.col, cut, Finset.sum_apply, Function.comp_def] using hh
    intro i
    cases i with
    | inl j =>
      have h := he j.val
      rw [dif_pos j.property] at h
      have hx : x j.val = 0 := by simp [x, hright]
      simpa [hx] using h
    | inr j => exact hright j
/-- A selection of independent pairs gives disjoint-cut rank equal to its cardinality. -/
theorem cut_rank_eq_card_of_independent_pairs (A : Matrix (Fin N) (Fin N) F)
    (J : Finset (Fin N)) (hJ : LinearIndependent F (pairedColumns A J)) :
    (cut A Jᶜ J).rank = J.card := by
  have hl := (paired_columns_independent_iff A J).mp hJ
  have hr := LinearIndependent.rank_matrix (M := (cut A Jᶜ J)ᵀ) hl
  rw [Matrix.rank_transpose] at hr
  simpa only [Fintype.card_coe] using hr
/-- The precise existence input to the diagonal-rank proof. The bound on certificate cost
follows informally from the Geelen–Iwata form of the Lovász linear matroid matching theorem. -/
def HasMatchingCertificate (A : Matrix (Fin N) (Fin N) F) : Prop :=
  ∃ (J : Finset (Fin N)) (m : ℕ) (U : Submodule F (Fin N → F)) (p : Fin N → Fin m),
    LinearIndependent F (pairedColumns A J) ∧
      finrank F U + (∑ j, finrank F (quotientBlockSpan A U p j) / 2) ≤ J.card
/-- A matching certificate suffices for the sharpened balanced-cut conclusion. -/
theorem exists_balanced_cut_of_matching_certificate (n k : ℕ)
    (A : Matrix (Fin (2*n)) (Fin (2*n)) F)
    (h : ∀ d : Fin (2*n) → F, 2*n-k ≤ (A + Matrix.diagonal d).rank)
    (hcert : HasMatchingCertificate A) :
    ∃ S : Finset (Fin (2*n)), S.card = n ∧ n-k/2 ≤ (cut A S Sᶜ).rank := by
  obtain ⟨J, m, U, p, hJ, hcost⟩ := hcert
  have hdisj : Disjoint Jᶜ J :=
    Finset.disjoint_left.mpr fun _ hi hj => (mem_compl.mp hi) hj
  exact exists_balanced_cut_of_certificate n k A h Jᶜ J hdisj U p
    (by rwa [cut_rank_eq_card_of_independent_pairs A J hJ])
end DiagonalRank
end
section
open Matrix Module
namespace DiagonalRank
variable {F : Type*} [Field F] {N : ℕ}
/-- The matrix whose paired columns are the coordinate vector and matrix column. -/
def coordinatePairMatrix (A : Matrix (Fin N) (Fin N) F) :
    Matrix (Fin N) (Fin N ⊕ Fin N) F :=
  Matrix.of fun i j => (Sum.elim (fun k => Pi.single k (1 : F)) A.col j) i
/-- Select both columns of each pair lying in a class of the partition. -/
def pairClassMatrix {m : ℕ} (B : Matrix (Fin N) (Fin N ⊕ Fin N) F)
    (p : Fin N → Fin m) (j : Fin m) :
    Matrix (Fin N) ({i // p i = j} ⊕ {i // p i = j}) F :=
  B.submatrix id (Sum.map Subtype.val Subtype.val)
theorem quotient_certificate_of_matrix_decomposition
    (A : Matrix (Fin N) (Fin N) F) {m : ℕ} (p : Fin N → Fin m)
    (J : Finset (Fin N)) (hJ : LinearIndependent F (pairedColumns A J))
    (B₁ B₂ : Matrix (Fin N) (Fin N ⊕ Fin N) F)
    (hsplit : coordinatePairMatrix A = B₁ + B₂)
    (hcost : B₁.rank + ∑ j, (pairClassMatrix B₂ p j).rank / 2 ≤ J.card) :
    HasMatchingCertificate A := by
  let U := Submodule.span F (Set.range B₁.col)
  have hcol (z : Fin N ⊕ Fin N) :
      U.mkQ ((coordinatePairMatrix A).col z) = U.mkQ (B₂.col z) := by
    rw [hsplit]
    change U.mkQ (B₁.col z + B₂.col z) = U.mkQ (B₂.col z)
    have hz : B₁.col z ∈ LinearMap.ker U.mkQ := by
      rw [Submodule.ker_mkQ]
      exact Submodule.subset_span ⟨z,rfl⟩
    rw [map_add, LinearMap.mem_ker.mp hz, zero_add]
  have hdim (j : Fin m) :
      finrank F (quotientBlockSpan A U p j) ≤ (pairClassMatrix B₂ p j).rank := by
    let L := Submodule.span F (Set.range (pairClassMatrix B₂ p j).col)
    have hsub : quotientBlockSpan A U p j ≤ L.map U.mkQ := by
      apply Submodule.span_le.mpr
      rintro w (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · have hi : B₂.col (Sum.inl i.val) ∈ L :=
          Submodule.subset_span ⟨Sum.inl i,rfl⟩
        exact ⟨_,hi,(hcol (Sum.inl i.val)).symm⟩
      · have hi : B₂.col (Sum.inr i.val) ∈ L :=
          Submodule.subset_span ⟨Sum.inr i,rfl⟩
        exact ⟨_,hi,(hcol (Sum.inr i.val)).symm⟩
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le _ _)
  refine ⟨J,m,U,p,hJ,?_⟩
  have hr : finrank F U = B₁.rank := (Matrix.rank_eq_finrank_span_cols B₁).symm
  rw [hr]
  refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum ?_) _) hcost
  intro j _
  exact Nat.div_le_div_right (hdim j)
/-- The generic mixed rank computes the block-cost threshold sufficient for the
quotient certificate. An independently chosen maximum matching is unnecessary. -/
theorem quotient_certificate_of_generic_rank_decomposition
    (A : Matrix (Fin N) (Fin N) F) {m : ℕ} (p : Fin N → Fin m)
    (B₁ B₂ : Matrix (Fin N) (Fin N ⊕ Fin N) F)
    (hsplit : coordinatePairMatrix A = B₁ + B₂)
    (hcost : B₁.rank + ∑ j, (pairClassMatrix B₂ p j).rank / 2 ≤
      ((MatchingRank.pairedMixedMatrix (coordinatePairMatrix A)).rank - 2*N) / 2) :
    HasMatchingCertificate A := by
  obtain ⟨J, hJ, hRank, _⟩ :=
    MatchingRank.paired_mixed_rank_of_maximum_independent_pairs (coordinatePairMatrix A)
  rw [Fintype.card_fin] at hRank
  have hcard : ((MatchingRank.pairedMixedMatrix (coordinatePairMatrix A)).rank - 2*N) / 2 =
      J.card := by omega
  rw [hcard] at hcost
  have hcols : (MatchingRank.selectedPairColumns (coordinatePairMatrix A) J).col =
      pairedColumns A J := by
    funext z i
    cases z <;> rfl
  rw [hcols] at hJ
  exact quotient_certificate_of_matrix_decomposition A p J hJ B₁ B₂ hsplit hcost
end DiagonalRank
end
section
/-!
# From the paired cost witness to the precise diagonal certificate
The partition of pair labels can be represented by finite sets or by
subtypes of its fibers. The two descriptions give equal block ranks.
-/
open Finset Matrix MatchingRank
namespace DiagonalRank
variable {F : Type*} [Field F] {N m : ℕ}
/-- The selected-pair block and the quotient-certificate block describe
the same columns, with equivalent finite index types. -/
theorem rank_pairClassMatrix_eq_selectedPairColumns
    (B : Matrix (Fin N) (Fin N ⊕ Fin N) F) (p : Fin N → Fin m) (j : Fin m) :
    (pairClassMatrix B p j).rank =
      (selectedPairColumns B (Finset.univ.filter fun i => p i = j)).rank := by
  classical
  let S := (Finset.univ : Finset (Fin N)).filter fun i => p i = j
  let e₀ : ↥S ≃ {i // p i = j} :=
    Equiv.subtypeEquivRight (fun i => by simp [S])
  let e := Equiv.sumCongr e₀ e₀
  have hpart : (pairClassMatrix B p j).submatrix id e = selectedPairColumns B S := by
    apply Matrix.ext
    rintro i (k | k) <;> rfl
  have hr := Matrix.rank_submatrix (pairClassMatrix B p j) (Equiv.refl (Fin N)) e
  change ((pairClassMatrix B p j).submatrix id e).rank = (pairClassMatrix B p j).rank at hr
  rw [hpart] at hr
  exact hr.symm
/-- The paired cost witness on the coordinate-pair matrix supplies the
exact certificate used by the sharp diagonal-completion theorem. -/
theorem hasMatchingCertificate_of_pairedCostWitness
    (A : Matrix (Fin N) (Fin N) F)
    (h : PairedCostWitness (coordinatePairMatrix A)) :
    HasMatchingCertificate A := by
  obtain ⟨B,C,m,p,hs,hc⟩ := h
  apply quotient_certificate_of_generic_rank_decomposition A p B C hs
  simpa only [rank_pairClassMatrix_eq_selectedPairColumns,pairedPartitionCost,
    pairedMatchingCount,Fintype.card_fin] using hc
end DiagonalRank
end
section
/-!
# The paired rank-cost theorem and diagonal completion
The odd-block argument follows Geelen and Iwata, Theorem 4.4, and
the representable matroid parity min-max theorem of Lovasz.
-/
open Finset Matrix MvPolynomial
namespace MatchingRank
variable {F : Type*} [Field F]
private theorem pairEdgeList_nodup (r l : Type) [Fintype l] [DecidableEq l] :
    (pairEdgeList r l).Nodup := by
  unfold pairEdgeList
  exact List.Nodup.map (pairEdgeEmbedding r).injective (Finset.nodup_toList _)
/-- The actual nonempty cost block for every reduced paired matrix. -/
theorem pairedCostBlockSplit_of_reduced
    (r l : Type) [Fintype r] [DecidableEq r] [Fintype l] [DecidableEq l]
    (A : Matrix r (l ⊕ l) F)
    (hFull : A.rank = Fintype.card r)
    (hPair : ∀ k : l, (selectedPairColumns A {k}).rank = 2)
    (hPos : 0 < pairedMatchingCount A)
    (hIrr : ∀ B C : Matrix r (l ⊕ l) F, A = B+C →
      pairedMatchingCount A = B.rank + pairedMatchingCount C → B.rank = 0) :
    PairedCostBlockSplit r l A := by
  obtain ⟨U,f,hU,hUA⟩ := exists_identity_columns_of_full_row_rank A hFull
  apply pairedCostBlockSplit_of_invertible_row_mul U A hU
  let T := U * A
  have ht (i : l) : (selectedPairColumns T {i}).rank = 2 :=
    (selectedPairRank_row_mul_eq U A {i} hU).trans (hPair i)
  have hp : 0 < pairedMatchingCount T := (pairedMatchingCount_row_mul_eq U A hU).symm ▸ hPos
  have hi := paired_irreducible_row_mul U A hU hIrr
  obtain ⟨S,X,B,hmarks,hcross,hodd,hsize,hOff,hwhole,_,hres,hadd⟩ :=
    exists_corrected_paired_odd_block_of_identity_columns T f hUA ht hp hi
  have hmem (k : l) : pairEdge r k ∈ S :=
    Finset.mem_toList.mp (hmarks _ ((mem_pairEdgeList_iff _).mpr ⟨k,rfl⟩))
  have hc (k : l) : Sum.inr (Sum.inl k) ∈ X ↔ Sum.inr (Sum.inr k) ∈ X :=
    hcross _ _ (hmem k)
  have hφ := exists_mixedMarkSpecialization_of_mem (F := F) (pairEdgeList_nodup r l) hmarks
  have hspec := mixedCorrection_rank_specializes (pairedConstant T) (pairedConstant B) X hφ
    (pairedConstant_skew T) (pairedConstant_skew B) hwhole.symm hadd
  exact pairedCostBlockSplit_of_corrected_odd_class T X B hOff hc hodd hsize hi
    ⟨hspec.2.2,hspec.2.1.trans hres⟩
/-- Over any field a paired matrix admits a constant summand and a partition
whose rank-cost bound is attained. -/
theorem exists_pairedCostWitness (r l : Type) [Fintype r] [DecidableEq r]
    [Fintype l] [DecidableEq l] (A : Matrix r (l ⊕ l) F) : PairedCostWitness A :=
  pairedCostWitness_of_reduced_split pairedCostBlockSplit_of_reduced r l A
end MatchingRank
namespace DiagonalRank
open MatchingRank
variable {F : Type*} [Field F] {N : ℕ}
/-- The exact matching certificate exists for every square input. -/
theorem exists_hasMatchingCertificate (A : Matrix (Fin N) (Fin N) F) :
    HasMatchingCertificate A :=
  hasMatchingCertificate_of_pairedCostWitness A (exists_pairedCostWitness _ _ _)
end DiagonalRank
end
theorem OMA.solution : type_of% @OMA.S_mo_339713.main := by
  intro n k A h
  obtain ⟨I, hI, hr⟩ := DiagonalRank.exists_balanced_cut_of_matching_certificate
    n k A h (DiagonalRank.exists_hasMatchingCertificate A)
  refine ⟨I, hI, ?_⟩
  change n - k ≤ (DiagonalRank.cut A I Iᶜ).rank
  omega
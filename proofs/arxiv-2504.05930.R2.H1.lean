import OMAReductions.R_arxiv_2504_05930_R2

/-!
# Low-dimensional classification of full-dimensional thick te-interlaces (`ℓ ≤ 4`)

Credit: @bigdegenenergy

This file proves `OMA.R_arxiv_2504_05930_R2.H1`: among square integer matrices of order `ℓ ≤ 4`,
the full-dimensional thick te-interlaces are precisely those equivalent (up to resigning and
permuting rows and columns) to `M₄`.

Proof overview:
1. **Invariance under signed row/column equivalence**: we formulate rectangular signed-permutation
   equivalence `IsRectEquiv` and show it preserves `IsZeroOneSign`, `RowsLinIndep`,
   `IsEquimodular`, `IsTotallyEquimodular`, `IsTESet`, `IsTotallyUnimodular`, `IsTUSet`,
   `IsTELace`, `IsTEInterlace`, and (for square matrices) `IsFullDimThickTEInterlace`.
2. **Verification for `M₄`**: we verify `M₄.det = 16`, all nonzero `k × k` minors of `M₄` have
   constant absolute value (`1, 1, 2, 4, 16` for `k = 0, 1, 2, 3, 4`), `M₄` is not totally
   unimodular, and every pair of distinct rows of `M₄` is a te-lace.
3. **Classification for `ℓ ≤ 4`**:
   * `ℓ = 0`: every `0 × 0` matrix is a tu-set, contradicting `¬ IsTUSet A`.
   * `ℓ = 1, 2, 3`: every `ℓ × ℓ` matrix with entries in `{-1, 0, 1}` satisfies `|det A| < 2^ℓ`
     (in particular, `|det B| ≤ 4` for all `3 × 3` `{-1, 0, 1}`-matrices).
   * `ℓ = 4`: if `|det A| = 16`, Laplace expansion using the `3 × 3` bound `|det B| ≤ 4` forces
     every entry of `A` to be `±1`. Normalizing row `0` and column `0` to `1` yields a `±1`
     matrix `B` with `B i.succ j.succ = 1 - 2 * C i j` for a `3 × 3` `{0, 1}`-matrix `C`
     satisfying `B.det = -8 * C.det`, hence `|C.det| = 2`. The six solutions for `C` correspond
     to the six permutations of rows `{1, 2, 3}` of `M₄`, proving `IsEquivalent M₄ A`.
-/

namespace OMA.P_arxiv_2504_05930_R2_H1

open Matrix OMA.S_arxiv_2504_05930

/-! ### Basic lemmas on signs and `SignType` -/

private lemma abs_eq_one_of_sign {x : ℤ} (hx : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma mul_sign_self {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma sign_mul_sign {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

private lemma prod_sign {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    (∏ i, f i) = 1 ∨ (∏ i, f i) = -1 := by
  classical
  have h : ∀ s : Finset ι, (∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => left; simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact sign_mul_sign (hf a) ih
  exact h Finset.univ

private lemma mem_range_signType_iff {x : ℤ} :
    x ∈ Set.range (SignType.cast : SignType → ℤ) ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨SignType.zero, rfl⟩
    · exact ⟨SignType.pos, rfl⟩
    · exact ⟨SignType.neg, rfl⟩

private lemma mem_range_signType_mul_sign {x s : ℤ} (hs : s = 1 ∨ s = -1) :
    s * x ∈ Set.range (SignType.cast : SignType → ℤ) ↔
      x ∈ Set.range (SignType.cast : SignType → ℤ) := by
  rw [mem_range_signType_iff, mem_range_signType_iff]
  rcases hs with rfl | rfl <;> omega

private lemma rowsLinIndep_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : A.det ≠ 0) : RowsLinIndep A := by
  have hq : ((Int.castRingHom ℚ).mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using h
  exact Matrix.linearIndependent_rows_of_det_ne_zero hq

private lemma rowsLinIndep_submatrix {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : RowsLinIndep A) {f : Fin k → Fin m} (hf : f.Injective) :
    RowsLinIndep (A.submatrix f id) :=
  hA.comp f hf

private lemma isZeroOneSign_submatrix {m n k l : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsZeroOneSign A) (f : Fin k → Fin m) (g : Fin l → Fin n) :
    IsZeroOneSign (A.submatrix f g) :=
  fun i j => hA (f i) (g j)

/-! ### Rectangular signed-permutation equivalence and invariance -/

private def IsRectEquiv {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℤ)
    (B : Matrix (Fin m₂) (Fin n₂) ℤ) : Prop :=
  ∃ (σ : Fin m₂ ≃ Fin m₁) (τ : Fin n₂ ≃ Fin n₁) (ε : Fin m₂ → ℤ) (δ : Fin n₂ → ℤ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ j, δ j = 1 ∨ δ j = -1) ∧
      ∀ i j, B i j = ε i * δ j * A (σ i) (τ j)

private lemma det_submatrix_sign_perm {m₁ n₁ m₂ n₂ k : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    {σ : Fin m₂ → Fin m₁} {τ : Fin n₂ → Fin n₁}
    {ε : Fin m₂ → ℤ} {δ : Fin n₂ → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m₂) (g : Fin k → Fin n₂) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (B.submatrix f g).det = s * (A.submatrix (σ ∘ f) (τ ∘ g)).det := by
  have hmat :
      B.submatrix f g =
        Matrix.diagonal (ε ∘ f) * A.submatrix (σ ∘ f) (τ ∘ g) * Matrix.diagonal (δ ∘ g) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hB]
    ring
  refine ⟨(∏ i, ε (f i)) * (∏ j, δ (g j)),
    sign_mul_sign (prod_sign _ (fun i => hε (f i))) (prod_sign _ (fun j => hδ (g j))), ?_⟩
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [Function.comp_apply]
  ring

private lemma abs_det_submatrix_sign_perm {m₁ n₁ m₂ n₂ k : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    {σ : Fin m₂ → Fin m₁} {τ : Fin n₂ → Fin n₁}
    {ε : Fin m₂ → ℤ} {δ : Fin n₂ → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m₂) (g : Fin k → Fin n₂) :
    |(B.submatrix f g).det| = |(A.submatrix (σ ∘ f) (τ ∘ g)).det| := by
  rcases det_submatrix_sign_perm hε hδ hB f g with ⟨s, hs, hdet⟩
  rw [hdet, abs_mul, abs_eq_one_of_sign hs, one_mul]

private lemma isRectEquiv_symm {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) : IsRectEquiv B A := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  refine ⟨σ.symm, τ.symm, fun i => ε (σ.symm i), fun j => δ (τ.symm j),
    fun i => hε _, fun j => hδ _, ?_⟩
  intro i j
  have hij := hB (σ.symm i) (τ.symm j)
  simp only [Equiv.apply_symm_apply] at hij
  have h1 := mul_sign_self (hε (σ.symm i))
  have h2 := mul_sign_self (hδ (τ.symm j))
  calc
    A i j = (ε (σ.symm i) * ε (σ.symm i)) * (δ (τ.symm j) * δ (τ.symm j)) * A i j := by
      rw [h1, h2]; ring
    _ = ε (σ.symm i) * δ (τ.symm j) * (ε (σ.symm i) * δ (τ.symm j) * A i j) := by ring
    _ = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by rw [hij]

private lemma isRectEquiv_isZeroOneSign {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsZeroOneSign A) : IsZeroOneSign B := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  intro i j
  rw [hB i j]
  rcases hε i with h1 | h1 <;> rcases hδ j with h2 | h2 <;>
    rcases hA (σ i) (τ j) with h3 | h3 | h3 <;> simp [h1, h2, h3]

private lemma isRectEquiv_rowsLinIndep {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : RowsLinIndep A) : RowsLinIndep B := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  rw [RowsLinIndep, Fintype.linearIndependent_iff] at hA ⊢
  intro c hc
  have hsum : ∑ i' : Fin m₁, (c (σ.symm i') * (ε (σ.symm i') : ℚ)) •
      (fun j' : Fin n₁ => (A i' j' : ℚ)) = 0 := by
    ext j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hj := congr_fun hc (τ.symm j')
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    have hδne : (δ (τ.symm j') : ℚ) ≠ 0 := by
      rcases hδ (τ.symm j') with h1 | h1 <;> norm_num [h1]
    have hj' : ∑ i : Fin m₂, c i * (ε i : ℚ) * (A (σ i) j' : ℚ) = 0 := by
      apply mul_left_cancel₀ hδne
      rw [mul_zero, Finset.mul_sum]
      convert hj using 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hBij := hB i (τ.symm j')
      simp only [Equiv.apply_symm_apply] at hBij
      rw [hBij]
      push_cast
      ring
    rw [← hj']
    refine Fintype.sum_equiv σ.symm _ _ (fun i' => ?_)
    simp
  intro i
  have hi := hA (fun i' => c (σ.symm i') * (ε (σ.symm i') : ℚ)) hsum (σ i)
  simp only [Equiv.symm_apply_apply] at hi
  have hεne : (ε i : ℚ) ≠ 0 := by
    rcases hε i with h1 | h1 <;> norm_num [h1]
  exact mul_right_cancel₀ hεne (by simpa using hi)

private lemma isRectEquiv_isEquimodular {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsEquimodular A) : IsEquimodular B := by
  refine ⟨isRectEquiv_rowsLinIndep h hA.1, ?_⟩
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  intro g g' hg hg' hdet hdet'
  have h1 : |(B.submatrix id g).det| = |(A.submatrix σ (τ ∘ g)).det| := by
    simpa [Function.comp_id] using abs_det_submatrix_sign_perm hε hδ hB id g
  have h2 : |(B.submatrix id g').det| = |(A.submatrix σ (τ ∘ g')).det| := by
    simpa [Function.comp_id] using abs_det_submatrix_sign_perm hε hδ hB id g'
  have h3 : |(A.submatrix σ (τ ∘ g)).det| = |(A.submatrix id (τ ∘ g ∘ σ.symm)).det| := by
    have hsub : A.submatrix σ (τ ∘ g) =
        (A.submatrix id (τ ∘ g ∘ σ.symm)).submatrix σ σ := by
      ext i j; simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
  have h4 : |(A.submatrix σ (τ ∘ g')).det| = |(A.submatrix id (τ ∘ g' ∘ σ.symm)).det| := by
    have hsub : A.submatrix σ (τ ∘ g') =
        (A.submatrix id (τ ∘ g' ∘ σ.symm)).submatrix σ σ := by
      ext i j; simp
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [h1, h2, h3, h4]
  have hne1 : (A.submatrix id (τ ∘ g ∘ σ.symm)).det ≠ 0 := by
    intro hz
    apply hdet
    rw [← abs_eq_zero, h1, h3, hz, abs_zero]
  have hne2 : (A.submatrix id (τ ∘ g' ∘ σ.symm)).det ≠ 0 := by
    intro hz
    apply hdet'
    rw [← abs_eq_zero, h2, h4, hz, abs_zero]
  exact hA.2 _ _ (τ.injective.comp (hg.comp σ.symm.injective))
    (τ.injective.comp (hg'.comp σ.symm.injective)) hne1 hne2

private lemma isRectEquiv_submatrix_rows {m₁ n₁ m₂ n₂ k : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    {σ : Fin m₂ ≃ Fin m₁} {τ : Fin n₂ ≃ Fin n₁} {ε : Fin m₂ → ℤ} {δ : Fin n₂ → ℤ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m₂) :
    IsRectEquiv (A.submatrix (σ ∘ f) id) (B.submatrix f id) :=
  ⟨Equiv.refl _, τ, ε ∘ f, δ, fun i => hε (f i), hδ, fun i j => hB (f i) j⟩

private lemma isRectEquiv_isTotallyEquimodular {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTotallyEquimodular A) : IsTotallyEquimodular B := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  intro k f hf hli
  have hsub : IsRectEquiv (A.submatrix (σ ∘ f) id) (B.submatrix f id) :=
    isRectEquiv_submatrix_rows hε hδ hB f
  have hliA : RowsLinIndep (A.submatrix (σ ∘ f) id) :=
    isRectEquiv_rowsLinIndep (isRectEquiv_symm hsub) hli
  exact isRectEquiv_isEquimodular hsub (hA k (σ ∘ f) (σ.injective.comp hf) hliA)

private lemma isRectEquiv_isTESet {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTESet A) : IsTESet B :=
  ⟨isRectEquiv_isZeroOneSign h hA.1, isRectEquiv_rowsLinIndep h hA.2.1,
    isRectEquiv_isTotallyEquimodular h hA.2.2⟩

private lemma isRectEquiv_isTotallyUnimodular {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : A.IsTotallyUnimodular) : B.IsTotallyUnimodular := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  rw [Matrix.isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  rcases det_submatrix_sign_perm hε hδ hB f g with ⟨s, hs, hdet⟩
  rw [hdet, mem_range_signType_mul_sign hs]
  exact hA k (σ ∘ f) (τ ∘ g)

private lemma isRectEquiv_isTUSet {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTUSet A) : IsTUSet B :=
  ⟨isRectEquiv_isZeroOneSign h hA.1, isRectEquiv_rowsLinIndep h hA.2.1,
    isRectEquiv_isTotallyUnimodular h hA.2.2⟩

private lemma isRectEquiv_isTELace {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTELace A) : IsTELace B := by
  refine ⟨isRectEquiv_isTESet h hA.1, ?_, ?_⟩
  · intro hTU
    exact hA.2.1 (isRectEquiv_isTUSet (isRectEquiv_symm h) hTU)
  · rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
    have hm : m₂ = m₁ := by
      simpa using Fintype.card_congr σ
    intro k f hf hk0 hkm
    have hsub : IsRectEquiv (A.submatrix (σ ∘ f) id) (B.submatrix f id) :=
      isRectEquiv_submatrix_rows hε hδ hB f
    exact isRectEquiv_isTUSet hsub (hA.2.2 k (σ ∘ f) (σ.injective.comp hf) hk0 (hm ▸ hkm))

private lemma isRectEquiv_isTEInterlace {m₁ n₁ m₂ n₂ : ℕ}
    {A : Matrix (Fin m₁) (Fin n₁) ℤ} {B : Matrix (Fin m₂) (Fin n₂) ℤ}
    (h : IsRectEquiv A B) (hA : IsTEInterlace A) : IsTEInterlace B := by
  refine ⟨isRectEquiv_isTESet h hA.1, ?_, ?_⟩
  · intro hTU
    exact hA.2.1 (isRectEquiv_isTUSet (isRectEquiv_symm h) hTU)
  · rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
    intro i j hij
    have hcomp : σ ∘ ![i, j] = ![σ i, σ j] := by
      ext r; fin_cases r <;> rfl
    have hsub : IsRectEquiv (A.submatrix ![σ i, σ j] id) (B.submatrix ![i, j] id) := by
      rw [← hcomp]
      exact isRectEquiv_submatrix_rows hε hδ hB ![i, j]
    exact isRectEquiv_isTELace hsub (hA.2.2 (σ i) (σ j) (fun heq => hij (σ.injective heq)))

private lemma isEquivalent_isFullDimThickTEInterlace {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
    (h : IsEquivalent A B) (hA : IsFullDimThickTEInterlace A) :
    IsFullDimThickTEInterlace B := by
  have hrect : IsRectEquiv A B := h
  refine ⟨isRectEquiv_isTEInterlace hrect hA.1, ?_⟩
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  have hdim : m = n := by
    simpa using Fintype.card_congr σ
  have hdet : |B.det| = |A.det| := by
    have h1 := abs_det_submatrix_sign_perm hε hδ hB id id
    simp only [Matrix.submatrix_id_id, Function.comp_id] at h1
    rw [h1, Matrix.abs_det_submatrix_equiv_equiv σ τ A]
  rw [hdet, hA.2, hdim]

/-! ### Verification that `M₄` is a full-dimensional thick te-interlace -/

private lemma det_M4 : M₄.det = 16 := by
  rw [Matrix.det_succ_row_zero]
  simp [M₄, Matrix.det_fin_three, Fin.sum_univ_four, Fin.succAbove]

private lemma isZeroOneSign_M4 : IsZeroOneSign M₄ := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [M₄]

private lemma abs_entry_M4 (i j : Fin 4) : |M₄ i j| = 1 := by
  fin_cases i <;> fin_cases j <;> simp [M₄]

private lemma rowsLinIndep_M4 : RowsLinIndep M₄ := by
  apply rowsLinIndep_of_det_ne_zero
  rw [det_M4]
  norm_num

private lemma abs_det_M4_two_aux :
    ∀ a b c d : Fin 4,
      M₄ a c * M₄ b d - M₄ a d * M₄ b c ≠ 0 →
        |M₄ a c * M₄ b d - M₄ a d * M₄ b c| = 2 := by
  decide

private lemma abs_det_submatrix_M4_two (f g : Fin 2 → Fin 4)
    (hne : (M₄.submatrix f g).det ≠ 0) : |(M₄.submatrix f g).det| = 2 := by
  rw [Matrix.det_fin_two] at hne ⊢
  simpa using abs_det_M4_two_aux (f 0) (f 1) (g 0) (g 1) hne

private lemma abs_det_M4_three_succAbove (i j : Fin 4) :
    |(M₄.submatrix i.succAbove j.succAbove).det| = 4 := by
  fin_cases i <;> fin_cases j <;>
    simp [M₄, Matrix.det_fin_three, Fin.succAbove]

private lemma exists_succAbove_comp_perm {f : Fin 3 → Fin 4} (hf : f.Injective) :
    ∃ (i : Fin 4) (π : Equiv.Perm (Fin 3)), f = i.succAbove ∘ π := by
  classical
  have hcard : (Finset.univ.image f).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hne : ∀ x : Fin 3, f x ≠ i := by
    intro x hx
    exact hi (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
  have hex : ∀ x : Fin 3, ∃ y : Fin 3, i.succAbove y = f x :=
    fun x => Fin.exists_succAbove_eq (hne x)
  choose g hg using hex
  have hginj : g.Injective := by
    intro x y hxy
    apply hf
    rw [← hg x, ← hg y, hxy]
  refine ⟨i, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_⟩
  funext x
  exact (hg x).symm

private lemma abs_det_submatrix_M4_three {f g : Fin 3 → Fin 4}
    (hf : f.Injective) (hg : g.Injective) : |(M₄.submatrix f g).det| = 4 := by
  obtain ⟨i, π₁, rfl⟩ := exists_succAbove_comp_perm hf
  obtain ⟨j, π₂, rfl⟩ := exists_succAbove_comp_perm hg
  have hsub : M₄.submatrix (i.succAbove ∘ π₁) (j.succAbove ∘ π₂) =
      (M₄.submatrix i.succAbove j.succAbove).submatrix π₁ π₂ := by
    ext a b; rfl
  rw [hsub, Matrix.abs_det_submatrix_equiv_equiv π₁ π₂, abs_det_M4_three_succAbove]

private lemma isTotallyEquimodular_M4 : IsTotallyEquimodular M₄ := by
  intro k f hf hli
  refine ⟨hli, ?_⟩
  intro g g' hg hg' hdet hdet'
  have hk : k ≤ 4 := by
    simpa using Fintype.card_le_of_injective f hf
  have hsub1 : (M₄.submatrix f id).submatrix id g = M₄.submatrix f g := by ext i j; rfl
  have hsub2 : (M₄.submatrix f id).submatrix id g' = M₄.submatrix f g' := by ext i j; rfl
  rw [hsub1] at hdet ⊢
  rw [hsub2] at hdet' ⊢
  interval_cases k
  · simp
  · rw [Matrix.det_fin_one, Matrix.det_fin_one]
    simp [abs_entry_M4]
  · rw [abs_det_submatrix_M4_two f g hdet, abs_det_submatrix_M4_two f g' hdet']
  · rw [abs_det_submatrix_M4_three hf hg, abs_det_submatrix_M4_three hf hg']
  · let e₁ : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    let e₂ : Fin 4 ≃ Fin 4 := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    let e₃ : Fin 4 ≃ Fin 4 := Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg')
    change |(M₄.submatrix e₁ e₂).det| = |(M₄.submatrix e₁ e₃).det|
    rw [Matrix.abs_det_submatrix_equiv_equiv e₁ e₂, Matrix.abs_det_submatrix_equiv_equiv e₁ e₃]

private lemma isTESet_M4 : IsTESet M₄ :=
  ⟨isZeroOneSign_M4, rowsLinIndep_M4, isTotallyEquimodular_M4⟩

private lemma isTESet_submatrix {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsTESet A) {f : Fin k → Fin m} (hf : f.Injective) :
    IsTESet (A.submatrix f id) := by
  refine ⟨isZeroOneSign_submatrix hA.1 f id, rowsLinIndep_submatrix hA.2.1 hf, ?_⟩
  intro r h hh hli
  have hsub : (A.submatrix f id).submatrix h id = A.submatrix (f ∘ h) id := by ext i j; rfl
  rw [hsub] at hli ⊢
  exact hA.2.2 r (f ∘ h) (hf.comp hh) hli

private lemma isTUSet_of_one_row {n : ℕ} {A : Matrix (Fin 1) (Fin n) ℤ}
    (h01 : IsZeroOneSign A) (hli : RowsLinIndep A) : IsTUSet A := by
  refine ⟨h01, hli, ?_⟩
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  rcases k with _ | _ | k
  · rw [mem_range_signType_iff]
    simp
  · rw [Matrix.det_fin_one, mem_range_signType_iff]
    exact h01 (f 0) (g 0)
  · have hzero : (A.submatrix f g).det = 0 := by
      apply Matrix.det_zero_of_row_eq (i := (0 : Fin (k + 2))) (j := (1 : Fin (k + 2)))
      · simp
      · ext j
        simp [Subsingleton.elim (f 0) (f 1)]
    rw [hzero, mem_range_signType_iff]
    exact Or.inl rfl

private lemma exists_two_minor_M4 :
    ∀ i j : Fin 4, i ≠ j →
      ∃ c d : Fin 4, |M₄ i c * M₄ j d - M₄ i d * M₄ j c| = 2 := by
  decide

private lemma isFullDimThickTEInterlace_M4 : IsFullDimThickTEInterlace M₄ := by
  refine ⟨⟨isTESet_M4, ?_, ?_⟩, ?_⟩
  · intro hTU
    have hmem := (Matrix.isTotallyUnimodular_iff M₄).mp hTU.2.2 4 id id
    simp only [Matrix.submatrix_id_id, det_M4, mem_range_signType_iff] at hmem
    omega
  · intro i j hij
    have hinj : Function.Injective ![i, j] := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hij hab)
      · exact False.elim (hij hab.symm)
      · rfl
    have hte : IsTESet (M₄.submatrix ![i, j] id) := isTESet_submatrix isTESet_M4 hinj
    refine ⟨hte, ?_, ?_⟩
    · intro hTU
      obtain ⟨c, d, hcd⟩ := exists_two_minor_M4 i j hij
      have hmem := (Matrix.isTotallyUnimodular_iff _).mp hTU.2.2 2 id ![c, d]
      rw [Matrix.det_fin_two, mem_range_signType_iff] at hmem
      simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hmem
      rcases hmem with h | h | h <;> rw [h] at hcd <;> norm_num at hcd
    · intro k f hf hk0 hk2
      have hk1 : k = 1 := by omega
      subst hk1
      exact isTUSet_of_one_row (isZeroOneSign_submatrix hte.1 f id)
        (rowsLinIndep_submatrix hte.2.1 hf)
  · rw [det_M4]
    norm_num

/-! ### Determinant bounds for small `{-1, 0, 1}`-matrices -/

private lemma abs_le_one_of_isZeroOneSign {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : IsZeroOneSign A) (i : Fin m) (j : Fin n) : |A i j| ≤ 1 := by
  rcases hA i j with h | h | h <;> simp [h]

private lemma abs_det_fin_two_le_two {B : Matrix (Fin 2) (Fin 2) ℤ}
    (hB : IsZeroOneSign B) : |B.det| ≤ 2 := by
  rw [Matrix.det_fin_two]
  have h00 := abs_le_one_of_isZeroOneSign hB 0 0
  have h11 := abs_le_one_of_isZeroOneSign hB 1 1
  have h01 := abs_le_one_of_isZeroOneSign hB 0 1
  have h10 := abs_le_one_of_isZeroOneSign hB 1 0
  have hp1 : |B 0 0 * B 1 1| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (B 0 0), abs_nonneg (B 1 1)]
  have hp2 : |B 0 1 * B 1 0| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg (B 0 1), abs_nonneg (B 1 0)]
  linarith [abs_sub (B 0 0 * B 1 1) (B 0 1 * B 1 0)]

private lemma abs_det_fin_three_le_four {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : IsZeroOneSign B) : |B.det| ≤ 4 := by
  by_cases hzero : ∃ i j : Fin 3, B i j = 0
  · rcases hzero with ⟨i, j, hij⟩
    rw [Matrix.det_succ_row B i]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun c : Fin 3 => (-1 : ℤ) ^ (i + c : ℕ) * B i c * (B.submatrix i.succAbove c.succAbove).det)
      (Finset.mem_univ j)
    rw [← hsplit, hij, mul_zero, zero_mul, zero_add]
    calc
      |∑ c ∈ Finset.univ.erase j,
          (-1 : ℤ) ^ (i + c : ℕ) * B i c * (B.submatrix i.succAbove c.succAbove).det|
        ≤ ∑ c ∈ Finset.univ.erase j,
          |(-1 : ℤ) ^ (i + c : ℕ) * B i c * (B.submatrix i.succAbove c.succAbove).det| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ Finset.univ.erase j, (2 : ℤ) := by
        refine Finset.sum_le_sum (fun c _ => ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have h1 := abs_le_one_of_isZeroOneSign hB i c
        have h2 := abs_det_fin_two_le_two (isZeroOneSign_submatrix hB i.succAbove c.succAbove)
        nlinarith [abs_nonneg (B i c), abs_nonneg ((B.submatrix i.succAbove c.succAbove).det)]
      _ = 4 := by
        simp [Finset.card_erase_of_mem]
  · push Not at hzero
    have hpm : ∀ i j : Fin 3, B i j = 1 ∨ B i j = -1 := by
      intro i j
      rcases hB i j with h | h | h
      · exact False.elim (hzero i j h)
      · exact Or.inl h
      · exact Or.inr h
    let p₁ := B 0 0 * B 1 1 * B 2 2
    let p₂ := B 0 1 * B 1 2 * B 2 0
    let p₃ := B 0 2 * B 1 0 * B 2 1
    let n₁ := B 0 0 * B 1 2 * B 2 1
    let n₂ := B 0 1 * B 1 0 * B 2 2
    let n₃ := B 0 2 * B 1 1 * B 2 0
    have hp₁ : p₁ = 1 ∨ p₁ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 0) (hpm 1 1)) (hpm 2 2)
    have hp₂ : p₂ = 1 ∨ p₂ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 1) (hpm 1 2)) (hpm 2 0)
    have hp₃ : p₃ = 1 ∨ p₃ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 2) (hpm 1 0)) (hpm 2 1)
    have hn₁ : n₁ = 1 ∨ n₁ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 0) (hpm 1 2)) (hpm 2 1)
    have hn₂ : n₂ = 1 ∨ n₂ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 1) (hpm 1 0)) (hpm 2 2)
    have hn₃ : n₃ = 1 ∨ n₃ = -1 := sign_mul_sign (sign_mul_sign (hpm 0 2) (hpm 1 1)) (hpm 2 0)
    have hprod : p₁ * p₂ * p₃ = n₁ * n₂ * n₃ := by
      dsimp only [p₁, p₂, p₃, n₁, n₂, n₃]
      ring
    have hdet : B.det = p₁ + p₂ + p₃ - n₁ - n₂ - n₃ := by
      rw [Matrix.det_fin_three]
      dsimp only [p₁, p₂, p₃, n₁, n₂, n₃]
      ring
    rw [hdet, abs_le]
    constructor
    · by_contra hlt
      have hall : p₁ = -1 ∧ p₂ = -1 ∧ p₃ = -1 ∧ n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1 := by omega
      rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6] at hprod
      norm_num at hprod
    · by_contra hgt
      have hall : p₁ = 1 ∧ p₂ = 1 ∧ p₃ = 1 ∧ n₁ = -1 ∧ n₂ = -1 ∧ n₃ = -1 := by omega
      rcases hall with ⟨h1, h2, h3, h4, h5, h6⟩
      rw [h1, h2, h3, h4, h5, h6] at hprod
      norm_num at hprod

private lemma entry_sign_of_abs_det_four_eq_16 {A : Matrix (Fin 4) (Fin 4) ℤ}
    (h01 : IsZeroOneSign A) (hdet : |A.det| = 16) (i j : Fin 4) :
    A i j = 1 ∨ A i j = -1 := by
  rcases h01 i j with hij | hij | hij
  · exfalso
    have hbound : |A.det| ≤ 12 := by
      rw [Matrix.det_succ_row A i]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun c : Fin 4 =>
          (-1 : ℤ) ^ (i + c : ℕ) * A i c * (A.submatrix i.succAbove c.succAbove).det)
        (Finset.mem_univ j)
      rw [← hsplit, hij, mul_zero, zero_mul, zero_add]
      calc
        |∑ c ∈ Finset.univ.erase j,
            (-1 : ℤ) ^ (i + c : ℕ) * A i c * (A.submatrix i.succAbove c.succAbove).det|
          ≤ ∑ c ∈ Finset.univ.erase j,
            |(-1 : ℤ) ^ (i + c : ℕ) * A i c * (A.submatrix i.succAbove c.succAbove).det| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ Finset.univ.erase j, (4 : ℤ) := by
          refine Finset.sum_le_sum (fun c _ => ?_)
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h1 := abs_le_one_of_isZeroOneSign h01 i c
          have h2 := abs_det_fin_three_le_four (isZeroOneSign_submatrix h01 i.succAbove c.succAbove)
          nlinarith [abs_nonneg (A i c), abs_nonneg ((A.submatrix i.succAbove c.succAbove).det)]
        _ = 12 := by
          simp [Finset.card_erase_of_mem]
    omega
  · exact Or.inl hij
  · exact Or.inr hij

/-! ### Classification of `4 × 4` matrices with `|det A| = 16` -/

private lemma det_normalized_four_eq {B : Matrix (Fin 4) (Fin 4) ℤ}
    {C : Matrix (Fin 3) (Fin 3) ℤ}
    (hrow0 : ∀ j : Fin 4, B 0 j = 1)
    (hcol0 : ∀ i : Fin 4, B i 0 = 1)
    (hBC : ∀ i j : Fin 3, B i.succ j.succ = 1 - 2 * C i j) :
    B.det = -8 * C.det := by
  have h11 : B 1 1 = 1 - 2 * C 0 0 := hBC 0 0
  have h12 : B 1 2 = 1 - 2 * C 0 1 := hBC 0 1
  have h13 : B 1 3 = 1 - 2 * C 0 2 := hBC 0 2
  have h21 : B 2 1 = 1 - 2 * C 1 0 := hBC 1 0
  have h22 : B 2 2 = 1 - 2 * C 1 1 := hBC 1 1
  have h23 : B 2 3 = 1 - 2 * C 1 2 := hBC 1 2
  have h31 : B 3 1 = 1 - 2 * C 2 0 := hBC 2 0
  have h32 : B 3 2 = 1 - 2 * C 2 1 := hBC 2 1
  have h33 : B 3 3 = 1 - 2 * C 2 2 := hBC 2 2
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hstep :
      (Fin.succ 0 : Fin 4) = 1 ∧ (Fin.succ 1 : Fin 4) = 2 ∧ (Fin.succ 2 : Fin 4) = 3 ∧
      (Fin.succAbove (0 : Fin 4) 0) = 1 ∧ (Fin.succAbove (0 : Fin 4) 1) = 2 ∧
      (Fin.succAbove (0 : Fin 4) 2) = 3 ∧
      (Fin.succAbove (1 : Fin 4) 0) = 0 ∧ (Fin.succAbove (1 : Fin 4) 1) = 2 ∧
      (Fin.succAbove (1 : Fin 4) 2) = 3 ∧
      (Fin.succAbove (2 : Fin 4) 0) = 0 ∧ (Fin.succAbove (2 : Fin 4) 1) = 1 ∧
      (Fin.succAbove (2 : Fin 4) 2) = 3 ∧
      (Fin.succAbove (3 : Fin 4) 0) = 0 ∧ (Fin.succAbove (3 : Fin 4) 1) = 1 ∧
      (Fin.succAbove (3 : Fin 4) 2) = 2 := by
    decide
  rcases hstep with ⟨s0, s1, s2, a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32⟩
  simp only [s0, s1, s2, a00, a01, a02, a10, a11, a12, a20, a21, a22, a30, a31, a32,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, hrow0, hcol0,
    h11, h12, h13, h21, h22, h23, h31, h32, h33]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hv3]
  ring

private lemma mul3_eq_one_of_zero_one {a b c : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (h : a * b * c = 1) : a = 1 ∧ b = 1 ∧ c = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp_all

private lemma mul3_zero_one {a b c : ℤ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    a * b * c = 0 ∨ a * b * c = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    simp

private lemma six_bits_diff_abs_two {a₁ a₂ a₃ b₁ b₂ b₃ : ℤ}
    (ha1 : a₁ = 0 ∨ a₁ = 1) (ha2 : a₂ = 0 ∨ a₂ = 1) (ha3 : a₃ = 0 ∨ a₃ = 1)
    (hb1 : b₁ = 0 ∨ b₁ = 1) (hb2 : b₂ = 0 ∨ b₂ = 1) (hb3 : b₃ = 0 ∨ b₃ = 1)
    (hsa : a₁ + a₂ + a₃ ≤ 2) (hsb : b₁ + b₂ + b₃ ≤ 2)
    (hd : |a₁ + a₂ + a₃ - b₁ - b₂ - b₃| = 2) :
    (a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 1 ∧ b₂ = 1 ∧ b₃ = 0) ∨
    (a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) ∨
    (a₁ = 1 ∧ a₂ = 0 ∧ a₃ = 1 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) ∨
    (a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 1 ∧ b₂ = 0 ∧ b₃ = 1) ∨
    (a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 ∧ b₁ = 0 ∧ b₂ = 1 ∧ b₃ = 1) ∨
    (a₁ = 0 ∧ a₂ = 1 ∧ a₃ = 1 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) := by
  have h0a1 : 0 ≤ a₁ := by rcases ha1 with rfl | rfl <;> norm_num
  have h0a2 : 0 ≤ a₂ := by rcases ha2 with rfl | rfl <;> norm_num
  have h0a3 : 0 ≤ a₃ := by rcases ha3 with rfl | rfl <;> norm_num
  have h0b1 : 0 ≤ b₁ := by rcases hb1 with rfl | rfl <;> norm_num
  have h0b2 : 0 ≤ b₂ := by rcases hb2 with rfl | rfl <;> norm_num
  have h0b3 : 0 ≤ b₃ := by rcases hb3 with rfl | rfl <;> norm_num
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2) |>.mp hd with h | h
  · have hb0 : b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0 := by omega
    have ha2' : a₁ + a₂ + a₃ = 2 := by omega
    rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl <;> rcases ha3 with rfl | rfl <;> omega
  · have ha0 : a₁ = 0 ∧ a₂ = 0 ∧ a₃ = 0 := by omega
    have hb2' : b₁ + b₂ + b₃ = 2 := by omega
    rcases hb1 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> rcases hb3 with rfl | rfl <;> omega

private lemma zero_one_three_det_eq_two {C : Matrix (Fin 3) (Fin 3) ℤ}
    (hC : ∀ i j : Fin 3, C i j = 0 ∨ C i j = 1) (hdet : |C.det| = 2) :
    (C = !![1, 1, 0; 1, 0, 1; 0, 1, 1]) ∨
    (C = !![1, 1, 0; 0, 1, 1; 1, 0, 1]) ∨
    (C = !![1, 0, 1; 1, 1, 0; 0, 1, 1]) ∨
    (C = !![1, 0, 1; 0, 1, 1; 1, 1, 0]) ∨
    (C = !![0, 1, 1; 1, 1, 0; 1, 0, 1]) ∨
    (C = !![0, 1, 1; 1, 0, 1; 1, 1, 0]) := by
  let p₁ := C 0 0 * C 1 1 * C 2 2
  let p₂ := C 0 1 * C 1 2 * C 2 0
  let p₃ := C 0 2 * C 1 0 * C 2 1
  let n₁ := C 0 0 * C 1 2 * C 2 1
  let n₂ := C 0 1 * C 1 0 * C 2 2
  let n₃ := C 0 2 * C 1 1 * C 2 0
  have hp₁ : p₁ = 0 ∨ p₁ = 1 := mul3_zero_one (hC 0 0) (hC 1 1) (hC 2 2)
  have hp₂ : p₂ = 0 ∨ p₂ = 1 := mul3_zero_one (hC 0 1) (hC 1 2) (hC 2 0)
  have hp₃ : p₃ = 0 ∨ p₃ = 1 := mul3_zero_one (hC 0 2) (hC 1 0) (hC 2 1)
  have hn₁ : n₁ = 0 ∨ n₁ = 1 := mul3_zero_one (hC 0 0) (hC 1 2) (hC 2 1)
  have hn₂ : n₂ = 0 ∨ n₂ = 1 := mul3_zero_one (hC 0 1) (hC 1 0) (hC 2 2)
  have hn₃ : n₃ = 0 ∨ n₃ = 1 := mul3_zero_one (hC 0 2) (hC 1 1) (hC 2 0)
  have hdet' : C.det = p₁ + p₂ + p₃ - n₁ - n₂ - n₃ := by
    rw [Matrix.det_fin_three]
    dsimp only [p₁, p₂, p₃, n₁, n₂, n₃]
    ring
  rw [hdet'] at hdet
  have hsum_p : p₁ + p₂ + p₃ ≤ 2 := by
    by_contra hgt
    have h1 : p₁ = 1 := by rcases hp₁ with h | h <;> rcases hp₂ with h2 | h2 <;> rcases hp₃ with h3 | h3 <;> omega
    have h2 : p₂ = 1 := by rcases hp₁ with h | h <;> rcases hp₂ with h2 | h2 <;> rcases hp₃ with h3 | h3 <;> omega
    have h3 : p₃ = 1 := by rcases hp₁ with h | h <;> rcases hp₂ with h2 | h2 <;> rcases hp₃ with h3 | h3 <;> omega
    obtain ⟨c00, c11, c22⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 1) (hC 2 2) h1
    obtain ⟨c01, c12, c20⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 2) (hC 2 0) h2
    obtain ⟨c02, c10, c21⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 0) (hC 2 1) h3
    have hn : n₁ = 1 ∧ n₂ = 1 ∧ n₃ = 1 := by
      dsimp only [n₁, n₂, n₃]
      simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
    rw [h1, h2, h3, hn.1, hn.2.1, hn.2.2] at hdet
    norm_num at hdet
  have hsum_n : n₁ + n₂ + n₃ ≤ 2 := by
    by_contra hgt
    have h1 : n₁ = 1 := by rcases hn₁ with h | h <;> rcases hn₂ with h2 | h2 <;> rcases hn₃ with h3 | h3 <;> omega
    have h2 : n₂ = 1 := by rcases hn₁ with h | h <;> rcases hn₂ with h2 | h2 <;> rcases hn₃ with h3 | h3 <;> omega
    have h3 : n₃ = 1 := by rcases hn₁ with h | h <;> rcases hn₂ with h2 | h2 <;> rcases hn₃ with h3 | h3 <;> omega
    obtain ⟨c00, c12, c21⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 2) (hC 2 1) h1
    obtain ⟨c01, c10, c22⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 0) (hC 2 2) h2
    obtain ⟨c02, c11, c20⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 1) (hC 2 0) h3
    have hp : p₁ = 1 ∧ p₂ = 1 ∧ p₃ = 1 := by
      dsimp only [p₁, p₂, p₃]
      simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
    rw [hp.1, hp.2.1, hp.2.2, h1, h2, h3] at hdet
    norm_num at hdet
  have hcases := six_bits_diff_abs_two hp₁ hp₂ hp₃ hn₁ hn₂ hn₃ hsum_p hsum_n hdet
  rcases hcases with ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ | ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ |
    ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ | ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ |
    ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩ | ⟨hp1, hp2, hp3, hn1, hn2, hn3⟩
  · left
    obtain ⟨c00, c12, c21⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 2) (hC 2 1) hn1
    obtain ⟨c01, c10, c22⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 0) (hC 2 2) hn2
    have c11 : C 1 1 = 0 := by simpa [p₁, c00, c22] using hp1
    have c20 : C 2 0 = 0 := by simpa [p₂, c01, c12] using hp2
    have c02 : C 0 2 = 0 := by simpa [p₃, c10, c21] using hp3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; left
    obtain ⟨c00, c11, c22⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 1) (hC 2 2) hp1
    obtain ⟨c01, c12, c20⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 2) (hC 2 0) hp2
    have c21 : C 2 1 = 0 := by simpa [n₁, c00, c12] using hn1
    have c10 : C 1 0 = 0 := by simpa [n₂, c01, c22] using hn2
    have c02 : C 0 2 = 0 := by simpa [n₃, c11, c20] using hn3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; right; left
    obtain ⟨c00, c11, c22⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 1) (hC 2 2) hp1
    obtain ⟨c02, c10, c21⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 0) (hC 2 1) hp3
    have c12 : C 1 2 = 0 := by simpa [n₁, c00, c21] using hn1
    have c01 : C 0 1 = 0 := by simpa [n₂, c10, c22] using hn2
    have c20 : C 2 0 = 0 := by simpa [n₃, c02, c11] using hn3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; right; right; left
    obtain ⟨c00, c12, c21⟩ := mul3_eq_one_of_zero_one (hC 0 0) (hC 1 2) (hC 2 1) hn1
    obtain ⟨c02, c11, c20⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 1) (hC 2 0) hn3
    have c22 : C 2 2 = 0 := by simpa [p₁, c00, c11] using hp1
    have c01 : C 0 1 = 0 := by simpa [p₂, c12, c20] using hp2
    have c10 : C 1 0 = 0 := by simpa [p₃, c02, c21] using hp3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; right; right; right; left
    obtain ⟨c01, c10, c22⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 0) (hC 2 2) hn2
    obtain ⟨c02, c11, c20⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 1) (hC 2 0) hn3
    have c00 : C 0 0 = 0 := by simpa [p₁, c11, c22] using hp1
    have c12 : C 1 2 = 0 := by simpa [p₂, c01, c20] using hp2
    have c21 : C 2 1 = 0 := by simpa [p₃, c02, c10] using hp3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]
  · right; right; right; right; right
    obtain ⟨c01, c12, c20⟩ := mul3_eq_one_of_zero_one (hC 0 1) (hC 1 2) (hC 2 0) hp2
    obtain ⟨c02, c10, c21⟩ := mul3_eq_one_of_zero_one (hC 0 2) (hC 1 0) (hC 2 1) hp3
    have c00 : C 0 0 = 0 := by simpa [n₁, c12, c21] using hn1
    have c22 : C 2 2 = 0 := by simpa [n₂, c01, c10] using hn2
    have c11 : C 1 1 = 0 := by simpa [n₃, c02, c20] using hn3
    ext i j; fin_cases i <;> fin_cases j <;> simp [c00, c01, c02, c10, c11, c12, c20, c21, c22]

private lemma isEquivalent_M4_of_abs_det_eq_16 {A : Matrix (Fin 4) (Fin 4) ℤ}
    (h01 : IsZeroOneSign A) (hdet : |A.det| = 16) : IsEquivalent M₄ A := by
  have hpm : ∀ i j : Fin 4, A i j = 1 ∨ A i j = -1 :=
    entry_sign_of_abs_det_four_eq_16 h01 hdet
  let ε : Fin 4 → ℤ := fun i => A 0 0 * A i 0
  let δ : Fin 4 → ℤ := fun j => A 0 j
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => sign_mul_sign (hpm 0 0) (hpm i 0)
  have hδ : ∀ j, δ j = 1 ∨ δ j = -1 := fun j => hpm 0 j
  let B : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of (fun i j => ε i * δ j * A i j)
  have hB_eq : ∀ i j, B i j = ε i * δ j * A i j := fun _ _ => rfl
  have hA_eq : ∀ i j, A i j = ε i * δ j * B i j := by
    intro i j
    rw [hB_eq]
    have h1 := mul_sign_self (hε i)
    have h2 := mul_sign_self (hδ j)
    calc
      A i j = (ε i * ε i) * (δ j * δ j) * A i j := by rw [h1, h2]; ring
      _ = ε i * δ j * (ε i * δ j * A i j) := by ring
  have hrow0 : ∀ j : Fin 4, B 0 j = 1 := by
    intro j
    rw [hB_eq]
    dsimp only [ε, δ]
    rw [mul_sign_self (hpm 0 0), one_mul, mul_sign_self (hpm 0 j)]
  have hcol0 : ∀ i : Fin 4, B i 0 = 1 := by
    intro i
    rw [hB_eq]
    dsimp only [ε, δ]
    have h1 := mul_sign_self (hpm 0 0)
    have h2 := mul_sign_self (hpm i 0)
    calc
      A 0 0 * A i 0 * A 0 0 * A i 0 = (A 0 0 * A 0 0) * (A i 0 * A i 0) := by ring
      _ = 1 := by rw [h1, h2]; ring
  have hBpm : ∀ i j : Fin 4, B i j = 1 ∨ B i j = -1 := by
    intro i j
    rw [hB_eq]
    exact sign_mul_sign (sign_mul_sign (hε i) (hδ j)) (hpm i j)
  have hBdet : |B.det| = 16 := by
    have h1 := abs_det_submatrix_sign_perm (σ := id) (τ := id) hε hδ hB_eq id id
    simpa [Matrix.submatrix_id_id, hdet] using h1
  let C : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of (fun i j => if B i.succ j.succ = 1 then 0 else 1)
  have hC01 : ∀ i j : Fin 3, C i j = 0 ∨ C i j = 1 := by
    intro i j
    dsimp only [C, Matrix.of_apply]
    split_ifs <;> simp
  have hBC : ∀ i j : Fin 3, B i.succ j.succ = 1 - 2 * C i j := by
    intro i j
    dsimp only [C, Matrix.of_apply]
    rcases hBpm i.succ j.succ with h | h <;> simp [h]
  have hBdetC : B.det = -8 * C.det := det_normalized_four_eq hrow0 hcol0 hBC
  have hCdet : |C.det| = 2 := by
    rw [hBdetC, abs_mul] at hBdet
    norm_num at hBdet
    omega
  have h11 : B 1 1 = 1 - 2 * C 0 0 := hBC 0 0
  have h12 : B 1 2 = 1 - 2 * C 0 1 := hBC 0 1
  have h13 : B 1 3 = 1 - 2 * C 0 2 := hBC 0 2
  have h21 : B 2 1 = 1 - 2 * C 1 0 := hBC 1 0
  have h22 : B 2 2 = 1 - 2 * C 1 1 := hBC 1 1
  have h23 : B 2 3 = 1 - 2 * C 1 2 := hBC 1 2
  have h31 : B 3 1 = 1 - 2 * C 2 0 := hBC 2 0
  have h32 : B 3 2 = 1 - 2 * C 2 1 := hBC 2 1
  have h33 : B 3 3 = 1 - 2 * C 2 2 := hBC 2 2
  have hM4_row0 : ∀ j : Fin 4, M₄ 0 j = 1 := by decide
  have hM4_col0 : ∀ i : Fin 4, M₄ i 0 = 1 := by decide
  have hcheck : ∀ (σ : Fin 4 ≃ Fin 4),
      σ 0 = 0 →
      B 1 1 = M₄ (σ 1) 1 → B 1 2 = M₄ (σ 1) 2 → B 1 3 = M₄ (σ 1) 3 →
      B 2 1 = M₄ (σ 2) 1 → B 2 2 = M₄ (σ 2) 2 → B 2 3 = M₄ (σ 2) 3 →
      B 3 1 = M₄ (σ 3) 1 → B 3 2 = M₄ (σ 3) 2 → B 3 3 = M₄ (σ 3) 3 →
      ∀ i j : Fin 4, B i j = M₄ (σ i) j := by
    intro σ hσ0 e11 e12 e13 e21 e22 e23 e31 e32 e33 i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · rw [hrow0, hσ0, hM4_row0]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · rw [hcol0, hM4_col0]
      · fin_cases i' <;> fin_cases j'
        · exact e11
        · exact e12
        · exact e13
        · exact e21
        · exact e22
        · exact e23
        · exact e31
        · exact e32
        · exact e33
  have hperm : ∃ σ : Fin 4 ≃ Fin 4, ∀ i j : Fin 4, B i j = M₄ (σ i) j := by
    have hcases := zero_one_three_det_eq_two hC01 hCdet
    rcases hcases with hC | hC | hC | hC | hC | hC
    · refine ⟨Equiv.refl (Fin 4), hcheck _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄]
    · refine ⟨Equiv.swap (2 : Fin 4) (3 : Fin 4), hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
    · refine ⟨Equiv.swap (1 : Fin 4) (2 : Fin 4), hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
    · refine ⟨(Equiv.swap (2 : Fin 4) (3 : Fin 4)).trans (Equiv.swap (1 : Fin 4) (2 : Fin 4)),
        hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
    · refine ⟨(Equiv.swap (1 : Fin 4) (2 : Fin 4)).trans (Equiv.swap (2 : Fin 4) (3 : Fin 4)),
        hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
    · refine ⟨Equiv.swap (1 : Fin 4) (3 : Fin 4), hcheck _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
        simp [h11, h12, h13, h21, h22, h23, h31, h32, h33, hC, M₄, Equiv.swap_apply_def]
  rcases hperm with ⟨σ, hσ⟩
  refine ⟨σ, Equiv.refl (Fin 4), ε, δ, hε, hδ, fun i j => ?_⟩
  rw [hA_eq i j, hσ i j]
  rfl

/-! ### Ruling out `ℓ = 0, 1, 2, 3` and concluding `H1` -/

private lemma isTUSet_fin_zero (A : Matrix (Fin 0) (Fin 0) ℤ) : IsTUSet A := by
  refine ⟨fun i => Fin.elim0 i, linearIndependent_empty_type, ?_⟩
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  rcases k with _ | k
  · rw [mem_range_signType_iff]
    simp
  · exact Fin.elim0 (f 0)

private lemma H1_proof : OMA.R_arxiv_2504_05930_R2.H1 := by
  intro ℓ hℓ A
  constructor
  · intro hA
    interval_cases ℓ
    · exact False.elim (hA.1.2.1 (isTUSet_fin_zero A))
    · have h1 := abs_le_one_of_isZeroOneSign hA.1.1.1 0 0
      have hdet := hA.2
      rw [Matrix.det_fin_one] at hdet
      omega
    · have h2 := abs_det_fin_two_le_two hA.1.1.1
      have hdet := hA.2
      omega
    · have h3 := abs_det_fin_three_le_four hA.1.1.1
      have hdet := hA.2
      omega
    · exact isEquivalent_M4_of_abs_det_eq_16 hA.1.1.1 (by simpa using hA.2)
  · intro hEq
    exact isEquivalent_isFullDimThickTEInterlace hEq isFullDimThickTEInterlace_M4

end OMA.P_arxiv_2504_05930_R2_H1

theorem OMA.solution : OMA.R_arxiv_2504_05930_R2.H1 :=
  OMA.P_arxiv_2504_05930_R2_H1.H1_proof

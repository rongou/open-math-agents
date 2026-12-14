import OMAStatements.S_mse_5042704

namespace OMA.P_mse_5042704

open OMA.S_mse_5042704
open scoped BigOperators Matrix

/-! ### Section 1: Basic matrix algebra -/

private noncomputable def rowSym (n : ℕ) (μ : YoungDiagram) :
    Matrix (Word n μ) (Word n μ) ℂ :=
  ∑ σ ∈ rowPerms μ, permMatrix n μ σ

private noncomputable def colAlt (n : ℕ) (μ : YoungDiagram) :
    Matrix (Word n μ) (Word n μ) ℂ :=
  ∑ σ ∈ colPerms μ, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • permMatrix n μ σ

private noncomputable def dualYoungMatrix (n : ℕ) (μ : YoungDiagram) :
    Matrix (Word n μ) (Word n μ) ℂ :=
  rowSym n μ * colAlt n μ

private lemma youngMatrix_eq (n : ℕ) (μ : YoungDiagram) :
    youngMatrix n μ = colAlt n μ * rowSym n μ := by
  rfl

private lemma perm_symm_one {μ : YoungDiagram} (b : Box μ) :
    (1 : Equiv.Perm (Box μ)).symm b = b := rfl

private lemma perm_symm_mul {μ : YoungDiagram} (σ τ : Equiv.Perm (Box μ)) (b : Box μ) :
    (σ * τ).symm b = τ.symm (σ.symm b) := rfl

private lemma permMatrix_one (n : ℕ) (μ : YoungDiagram) :
    permMatrix n μ 1 = 1 := by
  classical
  ext x y
  have h1 : y ∘ ⇑(Equiv.symm (1 : Equiv.Perm (Box μ))) = y := funext fun b => by
    simp [perm_symm_one]
  simp [permMatrix, Matrix.one_apply, h1]

private lemma permMatrix_mul (n : ℕ) (μ : YoungDiagram) (σ τ : Equiv.Perm (Box μ)) :
    permMatrix n μ σ * permMatrix n μ τ = permMatrix n μ (σ * τ) := by
  classical
  ext x z
  simp only [Matrix.mul_apply, permMatrix]
  rw [Finset.sum_eq_single (z ∘ τ.symm)]
  · have hcomp : z ∘ ⇑(Equiv.symm τ) ∘ ⇑(Equiv.symm σ) = z ∘ ⇑(Equiv.symm (σ * τ)) :=
      funext fun b => by simp [perm_symm_mul]
    simp [Function.comp_assoc, hcomp]
  · intro y _ hy
    simp [hy]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private lemma permMatrix_mulVec_single (n : ℕ) (μ : YoungDiagram)
    (σ : Equiv.Perm (Box μ)) (y : Word n μ) :
    (permMatrix n μ σ).mulVec (Pi.single y 1) = Pi.single (y ∘ σ.symm) 1 := by
  classical
  ext x
  simp [Matrix.mulVec, dotProduct, permMatrix, Pi.single_apply, eq_comm]

private lemma permMatrix_transpose (n : ℕ) (μ : YoungDiagram) (σ : Equiv.Perm (Box μ)) :
    (permMatrix n μ σ)ᵀ = permMatrix n μ σ.symm := by
  classical
  ext x y
  simp only [Matrix.transpose_apply, permMatrix, Equiv.symm_symm]
  have h : (y = x ∘ σ.symm) ↔ (x = y ∘ σ) := by
    constructor
    · rintro rfl; ext b; simp
    · rintro rfl; ext b; simp
  simp [h]

private lemma mem_rowPerms {μ : YoungDiagram} {σ : Equiv.Perm (Box μ)} :
    σ ∈ rowPerms μ ↔ ∀ b : Box μ, (σ b).1.1 = b.1.1 := by
  classical
  simp [rowPerms]

private lemma mem_colPerms {μ : YoungDiagram} {σ : Equiv.Perm (Box μ)} :
    σ ∈ colPerms μ ↔ ∀ b : Box μ, (σ b).1.2 = b.1.2 := by
  classical
  simp [colPerms]

private lemma rowPerms_one (μ : YoungDiagram) : (1 : Equiv.Perm (Box μ)) ∈ rowPerms μ := by
  rw [mem_rowPerms]; intro b; rfl

private lemma rowPerms_mul {μ : YoungDiagram} {σ τ : Equiv.Perm (Box μ)}
    (hσ : σ ∈ rowPerms μ) (hτ : τ ∈ rowPerms μ) : σ * τ ∈ rowPerms μ := by
  rw [mem_rowPerms] at hσ hτ ⊢
  intro b; simp [hσ (τ b), hτ b]

private lemma rowPerms_inv {μ : YoungDiagram} {σ : Equiv.Perm (Box μ)}
    (hσ : σ ∈ rowPerms μ) : σ⁻¹ ∈ rowPerms μ := by
  rw [mem_rowPerms] at hσ ⊢
  intro b
  have := hσ (σ⁻¹ b)
  simpa using this.symm

private lemma colPerms_one (μ : YoungDiagram) : (1 : Equiv.Perm (Box μ)) ∈ colPerms μ := by
  rw [mem_colPerms]; intro b; rfl

private lemma colPerms_mul {μ : YoungDiagram} {σ τ : Equiv.Perm (Box μ)}
    (hσ : σ ∈ colPerms μ) (hτ : τ ∈ colPerms μ) : σ * τ ∈ colPerms μ := by
  rw [mem_colPerms] at hσ hτ ⊢
  intro b; simp [hσ (τ b), hτ b]

private lemma colPerms_inv {μ : YoungDiagram} {σ : Equiv.Perm (Box μ)}
    (hσ : σ ∈ colPerms μ) : σ⁻¹ ∈ colPerms μ := by
  rw [mem_colPerms] at hσ ⊢
  intro b
  have := hσ (σ⁻¹ b)
  simpa using this.symm

private lemma int_unit_sq (u : ℤˣ) : ((u : ℤ) * (u : ℤ)) = 1 := by
  cases Int.units_eq_one_or u with
  | inl h => simp [h]
  | inr h => simp [h]

private lemma int_unit_inv (u : ℤˣ) : ((u⁻¹ : ℤˣ) : ℤ) = (u : ℤ) := by
  cases Int.units_eq_one_or u with
  | inl h => simp [h]
  | inr h => simp [h]

private lemma rowSym_mul_perm (n : ℕ) (μ : YoungDiagram) {p : Equiv.Perm (Box μ)}
    (hp : p ∈ rowPerms μ) : rowSym n μ * permMatrix n μ p = rowSym n μ := by
  simp only [rowSym, Finset.sum_mul, permMatrix_mul]
  refine Finset.sum_bij (fun σ _ => σ * p) ?_ ?_ ?_ ?_
  · intro σ hσ; exact rowPerms_mul hσ hp
  · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
  · intro τ hτ; exact ⟨τ * p⁻¹, rowPerms_mul hτ (rowPerms_inv hp), by simp⟩
  · intro σ _; rfl

private lemma colAlt_mul_perm (n : ℕ) (μ : YoungDiagram) {q : Equiv.Perm (Box μ)}
    (hq : q ∈ colPerms μ) :
    colAlt n μ * permMatrix n μ q = ((Equiv.Perm.sign q : ℤˣ) : ℤ) • colAlt n μ := by
  simp only [colAlt, Finset.sum_mul, smul_mul_assoc, permMatrix_mul, Finset.smul_sum]
  refine Finset.sum_bij (fun σ _ => σ * q) ?_ ?_ ?_ ?_
  · intro σ hσ; exact colPerms_mul hσ hq
  · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
  · intro τ hτ; exact ⟨τ * q⁻¹, colPerms_mul hτ (colPerms_inv hq), by simp⟩
  · intro σ _
    rw [map_mul, Units.val_mul, smul_smul, mul_left_comm, int_unit_sq, mul_one]

private lemma rowSym_transpose (n : ℕ) (μ : YoungDiagram) :
    (rowSym n μ)ᵀ = rowSym n μ := by
  simp only [rowSym, Matrix.transpose_sum, permMatrix_transpose]
  refine Finset.sum_bij (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ; exact rowPerms_inv hσ
  · intro σ₁ _ σ₂ _ h; exact inv_injective h
  · intro τ hτ; exact ⟨τ⁻¹, rowPerms_inv hτ, inv_inv τ⟩
  · intro σ _; rfl

private lemma colAlt_transpose (n : ℕ) (μ : YoungDiagram) :
    (colAlt n μ)ᵀ = colAlt n μ := by
  simp only [colAlt, Matrix.transpose_sum, Matrix.transpose_smul, permMatrix_transpose]
  refine Finset.sum_bij (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ; exact colPerms_inv hσ
  · intro σ₁ _ σ₂ _ h; exact inv_injective h
  · intro τ hτ; exact ⟨τ⁻¹, colPerms_inv hτ, inv_inv τ⟩
  · intro σ _
    rw [show σ.symm = σ⁻¹ from rfl, map_inv, int_unit_inv]

private lemma youngMatrix_transpose (n : ℕ) (μ : YoungDiagram) :
    (youngMatrix n μ)ᵀ = dualYoungMatrix n μ := by
  rw [youngMatrix_eq, Matrix.transpose_mul, rowSym_transpose, colAlt_transpose, dualYoungMatrix]

private lemma tensorMatrix_one (n : ℕ) (μ : YoungDiagram) :
    tensorMatrix n μ 1 = 1 := by
  classical
  ext x y
  simp only [tensorMatrix, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ b : Box μ, x b ≠ y b := by
      by_contra hall
      exact h (funext fun b => by_contra fun hb => hall ⟨b, hb⟩)
    rcases hex with ⟨b, hb⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

private lemma tensorMatrix_mul (n : ℕ) (μ : YoungDiagram)
    (U V : Matrix (Fin n) (Fin n) ℂ) :
    tensorMatrix n μ (U * V) = tensorMatrix n μ U * tensorMatrix n μ V := by
  ext x z
  simp only [tensorMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma permMatrix_comm_tensorMatrix (n : ℕ) (μ : YoungDiagram)
    (σ : Equiv.Perm (Box μ)) (U : Matrix (Fin n) (Fin n) ℂ) :
    permMatrix n μ σ * tensorMatrix n μ U = tensorMatrix n μ U * permMatrix n μ σ := by
  classical
  ext x z
  simp only [Matrix.mul_apply, permMatrix, tensorMatrix]
  rw [Finset.sum_eq_single (x ∘ σ)]
  · rw [Finset.sum_eq_single (z ∘ σ.symm)]
    · simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, ↓reduceIte,
        one_mul, mul_one]
      simpa using Equiv.prod_comp σ (fun b => U (x b) (z (σ.symm b)))
    · intro y _ hy; simp [hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro y _ hy
    have : x ≠ y ∘ σ.symm := by
      intro heq; apply hy; ext b; simp [heq]
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma youngMatrix_comm_tensorMatrix (n : ℕ) (μ : YoungDiagram)
    (U : Matrix (Fin n) (Fin n) ℂ) :
    youngMatrix n μ * tensorMatrix n μ U = tensorMatrix n μ U * youngMatrix n μ := by
  have hrow : rowSym n μ * tensorMatrix n μ U = tensorMatrix n μ U * rowSym n μ := by
    simp only [rowSym, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => permMatrix_comm_tensorMatrix n μ σ U
  have hcol : colAlt n μ * tensorMatrix n μ U = tensorMatrix n μ U * colAlt n μ := by
    simp only [colAlt, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    refine Finset.sum_congr rfl fun σ _ => by rw [permMatrix_comm_tensorMatrix]
  rw [youngMatrix_eq, Matrix.mul_assoc, hrow, ← Matrix.mul_assoc, hcol, Matrix.mul_assoc]

/-! ### Section 2: Weight spaces and weight projections -/

private noncomputable def wordWeight {n : ℕ} {μ : YoungDiagram} (x : Word n μ) : Fin n → ℕ := by
  classical
  exact fun i => (Finset.univ.filter (fun b : Box μ => x b = i)).card

private noncomputable def weightProj (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    Matrix (Word n μ) (Word n μ) ℂ := by
  classical
  exact Matrix.diagonal (fun x => if wordWeight x = w then 1 else 0)

private noncomputable def ssytOfWeight (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    Finset (Word n μ) := by
  classical
  exact Finset.univ.filter (fun x => isSemistandard n μ x ∧ wordWeight x = w)

private lemma wordWeight_comp_perm {n : ℕ} {μ : YoungDiagram} (x : Word n μ)
    (σ : Equiv.Perm (Box μ)) : wordWeight (x ∘ σ) = wordWeight x := by
  classical
  ext i
  simp only [wordWeight]
  refine Finset.card_bij (fun b _ => σ b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hb ⊢
    exact hb
  · intro b₁ _ b₂ _ h; exact σ.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨σ.symm b, by simp [hb], by simp⟩

private lemma permMatrix_comm_weightProj (n : ℕ) (μ : YoungDiagram)
    (σ : Equiv.Perm (Box μ)) (w : Fin n → ℕ) :
    permMatrix n μ σ * weightProj n μ w = weightProj n μ w * permMatrix n μ σ := by
  classical
  ext x y
  simp only [weightProj, Matrix.mul_diagonal, Matrix.diagonal_mul, permMatrix]
  by_cases hxy : x = y ∘ σ.symm
  · subst hxy
    simp [wordWeight_comp_perm]
  · simp [hxy]

private lemma youngMatrix_comm_weightProj (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    youngMatrix n μ * weightProj n μ w = weightProj n μ w * youngMatrix n μ := by
  have hrow : rowSym n μ * weightProj n μ w = weightProj n μ w * rowSym n μ := by
    simp only [rowSym, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => permMatrix_comm_weightProj n μ σ w
  have hcol : colAlt n μ * weightProj n μ w = weightProj n μ w * colAlt n μ := by
    simp only [colAlt, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun σ _ => by rw [permMatrix_comm_weightProj]
  rw [youngMatrix_eq, Matrix.mul_assoc, hrow, ← Matrix.mul_assoc, hcol, Matrix.mul_assoc]

private lemma weightProj_mul_self (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    weightProj n μ w * weightProj n μ w = weightProj n μ w := by
  classical
  ext x y
  simp only [weightProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma weightProj_transpose (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    (weightProj n μ w)ᵀ = weightProj n μ w := by
  classical
  simp [weightProj]

private lemma prod_word_eq_prod_weight {n : ℕ} {μ : YoungDiagram} (x : Word n μ)
    (z : Fin n → ℂ) :
    (∏ b : Box μ, z (x b)) = ∏ i : Fin n, z i ^ wordWeight x i := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := x) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : ∏ b ∈ Finset.univ.filter (fun b : Box μ => x b = i), z (x b) =
      ∏ _b ∈ Finset.univ.filter (fun b : Box μ => x b = i), z i := by
    refine Finset.prod_congr rfl fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [hb]
  rw [h1, Finset.prod_const]
  rfl

private lemma tensorMatrix_diagonal (n : ℕ) (μ : YoungDiagram) (z : Fin n → ℂ) :
    tensorMatrix n μ (Matrix.diagonal z) =
      ∑ w ∈ Finset.univ.image (wordWeight (n := n) (μ := μ)),
        (∏ i : Fin n, z i ^ w i) • weightProj n μ w := by
  classical
  ext x y
  simp only [tensorMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    weightProj, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, prod_word_eq_prod_weight]
    rw [Finset.sum_eq_single (wordWeight x)]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · intro h; exact (h (Finset.mem_image_of_mem _ (Finset.mem_univ x))).elim
  · simp only [hxy, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hex : ∃ b : Box μ, x b ≠ y b := by
      by_contra hall
      exact hxy (funext fun b => by_contra fun hb => hall ⟨b, hb⟩)
    rcases hex with ⟨b, hb⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

private lemma schur_eq_sum_weights (n : ℕ) (μ : YoungDiagram) (z : Fin n → ℂ) :
    schur n μ z =
      ∑ w ∈ Finset.univ.image (wordWeight (n := n) (μ := μ)),
        (∏ i : Fin n, z i ^ w i) * ((ssytOfWeight n μ w).card : ℂ) := by
  classical
  unfold schur
  rw [← Finset.sum_fiberwise_of_maps_to (g := wordWeight (n := n) (μ := μ))
    (s := Finset.univ.filter (isSemistandard n μ))
    (t := Finset.univ.image (wordWeight (n := n) (μ := μ)))
    (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hset : (Finset.univ.filter (isSemistandard n μ)).filter (fun x => wordWeight x = w) =
      ssytOfWeight n μ w := by
    ext x; simp [ssytOfWeight]
  rw [hset]
  have hconst : ∑ x ∈ ssytOfWeight n μ w, ∏ b : Box μ, z (x b) =
      ∑ _x ∈ ssytOfWeight n μ w, ∏ i : Fin n, z i ^ w i := by
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [ssytOfWeight, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [prod_word_eq_prod_weight, hx.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ### Section 3: Lower bound on weight-space rank (Linear independence of SSYT images) -/

private noncomputable def prefixCount {n : ℕ} {μ : YoungDiagram} (x : Word n μ)
    (m : Fin n) (r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b : Box μ => b.1.1 < r ∧ x b ≤ m)).card

private noncomputable def colPrefixCount {n : ℕ} {μ : YoungDiagram} (x : Word n μ)
    (j : ℕ) (m : Fin n) (r : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun b : Box μ => b.1.2 = j ∧ b.1.1 < r ∧ x b ≤ m)).card

private noncomputable def tableauScore {n : ℕ} {μ : YoungDiagram} (x : Word n μ) : ℕ :=
  ∑ m : Fin n, ∑ r ∈ Finset.range (μ.colLen 0 + 1), prefixCount x m r

private lemma box_row_lt_colLen0 {μ : YoungDiagram} (b : Box μ) : b.1.1 < μ.colLen 0 := by
  have h1 : b.1.1 < μ.colLen b.1.2 := μ.mem_iff_lt_colLen.mp b.2
  exact lt_of_lt_of_le h1 (μ.colLen_anti 0 b.1.2 (Nat.zero_le _))

private lemma box_col_lt_rowLen0 {μ : YoungDiagram} (b : Box μ) : b.1.2 < μ.rowLen 0 := by
  have h1 : b.1.2 < μ.rowLen b.1.1 := μ.mem_iff_lt_rowLen.mp b.2
  exact lt_of_lt_of_le h1 (μ.rowLen_anti 0 b.1.1 (Nat.zero_le _))

private lemma prefixCount_eq_sum_col {n : ℕ} {μ : YoungDiagram} (x : Word n μ)
    (m : Fin n) (r : ℕ) :
    prefixCount x m r = ∑ j ∈ Finset.range (μ.rowLen 0), colPrefixCount x j m r := by
  classical
  simp only [prefixCount, colPrefixCount]
  rw [← Finset.card_biUnion]
  · congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro h; exact ⟨b.1.2, box_col_lt_rowLen0 b, rfl, h⟩
    · rintro ⟨_, _, _, h⟩; exact h
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro b h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.1.symm.trans h2.1)

private lemma colPrefixCount_perm_le {n : ℕ} {μ : YoungDiagram} {S : Word n μ}
    (hS : isSemistandard n μ S) {q : Equiv.Perm (Box μ)} (hq : q ∈ colPerms μ)
    (j : ℕ) (m : Fin n) (r : ℕ) :
    colPrefixCount (S ∘ q) j m r ≤ colPrefixCount S j m r := by
  classical
  rw [mem_colPerms] at hq
  let ColTotal := Finset.univ.filter (fun b : Box μ => b.1.2 = j ∧ S b ≤ m)
  let ColRows := Finset.univ.filter (fun b : Box μ => b.1.2 = j ∧ b.1.1 < r)
  have hle1 : colPrefixCount (S ∘ q) j m r ≤ ColTotal.card := by
    simp only [colPrefixCount]
    refine Finset.card_le_card_of_injOn (fun b => q b) ?_ ?_
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, ColTotal] at hb ⊢
      exact ⟨(hq b).trans hb.1, hb.2.2⟩
    · intro b₁ _ b₂ _ h; exact q.injective h
  have hle2 : colPrefixCount (S ∘ q) j m r ≤ ColRows.card := by
    simp only [colPrefixCount, ColRows]
    refine Finset.card_le_card ?_
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨hb.1, hb.2.1⟩
  by_cases hsub : ColRows ⊆ ColTotal
  · refine le_trans hle2 (Finset.card_le_card ?_)
    intro b hb
    have hbT := hsub hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ColRows, ColTotal] at hb hbT ⊢
    exact ⟨hb.1, hb.2, hbT.2⟩
  · rw [Finset.not_subset] at hsub
    rcases hsub with ⟨b₀, hb₀R, hb₀T⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ColRows, ColTotal] at hb₀R hb₀T
    have hlt_b₀ : m < S b₀ := lt_of_not_ge fun hle => hb₀T ⟨hb₀R.1, hle⟩
    refine le_trans hle1 (Finset.card_le_card ?_)
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ColTotal] at hb ⊢
    refine ⟨hb.1, ?_, hb.2⟩
    have hlt_row : b.1.1 < b₀.1.1 := by
      by_contra hge
      have hle' : b₀.1.1 ≤ b.1.1 := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle' with heq | hlt
      · have hbeq : b = b₀ := Subtype.ext (Prod.ext heq.symm (hb.1.trans hb₀R.1.symm))
        subst hbeq
        exact not_lt_of_ge hb.2 hlt_b₀
      · have hSlt : S b₀ < S b := hS.2 b₀ b (hb₀R.1.trans hb.1.symm) hlt
        exact not_lt_of_ge hb.2 (lt_trans hlt_b₀ hSlt)
    exact lt_trans hlt_row hb₀R.2

private lemma prefixCount_perm_le {n : ℕ} {μ : YoungDiagram} {S : Word n μ}
    (hS : isSemistandard n μ S) {q : Equiv.Perm (Box μ)} (hq : q ∈ colPerms μ)
    (m : Fin n) (r : ℕ) :
    prefixCount (S ∘ q) m r ≤ prefixCount S m r := by
  rw [prefixCount_eq_sum_col, prefixCount_eq_sum_col]
  exact Finset.sum_le_sum fun j _ => colPrefixCount_perm_le hS hq j m r

private lemma prefixCount_rowPerm {n : ℕ} {μ : YoungDiagram} (T : Word n μ)
    {p : Equiv.Perm (Box μ)} (hp : p ∈ rowPerms μ) (m : Fin n) (r : ℕ) :
    prefixCount (T ∘ p.symm) m r = prefixCount T m r := by
  classical
  have hpinv : p.symm ∈ rowPerms μ := rowPerms_inv hp
  rw [mem_rowPerms] at hpinv
  simp only [prefixCount]
  refine Finset.card_bij (fun b _ => p.symm b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hb ⊢
    exact ⟨by rw [hpinv b]; exact hb.1, hb.2⟩
  · intro b₁ _ b₂ _ h; exact p.symm.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨p b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.symm_apply_apply]
    rw [mem_rowPerms] at hp
    exact ⟨by rw [hp b]; exact hb.1, hb.2⟩

private lemma ssyt_eq_of_prefixCount_eq {n : ℕ} {μ : YoungDiagram} {S T : Word n μ}
    (hS : isSemistandard n μ S) (hT : isSemistandard n μ T)
    (heq : ∀ m : Fin n, ∀ r ∈ Finset.range (μ.colLen 0 + 1),
      prefixCount T m r = prefixCount S m r) :
    T = S := by
  classical
  have hrow : ∀ (i : ℕ), i < μ.colLen 0 → ∀ (m : Fin n),
      (Finset.univ.filter (fun b : Box μ => b.1.1 = i ∧ T b ≤ m)).card =
      (Finset.univ.filter (fun b : Box μ => b.1.1 = i ∧ S b ≤ m)).card := by
    intro i hi m
    have hsplit : ∀ X : Word n μ,
        prefixCount X m (i + 1) =
        prefixCount X m i + (Finset.univ.filter (fun b : Box μ => b.1.1 = i ∧ X b ≤ m)).card := by
      intro X
      simp only [prefixCount]
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro ⟨hlt, hle⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact Or.inl ⟨h, hle⟩
          · exact Or.inr ⟨h, hle⟩
        · rintro (⟨h, hle⟩ | ⟨h, hle⟩)
          · exact ⟨Nat.lt_succ_of_lt h, hle⟩
          · exact ⟨h ▸ Nat.lt_succ_self i, hle⟩
      · rw [Finset.disjoint_left]
        intro b h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
    have h1 := heq m (i + 1) (Finset.mem_range.mpr (by omega))
    have h0 := heq m i (Finset.mem_range.mpr (by omega))
    rw [hsplit T, hsplit S, h0] at h1
    omega
  ext b
  by_contra hne
  have haux : ∀ (X Y : Word n μ), isSemistandard n μ X → isSemistandard n μ Y →
      (∀ m, (Finset.univ.filter (fun c : Box μ => c.1.1 = b.1.1 ∧ X c ≤ m)).card =
            (Finset.univ.filter (fun c : Box μ => c.1.1 = b.1.1 ∧ Y c ≤ m)).card) →
      ¬ (X b < Y b) := by
    intro X Y hX hY hcard hlt
    let m := X b
    have hss : Finset.univ.filter (fun c : Box μ => c.1.1 = b.1.1 ∧ Y c ≤ m) ⊂
               Finset.univ.filter (fun c : Box μ => c.1.1 = b.1.1 ∧ X c ≤ m) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        refine ⟨hc.1, ?_⟩
        have hclt : c.1.2 < b.1.2 := by
          by_contra hge
          have hle' : b.1.2 ≤ c.1.2 := Nat.le_of_not_lt hge
          rcases eq_or_lt_of_le hle' with heqc | hltc
          · have hcb : c = b := Subtype.ext (Prod.ext hc.1 heqc.symm)
            subst hcb
            exact not_lt_of_ge hc.2 hlt
          · have hYle : Y b ≤ Y c := hY.1 b c hc.1.symm hltc
            exact not_lt_of_ge (le_trans hYle hc.2) hlt
        exact hX.1 c b hc.1 hclt
      · intro heqset
        have hbmem : b ∈ Finset.univ.filter (fun c : Box μ => c.1.1 = b.1.1 ∧ X c ≤ m) := by
          simp [m]
        rw [← heqset] at hbmem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbmem
        exact not_lt_of_ge hbmem hlt
    have hcard_lt := Finset.card_lt_card hss
    have hcm := hcard m
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact haux T S hT hS (hrow b.1.1 (box_row_lt_colLen0 b)) hlt
  · exact haux S T hS hT (fun m => (hrow b.1.1 (box_row_lt_colLen0 b) m).symm) hgt

private lemma ssyt_colPerm_eq_one {n : ℕ} {μ : YoungDiagram} {S : Word n μ}
    (hS : isSemistandard n μ S) {p q : Equiv.Perm (Box μ)}
    (hp : p ∈ rowPerms μ) (hq : q ∈ colPerms μ)
    (heq : S ∘ q = S ∘ p.symm) : q = 1 := by
  classical
  have hcol_eq : ∀ j ∈ Finset.range (μ.rowLen 0), ∀ (m : Fin n) (r : ℕ),
      colPrefixCount (S ∘ q) j m r = colPrefixCount S j m r := by
    intro j hj m r
    have hsum : ∑ k ∈ Finset.range (μ.rowLen 0), colPrefixCount (S ∘ q) k m r =
        ∑ k ∈ Finset.range (μ.rowLen 0), colPrefixCount S k m r := by
      rw [← prefixCount_eq_sum_col, ← prefixCount_eq_sum_col, heq, prefixCount_rowPerm S hp]
    exact (Finset.sum_eq_sum_iff_of_le (fun k _ => colPrefixCount_perm_le hS hq k m r)).mp hsum j hj
  apply Equiv.ext
  intro b
  have hval : ∀ m : Fin n, S (q b) ≤ m ↔ S b ≤ m := by
    intro m
    have hsplit : ∀ X : Word n μ,
        colPrefixCount X b.1.2 m (b.1.1 + 1) =
        colPrefixCount X b.1.2 m b.1.1 + (if X b ≤ m then 1 else 0) := by
      intro X
      simp only [colPrefixCount]
      have hunion :
          Finset.univ.filter (fun c : Box μ => c.1.2 = b.1.2 ∧ c.1.1 < b.1.1 + 1 ∧ X c ≤ m) =
          Finset.univ.filter (fun c : Box μ => c.1.2 = b.1.2 ∧ c.1.1 < b.1.1 ∧ X c ≤ m) ∪
          (if X b ≤ m then {b} else ∅) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        split_ifs with hX
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨hc2, hlt, hle⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inl ⟨hc2, h, hle⟩
            · exact Or.inr (Subtype.ext (Prod.ext h hc2))
          · rintro (⟨hc2, h, hle⟩ | rfl)
            · exact ⟨hc2, Nat.lt_succ_of_lt h, hle⟩
            · exact ⟨rfl, Nat.lt_succ_self _, hX⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨hc2, hlt, hle⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact ⟨hc2, h, hle⟩
            · exfalso
              have hcb : c = b := Subtype.ext (Prod.ext h hc2)
              exact hX (hcb ▸ hle)
          · rintro ⟨hc2, h, hle⟩
            exact ⟨hc2, Nat.lt_succ_of_lt h, hle⟩
      rw [hunion, Finset.card_union_of_disjoint]
      · split_ifs <;> simp
      · split_ifs with hX
        · simp
        · simp
    have h1 := hcol_eq b.1.2 (Finset.mem_range.mpr (box_col_lt_rowLen0 b)) m (b.1.1 + 1)
    have h0 := hcol_eq b.1.2 (Finset.mem_range.mpr (box_col_lt_rowLen0 b)) m b.1.1
    rw [hsplit (S ∘ q), hsplit S, h0] at h1
    simp only [Function.comp_apply] at h1
    by_cases ha : S (q b) ≤ m <;> by_cases hb' : S b ≤ m <;> simp [ha, hb'] at h1 ⊢
  have hSeq : S (q b) = S b := le_antisymm ((hval (S b)).mpr le_rfl) ((hval (S (q b))).mp le_rfl)
  rw [mem_colPerms] at hq
  have hcol : (q b).1.2 = b.1.2 := hq b
  have hrow : (q b).1.1 = b.1.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (hS.2 (q b) b hcol hlt) hSeq
    · exact ne_of_gt (hS.2 b (q b) hcol.symm hgt) hSeq
  exact Subtype.ext (Prod.ext hrow hcol)

private lemma youngMatrix_apply_eq (n : ℕ) (μ : YoungDiagram) (S T : Word n μ) :
    youngMatrix n μ S T =
      ∑ q ∈ colPerms μ, ∑ p ∈ rowPerms μ,
        ((Equiv.Perm.sign q : ℤˣ) : ℤ) • (if S ∘ q = T ∘ p.symm then (1 : ℂ) else 0) := by
  classical
  rw [youngMatrix_eq, colAlt, rowSym, Matrix.sum_mul]
  simp only [Matrix.sum_apply, Matrix.smul_mul, Matrix.mul_sum, Matrix.smul_apply,
    permMatrix_mul, permMatrix]
  refine Finset.sum_congr rfl fun q _ => ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have h : (S = T ∘ ⇑(Equiv.symm (q * p))) ↔ (S ∘ q = T ∘ p.symm) := by
    constructor
    · intro heq; funext b; rw [heq]; simp [perm_symm_mul]
    · intro heq; funext b
      have := congrFun heq (q.symm b)
      simpa [perm_symm_mul] using this
  simp [h]

private lemma youngMatrix_ssyt_score_le {n : ℕ} {μ : YoungDiagram} {S T : Word n μ}
    (hS : isSemistandard n μ S) (hT : isSemistandard n μ T)
    (hne : youngMatrix n μ S T ≠ 0) :
    tableauScore T ≤ tableauScore S ∧ (tableauScore T = tableauScore S → T = S) := by
  classical
  rw [youngMatrix_apply_eq] at hne
  have hex : ∃ q ∈ colPerms μ, ∃ p ∈ rowPerms μ, S ∘ q = T ∘ p.symm := by
    by_contra hall
    apply hne
    refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p hp => ?_
    have hneq : S ∘ q ≠ T ∘ p.symm := fun h => hall ⟨q, hq, p, hp, h⟩
    simp [hneq]
  rcases hex with ⟨q, hq, p, hp, heq⟩
  have hle_pt : ∀ m : Fin n, ∀ r, prefixCount T m r ≤ prefixCount S m r := by
    intro m r
    rw [← prefixCount_rowPerm T hp m r, ← heq]
    exact prefixCount_perm_le hS hq m r
  refine ⟨?_, ?_⟩
  · exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun r _ => hle_pt m r
  · intro hscore
    have hm : ∀ m ∈ (Finset.univ : Finset (Fin n)),
        ∑ r ∈ Finset.range (μ.colLen 0 + 1), prefixCount T m r =
        ∑ r ∈ Finset.range (μ.colLen 0 + 1), prefixCount S m r :=
      (Finset.sum_eq_sum_iff_of_le (fun m _ =>
        Finset.sum_le_sum fun r _ => hle_pt m r)).mp hscore
    refine ssyt_eq_of_prefixCount_eq hS hT fun m r hr => ?_
    exact (Finset.sum_eq_sum_iff_of_le (fun r' _ => hle_pt m r')).mp
      (hm m (Finset.mem_univ m)) r hr

private lemma youngMatrix_ssyt_diag_ne_zero {n : ℕ} {μ : YoungDiagram} {S : Word n μ}
    (hS : isSemistandard n μ S) : youngMatrix n μ S S ≠ 0 := by
  classical
  rw [youngMatrix_apply_eq]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Box μ))]
  · simp only [map_one, Units.val_one, one_zsmul]
    have hcard : ∑ p ∈ rowPerms μ, (if S ∘ (1 : Equiv.Perm (Box μ)) = S ∘ p.symm then (1 : ℂ) else 0) =
        (((rowPerms μ).filter (fun p => S = S ∘ p.symm)).card : ℂ) := by
      have hcongr : ∑ p ∈ rowPerms μ, (if S ∘ (1 : Equiv.Perm (Box μ)) = S ∘ p.symm then (1 : ℂ) else 0) =
          ∑ p ∈ rowPerms μ, (if S = S ∘ p.symm then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp
      rw [hcongr, Finset.sum_boole]
    rw [hcard]
    have hpos : 0 < ((rowPerms μ).filter (fun p => S = S ∘ p.symm)).card := by
      refine Finset.card_pos.mpr ⟨1, ?_⟩
      simp only [Finset.mem_filter, rowPerms_one, true_and]
      funext b
      simp [perm_symm_one]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  · intro q hq hq1
    refine Finset.sum_eq_zero fun p hp => ?_
    have hneq : S ∘ q ≠ S ∘ p.symm := fun heq => hq1 (ssyt_colPerm_eq_one hS hp hq heq)
    simp [hneq]
  · intro h; exact (h (colPerms_one μ)).elim

private lemma ssyt_card_le_rank (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    (ssytOfWeight n μ w).card ≤ (youngMatrix n μ * weightProj n μ w).rank := by
  classical
  let f : ↥(ssytOfWeight n μ w) → (Word n μ → ℂ) :=
    fun T => (youngMatrix n μ * weightProj n μ w).mulVec (Pi.single T.1 1)
  have hf_eq : ∀ T : ↥(ssytOfWeight n μ w),
      f T = (youngMatrix n μ).mulVec (Pi.single T.1 1) := by
    intro T
    have hw : wordWeight T.1 = w := (Finset.mem_filter.mp T.2).2.2
    simp only [f, ← Matrix.mulVec_mulVec]
    congr 1
    ext x
    simp only [weightProj, Matrix.mulVec_diagonal, Pi.single_apply]
    split_ifs with h1 <;> simp_all
  have hli : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hex : ∃ T : ↥(ssytOfWeight n μ w), c T ≠ 0 := by
      by_contra hall
      exact hne fun T => by_contra fun hT => hall ⟨T, hT⟩
    let supp := Finset.univ.filter (fun T : ↥(ssytOfWeight n μ w) => c T ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      rcases hex with ⟨T, hT⟩
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image supp (fun T => tableauScore T.1) hsupp_ne
    have hcS : c S ≠ 0 := (Finset.mem_filter.mp hS_mem).2
    have hSS : isSemistandard n μ S.1 := (Finset.mem_filter.mp S.2).2.1
    have heval := congrFun hc S.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hmul_single : ∀ (A : Matrix (Word n μ) (Word n μ) ℂ) (x y : Word n μ),
        (A.mulVec (Pi.single y 1)) x = A x y := by
      intro A x y; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single S] at heval
    · rw [hf_eq S, hmul_single] at heval
      rcases mul_eq_zero.mp heval with h0 | h0
      · exact hcS h0
      · exact youngMatrix_ssyt_diag_ne_zero hSS h0
    · intro T _ hTS
      by_cases hcT : c T = 0
      · simp [hcT]
      · rw [hf_eq T, hmul_single]
        have hST : isSemistandard n μ T.1 := (Finset.mem_filter.mp T.2).2.1
        have hzero : youngMatrix n μ S.1 T.1 = 0 := by
          by_contra hyne
          have hle := youngMatrix_ssyt_score_le hSS hST hyne
          have hmin := hS_min T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcT⟩)
          have heq_score : tableauScore T.1 = tableauScore S.1 := le_antisymm hle.1 hmin
          exact hTS (Subtype.ext (hle.2 heq_score))
        simp [hzero]
    · intro h; exact (h (Finset.mem_univ S)).elim
  have hrange : ∀ T : ↥(ssytOfWeight n μ w),
      f T ∈ LinearMap.range (youngMatrix n μ * weightProj n μ w).mulVecLin := by
    intro T
    exact ⟨Pi.single T.1 1, rfl⟩
  let g : ↥(ssytOfWeight n μ w) → LinearMap.range (youngMatrix n μ * weightProj n μ w).mulVecLin :=
    fun T => ⟨f T, hrange T⟩
  have hli_g : LinearIndependent ℂ g := by
    have : LinearIndependent ℂ ((LinearMap.range (youngMatrix n μ * weightProj n μ w).mulVecLin).subtype ∘ g) := hli
    exact LinearIndependent.of_comp _ this
  have hcard := hli_g.fintype_card_le_finrank
  simpa [Matrix.rank, Fintype.card_coe] using hcard

/-! ### Section 4: Upper bound via Garnir relations and column-score straightening -/

private noncomputable def garnirPerms {μ : YoungDiagram} (S : Finset (Box μ)) :
    Finset (Equiv.Perm (Box μ)) := by
  classical
  exact Finset.univ.filter (fun σ => ∀ b, b ∉ S → σ b = b)

private noncomputable def garnirAlt (n : ℕ) (μ : YoungDiagram) (S : Finset (Box μ)) :
    Matrix (Word n μ) (Word n μ) ℂ :=
  ∑ σ ∈ garnirPerms S, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • permMatrix n μ σ

private lemma mem_garnirPerms {μ : YoungDiagram} {S : Finset (Box μ)}
    {σ : Equiv.Perm (Box μ)} :
    σ ∈ garnirPerms S ↔ ∀ b, b ∉ S → σ b = b := by
  classical
  simp [garnirPerms]

private lemma garnirPerms_one {μ : YoungDiagram} (S : Finset (Box μ)) :
    (1 : Equiv.Perm (Box μ)) ∈ garnirPerms S := by
  rw [mem_garnirPerms]; intro b _; rfl

private lemma garnirPerms_mul {μ : YoungDiagram} {S : Finset (Box μ)}
    {σ τ : Equiv.Perm (Box μ)} (hσ : σ ∈ garnirPerms S) (hτ : τ ∈ garnirPerms S) :
    σ * τ ∈ garnirPerms S := by
  rw [mem_garnirPerms] at hσ hτ ⊢
  intro b hb; simp [hτ b hb, hσ b hb]

private lemma garnirPerms_inv {μ : YoungDiagram} {S : Finset (Box μ)}
    {σ : Equiv.Perm (Box μ)} (hσ : σ ∈ garnirPerms S) :
    σ⁻¹ ∈ garnirPerms S := by
  rw [mem_garnirPerms] at hσ ⊢
  intro b hb
  have := hσ b hb
  exact (Equiv.symm_apply_eq σ).mpr this.symm

private lemma perm_mul_garnirAlt (n : ℕ) (μ : YoungDiagram) {S : Finset (Box μ)}
    {t : Equiv.Perm (Box μ)} (ht : t ∈ garnirPerms S) (hsign : Equiv.Perm.sign t = -1) :
    permMatrix n μ t * garnirAlt n μ S = - garnirAlt n μ S := by
  simp only [garnirAlt, Finset.mul_sum, mul_smul_comm, permMatrix_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun σ _ => t * σ) ?_ ?_ ?_ ?_
  · intro σ hσ; exact garnirPerms_mul ht hσ
  · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
  · intro τ hτ; exact ⟨t⁻¹ * τ, garnirPerms_mul (garnirPerms_inv ht) hτ, by simp⟩
  · intro σ _
    rw [map_mul, hsign, Units.val_mul, Units.val_neg, Units.val_one, neg_one_mul, neg_zsmul, neg_neg]

private lemma dualYoungMatrix_mul_garnirAlt_eq_zero (n : ℕ) (μ : YoungDiagram)
    (r c : ℕ) (hrc : (r, c) ∈ μ) (hrc1 : (r, c + 1) ∈ μ) :
    let A : Finset (Box μ) := by
      classical exact Finset.univ.filter (fun b : Box μ => b.1.2 = c ∧ r ≤ b.1.1)
    let B : Finset (Box μ) := by
      classical exact Finset.univ.filter (fun b : Box μ => b.1.2 = c + 1 ∧ b.1.1 ≤ r)
    dualYoungMatrix n μ * garnirAlt n μ (A ∪ B) = 0 := by
  classical
  intro A B
  let S := A ∪ B
  have hrc_lt : r < μ.colLen c := μ.mem_iff_lt_colLen.mp hrc
  have hrc1_lt : r < μ.colLen (c + 1) := μ.mem_iff_lt_colLen.mp hrc1
  have hcol_le : μ.colLen (c + 1) ≤ μ.colLen c := μ.colLen_anti c (c + 1) (Nat.le_succ c)
  have hA_card : A.card = μ.colLen c - r := by
    have hbij : A.card = (Finset.Ico r (μ.colLen c)).card := by
      refine Finset.card_bij (fun b _ => b.1.1) ?_ ?_ ?_
      · intro b hb
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [Finset.mem_Ico]
        exact ⟨hb.2, hb.1 ▸ μ.mem_iff_lt_colLen.mp b.2⟩
      · intro b₁ hb₁ b₂ hb₂ h
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        exact Subtype.ext (Prod.ext h (hb₁.1.trans hb₂.1.symm))
      · intro i hi
        rw [Finset.mem_Ico] at hi
        have himem : (i, c) ∈ μ := μ.mem_iff_lt_colLen.mpr hi.2
        exact ⟨⟨(i, c), himem⟩, by simp [A, hi.1], rfl⟩
    rw [hbij, Nat.card_Ico]
  have hB_card : B.card = r + 1 := by
    have hbij : B.card = (Finset.range (r + 1)).card := by
      refine Finset.card_bij (fun b _ => b.1.1) ?_ ?_ ?_
      · intro b hb
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        rw [Finset.mem_range]; omega
      · intro b₁ hb₁ b₂ hb₂ h
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
        exact Subtype.ext (Prod.ext h (hb₁.1.trans hb₂.1.symm))
      · intro i hi
        rw [Finset.mem_range] at hi
        have himem : (i, c + 1) ∈ μ := μ.mem_iff_lt_colLen.mpr (by omega)
        exact ⟨⟨(i, c + 1), himem⟩, by simp [B]; omega, rfl⟩
    rw [hbij, Finset.card_range]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    omega
  have hS_card : S.card = μ.colLen c + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
    omega
  rw [dualYoungMatrix, colAlt, Matrix.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  suffices hzero : rowSym n μ * permMatrix n μ u * garnirAlt n μ S = 0 by
    rw [hzero, smul_zero]
  have hu_col : ∀ b : Box μ, (u b).1.2 = b.1.2 := mem_colPerms.mp hu
  let f : ↥S → Fin (μ.colLen c) := fun b =>
    ⟨(u b.1).1.1, by
      have hb : b.1 ∈ A ∨ b.1 ∈ B := Finset.mem_union.mp b.2
      have h1 : (u b.1).1.1 < μ.colLen (u b.1).1.2 := μ.mem_iff_lt_colLen.mp (u b.1).2
      rw [hu_col b.1] at h1
      rcases hb with hA | hB
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rwa [hA.1] at h1
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hB
        rw [hB.1] at h1
        exact lt_of_lt_of_le h1 hcol_le⟩
  have hcard_lt : Fintype.card (Fin (μ.colLen c)) < Fintype.card ↥S := by
    rw [Fintype.card_fin, Fintype.card_coe, hS_card]
    exact Nat.lt_succ_self _
  obtain ⟨b₁, b₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  have hne' : b₁.1 ≠ b₂.1 := fun h => hne (Subtype.ext h)
  have hrow_eq : (u b₁.1).1.1 = (u b₂.1).1.1 := congrArg Fin.val hfeq
  let p : Equiv.Perm (Box μ) := Equiv.swap (u b₁.1) (u b₂.1)
  let t : Equiv.Perm (Box μ) := Equiv.swap b₁.1 b₂.1
  have hp : p ∈ rowPerms μ := by
    rw [mem_rowPerms]
    intro b
    by_cases h1 : b = u b₁.1
    · subst h1; simp [p, hrow_eq]
    · by_cases h2 : b = u b₂.1
      · subst h2; simp [p, hrow_eq]
      · simp [p, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have ht : t ∈ garnirPerms S := by
    rw [mem_garnirPerms]
    intro b hb
    have h1 : b ≠ b₁.1 := fun h => hb (h ▸ b₁.2)
    have h2 : b ≠ b₂.1 := fun h => hb (h ▸ b₂.2)
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hsign : Equiv.Perm.sign t = -1 := Equiv.Perm.sign_swap hne'
  have hpu : p * u = u * t := by
    apply Equiv.ext
    intro b
    simp only [Equiv.Perm.mul_apply, p, t]
    by_cases h1 : b = b₁.1
    · subst h1; simp
    · by_cases h2 : b = b₂.1
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (u.injective h)) (fun h => h2 (u.injective h))]
  have hneg : rowSym n μ * permMatrix n μ u * garnirAlt n μ S =
      -(rowSym n μ * permMatrix n μ u * garnirAlt n μ S) := by
    calc
      rowSym n μ * permMatrix n μ u * garnirAlt n μ S
          = (rowSym n μ * permMatrix n μ p) * permMatrix n μ u * garnirAlt n μ S := by
            rw [rowSym_mul_perm n μ hp]
      _ = rowSym n μ * (permMatrix n μ p * permMatrix n μ u) * garnirAlt n μ S := by
            simp only [Matrix.mul_assoc]
      _ = rowSym n μ * (permMatrix n μ u * permMatrix n μ t) * garnirAlt n μ S := by
            rw [permMatrix_mul, hpu, ← permMatrix_mul]
      _ = rowSym n μ * permMatrix n μ u * (permMatrix n μ t * garnirAlt n μ S) := by
            simp only [Matrix.mul_assoc]
      _ = rowSym n μ * permMatrix n μ u * (-garnirAlt n μ S) := by
            rw [perm_mul_garnirAlt n μ ht hsign]
      _ = -(rowSym n μ * permMatrix n μ u * garnirAlt n μ S) := by
            rw [Matrix.mul_neg]
  have h2 : (2 : ℂ) • (rowSym n μ * permMatrix n μ u * garnirAlt n μ S) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private def colScore (μ : YoungDiagram) {n : ℕ} (x : Word n μ) : ℕ :=
  ∑ b : Box μ, (x b : ℕ) * (μ.rowLen 0 - b.1.2)

private lemma colScore_colPerm {n : ℕ} {μ : YoungDiagram} (x : Word n μ)
    {q : Equiv.Perm (Box μ)} (hq : q ∈ colPerms μ) :
    colScore μ (x ∘ q.symm) = colScore μ x := by
  have hqinv : q.symm ∈ colPerms μ := colPerms_inv hq
  rw [mem_colPerms] at hqinv
  unfold colScore
  have h := Equiv.sum_comp q.symm (fun b : Box μ => (x b : ℕ) * (μ.rowLen 0 - b.1.2))
  rw [← h]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.comp_apply, hqinv b]

private lemma dualYoungMatrix_mulVec_colPerm (n : ℕ) (μ : YoungDiagram)
    {q : Equiv.Perm (Box μ)} (hq : q ∈ colPerms μ) (x : Word n μ) :
    (dualYoungMatrix n μ).mulVec (Pi.single (x ∘ q.symm) 1) =
      ((Equiv.Perm.sign q : ℤˣ) : ℤ) • (dualYoungMatrix n μ).mulVec (Pi.single x 1) := by
  rw [← permMatrix_mulVec_single, Matrix.mulVec_mulVec, dualYoungMatrix, Matrix.mul_assoc,
    colAlt_mul_perm n μ hq, mul_smul_comm, Matrix.smul_mulVec]

private lemma dualYoungMatrix_eq_zero_of_col_dup (n : ℕ) (μ : YoungDiagram) (x : Word n μ)
    {b₁ b₂ : Box μ} (hne : b₁ ≠ b₂) (hcol : b₁.1.2 = b₂.1.2) (hval : x b₁ = x b₂) :
    (dualYoungMatrix n μ).mulVec (Pi.single x 1) = 0 := by
  let q : Equiv.Perm (Box μ) := Equiv.swap b₁ b₂
  have hq : q ∈ colPerms μ := by
    rw [mem_colPerms]
    intro b
    by_cases h1 : b = b₁
    · subst h1; simp [q, hcol]
    · by_cases h2 : b = b₂
      · subst h2; simp [q, hcol]
      · simp [q, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hfix : x ∘ q.symm = x := by
    ext b
    simp only [Function.comp_apply, q, Equiv.symm_swap]
    by_cases h1 : b = b₁
    · subst h1; simp [hval]
    · by_cases h2 : b = b₂
      · subst h2; simp [hval]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hneg := dualYoungMatrix_mulVec_colPerm n μ hq x
  rw [hfix, Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one, neg_one_zsmul] at hneg
  have h2 : (2 : ℂ) • (dualYoungMatrix n μ).mulVec (Pi.single x 1) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma exists_colPerm_strictly_increasing {n : ℕ} {μ : YoungDiagram} (x : Word n μ)
    (hnodup : ∀ b₁ b₂ : Box μ, b₁ ≠ b₂ → b₁.1.2 = b₂.1.2 → x b₁ ≠ x b₂) :
    ∃ q ∈ colPerms μ, ∀ b₁ b₂ : Box μ, b₁.1.2 = b₂.1.2 → b₁.1.1 < b₂.1.1 →
      (x ∘ q.symm) b₁ < (x ∘ q.symm) b₂ := by
  let invScore : Equiv.Perm (Box μ) → ℕ :=
    fun q => ∑ b : Box μ, ((x ∘ q.symm) b : ℕ) * (μ.colLen 0 - b.1.1)
  have hne : (colPerms μ).Nonempty := ⟨1, colPerms_one μ⟩
  obtain ⟨q, hq, hq_min⟩ := Finset.exists_min_image (colPerms μ) invScore hne
  refine ⟨q, hq, ?_⟩
  intro b₁ b₂ hcol hlt
  have hqinv : q.symm ∈ colPerms μ := colPerms_inv hq
  rw [mem_colPerms] at hqinv
  have hne_b : b₁ ≠ b₂ := fun h => ne_of_lt hlt (congrArg (fun b : Box μ => b.1.1) h)
  have hval_ne : (x ∘ q.symm) b₁ ≠ (x ∘ q.symm) b₂ := by
    apply hnodup (q.symm b₁) (q.symm b₂) (fun h => hne_b (q.symm.injective h))
    rw [hqinv b₁, hqinv b₂, hcol]
  rcases lt_or_gt_of_ne hval_ne with h | h
  · exact h
  · exfalso
    let t : Equiv.Perm (Box μ) := Equiv.swap b₁ b₂
    have ht : t ∈ colPerms μ := by
      rw [mem_colPerms]
      intro b
      by_cases h1 : b = b₁
      · subst h1; simp [t, hcol]
      · by_cases h2 : b = b₂
        · subst h2; simp [t, hcol]
        · simp [t, Equiv.swap_apply_of_ne_of_ne h1 h2]
    let q' := t * q
    have hq' : q' ∈ colPerms μ := colPerms_mul ht hq
    have hmin_le : invScore q ≤ invScore q' := hq_min q' hq'
    let y := x ∘ q.symm
    have hy' : x ∘ q'.symm = y ∘ t := by
      funext b
      simp only [Function.comp_apply, q', y, perm_symm_mul]
      have htinv : t.symm = t := Equiv.symm_swap b₁ b₂
      rw [htinv]
    have hlt_score : invScore q' < invScore q := by
      change ∑ b : Box μ, ((x ∘ q'.symm) b : ℕ) * (μ.colLen 0 - b.1.1) <
             ∑ b : Box μ, (y b : ℕ) * (μ.colLen 0 - b.1.1)
      rw [hy']
      have hsplit : ∀ f : Box μ → ℕ,
          ∑ b : Box μ, f b = f b₁ + f b₂ + ∑ b ∈ (Finset.univ.erase b₁).erase b₂, f b := by
        intro f
        have hb₂ : b₂ ∈ Finset.univ.erase b₁ := Finset.mem_erase.mpr ⟨hne_b.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁),
            ← Finset.add_sum_erase _ _ hb₂, add_assoc]
      rw [hsplit, hsplit]
      have hrest :
          ∑ b ∈ (Finset.univ.erase b₁).erase b₂, ((y ∘ t) b : ℕ) * (μ.colLen 0 - b.1.1) =
          ∑ b ∈ (Finset.univ.erase b₁).erase b₂, (y b : ℕ) * (μ.colLen 0 - b.1.1) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        have h2 : b ≠ b₂ := (Finset.mem_erase.mp hb).1
        have h1 : b ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        simp [t, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hrest]
      simp only [Function.comp_apply, t, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hb1_lt : b₁.1.1 < μ.colLen 0 := box_row_lt_colLen0 b₁
      have hb2_lt : b₂.1.1 < μ.colLen 0 := box_row_lt_colLen0 b₂
      have hy_lt : (y b₂ : ℕ) < (y b₁ : ℕ) := h
      have hdiff : (y b₂ : ℕ) * (μ.colLen 0 - b₁.1.1) + (y b₁ : ℕ) * (μ.colLen 0 - b₂.1.1) <
                   (y b₁ : ℕ) * (μ.colLen 0 - b₁.1.1) + (y b₂ : ℕ) * (μ.colLen 0 - b₂.1.1) := by
        zify [le_of_lt hb1_lt, le_of_lt hb2_lt]
        nlinarith
      omega
    omega

private lemma exists_adj_row_descent {n : ℕ} {μ : YoungDiagram} {x : Word n μ}
    (hcol : ∀ b₁ b₂ : Box μ, b₁.1.2 = b₂.1.2 → b₁.1.1 < b₂.1.1 → x b₁ < x b₂)
    (hnot : ¬ isSemistandard n μ x) :
    ∃ (r c : ℕ) (hrc : (r, c) ∈ μ) (hrc1 : (r, c + 1) ∈ μ),
      x ⟨(r, c + 1), hrc1⟩ < x ⟨(r, c), hrc⟩ := by
  have hrow_not : ¬ (∀ b c : Box μ, b.1.1 = c.1.1 → b.1.2 < c.1.2 → x b ≤ x c) :=
    fun h => hnot ⟨h, hcol⟩
  have hex : ∃ b c : Box μ, b.1.1 = c.1.1 ∧ b.1.2 < c.1.2 ∧ x c < x b := by
    by_contra hall
    apply hrow_not
    intro b c h1 h2
    exact le_of_not_gt fun hlt => hall ⟨b, c, h1, h2, hlt⟩
  rcases hex with ⟨b, c, hrow, hlt, hxlt⟩
  have hstep : ∀ k (c₁ : ℕ) (h1 : (b.1.1, c₁) ∈ μ) (h2 : (b.1.1, c₁ + k) ∈ μ),
      x ⟨(b.1.1, c₁ + k), h2⟩ < x ⟨(b.1.1, c₁), h1⟩ →
      ∃ (j : ℕ) (hj : (b.1.1, j) ∈ μ) (hj1 : (b.1.1, j + 1) ∈ μ),
        x ⟨(b.1.1, j + 1), hj1⟩ < x ⟨(b.1.1, j), hj⟩ := by
    intro k
    induction k with
    | zero =>
      intro c₁ h1 h2 hlt'
      exact (lt_irrefl _ hlt').elim
    | succ k ih =>
      intro c₁ h1 h2 hlt'
      have hmid : (b.1.1, c₁ + 1) ∈ μ :=
        μ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, by omega⟩) h2
      by_cases h1lt : x ⟨(b.1.1, c₁ + 1), hmid⟩ < x ⟨(b.1.1, c₁), h1⟩
      · exact ⟨c₁, h1, hmid, h1lt⟩
      · have hle : x ⟨(b.1.1, c₁), h1⟩ ≤ x ⟨(b.1.1, c₁ + 1), hmid⟩ := le_of_not_gt h1lt
        have h2' : (b.1.1, (c₁ + 1) + k) ∈ μ := by rwa [Nat.add_right_comm]
        have hlt2 : x ⟨(b.1.1, (c₁ + 1) + k), h2'⟩ < x ⟨(b.1.1, c₁ + 1), hmid⟩ := by
          have heq : (⟨(b.1.1, (c₁ + 1) + k), h2'⟩ : Box μ) = ⟨(b.1.1, c₁ + (k + 1)), h2⟩ := by
            apply Subtype.ext; dsimp only; exact Prod.ext rfl (by omega)
          rw [heq]
          exact lt_of_lt_of_le hlt' hle
        exact ih (c₁ + 1) hmid h2' hlt2
  have h1 : (b.1.1, b.1.2) ∈ μ := b.2
  have h2 : (b.1.1, b.1.2 + (c.1.2 - b.1.2)) ∈ μ := by
    have : (b.1.1, b.1.2 + (c.1.2 - b.1.2)) = c.1 := Prod.ext hrow (by omega)
    rw [this]; exact c.2
  have hlt' : x ⟨(b.1.1, b.1.2 + (c.1.2 - b.1.2)), h2⟩ < x ⟨(b.1.1, b.1.2), h1⟩ := by
    have hb_eq : (⟨(b.1.1, b.1.2), h1⟩ : Box μ) = b := Subtype.ext (Prod.eta b.1)
    have hc_eq : (⟨(b.1.1, b.1.2 + (c.1.2 - b.1.2)), h2⟩ : Box μ) = c := by
      apply Subtype.ext
      dsimp only
      exact Prod.ext hrow (by omega)
    rw [hb_eq, hc_eq]
    exact hxlt
  obtain ⟨j, hj, hj1, hdesc⟩ := hstep (c.1.2 - b.1.2) b.1.2 h1 h2 hlt'
  exact ⟨b.1.1, j, hj, hj1, hdesc⟩

private lemma colScore_garnir_lt {n : ℕ} {μ : YoungDiagram} {x : Word n μ}
    (hcol : ∀ b₁ b₂ : Box μ, b₁.1.2 = b₂.1.2 → b₁.1.1 < b₂.1.1 → x b₁ < x b₂)
    {r c : ℕ} {hrc : (r, c) ∈ μ} {hrc1 : (r, c + 1) ∈ μ}
    (hdesc : x ⟨(r, c + 1), hrc1⟩ < x ⟨(r, c), hrc⟩)
    {σ : Equiv.Perm (Box μ)}
    (hσ : σ ∈ garnirPerms (by classical
      exact Finset.univ.filter (fun b : Box μ => b.1.2 = c ∧ r ≤ b.1.1) ∪
            Finset.univ.filter (fun b : Box μ => b.1.2 = c + 1 ∧ b.1.1 ≤ r)))
    (hnotcol : σ ∉ colPerms μ) :
    colScore μ (x ∘ σ.symm) < colScore μ x := by
  classical
  let A : Finset (Box μ) := Finset.univ.filter (fun b : Box μ => b.1.2 = c ∧ r ≤ b.1.1)
  let B : Finset (Box μ) := Finset.univ.filter (fun b : Box μ => b.1.2 = c + 1 ∧ b.1.1 ≤ r)
  let S := A ∪ B
  have hσ_fix : ∀ b, b ∉ S → σ b = b := mem_garnirPerms.mp hσ
  have hσinv_fix : ∀ b, b ∉ S → σ.symm b = b := mem_garnirPerms.mp (garnirPerms_inv hσ)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    omega
  -- Every element of A has x b ≥ x(r, c), every element of B has x b ≤ x(r, c+1) < x(r, c)
  let pivot : ℕ := (x ⟨(r, c), hrc⟩ : ℕ)
  have hA_ge : ∀ b ∈ A, pivot ≤ (x b : ℕ) := by
    intro b hb
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases eq_or_lt_of_le hb.2 with hr | hr
    · have hbeq : b = ⟨(r, c), hrc⟩ := Subtype.ext (Prod.ext hr.symm hb.1)
      rw [hbeq]
    · exact le_of_lt (hcol ⟨(r, c), hrc⟩ b hb.1.symm hr)
  have hB_lt : ∀ b ∈ B, (x b : ℕ) < pivot := by
    intro b hb
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases eq_or_lt_of_le hb.2 with hr | hr
    · have hbeq : b = ⟨(r, c + 1), hrc1⟩ := Subtype.ext (Prod.ext hr hb.1)
      rw [hbeq]; exact hdesc
    · exact lt_trans (hcol b ⟨(r, c + 1), hrc1⟩ hb.1 hr) hdesc
  -- Image A' = σ⁻¹(A) ⊆ S
  let A' : Finset (Box μ) := A.map σ.symm.toEmbedding
  have hA'_sub : A' ⊆ S := by
    intro b hb
    rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
    by_contra hnotS
    have : σ (σ.symm a) = σ.symm a := hσ_fix (σ.symm a) hnotS
    simp only [Equiv.apply_symm_apply] at this
    exact hnotS (this ▸ Finset.mem_union_left B ha)
  have hA'_ne : A' ≠ A := by
    intro heq
    apply hnotcol
    rw [mem_colPerms]
    intro b
    by_cases hbS : b ∈ S
    · rcases Finset.mem_union.mp hbS with hbA | hbB
      · have hσbA : σ b ∈ A := by
          have hbA' : b ∈ A' := heq ▸ hbA
          rcases Finset.mem_map.mp hbA' with ⟨a, ha, hab⟩
          simp only [Equiv.coe_toEmbedding] at hab
          rw [← hab, Equiv.apply_symm_apply]; exact ha
        have h1 := (Finset.mem_filter.mp hbA).2.1
        have h2 := (Finset.mem_filter.mp hσbA).2.1
        exact h2.trans h1.symm
      · have hσbS : σ b ∈ S := by
          by_contra hnot
          have h1 := hσinv_fix (σ b) hnot
          simp only [Equiv.symm_apply_apply] at h1
          exact hnot (h1 ▸ hbS)
        have hσb_notA : σ b ∉ A := by
          intro hA'
          have : b ∈ A' := Finset.mem_map.mpr ⟨σ b, hA', by simp⟩
          rw [heq] at this
          exact Finset.disjoint_left.mp hdisj this hbB
        have hσbB : σ b ∈ B := (Finset.mem_union.mp hσbS).resolve_left hσb_notA
        have h1 := (Finset.mem_filter.mp hbB).2.1
        have h2 := (Finset.mem_filter.mp hσbB).2.1
        exact h2.trans h1.symm
    · rw [hσ_fix b hbS]
  -- Sum on A strictly decreases
  have hsumA_lt : ∑ b ∈ A, ((x ∘ σ.symm) b : ℕ) < ∑ b ∈ A, (x b : ℕ) := by
    have hmap : ∑ b ∈ A, ((x ∘ σ.symm) b : ℕ) = ∑ b ∈ A', (x b : ℕ) := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    have hcard_eq : A'.card = A.card := Finset.card_map _
    have h1 : ∑ b ∈ A', (x b : ℕ) = ∑ b ∈ A' ∩ A, (x b : ℕ) + ∑ b ∈ A' \ A, (x b : ℕ) := by
      have hd : Disjoint (A' ∩ A) (A' \ A) :=
        Finset.disjoint_left.mpr fun b h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hu : A' ∩ A ∪ A' \ A = A' := by ext b; by_cases h : b ∈ A <;> simp [h]
      rw [← Finset.sum_union hd, hu]
    have h2 : ∑ b ∈ A, (x b : ℕ) = ∑ b ∈ A ∩ A', (x b : ℕ) + ∑ b ∈ A \ A', (x b : ℕ) := by
      have hd : Disjoint (A ∩ A') (A \ A') :=
        Finset.disjoint_left.mpr fun b h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hu : A ∩ A' ∪ A \ A' = A := by ext b; by_cases h : b ∈ A' <;> simp [h]
      rw [← Finset.sum_union hd, hu]
    rw [h1, h2, Finset.inter_comm A A']
    have hsdiff_card : (A' \ A).card = (A \ A').card := by
      have hc1 := Finset.card_inter_add_card_sdiff A' A
      have hc2 := Finset.card_inter_add_card_sdiff A A'
      rw [Finset.inter_comm A A'] at hc2
      omega
    have hne_diff : (A' \ A).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hA'_ne (Finset.eq_of_subset_of_card_le hempty (le_of_eq hcard_eq.symm))
    have hlt_left : ∑ b ∈ A' \ A, (x b : ℕ) < (A' \ A).card * pivot := by
      calc ∑ b ∈ A' \ A, (x b : ℕ)
          < ∑ _b ∈ A' \ A, pivot := by
            refine Finset.sum_lt_sum_of_nonempty hne_diff fun b hb => ?_
            have hbS := hA'_sub (Finset.mem_sdiff.mp hb).1
            have hbB : b ∈ B := (Finset.mem_union.mp hbS).resolve_left (Finset.mem_sdiff.mp hb).2
            exact hB_lt b hbB
        _ = (A' \ A).card * pivot := by simp
    have hle_right : (A \ A').card * pivot ≤ ∑ b ∈ A \ A', (x b : ℕ) := by
      calc (A \ A').card * pivot
          = ∑ _b ∈ A \ A', pivot := by simp
        _ ≤ ∑ b ∈ A \ A', (x b : ℕ) :=
            Finset.sum_le_sum fun b hb => hA_ge b (Finset.mem_sdiff.mp hb).1
    rw [hsdiff_card] at hlt_left
    omega
  -- Total sum on S is preserved
  have hsumS_eq : ∑ b ∈ S, ((x ∘ σ.symm) b : ℕ) = ∑ b ∈ S, (x b : ℕ) := by
    refine Finset.sum_bij (fun b _ => σ.symm b) ?_ ?_ ?_ ?_
    · intro b hb
      by_contra hnot
      have := hσ_fix (σ.symm b) hnot
      simp only [Equiv.apply_symm_apply] at this
      exact hnot (this ▸ hb)
    · intro b₁ _ b₂ _ h; exact σ.symm.injective h
    · intro b hb
      refine ⟨σ b, ?_, by simp⟩
      by_contra hnot
      have h1 := hσinv_fix (σ b) hnot
      simp only [Equiv.symm_apply_apply] at h1
      exact hnot (h1 ▸ hb)
    · intro b _; rfl
  -- Now compare colScore
  have hS_split : ∀ y : Word n μ,
      colScore μ y =
        (∑ b ∈ Sᶜ, (y b : ℕ) * (μ.rowLen 0 - b.1.2)) +
        (∑ b ∈ A, (y b : ℕ)) * (μ.rowLen 0 - c) +
        (∑ b ∈ B, (y b : ℕ)) * (μ.rowLen 0 - (c + 1)) := by
    intro y
    unfold colScore
    rw [← Finset.sum_compl_add_sum S, Finset.sum_union hdisj, ← add_assoc]
    congr 1
    · congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.mp hb).2.1]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.mp hb).2.1]
  rw [hS_split (x ∘ σ.symm), hS_split x]
  have hcompl_eq :
      ∑ b ∈ Sᶜ, ((x ∘ σ.symm) b : ℕ) * (μ.rowLen 0 - b.1.2) =
      ∑ b ∈ Sᶜ, (x b : ℕ) * (μ.rowLen 0 - b.1.2) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [Finset.mem_compl] at hb
    simp [hσinv_fix b hb]
  rw [hcompl_eq]
  have hsumAB_eq :
      (∑ b ∈ A, ((x ∘ σ.symm) b : ℕ)) + (∑ b ∈ B, ((x ∘ σ.symm) b : ℕ)) =
      (∑ b ∈ A, (x b : ℕ)) + (∑ b ∈ B, (x b : ℕ)) := by
    rw [← Finset.sum_union hdisj, ← Finset.sum_union hdisj]
    exact hsumS_eq
  have hc1_lt : c + 1 < μ.rowLen 0 := box_col_lt_rowLen0 ⟨(r, c + 1), hrc1⟩
  have hweight_eq : μ.rowLen 0 - c = (μ.rowLen 0 - (c + 1)) + 1 := by omega
  rw [hweight_eq]
  nlinarith

private lemma dualYoungMatrix_mem_span_ssyt (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    ∀ x : Word n μ, wordWeight x = w →
      (dualYoungMatrix n μ).mulVec (Pi.single x 1) ∈
        Submodule.span ℂ (Set.range (fun T : ↥(ssytOfWeight n μ w) =>
          (dualYoungMatrix n μ).mulVec (Pi.single T.1 1))) := by
  classical
  let M := Submodule.span ℂ (Set.range (fun T : ↥(ssytOfWeight n μ w) =>
    (dualYoungMatrix n μ).mulVec (Pi.single T.1 1)))
  suffices h : ∀ k : ℕ, ∀ x : Word n μ, colScore μ x = k → wordWeight x = w →
      (dualYoungMatrix n μ).mulVec (Pi.single x 1) ∈ M by
    intro x hx; exact h (colScore μ x) x rfl hx
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x hk hx
    by_cases hdup : ∃ b₁ b₂ : Box μ, b₁ ≠ b₂ ∧ b₁.1.2 = b₂.1.2 ∧ x b₁ = x b₂
    · rcases hdup with ⟨b₁, b₂, hne, hcol, hval⟩
      rw [dualYoungMatrix_eq_zero_of_col_dup n μ x hne hcol hval]
      exact M.zero_mem
    · have hnodup : ∀ b₁ b₂ : Box μ, b₁ ≠ b₂ → b₁.1.2 = b₂.1.2 → x b₁ ≠ x b₂ :=
        fun b₁ b₂ hne hcol hval => hdup ⟨b₁, b₂, hne, hcol, hval⟩
      obtain ⟨q, hq, hstrict⟩ := exists_colPerm_strictly_increasing x hnodup
      let x' := x ∘ q.symm
      have hx'_w : wordWeight x' = w := by rw [wordWeight_comp_perm, hx]
      have hx'_score : colScore μ x' = k := by rw [colScore_colPerm x hq, hk]
      have hrel : (dualYoungMatrix n μ).mulVec (Pi.single x 1) =
          ((Equiv.Perm.sign q : ℤˣ) : ℤ) • (dualYoungMatrix n μ).mulVec (Pi.single x' 1) := by
        have h1 := dualYoungMatrix_mulVec_colPerm n μ hq x
        rw [h1, smul_smul, int_unit_sq, one_zsmul]
      rw [hrel, ← Int.cast_smul_eq_zsmul ℂ]
      refine M.smul_mem _ ?_
      by_cases hss : isSemistandard n μ x'
      · refine Submodule.subset_span ?_
        exact ⟨⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hss, hx'_w⟩⟩, rfl⟩
      · obtain ⟨r, c, hrc, hrc1, hdesc⟩ := exists_adj_row_descent hstrict hss
        let A : Finset (Box μ) := Finset.univ.filter (fun b : Box μ => b.1.2 = c ∧ r ≤ b.1.1)
        let B : Finset (Box μ) := Finset.univ.filter (fun b : Box μ => b.1.2 = c + 1 ∧ b.1.1 ≤ r)
        let S := A ∪ B
        have hG0 := dualYoungMatrix_mul_garnirAlt_eq_zero n μ r c hrc hrc1
        have hvec0 : (dualYoungMatrix n μ * garnirAlt n μ S).mulVec (Pi.single x' 1) = 0 := by
          rw [hG0, Matrix.zero_mulVec]
        let H := (garnirPerms S).filter (fun σ => σ ∈ colPerms μ)
        let K := (garnirPerms S).filter (fun σ => σ ∉ colPerms μ)
        have hsum_split :
            (dualYoungMatrix n μ * garnirAlt n μ S).mulVec (Pi.single x' 1) =
            (∑ σ ∈ H, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
              (dualYoungMatrix n μ).mulVec (Pi.single (x' ∘ σ.symm) 1)) +
            (∑ σ ∈ K, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
              (dualYoungMatrix n μ).mulVec (Pi.single (x' ∘ σ.symm) 1)) := by
          simp only [garnirAlt, Matrix.mul_sum, mul_smul_comm]
          rw [← Finset.sum_filter_add_sum_filter_not (garnirPerms S) (fun σ => σ ∈ colPerms μ),
            Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
          congr 1
          · refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, permMatrix_mulVec_single]
          · refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, permMatrix_mulVec_single]
        rw [hsum_split] at hvec0
        have hH_sum :
            ∑ σ ∈ H, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
              (dualYoungMatrix n μ).mulVec (Pi.single (x' ∘ σ.symm) 1) =
            (H.card : ℂ) • (dualYoungMatrix n μ).mulVec (Pi.single x' 1) := by
          have hterm : ∀ σ ∈ H, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
              (dualYoungMatrix n μ).mulVec (Pi.single (x' ∘ σ.symm) 1) =
              (dualYoungMatrix n μ).mulVec (Pi.single x' 1) := by
            intro σ hσ
            rw [dualYoungMatrix_mulVec_colPerm n μ (Finset.mem_filter.mp hσ).2 x',
              smul_smul, int_unit_sq, one_zsmul]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          simp [Nat.cast_smul_eq_nsmul]
        rw [hH_sum] at hvec0
        have hK_mem :
            (∑ σ ∈ K, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
              (dualYoungMatrix n μ).mulVec (Pi.single (x' ∘ σ.symm) 1)) ∈ M := by
          refine M.sum_mem fun σ hσ => ?_
          rw [← Int.cast_smul_eq_zsmul ℂ]
          refine M.smul_mem _ ?_
          have hσG : σ ∈ garnirPerms S := (Finset.mem_filter.mp hσ).1
          have hσnotC : σ ∉ colPerms μ := (Finset.mem_filter.mp hσ).2
          have hlt := colScore_garnir_lt hstrict hdesc hσG hσnotC
          rw [hx'_score] at hlt
          exact ih (colScore μ (x' ∘ σ.symm)) hlt (x' ∘ σ.symm) rfl (by rw [wordWeight_comp_perm, hx'_w])
        have hH_pos : 0 < H.card := by
          refine Finset.card_pos.mpr ⟨1, ?_⟩
          exact Finset.mem_filter.mpr ⟨garnirPerms_one S, colPerms_one μ⟩
        have hH_ne : (H.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hH_pos)
        have hsmul_mem : (H.card : ℂ) • (dualYoungMatrix n μ).mulVec (Pi.single x' 1) ∈ M := by
          have : (H.card : ℂ) • (dualYoungMatrix n μ).mulVec (Pi.single x' 1) =
              -(∑ σ ∈ K, ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
                (dualYoungMatrix n μ).mulVec (Pi.single (x' ∘ σ.symm) 1)) :=
            eq_neg_of_add_eq_zero_left hvec0
          rw [this]
          exact M.neg_mem hK_mem
        have hinv := M.smul_mem (H.card : ℂ)⁻¹ hsmul_mem
        rwa [inv_smul_smul₀ hH_ne] at hinv

private lemma rank_le_ssyt_card (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    (youngMatrix n μ * weightProj n μ w).rank ≤ (ssytOfWeight n μ w).card := by
  classical
  have htrans : (youngMatrix n μ * weightProj n μ w)ᵀ =
      dualYoungMatrix n μ * weightProj n μ w := by
    rw [youngMatrix_comm_weightProj, Matrix.transpose_mul, youngMatrix_transpose, weightProj_transpose]
  rw [← Matrix.rank_transpose, htrans]
  let M := Submodule.span ℂ (Set.range (fun T : ↥(ssytOfWeight n μ w) =>
    (dualYoungMatrix n μ).mulVec (Pi.single T.1 1)))
  have hle : LinearMap.range (dualYoungMatrix n μ * weightProj n μ w).mulVecLin ≤ M := by
    rintro _ ⟨v, rfl⟩
    change (dualYoungMatrix n μ * weightProj n μ w).mulVec v ∈ M
    have hv : v = ∑ x : Word n μ, v x • Pi.single x (1 : ℂ) := by
      ext y; simp [Pi.single_apply]
    rw [hv, Matrix.mulVec_sum]
    refine M.sum_mem fun x _ => ?_
    rw [Matrix.mulVec_smul]
    refine M.smul_mem _ ?_
    rw [← Matrix.mulVec_mulVec]
    by_cases hxw : wordWeight x = w
    · have hp : (weightProj n μ w).mulVec (Pi.single x 1) = Pi.single x 1 := by
        ext y
        simp only [weightProj, Matrix.mulVec_diagonal, Pi.single_apply]
        split_ifs with h1 <;> simp_all
      rw [hp]
      exact dualYoungMatrix_mem_span_ssyt n μ w x hxw
    · have hp : (weightProj n μ w).mulVec (Pi.single x 1) = 0 := by
        ext y
        simp only [weightProj, Matrix.mulVec_diagonal, Pi.single_apply, Pi.zero_apply]
        split_ifs with h1 h2
        · subst h2; exact (hxw h1).elim
        · simp
        · simp
        · simp
      rw [hp, Matrix.mulVec_zero]
      exact M.zero_mem
  have hfin := Submodule.finrank_mono hle
  have hspan := finrank_span_le_card (R := ℂ) (Set.range (fun T : ↥(ssytOfWeight n μ w) =>
    (dualYoungMatrix n μ).mulVec (Pi.single T.1 1)))
  have hcard_le : (Set.range (fun T : ↥(ssytOfWeight n μ w) =>
      (dualYoungMatrix n μ).mulVec (Pi.single T.1 1))).toFinset.card ≤ (ssytOfWeight n μ w).card := by
    calc (Set.range (fun T : ↥(ssytOfWeight n μ w) =>
            (dualYoungMatrix n μ).mulVec (Pi.single T.1 1))).toFinset.card
        ≤ Fintype.card ↥(ssytOfWeight n μ w) := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le
      _ = (ssytOfWeight n μ w).card := Fintype.card_coe _
  rw [Matrix.rank]
  exact le_trans hfin (le_trans hspan (by simpa [Fintype.card_coe] using hcard_le))

private lemma rank_weightProj_eq_ssyt_card (n : ℕ) (μ : YoungDiagram) (w : Fin n → ℕ) :
    (youngMatrix n μ * weightProj n μ w).rank = (ssytOfWeight n μ w).card :=
  le_antisymm (rank_le_ssyt_card n μ w) (ssyt_card_le_rank n μ w)

/-! ### Section 5: Orthonormal basis Q, idempotent trace, derivative, and main theorem -/

private lemma trace_idempotent {d : ℕ} (R : Matrix (Fin d) (Fin d) ℂ) (hR : R * R = R) :
    Matrix.trace R = (R.rank : ℂ) := by
  let f : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) := R.mulVecLin
  have hf : f.comp f = f := by
    apply LinearMap.ext
    intro v
    change R.mulVec (R.mulVec v) = R.mulVec v
    rw [Matrix.mulVec_mulVec, hR]
  let Rg := LinearMap.range f
  let Kr := LinearMap.ker f
  have hcompl : IsCompl Rg Kr := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro x ⟨y, rfl⟩ hker
      have hfx : f (f y) = 0 := hker
      have : f (f y) = f y := congrArg (fun g : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => g y) hf
      rw [← this, hfx]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨f x, ⟨x, rfl⟩, x - f x, ?_, add_sub_cancel (f x) x⟩
      change f (x - f x) = 0
      rw [map_sub, show f (f x) = f x from
        congrArg (fun g : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => g x) hf, sub_self]
  let e := Submodule.prodEquivOfIsCompl Rg Kr hcompl
  let bR := Module.finBasis ℂ Rg
  let bK := Module.finBasis ℂ Kr
  let b := (bR.prod bK).map e
  have htr : Matrix.trace R = LinearMap.trace ℂ (Fin d → ℂ) f := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin d)) f]
    congr 1
    ext i j
    simp [f, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ b f]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hleft : ∑ i : Fin (Module.finrank ℂ Rg), LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) =
      (Module.finrank ℂ Rg : ℂ) := by
    have hterm : ∀ i : Fin (Module.finrank ℂ Rg),
        LinearMap.toMatrix b b f (Sum.inl i) (Sum.inl i) = 1 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have hbi : b (Sum.inl i) = (bR i : Fin d → ℂ) := by
        simp [b, e]
      have hfbi : f (b (Sum.inl i)) = b (Sum.inl i) := by
        rw [hbi]
        rcases (bR i).2 with ⟨y, hy⟩
        rw [← hy]
        exact congrArg (fun g : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) => g y) hf
      rw [hfbi, Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    simp
  have hright : ∑ j : Fin (Module.finrank ℂ Kr), LinearMap.toMatrix b b f (Sum.inr j) (Sum.inr j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = (bK j : Fin d → ℂ) := by
      simp [b, e]
    have hfbj : f (b (Sum.inr j)) = 0 := by
      rw [hbj]; exact (bK j).2
    rw [hfbj, map_zero, Finsupp.zero_apply]
  rw [hleft, hright, add_zero]
  rfl

private lemma proj_mul_comm_eq {n d : ℕ} {μ : YoungDiagram}
    {Q : Matrix (Word n μ) (Fin d) ℂ}
    (hQorth : Q.conjTranspose * Q = 1)
    (hQrange : Set.range Q.mulVec = Set.range (youngMatrix n μ).mulVec)
    {A : Matrix (Word n μ) (Word n μ) ℂ}
    (hAcomm : youngMatrix n μ * A = A * youngMatrix n μ) :
    (Q * Q.conjTranspose) * A * Q = A * Q := by
  have hQ_pres : ∀ v : Fin d → ℂ, ∃ w : Fin d → ℂ, A.mulVec (Q.mulVec v) = Q.mulVec w := by
    intro v
    have hv : Q.mulVec v ∈ Set.range (youngMatrix n μ).mulVec := hQrange ▸ ⟨v, rfl⟩
    rcases hv with ⟨u, hu⟩
    have hAv : A.mulVec (Q.mulVec v) ∈ Set.range (youngMatrix n μ).mulVec := by
      rw [← hu, Matrix.mulVec_mulVec, ← hAcomm, ← Matrix.mulVec_mulVec]
      exact ⟨A.mulVec u, rfl⟩
    rw [← hQrange] at hAv
    rcases hAv with ⟨w, hw⟩
    exact ⟨w, hw.symm⟩
  ext x j
  have hcol : ((Q * Q.conjTranspose) * A * Q).mulVec (Pi.single j 1) =
      (A * Q).mulVec (Pi.single j 1) := by
    obtain ⟨w, hw⟩ := hQ_pres (Pi.single j 1)
    calc ((Q * Q.conjTranspose) * A * Q).mulVec (Pi.single j 1)
        = (Q * Q.conjTranspose).mulVec ((A * Q).mulVec (Pi.single j 1)) := by
          rw [Matrix.mul_assoc (Q * Q.conjTranspose) A Q]
          exact (Matrix.mulVec_mulVec (Pi.single j 1) (Q * Q.conjTranspose) (A * Q)).symm
      _ = (Q * Q.conjTranspose).mulVec (A.mulVec (Q.mulVec (Pi.single j 1))) :=
          congrArg (Q * Q.conjTranspose).mulVec (Matrix.mulVec_mulVec (Pi.single j 1) A Q).symm
      _ = (Q * Q.conjTranspose).mulVec (Q.mulVec w) := by rw [hw]
      _ = (Q * (Q.conjTranspose * Q)).mulVec w := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Q.mulVec w := by rw [hQorth, Matrix.mul_one]
      _ = (A * Q).mulVec (Pi.single j 1) := by rw [← hw, Matrix.mulVec_mulVec]
  have h1 := congrFun hcol x
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1

private lemma compress_mul_of_comm {n d : ℕ} {μ : YoungDiagram}
    {Q : Matrix (Word n μ) (Fin d) ℂ}
    (hQorth : Q.conjTranspose * Q = 1)
    (hQrange : Set.range Q.mulVec = Set.range (youngMatrix n μ).mulVec)
    {A B : Matrix (Word n μ) (Word n μ) ℂ}
    (hBcomm : youngMatrix n μ * B = B * youngMatrix n μ) :
    compress n d μ Q A * compress n d μ Q B = compress n d μ Q (A * B) := by
  unfold compress
  calc
    (Q.conjTranspose * A * Q) * (Q.conjTranspose * B * Q)
        = Q.conjTranspose * A * ((Q * Q.conjTranspose) * B * Q) := by
          simp only [Matrix.mul_assoc]
    _ = Q.conjTranspose * A * (B * Q) := by
          rw [proj_mul_comm_eq hQorth hQrange hBcomm]
    _ = Q.conjTranspose * (A * B) * Q := by
          simp only [Matrix.mul_assoc]

private lemma rank_compress_weightProj {n d : ℕ} {μ : YoungDiagram}
    {Q : Matrix (Word n μ) (Fin d) ℂ}
    (hQorth : Q.conjTranspose * Q = 1)
    (hQrange : Set.range Q.mulVec = Set.range (youngMatrix n μ).mulVec)
    (w : Fin n → ℕ) :
    (compress n d μ Q (weightProj n μ w)).rank = (youngMatrix n μ * weightProj n μ w).rank := by
  let R := compress n d μ Q (weightProj n μ w)
  have hQinj : Function.Injective Q.mulVecLin := by
    intro u v h
    have h1 : Q.conjTranspose.mulVec (Q.mulVec u) = Q.conjTranspose.mulVec (Q.mulVec v) :=
      congrArg Q.conjTranspose.mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQorth, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hmap : (LinearMap.range R.mulVecLin).map Q.mulVecLin =
      LinearMap.range (youngMatrix n μ * weightProj n μ w).mulVecLin := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      have h1 : Q.mulVec (R.mulVec u) = (weightProj n μ w).mulVec (Q.mulVec u) := by
        rw [Matrix.mulVec_mulVec]
        change (Q * (Q.conjTranspose * weightProj n μ w * Q)).mulVec u = _
        have hproj := proj_mul_comm_eq hQorth hQrange (youngMatrix_comm_weightProj n μ w)
        have heq : Q * (Q.conjTranspose * weightProj n μ w * Q) = weightProj n μ w * Q := by
          simpa [Matrix.mul_assoc] using hproj
        rw [heq, ← Matrix.mulVec_mulVec]
      rw [h1]
      have hQu : Q.mulVec u ∈ Set.range (youngMatrix n μ).mulVec := hQrange ▸ ⟨u, rfl⟩
      rcases hQu with ⟨z, hz⟩
      rw [← hz, Matrix.mulVec_mulVec, ← youngMatrix_comm_weightProj]
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      have hy : (youngMatrix n μ * weightProj n μ w).mulVec z ∈ Set.range Q.mulVec := by
        rw [hQrange, ← Matrix.mulVec_mulVec]
        exact ⟨(weightProj n μ w).mulVec z, rfl⟩
      rcases hy with ⟨v, hv⟩
      refine ⟨v, ⟨v, ?_⟩, hv⟩
      have hPw : (weightProj n μ w).mulVec (Q.mulVec v) = Q.mulVec v := by
        rw [hv, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← youngMatrix_comm_weightProj,
          Matrix.mul_assoc, weightProj_mul_self]
      calc R.mulVec v
          = Q.conjTranspose.mulVec ((weightProj n μ w).mulVec (Q.mulVec v)) := by
            simp only [R, compress, ← Matrix.mulVec_mulVec]
        _ = Q.conjTranspose.mulVec (Q.mulVec v) := by rw [hPw]
        _ = v := by rw [Matrix.mulVec_mulVec, hQorth, Matrix.one_mulVec]
  rw [Matrix.rank, Matrix.rank, ← hmap]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Q.mulVecLin hQinj (LinearMap.range R.mulVecLin)))

private lemma hasDerivAt_compress_tensorMatrix (n d : ℕ) (μ : YoungDiagram)
    (Q : Matrix (Word n μ) (Fin d) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℂ => compress n d μ Q (tensorMatrix n μ (1 + t • X)))
      (compress n d μ Q (tensorDifferential n μ X)) 0 := by
  classical
  have hcoord : ∀ i j : Fin d,
      HasDerivAt (fun t : ℂ => compress n d μ Q (tensorMatrix n μ (1 + t • X)) i j)
        (compress n d μ Q (tensorDifferential n μ X) i j) 0 := by
    intro i j
    have hfun : (fun t : ℂ => compress n d μ Q (tensorMatrix n μ (1 + t • X)) i j) =
        fun t : ℂ => ∑ x : Word n μ, ∑ y : Word n μ,
          (Q.conjTranspose i x * Q y j) * tensorMatrix n μ (1 + t • X) x y := by
      ext t
      simp only [compress, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    have hder : compress n d μ Q (tensorDifferential n μ X) i j =
        ∑ x : Word n μ, ∑ y : Word n μ,
          (Q.conjTranspose i x * Q y j) * tensorDifferential n μ X x y := by
      simp only [compress, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hfun, hder]
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ => ?_
    refine HasDerivAt.const_mul _ ?_
    have hprod :
        HasDerivAt (fun t : ℂ => ∏ b : Box μ, ((1 : Matrix (Fin n) (Fin n) ℂ) (x b) (y b) + t * X (x b) (y b)))
          (∑ b : Box μ, (∏ c ∈ Finset.univ.erase b,
              ((1 : Matrix (Fin n) (Fin n) ℂ) (x c) (y c) + (0 : ℂ) * X (x c) (y c))) * X (x b) (y b))
          0 := by
      refine HasDerivAt.fun_finsetProd (𝔸' := ℂ) (u := Finset.univ)
        (f := fun b (t : ℂ) => (1 : Matrix (Fin n) (Fin n) ℂ) (x b) (y b) + t * X (x b) (y b))
        (f' := fun b => X (x b) (y b)) fun b _ => ?_
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (X (x b) (y b))).const_add
        ((1 : Matrix (Fin n) (Fin n) ℂ) (x b) (y b))
    have hfeq : (fun t : ℂ => tensorMatrix n μ (1 + t • X) x y) =
        fun t : ℂ => ∏ b : Box μ, ((1 : Matrix (Fin n) (Fin n) ℂ) (x b) (y b) + t * X (x b) (y b)) := by
      funext t
      simp [tensorMatrix, Matrix.add_apply, Matrix.smul_apply]
    have hdeq : tensorDifferential n μ X x y =
        ∑ b : Box μ, (∏ c ∈ Finset.univ.erase b,
          ((1 : Matrix (Fin n) (Fin n) ℂ) (x c) (y c) + (0 : ℂ) * X (x c) (y c))) * X (x b) (y b) := by
      simp only [tensorDifferential, zero_mul, add_zero, Matrix.one_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hfeq, hdeq]
    exact hprod
  have hpi : HasDerivAt
      (fun t : ℂ => fun i j => compress n d μ Q (tensorMatrix n μ (1 + t • X)) i j)
      (fun i j => compress n d μ Q (tensorDifferential n μ X) i j) 0 := by
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    intro j
    exact hcoord i j
  exact ⟨hpi.isLittleOTVS⟩

private lemma main_proof :
    ∀ (n : ℕ) (μ : YoungDiagram), (∀ b : Box μ, b.1.1 < n) →
      ∃ (d : ℕ) (Q : Matrix (Word n μ) (Fin d) ℂ),
        Q.conjTranspose * Q = 1 ∧
        Set.range Q.mulVec = Set.range (youngMatrix n μ).mulVec ∧
        (d : ℂ) = schur n μ (fun _ => 1) ∧
        (let ρ := fun U : Matrix (Fin n) (Fin n) ℂ =>
          compress n d μ Q (tensorMatrix n μ U)
         ρ 1 = 1 ∧
         (∀ U V : Matrix.unitaryGroup (Fin n) ℂ,
           ρ ((U * V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
           ρ (U : Matrix (Fin n) (Fin n) ℂ) * ρ (V : Matrix (Fin n) (Fin n) ℂ)) ∧
         (∀ z : Fin n → ℂ, Matrix.trace (ρ (Matrix.diagonal z)) = schur n μ z) ∧
         (∀ X : Matrix (Fin n) (Fin n) ℂ,
           HasDerivAt (fun t : ℂ => ρ (1 + t • X))
             (compress n d μ Q (tensorDifferential n μ X)) 0)) := by
  intro n μ _
  let e : (Word n μ → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Word n μ) :=
    (EuclideanSpace.equiv (Word n μ) ℂ).symm
  let W : Submodule ℂ (Word n μ → ℂ) := LinearMap.range (youngMatrix n μ).mulVecLin
  let WE : Submodule ℂ (EuclideanSpace ℂ (Word n μ)) := W.map e.toLinearMap
  let d : ℕ := Module.finrank ℂ WE
  let b : OrthonormalBasis (Fin d) ℂ WE := stdOrthonormalBasis ℂ WE
  let Q : Matrix (Word n μ) (Fin d) ℂ := fun x i => (b i : EuclideanSpace ℂ (Word n μ)).ofLp x
  have hQorth : Q.conjTranspose * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ x : Word n μ, Q.conjTranspose i x * Q x j =
        ∑ x : Word n μ, star ((b i : EuclideanSpace ℂ (Word n μ)).ofLp x) *
          (b j : EuclideanSpace ℂ (Word n μ)).ofLp x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.conjTranspose_apply]
    rw [hsum]
    have hinner : inner ℂ (b i : EuclideanSpace ℂ (Word n μ)) (b j : EuclideanSpace ℂ (Word n μ)) =
        ∑ x : Word n μ, star ((b i : EuclideanSpace ℂ (Word n μ)).ofLp x) *
          (b j : EuclideanSpace ℂ (Word n μ)).ofLp x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun x _ => mul_comm _ _
    rw [← hinner]
    have hb : inner ℂ (b i) (b j) = if i = j then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i j
    simpa [Submodule.coe_inner] using hb
  have hQrange : Set.range Q.mulVec = Set.range (youngMatrix n μ).mulVec := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      have hmem : e (Q.mulVec v) ∈ WE := by
        have heq : e (Q.mulVec v) = ∑ i : Fin d, v i • (b i : EuclideanSpace ℂ (Word n μ)) := by
          ext x
          change (Q.mulVec v) x = (∑ i : Fin d, v i • (b i : EuclideanSpace ℂ (Word n μ))).ofLp x
          rw [WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [heq]
        exact WE.sum_mem fun i _ => WE.smul_mem _ (b i).2
      rcases hmem with ⟨z, hz, hez⟩
      have : z = Q.mulVec v := e.injective hez
      subst this
      exact hz
    · rintro ⟨u, rfl⟩
      have hmem : e ((youngMatrix n μ).mulVec u) ∈ WE := ⟨_, ⟨u, rfl⟩, rfl⟩
      let w : WE := ⟨e ((youngMatrix n μ).mulVec u), hmem⟩
      let v : Fin d → ℂ := fun i => (b.repr w).ofLp i
      refine ⟨v, ?_⟩
      have hw : ∑ i : Fin d, v i • (b i : EuclideanSpace ℂ (Word n μ)) =
          e ((youngMatrix n μ).mulVec u) := by
        have hrepr := b.sum_repr w
        have hcoe := congrArg Subtype.val hrepr
        simpa [w, v] using hcoe
      ext x
      have hx := congrArg (fun f : EuclideanSpace ℂ (Word n μ) => f.ofLp x) hw
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hx
      change (Q.mulVec v) x = ((youngMatrix n μ).mulVec u) x
      rw [Matrix.mulVec, dotProduct]
      calc ∑ i : Fin d, Q x i * v i
          = ∑ i : Fin d, (v i • (b i : EuclideanSpace ℂ (Word n μ))).ofLp x := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        _ = (e ((youngMatrix n μ).mulVec u)).ofLp x := hx
        _ = ((youngMatrix n μ).mulVec u) x := rfl
  have hρ1 : compress n d μ Q (tensorMatrix n μ 1) = 1 := by
    rw [tensorMatrix_one, compress, Matrix.mul_one, hQorth]
  have hρmul : ∀ U V : Matrix.unitaryGroup (Fin n) ℂ,
      compress n d μ Q (tensorMatrix n μ ((U * V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) =
      compress n d μ Q (tensorMatrix n μ (U : Matrix (Fin n) (Fin n) ℂ)) *
      compress n d μ Q (tensorMatrix n μ (V : Matrix (Fin n) (Fin n) ℂ)) := by
    intro U V
    rw [Submonoid.coe_mul, tensorMatrix_mul,
      compress_mul_of_comm hQorth hQrange (youngMatrix_comm_tensorMatrix n μ V.1)]
  have htrace : ∀ z : Fin n → ℂ,
      Matrix.trace (compress n d μ Q (tensorMatrix n μ (Matrix.diagonal z))) = schur n μ z := by
    intro z
    rw [tensorMatrix_diagonal, schur_eq_sum_weights]
    simp only [compress, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    have hidem : compress n d μ Q (weightProj n μ w) * compress n d μ Q (weightProj n μ w) =
        compress n d μ Q (weightProj n μ w) := by
      rw [compress_mul_of_comm hQorth hQrange (youngMatrix_comm_weightProj n μ w),
        weightProj_mul_self]
    change Matrix.trace (compress n d μ Q (weightProj n μ w)) = _
    rw [trace_idempotent _ hidem, rank_compress_weightProj hQorth hQrange w,
      rank_weightProj_eq_ssyt_card]
  have hd : (d : ℂ) = schur n μ (fun _ => 1) := by
    have h := htrace (fun _ => 1)
    rw [Matrix.diagonal_one, hρ1, Matrix.trace_one, Fintype.card_fin] at h
    exact h
  exact ⟨d, Q, hQorth, hQrange, hd, hρ1, hρmul, htrace, hasDerivAt_compress_tensorMatrix n d μ Q⟩

end OMA.P_mse_5042704

theorem OMA.solution : type_of% @OMA.S_mse_5042704.main :=
  OMA.P_mse_5042704.main_proof

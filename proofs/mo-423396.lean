import OMAStatements.S_mo_423396
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort

open OMA.S_mo_423396

private lemma det_eq_sum_row {ℓ : ℕ} (M : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin ℓ, M i (σ i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.transpose_apply]

private lemma orderEmb_eq_of_range_eq {ℓ n : ℕ} (K₁ K₂ : Fin ℓ ↪o Fin n)
    (hr : Set.range K₁ = Set.range K₂) : K₁ = K₂ := by
  have h1 : ∀ m : ℕ, ∀ (hm : m < ℓ), K₁ ⟨m, hm⟩ = K₂ ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      let i : Fin ℓ := ⟨m, hm⟩
      have hmem1 : K₁ i ∈ Set.range K₂ := hr ▸ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmem1
      have hmem2 : K₂ i ∈ Set.range K₁ := hr.symm ▸ ⟨i, rfl⟩
      obtain ⟨k, hk⟩ := hmem2
      have hle1 : i ≤ j := by
        by_contra hlt
        push Not at hlt
        have := ih j.val hlt j.isLt
        have hlt2 : K₁ j < K₁ i := K₁.strictMono hlt
        rw [this, hj] at hlt2
        exact lt_irrefl _ hlt2
      have hle2 : i ≤ k := by
        by_contra hlt
        push Not at hlt
        have := ih k.val hlt k.isLt
        have hlt2 : K₂ k < K₂ i := K₂.strictMono hlt
        rw [← this, hk] at hlt2
        exact lt_irrefl _ hlt2
      have h1' : K₂ i ≤ K₁ i := by
        rw [← hj]
        exact K₂.monotone hle1
      have h2' : K₁ i ≤ K₂ i := by
        rw [← hk]
        exact K₁.monotone hle2
      exact le_antisymm h2' h1'
  ext i
  exact congrArg Fin.val (h1 i.val i.isLt)

private noncomputable def orderEmb_perm_equiv_inj (ℓ n : ℕ) :
    (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ) ≃ {f : Fin ℓ → Fin n // Function.Injective f} := by
  classical
  refine Equiv.ofBijective
    (fun p => ⟨fun i => p.1 (p.2 i), p.1.injective.comp p.2.injective⟩) ⟨?_, ?_⟩
  · rintro ⟨K₁, τ₁⟩ ⟨K₂, τ₂⟩ h
    have hfun : ∀ i, K₁ (τ₁ i) = K₂ (τ₂ i) := fun i => congrFun (congrArg Subtype.val h) i
    have hrange : Set.range K₁ = Set.range K₂ := by
      ext x
      simp only [Set.mem_range]
      exact ⟨fun ⟨j, hj⟩ => ⟨τ₂ (τ₁.symm j), by rw [← hfun, Equiv.apply_symm_apply, hj]⟩,
             fun ⟨j, hj⟩ => ⟨τ₁ (τ₂.symm j), by rw [hfun, Equiv.apply_symm_apply, hj]⟩⟩
    have hK : K₁ = K₂ := orderEmb_eq_of_range_eq K₁ K₂ hrange
    subst hK
    have hτ : τ₁ = τ₂ := Equiv.ext fun i => K₁.injective (hfun i)
    subst hτ
    rfl
  · rintro ⟨f, hf⟩
    let s : Finset (Fin n) := Finset.univ.image f
    have hs : s.card = ℓ := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let K : Fin ℓ ↪o Fin n := s.orderEmbOfFin hs
    let e1 : Fin ℓ ≃ s := Equiv.ofBijective
      (fun i => ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun a b h => hf (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
         exact ⟨i, rfl⟩⟩
    let e2 : Fin ℓ ≃ s := Equiv.ofBijective
      (fun i => ⟨K i, Finset.orderEmbOfFin_mem s hs i⟩)
      ⟨fun a b h => K.injective (congrArg Subtype.val h),
       fun ⟨y, hy⟩ => by
         have hrange : Set.range K = (s : Set (Fin n)) := Finset.range_orderEmbOfFin s hs
         have hy' : y ∈ Set.range K := hrange.symm ▸ hy
         obtain ⟨i, hi⟩ := hy'
         exact ⟨i, Subtype.ext hi⟩⟩
    refine ⟨(K, e1.trans e2.symm), ?_⟩
    apply Subtype.ext
    funext i
    have h := e2.apply_symm_apply (e1 i)
    exact congrArg Subtype.val h

private lemma cauchy_binet_square {n ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ℓ) ℝ) :
    (A * B).det =
      ∑ K : Fin ℓ ↪o Fin n, (A.submatrix id K).det * (B.submatrix K id).det := by
  classical
  calc (A * B).det
      = ∑ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℝ) *
          ∏ i : Fin ℓ, ∑ k : Fin n, A i k * B k (σ i) := by
        rw [det_eq_sum_row]
        rfl
    _ = ∑ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℝ) *
          ∑ f : Fin ℓ → Fin n, ∏ i : Fin ℓ, A i (f i) * B (f i) (σ i) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Fintype.prod_sum]
    _ = ∑ f : Fin ℓ → Fin n,
          (∏ i : Fin ℓ, A i (f i)) *
            ∑ σ : Equiv.Perm (Fin ℓ), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin ℓ, B (f i) (σ i) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_mul_distrib]
        ring
    _ = ∑ f : Fin ℓ → Fin n, (∏ i : Fin ℓ, A i (f i)) * (B.submatrix f id).det := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [det_eq_sum_row]
        rfl
    _ = ∑ f : {f : Fin ℓ → Fin n // Function.Injective f},
          (∏ i : Fin ℓ, A i (f.1 i)) * (B.submatrix f.1 id).det := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun f : Fin ℓ → Fin n => Function.Injective f)]
        have hzero : ∑ f ∈ Finset.univ.filter (fun f : Fin ℓ → Fin n => ¬ Function.Injective f),
            (∏ i : Fin ℓ, A i (f i)) * (B.submatrix f id).det = 0 := by
          refine Finset.sum_eq_zero fun f hf => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
          rw [Function.Injective] at hf
          push Not at hf
          obtain ⟨i, j, hij, hne⟩ := hf
          have hdet0 : (B.submatrix f id).det = 0 :=
            Matrix.det_zero_of_row_eq hne (by ext c; simp [Matrix.submatrix_apply, hij])
          rw [hdet0, mul_zero]
        rw [hzero, add_zero]
        exact Finset.sum_subtype (Finset.univ.filter (fun f : Fin ℓ → Fin n => Function.Injective f))
          (fun _ => by simp)
          (fun f => (∏ i : Fin ℓ, A i (f i)) * (B.submatrix f id).det)
    _ = ∑ p : (Fin ℓ ↪o Fin n) × Equiv.Perm (Fin ℓ),
          (∏ i : Fin ℓ, A i (p.1 (p.2 i))) * (B.submatrix (fun i => p.1 (p.2 i)) id).det := by
        exact (Fintype.sum_equiv (orderEmb_perm_equiv_inj ℓ n) _ _ fun _ => rfl).symm
    _ = ∑ K : Fin ℓ ↪o Fin n, ∑ τ : Equiv.Perm (Fin ℓ),
          (∏ i : Fin ℓ, A i (K (τ i))) * ((Equiv.Perm.sign τ : ℝ) * (B.submatrix K id).det) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun τ _ => ?_
        congr 1
        have hsub : B.submatrix (fun i => K (τ i)) id = (B.submatrix K id).submatrix τ id := rfl
        rw [hsub, Matrix.det_permute]
    _ = ∑ K : Fin ℓ ↪o Fin n, (A.submatrix id K).det * (B.submatrix K id).det := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [det_eq_sum_row (A.submatrix id K), Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ _ => ?_
        simp only [Matrix.submatrix_apply, id_eq]
        ring

theorem OMA.solution : type_of% @OMA.S_mo_423396.main := by
  have hcb : ∀ {k n m ℓ : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
      (I : Fin ℓ ↪o Fin k) (J : Fin ℓ ↪o Fin m),
      ((A * B).submatrix I J).det =
        ∑ K : Fin ℓ ↪o Fin n, (A.submatrix I K).det * (B.submatrix K J).det := by
    intro k n m ℓ A B I J
    have hmul : (A * B).submatrix I J = (A.submatrix I id) * (B.submatrix id J) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hmul, cauchy_binet_square]
    rfl
  refine ⟨hcb, fun A B hA hB ℓ I J => ?_⟩
  rw [hcb]
  exact Finset.sum_nonneg fun K _ => mul_nonneg (hA ℓ I K) (hB ℓ K J)

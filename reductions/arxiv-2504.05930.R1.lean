import OMAStatements.S_arxiv_2504_05930

-- Reduction arxiv-2504.05930.R1 of Totally equimodular matrices: decomposition and triangulation
-- Credit: @minimumnz

namespace OMA.R_arxiv_2504_05930_R1

open Matrix

def H1 : Prop :=
  ∀ m : ℕ, (m = 4 ∨ m = 5) →
    ∀ B : Matrix (Fin m) (Fin m) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) →
      |B.det| = 2 →
      OMA.S_arxiv_2504_05930.IsTEInterlace
        (Matrix.of fun i j : Fin (m + 1) =>
          Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i) →
      OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₆
        (Matrix.of fun i j : Fin (m + 1) =>
          Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i)

def H2 : Prop :=
  ∀ m : ℕ, 6 ≤ m →
    ∀ B : Matrix (Fin m) (Fin m) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) →
      |B.det| = 2 →
      ¬ OMA.S_arxiv_2504_05930.IsTEInterlace
        (Matrix.of fun i j : Fin (m + 1) =>
          Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i)

section Helpers

-- Part 1: Sign arithmetic and `Set.range SignType.cast`
private lemma abs_eq_one_of_pm1 {x : ℤ} (hx : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases hx with rfl | rfl <;> rfl

private lemma mul_sq_eq_one_of_pm1 {x : ℤ} (hx : x = 1 ∨ x = -1) : x * x = 1 := by
  rcases hx with rfl | rfl <;> rfl

private lemma mul_pm1 {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private lemma mul_zero_one_sign {s x : ℤ} (hs : s = 1 ∨ s = -1)
    (hx : x = 0 ∨ x = 1 ∨ x = -1) : s * x = 0 ∨ s * x = 1 ∨ s * x = -1 := by
  rcases hs with rfl | rfl <;> rcases hx with rfl | rfl | rfl <;> simp

private lemma mem_range_signType_cast_iff (z : ℤ) :
    z ∈ Set.range SignType.cast ↔ |z| ≤ 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> decide
  · intro hz
    have h1 : -1 ≤ z ∧ z ≤ 1 := abs_le.mp hz
    have hcases : z = 0 ∨ z = 1 ∨ z = -1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨-1, rfl⟩

-- Part 2: `OMA.S_arxiv_2504_05930.IsEquivalent` symmetry and transitivity
private lemma isEquivalent_symm {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ} (h : OMA.S_arxiv_2504_05930.IsEquivalent A B) : OMA.S_arxiv_2504_05930.IsEquivalent B A := by
  rcases h with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  refine ⟨σ.symm, τ.symm, fun i => ε (σ.symm i), fun j => δ (τ.symm j),
    fun i => hε _, fun j => hδ _, fun i j => ?_⟩
  have h1 := hB (σ.symm i) (τ.symm j)
  rw [σ.apply_symm_apply, τ.apply_symm_apply] at h1
  have hε2 := mul_sq_eq_one_of_pm1 (hε (σ.symm i))
  have hδ2 := mul_sq_eq_one_of_pm1 (hδ (τ.symm j))
  calc A i j = (ε (σ.symm i) * ε (σ.symm i)) * (δ (τ.symm j) * δ (τ.symm j)) * A i j := by
        rw [hε2, hδ2]; ring
    _ = ε (σ.symm i) * δ (τ.symm j) * (ε (σ.symm i) * δ (τ.symm j) * A i j) := by ring
    _ = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by rw [← h1]

private lemma isEquivalent_trans {n m p : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin m) ℤ} {C : Matrix (Fin p) (Fin p) ℤ}
    (h1 : OMA.S_arxiv_2504_05930.IsEquivalent A B) (h2 : OMA.S_arxiv_2504_05930.IsEquivalent B C) : OMA.S_arxiv_2504_05930.IsEquivalent A C := by
  rcases h1 with ⟨σ₁, τ₁, ε₁, δ₁, hε₁, hδ₁, hB⟩
  rcases h2 with ⟨σ₂, τ₂, ε₂, δ₂, hε₂, hδ₂, hC⟩
  refine ⟨σ₂.trans σ₁, τ₂.trans τ₁,
    fun i => ε₂ i * ε₁ (σ₂ i), fun j => δ₂ j * δ₁ (τ₂ j),
    fun i => mul_pm1 (hε₂ i) (hε₁ (σ₂ i)),
    fun j => mul_pm1 (hδ₂ j) (hδ₁ (τ₂ j)),
    fun i j => ?_⟩
  rw [hC i j, hB (σ₂ i) (τ₂ j)]
  simp only [Equiv.trans_apply]
  ring

-- Part 3: Invariance of `OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace` under `OMA.S_arxiv_2504_05930.IsEquivalent`
private lemma abs_det_submatrix_equiv {r : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (α β : Equiv.Perm (Fin r)) :
    |(K.submatrix α β).det| = |K.det| := by
  have h1 : (K.submatrix α β) = (K.submatrix id β).submatrix α id := rfl
  rw [h1, Matrix.det_permute, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign α) with hα | hα <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign β) with hβ | hβ <;>
    simp [hα, hβ]

private lemma abs_det_resigned_sub {r : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (α β : Equiv.Perm (Fin r)) (u v : Fin r → ℤ)
    (hu : ∀ x, u x = 1 ∨ u x = -1) (hv : ∀ y, v y = 1 ∨ v y = -1) :
    |(Matrix.of fun x y => u x * v y * K (α x) (β y)).det| = |K.det| := by
  have hmat : (Matrix.of fun x y => u x * v y * K (α x) (β y)) =
      Matrix.diagonal u * K.submatrix α β * Matrix.diagonal v := by
    ext x y
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hpu : |∏ x : Fin r, u x| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun x _ => abs_eq_one_of_pm1 (hu x)
  have hpv : |∏ y : Fin r, v y| = 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun y _ => abs_eq_one_of_pm1 (hv y)
  rw [abs_mul, abs_mul, hpu, hpv, one_mul, mul_one, abs_det_submatrix_equiv]

private lemma abs_det_resigned_plain {r : ℕ} (K : Matrix (Fin r) (Fin r) ℤ)
    (u v : Fin r → ℤ) (hu : ∀ x, u x = 1 ∨ u x = -1) (hv : ∀ y, v y = 1 ∨ v y = -1) :
    |(Matrix.of fun x y => u x * v y * K x y).det| = |K.det| :=
  abs_det_resigned_sub K (Equiv.refl _) (Equiv.refl _) u v hu hv

private lemma rowsLinIndep_resigned {k m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (ε : Fin m → ℤ) (δ : Fin n → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m) (hlin : OMA.S_arxiv_2504_05930.RowsLinIndep (A.submatrix (σ ∘ f) id)) :
    OMA.S_arxiv_2504_05930.RowsLinIndep (B.submatrix f id) := by
  rw [OMA.S_arxiv_2504_05930.RowsLinIndep, Fintype.linearIndependent_iff] at hlin ⊢
  intro c hc
  have hzero : (∑ x : Fin k, (c x * (ε (f x) : ℚ)) •
      (fun j : Fin n => (A ((σ ∘ f) x) j : ℚ))) = 0 := by
    ext j
    have hj := congrFun hc (τ.symm j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.submatrix_apply, id_eq] at hj ⊢
    have hδ_ne : (δ (τ.symm j) : ℚ) ≠ 0 := by
      rcases hδ (τ.symm j) with h | h <;> simp [h]
    have hsum : (∑ x : Fin k, c x * (B (f x) (τ.symm j) : ℚ)) =
        (δ (τ.symm j) : ℚ) * ∑ x : Fin k, c x * (ε (f x) : ℚ) * (A (σ (f x)) j : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [hB (f x) (τ.symm j), τ.apply_symm_apply]
      push_cast
      ring
    rw [hsum] at hj
    exact (mul_eq_zero.mp hj).resolve_left hδ_ne
  have hcε := hlin (fun x => c x * (ε (f x) : ℚ)) hzero
  intro x
  have hε_ne : (ε (f x) : ℚ) ≠ 0 := by
    rcases hε (f x) with h | h <;> simp [h]
  exact (mul_eq_zero.mp (hcε x)).resolve_right hε_ne

private lemma isTU_resigned {k m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (ε : Fin m → ℤ) (δ : Fin n → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m) (htu : (A.submatrix (σ ∘ f) id).IsTotallyUnimodular) :
    (B.submatrix f id).IsTotallyUnimodular := by
  intro r p q hp hq
  rw [mem_range_signType_cast_iff]
  have hA := (mem_range_signType_cast_iff _).mp
    (htu r p (τ ∘ q) hp (τ.injective.comp hq))
  have heq : ((B.submatrix f id).submatrix p q) =
      Matrix.of fun x y => ε (f (p x)) * δ (q y) * ((A.submatrix (σ ∘ f) id).submatrix p (τ ∘ q)) x y := by
    ext x y
    simp [Matrix.submatrix_apply, hB]
  rw [heq, abs_det_resigned_plain _ _ _ (fun x => hε _) (fun y => hδ _)]
  exact hA

private lemma isEquimodular_resigned {k m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (ε : Fin m → ℤ) (δ : Fin n → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hδ : ∀ j, δ j = 1 ∨ δ j = -1)
    (hB : ∀ i j, B i j = ε i * δ j * A (σ i) (τ j))
    (f : Fin k → Fin m) (heq_A : OMA.S_arxiv_2504_05930.IsEquimodular (A.submatrix (σ ∘ f) id)) :
    OMA.S_arxiv_2504_05930.IsEquimodular (B.submatrix f id) := by
  refine ⟨rowsLinIndep_resigned σ τ ε δ hε hδ hB f heq_A.1, ?_⟩
  intro g g' hg hg' hdet1 hdet2
  have habs : ∀ h : Fin k → Fin n,
      |((B.submatrix f id).submatrix id h).det| =
        |((A.submatrix (σ ∘ f) id).submatrix id (τ ∘ h)).det| := by
    intro h
    have hm : ((B.submatrix f id).submatrix id h) =
        Matrix.of fun x y => ε (f x) * δ (h y) * ((A.submatrix (σ ∘ f) id).submatrix id (τ ∘ h)) x y := by
      ext x y; simp [Matrix.submatrix_apply, hB]
    rw [hm]
    exact abs_det_resigned_plain _ _ _ (fun x => hε _) (fun y => hδ _)
  rw [habs g, habs g']
  apply heq_A.2 (τ ∘ g) (τ ∘ g') (τ.injective.comp hg) (τ.injective.comp hg')
  · intro hz; apply hdet1; exact abs_eq_zero.mp (by rw [habs g, hz, abs_zero])
  · intro hz; apply hdet2; exact abs_eq_zero.mp (by rw [habs g', hz, abs_zero])

private lemma isFullDimThickTEInterlace_of_isEquivalent {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin m) (Fin m) ℤ}
    (heq : OMA.S_arxiv_2504_05930.IsEquivalent A B) (hA : OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace A) :
    OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace B := by
  rcases heq with ⟨σ, τ, ε, δ, hε, hδ, hB⟩
  have hnm : m = n := by simpa using Fintype.card_eq.mpr ⟨σ⟩
  subst hnm
  have hsymm : ∀ i j, A i j = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by
    intro i j
    have h1 := hB (σ.symm i) (τ.symm j)
    rw [σ.apply_symm_apply, τ.apply_symm_apply] at h1
    have hε2 := mul_sq_eq_one_of_pm1 (hε (σ.symm i))
    have hδ2 := mul_sq_eq_one_of_pm1 (hδ (τ.symm j))
    calc A i j = (ε (σ.symm i) * ε (σ.symm i)) * (δ (τ.symm j) * δ (τ.symm j)) * A i j := by
          rw [hε2, hδ2]; ring
      _ = ε (σ.symm i) * δ (τ.symm j) * B (σ.symm i) (τ.symm j) := by rw [h1]; ring
  have hzos_sub : ∀ {k : ℕ} (f : Fin k → Fin m), OMA.S_arxiv_2504_05930.IsZeroOneSign (A.submatrix (σ ∘ f) id) →
      OMA.S_arxiv_2504_05930.IsZeroOneSign (B.submatrix f id) := by
    intro k f h x y
    simp only [Matrix.submatrix_apply, id_eq]
    rw [hB (f x) y]
    exact mul_zero_one_sign (mul_pm1 (hε (f x)) (hδ y)) (by simpa [Function.comp_def] using h x (τ y))
  have hte_set_sub : ∀ {k : ℕ} (f : Fin k → Fin m), OMA.S_arxiv_2504_05930.IsTESet (A.submatrix (σ ∘ f) id) →
      OMA.S_arxiv_2504_05930.IsTESet (B.submatrix f id) := by
    intro k f ⟨hzos, hlin, hte⟩
    refine ⟨hzos_sub f hzos, rowsLinIndep_resigned σ τ ε δ hε hδ hB f hlin, ?_⟩
    intro r p hp hlin_p
    have hsub_B : (B.submatrix f id).submatrix p id = B.submatrix (f ∘ p) id := rfl
    rw [hsub_B] at hlin_p ⊢
    have hlin_A : OMA.S_arxiv_2504_05930.RowsLinIndep (A.submatrix (σ ∘ (f ∘ p)) id) := by
      have := rowsLinIndep_resigned σ.symm τ.symm (fun i => ε (σ.symm i)) (fun j => δ (τ.symm j))
        (fun i => hε _) (fun j => hδ _) hsymm (σ ∘ (f ∘ p))
      apply this
      have heq_f : σ.symm ∘ (σ ∘ (f ∘ p)) = f ∘ p := by ext x; simp
      rwa [heq_f]
    have heq_Ap : OMA.S_arxiv_2504_05930.IsEquimodular (A.submatrix (σ ∘ (f ∘ p)) id) := by
      have := hte r p hp hlin_A
      simpa [Function.comp_def] using this
    exact isEquimodular_resigned σ τ ε δ hε hδ hB (f ∘ p) heq_Ap
  have htu_set_iff : ∀ {k : ℕ} (f : Fin k → Fin m),
      OMA.S_arxiv_2504_05930.IsTUSet (B.submatrix f id) ↔ OMA.S_arxiv_2504_05930.IsTUSet (A.submatrix (σ ∘ f) id) := by
    intro k f
    constructor
    · rintro ⟨_, hlinB, htuB⟩
      have hfA : f = σ.symm ∘ (σ ∘ f) := by ext x; simp
      refine ⟨fun x y => by
        simpa [Matrix.submatrix_apply] using hA.1.1.1 (σ (f x)) y, ?_, ?_⟩
      · have := rowsLinIndep_resigned σ.symm τ.symm (fun i => ε (σ.symm i)) (fun j => δ (τ.symm j))
          (fun i => hε _) (fun j => hδ _) hsymm (σ ∘ f)
        apply this; rwa [← hfA]
      · have := isTU_resigned σ.symm τ.symm (fun i => ε (σ.symm i)) (fun j => δ (τ.symm j))
          (fun i => hε _) (fun j => hδ _) hsymm (σ ∘ f)
        apply this; rwa [← hfA]
    · rintro ⟨hzosA, hlinA, htuA⟩
      exact ⟨hzos_sub f hzosA, rowsLinIndep_resigned σ τ ε δ hε hδ hB f hlinA,
        isTU_resigned σ τ ε δ hε hδ hB f htuA⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have hA_perm : OMA.S_arxiv_2504_05930.IsTESet (A.submatrix (σ ∘ id) id) := by
      refine ⟨fun i j => hA.1.1.1 (σ i) j, hA.1.1.2.1.comp _ σ.injective, ?_⟩
      intro k f hf hlin
      exact hA.1.1.2.2 k (σ ∘ f) (σ.injective.comp hf) hlin
    exact hte_set_sub id hA_perm
  · intro htuB
    apply hA.1.2.1
    have htuAσ := (htu_set_iff id).mp htuB
    refine ⟨hA.1.1.1, hA.1.1.2.1, ?_⟩
    intro k f g hf hg
    have := htuAσ.2.2 k (σ.symm ∘ f) g (σ.symm.injective.comp hf) hg
    have hsub_eq : (A.submatrix (σ ∘ id) id).submatrix (σ.symm ∘ f) g = A.submatrix f g := by
      ext x y; simp
    rwa [hsub_eq] at this
  · intro i j hij
    have hσij : σ i ≠ σ j := fun h => hij (σ.injective h)
    have hlaceA := hA.1.2.2 (σ i) (σ j) hσij
    have hcomp_ij : σ ∘ ![i, j] = ![σ i, σ j] := by
      ext x; fin_cases x <;> rfl
    rw [← hcomp_ij] at hlaceA
    refine ⟨hte_set_sub ![i, j] hlaceA.1, ?_, ?_⟩
    · intro htu; exact hlaceA.2.1 ((htu_set_iff ![i, j]).mp htu)
    · intro k p hp hk0 hk2
      have hsub_p : (B.submatrix ![i, j] id).submatrix p id = B.submatrix (![i, j] ∘ p) id := rfl
      rw [hsub_p, htu_set_iff]
      have hA_p := hlaceA.2.2 k p hp hk0 hk2
      simpa [Function.comp_def] using hA_p
  · have hBM : B = Matrix.of fun i j => ε i * δ j * A (σ i) (τ j) := by
      ext i j; exact hB i j
    rw [hBM, abs_det_resigned_sub A σ τ ε δ hε hδ]
    exact hA.2

-- Part 4: Canonical `(0, 1)`-bordered core and universal `±1` minor bounds (`1×1`, `2×2`, `3×3`)
private def borderedCore {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of fun i j : Fin (m + 1) =>
    Fin.cases 1 (fun i' => Fin.cases 1 (fun j' => 1 - 2 * B i' j') j) i

private lemma det_borderedCore {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) :
    (borderedCore B).det = (-2 : ℤ) ^ m * B.det := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i j : Fin (m + 1) =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j)
        (fun i' => Fin.cases (-1) (fun j' => if i' = j' then 1 else 0) j) i
  have hL_det : L.det = 1 := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single 0]
    · have hsub : L.submatrix Fin.succ Fin.succ = 1 := by
        ext i' j'
        simp [L, Matrix.one_apply]
      simp only [Fin.succAbove_zero, hsub, Matrix.det_one]
      simp [L]
    · intro j _ hj0
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      simp [L]
    · simp
  have hLB_det : (L * borderedCore B).det = (-2 : ℤ) ^ m * B.det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single 0]
    · have h00 : (L * borderedCore B) 0 0 = 1 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_succ]
        simp [L, borderedCore]
      have hsub : (L * borderedCore B).submatrix (0 : Fin (m + 1)).succAbove Fin.succ =
          (-2 : ℤ) • B := by
        ext i' j'
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply,
          Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul]
        have hsum_rest : (∑ x : Fin m, L i'.succ x.succ * borderedCore B x.succ j'.succ) =
            borderedCore B i'.succ j'.succ := by
          rw [Finset.sum_eq_single i']
          · simp [L]
          · intro x _ hxi
            have hne : i' ≠ x := Ne.symm hxi
            simp [L, hne]
          · simp
        rw [hsum_rest]
        simp only [L, borderedCore, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
        ring
      rw [h00, hsub, Matrix.det_smul, Fintype.card_fin]
      simp
    · intro i _ hi0
      obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi0
      have hi0_val : (L * borderedCore B) i'.succ 0 = 0 := by
        simp only [Matrix.mul_apply, Fin.sum_univ_succ]
        have hsum_rest : (∑ x : Fin m, L i'.succ x.succ * borderedCore B x.succ 0) = 1 := by
          rw [Finset.sum_eq_single i']
          · simp [L, borderedCore]
          · intro x _ hxi
            have hne : i' ≠ x := Ne.symm hxi
            simp [L, hne]
          · simp
        rw [hsum_rest]
        simp [L, borderedCore]
      rw [hi0_val, mul_zero, zero_mul]
    · simp
  rw [Matrix.det_mul, hL_det, one_mul] at hLB_det
  exact hLB_det

private lemma exists_borderedCore_of_pm1 {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1) :
    ∃ B : Matrix (Fin m) (Fin m) ℤ,
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧
      OMA.S_arxiv_2504_05930.IsEquivalent A (borderedCore B) ∧
      |A.det| = 2 ^ m * |B.det| := by
  let ε : Fin (m + 1) → ℤ := fun i => A i 0 * A 0 0
  let δ : Fin (m + 1) → ℤ := fun j => A 0 j
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => mul_pm1 (hpm i 0) (hpm 0 0)
  have hδ : ∀ j, δ j = 1 ∨ δ j = -1 := fun j => hpm 0 j
  let B : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i' j' => if ε i'.succ * δ j'.succ * A i'.succ j'.succ = 1 then 0 else 1
  have hB01 : ∀ i' j', B i' j' = 0 ∨ B i' j' = 1 := by
    intro i' j'; dsimp [B]; split_ifs <;> simp
  have hcore_eq : ∀ i j, borderedCore B i j = ε i * δ j * A i j := by
    intro i j
    cases i using Fin.cases with
    | zero =>
      dsimp [borderedCore, ε, δ]
      have h00 := mul_sq_eq_one_of_pm1 (hpm 0 0)
      have h0j := mul_sq_eq_one_of_pm1 (hpm 0 j)
      calc (1 : ℤ) = (A 0 0 * A 0 0) * (A 0 j * A 0 j) := by rw [h00, h0j]; ring
        _ = A 0 0 * A 0 0 * A 0 j * A 0 j := by ring
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        dsimp [borderedCore, ε, δ]
        have hi0 := mul_sq_eq_one_of_pm1 (hpm i'.succ 0)
        have h00 := mul_sq_eq_one_of_pm1 (hpm 0 0)
        calc (1 : ℤ) = (A i'.succ 0 * A i'.succ 0) * (A 0 0 * A 0 0) := by rw [hi0, h00]; ring
          _ = A i'.succ 0 * A 0 0 * A 0 0 * A i'.succ 0 := by ring
      | succ j' =>
        simp only [borderedCore, Matrix.of_apply, Fin.cases_succ]
        have hs : ε i'.succ * δ j'.succ * A i'.succ j'.succ = 1 ∨
            ε i'.succ * δ j'.succ * A i'.succ j'.succ = -1 :=
          mul_pm1 (mul_pm1 (hε i'.succ) (hδ j'.succ)) (hpm i'.succ j'.succ)
        dsimp [B]
        rcases hs with h1 | hm1
        · rw [h1, if_pos rfl]; norm_num
        · rw [hm1, if_neg (by omega)]; norm_num
  have heq : OMA.S_arxiv_2504_05930.IsEquivalent A (borderedCore B) :=
    ⟨Equiv.refl _, Equiv.refl _, ε, δ, hε, hδ, hcore_eq⟩
  have hdet_eq : |(borderedCore B).det| = |A.det| := by
    have hbm : borderedCore B = Matrix.of fun i j => ε i * δ j * A i j := by
      ext i j; exact hcore_eq i j
    rw [hbm]
    exact abs_det_resigned_plain A ε δ hε hδ
  refine ⟨B, hB01, heq, ?_⟩
  rw [← hdet_eq, det_borderedCore, abs_mul, abs_pow]
  norm_num

private lemma abs_det_binary_fin_two (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) : |B.det| ≤ 1 := by
  rw [Matrix.det_fin_two]
  rcases hB 0 0 with h00 | h00 <;> rcases hB 0 1 with h01 | h01 <;>
    rcases hB 1 0 with h10 | h10 <;> rcases hB 1 1 with h11 | h11 <;>
    rw [h00, h01, h10, h11] <;> decide

private lemma abs_det_pm1_fin_one (K : Matrix (Fin 1) (Fin 1) ℤ)
    (hK : ∀ i j, K i j = 1 ∨ K i j = -1) : |K.det| = 1 := by
  rw [Matrix.det_fin_one]
  exact abs_eq_one_of_pm1 (hK 0 0)

private lemma abs_det_pm1_fin_two (K : Matrix (Fin 2) (Fin 2) ℤ)
    (hK : ∀ i j, K i j = 1 ∨ K i j = -1) : |K.det| = 0 ∨ |K.det| = 2 := by
  obtain ⟨B, hB01, _, hdet⟩ := exists_borderedCore_of_pm1 K hK
  rw [Matrix.det_fin_one] at hdet
  rcases hB01 0 0 with h0 | h1
  · left; rw [hdet, h0]; norm_num
  · right; rw [hdet, h1]; norm_num

private lemma abs_det_pm1_fin_three (K : Matrix (Fin 3) (Fin 3) ℤ)
    (hK : ∀ i j, K i j = 1 ∨ K i j = -1) : |K.det| = 0 ∨ |K.det| = 4 := by
  obtain ⟨B, hB01, _, hdet⟩ := exists_borderedCore_of_pm1 K hK
  have hb := abs_det_binary_fin_two B hB01
  have hb0 : 0 ≤ |B.det| := abs_nonneg _
  have hcases : |B.det| = 0 ∨ |B.det| = 1 := by omega
  rcases hcases with h0 | h1
  · left; rw [hdet, h0]; norm_num
  · right; rw [hdet, h1]; norm_num

-- Part 5: `ℓ = 4` (`3×3` binary core `|B.det| = 2` uniqueness up to `OMA.S_arxiv_2504_05930.M₄`)
private def B₀ : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 1, 0;
     1, 0, 1;
     0, 1, 1]

private lemma borderedCore_B₀_eq_M₄ : borderedCore B₀ = OMA.S_arxiv_2504_05930.M₄ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma row_abs_det_le_sum_fin_three (M : Matrix (Fin 3) (Fin 3) ℤ)
    (hM : ∀ x y, M x y = 0 ∨ M x y = 1) (i : Fin 3) :
    |M.det| ≤ M i 0 + M i 1 + M i 2 := by
  have h01 : ∀ x y : Fin 3, 0 ≤ M x y ∧ M x y ≤ 1 := by
    intro x y; rcases hM x y with h | h <;> omega
  have h00 := h01 0 0; have h01' := h01 0 1; have h02 := h01 0 2
  have h10 := h01 1 0; have h11 := h01 1 1; have h12 := h01 1 2
  have h20 := h01 2 0; have h21 := h01 2 1; have h22 := h01 2 2
  rw [Matrix.det_fin_three]
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl | rfl
  · have c0 : -1 ≤ M 1 1 * M 2 2 - M 1 2 * M 2 1 ∧ M 1 1 * M 2 2 - M 1 2 * M 2 1 ≤ 1 := by
      constructor <;> nlinarith
    have c1 : -1 ≤ M 1 0 * M 2 2 - M 1 2 * M 2 0 ∧ M 1 0 * M 2 2 - M 1 2 * M 2 0 ≤ 1 := by
      constructor <;> nlinarith
    have c2 : -1 ≤ M 1 0 * M 2 1 - M 1 1 * M 2 0 ∧ M 1 0 * M 2 1 - M 1 1 * M 2 0 ≤ 1 := by
      constructor <;> nlinarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · have c0 : -1 ≤ M 0 1 * M 2 2 - M 0 2 * M 2 1 ∧ M 0 1 * M 2 2 - M 0 2 * M 2 1 ≤ 1 := by
      constructor <;> nlinarith
    have c1 : -1 ≤ M 0 0 * M 2 2 - M 0 2 * M 2 0 ∧ M 0 0 * M 2 2 - M 0 2 * M 2 0 ≤ 1 := by
      constructor <;> nlinarith
    have c2 : -1 ≤ M 0 0 * M 2 1 - M 0 1 * M 2 0 ∧ M 0 0 * M 2 1 - M 0 1 * M 2 0 ≤ 1 := by
      constructor <;> nlinarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · have c0 : -1 ≤ M 0 1 * M 1 2 - M 0 2 * M 1 1 ∧ M 0 1 * M 1 2 - M 0 2 * M 1 1 ≤ 1 := by
      constructor <;> nlinarith
    have c1 : -1 ≤ M 0 0 * M 1 2 - M 0 2 * M 1 0 ∧ M 0 0 * M 1 2 - M 0 2 * M 1 0 ≤ 1 := by
      constructor <;> nlinarith
    have c2 : -1 ≤ M 0 0 * M 1 1 - M 0 1 * M 1 0 ∧ M 0 0 * M 1 1 - M 0 1 * M 1 0 ≤ 1 := by
      constructor <;> nlinarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma binary_fin_three_det_two_equiv_M₄ (B : Matrix (Fin 3) (Fin 3) ℤ)
    (hB : ∀ i j, B i j = 0 ∨ B i j = 1) (hdet : |B.det| = 2) :
    OMA.S_arxiv_2504_05930.IsEquivalent OMA.S_arxiv_2504_05930.M₄ (borderedCore B) := by
  -- Step 1: Every row sum of `B` is at least 2.
  have hrow_ge2 : ∀ i : Fin 3, 2 ≤ B i 0 + B i 1 + B i 2 := by
    intro i
    have hle := row_abs_det_le_sum_fin_three B hB i
    omega
  -- Step 2: No row of `B` can be `(1, 1, 1)`.
  have hrow_ne3 : ∀ i : Fin 3, B i 0 + B i 1 + B i 2 ≠ 3 := by
    intro i hsum3
    let i' : Fin 3 := i + 1
    have hii' : i ≠ i' := by fin_cases i <;> decide
    have hi'_ge2 := hrow_ge2 i'
    have h1_0 : B i 0 = 1 := by rcases hB i 0 with h | h <;> rcases hB i 1 with h' | h' <;> rcases hB i 2 with h'' | h'' <;> omega
    have h1_1 : B i 1 = 1 := by rcases hB i 0 with h | h <;> rcases hB i 1 with h' | h' <;> rcases hB i 2 with h'' | h'' <;> omega
    have h1_2 : B i 2 = 1 := by rcases hB i 0 with h | h <;> rcases hB i 1 with h' | h' <;> rcases hB i 2 with h'' | h'' <;> omega
    have h1_all : ∀ j : Fin 3, B i j = 1 := by
      intro j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj with rfl | rfl | rfl
      · exact h1_0
      · exact h1_1
      · exact h1_2
    let B' : Matrix (Fin 3) (Fin 3) ℤ := B.updateRow i (fun j => B i j - B i' j)
    have hdet_B' : B'.det = B.det := by
      have hupd : (fun j => B i j - B i' j) = B i + (-1 : ℤ) • B i' := by
        ext j; simp [sub_eq_add_neg]
      have hdup : (B.updateRow i (B i')).det = 0 := by
        apply Matrix.det_zero_of_row_eq hii'
        rw [Matrix.updateRow_self, Matrix.updateRow_ne hii'.symm]
      dsimp [B']
      rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self,
        Matrix.det_updateRow_smul, hdup]
      ring
    have hB'01 : ∀ x y : Fin 3, B' x y = 0 ∨ B' x y = 1 := by
      intro x y
      by_cases hxi : x = i
      · subst hxi
        simp only [B', Matrix.updateRow_self, h1_all y]
        rcases hB i' y with h | h <;> simp [h]
      · simp only [B', Matrix.updateRow_ne hxi]
        exact hB x y
    have hle := row_abs_det_le_sum_fin_three B' hB'01 i
    have hsum_B' : B' i 0 + B' i 1 + B' i 2 ≤ 1 := by
      simp only [B', Matrix.updateRow_self, h1_0, h1_1, h1_2]
      omega
    rw [hdet_B', hdet] at hle
    omega
  -- Step 3: Every row `B i` has sum 2, hence equals `B₀ (p i)` for some `p i : Fin 3`.
  have hex_row : ∀ i : Fin 3, ∃ r : Fin 3, ∀ j : Fin 3, B i j = B₀ r j := by
    intro i
    have hge := hrow_ge2 i
    have hne := hrow_ne3 i
    rcases hB i 0 with h0 | h0 <;> rcases hB i 1 with h1 | h1 <;> rcases hB i 2 with h2 | h2
    · omega
    · omega
    · omega
    · refine ⟨2, fun j => ?_⟩; fin_cases j <;> simp [B₀, h0, h1, h2]
    · omega
    · refine ⟨1, fun j => ?_⟩; fin_cases j <;> simp [B₀, h0, h1, h2]
    · refine ⟨0, fun j => ?_⟩; fin_cases j <;> simp [B₀, h0, h1, h2]
    · omega
  choose p hp using hex_row
  have hp_inj : Function.Injective p := by
    intro i₁ i₂ heq
    by_contra hne
    have hzero : B.det = 0 := Matrix.det_zero_of_row_eq hne (by ext j; rw [hp i₁ j, hp i₂ j, heq])
    rw [hzero, abs_zero] at hdet
    omega
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp_inj)
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := Fin.cases 0 (fun i' => (σ₀ i').succ)
      invFun := Fin.cases 0 (fun i' => (σ₀.symm i').succ)
      left_inv := fun i => by cases i using Fin.cases <;> simp
      right_inv := fun i => by cases i using Fin.cases <;> simp }
  rw [← borderedCore_B₀_eq_M₄]
  refine ⟨σ, Equiv.refl _, fun _ => 1, fun _ => 1,
    fun _ => Or.inl rfl, fun _ => Or.inl rfl, fun i j => ?_⟩
  cases i using Fin.cases with
  | zero => simp [borderedCore, σ]
  | succ i' =>
    cases j using Fin.cases with
    | zero => simp [borderedCore, σ]
    | succ j' =>
      simp only [borderedCore, Matrix.of_apply, Fin.cases_succ, Equiv.refl_apply, one_mul, σ,
        Equiv.coe_fn_mk]
      rw [show σ₀ i' = p i' from rfl, hp i' j']

-- Part 6: Proving `OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace OMA.S_arxiv_2504_05930.M₄` and `OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace OMA.S_arxiv_2504_05930.M₆`
private lemma rowsLinIndep_of_submatrix_det_ne_zero {k n : ℕ} {M : Matrix (Fin k) (Fin n) ℤ}
    (g : Fin k → Fin n) (hdet : (M.submatrix id g).det ≠ 0) : OMA.S_arxiv_2504_05930.RowsLinIndep M := by
  rw [OMA.S_arxiv_2504_05930.RowsLinIndep, Fintype.linearIndependent_iff]
  intro c hc
  let K : Matrix (Fin k) (Fin k) ℚ := (M.submatrix id g).map (Int.castRingHom ℚ)
  have hK_det : K.det ≠ 0 := by
    intro hz
    apply hdet
    have hmap := RingHom.map_det (Int.castRingHom ℚ) (M.submatrix id g)
    change (((M.submatrix id g).det : ℚ)) = K.det at hmap
    rw [hz] at hmap
    exact Int.cast_eq_zero.mp hmap
  have hvec : c ᵥ* K = 0 := by
    ext r
    have hr := congrFun hc (g r)
    simpa [Matrix.vecMul, dotProduct, K] using hr
  have hadj : (c ᵥ* K) ᵥ* K.adjugate = 0 := by rw [hvec, Matrix.zero_vecMul]
  rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hadj
  intro i
  have hi := congrFun hadj i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (mul_eq_zero.mp hi).resolve_left hK_det

private lemma isTUSet_one_row_pm1 {n : ℕ} (hn : 0 < n) (R : Matrix (Fin 1) (Fin n) ℤ)
    (hpm : ∀ i j, R i j = 1 ∨ R i j = -1) : OMA.S_arxiv_2504_05930.IsTUSet R := by
  refine ⟨fun i j => Or.inr (hpm i j), ?_, ?_⟩
  · apply rowsLinIndep_of_submatrix_det_ne_zero (fun _ => ⟨0, hn⟩)
    rw [Matrix.det_fin_one]
    rcases hpm 0 ⟨0, hn⟩ with h | h <;> simp [h]
  · intro k f g hf _
    rw [mem_range_signType_cast_iff]
    have hk : k ≤ 1 := by simpa using Fintype.card_le_of_injective f hf
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [Matrix.det_fin_one]
      have := abs_eq_one_of_pm1 (hpm (f 0) (g 0))
      simp only [Matrix.submatrix_apply]
      omega

private lemma isTEInterlace_of_pm1_col0_ones_and_te {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hpm : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hcol0 : ∀ i, A i ⟨0, by omega⟩ = 1)
    (hrows_ne : ∀ i j, i ≠ j → ∃ c : Fin n, A i c ≠ A j c)
    (hdet_gt : 1 < |A.det|)
    (hte : OMA.S_arxiv_2504_05930.IsTotallyEquimodular A) :
    OMA.S_arxiv_2504_05930.IsTEInterlace A := by
  have hzos : OMA.S_arxiv_2504_05930.IsZeroOneSign A := fun i j => Or.inr (hpm i j)
  have hlin : OMA.S_arxiv_2504_05930.RowsLinIndep A := rowsLinIndep_of_submatrix_det_ne_zero id (by
    intro hz; simp only [Matrix.submatrix_id_id] at hz; rw [hz, abs_zero] at hdet_gt; omega)
  have hteset : OMA.S_arxiv_2504_05930.IsTESet A := ⟨hzos, hlin, hte⟩
  refine ⟨hteset, ?_, ?_⟩
  · intro ⟨_, _, htu⟩
    have := (mem_range_signType_cast_iff _).mp (htu n id id Function.injective_id Function.injective_id)
    rw [Matrix.submatrix_id_id] at this
    omega
  · intro i j hij
    obtain ⟨c, hc_ne⟩ := hrows_ne i j hij
    let j0 : Fin n := ⟨0, by omega⟩
    have hj0_one : ∀ r : Fin n, A r j0 = 1 := hcol0
    have hdet2 : |((A.submatrix ![i, j] id).submatrix id ![j0, c]).det| = 2 := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hj0_one i, hj0_one j]
      rcases hpm i c with hic | hic <;> rcases hpm j c with hjc | hjc
      · exact (hc_ne (hic.trans hjc.symm)).elim
      · rw [hic, hjc]; norm_num
      · rw [hic, hjc]; norm_num
      · exact (hc_ne (hic.trans hjc.symm)).elim
    have hlin_ij : OMA.S_arxiv_2504_05930.RowsLinIndep (A.submatrix ![i, j] id) :=
      rowsLinIndep_of_submatrix_det_ne_zero ![j0, c] (by intro hz; rw [hz, abs_zero] at hdet2; omega)
    have hteset_ij : OMA.S_arxiv_2504_05930.IsTESet (A.submatrix ![i, j] id) := by
      refine ⟨fun x y => hzos (![i, j] x) y, hlin_ij, ?_⟩
      intro k f hf hlin_f
      have hsub : (A.submatrix ![i, j] id).submatrix f id = A.submatrix (![i, j] ∘ f) id := rfl
      rw [hsub] at hlin_f ⊢
      have hinj_ij : Function.Injective ![i, j] := by
        intro x y hxy
        fin_cases x <;> fin_cases y
        · rfl
        · exact (hij hxy).elim
        · exact (hij hxy.symm).elim
        · rfl
      exact hte k (![i, j] ∘ f) (hinj_ij.comp hf) hlin_f
    refine ⟨hteset_ij, ?_, ?_⟩
    · intro ⟨_, _, htu_ij⟩
      have hinj_c : Function.Injective ![j0, c] := by
        intro x y hxy
        have hj0c : j0 ≠ c := by
          intro heq; subst heq; exact hc_ne ((hcol0 i).trans (hcol0 j).symm)
        fin_cases x <;> fin_cases y
        · rfl
        · exact (hj0c hxy).elim
        · exact (hj0c hxy.symm).elim
        · rfl
      have hle1 := (mem_range_signType_cast_iff _).mp
        (htu_ij 2 id ![j0, c] Function.injective_id hinj_c)
      omega
    · intro k f hf hk0 hk2
      have hk1 : k = 1 := by omega
      subst hk1
      exact isTUSet_one_row_pm1 (by omega) _ (fun x y => hpm (![i, j] (f x)) y)

private lemma extend_inj_to_sum_equiv {k n : ℕ} (hkn : k ≤ n) (f : Fin k → Fin n)
    (hf : f.Injective) :
    ∃ σ : Fin k ⊕ Fin (n - k) ≃ Fin n, ∀ x : Fin k, σ (Sum.inl x) = f x := by
  classical
  let S : Finset (Fin n) := Finset.univ.image f
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  have hSc_card : Fintype.card ↥(Sᶜ : Finset (Fin n)) = Fintype.card (Fin (n - k)) := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hS_card]
  let e_compl : Fin (n - k) ≃ ↥(Sᶜ : Finset (Fin n)) := (Fintype.equivOfCardEq hSc_card).symm
  let φ : Fin k ⊕ Fin (n - k) → Fin n := Sum.elim f (fun y => (e_compl y).1)
  have hφ_inj : Function.Injective φ := by
    rintro (x₁ | y₁) (x₂ | y₂) heq
    · exact congrArg Sum.inl (hf heq)
    · exfalso
      have hmem1 : f x₁ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ x₁)
      have hmem2 : (e_compl y₂).1 ∉ S := Finset.mem_compl.mp (e_compl y₂).2
      dsimp [φ] at heq
      exact hmem2 (heq ▸ hmem1)
    · exfalso
      have hmem1 : f x₂ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ x₂)
      have hmem2 : (e_compl y₁).1 ∉ S := Finset.mem_compl.mp (e_compl y₁).2
      dsimp [φ] at heq
      exact hmem2 (heq.symm ▸ hmem1)
    · exact congrArg Sum.inr (e_compl.injective (Subtype.ext heq))
  have hcard_eq : Fintype.card (Fin k ⊕ Fin (n - k)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  let e_fin : Fin n ≃ Fin k ⊕ Fin (n - k) := Fintype.equivOfCardEq hcard_eq.symm
  have hbij : Function.Bijective (φ ∘ e_fin) :=
    Finite.injective_iff_bijective.mp (hφ_inj.comp e_fin.injective)
  let ψ : Fin n ≃ Fin n := Equiv.ofBijective (φ ∘ e_fin) hbij
  refine ⟨e_fin.symm.trans ψ, fun x => ?_⟩
  simp [ψ, φ]

private lemma isFullDimThickTEInterlace_M₄ : OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace OMA.S_arxiv_2504_05930.M₄ := by
  have hpm : ∀ i j, OMA.S_arxiv_2504_05930.M₄ i j = 1 ∨ OMA.S_arxiv_2504_05930.M₄ i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hdet : OMA.S_arxiv_2504_05930.M₄.det = 16 := by
    rw [← borderedCore_B₀_eq_M₄, det_borderedCore]
    have hB0 : B₀.det = -2 := by decide
    rw [hB0]; norm_num
  have hte : OMA.S_arxiv_2504_05930.IsTotallyEquimodular OMA.S_arxiv_2504_05930.M₄ := by
    intro k f hf hlin
    refine ⟨hlin, ?_⟩
    intro g g' hg hg' hdet1 hdet2
    simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] at hdet1 hdet2 ⊢
    have hk4 : k ≤ 4 := by simpa using Fintype.card_le_of_injective f hf
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [abs_det_pm1_fin_one (OMA.S_arxiv_2504_05930.M₄.submatrix f g) (fun x y => hpm _ _),
          abs_det_pm1_fin_one (OMA.S_arxiv_2504_05930.M₄.submatrix f g') (fun x y => hpm _ _)]
    · have h1 := (abs_det_pm1_fin_two (OMA.S_arxiv_2504_05930.M₄.submatrix f g) (fun x y => hpm _ _)).resolve_left
        (abs_ne_zero.mpr hdet1)
      have h2 := (abs_det_pm1_fin_two (OMA.S_arxiv_2504_05930.M₄.submatrix f g') (fun x y => hpm _ _)).resolve_left
        (abs_ne_zero.mpr hdet2)
      exact h1.trans h2.symm
    · have h1 := (abs_det_pm1_fin_three (OMA.S_arxiv_2504_05930.M₄.submatrix f g) (fun x y => hpm _ _)).resolve_left
        (abs_ne_zero.mpr hdet1)
      have h2 := (abs_det_pm1_fin_three (OMA.S_arxiv_2504_05930.M₄.submatrix f g') (fun x y => hpm _ _)).resolve_left
        (abs_ne_zero.mpr hdet2)
      exact h1.trans h2.symm
    · let ef : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      let eg : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
      let eg' : Equiv.Perm (Fin 4) := Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg')
      change |(OMA.S_arxiv_2504_05930.M₄.submatrix ef eg).det| = |(OMA.S_arxiv_2504_05930.M₄.submatrix ef eg').det|
      rw [abs_det_submatrix_equiv, abs_det_submatrix_equiv]
  have hcol0 : ∀ i, OMA.S_arxiv_2504_05930.M₄ i 0 = 1 := by intro i; fin_cases i <;> decide
  have hrows : ∀ i j, i ≠ j → ∃ c : Fin 4, OMA.S_arxiv_2504_05930.M₄ i c ≠ OMA.S_arxiv_2504_05930.M₄ j c := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> decide
  refine ⟨isTEInterlace_of_pm1_col0_ones_and_te (by decide) OMA.S_arxiv_2504_05930.M₄ hpm hcol0 hrows
    (by rw [hdet]; norm_num) hte, ?_⟩
  rw [hdet]; norm_num

private def N₆ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![ 1, -1, -1, -1, -1, -1;
     -1, -1,  1, -1,  1,  1;
     -1,  1, -1,  1,  1, -1;
     -1, -1,  1,  1, -1,  1;
     -1,  1,  1, -1,  1, -1;
     -1,  1, -1,  1, -1,  1]

private def B₅ : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 1, 1;
     0, 0, 1, 1, 0;
     0, 1, 1, 0, 0;
     1, 1, 0, 0, 0;
     1, 0, 0, 0, 1]

private lemma borderedCore_B₅_eq_M₆ : borderedCore B₅ = OMA.S_arxiv_2504_05930.M₆ := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma M₆_mul_N₆ : OMA.S_arxiv_2504_05930.M₆ * N₆ = (-4 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma det_M₆ : OMA.S_arxiv_2504_05930.M₆.det = -64 := by
  rw [← borderedCore_B₅_eq_M₆, det_borderedCore]
  -- `B₅` has row 0 = `[0, 0, 0, 1, 1]`: cofactor expand along row 0!
  have hB₅ : B₅.det = 2 := by
    rw [Matrix.det_succ_row_zero]
    have h0 : B₅ 0 0 = 0 := rfl
    have h1 : B₅ 0 1 = 0 := rfl
    have h2 : B₅ 0 2 = 0 := rfl
    rw [Fin.sum_univ_five, h0, h1, h2]
    simp only [mul_zero, zero_mul, zero_add]
    have hsub3 : (B₅.submatrix Fin.succ (3 : Fin 5).succAbove).det = -1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; decide
    have hsub4 : (B₅.submatrix Fin.succ (4 : Fin 5).succAbove).det = 1 := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; decide
    rw [hsub3, hsub4]
    decide
  rw [hB₅]; norm_num

-- Jacobi complementary minor identity for `OMA.S_arxiv_2504_05930.M₆ * N₆ = -4 • 1`!
private lemma jacobi_minor_M₆ {k : ℕ} (hk : k ≤ 6) (f g : Fin k → Fin 6)
    (hf : f.Injective) (hg : g.Injective) :
    ∃ V : Matrix (Fin (6 - k)) (Fin (6 - k)) ℤ,
      (∀ x y, V x y = 1 ∨ V x y = -1) ∧
      64 * |V.det| = 4 ^ (6 - k) * |(OMA.S_arxiv_2504_05930.M₆.submatrix f g).det| := by
  have hpmN : ∀ i j, N₆ i j = 1 ∨ N₆ i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  obtain ⟨σ, hσ⟩ := extend_inj_to_sum_equiv hk f hf
  obtain ⟨τ, hτ⟩ := extend_inj_to_sum_equiv hk g hg
  let M' := OMA.S_arxiv_2504_05930.M₆.submatrix σ τ
  let N' := N₆.submatrix τ σ
  have hMN : M' * N' = (-4 : ℤ) • (1 : Matrix (Fin k ⊕ Fin (6 - k)) (Fin k ⊕ Fin (6 - k)) ℤ) := by
    dsimp [M', N']
    rw [Matrix.submatrix_mul_equiv, M₆_mul_N₆]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      σ.injective.eq_iff]
  let P : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun x y => M' (Sum.inl x) (Sum.inl y)
  let Q : Matrix (Fin k) (Fin (6 - k)) ℤ := Matrix.of fun x y => M' (Sum.inl x) (Sum.inr y)
  let R : Matrix (Fin (6 - k)) (Fin k) ℤ := Matrix.of fun x y => M' (Sum.inr x) (Sum.inl y)
  let S : Matrix (Fin (6 - k)) (Fin (6 - k)) ℤ := Matrix.of fun x y => M' (Sum.inr x) (Sum.inr y)
  let U : Matrix (Fin k) (Fin (6 - k)) ℤ := Matrix.of fun x y => N' (Sum.inl x) (Sum.inr y)
  let V : Matrix (Fin (6 - k)) (Fin (6 - k)) ℤ := Matrix.of fun x y => N' (Sum.inr x) (Sum.inr y)
  have hP_eq : P = OMA.S_arxiv_2504_05930.M₆.submatrix f g := by
    ext x y; simp [P, M', hσ x, hτ y]
  have hM'_blocks : M' = Matrix.fromBlocks P Q R S := by
    ext (x | x) (y | y) <;> rfl
  let W := Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℤ) U 0 V
  have hMW : M' * W = Matrix.fromBlocks P 0 R ((-4 : ℤ) • (1 : Matrix (Fin (6 - k)) (Fin (6 - k)) ℤ)) := by
    rw [hM'_blocks]
    dsimp [W]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    congr 1
    · ext x y
      have hxy := congrFun (congrFun hMN (Sum.inl x)) (Sum.inr y)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
        reduceCtorEq, ↓reduceIte, smul_zero] at hxy
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, P, Q, U, V, Matrix.of_apply]
      exact hxy
    · ext x y
      have hxy := congrFun (congrFun hMN (Sum.inr x)) (Sum.inr y)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply,
        Sum.inr.injEq] at hxy
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
        R, S, U, V, Matrix.of_apply]
      exact hxy
  have hdet_eq := congrArg Matrix.det hMW
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet_eq
  have hM'_abs : |M'.det| = 64 := by
    let e_fin : Fin 6 ≃ Fin k ⊕ Fin (6 - k) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have hsub : (M'.submatrix e_fin e_fin).det = M'.det :=
      Matrix.det_reindex_self e_fin.symm M'
    have hM6_sub : M'.submatrix e_fin e_fin = OMA.S_arxiv_2504_05930.M₆.submatrix (e_fin.trans σ) (e_fin.trans τ) := rfl
    rw [← hsub, hM6_sub, abs_det_submatrix_equiv, det_M₆]
    norm_num
  refine ⟨V, fun x y => hpmN _ _, ?_⟩
  have habs := congrArg abs hdet_eq
  rw [abs_mul, abs_mul, hM'_abs, abs_pow, show |(-4 : ℤ)| = 4 by norm_num, hP_eq, mul_comm |(OMA.S_arxiv_2504_05930.M₆.submatrix f g).det|] at habs
  exact habs

private lemma isFullDimThickTEInterlace_M₆ : OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace OMA.S_arxiv_2504_05930.M₆ := by
  have hpm : ∀ i j, OMA.S_arxiv_2504_05930.M₆ i j = 1 ∨ OMA.S_arxiv_2504_05930.M₆ i j = -1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hte : OMA.S_arxiv_2504_05930.IsTotallyEquimodular OMA.S_arxiv_2504_05930.M₆ := by
    intro k f hf hlin
    refine ⟨hlin, ?_⟩
    intro g g' hg hg' hdet1 hdet2
    simp only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] at hdet1 hdet2 ⊢
    have hk6 : k ≤ 6 := by simpa using Fintype.card_le_of_injective f hf
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [abs_det_pm1_fin_one (OMA.S_arxiv_2504_05930.M₆.submatrix f g) (fun x y => hpm _ _),
          abs_det_pm1_fin_one (OMA.S_arxiv_2504_05930.M₆.submatrix f g') (fun x y => hpm _ _)]
    · have h1 := (abs_det_pm1_fin_two (OMA.S_arxiv_2504_05930.M₆.submatrix f g) (fun x y => hpm _ _)).resolve_left
        (abs_ne_zero.mpr hdet1)
      have h2 := (abs_det_pm1_fin_two (OMA.S_arxiv_2504_05930.M₆.submatrix f g') (fun x y => hpm _ _)).resolve_left
        (abs_ne_zero.mpr hdet2)
      exact h1.trans h2.symm
    · have h1 := (abs_det_pm1_fin_three (OMA.S_arxiv_2504_05930.M₆.submatrix f g) (fun x y => hpm _ _)).resolve_left
        (abs_ne_zero.mpr hdet1)
      have h2 := (abs_det_pm1_fin_three (OMA.S_arxiv_2504_05930.M₆.submatrix f g') (fun x y => hpm _ _)).resolve_left
        (abs_ne_zero.mpr hdet2)
      exact h1.trans h2.symm
    · obtain ⟨V₁, hV₁, hJ₁⟩ := jacobi_minor_M₆ (by decide : 4 ≤ 6) f g hf hg
      obtain ⟨V₂, hV₂, hJ₂⟩ := jacobi_minor_M₆ (by decide : 4 ≤ 6) f g' hf hg'
      have hd1 : |(OMA.S_arxiv_2504_05930.M₆.submatrix f g).det| ≠ 0 := abs_ne_zero.mpr hdet1
      have hd2 : |(OMA.S_arxiv_2504_05930.M₆.submatrix f g').det| ≠ 0 := abs_ne_zero.mpr hdet2
      have hv1 := abs_det_pm1_fin_two V₁ hV₁
      have hv2 := abs_det_pm1_fin_two V₂ hV₂
      rcases hv1 with hz1 | htwo1 <;> rcases hv2 with hz2 | htwo2 <;> omega
    · obtain ⟨V₁, hV₁, hJ₁⟩ := jacobi_minor_M₆ (by decide : 5 ≤ 6) f g hf hg
      obtain ⟨V₂, hV₂, hJ₂⟩ := jacobi_minor_M₆ (by decide : 5 ≤ 6) f g' hf hg'
      have hv1 := abs_det_pm1_fin_one V₁ hV₁
      have hv2 := abs_det_pm1_fin_one V₂ hV₂
      omega
    · let ef : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
      let eg : Equiv.Perm (Fin 6) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
      let eg' : Equiv.Perm (Fin 6) := Equiv.ofBijective g' (Finite.injective_iff_bijective.mp hg')
      change |(OMA.S_arxiv_2504_05930.M₆.submatrix ef eg).det| = |(OMA.S_arxiv_2504_05930.M₆.submatrix ef eg').det|
      rw [abs_det_submatrix_equiv, abs_det_submatrix_equiv]
  have hcol0 : ∀ i, OMA.S_arxiv_2504_05930.M₆ i 0 = 1 := by intro i; fin_cases i <;> decide
  have hrows : ∀ i j, i ≠ j → ∃ c : Fin 6, OMA.S_arxiv_2504_05930.M₆ i c ≠ OMA.S_arxiv_2504_05930.M₆ j c := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> decide
  refine ⟨isTEInterlace_of_pm1_col0_ones_and_te (by decide) OMA.S_arxiv_2504_05930.M₆ hpm hcol0 hrows
    (by rw [det_M₆]; norm_num) hte, ?_⟩
  rw [det_M₆]; norm_num

-- Part 7: Forward structural theorems: `ℓ ≥ 2` and all entries in `{1, -1}` (no zeros!)
private lemma two_le_of_fullDimThick {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℤ}
    (hA : OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace A) : 2 ≤ ℓ := by
  rcases ℓ with _ | _ | ℓ'
  · exfalso
    apply hA.1.2.1
    refine ⟨hA.1.1.1, hA.1.1.2.1, ?_⟩
    intro k f _ hf _
    have hk0 : k = 0 := by
      have := Fintype.card_le_of_injective f hf
      simp at this; exact this
    subst hk0
    rw [mem_range_signType_cast_iff]
    simp
  · exfalso
    have hdet := hA.2
    rw [Matrix.det_fin_one] at hdet
    rcases hA.1.1.1 0 0 with h0 | h1 | hm1
    · rw [h0] at hdet; norm_num at hdet
    · rw [h1] at hdet; norm_num at hdet
    · rw [hm1] at hdet; norm_num at hdet
  · omega

private lemma entries_pm1_of_fullDimThick {ℓ : ℕ} {A : Matrix (Fin ℓ) (Fin ℓ) ℤ}
    (hA : OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace A) : ∀ i j, A i j = 1 ∨ A i j = -1 := by
  intro i₀ j₀
  rcases hA.1.1.1 i₀ j₀ with hz | h1 | hm1
  · exfalso
    have hdet_ne : A.det ≠ 0 := by
      have hpos : (0 : ℤ) < 2 ^ ℓ := by positivity
      intro h0
      have hd := hA.2
      rw [h0, abs_zero] at hd
      linarith
    have hex_row : ∃ i₁ : Fin ℓ, A i₁ j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdet_ne (Matrix.det_eq_zero_of_column_eq_zero j₀ hall)
    have hex_col : ∃ j₁ : Fin ℓ, A i₀ j₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hdet_ne (Matrix.det_eq_zero_of_row_eq_zero i₀ hall)
    rcases hex_row with ⟨i₁, hi₁⟩
    rcases hex_col with ⟨j₁, hj₁⟩
    have hi₀₁ : i₀ ≠ i₁ := fun h => hi₁ (h ▸ hz)
    have hj₀₁ : j₀ ≠ j₁ := fun h => hj₁ (h ▸ hz)
    have hlace := hA.1.2.2 i₀ i₁ hi₀₁
    let P := A.submatrix ![i₀, i₁] id
    have hdet1 : |(P.submatrix id ![j₀, j₁]).det| = 1 := by
      rw [Matrix.det_fin_two]
      simp only [P, Matrix.submatrix_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        hz, zero_mul, zero_sub, abs_neg, abs_mul]
      have ha1 : |A i₀ j₁| = 1 := by
        rcases hA.1.1.1 i₀ j₁ with h | h | h
        · exact (hj₁ h).elim
        · rw [h]; rfl
        · rw [h]; rfl
      have ha2 : |A i₁ j₀| = 1 := by
        rcases hA.1.1.1 i₁ j₀ with h | h | h
        · exact (hi₁ h).elim
        · rw [h]; rfl
        · rw [h]; rfl
      rw [ha1, ha2, one_mul]
    have hinj_j : Function.Injective ![j₀, j₁] := by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hj₀₁ hxy).elim
      · exact (hj₀₁ hxy.symm).elim
      · rfl
    have heq_P : OMA.S_arxiv_2504_05930.IsEquimodular P := hlace.1.2.2 2 id Function.injective_id hlace.1.2.1
    apply hlace.2.1
    refine ⟨hlace.1.1, hlace.1.2.1, ?_⟩
    intro r p q hp hq
    rw [mem_range_signType_cast_iff]
    have hr2 : r ≤ 2 := by simpa using Fintype.card_le_of_injective p hp
    have hrcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hrcases with rfl | rfl | rfl
    · simp
    · rw [Matrix.det_fin_one]
      change |A.submatrix ![i₀, i₁] id (p 0) (q 0)| ≤ 1
      rcases hlace.1.1 (p 0) (q 0) with h | h | h <;> rw [h] <;> norm_num
    · let ep : Equiv.Perm (Fin 2) := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp)
      have hperm : |(P.submatrix ep q).det| = |(P.submatrix id q).det| :=
        abs_det_submatrix_equiv (P.submatrix id q) ep (Equiv.refl _)
      change |(P.submatrix ep q).det| ≤ 1
      rw [hperm]
      by_cases hq0 : (P.submatrix id q).det = 0
      · rw [hq0, abs_zero]; norm_num
      · have heq1 := heq_P.2 q ![j₀, j₁] hq hinj_j hq0 (by intro h0; rw [h0, abs_zero] at hdet1; omega)
        rw [heq1, hdet1]
  · exact Or.inl h1
  · exact Or.inr hm1

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_05930.main := by
  intro h1 h2 ℓ A
  constructor
  · intro hA
    have hℓ2 : 2 ≤ ℓ := two_le_of_fullDimThick hA
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
    have hpm := entries_pm1_of_fullDimThick hA
    obtain ⟨B, hB01, heqAB, hdet_core⟩ := exists_borderedCore_of_pm1 A hpm
    have hcore_full : OMA.S_arxiv_2504_05930.IsFullDimThickTEInterlace (borderedCore B) :=
      isFullDimThickTEInterlace_of_isEquivalent heqAB hA
    have hB_det2 : |B.det| = 2 := by
      have hA_det := hA.2
      rw [hdet_core, pow_succ] at hA_det
      have hpos : (0 : ℤ) < 2 ^ m := by positivity
      nlinarith
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ (m = 4 ∨ m = 5) ∨ 6 ≤ m := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | hm45 | hm6
    · omega
    · rw [Matrix.det_fin_one] at hB_det2
      rcases hB01 0 0 with h | h <;> rw [h] at hB_det2 <;> norm_num at hB_det2
    · have hb := abs_det_binary_fin_two B hB01
      omega
    · left
      have heq4 := binary_fin_three_det_two_equiv_M₄ B hB01 hB_det2
      exact isEquivalent_trans heq4 (isEquivalent_symm heqAB)
    · right
      have heq6 := h1 m hm45 B hB01 hB_det2 hcore_full.1
      exact isEquivalent_trans heq6 (isEquivalent_symm heqAB)
    · exact (h2 m hm6 B hB01 hB_det2 hcore_full.1).elim
  · rintro (heq4 | heq6)
    · exact isFullDimThickTEInterlace_of_isEquivalent heq4 isFullDimThickTEInterlace_M₄
    · exact isFullDimThickTEInterlace_of_isEquivalent heq6 isFullDimThickTEInterlace_M₆


end OMA.R_arxiv_2504_05930_R1

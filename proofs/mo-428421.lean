/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @github-actions[bot] (upstream commit 06b1e9bc031a40e0e6590a903cac76e91f1116d9).
Proof from @Toolbloxindex (PR #189570, commit 257006990f394751aa2d31d910d83a77ce66044b).
Source: https://github.com/Toolbloxindex/open-math-agents/blob/257006990f394751aa2d31d910d83a77ce66044b/proofs/mo-428421.lean
Changes: added attribution, adapted the proof to the upstream vocabulary, and addressed Lean linter diagnostics.
The local definitions below are taken from the statement in the same PR fork.
-/

-- sprint: S123
-- model: gpt-6.2-sol
-- Interpolation and the reduction to analytic branches are from the prior Sol attempt.
import OMAStatements.S_mo_428421

namespace OMA.Mo428421

/-- The general linear group of complex matrices of size `n`. -/
abbrev ComplexGL (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℂ

/-- The entries of a matrix, indexed by pairs of row and column indices. -/
def matrixCoordinates {R : Type*} {n : ℕ} (x : Matrix (Fin n) (Fin n) R) :
    Fin n × Fin n → R :=
  fun ij => x ij.1 ij.2

/-- The sum of the absolute values of the matrix entries. -/
noncomputable def entryNorm {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ ij : Fin n × Fin n, ‖matrixCoordinates x ij‖

/-- The subgroup is the common zero set of a system of polynomial equations in the matrix
entries, taken inside the general linear group. -/
def IsAlgebraic {n : ℕ} (G : Subgroup (ComplexGL n)) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin n × Fin n) ℂ),
    ∀ x : ComplexGL n,
      (x ∈ G ↔ ∀ p ∈ equations, MvPolynomial.eval (matrixCoordinates x.val) p = 0)

/-- A function on the embedded complex group is holomorphic when it locally extends to an
analytic function of all matrix entries. -/
def IsHolomorphic {n : ℕ} {G : Subgroup (ComplexGL n)} (f : G → ℂ) : Prop :=
  ∀ x : G,
    ∃ U : Set (Fin n × Fin n → ℂ),
      IsOpen U ∧ matrixCoordinates x.val.val ∈ U ∧
        ∃ F : (Fin n × Fin n → ℂ) → ℂ,
          AnalyticOnNhd ℂ F U ∧
            ∀ y : G, (matrixCoordinates y.val.val ∈ U → F (matrixCoordinates y.val.val) = f y)

/-- The function is bounded by a nonnegative constant times a natural power of the larger of
the entry norms of the matrix and its inverse. -/
def HasPolynomialGrowth {n : ℕ} {G : Subgroup (ComplexGL n)} (f : G → ℂ) : Prop :=
  ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ x : G, ‖f x‖ ≤ C * (max (entryNorm x.val.val) (entryNorm (x.val⁻¹).val)) ^ N

theorem finiteInterpolation {ι A : Type*} [Fintype A]
    (coords : A → ι → ℂ) (hcoords : Function.Injective coords)
    (f : A → ℂ) :
    ∃ p : MvPolynomial ι ℂ, ∀ x, MvPolynomial.eval (coords x) p = f x := by
  classical
  have separate (x y : A) (hy : y ≠ x) : ∃ i, coords x i ≠ coords y i := by
    by_contra! h
    exact hy (hcoords (funext h)).symm
  let index (x y : A) (hy : y ≠ x) := Classical.choose (separate x y hy)
  have factor (x y : A) (hy : y ≠ x) :
      ∃ p : MvPolynomial ι ℂ,
        MvPolynomial.eval (coords x) p = 1 ∧ MvPolynomial.eval (coords y) p = 0 := by
    let i := index x y hy
    have hi : coords x i ≠ coords y i := Classical.choose_spec (separate x y hy)
    refine ⟨MvPolynomial.C ((coords x i - coords y i)⁻¹) *
      (MvPolynomial.X i - MvPolynomial.C (coords y i)), ?_, ?_⟩
    · simp [sub_ne_zero.mpr hi]
    · simp
  let s (x : A) := Finset.univ.erase x
  have hne (x : A) (y : s x) : (y : A) ≠ x := (Finset.mem_erase.mp y.property).1
  let basis (x : A) : MvPolynomial ι ℂ :=
    ∏ y : s x, Classical.choose (factor x y (hne x y))
  have basis_eval (x z : A) :
      MvPolynomial.eval (coords z) (basis x) = if z = x then 1 else 0 := by
    rw [show basis x = _ from rfl, map_prod]
    split_ifs with h
    · subst z
      exact Finset.prod_eq_one fun y _ => (Classical.choose_spec (factor x y (hne x y))).1
    · let y : s x := ⟨z, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩
      exact Finset.prod_eq_zero (Finset.mem_univ y)
        (Classical.choose_spec (factor x y (hne x y))).2
  refine ⟨∑ x : A, MvPolynomial.C (f x) * basis x, fun z => ?_⟩
  simp [map_sum, basis_eval, mul_ite]

theorem finiteGroup {n : ℕ} (G : Subgroup (ComplexGL n)) [Finite G] (f : G → ℂ) :
    ∃ q : MvPolynomial (Fin n × Fin n) ℂ, ∃ k : ℕ,
      ∀ x : G, f x = MvPolynomial.eval (matrixCoordinates x.val.val) q / x.val.val.det ^ k := by
  let := Fintype.ofFinite G
  have hinj : Function.Injective (fun x : G => matrixCoordinates x.val.val) := by
    intro x y h
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact congrFun h (i, j)
  obtain ⟨q, hq⟩ := finiteInterpolation _ hinj f
  exact ⟨q, 0, fun x => by simpa using (hq x).symm⟩


abbrev Index (n : ℕ) := Fin n × Fin n

def inverseGraph {n : ℕ} {G : Subgroup (ComplexGL n)}
    (x : G) : Sum (Index n) (Index n) → ℂ :=
  Sum.elim (matrixCoordinates x.val.val) (matrixCoordinates (x.val⁻¹).val)

def PolynomialZeroSet {ι : Type*} (P : Set (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {z | ∀ p ∈ P, MvPolynomial.eval z p = 0}

theorem graphAlgebraic {n : ℕ} {G : Subgroup (ComplexGL n)} (hG : IsAlgebraic G) :
    ∃ P, Set.range (inverseGraph (G := G)) = PolynomialZeroSet P := by
  classical
  obtain ⟨eqs, heqs⟩ := hG
  let L (ij : Index n) : MvPolynomial (Sum (Index n) (Index n)) ℂ :=
    MvPolynomial.X (Sum.inl ij)
  let R (ij : Index n) : MvPolynomial (Sum (Index n) (Index n)) ℂ :=
    MvPolynomial.X (Sum.inr ij)
  let lr (ij : Index n) :=
    (∑ k : Fin n, L (ij.1, k) * R (k, ij.2)) -
      MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2)
  let rl (ij : Index n) :=
    (∑ k : Fin n, R (ij.1, k) * L (k, ij.2)) -
      MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2)
  refine ⟨(MvPolynomial.rename Sum.inl) '' eqs ∪ (Set.range lr ∪ Set.range rl), ?_⟩
  ext z
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j => z (.inl (i, j))
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j => z (.inr (i, j))
  have eval_lr (ij : Index n) : MvPolynomial.eval z (lr ij) = 0 ↔
      (A * B) ij.1 ij.2 = (1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2 := by
    rw [Matrix.mul_apply]
    simp only [lr, L, R, A, B, map_sub, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, sub_eq_zero]
  have eval_rl (ij : Index n) : MvPolynomial.eval z (rl ij) = 0 ↔
      (B * A) ij.1 ij.2 = (1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2 := by
    rw [Matrix.mul_apply]
    simp only [rl, L, R, A, B, map_sub, map_sum, map_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_C, sub_eq_zero]
  constructor
  · rintro ⟨x, rfl⟩ p (⟨q, hq, rfl⟩ | (⟨ij, rfl⟩ | ⟨ij, rfl⟩))
    · rw [MvPolynomial.eval_rename]
      exact (heqs _).1 x.property q hq
    · exact (eval_lr ij).2 (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ij.1 ij.2)
        x.val.val_inv)
    · exact (eval_rl ij).2 (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ij.1 ij.2)
        x.val.inv_val)
  · intro hz
    have hlr : A * B = 1 := by
      ext i j
      exact (eval_lr (i, j)).1 (hz _ (Or.inr (Or.inl ⟨(i, j), rfl⟩)))
    have hrl : B * A = 1 := by
      ext i j
      exact (eval_rl (i, j)).1 (hz _ (Or.inr (Or.inr ⟨(i, j), rfl⟩)))
    let u : ComplexGL n := ⟨A, B, hlr, hrl⟩
    have hu : u ∈ G := (heqs u).2 fun q hq => by
      have h := hz _ (Or.inl ⟨q, hq, rfl⟩)
      rwa [MvPolynomial.eval_rename] at h
    refine ⟨⟨u, hu⟩, ?_⟩
    funext j
    cases j <;> rfl

theorem polynomialSubstitute {ι κ A : Type*}
    (coords : A → ι → ℂ) (z : A → κ → ℂ)
    (d : MvPolynomial ι ℂ) (num : κ → MvPolynomial ι ℂ)
    (hd : ∀ a, MvPolynomial.eval (coords a) d ≠ 0)
    (hz : ∀ a i, z a i = MvPolynomial.eval (coords a) (num i) /
      MvPolynomial.eval (coords a) d) (p : MvPolynomial κ ℂ) :
    ∃ q : MvPolynomial ι ℂ, ∃ k : ℕ, ∀ a,
      MvPolynomial.eval (z a) p = MvPolynomial.eval (coords a) q /
        MvPolynomial.eval (coords a) d ^ k := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c, 0, fun a => by simp⟩
  | add p₁ p₂ h₁ h₂ =>
      obtain ⟨q₁, k₁, h₁⟩ := h₁
      obtain ⟨q₂, k₂, h₂⟩ := h₂
      refine ⟨q₁ * d ^ k₂ + d ^ k₁ * q₂, k₁ + k₂, fun a => ?_⟩
      simp only [map_add, map_mul, map_pow, h₁, h₂, pow_add]
      exact div_add_div _ _ (pow_ne_zero _ (hd a)) (pow_ne_zero _ (hd a))
  | mul_X p i hp =>
      obtain ⟨q, k, hq⟩ := hp
      refine ⟨q * num i, k + 1, fun a => ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, hq, hz, pow_succ]
      exact div_mul_div_comm _ _ _ _

theorem graphToQuotient {n : ℕ} {G : Subgroup (ComplexGL n)}
    (p : MvPolynomial (Sum (Index n) (Index n)) ℂ) :
    ∃ q : MvPolynomial (Index n) ℂ, ∃ k : ℕ, ∀ x : G,
      MvPolynomial.eval (inverseGraph x) p =
        MvPolynomial.eval (matrixCoordinates x.val.val) q / x.val.val.det ^ k := by
  classical
  let X : Matrix (Fin n) (Fin n) (MvPolynomial (Index n) ℂ) :=
    fun i j => MvPolynomial.X (i, j)
  let num : Sum (Index n) (Index n) → MvPolynomial (Index n) ℂ :=
    Sum.elim (fun ij => X ij.1 ij.2 * X.det) (fun ij => X.adjugate ij.1 ij.2)
  have matrix_eval (x : G) :
      (MvPolynomial.eval (matrixCoordinates x.val.val)).mapMatrix X = x.val.val := by
    ext i j
    exact MvPolynomial.eval_X (i, j)
  have det_eval (x : G) : MvPolynomial.eval (matrixCoordinates x.val.val) X.det =
      x.val.val.det := by
    rw [RingHom.map_det, matrix_eval]
  have det_ne (x : G) : x.val.val.det ≠ 0 :=
    Matrix.det_ne_zero_of_left_inverse x.val.inv_val
  have num_eval (x : G) (i : Sum (Index n) (Index n)) :
      inverseGraph x i = MvPolynomial.eval (matrixCoordinates x.val.val) (num i) /
        MvPolynomial.eval (matrixCoordinates x.val.val) X.det := by
    rw [det_eval]
    cases i with
    | inl ij =>
        change x.val.val ij.1 ij.2 =
          MvPolynomial.eval (matrixCoordinates x.val.val) (MvPolynomial.X ij * X.det) /
            x.val.val.det
        rw [map_mul, det_eval, MvPolynomial.eval_X]
        exact Eq.symm (mul_div_cancel_right₀ _ (det_ne x))
    | inr ij =>
        have adj := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ij.1 ij.2)
          ((MvPolynomial.eval (matrixCoordinates x.val.val)).map_adjugate X)
        rw [matrix_eval] at adj
        change MvPolynomial.eval (matrixCoordinates x.val.val) (X.adjugate ij.1 ij.2) =
          x.val.val.adjugate ij.1 ij.2 at adj
        change (x.val⁻¹).val ij.1 ij.2 =
          MvPolynomial.eval (matrixCoordinates x.val.val) (X.adjugate ij.1 ij.2) /
            x.val.val.det
        rw [adj]
        let B := x.val.val.det⁻¹ • x.val.val.adjugate
        have hB : x.val.val * B = 1 := by
          simp [B, Matrix.mul_adjugate, smul_smul, det_ne]
        have hval : (x.val⁻¹).val = B := by
          calc
            (x.val⁻¹).val = (x.val⁻¹).val * 1 := (mul_one _).symm
            _ = B := by
              have hinv : (x.val⁻¹).val * x.val.val = 1 := x.val.inv_val
              rw [← hB, ← mul_assoc, hinv, one_mul]
        rw [hval]
        change x.val.val.det⁻¹ * x.val.val.adjugate ij.1 ij.2 = _
        rw [div_eq_mul_inv, mul_comm]
  obtain ⟨q, k, h⟩ := polynomialSubstitute _ inverseGraph X.det num
    (fun x : G => by rw [det_eval]; exact det_ne x) num_eval p
  exact ⟨q, k, fun x => by simpa only [det_eval] using h x⟩

theorem entryNormNonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ entryNorm A :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem entryNormTerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A i j‖ ≤ entryNorm A := by
  classical
  exact Finset.single_le_sum (f := fun ij : Index n => ‖matrixCoordinates A ij‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))

theorem entryNormMulBound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    entryNorm (A * B) ≤ (n : ℝ) ^ 3 * (entryNorm A * entryNorm B) := by
  classical
  calc
    (∑ ij : Index n, ‖matrixCoordinates (A * B) ij‖)
        ≤ ∑ ij : Index n, ∑ k : Fin n, entryNorm A * entryNorm B := by
          apply Finset.sum_le_sum
          intro ij _
          change ‖(A * B) ij.1 ij.2‖ ≤ _
          rw [Matrix.mul_apply]
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro k _
          rw [norm_mul]
          exact mul_le_mul (entryNormTerm _ _ _) (entryNormTerm _ _ _)
            (norm_nonneg _) (entryNormNonneg _)
    _ = _ := by simp [Index]; ring

theorem growthLeftTranslate {n : ℕ} {G : Subgroup (ComplexGL n)}
    (a : G) {f : G → ℂ} (hf : HasPolynomialGrowth f) :
    HasPolynomialGrowth (fun x => f (a * x)) := by
  obtain ⟨N, C, hC, hbound⟩ := hf
  let K := (n : ℝ) ^ 3 * max (entryNorm a.val.val) (entryNorm (a.val⁻¹).val)
  have hK : 0 ≤ K := mul_nonneg (by positivity)
    ((entryNormNonneg _).trans (le_max_left _ _))
  refine ⟨N, C * K ^ N, by positivity, fun x => ?_⟩
  let M := max (entryNorm x.val.val) (entryNorm (x.val⁻¹).val)
  have h1 : entryNorm (a * x : G).val.val ≤ K * M := by
    change entryNorm (a.val.val * x.val.val) ≤ K * M
    apply (entryNormMulBound _ _).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (entryNormNonneg _)
        ((entryNormNonneg _).trans (le_max_left _ _)))
      (by positivity)
  have h2 : entryNorm ((a * x : G).val⁻¹).val ≤ K * M := by
    rw [show (a * x : G).val = a.val * x.val from rfl, mul_inv_rev]
    change entryNorm ((x.val⁻¹).val * (a.val⁻¹).val) ≤ K * M
    apply (entryNormMulBound _ _).trans
    rw [mul_comm (entryNorm (x.val⁻¹).val), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (entryNormNonneg _)
        ((entryNormNonneg _).trans (le_max_left _ _))) (by positivity)
  change ‖f (a * x)‖ ≤ C * K ^ N * M ^ N
  rw [mul_assoc, ← mul_pow]
  apply (hbound (a * x)).trans
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ((entryNormNonneg _).trans (le_max_left _ _)) (max_le h1 h2) _) hC

theorem holoLeftTranslate {n : ℕ} {G : Subgroup (ComplexGL n)}
    (a : G) {f : G → ℂ} (hf : IsHolomorphic f) :
    IsHolomorphic (fun x => f (a * x)) := by
  classical
  let T : (Index n → ℂ) →L[ℂ] (Index n → ℂ) :=
    ContinuousLinearMap.pi fun ij =>
      ∑ k : Fin n, a.val.val ij.1 k • ContinuousLinearMap.proj (k, ij.2)
  have hT (x : G) :
      T (matrixCoordinates x.val.val) = matrixCoordinates (a * x : G).val.val := by
    funext ij
    change T (matrixCoordinates x.val.val) ij =
      matrixCoordinates (a.val.val * x.val.val) ij
    rw [show matrixCoordinates (a.val.val * x.val.val) ij =
      (a.val.val * x.val.val) ij.1 ij.2 from rfl, Matrix.mul_apply]
    simp [T, matrixCoordinates]
  intro x
  obtain ⟨U, hU, hx, F, hF, hxF⟩ := hf (a * x)
  refine ⟨T ⁻¹' U, hU.preimage T.continuous, ?_, F ∘ T,
    hF.comp (fun z _ => T.analyticAt z) (fun _ hz => hz), ?_⟩
  · show T (matrixCoordinates x.val.val) ∈ U
    rwa [hT]
  · intro y hy
    change T (matrixCoordinates y.val.val) ∈ U at hy
    exact (congrArg F (hT y)).trans (hxF (a * y) (hT y ▸ hy))

noncomputable def graphLeftTranslate {n : ℕ} {G : Subgroup (ComplexGL n)} (a : G) :
    Sum (Index n) (Index n) → MvPolynomial (Sum (Index n) (Index n)) ℂ :=
  Sum.elim
    (fun ij => ∑ k : Fin n,
      MvPolynomial.C (a.val.val ij.1 k) * MvPolynomial.X (.inl (k, ij.2)))
    (fun ij => ∑ k : Fin n,
      MvPolynomial.X (.inr (ij.1, k)) * MvPolynomial.C ((a.val⁻¹).val k ij.2))

theorem graphLeftTranslateEval {n : ℕ} {G : Subgroup (ComplexGL n)} (a x : G)
    (p : MvPolynomial (Sum (Index n) (Index n)) ℂ) :
    MvPolynomial.eval (inverseGraph x) (MvPolynomial.bind₁ (graphLeftTranslate a) p) =
      MvPolynomial.eval (inverseGraph (a * x)) p := by
  classical
  simp only [← MvPolynomial.aeval_eq_eval]
  change ((MvPolynomial.aeval (inverseGraph x)).comp
    (MvPolynomial.bind₁ (graphLeftTranslate a))) p = MvPolynomial.aeval (inverseGraph (a * x)) p
  apply congrArg (fun h : MvPolynomial (Sum (Index n) (Index n)) ℂ →ₐ[ℂ] ℂ => h p)
  apply MvPolynomial.algHom_ext
  intro ij
  rw [AlgHom.comp_apply, MvPolynomial.bind₁_X_right, MvPolynomial.aeval_X,
    MvPolynomial.aeval_eq_eval]
  cases ij with
  | inl ij =>
      simp only [graphLeftTranslate, Sum.elim_inl, map_sum, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, inverseGraph, matrixCoordinates]
      exact (Matrix.mul_apply (M := a.val.val) (N := x.val.val) (i := ij.1) (k := ij.2)).symm
  | inr ij =>
      have hinv : ((a * x : G).val⁻¹).val = (x.val⁻¹).val * (a.val⁻¹).val := by
        change ((a.val * x.val)⁻¹).val = _
        rw [mul_inv_rev]
        rfl
      simp only [graphLeftTranslate, Sum.elim_inr, map_sum, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, inverseGraph, matrixCoordinates, hinv]
      exact (Matrix.mul_apply (M := (x.val⁻¹).val) (N := (a.val⁻¹).val)
        (i := ij.1) (k := ij.2)).symm

theorem patchDenominator {n : ℕ} {G : Subgroup (ComplexGL n)}
    (hG : IsAlgebraic G) (f : G → ℂ) (hf : IsHolomorphic f) (hg : HasPolynomialGrowth f)
    (d : MvPolynomial (Sum (Index n) (Index n)) ℂ) (a : G)
    (ha : MvPolynomial.eval (inverseGraph a) d ≠ 0)
    (hden : ∀ g : G → ℂ, IsHolomorphic g → HasPolynomialGrowth g →
      ∃ p : MvPolynomial (Sum (Index n) (Index n)) ℂ, ∀ x : G,
        MvPolynomial.eval (inverseGraph x) d * g x = MvPolynomial.eval (inverseGraph x) p) :
    ∃ p : MvPolynomial (Sum (Index n) (Index n)) ℂ, ∀ x : G,
      f x = MvPolynomial.eval (inverseGraph x) p := by
  obtain ⟨P, hP⟩ := graphAlgebraic hG
  let I : Ideal (MvPolynomial (Sum (Index n) (Index n)) ℂ) :=
    { carrier := {d' | ∃ p : MvPolynomial (Sum (Index n) (Index n)) ℂ, ∀ x : G,
        MvPolynomial.eval (inverseGraph x) d' * f x = MvPolynomial.eval (inverseGraph x) p}
      zero_mem' := ⟨0, fun x => by simp⟩
      add_mem' := by
        rintro b c ⟨p, hp⟩ ⟨q, hq⟩
        exact ⟨p + q, fun x => by rw [map_add, add_mul, hp, hq, map_add]⟩
      smul_mem' := by
        rintro b c ⟨p, hp⟩
        exact ⟨b * p, fun x => by rw [smul_eq_mul, map_mul, mul_assoc, hp, map_mul]⟩ }
  have hPI : P ⊆ I := by
    intro b hb
    refine ⟨0, fun x => ?_⟩
    have hx : inverseGraph x ∈ PolynomialZeroSet P :=
      hP ▸ Set.mem_range_self x
    simp [hx b hb]
  have hcover (x : G) : ∃ t ∈ I, MvPolynomial.eval (inverseGraph x) t ≠ 0 := by
    let b := a * x⁻¹
    obtain ⟨p, hp⟩ := hden (fun y => f (b⁻¹ * y))
      (holoLeftTranslate b⁻¹ hf) (growthLeftTranslate b⁻¹ hg)
    refine ⟨MvPolynomial.bind₁ (graphLeftTranslate b) d, ?_, ?_⟩
    · refine ⟨MvPolynomial.bind₁ (graphLeftTranslate b) p, fun y => ?_⟩
      rw [graphLeftTranslateEval, graphLeftTranslateEval]
      simpa only [← mul_assoc, inv_mul_cancel, one_mul] using hp (b * y)
    · rw [graphLeftTranslateEval, show b * x = a by simp [b, mul_assoc]]
      exact ha
  have hzero : MvPolynomial.zeroLocus ℂ I = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    change ∀ p ∈ I, MvPolynomial.aeval z p = 0 at hz
    simp only [MvPolynomial.aeval_eq_eval] at hz
    have hzP : z ∈ PolynomialZeroSet P := fun p hp => hz p (hPI hp)
    obtain ⟨x, rfl⟩ := hP.symm ▸ hzP
    obtain ⟨t, htI, htz⟩ := hcover x
    exact htz (hz t htI)
  have hI : I = ⊤ := by
    apply Ideal.radical_eq_top.mp
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hzero,
      MvPolynomial.vanishingIdeal_empty]
  obtain ⟨p, hp⟩ : (1 : MvPolynomial (Sum (Index n) (Index n)) ℂ) ∈ I :=
    (Ideal.eq_top_iff_one I).mp hI
  exact ⟨p, fun x => by simpa using hp x⟩


open Filter Set Polynomial
open scoped Topology
theorem differentiableOffCountable (f : ℂ → ℂ) (s : Set ℂ) (hs : s.Countable)
    (hc : Continuous f) (hf : ∀ z ∉ s, DifferentiableAt ℂ f z) : Differentiable ℂ f := by
  intro z
  have h := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable (c := z)
    (R := 1) hs hc.continuousOn (fun w hw => hf w hw.2) (by norm_num)
  exact h.analyticAt.differentiableAt

theorem entireGrowth (N : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ z, f z = p.eval z := by
  induction N generalizing f C with
  | zero =>
      have hbounded : Bornology.IsBounded (Set.range f) := by
        apply Metric.isBounded_iff_subset_closedBall 0 |>.2
        refine ⟨C, ?_⟩
        rintro _ ⟨z, rfl⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using hbound z
      refine ⟨Polynomial.C (f 0), by simp, fun z => ?_⟩
      rw [eval_C]
      exact hf.apply_eq_apply_of_bounded hbounded z 0
  | succ N ih =>
      let g : ℂ → ℂ := Function.update (fun z => (f z - f 0) / z) 0 (deriv f 0)
      have hd0 := (hf 0).hasDerivAt
      have ht : Tendsto (fun z => (f z - f 0) / z) (𝓝[≠] 0) (𝓝 (deriv f 0)) := by
        have hs : slope f 0 = fun z => (f z - f 0) / z := by
          funext z
          rw [slope_def_field, sub_zero]
        rw [← hs]
        exact hasDerivAt_iff_tendsto_slope.mp hd0
      have hcont0 : ContinuousAt g 0 := by
        exact continuousAt_update_same.mpr ht
      have hout (z : ℂ) (hz0 : z ≠ 0) : DifferentiableAt ℂ g z := by
        apply DifferentiableAt.congr_of_eventuallyEq
          (((hf z).sub_const (f 0)).div differentiableAt_id hz0)
        filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
        exact Function.update_of_ne (show w ≠ 0 from hw) _ _
      have hdiff : Differentiable ℂ g := by
        apply differentiableOffCountable g {0} (Set.countable_singleton 0) _ hout
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z = 0
        · rwa [hz]
        · exact (hout z hz).continuousAt
      obtain ⟨D, hD⟩ :=
        (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hdiff.continuous.continuousOn
      let C' := max D (4 * C)
      have hC' : 0 ≤ C' := le_trans (by positivity : 0 ≤ 4 * C) (le_max_right _ _)
      have hgrowth (z : ℂ) : ‖g z‖ ≤ C' * (1 + ‖z‖) ^ N := by
        by_cases hz : ‖z‖ ≤ 1
        · have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 :=
            by simpa [Metric.mem_closedBall, dist_zero_right] using hz
          exact (hD z hz').trans ((le_max_left _ _).trans
            (le_mul_of_one_le_right hC' (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))))
        · have hz1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz)
          have hzp : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
          have hz0 : z ≠ 0 := norm_pos_iff.mp hzp
          have h0 : ‖f 0‖ ≤ C := by simpa using hbound 0
          have hp : 1 ≤ (1 + ‖z‖) ^ (N + 1) :=
            one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))
          rw [show g z = (f z - f 0) / z from Function.update_of_ne hz0 _ _, norm_div]
          apply (div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)).trans
          apply (div_le_div_of_nonneg_right (add_le_add (hbound z) h0) (norm_nonneg _)).trans
          have hsum : C * (1 + ‖z‖) ^ (N + 1) + C ≤ 2 * C * (1 + ‖z‖) ^ (N + 1) := by
            nlinarith [mul_le_mul_of_nonneg_left hp hC]
          apply (div_le_div_of_nonneg_right hsum (norm_nonneg _)).trans
          apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          apply (div_le_iff₀ hzp).2
          rw [pow_succ]
          calc
            2 * C * ((1 + ‖z‖) ^ N * (1 + ‖z‖)) =
                (2 * C * (1 + ‖z‖) ^ N) * (1 + ‖z‖) := by ring
            _ ≤ (2 * C * (1 + ‖z‖) ^ N) * (2 * ‖z‖) := by gcongr; linarith
            _ = 4 * C * (1 + ‖z‖) ^ N * ‖z‖ := by ring
      obtain ⟨p, hp, heval⟩ := ih g hdiff C' hC' hgrowth
      refine ⟨Polynomial.C (f 0) + X * p, ?_, fun z => ?_⟩
      · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact natDegree_mul_le.trans (by simpa [add_comm] using Nat.add_le_add_right hp 1)
      · rw [eval_add, eval_C, eval_mul, eval_X, ← heval]
        by_cases hz : z = 0
        · simp [hz]
        · rw [show g z = (f z - f 0) / z from Function.update_of_ne hz _ _]
          field_simp
          ring

theorem entireGrowthOffFinite (N : ℕ) (f : ℂ → ℂ) (s : Set ℂ) (hs : s.Finite)
    (hf : ∀ z ∉ s, DifferentiableAt ℂ f z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z ∉ s, ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ z ∉ s, f z = p.eval z := by
  classical
  let L (z : ℂ) := (𝓝[≠] z).limUnder f
  let g (z : ℂ) := if z ∈ s then L z else f z
  have hg (z : ℂ) (hz : z ∉ s) : g z = f z := if_neg hz
  have hdiff (z : ℂ) (hz : z ∉ s) : DifferentiableAt ℂ g z := by
    apply (hf z hz).congr_of_eventuallyEq
    filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact hg w hw
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ s
    · have hloc : ∀ᶠ w in 𝓝 z, w ∉ s \ {z} :=
        (hs.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
      have hout : ∀ᶠ w in 𝓝[≠] z, w ∉ s := by
        filter_upwards [hloc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hne
        exact fun hws => hw ⟨hws, hne⟩
      have hb : Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] z) (fun w => ‖f w - f z‖) := by
        refine ⟨C * (1 + (‖z‖ + 1)) ^ N + ‖f z‖, ?_⟩
        change ∀ᶠ w in 𝓝[≠] z, ‖f w - f z‖ ≤ C * (1 + (‖z‖ + 1)) ^ N + ‖f z‖
        have hball' : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball z 1 :=
          Metric.ball_mem_nhds z zero_lt_one
        have hball := hball'.filter_mono (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
        filter_upwards [hout, hball] with w hw hwball
        have hwnorm : ‖w‖ ≤ ‖z‖ + 1 := by
          have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hwball
          calc
            ‖w‖ = ‖w - z + z‖ := by rw [sub_add_cancel]
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ ‖z‖ + 1 := by linarith
        apply (norm_sub_le _ _).trans
        refine add_le_add ((hbound w hw).trans ?_) le_rfl
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add (le_refl (1 : ℝ)) hwnorm) _) hC
      have ht : Tendsto f (𝓝[≠] z) (𝓝 (L z)) :=
        Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
          (hout.mono fun w hw => hf w hw) hb
      have hc : ContinuousAt (Function.update f z (L z)) z := continuousAt_update_same.mpr ht
      apply hc.congr
      filter_upwards [hloc] with w hw
      by_cases hwz : w = z
      · subst w
        simp [g, hz]
      · rw [Function.update_of_ne hwz]
        exact (hg w (fun hws => hw ⟨hws, hwz⟩)).symm
    · exact (hdiff z hz).continuousAt
  have hgd := differentiableOffCountable g s hs.countable hcont hdiff
  obtain ⟨D, hD⟩ := hs.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  have hCD : 0 ≤ max C D := hC.trans (le_max_left _ _)
  have hbound' (z : ℂ) : ‖g z‖ ≤ max C D * (1 + ‖z‖) ^ N := by
    by_cases hz : z ∈ s
    · exact (hD z hz).trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right hCD (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z)))))
    · rw [hg z hz]
      exact (hbound z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨p, hp, hpg⟩ := entireGrowth N g hgd (max C D) hCD hbound'
  exact ⟨p, hp, fun z hz => (hg z hz).symm.trans (hpg z)⟩

theorem evalSingleVariable {ι : Type*} (i : ι) (x : ι → ℂ) (p : ℂ[X]) :
    MvPolynomial.eval x (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i) p) =
      p.eval (x i) := by
  change MvPolynomial.eval x (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) p) = _
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have hC : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ := by
    ext z
    exact MvPolynomial.eval_C z
  rw [hC]
  rfl

theorem interpolateBox {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) (f : (ι → ℂ) → ℂ)
    (S : ι → Set ℂ) (base : ι → ℂ) (hbase : ∀ i, base i ∈ S i)
    (nodes : ι → Fin (N + 1) → ℂ)
    (hinj : ∀ i, Function.Injective (nodes i)) (hnodes : ∀ i j, nodes i j ∈ S i)
    (hslice : ∀ i x, (∀ j, x j ∈ S j) →
      ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ t ∈ S i, f (Function.update x i t) = p.eval t) :
    ∃ q : MvPolynomial ι ℂ, ∀ x, (∀ j, x j ∈ S j) → f x = MvPolynomial.eval x q := by
  classical
  have upd_mem (x : ι → ℂ) (hx : ∀ j, x j ∈ S j) (i : ι) (t : ℂ) (ht : t ∈ S i) :
      ∀ j, Function.update x i t j ∈ S j := by
    intro j
    by_cases h : j = i
    · subst j
      simpa using ht
    · simpa [Function.update_of_ne h] using hx j
  have hmain (s : Finset ι) : ∀ b : ι → ℂ, (∀ j, b j ∈ S j) →
      ∃ q : MvPolynomial ι ℂ,
        (∀ x, (∀ j, x j ∈ S j) → (∀ j ∉ s, x j = b j) → f x = MvPolynomial.eval x q) ∧
        ∀ x y, (∀ j ∈ s, x j = y j) → MvPolynomial.eval x q = MvPolynomial.eval y q := by
    induction s using Finset.induction_on with
    | empty =>
        intro b hb
        refine ⟨MvPolynomial.C (f b), ?_, fun _ _ _ => by simp⟩
        intro x _ hxb
        have h : x = b := funext fun j => hxb j (by simp)
        simp [h]
    | insert i s hi ih =>
        intro b hb
        let u : Finset (Fin (N + 1)) := Finset.univ
        have hB (j : Fin (N + 1)) := ih (Function.update b i (nodes i j))
          (upd_mem b hb i _ (hnodes i j))
        choose q hq hqdep using hB
        let L (j : Fin (N + 1)) : MvPolynomial ι ℂ :=
          Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i) (Lagrange.basis u (nodes i) j)
        refine ⟨∑ j ∈ u, q j * L j, ?_, ?_⟩
        · intro x hx hxb
          obtain ⟨p, hp, hpval⟩ := hslice i x hx
          have hd : p.degree < ↑u.card := Polynomial.degree_le_natDegree.trans_lt (by
            exact_mod_cast (show p.natDegree < u.card by simpa [u] using Nat.lt_succ_of_le hp))
          have hE (j : Fin (N + 1)) :
              p.eval (nodes i j) = MvPolynomial.eval x (q j) := by
            rw [← hpval _ (hnodes i j)]
            let y := Function.update x i (nodes i j)
            have hy : ∀ k ∉ s, y k = Function.update b i (nodes i j) k := by
              intro k hk
              by_cases hki : k = i
              · subst k
                simp [y]
              · simp only [y, Function.update_of_ne hki]
                exact hxb k (by simp [hki, hk])
            exact (hq j y (upd_mem x hx i _ (hnodes i j)) hy).trans
              (hqdep j y x (fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk hi) _ _))
          have hself : Function.update x i (x i) = x := Function.update_eq_self _ _
          have heval := hpval (x i) (hx i)
          rw [hself] at heval
          rw [heval, Lagrange.eq_interpolate (hinj i).injOn hd, Lagrange.interpolate_apply]
          simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            MvPolynomial.eval_sum, map_mul, L, evalSingleVariable, hE]
        · intro x y hxy
          simp only [MvPolynomial.eval_sum, map_mul, L, evalSingleVariable]
          congr 1
          funext j
          congr 1
          · exact hqdep j x y (fun k hk => hxy k (Finset.mem_insert_of_mem hk))
          · rw [hxy i (Finset.mem_insert_self _ _)]
  obtain ⟨q, hq, _⟩ := hmain Finset.univ base hbase
  exact ⟨q, fun x hx => hq x hx (by simp)⟩


theorem analyticEval {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) (z : ι → ℂ) :
    AnalyticAt ℂ (fun x => MvPolynomial.eval x p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (analyticAt_const (𝕜 := ℂ) (v := a) (x := z))
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
      have hi : AnalyticAt ℂ (fun x : ι → ℂ => x i) z :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt z
      simpa only [map_mul, MvPolynomial.eval_X] using hp.fun_mul hi

noncomputable def alongLine {ι : Type*} (a v : ι → ℂ) (p : MvPolynomial ι ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun i => Polynomial.C (a i) + X * Polynomial.C (v i)) p

theorem alongLineEval {ι : Type*} (a v : ι → ℂ) (p : MvPolynomial ι ℂ) (t : ℂ) :
    (alongLine a v p).eval t = MvPolynomial.eval (a + t • v) p := by
  change (((Polynomial.aeval t).comp
    (MvPolynomial.aeval (fun i => Polynomial.C (a i) + X * Polynomial.C (v i)))) p) =
      (MvPolynomial.aeval (a + t • v)) p
  apply congrArg (fun h : MvPolynomial ι ℂ →ₐ[ℂ] ℂ => h p)
  apply MvPolynomial.algHom_ext
  intro i
  simp
  exact mul_comm _ _

theorem complexBallInfinite (b : ℂ) (r : ℝ) (hr : 0 < r) : (Metric.ball b r).Infinite := by
  let v (k : ℕ) : ℝ := r / ((k : ℝ) + 2)
  have hv (k : ℕ) : 0 < v k ∧ v k < r := by
    refine ⟨by dsimp [v]; positivity, ?_⟩
    exact div_lt_self hr (by have := (Nat.cast_nonneg k : 0 ≤ (k : ℝ)); linarith)
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => b + (v k : ℂ))
  · intro j k he
    have he' : v j = v k := Complex.ofReal_injective (add_left_cancel he)
    have hden (i : ℕ) : (i : ℝ) + 2 ≠ 0 := by positivity
    dsimp [v] at he'
    field_simp [hden] at he'
    have hcast : (k : ℝ) = (j : ℝ) := by linarith
    exact_mod_cast hcast.symm
  · intro k
    simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos (hv k).1] using (hv k).2

theorem growthOnPrincipal {ι : Type*} [Fintype ι]
    (D : MvPolynomial ι ℂ) (f : (ι → ℂ) → ℂ)
    (hf : AnalyticOnNhd ℂ f {z | MvPolynomial.eval z D ≠ 0})
    (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ z, MvPolynomial.eval z D ≠ 0 → ‖f z‖ ≤ C * (1 + ∑ i, ‖z i‖) ^ N) :
    ∃ p : MvPolynomial ι ℂ, ∀ z, MvPolynomial.eval z D ≠ 0 → f z = MvPolynomial.eval z p := by
  classical
  let good := {z : ι → ℂ | MvPolynomial.eval z D ≠ 0}
  by_cases hgood : good.Nonempty
  · obtain ⟨b, hb⟩ := hgood
    have hline (a v : ι → ℂ) (h : ∃ t : ℂ, a + t • v ∈ good) :
        ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ t : ℂ, a + t • v ∈ good →
          f (a + t • v) = p.eval t := by
      let S : Set ℂ := {t | (alongLine a v D).IsRoot t}
      have hgood' (t : ℂ) : t ∉ S ↔ a + t • v ∈ good := by
        change ¬ (alongLine a v D).eval t = 0 ↔ MvPolynomial.eval (a + t • v) D ≠ 0
        rw [alongLineEval]
      have hne : alongLine a v D ≠ 0 := by
        obtain ⟨t, ht⟩ := h
        intro he
        exact (hgood' t).2 ht (by simp [S, he])
      let K : ℝ := 1 + (∑ i, ‖a i‖) + (∑ i, ‖v i‖)
      have hK : 0 ≤ K := by positivity
      have hdiff (t : ℂ) (ht : t ∉ S) : DifferentiableAt ℂ (fun s : ℂ => f (a + s • v)) t := by
        let L : ℂ →L[ℂ] (ι → ℂ) := (ContinuousLinearMap.id ℂ ℂ).smulRight v
        have ha : AnalyticAt ℂ (fun s : ℂ => a + s • v) t :=
          analyticAt_const.fun_add (L.analyticAt t)
        have han : AnalyticAt ℂ f (a + t • v) := hf _ ((hgood' t).1 ht)
        exact (AnalyticAt.comp (g := f) (f := fun s : ℂ => a + s • v) han ha).differentiableAt
      have hsum (t : ℂ) :
          1 + (∑ i, ‖(a + t • v) i‖) ≤ K * (1 + ‖t‖) := by
        have hsum' : (∑ i, ‖(a + t • v) i‖) ≤ (∑ i, ‖a i‖) + ‖t‖ * (∑ i, ‖v i‖) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro i _
          refine (norm_add_le _ _).trans ?_
          change ‖a i‖ + ‖t * v i‖ ≤ _
          rw [norm_mul]
        calc
          _ ≤ 1 + ((∑ i, ‖a i‖) + ‖t‖ * (∑ i, ‖v i‖)) :=
            add_le_add (le_refl (1 : ℝ)) hsum'
          _ ≤ _ := by
            dsimp [K]
            have ha₀ : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (a i)
            have hv₀ : 0 ≤ ∑ i, ‖v i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (v i)
            nlinarith [norm_nonneg t, mul_nonneg (norm_nonneg t) ha₀]
      have hF (t : ℂ) (ht : t ∉ S) : ‖f (a + t • v)‖ ≤ C * K ^ N * (1 + ‖t‖) ^ N := by
        rw [mul_assoc, ← mul_pow]
        exact (hbound _ ((hgood' t).1 ht)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hsum t) _) hC)
      obtain ⟨p, hp, hpF⟩ := entireGrowthOffFinite N (fun t => f (a + t • v)) S
        (Polynomial.finite_setOfPred_isRoot hne) hdiff (C * K ^ N) (by positivity) hF
      exact ⟨p, hp, fun t ht => hpF t ((hgood' t).2 ht)⟩
    have hOpen : IsOpen good := by
      have hz : IsOpen ({0} : Set ℂ)ᶜ := isOpen_compl_singleton
      exact hz.preimage (continuous_iff_continuousAt.mpr fun z => (analyticEval D z).continuousAt)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOpen b hb
    let B (i : ι) := Metric.ball (b i) r
    have hB (x : ι → ℂ) : (∀ i, x i ∈ B i) ↔ x ∈ Metric.ball b r := by
      simp only [B, Metric.mem_ball, dist_eq_norm]
      exact (pi_norm_lt_iff hr (x := x - b)).symm
    let e (i : ι) := (complexBallInfinite (b i) r hr).natEmbedding (B i)
    let nodes (i : ι) (j : Fin (N + 1)) := (e i j.val).val
    have hn (i : ι) : Function.Injective (nodes i) := fun j k hjk =>
      Fin.ext ((e i).injective (Subtype.ext hjk))
    have hnm (i : ι) (j : Fin (N + 1)) : nodes i j ∈ B i := (e i j.val).property
    have hs (i : ι) (x : ι → ℂ) (hx : ∀ j, x j ∈ B j) :
        ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ t ∈ B i, f (Function.update x i t) = p.eval t := by
      let a := Function.update x i 0
      let v : ι → ℂ := Pi.single i 1
      have hparam (t : ℂ) : a + t • v = Function.update x i t := by
        funext j
        by_cases h : j = i
        · subst j
          simp [a, v]
        · simp [a, v, Function.update_of_ne h, Pi.single_eq_of_ne h]
      obtain ⟨p, hp, hpv⟩ := hline a v ⟨x i, by
        rw [hparam, Function.update_eq_self]
        exact hball ((hB x).1 hx)⟩
      refine ⟨p, hp, fun t ht => ?_⟩
      rw [← hparam]
      apply hpv
      rw [hparam]
      apply hball
      apply (hB _).1
      intro j
      by_cases hj : j = i
      · subst j
        simpa using ht
      · simpa only [Function.update_of_ne hj] using hx j
    obtain ⟨q, hq⟩ := interpolateBox N f B b
      (fun i => Metric.mem_ball_self hr) nodes hn hnm hs
    refine ⟨q, fun x hx => ?_⟩
    let v := x - b
    have h0 : b + (0 : ℂ) • v = b := by simp
    have h1 : b + (1 : ℂ) • v = x := by simp [v, add_sub_cancel]
    obtain ⟨p, _, hp⟩ := hline b v ⟨0, by rwa [h0]⟩
    have hpq : p = alongLine b v q := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hcontinuous : Continuous (fun t : ℂ => b + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp
        (Metric.isOpen_ball.preimage hcontinuous) (0 : ℂ)
        (by simpa only [Set.mem_preimage, h0] using Metric.mem_ball_self hr)
      apply (complexBallInfinite 0 ε hε).mono
      intro t ht
      have htB : b + t • v ∈ Metric.ball b r := hεsub ht
      change p.eval t = (alongLine b v q).eval t
      rw [← hp t (hball htB), alongLineEval]
      exact hq _ ((hB _).2 htB)
    have h := hp 1 (by rwa [h1])
    rwa [hpq, alongLineEval, h1] at h
  · exact ⟨0, fun z hz => (hgood ⟨z, hz⟩).elim⟩


structure FiniteProjection {n : ℕ} (G : Subgroup (ComplexGL n)) where
  dimension : ℕ
  degree : ℕ
  projection : Fin dimension → MvPolynomial (Sum (Index n) (Index n)) ℂ
  argument : MvPolynomial (Sum (Index n) (Index n)) ℂ
  separator : MvPolynomial (Sum (Index n) (Index n)) ℂ
  exceptional : MvPolynomial (Fin dimension) ℂ
  fiber : (Fin dimension → ℂ) → Fin degree → G
  witness : ∃ a : G, MvPolynomial.eval (inverseGraph a) separator ≠ 0 ∧
    MvPolynomial.eval (fun i => MvPolynomial.eval (inverseGraph a) (projection i)) exceptional ≠ 0
  cover : ∀ a : G, MvPolynomial.eval (inverseGraph a) separator ≠ 0 →
    MvPolynomial.eval (fun i => MvPolynomial.eval (inverseGraph a) (projection i)) exceptional ≠ 0 →
      ∃ j, fiber (fun i => MvPolynomial.eval (inverseGraph a) (projection i)) j = a
  distinct : ∀ z, MvPolynomial.eval z exceptional ≠ 0 →
    Function.Injective (fun j => MvPolynomial.eval (inverseGraph (fiber z j)) argument)
  branches : ∀ z, MvPolynomial.eval z exceptional ≠ 0 →
    ∃ U : Set (Fin dimension → ℂ), IsOpen U ∧ z ∈ U ∧
      ∃ F : Fin degree → (Fin dimension → ℂ) → G,
        (∀ j, AnalyticOnNhd ℂ (fun y => inverseGraph (F j y)) U) ∧
        ∀ y ∈ U, ∃ e : Fin degree ≃ Fin degree, ∀ j, F j y = fiber y (e j)
  growth : ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, MvPolynomial.eval z exceptional ≠ 0 →
    ∀ j, max (∑ i, ‖inverseGraph (fiber z j) i‖)
      ‖MvPolynomial.eval (inverseGraph (fiber z j)) argument‖ ≤ C * (1 + ∑ i, ‖z i‖) ^ N

theorem analyticOnBranch {n m : ℕ} {G : Subgroup (ComplexGL n)}
    (f : G → ℂ) (hf : IsHolomorphic f) (branch : (Fin m → ℂ) → G) (z : Fin m → ℂ)
    (hb : AnalyticAt ℂ (fun y => inverseGraph (branch y)) z) :
    AnalyticAt ℂ (fun y => f (branch y)) z := by
  let proj : (Sum (Index n) (Index n) → ℂ) →L[ℂ] (Index n → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (.inl i)
  have hc : AnalyticAt ℂ (fun t => matrixCoordinates (branch t).val.val) z :=
    (proj.analyticAt _).comp hb
  obtain ⟨U, hU, hz, F, hF, heq⟩ := hf (branch z)
  have ha := AnalyticAt.comp (g := F) (f := fun t => matrixCoordinates (branch t).val.val) (hF _ hz) hc
  apply ha.congr
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)] with y hy
  exact heq (branch y) hy

theorem graphEntryNormBound {n : ℕ} {G : Subgroup (ComplexGL n)} (x : G) :
    max (entryNorm x.val.val) (entryNorm (x.val⁻¹).val) ≤ ∑ i, ‖inverseGraph x i‖ := by
  rw [Fintype.sum_sum_type]
  change _ ≤ entryNorm x.val.val + entryNorm (x.val⁻¹).val
  exact max_le (le_add_of_nonneg_right (entryNormNonneg _))
    (le_add_of_nonneg_left (entryNormNonneg _))

theorem polynomialTrace {n : ℕ} {G : Subgroup (ComplexGL n)} (M : FiniteProjection G)
    (f : G → ℂ) (hf : IsHolomorphic f) (hg : HasPolynomialGrowth f) (k : ℕ) :
    ∃ p : MvPolynomial (Fin M.dimension) ℂ, ∀ z,
      MvPolynomial.eval z M.exceptional ≠ 0 →
        (∑ j, f (M.fiber z j) * MvPolynomial.eval (inverseGraph (M.fiber z j)) M.argument ^ k) =
          MvPolynomial.eval z p := by
  let trace (z : Fin M.dimension → ℂ) :=
    ∑ j, f (M.fiber z j) * MvPolynomial.eval (inverseGraph (M.fiber z j)) M.argument ^ k
  have ht : AnalyticOnNhd ℂ trace {z | MvPolynomial.eval z M.exceptional ≠ 0} := by
    intro z hz
    obtain ⟨U, hU, hzU, F, hF, hr⟩ := M.branches z hz
    have han (j : Fin M.degree) : AnalyticAt ℂ
        (fun y => f (F j y) * MvPolynomial.eval (inverseGraph (F j y)) M.argument ^ k) z :=
      (analyticOnBranch f hf (F j) z (hF j z hzU)).fun_mul
        (((analyticEval M.argument _).comp (hF j z hzU)).fun_pow k)
    have hsum : AnalyticAt ℂ (fun y =>
        ∑ j, f (F j y) * MvPolynomial.eval (inverseGraph (F j y)) M.argument ^ k) z := by
      convert Finset.univ.analyticAt_sum (fun j _ => han j) using 1
      funext y
      simp only [Finset.sum_apply]
    apply hsum.congr
    filter_upwards [hU.mem_nhds hzU] with y hy
    obtain ⟨e, he⟩ := hr y hy
    simp only [trace, he]
    exact Equiv.sum_comp e (fun j => f (M.fiber y j) *
      MvPolynomial.eval (inverseGraph (M.fiber y j)) M.argument ^ k)
  obtain ⟨N, C, hC, hbound⟩ := hg
  obtain ⟨N', C', hC', hM⟩ := M.growth
  apply growthOnPrincipal M.exceptional trace ht (N' * (N + k))
    ((M.degree : ℝ) * (C * C' ^ (N + k))) (by positivity)
  intro z hz
  let W := C' * (1 + ∑ i, ‖z i‖) ^ N'
  have hW : 0 ≤ W := by positivity
  have hterm (j : Fin M.degree) :
      ‖f (M.fiber z j) * MvPolynomial.eval (inverseGraph (M.fiber z j)) M.argument ^ k‖ ≤
        C * W ^ (N + k) := by
    let x := M.fiber z j
    have h1 : max (entryNorm x.val.val) (entryNorm (x.val⁻¹).val) ≤ W :=
      (graphEntryNormBound x).trans ((le_max_left _ _).trans (hM z hz j))
    have h2 : ‖MvPolynomial.eval (inverseGraph x) M.argument‖ ≤ W :=
      (le_max_right _ _).trans (hM z hz j)
    have h3 := (hbound x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ((entryNormNonneg _).trans (le_max_left _ _)) h1 _) hC)
    rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
    exact mul_le_mul h3 (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (by positivity)
  calc
    ‖trace z‖ ≤ ∑ j, ‖f (M.fiber z j) *
        MvPolynomial.eval (inverseGraph (M.fiber z j)) M.argument ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin M.degree, C * W ^ (N + k) := Finset.sum_le_sum fun j _ => hterm j
    _ = _ := by simp [W, mul_pow, pow_mul, mul_assoc]

theorem bindEval {ι κ : Type*} (z : κ → ℂ) (p : MvPolynomial ι ℂ)
    (q : ι → MvPolynomial κ ℂ) :
    MvPolynomial.eval z (MvPolynomial.bind₁ q p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (q i)) p := by
  simp only [← MvPolynomial.aeval_eq_eval]
  change ((MvPolynomial.aeval z).comp (MvPolynomial.bind₁ q)) p =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (q i)) p
  apply congrArg (fun h : MvPolynomial ι ℂ →ₐ[ℂ] ℂ => h p)
  apply MvPolynomial.algHom_ext
  intro i
  simp

theorem vandermondeReconstruct {m : ℕ} (u b : Fin m → ℂ)
    (hu : Function.Injective u) :
    let V := Matrix.vandermonde u
    let T := V.transpose * V
    V.mulVec (T.adjugate.mulVec (V.transpose.mulVec b)) = T.det • b := by
  intro V T
  have hd : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hu)
  let c := V⁻¹.mulVec b
  have hc : V.mulVec c = b := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  have hT : T.mulVec c = V.transpose.mulVec b := by
    change (V.transpose * V).mulVec c = _
    rw [← Matrix.mulVec_mulVec, hc]
  rw [← hT, Matrix.mulVec_mulVec c T.adjugate T, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, hc]

theorem projectionDenominator {n : ℕ} {G : Subgroup (ComplexGL n)}
    (M : FiniteProjection G) :
    ∃ (d : MvPolynomial (Sum (Index n) (Index n)) ℂ) (a : G),
      MvPolynomial.eval (inverseGraph a) d ≠ 0 ∧
      ∀ f : G → ℂ, IsHolomorphic f → HasPolynomialGrowth f →
        ∃ p : MvPolynomial (Sum (Index n) (Index n)) ℂ, ∀ x : G,
          MvPolynomial.eval (inverseGraph x) d * f x = MvPolynomial.eval (inverseGraph x) p := by
  classical
  let pr (x : G) (i : Fin M.dimension) := MvPolynomial.eval (inverseGraph x) (M.projection i)
  let u (z : Fin M.dimension → ℂ) (j : Fin M.degree) :=
    MvPolynomial.eval (inverseGraph (M.fiber z j)) M.argument
  let V (z : Fin M.dimension → ℂ) := Matrix.vandermonde (u z)
  let T (z : Fin M.dimension → ℂ) := (V z).transpose * V z
  have hOne : IsHolomorphic (G := G) (fun _ => 1) := by
    intro x
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ => 1,
      fun _ _ => analyticAt_const, fun _ _ => rfl⟩
  have hOneGrowth : HasPolynomialGrowth (G := G) (fun _ => 1) :=
    ⟨0, 1, zero_le_one, fun _ => by simp⟩
  have hex (i j : Fin M.degree) :
      ∃ p : MvPolynomial (Fin M.dimension) ℂ, ∀ z, MvPolynomial.eval z M.exceptional ≠ 0 →
        T z i j = MvPolynomial.eval z p := by
    obtain ⟨p, hp⟩ := polynomialTrace M (fun _ => 1) hOne hOneGrowth (i.val + j.val)
    exact ⟨p, fun z hz => by
      simpa only [T, V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
        pow_add, one_mul, u] using hp z hz⟩
  choose entries hB using hex
  let B : Matrix (Fin M.degree) (Fin M.degree) (MvPolynomial (Fin M.dimension) ℂ) := entries
  have hevalB (z : Fin M.dimension → ℂ) (hz : MvPolynomial.eval z M.exceptional ≠ 0) :
      (MvPolynomial.eval z).mapMatrix B = T z := by
    apply Matrix.ext
    intro i j
    exact (hB i j z hz).symm
  have hdet (z : Fin M.dimension → ℂ) (hz : MvPolynomial.eval z M.exceptional ≠ 0) :
      MvPolynomial.eval z B.det ≠ 0 := by
    rw [RingHom.map_det, hevalB z hz, show T z = (V z).transpose * V z from rfl,
      Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr (M.distinct z hz))
      (Matrix.det_vandermonde_ne_zero_iff.mpr (M.distinct z hz))
  let pull (p : MvPolynomial (Fin M.dimension) ℂ) := MvPolynomial.bind₁ M.projection p
  let d := M.separator * pull M.exceptional * pull B.det
  have heval (x : G) (p : MvPolynomial (Fin M.dimension) ℂ) :
      MvPolynomial.eval (inverseGraph x) (pull p) = MvPolynomial.eval (pr x) p :=
    bindEval _ p _
  obtain ⟨a, ha₁, ha₂⟩ := M.witness
  refine ⟨d, a, ?_, ?_⟩
  · simpa only [d, map_mul, heval] using mul_ne_zero (mul_ne_zero ha₁ ha₂) (hdet _ ha₂)
  · intro f hf hg
    let b (z : Fin M.dimension → ℂ) (j : Fin M.degree) := f (M.fiber z j)
    let w (z : Fin M.dimension → ℂ) := (V z).transpose.mulVec (b z)
    have hQ (j : Fin M.degree) :
        ∃ p : MvPolynomial (Fin M.dimension) ℂ, ∀ z, MvPolynomial.eval z M.exceptional ≠ 0 →
          w z j = MvPolynomial.eval z p := by
      obtain ⟨p, hp⟩ := polynomialTrace M f hf hg j.val
      exact ⟨p, fun z hz => by
        simpa only [w, V, b, Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.transpose_apply,
          Matrix.vandermonde_apply, mul_comm, u] using hp z hz⟩
    choose Q hQ using hQ
    let p := M.separator * pull M.exceptional *
      ∑ j : Fin M.degree, pull (B.adjugate.mulVec Q j) * M.argument ^ j.val
    refine ⟨p, fun x => ?_⟩
    simp only [d, p, map_mul, map_sum, map_pow, heval]
    by_cases h₁ : MvPolynomial.eval (inverseGraph x) M.separator = 0
    · simp [h₁]
    by_cases h₂ : MvPolynomial.eval (pr x) M.exceptional = 0
    · simp [h₂]
    let z := pr x
    obtain ⟨j, hj⟩ := M.cover x h₁ h₂
    have H := congrFun (vandermondeReconstruct (u z) (b z) (M.distinct z h₂)) j
    change (V z).mulVec ((T z).adjugate.mulVec (w z)) j = ((T z).det • b z) j at H
    have hRow (a' : Fin M.degree → ℂ) : (V z).mulVec a' j =
        ∑ k, u z j ^ k.val * a' k := by
      simp only [V, Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.vandermonde_apply]
    rw [hRow] at H
    change (∑ k, u z j ^ k.val * ((T z).adjugate.mulVec (w z)) k) =
      (T z).det * b z j at H
    have hu : u z j = MvPolynomial.eval (inverseGraph x) M.argument :=
      congrArg (fun y : G => MvPolynomial.eval (inverseGraph y) M.argument) hj
    have hb : b z j = f x := congrArg f hj
    rw [hu, hb] at H
    have hcoef (k : Fin M.degree) :
        MvPolynomial.eval z (B.adjugate.mulVec Q k) = (T z).adjugate.mulVec (w z) k := by
      rw [RingHom.map_mulVec]
      have hA := (MvPolynomial.eval z).map_adjugate B
      rw [hevalB z h₂] at hA
      rw [← RingHom.mapMatrix_apply, hA]
      congr 1
      funext i
      exact (hQ i z h₂).symm
    rw [RingHom.map_det, hevalB (pr x) h₂, mul_assoc]
    congr 1
    rw [← H]
    apply Finset.sum_congr rfl
    intro k _
    rw [hcoef k, mul_comm]

theorem polynomialNormGrowth {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ z, ‖MvPolynomial.eval z p‖ ≤ C * (1 + ∑ i, ‖z i‖) ^ N := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, ‖a‖, norm_nonneg _, fun z => by simp⟩
  | add p q hp hq =>
      obtain ⟨N, C, hC, hp⟩ := hp
      obtain ⟨M, D, hD, hq⟩ := hq
      refine ⟨N + M, C + D, add_nonneg hC hD, fun z => ?_⟩
      have hbase : 1 ≤ 1 + ∑ i, ‖z i‖ := le_add_of_nonneg_right (by positivity)
      rw [map_add, add_mul]
      apply (norm_add_le _ _).trans
      exact add_le_add
        ((hp z).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hbase (Nat.le_add_right _ _)) hC))
        ((hq z).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hbase (Nat.le_add_left _ _)) hD))
  | mul_X p i hp =>
      obtain ⟨N, C, hC, hp⟩ := hp
      refine ⟨N + 1, C, hC, fun z => ?_⟩
      have hi : ‖z i‖ ≤ ∑ j, ‖z j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (z j)) (Finset.mem_univ _)
      rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul (hp z) (hi.trans (le_add_of_nonneg_left zero_le_one))
        (norm_nonneg _) (by positivity)

theorem polynomialNormSumGrowth {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → MvPolynomial ι ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ z, (∑ j, ‖MvPolynomial.eval z (p j)‖) ≤ C * (1 + ∑ i, ‖z i‖) ^ N := by
  classical
  choose N C hC hp using fun j => polynomialNormGrowth (p j)
  refine ⟨∑ j, N j, ∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun z => ?_⟩
  have hbase : 1 ≤ 1 + ∑ i, ‖z i‖ := le_add_of_nonneg_right (by positivity)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  exact (hp j z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hbase (Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) hj)) (hC j))

theorem entryNormSmul {n : ℕ} (a : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    entryNorm (a • A) = ‖a‖ * entryNorm A := by
  change (∑ ij : Index n, ‖a * matrixCoordinates A ij‖) = _
  simp only [norm_mul, entryNorm, Finset.mul_sum]

theorem fullGroup {n : ℕ} (f : (⊤ : Subgroup (ComplexGL n)) → ℂ)
    (hf : IsHolomorphic f) (hg : HasPolynomialGrowth f) :
    ∃ q : MvPolynomial (Index n) ℂ, ∃ k : ℕ,
      ∀ x : (⊤ : Subgroup (ComplexGL n)),
        f x = MvPolynomial.eval (matrixCoordinates x.val.val) q / x.val.val.det ^ k := by
  classical
  let X : Matrix (Fin n) (Fin n) (MvPolynomial (Index n) ℂ) :=
    fun i j => MvPolynomial.X (i, j)
  let D := X.det
  let A (z : Index n → ℂ) : Matrix (Fin n) (Fin n) ℂ := fun i j => z (i, j)
  have heA (z : Index n → ℂ) : (MvPolynomial.eval z).mapMatrix X = A z := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.eval_X (i, j)
  have heD (z : Index n → ℂ) : MvPolynomial.eval z D = (A z).det := by
    rw [show D = X.det from rfl, RingHom.map_det, heA]
  let g (z : Index n → ℂ) (hz : MvPolynomial.eval z D ≠ 0) :
      (⊤ : Subgroup (ComplexGL n)) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (A z) (heD z ▸ hz), Subgroup.mem_top _⟩
  have hcoords (z : Index n → ℂ) (hz : MvPolynomial.eval z D ≠ 0) :
      matrixCoordinates (g z hz).val.val = z := by
    funext ij
    rcases ij with ⟨i, j⟩
    rfl
  let good := {z : Index n → ℂ | MvPolynomial.eval z D ≠ 0}
  have hopen : IsOpen good := by
    have hz : IsOpen ({0} : Set ℂ)ᶜ := isOpen_compl_singleton
    exact hz.preimage (continuous_iff_continuousAt.mpr fun z => (analyticEval D z).continuousAt)
  obtain ⟨N, C, hC, hbound⟩ := hg
  let F (z : Index n → ℂ) : ℂ :=
    if hz : MvPolynomial.eval z D ≠ 0 then MvPolynomial.eval z D ^ N * f (g z hz) else 0
  have hF (z : Index n → ℂ) (hz : MvPolynomial.eval z D ≠ 0) :
      F z = MvPolynomial.eval z D ^ N * f (g z hz) := dif_pos hz
  have hfan : AnalyticOnNhd ℂ F good := by
    intro z hz
    obtain ⟨U, hU, hzu, V, hV, hVr⟩ := hf (g z hz)
    have hzu' : z ∈ U := by simpa only [hcoords] using hzu
    apply (((analyticEval D z).fun_pow N).fun_mul (hV z hzu')).congr
    filter_upwards [hopen.mem_nhds hz, hU.mem_nhds hzu'] with y hy hyu
    have hyv := hVr (g y hy) (by simpa only [hcoords] using hyu)
    rw [hcoords y hy] at hyv
    rw [hF y hy, hyv]
  let P : Sum (Index n) (Index n) → MvPolynomial (Index n) ℂ := Sum.elim
    (fun ij => D * MvPolynomial.X ij) (fun ij => X.adjugate ij.1 ij.2)
  obtain ⟨L, B, hB, hPB⟩ := polynomialNormSumGrowth P
  have hfgrowth (z : Index n → ℂ) (hz : MvPolynomial.eval z D ≠ 0) :
      ‖F z‖ ≤ C * B ^ N * (1 + ∑ i, ‖z i‖) ^ (L * N) := by
    let x := g z hz
    have hmat : x.val.val = A z := rfl
    have hadj : MvPolynomial.eval z D • (x.val⁻¹).val = (A z).adjugate := by
      have hinv : (x.val⁻¹).val * A z = 1 := x.val.inv_val
      calc
        MvPolynomial.eval z D • (x.val⁻¹).val =
            (x.val⁻¹).val * ((A z).det • 1) := by rw [heD]; simp
        _ = (x.val⁻¹).val * (A z * (A z).adjugate) := by rw [Matrix.mul_adjugate]
        _ = (A z).adjugate := by rw [← mul_assoc, hinv, one_mul]
    have hPA :
        (∑ ij : Index n, ‖MvPolynomial.eval z (P (.inl ij))‖) =
          ‖MvPolynomial.eval z D‖ * entryNorm (A z) := by
      simp only [P, Sum.elim_inl, map_mul, MvPolynomial.eval_X, norm_mul, entryNorm, Finset.mul_sum]
      rfl
    have hPB' :
        (∑ ij : Index n, ‖MvPolynomial.eval z (P (.inr ij))‖) =
          ‖MvPolynomial.eval z D‖ * entryNorm (x.val⁻¹).val := by
      rw [← entryNormSmul, hadj]
      have hmap := (MvPolynomial.eval z).map_adjugate X
      rw [heA] at hmap
      unfold entryNorm
      apply Finset.sum_congr rfl
      intro ij _
      exact congrArg norm (congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M ij.1 ij.2) hmap)
    have hsum := hPB z
    rw [Fintype.sum_sum_type, hPA, hPB'] at hsum
    let Y := max (entryNorm x.val.val) (entryNorm (x.val⁻¹).val)
    have hY : ‖MvPolynomial.eval z D‖ * Y ≤ B * (1 + ∑ i, ‖z i‖) ^ L := by
      apply le_trans _ hsum
      dsimp [Y]
      rw [hmat]
      by_cases h : entryNorm (A z) ≤ entryNorm (x.val⁻¹).val
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (entryNormNonneg _))
      · rw [max_eq_left (le_of_not_ge h)]
        exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (entryNormNonneg _))
    rw [hF z hz, norm_mul, norm_pow]
    calc
      _ ≤ ‖MvPolynomial.eval z D‖ ^ N * (C * Y ^ N) :=
        mul_le_mul_of_nonneg_left (hbound x) (by positivity)
      _ = C * (‖MvPolynomial.eval z D‖ * Y) ^ N := by rw [mul_pow]; ring
      _ ≤ C * (B * (1 + ∑ i, ‖z i‖) ^ L) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg (norm_nonneg _) ((entryNormNonneg _).trans (le_max_left _ _))) hY _) hC
      _ = _ := by rw [mul_pow, pow_mul, mul_assoc]
  obtain ⟨q, hq⟩ := growthOnPrincipal D F hfan (L * N) (C * B ^ N) (by positivity) hfgrowth
  refine ⟨q, N, fun x => ?_⟩
  let z := matrixCoordinates x.val.val
  have hd : MvPolynomial.eval z D = x.val.val.det := heD z
  have hdet : x.val.val.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse x.val.inv_val
  have hz : MvPolynomial.eval z D ≠ 0 := hd.symm ▸ hdet
  have hx : g z hz = x := by
    apply Subtype.ext
    apply Units.ext
    rfl
  have hqz := hq z hz
  rw [hF z hz, hd, hx] at hqz
  apply (eq_div_iff (pow_ne_zero _ hdet)).2
  exact (mul_comm _ _).trans hqz

theorem selectPrimeComponent {ι : Type*} [Finite ι] (J : Ideal (MvPolynomial ι ℂ))
    (hJ : J ≠ ⊤) :
    ∃ (I : Ideal (MvPolynomial ι ℂ)) (d : MvPolynomial ι ℂ), I.IsPrime ∧
      MvPolynomial.zeroLocus ℂ I ⊆ MvPolynomial.zeroLocus ℂ J ∧
      (∃ z ∈ MvPolynomial.zeroLocus ℂ I, MvPolynomial.eval z d ≠ 0) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ J, MvPolynomial.eval z d ≠ 0 →
        z ∈ MvPolynomial.zeroLocus ℂ I := by
  classical
  obtain ⟨⟨I, hI⟩⟩ := Ideal.nonempty_minimalPrimes hJ
  have hIp : I.IsPrime := hI.1.1
  have hJI : J ≤ I := hI.1.2
  let S := (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial ι ℂ) J).toFinset.erase I
  have hS (K : S) : ∃ p : MvPolynomial ι ℂ, p ∈ (K : Ideal (MvPolynomial ι ℂ)) ∧ p ∉ I := by
    have hKne := (Finset.mem_erase.mp K.property).1
    have hK := (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial ι ℂ) J).mem_toFinset.mp
      (Finset.mem_erase.mp K.property).2
    by_contra! h
    have hle : (K : Ideal (MvPolynomial ι ℂ)) ≤ I := h
    have hle' : I ≤ (K : Ideal (MvPolynomial ι ℂ)) := hI.2 hK.1 hle
    exact hKne (le_antisymm hle hle')
  let p (K : S) : MvPolynomial ι ℂ := Classical.choose (hS K)
  let d : MvPolynomial ι ℂ := ∏ K : S, p K
  have hdI : d ∉ I := by
    have : I.IsPrime := hIp
    intro hd
    obtain ⟨K, _, hK⟩ := Ideal.IsPrime.prod_mem_iff.mp hd
    exact (Classical.choose_spec (hS K)).2 hK
  have hdk (K : Ideal (MvPolynomial ι ℂ)) (hK : K ∈ J.minimalPrimes) (hKI : K ≠ I) : d ∈ K := by
    have hKS : K ∈ S := Finset.mem_erase.mpr
      ⟨hKI, (Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial ι ℂ) J).mem_toFinset.mpr hK⟩
    exact K.prod_mem (Finset.mem_univ (⟨K, hKS⟩ : S)) (Classical.choose_spec (hS ⟨K, hKS⟩)).1
  refine ⟨I, d, hIp, ?_, ?_, ?_⟩
  · intro z hz p hp
    exact hz p (hJI hp)
  · by_contra! h
    apply hdI
    rw [← hIp.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    rw [MvPolynomial.aeval_eq_eval]
    exact h z hz
  · intro z hz hdz
    let K := RingHom.ker (MvPolynomial.eval z)
    have hJK : J ≤ K := by
      intro p hp
      exact RingHom.mem_ker.mpr (by simpa only [MvPolynomial.aeval_eq_eval] using hz p hp)
    have : K.IsPrime := RingHom.ker_isPrime (MvPolynomial.eval z)
    obtain ⟨L, hL, hLK⟩ := Ideal.exists_minimalPrimes_le hJK
    have hLI : L = I := by
      by_contra h
      exact hdz (RingHom.mem_ker.mp (hLK (hdk L hL h)))
    intro p hp
    rw [MvPolynomial.aeval_eq_eval]
    exact RingHom.mem_ker.mp (hLK (hLI.symm ▸ hp))


end OMA.Mo428421


open Algebra Polynomial IntermediateField
open scoped nonZeroDivisors

namespace OMA.Mo428421

section Algebra

variable (R A : Type*) [CommRing R] [CommRing A] [IsDomain R] [IsDomain A]
  [Algebra R A] [IsIntegrallyClosed R] [CharZero R] [Module.Finite R A]

omit [IsIntegrallyClosed R] in
theorem commonPolynomialDenominator {J : Type*} [Fintype J] (f : J → (FractionRing R)[X]) :
    ∃ (d : R), d ≠ 0 ∧ ∃ q : J → R[X], ∀ j,
      (q j).map (algebraMap R (FractionRing R)) = C (algebraMap R (FractionRing R) d) * f j := by
  classical
  choose b hb hrel using fun j => IsLocalization.integerNormalization_spec R⁰ (f j)
  let d : R := ∏ i, b i
  have hn (i : J) : b i ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (hb i)
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun i _ => hn i), fun j =>
    C (∏ i ∈ Finset.univ.erase j, b i) * IsLocalization.integerNormalization R⁰ (f j), ?_⟩
  intro j
  have hprod : (∏ i ∈ Finset.univ.erase j, b i) * b j = d :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ _)
  rw [Polynomial.map_mul, Polynomial.map_C, hrel, Algebra.smul_def]
  change C (algebraMap R (FractionRing R) (∏ i ∈ Finset.univ.erase j, b i)) *
    (C (algebraMap R (FractionRing R) (b j)) * f j) = _
  rw [← mul_assoc, ← Polynomial.C_mul, ← map_mul, hprod]

structure MonogenicData {J : Type*} (g : J → A) where
  generator : A
  relation : R[X]
  monic : relation.Monic
  root : Polynomial.aeval generator relation = 0
  kernel : ∀ q : R[X], Polynomial.aeval generator q = 0 → relation ∣ q
  denominator : R
  denominator_ne_zero : denominator ≠ 0
  numerators : J → R[X]
  coordinate : ∀ j, Polynomial.aeval generator (numerators j) = algebraMap R A denominator * g j
  coprime : ∃ U V : R[X], U * relation + V * relation.derivative = C denominator

theorem finiteDomainMonogenicData {J : Type*} [Fintype J] (g : J → A)
    (hinj : Function.Injective (algebraMap R A)) : Nonempty (MonogenicData R A g) := by
  classical
  let K := FractionRing R
  let M := Algebra.algebraMapSubmonoid A R⁰
  let L := Localization M
  have hM : M ≤ A⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).2
      (mem_nonZeroDivisors_iff_ne_zero.mp hr))
  let : IsDomain L := IsLocalization.isDomain_localization hM
  let : Field L := (isField_of_isIntegral_of_isField' (R := K) (S := L)
    (Field.toIsField K)).toField
  let : CharZero K := charZero_of_injective_ringHom (IsFractionRing.injective R K)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj M α
  obtain ⟨d, hd, hdb⟩ := b.property
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hdK : algebraMap R K d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hd0
  have ha : algebraMap A L a = algebraMap K L (algebraMap R K d) * α := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R A L, hdb]
    exact hab.symm.trans (mul_comm _ _)
  let β := algebraMap A L a
  have hβ : K⟮β⟯ = ⊤ := by
    apply top_unique
    rw [← hα, IntermediateField.adjoin_simple_le_iff]
    have h := IntermediateField.mul_mem K⟮β⟯ (IntermediateField.algebraMap_mem _ (algebraMap R K d)⁻¹)
      (IntermediateField.mem_adjoin_simple_self K β)
    change algebraMap K L ((algebraMap R K d)⁻¹) * (algebraMap A L a) ∈ K⟮β⟯ at h
    simpa only [ha, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdK, map_one, one_mul] using h
  have haInt : IsIntegral R a := IsIntegral.of_finite R a
  have hβInt : IsIntegral K β := IsIntegral.of_finite K β
  let P := minpoly R a
  have hP : P.Monic := minpoly.monic haInt
  have hPK : minpoly K β = P.map (algebraMap R K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions K L haInt
  have hg (j : J) : ∃ q : K[X], Polynomial.aeval β q = algebraMap A L (g j) := by
    have hm : algebraMap A L (g j) ∈ Algebra.adjoin K {β} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβInt.isAlgebraic, hβ]
      trivial
    rwa [Algebra.adjoin_singleton_eq_range_aeval] at hm
  choose c hc using hg
  have hsep : (minpoly K β).Separable := (minpoly.irreducible hβInt).separable
  obtain ⟨u,v,huv⟩ := hsep
  let family : J ⊕ Bool → K[X] := Sum.elim c (fun b => if b then u else v)
  obtain ⟨D, hD, Q, hQ⟩ := commonPolynomialDenominator R family
  refine ⟨{
    generator := a
    relation := P
    monic := hP
    root := minpoly.aeval _ _
    denominator := D
    denominator_ne_zero := hD
    numerators := fun j => Q (.inl j)
    kernel := ?_
    coordinate := ?_
    coprime := ?_ }⟩
  · intro q hq
    apply (Polynomial.map_dvd_map _ (IsFractionRing.injective R K) hP).mp
    rw [← hPK, minpoly.dvd_iff, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, hq, map_zero]
  · intro j
    apply IsLocalization.injective L hM
    rw [map_mul, ← IsScalarTower.algebraMap_apply R A L, IsScalarTower.algebraMap_apply R K L,
      ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap K, hQ (.inl j),
      map_mul, Polynomial.aeval_C]
    change algebraMap K L (algebraMap R K D) * Polynomial.aeval β (c j) = _
    rw [hc]
  · refine ⟨Q (.inr true), Q (.inr false), ?_⟩
    apply Polynomial.map_injective _ (IsFractionRing.injective R K)
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map, ← hPK, Polynomial.map_C,
      hQ (.inr true), hQ (.inr false)]
    change (C (algebraMap R K D) * u) * minpoly K β +
      (C (algebraMap R K D) * v) * (minpoly K β).derivative = C (algebraMap R K D)
    rw [mul_assoc, mul_assoc, ← mul_add, huv, mul_one]

end Algebra

end OMA.Mo428421


open Filter Set Polynomial
open scoped Topology ContDiff

namespace OMA.Mo428421

theorem scalarAnalyticImplicit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {q : V × ℂ → ℂ} {b : V} {a : ℂ}
    (hAnalytic : AnalyticAt ℂ q (b, a)) (hRoot : q (b, a) = 0)
    (hSimple : deriv (fun z => q (b, z)) a ≠ 0) :
    ∃ f : V → ℂ, f b = a ∧ AnalyticAt ℂ f b ∧ ∀ᶠ x in 𝓝 b, q (x, f x) = 0 := by
  let L : ℂ →L[ℂ] ℂ := fderiv ℂ q (b,a) ∘L ContinuousLinearMap.inr ℂ V ℂ
  have hD : HasFDerivAt (fun z : ℂ => q (b, z)) L a :=
    hAnalytic.differentiableAt.hasFDerivAt.comp a (hasFDerivAt_prodMk_right b a)
  have hL : L 1 ≠ 0 := hD.hasDerivAt.deriv ▸ hSimple
  let e : ℂ ≃L[ℂ] ℂ := .unitsEquivAut ℂ (Units.mk0 (L 1) hL)
  have he : (e : ℂ →L[ℂ] ℂ) = L := by
    apply ContinuousLinearMap.ext
    intro x
    have h := L.map_smul x (1 : ℂ)
    simpa [e, smul_eq_mul, mul_comm] using h.symm
  have hInv : L.IsInvertible := ⟨e, he⟩
  have hc : ContDiffAt ℂ ω q (b,a) := hAnalytic.contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨hc.implicitFunction hω hInv, hc.implicitFunction_apply_self hω hInv,
    (hc.contDiffAt_implicitFunction hω hInv).analyticAt, ?_⟩
  simpa only [hRoot] using hc.eventually_apply_implicitFunction hω hInv

private theorem analyticSpecializedEval {m : ℕ} (p : Polynomial (MvPolynomial (Fin m) ℂ))
    (u : (Fin m → ℂ) × ℂ) :
    AnalyticAt ℂ (fun v => (p.map (MvPolynomial.eval v.1)).eval v.2) u := by
  have hcoeff (k : ℕ) : AnalyticAt ℂ (fun v : (Fin m → ℂ) × ℂ =>
      MvPolynomial.eval v.1 (p.coeff k)) u :=
    (analyticEval (p.coeff k) u.1).comp ((ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ).analyticAt u)
  have hz : AnalyticAt ℂ (fun v : (Fin m → ℂ) × ℂ => v.2) u :=
    (ContinuousLinearMap.snd ℂ (Fin m → ℂ) ℂ).analyticAt u
  have hsum (v : (Fin m → ℂ) × ℂ) :
      (p.map (MvPolynomial.eval v.1)).eval v.2 =
        ∑ k ∈ Finset.range (p.natDegree + 1), MvPolynomial.eval v.1 (p.coeff k) * v.2 ^ k := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  simp only [hsum]
  exact Finset.analyticAt_fun_sum _ (fun k _ => (hcoeff k).fun_mul (hz.fun_pow k))

theorem specializedRoot {m : ℕ} (p : Polynomial (MvPolynomial (Fin m) ℂ))
    (t : Fin m → ℂ) (a : ℂ)
    (hr : (p.map (MvPolynomial.eval t)).IsRoot a)
    (hs : ((p.map (MvPolynomial.eval t)).derivative).eval a ≠ 0) :
    ∃ f : (Fin m → ℂ) → ℂ, f t = a ∧ AnalyticAt ℂ f t ∧
      ∀ᶠ x in 𝓝 t, (p.map (MvPolynomial.eval x)).IsRoot (f x) := by
  have hder : deriv (fun z : ℂ => (p.map (MvPolynomial.eval t)).eval z) a =
      ((p.map (MvPolynomial.eval t)).derivative).eval a := by
    exact ((p.map (MvPolynomial.eval t)).hasDerivAt a).deriv
  exact scalarAnalyticImplicit (analyticSpecializedEval p (t,a)) hr (hder.symm ▸ hs)

end OMA.Mo428421


open Polynomial Filter Set
open scoped Topology

namespace OMA.Mo428421

private lemma awayLift_invSelf {T E : Type*} [CommRing T] [Field E]
    {x : T} (g : T →+* E) (hx : g x ≠ 0) :
    IsLocalization.Away.lift (S := Localization.Away x) x (g := g)
      (isUnit_iff_ne_zero.mpr hx) (IsLocalization.Away.invSelf x) = (g x)⁻¹ := by
  apply mul_left_cancel₀ hx
  rw [mul_inv_cancel₀ hx]
  have h := congrArg (IsLocalization.Away.lift (S := Localization.Away x) x (g := g)
      (isUnit_iff_ne_zero.mpr hx))
    (IsLocalization.Away.mul_invSelf (S := Localization.Away x) x)
  simpa only [map_mul, IsLocalization.Away.lift_eq, map_one] using h

structure ExplicitFiberModel {ι : Type*} [Fintype ι] {m : ℕ}
    (I : Ideal (MvPolynomial ι ℂ)) (projection : Fin m → MvPolynomial ι ℂ) where
  relation : Polynomial (MvPolynomial (Fin m) ℂ)
  monic : relation.Monic
  argument : MvPolynomial ι ℂ
  exceptional : MvPolynomial (Fin m) ℂ
  exceptional_ne_zero : exceptional ≠ 0
  coord : (Fin m → ℂ) × ℂ → ι → ℂ
  analyticCoord : ∀ t z, MvPolynomial.eval t exceptional ≠ 0 → AnalyticAt ℂ coord (t,z)
  separable : ∀ t, MvPolynomial.eval t exceptional ≠ 0 →
    (relation.map (MvPolynomial.eval t)).Separable
  point : ∀ t z, MvPolynomial.eval t exceptional ≠ 0 →
    (relation.map (MvPolynomial.eval t)).IsRoot z →
    coord (t,z) ∈ MvPolynomial.zeroLocus ℂ I ∧
      (∀ i, MvPolynomial.eval (coord (t,z)) (projection i) = t i) ∧
      MvPolynomial.eval (coord (t,z)) argument = z
  recover : ∀ y ∈ MvPolynomial.zeroLocus ℂ I,
    let t := fun i => MvPolynomial.eval y (projection i)
    let z := MvPolynomial.eval y argument
    MvPolynomial.eval t exceptional ≠ 0 →
      (relation.map (MvPolynomial.eval t)).IsRoot z ∧ coord (t,z) = y

set_option maxHeartbeats 500000 in
private theorem explicitFiberModelFromData {ι : Type*} [Fintype ι] {m : ℕ}
    (I : Ideal (MvPolynomial ι ℂ)) [I.IsPrime]
    (projection : Fin m → MvPolynomial ι ℂ)
    [Algebra (MvPolynomial (Fin m) ℂ) (MvPolynomial ι ℂ ⧸ I)]
    (hbase : algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial ι ℂ ⧸ I) =
      ((Ideal.Quotient.mkₐ ℂ I).comp (MvPolynomial.aeval projection)).toRingHom)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin m) ℂ) (MvPolynomial ι ℂ ⧸ I)))
    (data : MonogenicData (MvPolynomial (Fin m) ℂ) (MvPolynomial ι ℂ ⧸ I)
      (fun i : ι => Ideal.Quotient.mk I (MvPolynomial.X i))) :
    Nonempty (ExplicitFiberModel I projection) := by
  classical
  let B := MvPolynomial (Fin m) ℂ
  let A := MvPolynomial ι ℂ ⧸ I
  let V := Fin m → ℂ
  let a := data.generator
  let P := data.relation
  let d := data.denominator
  let q := data.numerators
  let mkA := Ideal.Quotient.mk I
  have hC (c : ℂ) : algebraMap B A (MvPolynomial.C c) = mkA (MvPolynomial.C c) := by
    simp [B, A, mkA, hbase]
    rfl
  have hX (i : Fin m) : algebraMap B A (MvPolynomial.X i) = mkA (projection i) := by
    simp [B, A, mkA, hbase]
  obtain ⟨arg, harg⟩ : ∃ arg, mkA arg = a := Ideal.Quotient.mk_surjective a
  let coord (u : V × ℂ) (i : ι) :=
    (q i).eval₂ (MvPolynomial.eval u.1) u.2 / MvPolynomial.eval u.1 d
  let T := AdjoinRoot P
  let toA : T →+* A := AdjoinRoot.lift (f := P) (algebraMap B A) a data.root
  have toA_mk (Q : B[X]) : toA (AdjoinRoot.mk P Q) = Polynomial.aeval a Q :=
    AdjoinRoot.lift_mk data.root Q
  have toA_of (c : B) : toA (AdjoinRoot.of P c) = algebraMap B A c :=
    AdjoinRoot.lift_of data.root
  have toA_root : toA (AdjoinRoot.root P) = a := AdjoinRoot.lift_root data.root
  have htoA : Function.Injective toA := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective h
    rw [toA_mk] at hh
    exact AdjoinRoot.mk_eq_zero.mpr (data.kernel Q hh)
  let d₀ : T := AdjoinRoot.of P d
  let S := Localization.Away d₀
  let ρ := algebraMap T S
  let L := FractionRing A
  let f : T →+* L := (algebraMap A L).comp toA
  have f_inj : Function.Injective f := (IsFractionRing.injective A L).comp htoA
  have fd : f d₀ ≠ 0 := by
    change algebraMap A L (toA (AdjoinRoot.of P d)) ≠ 0
    rw [toA_of, map_ne_zero_iff _ (IsFractionRing.injective A L), map_ne_zero_iff _ hinj]
    exact data.denominator_ne_zero
  let j : S →+* L := IsLocalization.Away.lift d₀ (g := f) (isUnit_iff_ne_zero.mpr fd)
  have hj (x : T) : j (ρ x) = f x := IsLocalization.Away.lift_eq _ _ _
  have j_inj : Function.Injective j := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d₀) j).2
    intro x y
    change ρ x = ρ y ↔ j (ρ x) = j (ρ y)
    rw [hj, hj]
    exact ⟨fun h => (hj x).symm.trans ((congrArg j h).trans (hj y)),
      fun h => congrArg ρ (f_inj h)⟩
  let iv : S := IsLocalization.Away.invSelf d₀
  let val (i : ι) := ρ (AdjoinRoot.mk P (q i)) * iv
  let coeff : ℂ →+* S := ρ.comp ((AdjoinRoot.of P).comp MvPolynomial.C)
  let J : MvPolynomial ι ℂ →+* S := MvPolynomial.eval₂Hom coeff val
  have hJ : j.comp J = (algebraMap A L).comp mkA := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change j (J (MvPolynomial.C c)) = _
      rw [show J (MvPolynomial.C c) = ρ (AdjoinRoot.of P (MvPolynomial.C c)) from
        MvPolynomial.eval₂Hom_C _ _ _, hj]
      change algebraMap A L (toA (AdjoinRoot.of P (MvPolynomial.C c))) =
        algebraMap A L (mkA (MvPolynomial.C c))
      rw [toA_of, hC]
    · intro i
      change j (J (MvPolynomial.X i)) = _
      rw [show J (MvPolynomial.X i) = val i from MvPolynomial.eval₂Hom_X' _ _ _, show
        val i = ρ (AdjoinRoot.mk P (q i)) * iv from rfl, map_mul, hj]
      have hv : j iv = (f d₀)⁻¹ := awayLift_invSelf f fd
      rw [hv]
      change algebraMap A L (toA (AdjoinRoot.mk P (q i))) * (algebraMap A L (toA (AdjoinRoot.of P d)))⁻¹ =
        algebraMap A L (mkA (MvPolynomial.X i))
      rw [toA_mk, data.coordinate i, toA_of, map_mul]
      have hn : algebraMap A L (algebraMap B A d) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective A L)).2
          ((map_ne_zero_iff _ hinj).2 data.denominator_ne_zero)
      calc
        _ = algebraMap A L (mkA (MvPolynomial.X i)) *
            (algebraMap A L (algebraMap B A d) * (algebraMap A L (algebraMap B A d))⁻¹) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel₀ hn, mul_one]
  have hJApply (r : MvPolynomial ι ℂ) : j (J r) = algebraMap A L (mkA r) :=
    DFunLike.congr_fun hJ r
  have hJProjection (i : Fin m) : J (projection i) = ρ (AdjoinRoot.of P (MvPolynomial.X i)) := by
    apply j_inj
    rw [hJApply, hj]
    change _ = algebraMap A L (toA (AdjoinRoot.of P (MvPolynomial.X i)))
    rw [toA_of, hX]
  have hJArg : J arg = ρ (AdjoinRoot.root P) := by
    apply j_inj
    rw [hJApply, hj]
    change _ = algebraMap A L (toA (AdjoinRoot.root P))
    rw [toA_root, harg]
  refine ⟨{
    relation := P
    monic := data.monic
    argument := arg
    exceptional := d
    exceptional_ne_zero := data.denominator_ne_zero
    coord := coord
    analyticCoord := ?_
    separable := ?_
    point := ?_
    recover := ?_ }⟩
  · intro t z ht
    apply analyticAt_pi_iff.mpr
    intro i
    have hc : AnalyticAt ℂ (fun u : V × ℂ => MvPolynomial.eval u.1 d) (t,z) :=
      AnalyticAt.comp (f := fun u : V × ℂ => u.1) (g := fun w : V => MvPolynomial.eval w d)
        (analyticEval d t) ((ContinuousLinearMap.fst ℂ V ℂ).analyticAt (t,z))
    have hq : AnalyticAt ℂ (fun u : V × ℂ => (q i).eval₂ (MvPolynomial.eval u.1) u.2) (t,z) := by
      simpa only [Polynomial.eval_map] using analyticSpecializedEval (q i) (t,z)
    exact hq.div hc ht
  · intro t ht
    obtain ⟨U, W, hUW⟩ := data.coprime
    let E := MvPolynomial.eval t
    let c := C (E d)⁻¹
    have e := congrArg (Polynomial.map E) hUW
    change (U * P + W * P.derivative).map E = (C d).map E at e
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_C] at e
    refine ⟨c * U.map E, c * W.map E, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, e]
    change C (E d)⁻¹ * C (E d) = 1
    rw [← Polynomial.C_mul, inv_mul_cancel₀ ht, Polynomial.C_1]
  · intro t z ht hz
    have hr : P.eval₂ (MvPolynomial.eval t) z = 0 := by
      change (P.map (MvPolynomial.eval t)).eval z = 0 at hz
      rwa [Polynomial.eval_map] at hz
    let atRoot : T →+* ℂ := AdjoinRoot.lift (MvPolynomial.eval t) z hr
    have atRoot_d : atRoot d₀ = MvPolynomial.eval t d := AdjoinRoot.lift_of hr
    have hn : atRoot d₀ ≠ 0 := atRoot_d.symm ▸ ht
    let specialize : S →+* ℂ :=
      IsLocalization.Away.lift d₀ (g := atRoot) (isUnit_iff_ne_zero.mpr hn)
    have hspec (r : T) : specialize (ρ r) = atRoot r := IsLocalization.Away.lift_eq _ _ _
    have hspiv : specialize iv = (MvPolynomial.eval t d)⁻¹ := by
      rw [show specialize iv = (atRoot d₀)⁻¹ from awayLift_invSelf atRoot hn, atRoot_d]
    have hcomp : specialize.comp J = MvPolynomial.eval (coord (t,z)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change specialize (J (MvPolynomial.C c)) = _
        rw [show J (MvPolynomial.C c) = ρ (AdjoinRoot.of P (MvPolynomial.C c)) from
          MvPolynomial.eval₂Hom_C _ _ _, hspec]
        change atRoot (AdjoinRoot.of P (MvPolynomial.C c)) =
          MvPolynomial.eval (coord (t,z)) (MvPolynomial.C c)
        rw [show atRoot (AdjoinRoot.of P (MvPolynomial.C c)) =
          MvPolynomial.eval t (MvPolynomial.C c) from AdjoinRoot.lift_of hr,
          MvPolynomial.eval_C, MvPolynomial.eval_C]
      · intro i
        change specialize (J (MvPolynomial.X i)) = _
        rw [show J (MvPolynomial.X i) = val i from MvPolynomial.eval₂Hom_X' _ _ _,
          show val i = ρ (AdjoinRoot.mk P (q i)) * iv from rfl,
          map_mul, hspec, hspiv, MvPolynomial.eval_X]
        rw [show atRoot (AdjoinRoot.mk P (q i)) = (q i).eval₂ (MvPolynomial.eval t) z from
          AdjoinRoot.lift_mk hr _]
        rfl
    have hcompApply (r : MvPolynomial ι ℂ) :
        specialize (J r) = MvPolynomial.eval (coord (t,z)) r := DFunLike.congr_fun hcomp r
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have hzero : J r = 0 := by
        apply j_inj
        rw [hJApply, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]
      rw [MvPolynomial.aeval_eq_eval, ← hcompApply, hzero, map_zero]
    · intro i
      rw [← hcompApply, hJProjection, hspec]
      exact (AdjoinRoot.lift_of hr).trans (MvPolynomial.eval_X i)
    · rw [← hcompApply, hJArg, hspec]
      exact AdjoinRoot.lift_root hr
  · intro y hy t z ht
    let ev : A →+* ℂ := Ideal.Quotient.lift I (MvPolynomial.eval y) (by
      intro r hr
      rw [← MvPolynomial.aeval_eq_eval]
      exact hy r hr)
    have hev (r : MvPolynomial ι ℂ) : ev (mkA r) = MvPolynomial.eval y r :=
      rfl
    have evbase : ev.comp (algebraMap B A) = MvPolynomial.eval t := by
      apply MvPolynomial.ringHom_ext
      · intro c
        change ev (algebraMap B A (MvPolynomial.C c)) = _
        rw [hC, hev, MvPolynomial.eval_C, MvPolynomial.eval_C]
      · intro i
        change ev (algebraMap B A (MvPolynomial.X i)) = _
        rw [hX, hev, MvPolynomial.eval_X]
    have evbaseApply (r : B) : ev (algebraMap B A r) = MvPolynomial.eval t r :=
      DFunLike.congr_fun evbase r
    have hza : ev a = z := harg ▸ hev arg
    have evalPoly (r : B[X]) :
        ev (Polynomial.aeval a r) = r.eval₂ (MvPolynomial.eval t) z := by
      change ev (r.eval₂ (algebraMap B A) a) = _
      rw [Polynomial.hom_eval₂, evbase, hza]
    refine ⟨?_, ?_⟩
    · change (P.map (MvPolynomial.eval t)).eval z = 0
      rw [Polynomial.eval_map, ← evalPoly, show Polynomial.aeval a P = 0 from data.root, map_zero]
    · funext i
      change (q i).eval₂ (MvPolynomial.eval t) z / MvPolynomial.eval t d = y i
      rw [← evalPoly, data.coordinate i, map_mul, evbaseApply, hev, MvPolynomial.eval_X]
      exact (div_eq_iff ht).mpr (mul_comm _ _)

end OMA.Mo428421


namespace OMA.Mo428421

-- Interface from the previous Sol attempt.
structure GenericFiberBranches {ι : Type*} [Fintype ι] {m : ℕ}
    (I : Ideal (MvPolynomial ι ℂ)) (projection : Fin m → MvPolynomial ι ℂ) where
  degree : ℕ
  argument : MvPolynomial ι ℂ
  exceptional : MvPolynomial (Fin m) ℂ
  exceptional_ne_zero : exceptional ≠ 0
  fiber : (Fin m → ℂ) → Fin degree → MvPolynomial.zeroLocus ℂ I
  fiber_projection : ∀ t, MvPolynomial.eval t exceptional ≠ 0 → ∀ j,
    (fun i => MvPolynomial.eval (fiber t j).val (projection i)) = t
  cover : ∀ (z : MvPolynomial.zeroLocus ℂ I),
    MvPolynomial.eval (fun i => MvPolynomial.eval z.val (projection i)) exceptional ≠ 0 →
      ∃ j, fiber (fun i => MvPolynomial.eval z.val (projection i)) j = z
  distinct : ∀ t, MvPolynomial.eval t exceptional ≠ 0 →
    Function.Injective (fun j => MvPolynomial.eval (fiber t j).val argument)
  branches : ∀ t, MvPolynomial.eval t exceptional ≠ 0 →
    ∃ U : Set (Fin m → ℂ), IsOpen U ∧ t ∈ U ∧
      ∃ F : Fin degree → (Fin m → ℂ) → MvPolynomial.zeroLocus ℂ I,
        (∀ j, AnalyticOnNhd ℂ (fun y => (F j y).val) U) ∧
        ∀ y ∈ U, ∃ e : Fin degree ≃ Fin degree, ∀ j, F j y = fiber y (e j)

set_option maxHeartbeats 1000000 in
theorem branchesFromExplicit {ι : Type*} [Fintype ι] {m : ℕ}
    (I : Ideal (MvPolynomial ι ℂ)) (projection : Fin m → MvPolynomial ι ℂ)
    (M : ExplicitFiberModel I projection) (witness : Nonempty (MvPolynomial.zeroLocus ℂ I)) :
    Nonempty (GenericFiberBranches I projection) := by
  classical
  let V := Fin m → ℂ
  let d := M.relation.natDegree
  let good (t : V) := MvPolynomial.eval t M.exceptional ≠ 0
  let poly (t : V) := M.relation.map (MvPolynomial.eval t)
  have enumerated (t : V) (ht : good t) : ∃ f : Fin d → ℂ, Function.Injective f ∧
      ∀ a, (poly t).IsRoot a ↔ a ∈ Set.range f := by
    let R := (poly t).roots.toFinset
    have hc : R.card = d := by
      change ((poly t).roots.toFinset).card = d
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (M.separable t ht)),
        ← (IsAlgClosed.splits (poly t)).natDegree_eq_card_roots]
      exact M.monic.natDegree_map _
    let e : Fin d ≃ R := (Finset.equivFinOfCardEq hc).symm
    let f : Fin d → ℂ := fun i => (e i).val
    have hp : (poly t).Monic := M.monic.map _
    refine ⟨f, fun i j h => e.injective (Subtype.ext h), fun a => ?_⟩
    constructor
    · intro ha
      have hm : a ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp.ne_zero).mpr ha)
      obtain ⟨i, hi⟩ := e.surjective ⟨a, hm⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i, rfl⟩
      exact (Polynomial.mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp (e i).property)
  let roots (t : V) (ht : good t) : Fin d → ℂ := Classical.choose (enumerated t ht)
  have rootSpec (t : V) (ht : good t) :
      Function.Injective (roots t ht) ∧ ∀ z, (poly t).IsRoot z ↔ z ∈ Set.range (roots t ht) :=
    Classical.choose_spec (enumerated t ht)
  have rootIsRoot (t : V) (ht : good t) (i : Fin d) : (poly t).IsRoot (roots t ht i) :=
    (rootSpec t ht).2 _ |>.mpr (Set.mem_range_self i)
  let base := Classical.choice witness
  let fiber (t : V) (i : Fin d) : MvPolynomial.zeroLocus ℂ I :=
    if ht : good t then ⟨M.coord (t, roots t ht i), (M.point t _ ht (rootIsRoot t ht i)).1⟩ else base
  have fiber_val (t : V) (ht : good t) (i : Fin d) : (fiber t i).val = M.coord (t, roots t ht i) := by
    simp [fiber, ht]
  refine ⟨{
    degree := d
    argument := M.argument
    exceptional := M.exceptional
    exceptional_ne_zero := M.exceptional_ne_zero
    fiber := fiber
    fiber_projection := ?_
    cover := ?_
    distinct := ?_
    branches := ?_ }⟩
  · intro t ht i
    funext j
    rw [fiber_val t ht i]
    exact (M.point t _ ht (rootIsRoot t ht i)).2.1 j
  · intro y hy
    let t := fun i => MvPolynomial.eval y.val (projection i)
    let z := MvPolynomial.eval y.val M.argument
    change good t at hy
    have h := M.recover y.val y.property hy
    have hz : (poly t).IsRoot z := h.1
    obtain ⟨i, hi⟩ := (rootSpec t hy).2 z |>.mp hz
    refine ⟨i, Subtype.ext ?_⟩
    rw [fiber_val t hy i, hi]
    exact h.2
  · intro t ht i j h
    apply (rootSpec t ht).1
    change MvPolynomial.eval (fiber t i).val M.argument =
      MvPolynomial.eval (fiber t j).val M.argument at h
    rw [fiber_val t ht i, fiber_val t ht j,
      (M.point t _ ht (rootIsRoot t ht i)).2.2, (M.point t _ ht (rootIsRoot t ht j)).2.2] at h
    exact h
  · intro t ht
    have localRoot (i : Fin d) := specializedRoot M.relation t (roots t ht i) (rootIsRoot t ht i)
      ((M.separable t ht).eval₂_derivative_ne_zero (RingHom.id _) (by
        rw [Polynomial.eval₂_id]
        exact rootIsRoot t ht i))
    choose g hval han hroot using localRoot
    have hgood : ∀ᶠ u in 𝓝 t, good u := (analyticEval M.exceptional t).continuousAt.eventually_ne ht
    have han' : ∀ᶠ u in 𝓝 t, ∀ i, AnalyticAt ℂ (g i) u :=
      Filter.eventually_all.mpr fun i => (han i).eventually_analyticAt
    have hr' : ∀ᶠ u in 𝓝 t, ∀ i, (poly u).IsRoot (g i u) := Filter.eventually_all.mpr hroot
    have hinj : ∀ᶠ u in 𝓝 t, Function.Injective (fun i => g i u) := by
      change ∀ᶠ u in 𝓝 t, ∀ i j, g i u = g j u → i = j
      refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · exact Filter.Eventually.of_forall fun _ _ => h
      · have hn : g i t ≠ g j t := by
          rw [hval, hval]
          exact fun e => h ((rootSpec t ht).1 e)
        filter_upwards [(ContinuousAt.ne_iff_eventually_ne (han i).continuousAt (han j).continuousAt).mp hn]
          with u hu e
        exact (hu e).elim
    have hl := hgood.and (han'.and (hr'.and hinj))
    obtain ⟨U, hUle, hU, htU⟩ := mem_nhds_iff.mp hl
    have hrootU (u : V) (hu : u ∈ U) (i : Fin d) : (poly u).IsRoot (g i u) :=
      (hUle hu).2.2.1 i
    let F (i : Fin d) (u : V) : MvPolynomial.zeroLocus ℂ I :=
      if hu : u ∈ U then ⟨M.coord (u, g i u), (M.point u _ (hUle hu).1 (hrootU u hu i)).1⟩ else base
    have Fval (i : Fin d) (u : V) (hu : u ∈ U) : (F i u).val = M.coord (u, g i u) := by
      simp [F, hu]
    refine ⟨U, hU, htU, F, ?_, ?_⟩
    · intro i u hu
      have ha := M.analyticCoord u (g i u) (hUle hu).1
      have hg : AnalyticAt ℂ (fun x : V => (x, g i x)) u :=
        analyticAt_id.prod ((hUle hu).2.1 i)
      have hc : AnalyticAt ℂ (fun x : V => M.coord (x, g i x)) u :=
        AnalyticAt.comp (f := fun x : V => (x, g i x)) (g := M.coord) ha hg
      apply hc.congr
      filter_upwards [hU.mem_nhds hu] with y hy using (Fval i y hy).symm
    · intro y hy
      have hex (i : Fin d) : ∃ j, roots y (hUle hy).1 j = g i y :=
        (rootSpec y (hUle hy).1).2 _ |>.mp (hrootU y hy i)
      choose e he using hex
      have hi : Function.Injective e := by
        intro i j h
        apply (hUle hy).2.2.2
        change g i y = g j y
        rw [← he i, ← he j, h]
      let E := Equiv.ofBijective e ⟨hi, Finite.injective_iff_surjective.mp hi⟩
      refine ⟨E, fun i => Subtype.ext ?_⟩
      rw [Fval i y hy, fiber_val y (hUle hy).1 (E i), show roots y (hUle hy).1 (E i) = g i y from he i]

end OMA.Mo428421


namespace OMA.Mo428421

open Filter Set Polynomial
open scoped Topology

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 800000 in
theorem normalizedProjection {ι : Type*} [Fintype ι] (I : Ideal (MvPolynomial ι ℂ))
    (hI : I.IsPrime) (witness : Nonempty (MvPolynomial.zeroLocus ℂ I)) :
    ∃ (m : ℕ) (projection : Fin m → MvPolynomial ι ℂ),
      Function.Injective ((Ideal.Quotient.mkₐ ℂ I).comp (MvPolynomial.aeval projection)) ∧
      (∀ p : MvPolynomial ι ℂ, ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), P.Monic ∧
        ∀ z ∈ MvPolynomial.zeroLocus ℂ I,
          (P.map (MvPolynomial.eval (fun i => MvPolynomial.eval z (projection i)))).IsRoot
            (MvPolynomial.eval z p)) ∧ Nonempty (GenericFiberBranches I projection) := by
  classical
  have : I.IsPrime := hI
  obtain ⟨m, f, hf, hInt⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial ι ℂ ⧸ I)
  let Q := Ideal.Quotient.mkₐ ℂ I
  have hsurj : Function.Surjective Q := Ideal.Quotient.mk_surjective
  choose projection hprojection using fun i : Fin m => hsurj (f (MvPolynomial.X i))
  have hcomp : Q.comp (MvPolynomial.aeval projection) = f := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, hprojection]
  refine ⟨m, projection, hcomp.symm ▸ hf, ?_, ?_⟩
  · intro p
    obtain ⟨P, hP, hroot⟩ := hInt (Q p)
    refine ⟨P, hP, fun z hz => ?_⟩
    let E := Ideal.Quotient.liftₐ I (MvPolynomial.aeval z) (fun u hu => hz u hu)
    have he (r : MvPolynomial ι ℂ) : E (Q r) = MvPolynomial.eval z r := by
      change MvPolynomial.aeval z r = MvPolynomial.eval z r
      rw [MvPolynomial.aeval_eq_eval]
    have hE : E.comp f = MvPolynomial.aeval (fun i => MvPolynomial.eval z (projection i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, ← hprojection, he]
    have hEr : E.toRingHom.comp f.toRingHom =
        MvPolynomial.eval (fun i => MvPolynomial.eval z (projection i)) := by
      apply RingHom.ext
      intro r
      exact (DFunLike.congr_fun hE r).trans (congrFun (MvPolynomial.aeval_eq_eval _) r)
    change (P.map (MvPolynomial.eval (fun i => MvPolynomial.eval z (projection i)))).eval
      (MvPolynomial.eval z p) = 0
    rw [Polynomial.eval_map, ← hEr, ← he p]
    calc
      Polynomial.eval₂ (E.toRingHom.comp f.toRingHom) (E.toRingHom (Q p)) P =
          E.toRingHom (Polynomial.eval₂ f.toRingHom (Q p) P) :=
        (Polynomial.hom_eval₂ P f.toRingHom E.toRingHom (Q p)).symm
      _ = 0 := by rw [hroot, map_zero]
  · let A := MvPolynomial ι ℂ ⧸ I
    let B := MvPolynomial (Fin m) ℂ
    let ψ : B →ₐ[ℂ] A := Q.comp (MvPolynomial.aeval projection)
    let : Algebra B A := ψ.toRingHom.toAlgebra
    let : IsScalarTower ℂ B A := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
    let : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ B A
    have hψ : ψ = f := hcomp
    have hψInt : ψ.IsIntegral := hψ.symm ▸ hInt
    let : Algebra.IsIntegral B A := ⟨fun x => hψInt x⟩
    let : Module.Finite B A := Algebra.IsIntegral.finite
    have hinj : Function.Injective (algebraMap B A) := by
      change Function.Injective ψ
      rwa [hψ]
    obtain ⟨data⟩ := finiteDomainMonogenicData B A
      (fun i : ι => Ideal.Quotient.mk I (MvPolynomial.X i)) hinj
    obtain ⟨model⟩ := explicitFiberModelFromData I projection rfl hinj data
    exact branchesFromExplicit I projection model witness


theorem graphPrimeComponent {n : ℕ} {G : Subgroup (ComplexGL n)} (hG : IsAlgebraic G) :
    ∃ (I : Ideal (MvPolynomial (Sum (Index n) (Index n)) ℂ))
      (s : MvPolynomial (Sum (Index n) (Index n)) ℂ), I.IsPrime ∧
      MvPolynomial.zeroLocus ℂ I ⊆ Set.range (inverseGraph (G := G)) ∧
      (∃ z ∈ MvPolynomial.zeroLocus ℂ I, MvPolynomial.eval z s ≠ 0) ∧
      ∀ z ∈ Set.range (inverseGraph (G := G)), MvPolynomial.eval z s ≠ 0 →
        z ∈ MvPolynomial.zeroLocus ℂ I := by
  obtain ⟨P, hP⟩ := graphAlgebraic hG
  have hZ : MvPolynomial.zeroLocus ℂ (Ideal.span P) = Set.range (inverseGraph (G := G)) := by
    rw [MvPolynomial.zeroLocus_span, hP]
    simp only [PolynomialZeroSet, MvPolynomial.aeval_eq_eval]
  have hproper : Ideal.span P ≠ ⊤ := by
    intro ht
    have hz : inverseGraph (1 : G) ∈ MvPolynomial.zeroLocus ℂ (Ideal.span P) := by
      rw [hZ]
      exact Set.mem_range_self _
    have hone : (1 : MvPolynomial (Sum (Index n) (Index n)) ℂ) ∈ Ideal.span P := by
      rw [ht]
      simp
    have hz₁ := hz 1 hone
    simp at hz₁
  rw [← hZ]
  exact selectPrimeComponent _ hproper

theorem normMonicRoot {p : ℂ[X]} (hp : p.Monic) {z : ℂ} (hz : p.IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · have hnorm : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge h)
    have hpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hnorm
    have hz' : p.eval z = 0 := hz
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hz'
    have hz'' : z ^ p.natDegree = -(∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i) := by
      linear_combination hz'
    have hw : ‖z‖ ^ p.natDegree ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖z‖ ^ i := by
      rw [← norm_pow, hz'', norm_neg]
      simpa only [norm_mul, norm_pow] using norm_sum_le (Finset.range p.natDegree)
        (fun i => p.coeff i * z ^ i)
    have hh := mul_le_mul_of_nonneg_left hw (norm_nonneg z)
    rw [Finset.mul_sum] at hh
    have hsum : (∑ i ∈ Finset.range p.natDegree, ‖z‖ * (‖p.coeff i‖ * ‖z‖ ^ i)) ≤
        (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖z‖ ^ p.natDegree := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      have h₁ : i + 1 ≤ p.natDegree := Finset.mem_range.mp hi
      calc
        ‖z‖ * (‖p.coeff i‖ * ‖z‖ ^ i) = ‖p.coeff i‖ * ‖z‖ ^ (i + 1) := by
          rw [pow_succ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnorm h₁) (norm_nonneg _)
    have hb := le_of_mul_le_mul_right (hh.trans hsum) (pow_pos hpos _)
    exact hb.trans (le_add_of_nonneg_left zero_le_one)

theorem monicRootGrowth {ι : Type*} [Fintype ι]
    (P : Polynomial (MvPolynomial ι ℂ)) (hP : P.Monic) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (z : ι → ℂ) (t : ℂ),
      (P.map (MvPolynomial.eval z)).IsRoot t →
        ‖t‖ ≤ C * (1 + ∑ i, ‖z i‖) ^ N := by
  obtain ⟨N, C, hC, hbound⟩ := polynomialNormSumGrowth
    (fun i : Fin P.natDegree => P.coeff i.val)
  refine ⟨N, 1 + C, by positivity, fun z t ht => ?_⟩
  have hbase : 1 ≤ 1 + ∑ i, ‖z i‖ := le_add_of_nonneg_right (by positivity)
  have heq : (∑ i ∈ Finset.range (P.map (MvPolynomial.eval z)).natDegree,
      ‖(P.map (MvPolynomial.eval z)).coeff i‖) =
      ∑ i : Fin P.natDegree, ‖MvPolynomial.eval z (P.coeff i.val)‖ := by
    rw [hP.natDegree_map]
    simp only [Polynomial.coeff_map]
    exact (Fin.sum_univ_eq_sum_range (fun i => ‖MvPolynomial.eval z (P.coeff i)‖) _).symm
  apply (normMonicRoot (hP.map (MvPolynomial.eval z)) ht).trans
  rw [heq, add_mul, one_mul]
  exact add_le_add (one_le_pow₀ hbase) (hbound z)

theorem integralFiberGrowth {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ℕ}
    (I : Ideal (MvPolynomial ι ℂ)) (projection : Fin m → MvPolynomial ι ℂ)
    (hintegral : ∀ p : MvPolynomial ι ℂ, ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), P.Monic ∧
        ∀ z ∈ MvPolynomial.zeroLocus ℂ I,
          (P.map (MvPolynomial.eval (fun i => MvPolynomial.eval z (projection i)))).IsRoot
            (MvPolynomial.eval z p))
    (p : κ → MvPolynomial ι ℂ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ I,
      (∑ j, ‖MvPolynomial.eval z (p j)‖) ≤
        C * (1 + ∑ i, ‖MvPolynomial.eval z (projection i)‖) ^ N := by
  classical
  choose P hP hroot using fun j => hintegral (p j)
  choose N C hC hbound using fun j => monicRootGrowth (P j) (hP j)
  refine ⟨∑ j, N j, ∑ j, C j, Finset.sum_nonneg fun j _ => hC j, fun z hz => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  apply (hbound j _ _ (hroot j z hz)).trans
  have hbase : 1 ≤ 1 + ∑ i, ‖MvPolynomial.eval z (projection i)‖ :=
    le_add_of_nonneg_right (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hbase (Finset.single_le_sum (fun i _ => Nat.zero_le (N i)) hj)) (hC j)


theorem projectionOfBranches {n m : ℕ} {G : Subgroup (ComplexGL n)}
    (I : Ideal (MvPolynomial (Sum (Index n) (Index n)) ℂ)) (hI : I.IsPrime)
    (separator : MvPolynomial (Sum (Index n) (Index n)) ℂ)
    (hsub : MvPolynomial.zeroLocus ℂ I ⊆ Set.range (inverseGraph (G := G)))
    (hs : ∃ z ∈ MvPolynomial.zeroLocus ℂ I, MvPolynomial.eval z separator ≠ 0)
    (hcover : ∀ z ∈ Set.range (inverseGraph (G := G)), MvPolynomial.eval z separator ≠ 0 →
      z ∈ MvPolynomial.zeroLocus ℂ I)
    (projection : Fin m → MvPolynomial (Sum (Index n) (Index n)) ℂ)
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ ℂ I).comp (MvPolynomial.aeval projection)))
    (hInt : ∀ p : MvPolynomial (Sum (Index n) (Index n)) ℂ,
      ∃ P : Polynomial (MvPolynomial (Fin m) ℂ), P.Monic ∧
        ∀ z ∈ MvPolynomial.zeroLocus ℂ I,
          (P.map (MvPolynomial.eval (fun i => MvPolynomial.eval z (projection i)))).IsRoot
            (MvPolynomial.eval z p))
    (M : GenericFiberBranches I projection) : Nonempty (FiniteProjection G) := by
  classical
  have inv_inj : Function.Injective (inverseGraph (G := G)) := by
    intro x y he
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact congrFun he (.inl (i, j))
  have hl (z : MvPolynomial.zeroLocus ℂ I) : ∃ x : G, inverseGraph x = z.val := hsub z.property
  choose lift hlift using hl
  have hns : separator ∉ I := by
    obtain ⟨z, hz, hzs⟩ := hs
    intro h
    apply hzs
    rw [← MvPolynomial.aeval_eq_eval]
    exact hz _ h
  let d := MvPolynomial.bind₁ projection M.exceptional
  have hnd : d ∉ I := by
    intro he
    have hz : (Ideal.Quotient.mk I) d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
    apply M.exceptional_ne_zero
    apply hinj
    rw [map_zero]
    exact hz
  have hn : separator * d ∉ I := fun h => (hI.mem_or_mem h).elim hns hnd
  have hw : ∃ z ∈ MvPolynomial.zeroLocus ℂ I, MvPolynomial.eval z (separator * d) ≠ 0 := by
    by_contra! h
    apply hn
    rw [← hI.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro z hz
    rw [MvPolynomial.aeval_eq_eval]
    exact h z hz
  refine ⟨{ dimension := m
            degree := M.degree
            projection := projection
            argument := M.argument
            separator := separator
            exceptional := M.exceptional
            fiber := fun t j => lift (M.fiber t j)
            witness := ?_
            cover := ?_
            distinct := ?_
            branches := ?_
            growth := ?_ }⟩
  · obtain ⟨z, hz, hprod⟩ := hw
    refine ⟨lift ⟨z, hz⟩, ?_, ?_⟩
    · rw [hlift]
      exact fun he => hprod (by rw [map_mul, he, zero_mul])
    · simp only [hlift]
      intro he
      apply hprod
      rw [map_mul, show MvPolynomial.eval z d = _ from bindEval z M.exceptional projection,
        he, mul_zero]
  · intro x hx ht
    let z : MvPolynomial.zeroLocus ℂ I :=
      ⟨inverseGraph x, hcover _ (Set.mem_range_self x) hx⟩
    obtain ⟨j, hj⟩ := M.cover z ht
    refine ⟨j, inv_inj ?_⟩
    rw [hlift]
    exact congrArg Subtype.val hj
  · intro t ht j k hjk
    simp only [hlift] at hjk
    exact M.distinct t ht hjk
  · intro t ht
    obtain ⟨U, hU, htU, F, hF, hr⟩ := M.branches t ht
    refine ⟨U, hU, htU, fun j y => lift (F j y), ?_, ?_⟩
    · simpa only [hlift] using hF
    · intro y hy
      obtain ⟨e, he⟩ := hr y hy
      exact ⟨e, fun j => congrArg lift (he j)⟩
  · let polys : Sum Unit (Sum (Index n) (Index n)) → MvPolynomial (Sum (Index n) (Index n)) ℂ :=
      Sum.elim (fun _ => M.argument) MvPolynomial.X
    obtain ⟨N, C, hC, hbound⟩ := integralFiberGrowth I projection hInt polys
    refine ⟨N, C, hC, fun t ht j => ?_⟩
    have h := hbound (M.fiber t j).val (M.fiber t j).property
    have he (i : Fin m) : MvPolynomial.eval (M.fiber t j).val (projection i) = t i :=
      congrFun (M.fiber_projection t ht j) i
    have hunit (c : ℝ) : (∑ _ : Unit, c) = c := by simp
    rw [Fintype.sum_sum_type] at h
    simp only [polys, Sum.elim_inl, Sum.elim_inr, MvPolynomial.eval_X, hunit, he] at h
    simp only [hlift]
    exact (max_le (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _))).trans h

end OMA.Mo428421

open OMA.Mo428421

theorem OMA.solution : type_of% @OMA.S_mo_428421.main := by
  intro n G hAlg f hHol hGrowth
  have hG : IsAlgebraic G := hAlg
  have hf : IsHolomorphic f := by
    intro x
    obtain ⟨U, hU, hx, F, hF, hEq⟩ := hHol x
    exact ⟨U, hU, hx, F, hF, fun y hy => (hEq y hy).symm⟩
  have hg : HasPolynomialGrowth f := hGrowth
  by_cases hfin : Finite G
  · have := hfin
    exact finiteGroup G f
  · by_cases htop : G = ⊤
    · subst G
      exact fullGroup f hf hg
    · obtain ⟨I, s, hI, hsub, hs, hcover⟩ := graphPrimeComponent hG
      obtain ⟨m, projection, hinj, hInt, ⟨branches⟩⟩ := normalizedProjection I hI
        ⟨⟨hs.choose, hs.choose_spec.1⟩⟩
      obtain ⟨M⟩ := projectionOfBranches I hI s hsub hs hcover projection hinj hInt branches
      obtain ⟨d, a, ha, hden⟩ := projectionDenominator M
      obtain ⟨p, hp⟩ := patchDenominator hG f hf hg d a ha hden
      obtain ⟨q, k, hk⟩ := graphToQuotient (G := G) p
      exact ⟨q, k, fun x => (hp x).trans (hk x)⟩

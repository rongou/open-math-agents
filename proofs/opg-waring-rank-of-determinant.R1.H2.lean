import OMAReductions.R_opg_waring_rank_of_determinant_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/opg-waring-rank-of-determinant.lean (author @deetilya)
-- (The merged proof's own header credits it to @yus100, PR #189286.)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_opg_waring_rank_of_determinant), followed by this step's proof.

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by AkiRA-COM-FP (upstream commit 49e61b184e31de1a07d2c31cbba2cf1892880bcd).
Proof from @yus100 (PR #189286, commit 12099aa7b3b8b9ad40595ee688aa743585c1ae78).
Source: https://github.com/lefttosolve2/open-math-agents/blob/12099aa7b3b8b9ad40595ee688aa743585c1ae78/proofs/opg-waring-rank-of-determinant.lean
Changes: added source attribution and normalized line endings.
-/

/-!
# The Waring rank of the 3 by 3 determinant is 18

The generic 3 by 3 determinant, a cubic form in nine variables over the complex numbers, is a sum of 18 cubes
of linear forms and of no fewer (`waring_rank`, and `OMA.solution` at the end of the file).

* Upper bound (`hasPowerSum_eighteen`): an explicit identity with a primitive cube root of unity. That 18 cubes
  suffice is in the literature: Rank and border rank of Kronecker powers of tensors and Strassen's laser method
  (2019, arXiv:1909.04785); An improved upper bound for the Waring rank of the determinant (2020,
  arXiv:2004.06158).
* Lower bound (`no_seventeen`): proved directly in this file, by linear algebra. The lower bound is the theorem
  of The Waring rank of the 3x3 determinant (2020, viXra:2010.0193). The proof in this file starts from the
  reformulation by slices, the symmetry `X ↦ A X B` and the rank inequality for sums of rank-one symmetric
  matrices used there, which reached us through an outline of that paper; the rest was worked out without the
  paper and has not been compared with its proof.

  In outline: if the determinant is a sum of cubes of the forms `c k`, then the symmetric matrix `sliceOf X`
  (twice the matrix of the quadric `Z ↦ d/dt det (Z + t X)` at `t = 0`) is a combination of the rank-one
  matrices `c k (c k)ᵀ` with coefficients `⟨c k, X⟩`, so that only the forms alive at `X` contribute; a rank
  inequality for such combinations, the ranks and kernels of `sliceOf X` for `X` of rank one and two, and a case
  analysis in coordinates then exclude 17 forms.
-/
namespace OMA.Waring
open OMA.S_opg_waring_rank_of_determinant
section Upper
open MvPolynomial
/-! ## Linear forms -/
theorem linearForm_add (c d : Entry → ℂ) : linearForm (c + d) = linearForm c + linearForm d := by
  simp [linearForm, add_mul, Finset.sum_add_distrib]
theorem linearForm_single (e : Entry) (a : ℂ) : linearForm (Pi.single e a) = C a * X e := by
  unfold linearForm
  rw [Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ e) h
/-- The generic determinant, written out (`Matrix.det_fin_three`). -/
theorem genericDeterminant_eq : genericDeterminant =
    X (0, 0) * X (1, 1) * X (2, 2) - X (0, 0) * X (1, 2) * X (2, 1) - X (0, 1) * X (1, 0) * X (2, 2)
      + X (0, 1) * X (1, 2) * X (2, 0) + X (0, 2) * X (1, 0) * X (2, 1)
      - X (0, 2) * X (1, 1) * X (2, 0) :=
  Matrix.det_fin_three _
/-! ## 1. Eighteen cubes -/
/-- With `w ^ 2 + w + 1 = 0`, three cubes give `3 (a³ + b³ + c³) + 18 a b c`. -/
theorem cube_identity {R : Type*} [CommRing R] (w a b c : R) (hw : w ^ 2 + w + 1 = 0) :
    (a + b + c) ^ 3 + (a + w * b + w ^ 2 * c) ^ 3 + (a + w ^ 2 * b + w ^ 4 * c) ^ 3
      = 3 * (a ^ 3 + b ^ 3 + c ^ 3) + 18 * a * b * c := by
  linear_combination
    (3*a^2*b + 3*a^2*c*w^2 - 3*a^2*c*w + 3*a^2*c + 3*a*b^2*w^2 - 3*a*b^2*w + 3*a*b^2 + 6*a*b*c*w^4
      - 6*a*b*c*w^3 + 12*a*b*c*w - 12*a*b*c + 3*a*c^2*w^6 - 3*a*c^2*w^5 + 3*a*c^2*w^3 - 3*a*c^2*w
      + 3*a*c^2 + b^3*w^4 - b^3*w^3 + 2*b^3*w - 2*b^3 + 3*b^2*c*w^6 - 3*b^2*c*w^5 + 3*b^2*c*w^3
      - 3*b^2*c*w + 3*b^2*c + 3*b*c^2*w^8 - 3*b*c^2*w^7 + 3*b*c^2*w^5 - 3*b*c^2*w^4 + 3*b*c^2*w^3
      - 3*b*c^2*w + 3*b*c^2 + c^3*w^10 - c^3*w^9 + c^3*w^7 - c^3*w^6 + 2*c^3*w^4 - 2*c^3*w^3
      + 2*c^3*w - 2*c^3) * hw
/-- The six permutations of `Fin 3`, in the order of `Matrix.det_fin_three`. -/
def perm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
/-- Their signs. -/
noncomputable def sgn : Fin 6 → ℂ := ![1, -1, -1, 1, 1, -1]
/-- The coefficients of the eighteen forms: for the permutation number `q.1` and `j = q.2`, the form
`sgn * m * (x (0, σ 0) + w ^ j * x (1, σ 1) + w ^ (2 * j) * x (2, σ 2))`. -/
noncomputable def form (w m : ℂ) (q : Fin 6 × Fin 3) : Entry → ℂ :=
  Pi.single (0, perm q.1 0) (sgn q.1 * m)
    + Pi.single (1, perm q.1 1) (sgn q.1 * m * w ^ (q.2 : ℕ))
    + Pi.single (2, perm q.1 2) (sgn q.1 * m * w ^ (2 * (q.2 : ℕ)))
theorem hasPowerSum_eighteen : HasPowerSum 18 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) (n := 2) (by norm_num)
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 18 : ℂ) (n := 3) (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 + w + 1 = 0 := ⟨(z - 1) / 2, by linear_combination hz / 4⟩
  have hW : (C w : MvPolynomial Entry ℂ) ^ 2 + C w + 1 = 0 := by
    simpa using congrArg (C : ℂ → MvPolynomial Entry ℂ) hw
  have hM : 18 * (C m : MvPolynomial Entry ℂ) ^ 3 = 1 := by
    have h18 : 18 * m ^ 3 = 1 := by rw [hm]; norm_num
    rw [← map_ofNat (C : ℂ →+* MvPolynomial Entry ℂ) 18, ← C_pow, ← C_mul, h18, C_1]
  have key := fun a b c : MvPolynomial Entry ℂ => cube_identity (C w) a b c hW
  have e : Fin 6 × Fin 3 ≃ Fin 18 := finProdFinEquiv
  refine ⟨fun k => form w m (e.symm k), ?_⟩
  rw [Equiv.sum_comp e.symm (fun q => linearForm (form w m q) ^ 3)]
  rw [genericDeterminant_eq]
  simp [Fintype.sum_prod_type, Fin.sum_univ_six, Fin.sum_univ_three, form, linearForm_add,
    linearForm_single, perm, sgn]
  linear_combination
    (-(X (0, 0) * X (1, 1) * X (2, 2) - X (0, 0) * X (1, 2) * X (2, 1) - X (0, 1) * X (1, 0) * X (2, 2)
        + X (0, 1) * X (1, 2) * X (2, 0) + X (0, 2) * X (1, 0) * X (2, 1)
        - X (0, 2) * X (1, 1) * X (2, 0) : MvPolynomial Entry ℂ)) * hM
      - C m ^ 3 * (key (X (0, 0)) (X (1, 1)) (X (2, 2)) - key (X (0, 0)) (X (1, 2)) (X (2, 1))
        - key (X (0, 1)) (X (1, 0)) (X (2, 2)) + key (X (0, 1)) (X (1, 2)) (X (2, 0))
        + key (X (0, 2)) (X (1, 0)) (X (2, 1)) - key (X (0, 2)) (X (1, 1)) (X (2, 0)))
/-! ## 2. Padding -/
theorem hasPowerSum_mono {r s : ℕ} (h : r ≤ s) : HasPowerSum r → HasPowerSum s := by
  rintro ⟨c, hc⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨Fin.append c (fun _ => 0), ?_⟩
  rw [Fin.sum_univ_add]
  simp [hc, linearForm]
/-! ## 3. The bridge to linear algebra -/
/-- The Levi-Civita symbol on `Fin 3`: `1` on the cyclic triples `(i, i + 1, i + 2)`, `-1` on the triples
`(i, i + 2, i + 1)`, and `0` on every triple that is not a permutation. -/
noncomputable def eps (i j k : Fin 3) : ℂ :=
  if j = i + 1 ∧ k = i + 2 then 1 else if j = i + 2 ∧ k = i + 1 then -1 else 0
/-- Six times the symmetric tensor of the determinant: `T e f g` is the third derivative of `det` in the
entries `e`, `f`, `g`. -/
noncomputable def T (e f g : Entry) : ℂ := eps e.1 f.1 g.1 * eps e.2 f.2 g.2
/-- The determinant as a function of a point `u`. -/
noncomputable def dt (u : Entry → ℂ) : ℂ :=
  u (0, 0) * u (1, 1) * u (2, 2) - u (0, 0) * u (1, 2) * u (2, 1) - u (0, 1) * u (1, 0) * u (2, 2)
    + u (0, 1) * u (1, 2) * u (2, 0) + u (0, 2) * u (1, 0) * u (2, 1) - u (0, 2) * u (1, 1) * u (2, 0)
/-- The polarisation of a cubic form. -/
noncomputable def pol (F : (Entry → ℂ) → ℂ) (u v w : Entry → ℂ) : ℂ :=
  F (u + v + w) - F (u + v) - F (u + w) - F (v + w) + F u + F v + F w
/-- The determinant of the three vectors `a`, `b`, `c`. -/
noncomputable def d3 (a b c : Fin 3 → ℂ) : ℂ :=
  a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0
/-- The point `a ⊗ a'` (a matrix of rank at most one). -/
noncomputable def r1 (a a' : Fin 3 → ℂ) : Entry → ℂ := fun x => a x.1 * a' x.2
/-- The basis vector number `i`. -/
noncomputable def dl (i : Fin 3) : Fin 3 → ℂ := fun x => if x = i then 1 else 0
theorem eval_genericDeterminant (u : Entry → ℂ) : eval u genericDeterminant = dt u := by
  rw [genericDeterminant_eq]
  simp [dt]
theorem eval_linearForm (c u : Entry → ℂ) : eval u (linearForm c) = ∑ x, c x * u x := by
  simp [linearForm]
/-- On three points of rank one the polarisation of the determinant is a product of two determinants. -/
theorem pol_dt_r1 (a b c a' b' c' : Fin 3 → ℂ) :
    pol dt (r1 a a') (r1 b b') (r1 c c') = d3 a b c * d3 a' b' c' := by
  simp only [pol, dt, r1, d3, Pi.add_apply]
  ring
theorem d3_dl (i j k : Fin 3) : d3 (dl i) (dl j) (dl k) = eps i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp +decide [d3, dl, eps]
theorem sum_mul_unit (c : Entry → ℂ) (e : Entry) : ∑ x, c x * r1 (dl e.1) (dl e.2) x = c e := by
  rw [Finset.sum_eq_single e]
  · simp [r1, dl]
  · intro b _ hb
    simp only [r1, dl]
    by_cases h1 : b.1 = e.1
    · have h2 : b.2 ≠ e.2 := fun h2 => hb (Prod.ext h1 h2)
      simp [h2]
    · simp [h1]
  · intro h
    exact absurd (Finset.mem_univ e) h
theorem tensor_of_hasPowerSum {r : ℕ} : HasPowerSum r →
    ∃ c : Fin r → Entry → ℂ, ∀ e f g : Entry, 6 * ∑ k, c k e * c k f * c k g = T e f g := by
  rintro ⟨c, hc⟩
  refine ⟨c, fun e f g => ?_⟩
  have ev : ∀ u : Entry → ℂ, dt u = ∑ k, (∑ x, c k x * u x) ^ 3 := by
    intro u
    rw [← eval_genericDeterminant, hc, map_sum]
    simp only [map_pow, eval_linearForm]
  have hadd : ∀ (k : Fin r) (u v : Entry → ℂ),
      ∑ x, c k x * (u + v) x = ∑ x, c k x * u x + ∑ x, c k x * v x := by
    intro k u v
    simp [mul_add, Finset.sum_add_distrib]
  rw [T, ← d3_dl, ← d3_dl, ← pol_dt_r1]
  simp only [pol, ev, hadd, sum_mul_unit]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring
end Upper
open Module Matrix
open scoped Kronecker
/-! ## The symmetry `X ↦ A * X * B` and the slices -/

noncomputable def slice (g : Entry) : Matrix Entry Entry ℂ := Matrix.of fun e f => T e f g
noncomputable def congrL {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (M : Matrix ι ι K) :
    Matrix ι ι K →ₗ[K] Matrix ι ι K :=
  LinearMap.mulLeft K M ∘ₗ LinearMap.mulRight K Mᵀ
theorem congrL_apply {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (M X : Matrix ι ι K) :
    congrL M X = M * X * Mᵀ := by
  simp [congrL, mul_assoc]
noncomputable def epsMat (k : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => eps i j k
theorem epsMat_zero : epsMat 0 = !![0, 0, 0; 0, 0, 1; 0, -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp +decide [epsMat, eps]
theorem epsMat_one : epsMat 1 = !![0, 0, -1; 0, 0, 0; 1, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp +decide [epsMat, eps]
theorem epsMat_two : epsMat 2 = !![0, 1, 0; -1, 0, 0; 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp +decide [epsMat, eps]
theorem epsMat_congr (A : Matrix (Fin 3) (Fin 3) ℂ) (k : Fin 3) :
    ∑ k', A k k' • (A * epsMat k' * Aᵀ) = A.det • epsMat k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three, epsMat_zero, epsMat_one,
      epsMat_two] <;> ring
theorem slice_eq (g : Entry) : slice g = epsMat g.1 ⊗ₖ epsMat g.2 := by
  ext ⟨e1, e2⟩ ⟨f1, f2⟩
  simp [slice, T, epsMat]
theorem sum_smul_kronecker (a b : Fin 3 → ℂ) (X Y : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ) :
    ∑ g : Entry, (a g.1 * b g.2) • (X g.1 ⊗ₖ Y g.2) = (∑ k, a k • X k) ⊗ₖ (∑ k, b k • Y k) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    smul_eq_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring
/-- The matrix of `X ↦ A * X * B` on `Entry → ℂ`. -/
noncomputable def actMat (A B : Matrix (Fin 3) (Fin 3) ℂ) : Matrix Entry Entry ℂ := A ⊗ₖ Bᵀ
theorem slice_congr (A B : Matrix (Fin 3) (Fin 3) ℂ) (g : Entry) :
    ∑ g', actMat A B g g' • congrL (actMat A B) (slice g') = (A.det * B.det) • slice g := by
  have h : ∀ g' : Entry, actMat A B g g' • congrL (actMat A B) (slice g')
      = (A g.1 g'.1 * Bᵀ g.2 g'.2) • ((A * epsMat g'.1 * Aᵀ) ⊗ₖ (Bᵀ * epsMat g'.2 * Bᵀᵀ)) := by
    intro g'
    rw [congrL_apply, slice_eq, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    rfl
  simp only [h]
  rw [sum_smul_kronecker (fun k => A g.1 k) (fun k => Bᵀ g.2 k) (fun k => A * epsMat k * Aᵀ)
    (fun k => Bᵀ * epsMat k * Bᵀᵀ), epsMat_congr, epsMat_congr, Matrix.det_transpose, slice_eq,
    Matrix.smul_kronecker, Matrix.kronecker_smul, mul_smul]
/-- A vector of `Entry → ℂ` as a 3 by 3 matrix. -/
def toMat (x : Entry → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => x (i, j)
/-- A 3 by 3 matrix as a vector of `Entry → ℂ`. -/
def ofMat (X : Matrix (Fin 3) (Fin 3) ℂ) : Entry → ℂ := fun e => X e.1 e.2
@[simp] theorem toMat_ofMat (X : Matrix (Fin 3) (Fin 3) ℂ) : toMat (ofMat X) = X := rfl
@[simp] theorem ofMat_toMat (x : Entry → ℂ) : ofMat (toMat x) = x := rfl
/-- The action `X ↦ A * X * B` on `Entry → ℂ`. -/
noncomputable def act (A B : Matrix (Fin 3) (Fin 3) ℂ) (x : Entry → ℂ) : Entry → ℂ :=
  ofMat (A * toMat x * B)
theorem actMat_mulVec (A B : Matrix (Fin 3) (Fin 3) ℂ) (x : Entry → ℂ) :
    actMat A B *ᵥ x = act A B x := by
  ext ⟨i, j⟩
  simp only [actMat, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, act,
    ofMat, toMat, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i' _ => by ring
theorem act_act_inv {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (x : Entry → ℂ) : act A⁻¹ B⁻¹ (act A B x) = x := by
  have hA' : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hB' : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  simp only [act, toMat_ofMat]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA', Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB', Matrix.mul_one, ofMat_toMat]

/-! ## Normal forms of one vector -/
/-- The normal form of rank `r`: the diagonal matrix with `r` ones (`E₁₁`, `E₁₁ + E₂₂`, the identity). -/
noncomputable def nf (r : ℕ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) < r then 1 else 0
theorem nf_zero : nf 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nf]
theorem rank_nf (r : ℕ) (hr : r ≤ 3) : (nf r).rank = r := by
  rw [nf, Matrix.rank_diagonal]
  interval_cases r <;> simp [Fintype.card_subtype]
  decide
/-- Every pattern of three booleans can be sorted by a permutation. -/
theorem pattern : ∀ p : Fin 3 → Bool, ∃ (σ : Equiv.Perm (Fin 3)) (r : Fin 4),
    ∀ i : Fin 3, p (σ i) = decide ((i : ℕ) < (r : ℕ)) := by
  decide
theorem perm_diagonal (σ : Equiv.Perm (Fin 3)) (d : Fin 3 → ℂ) :
    Equiv.Perm.permMatrix ℂ σ * Matrix.diagonal d * Equiv.Perm.permMatrix ℂ σ.symm = Matrix.diagonal (d ∘ σ) := by
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
  simp
/-- Every 3 by 3 matrix is moved to the normal form of its rank by some `X ↦ A * X * B` with `A`, `B`
invertible. -/
theorem exists_mul_mul_eq_nf (X : Matrix (Fin 3) (Fin 3) ℂ) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A.det ≠ 0 ∧ B.det ≠ 0 ∧ A * X * B = nf X.rank := by
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form X
  have hV' : V.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det V).1 hV).ne_zero
  have hU' : U.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det U).1 hU).ne_zero
  obtain ⟨σ, r, hσ⟩ := pattern fun i => (e i).isLeft
  have hd : V * X * U = Matrix.diagonal fun i => if (e i).isLeft then (1 : ℂ) else 0 := by
    rw [h, ← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.submatrix_diagonal_equiv]
    refine congrArg _ (funext fun i => ?_)
    rcases he : e i with a | b <;> simp [he]
  have hP : (Equiv.Perm.permMatrix ℂ σ).det ≠ 0 := by
    rw [Matrix.det_permutation]
    simp
  have hQ : (Equiv.Perm.permMatrix ℂ σ.symm).det ≠ 0 := by
    rw [Matrix.det_permutation]
    simp
  have hA : (Equiv.Perm.permMatrix ℂ σ * V).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hP hV'
  have hB : (U * Equiv.Perm.permMatrix ℂ σ.symm).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hU' hQ
  have hn : Equiv.Perm.permMatrix ℂ σ * V * X * (U * Equiv.Perm.permMatrix ℂ σ.symm) = nf r := by
    have h1 : Equiv.Perm.permMatrix ℂ σ * V * X * (U * Equiv.Perm.permMatrix ℂ σ.symm)
        = Equiv.Perm.permMatrix ℂ σ * (V * X * U) * Equiv.Perm.permMatrix ℂ σ.symm := by
      simp only [Matrix.mul_assoc]
    rw [h1, hd, perm_diagonal]
    refine congrArg _ (funext fun i => ?_)
    simp [hσ i]
  have hr : X.rank = r := by
    have h2 := congrArg Matrix.rank hn
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hB),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hA),
      rank_nf _ (by omega)] at h2
    exact h2
  exact ⟨_, _, hA, hB, by rw [hr]; exact hn⟩
/-- Every vector is moved to the normal form of its rank by some `act A B` with `A`, `B` invertible. -/
theorem exists_act_eq_nf (u : Entry → ℂ) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A.det ≠ 0 ∧ B.det ≠ 0 ∧ act A B u = ofMat (nf (toMat u).rank) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_mul_mul_eq_nf (toMat u)
  exact ⟨A, B, hA, hB, congrArg ofMat h⟩
theorem toMat_rank_pos {u : Entry → ℂ} (hu : u ≠ 0) : 0 < (toMat u).rank := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨A, B, hA, hB, h⟩ := exists_mul_mul_eq_nf (toMat u)
  rw [h0, nf_zero] at h
  have hA' : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hB' : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have h1 : toMat u = A⁻¹ * (A * toMat u * B) * B⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA', Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB', Matrix.mul_one]
  rw [h, Matrix.mul_zero, Matrix.zero_mul] at h1
  apply hu
  have h2 := congrArg ofMat h1
  rw [ofMat_toMat] at h2
  rw [h2]
  rfl
theorem toMat_rank_le (u : Entry → ℂ) : (toMat u).rank ≤ 3 := by
  have h := Matrix.rank_le_card_width (toMat u)
  simpa using h
/-! ## The ranks of the slices -/
/-- The slice of the tensor `T` in the direction `G`: `sliceOf G e f = ∑ g, G g * T e f g`. It is twice the
symmetric matrix of the quadric `Z ↦ d/dt det (Z + t G)` at `t = 0`. -/
noncomputable def sliceOf (G : Entry → ℂ) : Matrix Entry Entry ℂ := ∑ g, G g • slice g
theorem sliceOf_apply (G : Entry → ℂ) (e f : Entry) : sliceOf G e f = ∑ g, G g * T e f g := by
  simp [sliceOf, Matrix.sum_apply, slice]
/-- Equivariance of the slices: `M * sliceOf (Aᵀ G Bᵀ) * Mᵀ = det A * det B • sliceOf G` for `M = actMat A B`. -/
theorem sliceOf_act (A B : Matrix (Fin 3) (Fin 3) ℂ) (G : Entry → ℂ) :
    congrL (actMat A B) (sliceOf (act Aᵀ Bᵀ G)) = (A.det * B.det) • sliceOf G := by
  have h1 : sliceOf (act Aᵀ Bᵀ G) = ∑ g, G g • ∑ g', actMat A B g g' • slice g' := by
    rw [← actMat_mulVec]
    unfold sliceOf
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, actMat, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun g _ => by ring
  rw [h1, map_sum]
  simp only [map_smul, map_sum, slice_congr]
  unfold sliceOf
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun g _ => smul_comm _ _ _
/-- The rank of `sliceOf G` is invariant under `G ↦ A * G * B` with `A`, `B` invertible. -/
theorem rank_sliceOf_act {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (G : Entry → ℂ) : (sliceOf (act A B G)).rank = (sliceOf G).rank := by
  have h := sliceOf_act Aᵀ Bᵀ G
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose, congrL_apply, Matrix.det_transpose,
    Matrix.det_transpose] at h
  have hM : IsUnit (actMat Aᵀ Bᵀ).det := by
    rw [actMat, Matrix.det_kronecker, Matrix.det_transpose, Matrix.det_transpose, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))
  have hMt : IsUnit (actMat Aᵀ Bᵀ)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact hM
  have h2 := congrArg Matrix.rank h
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hMt, Matrix.rank_mul_eq_right_of_isUnit_det _ _ hM] at h2
  rw [h2]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hA hB))
/-- `sliceOf G` as a map: the polar of the cofactor matrix (indices mod 3). -/
theorem sliceOf_mulVec (G y : Entry → ℂ) (i j : Fin 3) : (sliceOf G *ᵥ y) (i, j) =
    G (i + 1, j + 1) * y (i + 2, j + 2) + G (i + 2, j + 2) * y (i + 1, j + 1)
      - G (i + 1, j + 2) * y (i + 2, j + 1) - G (i + 2, j + 1) * y (i + 1, j + 2) := by
  fin_cases i <;> fin_cases j <;>
    simp +decide [sliceOf, slice, Matrix.mulVec, dotProduct, Matrix.sum_apply, T, eps,
      Fintype.sum_prod_type, Fin.sum_univ_three] <;> ring
/-- A matrix `H * F` with `H` left invertible and `F` right invertible, through `Fin r`, has rank `r`. -/
theorem rank_eq_of_factor {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ} (S : Matrix ι ι ℂ)
    (H : Matrix ι (Fin r) ℂ) (F : Matrix (Fin r) ι ℂ) (H' : Matrix (Fin r) ι ℂ) (F' : Matrix ι (Fin r) ℂ)
    (hS : S = H * F) (hH : H' * H = 1) (hF : F * F' = 1) : S.rank = r := by
  apply le_antisymm
  · rw [hS]
    exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height F).trans (by simp))
  · have h1 : H' * S * F' = 1 := by
      rw [hS, ← Matrix.mul_assoc, hH, Matrix.one_mul, hF]
    calc r = (H' * S * F').rank := by rw [h1, Matrix.rank_one, Fintype.card_fin]
      _ ≤ (H' * S).rank := Matrix.rank_mul_le_left _ _
      _ ≤ S.rank := Matrix.rank_mul_le_right _ _
/-- The matrix unit `E i j` as a vector. -/
noncomputable def eu (i j : Fin 3) : Entry → ℂ := Pi.single (i, j) 1
theorem rank_sliceOf_nf_one : (sliceOf (ofMat (nf 1))).rank = 4 := by
  refine rank_eq_of_factor (r := 4) _ (Matrix.of ![eu 1 1, eu 2 2, eu 1 2, eu 2 1])ᵀ
    (Matrix.of ![eu 2 2, eu 1 1, -eu 2 1, -eu 1 2]) (Matrix.of ![eu 1 1, eu 2 2, eu 1 2, eu 2 1])
    (Matrix.of ![eu 2 2, eu 1 1, -eu 2 1, -eu 1 2])ᵀ ?_ ?_ ?_
  · refine Matrix.mulVec_injective (funext fun y => ?_)
    rw [← Matrix.mulVec_mulVec]
    ext ⟨i, j⟩
    rw [sliceOf_mulVec]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fintype.sum_prod_type, Fin.sum_univ_three, eu,
        ofMat, nf, Pi.single_apply]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, eu, Pi.single_apply]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, eu, Pi.single_apply]
theorem rank_sliceOf_nf_two : (sliceOf (ofMat (nf 2))).rank = 6 := by
  refine rank_eq_of_factor (r := 6) _
    (Matrix.of ![eu 2 2, eu 0 0 + eu 1 1, eu 0 2, eu 2 0, eu 1 2, eu 2 1])ᵀ
    (Matrix.of ![eu 0 0 + eu 1 1, eu 2 2, -eu 2 0, -eu 0 2, -eu 2 1, -eu 1 2])
    (Matrix.of ![eu 2 2, eu 0 0, eu 0 2, eu 2 0, eu 1 2, eu 2 1])
    (Matrix.of ![eu 0 0, eu 2 2, -eu 2 0, -eu 0 2, -eu 2 1, -eu 1 2])ᵀ ?_ ?_ ?_
  · refine Matrix.mulVec_injective (funext fun y => ?_)
    rw [← Matrix.mulVec_mulVec]
    ext ⟨i, j⟩
    rw [sliceOf_mulVec]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fintype.sum_prod_type, Fin.sum_univ_three, eu,
        ofMat, nf, Pi.single_apply]
    ring
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, eu, Pi.single_apply]
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, eu, Pi.single_apply]
theorem rank_sliceOf_nf_three : (sliceOf (ofMat (nf 3))).rank = 9 := by
  have hs : Function.Surjective (sliceOf (ofMat (nf 3))).mulVecLin := by
    intro z
    refine ⟨fun e => (z (0, 0) + z (1, 1) + z (2, 2)) / 2 * (if e.1 = e.2 then 1 else 0) - z (e.2, e.1), ?_⟩
    ext ⟨i, j⟩
    rw [Matrix.mulVecLin_apply, sliceOf_mulVec]
    fin_cases i <;> fin_cases j <;> simp [ofMat, nf] <;> ring
  rw [Matrix.rank, LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fintype_fun_eq_card]
  simp
/-- The rank of `sliceOf G` depends only on the rank of `G` as a 3 by 3 matrix. -/
theorem rank_sliceOf (G : Entry → ℂ) :
    (sliceOf G).rank = (sliceOf (ofMat (nf (toMat G).rank))).rank := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_act_eq_nf G
  rw [← h, rank_sliceOf_act hA hB]
theorem rank_sliceOf_one {G : Entry → ℂ} (h : (toMat G).rank = 1) : (sliceOf G).rank = 4 := by
  rw [rank_sliceOf, h, rank_sliceOf_nf_one]
theorem rank_sliceOf_two {G : Entry → ℂ} (h : (toMat G).rank = 2) : (sliceOf G).rank = 6 := by
  rw [rank_sliceOf, h, rank_sliceOf_nf_two]
theorem rank_sliceOf_three {G : Entry → ℂ} (h : (toMat G).rank = 3) : (sliceOf G).rank = 9 := by
  rw [rank_sliceOf, h, rank_sliceOf_nf_three]
/-! ## Points of rank one -/
/-- The basis vector number `i` of `ℂ³`. -/
noncomputable def bv (i : Fin 3) : Fin 3 → ℂ := Pi.single i 1
theorem ofMat_vecMulVec_bv (i j : Fin 3) : ofMat (Matrix.vecMulVec (bv i) (bv j)) = eu i j := by
  ext ⟨a, b⟩
  by_cases ha : a = i <;> by_cases hb : b = j <;>
    simp [ofMat, eu, bv, Matrix.vecMulVec_apply, ha, hb]
theorem nf_one_vecMulVec : nf 1 = Matrix.vecMulVec (bv 0) (bv 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nf, bv, Matrix.vecMulVec_apply]
/-- A matrix of rank one is a product of a column and a row. -/
theorem exists_vecMulVec_of_rank_one {X : Matrix (Fin 3) (Fin 3) ℂ} (h : X.rank = 1) :
    ∃ b b' : Fin 3 → ℂ, X = Matrix.vecMulVec b b' := by
  obtain ⟨A, B, hA, hB, hn⟩ := exists_mul_mul_eq_nf X
  rw [h] at hn
  have hA' : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hB' : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have h1 : X = A⁻¹ * (A * X * B) * B⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA', Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB', Matrix.mul_one]
  refine ⟨A⁻¹ *ᵥ bv 0, bv 0 ᵥ* B⁻¹, ?_⟩
  rw [h1, hn, nf_one_vecMulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
theorem ofMat_nf_one : ofMat (nf 1) = eu 0 0 := by
  rw [nf_one_vecMulVec, ofMat_vecMulVec_bv]
/-! ## Rank inequality, slices, orthogonal complements, decompositions -/

/-! ## Sylvester's inequality and the rank inequality (any field) -/
section RankInequality
variable {K : Type*} [Field K]
/-- Sylvester's rank inequality for linear maps: `rank f + rank g ≤ rank (f ∘ g) + dim V`. -/
theorem finrank_range_add_le_comp {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂]
    [Module K V₂] [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₂] (f : V₂ →ₗ[K] V₃)
    (g : V₁ →ₗ[K] V₂) :
    finrank K (LinearMap.range f) + finrank K (LinearMap.range g)
      ≤ finrank K (LinearMap.range (f ∘ₗ g)) + finrank K V₂ := by
  have h1 := (f.domRestrict (LinearMap.range g)).finrank_range_add_finrank_ker
  have h2 := f.finrank_range_add_finrank_ker
  have h3 : finrank K (LinearMap.ker (f.domRestrict (LinearMap.range g)))
      ≤ finrank K (LinearMap.ker f) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have h4 : LinearMap.range (f.domRestrict (LinearMap.range g)) = LinearMap.range (f ∘ₗ g) := by
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  rw [h4] at h1
  omega
/-- Sylvester's rank inequality for matrices: `rank A + rank B ≤ rank (A * B) + m`. -/
theorem rank_add_rank_le_rank_mul_add {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m K) (B : Matrix m n K) :
    A.rank + B.rank ≤ (A * B).rank + Fintype.card m := by
  classical
  have h := finrank_range_add_le_comp A.mulVecLin B.mulVecLin
  rw [← Matrix.mulVecLin_mul, Module.finrank_fintype_fun_eq_card] at h
  exact h
/-- The matrix whose columns are the members of a family of vectors. -/
def colMatrix {ι κ : Type*} (v : κ → ι → K) : Matrix ι κ K := Matrix.of fun i k => v k i
theorem rank_colMatrix {ι κ : Type*} [Fintype κ] (v : κ → ι → K) :
    (colMatrix v).rank = finrank K (Submodule.span K (Set.range v)) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  rfl
theorem sum_smul_vecMulVec_eq {ι κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ι → K) (w : κ → K) :
    ∑ k, w k • Matrix.vecMulVec (v k) (v k) = colMatrix v * Matrix.diagonal w * (colMatrix v)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_diagonal,
    Matrix.transpose_apply, colMatrix, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring
/-- The rank inequality: a combination of `t` symmetric rank-one matrices `v k ⊗ v k` with all weights non-zero has
rank at least `2 * dim (span v) - t`. -/
theorem rank_sum_smul_vecMulVec_ge {ι κ : Type*} [Fintype ι] [Fintype κ] (v : κ → ι → K) (w : κ → K)
    (hw : ∀ k, w k ≠ 0) :
    2 * finrank K (Submodule.span K (Set.range v))
      ≤ (∑ k, w k • Matrix.vecMulVec (v k) (v k)).rank + Fintype.card κ := by
  classical
  have hD : IsUnit (Matrix.diagonal w).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hw k
  have h := rank_add_rank_le_rank_mul_add (colMatrix v * Matrix.diagonal w) (colMatrix v)ᵀ
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hD, Matrix.rank_transpose, rank_colMatrix,
    ← sum_smul_vecMulVec_eq] at h
  omega
end RankInequality
/-! ## The slices -/
theorem eps_swap (i j k : Fin 3) : eps j i k = -eps i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp +decide [eps]
theorem T_symm (e f g : Entry) : T f e g = T e f g := by
  simp only [T, eps_swap e.1 f.1, eps_swap e.2 f.2]
  ring
theorem sliceOf_transpose (X : Entry → ℂ) : (sliceOf X)ᵀ = sliceOf X := by
  ext e f
  simp only [Matrix.transpose_apply, sliceOf_apply, T_symm]
theorem T_pick (g g' : Entry) :
    T (g.1 + 1, g.2 + 1) (g.1 + 2, g.2 + 2) g' = if g' = g then 1 else 0 := by
  obtain ⟨i, j⟩ := g
  obtain ⟨k, l⟩ := g'
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp +decide [T, eps]
/-- The nine slices are linearly independent. -/
theorem sliceOf_eq_zero {X : Entry → ℂ} (h : sliceOf X = 0) : X = 0 := by
  funext g
  have h1 := congrFun (congrFun h (g.1 + 1, g.2 + 1)) (g.1 + 2, g.2 + 2)
  rw [sliceOf_apply] at h1
  simpa [T_pick] using h1
/-- `sliceOf X` is symmetric, as a pairing. -/
theorem sliceOf_mulVec_dotProduct (X y z : Entry → ℂ) :
    (sliceOf X *ᵥ y) ⬝ᵥ z = (sliceOf X *ᵥ z) ⬝ᵥ y := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, sliceOf_transpose]
/-- For `X` of rank one, `X` lies in the kernel of `sliceOf X`. -/
theorem sliceOf_mulVec_self_of_rank_one {X : Entry → ℂ} (h : (toMat X).rank = 1) :
    sliceOf X *ᵥ X = 0 := by
  obtain ⟨a, b, hab⟩ := exists_vecMulVec_of_rank_one h
  have hX : ∀ i j, X (i, j) = a i * b j := fun i j => congrFun (congrFun hab i) j
  funext ⟨i, j⟩
  rw [sliceOf_mulVec]
  simp only [hX, Pi.zero_apply]
  ring
/-- For `X` of rank one, the image of `sliceOf X` is orthogonal to `X`. -/
theorem sliceOf_mulVec_dotProduct_self_of_rank_one {X : Entry → ℂ} (h : (toMat X).rank = 1)
    (y : Entry → ℂ) : (sliceOf X *ᵥ y) ⬝ᵥ X = 0 := by
  rw [sliceOf_mulVec_dotProduct, sliceOf_mulVec_self_of_rank_one h, zero_dotProduct]
theorem ne_zero_of_toMat_rank_ne_zero {X : Entry → ℂ} (h : (toMat X).rank ≠ 0) : X ≠ 0 := by
  rintro rfl
  exact h (by rw [show toMat (0 : Entry → ℂ) = 0 from rfl, Matrix.rank_zero])
/-! ## Orthogonal complement for the pairing `⬝ᵥ` (bilinear, not Hermitian) -/
/-- The orthogonal of a subspace for the dot product. -/
def perp (W : Submodule ℂ (Entry → ℂ)) : Submodule ℂ (Entry → ℂ) where
  carrier := {Y | ∀ w ∈ W, w ⬝ᵥ Y = 0}
  add_mem' := by
    intro Y Z hY hZ w hw
    rw [dotProduct_add, hY w hw, hZ w hw, add_zero]
  zero_mem' := by
    intro w _
    exact dotProduct_zero w
  smul_mem' := by
    intro a Y hY w hw
    rw [dotProduct_smul, hY w hw, smul_zero]
theorem mem_perp_iff {W : Submodule ℂ (Entry → ℂ)} {Y : Entry → ℂ} :
    Y ∈ perp W ↔ ∀ w ∈ W, w ⬝ᵥ Y = 0 := Iff.rfl
theorem mem_perp_span_iff {S : Set (Entry → ℂ)} {Y : Entry → ℂ} :
    Y ∈ perp (Submodule.span ℂ S) ↔ ∀ w ∈ S, w ⬝ᵥ Y = 0 := by
  refine ⟨fun h w hw => h w (Submodule.subset_span hw), fun h w hw => ?_⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact zero_dotProduct Y
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
theorem perp_eq_comap (W : Submodule ℂ (Entry → ℂ)) :
    perp W = W.dualAnnihilator.comap (dotProductEquiv ℂ Entry).toLinearMap := by
  ext Y
  rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator, mem_perp_iff]
  refine forall₂_congr fun w _ => ?_
  rw [dotProduct_comm]
  rfl
/-- `dim W^⊥ + dim W = 9`. -/
theorem finrank_perp_add (W : Submodule ℂ (Entry → ℂ)) : finrank ℂ (perp W) + finrank ℂ W = 9 := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h2 : finrank ℂ (perp W) = finrank ℂ W.dualAnnihilator := by
    rw [perp_eq_comap, Submodule.comap_equiv_eq_map_symm]
    exact LinearEquiv.finrank_map_eq _ _
  have h3 : finrank ℂ (Entry → ℂ) = 9 := by
    rw [Module.finrank_fintype_fun_eq_card]
    rfl
  omega
/-! ## Decompositions

Notation in the comments below, for a family of forms `c` and a point `X`: `⟨c k, X⟩ = c k ⬝ᵥ X`; the form
number `k` is alive at `X` when `⟨c k, X⟩ ≠ 0`; `t(X)` is the number of forms alive at `X`; `U(X)` is their
span and `D(X)` its dimension; `U(X)^⊥ = perp (U c X)`, of dimension `d(X) = 9 - D(X)`; `Q_X = sliceOf X` and
`ρ(X)` is its rank. -/
section Decomposition
variable {κ : Type*} [Fintype κ]
/-- `c` is a decomposition with scalar `s`, in tensor form: `∑ k, c k e * c k f * c k g = s * T e f g`
(that is, `∑ k, ⟨c k, x⟩ ^ 3 = 6 * s * det x`). -/
def Dec (s : ℂ) (c : κ → Entry → ℂ) : Prop :=
  ∀ e f g, ∑ k, c k e * c k f * c k g = s * T e f g
open Classical in
/-- The forms alive at `X`: the `k` with `⟨c k, X⟩ ≠ 0`. -/
noncomputable def alive (c : κ → Entry → ℂ) (X : Entry → ℂ) : Finset κ :=
  Finset.univ.filter fun k => c k ⬝ᵥ X ≠ 0
theorem mem_alive {c : κ → Entry → ℂ} {X : Entry → ℂ} {k : κ} : k ∈ alive c X ↔ c k ⬝ᵥ X ≠ 0 := by
  simp [alive]
/-- The span of the forms alive at `X`. -/
noncomputable def U (c : κ → Entry → ℂ) (X : Entry → ℂ) : Submodule ℂ (Entry → ℂ) :=
  Submodule.span ℂ (c '' (alive c X : Set κ))
theorem mem_U_of_alive {c : κ → Entry → ℂ} {X : Entry → ℂ} {k : κ} (hk : k ∈ alive c X) :
    c k ∈ U c X :=
  Submodule.subset_span ⟨k, hk, rfl⟩
theorem mem_perp_U_iff {c : κ → Entry → ℂ} {X Y : Entry → ℂ} :
    Y ∈ perp (U c X) ↔ ∀ k ∈ alive c X, c k ⬝ᵥ Y = 0 := by
  unfold U
  rw [mem_perp_span_iff]
  exact ⟨fun h k hk => h (c k) ⟨k, hk, rfl⟩, by rintro h _ ⟨k, hk, rfl⟩; exact h k hk⟩
/-- A sum weighted by the values `⟨c k, X⟩` runs over the alive forms only. -/
theorem sum_alive {M : Type*} [AddCommMonoid M] [Module ℂ M] (c : κ → Entry → ℂ) (X : Entry → ℂ)
    (F : κ → M) : ∑ k ∈ alive c X, (c k ⬝ᵥ X) • F k = ∑ k, (c k ⬝ᵥ X) • F k := by
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
  rw [mem_alive, not_not] at hk
  rw [hk, zero_smul]
variable {s : ℂ} {c : κ → Entry → ℂ}
/-- The slice of a decomposition: `s • Q_X = ∑ k, ⟨c k, X⟩ • c k (c k)ᵀ`. -/
theorem Dec.smul_sliceOf (hc : Dec s c) (X : Entry → ℂ) :
    s • sliceOf X = ∑ k, (c k ⬝ᵥ X) • Matrix.vecMulVec (c k) (c k) := by
  ext e f
  simp only [Matrix.smul_apply, sliceOf_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  calc s * (X g * T e f g) = X g * (s * T e f g) := by ring
    _ = X g * ∑ k, c k e * c k f * c k g := by rw [hc e f g]
    _ = ∑ k, c k g * X g * (c k e * c k f) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
/-- The same, with the alive forms only. -/
theorem Dec.smul_sliceOf_alive (hc : Dec s c) (X : Entry → ℂ) :
    s • sliceOf X = ∑ k ∈ alive c X, (c k ⬝ᵥ X) • Matrix.vecMulVec (c k) (c k) := by
  rw [sum_alive, hc.smul_sliceOf]
/-- The same, applied to a vector: `s • Q_X y = ∑ k alive, ⟨c k, X⟩ ⟨c k, y⟩ • c k`. -/
theorem Dec.smul_sliceOf_mulVec (hc : Dec s c) (X y : Entry → ℂ) :
    s • (sliceOf X *ᵥ y) = ∑ k ∈ alive c X, ((c k ⬝ᵥ X) * (c k ⬝ᵥ y)) • c k := by
  rw [← Matrix.smul_mulVec, hc.smul_sliceOf_alive, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  generalize c k ⬝ᵥ X = t
  funext e
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    Pi.smul_apply]
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by ring
/-- Some form is alive at `X ≠ 0`. -/
theorem Dec.alive_nonempty (hc : Dec s c) (hs : s ≠ 0) {X : Entry → ℂ} (hX : X ≠ 0) :
    (alive c X).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := hc.smul_sliceOf_alive X
  rw [h, Finset.sum_empty] at h1
  exact hX (sliceOf_eq_zero ((smul_eq_zero.mp h1).resolve_left hs))
/-- The image of `Q_X` lies in `U(X)`. -/
theorem Dec.sliceOf_mulVec_mem (hc : Dec s c) (hs : s ≠ 0) (X y : Entry → ℂ) :
    sliceOf X *ᵥ y ∈ U c X := by
  have h : sliceOf X *ᵥ y = s⁻¹ • ∑ k ∈ alive c X, ((c k ⬝ᵥ X) * (c k ⬝ᵥ y)) • c k := by
    rw [← hc.smul_sliceOf_mulVec, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (mem_U_of_alive hk))
/-- The same, as an inclusion of subspaces. -/
theorem Dec.range_sliceOf_le (hc : Dec s c) (hs : s ≠ 0) (X : Entry → ℂ) :
    LinearMap.range (sliceOf X).mulVecLin ≤ U c X := by
  rintro _ ⟨y, rfl⟩
  exact hc.sliceOf_mulVec_mem hs X y
/-- The same, for ranks: `ρ(X) ≤ D(X)`. -/
theorem Dec.rank_sliceOf_le (hc : Dec s c) (hs : s ≠ 0) (X : Entry → ℂ) :
    (sliceOf X).rank ≤ finrank ℂ (U c X) :=
  Submodule.finrank_mono (hc.range_sliceOf_le hs X)
/-- `U(X)^⊥ ⊆ ker Q_X`. -/
theorem Dec.sliceOf_mulVec_eq_zero (hc : Dec s c) (hs : s ≠ 0) {X Y : Entry → ℂ}
    (hY : Y ∈ perp (U c X)) : sliceOf X *ᵥ Y = 0 := by
  have h := hc.smul_sliceOf_mulVec X Y
  rw [Finset.sum_eq_zero fun k hk => by rw [mem_perp_U_iff.mp hY k hk, mul_zero, zero_smul]] at h
  exact (smul_eq_zero.mp h).resolve_left hs
/-- `X ∉ U(X)^⊥` for `X ≠ 0`. -/
theorem Dec.not_mem_perp_U_self (hc : Dec s c) (hs : s ≠ 0) {X : Entry → ℂ} (hX : X ≠ 0) :
    X ∉ perp (U c X) := by
  intro h
  obtain ⟨k, hk⟩ := hc.alive_nonempty hs hX
  exact mem_alive.mp hk (mem_perp_U_iff.mp h k hk)
/-- The count: `t(X) + ρ(X) ≥ 2 D(X)`. -/
theorem Dec.two_mul_finrank_U_le (hc : Dec s c) (hs : s ≠ 0) (X : Entry → ℂ) :
    2 * finrank ℂ (U c X) ≤ (alive c X).card + (sliceOf X).rank := by
  have h := rank_sum_smul_vecMulVec_ge (fun k : alive c X => c k)
    (fun k => s⁻¹ * (c k ⬝ᵥ X)) (fun k => mul_ne_zero (inv_ne_zero hs) (mem_alive.mp k.2))
  have h1 : ∑ k : alive c X, (s⁻¹ * (c k ⬝ᵥ X)) • Matrix.vecMulVec (c k) (c k) = sliceOf X := by
    rw [Finset.sum_coe_sort (alive c X) fun k => (s⁻¹ * (c k ⬝ᵥ X)) • Matrix.vecMulVec (c k) (c k)]
    simp only [mul_smul]
    rw [← Finset.smul_sum, ← hc.smul_sliceOf_alive, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have h2 : Set.range (fun k : alive c X => c k) = c '' (alive c X : Set κ) := by
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
  rw [h1, h2, Fintype.card_coe] at h
  unfold U
  omega
/-- If `Y ∈ U(X)^⊥`, no form is alive at both `X` and `Y`. -/
theorem disjoint_alive_of_mem_perp {c : κ → Entry → ℂ} {X Y : Entry → ℂ} (hY : Y ∈ perp (U c X)) :
    Disjoint (alive c Y) (alive c X) := by
  rw [Finset.disjoint_left]
  intro k hkY hkX
  exact mem_alive.mp hkY (mem_perp_U_iff.mp hY k hkX)
/-- The relation `Y ∈ U(X)^⊥` is symmetric. -/
theorem mem_perp_U_symm {c : κ → Entry → ℂ} {X Y : Entry → ℂ} (hY : Y ∈ perp (U c X)) :
    X ∈ perp (U c Y) := by
  rw [mem_perp_U_iff]
  intro k hk
  by_contra h
  exact Finset.disjoint_left.mp (disjoint_alive_of_mem_perp hY) hk (mem_alive.mpr h)
/-- `dim U(X)^⊥ = 9 - D(X)`. -/
theorem finrank_perp_U (c : κ → Entry → ℂ) (X : Entry → ℂ) :
    finrank ℂ (perp (U c X)) + finrank ℂ (U c X) = 9 :=
  finrank_perp_add _
/-! ## Points of rank one and two: first bounds -/
/-- For `X` of rank one, `D(X) ≥ 5`. -/
theorem Dec.five_le_finrank_U (hc : Dec s c) (hs : s ≠ 0) {X : Entry → ℂ} (h : (toMat X).rank = 1) :
    5 ≤ finrank ℂ (U c X) := by
  have hX : X ≠ 0 := ne_zero_of_toMat_rank_ne_zero (by omega)
  obtain ⟨k, hk⟩ := hc.alive_nonempty hs hX
  have hlt : LinearMap.range (sliceOf X).mulVecLin < U c X := by
    refine lt_of_le_of_ne (hc.range_sliceOf_le hs X) fun heq => ?_
    have hmem : c k ∈ LinearMap.range (sliceOf X).mulVecLin := by
      rw [heq]
      exact mem_U_of_alive hk
    obtain ⟨y, hy⟩ := hmem
    apply mem_alive.mp hk
    rw [← hy]
    exact sliceOf_mulVec_dotProduct_self_of_rank_one h y
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h4 : finrank ℂ (LinearMap.range (sliceOf X).mulVecLin) = 4 := rank_sliceOf_one h
  omega
/-- For `X` of rank one, `t(X) ≥ 6`. -/
theorem Dec.six_le_card_alive_of_rank_one (hc : Dec s c) (hs : s ≠ 0) {X : Entry → ℂ}
    (h : (toMat X).rank = 1) : 6 ≤ (alive c X).card := by
  have h1 := hc.five_le_finrank_U hs h
  have h2 := hc.two_mul_finrank_U_le hs X
  rw [rank_sliceOf_one h] at h2
  omega
/-- For `X` of rank two, `D(X) ≥ 6`. -/
theorem Dec.six_le_finrank_U (hc : Dec s c) (hs : s ≠ 0) {X : Entry → ℂ} (h : (toMat X).rank = 2) :
    6 ≤ finrank ℂ (U c X) := by
  have h1 := hc.rank_sliceOf_le hs X
  rw [rank_sliceOf_two h] at h1
  exact h1
/-- For `X` of rank two, `t(X) ≥ 6`. -/
theorem Dec.six_le_card_alive_of_rank_two (hc : Dec s c) (hs : s ≠ 0) {X : Entry → ℂ}
    (h : (toMat X).rank = 2) : 6 ≤ (alive c X).card := by
  have h1 := hc.six_le_finrank_U hs h
  have h2 := hc.two_mul_finrank_U_le hs X
  rw [rank_sliceOf_two h] at h2
  omega
end Decomposition
/-! ## The lower bound: kernels of the slices -/

/-- The kernel of `sliceOf X`. -/
noncomputable def kerS (X : Entry → ℂ) : Submodule ℂ (Entry → ℂ) := LinearMap.ker (sliceOf X).mulVecLin
theorem mem_kerS {X Y : Entry → ℂ} : Y ∈ kerS X ↔ sliceOf X *ᵥ Y = 0 := by
  rw [kerS, LinearMap.mem_ker, Matrix.mulVecLin_apply]
/-- `nullSp W = ⋂_{Y ∈ W} ker (sliceOf Y)`: the orthogonal of `∑_{Y ∈ W} im (sliceOf Y)`. -/
noncomputable def nullSp (W : Submodule ℂ (Entry → ℂ)) : Submodule ℂ (Entry → ℂ) where
  carrier := {Z | ∀ Y ∈ W, sliceOf Y *ᵥ Z = 0}
  add_mem' := by
    intro Z Z' hZ hZ' Y hY
    rw [Matrix.mulVec_add, hZ Y hY, hZ' Y hY, add_zero]
  zero_mem' := by
    intro Y _
    exact Matrix.mulVec_zero _
  smul_mem' := by
    intro a Z hZ Y hY
    rw [Matrix.mulVec_smul, hZ Y hY, smul_zero]
theorem mem_nullSp {W : Submodule ℂ (Entry → ℂ)} {Z : Entry → ℂ} :
    Z ∈ nullSp W ↔ ∀ Y ∈ W, sliceOf Y *ᵥ Z = 0 := Iff.rfl
/-- The action `X ↦ A * X * B` as a linear map. -/
noncomputable def actL (A B : Matrix (Fin 3) (Fin 3) ℂ) : (Entry → ℂ) →ₗ[ℂ] (Entry → ℂ) :=
  (actMat A B).mulVecLin
theorem actL_apply (A B : Matrix (Fin 3) (Fin 3) ℂ) (x : Entry → ℂ) : actL A B x = act A B x := by
  rw [actL, Matrix.mulVecLin_apply, actMat_mulVec]

/-- `dim ker (sliceOf X) = 9 - ρ(X)`. -/
theorem finrank_kerS (X : Entry → ℂ) : finrank ℂ (kerS X) + (sliceOf X).rank = 9 := by
  have h := (sliceOf X).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h
  have h9 : Fintype.card Entry = 9 := rfl
  have hr : (sliceOf X).rank = finrank ℂ (LinearMap.range (sliceOf X).mulVecLin) := rfl
  unfold kerS
  omega
/-- `sliceOf X *ᵥ Y` is symmetric in `X`, `Y` (it is the polar of the cofactor matrix). -/
theorem sliceOf_mulVec_comm (X Y : Entry → ℂ) : sliceOf X *ᵥ Y = sliceOf Y *ᵥ X := by
  funext ⟨i, j⟩
  rw [sliceOf_mulVec, sliceOf_mulVec]
  ring
theorem mem_kerS_comm {X Y : Entry → ℂ} : Y ∈ kerS X ↔ X ∈ kerS Y := by
  rw [mem_kerS, mem_kerS, sliceOf_mulVec_comm]
theorem K_actMat_transpose (A B : Matrix (Fin 3) (Fin 3) ℂ) : (actMat A B)ᵀ = actMat Aᵀ Bᵀ := by
  unfold actMat
  exact (Matrix.kroneckerMap_transpose _ _ _).symm
theorem K_act_zero (A B : Matrix (Fin 3) (Fin 3) ℂ) : act A B 0 = 0 := by
  rw [← actL_apply, map_zero]
/-- Transport of the slice map: with `M = actMat A B`,
`M (sliceOf (Aᵀ G Bᵀ) (Aᵀ z Bᵀ)) = det A * det B • sliceOf G z`. (From `sliceOf_act`.) -/
theorem sliceOf_act_mulVec (A B : Matrix (Fin 3) (Fin 3) ℂ) (G z : Entry → ℂ) :
    act A B (sliceOf (act Aᵀ Bᵀ G) *ᵥ act Aᵀ Bᵀ z) = (A.det * B.det) • (sliceOf G *ᵥ z) := by
  calc act A B (sliceOf (act Aᵀ Bᵀ G) *ᵥ act Aᵀ Bᵀ z)
      = actMat A B *ᵥ (sliceOf (act Aᵀ Bᵀ G) *ᵥ (actMat Aᵀ Bᵀ *ᵥ z)) := by
        rw [actMat_mulVec, actMat_mulVec]
    _ = (actMat A B * sliceOf (act Aᵀ Bᵀ G) * (actMat A B)ᵀ) *ᵥ z := by
        rw [K_actMat_transpose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (A.det * B.det) • (sliceOf G *ᵥ z) := by
        rw [← congrL_apply, sliceOf_act, Matrix.smul_mulVec]
theorem K_actL_injective {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Function.Injective (actL A B) := by
  refine Function.LeftInverse.injective (g := actL A⁻¹ B⁻¹) fun x => ?_
  rw [actL_apply, actL_apply, act_act_inv hA hB]
/-- Kernels are carried along by the action. -/
theorem mem_kerS_act {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    {X Y : Entry → ℂ} : act A B Y ∈ kerS (act A B X) ↔ Y ∈ kerS X := by
  have h := sliceOf_act_mulVec Aᵀ Bᵀ X Y
  rw [Matrix.transpose_transpose, Matrix.transpose_transpose, Matrix.det_transpose,
    Matrix.det_transpose] at h
  have hA' : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hB' : Bᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  rw [mem_kerS, mem_kerS]
  constructor
  · intro h0
    rw [h0, K_act_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (mul_ne_zero hA hB)
  · intro h0
    rw [h0, smul_zero] at h
    have h1 : actL Aᵀ Bᵀ (sliceOf (act A B X) *ᵥ act A B Y) = actL Aᵀ Bᵀ 0 := by
      rw [actL_apply, h, map_zero]
    exact K_actL_injective hA' hB' h1
/-- `act A B` is injective for invertible `A`, `B`. -/
theorem actL_injective {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Function.Injective (actL A B) := by
  exact K_actL_injective hA hB
/-- The rank of a point as a 3 by 3 matrix is invariant under the action. -/
theorem rank_toMat_act {A B : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (Y : Entry → ℂ) : (toMat (act A B Y)).rank = (toMat Y).rank := by
  have h : toMat (act A B Y) = A * toMat Y * B := rfl
  rw [h, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hB),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr hA)]
/-- If `sliceOf X` kills `Y` and `X ≠ 0`, then `Y` is singular. (Else `sliceOf Y` is invertible,
`rank_sliceOf_three`, and `X ∈ ker (sliceOf Y)`.) -/
theorem toMat_rank_le_two_of_mem_kerS {X Y : Entry → ℂ} (hX : X ≠ 0) (hY : Y ∈ kerS X) :
    (toMat Y).rank ≤ 2 := by
  by_contra h
  have h3 : (toMat Y).rank = 3 := by
    have := toMat_rank_le Y
    omega
  have h9 := rank_sliceOf_three h3
  have hk := finrank_kerS Y
  have hbot : kerS Y = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hXk : X ∈ kerS Y := mem_kerS_comm.mp hY
  rw [hbot, Submodule.mem_bot] at hXk
  exact hX hXk
theorem K_rank_sliceOf_nf_zero : (sliceOf (ofMat (nf 0))).rank = 0 := by
  have h : sliceOf (ofMat (nf 0)) = 0 := by
    rw [nf_zero]
    simp [sliceOf, ofMat]
  rw [h, Matrix.rank_zero]
/-- `ρ(Y) ≤ 6` for singular `Y`. -/
theorem rank_sliceOf_le_six {Y : Entry → ℂ} (h : (toMat Y).rank ≤ 2) : (sliceOf Y).rank ≤ 6 := by
  rw [rank_sliceOf]
  have h0 := K_rank_sliceOf_nf_zero
  have h1 := rank_sliceOf_nf_one
  have h2 := rank_sliceOf_nf_two
  generalize (toMat Y).rank = r at h ⊢
  interval_cases r <;> omega
/-- `ρ(Y) ≤ 4` for `Y` of rank at most one. -/
theorem rank_sliceOf_le_four {Y : Entry → ℂ} (h : (toMat Y).rank ≤ 1) : (sliceOf Y).rank ≤ 4 := by
  rw [rank_sliceOf]
  have h0 := K_rank_sliceOf_nf_zero
  have h1 := rank_sliceOf_nf_one
  generalize (toMat Y).rank = r at h ⊢
  interval_cases r <;> omega
/-- The matrices `a b'ᵀ` lie in the kernel of `sliceOf (a bᵀ)` (same column vector `a`). -/
theorem vecMulVec_mem_kerS (a b b' : Fin 3 → ℂ) :
    ofMat (Matrix.vecMulVec a b') ∈ kerS (ofMat (Matrix.vecMulVec a b)) := by
  rw [mem_kerS]
  funext ⟨i, j⟩
  rw [sliceOf_mulVec]
  simp only [ofMat, Matrix.vecMulVec_apply, Pi.zero_apply]
  ring
/-- A product of a non-zero column and a non-zero row has rank one. -/
theorem rank_toMat_vecMulVec {a b : Fin 3 → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (toMat (ofMat (Matrix.vecMulVec a b))).rank = 1 := by
  have hne : ofMat (Matrix.vecMulVec a b) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    intro h
    have h1 := congrFun h (i, j)
    simp only [ofMat, Matrix.vecMulVec_apply, Pi.zero_apply] at h1
    exact mul_ne_zero hi hj h1
  have h1 := toMat_rank_pos hne
  have h2 : (toMat (ofMat (Matrix.vecMulVec a b))).rank ≤ 1 := by
    rw [toMat_ofMat]
    exact Matrix.rank_vecMulVec_le a b
  omega
/-- A non-zero singular matrix has rank one or two. -/
theorem toMat_rank_of_det_eq_zero {X : Entry → ℂ} (hX : X ≠ 0) (hd : (toMat X).det = 0) :
    (toMat X).rank = 1 ∨ (toMat X).rank = 2 := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h := (toMat X).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hk : finrank ℂ (LinearMap.ker (toMat X).mulVecLin) ≠ 0 := by
    intro h0
    have hbot := Submodule.finrank_eq_zero.mp h0
    have hmem : v ∈ LinearMap.ker (toMat X).mulVecLin := LinearMap.mem_ker.mpr hv
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv0 hmem
  have hpos := toMat_rank_pos hX
  have hr : (toMat X).rank = finrank ℂ (LinearMap.range (toMat X).mulVecLin) := rfl
  omega
/-! ## A generic point of a subspace -/

/-- A subspace has a point at which every linear form that does not vanish on the subspace is
non-zero (a complex vector space is not a finite union of proper subspaces:
`Subspace.biUnion_ne_univ_of_top_notMem`). -/
theorem exists_generic {ι κ : Type*} [Fintype ι] [Fintype κ] (W : Submodule ℂ (ι → ℂ)) (c : κ → ι → ℂ) :
    ∃ Y₀ ∈ W, ∀ k, (∃ Y ∈ W, c k ⬝ᵥ Y ≠ 0) → c k ⬝ᵥ Y₀ ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun k : {k : κ // ∃ Y ∈ W, c k ⬝ᵥ Y ≠ 0} =>
      LinearMap.ker (LinearMap.comp (dotProductEquiv ℂ ι (c k.1)) W.subtype)) (by
      rintro ⟨k, Y, hY, hk⟩ htop
      have hmem : (⟨Y, hY⟩ : W)
          ∈ LinearMap.ker (LinearMap.comp (dotProductEquiv ℂ ι (c k)) W.subtype) := by
        rw [htop]
        trivial
      exact hk (LinearMap.mem_ker.mp hmem))
  exact ⟨x.1, x.2, fun k hk h0 => hx ⟨k, hk⟩ (LinearMap.mem_ker.mpr h0)⟩
/-! ## The case analysis in coordinates (pure determinant facts)

For `X` of rank one and `W ⊆ ker (sliceOf X)` with `X ∉ W`: bounds on `dim nullSp W`. -/

/-! ### The kernel of `sliceOf E₁₁` and the equations of `nullSp` in coordinates -/

/-- `ker (sliceOf E₁₁)` is the set of matrices supported on the first row and the first column. -/
theorem N_mem_kerS_eu {Y : Entry → ℂ} :
    Y ∈ kerS (eu 0 0) ↔ Y (1, 1) = 0 ∧ Y (1, 2) = 0 ∧ Y (2, 1) = 0 ∧ Y (2, 2) = 0 := by
  rw [mem_kerS]
  constructor
  · intro h
    have h11 := congrFun h (2, 2)
    have h12 := congrFun h (2, 1)
    have h21 := congrFun h (1, 2)
    have h22 := congrFun h (1, 1)
    rw [sliceOf_mulVec] at h11 h12 h21 h22
    simp [eu] at h11 h12 h21 h22
    exact ⟨h11, h12, h21, h22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    funext ⟨i, j⟩
    rw [sliceOf_mulVec]
    fin_cases i <;> fin_cases j <;> simp [eu, h11, h12, h21, h22]
/-- The eight equations on `Z` when `sliceOf Y` kills `Z`, for `Y = c E₁₁ + a₁ E₂₁ + a₂ E₃₁ + b₁ E₁₂ + b₂ E₁₃`
in `ker (sliceOf E₁₁)`. In this order: two with the column part `a` of `Y` and the lower right block of `Z`,
two with the row part `b` and that block, four with `c` and the first row and the first column of `Z`. -/
theorem N_eqs {Y Z : Entry → ℂ} (hY : Y ∈ kerS (eu 0 0)) (hZ : sliceOf Y *ᵥ Z = 0) :
    Y (2, 0) * Z (1, 2) - Y (1, 0) * Z (2, 2) = 0 ∧
    Y (1, 0) * Z (2, 1) - Y (2, 0) * Z (1, 1) = 0 ∧
    Y (0, 2) * Z (2, 1) - Y (0, 1) * Z (2, 2) = 0 ∧
    Y (0, 1) * Z (1, 2) - Y (0, 2) * Z (1, 1) = 0 ∧
    Y (0, 0) * Z (2, 2) - Y (2, 0) * Z (0, 2) - Y (0, 2) * Z (2, 0) = 0 ∧
    Y (0, 0) * Z (2, 1) - Y (2, 0) * Z (0, 1) - Y (0, 1) * Z (2, 0) = 0 ∧
    Y (0, 0) * Z (1, 2) - Y (1, 0) * Z (0, 2) - Y (0, 2) * Z (1, 0) = 0 ∧
    Y (0, 0) * Z (1, 1) - Y (1, 0) * Z (0, 1) - Y (0, 1) * Z (1, 0) = 0 := by
  obtain ⟨h11, h12, h21, h22⟩ := N_mem_kerS_eu.mp hY
  have e01 := congrFun hZ (0, 1)
  have e02 := congrFun hZ (0, 2)
  have e10 := congrFun hZ (1, 0)
  have e20 := congrFun hZ (2, 0)
  have e11 := congrFun hZ (1, 1)
  have e12 := congrFun hZ (1, 2)
  have e21 := congrFun hZ (2, 1)
  have e22 := congrFun hZ (2, 2)
  rw [sliceOf_mulVec] at e01 e02 e10 e20 e11 e12 e21 e22
  simp only [Fin.isValue, Fin.reduceAdd, h11, h12, h21, h22, zero_mul, add_zero, zero_add, sub_zero,
    Pi.zero_apply] at e01 e02 e10 e20 e11 e12 e21 e22
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination e01
  · linear_combination e02
  · linear_combination e10
  · linear_combination e20
  · linear_combination e11
  · linear_combination -e12
  · linear_combination -e21
  · linear_combination e22
/-- The equations of `nullSp W` for `W` in `ker (sliceOf E₁₁)`. -/
theorem N_eqs_of_mem {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) {Y Z : Entry → ℂ}
    (hY : Y ∈ W) (hZ : Z ∈ nullSp W) :
    Y (2, 0) * Z (1, 2) - Y (1, 0) * Z (2, 2) = 0 ∧
    Y (1, 0) * Z (2, 1) - Y (2, 0) * Z (1, 1) = 0 ∧
    Y (0, 2) * Z (2, 1) - Y (0, 1) * Z (2, 2) = 0 ∧
    Y (0, 1) * Z (1, 2) - Y (0, 2) * Z (1, 1) = 0 ∧
    Y (0, 0) * Z (2, 2) - Y (2, 0) * Z (0, 2) - Y (0, 2) * Z (2, 0) = 0 ∧
    Y (0, 0) * Z (2, 1) - Y (2, 0) * Z (0, 1) - Y (0, 1) * Z (2, 0) = 0 ∧
    Y (0, 0) * Z (1, 2) - Y (1, 0) * Z (0, 2) - Y (0, 2) * Z (1, 0) = 0 ∧
    Y (0, 0) * Z (1, 1) - Y (1, 0) * Z (0, 1) - Y (0, 1) * Z (1, 0) = 0 :=
  N_eqs (hW hY) (hZ Y hY)
/-- A point of `ker (sliceOf E₁₁)` with `a = b = 0` is a multiple of `E₁₁`. -/
theorem N_eq_smul_eu {Y : Entry → ℂ} (hY : Y ∈ kerS (eu 0 0)) (h10 : Y (1, 0) = 0) (h20 : Y (2, 0) = 0)
    (h01 : Y (0, 1) = 0) (h02 : Y (0, 2) = 0) : Y = Y (0, 0) • eu 0 0 := by
  obtain ⟨h11, h12, h21, h22⟩ := N_mem_kerS_eu.mp hY
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [eu, h10, h20, h01, h02, h11, h12, h21, h22]
/-- A non-zero point of `W` has `a ≠ 0` or `b ≠ 0`, if `W ⊆ ker (sliceOf E₁₁)` and `E₁₁ ∉ W`. -/
theorem N_ab_ne_zero {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) (hXW : eu 0 0 ∉ W)
    {Y : Entry → ℂ} (hY : Y ∈ W) (h0 : Y ≠ 0) (h10 : Y (1, 0) = 0) (h20 : Y (2, 0) = 0)
    (h01 : Y (0, 1) = 0) (h02 : Y (0, 2) = 0) : False := by
  have h := N_eq_smul_eu (hW hY) h10 h20 h01 h02
  have hc : Y (0, 0) ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at h
    exact h0 h
  apply hXW
  generalize Y (0, 0) = c at h hc
  have h2 : eu 0 0 = c⁻¹ • Y := by
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [h2]
  exact W.smul_mem _ hY
/-- A subspace on which `n` coordinates are jointly injective has dimension at most `n`. -/
theorem N_finrank_le (S : Submodule ℂ (Entry → ℂ)) {n : ℕ} (p : Fin n → Entry)
    (h : ∀ Z ∈ S, (∀ i, Z (p i) = 0) → Z = 0) : finrank ℂ S ≤ n := by
  have hinj : Function.Injective ((LinearMap.funLeft ℂ ℂ p).comp S.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ
    apply Subtype.ext
    apply h Z.1 Z.2
    intro i
    exact congrFun hZ i
  have h2 := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
/-- A subspace of dimension more than `n` has a non-zero point at which `n` given coordinates vanish. -/
theorem N_exists_ne_zero (W : Submodule ℂ (Entry → ℂ)) {n : ℕ} (p : Fin n → Entry)
    (h : n < finrank ℂ W) : ∃ Y ∈ W, Y ≠ 0 ∧ ∀ i, Y (p i) = 0 := by
  have h2 : LinearMap.ker ((LinearMap.funLeft ℂ ℂ p).comp W.subtype) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff _).mp h2
  refine ⟨Y.1, Y.2, fun h3 => hY0 (Subtype.ext h3), fun i => ?_⟩
  exact congrFun (LinearMap.mem_ker.mp hY) i
/-! ### The coordinate statement for `d = 3` -/

/-- Two independent equations `a₂ x - a₁ y = 0` force `x = y = 0`. -/
theorem N_two_by_two {a1 a2 c1 c2 x y : ℂ} (h1 : a2 * x - a1 * y = 0) (h3 : c2 * x - c1 * y = 0)
    (d : a1 * c2 - a2 * c1 ≠ 0) : x = 0 ∧ y = 0 := by
  have hx : (a1 * c2 - a2 * c1) * x = 0 := by linear_combination a1 * h3 - c1 * h1
  have hy : (a1 * c2 - a2 * c1) * y = 0 := by linear_combination a2 * h3 - c2 * h1
  exact ⟨(mul_eq_zero.mp hx).resolve_left d, (mul_eq_zero.mp hy).resolve_left d⟩
/-- Columns: two points of `W` with independent `a` kill the lower right block of `Z`. -/
theorem N_block_zero_a {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) {Y Y' Z : Entry → ℂ}
    (hY : Y ∈ W) (hY' : Y' ∈ W) (hZ : Z ∈ nullSp W)
    (d : Y (1, 0) * Y' (2, 0) - Y (2, 0) * Y' (1, 0) ≠ 0) :
    Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0 := by
  obtain ⟨e1, e2, -⟩ := N_eqs_of_mem hW hY hZ
  obtain ⟨f1, f2, -⟩ := N_eqs_of_mem hW hY' hZ
  obtain ⟨h12, h22⟩ := N_two_by_two e1 f1 d
  obtain ⟨h11, h21⟩ := N_two_by_two (x := Z (1, 1)) (y := Z (2, 1)) (by linear_combination -e2)
    (by linear_combination -f2) d
  exact ⟨h11, h12, h21, h22⟩
/-- Rows: two points of `W` with independent `b` kill the lower right block of `Z`. -/
theorem N_block_zero_b {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) {Y Y' Z : Entry → ℂ}
    (hY : Y ∈ W) (hY' : Y' ∈ W) (hZ : Z ∈ nullSp W)
    (d : Y (0, 1) * Y' (0, 2) - Y (0, 2) * Y' (0, 1) ≠ 0) :
    Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0 := by
  obtain ⟨-, -, e3, e4, -⟩ := N_eqs_of_mem hW hY hZ
  obtain ⟨-, -, f3, f4, -⟩ := N_eqs_of_mem hW hY' hZ
  obtain ⟨h21, h22⟩ := N_two_by_two e3 f3 d
  obtain ⟨h11, h12⟩ := N_two_by_two (x := Z (1, 1)) (y := Z (1, 2)) (by linear_combination -e4)
    (by linear_combination -f4) d
  exact ⟨h11, h12, h21, h22⟩
/-- If the lower right block of `Z` vanishes, a point `Y` of `W` with
`a ≠ 0` kills the first row of `Z`, provided `b = 0` or the first column of `Z` vanishes. -/
theorem N_row_zero {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) {Y Z : Entry → ℂ}
    (hY : Y ∈ W) (hZ : Z ∈ nullSp W)
    (hb : Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0)
    (ha : Y (1, 0) ≠ 0 ∨ Y (2, 0) ≠ 0)
    (h : (Y (0, 1) = 0 ∧ Y (0, 2) = 0) ∨ (Z (1, 0) = 0 ∧ Z (2, 0) = 0)) :
    Z (0, 1) = 0 ∧ Z (0, 2) = 0 := by
  obtain ⟨-, -, -, -, e5, e6, e7, e8⟩ := N_eqs_of_mem hW hY hZ
  obtain ⟨h11, h12, h21, h22⟩ := hb
  rw [h22] at e5
  rw [h21] at e6
  rw [h12] at e7
  rw [h11] at e8
  have g5 : Y (2, 0) * Z (0, 2) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at e5; linear_combination -e5
    · rw [h2] at e5; linear_combination -e5
  have g6 : Y (2, 0) * Z (0, 1) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at e6; linear_combination -e6
    · rw [h2] at e6; linear_combination -e6
  have g7 : Y (1, 0) * Z (0, 2) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at e7; linear_combination -e7
    · rw [h1] at e7; linear_combination -e7
  have g8 : Y (1, 0) * Z (0, 1) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at e8; linear_combination -e8
    · rw [h1] at e8; linear_combination -e8
  rcases ha with ha | ha
  · exact ⟨(mul_eq_zero.mp g8).resolve_left ha, (mul_eq_zero.mp g7).resolve_left ha⟩
  · exact ⟨(mul_eq_zero.mp g6).resolve_left ha, (mul_eq_zero.mp g5).resolve_left ha⟩
/-- If the lower right block of `Z` vanishes, a point `Y` of `W` with
`b ≠ 0` kills the first column of `Z`, provided `a = 0` or the first row of `Z` vanishes. -/
theorem N_col_zero {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) {Y Z : Entry → ℂ}
    (hY : Y ∈ W) (hZ : Z ∈ nullSp W)
    (hb : Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0)
    (ha : Y (0, 1) ≠ 0 ∨ Y (0, 2) ≠ 0)
    (h : (Y (1, 0) = 0 ∧ Y (2, 0) = 0) ∨ (Z (0, 1) = 0 ∧ Z (0, 2) = 0)) :
    Z (1, 0) = 0 ∧ Z (2, 0) = 0 := by
  obtain ⟨-, -, -, -, e5, e6, e7, e8⟩ := N_eqs_of_mem hW hY hZ
  obtain ⟨h11, h12, h21, h22⟩ := hb
  rw [h22] at e5
  rw [h21] at e6
  rw [h12] at e7
  rw [h11] at e8
  have g5 : Y (0, 2) * Z (2, 0) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at e5; linear_combination -e5
    · rw [h2] at e5; linear_combination -e5
  have g6 : Y (0, 1) * Z (2, 0) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at e6; linear_combination -e6
    · rw [h1] at e6; linear_combination -e6
  have g7 : Y (0, 2) * Z (1, 0) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at e7; linear_combination -e7
    · rw [h2] at e7; linear_combination -e7
  have g8 : Y (0, 1) * Z (1, 0) = 0 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at e8; linear_combination -e8
    · rw [h1] at e8; linear_combination -e8
  rcases ha with ha | ha
  · exact ⟨(mul_eq_zero.mp g8).resolve_left ha, (mul_eq_zero.mp g6).resolve_left ha⟩
  · exact ⟨(mul_eq_zero.mp g7).resolve_left ha, (mul_eq_zero.mp g5).resolve_left ha⟩
/-- A point of `W` with the coordinate `p` of `a` and the coordinate `q` of `b` equal to zero is
independent of `Y₁` in `a` or of `Y₂` in `b`. -/
theorem N_exists_third {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) (hXW : eu 0 0 ∉ W)
    (hd : 2 < finrank ℂ W) (Y₁ Y₂ : Entry → ℂ)
    (h1 : Y₁ (1, 0) ≠ 0 ∨ Y₁ (2, 0) ≠ 0) (h2 : Y₂ (0, 1) ≠ 0 ∨ Y₂ (0, 2) ≠ 0) :
    ∃ Y ∈ W, Y₁ (1, 0) * Y (2, 0) - Y₁ (2, 0) * Y (1, 0) ≠ 0 ∨
      Y₂ (0, 1) * Y (0, 2) - Y₂ (0, 2) * Y (0, 1) ≠ 0 := by
  have key : ∀ p q : Entry,
      (p = (1, 0) ∧ Y₁ (1, 0) ≠ 0) ∨ (p = (2, 0) ∧ Y₁ (2, 0) ≠ 0) →
      (q = (0, 1) ∧ Y₂ (0, 1) ≠ 0) ∨ (q = (0, 2) ∧ Y₂ (0, 2) ≠ 0) →
      ∃ Y ∈ W, Y₁ (1, 0) * Y (2, 0) - Y₁ (2, 0) * Y (1, 0) ≠ 0 ∨
        Y₂ (0, 1) * Y (0, 2) - Y₂ (0, 2) * Y (0, 1) ≠ 0 := by
    intro p q hp hq
    obtain ⟨Y, hY, n, k⟩ := N_exists_ne_zero W ![p, q] hd
    have kp : Y p = 0 := k 0
    have kq : Y q = 0 := k 1
    refine ⟨Y, hY, ?_⟩
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨da, db⟩ := hcon
    have ha : Y (1, 0) = 0 ∧ Y (2, 0) = 0 := by
      rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
      · rw [kp, mul_zero, sub_zero] at da
        exact ⟨kp, (mul_eq_zero.mp da).resolve_left hp⟩
      · rw [kp, mul_zero, zero_sub, neg_eq_zero] at da
        exact ⟨(mul_eq_zero.mp da).resolve_left hp, kp⟩
    have hb : Y (0, 1) = 0 ∧ Y (0, 2) = 0 := by
      rcases hq with ⟨rfl, hq⟩ | ⟨rfl, hq⟩
      · rw [kq, mul_zero, sub_zero] at db
        exact ⟨kq, (mul_eq_zero.mp db).resolve_left hq⟩
      · rw [kq, mul_zero, zero_sub, neg_eq_zero] at db
        exact ⟨(mul_eq_zero.mp db).resolve_left hq, kq⟩
    exact N_ab_ne_zero hW hXW hY n ha.1 ha.2 hb.1 hb.2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact key (1, 0) (0, 1) (Or.inl ⟨rfl, h1⟩) (Or.inl ⟨rfl, h2⟩)
  · exact key (1, 0) (0, 2) (Or.inl ⟨rfl, h1⟩) (Or.inr ⟨rfl, h2⟩)
  · exact key (2, 0) (0, 1) (Or.inr ⟨rfl, h1⟩) (Or.inl ⟨rfl, h2⟩)
  · exact key (2, 0) (0, 2) (Or.inr ⟨rfl, h1⟩) (Or.inr ⟨rfl, h2⟩)
/-- A point of `nullSp W` all of whose coordinates vanish is zero. -/
theorem N_eq_zero {Z : Entry → ℂ} (h00 : Z (0, 0) = 0) (h01 : Z (0, 1) = 0 ∧ Z (0, 2) = 0)
    (h10 : Z (1, 0) = 0 ∧ Z (2, 0) = 0)
    (hb : Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0) : Z = 0 := by
  obtain ⟨h11, h12, h21, h22⟩ := hb
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [h00, h01.1, h01.2, h10.1, h10.2, h11, h12, h21, h22]
/-- Dimension three in normal form: if `W ⊆ ker (sliceOf E₁₁)` has dimension three and does not contain
`E₁₁`, then `nullSp W ⊆ ℂ E₁₁`. -/
theorem N_three_nf {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) (hXW : eu 0 0 ∉ W)
    (hd : finrank ℂ W = 3) : finrank ℂ (nullSp W) ≤ 1 := by
  refine N_finrank_le _ ![(0, 0)] fun Z hZ h0 => ?_
  have h00 : Z (0, 0) = 0 := h0 0
  obtain ⟨Y₁, hY₁, n₁, k₁⟩ := N_exists_ne_zero W ![(0, 1), (0, 2)] (by omega)
  have b₁ : Y₁ (0, 1) = 0 ∧ Y₁ (0, 2) = 0 := ⟨k₁ 0, k₁ 1⟩
  obtain ⟨Y₂, hY₂, n₂, k₂⟩ := N_exists_ne_zero W ![(1, 0), (2, 0)] (by omega)
  have a₂ : Y₂ (1, 0) = 0 ∧ Y₂ (2, 0) = 0 := ⟨k₂ 0, k₂ 1⟩
  have a₁ : Y₁ (1, 0) ≠ 0 ∨ Y₁ (2, 0) ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact N_ab_ne_zero hW hXW hY₁ n₁ hcon.1 hcon.2 b₁.1 b₁.2
  have b₂ : Y₂ (0, 1) ≠ 0 ∨ Y₂ (0, 2) ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact N_ab_ne_zero hW hXW hY₂ n₂ a₂.1 a₂.2 hcon.1 hcon.2
  obtain ⟨Y₃, hY₃, h₃⟩ := N_exists_third hW hXW (by omega) Y₁ Y₂ a₁ b₂
  have hb : Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0 := by
    rcases h₃ with h₃ | h₃
    · exact N_block_zero_a hW hY₁ hY₃ hZ h₃
    · exact N_block_zero_b hW hY₂ hY₃ hZ h₃
  exact N_eq_zero h00 (N_row_zero hW hY₁ hZ hb a₁ (Or.inl b₁)) (N_col_zero hW hY₂ hZ hb b₂ (Or.inl a₂)) hb
/-! ### The coordinate statement for `d = 2` -/

/-- If the rows of a 2 by 2 block are proportional to `a` and its columns to `b`, and the entry at a place
where `a` and `b` are non-zero vanishes, then the block vanishes. -/
theorem N2_block_alg {a1 a2 b1 b2 z11 z12 z21 z22 : ℂ} (e1 : a2 * z12 - a1 * z22 = 0)
    (e2 : a1 * z21 - a2 * z11 = 0) (e3 : b2 * z21 - b1 * z22 = 0) (e4 : b1 * z12 - b2 * z11 = 0)
    (h : (a1 ≠ 0 ∧ b1 ≠ 0 ∧ z11 = 0) ∨ (a1 ≠ 0 ∧ b2 ≠ 0 ∧ z12 = 0) ∨ (a2 ≠ 0 ∧ b1 ≠ 0 ∧ z21 = 0) ∨
      (a2 ≠ 0 ∧ b2 ≠ 0 ∧ z22 = 0)) : z11 = 0 ∧ z12 = 0 ∧ z21 = 0 ∧ z22 = 0 := by
  rcases h with ⟨ha, hb, hz⟩ | ⟨ha, hb, hz⟩ | ⟨ha, hb, hz⟩ | ⟨ha, hb, hz⟩
  · have h21 : z21 = 0 :=
      (mul_eq_zero.mp (by linear_combination e2 + a2 * hz : a1 * z21 = 0)).resolve_left ha
    have h12 : z12 = 0 :=
      (mul_eq_zero.mp (by linear_combination e4 + b2 * hz : b1 * z12 = 0)).resolve_left hb
    have h22 : z22 = 0 :=
      (mul_eq_zero.mp (by linear_combination a2 * h12 - e1 : a1 * z22 = 0)).resolve_left ha
    exact ⟨hz, h12, h21, h22⟩
  · have h22 : z22 = 0 :=
      (mul_eq_zero.mp (by linear_combination a2 * hz - e1 : a1 * z22 = 0)).resolve_left ha
    have h11 : z11 = 0 :=
      (mul_eq_zero.mp (by linear_combination b1 * hz - e4 : b2 * z11 = 0)).resolve_left hb
    have h21 : z21 = 0 :=
      (mul_eq_zero.mp (by linear_combination e2 + a2 * h11 : a1 * z21 = 0)).resolve_left ha
    exact ⟨h11, hz, h21, h22⟩
  · have h11 : z11 = 0 :=
      (mul_eq_zero.mp (by linear_combination a1 * hz - e2 : a2 * z11 = 0)).resolve_left ha
    have h22 : z22 = 0 :=
      (mul_eq_zero.mp (by linear_combination b2 * hz - e3 : b1 * z22 = 0)).resolve_left hb
    have h12 : z12 = 0 :=
      (mul_eq_zero.mp (by linear_combination e1 + a1 * h22 : a2 * z12 = 0)).resolve_left ha
    exact ⟨h11, h12, hz, h22⟩
  · have h12 : z12 = 0 :=
      (mul_eq_zero.mp (by linear_combination e1 + a1 * hz : a2 * z12 = 0)).resolve_left ha
    have h21 : z21 = 0 :=
      (mul_eq_zero.mp (by linear_combination e3 + b1 * hz : b2 * z21 = 0)).resolve_left hb
    have h11 : z11 = 0 :=
      (mul_eq_zero.mp (by linear_combination a1 * h21 - e2 : a2 * z11 = 0)).resolve_left ha
    exact ⟨h11, h12, h21, hz⟩
/-- Column parts: if no non-zero point of the plane `W` has `a = 0`, the 2 by 2 block
of every point of `nullSp W` vanishes. -/
theorem N2_block_zero_a {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) (hd : finrank ℂ W = 2)
    (hR : ¬ ∃ Y ∈ W, Y ≠ 0 ∧ Y (1, 0) = 0 ∧ Y (2, 0) = 0) {Z : Entry → ℂ} (hZ : Z ∈ nullSp W) :
    Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0 := by
  obtain ⟨Y, hY, hY0, hYp⟩ := N_exists_ne_zero W ![(1, 0)] (by omega)
  obtain ⟨Y', hY', hY'0, hY'p⟩ := N_exists_ne_zero W ![(2, 0)] (by omega)
  have h1 : Y (1, 0) = 0 := hYp 0
  have h2 : Y' (2, 0) = 0 := hY'p 0
  have ha2 : Y (2, 0) ≠ 0 := fun h => hR ⟨Y, hY, hY0, h1, h⟩
  have ha1 : Y' (1, 0) ≠ 0 := fun h => hR ⟨Y', hY', hY'0, h, h2⟩
  obtain ⟨e1, e2, -⟩ := N_eqs_of_mem hW hY hZ
  obtain ⟨e1', e2', -⟩ := N_eqs_of_mem hW hY' hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp
      (by linear_combination -e2 + Z (2, 1) * h1 : Y (2, 0) * Z (1, 1) = 0)).resolve_left ha2
  · exact (mul_eq_zero.mp
      (by linear_combination e1 + Z (2, 2) * h1 : Y (2, 0) * Z (1, 2) = 0)).resolve_left ha2
  · exact (mul_eq_zero.mp
      (by linear_combination e2' + Z (1, 1) * h2 : Y' (1, 0) * Z (2, 1) = 0)).resolve_left ha1
  · exact (mul_eq_zero.mp
      (by linear_combination -e1' + Z (1, 2) * h2 : Y' (1, 0) * Z (2, 2) = 0)).resolve_left ha1
/-- The same for the row parts. -/
theorem N2_block_zero_b {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) (hd : finrank ℂ W = 2)
    (hK : ¬ ∃ Y ∈ W, Y ≠ 0 ∧ Y (0, 1) = 0 ∧ Y (0, 2) = 0) {Z : Entry → ℂ} (hZ : Z ∈ nullSp W) :
    Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0 := by
  obtain ⟨Y, hY, hY0, hYp⟩ := N_exists_ne_zero W ![(0, 1)] (by omega)
  obtain ⟨Y', hY', hY'0, hY'p⟩ := N_exists_ne_zero W ![(0, 2)] (by omega)
  have h1 : Y (0, 1) = 0 := hYp 0
  have h2 : Y' (0, 2) = 0 := hY'p 0
  have hb2 : Y (0, 2) ≠ 0 := fun h => hK ⟨Y, hY, hY0, h1, h⟩
  have hb1 : Y' (0, 1) ≠ 0 := fun h => hK ⟨Y', hY', hY'0, h, h2⟩
  obtain ⟨-, -, e3, e4, -⟩ := N_eqs_of_mem hW hY hZ
  obtain ⟨-, -, e3', e4', -⟩ := N_eqs_of_mem hW hY' hZ
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp
      (by linear_combination -e4 + Z (1, 2) * h1 : Y (0, 2) * Z (1, 1) = 0)).resolve_left hb2
  · exact (mul_eq_zero.mp
      (by linear_combination e4' + Z (1, 1) * h2 : Y' (0, 1) * Z (1, 2) = 0)).resolve_left hb1
  · exact (mul_eq_zero.mp
      (by linear_combination e3 + Z (2, 2) * h1 : Y (0, 2) * Z (2, 1) = 0)).resolve_left hb2
  · exact (mul_eq_zero.mp
      (by linear_combination -e3' + Z (2, 1) * h2 : Y' (0, 1) * Z (2, 2) = 0)).resolve_left hb1
/-- A point of `ker (sliceOf E₁₁)` with `b = 0` is a column: rank at most one. -/
theorem N2_rank_le_one_of_b {Y : Entry → ℂ} (hY : Y ∈ kerS (eu 0 0)) (h1 : Y (0, 1) = 0)
    (h2 : Y (0, 2) = 0) : (toMat Y).rank ≤ 1 := by
  obtain ⟨h11, h12, h21, h22⟩ := N_mem_kerS_eu.mp hY
  have h : toMat Y = Matrix.vecMulVec (fun i => Y (i, 0)) (Pi.single 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, Matrix.vecMulVec_apply, h1, h2, h11, h12, h21, h22]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _
/-- A point of `ker (sliceOf E₁₁)` with `a = 0` is a row: rank at most one. -/
theorem N2_rank_le_one_of_a {Y : Entry → ℂ} (hY : Y ∈ kerS (eu 0 0)) (h1 : Y (1, 0) = 0)
    (h2 : Y (2, 0) = 0) : (toMat Y).rank ≤ 1 := by
  obtain ⟨h11, h12, h21, h22⟩ := N_mem_kerS_eu.mp hY
  have h : toMat Y = Matrix.vecMulVec (Pi.single 0 1) (fun j => Y (0, j)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [toMat, Matrix.vecMulVec_apply, h1, h2, h11, h12, h21, h22]
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _
/-- The mixed case: `W` contains `Y0` with `b = 0` and `Y1` with `a = 0`. A point of `nullSp W`
whose `(0, 0)` coordinate and one suitable block coordinate vanish is zero. -/
theorem N2_one_one {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) {Y0 Y1 Z : Entry → ℂ}
    (hY0 : Y0 ∈ W) (hY1 : Y1 ∈ W) (hb : Y0 (0, 1) = 0 ∧ Y0 (0, 2) = 0)
    (ha : Y1 (1, 0) = 0 ∧ Y1 (2, 0) = 0) (ha0 : Y0 (1, 0) ≠ 0 ∨ Y0 (2, 0) ≠ 0)
    (hb1 : Y1 (0, 1) ≠ 0 ∨ Y1 (0, 2) ≠ 0) (hZ : Z ∈ nullSp W) (h00 : Z (0, 0) = 0)
    (h : (Y0 (1, 0) ≠ 0 ∧ Y1 (0, 1) ≠ 0 ∧ Z (1, 1) = 0) ∨
      (Y0 (1, 0) ≠ 0 ∧ Y1 (0, 2) ≠ 0 ∧ Z (1, 2) = 0) ∨
      (Y0 (2, 0) ≠ 0 ∧ Y1 (0, 1) ≠ 0 ∧ Z (2, 1) = 0) ∨
      (Y0 (2, 0) ≠ 0 ∧ Y1 (0, 2) ≠ 0 ∧ Z (2, 2) = 0)) : Z = 0 := by
  obtain ⟨e1, e2, -⟩ := N_eqs_of_mem hW hY0 hZ
  obtain ⟨-, -, e3, e4, -⟩ := N_eqs_of_mem hW hY1 hZ
  have hblock := N2_block_alg e1 e2 e3 e4 h
  exact N_eq_zero h00 (N_row_zero hW hY0 hZ hblock ha0 (Or.inl hb))
    (N_col_zero hW hY1 hZ hblock hb1 (Or.inl ha)) hblock
/-- Dimension two in normal form: for a plane `W` in `ker (sliceOf E₁₁)` not containing `E₁₁`, either
`dim nullSp W ≤ 2`, or `dim nullSp W ≤ 3` and every point of `W` has rank at most one. -/
theorem N2_two_nf {W : Submodule ℂ (Entry → ℂ)} (hW : W ≤ kerS (eu 0 0)) (hXW : eu 0 0 ∉ W)
    (hd : finrank ℂ W = 2) :
    finrank ℂ (nullSp W) ≤ 2 ∨ (finrank ℂ (nullSp W) ≤ 3 ∧ ∀ Y ∈ W, (toMat Y).rank ≤ 1) := by
  have hab : ∀ Y ∈ W, Y ≠ 0 → Y (0, 1) = 0 → Y (0, 2) = 0 → Y (1, 0) ≠ 0 ∨ Y (2, 0) ≠ 0 := by
    intro Y hY h0 h1 h2
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact N_ab_ne_zero hW hXW hY h0 h.1 h.2 h1 h2
  have hba : ∀ Y ∈ W, Y ≠ 0 → Y (1, 0) = 0 → Y (2, 0) = 0 → Y (0, 1) ≠ 0 ∨ Y (0, 2) ≠ 0 := by
    intro Y hY h0 h1 h2
    by_contra h
    rw [not_or, not_not, not_not] at h
    exact N_ab_ne_zero hW hXW hY h0 h1 h2 h.1 h.2
  by_cases hR : ∃ Y ∈ W, Y ≠ 0 ∧ Y (1, 0) = 0 ∧ Y (2, 0) = 0
  · obtain ⟨Y1, hY1, hY10, ha1, ha2⟩ := hR
    have hb1 := hba Y1 hY1 hY10 ha1 ha2
    by_cases hK : ∃ Y ∈ W, Y ≠ 0 ∧ Y (0, 1) = 0 ∧ Y (0, 2) = 0
    · -- both kinds of points exist (the mixed case): `nullSp W` has dimension at most two
      obtain ⟨Y0, hY0, hY00, hb01, hb02⟩ := hK
      have ha0 := hab Y0 hY0 hY00 hb01 hb02
      left
      rcases ha0 with ha | ha <;> rcases hb1 with hb | hb
      · exact N_finrank_le _ ![(0, 0), (1, 1)] fun Z hZ h =>
          N2_one_one hW hY0 hY1 ⟨hb01, hb02⟩ ⟨ha1, ha2⟩ (Or.inl ha) (Or.inl hb) hZ (h 0)
            (Or.inl ⟨ha, hb, h 1⟩)
      · exact N_finrank_le _ ![(0, 0), (1, 2)] fun Z hZ h =>
          N2_one_one hW hY0 hY1 ⟨hb01, hb02⟩ ⟨ha1, ha2⟩ (Or.inl ha) (Or.inr hb) hZ (h 0)
            (Or.inr (Or.inl ⟨ha, hb, h 1⟩))
      · exact N_finrank_le _ ![(0, 0), (2, 1)] fun Z hZ h =>
          N2_one_one hW hY0 hY1 ⟨hb01, hb02⟩ ⟨ha1, ha2⟩ (Or.inr ha) (Or.inl hb) hZ (h 0)
            (Or.inr (Or.inr (Or.inl ⟨ha, hb, h 1⟩)))
      · exact N_finrank_le _ ![(0, 0), (2, 2)] fun Z hZ h =>
          N2_one_one hW hY0 hY1 ⟨hb01, hb02⟩ ⟨ha1, ha2⟩ (Or.inr ha) (Or.inr hb) hZ (h 0)
            (Or.inr (Or.inr (Or.inr ⟨ha, hb, h 1⟩)))
    · -- no non-zero point with `b = 0`: the block vanishes, and `Y1` kills the column part
      have hblock : ∀ {Z : Entry → ℂ}, Z ∈ nullSp W →
          Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0 :=
        fun hZ => N2_block_zero_b hW hd hK hZ
      by_cases hA : ∀ Y ∈ W, Y (1, 0) = 0 ∧ Y (2, 0) = 0
      · right
        refine ⟨N_finrank_le _ ![(0, 0), (0, 1), (0, 2)] fun Z hZ h => ?_,
          fun Y hY => N2_rank_le_one_of_a (hW hY) (hA Y hY).1 (hA Y hY).2⟩
        exact N_eq_zero (h 0) ⟨h 1, h 2⟩
          (N_col_zero hW hY1 hZ (hblock hZ) hb1 (Or.inl ⟨ha1, ha2⟩)) (hblock hZ)
      · left
        obtain ⟨Y, hY, hYa⟩ : ∃ Y ∈ W, Y (1, 0) ≠ 0 ∨ Y (2, 0) ≠ 0 := by
          by_contra h
          refine hA fun Y hY => ?_
          by_contra h2
          refine h ⟨Y, hY, ?_⟩
          by_contra h3
          rw [not_or, not_not, not_not] at h3
          exact h2 h3
        refine (N_finrank_le _ ![(0, 0)] fun Z hZ h => ?_).trans (by norm_num)
        have hcol := N_col_zero hW hY1 hZ (hblock hZ) hb1 (Or.inl ⟨ha1, ha2⟩)
        exact N_eq_zero (h 0) (N_row_zero hW hY hZ (hblock hZ) hYa (Or.inr hcol)) hcol (hblock hZ)
  · -- no non-zero point with `a = 0`: the block vanishes
    have hblock : ∀ {Z : Entry → ℂ}, Z ∈ nullSp W →
        Z (1, 1) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (2, 2) = 0 :=
      fun hZ => N2_block_zero_a hW hd hR hZ
    by_cases hK : ∃ Y ∈ W, Y ≠ 0 ∧ Y (0, 1) = 0 ∧ Y (0, 2) = 0
    · obtain ⟨Y0, hY0, hY00, hb01, hb02⟩ := hK
      have ha0 := hab Y0 hY0 hY00 hb01 hb02
      by_cases hB : ∀ Y ∈ W, Y (0, 1) = 0 ∧ Y (0, 2) = 0
      · right
        refine ⟨N_finrank_le _ ![(0, 0), (1, 0), (2, 0)] fun Z hZ h => ?_,
          fun Y hY => N2_rank_le_one_of_b (hW hY) (hB Y hY).1 (hB Y hY).2⟩
        exact N_eq_zero (h 0) (N_row_zero hW hY0 hZ (hblock hZ) ha0 (Or.inl ⟨hb01, hb02⟩))
          ⟨h 1, h 2⟩ (hblock hZ)
      · left
        obtain ⟨Y, hY, hYb⟩ : ∃ Y ∈ W, Y (0, 1) ≠ 0 ∨ Y (0, 2) ≠ 0 := by
          by_contra h
          refine hB fun Y hY => ?_
          by_contra h2
          refine h ⟨Y, hY, ?_⟩
          by_contra h3
          rw [not_or, not_not, not_not] at h3
          exact h2 h3
        refine (N_finrank_le _ ![(0, 0)] fun Z hZ h => ?_).trans (by norm_num)
        have hrow := N_row_zero hW hY0 hZ (hblock hZ) ha0 (Or.inl ⟨hb01, hb02⟩)
        exact N_eq_zero (h 0) hrow (N_col_zero hW hY hZ (hblock hZ) hYb (Or.inr hrow)) (hblock hZ)
    · -- no non-zero point with `a = 0`, none with `b = 0`
      left
      refine (N_finrank_le _ ![(0, 0)] fun Z hZ h => ?_).trans (by norm_num)
      obtain ⟨Y, hY, hY0, hYp⟩ := N_exists_ne_zero W ![(1, 0)] (by omega)
      obtain ⟨Y', hY', hY'0, hY'p⟩ := N_exists_ne_zero W ![(2, 0)] (by omega)
      have h1 : Y (1, 0) = 0 := hYp 0
      have h2 : Y' (2, 0) = 0 := hY'p 0
      have ha2 : Y (2, 0) ≠ 0 := fun h => hR ⟨Y, hY, hY0, h1, h⟩
      have hb : Y (0, 1) ≠ 0 ∨ Y (0, 2) ≠ 0 := by
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hK ⟨Y, hY, hY0, h.1, h.2⟩
      have hb' : Y' (0, 1) ≠ 0 ∨ Y' (0, 2) ≠ 0 := by
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hK ⟨Y', hY', hY'0, h.1, h.2⟩
      obtain ⟨-, -, -, -, -, -, e7, e8⟩ := N_eqs_of_mem hW hY hZ
      obtain ⟨-, -, -, -, e5', e6', -, -⟩ := N_eqs_of_mem hW hY' hZ
      obtain ⟨h11, h12, h21, h22⟩ := hblock hZ
      have p1 : Y (0, 2) * Z (1, 0) = 0 := by
        linear_combination -e7 + Y (0, 0) * h12 - Z (0, 2) * h1
      have p2 : Y (0, 1) * Z (1, 0) = 0 := by
        linear_combination -e8 + Y (0, 0) * h11 - Z (0, 1) * h1
      have q1 : Y' (0, 2) * Z (2, 0) = 0 := by
        linear_combination -e5' + Y' (0, 0) * h22 - Z (0, 2) * h2
      have q2 : Y' (0, 1) * Z (2, 0) = 0 := by
        linear_combination -e6' + Y' (0, 0) * h21 - Z (0, 1) * h2
      have z10 : Z (1, 0) = 0 := by
        rcases hb with hb | hb
        · exact (mul_eq_zero.mp p2).resolve_left hb
        · exact (mul_eq_zero.mp p1).resolve_left hb
      have z20 : Z (2, 0) = 0 := by
        rcases hb' with hb' | hb'
        · exact (mul_eq_zero.mp q2).resolve_left hb'
        · exact (mul_eq_zero.mp q1).resolve_left hb'
      exact N_eq_zero (h 0) (N_row_zero hW hY hZ (hblock hZ) (Or.inr ha2) (Or.inr ⟨z10, z20⟩))
        ⟨z10, z20⟩ (hblock hZ)
/-- Reduction to `X = E₁₁`: a rank-one `X` is moved to `E₁₁` by some `act A B`, and
`W`, `nullSp W` and the ranks of the slices are carried along. -/
theorem N_reduce {X : Entry → ℂ} (hX : (toMat X).rank = 1) {W : Submodule ℂ (Entry → ℂ)}
    (hW : W ≤ kerS X) (hXW : X ∉ W) :
    ∃ W' : Submodule ℂ (Entry → ℂ), W' ≤ kerS (eu 0 0) ∧ eu 0 0 ∉ W' ∧ finrank ℂ W' = finrank ℂ W ∧
      finrank ℂ (nullSp W) ≤ finrank ℂ (nullSp W') ∧
      ((∀ Y ∈ W', (sliceOf Y).rank ≤ 4) → ∀ Y ∈ W, (sliceOf Y).rank ≤ 4) := by
  obtain ⟨A, B, hA, hB, hn⟩ := exists_act_eq_nf X
  rw [hX, ofMat_nf_one] at hn
  have hinj := actL_injective hA hB
  refine ⟨W.map (actL A B), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    rw [actL_apply, ← hn]
    exact (mem_kerS_act hA hB).mpr (hW hY)
  · rintro ⟨Y, hY, hYX⟩
    rw [← hn, ← actL_apply] at hYX
    rw [← hinj hYX] at hXW
    exact hXW hY
  · exact (Submodule.equivMapOfInjective _ hinj W).finrank_eq.symm
  · have hle : (nullSp W).map (actL A B) ≤ nullSp (W.map (actL A B)) := by
      rintro _ ⟨Z, hZ, rfl⟩ _ ⟨Y, hY, rfl⟩
      rw [actL_apply, actL_apply, ← mem_kerS]
      exact (mem_kerS_act hA hB).mpr (mem_kerS.mpr (hZ Y hY))
    rw [(Submodule.equivMapOfInjective _ hinj (nullSp W)).finrank_eq]
    exact Submodule.finrank_mono hle
  · intro h Y hY
    have h1 := h (actL A B Y) ⟨Y, hY, rfl⟩
    rwa [actL_apply, rank_sliceOf_act hA hB] at h1
/-- Dimension three: for `X` of rank one and `W ⊆ ker (sliceOf X)` of dimension three with `X ∉ W`,
`dim nullSp W ≤ 1`; that is, the sum of the images of `sliceOf Y`, `Y ∈ W`, has dimension at least 8. -/
theorem finrank_nullSp_of_three {X : Entry → ℂ} (hX : (toMat X).rank = 1) {W : Submodule ℂ (Entry → ℂ)}
    (hW : W ≤ kerS X) (hXW : X ∉ W) (hd : finrank ℂ W = 3) : finrank ℂ (nullSp W) ≤ 1 := by
  obtain ⟨W', hW', hX', hd', hle, -⟩ := N_reduce hX hW hXW
  exact hle.trans (N_three_nf hW' hX' (hd'.trans hd))
/-- Dimension two: `dim nullSp W ≤ 2` (the sum of the images of `sliceOf Y`, `Y ∈ W`, has dimension at
least 7), or `dim nullSp W ≤ 3` (at least 6) and `sliceOf Y` has rank at most 4 for every `Y ∈ W`. -/
theorem finrank_nullSp_of_two {X : Entry → ℂ} (hX : (toMat X).rank = 1) {W : Submodule ℂ (Entry → ℂ)}
    (hW : W ≤ kerS X) (hXW : X ∉ W) (hd : finrank ℂ W = 2) :
    finrank ℂ (nullSp W) ≤ 2 ∨ (finrank ℂ (nullSp W) ≤ 3 ∧ ∀ Y ∈ W, (sliceOf Y).rank ≤ 4) := by
  obtain ⟨W', hW', hX', hd', hle, hrk⟩ := N_reduce hX hW hXW
  rcases N2_two_nf hW' hX' (hd'.trans hd) with h | ⟨h, h1⟩
  · exact Or.inl (hle.trans h)
  · exact Or.inr ⟨hle.trans h, hrk fun Y hY => rank_sliceOf_le_four (h1 Y hY)⟩
section Nodes
variable {κ : Type*} [Fintype κ] {s : ℂ} {c : κ → Entry → ℂ}
/-! ## A rank-one point whose living forms do not span -/

/-- `U(X)^⊥ ⊆ ker (sliceOf X)`, as an inclusion of subspaces. -/
theorem Dec.perp_U_le_kerS (hc : Dec s c) (hs : s ≠ 0) (X : Entry → ℂ) : perp (U c X) ≤ kerS X :=
  fun _ hY => mem_kerS.mpr (hc.sliceOf_mulVec_eq_zero hs hY)
/-- `t(Y) ≥ 6` for singular `Y ≠ 0`. -/
theorem Dec.six_le_card_alive (hc : Dec s c) (hs : s ≠ 0) {Y : Entry → ℂ} (hY : Y ≠ 0)
    (hr : (toMat Y).rank ≤ 2) : 6 ≤ (alive c Y).card := by
  have hpos := toMat_rank_pos hY
  have h12 : (toMat Y).rank = 1 ∨ (toMat Y).rank = 2 := by omega
  rcases h12 with h1 | h2
  · exact hc.six_le_card_alive_of_rank_one hs h1
  · exact hc.six_le_card_alive_of_rank_two hs h2
/-- If `Y₀` is alive wherever some point of `W` is alive, then `U(Y₀)^⊥ ⊆ nullSp W` (so `D(Y₀)` is at
least the dimension of the sum of the images of `sliceOf Y`, `Y ∈ W`). -/
theorem Dec.perp_U_le_nullSp (hc : Dec s c) (hs : s ≠ 0) {W : Submodule ℂ (Entry → ℂ)} {Y₀ : Entry → ℂ}
    (hgen : ∀ k, (∃ Y ∈ W, c k ⬝ᵥ Y ≠ 0) → c k ⬝ᵥ Y₀ ≠ 0) : perp (U c Y₀) ≤ nullSp W := by
  intro Z hZ
  rw [mem_nullSp]
  intro Y hY
  refine hc.sliceOf_mulVec_eq_zero hs (mem_perp_U_iff.mpr fun k hk => ?_)
  exact mem_perp_U_iff.mp hZ k (mem_alive.mpr (hgen k ⟨Y, hY, mem_alive.mp hk⟩))
/-- Count: `t(X) + t(Y) ≤ r` for `Y ∈ U(X)^⊥`. -/
theorem L5_card_add_card_le {X Y : Entry → ℂ} (hY : Y ∈ perp (U c X)) :
    (alive c X).card + (alive c Y).card ≤ Fintype.card κ := by
  classical
  have h := Finset.card_union_of_disjoint (disjoint_alive_of_mem_perp hY)
  have h2 := Finset.card_le_card (Finset.subset_univ (alive c Y ∪ alive c X))
  rw [Finset.card_univ] at h2
  omega
/-- The count at a generic point `Y₀` of `W`: `9 + dim ker (sliceOf Y₀) ≤ t(Y₀) + 2 dim nullSp W`.
(From `t(Y₀) + ρ(Y₀) ≥ 2 D(Y₀)` and `U(Y₀)^⊥ ⊆ nullSp W`.) -/
theorem L5_count (hc : Dec s c) (hs : s ≠ 0) {W : Submodule ℂ (Entry → ℂ)} {Y₀ : Entry → ℂ}
    (hgen : ∀ k, (∃ Y ∈ W, c k ⬝ᵥ Y ≠ 0) → c k ⬝ᵥ Y₀ ≠ 0) :
    9 + finrank ℂ (kerS Y₀) ≤ (alive c Y₀).card + 2 * finrank ℂ (nullSp W) := by
  have h1 := hc.two_mul_finrank_U_le hs Y₀
  have h2 := finrank_kerS Y₀
  have h3 := finrank_perp_U c Y₀
  have h4 := Submodule.finrank_mono (hc.perp_U_le_nullSp hs hgen)
  omega
/-- A rank-one `X` with `1 ≤ d(X) ≤ 3` forces at least 18 forms. -/
theorem Dec.lemma5 (hc : Dec s c) (hs : s ≠ 0) {X : Entry → ℂ} (hX : (toMat X).rank = 1)
    (h1 : 1 ≤ finrank ℂ (perp (U c X))) (h3 : finrank ℂ (perp (U c X)) ≤ 3) :
    18 ≤ Fintype.card κ := by
  classical
  have hX0 : X ≠ 0 := ne_zero_of_toMat_rank_ne_zero (by omega)
  have hWK : perp (U c X) ≤ kerS X := hc.perp_U_le_kerS hs X
  have hXW : X ∉ perp (U c X) := hc.not_mem_perp_U_self hs hX0
  -- `t(X) ≥ 14 - 2 d`
  have hd := finrank_perp_U c X
  have htX := hc.two_mul_finrank_U_le hs X
  rw [rank_sliceOf_one hX] at htX
  -- a generic point `Y₀` of `W = U(X)^⊥`, non-zero
  obtain ⟨Y₀, hY₀W, hgen⟩ := exists_generic (perp (U c X)) c
  have hWne : perp (U c X) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h1
    omega
  obtain ⟨Y, hYW, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  obtain ⟨k, hk⟩ := hc.alive_nonempty hs hY0
  have hY₀0 : Y₀ ≠ 0 := by
    rintro rfl
    exact hgen k ⟨Y, hYW, mem_alive.mp hk⟩ (dotProduct_zero _)
  -- the forms alive at `Y₀` are dead at `X`
  have hcard : (alive c Y₀).card + (alive c X).card ≤ Fintype.card κ := by
    rw [← Finset.card_union_of_disjoint (disjoint_alive_of_mem_perp hY₀W)]
    exact Finset.card_le_univ _
  -- `Y₀` is singular, so `dim ker (sliceOf Y₀) ≥ 3`
  have hr : (toMat Y₀).rank ≤ 2 := toMat_rank_le_two_of_mem_kerS hX0 (hWK hY₀W)
  have hk1 := finrank_kerS Y₀
  have hk2 := rank_sliceOf_le_six hr
  have hstar := L5_count hc hs hgen
  -- the three cases
  have hcases : finrank ℂ (perp (U c X)) = 1 ∨ finrank ℂ (perp (U c X)) = 2 ∨
      finrank ℂ (perp (U c X)) = 3 := by omega
  rcases hcases with h | h | h
  · have h6 := hc.six_le_card_alive hs hY₀0 hr
    omega
  · rcases finrank_nullSp_of_two hX hWK hXW h with hN | ⟨hN, hall⟩
    · omega
    · have h4 := hall Y₀ hY₀W
      omega
  · have hN := finrank_nullSp_of_three hX hWK hXW h
    omega
/-! ## The case `d(X) = 4`, and the conclusion for rank one -/

/-- The linear map `b ↦ a bᵀ` (the column vector `a` is fixed). -/
noncomputable def L6_col (a : Fin 3 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Entry → ℂ) where
  toFun b := ofMat (Matrix.vecMulVec a b)
  map_add' b b' := by
    funext e
    simp only [ofMat, Matrix.vecMulVec_apply, Pi.add_apply, mul_add]
  map_smul' t b := by
    funext e
    simp only [ofMat, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
theorem L6_col_apply (a b : Fin 3 → ℂ) : L6_col a b = ofMat (Matrix.vecMulVec a b) := rfl
theorem L6_col_injective {a : Fin 3 → ℂ} (ha : a ≠ 0) : Function.Injective (L6_col a) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  intro b b' h
  funext j
  have h1 := congrFun h (i, j)
  simp only [L6_col_apply, ofMat, Matrix.vecMulVec_apply] at h1
  exact mul_left_cancel₀ hi h1
/-- The space `P = {a bᵀ : b}` has dimension three. -/
theorem L6_finrank_range {a : Fin 3 → ℂ} (ha : a ≠ 0) :
    finrank ℂ (LinearMap.range (L6_col a)) = 3 := by
  rw [LinearMap.finrank_range_of_inj (L6_col_injective ha), Module.finrank_fin_fun]
/-- A dimension count: a subspace of dimension four of `ker (sliceOf (a bᵀ))` (dimension
five) meets `P = {a b'ᵀ : b'}` (dimension three, inside the kernel) in dimension at least two. -/
theorem L6_two_le {a b : Fin 3 → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {V : Submodule ℂ (Entry → ℂ)}
    (hV : V ≤ kerS (L6_col a b)) (h4 : finrank ℂ V = 4) :
    2 ≤ finrank ℂ (LinearMap.range (L6_col a) ⊓ V : Submodule ℂ (Entry → ℂ)) := by
  have hP : LinearMap.range (L6_col a) ≤ kerS (L6_col a b) := by
    rintro _ ⟨b', rfl⟩
    exact vecMulVec_mem_kerS a b b'
  have h5 := finrank_kerS (L6_col a b)
  have h6 : (sliceOf (L6_col a b)).rank = 4 := rank_sliceOf_one (rank_toMat_vecMulVec ha hb)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (L6_col a)) V
  have h2 := Submodule.finrank_mono (sup_le hP hV)
  have h3 := L6_finrank_range ha
  omega
/-- A rank-one `X` with `d(X) = 4` forces at least 18 forms. -/
theorem Dec.lemma6 (hc : Dec s c) (hs : s ≠ 0) {X : Entry → ℂ} (hX : (toMat X).rank = 1)
    (h4 : finrank ℂ (perp (U c X)) = 4) : 18 ≤ Fintype.card κ := by
  by_contra hκ
  obtain ⟨a, b, hab⟩ := exists_vecMulVec_of_rank_one hX
  have hXe : X = L6_col a b := by
    rw [L6_col_apply, ← hab]
    rfl
  have hX0 : X ≠ 0 := ne_zero_of_toMat_rank_ne_zero (by omega)
  have ha : a ≠ 0 := by
    rintro rfl
    apply hX0
    rw [hXe]
    funext e
    simp only [L6_col_apply, ofMat, Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul]
  have hb : b ≠ 0 := by
    rintro rfl
    exact hX0 (hXe.trans (map_zero _))
  -- `W₀ = P ∩ U(X)^⊥` has dimension at least two; `Y₀ = a b₀ᵀ` is a generic point of it.
  have hW0 : 2 ≤ finrank ℂ (LinearMap.range (L6_col a) ⊓ perp (U c X) : Submodule ℂ (Entry → ℂ)) :=
    L6_two_le ha hb (hXe ▸ hc.perp_U_le_kerS hs X) h4
  obtain ⟨Y₀, hY₀, hgen⟩ := exists_generic (LinearMap.range (L6_col a) ⊓ perp (U c X)) c
  obtain ⟨Y₁, hY₁, hY₁ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := LinearMap.range (L6_col a) ⊓ perp (U c X)) (by
      intro h
      rw [h, finrank_bot] at hW0
      omega)
  obtain ⟨k₁, hk₁⟩ := hc.alive_nonempty hs hY₁ne
  have hY₀ne : Y₀ ≠ 0 := by
    rintro rfl
    exact hgen k₁ ⟨Y₁, hY₁, mem_alive.mp hk₁⟩ (dotProduct_zero _)
  obtain ⟨⟨b₀, rfl⟩, hY₀X⟩ := hY₀
  have hb₀ : b₀ ≠ 0 := by
    rintro rfl
    exact hY₀ne (map_zero _)
  have hr : (toMat (L6_col a b₀)).rank = 1 := rank_toMat_vecMulVec ha hb₀
  -- Step 1: `d(Y₀) = 4`: at least one as `X ∈ U(Y₀)^⊥`, at most four, not in `1..3` by `Dec.lemma5`.
  have hXmem : X ∈ perp (U c (L6_col a b₀)) := mem_perp_U_symm hY₀X
  have h4' : finrank ℂ (perp (U c (L6_col a b₀))) = 4 := by
    have h1 : 1 ≤ finrank ℂ (perp (U c (L6_col a b₀))) := by
      by_contra h
      have h0 : perp (U c (L6_col a b₀)) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
      rw [h0] at hXmem
      exact hX0 ((Submodule.mem_bot ℂ).mp hXmem)
    have h5 := hc.five_le_finrank_U hs hr
    have h9 := finrank_perp_U c (L6_col a b₀)
    by_contra h
    exact hκ (hc.lemma5 hs hr h1 (by omega))
  -- Step 2: `W₁ = P ∩ U(Y₀)^⊥` has dimension at least two.
  have hW1 : 2 ≤ finrank ℂ
      (LinearMap.range (L6_col a) ⊓ perp (U c (L6_col a b₀)) : Submodule ℂ (Entry → ℂ)) :=
    L6_two_le ha hb₀ (hc.perp_U_le_kerS hs _) h4'
  -- Step 3: `W₀`, `W₁` lie in `P` of dimension three, so they share some `Y' ≠ 0`; no form is alive there.
  have hne : (LinearMap.range (L6_col a) ⊓ perp (U c X)) ⊓
      (LinearMap.range (L6_col a) ⊓ perp (U c (L6_col a b₀))) ≠ ⊥ := by
    intro h
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (L6_col a) ⊓ perp (U c X))
      (LinearMap.range (L6_col a) ⊓ perp (U c (L6_col a b₀)))
    rw [h, finrank_bot] at h1
    have h2 := Submodule.finrank_mono (sup_le inf_le_left inf_le_left :
      (LinearMap.range (L6_col a) ⊓ perp (U c X)) ⊔
        (LinearMap.range (L6_col a) ⊓ perp (U c (L6_col a b₀))) ≤ LinearMap.range (L6_col a))
    have h3 := L6_finrank_range ha
    omega
  obtain ⟨Y', hY', hY'ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨k, hk⟩ := hc.alive_nonempty hs hY'ne
  apply mem_alive.mp hk
  by_cases hk0 : c k ⬝ᵥ L6_col a b₀ = 0
  · by_contra h
    exact hgen k ⟨Y', hY'.1, h⟩ hk0
  · exact mem_perp_U_iff.mp hY'.2.2 k (mem_alive.mpr hk0)
/-- With at most 17 forms, the forms alive at a rank-one point span everything. -/
theorem Dec.perp_U_eq_bot (hc : Dec s c) (hs : s ≠ 0) (hκ : Fintype.card κ ≤ 17) {X : Entry → ℂ}
    (hX : (toMat X).rank = 1) : perp (U c X) = ⊥ := by
  have h5 := hc.five_le_finrank_U hs hX
  have h9 := finrank_perp_add (U c X)
  by_contra hne
  have h0 : finrank ℂ (perp (U c X)) ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.mp h)
  by_cases h3 : finrank ℂ (perp (U c X)) ≤ 3
  · have := hc.lemma5 hs hX (by omega) h3
    omega
  · have := hc.lemma6 hs hX (by omega)
    omega
/-- A space of dimension at least two of 3 by 3 matrices contains a non-zero
singular matrix (a cubic polynomial has a root; here: a 3 by 3 matrix has an eigenvalue). -/
theorem E_exists_singular {W : Submodule ℂ (Entry → ℂ)} (h2 : 2 ≤ finrank ℂ W) :
    ∃ X ∈ W, X ≠ 0 ∧ (toMat X).det = 0 := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h2
  by_cases hN : (toMat (f 1 : Entry → ℂ)).det = 0
  · exact ⟨f 1, (f 1).2, fun h0 => hf.ne_zero 1 (Subtype.ext h0), hN⟩
  · have hdeg : ((toMat (f 1 : Entry → ℂ))⁻¹ * toMat (f 0 : Entry → ℂ)).charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim]
      simp
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root _ hdeg
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hμ
    refine ⟨μ • (f 1 : Entry → ℂ) - f 0, W.sub_mem (W.smul_mem μ (f 1).2) (f 0).2, ?_, ?_⟩
    · intro h0
      have h1 : μ • f 1 - f 0 = 0 := Subtype.ext h0
      have h3 := Fintype.linearIndependent_iff.mp hf ![-1, μ] (by
        rw [Fin.sum_univ_two]
        show (-1 : ℂ) • f 0 + μ • f 1 = 0
        rw [← h1]
        module)
      have h4 : (-1 : ℂ) = 0 := h3 0
      norm_num at h4
    · have hmul : toMat (μ • (f 1 : Entry → ℂ) - f 0)
          = toMat (f 1 : Entry → ℂ) * (Matrix.scalar (Fin 3) μ
            - (toMat (f 1 : Entry → ℂ))⁻¹ * toMat (f 0 : Entry → ℂ)) := by
        rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_sub, Matrix.mul_smul,
          Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN),
          Matrix.one_mul]
        rfl
      rw [hmul, Matrix.det_mul, hμ, mul_zero]
end Nodes
/-! ## The ending -/

/-- Seven of seventeen forms vanish at some non-zero singular point. -/
theorem exists_singular_dead (c : Fin 17 → Entry → ℂ) :
    ∃ X : Entry → ℂ, X ≠ 0 ∧ (toMat X).det = 0 ∧ (alive c X).card ≤ 10 := by
  have hS : finrank ℂ (Submodule.span ℂ (Set.range fun i : {k : Fin 17 // k.val < 7} => c i.1)) ≤ 7 :=
    (finrank_range_le_card _).trans (by decide)
  have h9 := finrank_perp_add
    (Submodule.span ℂ (Set.range fun i : {k : Fin 17 // k.val < 7} => c i.1))
  obtain ⟨X, hXW, hX0, hXd⟩ := E_exists_singular
    (W := perp (Submodule.span ℂ (Set.range fun i : {k : Fin 17 // k.val < 7} => c i.1))) (by omega)
  refine ⟨X, hX0, hXd, ?_⟩
  have hsub : alive c X ⊆ Finset.univ.filter fun k : Fin 17 => 7 ≤ k.val := by
    intro k hk
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ k, ?_⟩
    by_contra hlt
    exact mem_alive.mp hk (mem_perp_span_iff.mp hXW (c k) ⟨⟨k, by omega⟩, rfl⟩)
  have hcard : (Finset.univ.filter fun k : Fin 17 => 7 ≤ k.val).card = 10 := by decide
  exact (Finset.card_le_card hsub).trans hcard.le
/-- With at most 17 forms and `X ≠ 0`, the space `U(X)^⊥` contains no
point of rank one. -/
theorem Dec.E_no_rank_one {κ : Type*} [Fintype κ] {s : ℂ} {c : κ → Entry → ℂ} (hc : Dec s c)
    (hs : s ≠ 0) (hκ : Fintype.card κ ≤ 17) {X Y : Entry → ℂ} (hX : X ≠ 0) (hY : Y ∈ perp (U c X))
    (hr : (toMat Y).rank = 1) : False := by
  have h := mem_perp_U_symm hY
  rw [hc.perp_U_eq_bot hs hκ hr, Submodule.mem_bot] at h
  exact hX h
theorem E10_ker {Z : Entry → ℂ} (h : Z ∈ kerS (ofMat (nf 2))) :
    Z (2, 2) = 0 ∧ Z (0, 2) = 0 ∧ Z (2, 0) = 0 ∧ Z (1, 2) = 0 ∧ Z (2, 1) = 0 ∧ Z (1, 1) = -Z (0, 0) := by
  rw [mem_kerS] at h
  have h00 := congrFun h (0, 0)
  have h22 := congrFun h (2, 2)
  have h02 := congrFun h (0, 2)
  have h20 := congrFun h (2, 0)
  have h12 := congrFun h (1, 2)
  have h21 := congrFun h (2, 1)
  rw [sliceOf_mulVec] at h00 h22 h02 h20 h12 h21
  simp [ofMat, nf] at h00 h22 h02 h20 h12 h21
  exact ⟨h00, h20, h02, h21, h12, eq_neg_of_add_eq_zero_left h22⟩
theorem E10_rank_one {Z : Entry → ℂ} (hZ : Z ≠ 0) (h22 : Z (2, 2) = 0) (h02 : Z (0, 2) = 0)
    (h20 : Z (2, 0) = 0) (h12 : Z (1, 2) = 0) (h21 : Z (2, 1) = 0) (h11 : Z (1, 1) = -Z (0, 0))
    (hf : Z (0, 0) * Z (0, 0) + Z (0, 1) * Z (1, 0) = 0) : (toMat Z).rank = 1 := by
  have key : ∀ a b : Fin 3 → ℂ, a ≠ 0 → b ≠ 0 → (∀ i j, Z (i, j) = a i * b j) →
      (toMat Z).rank = 1 := by
    intro a b ha hb h
    have hZ' : Z = ofMat (Matrix.vecMulVec a b) := by
      funext ⟨i, j⟩
      simp only [ofMat, Matrix.vecMulVec_apply]
      exact h i j
    rw [hZ']
    exact rank_toMat_vecMulVec ha hb
  by_cases hq : Z (0, 1) = 0
  · have hp : Z (0, 0) = 0 := by
      rw [hq, zero_mul, add_zero] at hf
      exact mul_self_eq_zero.mp hf
    have hs : Z (1, 0) ≠ 0 := by
      intro hs
      apply hZ
      funext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [hp, hq, hs, h22, h02, h20, h12, h21, h11]
    refine key ![0, 1, 0] ![Z (1, 0), 0, 0] ?_ ?_ ?_
    · intro h
      have h1 := congrFun h 1
      simp at h1
    · intro h
      have h1 := congrFun h 0
      exact hs (by simpa using h1)
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hp, hq, h22, h02, h20, h12, h21, h11]
  · have e10 : Z (1, 0) = -Z (0, 0) / Z (0, 1) * Z (0, 0) := by
      field_simp
      linear_combination hf
    have e11 : Z (1, 1) = -Z (0, 0) / Z (0, 1) * Z (0, 1) := by
      rw [h11]
      field_simp
    refine key ![1, -Z (0, 0) / Z (0, 1), 0] ![Z (0, 0), Z (0, 1), 0] ?_ ?_ ?_
    · intro h
      have h1 := congrFun h 0
      simp at h1
    · intro h
      have h1 := congrFun h 1
      exact hq (by simpa using h1)
    · intro i j
      fin_cases i <;> fin_cases j
      · simp
      · simp
      · simp [h02]
      · simpa using e10
      · simpa using e11
      · simp [h12]
      · simp [h20]
      · simp [h21]
      · simp [h22]
/-- For `X` of rank two, every subspace of dimension at least two of `ker (sliceOf X)`
contains a point of rank one. -/
theorem exists_rank_one_mem {X : Entry → ℂ} (hX : (toMat X).rank = 2) {W : Submodule ℂ (Entry → ℂ)}
    (hW : W ≤ kerS X) (h2 : 2 ≤ finrank ℂ W) : ∃ Y ∈ W, (toMat Y).rank = 1 := by
  obtain ⟨A, B, hA, hB, hn⟩ := exists_act_eq_nf X
  rw [hX] at hn
  have hker : ∀ Y ∈ W, act A B Y ∈ kerS (ofMat (nf 2)) := by
    intro Y hY
    rw [← hn]
    exact (mem_kerS_act hA hB).mpr (hW hY)
  have hrank : ∀ Y ∈ W, Y ≠ 0 →
      act A B Y (0, 0) * act A B Y (0, 0) + act A B Y (0, 1) * act A B Y (1, 0) = 0 →
      (toMat Y).rank = 1 := by
    intro Y hY hY0 hf
    obtain ⟨h22, h02, h20, h12, h21, h11⟩ := E10_ker (hker Y hY)
    have hne : act A B Y ≠ 0 := by
      intro h0
      apply hY0
      apply actL_injective hA hB
      rw [actL_apply, h0, map_zero]
    rw [← rank_toMat_act hA hB Y]
    exact E10_rank_one hne h22 h02 h20 h12 h21 h11 hf
  obtain ⟨z₁, hz₁⟩ : ∃ z : W, z ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp (by omega)
  obtain ⟨z₂, hind⟩ := exists_linearIndependent_pair_of_one_lt_finrank (by omega : 1 < finrank ℂ W) hz₁
  rw [LinearIndependent.pair_iff] at hind
  by_cases hf2 : act A B z₂ (0, 0) * act A B z₂ (0, 0) + act A B z₂ (0, 1) * act A B z₂ (1, 0) = 0
  · refine ⟨z₂, z₂.2, hrank z₂ z₂.2 ?_ hf2⟩
    intro h0
    have h1 := hind 0 1 (by
      rw [zero_smul, one_smul, zero_add]
      exact Subtype.ext h0)
    exact one_ne_zero h1.2
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (discrim
      (act A B z₂ (0, 0) * act A B z₂ (0, 0) + act A B z₂ (0, 1) * act A B z₂ (1, 0))
      (2 * act A B z₁ (0, 0) * act A B z₂ (0, 0) + act A B z₁ (0, 1) * act A B z₂ (1, 0)
        + act A B z₂ (0, 1) * act A B z₁ (1, 0))
      (act A B z₁ (0, 0) * act A B z₁ (0, 0) + act A B z₁ (0, 1) * act A B z₁ (1, 0)))
    obtain ⟨t, ht⟩ := exists_quadratic_eq_zero hf2 ⟨r, hr⟩
    have hmem : (z₁ : Entry → ℂ) + t • (z₂ : Entry → ℂ) ∈ W := W.add_mem z₁.2 (W.smul_mem t z₂.2)
    refine ⟨(z₁ : Entry → ℂ) + t • (z₂ : Entry → ℂ), hmem, hrank _ hmem ?_ ?_⟩
    · intro h0
      have h1 := hind 1 t (by
        rw [one_smul]
        exact Subtype.ext h0)
      exact one_ne_zero h1.1
    · have hlin : act A B ((z₁ : Entry → ℂ) + t • (z₂ : Entry → ℂ))
          = act A B z₁ + t • act A B z₂ := by
        simp only [← actL_apply, map_add, map_smul]
      rw [hlin]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ht
/-- The lower bound: no decomposition with 17 forms. -/
theorem no_seventeen {s : ℂ} (hs : s ≠ 0) : ¬ ∃ c : Fin 17 → Entry → ℂ, Dec s c := by
  rintro ⟨c, hc⟩
  have hκ : Fintype.card (Fin 17) ≤ 17 := by simp
  obtain ⟨X, hX0, hXd, hXt⟩ := exists_singular_dead c
  have hXe := hc.two_mul_finrank_U_le hs X
  have hX9 := finrank_perp_add (U c X)
  rcases toMat_rank_of_det_eq_zero hX0 hXd with h1 | h2
  · have hbot := hc.perp_U_eq_bot hs hκ h1
    rw [hbot, finrank_bot] at hX9
    rw [rank_sliceOf_one h1] at hXe
    omega
  · rw [rank_sliceOf_two h2] at hXe
    have hle : perp (U c X) ≤ kerS X := hc.perp_U_le_kerS hs X
    by_cases hd2 : 2 ≤ finrank ℂ (perp (U c X))
    · obtain ⟨Y, hY, hYr⟩ := exists_rank_one_mem h2 hle hd2
      exact hc.E_no_rank_one hs hκ hX0 hY hYr
    · have hd1 : finrank ℂ (perp (U c X)) = 1 := by omega
      have hne : perp (U c X) ≠ ⊥ := by
        intro h
        rw [h, finrank_bot] at hd1
        omega
      obtain ⟨Y, hY, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hYle := toMat_rank_le_two_of_mem_kerS hX0 (hle hY)
      have hYpos := toMat_rank_pos hY0
      by_cases hY1 : (toMat Y).rank = 1
      · exact hc.E_no_rank_one hs hκ hX0 hY hY1
      · have hY2 : (toMat Y).rank = 2 := by omega
        have hcard := L5_card_add_card_le hY
        rw [Fintype.card_fin] at hcard
        have hYe := hc.two_mul_finrank_U_le hs Y
        rw [rank_sliceOf_two hY2] at hYe
        have hY9 := finrank_perp_add (U c Y)
        obtain ⟨Z, hZ, hZr⟩ := exists_rank_one_mem hY2 (hc.perp_U_le_kerS hs Y) (by omega)
        exact hc.E_no_rank_one hs hκ hY0 hZ hZr
/-- The theorem. -/
theorem waring_rank : IsLeast {r : ℕ | HasPowerSum r} 18 := by
  refine ⟨hasPowerSum_eighteen, fun r hr => ?_⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := tensor_of_hasPowerSum (hasPowerSum_mono (r := r) (s := 17) (by omega) hr)
  refine no_seventeen (s := 1 / 6) (by norm_num) ⟨c, fun e f g => ?_⟩
  rw [← hc e f g]
  ring
end OMA.Waring

theorem OMA.rootSolution_opg_waring_rank_of_determinant : type_of% @OMA.S_opg_waring_rank_of_determinant.main :=
  OMA.Waring.waring_rank

-- Step proof (proverF2s for @YevhenDiachenko0): a direct consequence of the copied root theorem.
theorem OMA.solution : OMA.R_opg_waring_rank_of_determinant_R1.H2 :=
  OMA.rootSolution_opg_waring_rank_of_determinant.2

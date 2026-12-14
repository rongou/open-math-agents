import OMAReductions.R_arxiv_2610_01216_R1

/-!
# Two incidence constructions and an algebraic feasibility test

The Johnson branch is Theorem 10.2 of Quang Hung Tran, arXiv:2610.01216.
A second branch uses all affine lines of the vector space over the field with
three elements. The remaining finite and unbounded ranges are stated in terms
of an invertible matrix, strict inequalities, and exact matrix identities.
The equivalence below recovers positive semidefiniteness, rank and the
positive kernel vector in the original definition.
-/

open Matrix BigOperators OMA.S_arxiv_2610_01216

namespace MorleyFeasibility

private noncomputable def center (n : ℕ) : ShapeMatrix n :=
  1 - Matrix.of (fun _ _ => ((n : ℝ) + 1)⁻¹)

private theorem center_apply {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ((center n).mulVec x) i = x i - ((n : ℝ) + 1)⁻¹ * ∑ j, x j := by
  unfold center
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  change x i - (∑ j, ((n : ℝ) + 1)⁻¹ * x j) = _
  rw [Finset.mul_sum]

private theorem center_ker (n : ℕ) :
    (center n).mulVecLin.ker = Submodule.span ℝ {(1 : Fin (n + 1) → ℝ)} := by
  ext x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro hx
    refine ⟨((n : ℝ) + 1)⁻¹ * ∑ j, x j, ?_⟩
    funext i
    have hi := congrFun hx i
    rw [center_apply] at hi
    simpa using (sub_eq_zero.mp hi).symm
  · rintro ⟨c, rfl⟩
    funext i
    rw [center_apply]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [nsmul_eq_mul, hn]

private theorem center_rank (n : ℕ) : (center n).rank = n := by
  have hdim := (center n).mulVecLin.finrank_range_add_finrank_ker
  rw [center_ker, finrank_span_singleton one_ne_zero, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hdim
  change Module.finrank ℝ (LinearMap.range _) = _
  omega

private theorem center_posSemidef (n : ℕ) : (center n).PosSemidef := by
  have hsym : (center n)ᴴ = center n := by
    ext i j
    simp [center, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  let J : ShapeMatrix n := Matrix.of (fun _ _ => ((n : ℝ) + 1)⁻¹)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hJ : J * J = J := by
    ext i j
    rw [Matrix.mul_apply]
    simp [J, nsmul_eq_mul, hn]
  have hsq : center n * center n = center n := by
    change (1 - J) * (1 - J) = 1 - J
    rw [sub_mul, mul_sub J, one_mul, mul_one, hJ, sub_self, sub_zero]
  simpa only [hsym, hsq] using Matrix.posSemidef_conjTranspose_mul_self (center n)

private theorem centeredWeight_factor {n : ℕ} (d : Fin (n + 1) → ℝ) :
    centeredWeight d = Matrix.diagonal d * center n * Matrix.diagonal d := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : i = j
  · subst j
    simp [centeredWeight, center, div_eq_mul_inv]
    ring
  · simp [centeredWeight, center, h, div_eq_mul_inv]
    ring

private theorem diagonal_det_ne_zero {n : ℕ} {d : Fin (n + 1) → ℝ}
    (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (hd i).ne'

private theorem centeredWeight_mulVec_eq_zero_iff {n : ℕ} {d : Fin (n + 1) → ℝ}
    (hd : ∀ i, 0 < d i) (x : Fin (n + 1) → ℝ) :
    (centeredWeight d).mulVec x = 0 ↔ ∃ c : ℝ, ∀ i, d i * x i = c := by
  rw [centeredWeight_factor, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hzero : (Matrix.diagonal d).mulVec
        ((center n).mulVec ((Matrix.diagonal d).mulVec x)) = 0 ↔
      (center n).mulVec ((Matrix.diagonal d).mulVec x) = 0 :=
    ⟨Matrix.eq_zero_of_mulVec_eq_zero (diagonal_det_ne_zero hd), by
      intro h
      rw [h, Matrix.mulVec_zero]⟩
  rw [hzero, ← Matrix.mulVecLin_apply, ← LinearMap.mem_ker, center_ker,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, fun i => by simpa [Matrix.mulVec_diagonal] using (congrFun hc i).symm⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext i
    simpa [Matrix.mulVec_diagonal] using (hc i).symm

private theorem gram_mulVec {n : ℕ} {K : ShapeMatrix n} {d : Fin (n + 1) → ℝ}
    (hgram : normalGram K = (4 : ℝ) • (K * centeredWeight d * K))
    (x : Fin (n + 1) → ℝ) :
    (normalGram K).mulVec x = (4 : ℝ) • K.mulVec ((centeredWeight d).mulVec (K.mulVec x)) := by
  rw [hgram, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

private theorem gram_ker {n : ℕ} {K : ShapeMatrix n} {S : Fin (n + 1) → ℝ}
    (hrank : (normalGram K).rank = n) (hS : (normalGram K).mulVec S = 0)
    (hS_ne : S ≠ 0) :
    (normalGram K).mulVecLin.ker = Submodule.span ℝ {S} := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    change (normalGram K).mulVec x = 0
    exact hS
  · rw [finrank_span_singleton hS_ne]
    have hdim := (normalGram K).mulVecLin.finrank_range_add_finrank_ker
    change (normalGram K).rank + _ = _ at hdim
    rw [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega

/-- The Morley feasibility condition reduces to invertibility, positive witnesses, and
the weighted Gram equation. The positive kernel vector is scaled to give unit coordinates
after applying the shape matrix and the diagonal weights. -/
theorem hasRegularMorley_iff {n : ℕ} (K : ShapeMatrix n) :
    HasRegularMorley K ↔
      (∀ i j, K i j = K j i) ∧
      (∀ i, K i i = 1) ∧
      (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) ∧
      K.det ≠ 0 ∧
      ∃ d S : Fin (n + 1) → ℝ, (∀ i, 0 < d i) ∧ (∀ i, 0 < S i) ∧
        (∀ i, d i * (K.mulVec S) i = 1) ∧
        normalGram K = (4 : ℝ) • (K * centeredWeight d * K) := by
  constructor
  · rintro ⟨hsym, hdiag, hrange, _, hrank, ⟨S, hSpos, hS⟩, d, hd, hgram⟩
    have hKpos (i j : Fin (n + 1)) : 0 < K i j := by
      by_cases h : i = j
      · subst j
        simp [hdiag]
      · exact zero_lt_one.trans (hrange i j h).1
    have hKS (i : Fin (n + 1)) : 0 < (K.mulVec S) i := by
      change 0 < ∑ j, K i j * S j
      apply Finset.sum_pos _ Finset.univ_nonempty
      exact fun j _ => mul_pos (hKpos i j) (hSpos j)
    have hS_ne : S ≠ 0 := fun h => (hSpos 0).ne' (congrFun h 0)
    have hker := gram_ker hrank hS hS_ne
    have hdet : K.det ≠ 0 := by
      intro hdet
      obtain ⟨x, hx, hKx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hxker : x ∈ (normalGram K).mulVecLin.ker := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, gram_mulVec hgram, hKx]
        simp
      rw [hker, Submodule.mem_span_singleton] at hxker
      obtain ⟨c, rfl⟩ := hxker
      rw [Matrix.mulVec_smul] at hKx
      have hzero : c * (K.mulVec S) 0 = 0 := congrFun hKx 0
      have hc : c = 0 := (mul_eq_zero.mp hzero).resolve_right (hKS 0).ne'
      exact hx (by simp [hc])
    have hW : (centeredWeight d).mulVec (K.mulVec S) = 0 := by
      rw [gram_mulVec hgram] at hS
      have hzero := (smul_eq_zero.mp hS).resolve_left (by norm_num : (4 : ℝ) ≠ 0)
      exact Matrix.eq_zero_of_mulVec_eq_zero hdet hzero
    obtain ⟨c, hc⟩ := (centeredWeight_mulVec_eq_zero_iff hd _).mp hW
    have hcpos : 0 < c := hc 0 ▸ mul_pos (hd 0) (hKS 0)
    refine ⟨hsym, hdiag, hrange, hdet, d, c⁻¹ • S, hd, ?_, ?_, hgram⟩
    · intro i
      change 0 < c⁻¹ * S i
      exact mul_pos (inv_pos.mpr hcpos) (hSpos i)
    · intro i
      rw [Matrix.mulVec_smul]
      change d i * (c⁻¹ * (K.mulVec S) i) = 1
      rw [mul_left_comm, hc, inv_mul_cancel₀ hcpos.ne']
  · rintro ⟨hsym, hdiag, hrange, hdet, d, S, hd, hSpos, hcoord, hgram⟩
    have hKs : Kᴴ = K := by
      ext i j
      simpa using hsym j i
    have hDs : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by simp
    have hDdet := diagonal_det_ne_zero hd
    have hWpsd : (centeredWeight d).PosSemidef := by
      rw [centeredWeight_factor]
      simpa only [hDs] using (center_posSemidef n).conjTranspose_mul_mul_same (Matrix.diagonal d)
    refine ⟨hsym, hdiag, hrange, ?_, ?_, ⟨S, hSpos, ?_⟩, d, hd, hgram⟩
    · rw [hgram]
      exact ((hKs ▸ hWpsd.conjTranspose_mul_mul_same K)).smul (by norm_num : (0 : ℝ) ≤ 4)
    · rw [hgram, Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero (by norm_num : (4 : ℝ) ≠ 0)),
          Matrix.rank_mul_eq_left_of_det_ne_zero K _ hdet,
          Matrix.rank_mul_eq_right_of_det_ne_zero K _ hdet,
          centeredWeight_factor,
          Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hDdet,
          Matrix.rank_mul_eq_right_of_det_ne_zero _ _ hDdet, center_rank]
    · rw [gram_mulVec hgram, (centeredWeight_mulVec_eq_zero_iff hd _).mpr ⟨1, hcoord⟩]
      simp

end MorleyFeasibility





namespace MorleyProjectors

theorem exists_projectors
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B C : Matrix ι ι ℝ) (b c : ℝ)
    (hb : b ≠ 0)
    (hBt : B.transpose = B) (hCt : C.transpose = C)
    (hCC : C * C = C)
    (hBC : B * C = c • C) (hCB : C * B = c • C)
    (hBB : B * B = b • B + (c * (c - b)) • C) :
    ∃ E1 E2 : Matrix ι ι ℝ,
      E1.transpose = E1 ∧ E2.transpose = E2 ∧
      E1 * E1 = E1 ∧ E2 * E2 = E2 ∧
      E1 * E2 = 0 ∧ E1 + E2 = 1 - C ∧ B = c • C + b • E1 := by
  let A := B - c • C
  let E1 := b⁻¹ • A
  let E2 := 1 - C - E1
  have hAC : A * C = 0 := by
    simp [A, sub_mul, hBC, hCC]
  have hCA : C * A = 0 := by
    simp [A, mul_sub, hCB, hCC]
  have hAA : A * A = b • A := by
    simp only [A, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hBB, hBC, hCB,
      hCC]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hE1t : E1.transpose = E1 := by
    simp [E1, A, hBt, hCt]
  have hE2t : E2.transpose = E2 := by
    simp [E2, hCt, hE1t]
  have hE1C : E1 * C = 0 := by
    simp [E1, hAC]
  have hCE1 : C * E1 = 0 := by
    simp [E1, hCA]
  have hE11 : E1 * E1 = E1 := by
    calc
      E1 * E1 = b⁻¹ • (b⁻¹ • (A * A)) := by
        simp only [E1, smul_mul_assoc, mul_smul_comm]
      _ = E1 := by
        rw [hAA, show b⁻¹ • (b • A) = A by
          rw [smul_smul, inv_mul_cancel₀ hb, one_smul]]
  have hE12 : E1 * E2 = 0 := by
    simp [E2, mul_sub, hE1C, hE11]
  have hE21 : E2 * E1 = 0 := by
    simp [E2, sub_mul, hCE1, hE11]
  have hE2C : E2 * C = 0 := by
    simp [E2, sub_mul, hCC, hE1C]
  have hE22 : E2 * E2 = E2 := by
    calc
      E2 * E2 = E2 * 1 - E2 * C - E2 * E1 := by
        change E2 * (1 - C - E1) = _
        rw [mul_sub, mul_sub]
      _ = E2 := by simp [hE2C, hE21]
  refine ⟨E1, E2, hE1t, hE2t, hE11, hE22, hE12, ?_, ?_⟩
  · dsimp [E2]
    abel
  · rw [show b • E1 = A by rw [show E1 = b⁻¹ • A from rfl, smul_smul,
      mul_inv_cancel₀ hb, one_smul]]
    dsimp [A]
    abel

end MorleyProjectors



namespace MorleySpectral

open Matrix
open scoped BigOperators

/-- The matrix that projects onto the subspace of constant vectors. -/
private noncomputable def constants (ι : Type*) [Fintype ι] : Matrix ι ι ℝ :=
  Matrix.of fun _ _ => (Fintype.card ι : ℝ)⁻¹

variable {ι : Type*} [Fintype ι]

private theorem constants_mulVec (x : ι → ℝ) :
    (constants ι).mulVec x = ((Fintype.card ι : ℝ)⁻¹ * ∑ j, x j) • (1 : ι → ℝ) := by
  ext i
  simp [constants, Matrix.mulVec, dotProduct, Finset.mul_sum]

private theorem constants_mulVec_one [Nonempty ι] :
    (constants ι).mulVec (1 : ι → ℝ) = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [constants_mulVec]
  simp [hcard]

private theorem posSemidef_of_symmetric_idempotent {E : Matrix ι ι ℝ}
    (hsymm : Eᵀ = E) (hsquare : E * E = E) : E.PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hsymm, hsquare] using
    Matrix.posSemidef_conjTranspose_mul_self E

/-- Assemble two symmetric spectral projections on the complement of the constants. -/
theorem assemble [DecidableEq ι] [Nonempty ι]
    {E1 E2 H K : Matrix ι ι ℝ} {k0 k1 k2 h1 h2 scale : ℝ}
    (hsymm1 : E1ᵀ = E1) (hsymm2 : E2ᵀ = E2)
    (hsquare1 : E1 * E1 = E1) (hsquare2 : E2 * E2 = E2)
    (horth : E1 * E2 = 0) (hsum : E1 + E2 = 1 - constants ι)
    (hpos1 : 0 < h1) (hpos2 : 0 < h2)
    (hcoef1 : h1 = scale * k1 ^ 2) (hcoef2 : h2 = scale * k2 ^ 2)
    (hK : K = k0 • constants ι + k1 • E1 + k2 • E2)
    (hH : H = h1 • E1 + h2 • E2) :
    H.PosSemidef ∧ H.rank = Fintype.card ι - 1 ∧ H.mulVec 1 = 0 ∧
      H = scale • (K * (1 - constants ι) * K) := by
  have horth' : E2 * E1 = 0 := by
    simpa [Matrix.transpose_mul, hsymm1, hsymm2] using
      congrArg Matrix.transpose horth
  have hE1_right : E1 * constants ι = 0 := by
    have he : E1 * (1 - constants ι) = E1 := by
      simp [← hsum, mul_add, hsquare1, horth]
    rw [mul_sub, mul_one] at he
    exact sub_eq_self.mp he
  have hE2_right : E2 * constants ι = 0 := by
    have he : E2 * (1 - constants ι) = E2 := by
      simp [← hsum, mul_add, hsquare2, horth']
    rw [mul_sub, mul_one] at he
    exact sub_eq_self.mp he
  have hconst_symm : (constants ι)ᵀ = constants ι := by
    ext i j
    rfl
  have hE1_left : constants ι * E1 = 0 := by
    simpa [Matrix.transpose_mul, hsymm1, hconst_symm] using
      congrArg Matrix.transpose hE1_right
  have hE2_left : constants ι * E2 = 0 := by
    simpa [Matrix.transpose_mul, hsymm2, hconst_symm] using
      congrArg Matrix.transpose hE2_right
  have hPSD : H.PosSemidef := by
    rw [hH]
    exact ((posSemidef_of_symmetric_idempotent hsymm1 hsquare1).smul hpos1.le).add
      ((posSemidef_of_symmetric_idempotent hsymm2 hsquare2).smul hpos2.le)
  have hHconst : H * constants ι = 0 := by
    simp [hH, add_mul, hE1_right, hE2_right]
  have hHone : H.mulVec (1 : ι → ℝ) = 0 := by
    rw [← constants_mulVec_one, Matrix.mulVec_mulVec, hHconst, Matrix.zero_mulVec]
  let B : Matrix ι ι ℝ := h1⁻¹ • E1 + h2⁻¹ • E2
  have hBH : B * H = 1 - constants ι := by
    rw [← hsum, hH]
    simp [B, add_mul, mul_add, smul_smul,
      hsquare1, hsquare2, horth, horth', hpos1.ne', hpos2.ne']
  have hker : LinearMap.ker H.mulVecLin = Submodule.span ℝ {(1 : ι → ℝ)} := by
    ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hx
      have he : (1 - constants ι).mulVec x = 0 := by
        rw [← hBH, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at he
      exact ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ j, x j, (constants_mulVec x).symm.trans he.symm⟩
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, hHone, smul_zero]
  have hone : (1 : ι → ℝ) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro he
    exact one_ne_zero (congrFun he i)
  have hrank : H.rank = Fintype.card ι - 1 := by
    have hdim := H.mulVecLin.finrank_range_add_finrank_ker
    rw [hker, finrank_span_singleton hone, Module.finrank_pi] at hdim
    have hdim' : H.rank + 1 = Fintype.card ι := hdim
    omega
  refine ⟨hPSD, hrank, hHone, ?_⟩
  have hKS : K * (1 - constants ι) = k1 • E1 + k2 • E2 := by
    rw [← hsum, hK]
    simp [add_mul, mul_add, hsquare1, hsquare2, horth, horth',
      hE1_left, hE2_left]
  rw [hKS, hK, hH, hcoef1, hcoef2]
  simp [add_mul, mul_add, smul_add, smul_smul,
    hsquare1, hsquare2, horth, horth', hE1_right, hE2_right, pow_two]

end MorleySpectral
namespace OMA.R_arxiv_2610_01216_R1_H2_R1
open OMA.S_arxiv_2610_01216 Matrix

/-- Tran's Johnson family, indexed by two-element subsets. -/
def H1 : Prop := ∀ k : ℕ, 9 ≤ k → ∃ K : ShapeMatrix (k.choose 2 - 1),
  HasRegularMorley K ∧ NoReflection K

/-- Affine lines with three points per line. -/
def H2 : Prop := ∀ d : ℕ, 100000 ≤ 3^d →
  ∃ K : ShapeMatrix ((3^d * (3^d-1) / 6) - 1), HasRegularMorley K ∧ NoReflection K

/-- The remaining cases in the finite range of Tran's Theorem B. -/
def H3 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 200 → ¬ (n+1).Prime →
  (∀ q : ℕ, 8 ≤ q → n ≠ q^2-1) → (∀ k : ℕ, 9 ≤ k → n ≠ k.choose 2 - 1) →
  ∃ K : ShapeMatrix n,
    (∀ i j, K i j = K j i) ∧ (∀ i, K i i = 1) ∧
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) ∧ K.det ≠ 0 ∧
    (∃ d S : Fin (n + 1) → ℝ, (∀ i, 0 < d i) ∧ (∀ i, 0 < S i) ∧
      (∀ i, d i * (K.mulVec S) i = 1) ∧ normalGram K = (4:ℝ) • (K * centeredWeight d * K)) ∧
    NoReflection K

/-- The remaining unbounded range, with the rank and semidefiniteness tests eliminated. -/
def H4 : Prop := ∀ n : ℕ, 201 ≤ n → ¬ (n+1).Prime →
  (∀ q : ℕ, 8 ≤ q → n ≠ q^2-1) → (∀ k : ℕ, 9 ≤ k → n ≠ k.choose 2 - 1) →
  (∀ d : ℕ, 100000 ≤ 3^d → n ≠ (3^d * (3^d-1) / 6) - 1) →
  ∃ K : ShapeMatrix n,
    (∀ i j, K i j = K j i) ∧ (∀ i, K i i = 1) ∧
    (∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2) ∧ K.det ≠ 0 ∧
    (∃ d S : Fin (n + 1) → ℝ, (∀ i, 0 < d i) ∧ (∀ i, 0 < S i) ∧
      (∀ i, d i * (K.mulVec S) i = 1) ∧ normalGram K = (4:ℝ) • (K * centeredWeight d * K)) ∧
    NoReflection K

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2610_01216_R1.H2 := by
  intro johnson affine small large n hn composite nonsquare
  by_cases tri : ∃ k : ℕ, 9 ≤ k ∧ n = k.choose 2 - 1
  · obtain ⟨k,hk,rfl⟩ := tri
    exact johnson k hk
  push Not at tri
  by_cases finite : n ≤ 200
  · obtain ⟨K,hs,hd,hr,hdet,hw,sep⟩ := small n hn finite composite nonsquare tri
    exact ⟨K,(MorleyFeasibility.hasRegularMorley_iff K).2 ⟨hs,hd,hr,hdet,hw⟩,sep⟩
  by_cases lines : ∃ d : ℕ, 100000 ≤ 3^d ∧ n = (3^d * (3^d-1) / 6) - 1
  · obtain ⟨d,hd,rfl⟩ := lines
    exact affine d hd
  push Not at lines
  obtain ⟨K,hs,hd,hr,hdet,hw,sep⟩ := large n (by omega) composite nonsquare tri lines
  exact ⟨K,(MorleyFeasibility.hasRegularMorley_iff K).2 ⟨hs,hd,hr,hdet,hw⟩,sep⟩
end OMA.R_arxiv_2610_01216_R1_H2_R1

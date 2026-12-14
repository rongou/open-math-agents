import OMAReductions.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Translation, `GL₄(ℚ)` Equivariance, and Perturbative Closure for 4D Smooth Schoenflies

This reduction establishes structural symmetries and unconditional closures for the rational
polynomial chord-bounded chain problem `opg-smooth-4-dimensional-schoenflies-problem.R1.H2.R1.H2`:

1. **Translation normalization**: subtracting the constant term `P(0)` preserves all pairwise
   differences `P(x) - P(y)` identically along the straight-line homotopy `P - P(0) → P`,
   reducing unconditionally to origin-fixing maps `P(0) = 0`.
2. **Elementary Gaussian factorization of `GL₄(ℚ)`**: every invertible `4 × 4` rational matrix
   `A` (`A.det ≠ 0`) factors as a finite product of elementary shears (`I + c E_{ab}`, `a ≠ b`),
   a positive rational diagonal matrix, and a diagonal sign matrix `diag(±1, ±1, ±1, ±1)`.
3. **`GL₄(ℚ)` left-equivariance**: left-multiplication by every `A ∈ GL₄(ℚ)` preserves existence
   of a valid piecewise-linear chord-bounded polynomial chain to a sphere-bijective map.
4. **Unconditional closure of affine and linearly-dominated maps**: every bi-Lipschitz affine
   polynomial map (`∀ i, (P i).totalDegree ≤ 1`), and more generally every map whose invertible
   linear part `DP(0)` dominates its higher-degree remainder `R = DP(0)⁻¹(P - P(0)) - id` by a
   `1/2`-Lipschitz bound on `S³`, is unconditionally discharged via an explicit finite chain.

The remaining normalized origin-fixing maps of degree `≥ 2` are split into two independent
hypotheses:
* `H1`: unit-tangent maps (`P(0) = 0`, `DP(0) = I₄`, `max deg ≥ 2`) whose nonlinear remainder
  violates the `1/2`-Lipschitz contraction bound on `S³`.
* `H2`: singular-origin maps (`P(0) = 0`, `det DP(0) = 0`, `max deg ≥ 2`).
-/

open Set Finset Matrix
open scoped BigOperators

namespace OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1_H2_R1

noncomputable section

private abbrev Poly := Fin 4 → MvPolynomial (Fin 4) ℚ

private def sqBound (N : ℕ) (f : (Fin 4 → ℝ) → Fin 4 → ℝ) : Prop :=
  ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
    ∑ i : Fin 4, (x i - y i) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, (f x i - f y i) ^ 2

private def evalPoly (P : Poly) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  MvPolynomial.aeval x (P i)

private def SegBound (A B : Poly) : Prop :=
  ∃ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
    sqBound N (fun x i => (1 - t) * evalPoly A x i + t * evalPoly B x i)

private def IsChain (P : Poly) : Prop :=
  ∃ (m : ℕ) (C : Fin (m + 1) → Poly),
    C (Fin.last m) = P ∧
    (∀ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 →
      ∑ i : Fin 4, (evalPoly (C 0) x i) ^ 2 = 1) ∧
    (∀ y : Fin 4 → ℝ, ∑ i : Fin 4, y i ^ 2 = 1 →
      ∃ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 ∧
        ∀ i : Fin 4, evalPoly (C 0) x i = y i) ∧
    ∀ k : Fin m, SegBound (C k.castSucc) (C k.succ)

private lemma exists_nat_sq_ge (c : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ c ≤ (N : ℝ) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max c 1)
  refine ⟨n, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right c 1) hn
    exact_mod_cast h1
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right c 1) hn
    have hc : c ≤ (n : ℝ) := le_trans (le_max_left c 1) hn
    nlinarith

private lemma sqBound_of_scale {N : ℕ} {f g : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hf : sqBound N f) {c : ℝ}
    (hfg : ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      ∑ i : Fin 4, (f x i - f y i) ^ 2 ≤ c * ∑ i : Fin 4, (g x i - g y i) ^ 2) :
    ∃ M : ℕ, 1 ≤ M ∧ sqBound M g := by
  obtain ⟨M, hM1, hM⟩ := exists_nat_sq_ge ((N : ℝ) ^ 2 * c)
  refine ⟨M, hM1, fun x y hx hy => ?_⟩
  have h1 := hf x y hx hy
  have h2 := hfg x y hx hy
  have hnonneg : 0 ≤ ∑ i : Fin 4, (g x i - g y i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  calc ∑ i : Fin 4, (x i - y i) ^ 2
      ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, (f x i - f y i) ^ 2 := h1
    _ ≤ (N : ℝ) ^ 2 * (c * ∑ i : Fin 4, (g x i - g y i) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hN2
    _ = ((N : ℝ) ^ 2 * c) * ∑ i : Fin 4, (g x i - g y i) ^ 2 := by ring
    _ ≤ (M : ℝ) ^ 2 * ∑ i : Fin 4, (g x i - g y i) ^ 2 :=
        mul_le_mul_of_nonneg_right hM hnonneg

private lemma isChain_step {A B : Poly} (hA : IsChain A) (hAB : SegBound A B) : IsChain B := by
  rcases hA with ⟨m, C, hlast, hnorm, hsurj, hseg⟩
  let C' : Fin (m + 2) → Poly := fun k =>
    if h : k.val ≤ m then C ⟨k.val, Nat.lt_succ_of_le h⟩ else B
  have hC'_le : ∀ (k : Fin (m + 2)) (hk : k.val ≤ m),
      C' k = C ⟨k.val, Nat.lt_succ_of_le hk⟩ := fun k hk => dif_pos hk
  have hC'_last : C' (Fin.last (m + 1)) = B := by
    dsimp [C']
    exact dif_neg (by simp)
  have hC'_zero : C' 0 = C 0 := by
    rw [hC'_le 0 (Nat.zero_le m)]
    rfl
  refine ⟨m + 1, C', hC'_last, ?_, ?_, ?_⟩
  · intro x hx
    rw [hC'_zero]
    exact hnorm x hx
  · intro y hy
    rw [hC'_zero]
    exact hsurj y hy
  · intro k
    by_cases hk : k.val < m
    · have h1 : C' k.castSucc = C ⟨k.val, Nat.lt_succ_of_lt hk⟩ :=
        hC'_le k.castSucc (Nat.le_of_lt hk)
      have h2 : C' k.succ = C ⟨k.val + 1, Nat.succ_lt_succ hk⟩ :=
        hC'_le k.succ hk
      rw [h1, h2]
      exact hseg ⟨k.val, hk⟩
    · have hkm : k.val = m := by omega
      have h1 : C' k.castSucc = A := by
        rw [hC'_le k.castSucc (by simp [hkm])]
        have : (⟨k.castSucc.val, Nat.lt_succ_of_le (by simp [hkm])⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp [hkm])
        rw [this, hlast]
      have h2 : C' k.succ = B := by
        dsimp [C']
        exact dif_neg (by simp [hkm])
      rw [h1, h2]
      exact hAB

private def idPoly : Poly := fun i => MvPolynomial.X i

private lemma evalPoly_idPoly (x : Fin 4 → ℝ) (i : Fin 4) : evalPoly idPoly x i = x i := by
  simp [evalPoly, idPoly]

private lemma isChain_idPoly : IsChain idPoly := by
  refine ⟨0, fun _ => idPoly, rfl, ?_, ?_, fun k => Fin.elim0 k⟩
  · intro x hx; simpa [evalPoly_idPoly] using hx
  · intro y hy; exact ⟨y, hy, fun i => evalPoly_idPoly y i⟩

/- ## Section 1: Translation Normalization -/

private def zeroConst (P : Poly) : Poly :=
  fun i => P i - MvPolynomial.C (MvPolynomial.constantCoeff (P i))

private lemma constantCoeff_zeroConst (P : Poly) (i : Fin 4) :
    MvPolynomial.constantCoeff (zeroConst P i) = 0 := by
  simp [zeroConst]

private lemma evalPoly_zeroConst (P : Poly) (x : Fin 4 → ℝ) (i : Fin 4) :
    evalPoly (zeroConst P) x i =
      evalPoly P x i - ((MvPolynomial.constantCoeff (P i) : ℚ) : ℝ) := by
  simp [evalPoly, zeroConst]

private lemma segBound_zeroConst {P : Poly} {N : ℕ} (hP : sqBound N (evalPoly P)) :
    SegBound (zeroConst P) P := by
  refine ⟨N, fun t _ x y hx hy => ?_⟩
  have hdiff : ∀ i : Fin 4,
      ((1 - t) * evalPoly (zeroConst P) x i + t * evalPoly P x i) -
      ((1 - t) * evalPoly (zeroConst P) y i + t * evalPoly P y i) =
      evalPoly P x i - evalPoly P y i := by
    intro i
    simp only [evalPoly_zeroConst]
    ring
  simp_rw [hdiff]
  exact hP x y hx hy

private lemma sqBound_zeroConst {P : Poly} {N : ℕ} (hP : sqBound N (evalPoly P)) :
    sqBound N (evalPoly (zeroConst P)) := by
  intro x y hx hy
  have hdiff : ∀ i : Fin 4,
      evalPoly (zeroConst P) x i - evalPoly (zeroConst P) y i =
      evalPoly P x i - evalPoly P y i := by
    intro i
    simp only [evalPoly_zeroConst]
    ring
  simp_rw [hdiff]
  exact hP x y hx hy

/- ## Section 2: Matrix Left-Action on `Poly` and Elementary Shear / Diagonal Steps -/

private def matMulPoly (A : Matrix (Fin 4) (Fin 4) ℚ) (P : Poly) : Poly :=
  fun i => ∑ j : Fin 4, MvPolynomial.C (A i j) * P j

private lemma evalPoly_matMulPoly (A : Matrix (Fin 4) (Fin 4) ℚ) (P : Poly)
    (x : Fin 4 → ℝ) (i : Fin 4) :
    evalPoly (matMulPoly A P) x i = ∑ j : Fin 4, (A i j : ℝ) * evalPoly P x j := by
  simp [evalPoly, matMulPoly, map_sum, map_mul]

private lemma matMulPoly_one (P : Poly) : matMulPoly 1 P = P := by
  funext i
  simp [matMulPoly, Matrix.one_apply]

private lemma matMulPoly_mul (A B : Matrix (Fin 4) (Fin 4) ℚ) (P : Poly) :
    matMulPoly (A * B) P = matMulPoly A (matMulPoly B P) := by
  funext i
  simp only [matMulPoly, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1; funext k; congr 1; funext j; ring

private lemma constantCoeff_matMulPoly (A : Matrix (Fin 4) (Fin 4) ℚ) (P : Poly)
    (h0 : ∀ j, MvPolynomial.constantCoeff (P j) = 0) (i : Fin 4) :
    MvPolynomial.constantCoeff (matMulPoly A P i) = 0 := by
  simp [matMulPoly, map_sum, map_mul, h0]

private def shearMat (a b : Fin 4) (c : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => (if i = j then 1 else 0) + if i = a ∧ j = b then c else 0

private lemma shearMat_mul_vec {a b : Fin 4} (hab : a ≠ b) (c : ℚ) (v : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j : Fin 4, (shearMat a b c i j : ℝ) * v j = v i + if i = a then (c : ℝ) * v b else 0 := by
  have hsplit : ∀ j : Fin 4, (shearMat a b c i j : ℝ) * v j =
      (if i = j then v j else 0) + (if i = a ∧ j = b then (c : ℝ) * v j else 0) := by
    intro j
    dsimp [shearMat]
    by_cases h1 : i = j <;> by_cases h2 : i = a ∧ j = b
    · exfalso; exact hab (h2.1.symm.trans (h1.trans h2.2))
    · simp only [if_pos h1, if_neg h2, add_zero, Rat.cast_one, one_mul]
    · simp only [if_neg h1, if_pos h2, zero_add]
    · simp only [if_neg h1, if_neg h2, add_zero, Rat.cast_zero, zero_mul]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : ∑ j : Fin 4, (if i = j then v j else 0) = v i := by simp
  have s2 : ∑ j : Fin 4, (if i = a ∧ j = b then (c : ℝ) * v j else 0) =
      if i = a then (c : ℝ) * v b else 0 := by
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]
  rw [s1, s2]

private lemma shear_sq_ineq {a b : Fin 4} (hab : a ≠ b) (c t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (v : Fin 4 → ℝ) :
    ∑ i : Fin 4, v i ^ 2 ≤
      (2 + 2 * c ^ 2) * ∑ i : Fin 4, (v i + if i = a then t * c * v b else 0) ^ 2 := by
  let w : Fin 4 → ℝ := fun i => v i + if i = a then t * c * v b else 0
  have hwb : w b = v b := by simp [w, hab.symm]
  have hwa : v a = w a - t * c * w b := by simp [w, hwb]
  have hwi : ∀ i, i ≠ a → v i = w i := fun i hi => by simp [w, hi]
  have hta : (t * c) ^ 2 ≤ c ^ 2 := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have htsq : t ^ 2 ≤ 1 := by nlinarith
    have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
    calc (t * c) ^ 2 = t ^ 2 * c ^ 2 := by ring
      _ ≤ 1 * c ^ 2 := mul_le_mul_of_nonneg_right htsq hc2
      _ = c ^ 2 := one_mul _
  have hwa_sq : v a ^ 2 ≤ 2 * w a ^ 2 + 2 * c ^ 2 * w b ^ 2 := by
    rw [hwa]
    have h1 : (w a - t * c * w b) ^ 2 ≤ 2 * w a ^ 2 + 2 * (t * c) ^ 2 * w b ^ 2 := by
      nlinarith [sq_nonneg (w a + t * c * w b)]
    have h2 : (t * c) ^ 2 * w b ^ 2 ≤ c ^ 2 * w b ^ 2 :=
      mul_le_mul_of_nonneg_right hta (sq_nonneg _)
    linarith
  have hwb_le : w b ^ 2 ≤ ∑ i : Fin 4, w i ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have hsum_eq : ∑ i : Fin 4, v i ^ 2 = v a ^ 2 + ∑ i ∈ Finset.univ.erase a, w i ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hwi i (Finset.ne_of_mem_erase hi)]
  have hw_eq : ∑ i : Fin 4, w i ^ 2 = w a ^ 2 + ∑ i ∈ Finset.univ.erase a, w i ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
  have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase a, w i ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
  have hwa_nn : 0 ≤ w a ^ 2 := sq_nonneg _
  rw [hsum_eq]
  nlinarith

private lemma segBound_shear {P : Poly} {N : ℕ} (hP : sqBound N (evalPoly P))
    {a b : Fin 4} (hab : a ≠ b) (c : ℚ) :
    SegBound P (matMulPoly (shearMat a b c) P) := by
  obtain ⟨M, _, hM⟩ := exists_nat_sq_ge ((N : ℝ) ^ 2 * (2 + 2 * (c : ℝ) ^ 2))
  refine ⟨M, fun t ht x y hx hy => ?_⟩
  let v : Fin 4 → ℝ := fun i => evalPoly P x i - evalPoly P y i
  have hdiff : ∀ i : Fin 4,
      ((1 - t) * evalPoly P x i + t * evalPoly (matMulPoly (shearMat a b c) P) x i) -
      ((1 - t) * evalPoly P y i + t * evalPoly (matMulPoly (shearMat a b c) P) y i) =
      v i + if i = a then t * (c : ℝ) * v b else 0 := by
    intro i
    rw [evalPoly_matMulPoly, evalPoly_matMulPoly, shearMat_mul_vec hab, shearMat_mul_vec hab]
    by_cases hia : i = a <;> simp [v, hia] <;> ring
  simp_rw [hdiff]
  have h1 := hP x y hx hy
  have h2 := shear_sq_ineq hab (c : ℝ) t ht v
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  have hwnn : 0 ≤ ∑ i : Fin 4, (v i + if i = a then t * (c : ℝ) * v b else 0) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc ∑ i : Fin 4, (x i - y i) ^ 2
      ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, v i ^ 2 := h1
    _ ≤ (N : ℝ) ^ 2 * ((2 + 2 * (c : ℝ) ^ 2) *
          ∑ i : Fin 4, (v i + if i = a then t * (c : ℝ) * v b else 0) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hN2
    _ = ((N : ℝ) ^ 2 * (2 + 2 * (c : ℝ) ^ 2)) *
          ∑ i : Fin 4, (v i + if i = a then t * (c : ℝ) * v b else 0) ^ 2 := by ring
    _ ≤ (M : ℝ) ^ 2 * ∑ i : Fin 4, (v i + if i = a then t * (c : ℝ) * v b else 0) ^ 2 :=
        mul_le_mul_of_nonneg_right hM hwnn

private lemma evalPoly_diagonal (d : Fin 4 → ℚ) (P : Poly) (x : Fin 4 → ℝ) (i : Fin 4) :
    evalPoly (matMulPoly (Matrix.diagonal d) P) x i = (d i : ℝ) * evalPoly P x i := by
  rw [evalPoly_matMulPoly]
  have hterm : ∀ j : Fin 4, ((Matrix.diagonal d i j : ℚ) : ℝ) * evalPoly P x j =
      if i = j then (d i : ℝ) * evalPoly P x j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp_rw [hterm]
  simp

private lemma segBound_posDiag {P : Poly} {N : ℕ} (hP : sqBound N (evalPoly P))
    (d : Fin 4 → ℚ) (hd : ∀ i, 0 < d i) :
    SegBound P (matMulPoly (Matrix.diagonal d) P) := by
  let m : ℝ := min 1 (min (min (d 0 : ℝ) (d 1 : ℝ)) (min (d 2 : ℝ) (d 3 : ℝ)))
  have hdR : ∀ i : Fin 4, (0 : ℝ) < (d i : ℝ) := fun i => by exact_mod_cast hd i
  have hm_pos : 0 < m := by
    simp only [m, lt_min_iff]
    exact ⟨by norm_num, ⟨⟨hdR 0, hdR 1⟩, ⟨hdR 2, hdR 3⟩⟩⟩
  have hm_le_one : m ≤ 1 := min_le_left _ _
  have hm_le_d : ∀ i : Fin 4, m ≤ (d i : ℝ) := by
    intro i
    fin_cases i
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨M, _, hM⟩ := exists_nat_sq_ge ((N : ℝ) ^ 2 / m ^ 2)
  refine ⟨M, fun t ht x y hx hy => ?_⟩
  let v : Fin 4 → ℝ := fun i => evalPoly P x i - evalPoly P y i
  have hdiff : ∀ i : Fin 4,
      ((1 - t) * evalPoly P x i + t * evalPoly (matMulPoly (Matrix.diagonal d) P) x i) -
      ((1 - t) * evalPoly P y i + t * evalPoly (matMulPoly (Matrix.diagonal d) P) y i) =
      ((1 - t) + t * (d i : ℝ)) * v i := by
    intro i
    rw [evalPoly_diagonal, evalPoly_diagonal]
    dsimp [v]; ring
  simp_rw [hdiff]
  have hsum : m ^ 2 * ∑ i : Fin 4, v i ^ 2 ≤
      ∑ i : Fin 4, (((1 - t) + t * (d i : ℝ)) * v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcoeff : m ≤ (1 - t) + t * (d i : ℝ) := by
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have hdi := hm_le_d i
      nlinarith
    have hsq : m ^ 2 ≤ ((1 - t) + t * (d i : ℝ)) ^ 2 := by nlinarith
    have hv2 : 0 ≤ v i ^ 2 := sq_nonneg _
    calc m ^ 2 * v i ^ 2 ≤ ((1 - t) + t * (d i : ℝ)) ^ 2 * v i ^ 2 :=
          mul_le_mul_of_nonneg_right hsq hv2
      _ = (((1 - t) + t * (d i : ℝ)) * v i) ^ 2 := by ring
  have hm2_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  have hbound : ∑ i : Fin 4, v i ^ 2 ≤
      (1 / m ^ 2) * ∑ i : Fin 4, (((1 - t) + t * (d i : ℝ)) * v i) ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm2_pos, mul_comm]
    exact hsum
  have h1 := hP x y hx hy
  have hN2 : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
  have hwnn : 0 ≤ ∑ i : Fin 4, (((1 - t) + t * (d i : ℝ)) * v i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc ∑ i : Fin 4, (x i - y i) ^ 2
      ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, v i ^ 2 := h1
    _ ≤ (N : ℝ) ^ 2 * ((1 / m ^ 2) * ∑ i : Fin 4, (((1 - t) + t * (d i : ℝ)) * v i) ^ 2) :=
        mul_le_mul_of_nonneg_left hbound hN2
    _ = ((N : ℝ) ^ 2 / m ^ 2) * ∑ i : Fin 4, (((1 - t) + t * (d i : ℝ)) * v i) ^ 2 := by ring
    _ ≤ (M : ℝ) ^ 2 * ∑ i : Fin 4, (((1 - t) + t * (d i : ℝ)) * v i) ^ 2 :=
        mul_le_mul_of_nonneg_right hM hwnn

private lemma isChain_signDiag (s : Fin 4 → ℚ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    {P : Poly} (hP : IsChain P) : IsChain (matMulPoly (Matrix.diagonal s) P) := by
  have hs2 : ∀ i : Fin 4, (s i : ℝ) ^ 2 = 1 := by
    intro i; rcases hs i with h | h <;> simp [h]
  rcases hP with ⟨m, C, hlast, hnorm, hsurj, hseg⟩
  let C' : Fin (m + 1) → Poly := fun k => matMulPoly (Matrix.diagonal s) (C k)
  refine ⟨m, C', ?_, ?_, ?_, ?_⟩
  · simp [C', hlast]
  · intro x hx
    have hsq : ∀ i : Fin 4, evalPoly (C' 0) x i ^ 2 = evalPoly (C 0) x i ^ 2 := by
      intro i
      rw [show C' 0 = matMulPoly (Matrix.diagonal s) (C 0) from rfl, evalPoly_diagonal,
        mul_pow, hs2 i, one_mul]
    simp_rw [hsq]
    exact hnorm x hx
  · intro y hy
    let y' : Fin 4 → ℝ := fun i => (s i : ℝ) * y i
    have hy' : ∑ i : Fin 4, y' i ^ 2 = 1 := by
      have : ∀ i : Fin 4, y' i ^ 2 = y i ^ 2 := fun i => by simp [y', mul_pow, hs2 i]
      simp_rw [this]; exact hy
    obtain ⟨x, hx, hCx⟩ := hsurj y' hy'
    refine ⟨x, hx, fun i => ?_⟩
    rw [show C' 0 = matMulPoly (Matrix.diagonal s) (C 0) from rfl, evalPoly_diagonal, hCx i]
    dsimp [y']
    rw [← mul_assoc, ← sq, hs2 i, one_mul]
  · intro k
    obtain ⟨N, hN⟩ := hseg k
    refine ⟨N, fun t ht x y hx hy => ?_⟩
    have hsq : ∀ i : Fin 4,
        (((1 - t) * evalPoly (C' k.castSucc) x i + t * evalPoly (C' k.succ) x i) -
         ((1 - t) * evalPoly (C' k.castSucc) y i + t * evalPoly (C' k.succ) y i)) ^ 2 =
        (((1 - t) * evalPoly (C k.castSucc) x i + t * evalPoly (C k.succ) x i) -
         ((1 - t) * evalPoly (C k.castSucc) y i + t * evalPoly (C k.succ) y i)) ^ 2 := by
      intro i
      simp only [C', evalPoly_diagonal]
      have hfac :
          ((1 - t) * ((s i : ℝ) * evalPoly (C k.castSucc) x i) +
              t * ((s i : ℝ) * evalPoly (C k.succ) x i)) -
          ((1 - t) * ((s i : ℝ) * evalPoly (C k.castSucc) y i) +
              t * ((s i : ℝ) * evalPoly (C k.succ) y i)) =
          (s i : ℝ) * (((1 - t) * evalPoly (C k.castSucc) x i + t * evalPoly (C k.succ) x i) -
            ((1 - t) * evalPoly (C k.castSucc) y i + t * evalPoly (C k.succ) y i)) := by ring
      rw [hfac, mul_pow, hs2 i, one_mul]
    simp_rw [hsq]
    exact hN t ht x y hx hy

/- ## Section 3: Elementary Gaussian Factorization of `GL₄(ℚ)` -/

private inductive Reachable : Matrix (Fin 4) (Fin 4) ℚ → Prop
  | signDiag (s : Fin 4 → ℚ) (hs : ∀ i, s i = 1 ∨ s i = -1) : Reachable (Matrix.diagonal s)
  | posDiag (d : Fin 4 → ℚ) (hd : ∀ i, 0 < d i) {M : Matrix (Fin 4) (Fin 4) ℚ}
      (hM : Reachable M) : Reachable (Matrix.diagonal d * M)
  | shear (a b : Fin 4) (hab : a ≠ b) (c : ℚ) {M : Matrix (Fin 4) (Fin 4) ℚ}
      (hM : Reachable M) : Reachable (shearMat a b c * M)

private lemma shearMat_mul_apply {a b : Fin 4} (hab : a ≠ b) (c : ℚ)
    (M : Matrix (Fin 4) (Fin 4) ℚ) (i j : Fin 4) :
    (shearMat a b c * M) i j = M i j + if i = a then c * M b j else 0 := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ k : Fin 4, shearMat a b c i k * M k j =
      (if i = k then M k j else 0) + (if i = a ∧ k = b then c * M k j else 0) := by
    intro k
    dsimp [shearMat]
    by_cases h1 : i = k <;> by_cases h2 : i = a ∧ k = b
    · exfalso; exact hab (h2.1.symm.trans (h1.trans h2.2))
    · simp only [if_pos h1, if_neg h2, add_zero, one_mul]
    · simp only [if_neg h1, if_pos h2, zero_add]
    · simp only [if_neg h1, if_neg h2, add_zero, zero_mul]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have s1 : ∑ k : Fin 4, (if i = k then M k j else 0) = M i j := by simp
  have s2 : ∑ k : Fin 4, (if i = a ∧ k = b then c * M k j else 0) =
      if i = a then c * M b j else 0 := by
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]
  rw [s1, s2]

private lemma shearMat_mul_neg {a b : Fin 4} (hab : a ≠ b) (c : ℚ) :
    shearMat a b (-c) * shearMat a b c = 1 := by
  ext i j
  rw [shearMat_mul_apply hab (-c)]
  dsimp [shearMat]
  by_cases hia : i = a
  · subst hia
    have hba : b ≠ i := hab.symm
    by_cases hij : i = j <;> by_cases hbj : j = b
    · exfalso; exact hab (hij.trans hbj)
    · have hbj' : b ≠ j := fun h => hbj h.symm
      simp [hij, hbj, hbj', Matrix.one_apply]
    · subst hbj
      simp [hab, hba]
    · have hbj' : b ≠ j := fun h => hbj h.symm
      simp [hij, hbj, hbj']
  · simp [hia, Matrix.one_apply]

private lemma shearMat_mul_eq_updateRow {a b : Fin 4} (hab : a ≠ b) (c : ℚ)
    (M : Matrix (Fin 4) (Fin 4) ℚ) :
    shearMat a b c * M = M.updateRow a (M a + c • M b) := by
  ext i j
  rw [shearMat_mul_apply hab c M i j]
  by_cases hia : i = a
  · subst hia; simp [Matrix.updateRow_self]
  · simp [hia]

private lemma det_shearMat_mul {a b : Fin 4} (hab : a ≠ b) (c : ℚ)
    (M : Matrix (Fin 4) (Fin 4) ℚ) :
    (shearMat a b c * M).det = M.det := by
  rw [shearMat_mul_eq_updateRow hab c M, Matrix.det_updateRow_add_smul_self M hab c]

private lemma reachable_of_shear_mul {a b : Fin 4} (hab : a ≠ b) (c : ℚ)
    {M : Matrix (Fin 4) (Fin 4) ℚ} (h : Reachable (shearMat a b c * M)) : Reachable M := by
  have h1 : Reachable (shearMat a b (-c) * (shearMat a b c * M)) := Reachable.shear a b hab (-c) h
  rwa [← Matrix.mul_assoc, shearMat_mul_neg hab c, Matrix.one_mul] at h1

private lemma det_eq_of_col0_zero {M : Matrix (Fin 4) (Fin 4) ℚ}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [h10, h20, h30]

private lemma det_eq_zero_of_col01_zero {M : Matrix (Fin 4) (Fin 4) ℚ}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h11 : M 1 1 = 0) (h21 : M 2 1 = 0) (h31 : M 3 1 = 0) : M.det = 0 := by
  rw [det_eq_of_col0_zero h10 h20 h30]
  have hsub : (M.submatrix Fin.succ Fin.succ).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 3)
    intro i
    fin_cases i <;> simp [h11, h21, h31]
  rw [hsub, mul_zero]

private lemma det_eq_zero_of_col012_zero {M : Matrix (Fin 4) (Fin 4) ℚ}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h21 : M 2 1 = 0) (h31 : M 3 1 = 0)
    (h22 : M 2 2 = 0) (h32 : M 3 2 = 0) : M.det = 0 := by
  rw [det_eq_of_col0_zero h10 h20 h30]
  have hsub : (M.submatrix Fin.succ Fin.succ).det = 0 := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_three]
    have h2 : (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 2)
      intro i
      fin_cases i <;> simp [h22, h32]
    simp [h21, h31, h2]
  rw [hsub, mul_zero]

private lemma det_upper_tri_fin4 {M : Matrix (Fin 4) (Fin 4) ℚ}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h21 : M 2 1 = 0) (h31 : M 3 1 = 0) (h32 : M 3 2 = 0) :
    M.det = M 0 0 * M 1 1 * M 2 2 * M 3 3 := by
  rw [det_eq_of_col0_zero h10 h20 h30]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_three]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) by decide,
    h21, h31, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, mul_zero, zero_mul, add_zero]
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) by decide, h32, mul_zero, sub_zero]
  ring

private lemma reachable_of_upper_tri {M : Matrix (Fin 4) (Fin 4) ℚ}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h21 : M 2 1 = 0) (h31 : M 3 1 = 0) (h32 : M 3 2 = 0)
    (hdet : M.det ≠ 0) : Reachable M := by
  have hdiag : M 0 0 * M 1 1 * M 2 2 * M 3 3 ≠ 0 := by
    rwa [← det_upper_tri_fin4 h10 h20 h30 h21 h31 h32]
  have hd0 : M 0 0 ≠ 0 := by intro h; apply hdiag; simp [h]
  have hd1 : M 1 1 ≠ 0 := by intro h; apply hdiag; simp [h]
  have hd2 : M 2 2 ≠ 0 := by intro h; apply hdiag; simp [h]
  have hd3 : M 3 3 ≠ 0 := by intro h; apply hdiag; simp [h]
  let M1 := shearMat 2 3 (-M 2 3 / M 3 3) * M
  let M2 := shearMat 1 3 (-M 1 3 / M 3 3) * M1
  let M3 := shearMat 0 3 (-M 0 3 / M 3 3) * M2
  let M4 := shearMat 1 2 (-M3 1 2 / M 2 2) * M3
  let M5 := shearMat 0 2 (-M3 0 2 / M 2 2) * M4
  let M6 := shearMat 0 1 (-M5 0 1 / M 1 1) * M5
  apply reachable_of_shear_mul (by decide : (2 : Fin 4) ≠ 3) (-M 2 3 / M 3 3)
  apply reachable_of_shear_mul (by decide : (1 : Fin 4) ≠ 3) (-M 1 3 / M 3 3)
  apply reachable_of_shear_mul (by decide : (0 : Fin 4) ≠ 3) (-M 0 3 / M 3 3)
  apply reachable_of_shear_mul (by decide : (1 : Fin 4) ≠ 2) (-M3 1 2 / M 2 2)
  apply reachable_of_shear_mul (by decide : (0 : Fin 4) ≠ 2) (-M3 0 2 / M 2 2)
  apply reachable_of_shear_mul (by decide : (0 : Fin 4) ≠ 1) (-M5 0 1 / M 1 1)
  have hM6 : M6 = Matrix.diagonal (fun i => M i i) := by
    ext i j
    have hM1 : ∀ a b, M1 a b = M a b + if a = 2 then (-M 2 3 / M 3 3) * M 3 b else 0 :=
      fun a b => shearMat_mul_apply (by decide) _ M a b
    have hM2 : ∀ a b, M2 a b = M1 a b + if a = 1 then (-M 1 3 / M 3 3) * M1 3 b else 0 :=
      fun a b => shearMat_mul_apply (by decide) _ M1 a b
    have hM3 : ∀ a b, M3 a b = M2 a b + if a = 0 then (-M 0 3 / M 3 3) * M2 3 b else 0 :=
      fun a b => shearMat_mul_apply (by decide) _ M2 a b
    have hM4 : ∀ a b, M4 a b = M3 a b + if a = 1 then (-M3 1 2 / M 2 2) * M3 2 b else 0 :=
      fun a b => shearMat_mul_apply (by decide) _ M3 a b
    have hM5 : ∀ a b, M5 a b = M4 a b + if a = 0 then (-M3 0 2 / M 2 2) * M4 2 b else 0 :=
      fun a b => shearMat_mul_apply (by decide) _ M4 a b
    have hM6e : ∀ a b, M6 a b = M5 a b + if a = 0 then (-M5 0 1 / M 1 1) * M5 1 b else 0 :=
      fun a b => shearMat_mul_apply (by decide) _ M5 a b
    fin_cases i <;> fin_cases j <;>
      simp [hM6e, hM5, hM4, hM3, hM2, hM1, h10, h20, h30, h21, h31, h32] <;>
      field_simp <;> ring
  show Reachable M6
  rw [hM6]
  let d : Fin 4 → ℚ := fun i => |M i i|
  let s : Fin 4 → ℚ := fun i => if 0 < M i i then 1 else -1
  have hfac : Matrix.diagonal (fun i => M i i) = Matrix.diagonal d * Matrix.diagonal s := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, d, s]
      by_cases hpos : 0 < M i i
      · simp [hpos, abs_of_pos hpos]
      · have hneg : M i i < 0 := by
          have hne : M i i ≠ 0 := by fin_cases i <;> assumption
          exact lt_of_le_of_ne (not_lt.mp hpos) hne
        simp [hpos, abs_of_neg hneg]
    · simp [hij]
  rw [hfac]
  refine Reachable.posDiag d (fun i => ?_) (Reachable.signDiag s (fun i => ?_))
  · have hne : M i i ≠ 0 := by fin_cases i <;> assumption
    exact abs_pos.mpr hne
  · dsimp [s]; split_ifs <;> simp

private lemma reachable_of_col01_zero {M : Matrix (Fin 4) (Fin 4) ℚ}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0)
    (h21 : M 2 1 = 0) (h31 : M 3 1 = 0) (hdet : M.det ≠ 0) : Reachable M := by
  have step_with_pivot : ∀ A : Matrix (Fin 4) (Fin 4) ℚ,
      A 1 0 = 0 → A 2 0 = 0 → A 3 0 = 0 → A 2 1 = 0 → A 3 1 = 0 →
      A 2 2 ≠ 0 → A.det ≠ 0 → Reachable A := by
    intro A a10 a20 a30 a21 a31 a22 adet
    apply reachable_of_shear_mul (by decide : (3 : Fin 4) ≠ 2) (-A 3 2 / A 2 2)
    apply reachable_of_upper_tri
    · simp [shearMat_mul_apply (by decide : (3 : Fin 4) ≠ 2), a10]
    · simp [shearMat_mul_apply (by decide : (3 : Fin 4) ≠ 2), a20]
    · simp [shearMat_mul_apply (by decide : (3 : Fin 4) ≠ 2), a30, a20]
    · simp [shearMat_mul_apply (by decide : (3 : Fin 4) ≠ 2), a21]
    · simp [shearMat_mul_apply (by decide : (3 : Fin 4) ≠ 2), a31, a21]
    · simp only [shearMat_mul_apply (by decide : (3 : Fin 4) ≠ 2), ↓reduceIte]
      field_simp; ring
    · rw [det_shearMat_mul (by decide : (3 : Fin 4) ≠ 2)]
      exact adet
  by_cases h22 : M 2 2 ≠ 0
  · exact step_with_pivot M h10 h20 h30 h21 h31 h22 hdet
  · push Not at h22
    have h32 : M 3 2 ≠ 0 := by
      intro h32
      exact hdet (det_eq_zero_of_col012_zero h10 h20 h30 h21 h31 h22 h32)
    apply reachable_of_shear_mul (by decide : (2 : Fin 4) ≠ 3) 1
    apply step_with_pivot
    · simp [shearMat_mul_apply (by decide : (2 : Fin 4) ≠ 3), h10]
    · simp [shearMat_mul_apply (by decide : (2 : Fin 4) ≠ 3), h20, h30]
    · simp [shearMat_mul_apply (by decide : (2 : Fin 4) ≠ 3), h30]
    · simp [shearMat_mul_apply (by decide : (2 : Fin 4) ≠ 3), h21, h31]
    · simp [shearMat_mul_apply (by decide : (2 : Fin 4) ≠ 3), h31]
    · simp [shearMat_mul_apply (by decide : (2 : Fin 4) ≠ 3), h22, h32]
    · rw [det_shearMat_mul (by decide : (2 : Fin 4) ≠ 3)]
      exact hdet

private lemma reachable_of_col0_zero {M : Matrix (Fin 4) (Fin 4) ℚ}
    (h10 : M 1 0 = 0) (h20 : M 2 0 = 0) (h30 : M 3 0 = 0) (hdet : M.det ≠ 0) : Reachable M := by
  have step_with_pivot : ∀ A : Matrix (Fin 4) (Fin 4) ℚ,
      A 1 0 = 0 → A 2 0 = 0 → A 3 0 = 0 → A 1 1 ≠ 0 → A.det ≠ 0 → Reachable A := by
    intro A a10 a20 a30 a11 adet
    let A1 := shearMat 2 1 (-A 2 1 / A 1 1) * A
    apply reachable_of_shear_mul (by decide : (2 : Fin 4) ≠ 1) (-A 2 1 / A 1 1)
    apply reachable_of_shear_mul (by decide : (3 : Fin 4) ≠ 1) (-A1 3 1 / A 1 1)
    have hA1 : ∀ i j, A1 i j = A i j + if i = 2 then (-A 2 1 / A 1 1) * A 1 j else 0 :=
      fun i j => shearMat_mul_apply (by decide : (2 : Fin 4) ≠ 1) _ A i j
    have hA2 : ∀ i j, (shearMat 3 1 (-A1 3 1 / A 1 1) * A1) i j =
        A1 i j + if i = 3 then (-A1 3 1 / A 1 1) * A1 1 j else 0 :=
      fun i j => shearMat_mul_apply (by decide : (3 : Fin 4) ≠ 1) _ A1 i j
    apply reachable_of_col01_zero
    · rw [hA2, hA1]; simp [a10]
    · rw [hA2, hA1]; simp [a20, a10]
    · rw [hA2, hA1 3 0, hA1 1 0]; simp [a30, a10]
    · rw [hA2, hA1]
      simp only [show (2 : Fin 4) ≠ 3 by decide, ↓reduceIte, add_zero]
      field_simp; ring
    · rw [hA2, hA1 1 1]
      simp only [show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte, add_zero]
      field_simp; ring
    · rw [det_shearMat_mul (by decide : (3 : Fin 4) ≠ 1),
        det_shearMat_mul (by decide : (2 : Fin 4) ≠ 1)]
      exact adet
  by_cases h11 : M 1 1 ≠ 0
  · exact step_with_pivot M h10 h20 h30 h11 hdet
  · push Not at h11
    by_cases h21 : M 2 1 ≠ 0
    · apply reachable_of_shear_mul (by decide : (1 : Fin 4) ≠ 2) 1
      apply step_with_pivot
      · simp [shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 2), h10, h20]
      · simp [shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 2), h20]
      · simp [shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 2), h30]
      · simp [shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 2), h11, h21]
      · rw [det_shearMat_mul (by decide : (1 : Fin 4) ≠ 2)]; exact hdet
    · push Not at h21
      have h31 : M 3 1 ≠ 0 := by
        intro h31
        exact hdet (det_eq_zero_of_col01_zero h10 h20 h30 h11 h21 h31)
      apply reachable_of_shear_mul (by decide : (1 : Fin 4) ≠ 3) 1
      apply step_with_pivot
      · simp [shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 3), h10, h30]
      · simp [shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 3), h20]
      · simp [shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 3), h30]
      · simp [shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 3), h11, h31]
      · rw [det_shearMat_mul (by decide : (1 : Fin 4) ≠ 3)]; exact hdet

private lemma reachable_of_det_ne_zero {M : Matrix (Fin 4) (Fin 4) ℚ} (hdet : M.det ≠ 0) :
    Reachable M := by
  have step_with_pivot : ∀ A : Matrix (Fin 4) (Fin 4) ℚ, A 0 0 ≠ 0 → A.det ≠ 0 → Reachable A := by
    intro A a00 adet
    let A1 := shearMat 1 0 (-A 1 0 / A 0 0) * A
    let A2 := shearMat 2 0 (-A1 2 0 / A 0 0) * A1
    apply reachable_of_shear_mul (by decide : (1 : Fin 4) ≠ 0) (-A 1 0 / A 0 0)
    apply reachable_of_shear_mul (by decide : (2 : Fin 4) ≠ 0) (-A1 2 0 / A 0 0)
    apply reachable_of_shear_mul (by decide : (3 : Fin 4) ≠ 0) (-A2 3 0 / A 0 0)
    have hA1 : ∀ i j, A1 i j = A i j + if i = 1 then (-A 1 0 / A 0 0) * A 0 j else 0 :=
      fun i j => shearMat_mul_apply (by decide : (1 : Fin 4) ≠ 0) _ A i j
    have hA2 : ∀ i j, A2 i j = A1 i j + if i = 2 then (-A1 2 0 / A 0 0) * A1 0 j else 0 :=
      fun i j => shearMat_mul_apply (by decide : (2 : Fin 4) ≠ 0) _ A1 i j
    have hA3 : ∀ i j, (shearMat 3 0 (-A2 3 0 / A 0 0) * A2) i j =
        A2 i j + if i = 3 then (-A2 3 0 / A 0 0) * A2 0 j else 0 :=
      fun i j => shearMat_mul_apply (by decide : (3 : Fin 4) ≠ 0) _ A2 i j
    apply reachable_of_col0_zero
    · rw [hA3, hA2, hA1]
      simp only [show (1 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 2 by decide, ↓reduceIte,
        add_zero]
      field_simp; ring
    · rw [hA3, hA2, hA1 0 0]
      simp only [show (2 : Fin 4) ≠ 3 by decide, show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte,
        add_zero]
      field_simp; ring
    · rw [hA3, hA2 0 0, hA1 0 0]
      simp only [show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 1 by decide, ↓reduceIte,
        add_zero]
      field_simp; ring
    · rw [det_shearMat_mul (by decide : (3 : Fin 4) ≠ 0),
        det_shearMat_mul (by decide : (2 : Fin 4) ≠ 0),
        det_shearMat_mul (by decide : (1 : Fin 4) ≠ 0)]
      exact adet
  by_cases h00 : M 0 0 ≠ 0
  · exact step_with_pivot M h00 hdet
  · push Not at h00
    by_cases h10 : M 1 0 ≠ 0
    · apply reachable_of_shear_mul (by decide : (0 : Fin 4) ≠ 1) 1
      apply step_with_pivot
      · simp [shearMat_mul_apply (by decide : (0 : Fin 4) ≠ 1), h00, h10]
      · rw [det_shearMat_mul (by decide : (0 : Fin 4) ≠ 1)]; exact hdet
    · push Not at h10
      by_cases h20 : M 2 0 ≠ 0
      · apply reachable_of_shear_mul (by decide : (0 : Fin 4) ≠ 2) 1
        apply step_with_pivot
        · simp [shearMat_mul_apply (by decide : (0 : Fin 4) ≠ 2), h00, h20]
        · rw [det_shearMat_mul (by decide : (0 : Fin 4) ≠ 2)]; exact hdet
      · push Not at h20
        have h30 : M 3 0 ≠ 0 := by
          intro h30
          apply hdet
          apply Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 4)
          intro i
          fin_cases i <;> assumption
        apply reachable_of_shear_mul (by decide : (0 : Fin 4) ≠ 3) 1
        apply step_with_pivot
        · simp [shearMat_mul_apply (by decide : (0 : Fin 4) ≠ 3), h00, h30]
        · rw [det_shearMat_mul (by decide : (0 : Fin 4) ≠ 3)]; exact hdet

private lemma sqBound_and_isChain_of_reachable {A : Matrix (Fin 4) (Fin 4) ℚ} (hA : Reachable A)
    {P : Poly} (hsq : ∃ N : ℕ, sqBound N (evalPoly P)) (hch : IsChain P) :
    (∃ N : ℕ, sqBound N (evalPoly (matMulPoly A P))) ∧ IsChain (matMulPoly A P) := by
  induction hA with
  | signDiag s hs =>
    refine ⟨?_, isChain_signDiag s hs hch⟩
    obtain ⟨N, hN⟩ := hsq
    refine ⟨N, fun x y hx hy => ?_⟩
    have hs2 : ∀ i : Fin 4, (s i : ℝ) ^ 2 = 1 := fun i => by rcases hs i with h | h <;> simp [h]
    have hsq_eq : ∀ i : Fin 4,
        (evalPoly (matMulPoly (Matrix.diagonal s) P) x i -
         evalPoly (matMulPoly (Matrix.diagonal s) P) y i) ^ 2 =
        (evalPoly P x i - evalPoly P y i) ^ 2 := by
      intro i
      rw [evalPoly_diagonal, evalPoly_diagonal]
      have : ((s i : ℝ) * evalPoly P x i - (s i : ℝ) * evalPoly P y i) ^ 2 =
          (s i : ℝ) ^ 2 * (evalPoly P x i - evalPoly P y i) ^ 2 := by ring
      rw [this, hs2 i, one_mul]
    simp_rw [hsq_eq]
    exact hN x y hx hy
  | posDiag d hd _ ih =>
    obtain ⟨⟨N, hN⟩, hchM⟩ := ih
    rw [matMulPoly_mul]
    have hseg := segBound_posDiag hN d hd
    refine ⟨?_, isChain_step hchM hseg⟩
    obtain ⟨N', hN'⟩ := hseg
    refine ⟨N', ?_⟩
    have h1 := hN' 1 ⟨by norm_num, le_rfl⟩
    simpa using h1
  | shear a b hab c _ ih =>
    obtain ⟨⟨N, hN⟩, hchM⟩ := ih
    rw [matMulPoly_mul]
    have hseg := segBound_shear hN hab c
    refine ⟨?_, isChain_step hchM hseg⟩
    obtain ⟨N', hN'⟩ := hseg
    refine ⟨N', ?_⟩
    have h1 := hN' 1 ⟨by norm_num, le_rfl⟩
    simpa using h1

private lemma isChain_matMulPoly_of_det_ne_zero {A : Matrix (Fin 4) (Fin 4) ℚ} (hdet : A.det ≠ 0)
    {P : Poly} (hsq : ∃ N : ℕ, sqBound N (evalPoly P)) (hch : IsChain P) :
    IsChain (matMulPoly A P) :=
  (sqBound_and_isChain_of_reachable (reachable_of_det_ne_zero hdet) hsq hch).2

/- ## Section 4: Linear Part, Perturbative Closure, and Normalization -/

private def linMat (P : Poly) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of (fun i j => MvPolynomial.coeff (Finsupp.single j 1) (P i))

private lemma linMat_matMulPoly (A : Matrix (Fin 4) (Fin 4) ℚ) (P : Poly) :
    linMat (matMulPoly A P) = A * linMat P := by
  ext i j
  simp [linMat, matMulPoly, Matrix.mul_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]

private lemma eq_matMulPoly_idPoly_of_deg_le_one {P : Poly}
    (h0 : ∀ i, MvPolynomial.constantCoeff (P i) = 0)
    (hdeg : ∀ i, (P i).totalDegree ≤ 1) :
    P = matMulPoly (linMat P) idPoly := by
  funext i
  ext m
  rw [matMulPoly, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ (P i).support
  · have hsum_le : m.sum (fun _ e => e) ≤ 1 :=
      le_trans (MvPolynomial.le_totalDegree hm) (hdeg i)
    by_cases hm0 : m = 0
    · subst hm0
      exfalso
      have hne : MvPolynomial.coeff 0 (P i) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
      exact hne (by simpa [MvPolynomial.constantCoeff_eq] using h0 i)
    · obtain ⟨j, hj⟩ : ∃ j : Fin 4, m j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm0 (Finsupp.ext hall)
      have hm_eq : m = Finsupp.single j 1 := by
        have hj1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hj
        have hle : m j ≤ m.sum (fun _ e => e) := by
          rw [Finsupp.sum]
          exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr hj)
        have hmj1 : m j = 1 := le_antisymm (le_trans hle hsum_le) hj1
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [hmj1]
        · simp only [Finsupp.single_eq_of_ne hkj]
          by_contra hk0
          have hk1 : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr hk0
          have hpair : m j + m k ≤ m.sum (fun _ e => e) := by
            rw [Finsupp.sum]
            have hsub : ({j, k} : Finset (Fin 4)) ⊆ m.support := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact Finsupp.mem_support_iff.mpr (by assumption)
            calc m j + m k = ∑ x ∈ ({j, k} : Finset (Fin 4)), m x := by
                    rw [Finset.sum_pair (Ne.symm hkj)]
              _ ≤ ∑ x ∈ m.support, m x :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          omega
      subst hm_eq
      have hterm : ∀ x : Fin 4,
          MvPolynomial.coeff (Finsupp.single j 1) (MvPolynomial.C (linMat P i x) * idPoly x) =
          if x = j then MvPolynomial.coeff (Finsupp.single j 1) (P i) else 0 := by
        intro x
        rw [MvPolynomial.coeff_C_mul, idPoly, MvPolynomial.coeff_X]
        by_cases hxj : x = j
        · subst hxj; simp [linMat]
        · have hne : Finsupp.single x 1 ≠ Finsupp.single j 1 := by
            intro h
            have hval := congrArg (fun f : Fin 4 →₀ ℕ => f x) h
            simp [Finsupp.single_eq_of_ne hxj] at hval
          simp [hxj, hne]
      simp_rw [hterm]
      simp
  · have hzero : MvPolynomial.coeff m (P i) = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MvPolynomial.coeff_C_mul, idPoly, MvPolynomial.coeff_X]
    split_ifs with hmj
    · subst hmj; simp [linMat, hzero]
    · simp

private lemma det_ne_zero_of_deg_le_one {P : Poly} {N : ℕ}
    (h0 : ∀ i, MvPolynomial.constantCoeff (P i) = 0)
    (hdeg : ∀ i, (P i).totalDegree ≤ 1)
    (hsq : sqBound N (evalPoly P)) : (linMat P).det ≠ 0 := by
  intro hdet
  have hP := eq_matMulPoly_idPoly_of_deg_le_one h0 hdeg
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let vR : Fin 4 → ℝ := fun i => (v i : ℝ)
  have hvR_sq_pos : 0 < ∑ i : Fin 4, vR i ^ 2 := by
    have ⟨k, hk⟩ : ∃ k : Fin 4, v k ≠ 0 := Function.ne_iff.mp hv_ne
    have hkR : (v k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hk_pos : 0 < vR k ^ 2 := sq_pos_of_ne_zero hkR
    exact lt_of_lt_of_le hk_pos
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  let r : ℝ := Real.sqrt (∑ i : Fin 4, vR i ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hvR_sq_pos
  let x : Fin 4 → ℝ := fun i => vR i / r
  let y : Fin 4 → ℝ := fun i => -(vR i / r)
  have hx : ∑ i : Fin 4, x i ^ 2 = 1 := by
    have hr2 : r ^ 2 = ∑ i : Fin 4, vR i ^ 2 := Real.sq_sqrt hvR_sq_pos.le
    calc ∑ i : Fin 4, (vR i / r) ^ 2
        = (∑ i : Fin 4, vR i ^ 2) / r ^ 2 := by
          simp_rw [div_pow]; rw [← Finset.sum_div]
      _ = r ^ 2 / r ^ 2 := by rw [hr2]
      _ = 1 := div_self (sq_pos_of_pos hr_pos).ne'
  have hy : ∑ i : Fin 4, y i ^ 2 = 1 := by
    have : ∀ i, y i ^ 2 = x i ^ 2 := fun i => by simp [x, y]
    simp_rw [this]; exact hx
  have hmulR : ∀ i : Fin 4, ∑ j : Fin 4, (linMat P i j : ℝ) * vR j = 0 := by
    intro i
    have hq : ((∑ j : Fin 4, linMat P i j * v j : ℚ) : ℝ) = 0 := by
      have hi : ∑ j : Fin 4, linMat P i j * v j = 0 := congrFun hv_mul i
      rw [hi]; simp
    simpa [vR] using hq
  have hPx : ∀ i : Fin 4, evalPoly P x i = 0 := by
    intro i
    rw [hP, evalPoly_matMulPoly]
    have : ∑ j : Fin 4, (linMat P i j : ℝ) * evalPoly idPoly x j =
        (∑ j : Fin 4, (linMat P i j : ℝ) * vR j) / r := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalPoly_idPoly]; dsimp [x]; ring
    rw [this, hmulR i, zero_div]
  have hPy : ∀ i : Fin 4, evalPoly P y i = 0 := by
    intro i
    rw [hP, evalPoly_matMulPoly]
    have : ∑ j : Fin 4, (linMat P i j : ℝ) * evalPoly idPoly y j =
        -((∑ j : Fin 4, (linMat P i j : ℝ) * vR j) / r) := by
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [evalPoly_idPoly]; dsimp [y]; ring
    rw [this, hmulR i, zero_div, neg_zero]
  have hineq := hsq x y hx hy
  simp only [hPx, hPy, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero] at hineq
  have hlhs : ∑ i : Fin 4, (x i - y i) ^ 2 = 4 := by
    have : ∀ i : Fin 4, (x i - y i) ^ 2 = 4 * x i ^ 2 := fun i => by dsimp [x, y]; ring
    simp_rw [this, ← Finset.mul_sum, hx, mul_one]
  linarith

private lemma segBound_of_half_contraction {P : Poly}
    (hcontr : ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      4 * ∑ i : Fin 4, ((evalPoly P x i - x i) - (evalPoly P y i - y i)) ^ 2 ≤
        ∑ i : Fin 4, (x i - y i) ^ 2) :
    SegBound idPoly P := by
  refine ⟨2, fun t ht x y hx hy => ?_⟩
  let u : Fin 4 → ℝ := fun i => x i - y i
  let w : Fin 4 → ℝ := fun i => (evalPoly P x i - x i) - (evalPoly P y i - y i)
  have hdiff : ∀ i : Fin 4,
      ((1 - t) * evalPoly idPoly x i + t * evalPoly P x i) -
      ((1 - t) * evalPoly idPoly y i + t * evalPoly P y i) =
      u i + t * w i := by
    intro i
    rw [evalPoly_idPoly, evalPoly_idPoly]
    dsimp [u, w]; ring
  simp_rw [hdiff]
  have ht2 : t ^ 2 ≤ 1 := by
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    nlinarith
  have hpoint : ∀ i : Fin 4,
      (u i) ^ 2 ≤ 2 * (u i + t * w i) ^ 2 + 2 * t ^ 2 * w i ^ 2 := by
    intro i
    nlinarith [sq_nonneg (u i + 2 * t * w i)]
  have hsum : ∑ i : Fin 4, u i ^ 2 ≤
      2 * ∑ i : Fin 4, (u i + t * w i) ^ 2 + 2 * t ^ 2 * ∑ i : Fin 4, w i ^ 2 := by
    calc ∑ i : Fin 4, u i ^ 2
        ≤ ∑ i : Fin 4, (2 * (u i + t * w i) ^ 2 + 2 * t ^ 2 * w i ^ 2) :=
          Finset.sum_le_sum fun i _ => hpoint i
      _ = 2 * ∑ i : Fin 4, (u i + t * w i) ^ 2 + 2 * t ^ 2 * ∑ i : Fin 4, w i ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hw_le : 4 * ∑ i : Fin 4, w i ^ 2 ≤ ∑ i : Fin 4, u i ^ 2 := hcontr x y hx hy
  have hw_nn : 0 ≤ ∑ i : Fin 4, w i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have ht2w : 2 * t ^ 2 * ∑ i : Fin 4, w i ^ 2 ≤ 2 * ∑ i : Fin 4, w i ^ 2 := by nlinarith
  have hfinal : ∑ i : Fin 4, u i ^ 2 ≤ ((2 : ℕ) : ℝ) ^ 2 * ∑ i : Fin 4, (u i + t * w i) ^ 2 := by
    norm_num
    linarith
  exact hfinal

private lemma sqBound_matMulPoly_of_det_ne_zero {A : Matrix (Fin 4) (Fin 4) ℚ} (hdet : A.det ≠ 0)
    {P : Poly} {N : ℕ} (hP : sqBound N (evalPoly P)) :
    ∃ M : ℕ, 1 ≤ M ∧ sqBound M (evalPoly (matMulPoly A P)) := by
  let B : Matrix (Fin 4) (Fin 4) ℚ := A⁻¹
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
  let c : ℝ := 4 * ∑ i : Fin 4, ∑ j : Fin 4, (B i j : ℝ) ^ 2
  apply sqBound_of_scale hP (c := c)
  intro x y _ _
  let v : Fin 4 → ℝ := fun i => evalPoly P x i - evalPoly P y i
  let w : Fin 4 → ℝ := fun i =>
    evalPoly (matMulPoly A P) x i - evalPoly (matMulPoly A P) y i
  have hBv : ∀ i : Fin 4, v i = ∑ j : Fin 4, (B i j : ℝ) * w j := by
    intro i
    have hlin : ∀ z : Fin 4 → ℝ,
        ∑ j : Fin 4, (B i j : ℝ) * evalPoly (matMulPoly A P) z j = evalPoly P z i := by
      intro z
      calc ∑ j : Fin 4, (B i j : ℝ) * evalPoly (matMulPoly A P) z j
          = evalPoly (matMulPoly B (matMulPoly A P)) z i := (evalPoly_matMulPoly B _ z i).symm
        _ = evalPoly (matMulPoly (B * A) P) z i := by rw [matMulPoly_mul]
        _ = evalPoly P z i := by rw [hBA, matMulPoly_one]
    dsimp [v, w]
    rw [← hlin x, ← hlin y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcs : ∀ i : Fin 4, v i ^ 2 ≤
      (4 * ∑ j : Fin 4, (B i j : ℝ) ^ 2) * ∑ j : Fin 4, w j ^ 2 := by
    intro i
    rw [hBv i]
    have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4)))
      (f := fun j => (B i j : ℝ) * w j)
    have hcard : ((Finset.univ : Finset (Fin 4)).card : ℝ) = 4 := by norm_num
    rw [hcard] at hsq
    have hterm : ∑ j : Fin 4, ((B i j : ℝ) * w j) ^ 2 ≤
        (∑ j : Fin 4, (B i j : ℝ) ^ 2) * ∑ j : Fin 4, w j ^ 2 := by
      calc ∑ j : Fin 4, ((B i j : ℝ) * w j) ^ 2
          = ∑ j : Fin 4, (B i j : ℝ) ^ 2 * w j ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => mul_pow _ _ 2
        _ ≤ ∑ j : Fin 4, (B i j : ℝ) ^ 2 * ∑ k : Fin 4, w k ^ 2 :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
                (sq_nonneg _)
        _ = (∑ j : Fin 4, (B i j : ℝ) ^ 2) * ∑ k : Fin 4, w k ^ 2 := (Finset.sum_mul ..).symm
    nlinarith
  calc ∑ i : Fin 4, v i ^ 2
      ≤ ∑ i : Fin 4, (4 * ∑ j : Fin 4, (B i j : ℝ) ^ 2) * ∑ j : Fin 4, w j ^ 2 :=
        Finset.sum_le_sum fun i _ => hcs i
    _ = c * ∑ j : Fin 4, w j ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

end

/-- Normalized unit-tangent rational polynomial embeddings on `S³` (`P(0) = 0`, `DP(0) = I₄`,
degree at least `2`, and nonlinear remainder not `1/2`-Lipschitz on `S³`). -/
def H1 : Prop :=
  let Poly := Fin 4 → MvPolynomial (Fin 4) ℚ
  let sqBound := fun (N : ℕ) (f : (Fin 4 → ℝ) → Fin 4 → ℝ) =>
    ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      ∑ i : Fin 4, (x i - y i) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, (f x i - f y i) ^ 2
  ∀ P : Poly,
    (∃ N : ℕ, 1 ≤ N ∧ sqBound N (fun x i => MvPolynomial.aeval x (P i))) →
    (∀ i : Fin 4, MvPolynomial.constantCoeff (P i) = 0) →
    (∀ i j : Fin 4, MvPolynomial.coeff (Finsupp.single j 1) (P i) = if i = j then 1 else 0) →
    (∃ i : Fin 4, 2 ≤ (P i).totalDegree) →
    (¬ ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      4 * ∑ i : Fin 4, ((MvPolynomial.aeval x (P i) - x i) - (MvPolynomial.aeval y (P i) - y i)) ^ 2 ≤
        ∑ i : Fin 4, (x i - y i) ^ 2) →
    ∃ (m : ℕ) (C : Fin (m + 1) → Poly),
      C (Fin.last m) = P ∧
      (∀ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 →
        ∑ i : Fin 4, (MvPolynomial.aeval x (C 0 i)) ^ 2 = 1) ∧
      (∀ y : Fin 4 → ℝ, ∑ i : Fin 4, y i ^ 2 = 1 →
        ∃ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 ∧
          ∀ i : Fin 4, MvPolynomial.aeval x (C 0 i) = y i) ∧
      ∀ k : Fin m, ∃ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
        sqBound N (fun x i =>
          (1 - t) * MvPolynomial.aeval x (C k.castSucc i) +
          t * MvPolynomial.aeval x (C k.succ i))

/-- Origin-fixing rational polynomial embeddings on `S³` with singular linear part at the origin
(`P(0) = 0`, `det DP(0) = 0`, and degree at least `2`). -/
def H2 : Prop :=
  let Poly := Fin 4 → MvPolynomial (Fin 4) ℚ
  let sqBound := fun (N : ℕ) (f : (Fin 4 → ℝ) → Fin 4 → ℝ) =>
    ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
      ∑ i : Fin 4, (x i - y i) ^ 2 ≤ (N : ℝ) ^ 2 * ∑ i : Fin 4, (f x i - f y i) ^ 2
  ∀ P : Poly,
    (∃ N : ℕ, 1 ≤ N ∧ sqBound N (fun x i => MvPolynomial.aeval x (P i))) →
    (∀ i : Fin 4, MvPolynomial.constantCoeff (P i) = 0) →
    (Matrix.of (fun i j : Fin 4 => MvPolynomial.coeff (Finsupp.single j 1) (P i))).det = 0 →
    (∃ i : Fin 4, 2 ≤ (P i).totalDegree) →
    ∃ (m : ℕ) (C : Fin (m + 1) → Poly),
      C (Fin.last m) = P ∧
      (∀ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 →
        ∑ i : Fin 4, (MvPolynomial.aeval x (C 0 i)) ^ 2 = 1) ∧
      (∀ y : Fin 4 → ℝ, ∑ i : Fin 4, y i ^ 2 = 1 →
        ∃ x : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 ∧
          ∀ i : Fin 4, MvPolynomial.aeval x (C 0 i) = y i) ∧
      ∀ k : Fin m, ∃ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
        sqBound N (fun x i =>
          (1 - t) * MvPolynomial.aeval x (C k.castSucc i) +
          t * MvPolynomial.aeval x (C k.succ i))

theorem main : H1 → H2 → OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1.H2 := by
  intro hunit hsing P hP
  obtain ⟨N, hN1, hN⟩ := hP
  let Q : Poly := zeroConst P
  have hQ0 : ∀ i, MvPolynomial.constantCoeff (Q i) = 0 := constantCoeff_zeroConst P
  have hQsq : sqBound N (evalPoly Q) := sqBound_zeroConst hN
  suffices hQch : IsChain Q from isChain_step hQch (segBound_zeroConst hN)
  by_cases hdet : (linMat Q).det = 0
  · have hdeg2 : ∃ i : Fin 4, 2 ≤ (Q i).totalDegree := by
      by_contra h
      push Not at h
      exact det_ne_zero_of_deg_le_one hQ0 (fun i => Nat.lt_succ_iff.mp (h i)) hQsq hdet
    exact hsing Q ⟨N, hN1, hQsq⟩ hQ0 hdet hdeg2
  · let A : Matrix (Fin 4) (Fin 4) ℚ := linMat Q
    let P' : Poly := matMulPoly A⁻¹ Q
    have hAinv_det : A⁻¹.det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero hdet
    have hAP' : matMulPoly A P' = Q := by
      dsimp [P']
      rw [← matMulPoly_mul, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet),
        matMulPoly_one]
    have hP'sq : ∃ M : ℕ, 1 ≤ M ∧ sqBound M (evalPoly P') :=
      sqBound_matMulPoly_of_det_ne_zero hAinv_det hQsq
    suffices hP'ch : IsChain P' by
      rw [← hAP']
      exact isChain_matMulPoly_of_det_ne_zero hdet ⟨hP'sq.choose, hP'sq.choose_spec.2⟩ hP'ch
    have hP'0 : ∀ i, MvPolynomial.constantCoeff (P' i) = 0 :=
      constantCoeff_matMulPoly A⁻¹ Q hQ0
    have hP'lin : ∀ i j : Fin 4,
        MvPolynomial.coeff (Finsupp.single j 1) (P' i) = if i = j then 1 else 0 := by
      intro i j
      have hlm : linMat P' = 1 := by
        dsimp [P']
        rw [linMat_matMulPoly]
        exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
      have hij := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℚ => M i j) hlm
      simpa [linMat, Matrix.one_apply] using hij
    by_cases hdeg2 : ∃ i : Fin 4, 2 ≤ (P' i).totalDegree
    · by_cases hcontr :
        ∀ x y : Fin 4 → ℝ, ∑ i : Fin 4, x i ^ 2 = 1 → ∑ i : Fin 4, y i ^ 2 = 1 →
          4 * ∑ i : Fin 4, ((evalPoly P' x i - x i) - (evalPoly P' y i - y i)) ^ 2 ≤
            ∑ i : Fin 4, (x i - y i) ^ 2
      · exact isChain_step isChain_idPoly (segBound_of_half_contraction hcontr)
      · exact hunit P' hP'sq hP'0 hP'lin hdeg2 hcontr
    · push Not at hdeg2
      have hP'eq : P' = idPoly := by
        have h1 := eq_matMulPoly_idPoly_of_deg_le_one hP'0 (fun i => Nat.lt_succ_iff.mp (hdeg2 i))
        have hlm : linMat P' = 1 := by
          ext i j
          simpa [linMat, Matrix.one_apply] using hP'lin i j
        rw [h1, hlm, matMulPoly_one]
      rw [hP'eq]
      exact isChain_idPoly


end OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1_H2_R1

import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6_H2_R2
import Mathlib.Algebra.MvPolynomial.Funext

/-! Pull back a plane polynomial by clearing the denominator of a projective chart. -/

open EuclideanGeometry MvPolynomial

private lemma affine_form (L : ℝ × ℝ² →ₗ[ℝ] ℝ) :
    ∃ A : MvPolynomial (Fin 2) ℝ, A.totalDegree ≤ 1 ∧
      ∀ p : ℝ², eval (fun i => p i) A = L (1,p) := by
  let u : ℝ² := WithLp.toLp 2 ![1,0]
  let v : ℝ² := WithLp.toLp 2 ![0,1]
  refine ⟨C (L (1,0)) + C (L (0,u)) * X 0 + C (L (0,v)) * X 1, ?_, ?_⟩
  · apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_add _ _).trans
      exact max_le (by simp) ((totalDegree_mul _ _).trans (by simp))
    · exact (totalDegree_mul _ _).trans (by simp)
  · intro p
    have h : ((1,p) : ℝ × ℝ²) = (1,0) + p 0 • (0,u) + p 1 • (0,v) := by
      apply Prod.ext
      · simp
      · ext i
        fin_cases i <;> simp [u,v,PiLp.add_apply,PiLp.smul_apply]
    rw [h]
    simp only [map_add, map_mul, eval_C, eval_X, map_smul, smul_eq_mul, mul_comm]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R2.H3 := by
  classical
  intro φ e G nz deg
  let fstL := LinearMap.fst ℝ ℝ ℝ²
  obtain ⟨D,dD,hD⟩ := affine_form (fstL.comp φ.toLinearMap)
  let coord (i : Fin 2) : ℝ × ℝ² →ₗ[ℝ] ℝ :=
    (PiLp.projₗ 2 _ i).comp ((LinearMap.snd ℝ ℝ ℝ²).comp φ.toLinearMap)
  obtain ⟨A,dA,hA⟩ := affine_form (coord 0)
  obtain ⟨B,dB,hB⟩ := affine_form (coord 1)
  let F := ∑ m ∈ G.support, C (G.coeff m) * A ^ m 0 * B ^ m 1 * D ^ (e - (m 0 + m 1))
  have bound (m) (hm : m ∈ G.support) : m 0 + m 1 ≤ e := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using (le_totalDegree hm).trans deg
  have degree (P : MvPolynomial (Fin 2) ℝ) (h : P.totalDegree ≤ 1) (n : ℕ) :
      (P ^ n).totalDegree ≤ n := (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left n h)
  have dF : F.totalDegree ≤ e := by
    apply totalDegree_finsetSum_le
    intro m hm
    have h := bound m hm
    grw [totalDegree_mul, totalDegree_mul, totalDegree_mul, totalDegree_C,
      degree A dA, degree B dB, degree D dD]
    omega
  have identity (p : ℝ²) (hp : (φ (1,p)).1 ≠ 0) :
      eval (fun i => p i) F = (φ (1,p)).1 ^ e *
        eval (fun i => (φ (1,p)).1⁻¹ * (φ (1,p)).2 i) G := by
    conv_rhs => arg 2; rw [G.as_sum]
    simp only [F, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [map_mul, map_pow, eval_C, hA, hB, hD, eval_monomial]
    rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    change _ * (φ (1,p)).2 0 ^ _ * (φ (1,p)).2 1 ^ _ * (φ (1,p)).1 ^ _ = _
    have he : e = (e - (m 0 + m 1)) + (m 0 + m 1) := by have := bound m hm; omega
    conv_rhs => arg 1; rw [he, pow_add, pow_add]
    simp only [mul_pow, inv_pow]
    field_simp
  obtain ⟨E,_,hE⟩ := affine_form (fstL.comp φ.symm.toLinearMap)
  have hEn : E ≠ 0 := by
    intro h
    have hz (q : ℝ²) : (φ.symm (1,q)).1 = 0 := by simpa [h,fstL] using (hE q).symm
    let y := φ (1,0)
    have hy : y = (1,y.2) + (y.1 - 1) • ((1,0) : ℝ × ℝ²) := by
      apply Prod.ext <;> simp
    have hh : (φ.symm y).1 = 0 := by
      rw [hy, map_add, map_smul]
      simp [hz]
    simp [y] at hh
  obtain ⟨x,hx⟩ : ∃ x : Fin 2 → ℝ, eval x (E * G) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hEn nz) (MvPolynomial.funext (by simpa using h))
  let q : ℝ² := WithLp.toLp 2 x
  let z := φ.symm (1,q)
  have hz : z.1 ≠ 0 := by
    intro hh
    have h : eval x E = z.1 := hE q
    simp [map_mul,h,hh] at hx
  let p := z.1⁻¹ • z.2
  have hpair : ((1,p) : ℝ × ℝ²) = z.1⁻¹ • z := by
    apply Prod.ext
    · simp [hz]
    · rfl
  have hp : φ (1,p) = z.1⁻¹ • ((1,q) : ℝ × ℝ²) := by rw [hpair,map_smul]; simp [z]
  refine ⟨F, ?_, dF, ?_⟩
  · intro hf
    have hi := identity p (by simp [hp,hz])
    simp [hf,hp,PiLp.smul_apply, mul_inv_cancel_left₀ hz] at hi
    have hg : eval x G ≠ 0 := fun hh => hx (by simp [hh])
    apply hg
    simpa [q, hz, mul_inv_cancel₀, ← mul_assoc] using hi
  · intro p hp hg
    rw [identity p hp]
    change eval (fun i => (φ (1,p)).1⁻¹ * (φ (1,p)).2 i) G = 0 at hg
    rw [hg,mul_zero]

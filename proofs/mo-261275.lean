import OMAStatements.S_mo_261275
import Mathlib
open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix
open scoped RealInnerProductSpace
open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_261275

private lemma map_mat {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun x => WithLp.toLp 2 (A *ᵥ x.ofLp)) = multivariateGaussian 0 (A * Aᵀ) := by
  let F := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
  let L := F A
  change Measure.map L _ = _
  apply Measure.ext_of_charFun
  funext t
  have h : charFun ((stdGaussian _).map L) t = charFun (stdGaussian _) (L.adjoint t) := by
    simp only [charFun, ContinuousLinearMap.adjoint_inner_right]
    apply integral_map L.measurable.aemeasurable
    fun_prop
  have hpos : (A * Aᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose A
  rw [h, charFun_stdGaussian, charFun_multivariateGaussian hpos]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have ha : L.adjoint = F Aᵀ := by
    change star (F A) = F Aᵀ
    rw [← map_star]
    rfl
  have hn : ‖L.adjoint t‖ ^ 2 = t.ofLp ⬝ᵥ ((A * Aᵀ) *ᵥ t.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right]
    rw [ha, EuclideanSpace.inner_eq_star_dotProduct]
    simp [L, F, Matrix.mulVec_mulVec]
  rw [← hn, Complex.ofReal_pow]
  ring_nf

private lemma bridge_val (n : ℕ) (μ σ : ℝ) (x : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    bridge n (fun i => μ + σ * x i) k = (bridgeMatrix n σ *ᵥ x) k := by
  let c : ℝ := ((k.val : ℝ)+1)/(n+1 : ℕ)
  have hμ : (∑ i : Fin (n+1), if i ≤ k then μ else 0) = ((k.val : ℝ)+1)*μ := by
    rw [← Finset.sum_filter]
    rw [show Finset.univ.filter (fun i => i ≤ k) = Finset.Iic k by ext; simp]
    simp
  unfold bridge
  change _ - c * _ = ∑ i, (σ * ((if i ≤ k then 1 else 0) - c)) * x i
  simp_rw [show ∀ i : Fin (n+1), (if i ≤ k then μ + σ*x i else 0) = (if i ≤ k then μ else 0) + (if i ≤ k then σ*x i else 0) by intro i; split <;> simp_all]
  rw [Finset.sum_add_distrib, hμ, Finset.sum_add_distrib]
  have hc : c*(n+1) = (k.val:ℝ)+1 := by dsimp [c]; push_cast; field_simp
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_add, ← mul_assoc, hc, Finset.mul_sum]
  rw [show ∀ b d : ℝ, ((k.val:ℝ)+1)*μ+b-(((k.val:ℝ)+1)*μ+d) = b-d by intros; ring, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  split <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_261275.main := by
  intro n μ σ a
  dsimp only
  simp_rw [bridge_val]
  let A := bridgeMatrix n σ
  have prob (B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (b : ℝ) :
      (Measure.pi fun _ : Fin (n+1) => gaussianReal 0 1) {x | ∀ k, (B *ᵥ x) k ≤ b} =
        (multivariateGaussian 0 (B * Bᵀ)) {z | ∀ k, z.ofLp k ≤ b} := by
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin (n+1)) => WithLp.toLp 2 (B *ᵥ x.ofLp)) := B.toEuclideanLin.toContinuousLinearMap.measurable
    have hs : MeasurableSet {z : EuclideanSpace ℝ (Fin (n+1)) | ∀ k, z.ofLp k ≤ b} := by
      rw [Set.setOf_forall]
      apply MeasurableSet.iInter
      intro k
      exact measurableSet_le (by fun_prop) measurable_const
    rw [← map_mat, ← map_pi_eq_stdGaussian, Measure.map_map hm (by fun_prop), Measure.map_apply (by fun_prop) hs]
    rfl
  refine ⟨prob A a, ?_⟩
  simpa [A, Matrix.neg_mulVec] using prob (-A) (-a)

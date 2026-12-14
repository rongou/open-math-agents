import OMAStatements.S_mo_169041

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped Topology Matrix ENNReal
namespace OMA.S_mo_169041

section
theorem line_regular {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ) :
    ∀ᵐ t : ℝ, (Matrix.scalar _ t + B).det ≠ 0 := by
  have h := Polynomial.finite_setOfPred_isRoot ((-B).charpoly_monic.ne_zero)
  have he : ∀ᵐ t : ℝ, ¬ (-B).charpoly.IsRoot t := by
    rw [ae_iff];simpa using h.measure_zero volume
  filter_upwards [he] with t ht
  simpa [Polynomial.IsRoot,Matrix.eval_charpoly] using ht

theorem regular_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {I : Type*} [Fintype I] [DecidableEq I] (L : E → Matrix I I ℝ) (hc : Continuous L) (d : E)
    (shift : ∀ x t, L (x+t • d) = Matrix.scalar _ t + L x) :
    ∀ᵐ x ∂μ, (L x).det ≠ 0 := by
  have both : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, (L (x+t • d)).det ≠ 0 :=
    Eventually.of_forall (fun x => by simpa only [shift] using line_regular (L x))
  have hm : MeasurableSet {z : E × ℝ | (L (z.1+z.2 • d)).det ≠ 0} := by
    apply MeasurableSet.compl
    apply isClosed_singleton.measurableSet.preimage
    exact (Continuous.matrix_det (hc.comp (continuous_fst.add (continuous_snd.smul continuous_const)))).measurable
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm hm).mp both).exists
  have back := (measurePreserving_add_right μ (-(t • d))).quasiMeasurePreserving.tendsto_ae.eventually ht
  simpa only [Function.comp_apply, neg_add_cancel_right] using back

theorem reg_block (k : ℕ) : ∀ᵐ B : Rows k k, (Matrix.of B).det ≠ 0 := by
  apply regular_ae volume (fun B : Rows k k => Matrix.of B) (by fun_prop) ((1 : Sq k) : Rows k k)
  intro B t
  change Matrix.of B + t • (1 : Sq k) = Matrix.scalar _ t + Matrix.of B
  rw [add_comm]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [Matrix.scalar_apply,h]
end

section
theorem generic_symmetric {I : Type*} [Fintype I] [DecidableEq I] :
    ∀ᵐ y : Sym2 I → ℝ, (symMatrix y).det ≠ 0 := by
  classical
  let d (s : Sym2 I) : ℝ := if s.IsDiag then 1 else 0
  have hc : Continuous (@symMatrix I) := by
    apply continuous_matrix
    intro i j
    exact continuous_apply (Sym2.mk i j)
  apply regular_ae volume symMatrix hc d
  intro y t
  ext i j
  change y _ + t * d _ = Matrix.scalar I t i j + y _
  by_cases h : i = j <;> simp [d,Matrix.scalar_apply,h,Sym2.mk_isDiag_iff,add_comm]

theorem gram_singular {k p : ℕ} (hp : 0 < p) (x : Input k p) : (Matrix.of (gram x)).det = 0 := by
  let X := Matrix.fromRows (Matrix.of x.1) (Matrix.of x.2)
  by_contra hn
  have rank := (Matrix.of (gram x)).rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  have small := (Matrix.rank_mul_le_left X X.transpose).trans X.rank_le_card_width
  change (Matrix.of (gram x)).rank ≤ _ at small
  rw [rank] at small
  simp [Ix] at small
  omega

theorem gram_cont {k p : ℕ} : Continuous (@gram k p) := by
  have hc : Continuous (fun x : Input k p => Matrix.fromRows (Matrix.of x.1) (Matrix.of x.2)) := by
    apply continuous_matrix
    intro i j
    cases i with
    | inl i => exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    | inr i => exact (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
  exact hc.matrix_mul hc.matrix_transpose

theorem block_eq {k p : ℕ} (B : Sq k) (Z : Matrix (Fin p) (Fin k) ℝ) (hb : B.det ≠ 0) :
    gram (B,Z) = completeGram (B*B.transpose) (Z*B.transpose) := by
  have hB := isUnit_iff_ne_zero.mpr hb
  have hBt := B.isUnit_det_transpose hB
  unfold gram completeGram
  change Matrix.fromRows B Z * (Matrix.fromRows B Z).transpose =
    Matrix.fromBlocks (B*B.transpose) (Z*B.transpose).transpose (Z*B.transpose)
      ((Z*B.transpose)*(B*B.transpose)⁻¹*(Z*B.transpose).transpose)
  rw [Matrix.transpose_fromRows,Matrix.fromRows_mul_fromCols,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.mul_inv_rev]
  congr 1
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (B.transpose) (B.transpose)⁻¹,
    B.transpose.mul_nonsing_inv hBt, Matrix.one_mul,
    ← Matrix.mul_assoc B⁻¹ B, B.nonsing_inv_mul hB]
end

section
theorem cross_cont {k p : ℕ} (B : Sq k) : Continuous (@cross k p B) := by
  apply continuous_pi
  intro i
  exact (Matrix.toLin' B).continuous_of_finiteDimensional.comp (continuous_apply i)

theorem restore_cross {k p : ℕ} (B : Sq k) (hb : B.det ≠ 0) (Z : Rows p k) :
    restore B (cross B Z) = Z := by
  funext i
  change B⁻¹ *ᵥ (B *ᵥ Z i) = Z i
  rw [Matrix.mulVec_mulVec, B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hb),one_mulVec]

theorem cross_volume {k p : ℕ} (B : Sq k) (hb : B.det ≠ 0) :
    Measure.map (@cross k p B) volume = weight p B • volume := by
  let c : ℝ≥0∞ := ENNReal.ofReal |B.det⁻¹|
  have cf : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have row : Measure.map (B.mulVec) volume = c • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hb
  have scaled : SigmaFinite (c • (volume : Measure (Fin k → ℝ))) := by
    rw [← ENNReal.coe_toNNReal cf]
    change SigmaFinite (c.toNNReal • (volume : Measure (Fin k → ℝ)))
    infer_instance
  have mapped : SigmaFinite (Measure.map B.mulVec volume) := row ▸ scaled
  have rows := Measure.pi_map_pi (ι:=Fin p) (μ:=fun _ => (volume : Measure (Fin k → ℝ)))
    (f:=fun _ => B.mulVec) (fun _ => (Matrix.toLin' B).continuous_of_finiteDimensional.aemeasurable)
  change (Measure.pi _).map (fun (x : Rows p k) i => B.mulVec (x i)) = _
  rw [rows]
  simp_rw [row]
  apply Measure.pi_eq
  intro s _
  change (c^p • Measure.pi (fun _ : Fin p => (volume : Measure (Fin k → ℝ)))) _ = _
  rw [Measure.smul_apply,Measure.pi_pi,smul_eq_mul]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem integral_cross {k p : ℕ} (B : Sq k) (hb : B.det ≠ 0)
    (F : Rows p k → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ Z, F Z) = weight p B * ∫⁻ C, F (restore B C) := by
  have hm : Measurable (fun C : Rows p k => F (restore B C)) :=
    hF.comp (cross_cont B⁻¹).measurable
  have h := lintegral_map hm (cross_cont (p:=p) B).measurable (μ:=volume)
  rw [cross_volume B hb,lintegral_smul_measure] at h
  simpa only [restore_cross B hb,smul_eq_mul] using h.symm
end

section
theorem expansion {I J : Type*} [Fintype J] (X H : Matrix I J ℝ) (t : ℝ) :
    (X+t • H)*(X+t • H).transpose =
      X*X.transpose+t • dGram X H+t^2 • (H*H.transpose) := by
  simp only [dGram,Matrix.transpose_add,Matrix.transpose_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,pow_two]
  abel

theorem adjoint_eq {I J : Type*} [Fintype I] [Fintype J] (X H : Matrix I J ℝ)
    (S : Matrix I I ℝ) (hs : S.transpose = S) :
    frobenius (dGram X H) S = frobenius H (gramAdjoint X S) := by
  have a : (X*H.transpose*S).trace = (H.transpose*(S*X)).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm X _,Matrix.mul_assoc]
  have b : (H*X.transpose*S).trace = (H.transpose*(S*X)).trace := by
    rw [← Matrix.trace_transpose (H*X.transpose*S),Matrix.transpose_mul,Matrix.transpose_mul,
      Matrix.transpose_transpose,hs,← Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [frobenius,dGram,gramAdjoint,Matrix.transpose_add,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.add_mul,Matrix.trace_add,Matrix.mul_smul,Matrix.trace_smul,
    a,b,smul_eq_mul]
  ring

theorem normal_formula {I J : Type*} [Fintype I] [Fintype J] (X : Matrix I J ℝ)
    (S : Matrix I I ℝ) (hs : S.transpose = S) :
    dGram X (gramAdjoint X S) = (2:ℝ) • (S*(X*X.transpose)+(X*X.transpose)*S) := by
  simp only [dGram,gramAdjoint,Matrix.smul_mul,Matrix.mul_smul,Matrix.transpose_smul,
    Matrix.transpose_mul,hs,Matrix.mul_assoc,smul_add]

theorem diagonal_normal {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (X : Matrix I J ℝ) (U : Matrix I I ℝ) (ev : I → ℝ)
    (hu : U*U.transpose = 1) (hd : U.transpose*(X*X.transpose)*U = Matrix.diagonal ev)
    (S : Matrix I I ℝ) (hs : S.transpose = S) (i j : I) :
    (U.transpose*dGram X (gramAdjoint X S)*U) i j =
      (2*(ev i+ev j))*(U.transpose*S*U) i j := by
  let Y := X*X.transpose
  have mult (A B : Matrix I I ℝ) :
      U.transpose*(A*B)*U = (U.transpose*A*U)*(U.transpose*B*U) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U U.transpose,hu,Matrix.one_mul]
  rw [normal_formula X S hs,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
    mult S Y,mult Y S,hd]
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  ring

theorem spectral_frame {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (X : Matrix I J ℝ) :
    ∃ (U : Matrix I I ℝ) (ev : I → ℝ), U*U.transpose = 1 ∧ U.transpose*U = 1 ∧
        U.transpose*(X*X.transpose)*U = Matrix.diagonal ev ∧ ∀ i, 0 ≤ ev i := by
  let Y := X*X.transpose
  have pos : Y.PosSemidef := by simpa [Y] using Matrix.posSemidef_self_mul_conjTranspose X
  let V := pos.1.eigenvectorUnitary
  have h₁ := Unitary.coe_mul_star_self V
  have h₂ := Unitary.coe_star_mul_self V
  have eq := pos.1.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨V,pos.1.eigenvalues,?_,?_,?_,pos.eigenvalues_nonneg⟩
  · have e : (V : Matrix I I ℝ).transpose = star (V : Matrix I I ℝ) := by ext i j;rfl
    rw [e];exact h₁
  · have e : (V : Matrix I I ℝ).transpose = star (V : Matrix I I ℝ) := by ext i j;rfl
    rw [e];exact h₂
  · have e : ∀ A : Matrix I I ℝ, star A = A.transpose := by intro A;ext i j;rfl
    simpa [V,Y,Unitary.conjStarAlgAut_star_apply,e] using eq
end

section
theorem cross_matrix {k p : ℕ} (B : Sq k) (Z : Rows p k) :
    Matrix.of (cross B Z) = Matrix.of Z * B.transpose := by
  ext i j
  simp [cross,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]

theorem actual_block {k p : ℕ} (B : Sq k) (C : Rows p k) (hb : B.det ≠ 0) :
    gram (B,restore B C) = completeGram (B*B.transpose) C := by
  trans completeGram (B*B.transpose) ((Matrix.of (restore B C))*B.transpose)
  · exact block_eq B (Matrix.of (restore B C)) hb
  congr 1
  change Matrix.of (cross B⁻¹ C) * B.transpose = Matrix.of C
  rw [cross_matrix,Matrix.mul_assoc,← Matrix.transpose_mul,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hb),
    Matrix.transpose_one,Matrix.mul_one]

theorem formula {k p : ℕ} (f : Input k p → ℝ≥0∞) (hf : Measurable f)
    (g : Output k p → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, g y ∂law f) = ∫⁻ (B : Rows k k), weight p (Matrix.of B) *
      ∫⁻ C : Rows p k, f (B,restore (Matrix.of B) C) *
        g (completeGram ((Matrix.of B)*(Matrix.of B).transpose) C) := by
  rw [law,lintegral_map hg gram_cont.measurable,
    lintegral_withDensity_eq_lintegral_mul volume (g:=fun x : Input k p => g (gram x)) hf (hg.comp gram_cont.measurable)]
  let F (x : Input k p) := f x * g (gram x)
  have meas : Measurable F := hf.mul (hg.comp gram_cont.measurable)
  change (∫⁻ x : Input k p, F x ∂volume.prod volume) = _
  rw [lintegral_prod _ meas.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [reg_block k] with B hb
  rw [integral_cross (Matrix.of B) hb (fun Z => F (B,Z))
    (meas.comp (measurable_const.prodMk measurable_id))]
  dsimp only [F]
  congr 1
  apply lintegral_congr
  intro C
  have e : gram (B,restore (Matrix.of B) C) = completeGram ((Matrix.of B)*(Matrix.of B).transpose) C :=
    actual_block (Matrix.of B) C hb
  rw [e]

theorem singular_law {k p : ℕ} (hp : 0 < p) (f : Input k p → ℝ≥0∞) :
    (law f).MutuallySingular (symVolume k p) := by
  let D : Set (Output k p) := {Y | (Matrix.of Y).det = 0}
  have hD : MeasurableSet D := isClosed_singleton.measurableSet.preimage ((show Continuous (fun Y : Output k p => Matrix.of Y) from continuous_id).matrix_det.measurable)
  have null : symVolume k p D = 0 := by
    let e : (Sym2 (Ix k p) → ℝ) → Output k p := fun y i j => y (Sym2.mk i j)
    have hm : Measurable e := measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => measurable_pi_apply _))
    change (Measure.map e volume) D = 0
    rw [Measure.map_apply hm hD]
    change volume {y : Sym2 (Ix k p) → ℝ | (symMatrix y).det = 0} = 0
    simpa only [ae_iff,not_not] using (generic_symmetric (I:=Ix k p))
  refine ⟨Dᶜ,hD.compl,?_,by simpa using null⟩
  rw [law,Measure.map_apply gram_cont.measurable hD.compl]
  have he : gram ⁻¹' Dᶜ = ∅ := by
    ext x
    simp [D,gram_singular hp x]
  rw [he,measure_empty]

theorem distribution : ∀ (k p : ℕ), 0 < p → ∀ (f : Input k p → ℝ≥0∞), Measurable f →
    (law f).MutuallySingular (symVolume k p) ∧
    (∀ g : Output k p → ℝ≥0∞, Measurable g →
      (∫⁻ y, g y ∂law f) = ∫⁻ (B : Rows k k), weight p (Matrix.of B) *
        ∫⁻ C : Rows p k, f (B,restore (Matrix.of B) C) *
          g (completeGram ((Matrix.of B)*(Matrix.of B).transpose) C)) ∧
    (∀ B : Sq k, B.det ≠ 0 → Measure.map (@cross k p B) volume = weight p B • volume) := by
  intro k p hp f hf
  exact ⟨singular_law hp f,formula f hf,cross_volume⟩
end

section
theorem mode_symm {n : ℕ} (q : Fin n × Fin n) : (mode q).transpose = mode q := by
  ext i j
  simp [mode,or_comm]

theorem mode_entry {n : ℕ} {ev : Fin n → ℝ} (a b : Active ev) :
    mode b.val a.val.1 a.val.2 = if a = b then 1 else 0 := by
  change (if (a.val.1,a.val.2) = b.val ∨ (a.val.2,a.val.1) = b.val then _ else _) = _
  by_cases h : a = b
  · subst b;simp
  · have hn : a.val ≠ b.val := fun e => h (Subtype.ext e)
    have hr : (a.val.2,a.val.1) ≠ b.val := by
      intro he
      have hh := b.property.1
      rw [← he] at hh
      have e : a.val.1 = a.val.2 := le_antisymm a.property.1 hh
      apply hn
      rw [← he];exact Prod.ext e e.symm
    simp [h,hn,hr]

theorem diagonal_matrix {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (U : Sq n)
    (ev : Fin n → ℝ) (h₁ : U*U.transpose = 1) (h₂ : U.transpose*U = 1)
    (hd : U.transpose*(X*X.transpose)*U = Matrix.diagonal ev) :
    normalMatrix X U ev = Matrix.diagonal (fun a : Active ev => 2*(ev a.val.1+ev a.val.2)) := by
  ext a b
  let S := U*mode b.val*U.transpose
  have hs : S.transpose = S := by simp only [S,Matrix.transpose_mul,Matrix.transpose_transpose,mode_symm,Matrix.mul_assoc]
  have rot : U.transpose*S*U = mode b.val := by
    simp only [S,Matrix.mul_assoc]
    rw [h₂,Matrix.mul_one,← Matrix.mul_assoc U.transpose U,h₂,Matrix.one_mul]
  change (U.transpose*dGram X (gramAdjoint X S)*U) a.val.1 a.val.2 = _
  rw [diagonal_normal X U ev h₁ hd S hs,rot,mode_entry]
  by_cases h : a = b <;> simp [h]

theorem normal_jacobian {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) :
    ∃ (U : Sq n) (ev : Fin n → ℝ), U*U.transpose = 1 ∧ U.transpose*U = 1 ∧
      U.transpose*(X*X.transpose)*U = Matrix.diagonal ev ∧ (∀ i, 0 ≤ ev i) ∧
      (∀ S : Sq n, S.transpose = S → ∀ i j, (U.transpose*dGram X (gramAdjoint X S)*U) i j =
        (2*(ev i+ev j))*(U.transpose*S*U) i j) ∧
      Real.sqrt (normalMatrix X U ev).det =
        ∏ a : Active ev, Real.sqrt (2*(ev a.val.1+ev a.val.2)) := by
  obtain ⟨U,ev,h₁,h₂,hd,hp⟩ := spectral_frame X
  refine ⟨U,ev,h₁,h₂,hd,hp,diagonal_normal X U ev h₁ hd,?_⟩
  rw [diagonal_matrix X U ev h₁ h₂ hd, Matrix.det_diagonal,Real.sqrt_prod]
  intro a _
  exact mul_nonneg (by norm_num) a.property.2.le

theorem full : (∀ (k p : ℕ), 0 < p → ∀ (f : Input k p → ℝ≥0∞), Measurable f →
    (law f).MutuallySingular (symVolume k p) ∧
    (∀ g : Output k p → ℝ≥0∞, Measurable g →
      (∫⁻ y, g y ∂law f) = ∫⁻ (B : Rows k k), weight p (Matrix.of B) *
        ∫⁻ C : Rows p k, f (B,restore (Matrix.of B) C) *
          g (completeGram ((Matrix.of B)*(Matrix.of B).transpose) C)) ∧
    (∀ B : Sq k, B.det ≠ 0 → Measure.map (@cross k p B) volume = weight p B • volume)) ∧
    (∀ (n k : ℕ) (X H : Matrix (Fin n) (Fin k) ℝ) (t : ℝ),
      (X+t • H)*(X+t • H).transpose = X*X.transpose+t • dGram X H+t^2 • (H*H.transpose)) ∧
    (∀ (n k : ℕ) (X H : Matrix (Fin n) (Fin k) ℝ) (S : Sq n), S.transpose = S →
      frobenius (dGram X H) S = frobenius H (gramAdjoint X S)) ∧
    (∀ (n k : ℕ) (X : Matrix (Fin n) (Fin k) ℝ),
    ∃ (U : Sq n) (ev : Fin n → ℝ), U*U.transpose = 1 ∧ U.transpose*U = 1 ∧
      U.transpose*(X*X.transpose)*U = Matrix.diagonal ev ∧ (∀ i, 0 ≤ ev i) ∧
      (∀ S : Sq n, S.transpose = S → ∀ i j, (U.transpose*dGram X (gramAdjoint X S)*U) i j =
        (2*(ev i+ev j))*(U.transpose*S*U) i j) ∧
      Real.sqrt (normalMatrix X U ev).det =
        ∏ a : Active ev, Real.sqrt (2*(ev a.val.1+ev a.val.2))) := by
  exact ⟨distribution,fun _ _ => expansion,fun _ _ => adjoint_eq,fun _ _ => normal_jacobian⟩
end

end OMA.S_mo_169041

theorem OMA.solution : type_of% @OMA.S_mo_169041.main := by
  exact OMA.S_mo_169041.full

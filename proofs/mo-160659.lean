import OMAStatements.S_mo_160659
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-
Crux: for every n : ℕ and type M with instances
[TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
[ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
[MeasurableSpace M] [BorelSpace M], and every g : KahlerMetric n M with
[IsFiniteMeasure g.topWedge], there exists s : ℝ with 0 < s such that
  DenseRange (smoothLInL2 g + s • smoothInL2 (n := n) g.topWedge :
    smoothFunctions (n := n) (M := M) →ₗ[ℝ] Lp ℝ 2 g.topWedge).
Here smoothLInL2 is the chart Laplacian on real smooth functions with values in L².
-/


open MeasureTheory Set ProbabilityTheory
open scoped Manifold ContDiff BigOperators ENNReal

namespace OMA.KahlerComparison
open OMA.S_mo_160659

private theorem centeredVariance_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 ≤ C) (hle : ν ≤ ENNReal.ofReal C • μ)
    {v : X → ℝ} (hv : Continuous v) :
    variance v ν ≤ C * variance v μ := by
  let m : ℝ := ∫ x, v x ∂μ
  let w : X → ℝ := fun x => v x - m
  have hw : Continuous w := hv.sub continuous_const
  have hvν : MemLp v 2 ν :=
    hv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwν : MemLp w 2 ν :=
    hw.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  letI := Measure.smul_finite μ (ENNReal.ofReal_ne_top (r := C))
  have hi : Integrable (fun x => w x ^ 2) (ENNReal.ofReal C • μ) :=
    (hw.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    variance v ν = variance w ν :=
      (variance_sub_const hvν.aestronglyMeasurable m).symm
    _ ≤ ∫ x, w x ^ 2 ∂ν := by
      rw [variance_eq_sub hwν]
      exact sub_le_self _ (sq_nonneg _)
    _ ≤ ∫ x, w x ^ 2 ∂(ENNReal.ofReal C • μ) :=
      integral_mono_measure hle (Filter.Eventually.of_forall fun x => sq_nonneg (w x)) hi
    _ = C * variance v μ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC,
        variance_eq_integral hv.measurable.aemeasurable]
      rfl

private theorem infimum_quotient_compare {ι : Type*} {P : ι → Prop}
    {E E' V V' : ι → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hE : ∀ v, P v → 0 ≤ E v)
    (hV : ∀ v, P v → 0 < V v)
    (hV' : ∀ v, P v → 0 < V' v)
    (hEnergy : ∀ v, P v → a * E v ≤ E' v)
    (hVariance : ∀ v, P v → V' v ≤ b * V v) :
    a / b * sInf {q | ∃ v, P v ∧ q = E v / V v} ≤
      sInf {q | ∃ v, P v ∧ q = E' v / V' v} := by
  let S : Set ℝ := {q | ∃ v, P v ∧ q = E v / V v}
  let T : Set ℝ := {q | ∃ v, P v ∧ q = E' v / V' v}
  change a / b * sInf S ≤ sInf T
  by_cases h : ∃ v, P v
  · obtain ⟨v₀, hv₀⟩ := h
    have hT : T.Nonempty := ⟨_, v₀, hv₀, rfl⟩
    have hS : BddBelow S := ⟨0, by
      rintro q ⟨v, hv, rfl⟩
      exact div_nonneg (hE v hv) (hV v hv).le⟩
    apply le_csInf hT
    rintro q ⟨v, hv, rfl⟩
    calc
      a / b * sInf S ≤ a / b * (E v / V v) :=
        mul_le_mul_of_nonneg_left (csInf_le hS ⟨v, hv, rfl⟩) (div_nonneg ha hb.le)
      _ = (a * E v) / (b * V v) := by rw [div_mul_div_comm]
      _ ≤ (a * E v) / V' v :=
        div_le_div_of_nonneg_left (mul_nonneg ha (hE v hv)) (hV' v hv) (hVariance v hv)
      _ ≤ E' v / V' v := div_le_div_of_nonneg_right (hEnergy v hv) (hV' v hv).le
  · have hS : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q ⟨v, hv, _⟩ => h ⟨v, hv⟩
    have hT : T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q ⟨v, hv, _⟩ => h ⟨v, hv⟩
    simp [hS, hT, Real.sInf_empty]

private theorem metricMatrix_posDef {n : ℕ} {G : MetricForm n}
    (hsym : ∀ u v, G u v = G v u) (hpos : ∀ u ≠ 0, 0 < G u u) :
    (metricMatrix G).PosDef := by
  classical
  let b := realCoordinateBasis n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simpa [Matrix.conjTranspose_apply, metricMatrix] using hsym (b j) (b i)
  · intro x hx
    let u : Coordinates n := b.equivFun.symm x
    have hu : u ≠ 0 := fun h => hx (b.equivFun.symm.injective (h.trans (map_zero _).symm))
    have repr : (∑ i, x i • b i) = u := by
      have hr (i : Fin n × Fin 2) : b.repr u i = x i := by
        rw [← Module.Basis.equivFun_apply]
        exact congrFun (b.equivFun.apply_symm_apply x) i
      simpa only [hr] using b.sum_repr u
    have h := hpos u hu
    rw [← repr] at h
    simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum] at h
    simp only [star_trivial, dotProduct, Matrix.mulVec, metricMatrix, Finset.mul_sum]
    change 0 < ∑ i, ∑ j, x i * (G (b i) (b j) * x j)
    have hEq : (∑ i, ∑ j, x i * (G (b i) (b j) * x j)) =
        ∑ i, ∑ j, x i * (x j * G (b j) (b i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hsym (b j) (b i)]
      ring
    rw [hEq]
    exact h

private theorem gradientNormSq_nonneg {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] [MeasurableSpace M]
    (g : KahlerMetric n M) (v : M → ℝ) (x : M) :
    0 ≤ gradientNormSq g v x := by
  let e := chartAt (Coordinates n) x
  have hx : e x ∈ e.target := e.map_source (mem_chart_source (H := Coordinates n) x)
  have hA := metricMatrix_posDef (g.symmetric _ _ hx) (g.positive _ _ hx)
  simpa [gradientNormSq, e] using
    hA.inv.posSemidef.dotProduct_mulVec_nonneg
      (fun i => chartDifferential (n := n) v x (realCoordinateBasis n i))

private theorem test_continuous {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] {v : M → ℝ}
    (hv : IsTestFunction (n := n) v) : Continuous v := by
  rw [continuous_iff_continuousAt]
  intro x
  let e := chartAt (Coordinates n) x
  have hx : x ∈ e.source := mem_chart_source (H := Coordinates n) x
  have hcont := (hv.1 x).continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))
  apply (hcont.comp (e.continuousAt hx)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact congrArg v (e.left_inv hy).symm

private theorem test_not_const {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] {v : M → ℝ}
    (hv : IsTestFunction (n := n) v) (c : ℝ) : v ≠ fun _ => c := by
  rintro rfl
  obtain ⟨x, hx⟩ := hv.2
  exact hx (by simp [chartDifferential])

private theorem test_variance_pos {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (Coordinates n) M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {v : M → ℝ} (hv : IsTestFunction (n := n) v) : 0 < variance v μ := by
  have hc := test_continuous hv
  have hlp : MemLp v 2 μ :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply lt_of_le_of_ne (variance_nonneg _ _)
  intro h
  have hae := ae_eq_integral_of_variance_eq_zero hlp h.symm
  exact test_not_const hv _ (Measure.eq_of_ae_eq hae hc continuous_const)



section DualNorm

open Matrix
open scoped MatrixOrder


private theorem det_one_add_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : 1 ≤ (1 + A).det := by
  let U := hA.isHermitian.eigenvectorUnitary
  let D : Matrix ι ι ℝ := diagonal hA.isHermitian.eigenvalues
  have hD : A = Unitary.conjStarAlgAut ℝ _ U D := by
    simpa [D, U] using hA.isHermitian.spectral_theorem
  have hdet (M : Matrix ι ι ℝ) :
      (Unitary.conjStarAlgAut ℝ _ U M).det = M.det := by
    rw [Unitary.conjStarAlgAut_apply, det_mul_comm, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem U.prop, Matrix.one_mul]
  rw [hD, ← map_one (Unitary.conjStarAlgAut ℝ _ U), ← map_add, hdet]
  change 1 ≤ (1 + diagonal hA.isHermitian.eigenvalues).det
  rw [← diagonal_one]
  have hadd : diagonal (fun _ : ι => (1 : ℝ)) + diagonal hA.isHermitian.eigenvalues =
      diagonal (fun i => 1 + hA.isHermitian.eigenvalues i) := by
    ext i j
    by_cases h : i = j <;> simp [diagonal_apply, h]
  rw [hadd, det_diagonal]
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod (s := Finset.univ) (f := fun _ : ι => (1 : ℝ))
      (g := fun i => 1 + hA.isHermitian.eigenvalues i) (fun _ _ => zero_le_one)
      (fun i _ => le_add_of_nonneg_right (hA.eigenvalues_nonneg i)))

private theorem det_mono_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  let S := CFC.sqrt A
  have hS : S * S = A := by
    simpa [S, pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
  have huS : IsUnit S.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have h' := congrArg Matrix.det hS
    rw [det_mul, h, zero_mul] at h'
    exact hA.det_pos.ne' h'.symm
  let T := S⁻¹
  let C := Tᴴ * (B - A) * T
  have hC : C.PosSemidef := hAB.conjTranspose_mul_mul_same T
  have hHerm : Sᴴ = S := (CFC.sqrt_nonneg A).posSemidef.isHermitian.eq
  have hT : Tᴴ = T := by dsimp [T]; rw [conjTranspose_nonsing_inv, hHerm]
  have hB : B = S * (1 + C) * S := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hS]
    change B = A + S * (Tᴴ * (B - A) * T) * S
    rw [hT]
    have hST : S * T = 1 := S.mul_nonsing_inv huS
    have hTS : T * S = 1 := S.nonsing_inv_mul huS
    simp only [Matrix.mul_assoc, hTS, Matrix.mul_one]
    rw [← Matrix.mul_assoc S T, hST, Matrix.one_mul, add_sub_cancel]
  calc
    A.det ≤ A.det * (1 + C).det :=
      le_mul_of_one_le_right hA.det_pos.le (det_one_add_posSemidef hC)
    _ = B.det := by rw [hB, ← hS, det_mul, det_mul, det_mul]; ring


private theorem sqrt_det_rankTwo_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (U : Matrix ι (Fin 2) ℝ)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hU : Uᵀ * A⁻¹ * U = a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    Real.sqrt (A + t • (U * Uᵀ)).det = Real.sqrt A.det * (1 + t * a) := by
  have hdet : (A + t • (U * Uᵀ)).det =
      A.det * (1 + t * a) ^ 2 := by
    rw [← Matrix.smul_mul, det_add_mul _ _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
    rw [Matrix.mul_smul, hU, smul_smul]
    have heq : 1 + (t * a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (1 + t * a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [add_smul, one_smul]
    rw [heq, det_smul, det_one, mul_one, Fintype.card_fin]
  rw [hdet, Real.sqrt_mul hA.det_pos.le, Real.sqrt_sq (by positivity)]

private theorem weightedDual_mono_rankTwo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : (B - A).PosSemidef)
    (U : Matrix ι (Fin 2) ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hUa : Uᵀ * A⁻¹ * U = a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (hUb : Uᵀ * B⁻¹ * U = b • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    Real.sqrt A.det * a ≤ Real.sqrt B.det * b := by
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      Real.sqrt A.det * (1 + t * a) ≤ Real.sqrt B.det * (1 + t * b) := by
    have hU : (U * Uᵀ).PosSemidef := by
      simpa using posSemidef_self_mul_conjTranspose U
    have hupdate : (A + t • (U * Uᵀ)).PosDef :=
      hA.add_posSemidef (hU.smul ht)
    have hdiff : (B + t • (U * Uᵀ) - (A + t • (U * Uᵀ))).PosSemidef := by
      rwa [add_sub_add_right_eq_sub]
    have h := Real.sqrt_le_sqrt (det_mono_of_posDef hupdate hdiff)
    rwa [sqrt_det_rankTwo_update hA U ha ht hUa, sqrt_det_rankTwo_update hB U hb ht hUb] at h
  by_contra! hc
  let p := Real.sqrt A.det * a - Real.sqrt B.det * b
  let q := Real.sqrt B.det - Real.sqrt A.det
  have hp : 0 < p := sub_pos.mpr hc
  have hq : 0 ≤ q := sub_nonneg.mpr (Real.sqrt_le_sqrt (det_mono_of_posDef hA hAB))
  let t := (q + 1) / p
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have htq : t * p = q + 1 := div_mul_cancel₀ _ hp.ne'
  have htbound := hbound t ht
  dsimp [p, q] at htq
  linarith only [htq, htbound]



private theorem sum_realCoordinateBasis {n : ℕ} (x : Fin n × Fin 2 → ℝ) :
    ∑ i, x i • realCoordinateBasis n i = (realCoordinateBasis n).equivFun.symm x := by
  let b := realCoordinateBasis n
  have hr (i : Fin n × Fin 2) : b.repr (b.equivFun.symm x) i = x i := by
    rw [← Module.Basis.equivFun_apply]
    exact congrFun (b.equivFun.apply_symm_apply x) i
  simpa only [hr] using b.sum_repr (b.equivFun.symm x)

private theorem metricMatrix_mulVec_apply {n : ℕ} (G : MetricForm n)
    (x : Fin n × Fin 2 → ℝ) (i : Fin n × Fin 2) :
    (metricMatrix G).mulVec x i =
      G (realCoordinateBasis n i) ((realCoordinateBasis n).equivFun.symm x) := by
  rw [← sum_realCoordinateBasis]
  simp [Matrix.mulVec, dotProduct, metricMatrix, mul_comm]

private theorem metricMatrix_quadratic {n : ℕ} (G : MetricForm n)
    (hs : ∀ u v, G u v = G v u) (x : Fin n × Fin 2 → ℝ) :
    x ⬝ᵥ (metricMatrix G).mulVec x =
      G ((realCoordinateBasis n).equivFun.symm x) ((realCoordinateBasis n).equivFun.symm x) := by
  let b := realCoordinateBasis n
  let u := b.equivFun.symm x
  have h : ∑ i, x i * G (b i) u = G u u := by
    calc
      _ = ∑ i, G u (x i • b i) := by simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hs u]
      _ = _ := by rw [← map_sum, sum_realCoordinateBasis]
  simpa only [dotProduct, metricMatrix_mulVec_apply] using h

private noncomputable def dualVector {n : ℕ} (G : MetricForm n)
    (d : Coordinates n →L[ℝ] ℝ) : Coordinates n :=
  (realCoordinateBasis n).equivFun.symm
    ((metricMatrix G)⁻¹.mulVec (fun i => d (realCoordinateBasis n i)))

private theorem dualVector_spec {n : ℕ} {G : MetricForm n}
    (hs : ∀ u v, G u v = G v u) (hp : ∀ u ≠ 0, 0 < G u u)
    (d : Coordinates n →L[ℝ] ℝ) (u : Coordinates n) :
    G u (dualVector G d) = d u := by
  let b := realCoordinateBasis n
  let A := metricMatrix G
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (metricMatrix_posDef hs hp).det_pos.ne'
  let v : Fin n × Fin 2 → ℝ := fun i => d (b i)
  have hcoord (i : Fin n × Fin 2) : G (b i) (dualVector G d) = d (b i) := by
    change G (b i) (b.equivFun.symm (A⁻¹.mulVec v)) = v i
    rw [← metricMatrix_mulVec_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA,
      Matrix.one_mulVec]
  rw [← b.sum_repr u]
  simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul,
    ContinuousLinearMap.smul_apply, hcoord]

private theorem dualVector_unique {n : ℕ} {G : MetricForm n}
    (hp : ∀ u ≠ 0, 0 < G u u) {u v : Coordinates n}
    (h : ∀ w, G w u = G w v) : u = v := by
  by_contra hne
  have hpos := hp (u - v) (sub_ne_zero.mpr hne)
  rw [map_sub, h (u - v), sub_self] at hpos
  exact (lt_irrefl 0) hpos

private theorem dualVector_pairing {n : ℕ} (G : MetricForm n)
    (d e : Coordinates n →L[ℝ] ℝ) :
    e (dualVector G d) =
      (fun i => e (realCoordinateBasis n i)) ⬝ᵥ
        (metricMatrix G)⁻¹.mulVec (fun i => d (realCoordinateBasis n i)) := by
  unfold dualVector
  rw [← sum_realCoordinateBasis]
  simp [dotProduct, mul_comm]



private theorem metricMatrix_sub_posSemidef {n : ℕ} {G H : MetricForm n}
    (hsG : ∀ u v, G u v = G v u) (hsH : ∀ u v, H u v = H v u)
    (hle : ∀ u, G u u ≤ H u u) : (metricMatrix H - metricMatrix G).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simpa [Matrix.conjTranspose_apply, metricMatrix] using
      congrArg₂ (· - ·) (hsH (realCoordinateBasis n j) (realCoordinateBasis n i))
        (hsG (realCoordinateBasis n j) (realCoordinateBasis n i))
  · intro x
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, metricMatrix_quadratic G hsG, metricMatrix_quadratic H hsH] using
      sub_nonneg.mpr (hle ((realCoordinateBasis n).equivFun.symm x))

private theorem metricMatrix_smul {n : ℕ} (a : ℝ) (G : MetricForm n) :
    metricMatrix (a • G) = a • metricMatrix G := by
  ext i j
  simp [metricMatrix]

private theorem sqrt_det_metricMatrix_smul {n : ℕ} (a : ℝ) (ha : 0 ≤ a) (G : MetricForm n) :
    Real.sqrt (metricMatrix (a • G)).det = a ^ n * Real.sqrt (metricMatrix G).det := by
  rw [metricMatrix_smul, Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    pow_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg ha n)]

private noncomputable def complexStructure (n : ℕ) : Coordinates n →L[ℝ] Coordinates n :=
  (Complex.I • ContinuousLinearMap.id ℂ (Coordinates n)).restrictScalars ℝ

private theorem complexStructure_apply {n : ℕ} (u : Coordinates n) :
    complexStructure n u = mulI u := rfl

private theorem complexStructure_sq {n : ℕ} (u : Coordinates n) :
    complexStructure n (complexStructure n u) = -u := by
  ext i
  simp only [complexStructure_apply, mulI, mul_assoc, Pi.neg_apply]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

private theorem weightedDual_gram {n : ℕ} {G : MetricForm n}
    (hs : ∀ u v, G u v = G v u) (hp : ∀ u ≠ 0, 0 < G u u)
    (hh : ∀ u v, G (mulI u) (mulI v) = G u v)
    (d : Coordinates n →L[ℝ] ℝ) :
    let e := d.comp (complexStructure n)
    let U : Matrix (Fin n × Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j => (if j = 0 then d else e) (realCoordinateBasis n i)
    Uᵀ * (metricMatrix G)⁻¹ * U =
      d (dualVector G d) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let J := complexStructure n
  let e := d.comp J
  let L (i : Fin 2) := if i = 0 then d else e
  let U : Matrix (Fin n × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => L j (realCoordinateBasis n i)
  let w := dualVector G d
  have hJsq (u : Coordinates n) : J (J u) = -u := complexStructure_sq u
  have hJ (u v : Coordinates n) : G (J u) (J v) = G u v := hh u v
  have hskew (u v : Coordinates n) : G u (-J v) = G (J u) v := by
    rw [← hJ u (-J v), map_neg, complexStructure_sq, neg_neg]
  have he : dualVector G e = -J w := by
    apply dualVector_unique hp
    intro u
    rw [dualVector_spec hs hp, hskew, dualVector_spec hs hp]
    rfl
  have hzero : d (J w) = 0 := by
    have h := hskew w w
    rw [map_neg, hs w (J w), dualVector_spec hs hp] at h
    linarith
  have hentry (i j : Fin 2) :
      (Uᵀ * (metricMatrix G)⁻¹ * U) i j = L i (dualVector G (L j)) := by
    rw [Matrix.mul_assoc, dualVector_pairing]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mulVec, dotProduct, U]
  change Uᵀ * (metricMatrix G)⁻¹ * U = d w • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  ext i j
  rw [hentry]
  fin_cases i <;> fin_cases j <;>
    simp [L, e, he, ContinuousLinearMap.comp_apply, hJsq, hzero, w]


private theorem weightedDual_lower {n : ℕ} (hn : 0 < n) {G H : MetricForm n}
    (hsG : ∀ u v, G u v = G v u) (hpG : ∀ u ≠ 0, 0 < G u u)
    (hhG : ∀ u v, G (mulI u) (mulI v) = G u v)
    (hsH : ∀ u v, H u v = H v u) (hpH : ∀ u ≠ 0, 0 < H u u)
    (hhH : ∀ u v, H (mulI u) (mulI v) = H u v)
    (hle : ∀ u, (1 / 2 : ℝ) * G u u ≤ H u u) (d : Coordinates n →L[ℝ] ℝ) :
    (1 / 2 : ℝ) ^ (n - 1) * (Real.sqrt (metricMatrix G).det * d (dualVector G d)) ≤
        Real.sqrt (metricMatrix H).det * d (dualVector H d) := by
  let a : ℝ := 1 / 2
  let A : MetricForm n := a • G
  have hsa : ∀ u v, A u v = A v u := by
    intro u v
    change a * G u v = a * G v u
    rw [hsG u v]
  have hpa : ∀ u ≠ 0, 0 < A u u := fun u hu =>
    mul_pos (by norm_num : 0 < a) (hpG u hu)
  have hha : ∀ u v, A (mulI u) (mulI v) = A u v := by
    intro u v
    change a * G (mulI u) (mulI v) = a * G u v
    rw [hhG u v]
  have hnpos (K : MetricForm n) (hs : ∀ u v, K u v = K v u)
      (hp : ∀ u ≠ 0, 0 < K u u) : 0 ≤ d (dualVector K d) := by
    rw [← dualVector_spec hs hp d (dualVector K d)]
    by_cases h : dualVector K d = 0
    · simp [h]
    · exact (hp _ h).le
  let U : Matrix (Fin n × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j =>
      (if j = 0 then d else d.comp (complexStructure n)) (realCoordinateBasis n i)
  have hm := weightedDual_mono_rankTwo (metricMatrix_posDef hsa hpa)
    (metricMatrix_posDef hsH hpH) (metricMatrix_sub_posSemidef hsa hsH hle)
    U (hnpos A hsa hpa) (hnpos H hsH hpH)
    (weightedDual_gram hsa hpa hha d) (weightedDual_gram hsH hpH hhH d)
  have hscale : dualVector A d = (2 : ℝ) • dualVector G d := by
    apply dualVector_unique hpa
    intro u
    rw [dualVector_spec hsa hpa]
    change d u = a * G u ((2 : ℝ) • dualVector G d)
    rw [map_smul, dualVector_spec hsG hpG]
    simp only [a, smul_eq_mul]
    ring
  have hr : Real.sqrt (metricMatrix A).det = a ^ n * Real.sqrt (metricMatrix G).det :=
    sqrt_det_metricMatrix_smul a (by norm_num [a]) G
  rw [hscale, hr, map_smul] at hm
  convert hm using 1
  have hsucc : n = n - 1 + 1 := by omega
  conv_rhs => rw [show a ^ n = a ^ (n - 1) * a by nth_rw 1 [hsucc]; rw [pow_succ]]
  simp only [a, smul_eq_mul]
  ring

end DualNorm



section HessianNorm

open Matrix
open scoped MatrixOrder Kronecker

private theorem weighted_inv_lower {n : ℕ} (hn : 0 < n) {G H : MetricForm n}
    (hsG : ∀ u v, G u v = G v u) (hpG : ∀ u ≠ 0, 0 < G u u)
    (hhG : ∀ u v, G (mulI u) (mulI v) = G u v)
    (hsH : ∀ u v, H u v = H v u) (hpH : ∀ u ≠ 0, 0 < H u u)
    (hhH : ∀ u v, H (mulI u) (mulI v) = H u v)
    (hle : ∀ u, (1 / 2 : ℝ) * G u u ≤ H u u) :
    let A := metricMatrix G
    let B := metricMatrix H
    (Real.sqrt B.det • B⁻¹ - ((1 / 2 : ℝ) ^ (n - 1) * Real.sqrt A.det) • A⁻¹).PosSemidef := by
  classical
  dsimp only
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact ((Matrix.PosDef.inv (metricMatrix_posDef hsH hpH)).isHermitian.smul (by simp [IsSelfAdjoint])).sub
      ((Matrix.PosDef.inv (metricMatrix_posDef hsG hpG)).isHermitian.smul (by simp [IsSelfAdjoint]))
  · intro x
    let d : Coordinates n →L[ℝ] ℝ := ((realCoordinateBasis n).constr ℝ x).toContinuousLinearMap
    have hd (i) : d (realCoordinateBasis n i) = x i := by simp [d]
    have h := weightedDual_lower hn hsG hpG hhG hsH hpH hhH hle d
    simp only [dualVector_pairing, hd] at h
    simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, mul_assoc] using sub_nonneg.mpr h

private theorem inv_sub_inv_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : (A - B).PosSemidef) :
    (B⁻¹ - A⁻¹).PosSemidef := by
  have huA : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have huB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB.det_pos.ne'
  let D := B⁻¹ - A⁻¹
  have hAs : A⁻¹ᴴ = A⁻¹ := (Matrix.PosDef.inv hA).isHermitian.eq
  have hBs : B⁻¹ᴴ = B⁻¹ := (Matrix.PosDef.inv hB).isHermitian.eq
  have hDs : Dᴴ = D := by simp only [D, Matrix.conjTranspose_sub, hAs, hBs]
  have hp := (hAB.conjTranspose_mul_mul_same A⁻¹).add
    (hB.posSemidef.conjTranspose_mul_mul_same D)
  rw [hAs, hDs] at hp
  have hEq : A⁻¹ * (A - B) * A⁻¹ + D * B * D = D := by
    dsimp only [D]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ huA,
      Matrix.mul_nonsing_inv _ huB, Matrix.nonsing_inv_mul _ huB,
      Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_assoc A⁻¹ B B⁻¹, Matrix.mul_nonsing_inv _ huB, Matrix.mul_one]
    abel
  rwa [hEq] at hp

private theorem inv_lower_of_le_two_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (hAB : B ≤ (2 : ℝ) • A) :
    (B⁻¹ - (1 / 2 : ℝ) • A⁻¹).PosSemidef := by
  have h := inv_sub_inv_posSemidef (hA.smul (by norm_num : (0 : ℝ) < 2)) hB (Matrix.le_iff.mp hAB)
  have hs : ((2 : ℝ) • A)⁻¹ = (1 / 2 : ℝ) • A⁻¹ := by
    letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [inv_smul _ _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), invOf_eq_inv, one_div]
  rwa [hs] at h

private theorem weighted_tensor_lower {n : ℕ} (hn : 0 < n) {G H : MetricForm n}
    (hsG : ∀ u v, G u v = G v u) (hpG : ∀ u ≠ 0, 0 < G u u)
    (hhG : ∀ u v, G (mulI u) (mulI v) = G u v)
    (hsH : ∀ u v, H u v = H v u) (hpH : ∀ u ≠ 0, 0 < H u u)
    (hhH : ∀ u v, H (mulI u) (mulI v) = H u v)
    (hle : ∀ u, (1 / 2 : ℝ) * G u u ≤ H u u ∧ H u u ≤ 2 * G u u) :
    let A := metricMatrix G
    let B := metricMatrix H
    (Real.sqrt B.det • (B⁻¹ ⊗ₖ B⁻¹) -
      ((1 / 2 : ℝ) ^ n * Real.sqrt A.det) • (A⁻¹ ⊗ₖ A⁻¹)).PosSemidef := by
  let A := metricMatrix G
  let B := metricMatrix H
  let s := Real.sqrt A.det
  let t := Real.sqrt B.det
  let a : ℝ := 1 / 2
  let c : ℝ := a ^ (n - 1) * s
  have hA : A.PosDef := metricMatrix_posDef hsG hpG
  have hB : B.PosDef := metricMatrix_posDef hsH hpH
  have h₁ : (t • B⁻¹ - c • A⁻¹).PosSemidef :=
    weighted_inv_lower hn hsG hpG hhG hsH hpH hhH fun u => (hle u).1
  have h₂ : (B⁻¹ - a • A⁻¹).PosSemidef := by
    apply inv_lower_of_le_two_smul hA hB
    apply Matrix.le_iff.mpr
    rw [← metricMatrix_smul]
    exact metricMatrix_sub_posSemidef hsH
      (fun u v => congrArg (fun x : ℝ => 2 * x) (hsG u v)) fun u => (hle u).2
  have hc : 0 ≤ c := by dsimp [c, s, a]; positivity
  have hp := (h₁.kronecker (Matrix.PosDef.inv hB).posSemidef).add
    (((Matrix.PosDef.inv hA).posSemidef.smul hc).kronecker h₂)
  have hc' : c * a = a ^ n * s := by
    have hn' : n - 1 + 1 = n := by omega
    dsimp [c]
    rw [show a ^ n = a ^ (n - 1) * a by rw [← pow_succ, hn']]
    ring
  have heq : (t • B⁻¹ - c • A⁻¹) ⊗ₖ B⁻¹ +
        (c • A⁻¹) ⊗ₖ (B⁻¹ - a • A⁻¹) =
      t • (B⁻¹ ⊗ₖ B⁻¹) - (a ^ n * s) • (A⁻¹ ⊗ₖ A⁻¹) := by
    rw [← hc']
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply,
      smul_eq_mul]
    ring
  rw [heq] at hp
  exact hp

private noncomputable def tensorNormSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (K : ι × ι → ℝ) : ℝ :=
  K ⬝ᵥ (A⁻¹ ⊗ₖ A⁻¹).mulVec K

private theorem tensorNormSq_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (K : ι × ι → ℝ) : 0 ≤ tensorNormSq A K :=
  (hA.inv.posSemidef.kronecker hA.inv.posSemidef).dotProduct_mulVec_nonneg K

private theorem inv_congr_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B P : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A = Pᵀ * B * P) :
    P * A⁻¹ * Pᵀ = B⁻¹ := by
  have hP : IsUnit P.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hdet := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_mul, h, mul_zero] at hdet
    exact hA.det_pos.ne' hdet
  have hPt : IsUnit Pᵀ.det := by simpa only [Matrix.det_transpose] using hP
  rw [hAB, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPt, Matrix.mul_one]
private theorem tensorNormSq_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B P : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A = Pᵀ * B * P)
    (K : ι × ι → ℝ) :
    tensorNormSq A ((Pᵀ ⊗ₖ Pᵀ).mulVec K) = tensorNormSq B K := by
  have h := inv_congr_cancel hA hAB
  unfold tensorNormSq
  let Q := P ⊗ₖ P
  have hQ : Qᵀ = Pᵀ ⊗ₖ Pᵀ := rfl
  rw [← hQ, mulVec_mulVec, ← Matrix.vecMul_transpose Qᵀ K, Matrix.transpose_transpose]
  rw [dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, ← Matrix.mul_assoc]
  rw [hQ]
  dsimp only [Q]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h]

end HessianNorm

section HessianChart

open Matrix
open scoped Kronecker

private noncomputable def conjugateDifferential {n : ℕ} (f : Coordinates n → ℝ)
    (z : Coordinates n) : Coordinates n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Coordinates n) ℝ 0
    ((fderiv ℝ f z).comp (complexStructure n))

private theorem conjugateDifferential_contDiffAt {n : ℕ} {f : Coordinates n → ℝ}
    {z : Coordinates n} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (conjugateDifferential f) z := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := Coordinates n) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  change ContDiffAt ℝ ∞ (fun x => L ((fderiv ℝ f x).comp (complexStructure n))) z
  exact L.contDiff.contDiffAt.comp z ((h.fderiv_right (by simp)).clm_comp contDiffAt_const)

private theorem complex_derivative_mulI {n : ℕ} {T : Coordinates n → Coordinates n}
    {z : Coordinates n} (hT : DifferentiableAt ℂ T z) (u : Coordinates n) :
    fderiv ℝ T z (mulI u) = mulI (fderiv ℝ T z u) := by
  have he := hT.fderiv_restrictScalars (𝕜 := ℝ)
  have hm (w : Coordinates n) : mulI w = Complex.I • w := rfl
  rw [he]
  change fderiv ℂ T z (mulI u) = mulI (fderiv ℂ T z u)
  simp only [hm, map_smul]

universe u

private theorem contDiffAt_real_of_complex {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {T : E → F} {z : E} (h : ContDiffAt ℂ ∞ T z) :
    ContDiffAt ℝ ∞ T z := by
  have hk (k : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G]
      {f : E → G} {x : E} (hf : ContDiffAt ℂ k f x) : ContDiffAt ℝ k f x := by
    induction k generalizing G with
    | zero => exact contDiffAt_zero.mpr (contDiffAt_zero.mp hf)
    | succ k ih =>
      simp only [Nat.cast_succ] at hf ⊢
      obtain ⟨f', ⟨u, hu, hfu⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hf
      let R := ContinuousLinearMap.restrictScalarsL ℂ E G ℝ ℝ
      exact contDiffAt_succ_iff_hasFDerivAt.mpr
        ⟨fun x => R (f' x), ⟨u, hu, fun x hx => (hfu x hx).restrictScalars ℝ⟩,
          R.contDiff.contDiffAt.comp _ (ih hf')⟩
  exact contDiffAt_infty.mpr fun k => hk k (contDiffAt_infty.mp h k)

private theorem conjugateHessian_pullback {n : ℕ} {f F : Coordinates n → ℝ}
    {T : Coordinates n → Coordinates n} {z : Coordinates n}
    (hT : ContDiffAt ℂ ∞ T z) (hF : ContDiffAt ℝ ∞ F (T z))
    (hcomp : f =ᶠ[nhds z] F ∘ T) (u v : Coordinates n) :
    extDeriv (conjugateDifferential f) z ![mulI u, v] =
      extDeriv (conjugateDifferential F) (T z)
        ![mulI (fderiv ℝ T z u), fderiv ℝ T z v] := by
  have hcoe : conjugateDifferential f =ᶠ[nhds z]
      (fun x => (conjugateDifferential F (T x)).compContinuousLinearMap (fderiv ℝ T x)) := by
    have hT₁ : ContDiffAt ℂ 1 T z := hT.of_le (by simp)
    have hF₁ : ContDiffAt ℝ 1 F (T z) := hF.of_le (by simp)
    filter_upwards [hT₁.eventually (by simp),
      hT.continuousAt.preimage_mem_nhds (hF₁.eventually (by simp)), hcomp.eventuallyEq_nhds]
      with x hxT hxF hxcomp
    have hxT' : DifferentiableAt ℂ T x := hxT.differentiableAt (by simp)
    change ContDiffAt ℝ 1 F (T x) at hxF
    have hxF' : DifferentiableAt ℝ F (T x) := hxF.differentiableAt_one
    have hd : fderiv ℝ f x = (fderiv ℝ F (T x)).comp (fderiv ℝ T x) := by
      rw [hxcomp.fderiv_eq, fderiv_comp _ hxF' (hxT'.restrictScalars ℝ)]
    ext w
    simp only [conjugateDifferential, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
      complexStructure_apply, hd, complex_derivative_mulI hxT', Function.comp_apply]
  rw [hcoe.extDeriv_eq, extDeriv_pullback
    ((conjugateDifferential_contDiffAt hF).differentiableAt (by simp))
    (contDiffAt_real_of_complex hT) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top)]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> simp [complex_derivative_mulI (hT.differentiableAt (by simp))]

private noncomputable def hessianCoordinates {n : ℕ} (f : Coordinates n → ℝ)
    (z : Coordinates n) (ij : (Fin n × Fin 2) × (Fin n × Fin 2)) : ℝ :=
  extDeriv (conjugateDifferential f) z
    ![mulI (realCoordinateBasis n ij.2), realCoordinateBasis n ij.1]

private theorem hessianCoordinates_continuousAt {n : ℕ} {f : Coordinates n → ℝ}
    {z : Coordinates n} (h : ContDiffAt ℝ ∞ f z) :
    ContinuousAt (hessianCoordinates f) z := by
  apply continuousAt_pi.mpr
  intro ij
  have hExt : ContinuousAt (extDeriv (conjugateDifferential f)) z :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Coordinates n) ℝ).continuous.continuousAt.comp
      ((conjugateDifferential_contDiffAt h).fderiv_right (m := 0) (by simp)).continuousAt
  exact (continuous_eval_const _).continuousAt.comp hExt

end HessianChart
section Gradient

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] [MeasurableSpace M]

private theorem gradientNormSq_in_chart (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsTestFunction (n := n) v) (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    let d := fderiv ℝ (fun z => v (e.symm z)) (e x)
    gradientNormSq g v x = d (dualVector (g.metric c (e x)) d) := by
  let e := chartAt (Coordinates n) c
  let e' := chartAt (Coordinates n) x
  have hx' : x ∈ e'.source := mem_chart_source (H := Coordinates n) x
  have hz : e x ∈ e.target := e.map_source hx
  have hz' : e' x ∈ e'.target := e'.map_source hx'
  let T := e.symm.trans e'
  have hTx : e x ∈ T.source := by
    refine ⟨hz, ?_⟩
    change e.symm (e x) ∈ e'.source
    rwa [e.left_inv hx]
  have htrans : ContDiffOn ℂ ∞ T T.source := by
    let I := 𝓘(ℂ, Coordinates n)
    have h := I.contDiffOn_extendCoordChange
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) c)
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x)
    rw [I.extendCoordChange_source] at h
    have hsource : I '' T.source = T.source := Set.image_id _
    rw [hsource] at h
    exact h
  let D := fderiv ℝ T (e x)
  let F := fun z => v (e.symm z)
  let F' := fun z => v (e'.symm z)
  let d := fderiv ℝ F (e x)
  let d' := fderiv ℝ F' (e' x)
  have hD : DifferentiableAt ℝ T (e x) :=
    ((htrans.differentiableOn (by simp) (e x) hTx).differentiableAt
      (T.open_source.mem_nhds hTx)).restrictScalars ℝ
  have hTval : T (e x) = e' x := by
    change e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  have hF' : DifferentiableAt ℝ F' (e' x) :=
    ((hv.1 x).differentiableOn_one (e' x) hz').differentiableAt (e'.open_target.mem_nhds hz')
  have hcomp : F =ᶠ[nhds (e x)] F' ∘ T := by
    filter_upwards [T.open_source.mem_nhds hTx] with z hz
    change v (e.symm z) = v (e'.symm (e' (e.symm z)))
    have hz' : e.symm z ∈ e'.source := hz.2
    exact congrArg v (e'.left_inv hz').symm
  have hderiv : d = d'.comp D := by
    change fderiv ℝ F (e x) = _
    rw [hcomp.fderiv_eq, fderiv_comp _ (hTval ▸ hF') hD, hTval]
  let G := g.metric c (e x)
  let G' := g.metric x (e' x)
  have hcompat (u w : Coordinates n) : G u w = G' (D u) (D w) :=
    g.compatible c x x hx hx' u w
  have hinj : Function.Injective D := by
    intro u w huw
    by_contra hne
    have h := g.positive c (e x) hz (u - w) (sub_ne_zero.mpr hne)
    change 0 < G (u - w) (u - w) at h
    rw [hcompat, map_sub, huw, sub_self, map_zero] at h
    exact (lt_irrefl 0) h
  have hsurj : Function.Surjective D :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective D.toLinearMap from hinj)
  have hw : dualVector G' d' = D (dualVector G d) := by
    apply dualVector_unique (g.positive x (e' x) hz')
    intro u
    obtain ⟨w, rfl⟩ := hsurj u
    rw [dualVector_spec (g.symmetric x (e' x) hz') (g.positive x (e' x) hz'),
      ← hcompat, dualVector_spec (g.symmetric c (e x) hz) (g.positive c (e x) hz)]
    exact (congrFun (congrArg DFunLike.coe hderiv) w).symm
  change _ = d (dualVector G d)
  have h₀ : gradientNormSq g v x = d' (dualVector G' d') :=
    (dualVector_pairing G' d' d').symm
  rw [h₀, hw]
  exact (congrFun (congrArg DFunLike.coe hderiv) _).symm


private theorem continuous_metricMatrix {n : ℕ} : Continuous (metricMatrix (n := n)) := by
  apply continuous_matrix
  intro i j
  exact (ContinuousLinearMap.apply ℝ ℝ (realCoordinateBasis n j)).continuous.comp
    (ContinuousLinearMap.apply ℝ _ (realCoordinateBasis n i)).continuous

private theorem gradientNormSq_continuous (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsTestFunction (n := n) v) : Continuous (gradientNormSq g v) := by
  rw [continuous_iff_continuousAt]
  intro c
  let e := chartAt (Coordinates n) c
  have hc : c ∈ e.source := mem_chart_source (H := Coordinates n) c
  let A (z : Coordinates n) := metricMatrix (g.metric c z)
  let d (z : Coordinates n) := fderiv ℝ (fun z => v (e.symm z)) z
  let b := realCoordinateBasis n
  let D (z : Coordinates n) (i : Fin n × Fin 2) := d z (b i)
  let F (z : Coordinates n) := D z ⬝ᵥ (A z)⁻¹.mulVec (D z)
  have hA : ContinuousOn A e.target :=
    continuous_metricMatrix.comp_continuousOn (g.smooth c).continuousOn
  have hD : ContinuousOn D e.target := by
    apply continuousOn_pi.mpr
    intro i
    exact (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp_continuousOn
      ((hv.1 c).continuousOn_fderiv_of_isOpen e.open_target le_rfl)
  have hInv : ContinuousOn (fun z => (A z)⁻¹) e.target := by
    intro z hz
    have hdet : (A z).det ≠ 0 :=
      (metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)).det_pos.ne'
    have hI : ContinuousAt Ring.inverse (A z).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv (A z) hI).comp_continuousWithinAt (hA z hz)
  have hF : ContinuousOn F e.target := by
    have H : Continuous (fun p : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ ×
        (Fin n × Fin 2 → ℝ) => p.2 ⬝ᵥ p.1.mulVec p.2) :=
      continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
    exact H.comp_continuousOn (hInv.prodMk hD)
  apply ((hF.continuousAt (e.open_target.mem_nhds (e.map_source hc))).comp
    (e.continuousAt hc)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hc] with x hx
  exact (gradientNormSq_in_chart g hv c x hx).trans (dualVector_pairing _ _ _)

end Gradient


section HessianGlobal

open Matrix
open scoped Kronecker

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] [MeasurableSpace M]

private def IsSmoothTest (v : M → ℝ) : Prop :=
  IsTestFunction (n := n) v ∧ ∀ c : M, let e := chartAt (Coordinates n) c
    ContDiffOn ℝ ∞ (fun z => v (e.symm z)) e.target

private noncomputable def hessianBilin {n : ℕ} (f : Coordinates n → ℝ)
    (z : Coordinates n) : LinearMap.BilinForm ℝ (Coordinates n) := by
  let form := (extDeriv (conjugateDifferential f) z).toContinuousMultilinearMap.toMultilinearMap
  have h₀ (u v : Coordinates n) :
      form.toLinearMap ![0, v] 0 u = form ![u, v] := by
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> simp
  have h₁ (u v : Coordinates n) :
      form.toLinearMap ![mulI u, 0] 1 v = form ![mulI u, v] := by
    rw [MultilinearMap.toLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> simp
  refine LinearMap.mk₂ ℝ (fun u v => form ![mulI u, v]) ?_ ?_ ?_ ?_
  · intro u u' v
    simp only [← h₀, ← complexStructure_apply, map_add]
  · intro r u v
    simp only [← h₀, ← complexStructure_apply, map_smul]
  · intro u v v'
    simp only [← h₁, map_add]
  · intro r u v
    simp only [← h₁, map_smul]

private noncomputable def hessianMatrix {n : ℕ} (f : Coordinates n → ℝ) (z : Coordinates n) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  (hessianBilin f z).toMatrix (realCoordinateBasis n)

private theorem hessianMatrix_vec {n : ℕ} (f : Coordinates n → ℝ) (z : Coordinates n) :
    (hessianMatrix f z).vec = hessianCoordinates f z := by
  funext ij
  rw [hessianMatrix, Matrix.vec, LinearMap.BilinForm.toMatrix_apply]
  rfl

private noncomputable def metricBilin {n : ℕ} (G : MetricForm n) :
    LinearMap.BilinForm ℝ (Coordinates n) :=
  (ContinuousLinearMap.coeLM ℝ).comp G.toLinearMap

private noncomputable def hessianNormSq (g : KahlerMetric n M) (v : M → ℝ) (x : M) : ℝ :=
  let e := chartAt (Coordinates n) x
  tensorNormSq (metricMatrix (g.metric x (e x))) (hessianCoordinates (fun z => v (e.symm z)) (e x))

private theorem hessianNormSq_nonneg (g : KahlerMetric n M) (v : M → ℝ) (x : M) :
    0 ≤ hessianNormSq g v x := by
  let e := chartAt (Coordinates n) x
  have hx : e x ∈ e.target := e.map_source (mem_chart_source (H := Coordinates n) x)
  apply tensorNormSq_nonneg
  exact metricMatrix_posDef (g.symmetric x (e x) hx) (g.positive x (e x) hx)

private theorem hessian_chart_change (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    let e' := chartAt (Coordinates n) x
    let A := metricMatrix (g.metric c (e x))
    let B := metricMatrix (g.metric x (e' x))
    let K := hessianMatrix (fun z => v (e.symm z)) (e x)
    let K' := hessianMatrix (fun z => v (e'.symm z)) (e' x)
    ∃ P, A = Pᵀ * B * P ∧ K = Pᵀ * K' * P := by
  let e := chartAt (Coordinates n) c
  let e' := chartAt (Coordinates n) x
  have hx' : x ∈ e'.source := mem_chart_source (H := Coordinates n) x
  have hz : e x ∈ e.target := e.map_source hx
  have hz' : e' x ∈ e'.target := e'.map_source hx'
  let T := e.symm.trans e'
  have hTx : e x ∈ T.source := by
    refine ⟨hz, ?_⟩
    change e.symm (e x) ∈ e'.source
    rwa [e.left_inv hx]
  have htrans : ContDiffOn ℂ ∞ T T.source := by
    let I := 𝓘(ℂ, Coordinates n)
    have h := I.contDiffOn_extendCoordChange
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) c)
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x)
    rw [I.extendCoordChange_source] at h
    have hsource : I '' T.source = T.source := Set.image_id _
    rw [hsource] at h
    exact h
  have hTval : T (e x) = e' x := by
    change e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  let F := fun z => v (e.symm z)
  let F' := fun z => v (e'.symm z)
  have hcomp : F =ᶠ[nhds (e x)] F' ∘ T := by
    filter_upwards [T.open_source.mem_nhds hTx] with z hz
    change v (e.symm z) = v (e'.symm (e' (e.symm z)))
    have hz' : e.symm z ∈ e'.source := hz.2
    exact congrArg v (e'.left_inv hz').symm
  let D := (fderiv ℝ T (e x)).toLinearMap
  let b := realCoordinateBasis n
  let P := LinearMap.toMatrix b b D
  let A := metricMatrix (g.metric c (e x))
  let B := metricMatrix (g.metric x (e' x))
  let H := hessianBilin F (e x)
  let H' := hessianBilin F' (e' x)
  have hG : metricBilin (g.metric c (e x)) = (metricBilin (g.metric x (e' x))).comp D D := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    exact g.compatible c x x hx hx' u w
  have hmat (G : MetricForm n) : (metricBilin G).toMatrix b = metricMatrix G := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hA : A = Pᵀ * B * P := by
    dsimp only [A, B]
    rw [← hmat, ← hmat, hG, LinearMap.BilinForm.toMatrix_comp b b]
  have hH : H = H'.comp D D := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    have h := conjugateHessian_pullback (htrans.contDiffAt (T.open_source.mem_nhds hTx))
      (hTval ▸ (hv.2 x).contDiffAt (e'.open_target.mem_nhds hz')) hcomp u w
    rw [hTval] at h
    exact h
  refine ⟨P, hA, ?_⟩
  change H.toMatrix b = Pᵀ * H'.toMatrix b * P
  rw [hH, LinearMap.BilinForm.toMatrix_comp b b]

private theorem hessianNormSq_in_chart (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    hessianNormSq g v x = tensorNormSq (metricMatrix (g.metric c (e x)))
      (hessianCoordinates (fun z => v (e.symm z)) (e x)) := by
  let e := chartAt (Coordinates n) c
  let e' := chartAt (Coordinates n) x
  obtain ⟨P, hA, hK⟩ := hessian_chart_change g hv c x hx
  have hz : e x ∈ e.target := e.map_source hx
  have hpd := metricMatrix_posDef (g.symmetric c (e x) hz) (g.positive c (e x) hz)
  change tensorNormSq (metricMatrix (g.metric x (e' x))) (hessianCoordinates _ _) =
    tensorNormSq (metricMatrix (g.metric c (e x))) (hessianCoordinates _ _)
  rw [← hessianMatrix_vec, ← hessianMatrix_vec, hK]
  let K' := hessianMatrix (fun z => v (e'.symm z)) (e' x)
  change tensorNormSq _ K'.vec = tensorNormSq _ (Pᵀ * K' * P).vec
  have hvec := Matrix.kronecker_mulVec_vec (A := Pᵀ) (X := K') (B := Pᵀ)
  rw [Matrix.transpose_transpose] at hvec
  rw [← hvec, tensorNormSq_congr hpd hA]

private theorem hessianNormSq_continuous (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) : Continuous (hessianNormSq g v) := by
  rw [continuous_iff_continuousAt]
  intro c
  let e := chartAt (Coordinates n) c
  have hc : c ∈ e.source := mem_chart_source (H := Coordinates n) c
  let A (z : Coordinates n) := metricMatrix (g.metric c z)
  let K := hessianCoordinates (fun z => v (e.symm z))
  let F (z : Coordinates n) := tensorNormSq (A z) (K z)
  have hA : ContinuousOn A e.target :=
    continuous_metricMatrix.comp_continuousOn (g.smooth c).continuousOn
  have hK : ContinuousOn K e.target := by
    intro z hz
    exact (hessianCoordinates_continuousAt ((hv.2 c).contDiffAt
      (e.open_target.mem_nhds hz))).continuousWithinAt
  have hInv : ContinuousOn (fun z => (A z)⁻¹) e.target := by
    intro z hz
    have hdet : (A z).det ≠ 0 :=
      (metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)).det_pos.ne'
    have hI : ContinuousAt Ring.inverse (A z).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv (A z) hI).comp_continuousWithinAt (hA z hz)
  have hF : ContinuousOn F e.target := by
    let I := Fin n × Fin 2
    have hQ : Continuous (fun B : Matrix I I ℝ => B ⊗ₖ B) := by
      apply continuous_matrix
      rintro ⟨i, j⟩ ⟨k, l⟩
      exact (continuous_id.matrix_elem i k).mul (continuous_id.matrix_elem j l)
    have H : Continuous (fun p : Matrix I I ℝ × (I × I → ℝ) =>
        p.2 ⬝ᵥ (p.1 ⊗ₖ p.1).mulVec p.2) :=
      continuous_snd.dotProduct ((hQ.comp continuous_fst).matrix_mulVec continuous_snd)
    exact H.comp_continuousOn (hInv.prodMk hK)
  apply ((hF.continuousAt (e.open_target.mem_nhds (e.map_source hc))).comp
    (e.continuousAt hc)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hc] with x hx
  exact hessianNormSq_in_chart g hv c x hx

private noncomputable def negativeLaplacian (g : KahlerMetric n M) (v : M → ℝ) (x : M) : ℝ :=
  let e := chartAt (Coordinates n) x
  let A := metricMatrix (g.metric x (e x))
  let K := hessianMatrix (fun z => v (e.symm z)) (e x)
  (-(A⁻¹ * K).trace) / 2

private theorem negativeLaplacian_in_chart (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    let A := metricMatrix (g.metric c (e x))
    let K := hessianMatrix (fun z => v (e.symm z)) (e x)
    negativeLaplacian g v x = -(A⁻¹ * K).trace / 2 := by
  let e := chartAt (Coordinates n) c
  let e' := chartAt (Coordinates n) x
  let A := metricMatrix (g.metric c (e x))
  let B := metricMatrix (g.metric x (e' x))
  let K := hessianMatrix (fun z => v (e.symm z)) (e x)
  let K' := hessianMatrix (fun z => v (e'.symm z)) (e' x)
  obtain ⟨P, hA, hK⟩ := hessian_chart_change g hv c x hx
  have hz : e x ∈ e.target := e.map_source hx
  have hp := inv_congr_cancel
    (metricMatrix_posDef (g.symmetric c (e x) hz) (g.positive c (e x) hz)) hA
  change -(B⁻¹ * K').trace / 2 = -(A⁻¹ * K).trace / 2
  change K = Pᵀ * K' * P at hK
  change P * A⁻¹ * Pᵀ = B⁻¹ at hp
  rw [hK, ← hp]
  have htrace : ((P * A⁻¹ * Pᵀ) * K').trace = (A⁻¹ * (Pᵀ * K' * P)).trace := by
    calc
      _ = (P * ((A⁻¹ * Pᵀ) * K')).trace := by simp only [Matrix.mul_assoc]
      _ = (((A⁻¹ * Pᵀ) * K') * P).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [htrace]

private theorem negativeLaplacian_continuous (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) : Continuous (negativeLaplacian g v) := by
  rw [continuous_iff_continuousAt]
  intro c
  let e := chartAt (Coordinates n) c
  have hc : c ∈ e.source := mem_chart_source (H := Coordinates n) c
  let A (z : Coordinates n) := metricMatrix (g.metric c z)
  let f := fun z => v (e.symm z)
  let K := hessianMatrix f
  let F (z : Coordinates n) := -((A z)⁻¹ * K z).trace / 2
  have hA : ContinuousOn A e.target :=
    continuous_metricMatrix.comp_continuousOn (g.smooth c).continuousOn
  have hK : ContinuousOn K e.target := by
    change ContinuousOn (fun z => (K z : (Fin n × Fin 2) → (Fin n × Fin 2) → ℝ)) e.target
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j z hz => ?_
    have h := hessianCoordinates_continuousAt ((hv.2 c).contDiffAt
      (e.open_target.mem_nhds hz))
    have h' := (continuous_apply (j, i)).continuousAt.comp h
    change ContinuousWithinAt (fun z => K z i j) e.target z
    simpa only [Function.comp_def, ← hessianMatrix_vec, Matrix.vec] using h'.continuousWithinAt
  have hInv : ContinuousOn (fun z => (A z)⁻¹) e.target := by
    intro z hz
    have hdet : (A z).det ≠ 0 :=
      (metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)).det_pos.ne'
    have hI : ContinuousAt Ring.inverse (A z).det := by
      rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
      exact continuousAt_inv₀ hdet
    exact (continuousAt_matrix_inv (A z) hI).comp_continuousWithinAt (hA z hz)
  have htr : ContinuousOn (fun z => ((A z)⁻¹ * K z).trace) e.target := by
    change ContinuousOn (fun z => ∑ i, ∑ j, ((A z)⁻¹) i j * K z j i) e.target
    refine continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ => ?_
    exact ((continuous_id.matrix_elem i j).comp_continuousOn hInv).mul
      ((continuous_id.matrix_elem j i).comp_continuousOn hK)
  have hF : ContinuousOn F e.target := htr.neg.div_const 2
  apply ((hF.continuousAt (e.open_target.mem_nhds (e.map_source hc))).comp
    (e.continuousAt hc)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hc] with x hx
  exact negativeLaplacian_in_chart g hv c x hx

end HessianGlobal

section Charts

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [MeasurableSpace M] [BorelSpace M]

private noncomputable def chartDensity (g : KahlerMetric n M) (c : M) (z : Coordinates n) :
    ENNReal :=
  ENNReal.ofReal ((n.factorial : ℝ) * Real.sqrt (metricMatrix (g.metric c z)).det)

private theorem chartDensity_pos (g : KahlerMetric n M) {c : M} {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) c).target) : 0 < chartDensity g c z := by
  exact ENNReal.ofReal_pos.mpr (mul_pos (by exact_mod_cast Nat.factorial_pos n)
    (Real.sqrt_pos_of_pos (metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)).det_pos))

private theorem chartDensity_continuousOn (g : KahlerMetric n M) (c : M) :
    ContinuousOn (chartDensity g c) (chartAt (Coordinates n) c).target := by
  unfold chartDensity
  exact ENNReal.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      ((by fun_prop : Continuous fun A : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ => A.det).comp_continuousOn (continuous_metricMatrix.comp_continuousOn (g.smooth c).continuousOn))))

private theorem chart_preimage_image_inter {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : OpenPartialHomeomorph X Y) {s : Set X} (hs : s ⊆ e.source) :
    (e ⁻¹' (e '' s)) ∩ e.source = s := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hxy⟩, hx⟩
    exact e.injOn (hs hy) hx hxy ▸ hy
  · intro hx
    exact ⟨mem_image_of_mem e hx, hs hx⟩

private theorem topWedge_openPos (g : KahlerMetric n M) :
    Measure.IsOpenPosMeasure g.topWedge := by
  refine ⟨?_⟩
  intro U hU hne hzero
  obtain ⟨x, hx⟩ := hne
  let e := chartAt (Coordinates n) x
  have hxs : x ∈ e.source := mem_chart_source (H := Coordinates n) x
  let S := e '' (U ∩ e.source)
  have hS : IsOpen S := e.isOpen_image_of_subset_source (hU.inter e.open_source) inter_subset_right
  have hSt : S ⊆ e.target := by
    rintro z ⟨y, hy, rfl⟩
    exact e.map_source hy.2
  let ρ : Measure (Coordinates n) := volume.restrict e.target
  have hden : (ρ.withDensity (chartDensity g x)) S = 0 := by
    have hchart : Measure.map e (g.topWedge.restrict e.source) =
        ρ.withDensity (chartDensity g x) := g.topWedge_in_chart x
    rw [← hchart]
    rw [Measure.map_apply_of_aemeasurable
      (e.continuousOn.aemeasurable e.open_source.measurableSet) hS.measurableSet]
    rw [Measure.restrict_apply' e.open_source.measurableSet,
      chart_preimage_image_inter e inter_subset_right]
    exact measure_mono_null inter_subset_left hzero
  have hρ : ρ ({z | chartDensity g x z ≠ 0} ∩ S) = 0 :=
    (withDensity_apply_eq_zero' ((chartDensity_continuousOn g x).aemeasurable
      e.open_target.measurableSet)).mp hden
  have hsub : S ⊆ {z | chartDensity g x z ≠ 0} ∩ S :=
    fun z hz => ⟨(chartDensity_pos g (hSt hz)).ne', hz⟩
  have hvol : volume S = 0 := by
    have hs0 := measure_mono_null hsub hρ
    simpa [ρ, Measure.restrict_apply hS.measurableSet, inter_eq_left.mpr hSt] using hs0
  exact (hS.measure_ne_zero volume ⟨e x, mem_image_of_mem e ⟨hx, hxs⟩⟩) hvol


private theorem chartImage_measurable (c : M) {s : Set M} (hs : MeasurableSet s)
    (hsub : s ⊆ (chartAt (Coordinates n) c).source) :
    MeasurableSet (chartAt (Coordinates n) c '' s) := by
  classical
  let e := chartAt (Coordinates n) c
  let f := e.target.piecewise e.symm (fun _ => c)
  have hf : Measurable f :=
    e.symm.continuousOn.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have h : e.target ∩ (e.symm ⁻¹' s) = e.target ∩ (f ⁻¹' s) := by
    ext z
    by_cases hz : z ∈ e.target <;> simp [f, hz]
  rw [e.image_eq_target_inter_inv_preimage hsub, h]
  exact e.open_target.measurableSet.inter (hf hs)

private theorem measure_le_of_chart_restrict_le [CompactSpace M] {μ ν : Measure M}
    (hle : ∀ c : M, μ.restrict (chartAt (Coordinates n) c).source ≤
      ν.restrict (chartAt (Coordinates n) c).source) : μ ≤ ν := by
  classical
  let V (c : M) := (chartAt (Coordinates n) c).source
  have hV (c : M) : IsOpen (V c) := (chartAt (Coordinates n) c).open_source
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source (H := Coordinates n) x⟩)
  have hfinite (J : Finset M) :
      μ.restrict (⋃ c ∈ J, V c) ≤ ν.restrict (⋃ c ∈ J, V c) := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert c J hc ih =>
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      rw [← Measure.restrict_inter_add_sdiff (μ := μ)
          (V c ∪ ⋃ x ∈ J, V x) (hV c).measurableSet,
        ← Measure.restrict_inter_add_sdiff (μ := ν)
          (V c ∪ ⋃ x ∈ J, V x) (hV c).measurableSet,
        union_inter_cancel_left, union_sdiff_left]
      apply add_le_add (hle c)
      simpa only [sdiff_eq_compl_inter, Measure.restrict_restrict (hV c).measurableSet.compl]
        using Measure.restrict_mono_measure ih (V c)ᶜ
  have hcover : (⋃ c ∈ F, V c) = univ := eq_univ_of_univ_subset hF
  simpa only [hcover, Measure.restrict_univ] using hfinite F

private theorem chart_restrict_le_of_map_le (c : M) (μ ν : Measure M)
    (h : let e := chartAt (Coordinates n) c
      Measure.map e (μ.restrict e.source) ≤ Measure.map e (ν.restrict e.source)) :
    let e := chartAt (Coordinates n) c
    μ.restrict e.source ≤ ν.restrict e.source := by
  let e := chartAt (Coordinates n) c
  apply Measure.le_iff.mpr
  intro B hB
  let S := e '' (B ∩ e.source)
  have hS : MeasurableSet S :=
    chartImage_measurable c (hB.inter e.open_source.measurableSet) inter_subset_right
  have heval (k : Measure M) :
      (Measure.map e (k.restrict e.source)) S = (k.restrict e.source) B := by
    rw [Measure.map_apply_of_aemeasurable
      (e.continuousOn.aemeasurable e.open_source.measurableSet) hS,
      Measure.restrict_apply' e.open_source.measurableSet,
      Measure.restrict_apply hB, chart_preimage_image_inter e inter_subset_right]
  change Measure.map e (μ.restrict e.source) ≤ Measure.map e (ν.restrict e.source) at h
  have hle := h S
  rw [heval μ, heval ν] at hle
  exact hle

private theorem topWedge_le_of_chartDensity_le [CompactSpace M] (g g' : KahlerMetric n M)
    {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (h : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, chartDensity g' c z ≤ r * chartDensity g c z) :
    g'.topWedge ≤ r • g.topWedge := by
  apply measure_le_of_chart_restrict_le (n := n)
  intro c
  let e := chartAt (Coordinates n) c
  let ρ : Measure (Coordinates n) := volume.restrict e.target
  apply chart_restrict_le_of_map_le c
  have hle : ρ.withDensity (chartDensity g' c) ≤ r • (ρ.withDensity (chartDensity g c)) := by
    rw [← withDensity_smul' r (chartDensity g c) hr]
    exact withDensity_mono ((ae_restrict_mem e.open_target.measurableSet).mono (h c))
  have hchart (k : KahlerMetric n M) : Measure.map e (k.topWedge.restrict e.source) =
      ρ.withDensity (chartDensity k c) := k.topWedge_in_chart c
  change Measure.map e (g'.topWedge.restrict e.source) ≤
    Measure.map e ((r • g.topWedge).restrict e.source)
  rw [Measure.restrict_smul, Measure.map_smul, hchart, hchart]
  exact hle

private theorem topWedge_le_of_metric_le [CompactSpace M] (g g' : KahlerMetric n M)
    (h : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u,
      g'.metric c z u u ≤ 2 * g.metric c z u u) :
    g'.topWedge ≤ ENNReal.ofReal ((2 : ℝ) ^ n) • g.topWedge := by
  apply topWedge_le_of_chartDensity_le g g' ENNReal.ofReal_ne_top
  intro c z hz
  let A := g'.metric c z
  let B := g.metric c z
  have hA := metricMatrix_posDef (g'.symmetric c z hz) (g'.positive c z hz)
  have hAB : (metricMatrix ((2 : ℝ) • B) - metricMatrix A).PosSemidef :=
    metricMatrix_sub_posSemidef (g'.symmetric c z hz)
      (fun u v => by
        change (2 : ℝ) * g.metric c z u v = 2 * g.metric c z v u
        rw [g.symmetric c z hz u v])
      (fun u => h c z hz u)
  have hdet := Real.sqrt_le_sqrt (det_mono_of_posDef hA hAB)
  rw [sqrt_det_metricMatrix_smul 2 (by positivity) B] at hdet
  unfold chartDensity
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (n.factorial : ℝ) * ((2 : ℝ) ^ n * Real.sqrt (metricMatrix B).det) :=
      mul_le_mul_of_nonneg_left hdet (by positivity)
    _ = _ := by ring

end Charts



section EnergyComparison

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private noncomputable def energyMeasure (g : KahlerMetric n M) (v : M → ℝ) : Measure M :=
  g.topWedge.withDensity (fun x => ENNReal.ofReal (gradientNormSq g v x))

private theorem weightedMeasure_in_chart (g : KahlerMetric n M) [IsProbabilityMeasure g.topWedge]
    (f : M → ℝ) (hf₀ : Continuous f) (c : M) :
    let e := chartAt (Coordinates n) c
    let ρ : Measure (Coordinates n) := volume.restrict e.target
    Measure.map e ((g.topWedge.withDensity (fun x => ENNReal.ofReal (f x))).restrict e.source) =
      ρ.withDensity (fun z => chartDensity g c z * ENNReal.ofReal (f (e.symm z))) := by
  let e := chartAt (Coordinates n) c
  let ρ : Measure (Coordinates n) := volume.restrict e.target
  let w := fun x => ENNReal.ofReal (f x)
  let F := w ∘ e.symm
  let μ := g.topWedge.restrict e.source
  have hf : Continuous w := ENNReal.continuous_ofReal.comp hf₀
  have hF : AEMeasurable F ρ :=
    (hf.comp_continuousOn e.symm.continuousOn).aemeasurable e.open_target.measurableSet
  have hd : AEMeasurable (chartDensity g c) ρ :=
    (chartDensity_continuousOn g c).aemeasurable e.open_target.measurableSet
  have he : AEMeasurable e μ :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have hm : Measure.map e μ = ρ.withDensity (chartDensity g c) := g.topWedge_in_chart c
  change Measure.map e ((g.topWedge.withDensity (fun x => ENNReal.ofReal (f x))).restrict e.source) =
    ρ.withDensity (chartDensity g c * F)
  rw [restrict_withDensity e.open_source.measurableSet]
  change Measure.map e (μ.withDensity w) = _
  ext B hB
  rw [Measure.map_apply_of_aemeasurable (he.mono' (withDensity_absolutelyContinuous μ w)) hB,
    withDensity_apply', withDensity_apply _ hB,
    ← setLIntegral_withDensity_eq_lintegral_mul₀' hd
      (hF.mono' (withDensity_absolutelyContinuous ρ (chartDensity g c))) hB,
    ← hm, Measure.restrict_map_of_aemeasurable he hB]
  rw [lintegral_map' _ he.restrict]
  · apply lintegral_congr_ae
    have hsource : ∀ᵐ x ∂μ.restrict (e ⁻¹' B), x ∈ e.source :=
      ae_restrict_of_ae (ae_restrict_mem e.open_source.measurableSet)
    exact hsource.mono fun x hx => (congrArg w (e.left_inv hx)).symm
  · rw [← Measure.restrict_map_of_aemeasurable he hB, hm]
    exact (hF.mono' (withDensity_absolutelyContinuous ρ (chartDensity g c))).restrict

private theorem energyMeasure_in_chart (g : KahlerMetric n M) [IsProbabilityMeasure g.topWedge]
    {v : M → ℝ} (hv : IsTestFunction (n := n) v) (c : M) :
    let e := chartAt (Coordinates n) c
    let ρ : Measure (Coordinates n) := volume.restrict e.target
    Measure.map e ((energyMeasure g v).restrict e.source) =
      ρ.withDensity (fun z => chartDensity g c z * ENNReal.ofReal (gradientNormSq g v (e.symm z))) :=
  weightedMeasure_in_chart g _ (gradientNormSq_continuous g hv) c

private theorem energyMeasure_le {n : ℕ} (hn : 0 < n) {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
    [MeasurableSpace M] [BorelSpace M] (g g' : KahlerMetric n M)
    [IsProbabilityMeasure g.topWedge] [IsProbabilityMeasure g'.topWedge] {v : M → ℝ}
    (hv : IsTestFunction (n := n) v)
    (h : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u,
      (1 / 2 : ℝ) * g.metric c z u u ≤ g'.metric c z u u) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ (n - 1)) • energyMeasure g v ≤ energyMeasure g' v := by
  let a : ℝ := (1 / 2 : ℝ) ^ (n - 1)
  apply measure_le_of_chart_restrict_le (n := n)
  intro c
  let e := chartAt (Coordinates n) c
  let ρ : Measure (Coordinates n) := volume.restrict e.target
  apply chart_restrict_le_of_map_le c
  change Measure.map e ((ENNReal.ofReal a • energyMeasure g v).restrict e.source) ≤
    Measure.map e ((energyMeasure g' v).restrict e.source)
  rw [Measure.restrict_smul, Measure.map_smul, energyMeasure_in_chart g hv c,
    energyMeasure_in_chart g' hv c, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) e.open_target.measurableSet] with z hz
  have hx : e.symm z ∈ e.source := e.map_target hz
  have heq (k : KahlerMetric n M) :
      gradientNormSq k v (e.symm z) =
        let d := fderiv ℝ (fun z => v (e.symm z)) z
        d (dualVector (k.metric c z) d) := by
    have h := gradientNormSq_in_chart k hv c (e.symm z) hx
    dsimp only at h
    rw [e.right_inv hz] at h
    exact h
  have hnonneg (k : KahlerMetric n M) : 0 ≤ gradientNormSq k v (e.symm z) :=
    gradientNormSq_nonneg k v (e.symm z)
  have hweighted := weightedDual_lower hn
    (g.symmetric c z hz) (g.positive c z hz) (g.hermitian c z hz)
    (g'.symmetric c z hz) (g'.positive c z hz) (g'.hermitian c z hz) (h c z hz)
    (fderiv ℝ (fun z => v (e.symm z)) z)
  rw [← heq g, ← heq g'] at hweighted
  have hweighted' := mul_le_mul_of_nonneg_left hweighted
    (show 0 ≤ (n.factorial : ℝ) by positivity)
  change ENNReal.ofReal a *
      (chartDensity g c z * ENNReal.ofReal (gradientNormSq g v (e.symm z))) ≤
      chartDensity g' c z * ENNReal.ofReal (gradientNormSq g' v (e.symm z))
  unfold chartDensity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert hweighted' using 1 <;> (first | rfl | ring)

private theorem energy_integral_le (hn : 0 < n) (g g' : KahlerMetric n M)
    [IsProbabilityMeasure g.topWedge] [IsProbabilityMeasure g'.topWedge] {v : M → ℝ}
    (hv : IsTestFunction (n := n) v)
    (h : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u,
      (1 / 2 : ℝ) * g.metric c z u u ≤ g'.metric c z u u) :
    (1 / 2 : ℝ) ^ (n - 1) * (∫ x, gradientNormSq g v x ∂g.topWedge) ≤
      ∫ x, gradientNormSq g' v x ∂g'.topWedge := by
  let a : ℝ := (1 / 2 : ℝ) ^ (n - 1)
  have hnonneg (k : KahlerMetric n M) : 0 ≤ᵐ[k.topWedge] gradientNormSq k v :=
    Filter.Eventually.of_forall (gradientNormSq_nonneg k v)
  have hcont (k : KahlerMetric n M) := gradientNormSq_continuous k hv
  have hmeas (k : KahlerMetric n M) := (hcont k).measurable.aestronglyMeasurable (μ := k.topWedge)
  have hfinite : (∫⁻ x, ENNReal.ofReal (gradientNormSq g' v x) ∂g'.topWedge) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hmeas g') (hnonneg g')).mpr
      ((hcont g').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hle := energyMeasure_le hn g g' hv h univ
  simp only [energyMeasure, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hle
  have hreal := ENNReal.toReal_mono hfinite hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ a by positivity),
    ← integral_eq_lintegral_of_nonneg_ae (hnonneg g) (hmeas g),
    ← integral_eq_lintegral_of_nonneg_ae (hnonneg g') (hmeas g')] at hreal
  exact hreal

end EnergyComparison

section HessianComparison

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

open Matrix
open scoped Kronecker

private noncomputable def hessianMeasure (g : KahlerMetric n M) (v : M → ℝ) : Measure M :=
  g.topWedge.withDensity (fun x => ENNReal.ofReal (hessianNormSq g v x))

private theorem hessianMeasure_le {n : ℕ} (hn : 0 < n) {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
    [MeasurableSpace M] [BorelSpace M] (g g' : KahlerMetric n M)
    [IsProbabilityMeasure g.topWedge] [IsProbabilityMeasure g'.topWedge] {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v)
    (h : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u,
      (1 / 2 : ℝ) * g.metric c z u u ≤ g'.metric c z u u ∧
      g'.metric c z u u ≤ 2 * g.metric c z u u) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) • hessianMeasure g v ≤ hessianMeasure g' v := by
  let a : ℝ := (1 / 2 : ℝ) ^ n
  apply measure_le_of_chart_restrict_le (n := n)
  intro c
  let e := chartAt (Coordinates n) c
  let ρ : Measure (Coordinates n) := volume.restrict e.target
  apply chart_restrict_le_of_map_le c
  change Measure.map e ((ENNReal.ofReal a • hessianMeasure g v).restrict e.source) ≤
    Measure.map e ((hessianMeasure g' v).restrict e.source)
  unfold hessianMeasure
  rw [Measure.restrict_smul, Measure.map_smul,
    weightedMeasure_in_chart g _ (hessianNormSq_continuous g hv) c,
    weightedMeasure_in_chart g' _ (hessianNormSq_continuous g' hv) c, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) e.open_target.measurableSet] with z hz
  have hx : e.symm z ∈ e.source := e.map_target hz
  let K := hessianCoordinates (fun z => v (e.symm z)) z
  let A := metricMatrix (g.metric c z)
  let B := metricMatrix (g'.metric c z)
  have heq (k : KahlerMetric n M) :
      hessianNormSq k v (e.symm z) = tensorNormSq (metricMatrix (k.metric c z)) K := by
    have h := hessianNormSq_in_chart k hv c (e.symm z) hx
    dsimp only at h
    rw [e.right_inv hz] at h
    exact h
  have hweighted : a * (Real.sqrt A.det * tensorNormSq A K) ≤
      Real.sqrt B.det * tensorNormSq B K := by
    have hps := weighted_tensor_lower hn
      (g.symmetric c z hz) (g.positive c z hz) (g.hermitian c z hz)
      (g'.symmetric c z hz) (g'.positive c z hz) (g'.hermitian c z hz) (h c z hz)
    change (Real.sqrt B.det • (B⁻¹ ⊗ₖ B⁻¹) -
      (a * Real.sqrt A.det) • (A⁻¹ ⊗ₖ A⁻¹)).PosSemidef at hps
    have hK := hps.dotProduct_mulVec_nonneg K
    unfold tensorNormSq
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, mul_assoc] at hK
    exact sub_nonneg.mp hK
  change a * (Real.sqrt A.det * tensorNormSq (metricMatrix (g.metric c z)) K) ≤
      Real.sqrt B.det * tensorNormSq (metricMatrix (g'.metric c z)) K at hweighted
  rw [← heq g, ← heq g'] at hweighted
  have hweighted' := mul_le_mul_of_nonneg_left hweighted
    (show 0 ≤ (n.factorial : ℝ) by positivity)
  change ENNReal.ofReal a *
      (chartDensity g c z * ENNReal.ofReal (hessianNormSq g v (e.symm z))) ≤
      chartDensity g' c z * ENNReal.ofReal (hessianNormSq g' v (e.symm z))
  unfold chartDensity
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  convert hweighted' using 1 <;> (first | rfl | ring)

private theorem hessian_integral_le (hn : 0 < n) (g g' : KahlerMetric n M)
    [IsProbabilityMeasure g.topWedge] [IsProbabilityMeasure g'.topWedge] {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v)
    (h : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u,
      (1 / 2 : ℝ) * g.metric c z u u ≤ g'.metric c z u u ∧
      g'.metric c z u u ≤ 2 * g.metric c z u u) :
    (1 / 2 : ℝ) ^ n * (∫ x, hessianNormSq g v x ∂g.topWedge) ≤
      ∫ x, hessianNormSq g' v x ∂g'.topWedge := by
  let a : ℝ := (1 / 2 : ℝ) ^ n
  have hnonneg (k : KahlerMetric n M) : 0 ≤ᵐ[k.topWedge] hessianNormSq k v :=
    Filter.Eventually.of_forall (hessianNormSq_nonneg k v)
  have hcont (k : KahlerMetric n M) := hessianNormSq_continuous k hv
  have hmeas (k : KahlerMetric n M) := (hcont k).measurable.aestronglyMeasurable (μ := k.topWedge)
  have hfinite : (∫⁻ x, ENNReal.ofReal (hessianNormSq g' v x) ∂g'.topWedge) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable (hmeas g') (hnonneg g')).mpr
      ((hcont g').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hle := hessianMeasure_le hn g g' hv h univ
  simp only [hessianMeasure, Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hle
  have hreal := ENNReal.toReal_mono hfinite hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ a by positivity),
    ← integral_eq_lintegral_of_nonneg_ae (hnonneg g) (hmeas g),
    ← integral_eq_lintegral_of_nonneg_ae (hnonneg g') (hmeas g')] at hreal
  exact hreal

end HessianComparison
section Variational

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [MeasurableSpace M] [BorelSpace M]

private theorem firstEigenvalue_eq_variance (g : KahlerMetric n M) [IsProbabilityMeasure g.topWedge] :
    firstEigenvalue g = sInf {q |
      ∃ v : M → ℝ, IsTestFunction (n := n) v ∧
        q = (∫ x, gradientNormSq g v x ∂g.topWedge) / variance v g.topWedge} := by
  unfold firstEigenvalue
  congr 1
  ext q
  simp only [mem_setOf_eq]
  constructor <;> rintro ⟨v, hv, hq⟩ <;> refine ⟨v, hv, ?_⟩
  all_goals
    have hmem : MemLp v 2 g.topWedge :=
      (test_continuous hv).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa only [variance_eq_sub hmem, Pi.pow_apply] using hq

private theorem eigenvalue_compare_of_integrals (g g' : KahlerMetric n M)
    (hvol : g.topWedge univ = 1) (hvol' : g'.topWedge univ = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b)
    (hmeasure : g'.topWedge ≤ ENNReal.ofReal b • g.topWedge)
    (henergy : ∀ v : M → ℝ, IsTestFunction (n := n) v →
      a * (∫ x, gradientNormSq g v x ∂g.topWedge) ≤
        ∫ x, gradientNormSq g' v x ∂g'.topWedge) :
    a / b * firstEigenvalue g ≤ firstEigenvalue g' := by
  letI : IsProbabilityMeasure g.topWedge := ⟨hvol⟩
  letI : IsProbabilityMeasure g'.topWedge := ⟨hvol'⟩
  letI : Measure.IsOpenPosMeasure g.topWedge := topWedge_openPos g
  letI : Measure.IsOpenPosMeasure g'.topWedge := topWedge_openPos g'
  rw [firstEigenvalue_eq_variance g, firstEigenvalue_eq_variance g']
  exact infimum_quotient_compare ha hb
    (fun v _ => integral_nonneg (gradientNormSq_nonneg g v))
    (fun _ hv => test_variance_pos g.topWedge hv)
    (fun _ hv => test_variance_pos g'.topWedge hv)
    henergy
    (fun _ hv => centeredVariance_le hb.le hmeasure (test_continuous hv))


private theorem firstEigenvalue_nonneg (g : KahlerMetric n M)
    (hvol : g.topWedge univ = 1) : 0 ≤ firstEigenvalue g := by
  letI : IsProbabilityMeasure g.topWedge := ⟨hvol⟩
  rw [firstEigenvalue_eq_variance g]
  apply Real.sInf_nonneg
  rintro q ⟨v, hv, rfl⟩
  exact div_nonneg (integral_nonneg (gradientNormSq_nonneg g v)) (variance_nonneg _ _)

private theorem eigenvalue_compare_weak [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
    (hn : 0 < n) (g g' : KahlerMetric n M)
    (hvol : g.topWedge univ = 1) (hvol' : g'.topWedge univ = 1)
    (hle : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u,
      (1 / 2 : ℝ) * g.metric c z u u ≤ g'.metric c z u u ∧
      g'.metric c z u u ≤ 2 * g.metric c z u u) :
    (1 / 2 : ℝ) ^ (2 * n - 1) * firstEigenvalue g ≤ firstEigenvalue g' := by
  letI : IsProbabilityMeasure g.topWedge := ⟨hvol⟩
  letI : IsProbabilityMeasure g'.topWedge := ⟨hvol'⟩
  have hμ := topWedge_le_of_metric_le g g' (fun c z hz u => (hle c z hz u).2)
  have h := eigenvalue_compare_of_integrals g g' hvol hvol'
    (show 0 ≤ (1 / 2 : ℝ) ^ (n - 1) by positivity)
    (show 0 < (2 : ℝ) ^ n by positivity) hμ
    (fun v hv => energy_integral_le hn g g' hv (fun c z hz u => (hle c z hz u).1))
  rw [show (1 / 2 : ℝ) ^ (n - 1) / 2 ^ n =
      (1 / 2 : ℝ) ^ (2 * n - 1) by
    rw [show 2 * n - 1 = (n - 1) + n by omega, pow_add]
    simp only [one_div, one_mul, div_eq_mul_inv, ← inv_pow]] at h
  exact h

end Variational


section ChartIntegration

open Matrix
open scoped Matrix.Norms.Elementwise

section RealPartition

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]

private theorem isManifold_real : IsManifold (𝓘(ℝ, Coordinates n)) ∞ M := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  let I := 𝓘(ℂ, Coordinates n)
  let T := e.symm.trans e'
  have ht : ContDiffOn ℂ ∞ T T.source := by
    have h := I.contDiffOn_extendCoordChange
      (IsManifold.subset_maximalAtlas (I := I) (n := ∞) he)
      (IsManifold.subset_maximalAtlas (I := I) (n := ∞) he')
    rw [I.extendCoordChange_source] at h
    have hs : I '' T.source = T.source := Set.image_id _
    rw [hs] at h
    exact h
  change ContDiffOn ℝ ∞ (id ∘ T ∘ id) (id ⁻¹' T.source ∩ range id)
  simp only [Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id, Set.inter_univ]
  intro z hz
  exact (contDiffAt_real_of_complex (ht.contDiffAt (T.open_source.mem_nhds hz))).contDiffWithinAt

private theorem finite_smooth_chart_partition [T2Space M] [CompactSpace M] :
    ∃ (S : Finset M) (ρ : M → M → ℝ), (∀ i, tsupport (ρ i) ⊆ (chartAt (Coordinates n) i).source) ∧
      (∀ i c : M, ContDiffOn ℝ ∞ (fun z => ρ i ((chartAt (Coordinates n) c).symm z))
        (chartAt (Coordinates n) c).target) ∧ (∀ x, ∑ i ∈ S, ρ i x = 1) := by
  classical
  let I := 𝓘(ℝ, Coordinates n)
  letI : IsManifold I ∞ M := isManifold_real
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source I M
  let active := {i : M | (Function.support (ρ i)).Nonempty}
  have hfin : active.Finite := ρ.locallyFinite'.finite_nonempty_of_compact
  refine ⟨hfin.toFinset, fun i x => ρ i x, hρ, ?_, ?_⟩
  · intro i c
    exact (((ρ i).contMDiff).comp_contMDiffOn
      (contMDiffOn_chart_symm (I := I) (x := c))).contDiffOn
  · intro x
    rw [← finsum_eq_sum_of_support_subset]
    · exact ρ.sum_eq_one (mem_univ x)
    · intro i hi
      exact hfin.mem_toFinset.mpr ⟨x, hi⟩

end RealPartition

private theorem integral_directionalDerivative_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {f : E → ℝ} (hd : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : E) :
    ∫ x, fderiv ℝ f x v ∂μ = 0 := by
  have hi : Integrable f μ := hd.continuous.integrable_of_hasCompactSupport hc
  have hi' : Integrable (fun x => fderiv ℝ f x v) μ :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hd.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := fun _ => (1 : ℝ)) (g := f) (v := v)
    (by simpa using (integrable_zero E ℝ μ)) (by simpa using hi') (by simpa using hi)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd.differentiable_one x)

private theorem trace_inv_mul_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : A.PosDef) (hP : Pᵀ * A * P = A)
    (B : Matrix ι ι ℝ) :
    (A⁻¹ * (Pᵀ * B * P)).trace = (A⁻¹ * B).trace := by
  have hinv := inv_congr_cancel hA hP.symm
  calc
    _ = ((A⁻¹ * Pᵀ * B) * P).trace := by simp only [Matrix.mul_assoc]
    _ = (P * (A⁻¹ * Pᵀ * B)).trace := Matrix.trace_mul_comm _ _
    _ = (A⁻¹ * B).trace := by
      rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hinv]

section HessianIdentities

private theorem conjugateHessian_apply {n : ℕ} {f : Coordinates n → ℝ}
    {z : Coordinates n} (hf : ContDiffAt ℝ ∞ f z) (u v : Coordinates n) :
    extDeriv (conjugateDifferential f) z ![mulI u, v] =
      fderiv ℝ (fderiv ℝ f) z (mulI u) (mulI v) + fderiv ℝ (fderiv ℝ f) z u v := by
  let J := complexStructure n
  let D := fderiv ℝ (fderiv ℝ f) z
  change extDeriv (conjugateDifferential f) z ![J u, v] = D (J u) (J v) + D u v
  have hcf : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  have hdf := hcf.differentiableAt (by simp)
  have ha (w : Fin 1 → Coordinates n) (p : Coordinates n) :
      fderiv ℝ (fun x => conjugateDifferential f x w) z p = D p (J (w 0)) := by
    have he : (fun x => conjugateDifferential f x w) =
        (ContinuousLinearMap.apply ℝ ℝ (J (w 0))) ∘ (fderiv ℝ f) := rfl
    rw [he, fderiv_comp _ ((ContinuousLinearMap.apply ℝ ℝ (J (w 0))).differentiableAt) hdf,
      ContinuousLinearMap.fderiv]
    rfl
  have h0 : (0 : Fin 2).removeNth ![J u, v] = ![v] := by
    funext i
    fin_cases i
    rfl
  have h1 : (1 : Fin 2).removeNth ![J u, v] = ![J u] := by
    funext i
    fin_cases i
    rfl
  have hJ : J (J u) = -u := complexStructure_sq u
  rw [extDeriv_apply ((conjugateDifferential_contDiffAt hf).differentiableAt (by simp))]
  rw [Fin.sum_univ_two]
  simp only [h0, h1, ha, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs : D v u = D u v := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) v u
  rw [hJ, map_neg, hs]
  ring

private theorem hessianBilin_symmetric {n : ℕ} {f : Coordinates n → ℝ} {z : Coordinates n}
    (hf : ContDiffAt ℝ ∞ f z) (u v : Coordinates n) :
    hessianBilin f z u v = hessianBilin f z v u := by
  change extDeriv (conjugateDifferential f) z ![mulI u, v] =
    extDeriv (conjugateDifferential f) z ![mulI v, u]
  rw [conjugateHessian_apply hf, conjugateHessian_apply hf]
  have hs := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top)
  rw [hs (mulI u) (mulI v), hs u v]

private theorem hessianBilin_hermitian {n : ℕ} {f : Coordinates n → ℝ} {z : Coordinates n}
    (hf : ContDiffAt ℝ ∞ f z) (u v : Coordinates n) :
    hessianBilin f z (mulI u) (mulI v) = hessianBilin f z u v := by
  change extDeriv (conjugateDifferential f) z ![mulI (mulI u), mulI v] =
    extDeriv (conjugateDifferential f) z ![mulI u, v]
  rw [conjugateHessian_apply hf, conjugateHessian_apply hf]
  have hJ (w : Coordinates n) : mulI (mulI w) = -w := complexStructure_sq w
  rw [hJ, hJ]
  simp only [map_neg, LinearMap.neg_apply, ContinuousLinearMap.neg_apply, neg_neg, add_comm]

end HessianIdentities

section DetDerivative
open Polynomial
open scoped Matrix

private theorem line_hasDerivAt_det_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • B).det) B.trace 0 := by
  let P := (1 + (X : ℝ[X]) • B.map C).det
  have hp := P.hasDerivAt 0
  rw [show P.derivative.eval 0 = B.trace from Matrix.derivative_det_one_add_X_smul B] at hp
  have h (t : ℝ) : P.eval t = (1 + t • B).det := by
    dsimp only [P]
    rw [eval_det, matPolyEquiv_eval_eq_map]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.one_apply] <;> exact mul_comm _ _
    · simp [Matrix.one_apply, hij] <;> exact mul_comm _ _
  simpa only [h] using hp

private theorem line_hasDerivAt_det_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A H : Matrix ι ι ℝ) (hA : IsUnit A.det) :
    HasDerivAt (fun t : ℝ => (A + t • H).det) (A.det * (A⁻¹ * H).trace) 0 := by
  have h (t : ℝ) : A + t • H = A * (1 + t • (A⁻¹ * H)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
  simp_rw [h, Matrix.det_mul]
  exact (line_hasDerivAt_det_one_add_smul (A⁻¹ * H)).const_mul A.det


end DetDerivative

section MatrixDifferential

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : WithTop ℕ∞} {F : E → Matrix ι ι ℝ} {z : E}

private theorem contDiffAt_matrix_entry (hF : ContDiffAt ℝ r F z) (i j : ι) :
    ContDiffAt ℝ r (fun x => F x i j) z :=
  contDiffAt_pi.mp (contDiffAt_pi.mp hF i) j

private theorem contDiffAt_matrix_det (hF : ContDiffAt ℝ r F z) :
    ContDiffAt ℝ r (fun x => (F x).det) z := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul
    (contDiffAt_prod (t := Finset.univ) fun i _ => contDiffAt_matrix_entry hF (σ i) i)

private theorem contDiffAt_matrix_inv (hF : ContDiffAt ℝ r F z) (hz : (F z).det ≠ 0) :
    ContDiffAt ℝ r (fun x => (F x)⁻¹) z := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((contDiffAt_matrix_det hF).inv hz).mul
  apply contDiffAt_matrix_det
  apply contDiffAt_pi.mpr
  intro a
  apply contDiffAt_pi.mpr
  intro b
  by_cases hab : a = j
  · simp [Matrix.updateRow_apply, hab]
    exact contDiffAt_const
  · simpa [Matrix.updateRow_apply, hab] using contDiffAt_matrix_entry hF a b

private theorem fderiv_matrix_det_apply (hF : ContDiffAt ℝ 1 F z)
    (hz : IsUnit (F z).det) (v : E) :
    fderiv ℝ (fun x => (F x).det) z v =
      (F z).det * ((F z)⁻¹ * (fderiv ℝ F z v)).trace := by
  have hdet : DifferentiableAt ℝ (fun A : Matrix ι ι ℝ => A.det) (F z) :=
    (contDiffAt_matrix_det (F := id) (r := 1) contDiffAt_id).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun t : ℝ => F z + t • (fderiv ℝ F z v))
      (fderiv ℝ F z v) 0 :=
    by
      have h := ((hasDerivAt_id (𝕜 := ℝ) 0).smul_const (fderiv ℝ F z v)).const_add (F z)
      rw [one_smul] at h
      exact h
  have hl := HasFDerivAt.comp_hasDerivAt_of_eq 0 hdet.hasFDerivAt hline
    (show F z = F z + (0 : ℝ) • (fderiv ℝ F z v) by simp)
  have hl' := line_hasDerivAt_det_add_smul (F z) (fderiv ℝ F z v) hz
  rw [show (fun x => (F x).det) = (fun A : Matrix ι ι ℝ => A.det) ∘ F by rfl,
    fderiv_comp z hdet (hF.differentiableAt one_ne_zero)]
  exact hl.unique hl'

private theorem fderiv_matrix_entry (hF : DifferentiableAt ℝ F z) (v : E) (i j : ι) :
    fderiv ℝ (fun x => F x i j) z v = fderiv ℝ F z v i j := by
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i)
  change fderiv ℝ (L ∘ F) z v = _
  exact DFunLike.congr_fun (L.hasFDerivAt.comp z hF.hasFDerivAt).fderiv v

private theorem fderiv_matrix_mul_apply {G : E → Matrix ι ι ℝ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (v : E) :
    fderiv ℝ (fun x => F x * G x) z v =
      fderiv ℝ F z v * G z + F z * fderiv ℝ G z v := by
  have hentry {T : E → Matrix ι ι ℝ} (hT : DifferentiableAt ℝ T z) (i j : ι) :
      DifferentiableAt ℝ (fun x => T x i j) z :=
    differentiableAt_pi.mp (differentiableAt_pi.mp hT i) j
  have hprod (i j k : ι) : DifferentiableAt ℝ (fun x => F x i k * G x k j) z :=
    (hentry hF i k).mul (hentry hG k j)
  have hmul : DifferentiableAt ℝ (fun x => F x * G x) z := by
    refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum (u := Finset.univ) (fun k _ => hprod i j k)
  ext i j
  rw [← fderiv_matrix_entry hmul, Matrix.add_apply]
  simp only [Matrix.mul_apply]
  rw [fderiv_fun_sum (fun k _ => hprod i j k)]
  simp only [ContinuousLinearMap.sum_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [fderiv_fun_mul (hentry hF i k) (hentry hG k j)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    fderiv_matrix_entry hF v i k, fderiv_matrix_entry hG v k j]
  ring

private theorem fderiv_matrix_inv_apply (hF : ContDiffAt ℝ 1 F z)
    (hz : IsUnit (F z).det) (v : E) :
    fderiv ℝ (fun x => (F x)⁻¹) z v = -((F z)⁻¹ * fderiv ℝ F z v * (F z)⁻¹) := by
  let G := fun x => (F x)⁻¹
  have hG := (contDiffAt_matrix_inv hF (isUnit_iff_ne_zero.mp hz)).differentiableAt one_ne_zero
  have hu : ∀ᶠ x in nhds z, IsUnit (F x).det := by
    filter_upwards [(contDiffAt_matrix_det hF).continuousAt.eventually_ne (isUnit_iff_ne_zero.mp hz)]
      with x hx
    exact isUnit_iff_ne_zero.mpr hx
  have he : (fun x => F x * G x) =ᶠ[nhds z] (fun _ => (1 : Matrix ι ι ℝ)) := by
    filter_upwards [hu] with x hx
    exact Matrix.mul_nonsing_inv _ hx
  have hzero := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  simp only [fderiv_const_apply] at hzero
  rw [fderiv_matrix_mul_apply (hF.differentiableAt one_ne_zero) hG] at hzero
  change fderiv ℝ G z v = _
  calc
    _ = (F z)⁻¹ * (F z * fderiv ℝ G z v) := by
      change _ = (F z)⁻¹ * (F z * _)
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hz, Matrix.one_mul]
    _ = -((F z)⁻¹ * fderiv ℝ F z v * (F z)⁻¹) := by
      have h := eq_neg_of_add_eq_zero_right hzero
      change F z * fderiv ℝ G z v = -(fderiv ℝ F z v * (F z)⁻¹) at h
      rw [h, Matrix.mul_neg, Matrix.mul_assoc]

end MatrixDifferential

private theorem inv_congr_cancel_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B P : Matrix ι ι ℝ} (hA : A.det ≠ 0) (hAB : A = Pᵀ * B * P) :
    P * A⁻¹ * Pᵀ = B⁻¹ := by
  have hP : IsUnit P.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hdet := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_mul, h, mul_zero] at hdet
    exact hA hdet
  have hPt : IsUnit Pᵀ.det := by simpa only [Matrix.det_transpose] using hP
  rw [hAB, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPt, Matrix.mul_one]

private theorem trace_inv_mul_congr_of_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A P : Matrix ι ι ℝ} (hA : A.det ≠ 0) (hP : Pᵀ * A * P = A)
    (B : Matrix ι ι ℝ) :
    (A⁻¹ * (Pᵀ * B * P)).trace = (A⁻¹ * B).trace := by
  have hinv := inv_congr_cancel_of_det_ne_zero hA hP.symm
  calc
    _ = ((A⁻¹ * Pᵀ * B) * P).trace := by simp only [Matrix.mul_assoc]
    _ = (P * (A⁻¹ * Pᵀ * B)).trace := Matrix.trace_mul_comm _ _
    _ = (A⁻¹ * B).trace := by
      rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hinv]

private theorem local_kahler_derivative_contraction {n : ℕ}
    {F : Coordinates n → MetricForm n} {z : Coordinates n}
    (hF : ContDiffAt ℝ 1 F z)
    (hSymm : ∀ᶠ x in nhds z, ∀ u v, F x u v = F x v u)
    (hHerm : ∀ᶠ x in nhds z, ∀ u v, F x (mulI u) (mulI v) = F x u v)
    (hp : 0 < (metricMatrix (F z)).det)
    (hclosed : ∀ u v w, let D := fderiv ℝ F z
      D u (mulI v) w + D v (mulI w) u + D w (mulI u) v = 0)
    (w : Coordinates n) :
    let D := fderiv ℝ (F) z
    let A := metricMatrix (F z)
    let b := realCoordinateBasis n
    let B := Matrix.of fun i j => D (b i) (b j) w
    2 * (A⁻¹ * B).trace = (A⁻¹ * metricMatrix (D w)).trace := by
  let D := fderiv ℝ (F) z
  let G := F z
  let A := metricMatrix G
  let b := realCoordinateBasis n
  let J := complexStructure n
  let P := LinearMap.toMatrix b b J.toLinearMap
  have hdiff := hF.differentiableAt one_ne_zero
  have hev (u v : Coordinates n) :
      fderiv ℝ (fun x => F x u v) z =
        (((ContinuousLinearMap.apply ℝ ℝ v).comp
          (ContinuousLinearMap.apply ℝ _ u)).comp D) := by
    let L := (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ _ u)
    change fderiv ℝ (L ∘ F) z = L.comp D
    rw [fderiv_comp _ L.differentiableAt hdiff, L.fderiv]
  have hEq (u v u' v' : Coordinates n) (h : ∀ᶠ x in nhds z, F x u v = F x u' v') (a : Coordinates n) :
      D a u v = D a u' v' := by
    have hh : (fun x => F x u v) =ᶠ[nhds z] (fun x => F x u' v') := by
      exact h
    have he := hh.fderiv_eq (𝕜 := ℝ)
    rw [hev, hev] at he
    exact DFunLike.congr_fun he a
  have hSym (a u v : Coordinates n) : D a u v = D a v u :=
    hEq u v v u (hSymm.mono fun _ hx => hx u v) a
  have hJ (a u v : Coordinates n) : D a (J u) (J v) = D a u v :=
    hEq _ _ _ _ (hHerm.mono fun _ hx => hx u v) a
  have hmatrix (G₀ : MetricForm n) : (metricBilin G₀).toMatrix b = metricMatrix G₀ := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hP : Pᵀ * A * P = A := by
    let FF := metricBilin G
    have hFF : FF.comp J.toLinearMap J.toLinearMap = FF := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      exact Filter.Eventually.self_of_nhds hHerm u v
    change Pᵀ * metricMatrix G * P = metricMatrix G
    rw [← hmatrix]
    rw [← LinearMap.BilinForm.toMatrix_comp b b, hFF]
  let FF : LinearMap.BilinForm ℝ (Coordinates n) :=
    ((ContinuousLinearMap.coeLM ℝ).comp D.toLinearMap).compr₂
      (ContinuousLinearMap.apply ℝ ℝ w).toLinearMap
  let B := FF.toMatrix b
  let C := metricMatrix (D w)
  have hFapply (u v : Coordinates n) : FF u v = D u v w := rfl
  have hmat : B + Pᵀ * Bᵀ * P = Pᵀ * C * P := by
    let C' := metricBilin (D w)
    have hbil : FF + FF.flip.comp J.toLinearMap J.toLinearMap =
        C'.comp J.toLinearMap J.toLinearMap := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      change D u v w + D (J v) (J u) w = D w (J u) (J v)
      have h := hclosed u (J v) w
      change D u (J (J v)) w + D (J v) (J w) u + D w (J u) (J v) = 0 at h
      have hskew : D (J v) (J w) u = -D (J v) (J u) w := by
        have h' := hJ (J v) w (J u)
        change D (J v) (J w) (J (J u)) = D (J v) w (J u) at h'
        rw [complexStructure_sq, map_neg, hSym (J v) w (J u)] at h'
        linarith
      rw [complexStructure_sq, map_neg, ContinuousLinearMap.neg_apply, hskew] at h
      linarith
    have h := congrArg (LinearMap.BilinForm.toMatrix b) hbil
    rw [map_add, LinearMap.BilinForm.toMatrix_comp b b,
      LinearMap.BilinForm.toMatrix_comp b b] at h
    have hflip : FF.flip.toMatrix b = Bᵀ := by
      ext i j
      rfl
    rw [hflip, hmatrix] at h
    exact h
  have hTrace := congrArg (fun E : Matrix _ _ ℝ => (A⁻¹ * E).trace) hmat
  change (A⁻¹ * (B + Pᵀ * Bᵀ * P)).trace = _ at hTrace
  rw [Matrix.mul_add, Matrix.trace_add, trace_inv_mul_congr_of_det_ne_zero hp.ne' hP,
    trace_inv_mul_congr_of_det_ne_zero hp.ne' hP] at hTrace
  have hAt : Aᵀ = A := by
    ext i j
    exact hSymm.self_of_nhds (b j) (b i)
  have hs : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, hAt]
  have hb : (A⁻¹ * Bᵀ).trace = (A⁻¹ * B).trace := by
    rw [← Matrix.trace_transpose (A⁻¹ * Bᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      hs, Matrix.trace_mul_comm]
  rw [hb] at hTrace
  have hB : B = Matrix.of (fun i j => D (b i) (b j) w) := by
    ext i j
    exact LinearMap.BilinForm.toMatrix_apply b FF i j
  change 2 * (A⁻¹ * Matrix.of (fun i j => D (b i) (b j) w)).trace = (A⁻¹ * C).trace
  rw [← hB]
  linarith

private noncomputable def densityCofactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Real.sqrt A.det • A⁻¹

private theorem densityCofactor_contDiffAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {A : E → Matrix ι ι ℝ} {z : E}
    (hA : ContDiffAt ℝ r A z) (hp : (A z).det ≠ 0) :
    ContDiffAt ℝ r (fun x => densityCofactor (A x)) z :=
  ((contDiffAt_matrix_det hA).sqrt hp).smul (contDiffAt_matrix_inv hA hp)

private theorem fderiv_densityCofactor_entry {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix ι ι ℝ} {z : E} (hA : ContDiffAt ℝ 1 A z)
    (hp : 0 < (A z).det) (v : E) (i j : ι) :
    fderiv ℝ (fun x => densityCofactor (A x) i j) z v =
      Real.sqrt (A z).det * ((((A z)⁻¹ * fderiv ℝ A z v).trace / 2) * (A z)⁻¹ i j -
        ((A z)⁻¹ * fderiv ℝ A z v * (A z)⁻¹) i j) := by
  let ρ := fun x => Real.sqrt (A x).det
  let B := fun x => (A x)⁻¹
  have hdet := (contDiffAt_matrix_det hA).differentiableAt one_ne_zero
  have hρ := hdet.sqrt hp.ne'
  have hB := (contDiffAt_matrix_inv hA hp.ne').differentiableAt one_ne_zero
  have hBij := (contDiffAt_matrix_entry (contDiffAt_matrix_inv hA hp.ne') i j).differentiableAt one_ne_zero
  have hu : IsUnit (A z).det := isUnit_iff_ne_zero.mpr hp.ne'
  change fderiv ℝ (fun x => ρ x * B x i j) z v = _
  rw [fderiv_fun_mul hρ hBij]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  change ρ z * fderiv ℝ (fun x => B x i j) z v + B z i j * fderiv ℝ ρ z v = _
  rw [fderiv_matrix_entry (F := B) hB, fderiv_matrix_inv_apply hA hu, Matrix.neg_apply]
  have hρv : fderiv ℝ ρ z v =
      ρ z * (((A z)⁻¹ * fderiv ℝ A z v).trace / 2) := by
    dsimp only [ρ]
    rw [fderiv_sqrt hdet hp.ne']
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, fderiv_matrix_det_apply hA hu]
    have hs := Real.sq_sqrt hp.le
    have hs' := Real.sqrt_pos.2 hp
    field_simp [hs'.ne']
    nth_rw 1 [← hs]
  rw [hρv]
  dsimp only [ρ, B]
  ring

private theorem metricMatrix_fderiv_apply {n : ℕ} {F : Coordinates n → MetricForm n}
    {z : Coordinates n} (hF : DifferentiableAt ℝ F z) (u : Coordinates n) :
    fderiv ℝ (fun x => metricMatrix (F x)) z u = metricMatrix (fderiv ℝ F z u) := by
  let b := realCoordinateBasis n
  let L (i j : Fin n × Fin 2) :=
    (ContinuousLinearMap.apply ℝ ℝ (b j)).comp (ContinuousLinearMap.apply ℝ _ (b i))
  have he (i j : Fin n × Fin 2) :
      DifferentiableAt ℝ (fun x => metricMatrix (F x) i j) z := by
    change DifferentiableAt ℝ (L i j ∘ F) z
    exact (L i j).differentiableAt.comp z hF
  have hm : DifferentiableAt ℝ (fun x => metricMatrix (F x)) z :=
    differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => he i j
  ext i j
  rw [← fderiv_matrix_entry hm]
  change fderiv ℝ (L i j ∘ F) z u = _
  rw [fderiv_comp z (L i j).differentiableAt hF, ContinuousLinearMap.fderiv]
  rfl

private theorem metricMatrix_contDiffAt {n : ℕ} {F : Coordinates n → MetricForm n}
    {z : Coordinates n} {r : WithTop ℕ∞} (hF : ContDiffAt ℝ r F z) :
    ContDiffAt ℝ r (fun x => metricMatrix (F x)) z := by
  let b := realCoordinateBasis n
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  let L := (ContinuousLinearMap.apply ℝ ℝ (b j)).comp (ContinuousLinearMap.apply ℝ _ (b i))
  exact L.contDiff.contDiffAt.comp z hF

private theorem densityCofactor_divergence_zero {n : ℕ}
    {F : Coordinates n → MetricForm n} {z : Coordinates n}
    (hF : ContDiffAt ℝ 1 F z)
    (hSymm : ∀ᶠ x in nhds z, ∀ u v, F x u v = F x v u)
    (hHerm : ∀ᶠ x in nhds z, ∀ u v, F x (mulI u) (mulI v) = F x u v)
    (hp : 0 < (metricMatrix (F z)).det)
    (hclosed : ∀ u v w, let D := fderiv ℝ F z
      D u (mulI v) w + D v (mulI w) u + D w (mulI u) v = 0)
    (j : Fin n × Fin 2) :
    ∑ i, fderiv ℝ (fun x => densityCofactor (metricMatrix (F x)) i j) z
      (realCoordinateBasis n i) = 0 := by
  classical
  let b := realCoordinateBasis n
  let A := metricMatrix (F z)
  let B := A⁻¹
  let D := fderiv ℝ F z
  let C (i : Fin n × Fin 2) := metricMatrix (D (b i))
  simp_rw [fderiv_densityCofactor_entry (metricMatrix_contDiffAt hF) hp,
    metricMatrix_fderiv_apply (hF.differentiableAt one_ne_zero)]
  change ∑ i, Real.sqrt A.det * (((B * C i).trace / 2) * B i j -
    (B * C i * B) i j) = 0
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hctr (k : Fin n × Fin 2) :
      (B * C k).trace / 2 = (B * Matrix.of (fun i l => D (b i) (b l) (b k))).trace := by
    have hc := local_kahler_derivative_contraction hF hSymm hHerm hp hclosed (b k)
    change 2 * _ = (B * C k).trace at hc
    linarith
  have hprod :
      ∑ i, (B * C i * B) i j =
        ∑ k, (B * Matrix.of (fun i l => D (b i) (b l) (b k))).trace * B k j := by
    simp only [Matrix.mul_apply, Matrix.trace, Matrix.diag, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    change B l i * D (b l) (b i) (b k) * B k j =
      B i l * D (b l) (b i) (b k) * B k j
    have hAt : Aᵀ = A := by
      ext i l
      exact hSymm.self_of_nhds (b l) (b i)
    have ht : Bᵀ = B := by change (A⁻¹)ᵀ = A⁻¹; rw [Matrix.transpose_nonsing_inv, hAt]
    have hs : B i l = B l i := (congrFun (congrFun ht i) l).symm
    rw [hs]
  simp_rw [hctr]
  rw [hprod, sub_self, mul_zero]

section ChartDivergence

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [MeasurableSpace M] [BorelSpace M]

private theorem contDiff_chart_indicator {r : WithTop ℕ∞} (c : M)
    {ρ : M → ℝ} (hρ : tsupport ρ ⊆ (chartAt (Coordinates n) c).source)
    {F : Coordinates n → ℝ} (hF : ContDiffOn ℝ r F (chartAt (Coordinates n) c).target)
    (hzero : ∀ z ∈ (chartAt (Coordinates n) c).target,
      ρ ((chartAt (Coordinates n) c).symm z) = 0 → F z = 0) :
    let e := chartAt (Coordinates n) c
    ContDiff ℝ r (e.target.indicator F) ∧ HasCompactSupport (e.target.indicator F) ∧
      tsupport (e.target.indicator F) ⊆ e.target := by
  let e := chartAt (Coordinates n) c
  let K := e '' tsupport ρ
  have hK : IsCompact K := (isClosed_tsupport ρ).isCompact.image_of_continuousOn
    (e.continuousOn.mono hρ)
  have hKt : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hρ hx)
  have hsupport : Function.support (e.target.indicator F) ⊆ K := by
    intro z hz
    have hz' : z ∈ e.target := by
      by_contra hz'
      exact hz (indicator_of_notMem hz' _)
    have hρ' : ρ (e.symm z) ≠ 0 := fun h => hz ((indicator_of_mem hz' _).trans (hzero z hz' h))
    exact ⟨e.symm z, subset_tsupport _ hρ', e.right_inv hz'⟩
  have hts : tsupport (e.target.indicator F) ⊆ K :=
    closure_minimal hsupport hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hKt⟩
  by_cases hz : z ∈ e.target
  · apply (hF.contDiffAt (e.open_target.mem_nhds hz)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact indicator_of_mem hy _
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hzK : z ∈ Kᶜ := fun h => hz (hKt h)
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    by_contra h
    exact hy (hsupport h)

private theorem chart_integral_of_support (g : KahlerMetric n M) (c : M)
    {F : M → ℝ} (hF : Continuous F)
    (hzero : ∀ x ∉ (chartAt (Coordinates n) c).source, F x = 0) :
    let e := chartAt (Coordinates n) c
    (∫ x, F x ∂g.topWedge) =
      ∫ z in e.target, (chartDensity g c z).toReal * F (e.symm z) := by
  let e := chartAt (Coordinates n) c
  let μ := g.topWedge.restrict e.source
  let ν : Measure (Coordinates n) := volume.restrict e.target
  let f := fun z => F (e.symm z)
  have hm : Measure.map e μ = ν.withDensity (chartDensity g c) := g.topWedge_in_chart c
  have he : AEMeasurable e μ := e.continuousOn.aemeasurable e.open_source.measurableSet
  have hf : AEMeasurable f ν :=
    (hF.comp_continuousOn e.symm.continuousOn).aemeasurable e.open_target.measurableSet
  have hf' : AEStronglyMeasurable f (Measure.map e μ) := by
    rw [hm]
    exact (hf.mono' (withDensity_absolutelyContinuous ν (chartDensity g c))).aestronglyMeasurable
  have hd : AEMeasurable (chartDensity g c) ν :=
    (chartDensity_continuousOn g c).aemeasurable e.open_target.measurableSet
  change _ = ∫ z, _ ∂ν
  calc
    (∫ x, F x ∂g.topWedge) = ∫ x, F x ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ x, f (e x) ∂μ :=
      integral_congr_ae ((ae_restrict_mem e.open_source.measurableSet).mono
        fun x hx => (congrArg F (e.left_inv hx)).symm)
    _ = ∫ z, f z ∂(ν.withDensity (chartDensity g c)) := by
      rw [← hm, integral_map he hf']
    _ = ∫ z, (chartDensity g c z).toReal * f z ∂ν :=
      integral_withDensity_eq_integral_toReal_smul₀ hd
        (.of_forall fun _ => ENNReal.ofReal_lt_top) _

private theorem chartDifferential_transition [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
    {f : M → ℝ}
    (hf : ∀ c, ContDiffOn ℝ 1 (fun z => f ((chartAt (Coordinates n) c).symm z))
      (chartAt (Coordinates n) c).target)
    (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    let e' := chartAt (Coordinates n) x
    fderiv ℝ (fun z => f (e.symm z)) (e x) =
      (chartDifferential f x).comp (fderiv ℝ (fun z => e' (e.symm z)) (e x)) := by
  let e := chartAt (Coordinates n) c
  let e' := chartAt (Coordinates n) x
  have hx' : x ∈ e'.source := mem_chart_source (H := Coordinates n) x
  have hz : e x ∈ e.target := e.map_source hx
  have hz' : e' x ∈ e'.target := e'.map_source hx'
  let T := e.symm.trans e'
  have hTx : e x ∈ T.source := by
    refine ⟨hz, ?_⟩
    change e.symm (e x) ∈ e'.source
    rwa [e.left_inv hx]
  have htrans : ContDiffOn ℂ ∞ T T.source := by
    let I := 𝓘(ℂ, Coordinates n)
    have h := I.contDiffOn_extendCoordChange
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) c)
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x)
    rw [I.extendCoordChange_source] at h
    have hsource : I '' T.source = T.source := Set.image_id _
    rw [hsource] at h
    exact h
  have hD : DifferentiableAt ℝ T (e x) := by
    exact ((htrans.differentiableOn (by simp) _ hTx).differentiableAt
      (T.open_source.mem_nhds hTx)).restrictScalars ℝ
  have hTval : T (e x) = e' x := by
    change e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  let F := fun z => f (e.symm z)
  let F' := fun z => f (e'.symm z)
  have hF' : DifferentiableAt ℝ F' (e' x) :=
    ((hf x).differentiableOn_one _ hz').differentiableAt (e'.open_target.mem_nhds hz')
  have hcomp : F =ᶠ[nhds (e x)] F' ∘ T := by
    filter_upwards [T.open_source.mem_nhds hTx] with z hz
    change f (e.symm z) = f (e'.symm (e' (e.symm z)))
    exact congrArg f (e'.left_inv hz.2).symm
  change fderiv ℝ F (e x) = (fderiv ℝ F' (e' x)).comp (fderiv ℝ T (e x))
  rw [hcomp.fderiv_eq, fderiv_comp _ (hTval ▸ hF') hD, hTval]

private theorem chartEval_continuous {f : M → ℝ}
    {F : M → Coordinates n → ℝ}
    (hF : ∀ c, ContinuousOn (F c) (chartAt (Coordinates n) c).target)
    (hval : ∀ c x, x ∈ (chartAt (Coordinates n) c).source →
      f x = F c ((chartAt (Coordinates n) c) x)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro c
  let e := chartAt (Coordinates n) c
  have hc := mem_chart_source (H := Coordinates n) c
  apply (((hF c).continuousAt (e.open_target.mem_nhds (e.map_source hc))).comp
    (e.continuousAt hc)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hc] with x hx
  exact hval c x hx

end ChartDivergence

section GlobalDivergence

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private noncomputable def realChartDensity (g : KahlerMetric n M) (c : M) (z : Coordinates n) : ℝ :=
  (n.factorial : ℝ) * Real.sqrt (metricMatrix (g.metric c z)).det

private theorem realChartDensity_eq (g : KahlerMetric n M) (c : M) (z : Coordinates n) :
    (chartDensity g c z).toReal = realChartDensity g c z := by
  exact ENNReal.toReal_ofReal
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

private theorem integral_eq_zero_of_chart_divergence (g : KahlerMetric n M)
    [IsFiniteMeasure g.topWedge] {f : M → ℝ} (hf : Continuous f)
    (V : M → Coordinates n → Coordinates n)
    (hV : ∀ c, ContDiffOn ℝ 1 (V c) (chartAt (Coordinates n) c).target)
    (hVtrans : ∀ c x, x ∈ (chartAt (Coordinates n) c).source →
      let e := chartAt (Coordinates n) c
      let e' := chartAt (Coordinates n) x
      fderiv ℝ (fun z => e' (e.symm z)) (e x) (V c (e x)) = V x (e' x))
    (hW : ∀ c, ContDiffOn ℝ 1 (realChartDensity g c) (chartAt (Coordinates n) c).target)
    (hdiv : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target,
      let e := chartAt (Coordinates n) c
      let b := realCoordinateBasis n
      ∑ j, fderiv ℝ (fun w => realChartDensity g c w * b.repr (V c w) j) z (b j) =
        realChartDensity g c z * f (e.symm z)) :
    (∫ x, f x ∂g.topWedge) = 0 := by
  classical
  obtain ⟨S, ρ, hρ, hρsm, hρsum⟩ := finite_smooth_chart_partition (n := n) (M := M)
  let b := realCoordinateBasis n
  let K (i x : M) :=
    chartDifferential (ρ i) x (V x ((chartAt (Coordinates n) x) x))
  let A (i x : M) := ρ i x * f x + K i x
  have hρ₁ (i c : M) : ContDiffOn ℝ 1
      (fun z => ρ i ((chartAt (Coordinates n) c).symm z)) (chartAt (Coordinates n) c).target :=
    (hρsm i c).of_le (by simp)
  have hKchart (i c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
      let e := chartAt (Coordinates n) c
      K i x = fderiv ℝ (fun z => ρ i (e.symm z)) (e x) (V c (e x)) := by
    intro e
    rw [chartDifferential_transition (hρ₁ i) c x hx, ContinuousLinearMap.comp_apply,
      hVtrans c x hx]
  have hAcont (i : M) : Continuous (A i) := by
    apply (chartEval_continuous (n := n) (F := fun c z => ρ i ((chartAt (Coordinates n) c).symm z))
      (fun c => (hρsm i c).continuousOn) (fun c x hx => by rw [(chartAt _ c).left_inv hx])).mul hf |>.add
    apply chartEval_continuous (n := n)
      (F := fun c z => fderiv ℝ (fun w => ρ i ((chartAt (Coordinates n) c).symm w)) z (V c z))
    · intro c
      apply ContinuousOn.clm_apply
      · exact (hρ₁ i c).continuousOn_fderiv_of_isOpen (chartAt (Coordinates n) c).open_target le_rfl
      · exact (hV c).continuousOn
    · exact hKchart i
  have hAoff (i : M) : ∀ x ∉ (chartAt (Coordinates n) i).source, A i x = 0 := by
    intro x hx
    have hx' : x ∈ (tsupport (ρ i))ᶜ := fun h => hx (hρ i h)
    have hz (y : M) (hy : y ∈ (tsupport (ρ i))ᶜ) : ρ i y = 0 :=
      by
        by_contra h
        exact hy (subset_tsupport _ h)
    let e := chartAt (Coordinates n) x
    have hxe := mem_chart_source (H := Coordinates n) x
    have ht : e x ∈ e.target := e.map_source hxe
    have hc : e.symm (e x) = x := e.left_inv hxe
    have hloc : (fun z => ρ i (e.symm z)) =ᶠ[nhds (e x)] (fun _ => 0) := by
      filter_upwards [(e.symm.continuousAt ht).preimage_mem_nhds
        (show (tsupport (ρ i))ᶜ ∈ nhds (e.symm (e x)) by
          rw [hc]
          exact (isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds hx')] with z hz'
      exact hz _ hz'
    have hd : chartDifferential (n := n) (ρ i) x = 0 := by
      change fderiv ℝ _ (e x) = 0
      rw [hloc.fderiv_eq]
      exact fderiv_const_apply 0
    simp [A, K, hz _ hx', hd]
  have hAi (c : M) : (∫ x, A c x ∂g.topWedge) = 0 := by
    let e := chartAt (Coordinates n) c
    let W := realChartDensity g c
    let σ := fun z => ρ c (e.symm z)
    let Q (j : Fin n × Fin 2) := fun z => W z * b.repr (V c z) j
    let P (j : Fin n × Fin 2) := e.target.indicator (fun z => σ z * Q j z)
    have hQ (j : Fin n × Fin 2) : ContDiffOn ℝ 1 (Q j) e.target := by
      let L := (b.coord j).toContinuousLinearMap
      exact (hW c).mul (L.contDiff.comp_contDiffOn (hV c))
    have hP (j : Fin n × Fin 2) : ContDiff ℝ 1 (P j) ∧ HasCompactSupport (P j) ∧ tsupport (P j) ⊆ e.target :=
      contDiff_chart_indicator c (hρ c) ((hρ₁ c c).mul (hQ j))
        (fun z _ hz => show σ z * Q j z = 0 by
          have hσz : σ z = 0 := hz
          rw [hσz, zero_mul])
    have hPoff (j : Fin n × Fin 2) (z : Coordinates n) (hz : z ∉ e.target) :
        fderiv ℝ (P j) z (b j) = 0 := by
      have hz' : z ∈ (tsupport (P j))ᶜ := fun h => hz ((hP j).2.2 h)
      have heq : P j =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (P j)).isOpen_compl.mem_nhds hz'] with w hw
        by_contra h
        exact hw (subset_tsupport _ h)
      rw [heq.fderiv_eq]
      rw [fderiv_const_apply 0, ContinuousLinearMap.zero_apply]
    have hPv (j : Fin n × Fin 2) (z : Coordinates n) (hz : z ∈ e.target) :
        fderiv ℝ (P j) z (b j) =
          Q j z * fderiv ℝ σ z (b j) + σ z * fderiv ℝ (Q j) z (b j) := by
      have heq : P j =ᶠ[nhds z] fun w => σ w * Q j w := by
        filter_upwards [e.open_target.mem_nhds hz] with w hw
        exact indicator_of_mem hw _
      have hσ := ((hρ₁ c c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero
      have hq := ((hQ j).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero
      rw [heq.fderiv_eq, fderiv_fun_mul hσ hq]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, add_comm, σ, e]
    have hsum (z : Coordinates n) (hz : z ∈ e.target) :
        ∑ j, fderiv ℝ (P j) z (b j) = W z * A c (e.symm z) := by
      simp_rw [hPv _ _ hz, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [show (∑ j, fderiv ℝ (Q j) z (b j)) = W z * f (e.symm z) from hdiv c z hz]
      have haux : ∑ j, Q j z * fderiv ℝ σ z (b j) =
          W z * fderiv ℝ σ z (V c z) := by
        simp only [Q, mul_assoc, ← Finset.mul_sum]
        congr 1
        calc
          _ = fderiv ℝ σ z (∑ j, b.repr (V c z) j • b j) := by
            simp only [map_sum, map_smul, smul_eq_mul]
          _ = _ := by rw [b.sum_repr]
      rw [haux]
      have hk := hKchart c c (e.symm z) (e.map_target hz)
      change K c (e.symm z) = fderiv ℝ σ (e (e.symm z)) (V c (e (e.symm z))) at hk
      rw [e.right_inv hz] at hk
      rw [← hk]
      dsimp only [A, σ]
      ring
    rw [chart_integral_of_support g c (hAcont c) (hAoff c)]
    simp_rw [realChartDensity_eq]
    calc
      _ = ∫ z in e.target, ∑ j, fderiv ℝ (P j) z (b j) := by
        apply setIntegral_congr_fun e.open_target.measurableSet
        exact fun z hz => (hsum z hz).symm
      _ = ∫ z, ∑ j, fderiv ℝ (P j) z (b j) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        exact Finset.sum_eq_zero fun j _ => hPoff j z hz
      _ = 0 := by
        rw [integral_finsetSum]
        · exact Finset.sum_eq_zero fun j _ =>
            integral_directionalDerivative_eq_zero (hP j).1 (hP j).2.1 (b j)
        · intro j _
          exact ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
            ((hP j).1.continuous_fderiv one_ne_zero)).integrable_of_hasCompactSupport
            ((hP j).2.1.fderiv_apply ℝ (b j))
  have hsum (x : M) : ∑ i ∈ S, A i x = f x := by
    let e := chartAt (Coordinates n) x
    let z := e x
    let σ (i : M) := fun w => ρ i (e.symm w)
    have hz : z ∈ e.target := e.map_source (mem_chart_source (H := Coordinates n) x)
    have ht (i : M) : DifferentiableAt ℝ (σ i) z :=
      ((hρ₁ i x).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero
    have he : (fun w => ∑ i ∈ S, σ i w) = fun _ => 1 := funext fun w => hρsum (e.symm w)
    have hd : ∑ i ∈ S, fderiv ℝ (σ i) z = 0 := by
      rw [← fderiv_fun_sum (fun i _ => ht i), he]
      exact fderiv_const_apply 1
    have hK : ∑ i ∈ S, K i x = 0 := by
      have h := DFunLike.congr_fun hd (V x z)
      simpa only [K, chartDifferential, σ, ContinuousLinearMap.sum_apply, ContinuousLinearMap.zero_apply] using h
    simp only [A, Finset.sum_add_distrib, ← Finset.sum_mul, hρsum x, one_mul, hK, add_zero]
  rw [← show (fun x => ∑ i ∈ S, A i x) = f from funext hsum, integral_finsetSum]
  · exact Finset.sum_eq_zero fun c _ => hAi c
  · intro c _
    exact (hAcont c).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end GlobalDivergence

section Green

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private noncomputable def chartGradient (g : KahlerMetric n M) (v : M → ℝ) (c : M)
    (z : Coordinates n) : Coordinates n :=
  dualVector (g.metric c z) (fderiv ℝ (fun w => v ((chartAt (Coordinates n) c).symm w)) z)

private theorem chartGradient_transition (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c x : M)
    (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    let e' := chartAt (Coordinates n) x
    fderiv ℝ (fun z => e' (e.symm z)) (e x) (chartGradient g v c (e x)) =
      chartGradient g v x (e' x) := by
  let e := chartAt (Coordinates n) c
  let e' := chartAt (Coordinates n) x
  let D := fderiv ℝ (fun z => e' (e.symm z)) (e x)
  let G := g.metric c (e x)
  let G' := g.metric x (e' x)
  let d := fderiv ℝ (fun w => v (e.symm w)) (e x)
  let d' := fderiv ℝ (fun w => v (e'.symm w)) (e' x)
  have hx' : x ∈ e'.source := mem_chart_source (H := Coordinates n) x
  have hz := e.map_source hx
  have hz' := e'.map_source hx'
  have hcompat (u w : Coordinates n) : G u w = G' (D u) (D w) :=
    g.compatible c x x hx hx' u w
  have hinj : Function.Injective D := by
    intro u w huw
    by_contra hne
    have h := g.positive c (e x) hz (u - w) (sub_ne_zero.mpr hne)
    change 0 < G (u - w) (u - w) at h
    rw [hcompat, map_sub, huw, sub_self, map_zero] at h
    exact (lt_irrefl 0) h
  have hsurj : Function.Surjective D :=
    LinearMap.injective_iff_surjective.mp (show Function.Injective D.toLinearMap from hinj)
  have hd : d = d'.comp D := chartDifferential_transition (fun c => (hv.2 c).of_le (by simp)) c x hx
  change D (dualVector G d) = dualVector G' d'
  apply dualVector_unique (g.positive x (e' x) hz')
  intro u
  obtain ⟨w, rfl⟩ := hsurj u
  rw [← hcompat, dualVector_spec (g.symmetric c (e x) hz) (g.positive c (e x) hz),
    dualVector_spec (g.symmetric x (e' x) hz') (g.positive x (e' x) hz')]
  exact DFunLike.congr_fun hd w

private theorem chartGradient_contDiffOn (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c : M) :
    ContDiffOn ℝ 1 (chartGradient g v c) (chartAt (Coordinates n) c).target := by
  let e := chartAt (Coordinates n) c
  let b := realCoordinateBasis n
  let f := fun w => v (e.symm w)
  refine fun z hz => (show ContDiffAt ℝ 1 _ z from ?_).contDiffWithinAt
  have hG : ContDiffAt ℝ 1 (g.metric c) z :=
    ((g.smooth c).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
  have hf : ContDiffAt ℝ ∞ f z := (hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ f) z from hf.fderiv_right (by simp)).of_le (by simp)
  have hp := metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)
  have hA := contDiffAt_matrix_inv (metricMatrix_contDiffAt hG) hp.det_pos.ne'
  let L := b.equivFun.symm.toLinearMap.toContinuousLinearMap
  apply L.contDiff.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  let Lj := ContinuousLinearMap.apply ℝ ℝ (b j)
  exact (contDiffAt_matrix_entry hA i j).mul (Lj.contDiff.contDiffAt.comp z hd)

private theorem realChartDensity_contDiffOn (g : KahlerMetric n M) (c : M) :
    ContDiffOn ℝ 1 (realChartDensity g c) (chartAt (Coordinates n) c).target := by
  let e := chartAt (Coordinates n) c
  refine fun z hz => (show ContDiffAt ℝ 1 _ z from ?_).contDiffWithinAt
  have hA := metricMatrix_contDiffAt (((g.smooth c).contDiffAt (e.open_target.mem_nhds hz)).of_le
    (show 1 ≤ (∞ : WithTop ℕ∞) by simp))
  have hp := metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)
  exact contDiffAt_const.mul ((contDiffAt_matrix_det hA).sqrt hp.det_pos.ne')

private theorem hessian_trace_eq_two_second_trace {G : MetricForm n}
    (hs : ∀ u v, G u v = G v u) (hp : ∀ u ≠ 0, 0 < G u u)
    (hJ : ∀ u v, G (mulI u) (mulI v) = G u v)
    {f : Coordinates n → ℝ} {z : Coordinates n} (hf : ContDiffAt ℝ ∞ f z) :
    let A := metricMatrix G
    let S := metricMatrix (fderiv ℝ (fderiv ℝ f) z)
    (A⁻¹ * hessianMatrix f z).trace = 2 * (A⁻¹ * S).trace := by
  let A := metricMatrix G
  let D := fderiv ℝ (fderiv ℝ f) z
  let S := metricMatrix D
  let b := realCoordinateBasis n
  let J := complexStructure n
  let P := LinearMap.toMatrix b b J.toLinearMap
  have hmat (F : MetricForm n) : (metricBilin F).toMatrix b = metricMatrix F := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hP : Pᵀ * A * P = A := by
    have hG : (metricBilin G).comp J.toLinearMap J.toLinearMap = metricBilin G := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      exact hJ u v
    change Pᵀ * metricMatrix G * P = metricMatrix G
    rw [← hmat, ← LinearMap.BilinForm.toMatrix_comp b b, hG]
  have hess : hessianMatrix f z = Pᵀ * S * P + S := by
    change hessianMatrix f z = Pᵀ * metricMatrix D * P + metricMatrix D
    rw [← hmat, ← LinearMap.BilinForm.toMatrix_comp b b]
    ext i j
    simp only [hessianMatrix, Matrix.add_apply, LinearMap.BilinForm.toMatrix_apply]
    exact conjugateHessian_apply hf (b i) (b j)
  change (A⁻¹ * hessianMatrix f z).trace = 2 * (A⁻¹ * S).trace
  rw [hess, Matrix.mul_add, Matrix.trace_add, trace_inv_mul_congr (metricMatrix_posDef hs hp) hP]
  ring

private theorem chartGradient_divergence (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c : M) (z : Coordinates n)
    (hz : z ∈ (chartAt (Coordinates n) c).target) :
    let e := chartAt (Coordinates n) c
    let b := realCoordinateBasis n
    ∑ i, fderiv ℝ (fun w => realChartDensity g c w * b.repr (chartGradient g v c w) i) z (b i) =
      realChartDensity g c z * (-negativeLaplacian g v (e.symm z)) := by
  let e := chartAt (Coordinates n) c
  let b := realCoordinateBasis n
  let f := fun w => v (e.symm w)
  let A := fun w => metricMatrix (g.metric c w)
  let C := fun w => densityCofactor (A w)
  let d (j : Fin n × Fin 2) := fun w => fderiv ℝ f w (b j)
  let S := metricMatrix (fderiv ℝ (fderiv ℝ f) z)
  let k : ℝ := n.factorial
  let ρ := Real.sqrt (A z).det
  have hF : ContDiffAt ℝ 1 (g.metric c) z :=
    ((g.smooth c).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
  have hf : ContDiffAt ℝ ∞ f z := (hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
  have hAp := metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)
  have hC (i j : Fin n × Fin 2) : DifferentiableAt ℝ (fun w => C w i j) z :=
    (contDiffAt_matrix_entry (densityCofactor_contDiffAt
      (metricMatrix_contDiffAt hF) hAp.det_pos.ne') i j).differentiableAt one_ne_zero
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ f) z from hf.fderiv_right (by simp)).differentiableAt (by simp)
  have hd (j : Fin n × Fin 2) : DifferentiableAt ℝ (d j) z :=
    (ContinuousLinearMap.apply ℝ ℝ (b j)).differentiableAt.comp z hdf
  have hdv (i j : Fin n × Fin 2) : fderiv ℝ (d j) z (b i) = S i j := by
    let L := ContinuousLinearMap.apply ℝ ℝ (b j)
    change fderiv ℝ (L ∘ fderiv ℝ f) z (b i) = _
    rw [fderiv_comp _ L.differentiableAt hdf, L.fderiv]
    rfl
  have hform (i : Fin n × Fin 2) :
      (fun w => realChartDensity g c w * b.repr (chartGradient g v c w) i) =
        fun w => k * ∑ j, C w i j * d j w := by
    funext w
    change (k * Real.sqrt (A w).det) *
      b.equivFun (b.equivFun.symm ((A w)⁻¹.mulVec (fun j => d j w))) i = _
    rw [b.equivFun.apply_symm_apply]
    simp only [C, densityCofactor, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      mul_assoc, Finset.mul_sum]
  have hcalc (i : Fin n × Fin 2) :
      fderiv ℝ (fun w => k * ∑ j, C w i j * d j w) z (b i) =
        k * ∑ j, (d j z * fderiv ℝ (fun w => C w i j) z (b i) + C z i j * S i j) := by
    have hprod (j : Fin n × Fin 2) : DifferentiableAt ℝ (fun w => C w i j * d j w) z :=
      (hC i j).mul (hd j)
    rw [fderiv_const_mul (DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hprod j) k,
      fderiv_fun_sum (fun j _ => hprod j)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (hC i j) (hd j)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, add_comm]
    rw [hdv]
  have hzero (j : Fin n × Fin 2) : ∑ i, fderiv ℝ (fun w => C w i j) z (b i) = 0 :=
    densityCofactor_divergence_zero hF
      (Filter.Eventually.mono (e.open_target.mem_nhds hz) fun w hw => g.symmetric c w hw)
      (Filter.Eventually.mono (e.open_target.mem_nhds hz) fun w hw => g.hermitian c w hw)
      hAp.det_pos (g.closed c z hz) j
  have hsumzero :
      ∑ i, ∑ j, d j z * fderiv ℝ (fun w => C w i j) z (b i) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hzero, mul_zero]
  have hS (i j : Fin n × Fin 2) : S i j = S j i :=
    hf.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top) (b i) (b j)
  have hsumtrace : ∑ i, ∑ j, C z i j * S i j = ρ * ((A z)⁻¹ * S).trace := by
    simp only [C, densityCofactor, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hS i j]
  have hl := negativeLaplacian_in_chart g hv c (e.symm z) (e.map_target hz)
  change negativeLaplacian g v (e.symm z) =
    -((A (e (e.symm z)))⁻¹ * hessianMatrix f (e (e.symm z))).trace / 2 at hl
  rw [e.right_inv hz, hessian_trace_eq_two_second_trace
    (g.symmetric c z hz) (g.positive c z hz) (g.hermitian c z hz) hf] at hl
  change ∑ i, fderiv ℝ (fun w => realChartDensity g c w * b.repr (chartGradient g v c w) i) z (b i) = _
  simp_rw [hform, hcalc]
  rw [← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [hsumzero, zero_add, hsumtrace]
  rw [hl]
  change k * (ρ * ((A z)⁻¹ * S).trace) = k * ρ * _
  ring

private theorem kahler_green_formula (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge]
    {v : M → ℝ} (hv : IsSmoothTest (n := n) v) (m : ℝ) :
    (∫ x, gradientNormSq g v x ∂g.topWedge) =
      ∫ x, (v x - m) * negativeLaplacian g v x ∂g.topWedge := by
  let F := fun x => gradientNormSq g v x - (v x - m) * negativeLaplacian g v x
  let U (c : M) (z : Coordinates n) := (v ((chartAt (Coordinates n) c).symm z) - m) • chartGradient g v c z
  have hE := gradientNormSq_continuous g hv.1
  have hL : Continuous (fun x => (v x - m) * negativeLaplacian g v x) :=
    ((test_continuous hv.1).sub continuous_const).mul (negativeLaplacian_continuous g hv)
  have hU (c : M) : ContDiffOn ℝ 1 (U c) (chartAt (Coordinates n) c).target :=
    (((hv.2 c).of_le (by simp)).sub contDiffOn_const).smul (chartGradient_contDiffOn g hv c)
  have ht (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
      let e := chartAt (Coordinates n) c
      let e' := chartAt (Coordinates n) x
      fderiv ℝ (fun z => e' (e.symm z)) (e x) (U c (e x)) = U x (e' x) := by
    intro e e'
    change _ = (v (e'.symm (e' x)) - m) • chartGradient g v x (e' x)
    rw [e'.left_inv (mem_chart_source (H := Coordinates n) x)]
    have h := chartGradient_transition g hv c x hx
    change fderiv ℝ (fun z => e' (e.symm z)) (e x)
      ((v (e.symm (e x)) - m) • chartGradient g v c (e x)) = _
    rw [e.left_inv hx, map_smul, h]
  have hdiv (c : M) (z : Coordinates n) (hz : z ∈ (chartAt (Coordinates n) c).target) :
      let e := chartAt (Coordinates n) c
      let b := realCoordinateBasis n
      ∑ i, fderiv ℝ (fun w => realChartDensity g c w * b.repr (U c w) i) z (b i) =
        realChartDensity g c z * F (e.symm z) := by
    let e := chartAt (Coordinates n) c
    let b := realCoordinateBasis n
    let W := realChartDensity g c
    let f := fun w => v (e.symm w)
    let p := fun w => f w - m
    let Q (i : Fin n × Fin 2) := fun w => W w * b.repr (chartGradient g v c w) i
    have hform (i : Fin n × Fin 2) :
        (fun w => W w * b.repr (U c w) i) = fun w => p w * Q i w := by
      funext w
      simp only [U, p, f, Q, map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring
    have hp := (((hv.2 c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).sub_const m
    have hd (i : Fin n × Fin 2) :
        fderiv ℝ (fun w => p w * Q i w) z (b i) =
          Q i z * fderiv ℝ f z (b i) + p z * fderiv ℝ (Q i) z (b i) := by
      let L := (b.coord i).toContinuousLinearMap
      have hQ : ContDiffOn ℝ 1 (Q i) e.target :=
        (realChartDensity_contDiffOn g c).mul (L.contDiff.comp_contDiffOn (chartGradient_contDiffOn g hv c))
      rw [fderiv_fun_mul hp ((hQ.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero),
        show fderiv ℝ p z = fderiv ℝ f z from by
          rw [fderiv_fun_sub (((hv.2 c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)) (differentiableAt_const m), fderiv_const_apply, sub_zero]]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, add_comm, p, f, e]
    have hsum : ∑ i, Q i z * fderiv ℝ f z (b i) =
        W z * fderiv ℝ f z (chartGradient g v c z) := by
      simp only [Q, mul_assoc, ← Finset.mul_sum]
      congr 1
      calc
        _ = fderiv ℝ f z (∑ i, b.repr (chartGradient g v c z) i • b i) := by
          simp only [map_sum, map_smul, smul_eq_mul]
        _ = _ := by rw [b.sum_repr]
    change ∑ i, fderiv ℝ (fun w => W w * b.repr (U c w) i) z (b i) = _
    simp_rw [hform, hd, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, show (∑ i, fderiv ℝ (Q i) z (b i)) = W z * (-negativeLaplacian g v (e.symm z))
      from chartGradient_divergence g hv c z hz]
    have hg := gradientNormSq_in_chart g hv.1 c (e.symm z) (e.map_target hz)
    change gradientNormSq g v (e.symm z) = fderiv ℝ f (e (e.symm z)) (chartGradient g v c (e (e.symm z))) at hg
    rw [e.right_inv hz] at hg
    rw [← hg]
    dsimp only [p, f, F]
    change W z * _ + _ = W z * _
    ring
  have hI := integral_eq_zero_of_chart_divergence g (hE.sub hL) U hU ht (realChartDensity_contDiffOn g) hdiv
  change (∫ x, F x ∂g.topWedge) = 0 at hI
  rw [integral_sub (hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), sub_eq_zero] at hI
  exact hI

end Green

open scoped Kronecker

private noncomputable def hermitianize {n : ℕ} : MetricForm n →L[ℝ] MetricForm n :=
  ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.compL ℝ _ _ _
      ((ContinuousLinearMap.compL ℝ (Coordinates n) (Coordinates n) ℝ).flip
        (complexStructure n))).comp
      ((ContinuousLinearMap.compL ℝ (Coordinates n) (Coordinates n)
        (Coordinates n →L[ℝ] ℝ)).flip (complexStructure n))

private theorem hermitianize_apply {n : ℕ} (D : MetricForm n) (u v : Coordinates n) :
    hermitianize D u v = D u v + D (mulI u) (mulI v) := rfl

private noncomputable def hessianForm {n : ℕ} (f : Coordinates n → ℝ) (x : Coordinates n) : MetricForm n :=
  hermitianize (fderiv ℝ (fderiv ℝ f) x)

private theorem hessianForm_eq_bilin {n : ℕ} {f : Coordinates n → ℝ} {x : Coordinates n}
    (hf : ContDiffAt ℝ ∞ f x) (u v : Coordinates n) :
    hessianForm f x u v = hessianBilin f x u v := by
  change hermitianize (fderiv ℝ (fderiv ℝ f) x) u v =
    extDeriv (conjugateDifferential f) x ![mulI u, v]
  rw [conjugateHessian_apply hf, hermitianize_apply, add_comm]

private theorem hessianForm_contDiffAt {n : ℕ} {f : Coordinates n → ℝ} {x : Coordinates n}
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (hessianForm f) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hS : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ f) y) x := hd.fderiv_right (by simp)
  let J := complexStructure n
  let R : (Coordinates n →L[ℝ] ℝ) →L[ℝ] (Coordinates n →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Coordinates n) (Coordinates n) ℝ).flip J
  change ContDiffAt ℝ ∞
    (fun y => fderiv ℝ (fderiv ℝ f) y + R.comp ((fderiv ℝ (fderiv ℝ f) y).comp J)) x
  exact hS.add (contDiffAt_const.clm_comp (hS.clm_comp contDiffAt_const))


private theorem hessianForm_closed {n : ℕ} {f : Coordinates n → ℝ} {x : Coordinates n}
    (hf : ContDiffAt ℝ ∞ f x)
    (hfnear : ∀ᶠ y in nhds x, ContDiffAt ℝ ∞ f y) (u v w : Coordinates n) :
    let D := fderiv ℝ (hessianForm f) x
    D u (mulI v) w + D v (mulI w) u + D w (mulI u) v = 0 := by
  let J := complexStructure n
  let S := fun y => fderiv ℝ (fderiv ℝ f) y
  let T := fderiv ℝ S x
  have hm : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hT (a b c : Coordinates n) : T a b c = T b a c :=
    DFunLike.congr_fun (hdf.isSymmSndFDerivAt hm a b) c
  have hS (a b : Coordinates n) : (fun y => S y a b) =ᶠ[nhds x] fun y => S y b a := by
    exact hfnear.mono fun y hy => hy.isSymmSndFDerivAt hm a b
  have hSd : DifferentiableAt ℝ S x :=
    (show ContDiffAt ℝ ∞ S x from hdf.fderiv_right (by simp)).differentiableAt (by simp)
  have hentry (a b : Coordinates n) :
      fderiv ℝ (fun y => S y a b) x =
        ((ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ _ a)).comp T := by
    let L := (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ _ a)
    change fderiv ℝ (L ∘ S) x = L.comp T
    rw [fderiv_comp x L.differentiableAt hSd, L.fderiv]
  have hT' (a b c : Coordinates n) : T a b c = T a c b := by
    have h := (hS b c).fderiv_eq (𝕜 := ℝ)
    rw [hentry, hentry] at h
    exact DFunLike.congr_fun h a
  let H := fderiv ℝ (hessianForm f) x
  have hHd := (hessianForm_contDiffAt hf).differentiableAt (by simp)
  have hD (a b c : Coordinates n) : H a b c = T a b c + T a (J b) (J c) := by
    let L := (ContinuousLinearMap.apply ℝ ℝ c).comp (ContinuousLinearMap.apply ℝ _ b)
    have he : (fun y => hessianForm f y b c) =
        fun y => S y b c + S y (J b) (J c) := funext fun y => hermitianize_apply (S y) b c
    have hdiff (b c : Coordinates n) : DifferentiableAt ℝ (fun y => S y b c) x := by
      let L := (ContinuousLinearMap.apply ℝ ℝ c).comp (ContinuousLinearMap.apply ℝ _ b)
      change DifferentiableAt ℝ (L ∘ S) x
      exact L.differentiableAt.comp x hSd
    have hh : fderiv ℝ (fun y => hessianForm f y b c) x a = H a b c := by
      change fderiv ℝ (L ∘ hessianForm f) x a = _
      rw [fderiv_comp x L.differentiableAt hHd, L.fderiv]
      rfl
    rw [← hh, he, fderiv_fun_add (hdiff b c) (hdiff (J b) (J c)), hentry, hentry]
    rfl
  change H u (mulI v) w + H v (mulI w) u + H w (mulI u) v = 0
  rw [hD, hD, hD]
  change T u (J v) w + T u (J (J v)) (J w) +
    (T v (J w) u + T v (J (J w)) (J u)) +
    (T w (J u) v + T w (J (J u)) (J v)) = 0
  rw [complexStructure_sq v, complexStructure_sq w, complexStructure_sq u]
  simp only [map_neg, ContinuousLinearMap.neg_apply]
  have h₁ : T u (J v) w = T w u (J v) := (hT' _ _ _).trans (hT _ _ _)
  have h₂ : T v (J w) u = T u v (J w) := (hT' _ _ _).trans (hT _ _ _)
  have h₃ : T w (J u) v = T v w (J u) := (hT' _ _ _).trans (hT _ _ _)
  rw [h₁, h₂, h₃]
  ring

private theorem mixed_fderiv_parameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {z : E} (hF : ContDiffAt ℝ 2 F (0, z))
    (hnear : ∀ᶠ p in nhds (0, z), DifferentiableAt ℝ F p) (u : E) :
    fderiv ℝ (fun x => fderiv ℝ (fun t => F (t, x)) 0 1) z u =
      fderiv ℝ (fun t => fderiv ℝ (fun x => F (t, x)) z u) 0 1 := by
  let D := fderiv ℝ F
  let U : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  let W : ℝ →L[ℝ] ℝ × E := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)
  have hU (t : ℝ) (x : E) : HasFDerivAt (fun y => (t, y)) U x := by
    exact (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hW (x : E) (t : ℝ) : HasFDerivAt (fun s => (s, x)) W t := by
    exact (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  let L (p : ℝ × E) := ContinuousLinearMap.apply ℝ ℝ p
  have hD : DifferentiableAt ℝ D (0, z) :=
    (hF.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
  have hl : (fun x => fderiv ℝ (fun t => F (t, x)) 0 1) =ᶠ[nhds z]
      fun x => L (1, 0) (D (0, x)) := by
    filter_upwards [(hU 0 z).continuousAt.preimage_mem_nhds hnear] with x hx
    exact DFunLike.congr_fun ((hx.hasFDerivAt).comp 0 (hW x 0)).fderiv 1
  have hr : (fun t => fderiv ℝ (fun x => F (t, x)) z u) =ᶠ[nhds 0]
      fun t => L (0, u) (D (t, z)) := by
    filter_upwards [(hW z 0).continuousAt.preimage_mem_nhds hnear] with t ht
    exact DFunLike.congr_fun ((ht.hasFDerivAt).comp z (hU t z)).fderiv u
  rw [hl.fderiv_eq, hr.fderiv_eq]
  have hl' := ((L (1, 0)).hasFDerivAt.comp (0, z) hD.hasFDerivAt).comp z (hU 0 z)
  have hr' := ((L (0, u)).hasFDerivAt.comp (0, z) hD.hasFDerivAt).comp 0 (hW z 0)
  change (fderiv ℝ (((L (1, 0)) ∘ D) ∘ (fun x => (0, x))) z) u =
    (fderiv ℝ (((L (0, u)) ∘ D) ∘ (fun t => (t, z))) 0) 1
  rw [hl'.fderiv, hr'.fderiv]
  exact hF.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]) (0, u) (1, 0)

private theorem mixed_fderiv_parameter_right_differentiable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {z : E} (hF : ContDiffAt ℝ 2 F (0, z))
    (hnear : ∀ᶠ p in nhds (0, z), DifferentiableAt ℝ F p) (u : E) :
    DifferentiableAt ℝ (fun t => fderiv ℝ (fun x => F (t, x)) z u) 0 := by
  let D := fderiv ℝ F
  let U : E →L[ℝ] ℝ × E := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  have hU (t : ℝ) : HasFDerivAt (fun y => (t, y)) U z := by
    exact (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hw : DifferentiableAt ℝ (fun t : ℝ => (t, z)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const z)
  have hr : (fun t => fderiv ℝ (fun x => F (t, x)) z u) =ᶠ[nhds 0]
      fun t => D (t, z) (0, u) := by
    filter_upwards [hw.continuousAt.preimage_mem_nhds hnear] with t ht
    exact DFunLike.congr_fun ((ht.hasFDerivAt).comp z (hU t)).fderiv u
  apply DifferentiableAt.congr_of_eventuallyEq _ hr
  have hD : DifferentiableAt ℝ D (0, z) :=
    (hF.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ (0, u)).differentiableAt.comp (0, z) hD).comp 0 hw

private theorem mixed_divergence_zero {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ι → E)
    {F : ι → ℝ × E → ℝ} {z : E}
    (hF : ∀ i, ContDiffAt ℝ 2 (F i) (0, z))
    (hnear : ∀ i, ∀ᶠ p in nhds (0, z), DifferentiableAt ℝ (F i) p)
    (hzero : ∀ᶠ t : ℝ in nhds 0,
      ∑ i, fderiv ℝ (fun x => F i (t, x)) z (b i) = 0) :
    ∑ i, fderiv ℝ (fun x => fderiv ℝ (fun t => F i (t, x)) 0 1) z (b i) = 0 := by
  simp_rw [mixed_fderiv_parameter (hF _) (hnear _)]
  rw [← ContinuousLinearMap.sum_apply, ← fderiv_fun_sum
    (fun i _ => mixed_fderiv_parameter_right_differentiable (hF i) (hnear i) (b i))]
  have he : (fun t : ℝ => ∑ i, fderiv ℝ (fun x => F i (t, x)) z (b i)) =ᶠ[nhds 0]
      fun _ => 0 := hzero
  rw [he.fderiv_eq, fderiv_const_apply, ContinuousLinearMap.zero_apply]

private noncomputable def cofactorVariation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Real.sqrt A.det • (((A⁻¹ * K).trace / 2) • A⁻¹ - A⁻¹ * K * A⁻¹)

private theorem cofactorVariation_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A K : Matrix ι ι ℝ) (hp : 0 < A.det) (i j : ι) :
    fderiv ℝ (fun t : ℝ => densityCofactor (A + t • K) i j) 0 1 =
      cofactorVariation A K i j := by
  have hL : ContDiffAt ℝ 1 (fun t : ℝ => A + t • K) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have h0 : A + (0 : ℝ) • K = A := by simp
  have hD : fderiv ℝ (fun t : ℝ => A + t • K) 0 1 = K := by
    have ht : HasFDerivAt (fun t : ℝ => A + t • K)
        ((0 : ℝ →L[ℝ] Matrix ι ι ℝ) + (ContinuousLinearMap.id ℝ ℝ).smulRight K) 0 :=
      (hasFDerivAt_const A (0 : ℝ)).fun_add ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).smul_const K)
    rw [ht.fderiv, zero_add]
    change (1 : ℝ) • K = K
    exact one_smul ℝ K
  have hp' : 0 < (A + (0 : ℝ) • K).det := by rw [h0]; exact hp
  rw [fderiv_densityCofactor_entry hL hp', h0, hD]
  simp only [cofactorVariation, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]

set_option maxHeartbeats 700000 in
private theorem cofactorVariation_divergence_zero {n : ℕ}
    {G H : Coordinates n → MetricForm n} {z : Coordinates n}
    (hG : ∀ᶠ x in nhds z, ContDiffAt ℝ 2 G x)
    (hH : ∀ᶠ x in nhds z, ContDiffAt ℝ 2 H x)
    (hSymG : ∀ᶠ x in nhds z, ∀ u v, G x u v = G x v u)
    (hSymH : ∀ᶠ x in nhds z, ∀ u v, H x u v = H x v u)
    (hHermG : ∀ᶠ x in nhds z, ∀ u v, G x (mulI u) (mulI v) = G x u v)
    (hHermH : ∀ᶠ x in nhds z, ∀ u v, H x (mulI u) (mulI v) = H x u v)
    (hpos : 0 < (metricMatrix (G z)).det)
    (hclosedG : ∀ u v w, let D := fderiv ℝ G z
      D u (mulI v) w + D v (mulI w) u + D w (mulI u) v = 0)
    (hclosedH : ∀ u v w, let D := fderiv ℝ H z
      D u (mulI v) w + D v (mulI w) u + D w (mulI u) v = 0)
    (j : Fin n × Fin 2) :
    ∑ i, fderiv ℝ (fun x => cofactorVariation (metricMatrix (G x)) (metricMatrix (H x)) i j) z
      (realCoordinateBasis n i) = 0 := by
  let A := fun x => metricMatrix (G x)
  let K := fun x => metricMatrix (H x)
  let C (p : ℝ × Coordinates n) := A p.2 + p.1 • K p.2
  let F (i : Fin n × Fin 2) (p : ℝ × Coordinates n) := densityCofactor (C p) i j
  let b := realCoordinateBasis n
  have hA : ∀ᶠ x in nhds z, ContDiffAt ℝ 2 A x := hG.mono fun _ hx => metricMatrix_contDiffAt hx
  have hK : ∀ᶠ x in nhds z, ContDiffAt ℝ 2 K x := hH.mono fun _ hx => metricMatrix_contDiffAt hx
  have hC : ∀ᶠ p in nhds (0, z), ContDiffAt ℝ 2 C p := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hA,
      continuous_snd.continuousAt.preimage_mem_nhds hK] with p hp hq
    exact ((show ContDiffAt ℝ 2 A p.2 from hp).comp p contDiff_snd.contDiffAt).add
      (contDiff_fst.contDiffAt.smul ((show ContDiffAt ℝ 2 K p.2 from hq).comp p contDiff_snd.contDiffAt))
  have hp : ∀ᶠ p in nhds (0, z), 0 < (C p).det := by
    apply continuousAt_const.eventually_lt ((contDiffAt_matrix_det hC.self_of_nhds).continuousAt)
    simpa [C] using hpos
  have hF : ∀ i, ∀ᶠ p in nhds (0, z), ContDiffAt ℝ 2 (F i) p := by
    intro i
    filter_upwards [hC, hp] with p hc hp'
    exact contDiffAt_matrix_entry (densityCofactor_contDiffAt hc hp'.ne') i j
  have hmatrix (t : ℝ) (x : Coordinates n) : C (t, x) = metricMatrix (G x + t • H x) := by
    ext i l
    rfl
  have hG₁ : ContDiffAt ℝ 1 G z := hG.self_of_nhds.of_le (by norm_num)
  have hH₁ : ContDiffAt ℝ 1 H z := hH.self_of_nhds.of_le (by norm_num)
  have hzero : ∀ᶠ t : ℝ in nhds 0, ∑ i, fderiv ℝ (fun x => F i (t, x)) z (b i) = 0 := by
    have ht : ContinuousAt (fun t : ℝ => (t, z)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.preimage_mem_nhds hp] with t ht
    have hc : ContDiffAt ℝ 1 (fun x => G x + t • H x) z :=
      hG₁.add (hH₁.const_smul t)
    have hs : ∀ᶠ x in nhds z, ∀ u v, (G x + t • H x) u v = (G x + t • H x) v u := by
      filter_upwards [hSymG, hSymH] with x hx hy
      intro u v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hx u v, hy u v]
    have hh : ∀ᶠ x in nhds z, ∀ u v,
        (G x + t • H x) (mulI u) (mulI v) = (G x + t • H x) u v := by
      filter_upwards [hHermG, hHermH] with x hx hy
      intro u v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hx u v, hy u v]
    have hclosed (u v w : Coordinates n) :
        let D := fderiv ℝ (fun x => G x + t • H x) z
        D u (mulI v) w + D v (mulI w) u + D w (mulI u) v = 0 := by
      have hd := (hH₁.differentiableAt one_ne_zero).const_smul t
      change let D := fderiv ℝ (fun x => G x + (t • H) x) z
        D u (mulI v) w + D v (mulI w) u + D w (mulI u) v = 0
      rw [fderiv_fun_add (hG₁.differentiableAt one_ne_zero) hd,
        fderiv_const_smul (hH₁.differentiableAt one_ne_zero)]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      linear_combination hclosedG u v w + t * hclosedH u v w
    have ht' : 0 < (C (t, z)).det := ht
    rw [hmatrix] at ht'
    have hc' := densityCofactor_divergence_zero hc hs hh ht' hclosed j
    have he (i : Fin n × Fin 2) : (fun x => F i (t, x)) =
        (fun x => densityCofactor (metricMatrix (G x + t • H x)) i j) := by
      funext x
      exact congrArg (fun B => densityCofactor B i j) (hmatrix t x)
    simpa only [he] using (show ∑ i, fderiv ℝ (fun x => F i (t, x)) z (b i) = 0 from by
      simp_rw [he]
      exact hc')
  have hm := mixed_divergence_zero b (fun i => (hF i).self_of_nhds)
    (fun i => (hF i).mono fun _ h => h.differentiableAt (by norm_num)) hzero
  have hp' : ∀ᶠ x in nhds z, 0 < (A x).det := by
    apply continuousAt_const.eventually_lt ((contDiffAt_matrix_det hA.self_of_nhds).continuousAt)
    exact hpos
  have he (i : Fin n × Fin 2) :
      (fun x => fderiv ℝ (fun t => F i (t, x)) 0 1) =ᶠ[nhds z]
        fun x => cofactorVariation (A x) (K x) i j := by
    filter_upwards [hp'] with x hx
    exact cofactorVariation_entry (A x) (K x) hx i j
  simp_rw [(he _).fderiv_eq (𝕜 := ℝ)] at hm
  exact hm

private noncomputable def hessianFluxMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ((A⁻¹ * K).trace / 2) • A⁻¹ - A⁻¹ * K * A⁻¹

private theorem contDiffAt_matrix_mul {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {A K : E → Matrix ι ι ℝ} {z : E}
    (hA : ContDiffAt ℝ r A z) (hK : ContDiffAt ℝ r K z) :
    ContDiffAt ℝ r (fun x => A x * K x) z := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (contDiffAt_matrix_entry hA i k).mul (contDiffAt_matrix_entry hK k j)

private theorem hessianFluxMatrix_contDiffAt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {A K : E → Matrix ι ι ℝ} {z : E}
    (hA : ContDiffAt ℝ r A z) (hK : ContDiffAt ℝ r K z) (hp : (A z).det ≠ 0) :
    ContDiffAt ℝ r (fun x => hessianFluxMatrix (A x) (K x)) z := by
  have hi := contDiffAt_matrix_inv hA hp
  have hm := contDiffAt_matrix_mul hi hK
  have ht : ContDiffAt ℝ r (fun x => ((A x)⁻¹ * K x).trace) z := by
    simp only [Matrix.trace, Matrix.diag]
    exact ContDiffAt.sum fun i _ => contDiffAt_matrix_entry hm i i
  exact ((ht.div_const 2).smul hi).sub (contDiffAt_matrix_mul hm hi)

private theorem hessianFluxMatrix_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B K L P : Matrix ι ι ℝ} (hp : A.PosDef)
    (hA : A = Pᵀ * B * P) (hK : K = Pᵀ * L * P) :
    P * hessianFluxMatrix A K * Pᵀ = hessianFluxMatrix B L := by
  have hi := inv_congr_cancel hp hA
  have ht : (A⁻¹ * K).trace = (B⁻¹ * L).trace := by
    rw [hK, ← hi]
    calc
      _ = ((A⁻¹ * Pᵀ * L) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (A⁻¹ * Pᵀ * L)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  simp only [hessianFluxMatrix, ht, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, hi]
  congr 1
  rw [hK, ← hi]
  simp only [Matrix.mul_assoc]

private theorem tensorNormSq_vec_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A K : Matrix ι ι ℝ} (hA : A.PosDef) (hK : Kᵀ = K) :
    tensorNormSq A K.vec = (A⁻¹ * K * A⁻¹ * K).trace := by
  have hAt : (A⁻¹)ᵀ = A⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  rw [tensorNormSq, Matrix.kronecker_mulVec_vec, hAt, Matrix.vec_dotProduct_vec, hK]
  rw [Matrix.trace_mul_comm]

private theorem hessianFlux_trace_second {n : ℕ} {G : OMA.S_mo_160659.MetricForm n}
    (hs : ∀ u v, G u v = G v u) (hp : ∀ u ≠ 0, 0 < G u u)
    (hJ : ∀ u v, G (OMA.S_mo_160659.mulI u) (OMA.S_mo_160659.mulI v) = G u v)
    {f : OMA.S_mo_160659.Coordinates n → ℝ} {z : OMA.S_mo_160659.Coordinates n}
    (hf : ContDiffAt ℝ ∞ f z) :
    let A := OMA.S_mo_160659.metricMatrix G
    let K := hessianMatrix f z
    let S := OMA.S_mo_160659.metricMatrix (fderiv ℝ (fderiv ℝ f) z)
    (hessianFluxMatrix A K * S).trace =
      (((A⁻¹ * K).trace / 2) ^ 2 - tensorNormSq A K.vec / 2) := by
  let A := metricMatrix G
  let K := hessianMatrix f z
  let S := metricMatrix (fderiv ℝ (fderiv ℝ f) z)
  let b := realCoordinateBasis n
  let J := complexStructure n
  let P := LinearMap.toMatrix b b J.toLinearMap
  have hmat (F : MetricForm n) : (metricBilin F).toMatrix b = metricMatrix F := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hP : Pᵀ * A * P = A := by
    have hG : (metricBilin G).comp J.toLinearMap J.toLinearMap = metricBilin G := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      exact hJ u v
    change Pᵀ * metricMatrix G * P = metricMatrix G
    rw [← hmat, ← LinearMap.BilinForm.toMatrix_comp b b, hG]
  have hPK : Pᵀ * K * P = K := by
    have hB : (hessianBilin f z).comp J.toLinearMap J.toLinearMap = hessianBilin f z := by
      apply LinearMap.ext
      intro u
      apply LinearMap.ext
      intro v
      exact hessianBilin_hermitian hf u v
    change Pᵀ * (hessianBilin f z).toMatrix b * P = (hessianBilin f z).toMatrix b
    rw [← LinearMap.BilinForm.toMatrix_comp b b, hB]
  have hKt : Kᵀ = K := by
    ext i j
    simp only [K, Matrix.transpose_apply, hessianMatrix, LinearMap.BilinForm.toMatrix_apply]
    exact hessianBilin_symmetric hf (b j) (b i)
  have hK : K = Pᵀ * S * P + S := by
    change hessianMatrix f z = Pᵀ * metricMatrix (fderiv ℝ (fderiv ℝ f) z) * P + S
    rw [← hmat, ← LinearMap.BilinForm.toMatrix_comp b b]
    ext i j
    simp only [hessianMatrix, Matrix.add_apply, LinearMap.BilinForm.toMatrix_apply]
    exact conjugateHessian_apply hf (b i) (b j)
  let Q := hessianFluxMatrix A K
  have hPD := metricMatrix_posDef hs hp
  have hQ : P * Q * Pᵀ = Q := hessianFluxMatrix_congr hPD hP.symm hPK.symm
  have hv : (Q * (Pᵀ * S * P)).trace = (Q * S).trace := by
    calc
      _ = ((Q * Pᵀ * S) * P).trace := by simp only [Matrix.mul_assoc]
      _ = (P * (Q * Pᵀ * S)).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, hQ]
  have htr : (Q * K).trace = 2 * (Q * S).trace := by
    calc
      _ = (Q * (Pᵀ * S * P + S)).trace := congrArg (fun B => (Q * B).trace) hK
      _ = _ := by rw [Matrix.mul_add, Matrix.trace_add, hv]; ring
  have hc : (Q * K).trace = ((A⁻¹ * K).trace / 2) * (A⁻¹ * K).trace -
      (A⁻¹ * K * A⁻¹ * K).trace := by
    simp only [Q, hessianFluxMatrix, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
  change (Q * S).trace = _
  rw [tensorNormSq_vec_eq_trace hPD hKt]
  linarith

section HessianChartExplicit

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] [MeasurableSpace M]
private theorem hessian_chart_change_matrix (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    let e' := chartAt (Coordinates n) x
    let A := metricMatrix (g.metric c (e x))
    let B := metricMatrix (g.metric x (e' x))
    let K := hessianMatrix (fun z => v (e.symm z)) (e x)
    let K' := hessianMatrix (fun z => v (e'.symm z)) (e' x)
    let D := fderiv ℝ (fun z => e' (e.symm z)) (e x)
    let b := realCoordinateBasis n
    let P := LinearMap.toMatrix b b D.toLinearMap
    A = Pᵀ * B * P ∧ K = Pᵀ * K' * P := by
  let e := chartAt (Coordinates n) c
  let e' := chartAt (Coordinates n) x
  have hx' : x ∈ e'.source := mem_chart_source (H := Coordinates n) x
  have hz : e x ∈ e.target := e.map_source hx
  have hz' : e' x ∈ e'.target := e'.map_source hx'
  let T := e.symm.trans e'
  have hTx : e x ∈ T.source := by
    refine ⟨hz, ?_⟩
    change e.symm (e x) ∈ e'.source
    rwa [e.left_inv hx]
  have htrans : ContDiffOn ℂ ∞ T T.source := by
    let I := 𝓘(ℂ, Coordinates n)
    have h := I.contDiffOn_extendCoordChange
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) c)
      (IsManifold.chart_mem_maximalAtlas (I := I) (n := ∞) x)
    rw [I.extendCoordChange_source] at h
    have hsource : I '' T.source = T.source := Set.image_id _
    rw [hsource] at h
    exact h
  have hTval : T (e x) = e' x := by
    change e' (e.symm (e x)) = e' x
    rw [e.left_inv hx]
  let F := fun z => v (e.symm z)
  let F' := fun z => v (e'.symm z)
  have hcomp : F =ᶠ[nhds (e x)] F' ∘ T := by
    filter_upwards [T.open_source.mem_nhds hTx] with z hz
    change v (e.symm z) = v (e'.symm (e' (e.symm z)))
    have hz' : e.symm z ∈ e'.source := hz.2
    exact congrArg v (e'.left_inv hz').symm
  let D := (fderiv ℝ T (e x)).toLinearMap
  let b := realCoordinateBasis n
  let P := LinearMap.toMatrix b b D
  let A := metricMatrix (g.metric c (e x))
  let B := metricMatrix (g.metric x (e' x))
  let H := hessianBilin F (e x)
  let H' := hessianBilin F' (e' x)
  have hG : metricBilin (g.metric c (e x)) = (metricBilin (g.metric x (e' x))).comp D D := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    exact g.compatible c x x hx hx' u w
  have hmat (G : MetricForm n) : (metricBilin G).toMatrix b = metricMatrix G := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  have hA : A = Pᵀ * B * P := by
    dsimp only [A, B]
    rw [← hmat, ← hmat, hG, LinearMap.BilinForm.toMatrix_comp b b]
  have hH : H = H'.comp D D := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    have h := conjugateHessian_pullback (htrans.contDiffAt (T.open_source.mem_nhds hTx))
      (hTval ▸ (hv.2 x).contDiffAt (e'.open_target.mem_nhds hz')) hcomp u w
    rw [hTval] at h
    exact h
  refine ⟨hA, ?_⟩
  change H.toMatrix b = Pᵀ * H'.toMatrix b * P
  rw [hH, LinearMap.BilinForm.toMatrix_comp b b]

end HessianChartExplicit

section HessianIntegral

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private noncomputable def chartHessianFlux (g : KahlerMetric n M) (v : M → ℝ) (c : M)
    (z : Coordinates n) : Coordinates n :=
  let b := realCoordinateBasis n
  let f := fun w => v ((chartAt (Coordinates n) c).symm w)
  let A := metricMatrix (g.metric c z)
  let K := metricMatrix (hessianForm f z)
  b.equivFun.symm ((hessianFluxMatrix A K).mulVec (fun i => fderiv ℝ f z (b i)))

private theorem hessianForm_matrix {f : Coordinates n → ℝ} {z : Coordinates n}
    (hf : ContDiffAt ℝ ∞ f z) :
    metricMatrix (hessianForm f z) = hessianMatrix f z := by
  ext i j
  rw [hessianMatrix, LinearMap.BilinForm.toMatrix_apply]
  exact hessianForm_eq_bilin hf _ _

private theorem chartHessianFlux_contDiffOn (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c : M) :
    ContDiffOn ℝ 1 (chartHessianFlux g v c) (chartAt (Coordinates n) c).target := by
  let e := chartAt (Coordinates n) c
  let b := realCoordinateBasis n
  let f := fun w => v (e.symm w)
  refine fun z hz => (show ContDiffAt ℝ 1 _ z from ?_).contDiffWithinAt
  have hG : ContDiffAt ℝ 1 (g.metric c) z :=
    ((g.smooth c).contDiffAt (e.open_target.mem_nhds hz)).of_le (by simp)
  have hf : ContDiffAt ℝ ∞ f z := (hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) z :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ f) z from hf.fderiv_right (by simp)).of_le (by simp)
  have hH : ContDiffAt ℝ 1 (hessianForm f) z := (hessianForm_contDiffAt hf).of_le (by simp)
  have hp := metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)
  have hB := hessianFluxMatrix_contDiffAt (metricMatrix_contDiffAt hG)
    (metricMatrix_contDiffAt hH) hp.det_pos.ne'
  let L := b.equivFun.symm.toLinearMap.toContinuousLinearMap
  apply L.contDiff.contDiffAt.comp
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  let Lj := ContinuousLinearMap.apply ℝ ℝ (b j)
  exact (contDiffAt_matrix_entry hB i j).mul (Lj.contDiff.contDiffAt.comp z hd)

private theorem chartHessianFlux_transition (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c x : M)
    (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    let e' := chartAt (Coordinates n) x
    fderiv ℝ (fun z => e' (e.symm z)) (e x) (chartHessianFlux g v c (e x)) =
      chartHessianFlux g v x (e' x) := by
  let e := chartAt (Coordinates n) c
  let e' := chartAt (Coordinates n) x
  let b := realCoordinateBasis n
  let D := fderiv ℝ (fun z => e' (e.symm z)) (e x)
  let P := LinearMap.toMatrix b b D.toLinearMap
  let A := metricMatrix (g.metric c (e x))
  let A' := metricMatrix (g.metric x (e' x))
  let f := fun z => v (e.symm z)
  let f' := fun z => v (e'.symm z)
  let K := metricMatrix (hessianForm f (e x))
  let K' := metricMatrix (hessianForm f' (e' x))
  let d := fderiv ℝ f (e x)
  let d' := fderiv ℝ f' (e' x)
  have hz := e.map_source hx
  have hz' := e'.map_source (mem_chart_source (H := Coordinates n) x)
  have hf := (hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
  have hf' := (hv.2 x).contDiffAt (e'.open_target.mem_nhds hz')
  have hAK : A = Pᵀ * A' * P ∧ hessianMatrix f (e x) = Pᵀ * hessianMatrix f' (e' x) * P :=
    hessian_chart_change_matrix g hv c x hx
  have hK : K = Pᵀ * K' * P := by
    change metricMatrix (hessianForm f (e x)) = Pᵀ * metricMatrix (hessianForm f' (e' x)) * P
    rw [hessianForm_matrix hf, hessianForm_matrix hf']
    exact hAK.2
  have hd : d = d'.comp D := chartDifferential_transition (fun c => (hv.2 c).of_le (by simp)) c x hx
  have hh : (fun i => d (b i)) = Pᵀ.mulVec (fun i => d' (b i)) := by
    funext i
    have h := DFunLike.congr_fun hd (b i)
    change d (b i) = d' (D (b i)) at h
    rw [h, ← b.sum_repr (D (b i)), map_sum]
    simp only [P, Matrix.mulVec, dotProduct, transpose_apply, LinearMap.toMatrix_apply,
      map_smul, smul_eq_mul, mul_comm]
    rfl
  have hp := metricMatrix_posDef (g.symmetric c (e x) hz) (g.positive c (e x) hz)
  have hB := hessianFluxMatrix_congr hp hAK.1 hK
  change P * hessianFluxMatrix A K * Pᵀ = hessianFluxMatrix A' K' at hB
  have hrepr (w : Coordinates n) : b.equivFun (D w) = P.mulVec (b.equivFun w) :=
    (LinearMap.toMatrix_mulVec_repr b b D.toLinearMap w).symm
  apply b.equivFun.injective
  change b.equivFun (D (b.equivFun.symm ((hessianFluxMatrix A K).mulVec (fun i => d (b i))))) =
    b.equivFun (b.equivFun.symm ((hessianFluxMatrix A' K').mulVec (fun i => d' (b i))))
  rw [b.equivFun.apply_symm_apply, hh]
  rw [hrepr, b.equivFun.apply_symm_apply]
  have hB' : P * (hessianFluxMatrix A K * Pᵀ) = hessianFluxMatrix A' K' := by
    rw [← Matrix.mul_assoc, hB]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, hB']

private theorem chartHessianFlux_divergence (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c : M) (z : Coordinates n)
    (hz : z ∈ (chartAt (Coordinates n) c).target) :
    let e := chartAt (Coordinates n) c
    let b := realCoordinateBasis n
    ∑ i, fderiv ℝ (fun w => realChartDensity g c w * b.repr (chartHessianFlux g v c w) i) z (b i) =
      realChartDensity g c z * ((negativeLaplacian g v (e.symm z)) ^ 2 -
        hessianNormSq g v (e.symm z) / 2) := by
  let e := chartAt (Coordinates n) c
  let b := realCoordinateBasis n
  let f := fun w => v (e.symm w)
  let A := fun w => metricMatrix (g.metric c w)
  let K := fun w => metricMatrix (hessianForm f w)
  let C := fun w => cofactorVariation (A w) (K w)
  let d (j : Fin n × Fin 2) := fun w => fderiv ℝ f w (b j)
  let S := metricMatrix (fderiv ℝ (fderiv ℝ f) z)
  let k : ℝ := n.factorial
  let ρ := Real.sqrt (A z).det
  have hGnear : ∀ᶠ w in nhds z, ContDiffAt ℝ ∞ (g.metric c) w :=
    Filter.Eventually.mono (e.open_target.mem_nhds hz) fun w hw =>
      (g.smooth c).contDiffAt (e.open_target.mem_nhds hw)
  have hfnear : ∀ᶠ w in nhds z, ContDiffAt ℝ ∞ f w :=
    Filter.Eventually.mono (e.open_target.mem_nhds hz) fun w hw =>
      (hv.2 c).contDiffAt (e.open_target.mem_nhds hw)
  have hf := hfnear.self_of_nhds
  have hHnear : ∀ᶠ w in nhds z, ContDiffAt ℝ ∞ (hessianForm f) w :=
    hfnear.mono fun _ hw => hessianForm_contDiffAt hw
  have hAp := metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)
  have hC (i j : Fin n × Fin 2) : DifferentiableAt ℝ (fun w => C w i j) z := by
    have hA := metricMatrix_contDiffAt hGnear.self_of_nhds
    have hK := metricMatrix_contDiffAt hHnear.self_of_nhds
    have hC : ContDiffAt ℝ ∞ C z := ((contDiffAt_matrix_det hA).sqrt hAp.det_pos.ne').smul
      (hessianFluxMatrix_contDiffAt hA hK hAp.det_pos.ne')
    exact (contDiffAt_matrix_entry hC i j).differentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ f) z from hf.fderiv_right (by simp)).differentiableAt (by simp)
  have hd (j : Fin n × Fin 2) : DifferentiableAt ℝ (d j) z :=
    (ContinuousLinearMap.apply ℝ ℝ (b j)).differentiableAt.comp z hdf
  have hdv (i j : Fin n × Fin 2) : fderiv ℝ (d j) z (b i) = S i j := by
    let L := ContinuousLinearMap.apply ℝ ℝ (b j)
    change fderiv ℝ (L ∘ fderiv ℝ f) z (b i) = _
    rw [fderiv_comp _ L.differentiableAt hdf, L.fderiv]
    rfl
  have hform (i : Fin n × Fin 2) :
      (fun w => realChartDensity g c w * b.repr (chartHessianFlux g v c w) i) =
        fun w => k * ∑ j, C w i j * d j w := by
    funext w
    change (k * Real.sqrt (A w).det) *
      b.equivFun (b.equivFun.symm ((hessianFluxMatrix (A w) (K w)).mulVec (fun j => d j w))) i = _
    rw [b.equivFun.apply_symm_apply]
    simp only [C, cofactorVariation, hessianFluxMatrix, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
  have hcalc (i : Fin n × Fin 2) :
      fderiv ℝ (fun w => k * ∑ j, C w i j * d j w) z (b i) =
        k * ∑ j, (d j z * fderiv ℝ (fun w => C w i j) z (b i) + C z i j * S i j) := by
    have hprod (j : Fin n × Fin 2) : DifferentiableAt ℝ (fun w => C w i j * d j w) z :=
      (hC i j).mul (hd j)
    rw [fderiv_const_mul (DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hprod j) k,
      fderiv_fun_sum (fun j _ => hprod j)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (hC i j) (hd j)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, add_comm]
    rw [hdv]
  have hzero (j : Fin n × Fin 2) : ∑ i, fderiv ℝ (fun w => C w i j) z (b i) = 0 :=
    cofactorVariation_divergence_zero
      (hGnear.mono fun _ h => h.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
      (hHnear.mono fun _ h => h.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
      (Filter.Eventually.mono (e.open_target.mem_nhds hz) fun w hw => g.symmetric c w hw)
      (hfnear.mono fun _ h u v => by
        rw [hessianForm_eq_bilin h, hessianForm_eq_bilin h, hessianBilin_symmetric h])
      (Filter.Eventually.mono (e.open_target.mem_nhds hz) fun w hw => g.hermitian c w hw)
      (hfnear.mono fun _ h u v => by
        rw [hessianForm_eq_bilin h, hessianForm_eq_bilin h, hessianBilin_hermitian h])
      hAp.det_pos (g.closed c z hz) (hessianForm_closed hf hfnear) j
  have hsumzero :
      ∑ i, ∑ j, d j z * fderiv ℝ (fun w => C w i j) z (b i) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, hzero, mul_zero]
  have hS (i j : Fin n × Fin 2) : S i j = S j i :=
    hf.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top) (b i) (b j)
  have hsumtrace : ∑ i, ∑ j, C z i j * S i j = ρ * (hessianFluxMatrix (A z) (K z) * S).trace := by
    change ∑ i, ∑ j, (ρ * hessianFluxMatrix (A z) (K z) i j) * S i j = _
    simp only [mul_assoc,
      ← Finset.mul_sum, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hS i j]
  have hK : K z = hessianMatrix f z := hessianForm_matrix hf
  have hl := negativeLaplacian_in_chart g hv c (e.symm z) (e.map_target hz)
  change negativeLaplacian g v (e.symm z) =
    -((A (e (e.symm z)))⁻¹ * hessianMatrix f (e (e.symm z))).trace / 2 at hl
  rw [e.right_inv hz] at hl
  have hN := hessianNormSq_in_chart g hv c (e.symm z) (e.map_target hz)
  change hessianNormSq g v (e.symm z) =
    tensorNormSq (A (e (e.symm z))) (hessianCoordinates f (e (e.symm z))) at hN
  rw [e.right_inv hz, ← hessianMatrix_vec] at hN
  change ∑ i, fderiv ℝ (fun w => realChartDensity g c w * b.repr (chartHessianFlux g v c w) i) z (b i) = _
  simp_rw [hform, hcalc]
  rw [← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [hsumzero, zero_add, hsumtrace, hK, hessianFlux_trace_second
    (g.symmetric c z hz) (g.positive c z hz) (g.hermitian c z hz) hf, hl, hN]
  change k * (ρ * _) = k * ρ * _
  ring

private theorem kahler_integrated_hessian (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge]
    {v : M → ℝ} (hv : IsSmoothTest (n := n) v) :
    (∫ x, hessianNormSq g v x ∂g.topWedge) / 2 =
      ∫ x, (negativeLaplacian g v x) ^ 2 ∂g.topWedge := by
  have hL := (negativeLaplacian_continuous g hv).pow 2
  have hH := (hessianNormSq_continuous g hv).div_const 2
  have hI := integral_eq_zero_of_chart_divergence g (hL.sub hH)
    (chartHessianFlux g v) (chartHessianFlux_contDiffOn g hv)
    (chartHessianFlux_transition g hv) (realChartDensity_contDiffOn g)
    (fun c z hz => chartHessianFlux_divergence g hv c z hz)
  change (∫ x, (negativeLaplacian g v x) ^ 2 - hessianNormSq g v x / 2 ∂g.topWedge) = 0 at hI
  rw [integral_sub (f := fun x => (negativeLaplacian g v x) ^ 2)
    (hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_div, sub_eq_zero] at hI
  exact hI.symm

end HessianIntegral

end ChartIntegration

section HessianAnalytic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

private theorem integral_product_sq_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f k : X → ℝ} (hf : Continuous f) (hk : Continuous k) :
    (∫ x, f x * k x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, k x ^ 2 ∂μ) := by
  have hf₂ : MemLp f 2 μ :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hk₂ : MemLp k 2 μ :=
    hk.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hHolder : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hh := integral_mul_norm_le_Lp_mul_Lq hHolder
    (by simpa using hf₂) (by simpa using hk₂)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hh
  have hAbs : |∫ x, f x * k x ∂μ| ≤ ∫ x, |f x| * |k x| ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      (norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * k x))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (hAbs.trans hh) 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (f x)),
    Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (k x))] at hsq

private theorem firstEigenvalue_sq_eq_hessian_of_laplacian (g : KahlerMetric n M)
    [IsProbabilityMeasure g.topWedge] {L : (M → ℝ) → M → ℝ}
    (hL : ∀ v, IsSmoothTest (n := n) v → Continuous (L v))
    (hEnergy : ∀ v, IsSmoothTest (n := n) v →
      (∫ x, gradientNormSq g v x ∂g.topWedge) =
        ∫ x, (v x - ∫ y, v y ∂g.topWedge) * L v x ∂g.topWedge)
    (hNorm : ∀ v, IsSmoothTest (n := n) v →
      (∫ x, hessianNormSq g v x ∂g.topWedge) / 2 =
        ∫ x, (L v x) ^ 2 ∂g.topWedge)
    (hEigen : ∃ v, IsSmoothTest (n := n) v ∧ ∀ x,
      L v x = firstEigenvalue g * (v x - ∫ y, v y ∂g.topWedge)) :
    firstEigenvalue g ^ 2 = sInf {q |
      ∃ v : M → ℝ, IsSmoothTest (n := n) v ∧
        q = ((∫ x, hessianNormSq g v x ∂g.topWedge) / 2) / variance v g.topWedge} := by
  let μ := g.topWedge
  let eig := firstEigenvalue g
  letI : Measure.IsOpenPosMeasure μ := topWedge_openPos g
  let E (v : M → ℝ) := ∫ x, gradientNormSq g v x ∂μ
  let S : Set ℝ := {q | ∃ v : M → ℝ, IsSmoothTest (n := n) v ∧
    q = ((∫ x, hessianNormSq g v x ∂μ) / 2) / variance v μ}
  change eig ^ 2 = sInf S
  have heig : 0 ≤ eig := firstEigenvalue_nonneg g (measure_univ (μ := μ))
  have hS : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro q ⟨v, hv, rfl⟩
    exact div_nonneg (div_nonneg (integral_nonneg (hessianNormSq_nonneg g v)) (by norm_num))
      (variance_nonneg _ _)
  obtain ⟨u, hu, hEig⟩ := hEigen
  have hS₀ : eig ^ 2 ∈ S := by
    refine ⟨u, hu, ?_⟩
    have hVar : 0 < variance u μ := test_variance_pos μ hu.1
    have hu_meas := (test_continuous hu.1).measurable.aemeasurable (μ := μ)
    rw [hNorm u hu, show L u = fun x => eig * (u x - ∫ y, u y ∂μ) from funext hEig]
    simp_rw [mul_pow]
    rw [integral_const_mul, ← variance_eq_integral hu_meas, mul_div_cancel_right₀ _ hVar.ne']
  apply le_antisymm ?_ (csInf_le hS hS₀)
  apply le_csInf ⟨_, hS₀⟩
  rintro q ⟨v, hv, rfl⟩
  let C := fun x => v x - ∫ y, v y ∂μ
  let V := variance v μ
  let Q := (∫ x, hessianNormSq g v x ∂μ) / 2
  change eig ^ 2 ≤ Q / V
  have hV : 0 < V := test_variance_pos μ hv.1
  have hRay : eig ≤ E v / V := by
    rw [show eig = firstEigenvalue g by rfl, firstEigenvalue_eq_variance g]
    apply csInf_le
    · exact ⟨0, by
        rintro q ⟨w, hw, rfl⟩
        exact div_nonneg (integral_nonneg (gradientNormSq_nonneg g w)) (variance_nonneg _ _)⟩
    · exact ⟨v, hv.1, rfl⟩
  have hEV : eig * V ≤ E v := (le_div_iff₀ hV).mp hRay
  have hC : Continuous C := (test_continuous hv.1).sub continuous_const
  have hCS := integral_product_sq_le (μ := μ) hC (hL v hv)
  rw [← hEnergy v hv, ← hNorm v hv,
    ← variance_eq_integral (test_continuous hv.1).measurable.aemeasurable] at hCS
  change E v ^ 2 ≤ V * Q at hCS
  have hsq := (pow_le_pow_left₀ (mul_nonneg heig hV.le) hEV 2).trans hCS
  apply (le_div_iff₀ hV).mpr
  apply le_of_mul_le_mul_right _ hV
  rw [mul_pow] at hsq
  calc
    eig ^ 2 * V * V = eig ^ 2 * V ^ 2 := by ring
    _ ≤ V * Q := hsq
    _ = Q * V := mul_comm _ _

end HessianAnalytic

end OMA.KahlerComparison

-- The negative Laplacian on the real smooth submodule.

section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Manifold ContDiff BigOperators ENNReal Topology InnerProductSpace

namespace OMA.KahlerComparison
open OMA.S_mo_160659

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

def ChartSmooth (v : M → ℝ) : Prop :=
  ∀ c, ContDiffOn ℝ ∞ (v ∘ (chartAt (Coordinates n) c).symm) (chartAt (Coordinates n) c).target

theorem ChartSmooth.continuous {v : M → ℝ} (hv : ChartSmooth (n := n) v) : Continuous v :=
  chartEval_continuous (fun c => (hv c).continuousOn)
    (fun c x hx => (congrArg v ((chartAt (Coordinates n) c).left_inv hx)).symm)

theorem ChartSmooth.test_or_const [ConnectedSpace M] {v : M → ℝ} (hv : ChartSmooth (n := n) v) :
    IsSmoothTest (n := n) v ∨ ∃ a : ℝ, v = fun _ => a := by
  by_cases h : ∃ x, chartDifferential (n := n) v x ≠ 0
  · exact Or.inl ⟨⟨fun c => (hv c).of_le (by simp), h⟩, hv⟩
  push Not at h
  have hloc : IsLocallyConstant v := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro c
    let e := chartAt (Coordinates n) c
    have hc : c ∈ e.source := mem_chart_source (H := Coordinates n) c
    have hz := e.map_source hc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e c) hz
    have hzc : e c ∈ Metric.ball (e c) r := Metric.mem_ball_self hr
    let f := v ∘ e.symm
    have hd (z : Coordinates n) (hz' : z ∈ Metric.ball (e c) r) :
        DifferentiableAt ℝ f z :=
      ((hv c).contDiffAt (e.open_target.mem_nhds (hball hz'))).differentiableAt (by simp)
    have hzero (z : Coordinates n) (hz' : z ∈ Metric.ball (e c) r) : fderiv ℝ f z = 0 := by
      have hh := chartDifferential_transition (f := v) (fun c => (hv c).of_le (by simp))
        c (e.symm z) (e.map_target (hball hz'))
      change fderiv ℝ f (e (e.symm z)) = _ at hh
      rw [e.right_inv (hball hz'), h, ContinuousLinearMap.zero_comp] at hh
      exact hh
    have hf : EqOn f (fun _ => f (e c)) (Metric.ball (e c) r) := by
      apply Metric.isOpen_ball.eqOn_of_fderiv_eq (convex_ball _ _).isPreconnected
        (fun z hz => (hd z hz).differentiableWithinAt) (differentiableOn_const _)
      · intro z hz'
        rw [hzero z hz', fderiv_const_apply]
      · exact hzc
      · rfl
    filter_upwards [e.open_source.mem_nhds hc,
      (e.continuousAt hc).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with x hx hx'
    have hh := hf hx'
    change v (e.symm (e x)) = v (e.symm (e c)) at hh
    rwa [e.left_inv hx, e.left_inv hc] at hh
  let x₀ : M := Classical.choice (inferInstance : Nonempty M)
  exact Or.inr ⟨v x₀, funext fun x => hloc.apply_eq_of_isPreconnected isPreconnected_univ
    (mem_univ x) (mem_univ x₀)⟩

def smoothFunctions : Submodule ℝ (M → ℝ) where
  carrier := {v | ChartSmooth (n := n) v}
  zero_mem' := fun _ => contDiffOn_const
  add_mem' hf hg := fun c => (hf c).add (hg c)
  smul_mem' r _ hf := fun c => (hf c).const_smul r

noncomputable def chartSecond (g : KahlerMetric n M) (v : M → ℝ) (c : M)
    (z : Coordinates n) : ℝ :=
    let e := chartAt (Coordinates n) c
    let b := realCoordinateBasis n
    let f := v ∘ e.symm
    Neg.neg (∑ i, ∑ j, ((metricMatrix (g.metric c z))⁻¹) i j *
        fderiv ℝ (fun w => fderiv ℝ f w (b j)) z (b i))

theorem negativeLaplacian_second (g : KahlerMetric n M) {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) (c : M) (z : Coordinates n)
    (hz : z ∈ (chartAt (Coordinates n) c).target) :
    negativeLaplacian g v ((chartAt (Coordinates n) c).symm z) = chartSecond g v c z := by
  let e := chartAt (Coordinates n) c
  let b := realCoordinateBasis n
  let f := v ∘ e.symm
  have he := negativeLaplacian_in_chart g hv c (e.symm z) (e.map_target hz)
  change _ = -((metricMatrix (g.metric c (e (e.symm z))))⁻¹ *
    hessianMatrix f (e (e.symm z))).trace / 2 at he
  have hf : ContDiffAt ℝ ∞ f z := (hv.2 c).contDiffAt (e.open_target.mem_nhds hz)
  rw [e.right_inv hz, hessian_trace_eq_two_second_trace
    (g.symmetric c z hz) (g.positive c z hz) (g.hermitian c z hz) hf] at he
  rw [he, show ∀ a : ℝ, -(2 * a) / 2 = -a from fun a => by ring]
  simp only [chartSecond, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  let V := ContinuousLinearMap.apply ℝ ℝ (b j)
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z := hdf.differentiableAt (by simp)
  have hh := (V.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  change fderiv ℝ (fderiv ℝ f) z (b j) (b i) =
    fderiv ℝ (fun w => fderiv ℝ f w (b j)) z (b i)
  rw [hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) (b j) (b i)]
  exact (DFunLike.congr_fun hh (b i)).symm

noncomputable def smoothL (g : KahlerMetric n M) (v : M → ℝ) (x : M) : ℝ :=
  chartSecond g v x ((chartAt (Coordinates n) x) x)

theorem smoothL_eq (g : KahlerMetric n M) {v : M → ℝ} (hv : IsSmoothTest (n := n) v) :
    smoothL g v = negativeLaplacian g v := by
  funext x
  let e := chartAt (Coordinates n) x
  have hx : x ∈ e.source := mem_chart_source (H := Coordinates n) x
  have h := negativeLaplacian_second g hv x (e x) (e.map_source hx)
  rw [e.left_inv hx] at h
  exact h.symm

theorem chartSecond_const (g : KahlerMetric n M) (a : ℝ) (c : M) (z : Coordinates n) :
    chartSecond g (fun _ => a) c z = 0 := by
  simp [chartSecond, Function.comp_def]

theorem smoothL_in_chart [ConnectedSpace M] (g : KahlerMetric n M) {v : M → ℝ}
    (hv : ChartSmooth (n := n) v) (c : M) (z : Coordinates n)
    (hz : z ∈ (chartAt (Coordinates n) c).target) :
    smoothL g v ((chartAt (Coordinates n) c).symm z) = chartSecond g v c z := by
  rcases hv.test_or_const with hv | ⟨a, rfl⟩
  · rw [smoothL_eq g hv, negativeLaplacian_second g hv c z hz]
  · simp [smoothL, chartSecond_const]

theorem smoothL_continuous [ConnectedSpace M] (g : KahlerMetric n M) {v : M → ℝ}
    (hv : ChartSmooth (n := n) v) : Continuous (smoothL g v) := by
  rcases hv.test_or_const with hv | ⟨a, rfl⟩
  · rw [smoothL_eq g hv]
    exact negativeLaplacian_continuous g hv
  · rw [show smoothL g (fun _ => a) = fun _ => 0 from funext fun x => chartSecond_const g a x _]
    exact continuous_const

theorem chartSecond_add (g : KahlerMetric n M) {u v : M → ℝ}
    (hu : ChartSmooth (n := n) u) (hv : ChartSmooth (n := n) v) (c : M)
    (z : Coordinates n) (hz : z ∈ (chartAt (Coordinates n) c).target) :
    chartSecond g (u + v) c z = chartSecond g u c z + chartSecond g v c z := by
  let e := chartAt (Coordinates n) c
  let b := realCoordinateBasis n
  let f := u ∘ e.symm
  let k := v ∘ e.symm
  have hd (j : Fin n × Fin 2) :
      fderiv ℝ (fun w => fderiv ℝ ((u + v) ∘ e.symm) w (b j)) z =
        fderiv ℝ (fun w => fderiv ℝ f w (b j)) z + fderiv ℝ (fun w => fderiv ℝ k w (b j)) z := by
    have he : (fun w => fderiv ℝ ((u + v) ∘ e.symm) w (b j)) =ᶠ[nhds z]
        (fun w => fderiv ℝ f w (b j) + fderiv ℝ k w (b j)) := by
      filter_upwards [e.open_target.mem_nhds hz] with w hw
      have hf := ((hu c).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      have hk := ((hv c).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      change fderiv ℝ (fun x => f x + k x) w (b j) = _
      rw [fderiv_fun_add hf hk, ContinuousLinearMap.add_apply]
    have hD {a : Coordinates n → ℝ} (ha : ContDiffAt ℝ ∞ a z) :
        DifferentiableAt ℝ (fun w => fderiv ℝ a w (b j)) z := by
      have hh : ContDiffAt ℝ ∞ (fderiv ℝ a) z := ha.fderiv_right (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (b j)).differentiableAt.comp z (hh.differentiableAt (by simp))
    rw [he.fderiv_eq, fderiv_fun_add (hD ((hu c).contDiffAt (e.open_target.mem_nhds hz)))
      (hD ((hv c).contDiffAt (e.open_target.mem_nhds hz)))]
  simp only [chartSecond, e, b, f, k, hd, ContinuousLinearMap.add_apply, mul_add, Finset.sum_add_distrib, neg_add]

theorem chartSecond_smul (g : KahlerMetric n M) {v : M → ℝ}
    (hv : ChartSmooth (n := n) v) (a : ℝ) (c : M)
    (z : Coordinates n) (hz : z ∈ (chartAt (Coordinates n) c).target) :
    chartSecond g (a • v) c z = a * chartSecond g v c z := by
  let e := chartAt (Coordinates n) c
  let b := realCoordinateBasis n
  let f := v ∘ e.symm
  have hd (j : Fin n × Fin 2) :
      fderiv ℝ (fun w => fderiv ℝ ((a • v) ∘ e.symm) w (b j)) z =
        a • fderiv ℝ (fun w => fderiv ℝ f w (b j)) z := by
    have he : (fun w => fderiv ℝ ((a • v) ∘ e.symm) w (b j)) =ᶠ[nhds z]
        (fun w => a * fderiv ℝ f w (b j)) := by
      filter_upwards [e.open_target.mem_nhds hz] with w hw
      have hf := ((hv c).contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)
      change fderiv ℝ (fun x => a * f x) w (b j) = _
      rw [fderiv_const_mul hf, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hf : ContDiffAt ℝ ∞ f z := (hv c).contDiffAt (e.open_target.mem_nhds hz)
    have hD : DifferentiableAt ℝ (fun w => fderiv ℝ f w (b j)) z := by
      have hh : ContDiffAt ℝ ∞ (fderiv ℝ f) z := hf.fderiv_right (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (b j)).differentiableAt.comp z (hh.differentiableAt (by simp))
    rw [he.fderiv_eq, fderiv_const_mul hD]
  simp only [chartSecond, e, b, f, hd, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_neg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

noncomputable def smoothLLinear (g : KahlerMetric n M) :
    smoothFunctions (n := n) (M := M) →ₗ[ℝ] (M → ℝ) where
  toFun v := smoothL g v
  map_add' u v := funext fun x => chartSecond_add g u.2 v.2 x _
    ((chartAt _ x).map_source (mem_chart_source (H := Coordinates n) x))
  map_smul' a v := funext fun x => chartSecond_smul g v.2 a x _
    ((chartAt _ x).map_source (mem_chart_source (H := Coordinates n) x))

end OMA.KahlerComparison

end

section

open MeasureTheory Set ProbabilityTheory
open scoped Manifold ContDiff BigOperators ENNReal

namespace OMA.KahlerComparison
open OMA.S_mo_160659

section GreenMixed

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

noncomputable def mixedGradient (g : KahlerMetric n M) (w v : M → ℝ) (x : M) : ℝ :=
  chartDifferential w x (chartGradient g v x ((chartAt (Coordinates n) x) x))

theorem mixedGradient_in_chart (g : KahlerMetric n M) {w v : M → ℝ}
    (hw : IsTestFunction (n := n) w) (hv : IsSmoothTest (n := n) v)
    (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    mixedGradient g w v x =
      fderiv ℝ (fun z => w (e.symm z)) (e x) (chartGradient g v c (e x)) := by
  dsimp only
  rw [chartDifferential_transition hw.1 c x hx, ContinuousLinearMap.comp_apply,
    chartGradient_transition g hv c x hx]
  rfl

theorem mixedGradient_continuous (g : KahlerMetric n M) {w v : M → ℝ}
    (hw : IsTestFunction (n := n) w) (hv : IsSmoothTest (n := n) v) :
    Continuous (mixedGradient g w v) := by
  let F (c : M) (z : Coordinates n) :=
    fderiv ℝ (fun w' => w ((chartAt (Coordinates n) c).symm w')) z (chartGradient g v c z)
  apply chartEval_continuous (F := F)
  · intro c
    have hh : ContinuousOn (fderiv ℝ (fun z => w ((chartAt (Coordinates n) c).symm z)))
        (chartAt (Coordinates n) c).target := by
      exact (hw.1 c).continuousOn_fderiv_of_isOpen (chartAt (Coordinates n) c).open_target le_rfl
    exact hh.clm_apply (chartGradient_contDiffOn g hv c).continuousOn
  · exact mixedGradient_in_chart g hw hv

theorem kahler_green_formula_mixed (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge]
    {w v : M → ℝ} (hw : IsTestFunction (n := n) w) (hv : IsSmoothTest (n := n) v) (m : ℝ) :
    (∫ x, mixedGradient g w v x ∂g.topWedge) =
      ∫ x, (w x - m) * negativeLaplacian g v x ∂g.topWedge := by
  let F := fun x => mixedGradient g w v x - (w x - m) * negativeLaplacian g v x
  let U (c : M) (z : Coordinates n) := (w ((chartAt (Coordinates n) c).symm z) - m) • chartGradient g v c z
  have hE := mixedGradient_continuous g hw hv
  have hL : Continuous (fun x => (w x - m) * negativeLaplacian g v x) :=
    ((test_continuous hw).sub continuous_const).mul (negativeLaplacian_continuous g hv)
  have hU (c : M) : ContDiffOn ℝ 1 (U c) (chartAt (Coordinates n) c).target :=
    ((hw.1 c).sub contDiffOn_const).smul (chartGradient_contDiffOn g hv c)
  have ht (c x : M) (hx : x ∈ (chartAt (Coordinates n) c).source) :
      let e := chartAt (Coordinates n) c
      let e' := chartAt (Coordinates n) x
      fderiv ℝ (fun z => e' (e.symm z)) (e x) (U c (e x)) = U x (e' x) := by
    intro e e'
    change _ = (w (e'.symm (e' x)) - m) • chartGradient g v x (e' x)
    rw [e'.left_inv (mem_chart_source (H := Coordinates n) x)]
    have h := chartGradient_transition g hv c x hx
    change fderiv ℝ (fun z => e' (e.symm z)) (e x)
      ((w (e.symm (e x)) - m) • chartGradient g v c (e x)) = _
    rw [e.left_inv hx, map_smul, h]
  have hdiv (c : M) (z : Coordinates n) (hz : z ∈ (chartAt (Coordinates n) c).target) :
      let e := chartAt (Coordinates n) c
      let b := realCoordinateBasis n
      ∑ i, fderiv ℝ (fun w => realChartDensity g c w * b.repr (U c w) i) z (b i) =
        realChartDensity g c z * F (e.symm z) := by
    let e := chartAt (Coordinates n) c
    let b := realCoordinateBasis n
    let W := realChartDensity g c
    let f := fun z => w (e.symm z)
    let p := fun w => f w - m
    let Q (i : Fin n × Fin 2) := fun w => W w * b.repr (chartGradient g v c w) i
    have hform (i : Fin n × Fin 2) :
        (fun w => W w * b.repr (U c w) i) = fun w => p w * Q i w := by
      funext w
      simp only [U, p, f, Q, map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring
    have hp := (((hw.1 c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero).sub_const m
    have hd (i : Fin n × Fin 2) :
        fderiv ℝ (fun w => p w * Q i w) z (b i) =
          Q i z * fderiv ℝ f z (b i) + p z * fderiv ℝ (Q i) z (b i) := by
      let L := (b.coord i).toContinuousLinearMap
      have hQ : ContDiffOn ℝ 1 (Q i) e.target :=
        (realChartDensity_contDiffOn g c).mul (L.contDiff.comp_contDiffOn (chartGradient_contDiffOn g hv c))
      rw [fderiv_fun_mul hp ((hQ.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero),
        show fderiv ℝ p z = fderiv ℝ f z from by
          rw [fderiv_fun_sub (((hw.1 c).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt one_ne_zero) (differentiableAt_const m), fderiv_const_apply, sub_zero]]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, add_comm, p, f, e]
    have hsum : ∑ i, Q i z * fderiv ℝ f z (b i) =
        W z * fderiv ℝ f z (chartGradient g v c z) := by
      simp only [Q, mul_assoc, ← Finset.mul_sum]
      congr 1
      calc
        _ = fderiv ℝ f z (∑ i, b.repr (chartGradient g v c z) i • b i) := by
          simp only [map_sum, map_smul, smul_eq_mul]
        _ = _ := by rw [b.sum_repr]
    change ∑ i, fderiv ℝ (fun w => W w * b.repr (U c w) i) z (b i) = _
    simp_rw [hform, hd, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, show (∑ i, fderiv ℝ (Q i) z (b i)) = W z * (-negativeLaplacian g v (e.symm z))
      from chartGradient_divergence g hv c z hz]
    have hg := mixedGradient_in_chart g hw hv c (e.symm z) (e.map_target hz)
    change mixedGradient g w v (e.symm z) = fderiv ℝ f (e (e.symm z)) (chartGradient g v c (e (e.symm z))) at hg
    rw [e.right_inv hz] at hg
    rw [← hg]
    dsimp only [p, f, F]
    change W z * _ + _ = W z * _
    ring
  have hI := integral_eq_zero_of_chart_divergence g (hE.sub hL) U hU ht (realChartDensity_contDiffOn g) hdiv
  change (∫ x, F x ∂g.topWedge) = 0 at hI
  rw [integral_sub (hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), sub_eq_zero] at hI
  exact hI

theorem mixedGradient_integral_sq_le (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge]
    {w v : M → ℝ} (hw : IsTestFunction (n := n) w) (hv : IsSmoothTest (n := n) v) :
    (∫ x, mixedGradient g w v x ∂g.topWedge) ^ 2 ≤
      (∫ x, gradientNormSq g w x ∂g.topWedge) * ∫ x, gradientNormSq g v x ∂g.topWedge := by
  let a : ℝ := ∫ x, gradientNormSq g w x ∂g.topWedge
  let b : ℝ := ∫ x, mixedGradient g w v x ∂g.topWedge
  let c : ℝ := ∫ x, gradientNormSq g v x ∂g.topWedge
  have h (x : M) (t : ℝ) : 0 ≤
      gradientNormSq g w x + 2 * t * mixedGradient g w v x + t ^ 2 * gradientNormSq g v x := by
    let z := (chartAt (Coordinates n) x) x
    let G := g.metric x z
    let d := chartDifferential (n := n) w x
    let e := chartDifferential (n := n) v x
    let D := dualVector G d
    let E := dualVector G e
    have hz : z ∈ (chartAt (Coordinates n) x).target :=
      (chartAt _ x).map_source (mem_chart_source (H := Coordinates n) x)
    have hp := g.positive x z hz
    have hs := g.symmetric x z hz
    have hQ (u : Coordinates n) : 0 ≤ G u u := by
      by_cases h : u = 0
      · simp [h]
      · exact (hp u h).le
    change 0 ≤
      (fun i => d (realCoordinateBasis n i)) ⬝ᵥ (metricMatrix G)⁻¹.mulVec (fun i => d (realCoordinateBasis n i))
      + 2 * t * d E + t ^ 2 *
      ((fun i => e (realCoordinateBasis n i)) ⬝ᵥ (metricMatrix G)⁻¹.mulVec (fun i => e (realCoordinateBasis n i)))
    rw [← dualVector_pairing, ← dualVector_pairing, ← dualVector_spec hs hp d D,
      ← dualVector_spec hs hp d E, ← dualVector_spec hs hp e E]
    convert hQ (D + t • E) using 1
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hs E D]
    ring
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f g.topWedge :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw' := hi (gradientNormSq_continuous g hw)
  have hv' := hi (gradientNormSq_continuous g hv.1)
  have hm := hi (mixedGradient_continuous g hw hv)
  have hpoly (t : ℝ) : 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    have hI := integral_nonneg (μ := g.topWedge)
      (f := fun x => gradientNormSq g w x + 2 * t * mixedGradient g w v x + t ^ 2 * gradientNormSq g v x)
      (h · t)
    have hh : Integrable (fun x => gradientNormSq g w x + 2 * t * mixedGradient g w v x)
        g.topWedge := hw'.add (hm.const_mul (2 * t))
    rw [integral_add hh (hv'.const_mul (t ^ 2)),
      integral_add hw' (hm.const_mul (2 * t)), integral_const_mul, integral_const_mul] at hI
    exact hI
  change b ^ 2 ≤ a * c
  have hc : 0 ≤ c := integral_nonneg (gradientNormSq_nonneg g v)
  have hD := discrim_le_zero (a := c) (b := 2 * b) (c := a) (fun t => by
    have hh := hpoly t
    nlinarith)
  unfold discrim at hD
  nlinarith

end GreenMixed

end OMA.KahlerComparison

end

section

open Set Filter
open scoped Topology InnerProductSpace

namespace OMA.KahlerComparison

theorem denseRange_of_contracting_residual {D H : Type*}
    [AddCommGroup D] [NormedAddCommGroup H] (T : D →+ H) {q : ℝ}
    (hq₀ : 0 ≤ q) (hq : q < 1)
    (h : ∀ y, ∃ x, ‖y - T x‖ ≤ q * ‖y‖) :
    DenseRange T := by
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ha (n : ℕ) : ∃ x, ‖y - T x‖ ≤ q^n * ‖y‖ := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨z, hz⟩ := h (y - T x)
      refine ⟨x + z, ?_⟩
      rw [map_add, ← sub_sub, pow_succ']
      exact hz.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx hq₀)
  have hlim : Tendsto (fun n : ℕ => q ^ n * ‖y‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).mul_const ‖y‖
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hlim).2 ε hε).exists
  obtain ⟨x, hx⟩ := ha n
  exact ⟨T x, ⟨x, rfl⟩, by rw [dist_eq_norm]; exact hx.trans_lt hn⟩

private theorem denseRange_of_coercive_shift {D H : Type*}
    [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L J : D →ₗ[ℝ] H) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hnonneg : ∀ u, 0 ≤ ⟪L u, J u⟫_ℝ)
    (hbound : ∀ u, c * ‖J u‖ ≤ ‖L u‖)
    (hd : DenseRange (L + s • J : D →ₗ[ℝ] H)) :
    DenseRange L := by
  let T := L + s • J
  let a := Real.sqrt (c ^ 2 + s ^ 2)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have hasq : a ^ 2 = c ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hsa : s < a := by
    by_contra! h
    have hc2 := pow_pos hc 2
    nlinarith [sq_nonneg (s - a), mul_nonneg (sub_nonneg.mpr h) (add_nonneg hs.le ha.le)]
  let k := s / a
  have hk : 0 ≤ k := div_nonneg hs.le ha.le
  have hk₁ : k < 1 := (div_lt_one ha).2 hsa
  have hJT (u : D) : s * ‖J u‖ ≤ k * ‖T u‖ := by
    have hsq : (a * ‖J u‖)^2 ≤ ‖T u‖^2 := by
      have hh := (sq_le_sq₀ (by positivity : 0 ≤ c * ‖J u‖) (norm_nonneg _)).2 (hbound u)
      rw [mul_pow, hasq]
      change _ ≤ ‖L u + s • J u‖^2
      rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow] at *
      nlinarith [mul_nonneg hs.le (hnonneg u)]
    have hle := (sq_le_sq₀ (by positivity : 0 ≤ a * ‖J u‖) (norm_nonneg _)).1 hsq
    dsimp [k]
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    calc
      s * ‖J u‖ * a = s * (a * ‖J u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle hs.le
  let δ := (1 - k) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let q := (1 + k) / 2
  have hq₀ : 0 ≤ q := by dsimp [q]; linarith
  have hq : q < 1 := by dsimp [q]; linarith
  apply denseRange_of_contracting_residual L.toAddMonoidHom hq₀ hq
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ :=
    (Metric.mem_closure_iff.mp (hd y)) (δ * ‖y‖) (mul_pos hδ hyn)
  have hε : ‖y - T u‖ ≤ δ * ‖y‖ := (by simpa only [dist_eq_norm] using hu.le)
  have hTy : ‖T u‖ ≤ ‖y - T u‖ + ‖y‖ := by
    have h := norm_add_le (T u - y) y
    rw [sub_add_cancel, ← norm_neg (T u - y), neg_sub] at h
    exact h
  have hco : δ + k * (δ + 1) ≤ q := by
    dsimp [δ, q]
    nlinarith [sq_nonneg (1 - k)]
  refine ⟨u, ?_⟩
  change ‖y - L u‖ ≤ _
  calc
    ‖y - L u‖ = ‖(y - T u) + s • J u‖ := by
      congr 1
      change _ = y - (L u + s • J u) + s • J u
      abel
    _ ≤ ‖y - T u‖ + s * ‖J u‖ := by simpa [norm_smul, abs_of_pos hs] using norm_add_le (y - T u) (s • J u)
    _ ≤ ‖y - T u‖ + k * ‖T u‖ := add_le_add_right (hJT u) _
    _ ≤ q * ‖y‖ := by
      calc
        _ ≤ δ * ‖y‖ + k * (δ * ‖y‖ + ‖y‖) :=
          add_le_add hε (mul_le_mul_of_nonneg_left (hTy.trans (add_le_add_left hε _)) hk)
        _ = (δ + k * (δ + 1)) * ‖y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hco hyn.le

private theorem norm_le_of_dense_inner_bound {D H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (L : D → H) (hd : DenseRange L) (y : H) {B : ℝ}
    (h : ∀ u, ⟪y, L u⟫_ℝ ≤ B * ‖L u‖) :
    ‖y‖ ≤ max 0 B := by
  by_cases hy : y = 0
  · simp [hy]
  have hcl : IsClosed {z : H | ⟪y, z⟫_ℝ ≤ B * ‖z‖} := isClosed_le (by fun_prop) (by fun_prop)
  have hh := closure_minimal (show range L ⊆ {z : H | ⟪y, z⟫_ℝ ≤ B * ‖z‖} from by
    rintro _ ⟨u, rfl⟩
    exact h u) hcl (hd y)
  change ⟪y, y⟫_ℝ ≤ B * ‖y‖ at hh
  rw [real_inner_self_eq_norm_mul_norm] at hh
  exact (le_of_mul_le_mul_right hh (norm_pos_iff.mpr hy)).trans (le_max_right _ _)

theorem energy_lower_of_coercive_shift {D H : Type*}
    [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (L J : D →ₗ[ℝ] H) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hnonneg : ∀ u, 0 ≤ ⟪L u, J u⟫_ℝ)
    (hbound : ∀ u, c * ‖J u‖ ≤ ‖L u‖)
    (hd : DenseRange (L + s • J : D →ₗ[ℝ] H)) (v : H) (e : ℝ) (he : 0 ≤ e)
    (hCS : ∀ u, ⟪v, L u⟫_ℝ ^ 2 ≤ e * ⟪L u, J u⟫_ℝ) :
    c * ‖v‖ ^ 2 ≤ e := by
  have hdr := denseRange_of_coercive_shift L J hc hs hnonneg hbound hd
  have hB : 0 ≤ Real.sqrt (e / c) := Real.sqrt_nonneg _
  have hle : ‖v‖ ≤ Real.sqrt (e / c) := by
    rw [← max_eq_right hB]
    apply norm_le_of_dense_inner_bound L hdr v
    intro u
    apply le_trans (le_abs_self _)
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
    rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg he hc.le)]
    have hu : ⟪L u, J u⟫_ℝ ≤ ‖L u‖ ^ 2 / c := by
      apply (le_div_iff₀ hc).mpr
      calc
        ⟪L u, J u⟫_ℝ * c ≤ (‖L u‖ * ‖J u‖) * c :=
          mul_le_mul_of_nonneg_right (real_inner_le_norm _ _) hc.le
        _ = ‖L u‖ * (c * ‖J u‖) := by ring
        _ ≤ ‖L u‖ ^ 2 := by
          simpa only [pow_two] using mul_le_mul_of_nonneg_left (hbound u) (norm_nonneg (L u))
    simpa only [div_mul_eq_mul_div, mul_div_assoc] using
      (hCS u).trans (mul_le_mul_of_nonneg_left hu he)
  have hsq := (sq_le_sq₀ (norm_nonneg _) hB).mpr hle
  rw [Real.sq_sqrt (div_nonneg he hc.le)] at hsq
  simpa [mul_comm] using (le_div_iff₀ hc).mp hsq

end OMA.KahlerComparison

end

section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace ENNReal

namespace OMA.KahlerComparison

variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X)

theorem weighted_sum_sq_le (S : Finset ι) (a b : ι → ℝ)
    (ha : ∑ i ∈ S, (a i) ^ 2 = 1) :
    (∑ i ∈ S, a i * b i) ^ 2 ≤ ∑ i ∈ S, (b i) ^ 2 := by
  simpa only [ha, one_mul] using Finset.sum_mul_sq_le_sq_mul_sq S a b

theorem lp_inner_toLp {f k : X → ℝ} (hf : MemLp f 2 μ) (hk : MemLp k 2 μ) :
    ⟪hf.toLp f, hk.toLp k⟫_ℝ = ∫ x, f x * k x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hk.coeFn_toLp] with x hx hy
  simp [hx, hy, Real.inner_apply, mul_comm]

theorem lp_norm_sq_toLp {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [pow_two, ← real_inner_self_eq_norm_mul_norm, lp_inner_toLp]
  simp only [pow_two]

theorem lp_sq_integrable {f : X → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun x => f x ^ 2) μ := by
  rw [← memLp_one_iff_integrable]
  simpa [Real.norm_eq_abs, Real.rpow_two] using hf.norm_rpow (by norm_num) (by simp)

end OMA.KahlerComparison

end

-- A squared partition of unity and neighborhoods for freezing coefficients.

section

open MeasureTheory Set Filter Matrix
open scoped Manifold ContDiff BigOperators ENNReal Topology

namespace OMA.KahlerComparison
open OMA.S_mo_160659

section Partition

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]

theorem finite_squared_cutoffs (U : M → Set M) (ho : ∀ i, IsOpen (U i)) (hU : ∀ i, i ∈ U i) :
    ∃ (S : Finset M) (χ : M → M → ℝ), (∀ i, tsupport (χ i) ⊆ U i) ∧
      (∀ i c : M, ContDiffOn ℝ ∞ (fun z => χ i ((chartAt (Coordinates n) c).symm z))
        (chartAt (Coordinates n) c).target) ∧ (∀ x, ∑ i ∈ S, χ i x ^ 2 = 1) := by
  classical
  let I := 𝓘(ℝ, Coordinates n)
  letI : IsManifold I ∞ M := isManifold_real
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U ho
    (fun x _ => mem_iUnion_of_mem x (hU x))
  let active := {i : M | (Function.support (ρ i)).Nonempty}
  have hfin : active.Finite := ρ.locallyFinite'.finite_nonempty_of_compact
  let S := hfin.toFinset
  have hsum (x : M) : ∑ i ∈ S, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact ρ.sum_eq_one (mem_univ x)
    · intro i hi
      exact hfin.mem_toFinset.mpr ⟨x, hi⟩
  let Q (x : M) : ℝ := ∑ i ∈ S, ρ i x ^ 2
  have hQ (x : M) : 0 < Q x := by
    have hex : ∃ i ∈ S, ρ i x ≠ 0 := by
      by_contra! h
      have hz := Finset.sum_eq_zero h
      rw [hsum] at hz
      exact one_ne_zero hz
    obtain ⟨i, hi, hn⟩ := hex
    exact (sq_pos_of_ne_zero hn).trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (ρ j x)) hi)
  let χ (i x : M) := ρ i x / Real.sqrt (Q x)
  refine ⟨S, χ, ?_, ?_, ?_⟩
  · intro i
    apply (closure_mono ?_).trans (hρ i)
    intro x hx
    change χ i x ≠ 0 at hx
    change ρ i x ≠ 0
    exact fun h => hx (by simp [χ, h])
  · intro i c
    let e := chartAt (Coordinates n) c
    have hsm (j : M) : ContDiffOn ℝ ∞ (fun z => ρ j (e.symm z)) e.target :=
      (((ρ j).contMDiff).comp_contMDiffOn (contMDiffOn_chart_symm (I := I) (x := c))).contDiffOn
    have hq : ContDiffOn ℝ ∞ (fun z => Q (e.symm z)) e.target :=
      ContDiffOn.sum (fun j _ => (hsm j).pow 2)
    exact (hsm i).div (hq.sqrt (fun z _ => (hQ (e.symm z)).ne'))
      (fun z _ => (Real.sqrt_pos.2 (hQ (e.symm z))).ne')
  · intro x
    simp only [χ, div_pow, ← Finset.sum_div, Real.sq_sqrt (hQ x).le]
    exact div_self (hQ x).ne'

end Partition

section Ellipticity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem posDef_exists_sq_lower (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ r : ι → ℝ, κ ^ 2 * ∑ i, (r i) ^ 2 ≤ r ⬝ᵥ A.mulVec r := by
  classical
  let sphere := Metric.sphere (0 : ι → ℝ) 1
  let Q (r : ι → ℝ) : ℝ := r ⬝ᵥ A.mulVec r
  have hQ : Continuous Q := by
    unfold Q dotProduct Matrix.mulVec
    fun_prop
  by_cases hs : sphere.Nonempty
  · obtain ⟨r₀, hr₀, hmin⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hs hQ.continuousOn
    have hr₀n : ‖r₀‖ = 1 := by simpa [sphere, Metric.mem_sphere, dist_eq_norm] using hr₀
    have hpos : 0 < Q r₀ := hA.dotProduct_mulVec_pos (by
      intro h
      simp [h] at hr₀n)
    let d : ℝ := max 1 (Fintype.card ι)
    have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
    let κ := Real.sqrt (Q r₀ / d)
    refine ⟨κ, Real.sqrt_pos.2 (div_pos hpos hd), ?_⟩
    intro r
    by_cases hr : r = 0
    · simp [hr]
    have hrn : 0 < ‖r‖ := norm_pos_iff.mpr hr
    let u : ι → ℝ := ‖r‖⁻¹ • r
    have hu : u ∈ sphere := by
      change dist u 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrn), inv_mul_cancel₀ hrn.ne']
    have hmin' : Q r₀ ≤ Q u := hmin hu
    have hscale : Q u = (‖r‖ ^ 2)⁻¹ * Q r := by
      simp [Q, u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, inv_pow]
      ring
    rw [hscale, ← div_eq_inv_mul, le_div_iff₀ (sq_pos_of_pos hrn)] at hmin'
    have hsum : (∑ i, (r i)^2) ≤ d * ‖r‖ ^ 2 := by
      calc
        _ ≤ ∑ _ : ι, ‖r‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have h := (sq_le_sq₀ (abs_nonneg (r i)) (norm_nonneg r)).2
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm r i)
          simpa only [sq_abs] using h
        _ = (Fintype.card ι : ℝ) * ‖r‖ ^ 2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    change κ ^ 2 * (∑ i, (r i) ^ 2) ≤ Q r
    rw [Real.sq_sqrt (div_nonneg hpos.le hd.le)]
    calc
      _ ≤ (Q r₀ / d) * (d * ‖r‖ ^ 2) := mul_le_mul_of_nonneg_left hsum (div_nonneg hpos.le hd.le)
      _ = Q r₀ * ‖r‖ ^ 2 := by field_simp
      _ ≤ _ := hmin'
  · refine ⟨1, zero_lt_one, fun r => ?_⟩
    have hr : r = 0 := by
      by_contra hh
      have hrn : 0 < ‖r‖ := norm_pos_iff.mpr hh
      refine hs ⟨‖r‖⁻¹ • r, ?_⟩
      change dist (‖r‖⁻¹ • r) 0 = 1
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrn), inv_mul_cancel₀ hrn.ne']
    simp [hr]

end Ellipticity
end OMA.KahlerComparison

end

section

open MeasureTheory Set Filter Matrix
open scoped Manifold ContDiff BigOperators ENNReal Topology Matrix.Norms.Elementwise

namespace OMA.KahlerComparison
open OMA.S_mo_160659

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

noncomputable def invChartMetric (g : KahlerMetric n M) (c : M) (z : Coordinates n) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ := (metricMatrix (g.metric c z))⁻¹

theorem chart_density_positive (g : KahlerMetric n M) (c : M) {z : Coordinates n}
    (hz : z ∈ (chartAt (Coordinates n) c).target) : 0 < realChartDensity g c z :=
  mul_pos (by exact_mod_cast Nat.factorial_pos n)
    (Real.sqrt_pos.2 (metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)).det_pos)

theorem invChartMetric_continuousOn (g : KahlerMetric n M) (c : M) :
    ContinuousOn (invChartMetric g c) (chartAt (Coordinates n) c).target := by
  let e := chartAt (Coordinates n) c
  intro z hz
  have hG := (g.smooth c).contDiffAt (e.open_target.mem_nhds hz)
  have hdet := (metricMatrix_posDef (g.symmetric c z hz) (g.positive c z hz)).det_pos
  exact ((contDiffAt_matrix_inv (metricMatrix_contDiffAt hG) hdet.ne').continuousAt).continuousWithinAt

theorem small_frozen_neighborhood (g : KahlerMetric n M) (c : M) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (κ : ℝ) (U : Set M), 0 < κ ∧ IsOpen U ∧ c ∈ U ∧
      U ⊆ (chartAt (Coordinates n) c).source ∧
      (∀ r : Fin n × Fin 2 → ℝ, κ ^ 2 * ∑ i, (r i) ^ 2 ≤
        r ⬝ᵥ (invChartMetric g c ((chartAt (Coordinates n) c) c)).mulVec r) ∧
      ∀ x ∈ U, let e := chartAt (Coordinates n) c
        realChartDensity g c (e c) / 2 < realChartDensity g c (e x) ∧
        realChartDensity g c (e x) < 2 * realChartDensity g c (e c) ∧
        ∀ i j, |invChartMetric g c (e x) i j - invChartMetric g c (e c) i j| < δ * κ ^ 2 := by
  let e := chartAt (Coordinates n) c
  let A := invChartMetric g c
  let W := realChartDensity g c
  have hc : c ∈ e.source := mem_chart_source (H := Coordinates n) c
  have hz := e.map_source hc
  have hA : (A (e c)).PosDef :=
    (metricMatrix_posDef (g.symmetric c _ hz) (g.positive c _ hz)).inv
  obtain ⟨κ, hκ, hell⟩ := posDef_exists_sq_lower _ hA
  have hWc := chart_density_positive g c hz
  have hW : ContinuousAt W (e c) :=
    (realChartDensity_contDiffOn g c).continuousOn.continuousAt (e.open_target.mem_nhds hz)
  have hA' : ContinuousAt A (e c) :=
    (invChartMetric_continuousOn g c).continuousAt (e.open_target.mem_nhds hz)
  have hp : ∀ᶠ z in 𝓝 (e c), W (e c) / 2 < W z ∧ W z < 2 * W (e c) := by
    have hs : Ioo (W (e c) / 2) (2 * W (e c)) ∈ 𝓝 (W (e c)) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    exact hW.preimage_mem_nhds hs
  have hdiff (i j : Fin n × Fin 2) :
      ∀ᶠ z in 𝓝 (e c), |A z i j - A (e c) i j| < δ * κ ^ 2 := by
    have hh : ContinuousAt (fun z => A z i j - A (e c) i j) (e c) :=
      ((continuous_id.matrix_elem i j).continuousAt.comp hA').sub continuousAt_const
    have hval : |A (e c) i j - A (e c) i j| < δ * κ ^ 2 := by simpa using mul_pos hδ (sq_pos_of_pos hκ)
    exact hh.abs.eventually_lt continuousAt_const hval
  have hforall : ∀ᶠ z in 𝓝 (e c), ∀ i j, |A z i j - A (e c) i j| < δ * κ ^ 2 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hdiff i)
  have hm := (e.continuousAt hc).eventually (hp.and hforall)
  have hev := hm.and (show ∀ᶠ x in 𝓝 c, x ∈ e.source from e.open_source.mem_nhds hc)
  obtain ⟨U, hUsub, hUopen, hcU⟩ := mem_nhds_iff.mp hev
  refine ⟨κ, U, hκ, hUopen, hcU, fun x hx => (hUsub hx).2, hell, ?_⟩
  intro x hx
  exact ⟨(hUsub hx).1.1.1, (hUsub hx).1.1.2, (hUsub hx).1.2⟩

end OMA.KahlerComparison

end

section

open MeasureTheory Set Filter
open scoped Manifold ContDiff BigOperators ENNReal Topology NNReal

namespace OMA.KahlerComparison
open OMA.S_mo_160659

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

noncomputable def chartEuclideanEquiv (n : ℕ) :
    Coordinates n ≃L[ℝ] EuclideanSpace ℝ (Fin n × Fin 2) :=
  ((realCoordinateBasis n).equivFun.trans (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv

theorem chartEuclideanEquiv_volume (n : ℕ) :
    ∃ c : ℝ≥0, 0 < c ∧ Measure.map (chartEuclideanEquiv n) volume =
      c • (volume : Measure (EuclideanSpace ℝ (Fin n × Fin 2))) := by
  let L := chartEuclideanEquiv n
  let μ := Measure.map L (volume : Measure (Coordinates n))
  let ν : Measure (EuclideanSpace ℝ (Fin n × Fin 2)) := volume
  haveI : μ.IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  exact ⟨Measure.addHaarScalarFactor μ ν, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ..,
    Measure.isAddLeftInvariant_eq_smul μ ν⟩

theorem chartLocalized_continuous (c : M) {χ f : M → ℝ} (hχ : Continuous χ) (hf : Continuous f)
    (h : tsupport χ ⊆ (chartAt (Coordinates n) c).source) :
    let e := chartAt (Coordinates n) c
    Continuous (e.target.indicator (fun z => χ (e.symm z) * f (e.symm z))) ∧
      HasCompactSupport (e.target.indicator (fun z => χ (e.symm z) * f (e.symm z))) ∧
      tsupport (e.target.indicator (fun z => χ (e.symm z) * f (e.symm z))) ⊆ e '' tsupport χ := by
  let e := chartAt (Coordinates n) c
  let G := e.target.indicator (fun z => χ (e.symm z) * f (e.symm z))
  let K := e '' tsupport χ
  have hK : IsCompact K := (isClosed_tsupport χ).isCompact.image_of_continuousOn (e.continuousOn.mono h)
  have hKt : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (h hx)
  have hsupport : Function.support G ⊆ K := by
    intro z hz
    have hz' : z ∈ e.target := by
      by_contra hz'
      exact hz (indicator_of_notMem hz' _)
    have hv : χ (e.symm z) ≠ 0 := fun hh => hz (by simp [G, indicator_of_mem hz', hh])
    exact ⟨e.symm z, subset_tsupport _ hv, e.right_inv hz'⟩
  have hts := closure_minimal hsupport hK.isClosed
  refine ⟨continuous_iff_continuousAt.mpr fun z => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hts, hts⟩
  by_cases hz : z ∈ e.target
  · have hf' : ContinuousAt (fun w => χ (e.symm w) * f (e.symm w)) z :=
      ((hχ.mul hf).continuousAt.comp (e.symm.continuousAt hz))
    apply hf'.congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    exact indicator_of_mem hw _
  · apply continuousAt_const.congr_of_eventuallyEq (f := fun _ : Coordinates n => (0 : ℝ))
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show z ∈ Kᶜ from fun hk => hz (hKt hk))] with w hw
    by_contra hG
    exact hw (hsupport hG)

end OMA.KahlerComparison

end

-- Constant coefficient resolvents and their derivative estimates.

section

open MeasureTheory Set Filter
open scoped SchwartzMap FourierTransform LineDeriv InnerProductSpace BigOperators ENNReal ContDiff

namespace OMA.KahlerComparison

section Flat

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

noncomputable def flatShift (s : ℝ) (A : ι → ι → ℝ) (b : ι → E)
    (u : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  (s : ℂ) • u - ∑ i, ∑ j, (A i j : ℂ) • ∂_{b i} (∂_{b j} u)

noncomputable def flatSymbol (s : ℝ) (A : ι → ι → ℝ) (b : ι → E) (x : E) : ℝ :=
  s + ∑ i, ∑ j, A i j * ((2 * Real.pi) * ⟪x, b i⟫_ℝ) * ((2 * Real.pi) * ⟪x, b j⟫_ℝ)

theorem fourier_first_apply (u : 𝓢(E, ℂ)) (v x : E) :
    (𝓕 (∂_{v} u)) x = (((2 * Real.pi) * ⟪x, v⟫_ℝ : ℝ) : ℂ) * Complex.I * (𝓕 u) x := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have h : (inner ℝ · v).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  simp [h, mul_assoc, mul_left_comm]

theorem flatShift_fourier (s : ℝ) (A : ι → ι → ℝ) (b : ι → E)
    (u : 𝓢(E, ℂ)) (x : E) :
    (𝓕 (flatShift s A b u)) x = (flatSymbol s A b x : ℂ) * (𝓕 u) x := by
  simp only [flatShift, sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg, FourierTransform.fourier_sum,
    FourierTransform.fourier_smul, SchwartzMap.add_apply, SchwartzMap.neg_apply, SchwartzMap.sum_apply,
    SchwartzMap.smul_apply, smul_eq_mul, fourier_first_apply, flatSymbol,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  simp only [add_mul, Finset.sum_mul, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = -(Complex.I * Complex.I) * ((A i j : ℂ) * (↑(2 * Real.pi) * ↑⟪x, b i⟫_ℝ) * (↑(2 * Real.pi) * ↑⟪x, b j⟫_ℝ) * (𝓕 u) x) := by push_cast; ring
    _ = _ := by simp [Complex.I_mul_I, mul_assoc]

theorem flatSymbol_smooth (s : ℝ) (A : ι → ι → ℝ) (b : ι → E) :
    ContDiff ℝ ∞ (flatSymbol s A b) := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have hh (k : ι) : ContDiff ℝ ∞ (fun x => ⟪x, b k⟫_ℝ) :=
    ((innerSL ℝ).flip (b k)).contDiff
  exact (contDiff_const.mul (contDiff_const.mul (hh i))).mul (contDiff_const.mul (hh j))

theorem flatShift_dense (s : ℝ) (A : ι → ι → ℝ) (b : ι → E)
    (hs : ∀ x, flatSymbol s A b x ≠ 0) :
    DenseRange (fun u : 𝓢(E, ℂ) => (flatShift s A b u).toLp 2 volume) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  let F := Lp.fourierTransformₗᵢ E ℂ
  obtain ⟨ψ, hψc, hψs, hψa⟩ := MemLp.exist_eLpNorm_sub_le (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp (F f)) (half_pos hε)
  let H : 𝓢(E, ℂ) := hψc.toSchwartzMap hψs
  let U : E → ℂ := fun x => (flatSymbol s A b x : ℂ)⁻¹ * ψ x
  have hUc : HasCompactSupport U := hψc.mul_left
  have hUs : ContDiff ℝ ∞ U :=
    (Complex.ofRealCLM.contDiff.comp (flatSymbol_smooth s A b)).inv (fun x => by change (flatSymbol s A b x : ℂ) ≠ 0; exact_mod_cast hs x)
      |>.mul hψs
  let v := hUc.toSchwartzMap hUs
  let u : 𝓢(E, ℂ) := 𝓕⁻ v
  have hu : 𝓕 u = v := FourierTransform.fourier_fourierInv_eq v
  have hP : 𝓕 (flatShift s A b u) = H := by
    ext x
    rw [flatShift_fourier, hu]
    change (flatSymbol s A b x : ℂ) * ((flatSymbol s A b x : ℂ)⁻¹ * ψ x) = ψ x
    have hn : (flatSymbol s A b x : ℂ) ≠ 0 := by exact_mod_cast hs x
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  refine ⟨_, ⟨u, rfl⟩, ?_⟩
  have hF : F ((flatShift s A b u).toLp 2 volume) = H.toLp 2 volume := by
    change 𝓕 ((flatShift s A b u).toLp 2 volume) = H.toLp 2 volume
    rw [SchwartzMap.toLp_fourier_eq, hP]
  rw [← F.isometry.dist_eq, hF, Lp.dist_def]
  have hAE : ((F f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) - (H.toLp 2 volume : E → ℂ) =ᵐ[volume] ((F f : Lp ℂ 2 (volume : Measure E)) : E → ℂ) - ψ := by
    filter_upwards [H.coeFn_toLp 2 volume] with x hx
    change _ - (H.toLp 2 volume : E → ℂ) x = _ - ψ x
    rw [hx]
    rfl
  rw [eLpNorm_congr_ae hAE]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hψa
  rw [ENNReal.toReal_ofReal (half_pos hε).le] at hreal
  exact hreal.trans_lt (half_lt_self hε)

theorem flatShift_norm_mul_le (s : ℝ) (A : ι → ι → ℝ) (b : ι → E)
    (u v : 𝓢(E, ℂ)) (C : ℝ)
    (h : ∀ x, ‖(𝓕 v) x‖ ≤ C * ‖(𝓕 (flatShift s A b u)) x‖) :
    ‖v.toLp 2 volume‖ ≤ C * ‖(flatShift s A b u).toLp 2 volume‖ := by
  rw [← SchwartzMap.norm_fourier_toL2_eq v, ← SchwartzMap.norm_fourier_toL2_eq (flatShift s A b u)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(𝓕 v).coeFn_toLp 2 volume, (𝓕 (flatShift s A b u)).coeFn_toLp 2 volume] with x hx hy
  rw [hx, hy]
  exact h x

theorem flatShift_deriv_bounds (t κ : ℝ) (ht : 0 < t) (hκ : 0 < κ)
    (A : ι → ι → ℝ) (b : ι → E)
    (hEll : ∀ r : ι → ℝ, κ ^ 2 * (∑ i, (r i)^2) ≤ ∑ i, ∑ j, A i j * r i * r j)
    (u : 𝓢(E, ℂ)) :
    ‖u.toLp 2 volume‖ ≤ (t ^ 2)⁻¹ * ‖(flatShift (t ^ 2) A b u).toLp 2 volume‖ ∧
    (∀ i, ‖(∂_{b i} u).toLp 2 volume‖ ≤ (t * κ)⁻¹ *
      ‖(flatShift (t ^ 2) A b u).toLp 2 volume‖) ∧
    ∀ i j, ‖(∂_{b i} (∂_{b j} u)).toLp 2 volume‖ ≤ (κ ^ 2)⁻¹ *
      ‖(flatShift (t ^ 2) A b u).toLp 2 volume‖ := by
  classical
  have hbound (x : E) : t ^ 2 + κ ^ 2 * (∑ i, ((2 * Real.pi) * ⟪x, b i⟫_ℝ)^2) ≤
      flatSymbol (t ^ 2) A b x := add_le_add_right (hEll (fun i => (2 * Real.pi) * ⟪x, b i⟫_ℝ)) _
  have hcoord (i : ι) (x : E) : t ^ 2 + κ ^ 2 * ((2 * Real.pi) * ⟪x, b i⟫_ℝ)^2 ≤
      flatSymbol (t ^ 2) A b x := by
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg κ)) _) (hbound x)
    exact Finset.single_le_sum (fun j _ => sq_nonneg ((2 * Real.pi) * ⟪x, b j⟫_ℝ)) (Finset.mem_univ i)
  have hsym (x : E) : 0 < flatSymbol (t ^ 2) A b x :=
    (by positivity : 0 < t ^ 2 + κ ^ 2 * (∑ i, ((2 * Real.pi) * ⟪x, b i⟫_ℝ)^2))
      |>.trans_le (hbound x)
  have hsymbol (x : E) : ‖(𝓕 (flatShift (t ^ 2) A b u)) x‖ =
      flatSymbol (t ^ 2) A b x * ‖(𝓕 u) x‖ := by
    rw [flatShift_fourier, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hsym x)]
  have hd (f : 𝓢(E, ℂ)) (i : ι) (x : E) :
      ‖(𝓕 (∂_{b i} f)) x‖ = |(2 * Real.pi) * ⟪x, b i⟫_ℝ| * ‖(𝓕 f) x‖ := by
    rw [fourier_first_apply, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨?_, fun i => ?_, fun i j => ?_⟩
  · apply flatShift_norm_mul_le
    intro x
    rw [hsymbol, ← mul_assoc]
    apply le_mul_of_one_le_left (norm_nonneg _) 
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < t ^ 2), one_mul]
    exact (le_add_of_nonneg_right (by positivity)).trans (hbound x)
  · apply flatShift_norm_mul_le
    intro x
    rw [hsymbol, hd, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos ht hκ)]
    have hh := hcoord i x
    rw [← sq_abs ((2 * Real.pi) * ⟪x, b i⟫_ℝ)] at hh
    nlinarith [sq_nonneg (t - κ * |(2 * Real.pi) * ⟪x, b i⟫_ℝ|),
      mul_nonneg (mul_nonneg ht.le hκ.le) (abs_nonneg ((2 * Real.pi) * ⟪x, b i⟫_ℝ))]
  · apply flatShift_norm_mul_le
    intro x
    rw [hsymbol, hd, hd, ← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < κ ^ 2)]
    have hi := hcoord i x
    have hj := hcoord j x
    rw [← sq_abs ((2 * Real.pi) * ⟪x, b i⟫_ℝ)] at hi
    rw [← sq_abs ((2 * Real.pi) * ⟪x, b j⟫_ℝ)] at hj
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg κ)
      (sq_nonneg (|(2 * Real.pi) * ⟪x, b i⟫_ℝ| - |(2 * Real.pi) * ⟪x, b j⟫_ℝ|))]

end Flat

end OMA.KahlerComparison

end

section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace OMA.KahlerComparison

variable {X Y F G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedAddCommGroup G]

noncomputable def l2Size (μ : Measure X) (f : X → F) : ℝ :=
  (eLpNorm f 2 μ).toReal

theorem l2Size_nonneg (μ : Measure X) (f : X → F) : 0 ≤ l2Size μ f :=
  ENNReal.toReal_nonneg

theorem norm_toLp_eq_l2Size {μ : Measure X} {f : X → F} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ = l2Size μ f := by
  rw [Lp.norm_def, l2Size, eLpNorm_congr_ae hf.coeFn_toLp]

theorem l2Size_mono {μ : Measure X} {f : X → F} {g : X → G}
    (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : l2Size μ f ≤ l2Size μ g :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae h)

theorem l2Size_mono_mul {μ : Measure X} {f : X → F} {g : X → G} {a : ℝ}
    (ha : 0 ≤ a) (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ a * ‖g x‖) :
    l2Size μ f ≤ a * l2Size μ g := by
  have h' := eLpNorm_le_mul_eLpNorm_of_ae_le_mul h (p := (2 : ℝ≥0∞))
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) h'
  simpa [l2Size, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using ht

theorem l2Size_add_le {μ : Measure X} {f g : X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Size μ (f + g) ≤ l2Size μ f + l2Size μ g := by
  rw [← norm_toLp_eq_l2Size (hf.add hg), ← norm_toLp_eq_l2Size hf,
    ← norm_toLp_eq_l2Size hg, MemLp.toLp_add]
  exact norm_add_le _ _

theorem l2Size_sub_le {μ : Measure X} {f g : X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Size μ (f - g) ≤ l2Size μ f + l2Size μ g := by
  rw [← norm_toLp_eq_l2Size (hf.sub hg), ← norm_toLp_eq_l2Size hf,
    ← norm_toLp_eq_l2Size hg, MemLp.toLp_sub]
  exact norm_sub_le _ _

theorem l2Size_dist {μ : Measure X} {f g : X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Size μ (f - g) = dist (hf.toLp f) (hg.toLp g) := by
  rw [← norm_toLp_eq_l2Size (hf.sub hg), MemLp.toLp_sub, dist_eq_norm]

theorem l2Size_sum_le {ι : Type*} {μ : Measure X} (S : Finset ι) (f : ι → X → F)
    (h : ∀ i ∈ S, MemLp (f i) 2 μ) :
    l2Size μ (∑ i ∈ S, f i) ≤ ∑ i ∈ S, l2Size μ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [l2Size]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hr : ∀ j ∈ S, MemLp (f j) 2 μ := fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact (l2Size_add_le (h i (Finset.mem_insert_self _ _)) (memLp_finsetSum' _ hr)).trans
      (add_le_add_right (ih hr) _)

theorem l2Size_smul_measure (μ : Measure X) (f : X → F) (a : ℝ) (ha : 0 ≤ a) :
    l2Size (ENNReal.ofReal a • μ) f = Real.sqrt a * l2Size μ f := by
  rw [l2Size, eLpNorm_smul_measure_of_ne_top (by norm_num)]
  change ((ENNReal.ofReal a) ^ ((1 / 2 : ℝ≥0∞).toReal) * eLpNorm f 2 μ).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.ofReal_rpow_of_nonneg ha (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  congr 1
  norm_num [Real.sqrt_eq_rpow]

theorem l2Size_le_smul_measure {μ ν : Measure X} {f : X → F} {a : ℝ}
    (ha : 0 ≤ a) (hμ : μ ≤ ENNReal.ofReal a • ν) (hf : MemLp f 2 ν) :
    l2Size μ f ≤ Real.sqrt a * l2Size ν f := by
  rw [← l2Size_smul_measure _ _ _ ha]
  exact ENNReal.toReal_mono (hf.smul_measure ENNReal.ofReal_ne_top).eLpNorm_ne_top
    (eLpNorm_mono_measure f hμ)

theorem l2Size_map {μ : Measure X} {e : X → Y} {f : Y → F}
    (he : AEMeasurable e μ) (hf : AEStronglyMeasurable f (Measure.map e μ)) :
    l2Size (Measure.map e μ) f = l2Size μ (f ∘ e) := by
  rw [l2Size, eLpNorm_map_measure hf he]
  rfl

theorem l2Size_indicator {μ : Measure X} {U : Set X} (hU : MeasurableSet U)
    {f : X → F} : l2Size μ (U.indicator f) = l2Size (μ.restrict U) f := by
  rw [l2Size, l2Size, eLpNorm_indicator_eq_eLpNorm_restrict hU]

theorem l2Size_sq {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    l2Size μ f ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← norm_toLp_eq_l2Size hf, lp_norm_sq_toLp]

theorem continuous_memLp_two [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → F} (hf : Continuous f) : MemLp f 2 μ :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end OMA.KahlerComparison

end

section

open MeasureTheory Set Filter
open scoped SchwartzMap LineDeriv InnerProductSpace BigOperators ENNReal ContDiff
namespace OMA.KahlerComparison
open OMA.S_mo_160659

section FlatReal
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]

noncomputable def frozenShift {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (s : ℝ) (A : ι → ι → ℝ) (b : ι → D) (u : 𝓢(D, ℝ)) : 𝓢(D, ℝ) :=
  s • u - ∑ i, ∑ j, A i j • ∂_{b i} (∂_{b j} u)

theorem postcomp_real_lineDeriv (u : 𝓢(E, ℂ)) (v : E) :
    ∂_{v} (u.postcompCLM Complex.reCLM) = (∂_{v} u).postcompCLM Complex.reCLM := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h := (Complex.reCLM.hasFDerivAt.comp x (u.hasFDerivAt x)).fderiv
  exact DFunLike.congr_fun h v

theorem frozenShift_re (s : ℝ) (A : ι → ι → ℝ) (b : ι → E) (u : 𝓢(E, ℂ)) :
    frozenShift s A b (u.postcompCLM Complex.reCLM) =
      (flatShift s A b u).postcompCLM Complex.reCLM := by
  ext x
  simp only [frozenShift, flatShift, postcomp_real_lineDeriv, SchwartzMap.sub_apply,
    SchwartzMap.smul_apply, SchwartzMap.sum_apply, SchwartzMap.postcompCLM_apply,
    smul_eq_mul, Complex.reCLM_apply, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul]

theorem flatSymbol_pos (t κ : ℝ) (ht : 0 < t) (A : ι → ι → ℝ) (b : ι → E)
    (hEll : ∀ r : ι → ℝ, κ ^ 2 * (∑ i, (r i)^2) ≤ ∑ i, ∑ j, A i j * r i * r j)
    (x : E) : 0 < flatSymbol (t ^ 2) A b x := by
  unfold flatSymbol
  have h := hEll (fun i => (2 * Real.pi) * ⟪x, b i⟫_ℝ)
  have hnonneg : 0 ≤ κ ^ 2 * (∑ i, ((2 * Real.pi) * ⟪x, b i⟫_ℝ)^2) := by positivity
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (hnonneg.trans h)

theorem flatApprox (t κ η : ℝ) (ht : 0 < t) (hκ : 0 < κ) (hη : 0 < η)
    (A : ι → ι → ℝ) (b : ι → E)
    (hEll : ∀ r : ι → ℝ, κ ^ 2 * (∑ i, (r i)^2) ≤ ∑ i, ∑ j, A i j * r i * r j)
    {f : E → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ u : 𝓢(E, ℝ),
      l2Size volume (f - (frozenShift (t ^ 2) A b u : E → ℝ)) ≤ η * l2Size volume f ∧
      l2Size volume u ≤ (t ^ 2)⁻¹ * ((1 + η) * l2Size volume f) ∧
      (∀ i, l2Size volume (⇑(∂_{b i} u : 𝓢(E, ℝ))) ≤ (t * κ)⁻¹ * ((1 + η) * l2Size volume f)) ∧
      ∀ i j, l2Size volume (⇑(∂_{b i} (∂_{b j} u) : 𝓢(E, ℝ))) ≤ (κ ^ 2)⁻¹ * ((1 + η) * l2Size volume f) := by
  let e : E → ℂ := fun x => (f x : ℂ)
  have he : MemLp e 2 volume :=
    (Complex.continuous_ofReal.comp hf).memLp_of_hasCompactSupport
      (hfc.comp_left Complex.ofReal_zero)
  have hEn : l2Size volume e = l2Size volume f := by
    unfold l2Size
    rw [eLpNorm_congr_norm_ae (g := f) (.of_forall fun x => Complex.norm_real _)]
  by_cases hzero : l2Size volume f = 0
  · exact ⟨0, by simp [frozenShift, hzero, show l2Size (volume : Measure E) (0 : E → ℝ) = 0 by simp [l2Size]]⟩
  have hε := mul_pos hη (lt_of_le_of_ne (l2Size_nonneg volume f) (Ne.symm hzero))
  have hd := flatShift_dense (t ^ 2) A b (fun x => (flatSymbol_pos t κ ht A b hEll x).ne')
  obtain ⟨_, ⟨v, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (hd (he.toLp e)) _ hε
  let P := flatShift (t ^ 2) A b v
  have hp : MemLp (P : E → ℂ) 2 volume := P.memLp _ _
  have hdiff : l2Size volume (e - (P : E → ℂ)) ≤ η * l2Size volume f := by
    rw [l2Size_dist he hp]
    exact hd.le
  have hbound : l2Size volume P ≤ (1 + η) * l2Size volume f := by
    have hadd := l2Size_add_le (he.sub hp) he
    have hneg : l2Size volume (fun x => -P x) = l2Size volume P := by
      unfold l2Size
      rw [eLpNorm_congr_norm_ae (g := (P : E → ℂ)) (.of_forall fun x => norm_neg _)]
    have heq : (fun x => -P x) = (e - (P : E → ℂ)) - e := by ext x; simp
    rw [← hneg, heq]
    calc
      _ ≤ l2Size volume (e - (P : E → ℂ)) + l2Size volume e := l2Size_sub_le (he.sub hp) he
      _ ≤ _ := by rw [hEn]; linarith
  have hlp (p : 𝓢(E, ℂ)) : ‖p.toLp 2 volume‖ = l2Size volume p :=
    norm_toLp_eq_l2Size (p.memLp _ _)
  obtain ⟨h₀, h₁, h₂⟩ := flatShift_deriv_bounds t κ ht hκ A b hEll v
  simp only [hlp] at h₀ h₁ h₂
  have hre (p : 𝓢(E, ℂ)) : l2Size volume (p.postcompCLM Complex.reCLM) ≤ l2Size volume p :=
    l2Size_mono (p.memLp _ _) (.of_forall fun x => Complex.abs_re_le_norm (p x))
  refine ⟨v.postcompCLM Complex.reCLM, ?_, (hre v).trans (h₀.trans ?_), ?_, ?_⟩
  · rw [frozenShift_re]
    apply le_trans (l2Size_mono (he.sub hp) (.of_forall fun x => ?_)) hdiff
    change ‖f x - (P x).re‖ ≤ ‖(f x : ℂ) - P x‖
    exact Complex.abs_re_le_norm ((f x : ℂ) - P x)
  · exact mul_le_mul_of_nonneg_left hbound (by positivity)
  · intro i
    rw [postcomp_real_lineDeriv]
    exact (hre _).trans ((h₁ i).trans (mul_le_mul_of_nonneg_left hbound (by positivity)))
  · intro i j
    rw [postcomp_real_lineDeriv, postcomp_real_lineDeriv]
    exact (hre _).trans ((h₂ i j).trans (mul_le_mul_of_nonneg_left hbound (by positivity)))

end FlatReal

section ChartFlat
variable {n : ℕ}

theorem l2Size_euclidean_comp {a : NNReal}
    (h : Measure.map (chartEuclideanEquiv n) volume = a • (volume : Measure (EuclideanSpace ℝ (Fin n × Fin 2))))
    (f : (EuclideanSpace ℝ (Fin n × Fin 2)) → ℝ) (hf : Continuous f) :
    l2Size (volume : Measure (Coordinates n)) (f ∘ chartEuclideanEquiv n) =
      Real.sqrt (a : ℝ) * l2Size volume f := by
  rw [← l2Size_map (chartEuclideanEquiv n).continuous.measurable.aemeasurable
    hf.aestronglyMeasurable, h]
  change l2Size ((a : ℝ≥0∞) • volume) f = _
  rw [← ENNReal.ofReal_coe_nnreal, l2Size_smul_measure _ _ _ a.coe_nonneg]

theorem frozenShift_comp_equiv {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type*} [Fintype ι]
    (k : D ≃L[ℝ] Y) (s : ℝ) (A : ι → ι → ℝ) (b : ι → D) (u : 𝓢(Y, ℝ)) :
    frozenShift s A b (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ k u) =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℝ k (frozenShift s A (fun i => k (b i)) u) := by
  simp only [frozenShift, SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, map_sub, map_sum, map_smul]

set_option maxHeartbeats 900000 in
theorem chartFlatApprox (t κ η : ℝ) (ht : 0 < t) (hκ : 0 < κ) (hη : 0 < η)
    (A : (Fin n × Fin 2) → (Fin n × Fin 2) → ℝ) (b : (Fin n × Fin 2) → (Coordinates n))
    (hEll : ∀ r : (Fin n × Fin 2) → ℝ, κ ^ 2 * (∑ i, (r i)^2) ≤ ∑ i, ∑ j, A i j * r i * r j)
    {f : (Coordinates n) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ u : 𝓢((Coordinates n), ℝ),
      l2Size volume (f - (frozenShift (t ^ 2) A b u : (Coordinates n) → ℝ)) ≤ η * l2Size volume f ∧
      l2Size volume u ≤ (t ^ 2)⁻¹ * ((1 + η) * l2Size volume f) ∧
      (∀ i, l2Size volume (⇑(∂_{b i} u : 𝓢((Coordinates n), ℝ))) ≤ (t * κ)⁻¹ * ((1 + η) * l2Size volume f)) ∧
      ∀ i j, l2Size volume (⇑(∂_{b i} (∂_{b j} u) : 𝓢((Coordinates n), ℝ))) ≤ (κ ^ 2)⁻¹ * ((1 + η) * l2Size volume f) := by
  obtain ⟨a, _, ha⟩ := chartEuclideanEquiv_volume n
  let e := chartEuclideanEquiv n
  let F₀ : (EuclideanSpace ℝ (Fin n × Fin 2)) → ℝ := f ∘ e.symm
  have hf₀ : Continuous F₀ := hf.comp e.symm.continuous
  have hfc₀ : HasCompactSupport F₀ := hfc.comp_homeomorph e.symm.toHomeomorph
  obtain ⟨v, hv, h₀, h₁, h₂⟩ := flatApprox t κ η ht hκ hη A (fun i => e (b i)) hEll hf₀ hfc₀
  let C : 𝓢((EuclideanSpace ℝ (Fin n × Fin 2)), ℝ) →L[ℝ] 𝓢((Coordinates n), ℝ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e
  let k := Real.sqrt (a : ℝ)
  have hs (g : (EuclideanSpace ℝ (Fin n × Fin 2)) → ℝ) (hg : Continuous g) :
      l2Size (volume : Measure (Coordinates n)) (g ∘ e) = k * l2Size volume g :=
    l2Size_euclidean_comp ha g hg
  have hsf : l2Size volume f = k * l2Size volume F₀ := by
    have heq : F₀ ∘ e = f := by ext x; simp [F₀]
    simpa only [heq] using hs F₀ hf₀
  have hC (g : 𝓢((EuclideanSpace ℝ (Fin n × Fin 2)), ℝ)) : l2Size volume (C g) = k * l2Size volume g := hs g g.continuous
  refine ⟨C v, ?_, ?_, ?_, ?_⟩
  · have heq : f - (frozenShift (t ^ 2) A b (C v) : (Coordinates n) → ℝ) =
        (F₀ - (frozenShift (t ^ 2) A (fun i => e (b i)) v : (EuclideanSpace ℝ (Fin n × Fin 2)) → ℝ)) ∘ e := by
      change f - (frozenShift (t ^ 2) A b
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e v) : (Coordinates n) → ℝ) = _
      rw [frozenShift_comp_equiv]
      ext x
      simp [F₀, SchwartzMap.compCLMOfContinuousLinearEquiv]
    rw [heq, hs _ (hf₀.sub (frozenShift _ _ _ _).continuous), hsf]
    calc
      _ ≤ k * (η * l2Size volume F₀) := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
      _ = _ := by ring
  · rw [hC, hsf]
    calc
      _ ≤ k * ((t ^ 2)⁻¹ * ((1 + η) * l2Size volume F₀)) :=
        mul_le_mul_of_nonneg_left h₀ (Real.sqrt_nonneg _)
      _ = _ := by ring
  · intro i
    change l2Size volume (⇑(∂_{b i} (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e v) : 𝓢((Coordinates n), ℝ))) ≤ _
    rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, hC, hsf]
    calc
      _ ≤ k * ((t * κ)⁻¹ * ((1 + η) * l2Size volume F₀)) :=
        mul_le_mul_of_nonneg_left (h₁ i) (Real.sqrt_nonneg _)
      _ = _ := by ring
  · intro i j
    change l2Size volume (⇑(∂_{b i} (∂_{b j} (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e v)) : 𝓢((Coordinates n), ℝ))) ≤ _
    rw [SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv,
      SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv, hC, hsf]
    calc
      _ ≤ k * ((κ ^ 2)⁻¹ * ((1 + η) * l2Size volume F₀)) :=
        mul_le_mul_of_nonneg_left (h₂ i j) (Real.sqrt_nonneg _)
      _ = _ := by ring
end ChartFlat
end OMA.KahlerComparison

end

section

open MeasureTheory Set Filter
open scoped Manifold ContDiff BigOperators ENNReal Topology
namespace OMA.KahlerComparison
open OMA.S_mo_160659

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]


noncomputable def chartPull (c : M) (U : Set M) (f : (Coordinates n) → ℝ) : M → ℝ :=
  U.indicator (f ∘ chartAt (Coordinates n) c)

noncomputable def chartPush (c : M) (f : M → ℝ) : (Coordinates n) → ℝ :=
  (chartAt (Coordinates n) c).target.indicator (f ∘ (chartAt (Coordinates n) c).symm)

theorem chart_map_restrict (g : KahlerMetric n M) (c : M) {U : Set M}
    (hU : MeasurableSet U) (hUs : U ⊆ (chartAt (Coordinates n) c).source) :
    Measure.map (chartAt (Coordinates n) c) (g.topWedge.restrict U) =
      (volume.restrict ((chartAt (Coordinates n) c) '' U)).withDensity (chartDensity g c) := by
  let e := chartAt (Coordinates n) c
  let V := e '' U
  have hV : MeasurableSet V := chartImage_measurable c hU hUs
  have hVe : V ⊆ e.target := by rintro _ ⟨x, hx, rfl⟩; exact e.map_source (hUs hx)
  have he : AEMeasurable e (g.topWedge.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have h := g.topWedge_in_chart c
  change Measure.map e (g.topWedge.restrict e.source) =
    (volume.restrict e.target).withDensity (chartDensity g c) at h
  replace h := congrArg (fun μ : Measure (Coordinates n) => μ.restrict V) h
  rw [Measure.restrict_map_of_aemeasurable he hV, Measure.restrict_restrict' e.open_source.measurableSet,
    show e ⁻¹' V ∩ e.source = U from chart_preimage_image_inter e hUs, restrict_withDensity hV,
    Measure.restrict_restrict hV, inter_eq_left.mpr hVe] at h
  exact h

theorem chart_map_density_bounds (g : KahlerMetric n M) (c : M) {U : Set M} {d D : ℝ}
    (hU : MeasurableSet U) (hUs : U ⊆ (chartAt (Coordinates n) c).source)
    (hd : ∀ x ∈ U, d ≤ realChartDensity g c (chartAt (Coordinates n) c x))
    (hD : ∀ x ∈ U, realChartDensity g c (chartAt (Coordinates n) c x) ≤ D) :
    let e := chartAt (Coordinates n) c
    let V := e '' U
    ENNReal.ofReal d • volume.restrict V ≤ Measure.map e (g.topWedge.restrict U) ∧
      Measure.map e (g.topWedge.restrict U) ≤ ENNReal.ofReal D • volume.restrict V := by
  let e := chartAt (Coordinates n) c
  let V := e '' U
  change _ ≤ Measure.map e (g.topWedge.restrict U) ∧ Measure.map e (g.topWedge.restrict U) ≤ _
  rw [chart_map_restrict g c hU hUs, ← withDensity_const, ← withDensity_const]
  have hV : MeasurableSet V := chartImage_measurable c hU hUs
  constructor <;> apply withDensity_mono <;> filter_upwards [ae_restrict_mem hV] with z hz
  · obtain ⟨x, hx, rfl⟩ := hz
    exact ENNReal.ofReal_le_ofReal (hd x hx)
  · obtain ⟨x, hx, rfl⟩ := hz
    exact ENNReal.ofReal_le_ofReal (hD x hx)

theorem chartPull_norm (g : KahlerMetric n M) (c : M) {U : Set M} {f : (Coordinates n) → ℝ}
    (hU : MeasurableSet U) (hUs : U ⊆ (chartAt (Coordinates n) c).source) (hf : Continuous f) :
    l2Size g.topWedge (chartPull c U f) = l2Size (Measure.map (chartAt (Coordinates n) c)
      (g.topWedge.restrict U)) f := by
  have he : AEMeasurable (chartAt (Coordinates n) c) (g.topWedge.restrict U) :=
    ((chartAt (Coordinates n) c).continuousOn.mono hUs).aemeasurable hU
  rw [chartPull, l2Size_indicator hU, l2Size_map he hf.aestronglyMeasurable]

theorem chartPull_upper (g : KahlerMetric n M) (c : M) {U : Set M} {D : ℝ} {f : (Coordinates n) → ℝ}
    (hU : MeasurableSet U) (hUs : U ⊆ (chartAt (Coordinates n) c).source) (hD₀ : 0 ≤ D)
    (hD : ∀ x ∈ U, realChartDensity g c (chartAt (Coordinates n) c x) ≤ D)
    (hf : Continuous f) (hf₂ : MemLp f 2 volume) :
    MemLp (chartPull c U f) 2 g.topWedge ∧
      l2Size g.topWedge (chartPull c U f) ≤ Real.sqrt D * l2Size volume f := by
  let e := chartAt (Coordinates n) c
  let ν := Measure.map e (g.topWedge.restrict U)
  have hv := (chart_map_density_bounds g c hU hUs (d := 0)
    (fun _ _ => by unfold realChartDensity; positivity) hD).2
  have hle : ν ≤ ENNReal.ofReal D • volume :=
    hv.trans (by
      intro s
      rw [Measure.smul_apply, Measure.smul_apply]
      exact smul_le_smul_of_nonneg_left (Measure.restrict_le_self (s := e '' U) (μ := volume) s) bot_le)
  have he : AEMeasurable e (g.topWedge.restrict U) :=
    (e.continuousOn.mono hUs).aemeasurable hU
  refine ⟨(memLp_indicator_iff_restrict hU).mpr
    (((hf₂.smul_measure ENNReal.ofReal_ne_top).mono_measure hle).comp_of_map he), ?_⟩
  rw [chartPull_norm g c hU hUs hf]
  exact l2Size_le_smul_measure hD₀ hle hf₂

theorem chartPush_continuous (c : M) {U : Set M} {χ f : M → ℝ}
    (hUs : U ⊆ (chartAt (Coordinates n) c).source) (hχU : tsupport χ ⊆ U)
    (hχ : Continuous χ) (hf : Continuous f) :
    Continuous (chartPush (n := n) c (χ * f)) ∧ HasCompactSupport (chartPush (n := n) c (χ * f)) :=
  by
  obtain ⟨h₁, h₂, _⟩ := chartLocalized_continuous (n := n) c hχ hf (hχU.trans hUs)
  exact ⟨h₁, h₂⟩

theorem chartPush_lower (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge] (c : M)
    {U : Set M} {d D : ℝ} {χ f : M → ℝ}
    (hU : MeasurableSet U) (hUs : U ⊆ (chartAt (Coordinates n) c).source) (hd₀ : 0 < d)
    (hd : ∀ x ∈ U, d ≤ realChartDensity g c (chartAt (Coordinates n) c x))
    (hD : ∀ x ∈ U, realChartDensity g c (chartAt (Coordinates n) c x) ≤ D)
    (hχU : tsupport χ ⊆ U) (hχ : Continuous χ) (hf : Continuous f) :
    Real.sqrt d * l2Size volume (chartPush (n := n) c (χ * f)) ≤ l2Size g.topWedge (χ * f) := by
  let e := chartAt (Coordinates n) c
  let V := e '' U
  let F := chartPush (n := n) c (χ * f)
  let ν := Measure.map e (g.topWedge.restrict U)
  have hV : MeasurableSet V := chartImage_measurable c hU hUs
  have hs := chartLocalized_continuous (n := n) c hχ hf (hχU.trans hUs)
  have hF : Continuous F := hs.1
  have hFV : V.indicator F = F := by
    funext z
    by_cases hz : z ∈ V
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      by_contra! hFz
      exact hz ((Set.image_mono hχU) (hs.2.2 (subset_tsupport _ (Ne.symm hFz))))
  have hpull : chartPull c U F = χ * f := by
    funext x
    by_cases hx : x ∈ U
    · rw [chartPull, indicator_of_mem hx]
      change e.target.indicator (fun z => χ (e.symm z) * f (e.symm z)) (e x) = _
      rw [indicator_of_mem (e.map_source (hUs hx)), e.left_inv (hUs hx)]
      rfl
    · rw [chartPull, indicator_of_notMem hx]
      have hzero : χ x = 0 := by
        by_contra hh
        exact hx (hχU (subset_tsupport _ hh))
      simp [hzero]
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hF₂ : MemLp F 2 ν := hF.memLp_of_hasCompactSupport hs.2.1
  have hmeasure : ENNReal.ofReal d • volume.restrict V ≤ ν :=
    (chart_map_density_bounds g c hU hUs hd hD).1
  change Real.sqrt d * l2Size volume F ≤ l2Size g.topWedge (χ * f)
  rw [← hpull, chartPull_norm g c hU hUs hF]
  calc
    _ = Real.sqrt d * l2Size (volume.restrict V) F := by
      rw [← l2Size_indicator hV, hFV]
    _ = l2Size (ENNReal.ofReal d • volume.restrict V) F :=
      (l2Size_smul_measure _ _ _ hd₀.le).symm
    _ ≤ l2Size ν F := ENNReal.toReal_mono hF₂.eLpNorm_ne_top (eLpNorm_mono_measure F hmeasure)

theorem chartSmooth_mul_chart (c : M) {χ : M → ℝ} {u : (Coordinates n) → ℝ}
    (hχ : ChartSmooth (n := n) χ) (hu : ContDiff ℝ ∞ u)
    (hχs : tsupport χ ⊆ (chartAt (Coordinates n) c).source) :
    ChartSmooth (n := n) (fun x => χ x * u (chartAt (Coordinates n) c x)) := by
  let e := chartAt (Coordinates n) c
  let I := 𝓘(ℝ, (Coordinates n))
  letI : IsManifold I ∞ M := isManifold_real
  intro a z hz
  let d := chartAt (Coordinates n) a
  have hf := (hχ a).contDiffAt (d.open_target.mem_nhds hz)
  by_cases hzs : d.symm z ∈ e.source
  · have he : ContMDiffAt I I ∞ e (d.symm z) :=
      (contMDiffOn_chart (I := I) (x := c) (n := ∞)).contMDiffAt (e.open_source.mem_nhds hzs)
    have hd : ContMDiffAt I I ∞ d.symm z :=
      (contMDiffOn_chart_symm (I := I) (x := a) (n := ∞)).contMDiffAt (d.open_target.mem_nhds hz)
    exact (hf.mul (hu.contDiffAt.comp z (he.comp z hd).contDiffAt)).contDiffWithinAt
  · refine (contDiffAt_const (c := (0 : ℝ))).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [((d.symm.continuousAt hz).eventually
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds (show d.symm z ∈ (tsupport χ)ᶜ from
          fun h => hzs (hχs h)))).filter_mono nhdsWithin_le_nhds] with y hy
      have hzero : χ (d.symm y) = 0 := by
        by_contra hh
        exact hy (subset_tsupport _ hh)
      exact mul_eq_zero_of_left hzero _
    · have hzero : χ (d.symm z) = 0 := by
        by_contra hh
        exact hzs (hχs (subset_tsupport _ hh))
      exact mul_eq_zero_of_left hzero _

end OMA.KahlerComparison

end

section

open Filter
open scoped ContDiff Topology

namespace OMA.KahlerComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem directionalDiff_mul {f g : E → ℝ} {x : E} (a : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun z => f z * g z) x a =
      f x * fderiv ℝ g x a + g x * fderiv ℝ f x a := by
  change fderiv ℝ (f * g) x a = _
  rw [fderiv_mul hf hg]
  rfl

theorem secondDirectionalDiff_mul {f g : E → ℝ} {x : E} (a b : E)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => f y * g y) z b) x a =
      f x * fderiv ℝ (fun z => fderiv ℝ g z b) x a +
      g x * fderiv ℝ (fun z => fderiv ℝ f z b) x a +
      fderiv ℝ f x a * fderiv ℝ g x b + fderiv ℝ g x a * fderiv ℝ f x b := by
  let df := fun z => fderiv ℝ f z b
  let dg := fun z => fderiv ℝ g z b
  have hf' : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hg' : ContDiffAt ℝ ∞ (fderiv ℝ g) x := hg.fderiv_right (by simp)
  have hdf : DifferentiableAt ℝ df x :=
    ((ContinuousLinearMap.apply ℝ ℝ b).differentiableAt.comp x
      (hf'.differentiableAt (by simp)))
  have hdg : DifferentiableAt ℝ dg x :=
    ((ContinuousLinearMap.apply ℝ ℝ b).differentiableAt.comp x
      (hg'.differentiableAt (by simp)))
  have heq : (fun z => fderiv ℝ (fun y => f y * g y) z b) =ᶠ[𝓝 x]
      (fun z => f z * dg z + g z * df z) := by
    have hf1 := hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    have hg1 := hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    filter_upwards [hf1.eventually (by norm_num), hg1.eventually (by norm_num)] with z hfz hgz
    exact directionalDiff_mul b (hfz.differentiableAt (by simp)) (hgz.differentiableAt (by simp))
  rw [heq.fderiv_eq]
  change fderiv ℝ ((f * dg) + (g * df)) x a = _
  rw [fderiv_add ((hf.differentiableAt (by simp)).mul hdg)
    ((hg.differentiableAt (by simp)).mul hdf)]
  simp only [ContinuousLinearMap.add_apply]
  change fderiv ℝ (fun z => f z * dg z) x a + fderiv ℝ (fun z => g z * df z) x a = _
  rw [directionalDiff_mul a (hf.differentiableAt (by simp)) hdg,
    directionalDiff_mul a (hg.differentiableAt (by simp)) hdf]
  dsimp [df, dg]
  ring

end OMA.KahlerComparison

end

-- The residual of a local solution multiplied by a cutoff.

section

open MeasureTheory Set Filter
open scoped Manifold ContDiff BigOperators ENNReal Topology SchwartzMap LineDeriv

namespace OMA.KahlerComparison
open OMA.S_mo_160659

section Operations
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def dirDiff (b : E) (f : E → ℝ) (z : E) : ℝ := fderiv ℝ f z b

theorem dirDiff_smooth {b : E} {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dirDiff b f) :=
  (ContinuousLinearMap.apply ℝ ℝ b).contDiff.comp (hf.fderiv_right (by simp))

theorem dirDiff_congr {direction : E} {f g : E → ℝ} {z : E} (h : f =ᶠ[𝓝 z] g) :
    dirDiff direction f =ᶠ[𝓝 z] dirDiff direction g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ hy => DFunLike.congr_fun hy direction

theorem dirDiff_mul₂ {f g : E → ℝ} {z : E} (a b : E)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    dirDiff a (dirDiff b (f * g)) z =
      f z * dirDiff a (dirDiff b g) z + g z * dirDiff a (dirDiff b f) z +
      dirDiff a f z * dirDiff b g z + dirDiff a g z * dirDiff b f z :=
  secondDirectionalDiff_mul a b hf hg

end Operations

section Manifold
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]


theorem smoothL_eq_zero_near (g : KahlerMetric n M) {v : M → ℝ} {x : M}
    (h : v =ᶠ[𝓝 x] 0) : smoothL g v x = 0 := by
  let e := chartAt (Coordinates n) x
  have hx : x ∈ e.source := mem_chart_source (H := (Coordinates n)) x
  have he : ContinuousAt e.symm (e x) := e.symm.continuousAt (e.map_source hx)
  have hc : (v ∘ e.symm) =ᶠ[𝓝 (e x)] (0 : (Coordinates n) → ℝ) := by
    apply h.comp_tendsto
    change Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) at he
    rwa [e.left_inv hx] at he
  have hh (i j : (Fin n × Fin 2)) : dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) (v ∘ e.symm)) (e x) = 0 := by
    have h' := (dirDiff_congr (direction := (realCoordinateBasis n) i) (dirDiff_congr (direction := (realCoordinateBasis n) j) hc)).self_of_nhds
    have hzero : dirDiff ((realCoordinateBasis n) j) (0 : (Coordinates n) → ℝ) = 0 := by
      funext z
      simp [dirDiff, Pi.zero_def, fderiv_const]
    rw [hzero] at h'
    simpa [dirDiff, Pi.zero_def, fderiv_const] using h'
  change -(∑ i, ∑ j, invChartMetric g x (e x) i j *
    dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) (v ∘ e.symm)) (e x)) = 0
  simp [hh]

theorem chartPush_smooth (c : M) {χ : M → ℝ}
    (hχ : ChartSmooth (n := n) χ) (hχs : tsupport χ ⊆ (chartAt (Coordinates n) c).source) :
    ContDiff ℝ ∞ (chartPush (n := n) c χ) :=
  (contDiff_chart_indicator c hχs (hχ c) (fun _ _ hz => hz)).1

noncomputable def chartWeighted (c : M) (K : Set M) (a : M → ℝ) (u : (Coordinates n) → ℝ) : M → ℝ :=
  fun x => a x * chartPull c K u x

theorem chartWeighted_norm (g : KahlerMetric n M) (c : M)
    {K : Set M} {D B : ℝ} {a : M → ℝ} {u : (Coordinates n) → ℝ}
    (hK : MeasurableSet K) (hKs : K ⊆ (chartAt (Coordinates n) c).source) (hD₀ : 0 ≤ D)
    (hD : ∀ x ∈ K, realChartDensity g c (chartAt (Coordinates n) c x) ≤ D)
    (hB₀ : 0 ≤ B) (hB : ∀ x ∈ K, |a x| ≤ B) (ha : ContinuousOn a K)
    (hu : Continuous u) (hu₂ : MemLp u 2 volume) :
    MemLp (chartWeighted c K a u) 2 g.topWedge ∧
      l2Size g.topWedge (chartWeighted c K a u) ≤ Real.sqrt D * B * l2Size volume u := by
  obtain ⟨hp, hp'⟩ := chartPull_upper g c hK hKs hD₀ hD hu hu₂
  have has : AEStronglyMeasurable (chartWeighted c K a u) g.topWedge := by
    rw [show chartWeighted c K a u = K.indicator (a * (u ∘ chartAt (Coordinates n) c)) from
      funext fun x => by by_cases hx : x ∈ K <;> simp [chartWeighted, chartPull, hx]]
    rw [aestronglyMeasurable_indicator_iff hK]
    exact (ha.mul (hu.comp_continuousOn ((chartAt (Coordinates n) c).continuousOn.mono hKs))).aestronglyMeasurable hK
  have hdom : ∀ᵐ x ∂g.topWedge, ‖chartWeighted c K a u x‖ ≤ B * ‖chartPull c K u x‖ := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · rw [chartWeighted, norm_mul, Real.norm_eq_abs (a x)]
      exact mul_le_mul_of_nonneg_right (hB x hx) (norm_nonneg _)
    · simp [chartWeighted, chartPull, hx]
  refine ⟨hp.of_le_mul has hdom, (l2Size_mono_mul hB₀ hp hdom).trans ?_⟩
  calc
    _ ≤ B * (Real.sqrt D * l2Size volume u) := mul_le_mul_of_nonneg_left hp' hB₀
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem chart_product_residual (g : KahlerMetric n M) (c : M) (s : ℝ)
    {χ f : M → ℝ} (hχ : ChartSmooth (n := n) χ)
    (hχs : tsupport χ ⊆ (chartAt (Coordinates n) c).source)
    (u : 𝓢((Coordinates n), ℝ)) :
    let K := tsupport χ
    let e := chartAt (Coordinates n) c
    let σ := chartPush (n := n) c χ
    let A := fun x => invChartMetric g c (e x)
    let F := chartPush (n := n) c (χ * f)
    let P := frozenShift s (A c) (realCoordinateBasis n) u
    let R := chartPull c K (F - (P : (Coordinates n) → ℝ)) + ∑ i : (Fin n × Fin 2), ∑ j : (Fin n × Fin 2),
      chartWeighted c K (fun x => A x i j - A c i j) (⇑(∂_{(realCoordinateBasis n) i} (∂_{(realCoordinateBasis n) j} u) : 𝓢((Coordinates n), ℝ)))
    let Q := ∑ i : (Fin n × Fin 2), ∑ j : (Fin n × Fin 2),
      (chartWeighted c K (fun x => A x i j * dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) σ) (e x)) u +
       chartWeighted c K (fun x => A x i j * dirDiff ((realCoordinateBasis n) i) σ (e x)) (⇑(∂_{(realCoordinateBasis n) j} u : 𝓢((Coordinates n), ℝ))) +
       chartWeighted c K (fun x => A x i j * dirDiff ((realCoordinateBasis n) j) σ (e x)) (⇑(∂_{(realCoordinateBasis n) i} u : 𝓢((Coordinates n), ℝ))))
    let w := fun x => χ x * u (e x)
    ∀ x, χ x ^ 2 * f x - (smoothL g w x + s * w x) = χ x * R x + Q x := by
  intro K e σ A F P R Q w x
  have hw : ChartSmooth (n := n) w := chartSmooth_mul_chart c hχ (u.smooth ⊤) hχs
  by_cases hx : x ∈ K
  · have hxs := hχs hx
    have hxz := e.map_source hxs
    have heq : (w ∘ e.symm) =ᶠ[𝓝 (e x)] (σ * (u : (Coordinates n) → ℝ)) := by
      filter_upwards [e.open_target.mem_nhds hxz] with z hz
      change χ (e.symm z) * u (e (e.symm z)) = e.target.indicator (χ ∘ e.symm) z * u z
      rw [e.right_inv hz, indicator_of_mem hz]
      rfl
    have hL := smoothL_in_chart g hw c (e x) hxz
    rw [e.left_inv hxs] at hL
    have hσ : ContDiff ℝ ∞ σ := chartPush_smooth c hχ hχs
    have hσx : σ (e x) = χ x := by
      change e.target.indicator (χ ∘ e.symm) (e x) = _
      rw [indicator_of_mem hxz]
      exact congrArg χ (e.left_inv hxs)
    have hF : F (e x) = χ x * f x := by
      change e.target.indicator ((χ * f) ∘ e.symm) (e x) = _
      rw [indicator_of_mem hxz]
      exact congrArg (χ * f) (e.left_inv hxs)
    let U (i : (Fin n × Fin 2)) := dirDiff ((realCoordinateBasis n) i) (u : (Coordinates n) → ℝ) (e x)
    let V (i j : (Fin n × Fin 2)) := dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) (u : (Coordinates n) → ℝ)) (e x)
    let C (i j : (Fin n × Fin 2)) :=
      A x i j * dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) σ) (e x) * u (e x) +
      A x i j * dirDiff ((realCoordinateBasis n) i) σ (e x) * U j +
      A x i j * dirDiff ((realCoordinateBasis n) j) σ (e x) * U i
    have hd (i : (Fin n × Fin 2)) (v : 𝓢((Coordinates n), ℝ)) :
        (⇑(∂_{(realCoordinateBasis n) i} v : 𝓢((Coordinates n), ℝ))) = dirDiff ((realCoordinateBasis n) i) (v : (Coordinates n) → ℝ) := by
      funext z
      exact SchwartzMap.lineDerivOp_apply_eq_fderiv ((realCoordinateBasis n) i) v z
    have hd₂ (i j : (Fin n × Fin 2)) : (∂_{(realCoordinateBasis n) i} (∂_{(realCoordinateBasis n) j} u) : 𝓢((Coordinates n), ℝ)) (e x) = V i j := by
      change (⇑(∂_{(realCoordinateBasis n) i} (∂_{(realCoordinateBasis n) j} u) : 𝓢((Coordinates n), ℝ))) (e x) = _
      rw [hd, hd]
    have hP : P (e x) = s * u (e x) - ∑ i, ∑ j, A c i j * V i j := by
      change (frozenShift s (A c) (realCoordinateBasis n) u) (e x) = _
      simp only [frozenShift, SchwartzMap.sub_apply, SchwartzMap.smul_apply, SchwartzMap.sum_apply,
        smul_eq_mul, hd₂]
    have hR : R x = χ x * f x - s * u (e x) + ∑ i, ∑ j, A x i j * V i j := by
      change ((chartPull c K (F - (P : (Coordinates n) → ℝ))) + ∑ i : (Fin n × Fin 2), ∑ j : (Fin n × Fin 2),
        chartWeighted c K (fun y => A y i j - A c i j)
          (⇑(∂_{(realCoordinateBasis n) i} (∂_{(realCoordinateBasis n) j} u) : 𝓢((Coordinates n), ℝ)))) x = _
      simp only [chartPull, chartWeighted, Pi.add_apply, Finset.sum_apply, indicator_of_mem hx,
        Function.comp_apply, Pi.sub_apply]
      change F (e x) - P (e x) +
        (∑ i : (Fin n × Fin 2), ∑ j : (Fin n × Fin 2), (A x i j - A c i j) * (∂_{(realCoordinateBasis n) i} (∂_{(realCoordinateBasis n) j} u) : 𝓢((Coordinates n), ℝ)) (e x)) = _
      rw [hF, hP]
      simp only [hd₂, sub_mul, Finset.sum_sub_distrib]
      ring
    have hQ : Q x = ∑ i, ∑ j, C i j := by
      dsimp only [Q, C]
      simp only [Finset.sum_apply, Pi.add_apply, chartWeighted, chartPull, indicator_of_mem hx,
        Function.comp_apply, hd, U]
      rfl
    have hprod (i j : (Fin n × Fin 2)) :
        A x i j * dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) (w ∘ e.symm)) (e x) =
          χ x * (A x i j * V i j) + C i j := by
      have h := (dirDiff_congr (direction := (realCoordinateBasis n) i) (dirDiff_congr (direction := (realCoordinateBasis n) j) heq)).self_of_nhds
      rw [h]
      have hp := dirDiff_mul₂ ((realCoordinateBasis n) i) ((realCoordinateBasis n) j) hσ.contDiffAt (u.contDiffAt ⊤ (x := e x))
      change dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) (σ * (u : (Coordinates n) → ℝ))) (e x) = _ at hp
      rw [hp]
      change A x i j * (σ (e x) * V i j + u (e x) * dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) σ) (e x) +
        dirDiff ((realCoordinateBasis n) i) σ (e x) * U j + U i * dirDiff ((realCoordinateBasis n) j) σ (e x)) = _
      rw [hσx]
      dsimp only [C]
      ring
    have hL' : smoothL g w x = -(χ x * (∑ i, ∑ j, A x i j * V i j) + ∑ i, ∑ j, C i j) := by
      rw [hL]
      change -(∑ i : (Fin n × Fin 2), ∑ j : (Fin n × Fin 2), A x i j *
        dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) (w ∘ e.symm)) (e x)) = _
      simp only [hprod, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hL', hR, hQ]
    change χ x ^ 2 * f x - (_ + s * (χ x * u (e x))) = _
    ring
  · have hχx : χ x = 0 := by
      by_contra h
      exact hx (subset_tsupport _ h)
    have hzero : w =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      have hh : χ y = 0 := by
        by_contra hn
        exact hy (subset_tsupport _ hn)
      simp [w, hh]
    rw [smoothL_eq_zero_near g hzero]
    simp [w, hχx, Q, chartWeighted, chartPull, hx]

end Manifold
end OMA.KahlerComparison

end

-- Pass from dense shifted range to the Rayleigh quotient bound.

section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Manifold ContDiff BigOperators ENNReal Topology InnerProductSpace

namespace OMA.KahlerComparison
open OMA.S_mo_160659

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

noncomputable def smoothInL2 (μ : Measure M) [IsFiniteMeasure μ] :
    smoothFunctions (n := n) (M := M) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun u := (u.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp u
  map_add' u v := ((u.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).toLp_add
    (v.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
  map_smul' a u := MemLp.toLp_const_smul a
    (u.2.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

noncomputable def smoothLInL2 (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge] :
    smoothFunctions (n := n) (M := M) →ₗ[ℝ] Lp ℝ 2 g.topWedge where
  toFun u := ((smoothL_continuous g u.2).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).toLp (smoothL g u)
  map_add' u v := by
    have he := (smoothLLinear g).map_add u v
    change smoothL g ((u + v).1) = smoothL g u + smoothL g v at he
    let hu := (smoothL_continuous g u.2).memLp_of_hasCompactSupport
      (μ := g.topWedge) (p := 2) (HasCompactSupport.of_compactSpace _)
    let hv := (smoothL_continuous g v.2).memLp_of_hasCompactSupport
      (μ := g.topWedge) (p := 2) (HasCompactSupport.of_compactSpace _)
    exact (MemLp.toLp_congr _ (hu.add hv) (Eventually.of_forall (congrFun he))).trans
      (MemLp.toLp_add hu hv)
  map_smul' a u := by
    have he := (smoothLLinear g).map_smul a u
    change smoothL g (a • u).1 = a • smoothL g u at he
    let hu := (smoothL_continuous g u.2).memLp_of_hasCompactSupport
      (μ := g.topWedge) (p := 2) (HasCompactSupport.of_compactSpace _)
    exact (MemLp.toLp_congr _ (hu.const_smul a) (Eventually.of_forall (congrFun he))).trans
      (MemLp.toLp_const_smul a hu)

noncomputable def constOneLp (μ : Measure M) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  (memLp_const 1).toLp (fun _ => 1)

noncomputable def zeroMeanLp (μ : Measure M) [IsFiniteMeasure μ] : Submodule ℝ (Lp ℝ 2 μ) :=
  (innerSL ℝ (constOneLp μ)).toLinearMap.ker

theorem lp_mem_zeroMean {μ : Measure M} [IsFiniteMeasure μ] {f : M → ℝ} (hf : MemLp f 2 μ) :
    hf.toLp f ∈ zeroMeanLp μ ↔ ∫ x, f x ∂μ = 0 := by
  change ⟪constOneLp μ, hf.toLp f⟫_ℝ = 0 ↔ _
  rw [constOneLp, lp_inner_toLp]
  simp

noncomputable def meanZeroProjection (μ : Measure M) [IsProbabilityMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] zeroMeanLp μ :=
  (ContinuousLinearMap.id ℝ _ -
    (innerSL ℝ (constOneLp μ)).smulRight (constOneLp μ)).codRestrict _ (by
      intro x
      change ⟪constOneLp μ, x - ⟪constOneLp μ, x⟫_ℝ • constOneLp μ⟫_ℝ = 0
      rw [inner_sub_right, inner_smul_right, constOneLp, lp_inner_toLp μ]
      simp)

theorem projection_on_zeroMean (μ : Measure M) [IsProbabilityMeasure μ] (x : zeroMeanLp μ) :
    meanZeroProjection μ (x : Lp ℝ 2 μ) = x := by
  apply Subtype.ext
  change (x : Lp ℝ 2 μ) - ⟪constOneLp μ, (x : Lp ℝ 2 μ)⟫_ℝ • constOneLp μ = x
  have hx : ⟪constOneLp μ, (x : Lp ℝ 2 μ)⟫_ℝ = 0 := x.2
  rw [hx, zero_smul, sub_zero]

theorem projection_toLp {μ : Measure M} [IsProbabilityMeasure μ] {f : M → ℝ} (hf : MemLp f 2 μ) :
    let a := ∫ x, f x ∂μ
    let h := hf.sub (memLp_const a)
    ((meanZeroProjection μ (hf.toLp f)) : Lp ℝ 2 μ) = h.toLp (fun x => f x - a) := by
  dsimp only
  change hf.toLp f - ⟪constOneLp μ, hf.toLp f⟫_ℝ • constOneLp μ = _
  have hh := lp_inner_toLp μ (memLp_const (1 : ℝ) : MemLp (fun _ : M => (1 : ℝ)) 2 μ) hf
  change ⟪constOneLp μ, hf.toLp f⟫_ℝ = ∫ x, 1 * f x ∂μ at hh
  rw [hh]
  simp only [one_mul]
  unfold constOneLp
  rw [← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
  congr 1
  funext x
  simp

theorem smoothL_integral_zero (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge]
    {u : M → ℝ} (hu : ChartSmooth (n := n) u) :
    (∫ x, smoothL g u x ∂g.topWedge) = 0 := by
  rcases hu.test_or_const with hu | ⟨a, rfl⟩
  · rw [smoothL_eq g hu]
    have h₀ := kahler_green_formula g hu 0
    have h₁ := kahler_green_formula g hu 1
    simp only [sub_zero] at h₀
    simp only [sub_mul, one_mul] at h₁
    rw [integral_sub (f := fun x => u x * negativeLaplacian g u x) (((test_continuous hu.1).mul (negativeLaplacian_continuous g hu)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((negativeLaplacian_continuous g hu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))] at h₁
    linarith
  · simp [smoothL, chartSecond_const]

noncomputable def laplCentered (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge] :
    smoothFunctions (n := n) (M := M) →ₗ[ℝ] zeroMeanLp g.topWedge :=
  (smoothLInL2 g).codRestrict _ fun u =>
    (lp_mem_zeroMean ((smoothL_continuous g u.2).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).2 (smoothL_integral_zero g u.2)

noncomputable def inclusionCentered (g : KahlerMetric n M) [IsProbabilityMeasure g.topWedge] :
    smoothFunctions (n := n) (M := M) →ₗ[ℝ] zeroMeanLp g.topWedge :=
  (meanZeroProjection g.topWedge).toLinearMap.comp (smoothInL2 g.topWedge)

theorem centered_shift_dense_of_dense (g : KahlerMetric n M) [IsProbabilityMeasure g.topWedge] (s : ℝ)
    (hd : DenseRange
      (smoothLInL2 g + s • smoothInL2 (n := n) g.topWedge : _ →ₗ[ℝ] Lp ℝ 2 g.topWedge)) :
    DenseRange (laplCentered g + s • inclusionCentered g : _ →ₗ[ℝ] zeroMeanLp g.topWedge) := by
  have hsurj : Function.Surjective (meanZeroProjection g.topWedge) :=
    fun x => ⟨x, projection_on_zeroMean g.topWedge x⟩
  have hh := hsurj.denseRange.comp hd (meanZeroProjection g.topWedge).continuous
  convert hh using 2
  funext u
  change laplCentered g u + s • inclusionCentered g u =
    meanZeroProjection g.topWedge ((smoothLInL2 g) u + s • (smoothInL2 g.topWedge) u)
  rw [map_add, map_smul]
  congr 1
  exact (projection_on_zeroMean g.topWedge (laplCentered g u)).symm

theorem centeredNorm_le_laplacian
    (g : KahlerMetric n M) [IsProbabilityMeasure g.topWedge] {v : M → ℝ}
    (hv : IsSmoothTest (n := n) v) :
    firstEigenvalue g ^ 2 * variance v g.topWedge ≤
      ∫ x, (negativeLaplacian g v x) ^ 2 ∂g.topWedge := by
  letI : Measure.IsOpenPosMeasure g.topWedge := topWedge_openPos g
  let μ := g.topWedge
  let E := ∫ x, gradientNormSq g v x ∂μ
  let V := variance v μ
  let Q := ∫ x, (negativeLaplacian g v x) ^ 2 ∂μ
  let c := firstEigenvalue g
  have hV : 0 < V := test_variance_pos μ hv.1
  have hc : 0 ≤ c := firstEigenvalue_nonneg g (measure_univ (μ := μ))
  have hRay : c ≤ E / V := by
    rw [show c = firstEigenvalue g by rfl, firstEigenvalue_eq_variance g]
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro q ⟨w, hw, rfl⟩
      exact div_nonneg (integral_nonneg (gradientNormSq_nonneg g w)) (variance_nonneg _ _)
    · exact ⟨v, hv.1, rfl⟩
  have hEV := (le_div_iff₀ hV).mp hRay
  have hvC : Continuous (fun x => v x - ∫ y, v y ∂μ) :=
    (test_continuous hv.1).sub continuous_const
  have hCS := integral_product_sq_le (μ := μ) hvC (negativeLaplacian_continuous g hv)
  rw [← kahler_green_formula g hv (∫ y, v y ∂μ),
    ← variance_eq_integral (test_continuous hv.1).measurable.aemeasurable] at hCS
  change E ^ 2 ≤ V * Q at hCS
  have hh := (pow_le_pow_left₀ (mul_nonneg hc hV.le) hEV 2).trans hCS
  rw [mul_pow] at hh
  exact le_of_mul_le_mul_right (show (c ^ 2 * V) * V ≤ Q * V by
    simpa only [mul_assoc, pow_two, mul_comm Q V] using hh) hV

set_option maxHeartbeats 900000 in
theorem eigenvalue_compare_of_shift_dense (hn : 0 < n) (g g' : KahlerMetric n M)
    [IsProbabilityMeasure g.topWedge] [IsProbabilityMeasure g'.topWedge]
    (hle : ∀ c, ∀ z ∈ (chartAt (Coordinates n) c).target, ∀ u,
      (1 / 2 : ℝ) * g.metric c z u u ≤ g'.metric c z u u ∧
      g'.metric c z u u ≤ 2 * g.metric c z u u)
    (s : ℝ) (hs : 0 < s)
    (hd : DenseRange
      (smoothLInL2 g' + s • smoothInL2 (n := n) g'.topWedge : _ →ₗ[ℝ] Lp ℝ 2 g'.topWedge)) :
    (1 / 2 : ℝ) ^ n * firstEigenvalue g ≤ firstEigenvalue g' := by
  let μ := g'.topWedge
  letI : Measure.IsOpenPosMeasure μ := topWedge_openPos g'
  let a : ℝ := (1 / 2 : ℝ) ^ n
  let eig := firstEigenvalue g
  let c := a * eig
  change c ≤ firstEigenvalue g'
  by_cases hc : 0 < c
  swap
  · exact (le_of_not_gt hc).trans (firstEigenvalue_nonneg g' (measure_univ (μ := μ)))
  let L := laplCentered g'
  let J := inclusionCentered g'
  let D := smoothFunctions (n := n) (M := M)
  have hμ := topWedge_le_of_metric_le g g' (fun c z hz u => (hle c z hz u).2)
  have hView (u : D) : ‖J u‖ ^ 2 = variance (u.1) μ := by
    change ‖((J u : zeroMeanLp μ) : Lp ℝ 2 μ)‖ ^ 2 = _
    change ‖((meanZeroProjection μ (smoothInL2 μ u)) : Lp ℝ 2 μ)‖ ^ 2 = _
    rw [show smoothInL2 μ u = (u.2.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).toLp u from rfl, projection_toLp,
      lp_norm_sq_toLp, variance_eq_integral u.2.continuous.measurable.aemeasurable]
  have hInner (w : M → ℝ) (hw : Continuous w) (u : D) :
      ⟪meanZeroProjection μ ((hw.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).toLp w), L u⟫_ℝ =
        ∫ x, (w x - ∫ y, w y ∂μ) * smoothL g' u x ∂μ := by
    change ⟪((meanZeroProjection μ _) : Lp ℝ 2 μ), ((L u) : Lp ℝ 2 μ)⟫_ℝ = _
    rw [projection_toLp]
    exact lp_inner_toLp μ _ ((smoothL_continuous g' u.2).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hnonneg (u : D) : 0 ≤ ⟪L u, J u⟫_ℝ := by
    rw [real_inner_comm]
    change 0 ≤ ⟪meanZeroProjection μ ((u.2.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).toLp u.1), L u⟫_ℝ
    rw [hInner _ u.2.continuous u]
    rcases u.2.test_or_const with hu | ⟨b, hb⟩
    · rw [smoothL_eq g' hu, ← kahler_green_formula g' hu]
      exact integral_nonneg (gradientNormSq_nonneg g' u)
    · simp [hb, smoothL, chartSecond_const]
  have hbound (u : D) : c * ‖J u‖ ≤ ‖L u‖ := by
    apply (sq_le_sq₀ (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).1
    rw [mul_pow, hView]
    change _ ≤ ‖((L u) : Lp ℝ 2 μ)‖ ^ 2
    rw [show ((L u) : Lp ℝ 2 μ) = (smoothL_continuous g' u.2 |>.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).toLp (smoothL g' u) from rfl, lp_norm_sq_toLp]
    rcases u.2.test_or_const with hu | ⟨b, hb⟩
    · have hVar := centeredVariance_le (show 0 ≤ (2 : ℝ) ^ n by positivity) hμ (test_continuous hu.1)
      have heq : a ^ 2 * (2 : ℝ) ^ n = a := by
        have h : a * (2 : ℝ) ^ n = 1 := by
          dsimp [a]
          rw [← mul_pow]
          norm_num
        rw [pow_two, mul_assoc, h, mul_one]
      have hh := div_le_div_of_nonneg_right (hessian_integral_le hn g g' hu hle) (by norm_num : (0 : ℝ) ≤ 2)
      rw [mul_div_assoc, kahler_integrated_hessian g hu, kahler_integrated_hessian g' hu] at hh
      have heig := centeredNorm_le_laplacian g hu
      rw [smoothL_eq g' hu]
      calc
        c ^ 2 * variance (u.1) μ ≤ c ^ 2 * ((2 : ℝ) ^ n * variance (u.1) g.topWedge) :=
          mul_le_mul_of_nonneg_left hVar (sq_nonneg _)
        _ = a * (eig ^ 2 * variance (u.1) g.topWedge) := by
          dsimp [c]
          rw [mul_pow, show (a ^ 2 * eig ^ 2 * ((2 : ℝ) ^ n * variance (u.1) g.topWedge)) =
            (a ^ 2 * (2 : ℝ) ^ n) * (eig ^ 2 * variance (u.1) g.topWedge) by ring, heq]
        _ ≤ _ := (mul_le_mul_of_nonneg_left heig (by positivity)).trans hh
    · have hvzero : variance (fun _ : M => b) μ = 0 := by
        rw [variance_eq_integral (measurable_const (a := b)).aemeasurable]
        simp
      simp [hb, smoothL, chartSecond_const, hvzero]
  have hd' := centered_shift_dense_of_dense g' s hd
  rw [firstEigenvalue_eq_variance g']
  let S : Set ℝ := {q | ∃ v : M → ℝ, IsTestFunction (n := n) v ∧
    q = (∫ x, gradientNormSq g' v x ∂μ) / variance v μ}
  change c ≤ sInf S
  have hsne : S.Nonempty := by
    by_contra h
    have htest (v : M → ℝ) : ¬ IsTestFunction (n := n) v :=
      fun hv => h ⟨_, v, hv, rfl⟩
    have hzero : firstEigenvalue g = 0 := by
      rw [firstEigenvalue_eq_variance g]
      suffices he : {q : ℝ | ∃ v : M → ℝ, IsTestFunction (n := n) v ∧
          q = (∫ x, gradientNormSq g v x ∂g.topWedge) / variance v g.topWedge} = ∅ by
        rw [he, Real.sInf_empty]
      apply eq_empty_iff_forall_notMem.mpr
      rintro q ⟨v, hv, _⟩
      exact htest v hv
    simp [c, eig, hzero] at hc
  apply le_csInf hsne
  rintro q ⟨w, hw, rfl⟩
  have hwc := test_continuous hw
  let z := meanZeroProjection μ ((hwc.memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).toLp w)
  have hz : ‖z‖ ^ 2 = variance w μ := by
    change ‖((meanZeroProjection μ _) : Lp ℝ 2 μ)‖ ^ 2 = _
    rw [projection_toLp, lp_norm_sq_toLp, variance_eq_integral hwc.measurable.aemeasurable]
  let E := ∫ x, gradientNormSq g' w x ∂μ
  have hE : 0 ≤ E := integral_nonneg (gradientNormSq_nonneg g' w)
  have hCS (u : D) : ⟪z, L u⟫_ℝ ^ 2 ≤ E * ⟪L u, J u⟫_ℝ := by
    rw [real_inner_comm (J u) (L u)]
    change ⟪z, L u⟫_ℝ ^ 2 ≤ E *
      ⟪meanZeroProjection μ ((u.2.continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).toLp u.1), L u⟫_ℝ
    dsimp only [z]
    rw [hInner _ hwc, hInner _ u.2.continuous]
    rcases u.2.test_or_const with hu | ⟨b, hb⟩
    · rw [smoothL_eq g' hu, ← kahler_green_formula_mixed g' hw hu, ← kahler_green_formula g' hu]
      exact mixedGradient_integral_sq_le g' hw hu
    · simp [hb, smoothL, chartSecond_const]
  have hfinal := energy_lower_of_coercive_shift L J hc hs hnonneg hbound hd' z E hE hCS
  rw [hz] at hfinal
  exact (le_div_iff₀ (test_variance_pos μ hw)).2 hfinal

end OMA.KahlerComparison

end

-- The squared partition absorbs the leading error in the global L² norm.

section

open MeasureTheory Set Filter
open scoped Manifold ContDiff BigOperators ENNReal Topology
namespace OMA.KahlerComparison
open OMA.S_mo_160659

section Finite
variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]
variable (μ : Measure X)

theorem l2Size_weighted_partition (χ r : ι → X → ℝ)
    (hχ : ∀ x, ∑ i, χ i x ^ 2 = 1) (hr : ∀ i, MemLp (r i) 2 μ)
    {a : ℝ} (ha : 0 ≤ a) {f : X → ℝ} (hf : MemLp f 2 μ)
    (hχf : ∀ i, MemLp (χ i * f) 2 μ)
    (hrχf : ∀ i, l2Size μ (r i) ≤ a * l2Size μ (χ i * f))
    (hχr : MemLp (∑ i, χ i * r i) 2 μ) :
    l2Size μ (∑ i, χ i * r i) ≤ a * l2Size μ f := by
  have h₁ : l2Size μ (∑ i, χ i * r i) ^ 2 ≤ ∑ i, l2Size μ (r i) ^ 2 := by
    simp_rw [l2Size_sq hχr, l2Size_sq (hr _)]
    rw [← integral_finsetSum]
    · apply integral_mono (lp_sq_integrable μ hχr)
        (integrable_finsetSum _ fun i _ => lp_sq_integrable μ (hr i))
      intro x
      simp only [Finset.sum_apply, Pi.mul_apply]
      exact weighted_sum_sq_le Finset.univ (fun i => χ i x) (fun i => r i x) (hχ x)
    · exact fun i _ => lp_sq_integrable μ (hr i)
  have h₂ : ∑ i, l2Size μ (χ i * f) ^ 2 = l2Size μ f ^ 2 := by
    simp_rw [l2Size_sq (hχf _), l2Size_sq hf]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      simp only [Finset.sum_apply, Pi.mul_apply, mul_pow, ← Finset.sum_mul, hχ x, one_mul]
    · exact fun i _ => lp_sq_integrable μ (hχf i)
  apply (sq_le_sq₀ (l2Size_nonneg _ _) (mul_nonneg ha (l2Size_nonneg _ _))).mp
  calc
    _ ≤ ∑ i, l2Size μ (r i) ^ 2 := h₁
    _ ≤ ∑ i, (a * l2Size μ (χ i * f)) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (l2Size_nonneg _ _) (hrχf i) 2
    _ = _ := by simp only [mul_pow, ← Finset.mul_sum, h₂]

theorem l2Size_mul_cutoff_le (χ : ι → X → ℝ)
    (hχ : ∀ x, ∑ i, χ i x ^ 2 = 1) {f : X → ℝ} (hf : MemLp f 2 μ) (i : ι) :
    l2Size μ (χ i * f) ≤ l2Size μ f := by
  apply l2Size_mono hf
  apply Eventually.of_forall
  intro x
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun j => χ j x ^ 2)
    (fun j _ => sq_nonneg (χ j x)) (Finset.mem_univ i)
  rw [hχ x] at h
  have hi : |χ i x| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    simpa using h
  simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, one_mul] using
    mul_le_mul_of_nonneg_right hi (abs_nonneg (f x))

end Finite

section Global
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]


noncomputable def shiftedSmooth (g : KahlerMetric n M) (s : ℝ) : (smoothFunctions (n := n) (M := M)) →ₗ[ℝ] (M → ℝ) :=
  smoothLLinear g + s • (smoothFunctions (n := n) (M := M)).subtype

theorem shiftedSmooth_continuous (g : KahlerMetric n M) (s : ℝ) (w : (smoothFunctions (n := n) (M := M))) :
    Continuous (shiftedSmooth g s w) :=
  (smoothL_continuous g w.2).add (continuous_const.mul w.2.continuous)

theorem glue_shifted_approximations {ι : Type*} [Fintype ι]
    (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge] (s : ℝ)
    (χ : ι → M → ℝ) (hc : ∀ i, Continuous (χ i))
    (hχ : ∀ x, ∑ i, χ i x ^ 2 = 1)
    {f : M → ℝ} (hf : Continuous f)
    (hlocal : ∀ i, ∃ (w : (smoothFunctions (n := n) (M := M))) (r q : M → ℝ), MemLp r 2 g.topWedge ∧ MemLp q 2 g.topWedge ∧
      l2Size g.topWedge r ≤ (1 / 4 : ℝ) * l2Size g.topWedge (χ i * f) ∧
      l2Size g.topWedge q ≤ (1 / (4 * (Fintype.card ι + 1)) : ℝ) * l2Size g.topWedge (χ i * f) ∧
      ∀ x, χ i x ^ 2 * f x - shiftedSmooth g s w x = χ i x * r x + q x) :
    ∃ w : (smoothFunctions (n := n) (M := M)), l2Size g.topWedge (f - shiftedSmooth g s w) ≤ (1 / 2 : ℝ) * l2Size g.topWedge f := by
  classical
  let μ := g.topWedge
  choose w r q hr hq hrnorm hqnorm heq using hlocal
  let w₀ : (smoothFunctions (n := n) (M := M)) := ∑ i, w i
  let p : M → ℝ := ∑ i, χ i * r i
  let q₀ : M → ℝ := ∑ i, q i
  have hq₀ : MemLp q₀ 2 μ := memLp_finsetSum' _ (fun i _ => hq i)
  have hfun : f - shiftedSmooth g s w₀ = p + q₀ := by
    funext x
    change f x - shiftedSmooth g s (∑ i, w i) x = _
    rw [map_sum]
    simp only [p, q₀, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, ← Finset.sum_add_distrib, ← heq,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hχ x, one_mul]
  have hshift : MemLp (f - shiftedSmooth g s w₀) 2 μ :=
    continuous_memLp_two (hf.sub (shiftedSmooth_continuous g s w₀))
  have hp : MemLp p 2 μ := by
    have h := hshift.sub hq₀
    rwa [hfun, add_sub_cancel_right] at h
  have hf₂ : MemLp f 2 μ := continuous_memLp_two hf
  have hpn : l2Size μ p ≤ (1 / 4 : ℝ) * l2Size μ f :=
    l2Size_weighted_partition μ χ r hχ hr (by norm_num) hf₂
      (fun i => continuous_memLp_two ((hc i).mul hf)) hrnorm hp
  have hqn : l2Size μ q₀ ≤ (1 / 4 : ℝ) * l2Size μ f := by
    let ε : ℝ := 1 / (4 * (Fintype.card ι + 1))
    have hε : 0 ≤ ε := by positivity
    calc
      _ ≤ ∑ i, l2Size μ (q i) := l2Size_sum_le _ _ (fun i _ => hq i)
      _ ≤ ∑ _i : ι, ε * l2Size μ f := Finset.sum_le_sum fun i _ =>
        (hqnorm i).trans (mul_le_mul_of_nonneg_left (l2Size_mul_cutoff_le μ χ hχ hf₂ i) hε)
      _ = (Fintype.card ι : ℝ) * ε * l2Size μ f := by
        simp [mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (l2Size_nonneg _ _)
        dsimp [ε]
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
  refine ⟨w₀, ?_⟩
  rw [hfun]
  exact (l2Size_add_le hp hq₀).trans (by linarith)

theorem shifted_dense_of_continuous_residual (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge]
    (s : ℝ)
    (h : ∀ f : M → ℝ, Continuous f →
      ∃ w : (smoothFunctions (n := n) (M := M)), l2Size g.topWedge (f - shiftedSmooth g s w) ≤ (1 / 2 : ℝ) * l2Size g.topWedge f) :
    DenseRange (smoothLInL2 g + s • smoothInL2 (n := n) g.topWedge : (smoothFunctions (n := n) (M := M)) →ₗ[ℝ] Lp ℝ 2 g.topWedge) := by
  let μ := g.topWedge
  let T : (smoothFunctions (n := n) (M := M)) →ₗ[ℝ] Lp ℝ 2 μ := smoothLInL2 g + s • smoothInL2 μ
  letI := ChartedSpace.secondCountable_of_sigmaCompact (Coordinates n) M
  have hd := ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ (by norm_num)
  apply denseRange_of_contracting_residual T.toAddMonoidHom
    (q := 3 / 4) (by norm_num) (by norm_num)
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  have hyn := norm_pos_iff.mpr hy
  let ρ := ‖y‖ / 8
  obtain ⟨_, ⟨f, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hd y) ρ (by positivity)
  let z := ContinuousMap.toLp 2 μ ℝ f
  have hyz : ‖y - z‖ ≤ ρ := by simpa only [z, dist_eq_norm] using hdist.le
  have hf₂ : MemLp (f : M → ℝ) 2 μ := continuous_memLp_two f.continuous
  have hz : z = hf₂.toLp f := rfl
  have hzn : ‖z‖ ≤ ‖y‖ + ρ := by
    have hh := norm_sub_le y (y - z)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add_right hyz _)
  obtain ⟨w, hw⟩ := h f f.continuous
  have hw₂ : MemLp (shiftedSmooth g s w) 2 μ :=
    continuous_memLp_two (shiftedSmooth_continuous g s w)
  have hT : T w = hw₂.toLp _ := by
    have ha : MemLp (smoothL g w) 2 μ := continuous_memLp_two (smoothL_continuous g w.2)
    have hb : MemLp (w : M → ℝ) 2 μ := continuous_memLp_two w.2.continuous
    change ha.toLp _ + s • hb.toLp _ = _
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    rfl
  have hzw : ‖z - T w‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
    rw [hz, hT, ← MemLp.toLp_sub, norm_toLp_eq_l2Size, norm_toLp_eq_l2Size]
    exact hw
  refine ⟨w, ?_⟩
  change ‖y - T w‖ ≤ _
  calc
    _ = ‖(y - z) + (z - T w)‖ := by congr 1; abel
    _ ≤ ‖y - z‖ + ‖z - T w‖ := norm_add_le _ _
    _ ≤ ρ + (1 / 2 : ℝ) * (‖y‖ + ρ) :=
      add_le_add hyz (hzw.trans (mul_le_mul_of_nonneg_left hzn (by norm_num)))
    _ ≤ _ := by dsimp [ρ]; linarith

end Global
end OMA.KahlerComparison

end

-- Choose a shift large enough to control the derivatives of all cutoffs.

section

open MeasureTheory Set Filter Matrix
open scoped Manifold ContDiff BigOperators ENNReal Topology SchwartzMap LineDeriv
namespace OMA.KahlerComparison
open OMA.S_mo_160659

section Local
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]


noncomputable def frozenTolerance (n : ℕ) : ℝ :=
  1 / (32 * ((Fintype.card (Fin n × Fin 2) : ℝ) ^ 2 + 1))

theorem frozenTolerance_pos (n : ℕ) : 0 < frozenTolerance n := by
  unfold frozenTolerance
  positivity

theorem frozenTolerance_mul (n : ℕ) :
    frozenTolerance n * (Fintype.card (Fin n × Fin 2) : ℝ) ^ 2 ≤ 1 / 32 := by
  let m := (Fintype.card (Fin n × Fin 2) : ℝ)
  change 1 / (32 * (m ^ 2 + 1)) * m ^ 2 ≤ 1 / 32
  rw [div_mul_eq_mul_div₀, div_le_iff₀ (by positivity)]
  ring_nf
  linarith

theorem sum_const_double {ι : Type*} [Fintype ι] (v : ℝ) :
    (∑ _i : ι, ∑ _j : ι, v) = (Fintype.card ι : ℝ)^2 * v := by
  simp [pow_two, mul_assoc]

theorem l2Size_double_sum_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (w : ι → ι → X → ℝ) (h : ∀ i j, MemLp (w i j) 2 μ) :
    MemLp (∑ i, ∑ j, w i j) 2 μ ∧
      l2Size μ (∑ i, ∑ j, w i j) ≤ ∑ i, ∑ j, l2Size μ (w i j) := by
  have hinner i : MemLp (∑ j, w i j) 2 μ := memLp_finsetSum' _ fun j _ => h i j
  exact ⟨memLp_finsetSum' _ fun i _ => hinner i,
    (l2Size_sum_le _ _ fun i _ => hinner i).trans
      (Finset.sum_le_sum fun i _ => l2Size_sum_le _ _ fun j _ => h i j)⟩

theorem compact_bound_three {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (a₀ a₁ a₂ : X → ℝ) (h₀ : ContinuousOn a₀ K)
    (h₁ : ContinuousOn a₁ K) (h₂ : ContinuousOn a₂ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |a₀ x| ≤ B ∧ |a₁ x| ≤ B ∧ |a₂ x| ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn h₀
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn h₁
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn h₂
  refine ⟨|B₀| + |B₁| + |B₂|, by positivity, ?_⟩
  intro x hx
  have h₀' : |a₀ x| ≤ B₀ := by simpa only [Real.norm_eq_abs] using hB₀ x hx
  have h₁' : |a₁ x| ≤ B₁ := by simpa only [Real.norm_eq_abs] using hB₁ x hx
  have h₂' : |a₂ x| ≤ B₂ := by simpa only [Real.norm_eq_abs] using hB₂ x hx
  exact ⟨by linarith [le_abs_self B₀, abs_nonneg B₁, abs_nonneg B₂],
    by linarith [le_abs_self B₁, abs_nonneg B₀, abs_nonneg B₂],
    by linarith [le_abs_self B₂, abs_nonneg B₀, abs_nonneg B₁]⟩

set_option maxHeartbeats 2400000 in
theorem local_shift_approximation (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge]
    (c : M) (κ ε : ℝ) (hκ : 0 < κ) (hε : 0 < ε) (U : Set M)
    (hUs : U ⊆ (chartAt (Coordinates n) c).source) {χ : M → ℝ}
    (hχ : ChartSmooth (n := n) χ) (hχU : tsupport χ ⊆ U)
    (hEll : ∀ r : (Fin n × Fin 2) → ℝ, κ ^ 2 * ∑ i, (r i) ^ 2 ≤
        r ⬝ᵥ (invChartMetric g c ((chartAt (Coordinates n) c) c)).mulVec r)
    (hnear : ∀ x ∈ U, let e := chartAt (Coordinates n) c
        realChartDensity g c (e c) / 2 < realChartDensity g c (e x) ∧
        realChartDensity g c (e x) < 2 * realChartDensity g c (e c) ∧
        ∀ i j, |invChartMetric g c (e x) i j - invChartMetric g c (e c) i j| <
          frozenTolerance n * κ ^ 2) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t ≥ T, ∀ (f : M → ℝ), Continuous f →
      ∃ (w : (smoothFunctions (n := n) (M := M))) (r q : M → ℝ), MemLp r 2 g.topWedge ∧ MemLp q 2 g.topWedge ∧
      l2Size g.topWedge r ≤ (1 / 4 : ℝ) * l2Size g.topWedge (χ * f) ∧
      l2Size g.topWedge q ≤ ε * l2Size g.topWedge (χ * f) ∧
      ∀ x, χ x ^ 2 * f x - shiftedSmooth g (t ^ 2) w x = χ x * r x + q x := by
  classical
  let μ := g.topWedge
  let K := tsupport χ
  let e := chartAt (Coordinates n) c
  let σ := chartPush (n := n) c χ
  let A := fun x => invChartMetric g c (e x)
  let δ := frozenTolerance n
  let η : ℝ := 1 / 32
  let d := realChartDensity g c (e c) / 2
  let D := 2 * realChartDensity g c (e c)
  have hK : MeasurableSet K := (isClosed_tsupport χ).measurableSet
  have hKc : IsCompact K := (isClosed_tsupport χ).isCompact
  have hKs : K ⊆ e.source := hχU.trans hUs
  have hρ := chart_density_positive g c (e.map_source (mem_chart_source (H := (Coordinates n)) c))
  have hd₀ : 0 < d := by dsimp [d]; positivity
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hd x (hx : x ∈ K) : d ≤ realChartDensity g c (e x) := (hnear x (hχU hx)).1.le
  have hD x (hx : x ∈ K) : realChartDensity g c (e x) ≤ D := (hnear x (hχU hx)).2.1.le
  have hsmall i j x (hx : x ∈ K) : |A x i j - A c i j| ≤ δ * κ ^ 2 :=
    ((hnear x (hχU hx)).2.2 i j).le
  have hsqrt : Real.sqrt D = 2 * Real.sqrt d := by
    have h : D = 4 * d := by dsimp [D, d]; ring
    rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  have hE : ContinuousOn e K := e.continuousOn.mono hKs
  have hA (i j : (Fin n × Fin 2)) : ContinuousOn (fun x => A x i j) K :=
    (continuous_id.matrix_elem i j).comp_continuousOn
      ((invChartMetric_continuousOn g c).comp hE fun x hx => e.map_source (hKs hx))
  have hσ : ContDiff ℝ ∞ σ := chartPush_smooth c hχ hKs
  let C₀ (i j : (Fin n × Fin 2)) := fun x => A x i j * dirDiff ((realCoordinateBasis n) i) (dirDiff ((realCoordinateBasis n) j) σ) (e x)
  let C₁ (i j : (Fin n × Fin 2)) := fun x => A x i j * dirDiff ((realCoordinateBasis n) i) σ (e x)
  let C₂ (i j : (Fin n × Fin 2)) := fun x => A x i j * dirDiff ((realCoordinateBasis n) j) σ (e x)
  have hC₀ i j : ContinuousOn (C₀ i j) K :=
    (hA i j).mul ((dirDiff_smooth (dirDiff_smooth hσ)).continuous.comp_continuousOn hE)
  have hC₁ i j : ContinuousOn (C₁ i j) K :=
    (hA i j).mul ((dirDiff_smooth hσ).continuous.comp_continuousOn hE)
  have hC₂ i j : ContinuousOn (C₂ i j) K :=
    (hA i j).mul ((dirDiff_smooth hσ).continuous.comp_continuousOn hE)
  have hex i j := compact_bound_three hKc (C₀ i j) (C₁ i j) (C₂ i j) (hC₀ i j) (hC₁ i j) (hC₂ i j)
  choose B hB hBc using hex
  let β := ∑ i, ∑ j, B i j
  have hβ : 0 ≤ β := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB i j
  let T := 1 + 12 * β * (κ⁻¹ + 1) / ε
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  refine ⟨T, hT, ?_⟩
  intro t ht f hf
  have ht₁ := hT.trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  let F := chartPush (n := n) c (χ * f)
  obtain ⟨hF, hFc⟩ := chartPush_continuous c hKs Subset.rfl hχ.continuous hf
  have hF₂ : MemLp F 2 volume := hF.memLp_of_hasCompactSupport hFc
  have hscale : Real.sqrt D * l2Size volume F ≤ 2 * l2Size μ (χ * f) := by
    rw [hsqrt, mul_assoc]
    exact mul_le_mul_of_nonneg_left (chartPush_lower g c hK hKs hd₀ hd hD Subset.rfl hχ.continuous hf)
      (by norm_num)
  have hell : ∀ r : (Fin n × Fin 2) → ℝ, κ ^ 2 * (∑ i, (r i)^2) ≤
      ∑ i, ∑ j, A c i j * r i * r j := by
    intro r
    convert hEll r using 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨u, hu, hu₀, hu₁, hu₂⟩ := chartFlatApprox t κ η ht₀ hκ (by norm_num [η])
    (A c) (realCoordinateBasis n) hell hF hFc
  let P := frozenShift (t ^ 2) (A c) (realCoordinateBasis n) u
  let V (i j : (Fin n × Fin 2)) : 𝓢((Coordinates n), ℝ) := ∂_{(realCoordinateBasis n) i} (∂_{(realCoordinateBasis n) j} u)
  let V₁ (i : (Fin n × Fin 2)) : 𝓢((Coordinates n), ℝ) := ∂_{(realCoordinateBasis n) i} u
  let r₀ := chartPull c K (F - (P : (Coordinates n) → ℝ))
  let R (i j : (Fin n × Fin 2)) := chartWeighted c K (fun x => A x i j - A c i j) (V i j)
  let Q₀ (i j : (Fin n × Fin 2)) := chartWeighted c K (C₀ i j) (u : (Coordinates n) → ℝ)
  let Q₁ (i j : (Fin n × Fin 2)) := chartWeighted c K (C₁ i j) (V₁ j)
  let Q₂ (i j : (Fin n × Fin 2)) := chartWeighted c K (C₂ i j) (V₁ i)
  let r := r₀ + ∑ i, ∑ j, R i j
  let q := ∑ i, ∑ j, (Q₀ i j + Q₁ i j + Q₂ i j)
  let L := l2Size (volume : Measure (Coordinates n)) F
  let Lχ := l2Size μ (χ * f)
  have hη₂ : 1 + η ≤ 2 := by norm_num [η]
  have hL : 0 ≤ L := l2Size_nonneg _ _
  have hLχ : 0 ≤ Lχ := l2Size_nonneg _ _
  have hδ := (frozenTolerance_pos n).le
  obtain ⟨hr₀, hr₀'⟩ := chartPull_upper g c hK hKs hD₀ hD
    (hF.sub P.continuous) (hF₂.sub (P.memLp _ _))
  have hr₀n : l2Size μ r₀ ≤ Real.sqrt D * η * L :=
    hr₀'.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _))
  have hR i j : MemLp (R i j) 2 μ ∧ l2Size μ (R i j) ≤ 2 * δ * (Real.sqrt D * L) := by
    obtain ⟨hw, hn⟩ := chartWeighted_norm g c hK hKs hD₀ hD
      (mul_nonneg hδ (sq_nonneg κ)) (hsmall i j) ((hA i j).sub continuousOn_const)
      (V i j).continuous ((V i j).memLp _ _)
    refine ⟨hw, hn.trans ?_⟩
    calc
      _ ≤ Real.sqrt D * (δ * κ ^ 2) * ((κ ^ 2)⁻¹ * ((1 + η) * L)) :=
        mul_le_mul_of_nonneg_left (hu₂ i j) (by positivity)
      _ = (1 + η) * (δ * (Real.sqrt D * L)) := by field_simp <;> ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hη₂ (by positivity)
  obtain ⟨hRp, hRn⟩ := l2Size_double_sum_le μ R fun i j => (hR i j).1
  have hrn : l2Size μ r ≤ (1 / 4 : ℝ) * Lχ := by
    have hc : η + 2 * δ * (Fintype.card (Fin n × Fin 2) : ℝ)^2 ≤ 1 / 8 := by
      dsimp [η, δ]
      linarith [frozenTolerance_mul n]
    calc
      _ ≤ Real.sqrt D * η * L + ∑ i, ∑ j, l2Size μ (R i j) :=
        (l2Size_add_le hr₀ hRp).trans (add_le_add hr₀n hRn)
      _ ≤ Real.sqrt D * η * L + ∑ _i : (Fin n × Fin 2), ∑ _j : (Fin n × Fin 2), 2 * δ * (Real.sqrt D * L) :=
        add_le_add_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hR i j).2) _
      _ = (η + 2 * δ * (Fintype.card (Fin n × Fin 2) : ℝ)^2) * (Real.sqrt D * L) := by
        rw [sum_const_double]; ring
      _ ≤ (1 / 8 : ℝ) * (Real.sqrt D * L) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  let J := 2 * (κ⁻¹ + 1) / t
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hzer : l2Size volume (u : (Coordinates n) → ℝ) ≤ J * L := by
    refine hu₀.trans ?_
    have hsq : (t ^ 2)⁻¹ ≤ t⁻¹ := by
      apply inv_anti₀ ht₀
      nlinarith
    calc
      _ ≤ t⁻¹ * (2 * L) :=
        mul_le_mul hsq (mul_le_mul_of_nonneg_right hη₂ hL) (by positivity) (by positivity)
      _ ≤ _ := by
        dsimp [J]
        rw [div_eq_mul_inv]
        nlinarith [mul_nonneg (inv_nonneg.mpr ht₀.le) (mul_nonneg (inv_nonneg.mpr hκ.le) hL)]
  have hfir i : l2Size volume (V₁ i : (Coordinates n) → ℝ) ≤ J * L := by
    refine (hu₁ i).trans ?_
    calc
      _ ≤ (t * κ)⁻¹ * (2 * L) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη₂ hL) (by positivity)
      _ ≤ _ := by
        dsimp [J]
        rw [_root_.mul_inv_rev, div_eq_mul_inv]
        nlinarith [mul_nonneg (inv_nonneg.mpr ht₀.le) hL]
  have qw (i j : (Fin n × Fin 2)) (C : M → ℝ) (hC : ContinuousOn C K)
      (hCB : ∀ x ∈ K, |C x| ≤ B i j) (v : 𝓢((Coordinates n), ℝ)) (hv : l2Size volume (v : (Coordinates n) → ℝ) ≤ J * L) :
      MemLp (chartWeighted c K C (v : (Coordinates n) → ℝ)) 2 μ ∧
        l2Size μ (chartWeighted c K C (v : (Coordinates n) → ℝ)) ≤ Real.sqrt D * B i j * (J * L) := by
    obtain ⟨hp, hp'⟩ := chartWeighted_norm g c hK hKs hD₀ hD (hB i j) hCB hC v.continuous (v.memLp _ _)
    exact ⟨hp, hp'.trans (mul_le_mul_of_nonneg_left hv (mul_nonneg (Real.sqrt_nonneg _) (hB i j)))⟩
  have hQ i j : MemLp (Q₀ i j + Q₁ i j + Q₂ i j) 2 μ ∧
      l2Size μ (Q₀ i j + Q₁ i j + Q₂ i j) ≤ B i j * (3 * J * (Real.sqrt D * L)) := by
    obtain ⟨ha, ha'⟩ := qw i j _ (hC₀ i j) (fun x hx => (hBc i j x hx).1) u hzer
    obtain ⟨hb, hb'⟩ := qw i j _ (hC₁ i j) (fun x hx => (hBc i j x hx).2.1) (V₁ j) (hfir j)
    obtain ⟨hc, hc'⟩ := qw i j _ (hC₂ i j) (fun x hx => (hBc i j x hx).2.2) (V₁ i) (hfir i)
    refine ⟨(ha.add hb).add hc, (l2Size_add_le (ha.add hb) hc).trans ?_⟩
    have hab := l2Size_add_le ha hb
    change l2Size μ (Q₀ i j + Q₁ i j) + l2Size μ (Q₂ i j) ≤ _
    linarith only [hab, ha', hb', hc',
      show Real.sqrt D * B i j * (J * L) * 3 = B i j * (3 * J * (Real.sqrt D * L)) by ring]
  obtain ⟨hqp, hqn⟩ := l2Size_double_sum_le μ _ fun i j => (hQ i j).1
  have hfin : β * (3 * J) * 2 ≤ ε := by
    dsimp [J]
    have hlarge : 12 * β * (κ⁻¹ + 1) / ε ≤ t := by dsimp [T] at ht; linarith
    have hlarge' := (div_le_iff₀ hε).mp hlarge
    rw [show β * (3 * (2 * (κ⁻¹ + 1) / t)) * 2 = (12 * β * (κ⁻¹ + 1)) / t by ring]
    exact (div_le_iff₀ ht₀).mpr (by linarith)
  have hqn' : l2Size μ q ≤ ε * Lχ := by
    calc
      _ ≤ ∑ i, ∑ j, l2Size μ (Q₀ i j + Q₁ i j + Q₂ i j) := hqn
      _ ≤ ∑ i, ∑ j, B i j * (3 * J * (Real.sqrt D * L)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hQ i j).2
      _ = β * (3 * J) * (Real.sqrt D * L) := by simp only [β, Finset.sum_mul, mul_assoc]
      _ ≤ β * (3 * J) * (2 * Lχ) := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = (β * (3 * J) * 2) * Lχ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfin hLχ
  let w : (smoothFunctions (n := n) (M := M)) := ⟨fun x => χ x * u (e x), chartSmooth_mul_chart c hχ (u.smooth ⊤) hKs⟩
  refine ⟨w, r, q, hr₀.add hRp, hqp, hrn, hqn', ?_⟩
  exact chart_product_residual g c (t ^ 2) hχ hKs u

end Local
end OMA.KahlerComparison

namespace OMA.KahlerComparison
open OMA.S_mo_160659

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (Coordinates n) M] [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]
  [MeasurableSpace M] [BorelSpace M]

theorem kahler_shifted_dense (g : KahlerMetric n M) [IsFiniteMeasure g.topWedge] :
    ∃ s : ℝ, 0 < s ∧ DenseRange
      (smoothLInL2 g + s • smoothInL2 (n := n) g.topWedge :
        smoothFunctions (n := n) (M := M) →ₗ[ℝ] Lp ℝ 2 g.topWedge) := by
  classical
  have hlocal c := small_frozen_neighborhood g c (frozenTolerance n) (frozenTolerance_pos n)
  choose κ U hκ ho hU hUs hEll hnear using hlocal
  obtain ⟨S, χ, hχU, hχ, hpartition⟩ := finite_squared_cutoffs (n := n) U ho hU
  let ι := {i // i ∈ S}
  let χ₀ (i : ι) := χ i.1
  have hc (i : ι) : ChartSmooth (n := n) (χ₀ i) := hχ i.1
  have hsq (x : M) : ∑ i : ι, χ₀ i x ^ 2 = 1 := by
    rw [show (Finset.univ : Finset ι) = S.attach by
      ext i
      exact iff_of_true (Finset.mem_univ i) (Finset.mem_attach S i)]
    exact (Finset.sum_attach S (fun i => χ i x ^ 2)).trans (hpartition x)
  let ε : ℝ := 1 / (4 * (Fintype.card ι + 1))
  have hε : 0 < ε := by positivity
  have heach (i : ι) := local_shift_approximation g i.1 (κ i) ε (hκ i) hε (U i)
    (hUs i) (hc i) (hχU i) (hEll i) (hnear i)
  choose T hT happrox using heach
  let t := 1 + ∑ i : ι, max 0 (T i)
  have ht : 0 < t := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => le_max_left _ _)
  have hall (i : ι) : T i ≤ t := by
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j : ι => max 0 (T j))
      (fun j _ => le_max_left _ _) (Finset.mem_univ i)
    dsimp [t]
    linarith [le_max_right (0 : ℝ) (T i)]
  refine ⟨t ^ 2, sq_pos_of_pos ht, shifted_dense_of_continuous_residual g _ ?_⟩
  intro f hf
  exact glue_shifted_approximations g (t ^ 2) χ₀ (fun i => (hc i).continuous) hsq hf
    (fun i => happrox i t (hall i) f hf)

end OMA.KahlerComparison

end

open OMA.KahlerComparison in
theorem OMA.solution : type_of% @OMA.S_mo_160659.main := by
  intro n hn M _ _ _ _ _ _ _ _ g g' hvol hvol' hle
  letI : IsProbabilityMeasure g.topWedge := ⟨hvol⟩
  letI : IsProbabilityMeasure g'.topWedge := ⟨hvol'⟩
  obtain ⟨s, hs, hd⟩ := kahler_shifted_dense g'
  have hstrong := eigenvalue_compare_of_shift_dense hn g g' hle s hs hd
  have hp : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  exact (mul_le_mul_of_nonneg_right hp (firstEigenvalue_nonneg g hvol)).trans hstrong

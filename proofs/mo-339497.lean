import OMAStatements.S_mo_339497
import Mathlib

-- Problem: mo-339497
-- Upstream: https://mathoverflow.net/questions/339497
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_339497

open OMA.S_mo_339497 MeasureTheory
open scoped Matrix.Norms.Elementwise Kronecker

variable {G M I J : Type*} [Group G] [Monoid M]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem finiteTests (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ) :
    FiniteTests P Q := by
  let D := fun g => orbitLinear P Q g - LinearMap.id
  obtain ⟨t, hsub, -, hspan, -⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℂ (Set.range D)
  refine ⟨t, hsub, fun X Y => ?_⟩
  have extendMem (K : Submodule ℂ (Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ))
      (hK : ∀ A ∈ t, A ∈ K) (g : G) : D g ∈ K := by
    have hspanK := Submodule.span_le.mpr (fun A hA => hK A hA)
    apply hspanK
    rw [hspan]
    exact Submodule.subset_span ⟨g, rfl⟩
  have hD (g : G) (Z : Matrix I J ℂ) : D g Z = orbit P Q g Z - Z := rfl
  constructor
  · intro ⟨hy, hL⟩
    refine ⟨?_, fun L h => hL L ?_⟩
    · intro A hA
      obtain ⟨g, rfl⟩ := hsub hA
      rw [hD, hy, sub_self]
    · intro g Z
      have hz := extendMem (LinearMap.ker (L.comp (LinearMap.applyₗ (R := ℂ) Z)))
        (fun A hA => h A hA Z) g
      change L (D g Z) = 0 at hz
      simpa only [hD, map_sub, sub_eq_zero] using hz
  · intro ⟨hy, hL⟩
    refine ⟨?_, fun L h => hL L ?_⟩
    · intro g
      have hz := extendMem (LinearMap.ker (LinearMap.applyₗ (R := ℂ) Y)) hy g
      change D g Y = 0 at hz
      rwa [hD, sub_eq_zero] at hz
    · intro A hA Z
      obtain ⟨g, rfl⟩ := hsub hA
      rw [hD, map_sub, h, sub_self]

private theorem orbit_mul (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (a b : G) (X : Matrix I J ℂ) :
    orbit P Q (a * b) X = orbit P Q a (orbit P Q b X) := by
  simp only [orbit, mul_inv_rev, map_mul, Matrix.mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

noncomputable local instance : ContinuousENorm (Matrix I J ℂ) :=
  inferInstanceAs (ContinuousENorm (I → J → ℂ))

omit [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] in
private theorem orbitIntegrable (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : Continuous P) (hQ : Continuous Q) (X : Matrix I J ℂ) :
    Integrable (fun g => orbit P Q g X) μ := by
  have hc : Continuous (fun g => orbit P Q g X) :=
    (hP.matrix_mul continuous_const).matrix_mul (hQ.comp continuous_inv)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private noncomputable def average (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : Continuous P) (hQ : Continuous Q) : Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun X := ∫ g, orbit P Q g X ∂μ
  map_add' X Y := by
    simp only [orbit, Matrix.mul_add, Matrix.add_mul]
    exact integral_add (orbitIntegrable μ P Q hP hQ X) (orbitIntegrable μ P Q hP hQ Y)
  map_smul' c X := by
    simp only [orbit, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    exact integral_smul c _

omit [μ.IsMulRightInvariant] in
private theorem averageSolves (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : Continuous P) (hQ : Continuous Q) (X : Matrix I J ℂ) :
    Solves P Q X (average μ P Q hP hQ X) := by
  constructor
  · intro a
    change (orbitLinear P Q a).toContinuousLinearMap (∫ g, orbit P Q g X ∂μ) = _
    erw [← (orbitLinear P Q a).toContinuousLinearMap.integral_comp_comm
      (orbitIntegrable μ P Q hP hQ X)]
    change (∫ g, orbit P Q a (orbit P Q g X) ∂μ) = _
    simp_rw [← orbit_mul]
    exact integral_mul_left_eq_self (μ := μ) (fun g => orbit P Q g X) a
  · intro L hL
    change L.toContinuousLinearMap (∫ g, orbit P Q g X ∂μ) = _
    erw [← L.toContinuousLinearMap.integral_comp_comm (orbitIntegrable μ P Q hP hQ X)]
    change (∫ g, L (orbit P Q g X) ∂μ) = _
    simp [hL]

omit [μ.IsMulLeftInvariant] in
private theorem eqAverage (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : Continuous P) (hQ : Continuous Q) (X Y : Matrix I J ℂ)
    (h : Solves P Q X Y) : Y = average μ P Q hP hQ X := by
  have fixed : average μ P Q hP hQ Y = Y := by
    change (∫ g, orbit P Q g Y ∂μ) = Y
    simp [h.1]
  have invariant (a : G) (Z : Matrix I J ℂ) :
      average μ P Q hP hQ (orbit P Q a Z) = average μ P Q hP hQ Z := by
    change (∫ g, orbit P Q g (orbit P Q a Z) ∂μ) = _
    simp_rw [← orbit_mul]
    exact integral_mul_right_eq_self (μ := μ) (fun g => orbit P Q g Z) a
  ext i j
  let L := (Matrix.entryLinearMap ℂ ℂ i j).comp (average μ P Q hP hQ)
  have he := h.2 L (fun a Z => congrArg (fun A : Matrix I J ℂ => A i j) (invariant a Z))
  change average μ P Q hP hQ Y i j = _ at he
  rwa [fixed] at he

private theorem singleCoefficient (A : Matrix I I ℂ) (B : Matrix J J ℂ)
    (i j : I) (k l : J) :
    ((A * Matrix.single j k (1 : ℂ)) * B) i l = A i j * B k l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp
  · intro a _ ha
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ha A, zero_mul]
  · simp

private theorem kernel (P : G →* Matrix I I ℂ) (Q : G →* Matrix J J ℂ)
    (hP : Continuous P) (hQ : Continuous Q) : KernelFormula μ P Q := by
  refine ⟨finiteTests P Q, fun X => ⟨average μ P Q hP hQ X, averageSolves μ P Q hP hQ X,
    fun Y => eqAverage μ P Q hP hQ X Y⟩, ?_⟩
  intro i j k l Y hY
  rw [eqAverage μ P Q hP hQ _ _ hY]
  let L := (Matrix.entryLinearMap ℂ ℂ i l).toContinuousLinearMap
  change _ = L (∫ g, orbit P Q g (Matrix.single j k 1) ∂μ)
  erw [← L.integral_comp_comm (orbitIntegrable μ P Q hP hQ (Matrix.single j k (1 : ℂ)))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g =>
    (singleCoefficient (P g) (Q g⁻¹) i j k l).symm)

omit [Group G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] in
private theorem tensorContinuous (f : G → Matrix I I ℂ) (g : G → Matrix J J ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x ⊗ₖ g x) :=
  continuous_matrix fun a b => (hf.matrix_elem a.1 b.1).mul (hg.matrix_elem a.2 b.2)

private theorem answer (e : G →* M) (R : M →* Matrix I I ℂ) (S : M →* Matrix J J ℂ)
    (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) : Answer μ e R S := by
  let P := (tensor R R).comp e
  let Q := (tensor S S).comp e
  let T := (tensor R S).comp e
  have hP : Continuous P := tensorContinuous (R.comp e) (R.comp e) hR hR
  have hQ : Continuous Q := tensorContinuous (S.comp e) (S.comp e) hS hS
  have hT : Continuous T := tensorContinuous (R.comp e) (S.comp e) hR hS
  have hPQ := kernel μ P Q hP hQ
  refine ⟨hPQ, kernel μ T T hT hT, ?_, ?_⟩
  · intro i j k l m n r s Y hY
    rw [← hPQ.2.2 (i, m) (j, n) (k, r) (l, s) Y hY]
    apply integral_congr_ae
    filter_upwards [] with g
    change _ = (R (e g) i j * R (e g) m n) *
      (S (e g⁻¹) k l * S (e g⁻¹) r s)
    ring
  · intro A B Y hY
    let C := R A ⊗ₖ S (A ^ 2)
    let X := R B ⊗ₖ S (B ^ 2)
    let F := ((Matrix.traceLinearMap (I × J) ℂ ℂ).comp
      (LinearMap.mulLeft ℂ C)).toContinuousLinearMap
    rw [eqAverage μ T T hT hT X Y hY]
    change _ = F (∫ g, orbit T T g X ∂μ)
    erw [← F.integral_comp_comm (orbitIntegrable μ T T hT hT X)]
    apply integral_congr_ae
    filter_upwards [] with g
    change _ = (C * ((R (e g) ⊗ₖ S (e g)) * X *
      (R (e g⁻¹) ⊗ₖ S (e g⁻¹)))).trace
    simp only [C, X, map_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.mul_assoc]

omit [MeasurableMul G] in
private theorem rightInvariant [LocallyCompactSpace G] (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  constructor
  intro g
  let f : G →* G := (MulAut.conj g⁻¹).toMonoidHom
  have hf : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have hp := MonoidHom.measurePreserving (μ := ν) (ν := ν) hf (MulAut.conj g⁻¹).surjective rfl
  have hl : Measurable (fun x : G => g * x) := (continuous_const.mul continuous_id).measurable
  have hcomp : f ∘ (fun x : G => g * x) = fun x => x * g := by
    funext x
    change g⁻¹ * (g * x) * g⁻¹⁻¹ = x * g
    simp [← mul_assoc]
  rw [← hcomp, ← Measure.map_map hf.measurable hl, map_mul_left_eq_self]
  exact hp.map_eq

private theorem unitaryAnswer (N : ℕ) (μ : Measure (U N))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (e : U N →* M) (R : M →* Matrix I I ℂ) (S : M →* Matrix J J ℂ)
    (hR : Continuous (R.comp e)) (hS : Continuous (S.comp e)) : Answer μ e R S := by
  let : BorelSpace (U N) := ⟨rfl⟩
  let : LocallyCompactSpace (U N) := by
    let : LocallyCompactSpace (Matrix (Fin N) (Fin N) ℂ) :=
      inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → ℂ))
    exact (isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)).locallyCompactSpace
  let : CompactSpace (U N) := by
    by_contra h
    rw [not_compactSpace_iff] at h
    simpa using measure_univ_of_isMulLeftInvariant μ
  let := rightInvariant μ
  exact answer μ e R S hR hS

end OMA.Aux_mo_339497

theorem OMA.solution : type_of% @OMA.S_mo_339497.main := by
  intro N d e μ hprob hhaar
  refine ⟨fun R S => OMA.Aux_mo_339497.unitaryAnswer N μ _ R S,
    fun R S => OMA.Aux_mo_339497.unitaryAnswer N μ _ R S, fun g => ?_⟩
  rfl

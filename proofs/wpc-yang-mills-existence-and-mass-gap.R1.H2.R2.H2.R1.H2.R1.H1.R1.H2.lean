import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @NotoriousPyro
-- Related vacuum-line model: @yizhizhangxiu, https://github.com/lefttosolve2/open-math-agents/pull/248512
-- Here every original Wilson insertion is retained via a redundant complex token coordinate.
-- The step has no boundary condition relating those correlations to the new fields.

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set Function
open scoped Classical InnerProductSpace

noncomputable section
namespace WilsonPullback

abbrev line : HilbertSpace where
  carrier := ℂ

abbrev labels : FieldLabels where
  carrier := ℂ

def atom (s : Set Spacetime) : ℂ →L[ℂ] ℂ :=
  if (0 : Spacetime) ∈ s then ContinuousLinearMap.id ℂ ℂ else 0

def spectrum : EnergyMomentumMeasure line where
  projection := atom
  empty := by simp [atom]
  univ := by simp [atom]
  intersection := by
    intro a b _ _
    by_cases ha : (0 : Spacetime) ∈ a <;> by_cases hb : (0 : Spacetime) ∈ b <;>
      simp [atom, ha, hb]
  selfAdjoint := by
    intro s _
    by_cases hs : (0 : Spacetime) ∈ s <;> simp [atom, hs, ContinuousLinearMap.adjoint_id]
  countablyAdditive := by
    intro R _ hdisj z
    by_cases hu : (0 : Spacetime) ∈ ⋃ i, R i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      rw [show atom (⋃ j, R j) = atom (R i) by simp [atom, hu, hi]]
      apply hasSum_single i
      intro j hji
      have hj : (0 : Spacetime) ∉ R j := fun h => Set.disjoint_left.mp (hdisj hji) h hi
      simp [atom, hj]
    · have hn : ∀ j, (0 : Spacetime) ∉ R j := fun j h => hu (mem_iUnion.mpr ⟨j, h⟩)
      simp [atom, hu, hn, hasSum_zero]
  diagonal z := ENNReal.ofReal (‖z‖ ^ 2) • Measure.dirac (0 : Spacetime)
  finite z := Measure.smul_finite _ ENNReal.ofReal_ne_top
  diagonalIdentity := by
    intro s _ z
    by_cases hs : (0 : Spacetime) ∈ s <;>
      simp [atom, hs, Measure.real, Measure.smul_apply, Measure.dirac_apply, Set.indicator,
        inner_self_eq_norm_sq_to_K]

def translations : TranslationAction line where
  operator _ := ContinuousLinearMap.id ℂ ℂ
  identity := rfl
  add _ _ := rfl
  unitary _ _ := rfl
  stronglyContinuous _ := continuous_const

variable {H : HilbertSpace} {L : FieldLabels} (A : PoincareAction H L)

def passive : PoincareAction line labels where
  Symmetry := A.Symmetry
  onStates _ := ContinuousLinearMap.id ℂ ℂ
  onLabels _ := LinearEquiv.refl ℂ ℂ
  onTests := A.onTests
  pureTranslation := A.pureTranslation
  identity := rfl
  composition _ _ := rfl
  unitary _ _ := rfl
  stronglyContinuous _ := continuous_const
  coordinates := A.coordinates
  identityCoordinates := A.identityCoordinates
  productCoordinates := A.productCoordinates
  translationCoordinates := A.translationCoordinates
  pullback := A.pullback
  translationZero := A.translationZero
  translationAdd := A.translationAdd

abbrev D := (⊤ : Submodule ℂ ℂ)

def fields : FieldSystem line labels where
  domain := D
  vacuum := ⟨1, Submodule.mem_top⟩
  field := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
    ((SchwartzMap.integralCLM ℂ (volume : Measure Spacetime)).toLinearMap.smulRight
      (LinearMap.id : D →ₗ[ℂ] D))

def theory : WightmanTheory line labels where
  fields := fields
  adjointLabel := (starRingEnd ℂ).toSemilinearMap
  translations := translations
  energyMomentum := spectrum
  poincare := passive A
  translationCompatibility _ := rfl

theorem zero_energy : (theory A).W0 where
  spectralRepresentation := by
    intro z p
    change charFun (ENNReal.ofReal (‖z‖ ^ 2) • Measure.dirac (0 : Spacetime)) p = inner ℂ z z
    rw [charFun_apply, integral_smul_measure, integral_dirac, inner_zero_left,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, inner_self_eq_norm_sq_to_K]
    simp [Complex.real_smul]
  positiveEnergy := by
    have hzero : (0 : Spacetime) ∈ forwardCone := by
      simp [forwardCone, time, spatial]
      rfl
    change atom forwardConeᶜ = 0
    simp [atom, hzero]
  uniqueVacuum z _ := ⟨z, by change (z : ℂ) • (1 : ℂ) = z; simp⟩

theorem domains : (theory A).W1 where
  domain := by
    constructor
    · exact norm_one
    · change Dense ((⊤ : Submodule ℂ ℂ) : Set ℂ)
      simp
    · refine le_antisymm ?_ le_top
      intro z _
      rw [show z = z • (1 : ℂ) by simp]
      exact Submodule.smul_mem _ z (Submodule.subset_span ⟨[], rfl⟩)
    · intro l v
      change Continuous (fun f : YangMills.TestFunction =>
        (l : ℂ) * ((∫ x, f x) * (v.val : ℂ)))
      exact continuous_const.mul ((SchwartzMap.integralCLM ℂ
        (volume : Measure Spacetime)).continuous.mul continuous_const)
  adjoint := by
    intro l f v w
    change inner ℂ ((l : ℂ) * ((∫ x, f x) * v.val)) w.val =
      inner ℂ v.val ((starRingEnd ℂ) (l : ℂ) * ((∫ x, (starRingEnd ℂ) (f x)) * w.val))
    rw [integral_conj]
    simp only [RCLike.inner_apply, map_mul]
    ring

theorem locality : (theory A).W3 where
  locality := by
    intro a b f t _ z
    apply Subtype.ext
    change (a : ℂ) * ((∫ x, f x) * ((b : ℂ) * ((∫ x, t x) * z.val))) =
      b * ((∫ x, t x) * (a * ((∫ x, f x) * z.val)))
    ring

theorem invariant_integral (a : A.Symmetry) (f : YangMills.TestFunction) :
    (∫ x, A.onTests a f x) = ∫ x, f x := by
  let g := (A.coordinates a).1
  let y := (A.coordinates a).2
  let F := fun x : Spacetime => f ((g.val⁻¹).val x)
  have hc : Continuous F := f.continuous.comp (g.val⁻¹).val.continuous
  have hm : Measure.map g.val.val volume = volume := by
    change Measure.map g.val.val.toLinearMap (volume : Measure Spacetime) = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
        (g.property.1.trans_ne one_ne_zero), g.property.1]
    simp
  have hi := integral_map (μ := (volume : Measure Spacetime))
    g.val.val.continuous.aemeasurable hc.aestronglyMeasurable
  rw [hm] at hi
  have hinv (x : Spacetime) : (g.val⁻¹).val (g.val.val x) = x := by
    change ((g.val⁻¹).val * g.val.val) x = x
    rw [Units.inv_mul]
    rfl
  simp only [A.pullback]
  change (∫ x, F (x - y)) = _
  rw [integral_sub_right_eq_self F y, hi]
  simp only [F, hinv]

theorem covariance : (theory A).W2 where
  labelIdentity _ := rfl
  labelComposition _ _ _ := rfl
  domainInvariant _ := fun _ hx => hx
  vacuumInvariant _ := rfl
  fieldCovariance := by
    intro a l f v
    change (l : ℂ) * ((∫ x, f x) * v.val) =
      l * ((∫ x, A.onTests a f x) * v.val)
    exact congrArg (fun z : ℂ => (l : ℂ) * (z * v.val)) (invariant_integral A a f).symm

theorem acting : fields.Faithful := by
  intro z hz
  let b : ContDiffBump (0 : Spacetime) := ⟨1, 2, by norm_num, by norm_num⟩
  let r : SchwartzMap Spacetime ℝ :=
    (b.hasCompactSupport_normed (μ := volume)).toSchwartzMap b.contDiff_normed
  let f : YangMills.TestFunction := SchwartzMap.postcompCLM Complex.ofRealCLM r
  have hf : (∫ x, f x) = 1 := by
    change (∫ x, (↑(b.normed volume x) : ℂ)) = 1
    rw [integral_complex_ofReal, b.integral_normed, Complex.ofReal_one]
  refine ⟨f, fun h => hz ?_⟩
  have he := congrArg (fun U : D →ₗ[ℂ] D => (U ⟨1, Submodule.mem_top⟩).val) h
  change (z : ℂ) * ((∫ x, f x) * 1) = 0 at he
  simpa [hf] using he

theorem no_finite_excitation : ¬ PositiveFiniteMassGap (theory A) := by
  rintro ⟨_, c, _, _, _, hc⟩
  apply hc
  change atom {p | 0 < time p ∧ time p < c} = 0
  simp [atom, time]

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- The second coordinate does not enter the insertion. Every old token is
still available and its finite lattice observable is unchanged. -/
def expanded (C : WilsonFamily g) : WilsonFamily g := { C with
  Token := C.Token × ℂ
  insertion := fun N p v => C.insertion N p v.1 }

theorem regular (h : WilsonRegularity C) : WilsonRegularity (expanded C) where
  running := h.running
  continuous N p v x := h.continuous N p v.1 x
  invariant N p v x := h.invariant N p v.1 x
  localSupport v := h.localSupport v.1

variable (T : Hierarchy C)

/-- A set equivalence suffices here. The step imposes neither linearity nor
continuity on the projection from insertion tokens to field tags. -/
theorem code_exists (d : ℕ) : Nonempty ((T.Field d × ℂ) ≃ ℂ) := by
  let : MeasurableSpace (T.Field d × ℂ) := borel _
  let : BorelSpace (T.Field d × ℂ) := ⟨rfl⟩
  have h := (measurableEmbedding_embeddingReal (T.Field d × ℂ)).injective
  exact Function.Embedding.antisymm
    ⟨_, Complex.ofReal_injective.comp h⟩ ⟨fun z => (0, z), fun _ _ e => congrArg Prod.snd e⟩

def code (d : ℕ) := Classical.choice (code_exists T d)

abbrev Tag := Σ _ : ℕ, ℂ

def encode (v : T.Tag) (z : ℂ) : Tag := ⟨v.1, code T v.1 (v.2, z)⟩

def decode (v : Tag) : T.Tag := ⟨v.1, ((code T v.1).symm v.2).1⟩

theorem decode_encode (v : T.Tag) (z : ℂ) : decode T (encode T v z) = v := by
  have h := (code T v.1).symm_apply_apply (v.2, z)
  exact congrArg (fun p : T.Field v.1 × ℂ => (⟨v.1, p.1⟩ : T.Tag)) h

def projection (v : (expanded C).Token) : Tag := encode T (T.project v.1) v.2

theorem onto (h : Surjective T.project) : Surjective (projection T) := by
  rintro ⟨d, z⟩
  obtain ⟨⟨v, w⟩, he⟩ := (code T d).surjective z
  obtain ⟨u, hu⟩ := h ⟨d, v⟩
  refine ⟨(u, w), ?_⟩
  change encode T (T.project u) w = ⟨d, z⟩
  rw [hu]
  exact congrArg (Sigma.mk d) he

def lifted : Hierarchy (expanded C) where
  H := line
  labels := labels
  theory := theory T.theory.poincare
  Field _ := ℂ
  toLabel _ := LinearMap.id
  project := projection T
  Character := T.Character
  phaseMeasure := T.phaseMeasure
  selected := T.selected
  correlation s a := T.correlation s (decode T ∘ a)
  continuation a := T.continuation (decode T ∘ a)
  Channel _ := Empty
  actor _ c := nomatch c
  coefficient _ _ _ _ _ := 0
  centeredTrace := code T 4 (T.centeredTrace, 0)

/-- The phase, ordering of volumes, and correlation at each original word survive. -/
theorem converges {o : ℕ → ℕ}
    (h : C.Converges o (fun v => T.correlation none (T.project ∘ v))) :
    (expanded C).Converges o
      (fun v => (lifted T).correlation none ((lifted T).project ∘ v)) := by
  intro n v t
  have he : decode T ∘ (projection T ∘ v) = T.project ∘ (fun i => (v i).1) := by
    funext i
    exact decode_encode T (T.project (v i).1) (v i).2
  have ht := h n (fun i => (v i).1) t
  dsimp only at ht
  rw [← he] at ht
  exact ht

end WilsonPullback

open WilsonPullback

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  rintro g _ _ ⟨C, hreg, order, ho, T, hc, _, _, hp, hprob, hpos⟩
  refine ⟨expanded C, regular hreg, order, ho, lifted T, converges T hc,
    ⟨zero_energy _, domains _, covariance _, locality _⟩, acting,
    fun _ => fun _ _ e => e, ?_, ?_, onto T hp, hprob, hpos⟩
  · obtain ⟨f, hf⟩ := acting (1 : ℂ) one_ne_zero
    exact ⟨⟨0, (1 : ℂ)⟩, f, hf⟩
  · exact fun z => ⟨⟨0, z⟩, rfl⟩

end

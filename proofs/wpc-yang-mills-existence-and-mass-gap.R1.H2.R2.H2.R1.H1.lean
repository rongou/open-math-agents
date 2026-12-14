import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1


/-!
Wilson convergence with constant zero insertions. Positive-order moments vanish.
At order zero the Wilson law is normalized, and the continuum volume is the unit
mass on the empty tuple. H1 only requires the hierarchy and the convergence.
-/

noncomputable section

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Function Set
open scoped BigOperators Topology Distributions

namespace YMZeroInsertion

def zeroInsertion {g : GaugeGroup} (C : WilsonFamily g) : WilsonFamily g :=
  { C with insertion := fun _ _ _ _ _ => 0 }

theorem zeroInsertion_regular {g : GaugeGroup} {C : WilsonFamily g}
    (h : WilsonRegularity C) : WilsonRegularity (zeroInsertion C) := by
  refine ⟨h.running, ?_, ?_, ?_⟩
  · intro N p v x
    exact continuous_const
  · intros
    rfl
  · intro v
    exact ⟨∅, fun _ _ _ _ _ _ => rfl⟩

theorem moment_succ {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ)
    (v : Fin (n + 1) → (zeroInsertion C).Token)
    (x : Fin (n + 1) → Site ((zeroInsertion C).period p * (zeroInsertion C).denominator N)) :
    (zeroInsertion C).finiteMoment N p v x = 0 := by
  simp [WilsonFamily.finiteMoment, zeroInsertion]
  exact integral_zero _ _

theorem smear_succ {g : GaugeGroup} (C : WilsonFamily g) (N p n : ℕ)
    (v : Fin (n + 1) → (zeroInsertion C).Token)
    (t : WilsonFamily.SeparatedTest (n + 1)) :
    (zeroInsertion C).smear N p v t = 0 := by
  simp [WilsonFamily.smear, moment_succ]

theorem eventually_suitable {g : GaugeGroup} (C : WilsonFamily g)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∀ᶠ p in atTop, C.suitable p t := by
  obtain ⟨r, hr⟩ := t.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Points n)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * r)
  have hm' : ∀ p : ℕ, p ≤ (C.period p).val := C.periodStrict.id_le
  filter_upwards [eventually_ge_atTop m] with p hp
  intro x hx i a
  have hnorm : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr hx
  have hc : |x i a| ≤ ‖x‖ := by
    exact (PiLp.norm_apply_le (x i) a).trans (PiLp.norm_apply_le x i)
  have hmp : (m : ℝ) ≤ (C.period p).val := by exact_mod_cast hp.trans (hm' p)
  exact abs_lt.mp (lt_of_le_of_lt (hc.trans hnorm) (by linarith))

private def lorentzId : ProperLorentz :=
  ⟨1, by simp, by simp, by simp⟩

private def lorentzMul (A B : ProperLorentz) : ProperLorentz :=
  ⟨A.val * B.val, by
    change LinearMap.det (A.val.val.toLinearMap.comp B.val.val.toLinearMap) = 1
    rw [LinearMap.det_comp, A.property.1, B.property.1, mul_one],
    fun x => (A.property.2.1 (B.val.val x)).trans (B.property.2.1 x),
    fun x => (A.property.2.2 (B.val.val x)).trans (B.property.2.2 x)⟩

private def affineInverse (s : PoincareCoordinates) (x : Spacetime) : Spacetime :=
  (s.1.val⁻¹).val (x - s.2)

private theorem affineInverse_temperate (s : PoincareCoordinates) :
    (affineInverse s).HasTemperateGrowth := by
  convert (s.1.val⁻¹).val.hasTemperateGrowth.sub
    (HasTemperateGrowth.const ((s.1.val⁻¹).val s.2)) using 1
  funext x
  exact map_sub (s.1.val⁻¹).val x s.2

private theorem affineInverse_antilipschitz (s : PoincareCoordinates) :
    AntilipschitzWith ‖s.1.val.val‖₊ (affineInverse s) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have h : s.1.val.val (affineInverse s x) = x - s.2 := by
    change (s.1.val.val * (s.1.val⁻¹).val) (x - s.2) = x - s.2
    rw [← Units.val_mul, mul_inv_cancel]
    rfl
  have h' : s.1.val.val (affineInverse s y) = y - s.2 := by
    change (s.1.val.val * (s.1.val⁻¹).val) (y - s.2) = y - s.2
    rw [← Units.val_mul, mul_inv_cancel]
    rfl
  have hdist := s.1.val.val.lipschitz.dist_le_mul (affineInverse s x) (affineInverse s y)
  simpa [h, h', dist_eq_norm, sub_sub_sub_cancel_right] using hdist

private def pullbackTests (s : PoincareCoordinates) (f : YangMills.TestFunction) :
    YangMills.TestFunction :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (affineInverse_temperate s)
    (affineInverse_antilipschitz s) f

private def coordAction (H : HilbertSpace) (L : FieldLabels) : PoincareAction H L where
  Symmetry := PoincareCoordinates
  one := ⟨(lorentzId, 0)⟩
  mul := ⟨fun A B => (lorentzMul A.1 B.1, A.1.val.val B.2 + A.2)⟩
  topology := inferInstance
  onStates := fun _ => ContinuousLinearMap.id ℂ _
  onLabels := fun _ => LinearEquiv.refl ℂ _
  onTests := pullbackTests
  pureTranslation := fun x => (lorentzId, x)
  identity := rfl
  composition := by intros; ext x; rfl
  unitary := by intros; rfl
  stronglyContinuous := by intro; exact continuous_const
  coordinates := Homeomorph.refl _
  identityCoordinates := ⟨rfl, rfl⟩
  productCoordinates := fun _ _ => ⟨rfl, rfl⟩
  translationCoordinates := fun _ => ⟨rfl, rfl⟩
  pullback := by
    intro s f x
    change pullbackTests s f x = f (affineInverse s x)
    rw [pullbackTests, SchwartzMap.compCLMOfAntilipschitz_apply]
    rfl
  translationZero := rfl
  translationAdd := by
    intro x y
    change (lorentzId, x + y) = (lorentzMul lorentzId lorentzId, _ + x)
    apply Prod.ext
    · apply Subtype.ext
      change (1 : (Spacetime →L[ℝ] Spacetime)ˣ) = 1 * 1
      simp
    · exact add_comm x y

private def vacuumH : HilbertSpace where
  carrier := EuclideanSpace ℂ (Fin 0)

private instance : Subsingleton vacuumH.carrier :=
  ⟨fun a b => WithLp.ofLp_injective 2 (Subsingleton.elim a.ofLp b.ofLp)⟩

private def vacuumLabels : FieldLabels where
  carrier := ℂ

private def vacuumSpectral : EnergyMomentumMeasure vacuumH where
  projection := fun _ => 0
  empty := rfl
  univ := Subsingleton.elim _ _
  intersection := fun _ _ => Subsingleton.elim _ _
  selfAdjoint := fun _ => Subsingleton.elim _ _
  countablyAdditive := by
    intros
    simp
  diagonal := fun _ => 0
  finite := by intro; infer_instance
  diagonalIdentity := by intros; simp

private def vacuumTheory : WightmanTheory vacuumH vacuumLabels where
  fields := { domain := ⊤, vacuum := 0, field := 0 }
  adjointLabel := 0
  translations := {
    operator := fun _ => ContinuousLinearMap.id ℂ _
    identity := rfl
    add := by intros; ext x; rfl
    unitary := by intros; rfl
    stronglyContinuous := by intro; exact continuous_const }
  energyMomentum := vacuumSpectral
  poincare := coordAction vacuumH vacuumLabels
  translationCompatibility := fun _ => rfl

def vacuumHierarchy {g : GaugeGroup} (C : WilsonFamily g) : Hierarchy C := by
  letI : MeasurableSpace PUnit := borel _
  letI : BorelSpace PUnit := ⟨rfl⟩
  exact {
    H := vacuumH
    labels := vacuumLabels
    theory := vacuumTheory
    Field := fun _ => ℂ
    toLabel := fun _ => 0
    project := fun _ => ⟨0, 0⟩
    Character := PUnit
    phaseMeasure := Measure.dirac PUnit.unit
    selected := PUnit.unit
    correlation := fun {n} _ _ _ => if n = 0 then 1 else 0
    continuation := fun _ _ _ => 0
    Channel := fun _ => PUnit
    actor := fun _ _ => 0
    coefficient := fun _ _ _ _ _ => 0
    centeredTrace := 0 }

open scoped Matrix.Norms.L2Operator

-- Compactness argument used for the regular Wilson family in PR #208619.
private instance unitaryCompact (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let M := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  have hEq : (Matrix.unitaryGroup (Fin (n + 1)) ℂ : Set M) = {A : M | A * star A = 1} :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff
  have hClosed : IsClosed {A : M | A * star A = 1} :=
    IsClosed.preimage (Continuous.mul continuous_id continuous_star) isClosed_singleton
  have hBounded : Bornology.IsBounded {A : M | A * star A = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : M)]
    refine ⟨1, fun A hA => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hm : A ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := Matrix.mem_unitaryGroup_iff.mpr hA
    exact (CStarRing.norm_of_mem_unitary ⟨Matrix.mem_unitaryGroup_iff'.mp hm, hA⟩).le
  have hc := Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  rw [← hEq] at hc
  exact isCompact_iff_compactSpace.mp hc

private instance imageCompact (g : GaugeGroup) : CompactSpace ↥g.image :=
  isCompact_iff_compactSpace.mp g.imageClosed.isCompact

theorem wilsonLaw_probability (g : GaugeGroup) (l : ℕ+) (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] :
    IsProbabilityMeasure (wilsonLaw g l β haar) := by
  let prior : Measure (Configuration g l) := Measure.pi fun _ => haar
  have : IsProbabilityMeasure prior := by dsimp [prior]; infer_instance
  have hE : Continuous (wilsonEnergy (g := g) (l := l)) := by
    unfold wilsonEnergy
    refine continuous_finsetSum _ fun p _ => ?_
    have hmat : Continuous
        (fun U : Configuration g l => (plaquette U p.1 p.2.val.1 p.2.val.2).val.val) := by
      have he (e : Site l × Axis) :
          Continuous (fun U : Configuration g l => (U e).val.val) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply e))
      exact (he _).mul ((he _).mul ((he _).star.mul (he _).star))
    have htr : Continuous
        (fun U : Configuration g l => Matrix.trace (plaquette U p.1 p.2.val.1 p.2.val.2).val.val) :=
      (Matrix.traceLinearMap (n := Fin (g.n + 1)) (α := ℂ) (R := ℂ)).continuous_of_finiteDimensional.comp hmat
    exact continuous_const.sub ((Complex.continuous_re.comp htr).div_const _)
  change IsProbabilityMeasure (prior.tilted (fun U => -β * wilsonEnergy U))
  apply isProbabilityMeasure_tilted
  have hc : Continuous (fun U : Configuration g l => Real.exp (-β * wilsonEnergy U)) :=
    Real.continuous_exp.comp (continuous_const.mul hE)
  exact hc.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _))

private instance : Subsingleton (Points 0) :=
  ⟨fun a b => WithLp.ofLp_injective 2 (Subsingleton.elim a.ofLp b.ofLp)⟩

private theorem volume_points_zero : (volume : Measure (Points 0)) = Measure.dirac 0 := by
  let b := stdOrthonormalBasis ℝ (Points 0)
  have hmem : (0 : Points 0) ∈ parallelepiped b := by
    exact (mem_parallelepiped_iff b 0).2 ⟨0, by simp, by simp⟩
  have hmass : (volume : Measure (Points 0)) univ = 1 := by
    rw [← Subsingleton.eq_univ_of_nonempty (show (parallelepiped b).Nonempty from ⟨0, hmem⟩)]
    exact b.volume_parallelepiped
  refine Measure.ext fun s hs => ?_
  rcases eq_empty_or_nonempty s with rfl | hs'
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty hs', hmass]
    simp

theorem smear_zero {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)
    (v : Fin 0 → C.Token) (t : WilsonFamily.SeparatedTest 0) : C.smear N p v t = t 0 := by
  let : IsProbabilityMeasure C.haar := C.probability
  let _ := wilsonLaw_probability g (C.period p * C.denominator N) (C.beta N p) C.haar
  have hm (x : Fin 0 → Site (C.period p * C.denominator N)) :
      C.finiteMoment N p v x = 1 := by
    simp [WilsonFamily.finiteMoment]
  simp only [WilsonFamily.smear, Nat.mul_zero, pow_zero, hm, mul_one, one_mul]
  rw [Fintype.sum_unique]
  congr 1
  exact Subsingleton.elim _ _

theorem zeroInsertion_converges {g : GaugeGroup} (C : WilsonFamily g) :
    (zeroInsertion C).Converges id
      (fun v => (vacuumHierarchy (zeroInsertion C)).correlation none
        ((vacuumHierarchy (zeroInsertion C)).project ∘ v)) := by
  intro n v t
  refine ⟨eventually_suitable (zeroInsertion C) t, ?_⟩
  cases n with
  | zero =>
    refine ⟨fun _ => t 0, fun p _ => ?_, ?_⟩
    · simpa only [smear_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => t 0) atTop (𝓝 (t 0)))
    · change Tendsto (fun _ : ℕ => t 0) atTop (𝓝 (∫ x : Points 0, t x * 1))
      simpa only [mul_one, volume_points_zero, integral_dirac] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => t 0) atTop (𝓝 (t 0)))
  | succ n =>
    refine ⟨fun _ => 0, fun p _ => ?_, ?_⟩
    · simpa only [smear_succ] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    · simp [vacuumHierarchy]

end YMZeroInsertion

open YMZeroInsertion in
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1.H1 := by
  intro g _ _ ⟨C, hC⟩
  exact ⟨zeroInsertion C, zeroInsertion_regular hC, id, strictMono_id,
    vacuumHierarchy (zeroInsertion C), zeroInsertion_converges C⟩

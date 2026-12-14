import FormalConjectures.Millennium.NavierStokes
import Mathlib.Tactic

-- Credit: @Ethant35

/-!
# A compactness criterion for Navier–Stokes on Euclidean space

Use finite-horizon equations with the transporting velocity averaged
over a ball of radius 1/(N+1). H1 asks for regularized flows with a
common energy bound. H2 asks for local derivative estimates along a
choice of horizons. The hypotheses can be studied independently.

The compactness argument itself is unconditional. A single ultrafilter
suffices for all space-time jets. The estimates are only on the closed
forward half-space, including time zero. On each time slice we extract a
sequence on a countable dense set before applying Fatou to the energy.

The converse obstruction, escape_of_breakdown, is relevant even if the
unforced regularity statement is false. For a datum without a global
solution, every proposed budget is violated at a fixed finite stage by
every admissible approximation at all sufficiently large horizons.
Neither regularity nor breakdown is asserted here.
-/
namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open Filter Topology Metric
open scoped Laplacian

section Compactness

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E} {f : ℕ → E → F}

lemma shifted_jets
    (hb : ∀ (m : ℕ) (x : E), x ∈ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ s ∩ closedBall x 1, ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C) :
    ∀ (m : ℕ) (x : E), x ∈ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ s ∩ closedBall x 1, ‖iteratedFDeriv ℝ m (fderiv ℝ (f i)) y‖ ≤ C := by
  intro m x hx
  obtain ⟨C, hC, h⟩ := hb (m+1) x hx
  refine ⟨C, hC, fun i y hy => ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h i y hy

lemma jet_limit [FiniteDimensional ℝ F] (u : Ultrafilter ℕ)
    (hb : ∀ (m : ℕ) (x : E), x ∈ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ s ∩ closedBall x 1, ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C)
    (x : E) (hx : x ∈ s) :
    Tendsto (fun i => f i x) (u : Filter ℕ)
      (𝓝 (limUnder (u : Filter ℕ) fun i => f i x)) := by
  obtain ⟨C, _, h⟩ := hb 0 x hx
  have hmem : closedBall (0 : F) C ∈ u.map (fun i => f i x) := by
    change ∀ᶠ i in (u : Filter ℕ), f i x ∈ closedBall (0 : F) C
    exact Eventually.of_forall fun i => by
      simpa using h i x ⟨hx, mem_closedBall_self zero_le_one⟩
  obtain ⟨b, _, ht⟩ := (isCompact_closedBall (0 : F) C).ultrafilter_le_nhds' _ hmem
  rw [Ultrafilter.coe_map] at ht
  have ht' : Tendsto (fun i => f i x) (u : Filter ℕ) (𝓝 b) := ht
  rw [ht'.limUnder_eq]
  exact ht'

lemma apply_limit {ι : Type} {l : Filter ι} {A : ι → E →L[ℝ] F} {B : E →L[ℝ] F}
    {g : ι → E} {x : E} (hA : Tendsto A l (𝓝 B)) (hg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => A i (g i)) l (𝓝 (B x)) := by
  have hc : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) := by fun_prop
  exact (hc.tendsto _).comp (hA.prodMk_nhds hg)

/-- A uniform first derivative bound on the unit ball gives a linear
modulus at its centre, also for centres on the boundary of the domain. -/
lemma local_modulus (hs : Convex ℝ s)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (m : ℕ) (x : E), x ∈ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ s ∩ closedBall x 1, ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C)
    (x : E) (hx : x ∈ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ s ∩ closedBall x 1,
      ‖f i y - f i x‖ ≤ C * ‖y - x‖ := by
  obtain ⟨C,hC,h⟩ := hb 1 x hx
  refine ⟨C, hC, fun i y hy => ?_⟩
  exact (hs.inter (convex_closedBall x 1)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun _ _ => ((hf i).differentiable (by simp)).differentiableAt)
    (fun z hz => by simpa only [norm_iteratedFDeriv_one] using h i z hz)
    ⟨hx, mem_closedBall_self zero_le_one⟩ hy

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The linear error estimate passes through a common ultrafilter.
This proves differentiability of the limit even on a closed domain. -/
lemma jet_deriv (u : Ultrafilter ℕ) (hs : Convex ℝ s)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (m : ℕ) (x : E), x ∈ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ s ∩ closedBall x 1, ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C)
    (x : E) (hx : x ∈ s) :
    HasFDerivWithinAt (fun z => limUnder (u : Filter ℕ) fun i => f i z)
      (limUnder (u : Filter ℕ) fun i => fderiv ℝ (f i) x) s x := by
  have hf' : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (f i)) :=
    fun i => (hf i).fderiv_right (by simp)
  obtain ⟨C, hC, hmod⟩ := local_modulus hs hf' (shifted_jets hb) x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun y : E => C * ‖y - x‖) (𝓝[s] x) (𝓝 0) := by
    have hcont : Continuous (fun y : E => C * ‖y - x‖) := by fun_prop
    simpa using (hcont.tendsto x).mono_left (nhdsWithin_le_nhds (s := s))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds x zero_lt_one), hlim.eventually (gt_mem_nhds hε)] with y hy hyb hyc
  have hy1 : ‖y - x‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hyb
  have hd := apply_limit (jet_limit u (shifted_jets hb) x hx)
    (tendsto_const_nhds (x := y-x))
  refine le_of_tendsto (((jet_limit u hb y hy).sub (jet_limit u hb x hx)).sub hd).norm ?_
  apply Eventually.of_forall
  intro i
  have hc := hs.inter (convex_closedBall x ‖y-x‖)
  refine hc.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (fun _ _ => ((hf i).differentiable (by simp)).differentiableAt)
    (fun z hz => ?_) ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
      ⟨hy, by simp [mem_closedBall, dist_eq_norm]⟩
  have hz1 : ‖z-x‖ ≤ ‖y-x‖ := by simpa [mem_closedBall, dist_eq_norm] using hz.2
  exact (hmod i z ⟨hz.1, by simpa [mem_closedBall, dist_eq_norm] using hz1.trans hy1⟩).trans
    ((mul_le_mul_of_nonneg_left hz1 hC).trans hyc.le)

lemma jet_smooth (u : Ultrafilter ℕ) (hs : Convex ℝ s) (hu : UniqueDiffOn ℝ s)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (m : ℕ) (x : E), x ∈ s → ∃ C : ℝ, 0 ≤ C ∧
      ∀ i, ∀ y ∈ s ∩ closedBall x 1, ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C) :
    ContDiffOn ℝ ∞ (fun z => limUnder (u : Filter ℕ) fun i => f i z) s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (jet_deriv u hs hf hb x hx).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    refine ⟨by simp, _, ?_, jet_deriv u hs hf hb⟩
    exact ih (fun i => (hf i).fderiv_right (by simp)) (shifted_jets hb)

end Compactness

open scoped ENNReal

/-- An ultralimit cannot directly be put into sequential Fatou.
First extract an ordinary sequence on a countable dense subset, keeping
only the indices where the energy bound holds. Then use equicontinuity. -/
lemma energy_limit {l : Filter ℕ} [l.NeBot] {v : ℕ → ℝ³ → ℝ³} {w : ℝ³ → ℝ³}
    (hc : ∀ i, Continuous (v i)) (hw : Continuous w)
    (he : Equicontinuous v) (hl : ∀ x, Tendsto (fun i => v i x) l (𝓝 (w x)))
    {M : ℝ≥0∞} (hM : M < ⊤)
    (hb : ∀ᶠ i in l, (∫⁻ x, ENNReal.ofReal (‖v i x‖^2)) ≤ M) :
    MemLp (fun x => ‖w x‖) 2 ∧ (∫ x, ‖w x‖^2) < M.toReal + 1 := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq ℝ³
  let J := {i | (∫⁻ x, ENNReal.ofReal (‖v i x‖^2)) ≤ M}
  let r := fun i n => v i (d n)
  have hseq : Tendsto r l (𝓝 fun n => w (d n)) :=
    tendsto_pi_nhds.mpr fun n => hl (d n)
  have hmem : (fun n => w (d n)) ∈ closure (r '' J) :=
    mem_closure_of_tendsto hseq (hb.mono fun i hi => mem_image_of_mem r (show i ∈ J from hi))
  obtain ⟨a, ha, hat⟩ := mem_closure_iff_seq_limit.mp hmem
  choose j hj hj' using ha
  have hjt : ∀ x, Tendsto (fun i => v (j i) x) atTop (𝓝 (w x)) := by
    intro x
    refine (he.comp j x).tendsto_of_mem_closure
      (hw.continuousWithinAt (s := range d) (x := x)) ?_ (hd x)
    rintro _ ⟨n, rfl⟩
    have h := tendsto_pi_nhds.mp hat n
    exact h.congr' (Eventually.of_forall fun i => congrFun (hj' i).symm n)
  let A := fun i (x : ℝ³) => ENNReal.ofReal (‖v (j i) x‖^2)
  have ha' : ∀ x, liminf (fun i => A i x) atTop = ENNReal.ofReal (‖w x‖^2) :=
    fun x => (ENNReal.tendsto_ofReal ((hjt x).norm.pow 2)).liminf_eq
  have hi : (∫⁻ x, ENNReal.ofReal (‖w x‖^2)) ≤ M := by
    have hm : ∀ i, Measurable (A i) := fun i =>
      ((hc (j i)).norm.pow 2).measurable.ennreal_ofReal
    calc
      _ = ∫⁻ x, liminf (fun i => A i x) atTop := by simp_rw [ha']
      _ ≤ liminf (fun i => ∫⁻ x, A i x) atTop := lintegral_liminf_le hm
      _ ≤ M := liminf_le_of_frequently_le (Eventually.of_forall hj).frequently
  have hp : 0 ≤ᵐ[volume] (fun x => ‖w x‖^2) :=
    Eventually.of_forall fun x => sq_nonneg _
  have hint : Integrable (fun x => ‖w x‖^2) :=
    ⟨(hw.norm.pow 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).2 (hi.trans_lt hM)⟩
  refine ⟨((memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr hint).norm, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hint.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hM.ne hi).trans_lt (lt_add_one _)

/-- Ball averages of an equicontinuous family have the same pointwise
limit as the family when the radii decrease to zero. -/
lemma transport_limit {l : Filter ℕ} {N : ℕ → ℕ} (hl : Tendsto N l atTop)
    {v : ℕ → ℝ³ → ℝ³} (hc : ∀ i, Continuous (v i)) (he : Equicontinuous v)
    (x b : ℝ³) (ht : Tendsto (fun i => v i x) l (𝓝 b)) :
    Tendsto (fun i : ℕ => ⨍ y in ball x (1 / ((N i : ℝ)+1)), v i y) l (𝓝 b) := by
  let r := fun i : ℕ => (1 : ℝ) / (N i+1)
  have hr : Tendsto r l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hl
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.equicontinuousAt_iff.mp (he x) (ε/2) (by positivity)
  filter_upwards [hr.eventually (gt_mem_nhds hδ),
    (Metric.tendsto_nhds.mp ht) (ε/2) (by positivity)] with i hi hix
  have hp : 0 < r i := by unfold r; positivity
  have hb : volume (ball x (r i)) ≠ 0 :=
    (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hp⟩).ne'
  have hi' : IntegrableOn (v i) (ball x (r i)) volume :=
    ((hc i).continuousOn.integrableOn_compact (isCompact_closedBall x (r i))).mono_set
      ball_subset_closedBall
  have hm : (⨍ y in ball x (r i), v i y) ∈ closedBall (v i x) (ε/2) := by
    refine (convex_closedBall _ _).set_average_mem isClosed_closedBall hb
      measure_ball_lt_top.ne ?_ hi'
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [mem_closedBall, dist_comm]
    exact (hd y ((mem_ball.mp hy).trans hi) i).le
  exact lt_of_le_of_lt (dist_triangle _ (v i x) b)
    (by simpa [r] using add_lt_add_of_le_of_lt (mem_closedBall.mp hm) hix)

section Slices

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {w : ℝ³ × ℝ → F} {D : ℝ³ × ℝ → (ℝ³ × ℝ →L[ℝ] F)}

/-- Restrict a space-time derivative to a fixed-time slice, including time zero. -/
lemma horizontal (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ z ∈ (univ : Set ℝ³) ×ˢ Ici (0 : ℝ), HasFDerivWithinAt w (D z)
      (univ ×ˢ Ici 0) z) :
    fderiv ℝ (fun x : ℝ³ => w (x,t)) =
      fun x => (D (x,t)).comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ) := by
  funext x
  have h' := h (x,t) ⟨mem_univ _, ht⟩
  exact (h'.comp_hasFDerivAt (f := fun z : ℝ³ => (z,t)) (g := w) x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    (Eventually.of_forall fun z =>
      show (z,t) ∈ (univ : Set ℝ³) ×ˢ Ici (0 : ℝ) from ⟨mem_univ _, ht⟩)).fderiv

lemma vertical (x : ℝ³) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ z ∈ (univ : Set ℝ³) ×ˢ Ici (0 : ℝ), HasFDerivWithinAt w (D z)
      (univ ×ˢ Ici 0) z) :
    derivWithin (fun s => w (x,s)) (Ici 0) t = D (x,t) (0,1) := by
  have h' := h (x,t) ⟨mem_univ _, ht⟩
  have hline : HasDerivWithinAt (fun s => (x,s)) (0,1) (Ici 0) t :=
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  exact (h'.comp_hasDerivWithinAt t hline (fun _ hs => ⟨mem_univ _, hs⟩)).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

lemma horizontal_two (t : ℝ) (ht : 0 ≤ t)
    {A : ℝ³ × ℝ → (ℝ³ × ℝ →L[ℝ] (ℝ³ × ℝ →L[ℝ] F))}
    (h : ∀ z ∈ (univ : Set ℝ³) ×ˢ Ici (0 : ℝ), HasFDerivWithinAt w (D z)
      (univ ×ˢ Ici 0) z)
    (h' : ∀ z ∈ (univ : Set ℝ³) ×ˢ Ici (0 : ℝ), HasFDerivWithinAt D (A z)
      (univ ×ˢ Ici 0) z) (x q : ℝ³) :
    fderiv ℝ (fderiv ℝ (fun z => w (z,t))) x q q = A (x,t) (q,0) (q,0) := by
  rw [horizontal t ht h]
  let j := ContinuousLinearMap.inl ℝ ℝ³ ℝ
  let Q : ((ℝ³ × ℝ) →L[ℝ] F) →L[ℝ] (ℝ³ →L[ℝ] F) := j.precomp F
  have hA := (h' (x,t) ⟨mem_univ _, ht⟩).comp_hasFDerivAt
    (f := fun z : ℝ³ => (z,t)) (g := D) x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    (Eventually.of_forall fun z =>
      show (z,t) ∈ (univ : Set ℝ³) ×ˢ Ici (0 : ℝ) from ⟨mem_univ _, ht⟩)
  have hc : HasFDerivAt (fun z : ℝ³ => (D (z,t)).comp j)
      (Q.comp ((A (x,t)).comp j)) x := Q.hasFDerivAt.comp x hA
  exact congrArg (fun L : ℝ³ →L[ℝ] (ℝ³ →L[ℝ] F) => L q q) hc.fderiv

end Slices

/-- Finitely many early horizons may cut a unit ball. Smoothness controls
each of these finitely many extensions separately on the compact ball. -/
lemma complete_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℕ → ℝ³ × ℝ → F} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (m : ℕ) (z : ℝ³ × ℝ) {C : ℕ → ℝ}
    (h : ∀ i : ℕ, ∀ k ≤ i, m ≤ k → ∀ y : ℝ³ × ℝ, 0 ≤ y.2 → ‖y‖ ≤ (k : ℝ) →
      ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∀ y ∈ (univ ×ˢ Ici (0 : ℝ)) ∩ closedBall z 1,
      ‖iteratedFDeriv ℝ m (f i) y‖ ≤ B := by
  obtain ⟨n, hn⟩ := exists_nat_ge (‖z‖+1)
  let N := max n m
  have hC : 0 ≤ |C N| := abs_nonneg _
  have hb (i : ℕ) : ∃ b : ℝ, ∀ y ∈ closedBall z 1, ‖iteratedFDeriv ℝ m (f i) y‖ ≤ b :=
    (isCompact_closedBall z 1).exists_bound_of_continuousOn
      ((contDiff_infty.1 (hf i) m).continuous_iteratedFDeriv le_rfl).continuousOn
  choose b hb' using hb
  refine ⟨|C N| + ∑ j ∈ Finset.range N, |b j|, by positivity, fun i y hy => ?_⟩
  rcases lt_or_ge i N with hi | hi
  · have hs : |b i| ≤ ∑ j ∈ Finset.range N, |b j| :=
      Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr hi)
    exact (hb' i _ hy.2).trans ((le_abs_self _).trans (hs.trans (le_add_of_nonneg_left hC)))
  · have hy' : ‖y‖ ≤ (N : ℝ) := by
      have hd : ‖y-z‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hy.2
      calc
        ‖y‖ ≤ ‖y-z‖ + ‖z‖ := norm_le_norm_sub_add _ _
        _ ≤ ‖z‖ + 1 := by linarith
        _ ≤ n := hn
        _ ≤ (N : ℝ) := by exact_mod_cast le_max_left n m
    exact (h i N hi (le_max_right _ _) y hy.1.2 hy').trans
      ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))

/-- The pointwise jet limits determine both derivatives in the equation.
For the Laplacian, only the diagonal second spatial derivatives are needed. -/
lemma slice_limits {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (u : Ultrafilter ℕ) {f : ℕ → ℝ³ × ℝ → F}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (m : ℕ) (z : ℝ³ × ℝ), z ∈ univ ×ˢ Ici (0 : ℝ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ (univ ×ˢ Ici (0 : ℝ)) ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C)
    (x : ℝ³) (t : ℝ) (ht : 0 ≤ t) :
    let l := (u : Filter ℕ)
    let w := fun z => limUnder l fun i => f i z
    Tendsto (fun i => fderiv ℝ (fun y => f i (y,t)) x) l
      (𝓝 (fderiv ℝ (fun y => w (y,t)) x)) ∧
    Tendsto (fun i => derivWithin (fun s => f i (x,s)) (Ici 0) t) l
      (𝓝 (derivWithin (fun s => w (x,s)) (Ici 0) t)) ∧
    Tendsto (fun i => Δ (fun y => f i (y,t)) x) l
      (𝓝 (Δ (fun y => w (y,t)) x)) := by
  intro l w
  let S := (univ : Set ℝ³) ×ˢ Ici (0 : ℝ)
  let D := fun z => limUnder l fun i => fderiv ℝ (f i) z
  let A := fun z => limUnder l fun i => fderiv ℝ (fderiv ℝ (f i)) z
  have hs : Convex ℝ S := convex_univ.prod (convex_Ici _)
  have hz : (x,t) ∈ S := ⟨mem_univ _, ht⟩
  have hf' : ∀ i, ContDiff ℝ ∞ (fderiv ℝ (f i)) :=
    fun i => (hf i).fderiv_right (by simp)
  have hD : ∀ z ∈ S, HasFDerivWithinAt w (D z) S z := jet_deriv u hs hf hb
  have hA : ∀ z ∈ S, HasFDerivWithinAt D (A z) S z :=
    jet_deriv u hs hf' (shifted_jets hb)
  have hdi (i) : ∀ z ∈ S, HasFDerivWithinAt (f i) (fderiv ℝ (f i) z) S z :=
    fun z _ => ((hf i).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hai (i) : ∀ z ∈ S, HasFDerivWithinAt (fderiv ℝ (f i))
      (fderiv ℝ (fderiv ℝ (f i)) z) S z :=
    fun z _ => ((hf' i).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt
  have hd := jet_limit u (shifted_jets hb) (x,t) hz
  have ha := jet_limit u (shifted_jets (shifted_jets hb)) (x,t) hz
  refine ⟨?_, ?_, ?_⟩
  · rw [horizontal _ ht hD]
    let Q : ((ℝ³ × ℝ) →L[ℝ] F) →L[ℝ] (ℝ³ →L[ℝ] F) :=
      (ContinuousLinearMap.inl ℝ ℝ³ ℝ).precomp F
    refine ((Q.continuous.tendsto _).comp hd).congr ?_
    intro i
    rw [horizontal _ ht (hdi i)]
    rfl
  · rw [vertical _ _ ht hD]
    refine (apply_limit hd (tendsto_const_nhds (x := ((0 : ℝ³),(1 : ℝ))))).congr ?_
    intro i
    rw [vertical _ _ ht (hdi i)]
  · simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine tendsto_finsetSum _ fun j _ => ?_
    let q := stdOrthonormalBasis ℝ ℝ³ j
    rw [horizontal_two t ht hD hA x q]
    have hq : Tendsto (fun _ : ℕ => (q, (0 : ℝ))) l (𝓝 (q,0)) := tendsto_const_nhds
    refine (apply_limit (apply_limit ha hq) hq).congr ?_
    intro i
    exact (horizontal_two t ht (hdi i) (hai i) x q).symm

lemma slice_equicontinuous {f : ℕ → ℝ³ × ℝ → ℝ³}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ (m : ℕ) (z : ℝ³ × ℝ), z ∈ univ ×ˢ Ici (0 : ℝ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ (univ ×ˢ Ici (0 : ℝ)) ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (f i) y‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    Equicontinuous (fun i (x : ℝ³) => f i (x,t)) := by
  intro x
  obtain ⟨C, _, hC⟩ := local_modulus (convex_univ.prod (convex_Ici _)) hf hb
    (x,t) ⟨mem_univ _, ht⟩
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have h0 : Tendsto (fun y : ℝ³ => C * ‖y-x‖) (𝓝 x) (𝓝 0) := by
    have h : Continuous (fun y : ℝ³ => C * ‖y-x‖) := by fun_prop
    simpa using h.tendsto x
  filter_upwards [h0.eventually (gt_mem_nhds hε), closedBall_mem_nhds x zero_lt_one]
    with y hy hby
  intro i
  have hd : (y,t) ∈ closedBall (x,t) 1 := by
    simpa [mem_closedBall, Prod.dist_eq] using (mem_closedBall.mp hby)
  have h := hC i (y,t) ⟨⟨mem_univ _, ht⟩, hd⟩
  rw [dist_comm, dist_eq_norm]
  apply lt_of_le_of_lt h
  simpa [Prod.norm_def] using hy

lemma trace_limit {l : Filter ℕ} [l.NeBot] {v : ℕ → ℝ³ → ℝ³} {w : ℝ³ → ℝ³}
    {x : ℝ³} (hd : Tendsto (fun i => fderiv ℝ (v i) x) l (𝓝 (fderiv ℝ w x)))
    (hz : ∀ᶠ i in l, ∇⬝ (v i) x = 0) : ∇⬝ w x = 0 := by
  let T : (ℝ³ →L[ℝ] ℝ³) →ₗ[ℝ] ℝ :=
    (LinearMap.trace ℝ ℝ³).comp (ContinuousLinearMap.coeLM ℝ)
  have h : Tendsto (fun i => ∇⬝ (v i) x) l (𝓝 (∇⬝ w x)) :=
    (T.continuous_of_finiteDimensional.tendsto _).comp hd
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm))

/-- Finite-horizon regularized existence. Only the transporting velocity
is averaged. The pressure is normalized at the spatial origin. -/
def H1 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ N : ℕ, ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
      (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
      (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧
      (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
        derivWithin (v x ·) (Ici 0) t +
          fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =
            ν • Δ (v · t) x - gradient (p · t) x)

/-- Only finitely many bounds are tested at any stage r. For every r,
one horizon N at least r must suffice for the first r orders of derivatives
on the corresponding forward balls. The budget C k for each fixed ball
and order cutoff k is independent of all subsequent stages. -/
def H2 : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ M : ℝ≥0∞, M < ⊤ →
      ∃ C : ℕ → ℝ, ∀ r : ℕ, ∃ N : ℕ, r ≤ N ∧
        ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
          (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
           (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
           (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧
           (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
           (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
             derivWithin (v x ·) (Ici 0) t +
               fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =
                 ν • Δ (v · t) x - gradient (p · t) x)) →
          ∀ k ≤ r, ∀ m ≤ k, ∀ z : ℝ³ × ℝ, 0 ≤ z.2 → ‖z‖ ≤ (k : ℝ) →
            ‖iteratedFDeriv ℝ m (↿v) z‖ ≤ C k ∧ ‖iteratedFDeriv ℝ m (↿p) z‖ ≤ C k

/-- The approximating pair may be chosen afresh for each stage. We need
no compatibility, uniqueness or convergence in the hypotheses. -/
lemma regularized_compactness {ν : ℝ} {u₀ : ℝ³ → ℝ³} {M : ℝ≥0∞}
    (hM : M < ⊤) (C : ℕ → ℝ)
    (h : ∀ r : ℕ, ∃ N : ℕ, r ≤ N ∧ ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
        (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
         (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
         (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧
         (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
         (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
           derivWithin (v x ·) (Ici 0) t +
             fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =
               ν • Δ (v · t) x - gradient (p · t) x)) ∧
        ∀ k ≤ r, ∀ m ≤ k, ∀ z : ℝ³ × ℝ, 0 ≤ z.2 → ‖z‖ ≤ (k : ℝ) →
          ‖iteratedFDeriv ℝ m (↿v) z‖ ≤ C k ∧ ‖iteratedFDeriv ℝ m (↿p) z‖ ≤ C k) :
    ∃ w q, NavierStokesExistenceAndSmoothnessRn ν u₀ 0 w q := by
  choose N hN v p hp ha using h
  let V : ℕ → ℝ³ × ℝ → ℝ³ := fun i z => v i z.1 z.2
  let P : ℕ → ℝ³ × ℝ → ℝ := fun i z => p i z.1 z.2
  let S := (univ : Set ℝ³) ×ˢ Ici (0 : ℝ)
  have hS : Convex ℝ S := convex_univ.prod (convex_Ici _)
  have hU : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  have hv : ∀ i, ContDiff ℝ ∞ (V i) := fun i => (hp i).1
  have hq : ∀ i, ContDiff ℝ ∞ (P i) := fun i => (hp i).2.1
  have bv : ∀ (m : ℕ) (z : ℝ³ × ℝ), z ∈ S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ S ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (V i) y‖ ≤ C := by
    intro m z _
    exact complete_bound (C := C) hv m z fun i k hki hmk y hy ht =>
      (ha i k hki m hmk y hy ht).1
  have bp : ∀ (m : ℕ) (z : ℝ³ × ℝ), z ∈ S →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ y ∈ S ∩ closedBall z 1,
        ‖iteratedFDeriv ℝ m (P i) y‖ ≤ C := by
    intro m z _
    exact complete_bound (C := C) hq m z fun i k hki hmk y hy ht =>
      (ha i k hki m hmk y hy ht).2
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let l := (u : Filter ℕ)
  have hl : l ≤ atTop := Ultrafilter.of_le _
  have hscale : Tendsto N l atTop :=
    tendsto_atTop.2 fun n => ((eventually_ge_atTop n).filter_mono hl).mono
      fun i hi => hi.trans (hN i)
  let w := fun (x : ℝ³) (t : ℝ) => limUnder l fun i => v i x t
  let q := fun (x : ℝ³) (t : ℝ) => limUnder l fun i => p i x t
  have hw : ContDiffOn ℝ ∞ (↿w) S := jet_smooth u hS hU hv bv
  have hq' : ContDiffOn ℝ ∞ (↿q) S := jet_smooth u hS hU hq bp
  have hav (t : ℝ) (ht : 0 ≤ t) : ∀ᶠ i : ℕ in l, t ∈ Icc 0 (N i : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (hscale.eventually (eventually_ge_atTop n)).mono fun i hi =>
      ⟨ht, hn.trans (by exact_mod_cast hi)⟩
  have hvx (t : ℝ) (i : ℕ) : Continuous (fun x => v i x t) :=
    (hv i).continuous.comp (continuous_id.prodMk continuous_const)
  have hval (t : ℝ) (ht : 0 ≤ t) (x : ℝ³) : Tendsto (fun i => v i x t) l (𝓝 (w x t)) :=
    jet_limit u bv (x,t) ⟨mem_univ _, ht⟩
  have hen (t : ℝ) (ht : 0 ≤ t) :
      MemLp (fun x => ‖w x t‖) 2 ∧ (∫ x, ‖w x t‖^2) < M.toReal+1 := by
    have hc : Continuous (fun x => w x t) :=
      hw.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        (fun _ => ⟨mem_univ _, ht⟩)
    exact energy_limit (hvx t) hc (slice_equicontinuous hv bv ht) (hval t ht) hM
      ((hav t ht).mono fun i hi => (hp i).2.2.2.2.1 t hi)
  refine ⟨w, q,
    { navier_stokes := ?_
      div_free := ?_
      initial_condition := ?_
      velocity_smooth := hw
      pressure_smooth := hq'
      integrable := fun t ht => (hen t ht).1
      globally_bounded_energy := ⟨M.toReal+1, fun t ht => (hen t ht).2⟩ }⟩
  · intro x t ht
    obtain ⟨hDx, hDt, hΔ⟩ := slice_limits u hv bv x t ht
    have hg : Tendsto (fun i => gradient (p i · t) x) l (𝓝 (gradient (q · t) x)) :=
      ((toDual ℝ ℝ³).symm.continuous.tendsto _).comp (slice_limits u hq bp x t ht).1
    have hA := transport_limit hscale (hvx t) (slice_equicontinuous hv bv ht) x (w x t) (hval t ht x)
    have lhs := hDt.add (apply_limit hDx hA)
    have rhs := (tendsto_const_nhds (x := ν) |>.smul hΔ).sub hg
    simp only [Pi.zero_apply, add_zero]
    exact tendsto_nhds_unique_of_eventuallyEq lhs rhs
      ((hav t ht).mono fun i hi => (hp i).2.2.2.2.2.2 x t hi)
  · intro x t ht
    exact trace_limit (v := fun i y => v i y t) (w := fun y => w y t)
      (slice_limits u hv bv x t ht).1
      ((hav t ht).mono fun i hi => (hp i).2.2.2.2.2.1 x t hi)
  · intro x
    exact tendsto_nhds_unique (hval 0 le_rfl x)
      (tendsto_const_nhds.congr (fun i => ((hp i).2.2.1 x).symm))

/-- Breakdown forces escape at some finite order on a bounded cylinder,
uniformly over all sufficiently fine regularizations with the given energy cap. -/
lemma escape_of_breakdown {ν : ℝ} {u₀ : ℝ³ → ℝ³}
    (hn : ¬ ∃ w q, NavierStokesExistenceAndSmoothnessRn ν u₀ 0 w q)
    {M : ℝ≥0∞} (hM : M < ⊤) (C : ℕ → ℝ) :
    ∃ r : ℕ, ∀ N : ℕ, r ≤ N → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
        (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
         (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
         (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ M) ∧
         (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
         (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
           derivWithin (v x ·) (Ici 0) t +
             fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ)+1)), v y t) =
               ν • Δ (v · t) x - gradient (p · t) x)) →
        ∃ k ≤ r, ∃ m ≤ k, ∃ z : ℝ³ × ℝ, 0 ≤ z.2 ∧ ‖z‖ ≤ (k : ℝ) ∧
          (C k < ‖iteratedFDeriv ℝ m (↿v) z‖ ∨ C k < ‖iteratedFDeriv ℝ m (↿p) z‖) := by
  by_contra! h
  exact hn (regularized_compactness hM C h)

theorem main : H1 → H2 → type_of% @NavierStokes.navier_stokes_existence_and_smoothness_R3 := by
  intro h₁ h₂ ν hν u₀ hu₀
  obtain ⟨M, hM, h⟩ := h₁ ν hν u₀ hu₀
  obtain ⟨C, hC⟩ := h₂ ν hν u₀ hu₀ M hM
  apply regularized_compactness hM C
  intro r
  obtain ⟨N, hN, hbound⟩ := hC r
  obtain ⟨v, p, hp⟩ := h N
  exact ⟨N, hN, v, p, hp, hbound v p hp⟩

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2

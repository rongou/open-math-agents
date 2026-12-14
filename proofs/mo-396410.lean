import OMAStatements.S_mo_396410

open scoped RealInnerProductSpace
open scoped Manifold ContDiff
namespace SobolevVolumeMilestone

theorem conformalDual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : ℝ) (hh : 0 < h) (w : E) :
    sSup {a : ℝ | ∃ v : E, h^4 * ‖v‖^2 ≤ 1 ∧ a = (inner ℝ w v)^2} =
      ‖w‖^2 / h^4 := by
  apply IsGreatest.csSup_eq
  constructor
  · by_cases hw : w = 0
    · subst w
      exact ⟨0, by simp, by simp⟩
    · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      refine ⟨(h^2 * ‖w‖)⁻¹ • w, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        apply le_of_eq
        field_simp
        <;> ring
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
        <;> ring
  · rintro _ ⟨v, hv, rfl⟩
    have hs := abs_real_inner_le_norm w v
    have hsq : (inner ℝ w v)^2 ≤ (‖w‖ * ‖v‖)^2 := by
      rw [← sq_abs ((inner ℝ w v))]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    apply (le_div_iff₀ (by positivity : 0<h^4)).mpr
    calc
      (inner ℝ w v)^2 * h^4 ≤ (‖w‖ * ‖v‖)^2 * h^4 := by gcongr
      _ = ‖w‖^2 * (h^4 * ‖v‖^2) := by ring
      _ ≤ ‖w‖^2 * 1 := by gcongr
      _ = _ := mul_one _

theorem gradientInChart {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞
      (EuclideanSpace ℝ (Fin n)) (TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) : M → Type))
    (f : M → ℝ) (x : M) (h : ℝ) (hh : 0 < h)
    (w : EuclideanSpace ℝ (Fin n))
    (e : TangentSpace (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) x ≃ EuclideanSpace ℝ (Fin n))
    (hg : ∀ v, g.inner x v v = h^4 * ‖e v‖^2)
    (hf : ∀ v, mfderiv (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
      (modelWithCornersSelf ℝ ℝ) f x v = (inner ℝ w (e v))) :
    OMA.S_mo_396410.gradientNormSquared g f x = ‖w‖^2 / h^4 := by
  rw [← conformalDual h hh w]
  unfold OMA.S_mo_396410.gradientNormSquared
  congr 1
  ext a
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨e v, (hg v) ▸ hv, by rw [hf]⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨e.symm v, by simpa only [hg, e.apply_symm_apply] using hv,
      by simp only [hf, e.apply_symm_apply]⟩

theorem chartDensity (h : ℝ) :
    Real.sqrt (Matrix.diagonal (fun _ : Fin 3 => h^4)).det = h^6 := by
  rw [Matrix.det_diagonal]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show (h^4)^3 = (h^6)^2 by ring, Real.sqrt_sq (by positivity)]

theorem energyDensity (h t : ℝ) (hh : 0<h) :
    (t^2 / h^4)*h^6 = h^2*t^2 := by
  field_simp

theorem eikonalLowTerms (s A G : ℝ) :
    let p₄ := (4/3:ℝ)*s*A
    let p₆ := (6/5:ℝ)*s*A^2-(4/45:ℝ)*s^2*G
    let grad₄sq := (4/3:ℝ)^2*(4*s*A^2+8*s*A^2+s^2*G)
    16*p₄=4*(p₄+4*A*s) ∧
    grad₄sq+24*p₆=4*(p₆+4*A*p₄+6*A^2*s) := by
  dsimp
  constructor <;> ring

theorem radialCoefficients (c : ℝ) :
    let A := (3*c^2-1)/2
    let G := 1+3*c^2
    let a := 4*A/3
    let b := 6*A^2/5-4*G/45
    let l := -a/2
    let m := 7*a^2/8-b/2
    (2*l+a = 0 ∧ 2*m+l^2+4*a*l+b=0) ∧
    3*l+18*A/5 = 4*(3*c^2-1)/5 ∧
    3*m+3*l^2+18*A*l+45*A^2/7 = -2*(162*c^4-129*c^2+11)/105 := by
  dsimp
  constructor
  · constructor <;> ring
  · constructor <;> ring

theorem negativeQuarticMoment :
    -2*(162*(1/5:ℝ)-129*(1/3:ℝ)+11)/105 = -(4/525:ℝ) := by norm_num

theorem leastRatioConstant {ι : Type*} (mass energy : ι → ℝ)
    (hen : ∀ i, 0 ≤ energy i)
    (hbound : ∃ C : ℝ, ∀ i, mass i ≤ C * energy i)
    (htest : ∃ i, 0 < mass i) :
    ∃ C : ℝ, 0 < C ∧ IsLeast {c : ℝ | ∀ i, mass i ≤ c * energy i} C := by
  classical
  let S : Set ℝ := {c : ℝ | ∀ i, mass i ≤ c * energy i}
  obtain ⟨b,hb⟩ := hbound
  obtain ⟨j,hj⟩ := htest
  have hjE : 0 < energy j := by
    by_contra! hn
    have hz := le_antisymm hn (hen j)
    have h := hb j
    rw [hz, mul_zero] at h
    linarith
  have hne : S.Nonempty := ⟨b,hb⟩
  have hratio (i) (hi : 0 < energy i) : mass i / energy i ≤ sInf S := by
    apply le_csInf hne
    intro c hc
    exact (div_le_iff₀ hi).mpr (hc i)
  have hlower : BddBelow S := ⟨mass j / energy j, fun c hc =>
    (div_le_iff₀ hjE).mpr (hc j)⟩
  refine ⟨sInf S, lt_of_lt_of_le (div_pos hj hjE) (hratio j hjE), ?_⟩
  constructor
  · intro i
    rcases (hen i).eq_or_lt with hz | hp
    · simpa [← hz] using hb i
    · exact (div_le_iff₀ hp).mp (hratio i hp)
  · intro c hc
    exact csInf_le hlower hc

open MeasureTheory

theorem euclideanLeast_of_bound_and_test
    (hb : ∃ c, OMA.S_mo_396410.EuclideanSobolevInequality 3 c)
    (ht : ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      0 < Real.rpow (∫ x, Real.rpow |f x| (2 * (3:ℝ) / (3-2))) ((3-2)/3)) :
    ∃ c : ℝ, 0 < c ∧ IsLeast {d | OMA.S_mo_396410.EuclideanSobolevInequality 3 d} c := by
  let T := {f : EuclideanSpace ℝ (Fin 3) → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  let A := fun f : T => Real.rpow (∫ x, Real.rpow |f.val x| (2 * (3:ℝ) / (3-2))) ((3-2)/3)
  let B := fun f : T => ∫ x, ‖fderiv ℝ f.val x‖ ^ 2
  have equiv (c : ℝ) : OMA.S_mo_396410.EuclideanSobolevInequality 3 c ↔
      ∀ f : T, A f ≤ c * B f := by
    constructor
    · intro h f
      exact h f.val f.property
    · intro h f hf
      exact h ⟨f,hf⟩
  obtain ⟨b,hb⟩ := hb
  obtain ⟨g,hg,hcomp,hpos⟩ := ht
  obtain ⟨c,hc,hleast⟩ := leastRatioConstant A B
    (fun f => integral_nonneg (fun x => sq_nonneg _))
    ⟨b,(equiv b).mp hb⟩ ⟨⟨g,hg,hcomp⟩,hpos⟩
  exact ⟨c,hc,(equiv c).mpr hleast.1,fun d hd => hleast.2 ((equiv d).mp hd)⟩

end SobolevVolumeMilestone

theorem SobolevVolumeMilestone.fixedRadiusDeficit (ratio : ℝ)
    (h : ratio ≤ 1 - (4/525 : ℝ)*(10⁻¹ : ℝ)^48 +
      9*(10:ℝ)^18*(10⁻¹ : ℝ)^72) : ratio < 1 := by
  apply lt_of_le_of_lt h
  norm_num

namespace SobolevVolumeBarrier

private abbrev Term := ℝ × ℕ × ℕ

private def eval (s a : ℝ) (q : Term) := q.1 * s^q.2.1 * a^q.2.2

private theorem evalBound (s a : ℝ) (hs : |s| ≤ 1) (ha : |a| ≤ 1)
    (ts : List Term) : |(ts.map (eval s a)).sum| ≤ (ts.map (fun q => |q.1|)).sum := by
  have hb (q : Term) : |eval s a q| ≤ |q.1| := by
    unfold eval
    simp only [abs_mul, abs_pow]
    calc
      _ ≤ |q.1| * 1^q.2.1 * 1^q.2.2 := by gcongr
      _ = _ := by simp
  induction ts with
  | nil => simp
  | cons q ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (hb q) ih)

private noncomputable def residual : List Term :=
  [(-24/5, 11, 2), (32/45, 11, 1), (32/45, 11, 0), (-16/3, 10, 1),
    (-96/5, 9, 3), (128/45, 9, 2), (128/45, 9, 1), (-4, 9, 0),
    (-608/15, 8, 2), (128/45, 8, 1), (128/45, 8, 0), (-144/5, 7, 4),
    (64/15, 7, 3), (64/15, 7, 2), (-112/3, 7, 1), (-448/5, 6, 3),
    (128/15, 6, 2), (128/15, 6, 1), (-16, 6, 0), (-96/5, 5, 5),
    (128/45, 5, 4), (128/45, 5, 3), (-584/5, 5, 2), (64/15, 5, 1),
    (64/15, 5, 0), (-1184/15, 4, 4), (128/15, 4, 3), (128/15, 4, 2),
    (-80, 4, 1), (-24/5, 3, 6), (32/45, 3, 5), (32/45, 3, 4),
    (-688/5, 3, 3), (128/15, 3, 2), (128/15, 3, 1), (-24, 3, 0),
    (-368/15, 2, 5), (128/45, 2, 4), (128/45, 2, 3), (-656/5, 2, 2),
    (128/45, 2, 1), (128/45, 2, 0), (-76/3, 1, 4), (96/25, 1, 3),
    (-544/2025, 1, 2), (-27824/405, 1, 1), (2432/2025, 1, 0), (-16, 0, 3),
    (832/135, 0, 2), (448/135, 0, 1), (-2288/135, 0, 0)]

theorem invariantDefect (s a : ℝ) (hs : |s| ≤ 1) (ha : |a| ≤ 1) :
    let A := s*a
    let P := s+4*s*A/3+6*s*A^2/5-8*s^2*(s+A)/45
    let Ps := 1+4*A/3+6*A^2/5-8*(3*s^2+2*s*A)/45
    let PA := 4*s/3+12*s*A/5-8*s^2/45
    |4*s*Ps^2+8*A*Ps*PA+(2*s+2*A)*PA^2-4*(1+A+s^3)^4*P| ≤ 1105*s^4 := by
  dsimp only
  have h := evalBound s a hs ha residual
  have hn : (residual.map (fun q => |q.1|)).sum ≤ 1105 := by
    norm_num [residual, List.sum_cons]
  have he : 4*s*(1+4*(s*a)/3+6*(s*a)^2/5-8*(3*s^2+2*s*(s*a))/45)^2+
      8*(s*a)*(1+4*(s*a)/3+6*(s*a)^2/5-8*(3*s^2+2*s*(s*a))/45)*
        (4*s/3+12*s*(s*a)/5-8*s^2/45)+
      (2*s+2*(s*a))*(4*s/3+12*s*(s*a)/5-8*s^2/45)^2-
        4*(1+(s*a)+s^3)^4*(s+4*s*(s*a)/3+6*s*(s*a)^2/5-8*s^2*(s+(s*a))/45)
      = (residual.map (eval s a)).sum * s^4 := by
    simp only [residual, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval]
    ring
  rw [he, abs_mul, abs_of_nonneg (show 0 ≤ s^4 by positivity)]
  exact mul_le_mul_of_nonneg_right (h.trans hn) (by positivity)

end SobolevVolumeBarrier

open MeasureTheory
namespace SobolevVolumeAngular

theorem solveMoments (M second A B : ℝ)
    (hs : 3*second = M) (hrot : 8*A = 4*A+12*B)
    (hnorm : M = 3*A+6*B) : second = M/3 ∧ A = M/5 ∧ B = M/15 := by
  constructor
  · linarith
  constructor <;> linarith

theorem averagedCoefficients {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : Ω → ℝ)
    (h₂ : Integrable (fun x => c x ^ 2) μ)
    (h₄ : Integrable (fun x => c x ^ 4) μ)
    (m₂ : (∫ x, c x ^ 2 ∂μ) = μ.real Set.univ / 3)
    (m₄ : (∫ x, c x ^ 4 ∂μ) = μ.real Set.univ / 5) :
    (∫ x, 4*(3*c x ^ 2-1)/5 ∂μ) = 0 ∧
    (∫ x, -2*(162*c x ^ 4-129*c x ^ 2+11)/105 ∂μ) =
      -(4/525:ℝ)*μ.real Set.univ := by
  have hA := h₄.const_mul 162
  have hB := h₂.const_mul 129
  have hC := h₂.const_mul 3
  have hAB : Integrable (fun x => 162*c x^4 - 129*c x^2) μ := hA.sub hB
  constructor
  · simp only [integral_div, integral_const_mul, integral_sub hC (integrable_const _),
      integral_const, smul_eq_mul, m₂]
    ring
  · simp only [integral_div, integral_const_mul, integral_add hAB (integrable_const (11 : ℝ)),
      integral_sub hA hB, integral_const, smul_eq_mul, m₂, m₄]
    ring
end SobolevVolumeAngular

open MeasureTheory
open scoped ContDiff ENNReal NNReal
namespace SobolevVolumeEuclidean
abbrev E := EuclideanSpace ℝ (Fin 3)
theorem finiteBound : ∃ c, OMA.S_mo_396410.EuclideanSobolevInequality 3 c := by
  let K := eLpNormLESNormFDerivOfEqInnerConst (volume : Measure E) 2
  refine ⟨(K : ℝ)^2, ?_⟩
  intro f hf
  rcases hf with ⟨hf,hc⟩
  have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hg := h1.continuous_fderiv (by norm_num)
  have hm : MemLp (fderiv ℝ f) (2 : ℝ≥0) volume :=
    hg.memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have h : eLpNorm f (6 : ℝ≥0) volume ≤ (K : ℝ≥0∞) * eLpNorm (fderiv ℝ f) (2 : ℝ≥0) volume :=
    eLpNorm_le_eLpNorm_fderiv_of_eq_inner (p := 2) (p' := 6) volume h1 hc (by norm_num) (by simp [E])
      (by norm_num [E])
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.eLpNorm_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm hf.continuous.aestronglyMeasurable,
    toReal_eLpNorm hg.aestronglyMeasurable,
    lpNorm_nnreal_eq_integral_norm_rpow (by norm_num) hf.continuous.aestronglyMeasurable,
    lpNorm_nnreal_eq_integral_norm_rpow (by norm_num) hg.aestronglyMeasurable] at hh
  norm_num [Real.norm_eq_abs] at hh ⊢
  have hn : 0 ≤ ∫ x, |f x| ^ 6 := integral_nonneg fun _ => by positivity
  have hp : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have sq := pow_le_pow_left₀ (Real.rpow_nonneg hn _) hh 2
  rw [mul_pow] at sq
  simp only [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn, ← Real.rpow_mul hp] at sq
  norm_num at sq
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hp] at sq
  exact sq

theorem exactLeast : ∃ c : ℝ, 0 < c ∧ IsLeast {d | OMA.S_mo_396410.EuclideanSobolevInequality 3 d} c := by
  apply SobolevVolumeMilestone.euclideanLeast_of_bound_and_test finiteBound
  let b : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, Real.rpow_pos_of_pos ?_ _⟩
  norm_num
  have hcont : Continuous (fun x : E => |b x| ^ 6) := b.continuous.abs.pow 6
  have hc : HasCompactSupport (fun x : E => |b x| ^ 6) :=
    b.hasCompactSupport.comp_left (g := fun t : ℝ => |t|^6) (by norm_num)
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0) hcont (hcont.integrable_of_hasCompactSupport hc)
  · intro x
    positivity
  · have hz := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [hz]
end SobolevVolumeEuclidean

noncomputable section

open Set Metric MeasureTheory
open scoped Pointwise ENNReal

namespace SphereMomentDraft

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := ↥(sphere (0 : E) 1)
abbrev σ : Measure S := (volume : Measure E).toSphere

def sphereAction (T : E ≃ₗᵢ[ℝ] E) : S ≃ₜ S :=
  T.toHomeomorph.subtype fun x => by
    change x ∈ sphere (0 : E) 1 ↔ T x ∈ sphere (0 : E) 1
    simp only [mem_sphere_zero_iff_norm, T.norm_map]

private def cone (s : Set S) : Set E :=
  Ioo (0 : ℝ) 1 • (Subtype.val '' s)

private lemma cone_preimage (T : E ≃ₗᵢ[ℝ] E) (s : Set S) :
    cone (sphereAction T ⁻¹' s) = T ⁻¹' cone s := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨r, hr, T (w : E), ⟨sphereAction T w, hw, rfl⟩, (T.map_smul r (w : E)).symm⟩
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, heq⟩
    let v := (sphereAction T).symm w
    have hv : sphereAction T v = w := (sphereAction T).apply_symm_apply w
    have hval : T (v : E) = (w : E) := congrArg Subtype.val hv
    have hmem : v ∈ sphereAction T ⁻¹' s := by
      change sphereAction T v ∈ s
      rwa [hv]
    refine ⟨r, hr, (v : E), ⟨v, hmem, rfl⟩, T.injective ?_⟩
    rw [T.map_smul, hval]
    exact heq

theorem sphereAction_preserving (T : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereAction T) σ σ := by
  refine ⟨(sphereAction T).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (sphereAction T).measurable hs]
  rw [Measure.toSphere_apply' _ ((sphereAction T).measurable hs),
      Measure.toSphere_apply' _ hs]
  change _ * volume (cone (sphereAction T ⁻¹' s)) = _ * volume (cone s)
  rw [cone_preimage]
  exact congrArg (fun t : ℝ≥0∞ => (Module.finrank ℝ E : ℝ≥0∞) * t)
    (T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding (cone s))

theorem integral_sphereAction (T : E ≃ₗᵢ[ℝ] E) (f : S → ℝ) :
    (∫ w, f (sphereAction T w) ∂σ) = ∫ w, f w ∂σ :=
  (sphereAction_preserving T).integral_comp (sphereAction T).measurableEmbedding f

private lemma integrable_cont {f : S → ℝ} (hf : Continuous f) : Integrable f σ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem mixed_of_diagonals {x y : S → ℝ} (hx : Continuous x) (hy : Continuous y)
    (A : ℝ) (hx4 : (∫ w, x w ^ 4 ∂σ) = A) (hy4 : (∫ w, y w ^ 4 ∂σ) = A)
    (hp : (∫ w, (x w + y w)^4 ∂σ) = 4*A)
    (hm : (∫ w, (x w - y w)^4 ∂σ) = 4*A) :
    (∫ w, x w ^ 2 * y w ^ 2 ∂σ) = A/3 := by
  have he : (fun w => (x w + y w)^4 + (x w - y w)^4) =
      (fun w => 2*x w^4 + 12*(x w^2*y w^2) + 2*y w^4) := by
    funext w
    ring
  have h := congrArg (fun f : S → ℝ => ∫ w, f w ∂σ) he
  try dsimp only at h
  simp (disch := exact integrable_cont (by fun_prop)) only [integral_add,
    integral_const_mul, hp, hm, hx4, hy4] at h
  linarith

theorem fourth_of_second_mixed {x y z : S → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (unit : ∀ w, x w^2 + y w^2 + z w^2 = 1)
    (M A : ℝ) (hx2 : (∫ w, x w^2 ∂σ) = M/3) (hx4 : (∫ w, x w^4 ∂σ) = A)
    (hxy : (∫ w, x w^2*y w^2 ∂σ) = A/3)
    (hxz : (∫ w, x w^2*z w^2 ∂σ) = A/3) :
    (∫ w, x w^4 ∂σ) = M/5 := by
  have he : (fun w => x w^4 + x w^2*y w^2 + x w^2*z w^2) =
      (fun w => x w^2) := by
    funext w
    calc
      _ = x w^2 * (x w^2 + y w^2 + z w^2) := by ring
      _ = _ := by rw [unit, mul_one]
  have h := congrArg (fun f : S → ℝ => ∫ w, f w ∂σ) he
  try dsimp only at h
  simp (disch := exact integrable_cont (by fun_prop)) only [integral_add,
    hx2, hx4, hxy, hxz] at h
  rw [hx4]
  linarith

end SphereMomentDraft

open Manifold Bundle MeasureTheory Set
open scoped Bundle Manifold ContDiff ENNReal NNReal

open Set MeasureTheory Manifold
open scoped ENNReal NNReal Manifold ContDiff
namespace SobolevVolumePath

theorem endpoint {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [∀ x : M, ENorm (TangentSpace I x)]
    (γ : ℝ → M) (F : ℝ → G) (a b : ℝ) (hab : a ≤ b)
    (K : ℝ≥0) (hF : ContDiffOn ℝ 1 F (Icc a b))
    (h : ∀ t ∈ Icc a b, ‖derivWithin F (Icc a b) t‖ₑ ≤ (K : ℝ≥0∞) *
      ‖mfderivWithin (modelWithCornersSelf ℝ ℝ) I γ (Icc a b) t 1‖ₑ) :
    ‖F b - F a‖ₑ ≤ (K : ℝ≥0∞) * pathELength I γ a b := by
  apply (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hF hab).trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  exact h t ht

end SobolevVolumePath

namespace SphereMomentDraft
open Set Metric MeasureTheory
noncomputable section

def moment (k : ℕ) (v : E) : ℝ := ∫ w : S, (inner ℝ v (w : E))^k ∂σ

theorem moment_eq_of_norm_eq (k : ℕ) {v z : E} (hz : ‖v‖ = ‖z‖) :
    moment k v = moment k z := by
  let T := Submodule.reflection (ℝ ∙ (v - z))ᗮ
  have hT : T v = z := Submodule.reflection_sub hz
  calc
    moment k v = ∫ w : S, (inner ℝ z (sphereAction T w : E)) ^ k ∂σ := by
      apply integral_congr_ae
      filter_upwards with w
      change (inner ℝ v (w : E))^k = (inner ℝ z (T (w : E)))^k
      rw [← hT, T.inner_map_map]
    _ = moment k z := integral_sphereAction T (fun w => (inner ℝ z (w : E))^k)

theorem moment_radial (k : ℕ) (v : E) :
    moment k v = ‖v‖^k * moment k (EuclideanSpace.single 0 1) := by
  let e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hn : ‖v‖ = ‖(‖v‖ : ℝ) • e‖ := by simp [norm_smul, he]
  rw [moment_eq_of_norm_eq k hn]
  unfold moment
  simp_rw [real_inner_smul_left, mul_pow, integral_const_mul]
  rfl

end
end SphereMomentDraft

namespace SphereMomentDraft
open Set Metric MeasureTheory
noncomputable section
private def basisVec (i : Fin 3) : E := EuclideanSpace.single i 1
def coord (i : Fin 3) (w : S) := inner ℝ (basisVec i) (w : E)
private theorem contCoord (i : Fin 3) : Continuous (coord i) :=
  continuous_const.inner continuous_subtype_val
private theorem unitCoords (w : S) : coord 0 w ^ 2 + coord 1 w ^ 2 + coord 2 w ^ 2 = 1 := by
  have hw : ‖(w : E)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
  have hs := EuclideanSpace.real_norm_sq_eq (w : E)
  rw [hw, one_pow, Fin.sum_univ_three] at hs
  simpa [coord, basisVec, EuclideanSpace.inner_single_left] using hs.symm

private theorem pure (k : ℕ) (i : Fin 3) :
    (∫ w, coord i w ^ k ∂σ) = moment k (basisVec 0) := by
  exact moment_eq_of_norm_eq k (v := basisVec i) (z := basisVec 0) (by simp [basisVec])

private theorem mix (i j : Fin 3) (hij : i ≠ j) :
    (∫ w, coord i w^2 * coord j w^2 ∂σ) = moment 4 (basisVec 0)/3 := by
  let v := basisVec i
  let z := basisVec j
  have ho : inner ℝ v z = 0 := by simp [v,z,basisVec,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,hij]
  have hp : ‖v+z‖ ^ 2 = 2 := by rw [norm_add_sq_real, ho]; norm_num [v,z,basisVec]
  have hm : ‖v-z‖ ^ 2 = 2 := by rw [norm_sub_sq_real, ho]; norm_num [v,z,basisVec]
  apply mixed_of_diagonals (contCoord i) (contCoord j) _ (pure 4 i) (pure 4 j)
  · have h := moment_radial 4 (v+z)
    rw [show (4:ℕ)=2*2 by decide, pow_mul, hp] at h
    norm_num [moment,coord,v,z,inner_add_left,basisVec] at h ⊢
    exact h
  · have h := moment_radial 4 (v-z)
    rw [show (4:ℕ)=2*2 by decide, pow_mul, hm] at h
    norm_num [moment,coord,v,z,inner_sub_left,basisVec] at h ⊢
    exact h

theorem projectionMoments :
    (∫ w, coord 0 w ^ 2 ∂σ) = σ.real univ / 3 ∧
    (∫ w, coord 0 w ^ 4 ∂σ) = σ.real univ / 5 := by
  have unit : (fun w : S => coord 0 w^2+coord 1 w^2+coord 2 w^2) = fun _ => 1 :=
    funext unitCoords
  have he := congrArg (fun f : S → ℝ => ∫ w, f w ∂σ) unit
  change (∫ w, coord 0 w^2+coord 1 w^2+coord 2 w^2 ∂σ) = ∫ _ : S, (1:ℝ) ∂σ at he
  have hi (i) : Integrable (fun w => coord i w ^ 2) σ := integrable_cont ((contCoord i).pow 2)
  have hi01 : Integrable (fun w => coord 0 w^2+coord 1 w^2) σ := (hi 0).add (hi 1)
  rw [integral_add hi01 (hi 2), integral_add (hi 0) (hi 1), pure, pure, pure] at he
  simp only [integral_const, smul_eq_mul, mul_one] at he
  have hs : (∫ w, coord 0 w^2 ∂σ) = σ.real univ / 3 := by rw [pure]; linarith
  exact ⟨hs, fourth_of_second_mixed (contCoord 0) (contCoord 1) (contCoord 2) unitCoords
    (σ.real univ) _ hs (pure 4 0) (mix 0 1 (by decide)) (mix 0 2 (by decide))⟩
end
end SphereMomentDraft

open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace SobolevVolumeTransfer
abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def weighted (u : E → ℝ) : Measure E :=
  volume.withDensity (fun x => ENNReal.ofReal (u x ^ 6))

theorem integral_weighted (u : E → ℝ) (hu : Continuous u) (F : E → ℝ) :
    (∫ x, F x ∂weighted u) = ∫ x, u x ^ 6 * F x := by
  have hw : weighted u = volume.withDensity
      (fun x => ((Real.toNNReal (u x ^ 6) : NNReal) : ℝ≥0∞)) := rfl
  rw [hw, integral_withDensity_eq_integral_smul (f := fun x => Real.toNNReal (u x ^ 6))
    ((hu.pow 6).measurable.real_toNNReal)]
  apply integral_congr_ae
  filter_upwards with x
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by positivity)]

theorem transfer (u : E → ℝ) (hu : ContDiff ℝ ∞ u) (hpos : ∀ x, 0 < u x)
    (C : ℝ) (hC : 0 ≤ C) (hE : OMA.S_mo_396410.EuclideanSobolevInequality 3 C)
    (grad : (E → ℝ) → E → ℝ)
    (hgrad : ∀ f x, grad f x = ‖fderiv ℝ f x‖^2 / (u x)^4)
    (henergy : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, ‖fderiv ℝ (u*f) x‖^2) ≤ ∫ x, u x^2 * ‖fderiv ℝ f x‖^2) :
    OMA.S_mo_396410.SobolevInequality 3 C (weighted u)
      (fun f => ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞ f ∧ HasCompactSupport f)
      grad := by
  intro f hf
  obtain ⟨hf,hc⟩ := hf
  have hs := contMDiff_iff_contDiff.mp hf
  have he := hE (u*f) ⟨hu.mul hs, hc.mul_left⟩
  rw [integral_weighted u hu.continuous, integral_weighted u hu.continuous]
  have hexp : (2 * ((3:ℕ):ℝ) / (((3:ℕ):ℝ) - 2)) = ((6:ℕ):ℝ) := by norm_num
  have hm : (∫ x, u x ^ 6 * Real.rpow |f x| (2 * ((3:ℕ):ℝ) / (((3:ℕ):ℝ) - 2))) =
      ∫ x, Real.rpow |(u*f) x| (2 * ((3:ℕ):ℝ) / (((3:ℕ):ℝ) - 2)) := by
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.rpow_eq_pow, Real.rpow_eq_pow, hexp, Real.rpow_natCast, Real.rpow_natCast,
      Pi.mul_apply, abs_mul,
      abs_of_pos (hpos x), mul_pow]
  have hd : (∫ x, u x^6 * grad f x) = ∫ x, u x^2 * ‖fderiv ℝ f x‖^2 := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hgrad, mul_comm]
    exact SobolevVolumeMilestone.energyDensity _ _ (hpos x)
  rw [hm, hd]
  exact he.trans (mul_le_mul_of_nonneg_left (henergy f hs hc) hC)

end SobolevVolumeTransfer

open Bundle Bornology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace SobolevVolumeBundle

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev I := modelWithCornersSelf ℝ E

def factor (x : E) : ℝ :=
  1 + (3 * (x 0)^2 - ‖x‖^2) / 2 + (‖x‖^2)^3

lemma factor_lower (x : E) : 1 / 2 ≤ factor x := by
  let s := ‖x‖ ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  have h := mul_nonneg (show 0 ≤ s + 1 by linarith) (sq_nonneg (s - 1/2))
  change 1 / 2 ≤ 1 + (3 * (x 0)^2 - s) / 2 + s^3
  nlinarith [sq_nonneg (x 0)]

lemma smoothFactor : ContDiff ℝ ∞ factor := by
  have hs : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hc : ContDiff ℝ ∞ (fun x : E => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  exact (contDiff_const.add (((contDiff_const.mul (hc.pow 2)).sub hs).div_const 2)).add (hs.pow 3)

end SobolevVolumeBundle

noncomputable section
open MeasureTheory
open scoped ContDiff

namespace SobolevVolumeEnergy

abbrev E := EuclideanSpace ℝ (Fin 3)

def uu (x : E) : ℝ := 1 + (3 * (x 0)^2 - ‖x‖^2) / 2 + (‖x‖^2)^3

abbrev ev (i : Fin 3) : E := EuclideanSpace.single i (1 : ℝ)

def du (i : Fin 3) (x : E) : ℝ :=
  3 * x 0 * (if i = 0 then 1 else 0) - x i + 6 * (‖x‖^2)^2 * x i

lemma inner_ev (x : E) (i : Fin 3) : inner ℝ x (ev i) = x i := by
  simp [ev, EuclideanSpace.inner_single_right]

lemma proj_ev (j i : Fin 3) : (ev i) j = if j = i then 1 else 0 := by
  simp [ev, EuclideanSpace.single_apply]

lemma fderiv_uu_ev (x : E) (i : Fin 3) : fderiv ℝ uu x (ev i) = du i x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := x)
  have h := ((hasFDerivAt_const (1 : ℝ) x).add
    (((hp.pow 2).const_mul (3/2 : ℝ)).sub (hn.const_mul (1/2 : ℝ)))).add (hn.pow 3)
  have h' : HasFDerivAt uu _ x := h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp [uu]; ring)
  rw [h'.fderiv]
  fin_cases i <;> simp [ev, du, inner_ev] <;> try ring

lemma fderiv_du_ev (i : Fin 3) (x : E) :
    fderiv ℝ (du i) x (ev i) =
      3 * (if i = 0 then 1 else 0) - 1 + 6 * (‖x‖^2)^2 + 24 * ‖x‖^2 * (x i)^2 := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := x)
  have hpi := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt (x := x)
  have h := ((hp0.const_mul (3 * (if i = 0 then (1:ℝ) else 0))).sub hpi).add
    (((hn.pow 2).const_mul 6).mul hpi)
  have h' : HasFDerivAt (du i) _ x := h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp [du])
  have hd : DifferentiableAt ℝ (du i) x := h'.differentiableAt
  rw [h'.fderiv]
  fin_cases i <;> simp [ev, inner_ev] <;> try ring

lemma differentiable_du (i : Fin 3) : Differentiable ℝ (du i) := by
  intro x
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := x)
  have hpi := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt (x := x)
  have h := ((hp0.const_mul (3 * (if i = 0 then (1:ℝ) else 0))).sub hpi).add
    (((hn.pow 2).const_mul 6).mul hpi)
  exact (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by simp [du])).differentiableAt

lemma sum_sq_coord (x : E) : ∑ i : Fin 3, (x i)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma laplacian_du (x : E) : ∑ i : Fin 3, fderiv ℝ (du i) x (ev i) = 42 * (‖x‖^2)^2 := by
  simp only [fderiv_du_ev]
  have hs := sum_sq_coord x
  rw [Fin.sum_univ_three] at hs ⊢
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    Fin.reduceEq]
  nlinarith [hs]

lemma norm_sq_functional (L : E →L[ℝ] ℝ) : ‖L‖^2 = ∑ i : Fin 3, (L (ev i))^2 := by
  let w := (InnerProductSpace.toDual ℝ E).symm L
  have hw : ‖w‖ = ‖L‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map L
  rw [← hw, ← sum_sq_coord]
  congr 1
  funext i
  have : L (ev i) = w i := by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := ev i) (y := L), inner_ev]
  rw [this]

lemma contDiff_uu : ContDiff ℝ ∞ uu := by
  have hs : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hc : ContDiff ℝ ∞ (fun x : E => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  exact (contDiff_const.add (((contDiff_const.mul (hc.pow 2)).sub hs).div_const 2)).add (hs.pow 3)

lemma continuous_du (i : Fin 3) : Continuous (du i) := by
  unfold du
  have hp0 : Continuous (fun x : E => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous
  have hpi : Continuous (fun x : E => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous
  fun_prop

lemma continuous_ddu (i : Fin 3) : Continuous (fun x => fderiv ℝ (du i) x (ev i)) := by
  simp only [fderiv_du_ev]
  have hpi : Continuous (fun x : E => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous
  fun_prop

theorem energy (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x, ‖fderiv ℝ (uu * f) x‖ ^ 2) ≤ ∫ x, uu x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
  have hu := contDiff_uu
  have hud : Differentiable ℝ uu := hu.differentiable (by simp)
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  set φ : E → ℝ := uu * f ^ 2 with hφdef
  have hφx (x : E) : φ x = uu x * f x ^ 2 := rfl
  have hφ : ContDiff ℝ ∞ φ := hu.mul (hf.pow 2)
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφc : HasCompactSupport φ := by
    apply hc.mono
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    rw [hφx, h0]
    ring
  
  have hduf (x : E) (i : Fin 3) :
      fderiv ℝ (uu * f) x (ev i) = du i x * f x + uu x * fderiv ℝ f x (ev i) := by
    rw [((hud x).hasFDerivAt.mul (hfd x).hasFDerivAt).fderiv]
    simp [fderiv_uu_ev]
    ring
  have hdφ (x : E) (i : Fin 3) :
      fderiv ℝ φ x (ev i) = du i x * f x ^ 2 + uu x * (2 * f x * fderiv ℝ f x (ev i)) := by
    have h := (hud x).hasFDerivAt.mul ((hfd x).hasFDerivAt.pow 2)
    have h' : HasFDerivAt φ _ x :=
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)
    rw [h'.fderiv]
    simp [fderiv_uu_ev]
    ring
  
  let R : Fin 3 → E → ℝ := fun i x => du i x * fderiv ℝ φ x (ev i)
  have hpt (x : E) : ‖fderiv ℝ (uu * f) x‖ ^ 2 =
      uu x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 + ∑ i, R i x := by
    rw [norm_sq_functional, norm_sq_functional, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [R, hduf, hdφ]
    ring
  
  have hcontφ' (i : Fin 3) : Continuous (fun x => fderiv ℝ φ x (ev i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcsφ' (i : Fin 3) : HasCompactSupport (fun x => fderiv ℝ φ x (ev i)) :=
    (hφc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L (ev i)) (by simp)
  have hRint (i : Fin 3) : Integrable (R i) :=
    ((continuous_du i).mul (hcontφ' i)).integrable_of_hasCompactSupport (hcsφ' i).mul_left
  have hQint : Integrable (fun x => uu x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) := by
    have hcf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have hcs : HasCompactSupport (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
      (hc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => ‖L‖ ^ 2) (by simp)
    exact ((hu.continuous.pow 2).mul (hcf.norm.pow 2)).integrable_of_hasCompactSupport
      hcs.mul_left
  
  have hibp (i : Fin 3) : (∫ x, R i x) = - ∫ x, fderiv ℝ (du i) x (ev i) * φ x := by
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact ((continuous_ddu i).mul hφ.continuous).integrable_of_hasCompactSupport
        hφc.mul_left
    · exact hRint i
    · exact ((continuous_du i).mul hφ.continuous).integrable_of_hasCompactSupport
        hφc.mul_left
    · intro x _
      exact differentiable_du i x
    · intro x _
      exact hφd x
  have hsum : (∑ i, ∫ x, R i x) = - ∫ x, 42 * (‖x‖^2)^2 * φ x := by
    simp only [hibp, Finset.sum_neg_distrib]
    congr 1
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards with x
      rw [← Finset.sum_mul, laplacian_du]
    · intro i _
      exact ((continuous_ddu i).mul hφ.continuous).integrable_of_hasCompactSupport
        hφc.mul_left
  have hnonneg : 0 ≤ ∫ x, 42 * (‖x‖^2)^2 * φ x := by
    apply integral_nonneg
    intro x
    show (0:ℝ) ≤ 42 * (‖x‖ ^ 2) ^ 2 * φ x
    have : 0 < uu x := by
      have hs : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      have h := mul_nonneg (show 0 ≤ ‖x‖^2 + 1 by linarith) (sq_nonneg (‖x‖^2 - 1/2))
      unfold uu
      nlinarith [sq_nonneg (x 0)]
    rw [hφx]
    positivity
  calc (∫ x, ‖fderiv ℝ (uu * f) x‖ ^ 2)
      = ∫ x, (uu x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 + ∑ i, R i x) := by
        apply integral_congr_ae
        filter_upwards with x
        exact hpt x
    _ = (∫ x, uu x ^ 2 * ‖fderiv ℝ f x‖ ^ 2) + ∑ i, ∫ x, R i x := by
        rw [integral_add hQint (integrable_finsetSum _ fun i _ => hRint i),
          integral_finsetSum _ fun i _ => hRint i]
    _ ≤ ∫ x, uu x ^ 2 * ‖fderiv ℝ f x‖ ^ 2 := by
        rw [hsum]
        linarith

end SobolevVolumeEnergy

noncomputable section
namespace SobolevVolumeCert

abbrev Term3 := ℝ × ℕ × ℕ × ℕ

def ev3 (c t e : ℝ) (q : Term3) : ℝ := q.1 * c ^ q.2.1 * t ^ q.2.2.1 * e ^ q.2.2.2

theorem ev3Bound (c t e : ℝ) (hc : |c| ≤ 1) (ht : |t| ≤ 1) (he : |e| ≤ 1)
    (ts : List Term3) : |(ts.map (ev3 c t e)).sum| ≤ (ts.map (fun q => |q.1|)).sum := by
  have hb (q : Term3) : |ev3 c t e q| ≤ |q.1| := by
    unfold ev3
    simp only [abs_mul, abs_pow]
    calc _ ≤ |q.1| * 1 ^ q.2.1 * 1 ^ q.2.2.1 * 1 ^ q.2.2.2 := by gcongr
      _ = _ := by simp
  induction ts with
  | nil => simp
  | cons q ts ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (hb q) ih)

def A0 (c : ℝ) : ℝ := (3 * c ^ 2 - 1) / 2
def aa (c : ℝ) : ℝ := 4 * A0 c / 3
def bb (c : ℝ) : ℝ := 6 * A0 c ^ 2 / 5 - 8 / 45 * (1 + A0 c)
def ll (c : ℝ) : ℝ := - aa c / 2
def mm (c : ℝ) : ℝ := 7 / 8 * aa c ^ 2 - bb c / 2
def h0 (c t : ℝ) : ℝ := 1 + ll c * t + mm c * t ^ 2
def QQ (c t h : ℝ) : ℝ := h ^ 2 + aa c * t * h ^ 4 + bb c * t ^ 2 * h ^ 6
def VV (c t h : ℝ) : ℝ :=
  h ^ 3 + 18 / 5 * A0 c * t * h ^ 5 + 45 / 7 * A0 c ^ 2 * t ^ 2 * h ^ 7 + 708 / 3 * t ^ 3 * h ^ 9
def L2 (c : ℝ) : ℝ := 4 / 5 * (3 * c ^ 2 - 1)
def L4 (c : ℝ) : ℝ := -2 / 105 * (162 * c ^ 4 - 129 * c ^ 2 + 11)

def W0 : List Term3 :=
  [((170676802323/640000000 : ℝ), 28, 11, 0),
    ((-1124761597393/960000000 : ℝ), 26, 11, 0),
    ((-11907683883/16000000 : ℝ), 26, 10, 0),
    ((2804856135221/1152000000 : ℝ), 24, 11, 0),
    ((49083725957/16000000 : ℝ), 24, 10, 0),
    ((25753827933/16000000 : ℝ), 24, 9, 0),
    ((-507690119839/160000000 : ℝ), 22, 11, 0),
    ((-47452878373/8000000 : ℝ), 22, 10, 0),
    ((-24607973049/4000000 : ℝ), 22, 9, 0),
    ((-362790441/160000 : ℝ), 22, 8, 0),
    ((16683228547363/5760000000 : ℝ), 20, 11, 0),
    ((513297633911/72000000 : ℝ), 20, 10, 0),
    ((262777067671/24000000 : ℝ), 20, 9, 0),
    ((3844180091/480000 : ℝ), 20, 8, 0),
    ((852035841/320000 : ℝ), 20, 7, 0),
    ((-1879743332159/960000000 : ℝ), 18, 11, 0),
    ((-6845555237/1152000 : ℝ), 18, 10, 0),
    ((-86491756729/7200000 : ℝ), 18, 9, 0),
    ((-3754504451/288000 : ℝ), 18, 8, 0),
    ((-55045891/6400 : ℝ), 18, 7, 0),
    ((-188076539/80000 : ℝ), 18, 6, 0),
    ((17461013651963/17280000000 : ℝ), 16, 11, 0),
    ((1566500987557/432000000 : ℝ), 16, 10, 0),
    ((781872463309/86400000 : ℝ), 16, 9, 0),
    ((3724823387/288000 : ℝ), 16, 8, 0),
    ((2430500347/192000 : ℝ), 16, 7, 0),
    ((331454743/48000 : ℝ), 16, 6, 0),
    ((7029131/4000 : ℝ), 16, 5, 0),
    ((-523774348037/1296000000 : ℝ), 14, 11, 0),
    ((-179898781277/108000000 : ℝ), 14, 10, 0),
    ((-266178174499/54000000 : ℝ), 14, 9, 0),
    ((-11263951241/1296000 : ℝ), 14, 8, 0),
    ((-17933097/1600 : ℝ), 14, 7, 0),
    ((-545412001/60000 : ℝ), 14, 6, 0),
    ((-6948487/1500 : ℝ), 14, 5, 0),
    ((-122296/125 : ℝ), 14, 4, 0),
    ((19564816924051/155520000000 : ℝ), 12, 11, 0),
    ((188819919613/324000000 : ℝ), 12, 10, 0),
    ((644529655483/324000000 : ℝ), 12, 9, 0),
    ((80716807703/19440000 : ℝ), 12, 8, 0),
    ((5713712887/864000 : ℝ), 12, 7, 0),
    ((1272207629/180000 : ℝ), 12, 6, 0),
    ((48261637/9000 : ℝ), 12, 5, 0),
    ((862504/375 : ℝ), 12, 4, 0),
    ((358297/800 : ℝ), 12, 3, 0),
    ((-261823876279/8640000000 : ℝ), 10, 11, 0),
    ((-67018620767/432000000 : ℝ), 10, 10, 0),
    ((-32330761667/54000000 : ℝ), 10, 9, 0),
    ((-3104931949/2160000 : ℝ), 10, 8, 0),
    ((-5864444011/2160000 : ℝ), 10, 7, 0),
    ((-3864710263/1080000 : ℝ), 10, 6, 0),
    ((-644731/180 : ℝ), 10, 5, 0),
    ((-861064/375 : ℝ), 10, 4, 0),
    ((-1107167/1200 : ℝ), 10, 3, 0),
    ((-2977/25 : ℝ), 10, 2, 0),
    ((863787416177/155520000000 : ℝ), 8, 11, 0),
    ((24098578837/777600000 : ℝ), 8, 10, 0),
    ((34520328103/259200000 : ℝ), 8, 9, 0),
    ((279983989/777600 : ℝ), 8, 8, 0),
    ((1219647491/1555200 : ℝ), 8, 7, 0),
    ((158356591/129600 : ℝ), 8, 6, 0),
    ((244626161/162000 : ℝ), 8, 5, 0),
    ((478088/375 : ℝ), 8, 4, 0),
    ((1846117/2400 : ℝ), 8, 3, 0),
    ((5507/25 : ℝ), 8, 2, 0),
    ((8141/400 : ℝ), 8, 1, 0),
    ((-9717830479/12960000000 : ℝ), 6, 11, 0),
    ((-8760780391/1944000000 : ℝ), 6, 10, 0),
    ((-4141916771/194400000 : ℝ), 6, 9, 0),
    ((-495994603/7776000 : ℝ), 6, 8, 0),
    ((-61022123/388800 : ℝ), 6, 7, 0),
    ((-1363362029/4860000 : ℝ), 6, 6, 0),
    ((-49855777/121500 : ℝ), 6, 5, 0),
    ((-1433272/3375 : ℝ), 6, 4, 0),
    ((-364829/1080 : ℝ), 6, 3, 0),
    ((-10918/75 : ℝ), 6, 2, 0),
    ((-10513/300 : ℝ), 6, 1, 0),
    ((87/10 : ℝ), 6, 0, 0),
    ((6559154693/93312000000 : ℝ), 4, 11, 0),
    ((2625895327/5832000000 : ℝ), 4, 10, 0),
    ((13521997013/5832000000 : ℝ), 4, 9, 0),
    ((176800289/23328000 : ℝ), 4, 8, 0),
    ((967175969/46656000 : ℝ), 4, 7, 0),
    ((605354561/14580000 : ℝ), 4, 6, 0),
    ((16945127/243000 : ℝ), 4, 5, 0),
    ((170504/2025 : ℝ), 4, 4, 0),
    ((5300263/64800 : ℝ), 4, 3, 0),
    ((30058/675 : ℝ), 4, 2, 0),
    ((1921/120 : ℝ), 4, 1, 0),
    ((-63/10 : ℝ), 4, 0, 0),
    ((-2852492713/699840000000 : ℝ), 2, 11, 0),
    ((-321305287/11664000000 : ℝ), 2, 10, 0),
    ((-446498353/2916000000 : ℝ), 2, 9, 0),
    ((-188777401/349920000 : ℝ), 2, 8, 0),
    ((-37735223/23328000 : ℝ), 2, 7, 0),
    ((-207329723/58320000 : ℝ), 2, 6, 0),
    ((-7311103/1093500 : ℝ), 2, 5, 0),
    ((-54776/6075 : ℝ), 2, 4, 0),
    ((-326789/32400 : ℝ), 2, 3, 0),
    ((-3967/675 : ℝ), 2, 2, 0),
    ((-6121/2700 : ℝ), 2, 1, 0),
    ((29/10 : ℝ), 2, 0, 0),
    ((458613811/4199040000000 : ℝ), 0, 11, 0),
    ((26977283/34992000000 : ℝ), 0, 10, 0),
    ((160276799/34992000000 : ℝ), 0, 9, 0),
    ((18015971/1049760000 : ℝ), 0, 8, 0),
    ((38881771/699840000 : ℝ), 0, 7, 0),
    ((22898371/174960000 : ℝ), 0, 6, 0),
    ((281059/1049760 : ℝ), 0, 5, 0),
    ((34696/91125 : ℝ), 0, 4, 0),
    ((29161/64800 : ℝ), 0, 3, 0),
    ((13/75 : ℝ), 0, 2, 0),
    ((-2051/32400 : ℝ), 0, 1, 0),
    ((-53/90 : ℝ), 0, 0, 0)]

def W3 : List Term3 :=
  [((11907683883/16000000 : ℝ), 24, 11, 0),
    ((-11278624499/4000000 : ℝ), 22, 11, 0),
    ((-276922881/160000 : ℝ), 22, 10, 0),
    ((119801386121/24000000 : ℝ), 20, 11, 0),
    ((974040257/160000 : ℝ), 20, 10, 0),
    ((534525561/160000 : ℝ), 20, 9, 0),
    ((-4372180531/800000 : ℝ), 18, 11, 0),
    ((-316332467/32000 : ℝ), 18, 10, 0),
    ((-171792439/16000 : ℝ), 18, 9, 0),
    ((-7937757/2000 : ℝ), 18, 8, 0),
    ((118672714553/28800000 : ℝ), 16, 11, 0),
    ((564474631/57600 : ℝ), 16, 10, 0),
    ((504308257/32000 : ℝ), 16, 9, 0),
    ((4642667/400 : ℝ), 16, 8, 0),
    ((16122807/4000 : ℝ), 16, 7, 0),
    ((-40547392283/18000000 : ℝ), 14, 11, 0),
    ((-949118873/144000 : ℝ), 14, 10, 0),
    ((-100419977/7200 : ℝ), 14, 9, 0),
    ((-22870903/1500 : ℝ), 14, 8, 0),
    ((-5278827/500 : ℝ), 14, 7, 0),
    ((-719957/250 : ℝ), 14, 6, 0),
    ((98803996711/108000000 : ℝ), 12, 11, 0),
    ((6817285447/2160000 : ℝ), 12, 10, 0),
    ((3560838463/432000 : ℝ), 12, 9, 0),
    ((53351467/4500 : ℝ), 12, 8, 0),
    ((36572599/3000 : ℝ), 12, 7, 0),
    ((5028623/750 : ℝ), 12, 6, 0),
    ((352761/200 : ℝ), 12, 5, 0),
    ((-15002653817/54000000 : ℝ), 10, 11, 0),
    ((-263237821/240000 : ℝ), 10, 10, 0),
    ((-1222716817/360000 : ℝ), 10, 9, 0),
    ((-162406369/27000 : ℝ), 10, 8, 0),
    ((-36678409/4500 : ℝ), 10, 7, 0),
    ((-1668961/250 : ℝ), 10, 6, 0),
    ((-71377/20 : ℝ), 10, 5, 0),
    ((-34803/50 : ℝ), 10, 4, 0),
    ((16206926353/259200000 : ℝ), 8, 11, 0),
    ((4418779/16000 : ℝ), 8, 10, 0),
    ((426216287/432000 : ℝ), 8, 9, 0),
    ((33407533/16200 : ℝ), 8, 8, 0),
    ((186332783/54000 : ℝ), 8, 7, 0),
    ((8364953/2250 : ℝ), 8, 6, 0),
    ((593559/200 : ℝ), 8, 5, 0),
    ((60933/50 : ℝ), 8, 4, 0),
    ((4499/20 : ℝ), 8, 3, 0),
    ((-219212569/21600000 : ℝ), 6, 11, 0),
    ((-42551323/864000 : ℝ), 6, 10, 0),
    ((-4297691/21600 : ℝ), 6, 9, 0),
    ((-6430483/13500 : ℝ), 6, 8, 0),
    ((-12754711/13500 : ℝ), 6, 7, 0),
    ((-8431669/6750 : ℝ), 6, 6, 0),
    ((-592187/450 : ℝ), 6, 5, 0),
    ((-60581/75 : ℝ), 6, 4, 0),
    ((-4931/15 : ℝ), 6, 3, 0),
    ((-27/5 : ℝ), 6, 2, 0),
    ((2184403321/1944000000 : ℝ), 4, 11, 0),
    ((45866323/7776000 : ℝ), 4, 10, 0),
    ((2751161/103680 : ℝ), 4, 9, 0),
    ((8637181/121500 : ℝ), 4, 8, 0),
    ((39466031/243000 : ℝ), 4, 7, 0),
    ((339617/1350 : ℝ), 4, 6, 0),
    ((1761517/5400 : ℝ), 4, 5, 0),
    ((58357/225 : ℝ), 4, 4, 0),
    ((317/2 : ℝ), 4, 3, 0),
    ((83/5 : ℝ), 4, 2, 0),
    ((-7/2 : ℝ), 4, 1, 0),
    ((-73582001/972000000 : ℝ), 2, 11, 0),
    ((-16473289/38880000 : ℝ), 2, 10, 0),
    ((-8144309/3888000 : ℝ), 2, 9, 0),
    ((-2990623/486000 : ℝ), 2, 8, 0),
    ((-1923677/121500 : ℝ), 2, 7, 0),
    ((-336109/12150 : ℝ), 2, 6, 0),
    ((-113719/2700 : ℝ), 2, 5, 0),
    ((-52853/1350 : ℝ), 2, 4, 0),
    ((-4163/135 : ℝ), 2, 3, 0),
    ((-9/5 : ℝ), 2, 2, 0),
    ((1 : ℝ), 2, 1, 0),
    ((6 : ℝ), 2, 0, 0),
    ((26977283/11664000000 : ℝ), 0, 11, 0),
    ((1586899/116640000 : ℝ), 0, 10, 0),
    ((8494577/116640000 : ℝ), 0, 9, 0),
    ((334951/1458000 : ℝ), 0, 8, 0),
    ((1893103/2916000 : ℝ), 0, 7, 0),
    ((223667/182250 : ℝ), 0, 6, 0),
    ((20191/9720 : ℝ), 0, 5, 0),
    ((7969/4050 : ℝ), 0, 4, 0),
    ((2579/1620 : ℝ), 0, 3, 0),
    ((-47/45 : ℝ), 0, 2, 0),
    ((-5/6 : ℝ), 0, 1, 0),
    ((-2 : ℝ), 0, 0, 0)]

def W4 : List Term3 :=
  [((276922881/320000 : ℝ), 20, 10, 0),
    ((-88173263/32000 : ℝ), 18, 10, 0),
    ((-6440067/4000 : ℝ), 18, 9, 0),
    ((6181207/1536 : ℝ), 16, 10, 0),
    ((3751621/800 : ℝ), 16, 9, 0),
    ((2146689/4000 : ℝ), 16, 8, 1),
    ((10933137/4000 : ℝ), 16, 8, 0),
    ((-5693673/1600 : ℝ), 14, 10, 0),
    ((-6148011/1000 : ℝ), 14, 9, 0),
    ((-2076427/1500 : ℝ), 14, 8, 1),
    ((-3559927/500 : ℝ), 14, 8, 0),
    ((-149769/200 : ℝ), 14, 7, 1),
    ((-518967/200 : ℝ), 14, 7, 0),
    ((607498493/288000 : ℝ), 12, 10, 0),
    ((43027117/9000 : ℝ), 12, 9, 0),
    ((14291179/9000 : ℝ), 12, 8, 1),
    ((24604789/3000 : ℝ), 12, 8, 0),
    ((345677/200 : ℝ), 12, 7, 1),
    ((1202131/200 : ℝ), 12, 7, 0),
    ((149769/800 : ℝ), 12, 6, 2),
    ((219429/200 : ℝ), 12, 6, 1),
    ((883467/400 : ℝ), 12, 6, 0),
    ((-209988499/240000 : ℝ), 10, 10, 0),
    ((-14582071/6000 : ℝ), 10, 9, 0),
    ((-532147/500 : ℝ), 10, 8, 1),
    ((-8232563/1500 : ℝ), 10, 8, 0),
    ((-343157/200 : ℝ), 10, 7, 1),
    ((-3584993/600 : ℝ), 10, 7, 0),
    ((-147877/400 : ℝ), 10, 6, 2),
    ((-218817/100 : ℝ), 10, 6, 1),
    ((-886271/200 : ℝ), 10, 6, 0),
    ((-3483/20 : ℝ), 10, 5, 2),
    ((-3753/5 : ℝ), 10, 5, 1),
    ((-115143/100 : ℝ), 10, 5, 0),
    ((73947293/288000 : ℝ), 8, 10, 0),
    ((3011099/3600 : ℝ), 8, 9, 0),
    ((8196307/18000 : ℝ), 8, 8, 1),
    ((41983691/18000 : ℝ), 8, 8, 0),
    ((1725121/1800 : ℝ), 8, 7, 1),
    ((1999861/600 : ℝ), 8, 7, 0),
    ((733717/2400 : ℝ), 8, 6, 2),
    ((1088417/600 : ℝ), 8, 6, 1),
    ((1471717/400 : ℝ), 8, 6, 0),
    ((5933/20 : ℝ), 8, 5, 2),
    ((19229/15 : ℝ), 8, 5, 1),
    ((198033/100 : ℝ), 8, 5, 0),
    ((3483/100 : ℝ), 8, 4, 3),
    ((4293/20 : ℝ), 8, 4, 2),
    ((5103/10 : ℝ), 8, 4, 1),
    ((5397/10 : ℝ), 8, 4, 0),
    ((-2267987/43200 : ℝ), 6, 10, 0),
    ((-1748551/9000 : ℝ), 6, 9, 0),
    ((-63511/500 : ℝ), 6, 8, 1),
    ((-2893417/4500 : ℝ), 6, 8, 0),
    ((-584611/1800 : ℝ), 6, 7, 1),
    ((-6076759/5400 : ℝ), 6, 7, 0),
    ((-27539/200 : ℝ), 6, 6, 2),
    ((-365231/450 : ℝ), 6, 6, 1),
    ((-1475633/900 : ℝ), 6, 6, 0),
    ((-1967/10 : ℝ), 6, 5, 2),
    ((-38266/45 : ℝ), 6, 5, 1),
    ((-197041/150 : ℝ), 6, 5, 0),
    ((-1193/25 : ℝ), 6, 4, 3),
    ((-1483/5 : ℝ), 6, 4, 2),
    ((-3546/5 : ℝ), 6, 4, 1),
    ((-3798/5 : ℝ), 6, 4, 0),
    ((-81/5 : ℝ), 6, 3, 3),
    ((-81 : ℝ), 6, 3, 2),
    ((-724/5 : ℝ), 6, 3, 1),
    ((-492/5 : ℝ), 6, 3, 0),
    ((36934489/5184000 : ℝ), 4, 10, 0),
    ((788579/27000 : ℝ), 4, 9, 0),
    ((605353/27000 : ℝ), 4, 8, 1),
    ((3013309/27000 : ℝ), 4, 8, 0),
    ((71657/1080 : ℝ), 4, 7, 1),
    ((740389/3240 : ℝ), 4, 7, 0),
    ((254143/7200 : ℝ), 4, 6, 2),
    ((1108169/5400 : ℝ), 4, 6, 1),
    ((4439527/10800 : ℝ), 4, 6, 0),
    ((5837/90 : ℝ), 4, 5, 2),
    ((12574/45 : ℝ), 4, 5, 1),
    ((21433/50 : ℝ), 4, 5, 0),
    ((703/30 : ℝ), 4, 4, 3),
    ((291/2 : ℝ), 4, 4, 2),
    ((1043/3 : ℝ), 4, 4, 1),
    ((371 : ℝ), 4, 4, 0),
    ((89/5 : ℝ), 4, 3, 3),
    ((89 : ℝ), 4, 3, 2),
    ((2428/15 : ℝ), 4, 3, 1),
    ((588/5 : ℝ), 4, 3, 0),
    ((27/10 : ℝ), 4, 2, 4),
    ((81/5 : ℝ), 4, 2, 3),
    ((81/2 : ℝ), 4, 2, 2),
    ((46 : ℝ), 4, 2, 1),
    ((33/2 : ℝ), 4, 2, 0),
    ((-496213/864000 : ℝ), 2, 10, 0),
    ((-275417/108000 : ℝ), 2, 9, 0),
    ((-91613/40500 : ℝ), 2, 8, 1),
    ((-148733/13500 : ℝ), 2, 8, 0),
    ((-8041/1080 : ℝ), 2, 7, 1),
    ((-27479/1080 : ℝ), 2, 7, 0),
    ((-17357/3600 : ℝ), 2, 6, 2),
    ((-74011/2700 : ℝ), 2, 6, 1),
    ((-292453/5400 : ℝ), 2, 6, 0),
    ((-1871/180 : ℝ), 2, 5, 2),
    ((-18029/405 : ℝ), 2, 5, 1),
    ((-181633/2700 : ℝ), 2, 5, 0),
    ((-129/25 : ℝ), 2, 4, 3),
    ((-1411/45 : ℝ), 2, 4, 2),
    ((-3322/45 : ℝ), 2, 4, 1),
    ((-1154/15 : ℝ), 2, 4, 0),
    ((-27/5 : ℝ), 2, 3, 3),
    ((-27 : ℝ), 2, 3, 2),
    ((-724/15 : ℝ), 2, 3, 1),
    ((-164/5 : ℝ), 2, 3, 0),
    ((-31/15 : ℝ), 2, 2, 4),
    ((-62/5 : ℝ), 2, 2, 3),
    ((-31 : ℝ), 2, 2, 2),
    ((-36 : ℝ), 2, 2, 1),
    ((-15 : ℝ), 2, 2, 0),
    ((2 : ℝ), 2, 1, 2),
    ((8 : ℝ), 2, 1, 1),
    ((12 : ℝ), 2, 1, 0),
    ((1586899/77760000 : ℝ), 0, 10, 0),
    ((93347/972000 : ℝ), 0, 9, 0),
    ((93347/972000 : ℝ), 0, 8, 1),
    ((5491/12000 : ℝ), 0, 8, 0),
    ((5491/16200 : ℝ), 0, 7, 1),
    ((55879/48600 : ℝ), 0, 7, 0),
    ((5491/21600 : ℝ), 0, 6, 2),
    ((22933/16200 : ℝ), 0, 6, 1),
    ((268337/97200 : ℝ), 0, 6, 0),
    ((323/540 : ℝ), 0, 5, 2),
    ((3097/1215 : ℝ), 0, 5, 1),
    ((30269/8100 : ℝ), 0, 5, 0),
    ((323/900 : ℝ), 0, 4, 3),
    ((1159/540 : ℝ), 0, 4, 2),
    ((1349/270 : ℝ), 0, 4, 1),
    ((89/18 : ℝ), 0, 4, 0),
    ((19/45 : ℝ), 0, 3, 3),
    ((19/9 : ℝ), 0, 3, 2),
    ((52/15 : ℝ), 0, 3, 1),
    ((68/45 : ℝ), 0, 3, 0),
    ((19/90 : ℝ), 0, 2, 4),
    ((19/15 : ℝ), 0, 2, 3),
    ((19/6 : ℝ), 0, 2, 2),
    ((10/3 : ℝ), 0, 2, 1),
    ((1/2 : ℝ), 0, 2, 0),
    ((-2/3 : ℝ), 0, 1, 2),
    ((-8/3 : ℝ), 0, 1, 1),
    ((-4 : ℝ), 0, 1, 0),
    ((1 : ℝ), 0, 0, 0)]

def W1 : List Term3 :=
  [((29652964104273737/128000000000 : ℝ), 36, 18, 0),
    ((-80683646516279703/64000000000 : ℝ), 34, 18, 0),
    ((-6206434347406131/6400000000 : ℝ), 34, 17, 0),
    ((425453480109398577/128000000000 : ℝ), 32, 18, 0),
    ((32090633408681313/6400000000 : ℝ), 32, 17, 0),
    ((17753288947231491/6400000000 : ℝ), 32, 16, 0),
    ((22017307499667/7168000000 : ℝ), 32, 13, 0),
    ((-45047278395694653/8000000000 : ℝ), 30, 18, 0),
    ((-10010630630294331/800000000 : ℝ), 30, 17, 0),
    ((-5412028653038301/400000000 : ℝ), 30, 16, 0),
    ((-222657370674927/40000000 : ℝ), 30, 15, 0),
    ((-13483467383517/896000000 : ℝ), 30, 13, 0),
    ((-512030406969/51200000 : ℝ), 30, 12, 0),
    ((219494848457712197/32000000000 : ℝ), 28, 18, 0),
    ((15985786149877357/800000000 : ℝ), 28, 17, 0),
    ((25405899006510317/800000000 : ℝ), 28, 16, 0),
    ((1021486549092627/40000000 : ℝ), 28, 15, 0),
    ((723551888086677/80000000 : ℝ), 28, 14, 0),
    ((3174059292813/89600000 : ℝ), 28, 13, 0),
    ((2369629092717/51200000 : ℝ), 28, 12, 0),
    ((1226491439949/51200000 : ℝ), 28, 11, 0),
    ((-101977685939625041/16000000000 : ℝ), 26, 18, 0),
    ((-36542006587537689/1600000000 : ℝ), 26, 17, 0),
    ((-19009004120350839/400000000 : ℝ), 26, 16, 0),
    ((-2246643576310511/40000000 : ℝ), 26, 15, 0),
    ((-1552586624621109/40000000 : ℝ), 26, 14, 0),
    ((-1539445156995627/128000000 : ℝ), 26, 13, 0),
    ((-5241134753433/51200000 : ℝ), 26, 12, 0),
    ((-2655782736417/25600000 : ℝ), 26, 11, 0),
    ((-49569195699/1280000 : ℝ), 26, 10, 0),
    ((269474069672701229/57600000000 : ℝ), 24, 18, 0),
    ((95080358928730049/4800000000 : ℝ), 24, 17, 0),
    ((243245544687833471/4800000000 : ℝ), 24, 16, 0),
    ((28225212764736491/360000000 : ℝ), 24, 15, 0),
    ((1272748398913691/16000000 : ℝ), 24, 14, 0),
    ((12263807271114081/256000000 : ℝ), 24, 13, 0),
    ((3499974074511969/256000000 : ℝ), 24, 12, 0),
    ((2189463209451/10240000 : ℝ), 24, 11, 0),
    ((200288230389/1280000 : ℝ), 24, 10, 0),
    ((131680049949/2560000 : ℝ), 24, 9, 0),
    ((-66533028440835073/24000000000 : ℝ), 22, 18, 0),
    ((-32376813347309851/2400000000 : ℝ), 22, 17, 0),
    ((-16317030697623341/400000000 : ℝ), 22, 16, 0),
    ((-9309087424802753/120000000 : ℝ), 22, 15, 0),
    ((-6177763063004323/60000000 : ℝ), 22, 14, 0),
    ((-11638190435379479/128000000 : ℝ), 22, 13, 0),
    ((-12841179695594193/256000000 : ℝ), 22, 12, 0),
    ((-170458575127893/12800000 : ℝ), 22, 11, 0),
    ((-191460512709/640000 : ℝ), 22, 10, 0),
    ((-123159691539/640000 : ℝ), 22, 9, 0),
    ((-429864936957/8000000 : ℝ), 22, 8, 0),
    ((774056938580229671/576000000000 : ℝ), 20, 18, 0),
    ((10605881704027811/1440000000 : ℝ), 20, 17, 0),
    ((61495028153527409/2400000000 : ℝ), 20, 16, 0),
    ((4145270314087147/72000000 : ℝ), 20, 15, 0),
    ((67606363037974117/720000000 : ℝ), 20, 14, 0),
    ((693735152418821/6400000 : ℝ), 20, 13, 0),
    ((22408453221372197/256000000 : ℝ), 20, 12, 0),
    ((2281959306051237/51200000 : ℝ), 20, 11, 0),
    ((36199873511403/3200000 : ℝ), 20, 10, 0),
    ((433424465433/1280000 : ℝ), 20, 9, 0),
    ((1481039149689/8000000 : ℝ), 20, 8, 0),
    ((30506432517/640000 : ℝ), 20, 7, 0),
    ((-154598050323740621/288000000000 : ℝ), 18, 18, 0),
    ((-93958341889550249/28800000000 : ℝ), 18, 17, 0),
    ((-46096883233352183/3600000000 : ℝ), 18, 16, 0),
    ((-3970308734052017/120000000 : ℝ), 18, 15, 0),
    ((-22952621312795923/360000000 : ℝ), 18, 14, 0),
    ((-145789637259694037/1612800000 : ℝ), 18, 13, 0),
    ((-43934145227595349/460800000 : ℝ), 18, 12, 0),
    ((-1815228967936799/25600000 : ℝ), 18, 11, 0),
    ((-43814363071537/1280000 : ℝ), 18, 10, 0),
    ((-1068640476151/128000 : ℝ), 18, 9, 0),
    ((-95243261211/320000 : ℝ), 18, 8, 0),
    ((-47950986627/320000 : ℝ), 18, 7, 0),
    ((-38497813191/1120000 : ℝ), 18, 6, 0),
    ((306022510601486149/1728000000000 : ℝ), 16, 18, 0),
    ((101861784138364777/86400000000 : ℝ), 16, 17, 0),
    ((444407191643521043/86400000000 : ℝ), 16, 16, 0),
    ((16184215970195509/1080000000 : ℝ), 16, 15, 0),
    ((71750528865732157/2160000000 : ℝ), 16, 14, 0),
    ((5382499637575350239/96768000000 : ℝ), 16, 13, 0),
    ((33188286034571993/460800000 : ℝ), 16, 12, 0),
    ((10734702318453749/153600000 : ℝ), 16, 11, 0),
    ((188780106442637/3840000 : ℝ), 16, 10, 0),
    ((2313202446003/102400 : ℝ), 16, 9, 0),
    ((8623171524819/1600000 : ℝ), 16, 8, 0),
    ((139422606009/640000 : ℝ), 16, 7, 0),
    ((21906164241/224000 : ℝ), 16, 6, 0),
    ((675703971/32000 : ℝ), 16, 5, 0),
    ((-10399159123526953/216000000000 : ℝ), 14, 18, 0),
    ((-2502459886668349/7200000000 : ℝ), 14, 17, 0),
    ((-5998199319038519/3600000000 : ℝ), 14, 16, 0),
    ((-5823346726741471/1080000000 : ℝ), 14, 15, 0),
    ((-242724040774787/18000000 : ℝ), 14, 14, 0),
    ((-209370916019430703/8064000000 : ℝ), 14, 13, 0),
    ((-274418986410854381/6912000000 : ℝ), 14, 12, 0),
    ((-544470174762991/11520000 : ℝ), 14, 11, 0),
    ((-41599344696421/960000 : ℝ), 14, 10, 0),
    ((-9260445243211/320000 : ℝ), 14, 9, 0),
    ((-10319963412461/800000 : ℝ), 14, 8, 0),
    ((-48215044077/16000 : ℝ), 14, 7, 0),
    ((-35591178663/280000 : ℝ), 14, 6, 0),
    ((-2682963/50 : ℝ), 14, 5, 0),
    ((-82674837/8000 : ℝ), 14, 4, 0),
    ((16651692357930511/1555200000000 : ℝ), 12, 18, 0),
    ((5386442917566403/64800000000 : ℝ), 12, 17, 0),
    ((28110951207756907/64800000000 : ℝ), 12, 16, 0),
    ((14980588344225371/9720000000 : ℝ), 12, 15, 0),
    ((27768430384113223/6480000000 : ℝ), 12, 14, 0),
    ((48237618335010083/5184000000 : ℝ), 12, 13, 0),
    ((1017977446537467193/62208000000 : ℝ), 12, 12, 0),
    ((31787298082651333/1382400000 : ℝ), 12, 11, 0),
    ((74455252173637/2880000 : ℝ), 12, 10, 0),
    ((43151307048389/1920000 : ℝ), 12, 9, 0),
    ((174304175284151/12000000 : ℝ), 12, 8, 0),
    ((2012881767229/320000 : ℝ), 12, 7, 0),
    ((58406073407/40000 : ℝ), 12, 6, 0),
    ((491011791/8000 : ℝ), 12, 5, 0),
    ((185352561/8000 : ℝ), 12, 4, 0),
    ((16796561/4000 : ℝ), 12, 3, 0),
    ((-2491305667502561/1296000000000 : ℝ), 10, 18, 0),
    ((-2065097061914033/129600000000 : ℝ), 10, 17, 0),
    ((-970385026870399/10800000000 : ℝ), 10, 16, 0),
    ((-1124739631786813/3240000000 : ℝ), 10, 15, 0),
    ((-3437407433291083/3240000000 : ℝ), 10, 14, 0),
    ((-2949369393741641/1152000000 : ℝ), 10, 13, 0),
    ((-105339606767098439/20736000000 : ℝ), 10, 12, 0),
    ((-17017222124834687/2073600000 : ℝ), 10, 11, 0),
    ((-1881877247141699/172800000 : ℝ), 10, 10, 0),
    ((-33411791157631/2880000 : ℝ), 10, 9, 0),
    ((-39002292966659/4000000 : ℝ), 10, 8, 0),
    ((-2931393888731/480000 : ℝ), 10, 7, 0),
    ((-209154602703/80000 : ℝ), 10, 6, 0),
    ((-1203172007/2000 : ℝ), 10, 5, 0),
    ((-182977521/8000 : ℝ), 10, 4, 0),
    ((-16254123/2000 : ℝ), 10, 3, 0),
    ((-480531/400 : ℝ), 10, 2, 0),
    ((2119955090243503/7776000000000 : ℝ), 8, 18, 0),
    ((932308404361481/388800000000 : ℝ), 8, 17, 0),
    ((1881609236918117/129600000000 : ℝ), 8, 16, 0),
    ((588330891053563/9720000000 : ℝ), 8, 15, 0),
    ((3916950080673623/19440000000 : ℝ), 8, 14, 0),
    ((2215483742829577/4147200000 : ℝ), 8, 13, 0),
    ((2933467586739329/2488320000 : ℝ), 8, 12, 0),
    ((26726483052674311/12441600000 : ℝ), 8, 11, 0),
    ((37767034284187/11520000 : ℝ), 8, 10, 0),
    ((56958241477757/13824000 : ℝ), 8, 9, 0),
    ((30545183977819/7200000 : ℝ), 8, 8, 0),
    ((9939446657117/2880000 : ℝ), 8, 7, 0),
    ((34130722273/16000 : ℝ), 8, 6, 0),
    ((43283933527/48000 : ℝ), 8, 5, 0),
    ((1678010957/8000 : ℝ), 8, 4, 0),
    ((26919931/4000 : ℝ), 8, 3, 0),
    ((788821/400 : ℝ), 8, 2, 0),
    ((51111/200 : ℝ), 8, 1, 0),
    ((-57336357265031/1944000000000 : ℝ), 6, 18, 0),
    ((-53214293736053/194400000000 : ℝ), 6, 17, 0),
    ((-172086496430261/97200000000 : ℝ), 6, 16, 0),
    ((-76910949393019/9720000000 : ℝ), 6, 15, 0),
    ((-138413490757843/4860000000 : ℝ), 6, 14, 0),
    ((-2556891128110343/31104000000 : ℝ), 6, 13, 0),
    ((-2482409328261709/12441600000 : ℝ), 6, 12, 0),
    ((-1257388039076879/3110400000 : ℝ), 6, 11, 0),
    ((-108300881139623/155520000 : ℝ), 6, 10, 0),
    ((-31298196940081/31104000 : ℝ), 6, 9, 0),
    ((-52823527453423/43200000 : ℝ), 6, 8, 0),
    ((-526104328463/432000 : ℝ), 6, 7, 0),
    ((-351807068389/360000 : ℝ), 6, 6, 0),
    ((-595407071/1000 : ℝ), 6, 5, 0),
    ((-6099811981/24000 : ℝ), 6, 4, 0),
    ((-59407001/1000 : ℝ), 6, 3, 0),
    ((-262759/200 : ℝ), 6, 2, 0),
    ((-8488/25 : ℝ), 6, 1, 0),
    ((-31/10 : ℝ), 6, 0, 0),
    ((214088868235001/93312000000000 : ℝ), 4, 18, 0),
    ((2607557441501/116640000000 : ℝ), 4, 17, 0),
    ((89689102438757/583200000000 : ℝ), 4, 16, 0),
    ((21367105017293/29160000000 : ℝ), 4, 15, 0),
    ((33063239047027/11664000000 : ℝ), 4, 14, 0),
    ((721849122396329/81648000000 : ℝ), 4, 13, 0),
    ((4366228531617343/186624000000 : ℝ), 4, 12, 0),
    ((77820354936751/1492992000 : ℝ), 4, 11, 0),
    ((46633424892943/466560000 : ℝ), 4, 10, 0),
    ((50699858229323/311040000 : ℝ), 4, 9, 0),
    ((3282536466913/14400000 : ℝ), 4, 8, 0),
    ((13886350231057/51840000 : ℝ), 4, 7, 0),
    ((663633975349/2520000 : ℝ), 4, 6, 0),
    ((998888197/4800 : ℝ), 4, 5, 0),
    ((73775959/576 : ℝ), 4, 4, 0),
    ((219553303/4000 : ℝ), 4, 3, 0),
    ((8104703/600 : ℝ), 4, 2, 0),
    ((10201/60 : ℝ), 4, 1, 0),
    ((59/10 : ℝ), 4, 0, 0),
    ((-5350405957247/46656000000000 : ℝ), 2, 18, 0),
    ((-24209981707/20736000000 : ℝ), 2, 17, 0),
    ((-827411727751/97200000000 : ℝ), 2, 16, 0),
    ((-418271414059/9720000000 : ℝ), 2, 15, 0),
    ((-1730607153583/9720000000 : ℝ), 2, 14, 0),
    ((-25968539458013/43545600000 : ℝ), 2, 13, 0),
    ((-35431882679419/20736000000 : ℝ), 2, 12, 0),
    ((-25813238137379/6220800000 : ℝ), 2, 11, 0),
    ((-2726190250133/311040000 : ℝ), 2, 10, 0),
    ((-7423444644263/466560000 : ℝ), 2, 9, 0),
    ((-48904740393413/1944000000 : ℝ), 2, 8, 0),
    ((-881851486483/25920000 : ℝ), 2, 7, 0),
    ((-1195636711621/30240000 : ℝ), 2, 6, 0),
    ((-2066594153/54000 : ℝ), 2, 5, 0),
    ((-146894701/4800 : ℝ), 2, 4, 0),
    ((-113395961/6000 : ℝ), 2, 3, 0),
    ((-10202029/1200 : ℝ), 2, 2, 0),
    ((-54049/25 : ℝ), 2, 1, 0),
    ((-31/30 : ℝ), 2, 0, 0),
    ((6996684713323/2519424000000000 : ℝ), 0, 18, 0),
    ((411569689019/13996800000000 : ℝ), 0, 17, 0),
    ((3171507603617/13996800000000 : ℝ), 0, 16, 0),
    ((317577995333/262440000000 : ℝ), 0, 15, 0),
    ((933298983383/174960000000 : ℝ), 0, 14, 0),
    ((299243127403513/15676416000000 : ℝ), 0, 13, 0),
    ((98934949153511/1679616000000 : ℝ), 0, 12, 0),
    ((17336862946327/111974400000 : ℝ), 0, 11, 0),
    ((5002728891071/13996800000 : ℝ), 0, 10, 0),
    ((36015013121039/50388480000 : ℝ), 0, 9, 0),
    ((7359097652443/5832000000 : ℝ), 0, 8, 0),
    ((300133896199/155520000 : ℝ), 0, 7, 0),
    ((705515931991/272160000 : ℝ), 0, 6, 0),
    ((7689281803/2592000 : ℝ), 0, 5, 0),
    ((632342341/216000 : ℝ), 0, 4, 0),
    ((253360559/108000 : ℝ), 0, 3, 0),
    ((620433/400 : ℝ), 0, 2, 0),
    ((1280171/1800 : ℝ), 0, 1, 0),
    ((63667/270 : ℝ), 0, 0, 0)]

def W5 : List Term3 :=
  [((1 : ℝ), 6, 3, 0),
    ((6 : ℝ), 5, 5, 0),
    ((6 : ℝ), 5, 2, 0),
    ((15 : ℝ), 4, 7, 0),
    ((30 : ℝ), 4, 4, 0),
    ((15 : ℝ), 4, 1, 0),
    ((20 : ℝ), 3, 9, 0),
    ((60 : ℝ), 3, 6, 0),
    ((60 : ℝ), 3, 3, 0),
    ((20 : ℝ), 3, 0, 0),
    ((15 : ℝ), 2, 11, 0),
    ((60 : ℝ), 2, 8, 0),
    ((90 : ℝ), 2, 5, 0),
    ((60 : ℝ), 2, 2, 0),
    ((6 : ℝ), 1, 13, 0),
    ((30 : ℝ), 1, 10, 0),
    ((60 : ℝ), 1, 7, 0),
    ((60 : ℝ), 1, 4, 0),
    ((30 : ℝ), 1, 1, 0),
    ((1 : ℝ), 0, 15, 0),
    ((6 : ℝ), 0, 12, 0),
    ((15 : ℝ), 0, 9, 0),
    ((20 : ℝ), 0, 6, 0),
    ((15 : ℝ), 0, 3, 0),
    ((6 : ℝ), 0, 0, 0)]

set_option maxRecDepth 100000 in
theorem certQ (c t e : ℝ) : QQ c t (h0 c t + e) - 1 - 2 * e =
    t ^ 3 * (W0.map (ev3 c t e)).sum + e * t * (W3.map (ev3 c t e)).sum +
      e ^ 2 * (W4.map (ev3 c t e)).sum := by
  simp only [W0, W3, W4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3,
    QQ, h0, ll, mm, aa, bb, A0]
  ring

set_option maxRecDepth 100000 in
theorem certV (c t : ℝ) : VV c t (h0 c t) - (1 + L2 c * t + L4 c * t ^ 2) =
    t ^ 3 * (W1.map (ev3 c t 0)).sum := by
  simp only [W1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3,
    VV, h0, ll, mm, aa, bb, A0, L2, L4]
  ring

theorem certU (w σ : ℝ) : (1 + w * σ + σ ^ 3) ^ 6 - (1 + 6 * w * σ + 15 * w ^ 2 * σ ^ 2) =
    σ ^ 3 * (W5.map (ev3 w σ 0)).sum := by
  simp only [W5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ev3]
  ring

set_option maxRecDepth 100000 in
theorem boundW0 : (W0.map (fun q => |q.1|)).sum ≤ 244624 := by norm_num [W0]
set_option maxRecDepth 100000 in
theorem boundW3 : (W3.map (fun q => |q.1|)).sum ≤ 243093 := by norm_num [W3]
set_option maxRecDepth 100000 in
theorem boundW4 : (W4.map (fun q => |q.1|)).sum ≤ 125708 := by norm_num [W4]
set_option maxRecDepth 100000 in
theorem boundW1 : (W1.map (fun q => |q.1|)).sum ≤ 2634737233 := by norm_num [W1]

theorem powDiff (n : ℕ) {h H : ℝ} (h0' : 0 ≤ h) (hH : h ≤ H) (H2 : H ≤ 2) :
    |H ^ n - h ^ n| ≤ (H - h) * (n * 2 ^ (n - 1)) := by
  have hH0 : 0 ≤ H := h0'.trans hH
  have h2 : h ≤ 2 := hH.trans H2
  have hg := geom_sum₂_mul H h n
  rw [← hg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hH), mul_comm]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hH)
  calc |∑ i ∈ Finset.range n, H ^ i * h ^ (n - 1 - i)|
      ≤ ∑ i ∈ Finset.range n, |H ^ i * h ^ (n - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, (2 : ℝ) ^ (n - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ n - 1 := by
          have := Finset.mem_range.mp hi
          omega
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hH0 _) (pow_nonneg h0' _))]
        calc H ^ i * h ^ (n - 1 - i) ≤ 2 ^ i * 2 ^ (n - 1 - i) :=
              mul_le_mul (pow_le_pow_left₀ hH0 H2 _) (pow_le_pow_left₀ h0' h2 _)
                (pow_nonneg h0' _) (by positivity)
          _ = 2 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    _ = n * 2 ^ (n - 1) := by simp

theorem secantV (c t h H : ℝ) (hc : |c| ≤ 1) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 1000)
    (h0' : 0 ≤ h) (hH : h ≤ H) (H2 : H ≤ 2) :
    VV c t H - VV c t h ≤ (H - h) * 13 := by
  have hA : |A0 c| ≤ 1 := by
    unfold A0
    have : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc, sq_abs c]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg c]
  set D := H - h with hDdef
  have hd : 0 ≤ D := sub_nonneg.mpr hH
  have q3 : |H ^ 3 - h ^ 3| ≤ D * 12 := by
    have := powDiff 3 h0' hH H2; norm_num at this; linarith
  have q5 : |H ^ 5 - h ^ 5| ≤ D * 80 := by
    have := powDiff 5 h0' hH H2; norm_num at this; linarith
  have q7 : |H ^ 7 - h ^ 7| ≤ D * 448 := by
    have := powDiff 7 h0' hH H2; norm_num at this; linarith
  have q9 : |H ^ 9 - h ^ 9| ≤ D * 2304 := by
    have := powDiff 9 h0' hH H2; norm_num at this; linarith
  have hA2 : |A0 c ^ 2| ≤ 1 := by
    rw [abs_pow]; calc |A0 c| ^ 2 ≤ 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have m3 : H ^ 3 - h ^ 3 ≤ D * 12 := (le_abs_self _).trans q3
  have m5 : A0 c * (H ^ 5 - h ^ 5) ≤ D * 80 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |A0 c| * |H ^ 5 - h ^ 5| ≤ 1 * (D * 80) :=
          mul_le_mul hA q5 (abs_nonneg _) zero_le_one
      _ = D * 80 := one_mul _
  have m7 : A0 c ^ 2 * (H ^ 7 - h ^ 7) ≤ D * 448 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |A0 c ^ 2| * |H ^ 7 - h ^ 7| ≤ 1 * (D * 448) :=
          mul_le_mul hA2 q7 (abs_nonneg _) zero_le_one
      _ = D * 448 := one_mul _
  have m9 : H ^ 9 - h ^ 9 ≤ D * 2304 := (le_abs_self _).trans q9
  have e : VV c t H - VV c t h = (H ^ 3 - h ^ 3) + 18 / 5 * t * (A0 c * (H ^ 5 - h ^ 5))
      + 45 / 7 * t ^ 2 * (A0 c ^ 2 * (H ^ 7 - h ^ 7)) + 708 / 3 * t ^ 3 * (H ^ 9 - h ^ 9) := by
    unfold VV; ring
  rw [e]
  have ht2 : t ^ 2 ≤ t / 1000 := by nlinarith
  have ht3 : t ^ 3 ≤ t / 1000 := by nlinarith
  have k5 := mul_le_mul_of_nonneg_left m5 (show 0 ≤ 18 / 5 * t by positivity)
  have k7 := mul_le_mul_of_nonneg_left m7 (show 0 ≤ 45 / 7 * t ^ 2 by positivity)
  have k9 := mul_le_mul_of_nonneg_left m9 (show 0 ≤ 708 / 3 * t ^ 3 by positivity)
  have d1 : t * D ≤ D / 1000 := by nlinarith
  have d2 : t ^ 2 * D ≤ D / 1000 / 1000 := by nlinarith
  have d3 : t ^ 3 * D ≤ D / 1000 / 1000 := by nlinarith
  nlinarith

set_option maxRecDepth 100000 in
theorem boundW5 : (W5.map (fun q => |q.1|)).sum ≤ 707 := by norm_num [W5]

end SobolevVolumeCert

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal NNReal

namespace SobolevVolumeBall
open SobolevVolumeCert

abbrev E := EuclideanSpace ℝ (Fin 3)

def r0 : ℝ := 1 / 10 ^ 12
def t0 : ℝ := r0 ^ 2
def e0 : ℝ := 10 ^ 8 * t0 ^ 3
def Kf : ℝ := 1 + 5 * 10 ^ 7 * t0 ^ 3
def Hc (c : ℝ) : ℝ := h0 c t0 + e0
def Eb : ℝ := 3934737233

def uu (x : E) : ℝ := 1 + (3 * (x 0) ^ 2 - ‖x‖ ^ 2) / 2 + (‖x‖ ^ 2) ^ 3

def PP (x : E) : ℝ :=
  ‖x‖ ^ 2 + 4 * ‖x‖ ^ 2 * ((3 * (x 0) ^ 2 - ‖x‖ ^ 2) / 2) / 3
    + 6 * ‖x‖ ^ 2 * ((3 * (x 0) ^ 2 - ‖x‖ ^ 2) / 2) ^ 2 / 5
    - 8 * (‖x‖ ^ 2) ^ 2 * (‖x‖ ^ 2 + (3 * (x 0) ^ 2 - ‖x‖ ^ 2) / 2) / 45

def Tset : Set E := {x | ‖x‖ ≤ 4 * r0 ∧ PP x ≤ t0 * Kf}

def pb (c R : ℝ) : ℝ := 1 + 6 * A0 c * R ^ 2 + 15 * A0 c ^ 2 * R ^ 4 + 708 * R ^ 6

lemma r0_pos : 0 < r0 := by norm_num [r0]
lemma t0_pos : 0 < t0 := by norm_num [t0, r0]
lemma t0_le : t0 ≤ 1 / 10 ^ 24 := by norm_num [t0, r0]
lemma e0_pos : 0 < e0 := by norm_num [e0, t0, r0]

lemma A0_bounds {c : ℝ} (hc : |c| ≤ 1) : -1 / 2 ≤ A0 c ∧ A0 c ≤ 1 := by
  have h2 : c ^ 2 ≤ 1 := by
    have := sq_abs c
    nlinarith [abs_nonneg c]
  unfold A0
  constructor <;> nlinarith [sq_nonneg c]

lemma absA0 {c : ℝ} (hc : |c| ≤ 1) : |A0 c| ≤ 1 := by
  obtain ⟨h1, h2⟩ := A0_bounds hc
  rw [abs_le]; constructor <;> linarith

lemma h0_bounds {c : ℝ} (hc : |c| ≤ 1) : 99 / 100 ≤ h0 c t0 ∧ h0 c t0 ≤ 101 / 100 := by
  obtain ⟨h1, h2⟩ := A0_bounds hc
  have ht := t0_pos
  have ht' := t0_le
  have hl1 : -1 ≤ ll c := by unfold ll aa; linarith
  have hl2 : ll c ≤ 1 := by unfold ll aa; linarith
  have hm1 : -2 ≤ mm c := by unfold mm aa bb; nlinarith
  have hm2 : mm c ≤ 3 := by unfold mm aa bb; nlinarith
  have htt : t0 ^ 2 ≤ t0 := by nlinarith
  unfold h0
  constructor <;> nlinarith

lemma Hc_bounds {c : ℝ} (hc : |c| ≤ 1) : 99 / 100 ≤ Hc c ∧ Hc c ≤ 102 / 100 := by
  obtain ⟨h1, h2⟩ := h0_bounds hc
  have he : e0 ≤ 1 / 100 := by norm_num [e0, t0, r0]
  have he' := e0_pos
  unfold Hc
  constructor <;> linarith

lemma QQ_big {c : ℝ} (hc : |c| ≤ 1) : Kf < QQ c t0 (Hc c) := by
  have ht1 : |t0| ≤ 1 := by rw [abs_of_pos t0_pos]; norm_num [t0, r0]
  have he1 : |e0| ≤ 1 := by rw [abs_of_pos e0_pos]; norm_num [e0, t0, r0]
  have b0 := (abs_le.mp ((ev3Bound c t0 e0 hc ht1 he1 W0).trans boundW0)).1
  have b3 := (abs_le.mp ((ev3Bound c t0 e0 hc ht1 he1 W3).trans boundW3)).1
  have b4 := (abs_le.mp ((ev3Bound c t0 e0 hc ht1 he1 W4).trans boundW4)).1
  have hcert := certQ c t0 e0
  have ht := t0_pos
  have he := e0_pos
  have k0 := mul_le_mul_of_nonneg_left b0 (show 0 ≤ t0 ^ 3 by positivity)
  have k3 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ e0 * t0 by positivity)
  have k4 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ e0 ^ 2 by positivity)
  have num : Kf < 1 + 2 * e0 + t0 ^ 3 * (-244624) + e0 * t0 * (-243093)
      + e0 ^ 2 * (-125708) := by
    norm_num [Kf, e0, t0, r0]
  unfold Hc
  linarith

lemma VV_le {c : ℝ} (hc : |c| ≤ 1) :
    VV c t0 (Hc c) ≤ 1 + L2 c * t0 + L4 c * t0 ^ 2 + Eb * t0 ^ 3 := by
  have ht1 : |t0| ≤ 1 := by rw [abs_of_pos t0_pos]; norm_num [t0, r0]
  have b1 := (abs_le.mp ((ev3Bound c t0 0 hc ht1 (by simp) W1).trans boundW1)).2
  have hcert := certV c t0
  obtain ⟨hh1, hh2⟩ := h0_bounds hc
  have hsec := secantV c t0 (h0 c t0) (Hc c) hc t0_pos.le
    (by norm_num [t0, r0]) (by linarith)
    (by unfold Hc; linarith [e0_pos]) (by linarith [(Hc_bounds hc).2])
  have k1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ t0 ^ 3 by positivity [t0_pos])
  have hd : Hc c - h0 c t0 = e0 := by unfold Hc; ring
  rw [hd] at hsec
  have num : e0 * 13 + t0 ^ 3 * 2634737233 ≤ Eb * t0 ^ 3 := by
    norm_num [Eb, e0, t0, r0]
  linarith

lemma norm_smul_unit (w : E) (hw : ‖w‖ = 1) {R : ℝ} (hR : 0 ≤ R) : ‖R • w‖ = R := by
  rw [norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_nonneg hR]

lemma radialP (w : E) (hw : ‖w‖ = 1) (R : ℝ) :
    PP (R • w) = R ^ 2 + aa (w 0) * R ^ 4 + bb (w 0) * R ^ 6 := by
  have hn : ‖R • w‖ ^ 2 = R ^ 2 := by
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
  have hc : (R • w) 0 = R * w 0 := by simp
  unfold PP
  rw [hn, hc]
  unfold aa bb A0
  ring

lemma radialU (w : E) (hw : ‖w‖ = 1) (R : ℝ) :
    uu (R • w) = 1 + A0 (w 0) * R ^ 2 + (R ^ 2) ^ 3 := by
  have hn : ‖R • w‖ ^ 2 = R ^ 2 := by
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs]
  have hc : (R • w) 0 = R * w 0 := by simp
  unfold uu
  rw [hn, hc]
  unfold A0
  ring

lemma coord_le (w : E) (hw : ‖w‖ = 1) : |w 0| ≤ 1 := by
  have := PiLp.norm_apply_le w 0
  rw [hw, Real.norm_eq_abs] at this
  exact this

lemma enclose (w : E) (hw : ‖w‖ = 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 4 * r0)
    (hP : PP (R • w) ≤ t0 * Kf) : R < r0 * Hc (w 0) := by
  have hc := coord_le w hw
  set c := w 0
  obtain ⟨h1, h2⟩ := A0_bounds hc
  obtain ⟨hH1, hH2⟩ := Hc_bounds hc
  have hq := QQ_big hc
  by_contra hcon
  push_neg at hcon
  set ρ := r0 * Hc c with hρ
  have hr := r0_pos
  have hρ0 : 0 ≤ ρ := by positivity
  have hPρ : PP (ρ • w) = t0 * QQ c t0 (Hc c) := by
    rw [radialP w hw]
    unfold QQ
    simp only [hρ, t0]
    ring
  
  have ha1 : -1 ≤ aa c := by unfold aa; linarith
  have ha2 : aa c ≤ 2 := by unfold aa; linarith
  have hb1 : -1 ≤ bb c := by unfold bb; nlinarith
  have hb2 : bb c ≤ 2 := by unfold bb; nlinarith
  have hR2 : R ^ 2 ≤ 16 * t0 := by
    have : R ^ 2 ≤ (4 * r0) ^ 2 := by gcongr
    simpa [t0, mul_pow] using this.trans (le_of_eq (by ring))
  have hρR : ρ ^ 2 ≤ R ^ 2 := by gcongr
  have hsmall : t0 ≤ 1 / 10 ^ 24 := t0_le
  have hmono : PP (ρ • w) ≤ PP (R • w) := by
    rw [radialP w hw, radialP w hw]
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg _
    have hfac : 0 ≤ 1 + aa c * (R ^ 2 + ρ ^ 2) + bb c * (R ^ 4 + R ^ 2 * ρ ^ 2 + ρ ^ 4) := by
      have e1 : R ^ 2 + ρ ^ 2 ≤ 32 * t0 := by linarith
      have e2 : R ^ 4 + R ^ 2 * ρ ^ 2 + ρ ^ 4 ≤ 3 * (16 * t0) ^ 2 := by
        have : R ^ 4 = (R ^ 2) ^ 2 := by ring
        have : ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
        nlinarith
      have e3 : 0 ≤ R ^ 4 + R ^ 2 * ρ ^ 2 + ρ ^ 4 := by positivity
      nlinarith
    have hdiff : R ^ 2 + aa c * R ^ 4 + bb c * R ^ 6 - (ρ ^ 2 + aa c * ρ ^ 4 + bb c * ρ ^ 6) =
        (R ^ 2 - ρ ^ 2) * (1 + aa c * (R ^ 2 + ρ ^ 2) + bb c * (R ^ 4 + R ^ 2 * ρ ^ 2 + ρ ^ 4)) := by
      ring
    have := mul_nonneg (sub_nonneg.mpr hρR) hfac
    linarith
  have : t0 * Kf < t0 * QQ c t0 (Hc c) := mul_lt_mul_of_pos_left hq t0_pos
  linarith

lemma uBound {c R : ℝ} (hc : |c| ≤ 1) (hR0 : 0 ≤ R) (hR : R ≤ 1) :
    (1 + A0 c * R ^ 2 + (R ^ 2) ^ 3) ^ 6 ≤ pb c R := by
  have hw := absA0 hc
  have hs : |R ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg R)]; nlinarith
  have b5 := (abs_le.mp ((ev3Bound (A0 c) (R ^ 2) 0 hw hs (by simp) W5).trans boundW5)).2
  have hcert := certU (A0 c) (R ^ 2)
  have k := mul_le_mul_of_nonneg_left b5 (show 0 ≤ (R ^ 2) ^ 3 by positivity)
  unfold pb
  have : (R ^ 2) ^ 3 = R ^ 6 := by ring
  have : (R ^ 2) ^ 2 = R ^ 4 := by ring
  nlinarith [pow_nonneg hR0 6]

lemma pb_nonneg {c R : ℝ} (hc : |c| ≤ 1) (hR0 : 0 ≤ R) (hR : R ≤ 1 / 10) : 0 ≤ pb c R := by
  obtain ⟨h1, h2⟩ := A0_bounds hc
  have hR2 : R ^ 2 ≤ 1 / 100 := by nlinarith
  unfold pb
  nlinarith [sq_nonneg (A0 c), pow_nonneg (sq_nonneg R) 2, pow_nonneg (sq_nonneg R) 3,
    sq_nonneg R]

lemma radialIntegral (c ρ : ℝ) :
    ∫ R in (0 : ℝ)..ρ, R ^ 2 * pb c R =
      ρ ^ 3 / 3 + 6 * A0 c * ρ ^ 5 / 5 + 15 * A0 c ^ 2 * ρ ^ 7 / 7 + 708 * ρ ^ 9 / 9 := by
  have hF : ∀ x ∈ uIcc (0 : ℝ) ρ, HasDerivAt
      (fun R => R ^ 3 / 3 + 6 * A0 c * R ^ 5 / 5 + 15 * A0 c ^ 2 * R ^ 7 / 7 + 708 * R ^ 9 / 9)
      (x ^ 2 * pb c x) x := by
    intro x _
    have h := ((((hasDerivAt_pow 3 x).div_const 3).add
      (((hasDerivAt_pow 5 x).const_mul (6 * A0 c)).div_const 5)).add
      (((hasDerivAt_pow 7 x).const_mul (15 * A0 c ^ 2)).div_const 7)).add
      (((hasDerivAt_pow 9 x).const_mul 708).div_const 9)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun R => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply]
    · unfold pb; push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · ring
  · apply Continuous.intervalIntegrable
    unfold pb
    fun_prop

lemma polar_le (g : E → ℝ≥0∞) :
    ∫⁻ x, g x ≤ ∫⁻ w : sphere (0 : E) 1, ∫⁻ R : Ioi (0 : ℝ), g (R.1 • w.1)
      ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) ∂((volume : Measure E).toSphere) := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure E)
  have h1 : ∫⁻ x, g x = ∫⁻ x in ({0}ᶜ : Set E), g x := by
    rw [MeasureTheory.restrict_compl_singleton (μ := (volume : Measure E)) (0 : E)]
  rw [h1, ← lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl]
  have key := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun p => g ((homeomorphUnitSphereProd E).symm p : E))
  simp only [Homeomorph.symm_apply_apply] at key
  rw [key]
  refine (lintegral_prod_le _).trans (le_of_eq ?_)
  rfl

lemma finrank_E : Module.finrank ℝ E - 1 = 2 := by simp

lemma inner_le (w : sphere (0 : E) 1) :
    ∫⁻ R : Ioi (0 : ℝ), Tset.indicator (fun x => ENNReal.ofReal (uu x ^ 6)) (R.1 • w.1)
        ∂(Measure.volumeIoiPow 2) ≤
      ENNReal.ofReal (r0 ^ 3 / 3 * VV (w.1 0) t0 (Hc (w.1 0))) := by
  have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hc := coord_le w.1 hw
  set c := w.1 0
  set ρ := r0 * Hc c with hρdef
  obtain ⟨hH1, hH2⟩ := Hc_bounds hc
  have hρ0 : 0 ≤ ρ := by have := r0_pos; positivity
  have hρ1 : ρ ≤ 1 / 10 := by
    have : ρ ≤ r0 * (102 / 100) := by
      rw [hρdef]; exact mul_le_mul_of_nonneg_left hH2 r0_pos.le
    have : r0 * (102 / 100) ≤ 1 / 10 := by norm_num [r0]
    linarith
  let ψ : ℝ → ℝ≥0∞ := (Iio ρ).indicator (fun R => ENNReal.ofReal (pb c R))
  have hψm : Measurable ψ := by
    apply Measurable.indicator _ measurableSet_Iio
    apply ENNReal.measurable_ofReal.comp
    unfold pb
    fun_prop
  
  have hpt : ∀ R : Ioi (0 : ℝ), Tset.indicator (fun x => ENNReal.ofReal (uu x ^ 6)) (R.1 • w.1)
      ≤ ψ R.1 := by
    intro R
    by_cases hT : R.1 • w.1 ∈ Tset
    · rw [indicator_of_mem hT]
      have hR0 : 0 ≤ R.1 := le_of_lt R.2
      obtain ⟨hn, hP⟩ := hT
      rw [norm_smul_unit w.1 hw hR0] at hn
      have hlt := enclose w.1 hw hR0 hn hP
      have hR1 : R.1 ≤ 1 := by
        have : 4 * r0 ≤ 1 := by norm_num [r0]
        linarith
      simp only [ψ, indicator_of_mem (show R.1 ∈ Iio ρ from hlt)]
      apply ENNReal.ofReal_le_ofReal
      rw [radialU w.1 hw]
      exact uBound hc hR0 hR1
    · rw [indicator_of_notMem hT]
      exact bot_le
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by
      apply ENNReal.measurable_ofReal.comp
      exact (measurable_subtype_coe.pow_const 2)) (g := fun a : Ioi (0 : ℝ) => ψ a.1)
      (hψm.comp measurable_subtype_coe)]
  have hsub := lintegral_subtype_comap (μ := (volume : Measure ℝ))
    (measurableSet_Ioi (a := (0 : ℝ)))
    (fun R : ℝ => ENNReal.ofReal (R ^ 2) * ψ R)
  simp only [Pi.mul_apply]
  rw [hsub]
  have hind : ∀ R : ℝ, ENNReal.ofReal (R ^ 2) * ψ R =
      (Iio ρ).indicator (fun R => ENNReal.ofReal (R ^ 2 * pb c R)) R := by
    intro R
    by_cases h : R ∈ Iio ρ
    · simp only [ψ, indicator_of_mem h]
      rw [ENNReal.ofReal_mul (sq_nonneg R)]
    · simp only [ψ, indicator_of_notMem h, mul_zero]
  simp_rw [hind]
  rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    Iio_inter_Ioi]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ0,
      radialIntegral, hρdef]
    unfold VV t0
    ring
  · have hcont : Continuous (fun R : ℝ => R ^ 2 * pb c R) := by
      unfold pb
      fun_prop
    exact (hcont.integrableOn_Icc (a := 0) (b := ρ)).mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with R hR
    exact mul_nonneg (sq_nonneg R) (pb_nonneg hc hR.1.le (hR.2.le.trans hρ1))

lemma coord_eq (w : sphere (0 : E) 1) : SphereMomentDraft.coord 0 w = w.1 0 := by
  simp [SphereMomentDraft.coord, SphereMomentDraft.basisVec, EuclideanSpace.inner_single_left]

lemma cont_c0 : Continuous (fun w : sphere (0 : E) 1 => w.1 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp continuous_subtype_val

theorem volume_T_lt :
    (volume : Measure E).withDensity (fun x => ENNReal.ofReal (uu x ^ 6)) Tset <
      volume (Metric.ball (0 : E) r0) := by
  set σ' : Measure (sphere (0 : E) 1) := (volume : Measure E).toSphere with hσ'
  have hTm : MeasurableSet Tset := by
    have h1 : IsClosed {x : E | ‖x‖ ≤ 4 * r0} := isClosed_le continuous_norm continuous_const
    have hPc : Continuous PP := by
      have : Continuous (fun x : E => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous
      unfold PP; fun_prop
    have h2 : IsClosed {x : E | PP x ≤ t0 * Kf} := isClosed_le hPc continuous_const
    exact (h1.inter h2).measurableSet
  rw [withDensity_apply _ hTm, ← lintegral_indicator hTm]
  have hpolar := polar_le (Tset.indicator (fun x => ENNReal.ofReal (uu x ^ 6)))
  rw [finrank_E] at hpolar
  let F : sphere (0 : E) 1 → ℝ := fun w =>
    r0 ^ 3 / 3 * (1 + L2 (w.1 0) * t0 + L4 (w.1 0) * t0 ^ 2 + Eb * t0 ^ 3)
  have hFcont : Continuous F := by
    have := cont_c0
    simp only [F, L2, L4]
    fun_prop
  have hFint : Integrable F σ' :=
    hFcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hFnn : ∀ w, 0 ≤ F w := by
    intro w
    have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hc := coord_le w.1 hw
    have h2 : (w.1 0) ^ 2 ≤ 1 := by nlinarith [sq_abs (w.1 0), abs_nonneg (w.1 0)]
    have h4 : (w.1 0) ^ 4 ≤ 1 := by nlinarith [sq_nonneg (w.1 0)]
    have ht := t0_pos
    have ht' : t0 ≤ 1 / 10 ^ 24 := t0_le
    simp only [F, L2, L4]
    have hr : 0 < r0 ^ 3 / 3 := by have := r0_pos; positivity
    apply mul_nonneg hr.le
    have hL2 : -1 ≤ 4 * (3 * (w.1 0) ^ 2 - 1) / 5 := by nlinarith [sq_nonneg (w.1 0)]
    have hL4 : -4 ≤ -2 * (162 * (w.1 0) ^ 4 - 129 * (w.1 0) ^ 2 + 11) / 105 := by
      nlinarith [sq_nonneg (w.1 0)]
    have hEb : (0 : ℝ) ≤ Eb := by norm_num [Eb]
    have ht1 : t0 ≤ 1 / 100 := ht'.trans (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hL2 ht.le,
      mul_le_mul_of_nonneg_right hL4 (sq_nonneg t0), mul_nonneg hEb (pow_nonneg ht.le 3)]
  have hstep : ∀ w : sphere (0 : E) 1,
      ∫⁻ R : Ioi (0 : ℝ), Tset.indicator (fun x => ENNReal.ofReal (uu x ^ 6)) (R.1 • w.1)
        ∂(Measure.volumeIoiPow 2) ≤ ENNReal.ofReal (F w) := by
    intro w
    refine (inner_le w).trans (ENNReal.ofReal_le_ofReal ?_)
    have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hr : 0 ≤ r0 ^ 3 / 3 := by have := r0_pos; positivity
    exact mul_le_mul_of_nonneg_left (VV_le (coord_le w.1 hw)) hr
  have hout := (lintegral_mono hstep).trans
    (le_of_eq (ofReal_integral_eq_lintegral_ofReal hFint (Filter.Eventually.of_forall hFnn)).symm)
  
  have hmom := SphereMomentDraft.projectionMoments
  simp only [coord_eq] at hmom
  have hi2 : Integrable (fun w : sphere (0 : E) 1 => (w.1 0) ^ 2) σ' :=
    (cont_c0.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi4 : Integrable (fun w : sphere (0 : E) 1 => (w.1 0) ^ 4) σ' :=
    (cont_c0.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hL2, hL4⟩ := SobolevVolumeAngular.averagedCoefficients σ' (fun w => w.1 0)
    hi2 hi4 hmom.1 hmom.2
  have hiL2 : Integrable (fun w : sphere (0 : E) 1 => 4 * (3 * (w.1 0) ^ 2 - 1) / 5) σ' :=
    ((cont_c0.pow 2).const_mul 3 |>.sub continuous_const |>.const_mul 4 |>.div_const 5)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiL4 : Integrable
      (fun w : sphere (0 : E) 1 => -2 * (162 * (w.1 0) ^ 4 - 129 * (w.1 0) ^ 2 + 11) / 105) σ' := by
    have : Continuous
        (fun w : sphere (0 : E) 1 => -2 * (162 * (w.1 0) ^ 4 - 129 * (w.1 0) ^ 2 + 11) / 105) := by
      have := cont_c0; fun_prop
    exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIF : ∫ w, F w ∂σ' = r0 ^ 3 / 3 * (σ'.real univ * (1 + Eb * t0 ^ 3)
      - 4 / 525 * t0 ^ 2 * σ'.real univ) := by
    have hpt : ∀ w : sphere (0 : E) 1, F w = r0 ^ 3 / 3 * (1 + Eb * t0 ^ 3)
        + (r0 ^ 3 / 3 * t0 * (4 * (3 * (w.1 0) ^ 2 - 1) / 5)
        + r0 ^ 3 / 3 * t0 ^ 2 * (-2 * (162 * (w.1 0) ^ 4 - 129 * (w.1 0) ^ 2 + 11) / 105)) := by
      intro w; simp only [F, L2, L4]; ring
    simp_rw [hpt]
    set a := r0 ^ 3 / 3 * (1 + Eb * t0 ^ 3)
    set b := r0 ^ 3 / 3 * t0
    set c := r0 ^ 3 / 3 * t0 ^ 2
    have e1 : ∫ w : sphere (0 : E) 1, (a + (b * (4 * (3 * (w.1 0) ^ 2 - 1) / 5)
        + c * (-2 * (162 * (w.1 0) ^ 4 - 129 * (w.1 0) ^ 2 + 11) / 105))) ∂σ'
        = (∫ _w : sphere (0 : E) 1, a ∂σ') + ∫ w : sphere (0 : E) 1,
          (b * (4 * (3 * (w.1 0) ^ 2 - 1) / 5)
          + c * (-2 * (162 * (w.1 0) ^ 4 - 129 * (w.1 0) ^ 2 + 11) / 105)) ∂σ' :=
      integral_add (integrable_const a) ((hiL2.const_mul b).add (hiL4.const_mul c))
    have e2 : ∫ w : sphere (0 : E) 1, (b * (4 * (3 * (w.1 0) ^ 2 - 1) / 5)
          + c * (-2 * (162 * (w.1 0) ^ 4 - 129 * (w.1 0) ^ 2 + 11) / 105)) ∂σ'
        = (∫ w : sphere (0 : E) 1, b * (4 * (3 * (w.1 0) ^ 2 - 1) / 5) ∂σ')
          + ∫ w : sphere (0 : E) 1,
            c * (-2 * (162 * (w.1 0) ^ 4 - 129 * (w.1 0) ^ 2 + 11) / 105) ∂σ' :=
      integral_add (hiL2.const_mul b) (hiL4.const_mul c)
    rw [e1, e2, integral_const, smul_eq_mul, integral_const_mul b, integral_const_mul c, hL2, hL4]
    simp only [a, b, c]
    ring
  
  have hball_pos : 0 < (volume : Measure E).real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hσreal : σ'.real univ = 3 * (volume : Measure E).real (ball (0 : E) 1) := by
    rw [hσ', Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
    norm_num
  have hball : volume (ball (0 : E) r0) = ENNReal.ofReal (r0 ^ 3 / 3 * σ'.real univ) := by
    rw [Measure.addHaar_ball_of_pos _ _ r0_pos, finrank_euclideanSpace_fin, hσreal,
      ← ofReal_measureReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by have := r0_pos; positivity)]
    congr 1
    ring
  have hσpos : 0 < σ'.real univ := by rw [hσreal]; positivity
  rw [hball]
  refine lt_of_le_of_lt (hpolar.trans hout) ?_
  rw [hIF, ENNReal.ofReal_lt_ofReal_iff (by have := r0_pos; positivity)]
  have hr : 0 < r0 ^ 3 / 3 := by have := r0_pos; positivity
  apply mul_lt_mul_of_pos_left _ hr
  have hnum : Eb * t0 ^ 3 < 4 / 525 * t0 ^ 2 := by norm_num [Eb, t0, r0]
  nlinarith

end SobolevVolumeBall
noncomputable section
open MeasureTheory Set Metric
namespace SobolevVolumeBall

lemma x0_sq_le (x : E) : (x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := PiLp.norm_apply_le x 0
  rw [Real.norm_eq_abs] at h
  have := sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)
  exact this

def Ps (s A : ℝ) : ℝ := 1 + 4 * A / 3 + 6 * A ^ 2 / 5 - 8 * (3 * s ^ 2 + 2 * s * A) / 45
def PA (s A : ℝ) : ℝ := 4 * s / 3 + 12 * s * A / 5 - 8 * s ^ 2 / 45
def Gq (s A : ℝ) : ℝ := 4 * s * Ps s A ^ 2 + 8 * A * Ps s A * PA s A + (2 * s + 2 * A) * PA s A ^ 2

lemma P_lower (x : E) (hs : ‖x‖ ^ 2 ≤ 1 / 100) : ‖x‖ ^ 2 / 2 ≤ PP x := by
  have h0 := x0_sq_le x
  unfold PP
  set s := ‖x‖ ^ 2 with hsdef
  set A := (3 * (x 0) ^ 2 - s) / 2 with hA
  have hs0 : 0 ≤ s := by positivity
  have hx0 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
  have hA1 : -s / 2 ≤ A := by rw [hA]; linarith
  have hA2 : A ≤ s := by rw [hA]; linarith
  have hb : 0 ≤ 1 / 2 + 4 * A / 3 + 6 * A ^ 2 / 5 - 8 * s * (s + A) / 45 := by
    nlinarith [sq_nonneg A, mul_nonneg hs0 hs0]
  nlinarith [mul_nonneg hs0 hb]

lemma u_lower (x : E) (hs : ‖x‖ ^ 2 ≤ 1 / 100) : 1 / 2 ≤ uu x := by
  have h0 := x0_sq_le x
  unfold uu
  have hs0 : 0 ≤ ‖x‖ ^ 2 := by positivity
  nlinarith [pow_nonneg hs0 3, sq_nonneg (x 0)]

set_option maxHeartbeats 1000000 in
lemma grad_bound (x : E) (hs : ‖x‖ ^ 2 ≤ 16 * t0) :
    Gq (‖x‖ ^ 2) ((3 * (x 0) ^ 2 - ‖x‖ ^ 2) / 2)
      ≤ 4 * uu x ^ 4 * PP x * (1 + 4 * 10 ^ 7 * t0 ^ 3) := by
  have ht := t0_pos
  have ht' := t0_le
  have hs1 : ‖x‖ ^ 2 ≤ 1 / 100 := hs.trans (by nlinarith)
  have hPl := P_lower x hs1
  have hul := u_lower x hs1
  have h0 := x0_sq_le x
  unfold uu PP at *
  unfold Gq Ps PA
  set s := ‖x‖ ^ 2 with hsdef
  set A := (3 * (x 0) ^ 2 - s) / 2 with hA
  have hs0 : 0 ≤ s := by positivity
  have hA1 : -s / 2 ≤ A := by rw [hA]; nlinarith [sq_nonneg (x 0)]
  have hA2 : A ≤ s := by rw [hA]; linarith
  obtain ⟨a, ha, hsa⟩ : ∃ a : ℝ, |a| ≤ 1 ∧ s * a = A := by
    rcases eq_or_lt_of_le hs0 with h | h
    · refine ⟨0, by simp, ?_⟩
      rw [← h] at hA1 hA2 ⊢; linarith
    · refine ⟨A / s, ?_, by field_simp⟩
      rw [abs_le]; constructor
      · rw [le_div_iff₀ h]; linarith
      · rw [div_le_iff₀ h]; linarith
  have hsabs : |s| ≤ 1 := by rw [abs_of_nonneg hs0]; linarith
  have hD := SobolevVolumeBarrier.invariantDefect s a hsabs ha
  dsimp only at hD
  rw [hsa] at hD
  have hD' := (abs_le.mp hD).2
  set P := s + 4 * s * A / 3 + 6 * s * A ^ 2 / 5 - 8 * s ^ 2 * (s + A) / 45 with hP
  set u := 1 + A + s ^ 3 with hu
  have hu4 : 1 / 16 ≤ u ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 / 2) hul 4
    norm_num at this ⊢; linarith
  have hs3 : s ^ 3 ≤ 4096 * t0 ^ 3 := by
    have := pow_le_pow_left₀ hs0 hs 3
    rw [mul_pow] at this; norm_num at this; linarith
  have hP0 : 0 ≤ P := by linarith
  have h1 : 1105 * s ^ 4 ≤ 1105 * s * (4096 * t0 ^ 3) := by
    have : s ^ 4 = s * s ^ 3 := by ring
    rw [this]; nlinarith [mul_le_mul_of_nonneg_left hs3 hs0]
  have hT : 0 ≤ t0 ^ 3 := pow_nonneg ht.le 3
  have h2 : 4 * (1 / 16) * (s / 2) * (4 * 10 ^ 7 * t0 ^ 3) ≤ 4 * u ^ 4 * P * (4 * 10 ^ 7 * t0 ^ 3) := by
    have hk : 0 ≤ 4 * 10 ^ 7 * t0 ^ 3 := mul_nonneg (by norm_num) hT
    apply mul_le_mul_of_nonneg_right _ hk
    apply mul_le_mul (by linarith) hPl (by linarith) (by positivity)
  have hst : 0 ≤ s * t0 ^ 3 := mul_nonneg hs0 hT
  linarith

lemma cs3 (a0 a1 a2 v0 v1 v2 : ℝ) :
    (a0 * v0 + a1 * v1 + a2 * v2) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2) := by
  nlinarith [sq_nonneg (a0 * v1 - a1 * v0), sq_nonneg (a0 * v2 - a2 * v0),
    sq_nonneg (a1 * v2 - a2 * v1)]

lemma dir_bound (x v : E) (p q : ℝ) :
    (p * (2 * inner ℝ x v) + q * (3 * (x 0) * (v 0) - inner ℝ x v)) ^ 2 ≤
      (4 * ‖x‖ ^ 2 * p ^ 2 + 8 * ((3 * (x 0) ^ 2 - ‖x‖ ^ 2) / 2) * p * q
        + (2 * ‖x‖ ^ 2 + 2 * ((3 * (x 0) ^ 2 - ‖x‖ ^ 2) / 2)) * q ^ 2) * ‖v‖ ^ 2 := by
  have hx : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hv : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hi : inner ℝ x v = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [hx, hv, hi]
  have := cs3 ((2 * p + 2 * q) * x 0) ((2 * p - q) * x 1) ((2 * p - q) * x 2) (v 0) (v 1) (v 2)
  calc _ = (((2 * p + 2 * q) * x 0) * v 0 + ((2 * p - q) * x 1) * v 1
          + ((2 * p - q) * x 2) * v 2) ^ 2 := by ring
    _ ≤ _ := this
    _ = _ := by ring

end SobolevVolumeBall

noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open scoped Topology ENNReal NNReal ContDiff Manifold Bundle

universe u
namespace Mo396410Lift

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev I := 𝓘(ℝ, E)

def L : Type u := ULift.{u} E

instance : TopologicalSpace L := inferInstanceAs (TopologicalSpace (ULift.{u} E))

def hL : L ≃ₜ E := Homeomorph.ulift

def up (y : E) : L := ULift.up y
def down (x : L) : E := ULift.down x

@[simp] lemma down_up (y : E) : down (up y) = y := rfl
@[simp] lemma up_down (x : L) : up (down x) = x := rfl
lemma hL_apply (x : L) : hL x = down x := rfl
lemma hL_symm_apply (y : E) : hL.symm y = up y := rfl
lemma coe_hL : (hL : L → E) = down := rfl
lemma coe_hL_symm : (hL.symm : E → L) = up := rfl

lemma continuous_down : Continuous down := hL.continuous
lemma continuous_up : Continuous up := hL.symm.continuous

def φ : OpenPartialHomeomorph L E := hL.toOpenPartialHomeomorph

lemma φ_source : φ.source = univ := by simp [φ]
lemma φ_target : φ.target = univ := by simp [φ]
lemma coe_φ : (φ : L → E) = down := rfl
lemma coe_φ_symm : (φ.symm : E → L) = up := rfl

instance : ChartedSpace E L := φ.singletonChartedSpace φ_source

lemma chartAt_L (x : L) : chartAt E x = φ := rfl

instance : HasGroupoid L (contDiffGroupoid ∞ I) := φ.singleton_hasGroupoid φ_source _
instance : IsManifold I ∞ L := IsManifold.mk' I ∞ L

instance : T3Space L := hL.isEmbedding.t3Space
instance : SecondCountableTopology L := hL.secondCountableTopology
instance : NoncompactSpace L := hL.symm.isClosedEmbedding.noncompactSpace
instance : MeasurableSpace L := borel L
instance : BorelSpace L := ⟨rfl⟩

lemma extChartAt_L (x : L) : (extChartAt I x : L → E) = down := by
  rw [extChartAt_coe, chartAt_L]; rfl
lemma extChartAt_L_symm (x : L) : ((extChartAt I x).symm : E → L) = up := by
  rw [extChartAt_coe_symm, chartAt_L]; rfl

lemma contMDiff_down : ContMDiff I I ∞ down := by
  have h := contMDiffOn_chart (I := I) (n := ∞) (x := (up 0 : L))
  rw [chartAt_L, φ_source, contMDiffOn_univ] at h
  exact h
lemma contMDiff_up : ContMDiff I I ∞ up := by
  have h := contMDiffOn_chart_symm (I := I) (n := ∞) (x := (up 0 : L))
  rw [chartAt_L, φ_target, contMDiffOn_univ] at h
  exact h

lemma contMDiff_iff_L (f : L → ℝ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ f ↔ ContDiff ℝ ∞ (fun y => f (up y)) := by
  constructor
  · intro h
    exact contMDiff_iff_contDiff.mp (h.comp contMDiff_up)
  · intro h
    have := (contMDiff_iff_contDiff.mpr h).comp contMDiff_down
    exact this

lemma written_fun (f : L → ℝ) (x : L) :
    writtenInExtChartAt I 𝓘(ℝ, ℝ) x f = fun y => f (up y) := by
  funext y
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_L_symm,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]

lemma mfderiv_L (f : L → ℝ) (x : L) :
    mfderiv I 𝓘(ℝ, ℝ) f x = fderiv ℝ (fun y => f (up y)) (down x) := by
  by_cases hd : DifferentiableAt ℝ (fun y => f (up y)) (down x)
  · have hm : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
      rw [mdifferentiableAt_iff]
      refine ⟨?_, ?_⟩
      · have : f = (fun y => f (up y)) ∘ down := rfl
        rw [this]
        exact hd.continuousAt.comp continuous_down.continuousAt
      · rw [written_fun, extChartAt_L]
        simp only [modelWithCornersSelf_coe, range_id]
        exact hd.differentiableWithinAt
    rw [hm.mfderiv, written_fun, extChartAt_L]
    simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    try rfl
  · have hm : ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
      intro hm
      rw [mdifferentiableAt_iff, written_fun, extChartAt_L] at hm
      simp only [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hm
      exact hd hm.2
    rw [mfderiv_zero_of_not_mdifferentiableAt hm, fderiv_zero_of_not_differentiableAt hd]
    try rfl

lemma written_path (γ : ℝ → L) (t : ℝ) :
    writtenInExtChartAt 𝓘(ℝ, ℝ) I t γ = fun s => down (γ s) := by
  funext s
  simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_L,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]

lemma mfderivWithin_path (γ : ℝ → L) (a b : ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (t : ℝ) (ht : t ∈ Icc a b) :
    (show E from mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t 1) =
      derivWithin (fun s => down (γ s)) (Icc a b) t := by
  have hm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Icc a b) t :=
    (hγ t ht).mdifferentiableWithinAt one_ne_zero
  rw [hm.mfderivWithin, written_path]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    preimage_id_eq, id_eq, modelWithCornersSelf_coe, range_id, inter_univ]
  rfl

lemma contDiffOn_path (γ : ℝ → L) (a b : ℝ) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (fun s => down (γ s)) (Icc a b) :=
  contMDiffOn_iff_contDiffOn.mp ((contMDiff_down.of_le (by simp)).comp_contMDiffOn hγ)

lemma mfderiv_up (y : E) : mfderiv I I up y = ContinuousLinearMap.id ℝ E := by
  have hm : MDifferentiableAt I I up y := contMDiff_up.mdifferentiableAt (by simp)
  rw [hm.mfderiv]
  have hw : writtenInExtChartAt I I y up = id := by
    funext z
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_L,
      extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq]
    rfl
  rw [hw]
  simp only [extChartAt_model_space_eq_id, modelWithCornersSelf_coe, range_id, fderivWithin_univ,
    fderiv_id]
  try rfl

end Mo396410Lift
noncomputable section
open Set Filter MeasureTheory Manifold Bundle Bornology
open scoped Topology ENNReal NNReal ContDiff Manifold Bundle

namespace Mo396410Lift

abbrev uL (x : L.{u}) : ℝ := SobolevVolumeBundle.factor (down x)

lemma uL_lower (x : L.{u}) : 1 / 2 ≤ uL x := SobolevVolumeBundle.factor_lower _

lemma achart_eq (b b' : L.{u}) : achart E b = achart E b' := Subtype.ext rfl

lemma symmL_L (b b' : L.{u}) :
    (trivializationAt E (TangentSpace I) b).symmL ℝ b' = (1 : E →L[ℝ] E) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (by rw [chartAt_L, φ_source]; trivial),
    achart_eq b b']
  refine ContinuousLinearMap.ext fun v => ?_
  exact (tangentBundleCore I L).coordChange_self (achart E b') b'
    (by rw [tangentBundleCore_baseSet]; exact mem_achart_source E b') v

lemma triv_baseSet (b b' : L.{u}) : b' ∈ (trivializationAt E (TangentSpace I) b).baseSet := by
  rw [show (trivializationAt E (TangentSpace I) b).baseSet = (chartAt E b).source from rfl,
    chartAt_L, φ_source]
  trivial

lemma symm_L (b b' : L.{u}) (v : E) :
    (trivializationAt E (TangentSpace I) b).symm b' v = v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (triv_baseSet b b') v, symmL_L]
  rfl

lemma iE_symm (v w : E) : innerSL ℝ v w = innerSL ℝ w v := by
  rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

lemma iE_pos (v : E) (hv : v ≠ 0) : 0 < innerSL ℝ v v := by
  rw [innerSL_apply_apply]; exact real_inner_self_pos.2 hv

set_option synthInstance.maxHeartbeats 400000 in

def base : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : L.{u} → Type) where
  inner _ := (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ)
  symm _ v w := iE_symm v w
  pos _ v hv := iE_pos v hv
  isVonNBounded _ := by
    change IsVonNBounded ℝ {v : E | innerSL ℝ v v < 1}
    have : Metric.ball (0 : E) 1 = {v : E | innerSL ℝ v v < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, mem_setOf_eq, innerSL_apply_apply,
        real_inner_self_eq_norm_sq]
      constructor
      · intro h; nlinarith [norm_nonneg v]
      · intro h; nlinarith [norm_nonneg v]
    rw [← this]
    exact NormedSpace.isVonNBounded_ball ℝ E 1
  contMDiff := by
    intro x
    refine (contMDiffAt_section x).2 ?_
    convert! contMDiffAt_const (c := innerSL ℝ (E := E))
    ext v w
    rw [hom_trivializationAt_apply]
    dsimp only
    erw [inCoordinates_apply_eq₂ (triv_baseSet _ _) (triv_baseSet _ _) (by simp)]
    simp only [symm_L]
    simp
    try rfl

set_option synthInstance.maxHeartbeats 400000 in

def gL : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : L.{u} → Type) where
  inner x := (uL x ^ 4) • (base.{u}).inner x
  symm x v w := by
    show uL x ^ 4 * innerSL ℝ (E := E) v w = uL x ^ 4 * innerSL ℝ (E := E) w v
    exact congrArg (fun t => uL x ^ 4 * t) (iE_symm v w)
  pos x v hv := by
    show 0 < uL x ^ 4 * innerSL ℝ (E := E) v v
    exact mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) (uL_lower x)) _) (iE_pos v hv)
  isVonNBounded x := by
    change IsVonNBounded ℝ {v : E | uL x ^ 4 * innerSL ℝ v v < 1}
    apply (NormedSpace.isVonNBounded_ball ℝ E 4).subset
    intro v hv
    change uL x ^ 4 * innerSL ℝ v v < 1 at hv
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hv
    rw [Metric.mem_ball, dist_zero_right]
    by_contra! h
    have lower : (1 : ℝ) ≤ uL x ^ 4 * ‖v‖ ^ 2 := calc
      1 = (1/2 : ℝ)^4 * 4^2 := by norm_num
      _ ≤ uL x ^ 4 * ‖v‖ ^ 2 := by
        have hx := uL_lower x
        gcongr
    exact (not_lt_of_ge lower) hv
  contMDiff := by
    have h : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : L.{u} => uL x ^ 4) :=
      (contMDiff_iff_L _).mpr (SobolevVolumeBundle.smoothFactor.pow 4)
    exact h.smul_section ((base.{u}).contMDiff.of_le le_rfl)

lemma gL_inner (x : L.{u}) (v w : E) : gL.inner x v w = uL x ^ 4 * @inner ℝ E _ v w := by
  show uL x ^ 4 * innerSL ℝ (E := E) v w = _
  rw [innerSL_apply_apply]

def nE (v : E) : ℝ := ‖v‖

lemma nE_nonneg (v : E) : 0 ≤ nE v := norm_nonneg v

instance : RiemannianBundle (TangentSpace I : L.{u} → Type) := ⟨gL.toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle I ∞ E (fun x : L.{u} => TangentSpace I x) :=
  ⟨⟨gL.inner, gL.contMDiff, fun _ _ _ => rfl⟩⟩

instance : IsContinuousRiemannianBundle E (fun x : L.{u} => TangentSpace I x) :=
  ⟨⟨gL.inner, gL.contMDiff.continuous, fun _ _ _ => rfl⟩⟩

def uL0 : UniformSpace L.{u} := (PseudoEMetricSpace.ofRiemannianMetric I L.{u}).toUniformSpace

instance instEMetricL : EMetricSpace L.{u} where
  edist := riemannianEDist I
  edist_self _ := riemannianEDist_self
  edist_comm _ _ := riemannianEDist_comm
  edist_triangle _ _ _ := riemannianEDist_triangle
  toUniformSpace :=
    { toTopologicalSpace := instTopologicalSpaceL
      uniformity := uL0.uniformity
      symm := uL0.symm
      comp := uL0.comp
      nhds_eq_comap_uniformity := uL0.nhds_eq_comap_uniformity }
  uniformity_edist := (PseudoEMetricSpace.ofRiemannianMetric I L.{u}).uniformity_edist
  eq_of_edist_eq_zero := (EMetricSpace.ofRiemannianMetric I L.{u}).eq_of_edist_eq_zero

lemma isRiemannian : IsRiemannianManifold I L.{u} := ⟨fun _ _ => rfl⟩

lemma gL_self (p : L.{u}) (z : E) : Real.sqrt (gL.inner p z z) = uL p ^ 2 * nE z := by
  rw [gL_inner, real_inner_self_eq_norm_sq]
  change Real.sqrt (uL p ^ 4 * nE z ^ 2) = _
  rw [show uL p ^ 4 * nE z ^ 2 = (uL p ^ 2 * nE z) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (by positivity) (nE_nonneg z))]

lemma norm_tangent (p : L.{u}) (v : TangentSpace I p) : ‖v‖ = uL p ^ 2 * nE v := by
  rw [norm_eq_sqrt_real_inner]
  exact gL_self p v

lemma model_le (p : L.{u}) (v : TangentSpace I p) : nE v ≤ 4 * ‖v‖ := by
  rw [norm_tangent]
  have hu := uL_lower p
  have h0 : 0 ≤ nE v := nE_nonneg v
  have : 1 ≤ 4 * uL p ^ 2 := by nlinarith
  nlinarith

lemma seg_bound (γ : ℝ → L.{u}) (a b : ℝ) (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) :
    edist (down (γ a)) (down (γ b)) ≤ 4 * pathELength I γ a b := by
  let f : ℝ → E := fun t => down (γ t)
  have hf : ContDiffOn ℝ 1 f (Icc a b) := contDiffOn_path γ a b hγ
  have h := enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hf hab
  rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ (by norm_num)]
  rw [edist_comm, edist_eq_enorm_sub]
  refine h.trans (setLIntegral_mono' measurableSet_Icc fun t ht => ?_)
  have hv := mfderivWithin_path γ a b hγ t ht
  have e1 : ‖derivWithin f (Icc a b) t‖ₑ =
      ENNReal.ofReal (nE (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t 1)) := by
    rw [← ofReal_norm]; exact congrArg (fun z => ENNReal.ofReal (nE z)) hv.symm
  have e2 : (4 : ℝ≥0∞) * ‖mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t 1‖ₑ =
      ENNReal.ofReal (4 * ‖mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc a b) t 1‖) := by
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_norm, ENNReal.ofReal_ofNat]
  rw [e1, e2]
  exact ENNReal.ofReal_le_ofReal (model_le _ _)

lemma global_lower (x y : L.{u}) : edist (hL x) (hL y) ≤ 4 * edist x y := by
  change edist (down x) (down y) ≤ 4 * riemannianEDist I x y
  apply (ENNReal.div_le_iff' (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  by_contra! h
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt h
  have he := seg_bound γ 0 1 zero_le_one hγ
  rw [h0, h1] at he
  exact (not_lt_of_ge ((ENNReal.div_le_iff' (by norm_num) (by norm_num)).mpr he)) hlen

instance : CompleteSpace L.{u} := by
  apply EMetric.complete_of_cauchySeq_tendsto
  intro v hv
  have hf : LipschitzWith 4 hL := fun x y => by
    have := global_lower x y
    simpa using this
  have hw : CauchySeq (hL ∘ v) := by
    simpa only [CauchySeq, Filter.map_map] using
      (show Cauchy (Filter.map v atTop) from hv).map hf.uniformContinuous
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hw
  exact ⟨hL.symm w, (hL.symm.continuous.tendsto w).comp hw⟩

end Mo396410Lift
noncomputable section
open Set Filter MeasureTheory Manifold Bundle
open scoped Topology ENNReal NNReal ContDiff Manifold Bundle

namespace Mo396410Lift

abbrev u (x : E) : ℝ := SobolevVolumeBundle.factor x

def dvE : Measure E := (volume : Measure E).withDensity (fun y => ENNReal.ofReal (u y ^ 6))

def dvL : Measure L.{u} := Measure.map up dvE

lemma measurableEmbedding_up : MeasurableEmbedding (up : E → L.{u}) := hL.symm.measurableEmbedding
lemma measurable_down : Measurable (down : L.{u} → E) := hL.measurable

lemma volume_charts : OMA.S_mo_396410.HasRiemannianVolume gL.{u} dvL := by
  intro x
  simp only [chartAt_L, φ_source, φ_target, Measure.restrict_univ, mfderivWithin_univ, coe_φ_symm,
    coe_φ, mfderiv_up, ContinuousLinearMap.id_apply]
  rw [dvL, Measure.map_map measurable_down measurableEmbedding_up.measurable]
  have hid : (down ∘ up : E → E) = id := rfl
  rw [hid, Measure.map_id, dvE]
  congr 1
  funext y
  congr 1
  rw [← SobolevVolumeMilestone.chartDensity (u y)]
  congr 2
  ext i j
  change Matrix.diagonal (fun _ : Fin 3 => u y ^ 4) i j =
    gL.inner (up y) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [gL_inner]
  change _ = u y ^ 4 * _
  by_cases h : i = j
  · subst j
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply]
  · simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, Matrix.diagonal_apply, h,
      Ne.symm h]

lemma gradient_L (f : L.{u} → ℝ) (x : L.{u}) :
    OMA.S_mo_396410.gradientNormSquared gL f x =
      ‖fderiv ℝ (fun y => f (up y)) (down x)‖ ^ 2 / uL x ^ 4 := by
  let w := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y => f (up y)) (down x))
  have hw : ‖w‖ = ‖fderiv ℝ (fun y => f (up y)) (down x)‖ :=
    (InnerProductSpace.toDual ℝ E).symm.norm_map _
  rw [← hw]
  apply SobolevVolumeMilestone.gradientInChart gL f x (uL x)
    (lt_of_lt_of_le (by norm_num) (uL_lower x)) w (Equiv.refl E)
  · have hgE : ∀ z : E, gL.inner x z z = uL x ^ 4 * ‖(Equiv.refl E) z‖ ^ 2 := by
      intro z; rw [gL_inner, real_inner_self_eq_norm_sq]; rfl
    intro v
    exact hgE v
  · intro v
    rw [mfderiv_L]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (show E from v))
      (y := fderiv ℝ (fun y => f (up y)) (down x))).symm

lemma sobolev_L (C : ℝ) (hC : 0 ≤ C) (hE : OMA.S_mo_396410.EuclideanSobolevInequality 3 C) :
    OMA.S_mo_396410.SobolevInequality 3 C dvL.{u}
      (fun f => ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f)
      (OMA.S_mo_396410.gradientNormSquared gL) := by
  intro f hf
  obtain ⟨hf, hc⟩ := hf
  have hF : ContDiff ℝ ∞ (fun y => f (up y)) := (contMDiff_iff_L f).mp hf
  have hcF : HasCompactSupport (fun y => f (up y)) := hc.comp_homeomorph hL.symm
  have key := SobolevVolumeTransfer.transfer u SobolevVolumeBundle.smoothFactor
    (fun y => lt_of_lt_of_le (by norm_num) (SobolevVolumeBundle.factor_lower y)) C hC hE
    (fun F y => ‖fderiv ℝ F y‖ ^ 2 / u y ^ 4) (fun _ _ => rfl)
    (fun F hF hc => SobolevVolumeEnergy.energy F hF hc)
    (fun y => f (up y)) ⟨contMDiff_iff_contDiff.mpr hF, hcF⟩
  rw [dvL, measurableEmbedding_up.integral_map, measurableEmbedding_up.integral_map]
  have h2 : (fun y => OMA.S_mo_396410.gradientNormSquared gL f (up y)) =
      fun y => ‖fderiv ℝ (fun z => f (up z)) y‖ ^ 2 / u y ^ 4 :=
    funext fun y => gradient_L f (up y)
  rw [h2]
  exact key

lemma PP_contDiff : ContDiff ℝ 1 SobolevVolumeBall.PP := by
  have hn : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hc : ContDiff ℝ 1 (fun x : E => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  unfold SobolevVolumeBall.PP
  exact ((hn.add (((contDiff_const.mul hn).mul (((contDiff_const.mul (hc.pow 2)).sub hn).div_const 2)).div_const 3)).add
    (((contDiff_const.mul hn).mul ((((contDiff_const.mul (hc.pow 2)).sub hn).div_const 2).pow 2)).div_const 5)).sub
    (((contDiff_const.mul (hn.pow 2)).mul (hn.add (((contDiff_const.mul (hc.pow 2)).sub hn).div_const 2))).div_const 45)

theorem ball_sub_L (x : L.{u})
    (hx : riemannianEDist I (up 0 : L.{u}) x < ENNReal.ofReal SobolevVolumeBall.r0) :
    down x ∈ SobolevVolumeBall.Tset := by
  have hr0 := SobolevVolumeBall.r0_pos
  have ht0 := SobolevVolumeBall.t0_pos
  have ht0' := SobolevVolumeBall.t0_le
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hx
  let f : ℝ → E := fun t => down (γ t)
  have hf : ContDiffOn ℝ 1 f (Icc 0 1) := contDiffOn_path γ 0 1 hγ
  have hf0 : f 0 = 0 := by show down (γ 0) = 0; rw [h0]; rfl
  have hf1 : f 1 = down x := by show down (γ 1) = _; rw [h1]
  
  have hconf : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ < 4 * SobolevVolumeBall.r0 := by
    intro τ hτ
    have hb := seg_bound γ 0 τ hτ.1 (hγ.mono (Icc_subset_Icc le_rfl hτ.2))
    have hm : pathELength I γ 0 τ ≤ pathELength I γ 0 1 := pathELength_mono le_rfl hτ.2
    have he : edist (down (γ 0)) (down (γ τ)) = ENNReal.ofReal ‖f τ‖ := by
      change edist (f 0) (f τ) = _
      rw [hf0, edist_comm, edist_zero_right, ofReal_norm]
    have hlt : ENNReal.ofReal ‖f τ‖ < ENNReal.ofReal (4 * SobolevVolumeBall.r0) := by
      rw [← he]
      calc _ ≤ 4 * pathELength I γ 0 τ := hb
        _ ≤ 4 * pathELength I γ 0 1 := by gcongr
        _ < 4 * ENNReal.ofReal SobolevVolumeBall.r0 :=
          (ENNReal.mul_lt_mul_iff_right (by norm_num) (by norm_num)).mpr hlen
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
  have hsmall : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ^ 2 ≤ 16 * SobolevVolumeBall.t0 := by
    intro τ hτ
    have h := hconf τ hτ
    have hn := norm_nonneg (f τ)
    unfold SobolevVolumeBall.t0
    nlinarith
  have hs100 : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ^ 2 ≤ 1 / 100 := fun τ hτ =>
    (hsmall τ hτ).trans (by linarith)
  
  set δ : ℝ := SobolevVolumeBall.t0 ^ 8 with hδ
  have hδ0 : 0 < δ := by positivity
  set K : ℝ := 1 + 2 * 10 ^ 7 * SobolevVolumeBall.t0 ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < SobolevVolumeBall.PP (f τ) + δ := by
    intro τ hτ
    have := SobolevVolumeBall.P_lower (f τ) (hs100 τ hτ)
    have : 0 ≤ ‖f τ‖ ^ 2 := sq_nonneg _
    linarith
  let F : ℝ → ℝ := fun τ => Real.sqrt (SobolevVolumeBall.PP (f τ) + δ)
  have hFcd : ContDiffOn ℝ 1 F (Icc 0 1) := by
    intro τ hτ
    exact ((PP_contDiff.comp_contDiffOn hf).add contDiffOn_const τ hτ).sqrt (ne_of_gt (hpos τ hτ))
  have hbound : ∀ τ ∈ Icc (0 : ℝ) 1, ‖derivWithin F (Icc 0 1) τ‖ₑ ≤
      ((Real.toNNReal K : ℝ≥0) : ℝ≥0∞) * ‖mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) τ 1‖ₑ := by
    intro τ hτ
    set x := f τ with hxdef
    set f' := derivWithin f (Icc 0 1) τ with hf'
    have hfd : HasDerivWithinAt f f' (Icc 0 1) τ :=
      ((hf.differentiableOn one_ne_zero) τ hτ).hasDerivWithinAt
    have hs := hfd.norm_sq
    have hc : HasDerivWithinAt (fun t => f t 0) (f' 0) (Icc 0 1) τ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt τ hfd
    have hA := (((hc.pow 2).const_mul 3).sub hs).div_const 2
    set s := ‖x‖ ^ 2 with hsdef
    set A := (3 * (x 0) ^ 2 - s) / 2 with hAdef
    have hP : HasDerivWithinAt (fun t => SobolevVolumeBall.PP (f t))
        (SobolevVolumeBall.Ps s A * (2 * inner ℝ x f')
          + SobolevVolumeBall.PA s A * (3 * (x 0) * (f' 0) - inner ℝ x f')) (Icc 0 1) τ := by
      have h := ((hs.add (((hs.const_mul 4).mul hA).div_const 3)).add
        (((hs.const_mul 6).mul (hA.pow 2)).div_const 5)).sub
        ((((hs.pow 2).const_mul 8).mul (hs.add hA)).div_const 45)
      unfold SobolevVolumeBall.PP
      refine h.congr_deriv ?_
      simp only [SobolevVolumeBall.Ps, SobolevVolumeBall.PA, hsdef, hAdef, hxdef]
      norm_num
      ring
    have hF := (hP.add_const δ).sqrt (ne_of_gt (hpos τ hτ))
    rw [hF.derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)]
    let v := (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) τ) (1 : ℝ)
    have hv : (show E from v) = f' := mfderivWithin_path γ 0 1 hγ τ hτ
    have hvn : ‖v‖ = u x ^ 2 * ‖f'‖ := by
      rw [norm_tangent]
      exact congrArg (fun z => u x ^ 2 * nE z) hv
    change _ ≤ _ * ‖v‖ₑ
    rw [Real.enorm_eq_ofReal_abs, ← ofReal_norm, hvn]
    change ENNReal.ofReal _ ≤ ENNReal.ofReal K * _
    rw [← ENNReal.ofReal_mul hK0]
    apply ENNReal.ofReal_le_ofReal
    
    set Q := SobolevVolumeBall.PP x + δ with hQ
    have hQ0 : 0 < Q := hpos τ hτ
    set D := SobolevVolumeBall.Ps s A * (2 * inner ℝ x f')
          + SobolevVolumeBall.PA s A * (3 * (x 0) * (f' 0) - inner ℝ x f') with hD
    have hcs := SobolevVolumeBall.dir_bound x f' (SobolevVolumeBall.Ps s A) (SobolevVolumeBall.PA s A)
    have hgb := SobolevVolumeBall.grad_bound x (hsmall τ hτ)
    have huu : SobolevVolumeBall.uu x = u x := rfl
    rw [huu] at hgb
    have hPl := SobolevVolumeBall.P_lower x (hs100 τ hτ)
    have hP0 : 0 ≤ SobolevVolumeBall.PP x := le_trans (by positivity) hPl
    have hk : 1 + 4 * 10 ^ 7 * SobolevVolumeBall.t0 ^ 3 ≤ K ^ 2 := by
      rw [hK]; nlinarith [pow_nonneg ht0.le 3]
    have hD2 : D ^ 2 ≤ (K * (u x ^ 2 * ‖f'‖)) ^ 2 * (4 * Q) := by
      have e1 : D ^ 2 ≤ SobolevVolumeBall.Gq s A * ‖f'‖ ^ 2 := hcs
      have e2 : SobolevVolumeBall.Gq s A * ‖f'‖ ^ 2 ≤
          4 * u x ^ 4 * SobolevVolumeBall.PP x * (1 + 4 * 10 ^ 7 * SobolevVolumeBall.t0 ^ 3)
            * ‖f'‖ ^ 2 := mul_le_mul_of_nonneg_right hgb (sq_nonneg _)
      have e3 : SobolevVolumeBall.PP x * (1 + 4 * 10 ^ 7 * SobolevVolumeBall.t0 ^ 3) ≤ Q * K ^ 2 :=
        calc _ ≤ SobolevVolumeBall.PP x * K ^ 2 := mul_le_mul_of_nonneg_left hk hP0
          _ ≤ Q * K ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have e4 : 0 ≤ 4 * u x ^ 4 * ‖f'‖ ^ 2 := by positivity
      have e5 := mul_le_mul_of_nonneg_left e3 e4
      calc D ^ 2 ≤ _ := e1.trans e2
        _ = 4 * u x ^ 4 * ‖f'‖ ^ 2 * (SobolevVolumeBall.PP x
              * (1 + 4 * 10 ^ 7 * SobolevVolumeBall.t0 ^ 3)) := by ring
        _ ≤ 4 * u x ^ 4 * ‖f'‖ ^ 2 * (Q * K ^ 2) := e5
        _ = _ := by ring
    have hsq : (D / (2 * Real.sqrt Q)) ^ 2 ≤ (K * (u x ^ 2 * ‖f'‖)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hQ0.le, div_le_iff₀ (by positivity)]
      nlinarith [hD2]
    have hR : 0 ≤ K * (u x ^ 2 * ‖f'‖) := by positivity
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt ((D / (2 * Real.sqrt Q)) ^ 2) ≤ Real.sqrt ((K * (u x ^ 2 * ‖f'‖)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = _ := Real.sqrt_sq hR
  have hend := SobolevVolumePath.endpoint I γ F 0 1 zero_le_one (Real.toNNReal K) hFcd hbound
  have hF0 : F 0 = SobolevVolumeBall.t0 ^ 4 := by
    simp only [F, hf0]
    have : SobolevVolumeBall.PP 0 = 0 := by simp [SobolevVolumeBall.PP]
    rw [this, zero_add, hδ, show SobolevVolumeBall.t0 ^ 8 = (SobolevVolumeBall.t0 ^ 4) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hlt : |F 1 - F 0| < K * SobolevVolumeBall.r0 := by
    have h2 : ‖F 1 - F 0‖ₑ < ENNReal.ofReal (K * SobolevVolumeBall.r0) := by
      refine lt_of_le_of_lt hend ?_
      rw [ENNReal.ofReal_mul hK0]
      change ENNReal.ofReal K * _ < _
      exact (ENNReal.mul_lt_mul_iff_right (by simp; positivity) ENNReal.ofReal_ne_top).mpr hlen
    rw [Real.enorm_eq_ofReal_abs] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h2
  have hF1 : Real.sqrt (SobolevVolumeBall.PP (down x) + δ)
      < SobolevVolumeBall.t0 ^ 4 + K * SobolevVolumeBall.r0 := by
    have := (abs_lt.mp hlt).2
    rw [hF0] at this
    have e : F 1 = Real.sqrt (SobolevVolumeBall.PP (down x) + δ) := by simp only [F, hf1]
    linarith
  have hQ1 := hpos 1 ⟨zero_le_one, le_rfl⟩
  rw [hf1] at hQ1
  have hsq := (Real.sqrt_lt' (by positivity)).mp hF1
  refine ⟨?_, ?_⟩
  · have := hconf 1 ⟨zero_le_one, le_rfl⟩
    rw [hf1] at this
    exact this.le
  · have hnum : (SobolevVolumeBall.t0 ^ 4 + K * SobolevVolumeBall.r0) ^ 2 ≤
        SobolevVolumeBall.t0 * SobolevVolumeBall.Kf := by
      rw [hK]; norm_num [SobolevVolumeBall.t0, SobolevVolumeBall.r0, SobolevVolumeBall.Kf]
    linarith

lemma deficit_L : dvL.{u} (Metric.eball (up 0) (ENNReal.ofReal SobolevVolumeBall.r0)) <
    volume (Metric.ball (0 : E) SobolevVolumeBall.r0) := by
  rw [dvL, measurableEmbedding_up.map_apply]
  calc dvE (up ⁻¹' Metric.eball (up 0) (ENNReal.ofReal SobolevVolumeBall.r0))
      ≤ dvE SobolevVolumeBall.Tset := by
        apply measure_mono
        intro y hy
        have h1 : edist (up y : L.{u}) (up 0) < ENNReal.ofReal SobolevVolumeBall.r0 :=
          Metric.mem_eball.mp hy
        rw [edist_comm] at h1
        exact ball_sub_L (up y) h1
    _ < _ := SobolevVolumeBall.volume_T_lt

end Mo396410Lift
open Mo396410Lift in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_396410.main) := by
  intro h
  obtain ⟨C, hC, hleast⟩ := SobolevVolumeEuclidean.exactLeast
  have key := h 3 le_rfl L gL isRiemannian dvL volume_charts C hC hleast
    (sobolev_L C hC.le hleast.1) (up 0) SobolevVolumeBall.r0 SobolevVolumeBall.r0_pos
  exact absurd key (not_le.mpr deficit_L)

import OMAStatements.S_mo_303381
import Mathlib

open MeasureTheory OMA.S_mo_303381 Matrix
open scoped Matrix Manifold ContDiff ComplexConjugate

namespace OMA_Helpers
variable {G : Type} [Group G] {d : ℕ} (ρ : G →* Mat d)
  (hu : ∀ g, (ρ g)ᴴ * ρ g = 1) (hi : irreducible ρ)

include hi in
lemma scalar [NeZero d] (A : Mat d) (h : ∀ x, A * ρ x = ρ x * A) :
    ∃ c : ℂ, A = c • (1 : Mat d) := by
  obtain ⟨c, he⟩ := Module.End.exists_eigenvalue A.toLin'
  refine ⟨c, ?_⟩
  have ht := (hi (Module.End.eigenspace A.toLin' c) (by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hv ⊢
    rw [mulVec_mulVec, h, ← mulVec_mulVec, hv, mulVec_smul])).resolve_left he
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hv : v ∈ Module.End.eigenspace A.toLin' c := by rw [ht]; exact Submodule.mem_top
  simpa [smul_mulVec] using Module.End.mem_eigenspace_iff.mp hv

abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin d)

noncomputable def T (x : G) : E d →L[ℂ] E d :=
  (ρ x).toEuclideanLin.toContinuousLinearMap

lemma Ta (x : G) (v : E d) : (T ρ x v).ofLp = (ρ x).mulVec v.ofLp := rfl

lemma Tmul (x y : G) (v : E d) : T ρ x (T ρ y v) = T ρ (x*y) v := by
  apply WithLp.ofLp_injective
  simp only [Ta, mulVec_mulVec, map_mul]

lemma Ts (x : G) (a : ℝ) (v : E d) : T ρ x (a • v) = a • T ρ x v :=
  ((T ρ x).restrictScalars ℝ).map_smul a v

include hu in
lemma Tn (x : G) (v : E d) : ‖T ρ x v‖ = ‖v‖ := by
  have eq : inner ℂ (T ρ x v) (T ρ x v) = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      Ta, star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, hu, one_mulVec,
      dotProduct_comm]
  have eq2 := congrArg (RCLike.re (K := ℂ)) eq
  rw [← norm_sq_eq_re_inner, ← norm_sq_eq_re_inner] at eq2
  nlinarith [norm_nonneg v, norm_nonneg (T ρ x v)]

lemma vn (v : E d) : vecNorm v.ofLp = ‖v‖ := by
  rw [vecNorm, ← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]

section
variable [MeasurableSpace G] (μ : Measure G)

noncomputable def cf (f : G → ℂ) (i j : Fin d) : ℂ :=
  ∫ x, f x * conj (ρ x i j) ∂μ

-- Conjugate the coefficients so that left translation acts by the given matrices.
noncomputable def col (f : G → ℂ) (j : Fin d) : E d :=
  WithLp.toLp 2 fun i => conj (cf ρ μ f i j)

lemma csq (f : G → ℂ) (j : Fin d) : ‖col ρ μ f j‖^2 = ∑ i, ‖cf ρ μ f i j‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, col]

lemma block (f : G → ℂ) :
    blockNorm μ ρ f = Real.sqrt ((d : ℝ) * ∑ j, ‖col ρ μ f j‖^2) := by
  simp only [blockNorm, csq, coefficient, cf, starRingEnd_apply]

end

variable [MetricSpace G] (hc : ∀ i j, Continuous fun g => ρ g i j)
  (bi : ∀ a b g : G, dist (g*a) (g*b) = dist a b ∧ dist (a*g) (b*g) = dist a b)

include hc in
lemma Tc (v : E d) : Continuous fun x => T ρ x v := by
  change Continuous fun x => WithLp.toLp 2 ((ρ x).mulVec v.ofLp)
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
  simp only [mulVec, dotProduct]
  fun_prop

lemma fnn : 0 ≤ frequency ρ := by
  unfold frequency
  apply Real.sInf_nonneg
  exact fun _ h => h.1

lemma freq_bd (v : E d) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x y, ‖T ρ x v - T ρ y v‖ ≤ L * dist x y) :
    frequency ρ * ‖v‖ ≤ L := by
  by_cases hv : v = 0
  · simpa [hv]
  have hp := norm_pos_iff.mpr hv
  rw [← le_div_iff₀ hp]
  apply csInf_le
  · exact ⟨0, fun _ a => a.1⟩
  refine ⟨div_nonneg hL hp.le, (‖v‖⁻¹ • v : E d).ofLp, ?_, ?_⟩
  · rw [vn, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  intro x y
  rw [← Ta, ← Ta, ← WithLp.ofLp_sub, vn, Ts, Ts,
    ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left (h x y) (inv_nonneg.mpr hp.le)).trans (le_of_eq ?_)
  ring

-- A radial tent and the change in its translates.
noncomputable def k (r : ℝ) (x : G) := max (r - dist x 1) 0

lemma kc (r : ℝ) : Continuous (k (G := G) r) := by unfold k; fun_prop

lemma kn (r : ℝ) (x : G) : 0 ≤ k r x := le_max_right _ _

include bi in
lemma ki (r : ℝ) (g x : G) : k r (g⁻¹*x) = max (r - dist x g) 0 := by
  have e := (bi (g⁻¹*x) 1 g).1
  simp only [mul_inv_cancel_left, mul_one] at e
  rw [k, ← e]

include bi in
lemma kd {r : ℝ} (hr : 0 < r) (g h x : G) :
    |k r (g⁻¹*x) - k r (h⁻¹*x)| ≤
    (dist g h / r) * (k (2*r) (g⁻¹*x) + k (2*r) (h⁻¹*x)) := by
  simp only [ki bi]
  have bd (a b : G) : max (r - dist x a) 0 - max (r - dist x b) 0 ≤
      dist a b / r * (max (2*r - dist x a) 0 + max (2*r - dist x b) 0) := by
    have d := div_nonneg (dist_nonneg (x := a) (y := b)) hr.le
    by_cases ha : dist x a ≤ r
    · rw [max_eq_left (sub_nonneg.mpr ha)]
      calc
        _ ≤ dist a b := by linarith [dist_triangle x a b, le_max_left (r - dist x b) 0]
        _ = dist a b / r * r := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          linarith [le_max_left (2*r - dist x a) 0, le_max_right (2*r - dist x b) 0]) d
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge ha))]
      exact (sub_nonpos.mpr (le_max_right _ _)).trans (mul_nonneg d
        (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  exact abs_sub_le_iff.mpr ⟨bd g h, by simpa only [dist_comm h g, add_comm] using bd h g⟩

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

lemma cint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : G → E}
    (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def m (r : ℝ) := ∫ x, k r x ∂μ

lemma mp {r : ℝ} (hr : 0 < r) : 0 < m μ r := by
  exact integral_pos_of_integrable_nonneg_nonzero (kc r) (cint μ (kc r)) (kn r)
    (x := (1 : G)) (by simp [k, hr])

variable [IsTopologicalGroup G]

-- Cover the rescaled chart image by a fixed finite family of balls.
include bi in
lemma doubling {n : ℕ} (u : G → Model n) {R K : ℝ} (hR : 0 < R) (hK : 1 ≤ K)
    (h : ∀ x ∈ Metric.ball 1 R, ∀ y ∈ Metric.ball 1 R,
        K⁻¹ * dist x y ≤ dist (u x) (u y) ∧ dist (u x) (u y) ≤ K * dist x y) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → 2*r ≤ R → m μ (2*r) ≤ D * m μ r := by
  classical
  have kp : 0 < K := by linarith
  obtain ⟨s, -, hs, cover⟩ := (isCompact_closedBall (0 : Model n) (2*K)).finite_cover_balls
    (show 0 < 1 / (4*K) by positivity)
  refine ⟨4 * (hs.toFinset.card : ℝ) + 1, by positivity, ?_⟩
  intro r hr hrR
  let w := fun x => r⁻¹ • (u x - u 1)
  have we (x y) : dist (w x) (w y) = dist (u x) (u y) / r := by
    simp [w, dist_smul₀, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
  let P := fun (z : Model n) (x : G) => dist x 1 < 2*r ∧ dist (w x) z < 1/(4*K)
  have ex (z : Model n) : ∃ y, (∃ x, P z x) → P z y := by
    by_cases hz : ∃ x, P z x
    · exact ⟨hz.choose, fun _ => hz.choose_spec⟩
    exact ⟨1, fun h' => (hz h').elim⟩
  choose b hb using ex
  have bound (x : G) : k (2*r) x ≤ 4 * ∑ z ∈ hs.toFinset, k r ((b z)⁻¹*x) := by
    by_cases hx : dist x 1 < 2*r
    · have hx' : x ∈ Metric.ball 1 R := lt_of_lt_of_le hx hrR
      have hw : w x ∈ Metric.closedBall 0 (2*K) := by
        rw [Metric.mem_closedBall, show (0 : Model n) = w 1 by simp [w], we, div_le_iff₀ hr]
        nlinarith [(h x hx' 1 (Metric.mem_ball_self hR)).2]
      obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (cover hw)
      have pz : P z x := ⟨hx, hz'⟩
      obtain ⟨hy, hy'⟩ := hb z ⟨x, pz⟩
      have le := (h x hx' (b z) (lt_of_lt_of_le hy hrR)).1
      have e := dist_triangle_right (w x) (w (b z)) z
      rw [we] at e
      have e' : dist (u x) (u (b z)) / r < 1/(4*K) + 1/(4*K) :=
        e.trans_lt (add_lt_add pz.2 hy')
      rw [div_lt_iff₀ hr] at e'
      rw [inv_mul_le_iff₀ kp] at le
      have close : dist x (b z) < r/2 := by
        refine lt_of_le_of_lt le ((mul_lt_mul_of_pos_left e' kp).trans_le ?_)
        field_simp
        linarith
      have hsum := Finset.single_le_sum (s := hs.toFinset) (f := fun z => k r ((b z)⁻¹*x))
        (fun z _ => kn _ _) (hs.mem_toFinset.mpr hz)
      rw [ki bi] at hsum
      rw [k]
      have := dist_nonneg (x := x) (y := (1 : G))
      exact max_le (by linarith [le_max_left (r - dist x (b z)) 0])
        (by linarith [le_max_right (r - dist x (b z)) 0])
    · rw [k, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => kn _ _)
  have ck := kc (G := G) r
  have ci (z : Model n) : Continuous fun x => k r ((b z)⁻¹*x) := by fun_prop
  refine (integral_mono (cint μ (kc _)) (cint μ (by fun_prop)) bound).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun z _ => cint μ (ci z))]
  simp_rw [integral_mul_left_eq_self (k r)]
  simp only [Finset.sum_const, nsmul_eq_mul, m]
  have hm := mp μ hr
  unfold m at hm
  linarith

-- A smoothed vector has a Lipschitz orbit.
include hc hu bi in
lemma smooth {r : ℝ} (hr : 0 < r) (v : E d) :
    frequency ρ * ‖∫ x, k r x • T ρ x v ∂μ‖ ≤ 2 * m μ (2*r) * ‖v‖ / r := by
  have ct := Tc ρ hc v
  have ck := kc (G := G) r
  have ck' := kc (G := G) (2*r)
  have he (g : G) : T ρ g (∫ x, k r x • T ρ x v ∂μ) =
      ∫ x, k r (g⁻¹*x) • T ρ x v ∂μ := by
    rw [← (T ρ g).integral_comp_comm (cint μ (by fun_prop)),
      ← integral_mul_left_eq_self (fun x => k r (g⁻¹*x) • T ρ x v) g]
    simp only [Ts, Tmul, inv_mul_cancel_left]
  have hm := mp μ (show 0 < 2*r by positivity)
  apply freq_bd ρ _ (by positivity)
  intro g h
  rw [he, he, ← integral_sub (cint μ (by fun_prop)) (cint μ (by fun_prop))]
  let B := fun x => dist g h / r * (k (2*r) (g⁻¹*x) + k (2*r) (h⁻¹*x)) * ‖v‖
  have hb (x : G) :
      ‖k r (g⁻¹*x) • T ρ x v - k r (h⁻¹*x) • T ρ x v‖ ≤ B x := by
    rw [← sub_smul, norm_smul, Tn ρ hu, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (kd bi hr g h x) (norm_nonneg _)
  refine (norm_integral_le_of_norm_le (cint μ (f := B) (by unfold B; fun_prop))
    (Filter.Eventually.of_forall hb)).trans (le_of_eq ?_)
  unfold B
  rw [integral_mul_const, integral_const_mul, integral_add (cint μ (by fun_prop))
    (cint μ (by fun_prop)), integral_mul_left_eq_self (k (2*r)), integral_mul_left_eq_self (k (2*r))]
  unfold m
  ring

-- At high frequency the normalized average contracts by at least a factor of two.
include hc hu bi in
lemma energy {r D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hd : m μ (2*r) ≤ D * m μ r) (hfq : 4*D ≤ frequency ρ * r) (v : E d) :
    m μ r * ‖v‖^2 ≤ 4 * ∫ x, k r x * ‖T ρ x v - v‖^2 ∂μ := by
  let w := ∫ x, k r x • T ρ x v ∂μ
  have hw : 2 * ‖w‖ ≤ m μ r * ‖v‖ := by
    have e : frequency ρ * ‖w‖ * r ≤ 2 * m μ (2*r) * ‖v‖ :=
      (le_div_iff₀ hr).mp (smooth ρ hu hc bi μ hr v)
    apply le_of_mul_le_mul_left _ hD
    linarith [mul_le_mul_of_nonneg_right hfq (norm_nonneg w),
      mul_le_mul_of_nonneg_right hd (norm_nonneg v)]
  have ct := Tc ρ hc v
  have ck := kc (G := G) r
  have hm := mp μ hr
  have err : m μ r * ‖v‖ ≤ 2 * ∫ x, k r x * ‖T ρ x v - v‖ ∂μ := by
    have b : ‖w - m μ r • v‖ ≤ ∫ x, k r x * ‖T ρ x v - v‖ ∂μ := by
      unfold w m
      rw [← integral_smul_const, ← integral_sub (cint μ (by fun_prop)) (cint μ (by fun_prop))]
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      apply integral_congr_ae
      filter_upwards with x
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (kn _ _)]
    have t := norm_sub_norm_le (m μ r • v) w
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hm.le] at t
    linarith
  have ineq (x : G) : k r x * ‖T ρ x v - v‖ * (2 * ‖v‖) ≤
      k r x * ‖T ρ x v - v‖^2 * 2 + k r x * (‖v‖^2 / 2) := by
    nlinarith only [mul_nonneg (kn r x) (sq_nonneg (2 * ‖T ρ x v - v‖ - ‖v‖))]
  have ii := integral_mono (cint μ (by fun_prop)) (cint μ (by fun_prop)) ineq
  rw [integral_mul_const, integral_add (cint μ (by fun_prop)) (cint μ (by fun_prop)),
      integral_mul_const, integral_mul_const] at ii
  unfold m at err ⊢
  linarith only [ii, mul_le_mul_of_nonneg_right err (norm_nonneg v)]

include hc in
lemma shift (f : G → ℂ) (hf : Continuous f) (j : Fin d) (y : G) :
    T ρ y (col ρ μ f j) - col ρ μ f j = col ρ μ (fun x => f (y⁻¹*x) - f x) j := by
  ext i
  simp only [PiLp.sub_apply, Ta, col, WithLp.ofLp_toLp, mulVec, dotProduct, cf]
  rw [← integral_mul_left_eq_self (fun x => (f (y⁻¹*x) - f x) * conj (ρ x i j)) y]
  simp only [inv_mul_cancel_left, sub_mul]
  rw [integral_sub (cint μ (by fun_prop)) (cint μ (by fun_prop)), integral_mul_left_eq_self
    (fun x => f x * conj (ρ x i j)) y, map_sub]
  congr 1
  simp only [map_mul, Matrix.mul_apply, map_sum, Finset.mul_sum]
  rw [integral_finsetSum]
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← integral_conj, ← integral_conj, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_mul, starRingEnd_self_apply]
    ring
  · intro k _; exact cint μ (by fun_prop)

variable [IsProbabilityMeasure μ]

-- Average a matrix unit under conjugation and determine the scalar by its trace.
include hi hu hc in
lemma orth [NeZero d] (i j k l : Fin d) :
    (d : ℂ) * (∫ x, ρ x i j * conj (ρ x k l) ∂μ) =
      if i = k ∧ j = l then 1 else 0 := by
  let A : Mat d := Matrix.of fun a b => ∫ x, ρ x a j * conj (ρ x b l) ∂μ
  have comm (y : G) : A * ρ y = ρ y * A := by
    suffices h : A = ρ y * A * (ρ y)ᴴ by
      calc
        _ = (ρ y * A * (ρ y)ᴴ) * ρ y := congrArg (· * ρ y) h
        _ = _ := by rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    ext a b
    change (∫ x, ρ x a j * conj (ρ x b l) ∂μ) = _
    rw [← integral_mul_left_eq_self (fun x => ρ x a j * conj (ρ x b l)) y]
    simp only [map_mul, Matrix.mul_apply, map_sum, Finset.mul_sum, Finset.sum_mul,
      Matrix.conjTranspose_apply, A, Matrix.of_apply, starRingEnd_apply]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro u _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro v _
        rw [← integral_const_mul, ← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with x
        ring
      · intro w _
        exact cint μ (by fun_prop)
    · intro w _
      exact cint μ (by fun_prop)
  obtain ⟨c, he⟩ := scalar ρ hi A comm
  have tr : (d : ℂ) * c = if j = l then 1 else 0 := by
    have e (x : G) : ∑ a, ρ x a j * conj (ρ x a l) = if j = l then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm] using
        congrArg (fun M => M l j) (hu x)
    have t := congrArg Matrix.trace he
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm c] at t
    simp only [Matrix.trace, Matrix.diag_apply, A, Matrix.of_apply] at t
    rw [← t, ← integral_finsetSum _ (fun a _ => cint μ (by fun_prop))]
    simp_rw [e]
    simp
  change (d : ℂ) * A i k = _
  rw [he, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, tr, Matrix.one_apply]
  split_ifs <;> simp <;> tauto

include hi hu hc in
lemma bessel [NeZero d] (f : G → ℂ) (hf : Continuous f) :
    (d : ℝ) * ∑ j, ∑ i, ‖cf ρ μ f i j‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let a := cf ρ μ f
  let p := fun x => ∑ j, ∑ i, ((d : ℂ) * a i j) * ρ x i j
  have hp : Continuous p := by unfold p; fun_prop
  have proj (k l) : cf ρ μ p k l = a k l := by
    simp only [cf, p, Finset.sum_mul]
    rw [integral_finsetSum]
    · have h (j : Fin d) : (∫ x, ∑ i, d * a i j * ρ x i j * conj (ρ x k l) ∂μ) =
          ∑ i, a i j * (if i = k ∧ j = l then 1 else 0) := by
        rw [integral_finsetSum]
        · apply Finset.sum_congr rfl
          intro i _
          simp_rw [mul_assoc, integral_const_mul]
          rw [← orth ρ hu hi hc μ i j k l]
          ring
        · intro i _; exact cint μ (by fun_prop)
      simp_rw [h]
      simp [ite_and]
    · intro i _; exact cint μ (by fun_prop)
  have pair (u : G → ℂ) (h : Continuous u) :
      (∫ x, u x * conj (p x) ∂μ) = ∑ j, ∑ i, conj (d * a i j) * cf ρ μ u i j := by
    simp only [p, map_sum, map_mul, Finset.mul_sum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [cf, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        ring
      · intro i _; exact cint μ (by fun_prop)
    · intro i _; exact cint μ (by fun_prop)
  have sq (z : ℂ) : (↑(‖z‖ ^ 2) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have zero : (∫ x, (f x - p x) * conj (p x) ∂μ) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub (cint μ (by fun_prop)) (cint μ (by fun_prop)), pair f hf, pair p hp]
    simp_rw [proj]
    exact sub_self _
  have bound : (∫ x, ‖f x‖ ^ 2 ∂μ) = (∫ x, ‖f x - p x‖ ^ 2 ∂μ) + ∫ x, ‖p x‖ ^ 2 ∂μ := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, ← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_complex_ofReal]
    simp_rw [sq]
    have iden (x : G) : f x * conj (f x) =
        (f x - p x) * conj (f x - p x) + p x * conj (p x) +
        ((f x - p x) * conj (p x)) + conj ((f x - p x) * conj (p x)) := by
      simp only [map_sub, map_mul, starRingEnd_self_apply]
      ring
    simp_rw [iden]
    rw [integral_add (cint μ (by fun_prop)) (cint μ (by fun_prop)),
        integral_add (cint μ (by fun_prop)) (cint μ (by fun_prop)),
        integral_add (cint μ (by fun_prop)) (cint μ (by fun_prop)), integral_conj, zero]
    simp
  rw [bound]
  refine le_add_of_nonneg_of_le (integral_nonneg fun x => sq_nonneg _) (le_of_eq ?_)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, sq, pair p hp,
    proj, map_mul, map_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by unfold a; ring

include hc hu hi bi in
lemma decay [NeZero d] {r D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hd : m μ (2*r) ≤ D * m μ r) (hfq : 4*D ≤ frequency ρ * r)
    {α H : ℝ} (ha : 0 < α) (hH : 0 ≤ H) (f : G → ℂ) (hf : Continuous f)
    (hh : ∀ g h, ‖f g - f h‖ ≤ H * dist g h ^ α) :
    blockNorm μ ρ f ≤ 2 * H * r^α := by
  let v := col ρ μ f
  let e := fun (j : Fin d) (x : G) => k r x * ‖T ρ x (v j) - v j‖^2
  have ec (j) : Continuous (e j) := by
    have := Tc ρ hc (v j)
    have := kc (G := G) r
    unfold e
    fun_prop
  have ub (x : G) : (d : ℝ) * ∑ j, e j x ≤ k r x * (H * r^α)^2 := by
    unfold e v
    rw [← Finset.mul_sum, mul_left_comm]
    by_cases hx : dist x 1 < r
    · apply mul_le_mul_of_nonneg_left _ (kn _ _)
      simp_rw [shift ρ hc μ f hf, csq]
      let u := fun y => f (x⁻¹*y) - f y
      have cu : Continuous u := by unfold u; fun_prop
      refine (bessel ρ hu hi hc μ u cu).trans ?_
      have ub' (y : G) : ‖u y‖^2 ≤ (H * r^α)^2 := by
        have eq : dist (x⁻¹*y) y = dist x 1 := by
          have a := (bi (x⁻¹*y) y x).1
          have b := (bi x 1 y).2
          rw [mul_inv_cancel_left, dist_comm] at a
          rw [one_mul] at b
          exact a.symm.trans b
        apply pow_le_pow_left₀ (norm_nonneg _)
        refine (hh _ _).trans (mul_le_mul_of_nonneg_left ?_ hH)
        rw [eq]
        exact Real.rpow_le_rpow dist_nonneg hx.le ha.le
      simpa using integral_mono (μ := μ) (cint μ (by fun_prop)) (integrable_const _) ub'
    · simp [k, max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
  have up := integral_mono (cint μ (by fun_prop)) (cint μ (by
    have := kc (G := G) r
    fun_prop)) ub
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => cint μ (ec j)), integral_mul_const] at up
  have lo : ∑ j, m μ r * ‖v j‖^2 ≤ ∑ j, 4 * ∫ x, e j x ∂μ :=
    Finset.sum_le_sum fun j _ => energy ρ hu hc bi μ hr hD hd hfq (v j)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at lo
  rw [block, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  apply le_of_mul_le_mul_left _ (mp μ hr)
  change m μ r * ((d : ℝ) * ∑ j, ‖v j‖^2) ≤ _
  change _ ≤ m μ r * _ at up
  linarith only [up, mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (α := ℝ) d)]

end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_303381.main := by
  intro n G _ _ _ _ _ _ _ μ _ _ bi h α ha _
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, Model n) ∞
  obtain ⟨R, K, hR, hK, -, hu⟩ := h
  obtain ⟨D, hD, dbl⟩ := doubling bi μ (chartAt (Model n) (1 : G)) hR hK hu
  let A := 2 + 16 * D / R
  have a : 0 < A := by unfold A; positivity
  refine ⟨A^α + 2 * (8*D)^α, by positivity, ?_⟩
  intro d ρ f H hd hi unit sm hf hH hh
  let : NeZero d := ⟨hd.ne'⟩
  have hc : ∀ i j, Continuous fun x => ρ x i j := fun i j => (sm i j).continuous
  have h0 := fnn ρ
  have hp : 0 < 1 + frequency ρ := by linarith
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  by_cases small : 1 + frequency ρ ≤ A
  · have hb : blockNorm μ ρ f ≤ Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
      rw [block]
      simp_rw [csq]
      exact Real.sqrt_le_sqrt (bessel ρ unit hi hc μ f hf)
    rw [mul_comm (blockNorm μ ρ f)]
    exact mul_le_mul ((Real.rpow_le_rpow hp.le small ha.le).trans (le_add_of_nonneg_right
      (by positivity))) (hb.trans (le_add_of_nonneg_right hH)) (Real.sqrt_nonneg _) (by positivity)
  let r := 8 * D / (1 + frequency ρ)
  have hr : 0 < r := by unfold r; positivity
  have h1 : 1 ≤ frequency ρ := by
    unfold A at small
    linarith [show 0 < 16 * D / R by positivity]
  have hrR : 2*r ≤ R := by
    unfold r
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have eq : 16*D/R ≤ 1 + frequency ρ := by unfold A at small; linarith
    linarith [(div_le_iff₀ hR).mp eq]
  have hq : 4*D ≤ frequency ρ * r := by
    unfold r
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith
  have hb := decay ρ unit hi hc bi μ hr hD (dbl r hr hrR) hq ha hH f hf hh
  refine (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hp.le α)).trans ?_
  rw [mul_assoc, ← Real.mul_rpow hr.le hp.le, show r * (1 + frequency ρ) = 8*D from
    div_mul_cancel₀ _ hp.ne', mul_right_comm]
  exact mul_le_mul (le_add_of_nonneg_left (by positivity))
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)) hH (by positivity)

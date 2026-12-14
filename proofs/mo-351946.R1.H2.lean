import OMAReductions.R_mo_351946_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-351946.lean (author @elisemory; the file credits @evstki)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_351946), followed by this step's proof.

-- Credit: @evstki

namespace OMA.P_mo_351946

open Filter NormedSpace Set
open scoped Topology InnerProductSpace

noncomputable section

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [NormedAlgebra ℚ D]

private lemma exp_sub (x y : D) :
    exp x - exp y = ∫ s in (0 : ℝ)..1, exp (s • x) * (x - y) * exp ((1 - s) • y) := by
  -- The product joins exp y to exp x. Its derivative has x - y between the factors.
  let f (s : ℝ) := exp (s • x) * exp ((1 - s) • y)
  have hd (s : ℝ) : HasDerivAt f (exp (s • x) * (x - y) * exp ((1 - s) • y)) s := by
    have h := (hasDerivAt_exp_smul_const' y (1 - s)).scomp s
      ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
    convert (hasDerivAt_exp_smul_const x s).mul h using 1
    · rfl
    · simp [mul_assoc, sub_eq_add_neg, add_mul, mul_add]
  have hc : Continuous (fun s : ℝ => exp (s • x) * (x - y) * exp ((1 - s) • y)) := by
    fun_prop
  simpa [f] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hd s) (hc.intervalIntegrable 0 1)).symm

private lemma exp_direction (x v : D) :
    fderiv ℝ exp x v = ∫ s in (0 : ℝ)..1, exp (s • x) * v * exp ((1 - s) • x) := by
  let F (t s : ℝ) := exp (s • (x + t • v)) * v * exp ((1 - s) • x)
  have hc : Continuous (fun t => ∫ s in (0 : ℝ)..1, F t s) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold F Function.uncurry
    fun_prop
  have hd : HasDerivAt (fun t : ℝ => exp (x + t • v)) (∫ s in (0 : ℝ)..1, F 0 s) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    apply hc.continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [zero_add, zero_smul, add_zero]
    rw [exp_sub, add_sub_cancel_left]
    simp [F, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, intervalIntegral.integral_smul,
      smul_smul, ht']
  have hline := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
  have h := (exp_analytic (𝕂 := ℝ) (x + (0 : ℝ) • v)).differentiableAt.hasFDerivAt
    |>.comp_hasDerivAt 0 hline
  simpa [F] using h.unique hd

omit [NormedAlgebra ℝ D] in
private lemma exp_cancel (x : D) : exp x * exp (-x) = 1 := by
  rw [← exp_add_of_commute (Commute.refl x).neg_right, add_neg_cancel, exp_zero]

variable (G : Submodule ℝ D) [FiniteDimensional ℝ G]
  (br : ∀ x ∈ G, ∀ y ∈ G, x * y - y * x ∈ G)

private def ad (x : G) : G →L[ℝ] G :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => ⟨x.val * y.val - y.val * x.val, br x x.property y y.property⟩
    map_add' := fun y z => Subtype.ext (by
      change x.val * (y.val + z.val) - (y.val + z.val) * x.val =
        (x.val * y.val - y.val * x.val) + (x.val * z.val - z.val * x.val)
      rw [mul_add, add_mul]
      abel)
    map_smul' := fun r y => Subtype.ext (by
      change _ * (r • _) - (r • _) * _ = r • _
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]) }

private def algExp {R : Type*} [NormedRing R] : R → R := exp

private lemma algExp_zero {R : Type*} [NormedRing R] : algExp (0 : R) = 1 := exp_zero

include br in
private lemma conj_mem (x v : G) (t : ℝ) :
    exp (t • x.val) * v.val * exp (-(t • x.val)) ∈ G := by
  let _ : CompleteSpace G := FiniteDimensional.complete ℝ G
  let a : G →L[ℝ] G := ad G br x
  -- Exponentiate the commutator on G, then identify its flow by conjugation in D.
  let w (s : ℝ) := (algExp (s • a) : G →L[ℝ] G) v
  have hdw (s : ℝ) : HasDerivAt w (a (w s)) s := by
    have H := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (𝔸 := G →L[ℝ] G) a s
    simpa only [w, algExp, mul_apply_eq_comp, map_zero, add_zero, zero_add] using
      H.clm_apply (hasDerivAt_const s v)
  have hw (s : ℝ) : HasDerivAt (fun r => (w r : D))
      (x.val * (w s).val - (w s).val * x.val) s :=
    G.subtypeL.hasFDerivAt.comp_hasDerivAt s (hdw s)
  let f (s : ℝ) := exp (s • (-x.val)) * (w s).val * exp (s • x.val)
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    convert ((hasDerivAt_exp_smul_const (-x.val) s).mul (hw s)).mul
      (hasDerivAt_exp_smul_const' x.val s) using 1
    · rfl
    · simp only [Pi.mul_apply]
      noncomm_ring
  have eq := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  have eq' : exp (-(t • x.val)) * (w t).val * exp (t • x.val) = v.val := by
    have hzero : (0 : ℝ) • a = 0 := by ext z; simp
    have he : algExp (0 : G →L[ℝ] G) = 1 := algExp_zero (R := G →L[ℝ] G)
    simpa [f, w, smul_neg, hzero, he] using eq
  rw [← eq']
  rw [← mul_assoc, ← mul_assoc, exp_cancel, one_mul, mul_assoc, exp_cancel, mul_one]
  exact (w t).property

private lemma exp_parallel (t u : ℝ) (x : D) :
    exp (t • x) * exp (u • x) = exp ((t + u) • x) := by
  rw [add_smul, exp_add_of_commute (((Commute.refl x).smul_left t).smul_right u)]

-- Right multiplication by exp (-x) transports the derivative back to the identity.
private def rightDiff (x : D) : D →L[ℝ] D :=
  ((ContinuousLinearMap.mul ℝ D).flip (exp (-x))).comp (fderiv ℝ exp x)

private lemma rightDiff_eq (x v : D) :
    rightDiff x v = ∫ s in (0 : ℝ)..1, exp (s • x) * v * exp (-(s • x)) := by
  change fderiv ℝ exp x v * exp (-x) = _
  rw [exp_direction]
  let L := (ContinuousLinearMap.mul ℝ D).flip (exp (-x))
  change L _ = _
  rw [← L.intervalIntegral_comp_comm (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  apply intervalIntegral.integral_congr
  intro s _
  change exp (s • x) * v * exp ((1 - s) • x) * exp (-x) = _
  rw [mul_assoc, ← neg_one_smul ℝ x, exp_parallel]
  ring_nf
  simp

include br in
private lemma rightDiff_mem (x v : G) : rightDiff x.val v.val ∈ G := by
  let _ : CompleteSpace G := FiniteDimensional.complete ℝ G
  let w (s : ℝ) : G := ⟨_, conj_mem G br x v s⟩
  have hc : Continuous w := by
    apply Continuous.subtype_mk
    fun_prop
  rw [rightDiff_eq]
  change (∫ s in (0 : ℝ)..1, G.subtypeL (w s)) ∈ G
  rw [G.subtypeL.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)]
  exact Subtype.prop _

variable [FiniteDimensional ℝ D]

private def diffOn (x : G) : G →L[ℝ] G :=
  G.subtype.leftInverse.toContinuousLinearMap.comp ((rightDiff x.val).comp G.subtypeL)

include br in
private lemma diffOn_apply (x v : G) : (diffOn G x v).val = rightDiff x.val v.val := by
  let w : G := ⟨_, rightDiff_mem G br x v⟩
  exact congrArg Subtype.val (LinearMap.leftInverse_apply_of_inj G.ker_subtype w)

omit [NormedAlgebra ℚ D] [FiniteDimensional ℝ G] in
private lemma diffOn_zero : diffOn G 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  change G.subtype.leftInverse (fderiv ℝ exp (0 : D) v.val * exp (-0)) = v
  rw [hasFDerivAt_exp_zero.fderiv]
  simpa using LinearMap.leftInverse_apply_of_inj G.ker_subtype v

omit [NormedAlgebra ℚ D] [FiniteDimensional ℝ G] in
private lemma smooth_diffOn : ContDiff ℝ 1 (diffOn G) := by
  have he : ContDiff ℝ 2 (exp : D → D) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  have hd : ContDiff ℝ 1 (fderiv ℝ (exp : D → D)) := he.fderiv_right (by norm_num)
  have hm := ((ContinuousLinearMap.mul ℝ D).flip).contDiff (n := 1)
  have he₁ : ContDiff ℝ 1 (exp : D → D) := he.of_le (by norm_num)
  have hsub : ContDiff ℝ 1 (fun z : G => z.val) := G.subtypeL.contDiff
  unfold diffOn rightDiff
  fun_prop

include br in
private lemma local_curve (x y : G) (hx : IsUnit (diffOn G x)) :
    ∃ (c : ℝ → G) (v : G), c 0 = x ∧ HasDerivAt c v 0 ∧ diffOn G x v = y ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), exp (c t).val = exp (t • y.val) * exp x.val := by
  let _ : CompleteSpace G := FiniteDimensional.complete ℝ G
  -- An integral curve of F exponentiates to a solution of u′ = y * u.
  let F (z : G) := Ring.inverse (diffOn G z) y
  have inv (z : G) (hz : IsUnit (diffOn G z)) : diffOn G z (F z) = y :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ hz) y
  have hi : ContDiffAt ℝ 1 Ring.inverse (diffOn G x) := by
    obtain ⟨u, hu⟩ := hx
    rw [← hu]
    exact contDiffAt_ringInverse ℝ (R := G →L[ℝ] G) u
  have hF : ContDiffAt ℝ 1 F x :=
    (hi.comp x (smooth_diffOn G).contDiffAt).clm_apply (contDiffAt_const (c := y))
  obtain ⟨c, hc, ε, hε, hd⟩ :=
    hF.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt c (F (c t)) t :=
    Filter.mem_of_superset (Ioo_mem_nhds (by linarith : 0 - ε < 0)
      (by linarith : 0 < 0 + ε)) (fun t ht => hd t ht)
  have hc₀ := hev.self_of_nhds
  refine ⟨c, F x, hc, hc ▸ hc₀, inv x hx, ?_⟩
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (diffOn G (c t)) := by
    have H : {z : G →L[ℝ] G | IsUnit z} ∈ 𝓝 (diffOn G (c 0)) :=
      (Units.isOpen (R := G →L[ℝ] G)).mem_nhds (by change IsUnit (diffOn G (c 0)); rwa [hc])
    exact ((smooth_diffOn G).continuous.continuousAt.comp hc₀.continuousAt).eventually H
  let L := ContinuousLinearMap.mul ℝ D y.val
  apply ODE_solution_unique_of_eventually (K := ‖L‖₊) (v := fun _ => L)
    (s := fun _ => univ) (Eventually.of_forall fun _ => L.lipschitz.lipschitzOnWith)
  · filter_upwards [hev, hu] with t ht ht'
    refine ⟨?_, mem_univ _⟩
    have d := ((exp_analytic (𝕂 := ℝ) (c t).val).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (G.subtypeL.hasFDerivAt.comp_hasDerivAt t ht)
    have h := congrArg Subtype.val (inv (c t) ht')
    rw [diffOn_apply G br] at h
    change fderiv ℝ exp (c t).val (F (c t)).val * exp (-(c t).val) = y.val at h
    have hi := exp_cancel (-(c t).val)
    rw [neg_neg] at hi
    have eq : L (exp (c t).val) = fderiv ℝ exp (c t).val (F (c t)).val := by
      change y.val * _ = _
      rw [← h, mul_assoc, hi, mul_one]
    rw [eq]
    exact d
  · exact Eventually.of_forall fun t =>
      ⟨by simpa [L, mul_assoc] using (hasDerivAt_exp_smul_const' y.val t).mul_const (exp x.val),
       mem_univ _⟩
  · simp [hc]

private def energy (tr : D →L[ℝ] ℝ) (x : G) : ℝ := -tr (x.val * x.val)

omit [CompleteSpace D] [NormedAlgebra ℚ D] [FiniteDimensional ℝ G] [FiniteDimensional ℝ D] in
private lemma energy_deriv (tr : D →L[ℝ] ℝ) (cycle : ∀ a b, tr (a * b) = tr (b * a))
    {c : ℝ → G} {v : G} {t : ℝ} (hc : HasDerivAt c v t) :
    HasDerivAt (fun s => energy G tr (c s)) (-2 * tr ((c t).val * v.val)) t := by
  have h := G.subtypeL.hasFDerivAt.comp_hasDerivAt t hc
  have eq : -2 * tr ((c t).val * v.val) = -tr (v.val * (c t).val + (c t).val * v.val) := by
    rw [map_add, cycle v.val]
    ring
  rw [eq]
  exact (tr.hasFDerivAt.comp_hasDerivAt t (h.mul h)).neg

include br in
private lemma radial (tr : D →L[ℝ] ℝ) (cycle : ∀ a b, tr (a * b) = tr (b * a)) (x v : G) :
    tr (x.val * (diffOn G x v).val) = tr (x.val * v.val) := by
  rw [diffOn_apply G br, rightDiff_eq]
  let L := tr.comp (ContinuousLinearMap.mul ℝ D x.val)
  change L _ = _
  rw [← L.intervalIntegral_comp_comm (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  have he (s : ℝ) : L (exp (s • x.val) * v.val * exp (-(s • x.val))) = tr (x.val * v.val) := by
    change tr (x.val * (exp (s • x.val) * v.val * exp (-(s • x.val)))) = _
    rw [← mul_assoc, cycle _ (exp _), ← mul_assoc, ← mul_assoc]
    have hcomm := ((Commute.refl x.val).smul_right s).exp_right
    rw [mul_assoc (exp _) x.val (exp _), hcomm.eq, ← mul_assoc]
    have hi := exp_cancel (-(s • x.val))
    rw [neg_neg] at hi
    rw [hi, one_mul]
  simp_rw [he]
  simp

private def word (xs : List G) : D := (xs.map (fun x => exp x.val)).prod

private def cost (q : G → ℝ) (xs : List G) : ℝ := (xs.map q).sum

private def minimal (q : G → ℝ) (xs : List G) : Prop :=
  ∀ ys : List G, ys.length = xs.length → word G ys = word G xs → cost G q xs ≤ cost G q ys

include br in
private lemma adjacent (tr : D →L[ℝ] ℝ) (cy : ∀ a b, tr (a * b) = tr (b * a))
    (pos : ∀ z : G, z ≠ 0 → 0 < energy G tr z) (a b : G) (xs : List G)
    (ha : IsUnit (diffOn G (-a))) (hb : IsUnit (diffOn G b))
    (hm : minimal G (energy G tr) (a :: b :: xs)) : a = b := by
  -- Insert opposite exponential increments between the two factors. The product stays fixed.
  let y := a - b
  obtain ⟨c, v, hc, dc, hv, ec⟩ := local_curve G br (-a) y ha
  obtain ⟨d, w, hd, dd, hw, ed⟩ := local_curve G br b y hb
  have eneg (z : G) : energy G tr (-z) = energy G tr z := by simp [energy]
  have hmin : IsLocalMin (fun t => energy G tr (c t) + energy G tr (d t)) 0 := by
    filter_upwards [ec, ed] with t h₁ h₂
    have H : exp (c t).val * (exp a.val * exp b.val) = exp (d t).val := by
      rw [h₁, h₂]
      change exp (t • y.val) * exp (-a.val) * _ = _
      have hi := exp_cancel (-a.val)
      rw [neg_neg] at hi
      simp only [mul_assoc, ← mul_assoc (exp (-a.val)) (exp a.val), hi, one_mul]
    have H' : exp (-(c t).val) * exp (d t).val = exp a.val * exp b.val := by
      rw [← H, ← mul_assoc]
      have hi := exp_cancel (-(c t).val)
      simpa using congrArg (fun z => z * (exp a.val * exp b.val)) (by simpa using hi :
        exp (-(c t).val) * exp (c t).val = 1)
    have cmp := hm ((-c t) :: d t :: xs) rfl (by
      simpa [word, ← mul_assoc] using congrArg (fun z => z * word G xs) H')
    simpa [hc, hd, cost, ← add_assoc, eneg] using cmp
  have z := hmin.hasDerivAt_eq_zero ((energy_deriv G tr cy dc).add (energy_deriv G tr cy dd))
  rw [hc, hd, ← radial G br tr cy (-a) v, ← radial G br tr cy b w, hv, hw] at z
  by_contra hab
  have hp := pos y (sub_ne_zero.mpr hab)
  dsimp [energy, y] at hp
  simp only [Submodule.coe_neg, neg_mul, map_neg] at z
  change 0 < -tr ((a.val - b.val) * y.val) at hp
  rw [sub_mul, map_sub] at hp
  linarith

include br in
private lemma minimizing_pairwise (tr : D →L[ℝ] ℝ) (cy : ∀ a b, tr (a * b) = tr (b * a))
    (pos : ∀ z : G, z ≠ 0 → 0 < energy G tr z) (xs : List G)
    (hs : ∀ z ∈ xs, IsUnit (diffOn G z) ∧ IsUnit (diffOn G (-z)))
    (hm : minimal G (energy G tr) xs) : xs.Pairwise (· = ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have mt : minimal G (energy G tr) xs := by
      intro ys hl hw
      have h := hm (a :: ys) (by simp [hl]) (by simp [word] at hw ⊢; rw [hw])
      simpa [cost] using h
    have pt := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) mt
    refine List.pairwise_cons.mpr ⟨?_, pt⟩
    cases xs with
    | nil => simp
    | cons b tl =>
      have ab := adjacent G br tr cy pos a b tl (hs a (by simp)).2 (hs b (by simp)).1 hm
      subst b
      exact fun z hz => (List.mem_cons.mp hz).elim Eq.symm ((List.pairwise_cons.mp pt).1 z)

private lemma coercive {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (q : V → ℝ) (hq : Continuous q)
    (hp : ∀ x ≠ 0, 0 < q x) (hscale : ∀ (r : ℝ) x, q (r • x) = r ^ 2 * q x) :
    ∃ c > (0 : ℝ), ∀ x, c * ‖x‖ ^ 2 ≤ q x := by
  let _ : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hn : (Metric.sphere (0 : V) 1).Nonempty :=
    ⟨‖v‖⁻¹ • v, by simpa [Metric.mem_sphere, dist_zero_right] using
      norm_smul_inv_norm (𝕜 := ℝ) hv⟩
  obtain ⟨z, hz, hm⟩ := (isCompact_sphere _ _).exists_isMinOn hn hq.continuousOn
  have hz' : z ≠ 0 := by rintro rfl; simp at hz
  refine ⟨q z, hp z hz', fun x => ?_⟩
  by_cases hx : x = 0
  · have H := hscale 0 x
    simp [hx] at H ⊢
    exact H.ge
  · have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have H := hm (show ‖x‖⁻¹ • x ∈ Metric.sphere (0 : V) 1 by
      simpa [Metric.mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hx)
    change q z ≤ q (‖x‖⁻¹ • x) at H
    rw [hscale] at H
    calc q z * ‖x‖ ^ 2 ≤ (‖x‖⁻¹ ^ 2 * q x) * ‖x‖ ^ 2 := by gcongr
         _ = q x := by field_simp

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ G] [NormedAlgebra ℚ D] [CompleteSpace D] in
private lemma cost_le (q : G → ℝ) (hq : ∀ x, 0 ≤ q x) (xs : List G) {x : G}
    (hx : x ∈ xs) : q x ≤ cost G q xs :=
  List.single_le_sum (fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz; exact hq w)
    _ (List.mem_map_of_mem hx)

omit [FiniteDimensional ℝ D] in
private lemma exists_minimal (q : G → ℝ) (hq : Continuous q) (hn : ∀ x, 0 ≤ q x)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (bound : ∀ x, c * ‖x‖ ^ 2 ≤ q x)
    (xs : List G) (small : cost G q xs < c * r ^ 2) :
    ∃ ys : List G, word G ys = word G xs ∧ minimal G q ys ∧ ∀ z ∈ ys, ‖z‖ < r := by
  let _ : ProperSpace G := FiniteDimensional.proper ℝ G
  let n := xs.length
  let K := (univ.pi (fun _ : Fin n => Metric.closedBall (0 : G) r)) ∩
    {f : Fin n → G | word G (List.ofFn f) = word G xs}
  have hw : Continuous (fun f : Fin n → G => word G (List.ofFn f)) := by
    simp only [word, List.ofFn_eq_map, List.map_map]
    apply continuous_list_prod
    intro i _
    exact exp_continuous.comp (continuous_subtype_val.comp (continuous_apply i))
  have he : Continuous (fun f : Fin n → G => cost G q (List.ofFn f)) := by
    simp only [cost, List.ofFn_eq_map, List.map_map]
    exact continuous_list_sum _ (fun i _ => hq.comp (continuous_apply i))
  have hK : IsCompact K := (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).inter_right
    (isClosed_eq hw continuous_const)
  have sm {ys : List G} (h : cost G q ys ≤ cost G q xs) (z : G) (hz : z ∈ ys) : ‖z‖ < r := by
    have H := (bound z).trans ((cost_le G q hn ys hz).trans h)
    have h₂ := (mul_lt_mul_iff_right₀ hc).mp (H.trans_lt small)
    nlinarith [norm_nonneg z]
  have init : xs.get ∈ K := by
    refine ⟨fun i _ => ?_, by simp [List.ofFn_get]⟩
    simpa [Metric.mem_closedBall] using (sm le_rfl _ (xs.get_mem i)).le
  obtain ⟨f, hf, hmin⟩ := hK.exists_isMinOn ⟨_, init⟩ he.continuousOn
  have le : cost G q (List.ofFn f) ≤ cost G q xs := by simpa [List.ofFn_get] using hmin init
  refine ⟨_, hf.2, ?_, sm le⟩
  intro ys hl hw'
  by_cases h : cost G q ys ≤ cost G q xs
  · have hl' : ys.length = n := by simpa using hl
    let g (i : Fin n) := ys.get (i.cast hl'.symm)
    have hg : List.ofFn g = ys := by
      apply List.ext_getElem
      · simpa using hl'.symm
      · intro i hi hj
        simp [g]
    have hgK : g ∈ K := by
      refine ⟨fun i _ => ?_, by change word G (List.ofFn g) = _; rw [hg, hw', hf.2]⟩
      simpa [g, Metric.mem_closedBall] using (sm h _ (ys.get_mem (i.cast hl'.symm))).le
    simpa [hg] using hmin hgK
  · exact le.trans (le_of_not_ge h)

include br in
private lemma product_exp (tr : D →L[ℝ] ℝ) (cy : ∀ a b, tr (a * b) = tr (b * a))
    (pos : ∀ z : G, z ≠ 0 → 0 < energy G tr z) (a b : G) :
    ∃ z : G, exp z.val = exp a.val * exp b.val := by
  cases subsingleton_or_nontrivial G with
  | inl h =>
    have ha := Subsingleton.elim a 0
    have hb := Subsingleton.elim b 0
    exact ⟨0, by simp [ha, hb]⟩
  | inr h =>
    let _ : CompleteSpace G := FiniteDimensional.complete ℝ G
    let q := energy G tr
    have hq : Continuous q := by unfold q energy; fun_prop
    have scale (r : ℝ) (x : G) : q (r • x) = r ^ 2 * q x := by
      simp [q, energy, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, pow_two, mul_assoc]
    have hn (z : G) : 0 ≤ q z := by
      by_cases hz : z = 0
      · simp [q, energy, hz]
      · exact (pos z hz).le
    obtain ⟨c, hc, bound⟩ := coercive q hq pos scale
    have hu : ∀ᶠ z in 𝓝 (0 : G), IsUnit (diffOn G z) := by
      apply (smooth_diffOn G).continuous.continuousAt.eventually
      apply (Units.isOpen (R := G →L[ℝ] G)).mem_nhds
      change IsUnit (diffOn G 0)
      rw [diffOn_zero]
      exact isUnit_one
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hu
    have hd : 0 < c * r ^ 2 := by positivity
    obtain ⟨k, hk⟩ := exists_nat_gt ((q a + q b) / (c * r ^ 2))
    have hk₀ : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity [hn a, hn b]) hk
    -- Splitting one exponential into k equal factors divides its total energy by k.
    let block (x : G) := List.replicate k ((k : ℝ)⁻¹ • x)
    have wb (x : G) : word G (block x) = exp x.val := by
      simp only [word, block, List.map_replicate, List.prod_replicate, Submodule.coe_smul_of_tower,
        ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk₀.ne', one_smul]
    have cb (x : G) : cost G q (block x) = q x / k := by
      simp [cost, block, List.sum_replicate, nsmul_eq_mul, scale]
      field_simp
    let xs := block a ++ block b
    have small : cost G q xs < c * r ^ 2 := by
      change cost G q (block a ++ block b) < _
      rw [show cost G q (block a ++ block b) = cost G q (block a) + cost G q (block b) by
        simp [cost], cb, cb, ← add_div, div_lt_iff₀ hk₀]
      simpa [mul_comm] using (div_lt_iff₀ hd).mp hk
    obtain ⟨ys, hy, hm, hs⟩ := exists_minimal G q hq hn hc hr bound xs small
    have hp := minimizing_pairwise G br tr cy pos ys (fun z hz => by
      have h := hs z hz
      exact ⟨hball z (by simpa using h), hball (-z) (by simpa using h)⟩) hm
    have hword : word G ys = exp a.val * exp b.val := by
      rw [hy]
      exact (show word G xs = word G (block a) * word G (block b) by simp [xs, word]).trans
        (by rw [wb, wb])
    cases ys with
    | nil => exact ⟨0, by simpa [word] using hword⟩
    | cons x zs =>
      have heq : x :: zs = List.replicate (x :: zs).length x := List.eq_replicate_iff.mpr
        ⟨rfl, fun z hz => (List.mem_cons.mp hz).elim id
          (fun hz => ((List.pairwise_cons.mp hp).1 z hz).symm)⟩
      refine ⟨(x :: zs).length • x, ?_⟩
      change exp ((x :: zs).length • x.val) = _
      rw [exp_nsmul, ← hword]
      conv_rhs => rw [heq]
      simp only [word, List.map_replicate, List.prod_replicate]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℂ E]

private def realTrace : (E →L[ℂ] E) →L[ℝ] ℝ :=
  Complex.reCLM.comp (((LinearMap.trace ℂ E).restrictScalars ℝ).comp
    (ContinuousLinearMap.coeLM ℝ (R := ℂ))).toContinuousLinearMap

private lemma trace_pos (G : Submodule ℝ (E →L[ℂ] E))
    (hG : ∀ x : G, x.val.adjoint = -x.val) (x : G) (hx : x ≠ 0) :
    0 < energy G realTrace x := by
  let b := stdOrthonormalBasis ℂ E
  have he : energy G realTrace x = ∑ i, ‖x.val (b i)‖ ^ 2 := by
    change -(LinearMap.trace ℂ E (x.val * x.val).toLinearMap).re = _
    rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := x.val.adjoint_inner_left (x.val (b i)) (b i)
    rw [hG] at hi
    change -(inner ℂ (b i) (x.val (x.val (b i)))).re = _
    rw [← hi]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [he]
  apply Finset.sum_pos' (fun i _ => sq_nonneg _)
  by_contra! h
  apply hx
  apply Subtype.ext
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  have hz : ‖x.val (b i)‖ ^ 2 = 0 := le_antisymm (h i (Finset.mem_univ _)) (sq_nonneg _)
  simpa using (sq_eq_zero_iff.mp hz)

private lemma solve (A B : E →L[ℂ] E) (hA : A.adjoint = -A) (hB : B.adjoint = -B) :
    letI : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
    letI : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
    ∃ C ∈ LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E)),
      exp C = exp A * exp B := by
  let _ : LieRing (E →L[ℂ] E) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℝ (E →L[ℂ] E) := LieAlgebra.ofAssociativeAlgebra
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  let L := LieSubalgebra.lieSpan ℝ (E →L[ℂ] E) ({A, B} : Set (E →L[ℂ] E))
  let S : LieSubalgebra ℝ (E →L[ℂ] E) :=
    { skewAdjoint.submodule ℝ (E →L[ℂ] E) with
      lie_mem' := by
        intro x y hx hy
        change star x = -x at hx
        change star y = -y at hy
        change star (x * y - y * x) = -(x * y - y * x)
        simp [star_sub, star_mul, hx, hy] }
  have le : L ≤ S := LieSubalgebra.lieSpan_le.mpr (by
    rintro z (rfl | hz)
    · exact hA
    · obtain rfl : z = B := hz
      exact hB)
  have br' : ∀ x ∈ L.toSubmodule, ∀ y ∈ L.toSubmodule, x * y - y * x ∈ L.toSubmodule :=
    fun _ hx _ hy => L.lie_mem hx hy
  let a : L.toSubmodule := ⟨A, LieSubalgebra.subset_lieSpan (by simp)⟩
  let b : L.toSubmodule := ⟨B, LieSubalgebra.subset_lieSpan (by simp)⟩
  have cy (x y : E →L[ℂ] E) : realTrace (x * y) = realTrace (y * x) :=
    congrArg Complex.re (LinearMap.trace_mul_comm ℂ x.toLinearMap y.toLinearMap)
  obtain ⟨z, hz⟩ := product_exp L.toSubmodule br' realTrace cy
    (trace_pos L.toSubmodule fun x => le x.property) a b
  exact ⟨z.val, z.property, hz⟩

end

end OMA.P_mo_351946

theorem OMA.rootSolution_mo_351946 : type_of% @OMA.S_mo_351946.main := by
  intro E _ _ _ _ A B h
  exact OMA.P_mo_351946.solve A B h.1 h.2

-- Step proof (proverF2u for @YevhenDiachenko0): a direct consequence of the copied root theorem.
theorem OMA.solution : OMA.R_mo_351946_R1.H2 :=
  fun n _ A B hA hB _ => OMA.rootSolution_mo_351946 (EuclideanSpace ℂ (Fin n)) A B ⟨hA, hB⟩

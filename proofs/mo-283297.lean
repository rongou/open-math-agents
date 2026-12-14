import OMAStatements.S_mo_283297

/- Crux. For every η α μ : ℝ there exists K : ℝ with 1 ≤ K such that
for every v : Jet, z w : C(Span, Jet), n : ℕ and x : Span,
  dist (((step η α μ v)^[n] z) x) (((step η α μ v)^[n] w) x)
    ≤ (K^n / (n.factorial : ℝ) * dist z w) * (x : ℝ)^n.
-/

open OMA.S_mo_283297 Set Filter
open Function hiding extend
open scoped Topology NNReal

namespace Beam

variable {η α μ : ℝ}

lemma field_sub (η α μ t : ℝ) (u v : Jet) :
    field η α μ t u - field η α μ t v = field η α μ t (u - v) := by
  ext i
  fin_cases i <;> simp [field] <;> ring

lemma field_bound (η α μ : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ Span, ∀ u v : Jet,
      ‖field η α μ t u - field η α μ t v‖ ≤ K * dist u v := by
  let c (t : ℝ) := (‖b α t‖ + ‖t + α‖ + ‖μ‖) / ‖η‖
  have hc : Continuous c := by unfold c b; fun_prop
  obtain ⟨s, _, hs⟩ := isCompact_Icc.exists_isMaxOn
    (show (Span : Set ℝ).Nonempty from ⟨0, zeroEnd.property⟩) hc.continuousOn
  let K := max 1 (c s)
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K, hk, ?_⟩
  intro t ht u v
  rw [field_sub, dist_eq_norm]
  let d := u - v
  have hcoord (i : Fin 4) : ‖d i‖ ≤ K * ‖d‖ :=
    (norm_le_pi_norm d i).trans (le_mul_of_one_le_left (norm_nonneg d) hk)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hk) (norm_nonneg _))).mpr
  intro i
  fin_cases i
  · exact hcoord 1
  · exact hcoord 2
  · exact hcoord 3
  · change ‖(b α t * d 2 - (t + α) * d 1 + μ * d 0) / η‖ ≤ K * ‖d‖
    rw [norm_div]
    calc
      _ ≤ ((‖b α t‖ + ‖t + α‖ + ‖μ‖) * ‖d‖) / ‖η‖ := by
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        refine (norm_add_le _ _).trans ?_
        rw [add_mul _ ‖μ‖, add_mul ‖b α t‖]
        refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
        all_goals
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm d _) (norm_nonneg _)
      _ = c t * ‖d‖ := by unfold c; ring
      _ ≤ K * ‖d‖ :=
        mul_le_mul_of_nonneg_right ((hs ht).trans (le_max_right _ _)) (norm_nonneg _)

lemma integrand_cont (η α μ : ℝ) (z : C(Span, Jet)) :
    Continuous (fun t => field η α μ t (extend z t)) :=
  (fieldMap η α μ).continuous.comp (continuous_id.prodMk (extendMap z).continuous)

lemma extend_at (z : C(Span, Jet)) {t : ℝ} (ht : t ∈ Span) :
    extend z t = z ⟨t, ht⟩ := by
  unfold extend
  rw [projIcc_of_mem _ ht]

lemma iter_bound (η α μ : ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (v : Jet) (z w : C(Span, Jet)) (n : ℕ) (x : Span),
      dist (((step η α μ v)^[n] z) x) (((step η α μ v)^[n] w) x) ≤
        (K ^ n / (n.factorial : ℝ) * dist z w) * (x : ℝ) ^ n := by
  obtain ⟨K, hk, hK⟩ := field_bound η α μ
  refine ⟨K, hk, ?_⟩
  intro v z w n
  induction n with
  | zero =>
    intro x
    simpa using (ContinuousMap.dist_apply_le_dist (f := z) (g := w) x)
  | succ n ih =>
    intro x
    let Z := (step η α μ v)^[n] z
    let W := (step η α μ v)^[n] w
    let A := K ^ n / (n.factorial : ℝ) * dist z w
    rw [iterate_succ_apply', iterate_succ_apply', dist_eq_norm]
    change ‖ODE.picard (field η α μ) 0 v (extend Z) x -
      ODE.picard (field η α μ) 0 v (extend W) x‖ ≤ _
    rw [ODE.picard_apply, ODE.picard_apply, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((integrand_cont η α μ Z).intervalIntegrable _ _)
        ((integrand_cont η α μ W).intervalIntegrable _ _)]
    calc
      _ ≤ ∫ t : ℝ in 0..(x : ℝ), (K * A) * t ^ n := by
        apply intervalIntegral.norm_integral_le_of_norm_le x.property.1 _ (by
          exact (show Continuous (fun t : ℝ => K * A * t ^ n) by fun_prop).intervalIntegrable _ _)
        filter_upwards with t ht
        have h : t ∈ Span := ⟨ht.1.le, ht.2.trans x.property.2⟩
        refine (hK t h _ _).trans ?_
        rw [extend_at Z h, extend_at W h, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih ⟨t, h⟩) (zero_le_one.trans hk)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : n + 1 ≠ 0),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ K]
        unfold A
        have hf : (n.factorial : ℝ) ≠ 0 := by positivity
        field_simp

lemma solve_step (η α μ : ℝ) (v : Jet) :
    ∃ p : C(Span, Jet), IsFixedPt (step η α μ v) p ∧
      (∀ z, Tendsto (fun n : ℕ => (step η α μ v)^[n] z) atTop (𝓝 p)) ∧
      ∀ q, IsFixedPt (step η α μ v) q → q = p := by
  obtain ⟨K, hk, hK⟩ := iter_bound η α μ
  have hk0 := zero_le_one.trans hk
  let a (n : ℕ) := K ^ n / (n.factorial : ℝ)
  have ha (n) : 0 ≤ a n := by unfold a; positivity
  have hlim : Tendsto a atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial K).tendsto_atTop_zero
  have hdist (n : ℕ) (z w : C(Span, Jet)) :
      dist ((step η α μ v)^[n] z) ((step η α μ v)^[n] w) ≤ a n * dist z w := by
    have hpos := mul_nonneg (ha n) (dist_nonneg (x := z) (y := w))
    apply (ContinuousMap.dist_le hpos).mpr
    intro x
    exact (hK v z w n x).trans
      (mul_le_of_le_one_right hpos (pow_le_one₀ x.property.1 x.property.2))
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  let L : ℝ≥0 := ⟨a n, ha n⟩
  have hc : ContractingWith L ((step η α μ v)^[n]) :=
    ⟨show L < 1 from hn, LipschitzWith.of_dist_le_mul (hdist n)⟩
  let p := ContractingWith.fixedPoint _ hc
  have hp : IsFixedPt (step η α μ v) p := hc.isFixedPt_fixedPoint_iterate
  refine ⟨p, hp, ?_, fun q hq => hc.fixedPoint_unique (hq.iterate n)⟩
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun i => a i * dist z p) atTop (𝓝 0) by
      simpa using hlim.mul_const (dist z p)) (fun _ => dist_nonneg)
  intro i
  have h := hdist i z p
  rw [(hp.iterate i).eq] at h
  exact h


def Solves (η α μ : ℝ) (u : ℝ → Jet) : Prop :=
  ∀ x ∈ Span, HasDerivWithinAt u (field η α μ x (u x)) Span x

lemma b_deriv (α x : ℝ) : HasDerivAt (b α) (-(x + α)) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).div_const 2).add
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).const_mul α) using 1 <;>
    first | rfl | simp only [id_eq] <;> ring

lemma b_mul_deriv {u : ℝ → Jet} {x : ℝ} (hx : x ∈ Span)
    (h : HasDerivWithinAt (fun t => u t 1) (u x 2) Span x) :
    derivWithin (fun t => b α t * u t 1) Span x =
      b α x * u x 2 - (x + α) * u x 1 := by
  change derivWithin (b α * fun t => u t 1) Span x = _
  rw [(((b_deriv α x).hasDerivWithinAt (s := Span)).mul h).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx)]
  ring

lemma ode_iff (u : ℝ → Jet) (x : ℝ) (hx : x ∈ Span) :
    HasDerivWithinAt u (field η α μ x (u x)) Span x ↔
    HasDerivWithinAt (fun t => u t 0) (u x 1) Span x ∧
    HasDerivWithinAt (fun t => u t 1) (u x 2) Span x ∧
    HasDerivWithinAt (fun t => u t 2) (u x 3) Span x ∧
    HasDerivWithinAt (fun t => u t 3)
      ((derivWithin (fun t => b α t * u t 1) Span x + μ * u x 0) / η) Span x := by
  rw [hasDerivWithinAt_pi]
  constructor
  · intro h
    have h1 : HasDerivWithinAt (fun t => u t 1) (u x 2) Span x := by
      simpa [field] using h 1
    exact ⟨by simpa [field] using h 0, h1, by simpa [field] using h 2,
      by simpa [field, b_mul_deriv hx h1] using h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · simpa [field] using h0
    · simpa [field] using h1
    · simpa [field] using h2
    · simpa [field, b_mul_deriv hx h1] using h3

lemma fixed_initial {v : Jet} {p : C(Span, Jet)}
    (hp : IsFixedPt (step η α μ v) p) : extend p 0 = v := by
  have h := congrArg (fun z : C(Span, Jet) => z zeroEnd) hp.eq
  change ODE.picard (field η α μ) 0 v (extend p) 0 = p zeroEnd at h
  rw [extend_at p (t := 0) zeroEnd.property]
  change p zeroEnd = v
  simpa [ODE.picard_apply] using h.symm

lemma fixed_solves {v : Jet} {p : C(Span, Jet)}
    (hp : IsFixedPt (step η α μ v) p) : Solves η α μ (extend p) := by
  intro x hx
  have heq (t : ℝ) (ht : t ∈ Span) :
      extend p t = ODE.picard (field η α μ) 0 v (extend p) t := by
    rw [extend_at p ht]
    exact (congrArg (fun z : C(Span, Jet) => z ⟨t, ht⟩) hp.eq).symm
  exact (ODE.hasDerivWithinAt_picard_Icc (f := field η α μ) (u := univ)
    (α := extend p) zeroEnd.property
    (fieldMap η α μ).continuous.continuousOn (extendMap p).continuous.continuousOn
    (fun _ _ => mem_univ _) v hx).congr heq (heq x hx)

def restriction {u : ℝ → Jet} (hu : ContinuousOn u Span) : C(Span, Jet) :=
  ⟨fun x => u x, continuousOn_iff_continuous_restrict.mp hu⟩

lemma solves_fixed {u : ℝ → Jet} (hu : Solves η α μ u) (hc : ContinuousOn u Span) :
    IsFixedPt (step η α μ (u 0)) (restriction hc) := by
  apply ContinuousMap.ext
  intro x
  have hcont : ContinuousOn u (Icc 0 (x : ℝ)) :=
    hc.mono (Icc_subset_Icc_right x.property.2)
  have hd (t : ℝ) (ht : t ∈ Ioo 0 (x : ℝ)) :
      HasDerivAt u (field η α μ t (extend (restriction hc) t)) t := by
    have ht' : t ∈ Span := ⟨ht.1.le, (ht.2.trans_le x.property.2).le⟩
    rw [extend_at (restriction hc) ht']
    exact (hu t ht').hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le x.property.2))
  change ODE.picard (field η α μ) 0 (u 0) (extend (restriction hc)) x = u x
  rw [ODE.picard_apply,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.property.1 hcont hd
      ((integrand_cont η α μ (restriction hc)).intervalIntegrable _ _),
    add_sub_cancel]

lemma field_combo (t a d : ℝ) (u w : Jet) :
    field η α μ t (a • u + d • w) =
      a • field η α μ t u + d • field η α μ t w := by
  ext i
  fin_cases i <;> simp [field, smul_eq_mul] <;> ring

lemma solves_combo {u w : ℝ → Jet} (hu : Solves η α μ u) (hw : Solves η α μ w)
    (a d : ℝ) : Solves η α μ (fun x => a • u x + d • w x) := by
  intro x hx
  change HasDerivWithinAt (fun t => a • u t + d • w t)
    (field η α μ x (a • u x + d • w x)) Span x
  rw [field_combo]
  exact ((hu x hx).const_smul a).add ((hw x hx).const_smul d)

lemma solves_unique {u w : ℝ → Jet} (hu : Solves η α μ u) (hw : Solves η α μ w)
    (h : u 0 = w 0) : EqOn u w Span := by
  have huc : ContinuousOn u Span := fun x hx => (hu x hx).continuousWithinAt
  have hwc : ContinuousOn w Span := fun x hx => (hw x hx).continuousWithinAt
  obtain ⟨p, _, _, huniq⟩ := solve_step η α μ (u 0)
  have hf := solves_fixed hw hwc
  rw [← h] at hf
  have heq := (huniq _ (solves_fixed hu huc)).trans (huniq _ hf).symm
  intro x hx
  exact congrArg (fun z : C(Span, Jet) => z ⟨x, hx⟩) heq

lemma deriv_eq_zero {f : ℝ → ℝ} {k x : ℝ} (hx : x ∈ Span)
    (h : HasDerivWithinAt f k Span x) (hz : ∀ t ∈ Span, f t = 0) : k = 0 := by
  have hd := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) x hx
  have hzero : HasDerivWithinAt f 0 Span x :=
    (hasDerivWithinAt_const x Span (0 : ℝ)).congr hz (hz x hx)
  exact (h.derivWithin hd).symm.trans (hzero.derivWithin hd)

lemma solves_coords_eq_zero {u : ℝ → Jet} (hu : Solves η α μ u)
    (hz : ∀ t ∈ Span, u t 0 = 0) : ∀ t ∈ Span, u t = 0 := by
  have h1 (x : ℝ) (hx : x ∈ Span) : u x 1 = 0 :=
    deriv_eq_zero hx ((ode_iff u x hx).mp (hu x hx)).1 hz
  have h2 (x : ℝ) (hx : x ∈ Span) : u x 2 = 0 :=
    deriv_eq_zero hx ((ode_iff u x hx).mp (hu x hx)).2.1 h1
  have h3 (x : ℝ) (hx : x ∈ Span) : u x 3 = 0 :=
    deriv_eq_zero hx ((ode_iff u x hx).mp (hu x hx)).2.2.1 h2
  intro x hx
  ext i
  fin_cases i
  · exact hz x hx
  · exact h1 x hx
  · exact h2 x hx
  · exact h3 x hx

lemma det_iff_kernel (A B C D : ℝ) :
    A * D - B * C = 0 ↔
      ∃ a d : ℝ, (a ≠ 0 ∨ d ≠ 0) ∧ a * A + d * B = 0 ∧ a * C + d * D = 0 := by
  constructor
  · intro h
    by_cases hrow : B ≠ 0 ∨ -A ≠ 0
    · refine ⟨B, -A, hrow, by ring, ?_⟩
      linear_combination -h
    · have hA : A = 0 := by simpa using (not_or.mp hrow).2
      have hB : B = 0 := by simpa using (not_or.mp hrow).1
      by_cases hrow' : D ≠ 0 ∨ -C ≠ 0
      · exact ⟨D, -C, hrow', by simp [hA, hB], by ring⟩
      · have hC : C = 0 := by simpa using (not_or.mp hrow').2
        exact ⟨1, 0, Or.inl one_ne_zero, by simp [hA], by simp [hC]⟩
  · rintro ⟨a, d, hne, h1, h2⟩
    rcases hne with ha | hd
    · have h : a * (A * D - B * C) = 0 := by
        linear_combination D * h1 - B * h2
      exact (mul_eq_zero.mp h).resolve_left ha
    · have h : d * (A * D - B * C) = 0 := by
        linear_combination A * h2 - C * h1
      exact (mul_eq_zero.mp h).resolve_left hd

end Beam

open Beam

theorem OMA.solution : type_of% @OMA.S_mo_283297.main := by
  intro η α μ _
  obtain ⟨p, hp, hpc, _⟩ := solve_step η α μ curvature
  obtain ⟨q, hq, hqc, _⟩ := solve_step η α μ shear
  refine ⟨p, q, hpc _, hqc _, ?_⟩
  have hp' := fixed_solves hp
  have hq' := fixed_solves hq
  have hinit (a d : ℝ) : a • extend p 0 + d • extend q 0 = ![0, 0, a, d] := by
    rw [fixed_initial hp, fixed_initial hq]
    ext i
    fin_cases i <;> simp [curvature, shear, smul_eq_mul]
  have hend (a d : ℝ) (i : Fin 4) :
      (a • extend p 1 + d • extend q 1) i = a * p oneEnd i + d * q oneEnd i := by
    rw [extend_at p (t := 1) oneEnd.property, extend_at q (t := 1) oneEnd.property]
    rfl
  unfold shootingDet
  rw [det_iff_kernel]
  constructor
  · rintro ⟨u, ⟨x, hx, hxn⟩, h0, h1, h2, h3, hode⟩
    have hu : Solves η α μ u := fun t ht => (ode_iff u t ht).mpr (hode t ht)
    let a := u 0 2
    let d := u 0 3
    have heq : EqOn u (fun t => a • extend p t + d • extend q t) Span := by
      apply solves_unique hu (solves_combo hp' hq' a d)
      change u 0 = a • extend p 0 + d • extend q 0
      rw [hinit]
      ext i
      fin_cases i <;> simp [h0, h1, a, d]
    refine ⟨a, d, ?_, ?_, ?_⟩
    · by_contra! h
      apply hxn
      have he := congrFun (heq hx) (0 : Fin 4)
      simpa [h.1, h.2] using he
    · have he := congrFun (heq oneEnd.property) (2 : Fin 4)
      exact (hend a d 2).symm.trans (he.symm.trans h2)
    · have he := congrFun (heq oneEnd.property) (3 : Fin 4)
      exact (hend a d 3).symm.trans (he.symm.trans h3)
  · rintro ⟨a, d, hn, h2, h3⟩
    let u : ℝ → Jet := fun t => a • extend p t + d • extend q t
    have hu : Solves η α μ u := solves_combo hp' hq' a d
    have hu0 : u 0 = ![0, 0, a, d] := hinit a d
    refine ⟨u, ?_, by simp [hu0], by simp [hu0], (hend a d 2).trans h2,
      (hend a d 3).trans h3, fun x hx => (ode_iff u x hx).mp (hu x hx)⟩
    by_contra! hz
    have he := hu0.symm.trans (solves_coords_eq_zero hu hz 0 zeroEnd.property)
    have ha : a = 0 := by simpa using congrFun he (2 : Fin 4)
    have hd : d = 0 := by simpa using congrFun he (3 : Fin 4)
    exact hn.elim (fun h => h ha) (fun h => h hd)

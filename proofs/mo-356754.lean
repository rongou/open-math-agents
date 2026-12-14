import OMAStatements.S_mo_356754

/- Crux. For all bDim eDim : ℕ and all types B and E with topologies and
   charted spaces modeled on EuclideanSpace ℝ (Fin bDim) and
   EuclideanSpace ℝ (Fin eDim), respectively, the following holds for every
   π : E → B, every P Q : PrincipalAction π with SameFiberOrientation P Q,
   every n : ℕ with 0 < n, every p : E, and every z : Circle with z^n = 1.
   Let θ(w) be the unique angle in [0, 2π) of w, and let rot(Q,p,q) be the
   unique circle element taking p to q under Q when π(p) = π(q).
   Define S(p) by acting on p under Q by the exponential of
   (1/n) ∑_{0 ≤ k < n} θ(rot(Q,p,P.act p (exp(2πk/n)))).
   Then S(P.act p z) = Q.act (S(p)) z. -/

namespace OMA.S_mo_356754

open scoped Manifold ContDiff BigOperators Topology
open Set Filter Circle

universe u v

variable {B : Type u} {E : Type v} {bDim eDim : ℕ}
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin bDim)) B]
  [TopologicalSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin eDim)) E]
  {π : E → B}

private theorem coord_act (P : PrincipalAction (bDim := bDim) (eDim := eDim) π) (c : PrincipalChart (bDim := bDim) (eDim := eDim) π P.act)
    {p : E} (hp : π p ∈ c.domain) (z : Circle) :
    c.coord (P.act p z) = c.coord p * z := by
  calc
    c.coord (P.act p z) = c.coord (P.act (c.fromProd (π p, c.coord p)) z) := by
      rw [c.left_inv p hp]
    _ = c.coord (c.fromProd (π p, c.coord p * z)) := by rw [c.equivariant _ hp]
    _ = c.coord p * z := c.right_inv _ hp _

private noncomputable def rot (P : PrincipalAction (bDim := bDim) (eDim := eDim) π) (p q : E) : Circle :=
  ((P.chart (π p)).coord p)⁻¹ * (P.chart (π p)).coord q

private theorem act_rot (P : PrincipalAction (bDim := bDim) (eDim := eDim) π) {p q : E} (h : π p = π q) : P.act p (rot P p q) = q := by
  let c := P.chart (π p)
  have hp : π p ∈ c.domain := P.mem_chart _
  have hq : π q ∈ c.domain := h ▸ hp
  change P.act p ((c.coord p)⁻¹ * c.coord q) = q
  calc
    P.act p ((c.coord p)⁻¹ * c.coord q) =
        P.act (c.fromProd (π p, c.coord p)) ((c.coord p)⁻¹ * c.coord q) := by
      rw [c.left_inv p hp]
    _ = c.fromProd (π p, c.coord p * ((c.coord p)⁻¹ * c.coord q)) :=
      (c.equivariant _ hp _ _).symm
    _ = q := by rw [← mul_assoc, mul_inv_cancel, one_mul, h, c.left_inv q hq]

private theorem act_injective (P : PrincipalAction (bDim := bDim) (eDim := eDim) π) (p : E) : Function.Injective (P.act p) := by
  intro z w h
  have he := congrArg (P.chart (π p)).coord h
  rw [coord_act P _ (P.mem_chart (π p)), coord_act P _ (P.mem_chart (π p))] at he
  exact mul_left_cancel he

private theorem rot_in_chart (P : PrincipalAction (bDim := bDim) (eDim := eDim) π)
    (c : PrincipalChart (bDim := bDim) (eDim := eDim) π P.act)
    {p q : E} (hp : π p ∈ c.domain) (h : π p = π q) :
    rot P p q = (c.coord p)⁻¹ * c.coord q := by
  have he := coord_act P c hp (rot P p q)
  rw [act_rot P h] at he
  rw [he, ← mul_assoc, inv_mul_cancel, one_mul]

private theorem rot_self (P : PrincipalAction (bDim := bDim) (eDim := eDim) π) (p : E) : rot P p p = 1 := by
  exact act_injective P p ((act_rot P rfl).trans (P.one_act p).symm)

private noncomputable def period : ℝ := 2 * Real.pi

private theorem period_pos : 0 < period := by
  unfold period
  positivity

private noncomputable def step (n : ℕ) : ℝ := period / n

private noncomputable def grid (n j : ℕ) : Circle := Circle.exp ((j : ℝ) * step n)

private theorem grid_add (n j k : ℕ) : grid n (j + k) = grid n j * grid n k := by
  simp only [grid, Nat.cast_add, add_mul, Circle.exp_add]

private theorem grid_zero (n : ℕ) : grid n 0 = 1 := by simp [grid]

private noncomputable def window (n : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, a (j + k)) / n

private theorem window_shift (n : ℕ) (a : ℕ → ℝ)
    (hperiod : ∀ j, a (j + n) = a j + period) (j : ℕ) :
    window n a j = window n a 0 + (j : ℝ) * step n := by
  have hstep (i : ℕ) : window n a (i + 1) = window n a i + step n := by
    have hs :
        (∑ k ∈ Finset.range n, a (i + 1 + k)) + a i =
          (∑ k ∈ Finset.range n, a (i + k)) + a (i + n) := by
      calc
        _ = ∑ k ∈ Finset.range (n + 1), a (i + k) := by
          rw [Finset.sum_range_succ']
          simp only [Nat.add_zero]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          congr 1
          omega
        _ = _ := Finset.sum_range_succ _ _
    unfold window step
    rw [← add_div]
    congr 1
    rw [hperiod] at hs
    linarith
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hstep, ih, Nat.cast_succ]
    ring

private noncomputable def angle (z : Circle) : ℝ := by
  classical
  exact if z = 1 then 0 else Complex.arg (↑(z / Circle.exp Real.pi) : ℂ) + Real.pi

private theorem exp_eq_one_period (t : ℝ) :
    Circle.exp t = 1 ↔ ∃ k : ℤ, t = (k : ℝ) * period := by
  constructor
  · intro ht
    have hc : Complex.exp ((t : ℂ) * Complex.I) = 1 := by
      simpa only [← Circle.coe_exp, ht, Circle.coe_one]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hc
    refine ⟨k, ?_⟩
    simpa [Complex.mul_im, period, mul_assoc] using congrArg Complex.im hk
  · rintro ⟨k, rfl⟩
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_one, Complex.exp_eq_one_iff]
    refine ⟨k, ?_⟩
    unfold period
    push_cast
    ring

private theorem exp_ne_one_of_pos {t : ℝ} (h₀ : 0 < t) (h₁ : t < period) :
    Circle.exp t ≠ 1 := by
  intro he
  obtain ⟨k, rfl⟩ := (exp_eq_one_period t).mp he
  have hk : 0 < k := by
    by_contra! hk
    have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    exact h₀.not_ge (mul_nonpos_of_nonpos_of_nonneg hk' period_pos.le)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  exact h₁.not_ge (by simpa using mul_le_mul_of_nonneg_right hk' period_pos.le)

private theorem angle_exp {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < period) :
    angle (Circle.exp t) = t := by
  rcases h₀.eq_or_lt with he | hp
  · subst t
    simp [angle]
  rw [angle, if_neg (exp_ne_one_of_pos hp h₁), ← Circle.exp_sub]
  unfold period at h₁
  rw [Circle.arg_exp (by linarith : -Real.pi < t - Real.pi)
    (by linarith : t - Real.pi ≤ Real.pi)]
  ring

private theorem exp_angle (z : Circle) : Circle.exp (angle z) = z := by
  by_cases h : z = 1
  · simp [angle, h]
  rw [angle, if_neg h, Circle.exp_add, Circle.exp_arg, div_mul_cancel]

private theorem angle_nonneg (z : Circle) : 0 ≤ angle z := by
  unfold angle
  split
  · exact le_rfl
  · linarith [Complex.neg_pi_lt_arg (↑(z / Circle.exp Real.pi) : ℂ)]

private theorem exists_grid_of_pow_eq_one (n : ℕ) (hn : 0 < n)
    {z : Circle} (hz : z ^ n = 1) : ∃ j : ℕ, grid n j = z := by
  let t := angle z
  have ht : Circle.exp t = z := exp_angle z
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : Circle.exp ((n : ℝ) * t) = 1 := by
    rw [← nsmul_eq_mul, Circle.exp_nsmul, ht, hz]
  obtain ⟨k, hk⟩ := (exp_eq_one_period _).mp he
  have hk₀ : 0 ≤ k := by
    by_contra! hneg
    have hneg' : (k : ℝ) < 0 := by exact_mod_cast hneg
    have h := mul_neg_of_neg_of_pos hneg' period_pos
    rw [← hk] at h
    exact h.not_ge (mul_nonneg hn'.le (angle_nonneg z))
  refine ⟨k.toNat, ?_⟩
  have hcast : (k.toNat : ℝ) = (k : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hk₀
  rw [← ht, grid, step, hcast, ← mul_div_assoc, ← hk, mul_comm, mul_div_cancel_right₀ _ hn'.ne']

variable (P Q : PrincipalAction (bDim := bDim) (eDim := eDim) π)

private noncomputable def seed (n : ℕ) (p : E) : E :=
  Q.act p (Circle.exp ((∑ k ∈ Finset.range n, angle (rot Q p (P.act p (grid n k)))) / n))

private theorem seed_grid (n : ℕ) (hn : 0 < n) (ho : SameFiberOrientation P Q)
    (p : E) (j : ℕ) : seed P Q n (P.act p (grid n j)) = Q.act (seed P Q n p) (grid n j) := by
  obtain ⟨l, _, hl, hperiod, hact⟩ := ho p
  let a := fun i : ℕ => l ((i : ℝ) * step n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < step n := div_pos period_pos hn'
  have hnt : (n : ℝ) * step n = period := by
    unfold step
    field_simp
  have ha (i : ℕ) : a (i + n) = a i + period := by
    dsimp only [a]
    rw [Nat.cast_add, add_mul, hnt]
    exact hperiod _
  have hpa (i : ℕ) : P.act p (grid n i) = Q.act p (Circle.exp (a i)) := hact _
  have hseed (i : ℕ) : seed P Q n (P.act p (grid n i)) =
      Q.act p (Circle.exp (window n a i)) := by
    have hangle (k : ℕ) (hk : k ∈ Finset.range n) :
        angle (rot Q (P.act p (grid n i)) (P.act (P.act p (grid n i)) (grid n k))) =
          a (i + k) - a i := by
      have hk' : k < n := Finset.mem_range.mp hk
      have hlo : a i ≤ a (i + k) := by
        apply hl.monotone
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right i k) ht.le
      have hhi : a (i + k) < a i + period := by
        rw [← ha]
        apply hl
        exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_left hk' i) ht
      have hr :
          rot Q (P.act p (grid n i)) (P.act (P.act p (grid n i)) (grid n k)) =
            Circle.exp (a (i + k) - a i) := by
        apply act_injective Q (P.act p (grid n i))
        rw [act_rot Q (P.over_base _ _).symm, P.mul_act, ← grid_add, hpa (i + k), hpa i,
          Q.mul_act, ← Circle.exp_add, add_sub_cancel]
      rw [hr, angle_exp (sub_nonneg.mpr hlo) (by linarith)]
    have hs :
        (∑ k ∈ Finset.range n,
          angle (rot Q (P.act p (grid n i)) (P.act (P.act p (grid n i)) (grid n k)))) =
          (∑ k ∈ Finset.range n, a (i + k)) - (n : ℝ) * a i := by
      rw [Finset.sum_congr rfl hangle, Finset.sum_sub_distrib]
      simp [nsmul_eq_mul]
    unfold seed
    rw [hs, sub_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn'.ne', hpa, Q.mul_act,
      ← Circle.exp_add]
    congr 2
    unfold window
    ring
  have hzero := hseed 0
  rw [grid_zero, P.one_act] at hzero
  rw [hseed, window_shift n a ha, hzero, Q.mul_act, grid, Circle.exp_add]

private theorem seed_root (n : ℕ) (hn : 0 < n) (ho : SameFiberOrientation P Q)
    (p : E) (z : Circle) (hz : z ^ n = 1) :
    seed P Q n (P.act p z) = Q.act (seed P Q n p) z := by
  obtain ⟨j, rfl⟩ := exists_grid_of_pow_eq_one n hn hz
  exact seed_grid P Q n hn ho p j

private theorem smooth_arg (z : Circle) (hz : (z : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => Complex.arg (w : ℂ)) z := by
  have hl : ContDiffAt ℝ ∞ Complex.log (z : ℂ) :=
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have ha : ContDiffAt ℝ ∞ Complex.arg (z : ℂ) := by
    have hi := Complex.imCLM.contDiff.contDiffAt.comp (z : ℂ) hl
    convert hi using 1
    funext w
    exact (Complex.log_im w).symm
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  exact ha.contMDiffAt.comp z hc.contMDiffAt

private theorem smooth_angle (z : Circle) (hz : z ≠ 1) :
    ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ angle z := by
  let w := z / Circle.exp Real.pi
  have hw : (w : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, Circle.coe_ne_zero w⟩
    intro h
    have he : Circle.exp Real.pi = w := by rw [← h, Circle.exp_arg]
    apply hz
    calc
      z = w * Circle.exp Real.pi := (div_mul_cancel z _).symm
      _ = 1 := by rw [← he, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hd : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (fun y : Circle => y / Circle.exp Real.pi) z := by
    simp only [div_eq_mul_inv]
    exact contMDiffAt_id.mul contMDiffAt_const
  refine (((smooth_arg w hw).comp z hd).add
    (contMDiffAt_const (c := Real.pi))).congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : Circle | y ≠ 1} := isOpen_ne
  filter_upwards [hopen.mem_nhds hz] with y hy
  exact if_neg hy

private theorem smooth_act_at (P : PrincipalAction (bDim := bDim) (eDim := eDim) π)
    {u : E → E} {v : E → Circle} {x : E}
    (hu : ContMDiffAt (𝓡 eDim) (𝓡 eDim) ∞ u x)
    (hv : ContMDiffAt (𝓡 eDim) (𝓡 1) ∞ v x) :
    ContMDiffAt (𝓡 eDim) (𝓡 eDim) ∞ (fun y => P.act (u y) (v y)) x :=
  P.smooth_act.contMDiffAt.comp x (hu.prodMk hv)

private theorem smooth_rot_at (hπ : ContMDiff (𝓡 eDim) (𝓡 bDim) ∞ π)
    {u v : E → E} {x : E}
    (hu : ContMDiffAt (𝓡 eDim) (𝓡 eDim) ∞ u x)
    (hv : ContMDiffAt (𝓡 eDim) (𝓡 eDim) ∞ v x)
    (hbase : ∀ᶠ y in 𝓝 x, π (u y) = π (v y)) :
    ContMDiffAt (𝓡 eDim) (𝓡 1) ∞ (fun y => rot Q (u y) (v y)) x := by
  let c := Q.chart (π (u x))
  have hx : π (u x) ∈ c.domain := Q.mem_chart _
  have hx' : π (v x) ∈ c.domain := (mem_of_mem_nhds hbase) ▸ hx
  have hopen : IsOpen (π ⁻¹' c.domain) := c.isOpen_domain.preimage hπ.continuous
  have hcu := (c.smooth_coord.contMDiffAt (hopen.mem_nhds hx)).comp x hu
  have hcv := (c.smooth_coord.contMDiffAt (hopen.mem_nhds hx')).comp x hv
  refine (hcu.inv.mul hcv).congr_of_eventuallyEq ?_
  filter_upwards [hu.continuousAt (hopen.mem_nhds hx), hbase] with y hy hy'
  exact rot_in_chart Q c hy hy'

private theorem seed_over_base (n : ℕ) (p : E) : π (seed P Q n p) = π p := Q.over_base _ _

private theorem smooth_seed (hπ : ContMDiff (𝓡 eDim) (𝓡 bDim) ∞ π)
    (n : ℕ) (hn : 0 < n) :
    ContMDiff (𝓡 eDim) (𝓡 eDim) ∞ (seed P Q n) := by
  intro p
  have hsmooth (k : ℕ) (hk : k ∈ Finset.range n) :
      ContMDiffAt (𝓡 eDim) 𝓘(ℝ, ℝ) ∞
        (fun x => angle (rot Q x (P.act x (grid n k)))) p := by
    by_cases hzero : k = 0
    · subst k
      simpa only [grid_zero, P.one_act, rot_self] using
        (contMDiffAt_const (I := 𝓡 eDim) (I' := 𝓘(ℝ, ℝ)) (x := p) (n := ∞)
          (c := angle 1))
    have hgrid : grid n k ≠ 1 := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hd : 0 < step n := div_pos period_pos hn'
      have hk₀ : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hzero
      have hk₁ : (k : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
      apply exp_ne_one_of_pos (mul_pos hk₀ hd)
      calc
        (k : ℝ) * step n < (n : ℝ) * step n := mul_lt_mul_of_pos_right hk₁ hd
        _ = period := by unfold step; field_simp
    have hr : rot Q p (P.act p (grid n k)) ≠ 1 := by
      intro he
      apply hgrid
      apply act_injective P p
      rw [P.one_act, ← act_rot Q (P.over_base _ _).symm, he, Q.one_act]
    exact (smooth_angle _ hr).comp p
      (smooth_rot_at Q hπ contMDiffAt_id
        (smooth_act_at P contMDiffAt_id contMDiffAt_const)
        (Filter.Eventually.of_forall (fun x => (P.over_base x _).symm)))
  have hsum := contMDiffAt_finsetSum (t := Finset.range n) hsmooth
  have hdiv : ContDiff ℝ ∞ (fun t : ℝ => t / n) := contDiff_id.div_const _
  exact smooth_act_at Q contMDiffAt_id
    (contMDiff_circleExp.contMDiffAt.comp p (hdiv.contDiffAt.contMDiffAt.comp p hsum))

private noncomputable def root (n : ℕ) (w : Circle) : Circle :=
  Circle.exp (Complex.arg (w : ℂ) / n)

private theorem root_pow (n : ℕ) (hn : 0 < n) (w : Circle) : root n w ^ n = w := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [root, ← Circle.exp_nsmul, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hn'.ne',
    Circle.exp_arg]

private theorem smooth_root_at_one (n : ℕ) : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (root n) 1 := by
  have harg := smooth_arg 1 (by simpa using Complex.one_mem_slitPlane)
  have hdiv : ContDiff ℝ ∞ (fun t : ℝ => t / n) := contDiff_id.div_const _
  exact contMDiff_circleExp.contMDiffAt.comp 1 (hdiv.contDiffAt.contMDiffAt.comp 1 harg)

private noncomputable def corrected (n : ℕ) (p : E) (r : Circle) : E :=
  Q.act (seed P Q n (P.act p r⁻¹)) r

private theorem corrected_eq (n : ℕ) (hn : 0 < n) (ho : SameFiberOrientation P Q)
    (p : E) {r s : Circle} (h : r ^ n = s ^ n) :
    corrected P Q n p r = corrected P Q n p s := by
  have hpow : (r / s) ^ n = 1 := by rw [div_pow, h, div_self']
  have he : P.act (P.act p r⁻¹) (r / s) = P.act p s⁻¹ := by
    rw [P.mul_act, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul]
  unfold corrected
  rw [← he, seed_root P Q n hn ho _ _ hpow, Q.mul_act, div_mul_cancel]

private theorem corrected_act (n : ℕ) (p : E) (r z : Circle) :
    corrected P Q n (P.act p z) (r * z) = Q.act (corrected P Q n p r) z := by
  unfold corrected
  rw [P.mul_act, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, Q.mul_act]

private theorem corrected_over_base (n : ℕ) (p : E) (r : Circle) :
    π (corrected P Q n p r) = π p := by
  rw [corrected, Q.over_base, seed_over_base P Q, P.over_base]

private theorem equivalent_of_smooth_map (hπ : ContMDiff (𝓡 eDim) (𝓡 bDim) ∞ π)
    (F : E → E) (hF : ContMDiff (𝓡 eDim) (𝓡 eDim) ∞ F)
    (hover : ∀ p, π (F p) = π p)
    (heq : ∀ p z, F (P.act p z) = Q.act (F p) z) : PrincipalEquivalent P Q := by
  classical
  have hinj : Function.Injective F := by
    intro p q h
    have hpq : π p = π q := (hover p).symm.trans ((congrArg π h).trans (hover q))
    have hrot : Q.act (F p) (rot P p q) = Q.act (F p) 1 := by
      rw [← heq, act_rot P hpq, Q.one_act, h]
    have hrot' := act_injective Q (F p) hrot
    simpa only [hrot', P.one_act] using (act_rot P hpq)
  have hsurj : Function.Surjective F := by
    intro q
    refine ⟨P.act q (rot Q (F q) q), ?_⟩
    rw [heq, act_rot Q (hover q)]
  let e := Equiv.ofBijective F ⟨hinj, hsurj⟩
  have he (x : E) : e x = F x := rfl
  refine ⟨e, hF, ?_, hover, heq⟩
  intro y
  let c := P.chart (π y)
  let s : E → E := fun x => c.fromProd (π x, 1)
  have hy : π y ∈ c.domain := P.mem_chart _
  have hprod : IsOpen (c.domain ×ˢ (univ : Set Circle)) := c.isOpen_domain.prod isOpen_univ
  have hs : ContMDiffAt (𝓡 eDim) (𝓡 eDim) ∞ s y :=
    (c.smooth_fromProd.contMDiffAt (hprod.mem_nhds ⟨hy, mem_univ _⟩)).comp y
      (hπ.contMDiffAt.prodMk contMDiffAt_const)
  have hdomain : ∀ᶠ x in 𝓝 y, π x ∈ c.domain :=
    hπ.continuous.continuousAt (c.isOpen_domain.mem_nhds hy)
  have hbase : ∀ᶠ x in 𝓝 y, π (F (s x)) = π x := by
    filter_upwards [hdomain] with x hx
    exact (hover _).trans (c.over_base _ hx _)
  have hr := smooth_rot_at Q hπ (hF.contMDiffAt.comp y hs) contMDiffAt_id hbase
  refine (smooth_act_at P hs hr).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with x hx
  apply e.injective
  rw [e.apply_symm_apply, he, heq]
  exact (act_rot Q hx).symm

private theorem equivalent_of_power (hπ : ContMDiff (𝓡 eDim) (𝓡 bDim) ∞ π)
    (ho : SameFiberOrientation P Q) (n : ℕ) (hn : 0 < n)
    (f : E → Circle) (hf : ContMDiff (𝓡 eDim) (𝓡 1) ∞ f)
    (hf_act : ∀ p z, f (P.act p z) = f p * z ^ n) : PrincipalEquivalent P Q := by
  let F := fun p => corrected P Q n p (root n (f p))
  have hF (p : E) {r : Circle} (hr : r ^ n = f p) :
      F p = corrected P Q n p r :=
    corrected_eq P Q n hn ho p ((root_pow n hn (f p)).trans hr.symm)
  apply equivalent_of_smooth_map P Q hπ F
  · intro p
    let r : E → Circle := fun x => root n (f p) * root n ((f p)⁻¹ * f x)
    have hr (x : E) : r x ^ n = f x := by
      dsimp only [r]
      rw [mul_pow, root_pow n hn, root_pow n hn, ← mul_assoc, mul_inv_cancel, one_mul]
    have hd : ContMDiffAt (𝓡 eDim) (𝓡 1) ∞ (fun x => (f p)⁻¹ * f x) p :=
      contMDiffAt_const.mul hf.contMDiffAt
    have hroot : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (root n) ((f p)⁻¹ * f p) := by
      rw [inv_mul_cancel]
      exact smooth_root_at_one n
    have hlocal := ContMDiffAt.comp p hroot hd
    have hrs : ContMDiffAt (𝓡 eDim) (𝓡 1) ∞ r p :=
      (contMDiffAt_const (c := root n (f p))).mul hlocal
    have hseed := (smooth_seed P Q hπ n hn).contMDiffAt.comp p
      (smooth_act_at P contMDiffAt_id hrs.inv)
    exact (smooth_act_at Q hseed hrs).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun x => hF x (hr x)))
  · intro p
    exact corrected_over_base P Q n p _
  · intro p z
    have hr : (root n (f p) * z) ^ n = f (P.act p z) := by
      rw [mul_pow, root_pow n hn, hf_act]
    rw [hF (P.act p z) hr, corrected_act]

end OMA.S_mo_356754

open OMA.S_mo_356754

theorem OMA.solution : type_of% @OMA.S_mo_356754.main := by
  intro _ _ _ _ _ _ _ _
  intro _ _ _ _ _ _ π hπ P Q hP _ hO
  obtain ⟨n, hn, f, hf, hpow⟩ := hP
  exact equivalent_of_power P Q hπ hO n hn f hf hpow

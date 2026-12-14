import OMAStatements.S_mo_76697
import Mathlib

open Set MeasureTheory Filter OMA.S_mo_76697

namespace OMA.P_mo_76697

theorem primitive {B : ℝ} (b : 0 < B) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 B)) :
    ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Icc 0 B) ∧
      ∀ x ∈ Ioo 0 B, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x := by
  have hc : ∀ x ∈ Ioo 0 B, ContinuousAt f x := fun x hx =>
    hf.continuousAt (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Icc_self)
  constructor
  · simpa only [uIcc_of_le b.le] using intervalIntegral.continuousOn_primitive_interval'
      (hf.intervalIntegrable_of_Icc b.le) (left_mem_uIcc (a := (0 : ℝ)) (b := B))
  · intro x hx
    exact intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hc x hx) (hc x hx)

theorem transport {B : ℝ} (b : 0 < B) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 B)) (hg : ContinuousOn g (Icc 0 B))
    (fp : ∀ x ∈ Ioo 0 B, 0 < f x) (gp : ∀ x ∈ Ioo 0 B, 0 < g x)
    (hm : (∫ x in (0 : ℝ)..B, f x) = ∫ x in (0 : ℝ)..B, g x) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Icc 0 B) ∧ T 0 = 0 ∧
      MapsTo T (Ioo 0 B) (Ioo 0 B) ∧
      ∀ x ∈ Ioo 0 B, HasDerivAt T (f x / g (T x)) x := by
  let F (q : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, q t
  have mono (q) (hq : ContinuousOn q (Icc 0 B)) (hp : ∀ x ∈ Ioo 0 B, 0 < q x) :
      StrictMonoOn (F q) (Icc 0 B) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := q) (convex_Icc ..) (primitive b hq).1 ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => ((primitive b hq).2 x hx).hasDerivWithinAt
    · simpa only [interior_Icc] using hp
  have f0 : F f 0 = 0 := intervalIntegral.integral_same
  have g0 : F g 0 = 0 := intervalIntegral.integral_same
  have gimage : F g '' Icc 0 B = Icc 0 (F g B) := by
    rw [← g0, ← ContinuousOn.image_Icc_of_monotoneOn b.le (primitive b hg).1 (mono g hg gp).monotoneOn, g0]
  have ge : 0 ≤ F g B := g0 ▸ (mono g hg gp).monotoneOn ⟨le_rfl, b.le⟩ ⟨b.le, le_rfl⟩ b.le
  let e := (mono g hg gp).orderIso (F g) (Icc 0 B) |>.trans (OrderIso.setCongr _ _ gimage)
  let V (v : ℝ) : ℝ := e.symm (projIcc 0 (F g B) ge v)
  have vc : Continuous V := continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have Vm (v) : V v ∈ Icc 0 B := (e.symm (projIcc 0 (F g B) ge v)).property
  have vi (v) (hv : v ∈ Icc 0 (F g B)) : F g (V v) = v := by
    have he := congrArg Subtype.val (e.apply_symm_apply (projIcc 0 (F g B) ge v))
    change F g (V v) = (projIcc 0 (F g B) ge v : ℝ) at he
    rw [projIcc_of_mem ge hv] at he
    exact he
  have fi (x) (hx : x ∈ Ioo 0 B) : F f x ∈ Ioo 0 (F g B) := by
    constructor
    · simpa only [f0] using mono f hf fp ⟨le_rfl, b.le⟩ (Ioo_subset_Icc_self hx) hx.1
    · rw [← show F f B = F g B from hm]
      exact mono f hf fp (Ioo_subset_Icc_self hx) ⟨b.le, le_rfl⟩ hx.2
  have vii (v) (hv : v ∈ Ioo 0 (F g B)) : V v ∈ Ioo 0 B := by
    have he := vi v (Ioo_subset_Icc_self hv)
    obtain ⟨hl, hr⟩ := Vm v
    exact ⟨lt_of_le_of_ne hl (by intro h; rw [← h, g0] at he; exact hv.1.ne he),
      lt_of_le_of_ne hr (by intro h; rw [h] at he; exact hv.2.ne he.symm)⟩
  refine ⟨V ∘ F f, vc.comp_continuousOn (primitive b hf).1, ?_, fun x hx => vii _ (fi x hx), ?_⟩
  · apply (mono g hg gp).injOn (Vm _) ⟨le_rfl, b.le⟩
    show F g (V (F f 0)) = F g 0
    rw [f0, g0, vi 0 ⟨le_rfl, ge⟩]
  · intro x hx
    have hv := fi x hx
    have hd := HasDerivAt.of_local_left_inverse vc.continuousAt
      ((primitive b hg).2 _ (vii _ hv)) (gp _ (vii _ hv)).ne'
      (by
        filter_upwards [isOpen_Ioo.mem_nhds hv] with y hy
        exact vi y (Ioo_subset_Icc_self hy))
    rw [div_eq_inv_mul]
    exact hd.comp x ((primitive b hf).2 x hx)

theorem amgm {x y z : ℝ} {m k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : x * y ^ m * z ^ k = 1) : 1 + (m : ℝ) + k ≤ x + m * y + k * z := by
  let d : ℝ := 1 + (m : ℝ) + k
  have dp : 0 < d := by positivity
  have hh := Real.geom_mean_le_arith_mean3_weighted
    (show 0 ≤ 1 / d by positivity) (show 0 ≤ (m : ℝ) / d by positivity)
    (show 0 ≤ (k : ℝ) / d by positivity) hx.le hy.le hz.le
    (show 1 / d + m / d + k / d = 1 by field_simp; rfl)
  rw [div_eq_mul_inv (m : ℝ), div_eq_mul_inv (k : ℝ),
    Real.rpow_mul hy.le, Real.rpow_mul hz.le, Real.rpow_natCast, Real.rpow_natCast,
    one_div, ← Real.mul_rpow hx.le (pow_nonneg hy.le _),
    ← Real.mul_rpow (mul_nonneg hx.le (pow_nonneg hy.le _)) (pow_nonneg hz.le _),
    he, Real.one_rpow] at hh
  have hh2 : 1 ≤ (x + m * y + k * z) / d := by
    convert hh using 1 <;> ring
  simpa [d] using (le_div_iff₀ dp).mp hh2

theorem product_derivative {u T : ℝ → ℝ} {x p q : ℝ} (m k : ℕ) (hk : k ≠ 0)
    (hx : x ≠ 0) (hu : HasDerivAt u p x) (hT : HasDerivAt T q x) :
    HasDerivAt (fun t => T t * u t ^ k * t ^ m)
      ((q + m * (T x / x)) * (u x ^ k * x ^ m) +
        k * T x * p * u x ^ (k - 1) * x ^ m) x := by
  have hd := (hT.mul (hu.pow k)).mul ((hasDerivAt_id x).pow m)
  change HasDerivAt (fun t => T t * u t ^ k * t ^ m)
    ((q * u x ^ k + T x * (k * u x ^ (k - 1) * p)) * x ^ m +
      (T x * u x ^ k) * (m * x ^ (m - 1) * 1)) x at hd
  suffices (q + m * (T x / x)) * (u x ^ k * x ^ m) +
      k * T x * p * u x ^ (k - 1) * x ^ m =
      (q * u x ^ k + T x * (k * u x ^ (k - 1) * p)) * x ^ m +
        (T x * u x ^ k) * (m * x ^ (m - 1) * 1) by rwa [this]
  have hm : (m : ℝ) * x ^ (m - 1) * x = m * x ^ m := by
    cases m with
    | zero => simp
    | succ n => rw [mul_assoc, pow_sub_one_mul (Nat.succ_ne_zero n)]
  field_simp
  linear_combination -T x * u x ^ k * hm

theorem integral_bound {B : ℝ} (b : 0 < B) {f H D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 B)) (hH : ContinuousOn H (Icc 0 B)) (h0 : H 0 = H B)
    (hd : ∀ x ∈ Ioo 0 B, HasDerivAt H (D x) x)
    (hp : ∀ x ∈ Ioo 0 B, 0 ≤ f x + D x) : 0 ≤ ∫ x in (0 : ℝ)..B, f x := by
  have hh := primitive b hf
  have hm : MonotoneOn (fun t => (∫ x in (0 : ℝ)..t, f x) + H t) (Icc 0 B) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (hh.1.add hH)
    · rw [interior_Icc]
      exact fun x hx => ((hh.2 x hx).add (hd x hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [((hh.2 x hx).add (hd x hx)).deriv]
      exact hp x hx
  simpa [h0] using hm (show (0 : ℝ) ∈ Icc 0 B from ⟨le_rfl, b.le⟩)
    (show B ∈ Icc 0 B from ⟨b.le, le_rfl⟩) b.le

end OMA.P_mo_76697

open OMA.P_mo_76697

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_76697.main := by
  intro B a h k b ap a1 hp kp w u p uc pc ud up ub vol
  let m := h - 1
  let R := B / Real.sqrt (1 - a ^ 2)
  let S (x : ℝ) := Real.sqrt (R ^ 2 - x ^ 2)
  let q (x : ℝ) := -x / S x
  have ak : 0 < 1 - a ^ 2 := by nlinarith
  have rp : 0 < R := div_pos b (Real.sqrt_pos.2 ak)
  have hk : k ≠ 0 := by omega
  have kr : 0 < (k : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk)
  have r2 : R ^ 2 = B ^ 2 / (1 - a ^ 2) := by rw [show R = B / _ from rfl, div_pow, Real.sq_sqrt ak.le]
  have rb : R ^ 2 - B ^ 2 = (a * R) ^ 2 := by
    have hh : R ^ 2 * (1 - a ^ 2) = B ^ 2 := (eq_div_iff ak.ne').mp r2
    nlinarith
  have we (x) : w x = S x - a * R := by
    dsimp [w, S]; rw [r2]; ring
  have posRad (x) (hx : x ∈ Icc 0 B) : 0 < R ^ 2 - x ^ 2 := by
    have := mul_pos ap rp
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg b.le hx.1)]
  have sp (x) (hx : x ∈ Icc 0 B) : 0 < S x := Real.sqrt_pos.2 (posRad x hx)
  have s2 (x) (hx : x ∈ Icc 0 B) : S x ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt (posRad x hx).le
  have wp (x) (hx : x ∈ Ioo 0 B) : 0 < w x := by
    rw [we, sub_pos]
    exact (sq_lt_sq₀ (mul_nonneg ap.le rp.le) (sp x (Ioo_subset_Icc_self hx)).le).mp
      (by rw [s2 x (Ioo_subset_Icc_self hx), ← rb]; nlinarith [mul_pos (sub_pos.mpr hx.2) (add_pos b hx.1)])
  have wb : w B = 0 := by
    rw [we]
    change Real.sqrt (R ^ 2 - B ^ 2) - a * R = 0
    rw [rb, Real.sqrt_sq (mul_nonneg ap.le rp.le), sub_self]
  have wc : Continuous w := by dsimp [w]; fun_prop
  have qc : ContinuousOn q (Icc 0 B) :=
    continuous_id.neg.continuousOn.div (by dsimp [S]; fun_prop) (fun x hx => (sp x hx).ne')
  have wd (x) (hx : x ∈ Icc 0 B) : HasDerivAt w (q x) x := by
    have hd := (((hasDerivAt_id x).pow 2).const_sub (R ^ 2)).sqrt (posRad x hx).ne'
    have he : w = fun x => S x - a * R := funext we
    rw [he]
    have hr : q x = -(2 * x * 1) / (2 * S x) := by dsimp [q]; ring
    rw [hr]
    simpa [S, show (2 : ℕ) - 1 = 1 by decide] using hd.sub_const (a * R)
  have flux (x v : ℝ) (hx : x ∈ Icc 0 B) :
      w x - x * v ≤ R * (Real.sqrt (1 + v ^ 2) - a) := by
    rw [we]
    suffices S x - x * v ≤ R * Real.sqrt (1 + v ^ 2) by linarith
    have hn : 0 ≤ R * Real.sqrt (1 + v ^ 2) := by positivity
    by_cases hp : 0 ≤ S x - x * v
    · apply (sq_le_sq₀ hp hn).mp
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + v ^ 2)]
      nlinarith only [sq_nonneg (x + S x * v), s2 x hx,
        congrArg (fun r : ℝ => r * (1 + v ^ 2)) (s2 x hx)]
    · exact (le_of_lt (lt_of_not_ge hp)).trans hn
  have flux_eq (x) (hx : x ∈ Icc 0 B) :
      w x - x * q x = R * (Real.sqrt (1 + q x ^ 2) - a) := by
    have he : Real.sqrt (1 + q x ^ 2) = R / S x := by
      rw [← Real.sqrt_sq (div_nonneg rp.le (sp x hx).le)]
      congr 1
      dsimp [q]
      field_simp [(sp x hx).ne']
      nlinarith only [s2 x hx]
    rw [he, we]
    dsimp [q]
    field_simp [(sp x hx).ne']
    nlinarith only [s2 x hx]
  let M (v : ℝ → ℝ) (x : ℝ) := v x ^ k * x ^ m
  let E (v r : ℝ → ℝ) (x : ℝ) := (Real.sqrt (1 + r x ^ 2) - a) * v x ^ (k - 1) * x ^ m
  let d : ℝ := 1 + (m : ℝ) + k
  let L (v r : ℝ → ℝ) (x : ℝ) := (k * R) * E v r x - d * M v x
  have mc (v) (hv : ContinuousOn v (Icc 0 B)) : ContinuousOn (M v) (Icc 0 B) := by
    dsimp [M]; fun_prop
  have ec (v r) (hv : ContinuousOn v (Icc 0 B)) (hr : ContinuousOn r (Icc 0 B)) :
      ContinuousOn (E v r) (Icc 0 B) := by dsimp [E]; fun_prop
  have lc (v r) (hv : ContinuousOn v (Icc 0 B)) (hr : ContinuousOn r (Icc 0 B)) :
      ContinuousOn (L v r) (Icc 0 B) := (continuousOn_const.mul (ec v r hv hr)).sub
        (continuousOn_const.mul (mc v hv))
  have li (v r) (hv : ContinuousOn v (Icc 0 B)) (hr : ContinuousOn r (Icc 0 B)) :
      (∫ x in (0 : ℝ)..B, L v r x) =
        (k * R) * (∫ x in (0 : ℝ)..B, E v r x) - d * (∫ x in (0 : ℝ)..B, M v x) := by
    exact (intervalIntegral.integral_sub
      ((continuousOn_const.mul (ec v r hv hr)).intervalIntegrable_of_Icc b.le)
      ((continuousOn_const.mul (mc v hv)).intervalIntegrable_of_Icc b.le)).trans
      (by
        change (∫ x in (0 : ℝ)..B, (k * R) * E v r x) -
          (∫ x in (0 : ℝ)..B, d * M v x) = _
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul])
  have mpo (v) (vp : ∀ x ∈ Ioo 0 B, 0 < v x) (x) (hx : x ∈ Ioo 0 B) :
      0 < M v x := mul_pos (pow_pos (vp x hx) _) (pow_pos hx.1 _)
  obtain ⟨T, tc, t0, ti, td⟩ := transport b (mc u uc) (mc w wc.continuousOn)
    (mpo u fun x hx => up x ⟨hx.1.le, hx.2⟩) (mpo w wp) vol
  have upper : 0 ≤ ∫ x in (0 : ℝ)..B, L u p x := by
    refine integral_bound b (D := fun x =>
      (M u x / M w (T x) + m * (T x / x)) * (u x ^ k * x ^ m) +
        k * T x * p x * u x ^ (k - 1) * x ^ m)
      (lc u p uc pc) ((tc.mul (uc.pow k)).mul
      (continuous_id.continuousOn.pow m)) (by simp [t0, ub, hk]) ?_ ?_
    · exact fun x hx => product_derivative m k hk hx.1.ne' (ud x hx) (td x hx)
    · intro x hx
      have ux := up x ⟨hx.1.le, hx.2⟩
      have tx := ti hx
      have wx := wp _ tx
      let j := M u x / M w (T x)
      have jp : 0 < j := div_pos (mpo u (fun x hx => up x ⟨hx.1.le, hx.2⟩) x hx) (mpo w wp _ tx)
      have prod : j * (T x / x) ^ m * (w (T x) / u x) ^ k = 1 := by
        dsimp [j, M]
        rw [div_pow, div_pow]
        field_simp [pow_ne_zero m hx.1.ne', pow_ne_zero k ux.ne', pow_ne_zero m tx.1.ne',
          pow_ne_zero k wx.ne']
        <;> ring
      have ha := amgm jp (div_pos tx.1 hx.1) (div_pos wx ux) prod
      have hmass : u x ^ k * x ^ m * (w (T x) / u x) =
          w (T x) * u x ^ (k - 1) * x ^ m := by
        nth_rw 1 [← mul_pow_sub_one hk (u x)]
        field_simp [ux.ne']
        <;> ring
      have h1 := mul_le_mul_of_nonneg_right ha
        (show 0 ≤ u x ^ k * x ^ m from mul_nonneg (pow_nonneg ux.le _) (pow_nonneg hx.1.le _))
      have h2 := mul_le_mul_of_nonneg_right (flux _ (p x) (Ioo_subset_Icc_self tx))
        (show 0 ≤ (k : ℝ) * u x ^ (k - 1) * x ^ m from
          mul_nonneg (mul_nonneg kr.le (pow_nonneg ux.le _)) (pow_nonneg hx.1.le _))
      dsimp [L, E, M, d]
      change _ + ((j + _) * _ + _) ≥ 0
      linear_combination h1 + h2 + (k : ℝ) * hmass
  have model : (∫ x in (0 : ℝ)..B, L w q x) = 0 := by
    have hd (x) (hx : x ∈ Ioo 0 B) :
        HasDerivAt (fun t => -(t * w t ^ k * t ^ m)) (L w q x) x := by
      have hh := (product_derivative m k hk hx.1.ne' (wd x (Ioo_subset_Icc_self hx))
        (hasDerivAt_id x)).neg
      simp only [id_eq, div_self hx.1.ne', mul_one] at hh
      have he : L w q x = -((1 + m) * (w x ^ k * x ^ m) +
          k * x * q x * w x ^ (k - 1) * x ^ m) := by
        dsimp [L, E, M, d]
        linear_combination -(k : ℝ) * w x ^ (k - 1) * x ^ m * flux_eq x (Ioo_subset_Icc_self hx) +
          (k : ℝ) * x ^ m * mul_pow_sub_one hk (w x)
      rw [he]
      exact hh
    calc
      _ = -(B * w B ^ k * B ^ m) - -(0 * w 0 ^ k * 0 ^ m) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
          (f := fun t => -(t * w t ^ k * t ^ m)) b.le
          ((continuous_id.continuousOn.mul (wc.continuousOn.pow k)).mul
            (continuous_id.continuousOn.pow m)).neg hd ((lc w q wc.continuousOn qc).intervalIntegrable_of_Icc b.le)
      _ = 0 := by simp [wb, hk]
  rw [li u p uc pc, vol] at upper
  rw [li w q wc.continuousOn qc] at model
  have cmp : (∫ x in (0 : ℝ)..B, E w q x) ≤ ∫ x in (0 : ℝ)..B, E u p x :=
    le_of_mul_le_mul_left (by linarith) (mul_pos kr rp)
  convert cmp using 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le b.le]
  intro x hx
  change E w (deriv w) x = E w q x
  simp only [E, (wd x hx).deriv]

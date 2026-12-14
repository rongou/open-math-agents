import OMAStatements.S_mo_208261

/-!
Cauchy's theorem estimates the finite difference of the two contours by
their two horizontal end pieces. Bounded strip width and the factor 1/z
make both pieces vanish. For the sharp value of the straight integral,
split off the finitely many terms below the cutoff and estimate the tail
on an expanding rectangle. Integrating 1/z gives half weight at equality;
the entire divided difference of the exponential relates the positive and
negative log-frequency kernels. This proof uses the qualitative observation
by GH from MO on the original question.
-/
noncomputable section

open Complex Set Filter Metric MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261

def stripBox (c h T : ℝ) : Set ℂ :=
  {z | c ≤ z.re ∧ z.re ≤ c+h ∧ |z.im| ≤ T}

/-- Every compact rectangle a positive distance from the boundary of a right
half-plane fits in an open disk lying entirely in that half-plane. -/
lemma box_disk {a c h T : ℝ} (hc : a < c) (hh : 0 ≤ h) (hT : 0 ≤ T) :
    ∃ (q : ℂ) (r : ℝ), stripBox c h T ⊆ ball q r ∧ ball q r ⊆ {z : ℂ | a < z.re} := by
  let d := c-a
  let m := c+h+1+(T^2+1)/d
  have hd : 0 < d := sub_pos.mpr hc
  have pos : 0 < (T^2+1)/d := by positivity
  have hmc : c+h < m := by dsimp [m]; linarith
  have hrad : 0 < m-a := by linarith
  refine ⟨(m:ℂ),m-a, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨lo, hi, ht⟩ := hz
    rw [mem_ball, dist_eq_norm, ← Real.sqrt_sq hrad.le, Complex.norm_def]
    apply Real.sqrt_lt_sqrt (Complex.normSq_nonneg _)
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have him : z.im^2 ≤ T^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hT).mpr ht
    have side : (m-z.re)^2 ≤ (m-c)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
    have prod : (T^2+1)/d*d = T^2+1 := div_mul_cancel₀ _ hd.ne'
    have md : (m-c)*d ≥ T^2+1 := by
      dsimp [m]; nlinarith [mul_nonneg hh hd.le]
    dsimp [d] at md hd
    nlinarith [sq_nonneg (c-a)]
  · rw [mem_ball, dist_eq_norm] at hz
    have hre := Complex.abs_re_le_norm (z-(m:ℂ))
    simp only [sub_re,ofReal_re] at hre
    exact (by linarith [neg_le_abs (z.re-m)] : a < z.re)

lemma box_primitive {f : ℂ → ℂ} {a c h T : ℝ} (hc : a < c) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re}) : Complex.IsExactOn f (stripBox c h T) := by
  obtain ⟨q,r,hbox,hhalf⟩ := box_disk hc hh hT
  obtain ⟨F,hF⟩ := (hf.mono hhalf).isExactOn_ball
  exact ⟨F,fun z hz => hF z (hbox hz)⟩
end OMA.S_mo_208261
end

open Complex Set Filter Metric MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261




lemma curve_deriv (c : ℝ) {p p' : ℝ → ℝ} {t : ℝ} (hp : HasDerivAt p (p' t) t) :
    HasDerivAt (curve c p) ((p' t : ℂ)+I) t := by
  have h := (hp.ofReal_comp.const_add (c:ℂ)).add
    ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I)
  unfold curve
  simpa [Pi.add_def] using! h

lemma curve_mem {c h T t : ℝ} {p : ℝ → ℝ} (hp : 0 ≤ p t) (hh : p t ≤ h)
    (ht : |t| ≤ T) : curve c p t ∈ stripBox c h T := by
  simpa [curve,stripBox] using And.intro hp (And.intro hh ht)

lemma arc_eval {f F : ℂ → ℂ} {c h T : ℝ} (hT : 0 ≤ T)
    (hF : ∀ z ∈ stripBox c h T, HasDerivAt F (f z) z)
    (hf : ContinuousOn f (stripBox c h T)) {p p' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt p (p' t) t) (hdc : Continuous p')
    (hp : ∀ t, 0 ≤ p t) (hh : ∀ t, p t ≤ h) :
    arc f c p p' T = F (curve c p T) - F (curve c p (-T)) := by
  have path (t) := curve_deriv c (hd t)
  have stays : MapsTo (curve c p) (uIcc (-T) T) (stripBox c h T) := by
    intro t ht; rw [uIcc_of_le (by linarith)] at ht
    exact curve_mem (hp t) (hh t) (abs_le.mpr ht)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    exact (hF _ (stays ht)).comp t (path t)
  · have cont : Continuous (curve c p) := continuous_iff_continuousAt.mpr fun t => (path t).continuousAt
    exact ((hf.comp cont.continuousOn stays).mul
      ((Complex.continuous_ofReal.comp hdc).add continuous_const).continuousOn).intervalIntegrable

lemma connector_bound {f F : ℂ → ℂ} {c h T y w M : ℝ} (hF : ∀ z ∈ stripBox c h T, HasDerivAt F (f z) z)
    (hf : ContinuousOn f (stripBox c h T)) (hy : |y| ≤ T) (hw : 0 ≤ w) (hh : w ≤ h)
    (hb : ∀ u ∈ Icc 0 w, ‖f (↑(c+u) + y*I)‖ ≤ M) :
    ‖F (↑(c+w) + y*I) - F (↑c + y*I)‖ ≤ M*w := by
  let q := fun u : ℝ => (↑(c+u):ℂ) + y*I
  have dq (u) : HasDerivAt q 1 u := by
    simpa [q] using (((hasDerivAt_id u).const_add c).ofReal_comp.add_const (y*I))
  have stays : MapsTo q (uIcc 0 w) (stripBox c h T) := by
    intro u hu; rw [uIcc_of_le hw] at hu
    change c ≤ _ ∧ _ ≤ c+h ∧ _ ≤ T
    simpa [q] using And.intro hu.1 (And.intro (hu.2.trans hh) hy)
  have int : (∫ u in 0..w, f (q u)) = F (q w) - F (q 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro u hu; simpa [Function.comp_def] using! (hF _ (stays hu)).comp u (dq u)
    · exact (hf.comp (continuous_iff_continuousAt.mpr fun u => (dq u).continuousAt).continuousOn stays).intervalIntegrable
  have estimate := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => f (q u)) (a := 0) (b := w) (C := M)
    (fun u hu => hb u (uIcc_of_le hw ▸ uIoc_subset_uIcc hu))
  rw [int] at estimate
  simpa [q, abs_of_nonneg hw] using estimate
end OMA.S_mo_208261
end

open Complex Set Filter Metric MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261

lemma difference_bound {f : ℂ → ℂ} {a c h T M : ℝ} (hc : a < c) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re}) {p p' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt p (p' t) t) (hdc : Continuous p')
    (hp : ∀ t, 0 ≤ p t) (hw : ∀ t, p t ≤ h)
    (hb : ∀ y : ℝ, |y| = T → ∀ u ∈ Icc 0 h, ‖f (↑(c+u) + y*I)‖ ≤ M) :
    ‖arc f c p p' T - arc f c (fun _ => 0) (fun _ => 0) T‖ ≤ M*(p T + p (-T)) := by
  obtain ⟨F, hF⟩ := box_primitive hc hh hT hf
  have hcont : ContinuousOn f (stripBox c h T) := hf.continuousOn.mono fun z hz => hc.trans_le hz.1
  rw [arc_eval hT hF hcont hd hdc hp hw,
    arc_eval hT hF hcont (fun _ => hasDerivAt_const ..) continuous_const (fun _ => le_rfl) (fun _ => hh)]
  have bound {y : ℝ} (hy : |y| = T) :
      ‖F (curve c p y) - F (curve c (fun _ => 0) y)‖ ≤ M*p y := by
    have est := connector_bound hF hcont hy.le (hp y) (hw y)
      (fun u hu => hb y hy u ⟨hu.1,hu.2.trans (hw y)⟩)
    simpa [curve] using est
  calc _ = ‖(F (curve c p T)-F (curve c (fun _ => 0) T)) -
          (F (curve c p (-T))-F (curve c (fun _ => 0) (-T)))‖ := by congr 1; abel
    _ ≤ _ := (norm_sub_le _ _).trans (by
      rw [mul_add]
      exact add_le_add (bound (abs_of_nonneg hT)) (bound (by simp [abs_of_nonneg hT])))

lemma same_limit {f : ℂ → ℂ} {a c h M : ℝ} (hc : a < c) (hh : 0 ≤ h)
    (hf : DifferentiableOn ℂ f {z : ℂ | a < z.re}) {p p' : ℝ → ℝ}
    (hd : ∀ t, HasDerivAt p (p' t) t) (hdc : Continuous p')
    (hp : ∀ t, 0 ≤ p t) (hw : ∀ t, p t ≤ h)
    (hb : ∀ y : ℝ, ∀ u ∈ Icc 0 h, ‖f (↑(c+u) + y*I)‖ ≤ M)
    (hp₁ : Tendsto p atTop (𝓝 0)) (hp₂ : Tendsto p atBot (𝓝 0)) :
    Tendsto (fun T => arc f c p p' T - arc f c (fun _ => 0) (fun _ => 0) T) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
    exact difference_bound hc hh ht hf hd hdc hp hw (fun y _ => hb y)
  · simpa using (hp₁.add (hp₂.comp tendsto_neg_atTop_atBot)).const_mul M

end OMA.S_mo_208261
end

open Complex Set Filter Metric MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261



lemma regular {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B) (s : ℂ) (x : ℝ) :
    DifferentiableOn ℂ (integrand v s x) {z : ℂ | max 0 (1-s.re) < z.re} := by
  have hs : LSeries.abscissaOfAbsConv v ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      LSeriesSummable_of_bounded_of_one_lt_real hv hy
  intro z hz
  change max 0 (1-s.re) < z.re at hz
  have hz' : 0 < z.re := (le_max_left _ _).trans_lt hz
  have hz'' : 1 < (s+z).re := by have := (le_max_right _ _).trans_lt hz; rw [add_re]; linarith
  have habs : LSeries.abscissaOfAbsConv v < ((s+z).re : EReal) := hs.trans_lt (by exact_mod_cast hz'')
  have hshift : DifferentiableAt ℂ (fun y : ℂ => s+y) z := by fun_prop
  have hD := (LSeries_hasDerivAt habs).differentiableAt.comp z hshift
  have hE : DifferentiableAt ℂ (fun y : ℂ => Complex.exp ((Real.log x:ℂ)*y)) z := by fun_prop
  have nz : z ≠ 0 := fun eq => by simpa [eq] using hz'
  exact ((hD.mul hE).div differentiableAt_id nz).differentiableWithinAt

lemma uniform_bound {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    {s : ℂ} {c h : ℝ} (hc : 0 < c) (hσ : 1 < s.re+c) (x : ℝ) (hh : 0 ≤ h) :
    ∃ M : ℝ, ∀ y : ℝ, ∀ u ∈ Icc 0 h, ‖integrand v s x (↑(c+u)+y*I)‖ ≤ M := by
  let q : ℂ := (s.re+c : ℝ)
  let m := ∑' n, ‖LSeries.term v q n‖
  have hq : LSeriesSummable v q := LSeriesSummable_of_bounded_of_one_lt_real hv hσ
  refine ⟨m * Real.exp (|Real.log x| *(c+h))/c, fun y u hu => ?_⟩
  let z : ℂ := ↑(c+u)+y*I
  have hre : z.re = c+u := by simp [z]
  have hle : q.re ≤ (s+z).re := by simp [q,hre]; linarith [hu.1]
  have hsum := hq.of_re_le_re hle
  have hL : ‖LSeries v (s+z)‖ ≤ m := (norm_tsum_le_tsum_norm hsum.norm).trans
    (Summable.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re v hle) hsum.norm hq.norm)
  have hn : c ≤ ‖z‖ := by linarith [hu.1, Complex.abs_re_le_norm z, le_abs_self z.re]
  have he : ‖Complex.exp ((Real.log x:ℂ)*z)‖ ≤ Real.exp (|Real.log x| *(c+h)) := by
    rw [Complex.norm_exp,Real.exp_le_exp];simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hre]
    exact mul_le_mul (le_abs_self _) (by linarith [hu.2]) (by linarith [hu.1]) (abs_nonneg _)
  change ‖integrand v s x z‖ ≤ _
  rw [integrand,norm_div,norm_mul]
  exact div_le_div₀ (mul_nonneg ((norm_nonneg _).trans hL) (Real.exp_pos _).le)
    (mul_le_mul hL he (norm_nonneg _) ((norm_nonneg _).trans hL)) hc hn

end OMA.S_mo_208261
end

open Filter Complex Set Real
open scoped Topology
section
namespace OMA.S_mo_208261




lemma deriv_bump (H b x t : ℝ) : HasDerivAt (bump H b x) (bumpDeriv H b x t) t := by
  have h := ((((hasDerivAt_id t).pow 2).const_mul (-b)).exp).const_mul (H*Real.cos (Real.pi*x)^2)
  unfold bump bumpDeriv
  convert! h using 1 <;> first | rfl | (simp [bump, Pi.pow_apply] <;> ring)

lemma decay_bump (H b x : ℝ) (hb : 0 < b) :
    Tendsto (bump H b x) atTop (𝓝 0) ∧ Tendsto (bump H b x) atBot (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by decide)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hp.const_mul_atTop hb)
  have top : Tendsto (bump H b x) atTop (𝓝 0) := by
    unfold bump
    simpa [Function.comp_def] using he.const_mul (H*Real.cos (Real.pi*x)^2)
  refine ⟨top, ?_⟩
  unfold bump
  simpa [Function.comp_def,bump] using top.comp tendsto_neg_atBot_atTop

lemma bent_perron_same {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    {s : ℂ} {c H b : ℝ} (hc : 0 < c) (hσ : 1 < s.re+c) (hH : 0 ≤ H)
    (hb : 0 < b) (x : ℝ) :
    Tendsto (fun T => arc (integrand v s x) c (bump H b x) (bumpDeriv H b x) T -
      arc (integrand v s x) c (fun _ => 0) (fun _ => 0) T) atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := uniform_bound hv hc hσ x hH
  have hc' : max 0 (1-s.re) < c := max_lt hc (by linarith)
  apply same_limit hc' hH (regular hv s x) (deriv_bump H b x)
  · unfold bumpDeriv bump; fun_prop
  · intro t; unfold bump; positivity
  · intro t
    have hcos : Real.cos (Real.pi*x)^2 ≤ 1 := Real.cos_sq_le_one _
    have hexp : Real.exp (-b*t^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    calc bump H b x t ≤ (H*1)*1 := mul_le_mul (mul_le_mul_of_nonneg_left hcos hH) hexp
            (Real.exp_pos _).le (by simpa using hH)
      _ = H := by ring
  · exact hM
  · exact (decay_bump H b x hb).1
  · exact (decay_bump H b x hb).2

end OMA.S_mo_208261
end

open Filter Complex Set Real
open scoped Topology
section
namespace OMA.S_mo_208261



/-- Every improper value of the straight contour is precisely a value of the bent contour. -/
theorem gaussian_limit_iff {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    {s : ℂ} {c H b : ℝ} (hc : 0 < c) (hσ : 1 < s.re+c) (hH : 0 ≤ H)
    (hb : 0 < b) (x : ℝ) (L : ℂ) :
    Tendsto (normalized v s x c (bump H b x) (bumpDeriv H b x)) atTop (𝓝 L) ↔
    Tendsto (normalized v s x c (fun _ => 0) (fun _ => 0)) atTop (𝓝 L) := by
  have h := (bent_perron_same hv hc hσ hH hb x).const_mul (2 * (Real.pi : ℂ) * I)⁻¹
  simp only [mul_zero, mul_sub] at h
  constructor
  · intro hB
    unfold normalized
    simpa [normalized] using hB.sub h
  · intro hS
    unfold normalized
    simpa [normalized] using h.add hS



theorem eta_limit_iff {s : ℂ} {c H b : ℝ} (hc : 0 < c) (hσ : 1 < s.re+c)
    (hH : 0 ≤ H) (hb : 0 < b) (x : ℝ) (L : ℂ) :
    Tendsto (normalized etaCoeff s x c (bump H b x) (bumpDeriv H b x)) atTop (𝓝 L) ↔
    Tendsto (normalized etaCoeff s x c (fun _ => 0) (fun _ => 0)) atTop (𝓝 L) :=
  gaussian_limit_iff (B := 1) (fun n _ => by simp [etaCoeff, norm_pow]) hc hσ hH hb x L

end OMA.S_mo_208261
end

open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261

def vert (f : ℂ → ℂ) (c T : ℝ) := ∫ y in -T..T, f (c + y*I)
def edge (f : ℂ → ℂ) (c R y : ℝ) := ∫ u in c..R, f (u + y*I)

lemma rect_norm {f : ℂ → ℂ} {c T R : ℝ} (hcR : c ≤ R)
    (hf : DifferentiableOn ℂ f {z : ℂ | c ≤ z.re}) :
    ‖vert f c T‖ ≤ ‖edge f c R (-T)‖ + ‖edge f c R T‖ + ‖vert f R T‖ := by
  let lo : ℂ := ⟨c,-T⟩
  let hi : ℂ := ⟨R,T⟩
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f lo hi
    (hf.mono (fun z hz => by
      have h : z.re ∈ uIcc c R := hz.1
      rw [uIcc_of_le hcR] at h
      exact h.1))
  change edge f c R (-T) - edge f c R T + I * vert f R T - I * vert f c T = 0 at h
  have eq : I * vert f c T = edge f c R (-T) - edge f c R T + I * vert f R T :=
    (sub_eq_zero.mp h).symm
  have bound := (norm_add_le (edge f c R (-T) - edge f c R T) (I * vert f R T)).trans
    (add_le_add (norm_sub_le _ _) (le_refl _))
  rw [← eq] at bound
  simpa [norm_mul] using bound

lemma exp_edge {f : ℂ → ℂ} {c d A T R y : ℝ} (hR : c ≤ R) (hd : 0 < d)
    (hT : 0 < T) (hA : 0 ≤ A) (hy : |y| = T)
    (hb : ∀ u ≥ c, ∀ t : ℝ, ‖f (↑u + t*I)‖ ≤ A * Real.exp (-d*u) / ‖(↑u:ℂ) + t*I‖) :
    ‖edge f c R y‖ ≤ (A * Real.exp (-d*c)/d)/T := by
  have eb : ‖edge f c R y‖ ≤ ∫ u in c..R, (A/T)*Real.exp (-d*u) := by
    apply intervalIntegral.norm_integral_le_of_norm_le hR
    · filter_upwards with u hu
      have ht : T ≤ ‖(↑u:ℂ)+y*I‖ := by simpa [hy] using Complex.abs_im_le_norm ((u:ℂ)+y*I)
      calc _ ≤ _ := hb u hu.1.le y
        _ ≤ A * Real.exp (-d*u)/T := div_le_div_of_nonneg_left (by positivity) hT ht
        _ = _ := by ring
    · exact (by fun_prop : Continuous (fun u : ℝ => A/T*Real.exp (-d*u))).intervalIntegrable ..
  have prim (u : ℝ) : HasDerivAt (fun v : ℝ => (-A/(T*d))*Real.exp (-d*v))
      (A/T * Real.exp (-d*u)) u := by
    convert! (((hasDerivAt_id u).const_mul (-d)).exp.const_mul (-A/(T*d))) using 1
    simp only [id_eq]; field_simp <;> ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=c) (b:=R) (fun u _ => prim u)
    ((by fun_prop : Continuous (fun u : ℝ => A/T*Real.exp (-d*u))).intervalIntegrable ..)
  rw [eq] at eb
  have h := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (mul_pos hT hd).le) (Real.exp_pos (-d*R)).le
  calc _ ≤ _ := eb
    _ ≤ -(-A/(T*d)*Real.exp (-d*c)) := by linarith
    _ = _ := by ring

/-- Shifting to the line c+T gives exponential decay on the far edge, while the two
horizontal connectors are individually O(1/T). -/
lemma vanishes_right {f : ℂ → ℂ} {c d A : ℝ} (hc : 0 < c) (hd : 0 < d) (hA : 0 ≤ A)
    (hf : DifferentiableOn ℂ f {z : ℂ | c ≤ z.re})
    (hb : ∀ u ≥ c, ∀ t : ℝ, ‖f (↑u + t*I)‖ ≤ A * Real.exp (-d*u) / ‖(↑u:ℂ)+t*I‖) :
    Tendsto (vert f c) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  let C := A * Real.exp (-d*c)/d
  apply squeeze_zero' (Eventually.of_forall (fun T => norm_nonneg _))
    (g := fun T : ℝ => C/T+C/T+(2*A)*Real.exp (-d*(c+T)))
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with T (hT : 0 < T)
    have hR : c ≤ c+T := by linarith
    have vh : ‖vert f (c+T) T‖ ≤ (2*A)*Real.exp (-d*(c+T)) := by
      have bb := intervalIntegral.norm_integral_le_of_norm_le_const (a:= -T) (b:=T)
        (f:=fun t : ℝ => f (↑(c+T)+t*I)) (C:=A*Real.exp (-d*(c+T))/T) (by
          intro t _
          have hn : T ≤ ‖(↑(c+T):ℂ)+t*I‖ := by
            have h := Complex.abs_re_le_norm ((↑(c+T):ℂ)+t*I)
            have hr : |c+T| ≤ ‖(↑(c+T):ℂ)+t*I‖ := by simpa using h
            rw [abs_of_pos (by linarith : 0 < c+T)] at hr
            linarith
          exact (hb _ hR t).trans (div_le_div_of_nonneg_left (by positivity) hT hn))
      unfold vert
      apply bb.trans_eq
      rw [abs_of_pos (by linarith : 0 < T - -T)]; field_simp; ring
    exact (rect_norm hR hf).trans (add_le_add
      (add_le_add (exp_edge hR hd hT hA (by simp [abs_of_pos hT]) hb)
        (exp_edge hR hd hT hA (abs_of_pos hT) hb)) vh)
  · have hdiv := tendsto_const_nhds.div_atTop (g:=fun T : ℝ => T) tendsto_id (a:=C)
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_left _ c tendsto_id).const_mul_atTop hd)
    simpa [Function.comp_def] using (hdiv.add hdiv).add (he.const_mul (2*A))

end OMA.S_mo_208261
end

open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261

lemma supported_term {v : ℕ → ℂ} {N : ℕ} (hN : 0 < N) (hv : ∀ n, 0 < n → n < N → v n = 0)
    {q z : ℂ} (hle : q.re ≤ z.re) (n : ℕ) :
    ‖LSeries.term v z n‖ ≤ ‖LSeries.term v q n‖ * Real.exp (-Real.log N*(z.re-q.re)) := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hnN : n < N
  · simp [LSeries.term_def,hn,hv n (Nat.pos_of_ne_zero hn) hnN]
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : Real.log (N:ℝ) ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast Nat.le_of_not_gt hnN)
  rw [LSeries.norm_term_eq,LSeries.norm_term_eq,if_neg hn,if_neg hn,Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hp]
  simp only [div_eq_mul_inv,← Real.exp_neg,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (sub_nonneg.mpr hle)]

/-- If a Dirichlet series has no positive coefficients indexed below N, its truncated
Perron integral tends to zero at every positive x<N. -/
lemma below_support {v : ℕ → ℂ} {N : ℕ} {B : ℝ} (hN : 0 < N)
    (hsupp : ∀ n, 0 < n → n < N → v n = 0) (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    {s : ℂ} {c x : ℝ} (hc : 0 < c) (hσ : 1 < s.re+c) (hx : 0 < x) (hxN : x < N) :
    Tendsto (vert (integrand v s x) c) atTop (𝓝 0) := by
  let q : ℂ := (s.re+c : ℝ)
  let m := ∑' n, ‖LSeries.term v q n‖
  have hq : LSeriesSummable v q := LSeriesSummable_of_bounded_of_one_lt_real hv hσ
  have hm : 0 ≤ m := tsum_nonneg (fun n => norm_nonneg _)
  let d := Real.log N - Real.log x
  have hd : 0 < d := sub_pos.mpr (Real.log_lt_log hx hxN)
  have reg := (regular hv s x).mono (show {z : ℂ | c ≤ z.re} ⊆ _ from
    fun z hz => lt_of_lt_of_le (max_lt hc (by linarith)) hz)
  apply vanishes_right (A:=m*Real.exp (Real.log N*c)) hc hd (by positivity) reg
  intro u hu t
  let z : ℂ := ↑u+t*I
  have hr : z.re = u := by simp [z]
  have hl : q.re ≤ (s+z).re := by simp [q,hr]; exact hu
  let E := Real.exp (-Real.log N * ((s+z).re-q.re))
  have series : ‖LSeries v (s+z)‖ ≤ m*E := calc
    _ ≤ ∑' n, ‖LSeries.term v (s+z) n‖ := norm_tsum_le_tsum_norm (hq.of_re_le_re hl).norm
    _ ≤ ∑' n, ‖LSeries.term v q n‖*E :=
      Summable.tsum_le_tsum (supported_term hN hsupp hl) (hq.of_re_le_re hl).norm (hq.norm.mul_right E)
    _ = _ := tsum_mul_right
  have hnorm : ‖Complex.exp ((Real.log x:ℂ)*z)‖ = Real.exp (Real.log x*u) := by simp [norm_exp,hr]
  change ‖integrand v s x z‖ ≤ _ / ‖z‖
  rw [integrand,norm_div,norm_mul,hnorm]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc ‖LSeries v (s+z)‖ * Real.exp (Real.log x*u) ≤ (m*E)*Real.exp (Real.log x*u) :=
          mul_le_mul_of_nonneg_right series (Real.exp_pos _).le
    _ = _ := by
      simp only [E,q,d,add_re,hr,ofReal_re,mul_assoc,← Real.exp_add]
      congr 2; ring

end OMA.S_mo_208261
end

open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261

def kernel (k : ℝ) (z : ℂ) : ℂ := Complex.exp (k*z)/z
lemma kernel_cont_line {c : ℝ} (hc : c ≠ 0) (k : ℝ) :
    Continuous (fun t : ℝ => kernel k (c+t*I)) := by
  unfold kernel
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro t eq
  have e := congrArg Complex.re eq
  simpa [hc] using e

lemma kernel_zero_formula {c : ℝ} (hc : 0 < c) (T : ℝ) :
    vert (kernel 0) c T = 2 * (Real.arctan (T/c) : ℂ) := by
  let F := fun t : ℝ => (Real.arctan (t/c):ℂ) - I/2*(Real.log (c^2+t^2):ℂ)
  have hder (t : ℝ) : HasDerivAt F (kernel 0 (c+t*I)) t := by
    have hp : 0 < c^2+t^2 := by positivity
    have h₁ := ((Real.hasDerivAt_arctan (t/c)).comp t ((hasDerivAt_id t).div_const c)).ofReal_comp
    have h₂ := (((((hasDerivAt_id t).pow 2).const_add (c^2)).log hp.ne').ofReal_comp).const_mul (I/2)
    convert! h₁.sub h₂ using 1
    simp only [kernel,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_div,ofReal_mul,ofReal_add,
      ofReal_div,ofReal_pow,ofReal_one,ofReal_inv,ofReal_ofNat,id_eq,ofReal_natCast]
    have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hp' : (c:ℂ)^2+(t:ℂ)^2 ≠ 0 := by exact_mod_cast hp.ne'
    have hp₁ : (1:ℂ)+(t/c:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : 0 < 1+(t/c)^2).ne'
    have hz : (c:ℂ)+t*I ≠ 0 := fun e => hc.ne' (by simpa using congrArg Complex.re e)
    field_simp [hc',hp',hp₁,hz] <;> ring_nf <;> simp [I_sq] <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= -T) (b:=T)
    (fun t _ => hder t) ((kernel_cont_line hc.ne' 0).intervalIntegrable ..)
  change (∫ t in -T..T, kernel 0 (c+t*I)) = _
  rw [h]; simp only [F, neg_div, Real.arctan_neg, ofReal_neg, neg_sq]; ring

lemma kernel_zero_limit {c : ℝ} (hc : 0 < c) : Tendsto (vert (kernel 0) c) atTop (𝓝 (Real.pi:ℂ)) := by
  have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (tendsto_id.atTop_div_const hc)
  have eq : (2:ℂ)*(↑(Real.pi/2):ℂ) = (Real.pi:ℂ) := by push_cast; ring
  simp_rw [show vert (kernel 0) c = fun T => 2*(Real.arctan (T/c):ℂ) from funext (kernel_zero_formula hc)]
  rw [← eq]
  exact h.ofReal.const_mul (2:ℂ)

lemma negative_kernel {c k : ℝ} (hc : 0<c) (hk : k<0) :
    Tendsto (vert (kernel k) c) atTop (𝓝 0) := by
  apply vanishes_right hc (neg_pos.mpr hk) (A:=1) zero_le_one
  · intro z hz
    have hp : 0 < z.re := hc.trans_le hz
    have hn : z ≠ 0 := fun h => by simpa [h] using hp
    exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (k*w)) z).div
      differentiableAt_id hn).differentiableWithinAt
  · intro u _ t
    simp [kernel,norm_div,norm_exp]

end OMA.S_mo_208261
end

open Set Filter Complex Real MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261

def removed (k : ℝ) : ℂ → ℂ := dslope (fun z : ℂ => Complex.exp (k*z)) 0

lemma removed_eq (k : ℝ) {z : ℂ} (hz : z ≠ 0) :
    removed k z = kernel k z - kernel 0 z := by
  simp [removed,dslope_of_ne _ hz,slope_def_field,kernel,sub_div]

lemma removed_entire (k : ℝ) : Differentiable ℂ (removed k) := by
  apply differentiableOn_univ.mp
  apply (Complex.differentiableOn_dslope (univ_mem (f:=𝓝 (0:ℂ)))).mpr
  fun_prop

lemma reflect_vert (k c T : ℝ) :
    vert (kernel k) (-c) T = -vert (kernel (-k)) c T := by
  let f := fun t : ℝ => kernel (-k) (c+t*I)
  have eq (t:ℝ) : kernel k (↑(-c)+t*I) = -f (-t) := by
    have a : (↑(-c):ℂ)+t*I = -((c:ℂ)+ ↑(-t)*I) := by push_cast;ring
    rw [a]; simp only [f,kernel,ofReal_neg,mul_neg,neg_mul,div_neg]
  unfold vert
  simp_rw [eq]
  rw [intervalIntegral.integral_neg]
  congr 1
  simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a:= -T) (b:=T) f

lemma removed_vert (k : ℝ) {c : ℝ} (hc : c ≠ 0) (T : ℝ) :
    vert (removed k) c T = vert (kernel k) c T - vert (kernel 0) c T := by
  have eq (t : ℝ) : removed k (c+t*I) = kernel k (c+t*I) - kernel 0 (c+t*I) :=
    removed_eq _ (fun eq => hc (by simpa using congrArg Complex.re eq))
  simp only [vert,eq]
  exact intervalIntegral.integral_sub ((kernel_cont_line hc k).intervalIntegrable ..)
    ((kernel_cont_line hc 0).intervalIntegrable ..)

lemma removed_shift (k : ℝ) {c : ℝ} (hc : 0<c) :
    Tendsto (fun T => vert (removed k) c T - vert (removed k) (-c) T) atTop (𝓝 0) := by
  let A := Real.exp (|k| * c)+1
  have bound {T y : ℝ} (hT : 0<T) (hy : |y|=T) :
      ‖edge (removed k) (-c) c y‖ ≤ (A/T)*(2*c) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:= -c) (b:= c) (C:=A/T) (f:=fun u : ℝ => removed k (↑u+y*I)) (by
        intro u hu
        have hh : u ∈ Icc (-c) c := uIcc_of_le (by linarith : -c≤c) ▸ uIoc_subset_uIcc hu
        have hn : T ≤ ‖(u:ℂ)+y*I‖ := by simpa [hy] using Complex.abs_im_le_norm ((u:ℂ)+y*I)
        have hz : (u:ℂ)+y*I ≠ 0 := norm_pos_iff.mp (hT.trans_le hn)
        have hku : k*u ≤ |k| * c := (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hh) (abs_nonneg _))
        have e : ‖Complex.exp ((k:ℂ)*(↑u+y*I))‖ ≤ Real.exp (|k| * c) := by
          simpa [norm_exp] using Real.exp_le_exp.mpr hku
        rw [removed_eq _ hz]
        simp only [kernel,ofReal_zero,zero_mul,Complex.exp_zero,← sub_div,norm_div]
        exact div_le_div₀ (by positivity : 0≤A)
          ((norm_sub_le _ _).trans (by simpa [A] using add_le_add e (le_refl 1)))
          hT hn)
    simpa [edge, abs_of_pos (by linarith : 0<c+c),two_mul] using this
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g:=fun T => (A/T)*(2*c)+(A/T)*(2*c))
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with T (hT:0<T)
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (removed k)
      ⟨-c,-T⟩ ⟨c,T⟩ (removed_entire k).differentiableOn
    change edge (removed k) (-c) c (-T) - edge (removed k) (-c) c T + I*vert (removed k) c T -
      I*vert (removed k) (-c) T = 0 at h
    have eq : I*(vert (removed k) c T-vert (removed k) (-c) T) =
        edge (removed k) (-c) c T - edge (removed k) (-c) c (-T) := by linear_combination h
    have b := (norm_sub_le (edge (removed k) (-c) c T) (edge (removed k) (-c) c (-T))).trans
      (add_le_add (bound hT (abs_of_pos hT)) (bound hT (by simp [abs_of_pos hT])))
    rw [← eq,norm_mul,norm_I,one_mul] at b
    exact b
  · have h := (tendsto_const_nhds.div_atTop (a:=A) tendsto_id).mul_const (2*c)
    simpa using h.add h

lemma positive_kernel {c k : ℝ} (hc : 0<c) (hk : 0<k) :
    Tendsto (vert (kernel k) c) atTop (𝓝 (2*(Real.pi:ℂ))) := by
  have h := removed_shift k hc
  have a := kernel_zero_limit hc
  have b := negative_kernel hc (neg_neg_of_pos hk)
  have he (T : ℝ) : vert (removed k) c T - vert (removed k) (-c) T
      + vert (kernel 0) c T + vert (kernel 0) c T - vert (kernel (-k)) c T = vert (kernel k) c T := by
    rw [removed_vert k hc.ne',removed_vert k (neg_ne_zero.mpr hc.ne'),reflect_vert,reflect_vert]
    simp only [neg_zero];abel
  simpa only [zero_add,sub_zero,← two_mul] using (((h.add a).add a).sub b).congr (fun T => he T)

end OMA.S_mo_208261
end

open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261

def before (v : ℕ → ℂ) (N n : ℕ) : ℂ := if n<N then v n else 0
def after (v : ℕ → ℂ) (N n : ℕ) : ℂ := if n<N then 0 else v n

lemma split_bounds {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B) (N : ℕ) :
    (∀ n ≠ 0, ‖before v N n‖ ≤ B) ∧ ∀ n ≠ 0, ‖after v N n‖ ≤ B := by
  have hB := (norm_nonneg _).trans (hv 1 one_ne_zero)
  constructor <;> intro n hn <;> by_cases h : n<N <;> simp [before,after,h,hv n hn,hB]

lemma atom (v : ℕ → ℂ) (s z : ℂ) (x : ℝ) (n : ℕ) :
    LSeries.term v (s+z) n * Complex.exp ((Real.log x:ℂ)*z) / z =
      LSeries.term v s n * kernel (Real.log x - Real.log n) z := by
  by_cases hn : n=0
  · simp [hn]
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have hex : Complex.exp (((Real.log x:ℂ)-Complex.log (n:ℂ))*z) =
      Complex.exp ((Real.log x:ℂ)*z) / (n:ℂ)^z := by
    rw [sub_mul,Complex.exp_sub,Complex.cpow_def_of_ne_zero hnc]
  simp only [LSeries.term_def,if_neg hn,kernel,Complex.cpow_add _ _ hnc,ofReal_sub,natCast_log,hex]
  ring

lemma series_parts {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    (N : ℕ) {w : ℂ} (hw : 1 < w.re) :
    LSeries v w = LSeries (after v N) w + LSeries (before v N) w := by
  have dec : v = after v N + before v N := by
    funext n; by_cases hn:n<N <;> simp only [Pi.add_apply,before,after,hn,ite_true,ite_false,zero_add,add_zero]
  have h₁ : LSeriesSummable (after v N) w := (LSeriesSummable_of_bounded_of_one_lt_real (split_bounds hv N).2 hw).of_re_le_re (by simp)
  have h₂ : LSeriesSummable (before v N) w := (LSeriesSummable_of_bounded_of_one_lt_real (split_bounds hv N).1 hw).of_re_le_re (by simp)
  exact (congrArg (fun a => LSeries a w) dec).trans (LSeries_add h₁ h₂)

lemma finite_part (v : ℕ → ℂ) (N : ℕ) (w : ℂ) :
    LSeries (before v N) w = ∑ n ∈ Finset.range N, LSeries.term v w n := by
  change (∑' n, LSeries.term (before v N) w n) = _
  have out (n : ℕ) (hn : n ∉ Finset.range N) : LSeries.term (before v N) w n = 0 := by
    have h : ¬ n<N := fun e => hn (Finset.mem_range.mpr e)
    by_cases hz : n=0
    · simp [hz]
    · rw [LSeries.term_of_ne_zero hz,before,if_neg h,zero_div]
  rw [tsum_eq_sum out]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  by_cases hz:n=0
  · simp [hz]
  · rw [LSeries.term_of_ne_zero hz,LSeries.term_of_ne_zero hz,before,if_pos (Finset.mem_range.mp hn)]

lemma split_integrand {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    (N : ℕ) (s z : ℂ) (hσ : 1 < (s+z).re) (x : ℝ) :
    integrand v s x z = integrand (after v N) s x z +
      ∑ n ∈ Finset.range N, LSeries.term v s n * kernel (Real.log x-Real.log n) z := by
  have decL := series_parts hv N hσ
  have part := finite_part v N (s+z)
  unfold integrand
  rw [decL,part,add_mul,add_div,Finset.sum_mul,Finset.sum_div]
  exact congrArg (fun a : ℂ => integrand (after v N) s x z + a) (Finset.sum_congr rfl (fun n _ => atom v s z x n))

lemma split_vertical {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    (N : ℕ) {s : ℂ} {c : ℝ} (hc : 0<c) (hσ : 1<s.re+c) (x T : ℝ) :
    vert (integrand v s x) c T = vert (integrand (after v N) s x) c T +
      ∑ n ∈ Finset.range N, LSeries.term v s n * vert (kernel (Real.log x-Real.log n)) c T := by
  have hh (t : ℝ) : 1 < (s + ((c:ℂ)+t*I)).re := by simpa using hσ
  have hf : Continuous (fun t : ℝ => integrand (after v N) s x (c+t*I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ((regular (split_bounds hv N).2 s x).continuousOn.continuousAt (by
        apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        change max 0 (1-s.re) < _
        simpa using max_lt hc (by linarith : 1-s.re<c))).comp (by fun_prop)
  have hg (n : ℕ) := (kernel_cont_line hc.ne' (Real.log x-Real.log n)).const_mul (LSeries.term v s n)
  unfold vert
  simp_rw [split_integrand hv N s _ (hh _) x]
  rw [intervalIntegral.integral_add (hf.intervalIntegrable ..)
    ((continuous_finsetSum _ (fun n _ => hg n)).intervalIntegrable ..)]
  rw [intervalIntegral.integral_finsetSum (fun n _ => (hg n).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul]

end OMA.S_mo_208261
end

open Set Filter Complex Real MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261



lemma atom_limit (v : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hc : 0<c) (hx : 0<x)
    (n : ℕ) (hn : n ∈ Finset.range (⌊x⌋₊+1)) :
    Tendsto (fun T => LSeries.term v s n * vert (kernel (Real.log x-Real.log n)) c T)
      atTop (𝓝 ((2*(Real.pi:ℂ)) * (LSeries.term v s n * (if (n:ℝ)=x then (2:ℂ)⁻¹ else 1)))) := by
  by_cases h0 : n=0
  · simp [h0]
  have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hle : (n:ℝ)≤x := (Nat.le_floor_iff hx.le).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  rcases hle.lt_or_eq with h|h
  · simp only [if_neg h.ne,mul_one]
    simpa [mul_comm] using (positive_kernel hc (sub_pos.mpr (Real.log_lt_log np h))).const_mul (LSeries.term v s n)
  · have hh := (kernel_zero_limit hc).const_mul (LSeries.term v s n)
    simp only [h,sub_self,if_true]
    convert! hh using 1
    congr 1;ring

lemma sharp_vertical {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    {c x : ℝ} {s : ℂ} (hc : 0<c) (hσ : 1<s.re+c) (hx : 0<x) :
    Tendsto (vert (integrand v s x) c) atTop (𝓝 ((2*(Real.pi:ℂ))*sharp v s x)) := by
  let N := ⌊x⌋₊+1
  have hb := below_support (v:=after v N) (N:=N) (Nat.succ_pos _)
    (fun n _ hn => by simp [after,hn]) (split_bounds hv N).2 hc hσ hx
    (by simpa [N] using Nat.lt_floor_add_one x)
  have h := tendsto_finsetSum (Finset.range N) (fun n hn => atom_limit v s hc hx n hn)
  have total := (hb.add h).congr (fun T => (split_vertical hv N hc hσ x T).symm)
  simpa only [zero_add,sharp,Finset.mul_sum,N] using total

lemma straight_limit {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    {c x : ℝ} {s : ℂ} (hc : 0<c) (hσ : 1<s.re+c) (hx : 0<x) :
    Tendsto (normalized v s x c (fun _ => 0) (fun _ => 0)) atTop (𝓝 (sharp v s x)) := by
  have form (T : ℝ) : normalized v s x c (fun _ => 0) (fun _ => 0) T =
      (2*(Real.pi:ℂ))⁻¹*vert (integrand v s x) c T := by
    simp only [normalized,arc,curve,vert,ofReal_zero,add_zero,zero_add,intervalIntegral.integral_mul_const]
    have pi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [pi,I_ne_zero]
  have pi : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have h := (sharp_vertical hv hc hσ hx).const_mul (2*(Real.pi:ℂ))⁻¹
  rw [show (2*(Real.pi:ℂ))⁻¹*((2*(Real.pi:ℂ))*sharp v s x) = sharp v s x by field_simp [pi]] at h
  exact h.congr (fun T => (form T).symm)

end OMA.S_mo_208261
end

open Set Filter Complex MeasureTheory Real
open scoped Topology
section
namespace OMA.S_mo_208261

/-- On every fixed strip the numerator is uniformly bounded, so the integrand
decays at least as 1/|y| along the two horizontal connectors. -/
lemma strip_decay {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    {s : ℂ} {c H : ℝ} (hc : 0 < c) (hσ : 1 < s.re+c) (hH : 0 ≤ H) (x : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 0 < |y| → ∀ u ∈ Icc 0 H,
      ‖integrand v s x (↑(c+u)+y*I)‖ ≤ A/|y| := by
  let q : ℂ := (s.re+c : ℝ)
  let m := ∑' n, ‖LSeries.term v q n‖
  have hq : LSeriesSummable v q := LSeriesSummable_of_bounded_of_one_lt_real hv hσ
  have hm : 0 ≤ m := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨m*Real.exp (|Real.log x| * (c+H)),by positivity,fun y hy u hu => ?_⟩
  let z : ℂ := ↑(c+u)+y*I
  have hre : z.re = c+u := by simp [z]
  have hle : q.re ≤ (s+z).re := by simp [q,hre]; linarith [hu.1]
  have hsum := hq.of_re_le_re hle
  have hL : ‖LSeries v (s+z)‖ ≤ m := (norm_tsum_le_tsum_norm hsum.norm).trans
    (Summable.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re v hle) hsum.norm hq.norm)
  have hn : |y| ≤ ‖z‖ := by simpa [z] using Complex.abs_im_le_norm z
  have he : ‖Complex.exp ((Real.log x:ℂ)*z)‖ ≤ Real.exp (|Real.log x| * (c+H)) := by
    rw [Complex.norm_exp,Real.exp_le_exp];simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hre]
    exact mul_le_mul (le_abs_self _) (by linarith [hu.2]) (by linarith [hu.1]) (abs_nonneg _)
  change ‖integrand v s x z‖ ≤ _
  rw [integrand,norm_div,norm_mul]
  exact div_le_div₀ (by positivity) (mul_le_mul hL he (norm_nonneg _) hm) hy hn

lemma bounded_limit {v : ℕ → ℂ} {B : ℝ} (hv : ∀ n ≠ 0, ‖v n‖ ≤ B)
    {s : ℂ} {c H x : ℝ} (hc : 0<c) (hσ : 1<s.re+c) (hH : 0≤H) (hx : 0<x)
    {p dp : ℝ → ℝ} (hp : ∀ t, HasDerivAt p (dp t) t) (hdp : Continuous dp)
    (hrange : ∀ t, p t ∈ Icc 0 H) :
    Tendsto (normalized v s x c p dp) atTop (𝓝 (sharp v s x)) := by
  obtain ⟨A,hA,hbound⟩ := strip_decay hv hc hσ hH x
  let bent := arc (integrand v s x) c p dp
  let base := arc (integrand v s x) c (fun _ => 0) (fun _ => 0)
  have diff : Tendsto (fun T => bent T-base T) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g:=fun T : ℝ => A/T*(H+H))
    · filter_upwards [Ioi_mem_atTop (0:ℝ)] with T (hT : 0<T)
      have bd := difference_bound (max_lt hc (by linarith : 1-s.re<c)) hH hT.le
        (regular hv s x) hp hdp (fun t => (hrange t).1) (fun t => (hrange t).2)
        (M:=A/T) (fun y hy u hu => by simpa only [hy] using hbound y (hy.symm ▸ hT) u hu)
      exact bd.trans (mul_le_mul_of_nonneg_left (add_le_add (hrange T).2 (hrange (-T)).2) (by positivity))
    · simpa using (tendsto_const_nhds.div_atTop (a:=A) tendsto_id).mul_const (H+H)
  have h := (diff.const_mul (2*(Real.pi:ℂ)*I)⁻¹).add (straight_limit hv hc hσ hx)
  unfold normalized
  simpa [normalized,bent,base,mul_sub] using h

end OMA.S_mo_208261
end

open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace OMA.S_mo_208261

lemma eta_jump (s : ℂ) (m : ℕ) : ¬ ContinuousAt (sharp etaCoeff s) (m+1:ℕ) := by
  let S := ∑ n ∈ Finset.range (m+1), LSeries.term etaCoeff s n
  have left {x : ℝ} (hx : (m:ℝ)<x) (hy : x<(m:ℝ)+1) : sharp etaCoeff s x = S := by
    have hfloor := Nat.floor_eq_on_Ico m x ⟨hx.le,hy⟩
    simp only [sharp,hfloor,S]
    exact Finset.sum_congr rfl (fun n hn => by
      have hn' : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have ne : (n:ℝ) ≠ x := (lt_of_le_of_lt (by exact_mod_cast hn') hx).ne
      simp [ne])
  have center : sharp etaCoeff s (m+1:ℕ) = S + LSeries.term etaCoeff s (m+1)*(2:ℂ)⁻¹ := by
    rw [sharp, Nat.floor_natCast,Finset.sum_range_succ]
    simp only [if_pos rfl]
    -- Expand just the single terminal term.
    change _ = (∑ n ∈ Finset.range (m+1), LSeries.term etaCoeff s n) + _
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have ne : (n:ℝ) ≠ ((m+1:ℕ):ℝ) := by exact_mod_cast (Finset.mem_range.mp hn).ne
    simp only [if_neg ne,mul_one]
  have hlim : Tendsto (sharp etaCoeff s) (𝓝[<] ((m+1:ℕ):ℝ)) (𝓝 S) := by
    apply (tendsto_const_nhds (x:=S)).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Iio ((m+1:ℕ):ℝ)),
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by exact_mod_cast Nat.lt_succ_self m : (m:ℝ)<((m+1:ℕ):ℝ)))] with x hx hm
    exact (left hm (by simpa using hx)).symm
  intro h
  have eq := tendsto_nhds_unique (h.continuousWithinAt (s:=Iio ((m+1:ℕ):ℝ))).tendsto hlim
  rw [center] at eq
  have hterm : LSeries.term etaCoeff s (m+1) ≠ 0 := by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _)]
    exact div_ne_zero (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))
      (by simpa using Complex.natCast_add_one_cpow_ne_zero m s)
  exact (mul_ne_zero hterm (by norm_num : (2:ℂ)⁻¹ ≠ 0)) (by linear_combination eq)

theorem complete :
    (∀ (v : ℕ → ℂ) (B : ℝ), (∀ n ≠ 0, ‖v n‖ ≤ B) →
      ∀ (s : ℂ) (c H x : ℝ), 0<c → 1<s.re+c → 0≤H → 0<x →
      ∀ (p dp : ℝ → ℝ), (∀ t, HasDerivAt p (dp t) t) → Continuous dp →
      (∀ t, p t ∈ Icc 0 H) → Tendsto (normalized v s x c p dp) atTop (𝓝 (sharp v s x))) ∧
    (∀ (v : ℕ → ℂ) (B : ℝ), (∀ n ≠ 0, ‖v n‖ ≤ B) →
      ∀ (s : ℂ) (c H b x : ℝ), 0<c → 1<s.re+c → 0≤H → 0<b → 0<x →
      Tendsto (normalized v s x c (bump H b x) (bumpDeriv H b x)) atTop (𝓝 (sharp v s x))) ∧
    (∀ (s : ℂ) (m : ℕ), ¬ ContinuousAt (sharp etaCoeff s) (m+1:ℕ)) := by
  refine ⟨?_, ?_, eta_jump⟩
  · intro v B hv s c H x hc hσ hH hx p dp hp hdp hrange
    exact bounded_limit hv hc hσ hH hx hp hdp hrange
  · intro v B hv s c H b x hc hσ hH hb hx
    exact (gaussian_limit_iff hv hc hσ hH hb x _).mpr (straight_limit hv hc hσ hx)

end OMA.S_mo_208261
end

theorem OMA.solution : type_of% @OMA.S_mo_208261.main := OMA.S_mo_208261.complete

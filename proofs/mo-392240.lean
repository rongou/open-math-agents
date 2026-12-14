import OMAStatements.S_mo_392240

/-!
The proof starts from the sharp Perron formula to the right of the pole
at two. The functional equation and the Gamma reflection formula bound ζ
on the left edge. A twice integrated fractional-part formula and
Hadamard's three-lines theorem give sublinear growth on every required
interior strip. The horizontal integrals tend to zero, so the simple pole
contributes precisely y²/2 in the shift. The symmetric Perron formula
gives half weight at each jump. The contour-shift idea is due to reuns
in the original MathOverflow discussion.
-/
noncomputable section

section
open Complex Set Filter Metric MeasureTheory
open scoped Topology
section
namespace PerronDeformation

def integrand (v : ℕ → ℂ) (s : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  LSeries v (s+z) * Complex.exp ((Real.log x : ℂ)*z) / z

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

end PerronDeformation
end
end

section
open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace PerronDeformation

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

end PerronDeformation
end
end

section
open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace PerronDeformation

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

end PerronDeformation
end
end

section
open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace PerronDeformation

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

end PerronDeformation
end
end

section
open Set Filter Complex Real MeasureTheory
open scoped Topology
section
namespace PerronDeformation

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

end PerronDeformation
end
end

section
open Filter Set Complex Real MeasureTheory
open scoped Topology
section
namespace PerronDeformation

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

end PerronDeformation
end
end

section
open Set Filter Complex Real MeasureTheory
open scoped Topology
section
namespace PerronDeformation

/-- The half-weighted partial sum over positive integers at most x. The Mathlib
Dirichlet term with index zero is identically zero. -/
def sharp (v : ℕ → ℂ) (s : ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), LSeries.term v s n * (if (n:ℝ)=x then (2:ℂ)⁻¹ else 1)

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

end PerronDeformation
end
end

section
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
section
namespace ZetaResidue

def fracCut (x : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t => (↑(Int.fract t : ℝ) : ℂ)) x

lemma measurable_fracCut : Measurable fracCut :=
  (Complex.continuous_ofReal.measurable.comp measurable_fract).indicator measurableSet_Ioi

lemma norm_fracCut (x : ℝ) : ‖fracCut x‖ ≤ 1 := by
  by_cases h : 1 < x
  · simpa [fracCut, h, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
      using (Int.fract_lt_one x).le
  · simp [fracCut, h]

lemma fracCut_local : LocallyIntegrableOn fracCut (Ioi 0) :=
  (locallyIntegrableOn_const (1:ℝ)).mono measurable_fracCut.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using norm_fracCut t)

lemma fracCut_top : fracCut =O[atTop] fun x:ℝ => x ^ (-(0:ℝ)) :=
  isBigO_of_le _ fun x => by simpa using norm_fracCut x

lemma fracCut_zero (b : ℝ) : fracCut =O[𝓝[>] 0] fun x:ℝ => x ^ (-b) := by
  apply IsBigO.of_bound 1
  filter_upwards [((gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with x hx
  simp [fracCut,not_lt.mpr hx.le]

def fracM (s : ℂ) : ℂ := mellin fracCut (-s)

lemma fracM_diff {s:ℂ} (hs : 0<s.re) : DifferentiableAt ℂ fracM s := by
  exact (mellin_differentiableAt_of_isBigO_rpow fracCut_local fracCut_top
    (show (-s).re < 0 by simpa) (fracCut_zero ((-s).re-1)) (by linarith)).comp s differentiableAt_id.neg

lemma fracM_integrand (s : ℂ) (t : ℝ) :
    (t:ℂ)^(-s-1) • fracCut t =
      (Ioi (1:ℝ)).indicator (fun x:ℝ => (↑(Int.fract x : ℝ) : ℂ)*(x:ℂ)^(-s-1)) t := by
  by_cases h : 1<t <;> simp [fracCut,h, mul_comm]

lemma fracM_eq (s : ℂ) : fracM s = ∫ t:ℝ in Ioi 1, (↑(Int.fract t : ℝ) : ℂ)*(t:ℂ)^(-s-1) := by
  simp_rw [fracM,mellin,fracM_integrand]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))]

lemma fracM_integrable {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (fun t:ℝ => (↑(Int.fract t : ℝ) : ℂ)*(t:ℂ)^(-s-1)) (Ioi 1) := by
  have h := mellinConvergent_of_isBigO_rpow fracCut_local fracCut_top
    (show (-s).re < 0 by simpa) (fracCut_zero ((-s).re-1)) (by linarith)
  simp only [MellinConvergent,fracM_integrand,IntegrableOn,integrable_indicator_iff measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))] at h
  exact h

end ZetaResidue
end
end

section
open Set Filter MeasureTheory Complex Asymptotics ArithmeticFunction
open scoped Topology
section
namespace ZetaResidue

lemma floor_zeta {s:ℂ} (hs : 1<s.re) :
    riemannZeta s = s * ∫ t:ℝ in Ioi 1, (⌊t⌋₊:ℂ)*(t:ℂ)^(-(s+1)) := by
  rw [← LSeries_one_eq_riemannZeta hs]
  have h (n:ℕ) : (∑ _k ∈ Finset.Icc 1 n, (1:ℂ)) = n := by simp
  convert LSeries_eq_mul_integral (1:ℕ→ℂ) zero_le_one hs (LSeriesSummable_one_iff.mpr hs) ?_ using 1
  · simp [h]
  · simp only [Pi.one_apply,h,Real.rpow_one]
    exact isBigO_of_le _ fun n => by simp

lemma frac_identity_large {s:ℂ} (hs : 1<s.re) :
    riemannZeta₁ s = s - (s-1)*s*fracM s := by
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hp : (-s).re < -1 := by simpa
  have integral_id : (∫ t:ℝ in Ioi 1, (⌊t⌋₊:ℂ)*(t:ℂ)^(-(s+1))) =
      (∫ t:ℝ in Ioi 1, (t:ℂ)^(-s)) - fracM s := by
    rw [fracM_eq,← integral_sub (integrableOn_Ioi_cpow_of_lt hp zero_lt_one)
      (fracM_integrable (by linarith))]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h0 : 0<t := lt_trans zero_lt_one ht
    have hf : (⌊t⌋₊:ℂ) = (t:ℂ) - (Int.fract t:ℝ) := by
      exact_mod_cast (show (⌊t⌋₊:ℝ)=t-Int.fract t by
        rw [natCast_floor_eq_intCast_floor h0.le,Int.fract];ring)
    have eq : (t:ℂ)^(-s) = (t:ℂ)*(t:ℂ)^(-s-1) := by
      calc
        _ = (t:ℂ)^(1+(-s-1)) := by congr 1;ring
        _ = _ := by rw [cpow_add _ _ (ofReal_ne_zero.mpr h0.ne'),cpow_one]
    dsimp only
    rw [hf,eq,show -(s+1) = -s-1 by ring]
    ring
  rw [integral_Ioi_cpow_of_lt hp zero_lt_one] at integral_id
  simp only [ofReal_one,one_cpow] at integral_id
  have e := floor_zeta hs
  rw [integral_id,riemannZeta_eq_inv_sub_mul hs1] at e
  rw [show -s+1= -(s-1) by ring,neg_div_neg_eq] at e
  field_simp [sub_ne_zero.mpr hs1] at e
  linear_combination e

end ZetaResidue
end
end

section
open Complex Filter Set MeasureTheory
open scoped ComplexConjugate Topology
section
namespace CriticalMellin
def line (t:ℝ) : ℂ := 1/2+(t:ℂ)*I

lemma gamma_sq (t:ℝ) : ‖Gamma (line t)‖^2 = Real.pi/Real.cosh (Real.pi*t) := by
  have E : 1-line t = conj (line t) := by
    apply Complex.ext <;> norm_num [line, mul_re, mul_im]
  have sinE : sin (Real.pi*line t) = (Real.cosh (Real.pi*t):ℂ) := by
    have e : (Real.pi:ℂ)*line t = ((Real.pi/2:ℝ):ℂ) + ((Real.pi*t:ℝ):ℂ)*I := by
      dsimp [line];push_cast;ring
    rw [e,sin_add_mul_I,←ofReal_sin,←ofReal_cos,Real.sin_pi_div_two,Real.cos_pi_div_two,
      ← ofReal_cosh];simp
  have main := Complex.Gamma_mul_Gamma_one_sub (line t)
  rw [E,Gamma_conj,Complex.mul_conj,sinE,←ofReal_div] at main
  exact (Complex.sq_norm _).trans (Complex.ofReal_injective main)

lemma line_re (t:ℝ) : (line t).re=1/2 := by norm_num [line,mul_re]

end CriticalMellin
end
end

section
open Complex Set MeasureTheory Filter
open scoped Topology
section
namespace CriticalMellin
lemma line_norm_upper (t : ℝ) : ‖line t‖ ≤ 1/2+|t| := by
  apply (norm_add_le _ _).trans
  simp [norm_div, norm_mul, Real.norm_eq_abs]

end CriticalMellin
end
end

section
open Complex Set MeasureTheory Filter
open scoped Topology
section
namespace CriticalMellin

lemma cosh_bounds (x:ℝ) : Real.exp |x|/2 ≤ Real.cosh x ∧ Real.cosh x ≤ Real.exp |x| := by
  have hh : Real.cosh x = Real.cosh |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  rw [hh, Real.cosh_eq]
  have le : Real.exp (-|x|) ≤ Real.exp |x| := Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  constructor <;> linarith [Real.exp_pos (-|x|)]

lemma gamma_weight (t:ℝ) : 1 ≤ ‖Gamma (line t)‖ * Real.exp (Real.pi * |t| / 2) ∧
    ‖Gamma (line t)‖ * Real.exp (Real.pi * |t| / 2) ≤ 3 := by
  let X := Real.pi*|t|
  have abs_eq : |Real.pi*t|=X := by rw [abs_mul, abs_of_pos Real.pi_pos]
  obtain ⟨ca,cb⟩ := cosh_bounds (Real.pi*t)
  rw [abs_eq] at ca cb
  have he : Real.exp (X/2)^2 = Real.exp X := by
    rw [sq, ← Real.exp_add];congr 1;ring
  have H : (‖Gamma (line t)‖*Real.exp (X/2))^2 = Real.pi*Real.exp X/Real.cosh (Real.pi*t) := by
    rw [mul_pow, gamma_sq, he];ring
  have hp := Real.cosh_pos (Real.pi*t)
  have a : Real.pi ≤ Real.pi*Real.exp X/Real.cosh (Real.pi*t) := by
    apply (le_div_iff₀ hp).mpr
    exact mul_le_mul_of_nonneg_left cb Real.pi_pos.le
  have b : Real.pi*Real.exp X/Real.cosh (Real.pi*t) ≤ 2*Real.pi := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ca)]
  rw [← H] at a b
  change 1 ≤ ‖Gamma (line t)‖*Real.exp (X/2) ∧ ‖Gamma (line t)‖*Real.exp (X/2) ≤ 3
  have hz := mul_nonneg (norm_nonneg (Gamma (line t))) (Real.exp_pos (X/2)).le
  constructor <;> nlinarith [Real.pi_gt_three, Real.pi_lt_four]

end CriticalMellin
end
end

section
open Set Filter Complex Real MeasureTheory
open scoped Topology
section
namespace InverseZeta

/-- Truncated integral with y=1/x, after parametrizing the contour by its height. -/
def lineIntegral (c y T : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * PerronDeformation.vert
    (fun z : ℂ => riemannZeta (z-1) * Complex.exp ((Real.log y:ℂ)*z) / z) c T

def counted (y : ℝ) : ℝ :=
  let m : ℝ := ⌊y⌋₊
  (m*(m+1) - (if m=y then m else 0))/2
def remainder (y : ℝ) : ℝ := counted y - y^2/2

lemma triangular (n : ℕ) : (∑ j ∈ Finset.range (n+1), (j:ℂ)) = n*(n+1)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ,ih];push_cast;ring

lemma weighted (y : ℝ) : PerronDeformation.sharp 1 (-1) y = (counted y:ℂ) := by
  let n := ⌊y⌋₊
  have w (j:ℕ) : LSeries.term (1:ℕ → ℂ) (-1) j = (j:ℂ) := by
    by_cases h:j=0
    · simp [h]
    · simp [LSeries.term_of_ne_zero h,Complex.cpow_neg]
  simp only [PerronDeformation.sharp,w]
  change (∑ j ∈ Finset.range (n+1), (j:ℂ) * if (j:ℝ)=y then (2:ℂ)⁻¹ else 1) = _
  by_cases hy : (n:ℝ)=y
  · rw [Finset.sum_range_succ]
    have eq : (∑ j ∈ Finset.range n, (j:ℂ) * if (j:ℝ)=y then (2:ℂ)⁻¹ else 1) =
        ∑ j ∈ Finset.range n, (j:ℂ) := Finset.sum_congr rfl (fun j hj => by
          have ne : (j:ℝ) ≠ y := hy ▸ (by exact_mod_cast (Finset.mem_range.mp hj).ne : (j:ℝ) ≠ (n:ℝ))
          simp only [if_neg ne,mul_one])
    have h := triangular n
    rw [Finset.sum_range_succ] at h
    change _ = (↑(((n:ℝ)*(n+1) - (if (n:ℝ)=y then (n:ℝ) else 0))/2 : ℝ):ℂ)
    rw [eq,if_pos hy,if_pos hy];push_cast;linear_combination h
  · have eq : (∑ j ∈ Finset.range (n+1), (j:ℂ) * if (j:ℝ)=y then (2:ℂ)⁻¹ else 1) =
        ∑ j ∈ Finset.range (n+1), (j:ℂ) := Finset.sum_congr rfl (fun j _ => by
          have ne : (j:ℝ) ≠ y := by
            intro e
            have fl : n=j := by dsimp [n];rw [← e,Nat.floor_natCast]
            exact hy (fl ▸ e)
          simp only [if_neg ne,mul_one])
    change _ = (↑(((n:ℝ)*(n+1) - (if (n:ℝ)=y then (n:ℝ) else 0))/2 : ℝ):ℂ)
    rw [eq,triangular,if_neg hy];push_cast;ring

lemma right_line {c y : ℝ} (hc : 2<c) (hy : 0<y) :
    Tendsto (fun T => lineIntegral c y T) atTop (𝓝 (counted y:ℂ)) := by
  have h := PerronDeformation.sharp_vertical (v:=(1:ℕ → ℂ)) (s:= -1) (B:=1)
    (fun _ _ => by simp) (by linarith : 0<c) (by norm_num;linarith) hy
  rw [weighted] at h
  have inv : (2*(Real.pi:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hh := h.const_mul (2*(Real.pi:ℂ))⁻¹
  rw [inv_mul_cancel_left₀ inv] at hh
  apply hh.congr
  intro T
  unfold lineIntegral PerronDeformation.vert
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  have σ : 1 < (-1+((c:ℂ)+t*I)).re := by simp;linarith
  simp only [PerronDeformation.integrand,LSeries_one_eq_riemannZeta σ]
  congr 3 <;> ring

lemma at_integer (n : ℕ) : remainder n = 0 := by simp [remainder,counted];ring

end InverseZeta
end
end

section
open Set Filter Real
open scoped Topology
section
namespace InverseZeta

lemma on_gap (m : ℕ) {u : ℝ} (hu : 0<u) (hh : u<1) :
    remainder (m+u) = (m:ℝ)*(1/2-u) - u^2/2 := by
  have hf : ⌊(m:ℝ)+u⌋₊ = m := Nat.floor_eq_on_Ico _ _ ⟨by linarith,by linarith⟩
  have he : (m:ℝ) ≠ m+u := by linarith
  simp only [remainder,counted,hf,if_neg he,sub_zero]
  ring

lemma first_gap {y : ℝ} (hy : 0<y) (hy' : y<1) : remainder y = -y^2/2 := by
  simpa [neg_div] using on_gap 0 hy hy'

lemma signs (m : ℕ) (hm : 0 < m) :
    0 < remainder (m+1/4) ∧ remainder (m+3/4) < 0 := by
  rw [on_gap m (by norm_num : (0:ℝ)<1/4) (by norm_num),
      on_gap m (by norm_num : (0:ℝ)<3/4) (by norm_num)]
  have mone : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  constructor <;> nlinarith

end InverseZeta
end
end

section
open Set Filter Complex MeasureTheory Real
open scoped Topology
section
namespace InverseZeta

def saw (x : ℝ) : ℂ := (Int.fract x:ℝ) - (1/2:ℂ)
def periodicPrimitive (x : ℝ) : ℂ :=
  ((Int.fract x : ℝ):ℂ)*(((Int.fract x:ℝ):ℂ)-1)/2

lemma frac_cell {n : ℕ} {x : ℝ} (hl : (n:ℝ)<x) (hr : x<(n:ℝ)+1) :
    Int.fract x = x-n := by
  have h : ⌊x⌋ = (n:ℤ) := Int.floor_eq_iff.mpr (by norm_cast at *; exact ⟨hl.le,hr⟩)
  simp [Int.fract,h]

lemma primitive_bound (x : ℝ) : ‖periodicPrimitive x‖ ≤ 1 := by
  have f := Int.fract_nonneg x
  have g := Int.fract_lt_one x
  have h : ((Int.fract x:ℝ):ℂ)-1 = ((Int.fract x-1:ℝ):ℂ) := by push_cast;rfl
  rw [periodicPrimitive,norm_div,norm_mul,h]
  simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,abs_of_nonneg f,abs_of_neg (by linarith : Int.fract x-1<0)]
  nlinarith [sq_nonneg (Int.fract x)]

lemma power_deriv (r : ℂ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (fun t : ℝ => (t:ℂ)^r) (r*(x:ℂ)^(r-1)) x := by
  by_cases hr:r=0
  · simp [hr,hasDerivAt_const]
  exact hasDerivAt_ofReal_cpow_const hx.ne' hr

lemma cell_ibp (n : ℕ) (hn : 0<n) (s : ℂ) :
    (∫ x in (n:ℝ)..(n+1), saw x * (x:ℂ)^(-s-1)) =
    (s+1)*∫ x in (n:ℝ)..(n+1), periodicPrimitive x * (x:ℂ)^(-s-2) := by
  let p := fun x : ℝ => ((x:ℂ)-n)*((x:ℂ)-n-1)/2
  let dp := fun x : ℝ => (x:ℂ)-n-1/2
  have der (x : ℝ) : HasDerivAt p (dp x) x := by
    let h := (Complex.ofRealCLM.hasDerivAt (x:=x)).sub_const (n:ℂ)
    convert! (h.mul (h.sub_const 1)).div_const 2 using 1
    dsimp [dp];ring
  have hx (x : ℝ) (hm : x ∈ uIcc (n:ℝ) (n+1)) : 0<x := by
    rw [uIcc_of_le (by linarith)] at hm;exact (by exact_mod_cast hn : 0<(n:ℝ)).trans_le hm.1
  have co (r : ℂ) : ContinuousOn (fun x : ℝ => (x:ℂ)^r) (uIcc (n:ℝ) (n+1)) :=
    fun x h => (power_deriv r (hx x h)).continuousAt.continuousWithinAt
  have pc : Continuous p := by unfold p;fun_prop
  have dc : Continuous dp := by unfold dp;fun_prop
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(n:ℝ)) (b:=n+1) (u:=fun x : ℝ => (x:ℂ)^(-s-1)) (u':=fun x : ℝ => (-s-1)*(x:ℂ)^(-s-2))
    (v:=p) (v':=dp) (co _) pc.continuousOn
    (fun x h => by
      rw [show -s-2=(-s-1)-1 by ring]
      exact power_deriv _ (hx x (Ioo_subset_Icc_self h)))
    (fun x _ => der x) ((continuousOn_const.mul (co _)).intervalIntegrable) (dc.intervalIntegrable ..)
  have e1 : (∫ x in (n:ℝ)..n+1, saw x*(x:ℂ)^(-s-1)) =
      ∫ x in (n:ℝ)..n+1, (x:ℂ)^(-s-1)*dp x := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith);intro x hx
    simp only [saw,frac_cell hx.1 hx.2,ofReal_sub,ofReal_natCast,dp];ring
  have e2 : (∫ x in (n:ℝ)..n+1, (-s-1)*(x:ℂ)^(-s-2)*p x) =
      (-s-1)*∫ x in (n:ℝ)..n+1, periodicPrimitive x*(x:ℂ)^(-s-2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith);intro x hx
    simp only [p,periodicPrimitive,frac_cell hx.1 hx.2,ofReal_sub,ofReal_natCast];ring
  rw [e1,eq,e2]
  simp [p];ring

end InverseZeta
end
end

section
open Complex Set Filter Real MeasureTheory
open scoped Topology
section
namespace InverseZeta

lemma cosine_bound (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos,norm_div,Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have h := norm_add_le (Complex.exp (z*I)) (Complex.exp (-z*I))
  simp only [Complex.norm_exp,mul_I_re,neg_im,neg_neg] at h
  linarith [Real.exp_le_exp.mpr (neg_le_abs z.im),Real.exp_le_exp.mpr (le_abs_self z.im)]

lemma zeta_right_bound : ∃ A : ℝ, 0≤A ∧ ∀ z : ℂ, (3:ℝ)/2 ≤ z.re → ‖riemannZeta z‖ ≤ A := by
  let q : ℂ := (3:ℝ)/2
  have hq : 1 < q.re := by norm_num [q]
  have hs := LSeriesSummable_one_iff.mpr hq
  refine ⟨∑' n, ‖LSeries.term 1 q n‖,tsum_nonneg (fun _ => norm_nonneg _),?_,⟩
  intro z hz
  have hqz : q.re ≤ z.re := by simpa [q] using hz
  rw [← LSeries_one_eq_riemannZeta (hq.trans_le hqz)]
  exact (norm_tsum_le_tsum_norm (hs.of_re_le_re hqz).norm).trans
    (Summable.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re 1 hqz) (hs.of_re_le_re hqz).norm hs.norm)

/-- On the left boundary of the chosen strip, reflection reduces the only Gamma
factor to the line Re=1/2, where reflection gives its norm exactly. -/
lemma zeta_left_linear : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = -1/2 →
    ‖riemannZeta z‖ ≤ C*(1+|z.im|) := by
  obtain ⟨A,hA,hZ⟩ := zeta_right_bound
  let P := (2*Real.pi)^(-(3:ℝ)/2)
  have hP : 0≤P := Real.rpow_nonneg (by positivity) _
  refine ⟨2*P*3*A,by positivity,?_⟩
  intro z hre
  let w := 1-z
  let a := CriticalMellin.line (-z.im)
  have hr : w.re = 3/2 := by simp [w,hre];ring
  have wi : w.im = -z.im := by simp [w]
  have wa : w=a+1 := by apply Complex.ext <;> norm_num [w,a,CriticalMellin.line,hre] <;> ring
  have hne (n : ℕ) : w ≠ -n := by
    intro h;have := congrArg Complex.re h;simp only [hr,neg_re,natCast_re] at this; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hn1 : w ≠ 1 := fun h => by have hh := hr;rw [h,one_re] at hh;norm_num at hh
  have eq := riemannZeta_one_sub hne hn1
  rw [show 1-w=z by dsimp [w];ring] at eq
  have arg : a ≠ 0 := by intro e;have h := CriticalMellin.line_re (-z.im);change a.re=_ at h;rw [e,zero_re] at h;norm_num at h
  have hg : Gamma w = a*Gamma a := wa ▸ Gamma_add_one a arg
  have ha : ‖a‖ ≤ 1+|z.im| := by
    have h := CriticalMellin.line_norm_upper (-z.im);rw [abs_neg] at h;dsimp [a];linarith
  have he : ‖cos ((Real.pi:ℂ)*w/2)‖ ≤ Real.exp (Real.pi*|z.im|/2) := by
    have e : |((Real.pi:ℂ)*w/2).im| = Real.pi*|z.im|/2 := by
      simp [wi,abs_div,abs_mul,abs_of_nonneg Real.pi_pos.le]
    rw [← e];apply cosine_bound
  have gc : ‖Gamma a‖ * ‖cos ((Real.pi:ℂ)*w/2)‖ ≤ 3 := by
    have u := (CriticalMellin.gamma_weight (-z.im)).2
    rw [abs_neg] at u
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans u
  have pow : ‖(2*(Real.pi:ℂ))^(-w)‖=P := by
    rw [show (2*(Real.pi:ℂ))=((2*Real.pi:ℝ):ℂ) by push_cast;rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),neg_re,hr]
    dsimp [P];rw [neg_div]
  have zbd := hZ w hr.ge
  rw [eq,hg]
  simp only [norm_mul,Complex.norm_ofNat,pow]
  calc _ = 2*P*‖a‖*(‖Gamma a‖*‖cos ((Real.pi:ℂ)*w/2)‖)*‖riemannZeta w‖ := by ring
    _ ≤ 2*P*(1+|z.im|)*3*A := by gcongr
    _ = _ := by ring

end InverseZeta
end
end

section
open Set Filter MeasureTheory Complex Asymptotics
open scoped Topology
section
namespace InverseZeta

def eulerCut : ℝ → ℂ := (Ioi (1 : ℝ)).indicator periodicPrimitive

lemma primitive_meas : Measurable periodicPrimitive := by
  have h := Complex.continuous_ofReal.measurable.comp measurable_fract
  exact (h.mul (h.sub measurable_const)).div_const 2

lemma eulerCut_meas : Measurable eulerCut := primitive_meas.indicator measurableSet_Ioi
lemma eulerCut_bound (x : ℝ) : ‖eulerCut x‖ ≤ 1 := by
  by_cases h : 1<x <;> simp [eulerCut,h,primitive_bound]

lemma euler_local : LocallyIntegrableOn eulerCut (Ioi 0) :=
  (locallyIntegrableOn_const (1:ℝ)).mono eulerCut_meas.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using eulerCut_bound t)
lemma euler_top : eulerCut =O[atTop] fun x:ℝ => x ^ (-(0:ℝ)) :=
  isBigO_of_le _ fun x => by simpa using eulerCut_bound x
lemma euler_zero (b : ℝ) : eulerCut =O[𝓝[>] 0] fun x:ℝ => x ^ (-b) := by
  apply IsBigO.of_bound 1
  filter_upwards [((gt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds)] with x hx
  simp [eulerCut,not_lt.mpr hx.le]

def eulerM (s : ℂ) := mellin eulerCut (-s-1)
lemma euler_diff {s:ℂ} (hs : -1<s.re) : DifferentiableAt ℂ eulerM s := by
  have h : (-s-1).re < 0 := by simp;linarith
  exact (mellin_differentiableAt_of_isBigO_rpow euler_local euler_top h
    (euler_zero ((-s-1).re-1)) (by linarith)).comp s (differentiableAt_id.neg.sub_const 1)
lemma euler_kernel (s : ℂ) (t : ℝ) :
    (t:ℂ)^((-s-1)-1) • eulerCut t =
      (Ioi (1:ℝ)).indicator (fun x:ℝ => periodicPrimitive x*(x:ℂ)^(-s-2)) t := by
  rw [show -s-1-1 = -s-2 by ring]
  by_cases h : 1<t <;> simp [eulerCut,h,mul_comm]
lemma euler_eq (s : ℂ) : eulerM s = ∫ t:ℝ in Ioi 1, periodicPrimitive t*(t:ℂ)^(-s-2) := by
  simp_rw [eulerM,mellin,euler_kernel]
  rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))]
lemma euler_int {s : ℂ} (hs : -1<s.re) :
    IntegrableOn (fun t:ℝ => periodicPrimitive t*(t:ℂ)^(-s-2)) (Ioi 1) := by
  have h := mellinConvergent_of_isBigO_rpow euler_local euler_top
    (show (-s-1).re < 0 by simp;linarith) (euler_zero ((-s-1).re-1)) (by linarith)
  simpa only [MellinConvergent,euler_kernel,IntegrableOn,integrable_indicator_iff measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))] using h

lemma euler_norm {s : ℂ} (hs : -1/2 ≤ s.re) : ‖eulerM s‖ ≤ 2 := by
  rw [euler_eq]
  calc _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ x:ℝ in Ioi 1, x^(-(3:ℝ)/2) := by
      apply setIntegral_mono_on (euler_int (by linarith : -1<s.re)).norm
        (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one) measurableSet_Ioi
      intro x hx
      have hp : 0 < x := zero_lt_one.trans hx
      rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hp]
      apply (mul_le_mul_of_nonneg_right (primitive_bound x) (Real.rpow_nonneg hp.le _)).trans
      rw [one_mul]
      apply Real.rpow_le_rpow_of_exponent_le hx.le
      simp;linarith
    _ = _ := by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one];norm_num

end InverseZeta
end
end

section
open Set Filter MeasureTheory Complex
open scoped Topology
section
namespace InverseZeta

lemma saw_aux {s : ℂ} (hs : 0<s.re) :
    IntegrableOn (fun x : ℝ => saw x*(x:ℂ)^(-s-1)) (Ioi 1) ∧
    (∫ x : ℝ in Ioi 1, saw x*(x:ℂ)^(-s-1)) = ZetaResidue.fracM s -(1/2:ℂ)*s⁻¹ := by
  have hpow : (-s-1).re < -1 := by simp; linarith
  have hi := (integrableOn_Ioi_cpow_of_lt hpow zero_lt_one).const_mul (1/2:ℂ)
  have hf := ZetaResidue.fracM_integrable hs
  have form (x:ℝ) : saw x*(x:ℂ)^(-s-1) =
      ((Int.fract x:ℝ):ℂ)*(x:ℂ)^(-s-1) - (1/2:ℂ)*(x:ℂ)^(-s-1) := by simp [saw,sub_mul]
  simp_rw [form]
  refine ⟨hf.sub hi,?_⟩
  rw [integral_sub hf hi,integral_const_mul,← ZetaResidue.fracM_eq,integral_Ioi_cpow_of_lt hpow zero_lt_one]
  simp

lemma integrate_cells {s : ℂ} (hs : 0<s.re) :
    ZetaResidue.fracM s - (1/2:ℂ)*s⁻¹ = (s+1)*eulerM s := by
  let f := fun x : ℝ => saw x*(x:ℂ)^(-s-1)
  let g := fun x : ℝ => periodicPrimitive x*(x:ℂ)^(-s-2)
  obtain ⟨hi,heq⟩ := saw_aux hs
  have hg := euler_int (by linarith : -1<s.re)
  have onI {h : ℝ → ℂ} (ih : IntegrableOn h (Ioi 1)) {a b : ℝ} (ha : 1≤a) (hb : a≤b) :
      IntervalIntegrable h volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (ih.mono_set (show Ioc a b ⊆ Ioi 1 from fun x hx => ha.trans_lt hx.1))
  have eq (n : ℕ) : (∫ x in (1:ℝ)..(n+1), f x) = (s+1)*∫ x in (1:ℝ)..(n+1), g x := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have hn : (1:ℝ)≤n+1 := by linarith [Nat.cast_nonneg n (α:=ℝ)]
      have hl : (n:ℝ)+1 ≤ n+1+1 := by linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals (onI hi le_rfl hn) (onI hi hn hl),
        ← intervalIntegral.integral_add_adjacent_intervals (onI hg le_rfl hn) (onI hg hn hl),mul_add,ih]
      congr 1
      simpa [f,g] using cell_ibp (n+1) (Nat.succ_pos n) s
  have ht : Tendsto (fun n:ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := intervalIntegral_tendsto_integral_Ioi 1 hi ht
  have h2 := (intervalIntegral_tendsto_integral_Ioi 1 hg ht).const_mul (s+1)
  rw [← heq,euler_eq]
  exact tendsto_nhds_unique h1 (h2.congr fun n => (eq n).symm)

lemma euler_identity_large {s : ℂ} (hs : 1<s.re) :
    riemannZeta₀ s = 1/2 - s*(s+1)*eulerM s := by
  have h0 : s ≠ 0 := by rintro rfl;norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl;norm_num at hs
  have h := ZetaResidue.frac_identity_large hs
  have step := integrate_cells (by linarith : 0<s.re)
  have frac : ZetaResidue.fracM s = (s+1)*eulerM s+(1/2:ℂ)*s⁻¹ := sub_eq_iff_eq_add.mp step
  rw [riemannZeta₁,frac] at h
  field_simp [h0] at h
  have eq : (s-1)*(2*riemannZeta₀ s-1+2*s*(s+1)*eulerM s)=0 := by linear_combination h
  have small := (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr h1)
  linear_combination small/2


lemma euler_identity {s : ℂ} (hs : -1<s.re) :
    riemannZeta₀ s = 1/2 - s*(s+1)*eulerM s := by
  let D := {z:ℂ | -1<z.re}
  have op : IsOpen D := isOpen_lt continuous_const continuous_re
  have cv : Convex ℝ D := (convex_Ioi (-1:ℝ)).linear_preimage Complex.reLm
  have reg : AnalyticOnNhd ℂ (fun z:ℂ => 1/2 - z*(z+1)*eulerM z) D := by
    apply DifferentiableOn.analyticOnNhd _ op
    intro z hz
    exact ((differentiableAt_const (c:=(1/2:ℂ))).sub ((differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
      (euler_diff hz))).differentiableWithinAt
  have hol : AnalyticOnNhd ℂ riemannZeta₀ D := fun z _ => differentiable_riemannZeta₀.analyticAt z
  exact hol.eqOn_of_preconnected_of_eventuallyEq reg cv.isPreconnected (show (2:ℂ) ∈ D by norm_num [D])
    (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : 1<(2:ℂ).re))
      fun _ hz => euler_identity_large hz) hs

end InverseZeta
end
end

section
open Set Complex Real Filter
open scoped Topology
section
namespace InverseZeta

lemma regular_bound {z : ℂ} (h₁ : -1/2 ≤ z.re) (h₂ : z.re ≤ 3/2) :
    ‖riemannZeta₀ z‖ ≤ 20*(1+|z.im|)^2 := by
  rw [euler_identity (by linarith)]
  have hz := Complex.norm_le_abs_re_add_abs_im z
  have hr : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hp : ‖z+1‖ ≤ ‖z‖+1 := by simpa using norm_add_le z 1
  have h := norm_sub_le (1/2:ℂ) (z*(z+1)*eulerM z)
  norm_num [norm_mul] at h
  apply h.trans
  have prod : ‖z‖ * ‖z+1‖ * ‖eulerM z‖ ≤ (2+|z.im|)*(3+|z.im|)*2 := by
    gcongr <;> first | linarith | exact euler_norm h₁
  nlinarith [abs_nonneg z.im,sq_nonneg |z.im|]

lemma regular_edges : ∃ K : ℝ, 1 ≤ K ∧
    (∀ z : ℂ, z.re = -1/2 → ‖riemannZeta₀ z‖ ≤ K*(1+|z.im|)) ∧
    ∀ z : ℂ, z.re = 3/2 → ‖riemannZeta₀ z‖ ≤ K := by
  obtain ⟨A,hA,hL⟩ := zeta_left_linear
  obtain ⟨B,hB,hR⟩ := zeta_right_bound
  refine ⟨A+B+3,by linarith,?_,?_⟩
  all_goals intro z hz
  all_goals have hne : z ≠ 1 := fun e => by rw [e,one_re] at hz;norm_num at hz
  all_goals have he := riemannZeta_eq_inv_sub_add hne
  all_goals have bound : ‖riemannZeta₀ z‖ ≤ ‖riemannZeta z‖+‖(z-1)⁻¹‖ := by
              rw [show riemannZeta₀ z = riemannZeta z - (z-1)⁻¹ by rw [he];ring]
              apply norm_sub_le
  all_goals have half : (1/2:ℝ) ≤ ‖z-1‖ := by
              have := Complex.abs_re_le_norm (z-1)
              rw [sub_re,one_re,hz] at this
              norm_num at this <;> linarith
  all_goals have inv : ‖(z-1)⁻¹‖ ≤ 2 := by
              rw [norm_inv,← one_div];apply (div_le_iff₀ (by linarith)).mpr;linarith
  · exact bound.trans (by nlinarith [hL z hz,abs_nonneg z.im,mul_nonneg hB (abs_nonneg z.im)])
  · exact bound.trans (by linarith [hR z hz.ge])

def localFactor (T : ℝ) (z : ℂ) : ℂ := Complex.exp ((z-T*I)^2)

lemma factor_norm (T : ℝ) (z : ℂ) :
    ‖localFactor T z‖ = Real.exp (z.re^2) / Real.exp ((z.im-T)^2) := by
  rw [localFactor,Complex.norm_exp,← Real.exp_sub]
  congr 1
  simp only [sq,mul_re,sub_re,sub_im,mul_I_re,mul_I_im,ofReal_im,ofReal_re,I_re,I_im,neg_zero,sub_zero]
  ring

lemma gaussian_majorants (t T : ℝ) :
    1+|t| ≤ 2*(1+|T|)*Real.exp ((t-T)^2) ∧
    (1+|t|)^2 ≤ 4*(1+|T|)^2*Real.exp ((t-T)^2) := by
  let v := |t-T|
  have ht : |t| ≤ |T|+v := by
    have h := abs_add_le T (t-T)
    simpa [v] using h
  have vpos : 0 ≤ v := abs_nonneg _
  have tpos := abs_nonneg T
  have hv : v^2=(t-T)^2 := sq_abs _
  have e := Real.add_one_le_exp ((t-T)^2)
  have e1 : 1 ≤ Real.exp ((t-T)^2) := Real.one_le_exp (sq_nonneg _)
  have ve : v ≤ Real.exp ((t-T)^2) := by nlinarith [sq_nonneg (v-1)]
  constructor
  · nlinarith [mul_nonneg tpos (sub_nonneg.mpr e1)]
  · have hs := (sq_le_sq₀ (by positivity : 0≤1+|t|) (by positivity : 0≤1+|T|+v)).mpr (by linarith)
    have hh : (1+|T|)^2 * Real.exp ((t-T)^2) ≥ (1+|T|)^2 :=
      le_mul_of_one_le_right (sq_nonneg _) e1
    have hv' : (1+|T|)^2*Real.exp ((t-T)^2) ≥ v^2 := by
      apply le_trans (b:=Real.exp ((t-T)^2)) (by linarith)
      apply le_mul_of_one_le_left (Real.exp_pos _).le
      nlinarith [sq_nonneg |T|]
    nlinarith [sq_nonneg (1+|T|-v)]

end InverseZeta
end
end

section
open Complex Complex.HadamardThreeLines Set Real Filter
open scoped Topology
section
namespace InverseZeta

lemma interior_growth {a : ℝ} (ha : -1/2<a) (ha' : a ≤ 3/2) :
    ∃ C e : ℝ, 0<C ∧ 0≤e ∧ e<1 ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ 3/2 →
      ‖riemannZeta₀ z‖ ≤ C*(1+|z.im|)^e := by
  obtain ⟨K,hK,hl,hr⟩ := regular_edges
  let M := 2*K*Real.exp 4
  have hE : 1≤Real.exp 4 := Real.one_le_exp (by norm_num)
  have hM : 1≤M := by dsimp [M];nlinarith [mul_nonneg (by linarith : 0 ≤ K-1) (sub_nonneg.mpr hE)]
  let e := 1-(a+1/2)/2
  refine ⟨M*M,e,mul_pos (by linarith) (by linarith),by dsimp [e];linarith,by dsimp [e];linarith,?_⟩
  intro z hlo hhi
  let T := z.im
  let L := 1+|T|
  have hL : 1≤L := by dsimp [L];linarith [abs_nonneg T]
  let g := fun w : ℂ => riemannZeta₀ w * localFactor T w
  have gd : Differentiable ℂ g := by unfold g localFactor;fun_prop
  have eq (w : ℂ) : ‖g w‖ = ‖riemannZeta₀ w‖ * Real.exp (w.re^2) / Real.exp ((w.im-T)^2) := by
    dsimp only [g];rw [norm_mul,factor_norm];ring
  have ebd {w : ℂ} (hlo : (-1/2:ℝ) ≤ w.re) (hhi : w.re ≤ 3/2) : Real.exp (w.re^2) ≤ Real.exp 4 := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (by linarith : 0≤2-w.re) (by linarith : 0≤2+w.re)]
  have left (w : ℂ) (hw : w.re = -1/2) : ‖g w‖ ≤ M*L := by
    rw [eq]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have b := (hl w hw).trans (mul_le_mul_of_nonneg_left (gaussian_majorants w.im T).1 (by linarith : 0≤K))
    calc _ ≤ (K*(2*L*Real.exp ((w.im-T)^2)))*Real.exp 4 :=
          mul_le_mul b (ebd (by linarith) (by linarith)) (Real.exp_pos _).le (by dsimp [L];positivity)
      _ = _ := by dsimp [M];ring
  have right (w : ℂ) (hw : w.re = 3/2) : ‖g w‖ ≤ M := by
    rw [eq];apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := mul_le_mul (hr w hw) (ebd (by linarith) hw.le) (Real.exp_pos _).le (by linarith : 0≤K)
    have h' : K*Real.exp 4 ≤ M := by dsimp [M];nlinarith [mul_nonneg (by linarith : 0≤K) (Real.exp_pos 4).le]
    exact (h.trans h').trans (le_mul_of_one_le_right (by linarith) (Real.one_le_exp (sq_nonneg _)))
  have bd : BddAbove ((norm ∘ g) '' verticalClosedStrip (-1/2) (3/2)) := by
    refine ⟨20*(4*L^2)*Real.exp 4,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    change ‖g w‖ ≤ _
    rw [eq];apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have h := (regular_bound hw.1 hw.2).trans
      (mul_le_mul_of_nonneg_left (gaussian_majorants w.im T).2 (by norm_num : (0:ℝ)≤20))
    calc _ ≤ (20*(4*L^2*Real.exp ((w.im-T)^2)))*Real.exp 4 :=
          mul_le_mul h (ebd hw.1 hw.2) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  let θ := (z.re-(-1/2))/((3/2:ℝ)-(-1/2))
  have θp : 0≤θ := by dsimp [θ];norm_num;linarith
  have θl : θ≤1 := by dsimp [θ];norm_num;linarith
  have θe : 1-θ ≤ e := by dsimp [θ,e];norm_num;linarith
  have h := norm_le_interp_of_mem_verticalClosedStrip' (f:=g) (a:=M*L) (b:=M)
    (show (-1/2:ℝ)<3/2 by norm_num) (show z ∈ verticalClosedStrip (-1/2) (3/2) from ⟨by linarith,hhi⟩)
    gd.diffContOnCl bd left right
  change ‖g z‖ ≤ (M*L)^(1-θ)*M^θ at h
  have hg : ‖riemannZeta₀ z‖ ≤ ‖g z‖ := by
    rw [eq];dsimp [T];simp only [sub_self,zero_pow (by decide : 2 ≠ 0),Real.exp_zero,div_one]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sq_nonneg _))
  rw [Real.mul_rpow (by linarith : 0≤M) (by linarith : 0≤L)] at h
  calc _ ≤ _ := hg.trans h
    _ ≤ (M*L^e)*M := mul_le_mul
      (mul_le_mul (Real.rpow_le_self_of_one_le hM (by linarith)) (Real.rpow_le_rpow_of_exponent_le hL θe)
        (Real.rpow_nonneg (by linarith) _) (by linarith))
      (Real.rpow_le_self_of_one_le hM θl) (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ = _ := by change _=M*M*L^e;ring

end InverseZeta
end
end

section
open Set Complex Real Filter MeasureTheory
open scoped Topology
section
namespace InverseZeta
open PerronDeformation

def weight (y : ℝ) (z : ℂ) := Complex.exp ((Real.log y:ℂ)*z) / z
def poleAtTwo (z : ℂ) := (z-2)⁻¹
def regularized (y : ℝ) (z : ℂ) :=
  riemannZeta₀ (z-1)*weight y z + dslope (weight y) 2 z
lemma weight_two {y : ℝ} (hy : 0<y) : weight y 2 = (y:ℂ)^2/2 := by
  rw [weight,show (Real.log y:ℂ)*2=(Real.log y:ℂ)+(Real.log y:ℂ) by ring,Complex.exp_add,
    ← Complex.ofReal_exp,Real.exp_log hy];ring

lemma pole_removed {z : ℂ} (hz : z ≠ 2) (y : ℝ) :
    regularized y z = riemannZeta (z-1)*Complex.exp ((Real.log y:ℂ)*z)/z -
      weight y 2*poleAtTwo z := by
  have h : z-1 ≠ 1 := fun e => hz (by linear_combination e)
  rw [regularized,riemannZeta_eq_inv_sub_add h,show z-1-1=z-2 by ring,dslope_of_ne _ hz,slope_def_field]
  unfold weight poleAtTwo
  ring

lemma regularized_diff (y : ℝ) : DifferentiableOn ℂ (regularized y) {z : ℂ | 0<z.re} := by
  let D := {z : ℂ | 0<z.re}
  have op : IsOpen D := isOpen_lt continuous_const continuous_re
  have hw : DifferentiableOn ℂ (weight y) D := by
    intro z hz
    have ne : z ≠ 0 := fun e => by have : 0<z.re := hz; simp_all
    exact ((by fun_prop : DifferentiableAt ℂ (fun z:ℂ => Complex.exp ((Real.log y:ℂ)*z)) z).div differentiableAt_id ne).differentiableWithinAt
  have ds := (Complex.differentiableOn_dslope (op.mem_nhds (by norm_num [D] : (2:ℂ)∈D))).mpr hw
  apply DifferentiableOn.add _ ds
  exact ((differentiable_riemannZeta₀.comp (differentiable_id.sub_const 1)).differentiableOn).mul hw

lemma pole_line (c T : ℝ) : vert poleAtTwo c T = vert (kernel 0) (c-2) T := by
  unfold vert
  apply intervalIntegral.integral_congr;intro t _
  simp only [poleAtTwo,kernel,ofReal_zero,zero_mul,Complex.exp_zero,one_div,ofReal_sub,ofReal_ofNat]
  congr 1;ring

lemma pole_limits {c d : ℝ} (hc : c<2) (hd : 2<d) :
    Tendsto (vert poleAtTwo c) atTop (𝓝 (-(Real.pi:ℂ))) ∧
    Tendsto (vert poleAtTwo d) atTop (𝓝 (Real.pi:ℂ)) := by
  constructor
  · apply (kernel_zero_limit (sub_pos.mpr hc)).neg.congr;intro T
    rw [pole_line,show c-2= -(2-c) by ring,reflect_vert,neg_zero]
  · exact (kernel_zero_limit (sub_pos.mpr hd)).congr (fun T => (pole_line _ _).symm)

lemma vert_reg {c : ℝ} (hc : 0<c) (hn : c ≠ 2) (y T : ℝ) :
    vert (regularized y) c T =
      vert (fun z : ℂ => riemannZeta (z-1)*Complex.exp ((Real.log y:ℂ)*z)/z) c T -
        weight y 2*vert poleAtTwo c T := by
  have zz (t : ℝ) : ((c:ℂ)+t*I) ≠ 0 := fun e => hc.ne' (by simpa using congrArg re e)
  have ne (t : ℝ) : ((c:ℂ)+t*I) ≠ 2 := fun e => hn (by simpa using congrArg re e)
  have pn (t : ℝ) : (c:ℂ)+t*I-2 ≠ 0 := sub_ne_zero.mpr (ne t)
  have zn (t : ℝ) : (c:ℂ)+t*I-1 ≠ 1 := fun e => ne t (by linear_combination e)
  have hzeta : Continuous (fun t : ℝ => riemannZeta ((c:ℂ)+t*I-1)) :=
    continuous_iff_continuousAt.mpr fun t => (differentiableAt_riemannZeta (zn t)).continuousAt.comp (f:=fun u : ℝ => (c:ℂ)+u*I-1) (by fun_prop)
  have hf : Continuous (fun t : ℝ => riemannZeta ((c:ℂ)+t*I-1)*Complex.exp ((Real.log y:ℂ)*((c:ℂ)+t*I))/((c:ℂ)+t*I)) :=
    (hzeta.mul (by fun_prop)).div (by fun_prop) zz
  have hp : Continuous (fun t : ℝ => poleAtTwo ((c:ℂ)+t*I)) := by unfold poleAtTwo;exact (by fun_prop : Continuous (fun t : ℝ => (c:ℂ)+t*I-2)).inv₀ pn
  unfold vert
  simp_rw [pole_removed (ne _) y]
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable ..) ((hp.const_mul _).intervalIntegrable ..),
    intervalIntegral.integral_const_mul]

end InverseZeta
end
end

section
open Set Real Complex MeasureTheory Filter
open scoped Topology
section
namespace InverseZeta
open PerronDeformation

lemma sublinear {e : ℝ} (he : 0≤e) (he' : e<1) :
    Tendsto (fun T : ℝ => (1+T)^e/T) atTop (𝓝 0) := by
  apply squeeze_zero' (g:=fun T : ℝ => (2:ℝ)^e * T^(-(1-e)))
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with T (ht:0<T);positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
    have p : 0<T := by linarith
    have h := Real.rpow_le_rpow (by linarith : 0≤1+T) (by linarith : 1+T ≤ 2*T) he
    rw [Real.mul_rpow (by norm_num) p.le] at h
    rw [show -(1-e)=e-1 by ring,Real.rpow_sub_one p.ne']
    calc _ ≤ _ := div_le_div_of_nonneg_right h p.le
      _ = _ := by ring
  · simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr he')).const_mul ((2:ℝ)^e)

lemma end_estimate {c : ℝ} (hc : 1/2<c) (hc' : c<3/2) (y : ℝ) :
    ∃ G : ℝ → ℝ, Tendsto G atTop (𝓝 0) ∧ ∀ T ≥ 1, ∀ t : ℝ, |t|=T →
    ∀ u ∈ Icc c (5/2:ℝ), ‖regularized y ((u:ℂ)+t*I)‖ ≤ G T := by
  obtain ⟨C,e,hC,he,he',hg⟩ := interior_growth (a:=c-1) (by linarith) (by linarith)
  let D := Real.exp (|Real.log y| * (5/2))
  let G := fun T : ℝ => ((C+1)*D)*((1+T)^e/T) + ‖weight y 2‖/T
  refine ⟨G,?_,?_⟩
  · have h1 := (sublinear he he').const_mul ((C+1)*D)
    have h2 := tendsto_const_nhds.div_atTop (a:=‖weight y 2‖) tendsto_id
    simpa only [G,id_eq,mul_zero,add_zero] using h1.add h2
  · intro T ht t htt u hu
    let z : ℂ := (u:ℂ)+t*I
    have hT : 0<T := by linarith
    have rz : z.re=u := by simp [z]
    have iz : z.im=t := by simp [z]
    have iz' : (z-1).im=t := by simp [iz]
    have H : T≤‖z‖ := by simpa [iz,htt] using Complex.abs_im_le_norm z
    have H' : T≤‖z-2‖ := by simpa [iz,htt] using Complex.abs_im_le_norm (z-2)
    have nz : z≠2 := fun eq => by rw [eq,sub_self,norm_zero] at H';linarith
    have nz' : z-1≠1 := fun eq => nz (by linear_combination eq)
    have inv : ‖poleAtTwo z‖ ≤ 1/T := by
      rw [poleAtTwo,norm_inv,←one_div]; exact one_div_le_one_div_of_le hT H'
    have hi : 1/T ≤ 1 := (div_le_one hT).mpr ht
    have hb := hg (z-1) (by simp [rz]; linarith [hu.1]) (by simp [rz]; linarith [hu.2])
    rw [iz',htt] at hb
    have one : 1 ≤ (1+T)^e := Real.one_le_rpow (by linarith) he
    have hzeta : ‖riemannZeta (z-1)‖ ≤ (C+1)*(1+T)^e := by
      rw [riemannZeta_eq_inv_sub_add nz',show z-1-1=z-2 by ring]
      refine (norm_add_le _ _).trans ?_
      change ‖poleAtTwo z‖+_ ≤ _
      nlinarith
    have exp : ‖Complex.exp ((Real.log y:ℂ)*z)‖ ≤ D := by
      rw [norm_exp];apply Real.exp_le_exp.mpr
      simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,rz]
      exact mul_le_mul (le_abs_self _) hu.2 (by linarith [hu.1]) (abs_nonneg _)
    change ‖regularized y z‖ ≤ _
    rw [pole_removed nz y]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div,norm_mul,norm_mul]
    have r := div_le_div₀ (by positivity : 0≤(C+1)*(1+T)^e * D)
      (mul_le_mul hzeta exp (norm_nonneg _) (by positivity)) hT H
    have l := mul_le_mul_of_nonneg_left inv (norm_nonneg (weight y 2))
    exact (add_le_add r l).trans_eq (by dsimp [G];ring)

lemma bounded_edge (f : ℂ → ℂ) {c d t M : ℝ} (hcd : c ≤ d)
    (h : ∀ u ∈ Icc c d, ‖f ((u:ℂ)+t*I)‖ ≤ M) : ‖edge f c d t‖ ≤ M*(d-c) := by
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a:=c) (b:=d) (C:=M)
    (f:=fun u : ℝ => f ((u:ℂ)+(t:ℂ)*I)) (fun u hu => h u (by
      rw [← uIcc_of_le hcd];exact uIoc_subset_uIcc hu))
  simpa only [edge,abs_of_nonneg (sub_nonneg.mpr hcd)] using b

lemma rectangle_difference (f : ℂ → ℂ) {c d T : ℝ} (hc : 0<c) (hd : c≤d)
    (hf : DifferentiableOn ℂ f {z : ℂ | 0<z.re}) :
    ‖vert f d T-vert f c T‖ ≤ ‖edge f c d T‖ + ‖edge f c d (-T)‖ := by
  let lo : ℂ := ⟨c,-T⟩
  let hi : ℂ := ⟨d,T⟩
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f lo hi
    (hf.mono (fun z hz => by
      have hu : z.re ∈ uIcc c d := hz.1
      rw [uIcc_of_le hd] at hu
      exact hc.trans_le hu.1))
  change edge f c d (-T) - edge f c d T + I*vert f d T - I*vert f c T = 0 at h
  have eq : I*(vert f d T-vert f c T) = edge f c d T - edge f c d (-T) := by linear_combination h
  have b := norm_sub_le (edge f c d T) (edge f c d (-T))
  rwa [← eq,norm_mul,norm_I,one_mul] at b

lemma contour_shift {c : ℝ} (hc : 1/2<c) (hc' : c<3/2) (y : ℝ) :
    Tendsto (fun T => vert (regularized y) (5/2) T - vert (regularized y) c T) atTop (𝓝 0) := by
  obtain ⟨G,hG,hb⟩ := end_estimate hc hc' y
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) (g:=fun T => G T*(5/2-c)+G T*(5/2-c))
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    have width : c ≤ 5/2 := by linarith
    have est (t : ℝ) (ht : |t|=T) := bounded_edge (regularized y) width (hb T hT t ht)
    apply (rectangle_difference (regularized y) (by linarith : 0<c) width (regularized_diff y)).trans
    have hp : 0≤T := by linarith
    exact add_le_add (est T (abs_of_nonneg hp)) (est (-T) (by rw [abs_neg,abs_of_nonneg hp]))
  · simpa using (hG.mul_const (5/2-c)).add (hG.mul_const (5/2-c))

end InverseZeta
end
end

section
open Set Real Complex Filter MeasureTheory
open scoped Topology
section
namespace InverseZeta
open PerronDeformation

lemma shifted_line {c y : ℝ} (hc : 1/2<c) (hc' : c<3/2) (hy : 0<y) :
    Tendsto (fun T => lineIntegral c y T) atTop (𝓝 (remainder y:ℂ)) := by
  let d : ℝ := 5/2
  let A : ℂ := (2*(Real.pi:ℂ))⁻¹
  have hd : 2 < d := by norm_num [d]
  have hd0 : 0 < d := by linarith
  have hc0 : 0 < c := by linarith
  have hcn : c ≠ 2 := by linarith
  have shift := (contour_shift hc hc' y).const_mul A
  have poles := pole_limits (c:=c) (d:=d) (by linarith) hd
  have raw := ((right_line hd hy).sub shift).sub (((poles.2.sub poles.1).const_mul (weight y 2)).const_mul A)
  have npi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have v : (counted y:ℂ)-A*0-A*(weight y 2*((Real.pi:ℂ)- -Real.pi)) = (remainder y:ℂ) := by
    rw [weight_two hy];unfold A remainder;push_cast;field_simp;ring
  rw [v] at raw
  apply raw.congr
  intro T
  change lineIntegral d y T - A*(vert (regularized y) d T - vert (regularized y) c T) -
    A*(weight y 2*(vert poleAtTwo d T-vert poleAtTwo c T)) = lineIntegral c y T
  rw [vert_reg hd0 hd.ne' y T,vert_reg hc0 hcn y T]
  unfold lineIntegral A
  ring

/-- Symmetrically truncated inverse Mellin integral in its height parameter. -/
def inverseMellin (c x T : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t in -T..T,
    let z : ℂ := (c:ℂ) + t*I
    riemannZeta (z-1) * (x:ℂ)^(-z) / z

lemma eq_line {x : ℝ} (hx : 0<x) (c T : ℝ) :
    inverseMellin c x T = lineIntegral c x⁻¹ T := by
  unfold inverseMellin lineIntegral vert
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  simp only [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne' : (x:ℂ)≠0),
    ←Complex.ofReal_log hx.le,Real.log_inv,ofReal_neg]
  congr 3 <;> ring

lemma gap_asymptotic (m : ℕ) {u : ℝ} (hu : 0<u) (hu' : u<1) :
    |remainder (m+u) - (m+u)*(1/2-u)| ≤ 1/8 := by
  rw [on_gap m hu hu',abs_le]
  constructor <;> nlinarith [sq_nonneg (u-1/2),mul_nonneg hu.le (sub_nonneg.mpr hu'.le)]

theorem complete :
    (∀ (c x : ℝ), 1/2 < c → c < 3/2 → 0 < x →
      Tendsto (inverseMellin c x) atTop (𝓝 (remainder x⁻¹:ℂ))) ∧
    (∀ n : ℕ, remainder n = 0) ∧
    (∀ x : ℝ, 1 < x → remainder x⁻¹ = -1/(2*x^2)) ∧
    (∀ (m : ℕ) (u : ℝ), 0 < u → u < 1 →
      remainder (m+u) = (m:ℝ)*(1/2-u)-u^2/2 ∧
      |remainder (m+u) - (m+u)*(1/2-u)| ≤ 1/8) ∧
    (∀ m : ℕ, 0 < m → 0  <  remainder (m+1/4) ∧ remainder (m+3/4) < 0) := by
  refine ⟨?_,at_integer,?_,fun m _ h h' => ⟨on_gap m h h',gap_asymptotic m h h'⟩,signs⟩
  · intro c x h h' hx
    exact (shifted_line h h' (inv_pos.mpr hx)).congr (fun T => (eq_line hx c T).symm)
  · intro x hx
    have h : 0 < x := by linarith
    rw [first_gap (inv_pos.mpr h) (inv_lt_one_of_one_lt₀ hx)]
    field_simp
end InverseZeta
end
end

theorem OMA.solution : type_of% @OMA.S_mo_392240.main := InverseZeta.complete

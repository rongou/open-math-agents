import OMAStatements.S_mo_263825

/-!
An increasing time change integrates the reciprocal speed 1/(1+|s|^p).
Inverting the time change gives the slope. Its travel time stays bounded
even when the terminal slope tends to infinity. The boundary slope varies
continuously through every positive radius. Applying the same time change
to an arbitrary hypothetical solution at sufficiently large forcing proves
nonexistence. Rolle’s theorem and Grönwall’s inequality give uniqueness
at zero forcing.
-/
section
noncomputable section
open MeasureTheory Set Real
open scoped Topology Interval
namespace OMA.S_mo_263825

/-- Cap the speed beyond the largest slope of interest to give a global inverse. -/
def weight (p B s : ℝ) : ℝ := (1+(min |s| B)^p)⁻¹

def clockTime (p B y : ℝ) : ℝ := ∫ s in 0..y, weight p B s

lemma weight_pos {p B : ℝ} (hB : 0≤B) (s : ℝ) : 0 < weight p B s := by
  unfold weight
  exact inv_pos.mpr (by linarith [Real.rpow_nonneg (le_min (abs_nonneg s) hB) p])

lemma weight_cont {p B : ℝ} (hp : 0 < p) (hB : 0≤B) : Continuous (weight p B) := by
  unfold weight
  apply Continuous.inv₀
  · exact continuous_const.add ((continuous_abs.min continuous_const).rpow_const (fun _ ↦ Or.inr hp.le))
  · intro s
    exact ne_of_gt (by linarith [Real.rpow_nonneg (le_min (abs_nonneg s) hB) p])

lemma clock_deriv {p B : ℝ} (hp : 0 < p) (hB : 0≤B) (y : ℝ) :
    HasDerivAt (clockTime p B) (weight p B y) y :=
  intervalIntegral.integral_hasDerivAt_right ((weight_cont hp hB).intervalIntegrable ..)
    (weight_cont hp hB).stronglyMeasurable.stronglyMeasurableAtFilter (weight_cont hp hB).continuousAt

lemma clock_monotone {p B : ℝ} (hp : 0<p) (hB : 0≤B) : StrictMono (clockTime p B) :=
  strictMono_of_deriv_pos fun y ↦ by rw [(clock_deriv hp hB y).deriv]; exact weight_pos hB y

lemma clock_neg (p B y : ℝ) : clockTime p B (-y) = - clockTime p B y := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=y) (weight p B)
  simp only [weight,abs_neg,neg_zero] at h
  unfold clockTime weight
  rw [h, intervalIntegral.integral_symm (-y) 0]

lemma clock_lower {p B y : ℝ} (hp : 0<p) (hB : 0≤B) (hy : 0≤y) :
    y*(1+B^p)⁻¹ ≤ clockTime p B y := by
  have h := intervalIntegral.integral_mono_on (μ:=volume) hy
    (f:=fun _ : ℝ ↦ (1+B^p)⁻¹) (g:=weight p B)
    (continuous_const.intervalIntegrable ..) ((weight_cont hp hB).intervalIntegrable ..) (fun s _ ↦ ?_)
  · simpa [clockTime] using h
  · unfold weight
    apply inv_anti₀ (by have := Real.rpow_nonneg (le_min (abs_nonneg s) hB) p; positivity)
    gcongr
    exact min_le_right _ _

lemma clock_surj {p B : ℝ} (hp : 0<p) (hB : 0≤B) : Function.Surjective (clockTime p B) := by
  intro y
  let R := (|y|+1)*(1+B^p)
  have hden : 0 < 1+B^p := by have := Real.rpow_nonneg hB p; positivity
  have hR : 0≤R := by dsimp [R];positivity
  have H := clock_lower hp hB hR
  have hcancel : R*(1+B^p)⁻¹=|y|+1 := by dsimp [R];field_simp
  rw [hcancel] at H
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self hR)
    (show ContinuousOn (clockTime p B) _ from
      (continuous_iff_continuousAt.mpr fun z ↦ (clock_deriv hp hB z).continuousAt).continuousOn)
    (show y ∈ Icc (clockTime p B (-R)) (clockTime p B R) by
      rw [clock_neg];exact ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩)
  exact ⟨x,hx⟩

def clockIso {p B : ℝ} (hp : 0<p) (hB : 0≤B) : ℝ ≃o ℝ :=
  (clock_monotone hp hB).orderIsoOfSurjective _ (clock_surj hp hB)

lemma inverse_deriv {p B : ℝ} (hp : 0<p) (hB : 0≤B) (y : ℝ) :
    HasDerivAt (clockIso hp hB).symm (1+(min |(clockIso hp hB).symm y| B)^p) y := by
  have h := (clock_deriv hp hB ((clockIso hp hB).symm y)).of_local_left_inverse
    ((clockIso hp hB).symm.continuous.continuousAt)
    (weight_pos hB _).ne' (Filter.Eventually.of_forall (clockIso hp hB).apply_symm_apply)
  simpa [weight] using h

end OMA.S_mo_263825
end

section
noncomputable section
open MeasureTheory Set Real
open scoped Topology Interval
namespace OMA.S_mo_263825

lemma clock_bounds {p B : ℝ} (hp : 1 < p) (hB : 1 ≤ B) :
    1 / 2 ≤ clockTime p B B ∧ clockTime p B B ≤ 1 + 1/(p-1) := by
  have hp0 : 0 < p := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hc := weight_cont hp0 hB0
  have hcut := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 B)
  have hsmall (x : ℝ) (hx : x ∈ Icc 0 1) : 1/2 ≤ weight p B x ∧ weight p B x ≤ 1 := by
    unfold weight
    rw [abs_of_nonneg hx.1, min_eq_left (hx.2.trans hB)]
    have h0 := Real.rpow_nonneg hx.1 p
    have h1 := Real.rpow_le_one hx.1 hx.2 hp0.le
    constructor
    · apply (le_inv_comm₀ (by norm_num) (by positivity)).2
      norm_num
      linarith
    · exact inv_le_one_of_one_le₀ (by linarith)
  have lower := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 1)
    (f:=fun _ : ℝ ↦ 1/2) (g:=weight p B) (continuous_const.intervalIntegrable ..)
    (hc.intervalIntegrable ..) (fun x hx ↦ (hsmall x hx).1)
  have upper := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ) ≤ 1)
    (f:=weight p B) (g:=fun _ : ℝ ↦ 1) (hc.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) (fun x hx ↦ (hsmall x hx).2)
  simp at lower upper
  constructor
  · simpa only [one_div] using lower.trans ((clock_monotone hp0 hB0).monotone hB)
  · have nozero : (0:ℝ) ∉ [[1,B]] := by simp [uIcc_of_le hB]
    have hi : IntervalIntegrable (fun x : ℝ ↦ x^(-p)) volume 1 B :=
      (continuousOn_id.rpow_const (fun x hx ↦ Or.inl (fun e ↦ nozero (e ▸ hx)))).intervalIntegrable
    have tail := intervalIntegral.integral_mono_on (μ:=volume) hB
      (f:=weight p B) (g:=fun x : ℝ ↦ x^(-p)) (hc.intervalIntegrable ..) hi (by
        intro x hx
        have hx0 : 0 < x := by linarith [hx.1]
        simp only [weight,abs_of_pos hx0,min_eq_left hx.2,Real.rpow_neg hx0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx0 p) (by linarith))
    rw [integral_rpow (Or.inr ⟨by linarith,nozero⟩), Real.one_rpow] at tail
    have hpow := Real.rpow_nonneg hB0 (-p+1)
    have hneg : -p+1 < 0 := by linarith
    have : (B^(-p+1)-1)/(-p+1) ≤ 1/(p-1) := by
      have he : -p+1= -(p-1) := by ring
      rw [he, div_neg, ← neg_div, div_le_div_iff_of_pos_right (show 0 < p-1 by linarith)]
      rw [he] at hpow
      linarith
    unfold clockTime
    linarith
end OMA.S_mo_263825
end

section
noncomputable section
open MeasureTheory Set Real
open scoped Topology Interval
namespace OMA.S_mo_263825

lemma inverse_odd {p B : ℝ} (hp : 0<p) (hB : 0≤B) (y : ℝ) :
    (clockIso hp hB).symm (-y) = -(clockIso hp hB).symm y := by
  apply (clockIso hp hB).injective
  rw [OrderIso.apply_symm_apply]
  change -y = clockTime p B (-((clockIso hp hB).symm y))
  rw [clock_neg]
  exact congrArg Neg.neg ((clockIso hp hB).apply_symm_apply y).symm

lemma forced_family {p B : ℝ} (hp : 1 < p) (hB : 0 < B) :
    let L := clockTime p B B
    let A := L ^ (1/(p-1))
    ∃ u : ℝ → ℝ, u (-1)=0 ∧ u 1=0 ∧
      (∀ x : ℝ, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x) ∧
      (∀ x ∈ Icc (-1:ℝ) 1, -(deriv (deriv u) x) = |deriv u x|^p + A*L) ∧
      (∀ x ∈ Icc (-1:ℝ) 1, |deriv u x| ≤ A*B) ∧ |deriv u 1| = A * B := by
  dsimp only
  let L := clockTime p B B
  let A := L ^ (1/(p-1))
  have hp0 : 0<p := by linarith
  have hL : 0 < L := by
    have h := clock_monotone hp0 hB.le hB
    simpa [clockTime,L] using h
  have hA : 0 < A := Real.rpow_pos_of_pos hL _
  let G := (clockIso hp0 hB.le).symm
  let f := fun x : ℝ ↦ A * G (L*x)
  let u := fun x : ℝ ↦ ∫ y in x..1, f y
  have hc : Continuous f := continuous_const.mul (G.continuous.comp (continuous_const.mul continuous_id))
  have hder (x : ℝ) : HasDerivAt u (-f x) x :=
    intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable ..)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have heq : deriv u = fun x ↦ -f x := funext fun x ↦ (hder x).deriv
  have hf (x : ℝ) : HasDerivAt f (A*((1+(min |G (L*x)| B)^p)*L)) x := by
    simpa only [f, G, Function.comp_def, mul_one,id_eq] using ((inverse_deriv hp0 hB.le (L*x)).comp x ((hasDerivAt_id x).const_mul L)).const_mul A
  have hodd (x : ℝ) : f (-x) = -f x := by simp [f,G,mul_neg,inverse_odd]
  have hz : u (-1) = 0 := by
    have H := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=1) f
    simp only [hodd, neg_neg, intervalIntegral.integral_neg] at H
    dsimp [u]
    linarith
  have hBval : G L = B := (clockIso hp0 hB.le).symm_apply_apply B
  have hAp : A^p = A*L := by
    change (L^(1/(p-1)))^p = L^(1/(p-1)) * L
    rw [← Real.rpow_mul hL.le, ← Real.rpow_add_one hL.ne']
    congr 1
    field_simp [show p-1 ≠ 0 by linarith] <;> ring
  have hcap (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : |G (L*x)| ≤ B := by
      rw [abs_le]
      have he : G (-L) = -B := by rw [show G (-L) = -G L from inverse_odd hp0 hB.le L, hBval]
      constructor
      · rw [←he]; exact G.monotone (by nlinarith [mul_nonneg hL.le (show 0≤x+1 by linarith [hx.1])])
      · rw [←hBval]; exact G.monotone (by nlinarith [mul_nonneg hL.le (show 0≤1-x by linarith [hx.2])])
  refine ⟨u,hz,by simp [u],fun x ↦ ⟨(hder x).differentiableAt,?_⟩,?_,?_,?_⟩
  · rw [heq]; exact (hf x).neg.differentiableAt
  · intro x hx
    rw [heq]
    change -deriv (-f) x = |-f x|^p + A*L
    rw [(hf x).neg.deriv,neg_neg,abs_neg,min_eq_left (hcap x hx)]
    dsimp [f]
    rw [abs_mul,abs_of_pos hA,Real.mul_rpow hA.le (abs_nonneg _),hAp]
    ring
  · intro x hx
    rw [heq]
    change |-(A * G (L*x))| ≤ A*B
    rw [abs_neg,abs_mul,abs_of_pos hA]
    exact mul_le_mul_of_nonneg_left (hcap x hx) hA.le
  · rw [heq]
    change |-f 1| = A*B
    simp [f, hBval,abs_of_pos hA,abs_of_pos hB,abs_mul]
end OMA.S_mo_263825
end

section
noncomputable section
open MeasureTheory Set Real
open scoped Topology Interval
namespace OMA.S_mo_263825

def uncapped (p y : ℝ) : ℝ := ∫ s in 0..y, (1+|s|^p)⁻¹

lemma clock_uncapped {p B : ℝ} (hB : 0 ≤ B) : clockTime p B B = uncapped p B := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hB] at hx
  simp [weight,abs_of_nonneg hx.1,min_eq_left hx.2]

lemma uncapped_deriv {p : ℝ} (hp : 0 < p) (y : ℝ) :
    HasDerivAt (uncapped p) (1+|y|^p)⁻¹ y := by
  have hc : Continuous (fun s : ℝ ↦ (1+|s|^p)⁻¹) := by
    apply Continuous.inv₀
    · exact continuous_const.add (continuous_abs.rpow_const (fun _ ↦ Or.inr hp.le))
    · intro s; have := Real.rpow_nonneg (abs_nonneg s) p; positivity
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable ..)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma every_radius {p : ℝ} (hp : 1<p) :
    ∃ T : ℝ, 0<T ∧ ∀ R : ℝ, 0<R → ∃ (t : ℝ) (u : ℝ → ℝ),
      0<t ∧ t≤T ∧ u (-1)=0 ∧ u 1=0 ∧
      (∀ x : ℝ, DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x) ∧
      (∀ x ∈ Icc (-1:ℝ) 1, -deriv (deriv u) x = |deriv u x|^p+t) ∧
      (∀ x ∈ Icc (-1:ℝ) 1, |deriv u x| ≤ R) ∧ |deriv u 1|=R ∧
      (∀ r<R, ∃ x ∈ Ioo (-1:ℝ) 1, r < |deriv u x|) := by
  let D := uncapped p
  let a : ℝ := 1/(p-1)
  let U : ℝ := 1+1/(p-1)
  have hp0 : 0<p := by linarith
  have ha : 0<a := by dsimp [a]; positivity
  have hU : 0<U := by dsimp [U]; positivity
  have hc : Continuous D := continuous_iff_continuousAt.mpr fun x ↦ (uncapped_deriv hp0 x).continuousAt
  have hm : StrictMono D := strictMono_of_deriv_pos (fun x ↦ by
    rw [show deriv D x = _ from (uncapped_deriv hp0 x).deriv]
    have := Real.rpow_nonneg (abs_nonneg x) p;positivity)
  have hz : D 0=0 := by simp [D,uncapped]
  have hbound (b : ℝ) (hb : 0 ≤ b) : D b ≤ U := by
    rcases le_total 1 b with h | h
    · simpa [D,U,clock_uncapped hb] using (clock_bounds hp h).2
    · exact (hm.monotone h).trans (by simpa [D,U,clock_uncapped (zero_le_one' ℝ)] using
          (clock_bounds hp (le_refl (1:ℝ))).2)
  let S := fun b : ℝ ↦ (D b)^a*b
  have hSc : Continuous S := (hc.rpow_const (fun _ ↦ Or.inr ha.le)).mul continuous_id
  refine ⟨U^a*U,mul_pos (Real.rpow_pos_of_pos hU _) hU,?_⟩
  intro R hR
  let k := (1/2:ℝ)^a
  have hk : 0<k := Real.rpow_pos_of_pos (by norm_num) _
  let C := max 1 (R/k)
  have hC : 1≤C := le_max_left ..
  have hC0 : 0≤C := by linarith
  have hDC : 1/2 ≤ D C := by simpa [D,clock_uncapped hC0] using (clock_bounds hp hC).1
  have hSC : R ≤ S C := calc
    R ≤ k*C := by
      rw [mul_comm]; exact (div_le_iff₀ hk).mp (le_max_right ..)
    _ ≤ S C := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) hDC ha.le) hC0
  obtain ⟨B,hB,hRval⟩ := intermediate_value_Icc hC0 hSc.continuousOn
    (show R ∈ Icc (S 0) (S C) from ⟨by simpa [S] using hR.le,hSC⟩)
  have hBpos : 0<B := lt_of_le_of_ne hB.1 (fun e ↦ by
    rw [← e] at hRval; simp [S] at hRval; linarith)
  have hDB : 0<D B := hz ▸ hm hBpos
  have hDa := Real.rpow_pos_of_pos hDB a
  obtain ⟨u,hl,hr,hd,he,hsize,hend⟩ := forced_family hp hBpos
  rw [clock_uncapped hBpos.le] at he hsize hend
  change (D B)^a*B=R at hRval
  change |deriv u 1| = (D B)^a*B at hend
  have hendR := hend.trans hRval
  refine ⟨(D B)^a*(D B),u,mul_pos hDa hDB,?_,hl,hr,hd,he,?_,hendR,?_⟩
  · exact mul_le_mul (Real.rpow_le_rpow hDB.le (hbound B hBpos.le) ha.le)
      (hbound B hBpos.le) hDB.le (Real.rpow_nonneg hU.le _)
  · intro x hx
    exact (hsize x hx).trans hRval.le
  · intro r hr'
    have hcl : (1:ℝ) ∈ closure (Ioo (-1:ℝ) 1) := by rw [closure_Ioo (by norm_num)];norm_num
    have hcd : Continuous (fun x : ℝ ↦ |deriv u x|) :=
      continuous_abs.comp (continuous_iff_continuousAt.mpr fun x ↦ (hd x).2.continuousAt)
    obtain ⟨x,hx⟩ := mem_closure_iff.mp hcl {x | r < |deriv u x|} (isOpen_lt continuous_const hcd)
      (show r < |deriv u 1| by rwa [hendR])
    exact ⟨x,hx.2,hx.1⟩
end OMA.S_mo_263825
end

section
noncomputable section
open MeasureTheory Set Real
open scoped Topology Interval
namespace OMA.S_mo_263825

lemma uncapped_neg (p y : ℝ) : uncapped p (-y) = -uncapped p y := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=y) (fun s : ℝ ↦ (1+|s|^p)⁻¹)
  simp only [abs_neg,neg_zero] at h
  unfold uncapped
  rw [h,intervalIntegral.integral_symm (-y) 0]

lemma uncapped_bound {p : ℝ} (hp : 1<p) (y : ℝ) : |uncapped p y| ≤ 1+1/(p-1) := by
  have hm : StrictMono (uncapped p) := strictMono_of_deriv_pos (fun x ↦ by
    rw [(uncapped_deriv (by linarith : 0<p) x).deriv]
    have := Real.rpow_nonneg (abs_nonneg x) p; positivity)
  have hpos (x : ℝ) (hx : 0≤x) : |uncapped p x| ≤ 1+1/(p-1) := by
    have hd : 0 ≤ uncapped p x := by simpa [uncapped] using hm.monotone hx
    rw [abs_of_nonneg hd]
    rcases le_total 1 x with h | h
    · simpa [clock_uncapped hx] using (clock_bounds hp h).2
    · exact (hm.monotone h).trans (by simpa [clock_uncapped (zero_le_one' ℝ)] using
        (clock_bounds hp (le_refl (1:ℝ))).2)
  rcases le_or_gt 0 y with hy | hy
  · exact hpos _ hy
  · simpa [uncapped_neg] using hpos (-y) (by linarith)

lemma finite_cutoff {p : ℝ} (hp : 1<p) (T₀ : ℝ) : ∃ T : ℝ, T₀ < T ∧
    ¬∃ u : ℝ → ℝ, ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt (deriv u) (-(|deriv u x|^p+T)) x := by
  let U : ℝ := 1+1/(p-1)
  let b : ℝ := max (2*U+1) (max T₀ 1 + 1)
  let a : ℝ := b^(1/(p-1))
  have hU : 0 < U := by dsimp [U];positivity
  have hbU : 2*U+1 ≤ b := le_max_left ..
  have hb1 : 1 ≤ b := by linarith
  have hb : 0 < b := by linarith
  have ha : 0<a := Real.rpow_pos_of_pos hb _
  have ha1 : 1 ≤ a := Real.one_le_rpow hb1 (by positivity)
  have ht : T₀ < a*b := by
    have h : max T₀ 1+1 ≤ b := le_max_right ..
    have h' := le_max_left T₀ (1:ℝ)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hb.le]
  have hap : a^p = a*b := by
    change (b^(1/(p-1)))^p = b^(1/(p-1)) * b
    rw [← Real.rpow_mul hb.le, ← Real.rpow_add_one hb.ne']
    congr 1
    field_simp [show p-1 ≠ 0 by linarith] <;> ring
  refine ⟨a*b,ht,?_⟩
  rintro ⟨u,hu⟩
  let f := fun x : ℝ ↦ deriv u x / a
  let H := fun x : ℝ ↦ uncapped p (f x)
  have hH (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : HasDerivAt H (-b) x := by
    have hd : HasDerivAt f (-(|deriv u x|^p+a*b)/a) x := (hu x hx).div_const a
    have h := (uncapped_deriv (by linarith : 0<p) (f x)).comp x hd
    have hy : |deriv u x|^p = |f x|^p*(a*b) := by
      have hprod : deriv u x = f x*a := (div_mul_cancel₀ _ ha.ne').symm
      conv_lhs => rw [hprod,abs_mul,abs_of_pos ha,Real.mul_rpow (abs_nonneg _) ha.le,hap]
    have hden : 1+|f x|^p ≠ 0 := by have := Real.rpow_nonneg (abs_nonneg (f x)) p;positivity
    have e : (1+|f x|^p)⁻¹ * (-(|deriv u x|^p+a*b)/a) = -b := by
      rw [hy];field_simp [ha.ne', hden];ring
    rw [e] at h
    exact h
  have hs (x : ℝ) (hx : x ∈ Icc (-(1/2):ℝ) (1/2)) : x ∈ Ioo (-1:ℝ) 1 :=
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hcont : ContinuousOn H (Icc (-(1/2):ℝ) (1/2)) :=
    fun x hx ↦ (hH x (hs x hx)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope H (fun _ : ℝ ↦ -b)
    (by norm_num : (-(1/2):ℝ)<1/2) hcont (fun y hy ↦ hH y (hs y ⟨hy.1.le,hy.2.le⟩))
  norm_num at he
  have hlow : -U ≤ H (1/2) := (abs_le.mp (uncapped_bound hp (f (1/2)))).1
  have hhigh : H (-(1/2)) ≤ U := (abs_le.mp (uncapped_bound hp (f (-(1/2))))).2
  linarith
end OMA.S_mo_263825
end

section
noncomputable section
open MeasureTheory Set Real
open scoped Topology Interval
namespace OMA.S_mo_263825

lemma unforced_zero {p : ℝ} (hp : 1<p) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (-1:ℝ) 1)) (hl : u (-1)=0) (hr : u 1=0)
    (hd : ∀ x ∈ Ioo (-1:ℝ) 1, DifferentiableAt ℝ u x)
    (hdd : ∀ x ∈ Ioo (-1:ℝ) 1, HasDerivAt (deriv u) (-|deriv u x|^p) x) :
    ∀ x ∈ Icc (-1:ℝ) 1, u x = 0 := by
  obtain ⟨c,hc,hcz⟩ := exists_hasDerivAt_eq_zero (by norm_num : (-1:ℝ)<1) hu
    (hl.trans hr.symm) (fun x hx ↦ (hd x hx).hasDerivAt)
  have vanish (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : deriv u x = 0 := by
    let f := fun s : ℝ ↦ deriv u (c+s*(x-c))
    have hpos (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : c+s*(x-c) ∈ Ioo (-1:ℝ) 1 := by
      by_cases hcx : c ≤ x
      · constructor <;> nlinarith [hc.1,hx.2,mul_nonneg hs.1 (sub_nonneg.mpr hcx),
          mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hcx)]
      · constructor <;> nlinarith [hc.2,hx.1,mul_nonneg hs.1 (sub_nonneg.mpr (le_of_not_ge hcx)),
          mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (le_of_not_ge hcx))]
    have hf (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt f ((-|f s|^p)*(x-c)) s := by
      simpa only [f, Function.comp_def, id_eq,one_mul, zero_add] using (hdd _ (hpos s hs)).comp s
        (((hasDerivAt_id s).mul_const (x-c)).const_add c)
    have hfc : ContinuousOn f (Icc (0:ℝ) 1) := fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt
    obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
      (continuous_abs.comp_continuousOn hfc)
    have h0 : f 0 = 0 := by simpa [f] using hcz
    have hgr := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (K:=|x-c| * |f m|^(p-1)) hfc
      (fun s hs ↦ (hf s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) h0 (by
        intro s hs
        have hm' : |f s| ≤ |f m| := hmax ⟨hs.1,hs.2.le⟩
        have hpow := Real.rpow_le_rpow (abs_nonneg (f s)) hm' (show 0 ≤ p-1 by linarith)
        have he : |f s|^p = |f s|^(p-1)*|f s| := by
          simpa only [sub_add_cancel] using Real.rpow_add_one' (abs_nonneg (f s)) (y:=p-1) (by linarith)
        rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),he]
        calc
          _ ≤ (|f m|^(p-1)*|f s|)*|x-c| := by gcongr
          _ = _ := by ring)
    simpa [f] using hgr 1 (show (1:ℝ) ∈ Icc 0 1 by simp)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with e | e
  · simpa [←e] using hl
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope u (deriv u) e
    (hu.mono (Icc_subset_Icc le_rfl hx.2))
    (fun t ht ↦ (hd t ⟨ht.1,ht.2.trans_le hx.2⟩).hasDerivAt)
  rw [vanish y ⟨hy.1,hy.2.trans_le hx.2⟩, hl, sub_zero] at hy'
  exact (div_eq_zero_iff.mp hy'.symm).resolve_right (sub_ne_zero.mpr e.ne')

lemma positive_example :
    ∃ u : ℝ → ℝ, u (-1)=0 ∧ u 1=0 ∧ 0 < (2:ℝ) ∧ 2 < Real.pi^2/4 ∧
      (∀ x ∈ Ioo (-1:ℝ) 1, 0 < u x) ∧
      (∀ x : ℝ, -deriv (deriv u) x - 2*u x = |deriv u x|^(2:ℝ)) := by
  let u := fun x : ℝ ↦ (1-x^2)/2
  have h (x : ℝ) : HasDerivAt u (-x) x := by
    have d := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).div_const 2
    convert d using 1 <;> first | rfl | (simp [u,id_def]; ring)
  have heq : deriv u = fun x ↦ -x := funext fun x ↦ (h x).deriv
  refine ⟨u,by norm_num [u],by norm_num [u],by norm_num,?_,?_,?_⟩
  · nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  · intro x hx;dsimp [u]; nlinarith [mul_pos (show 0 < 1+x by linarith [hx.1]) (show 0 < 1-x by linarith [hx.2])]
  · intro x; rw [heq]
    have hh : deriv (fun y : ℝ ↦ -y) x = -1 := (hasDerivAt_neg x).deriv
    rw [hh];simp only [abs_neg,Real.rpow_two,sq_abs,u];ring
end OMA.S_mo_263825
end

open OMA.S_mo_263825 in
theorem OMA.solution : type_of% @OMA.S_mo_263825.main := by
  refine ⟨?_,positive_example⟩
  intro p hp
  refine ⟨?_,fun _ hu hl hr hd hdd ↦ unforced_zero hp hu hl hr hd hdd⟩
  obtain ⟨T₀,hT₀,family⟩ := every_radius hp
  obtain ⟨T,hT,hnone⟩ := finite_cutoff hp T₀
  refine ⟨T,hT₀.trans hT,hnone,?_⟩
  intro R hR
  obtain ⟨t,u,ht,ht₀,rest⟩ := family R hR
  exact ⟨t,u,ht,ht₀.trans_lt hT,rest⟩

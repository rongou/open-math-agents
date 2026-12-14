import OMAStatements.S_mo_470136

open Real Set MeasureTheory Filter
open scoped ENNReal Topology Matrix
noncomputable section
namespace OMA470
open OMA.S_mo_470136 (chord Event Holds prob)
abbrev len := 2*π
abbrev arc := Ico (0:ℝ) len
abbrev band := volume.restrict arc
instance finiteBand : IsFiniteMeasure band := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
lemma bandMass : band.real univ = len := by
  simp [band,arc,measureReal_def,Real.volume_Ico,pi_pos.le]
lemma periodInt {f : ℝ → ℝ} (h : Function.Periodic f len) (r : ℝ) :
    (∫ x, f (x-r) ∂band) = ∫ x, f x ∂band := by
  change (∫ x in Ico 0 len, f (x-r)) = ∫ x in Ico 0 len, f x
  simp only [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [intervalIntegral.integral_comp_sub_right]
  simpa only [zero_sub,zero_add,sub_eq_neg_add,add_zero] using h.intervalIntegral_add_eq (-r) 0
lemma chordSwap (u v : ℝ) : chord u v = chord v u := by
  rw [chord,chord,show (u-v)/2 = -((v-u)/2) by ring,sin_neg,abs_neg]
lemma chordPeriod (u v : ℝ) : chord (u+len) v = chord u v := by
  simp [chord,show (u+len-v)/2=(u-v)/2+π by dsimp [len]; ring,sin_add_pi]
lemma chordPeriod' (u v : ℝ) : chord u (v+len) = chord u v := by
  rw [chordSwap u, chordPeriod, chordSwap]
lemma chordShift (u v r : ℝ) : chord (u-r) (v-r) = chord u v := by simp [chord]

def SortGood (P : ℝ → ℝ → ℝ → Prop) (x y z : ℝ) :=
  P (min (min x y) z) (max (min x y) (min (max x y) z)) (max (max x y) z)
lemma sortGood_of_le (P : ℝ → ℝ → ℝ → Prop) {x y z : ℝ} (h1 : x ≤ y) (h2 : y ≤ z) :
    SortGood P x y z ↔ P x y z := by
  simp [SortGood,min_eq_left h1,min_eq_left h2,min_eq_left (h1.trans h2),max_eq_right h1,max_eq_right h2]
lemma sortGood12 (P : ℝ → ℝ → ℝ → Prop) (x y z : ℝ) : SortGood P x y z ↔ SortGood P y x z := by
  simp [SortGood,min_comm x y,max_comm x y]
lemma sortGood23 (P : ℝ → ℝ → ℝ → Prop) (x y z : ℝ) : SortGood P x y z ↔ SortGood P x z y := by
  grind [SortGood]
lemma sortGood13 (P : ℝ → ℝ → ℝ → Prop) (x y z : ℝ) : SortGood P x y z ↔ SortGood P z y x :=
  (sortGood12 ..).trans ((sortGood23 ..).trans (sortGood12 ..))
lemma sortGoodCycle (P : ℝ → ℝ → ℝ → Prop) (x y z : ℝ) : SortGood P x y z ↔ SortGood P y z x :=
  (sortGood12 ..).trans (sortGood23 ..)
lemma sortGoodMul (P : ℝ → ℝ → ℝ → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hs : ∀ x y z, P (c*x) (c*y) (c*z) ↔ P x y z) (x y z : ℝ) :
    SortGood P (c*x) (c*y) (c*z) ↔ SortGood P x y z := by
  unfold SortGood
  simp only [← mul_min_of_nonneg _ _ hc,← mul_max_of_nonneg _ _ hc,hs]
lemma sortGoodMax {P : ℝ → ℝ → ℝ → Prop} (hP : ∀ x y z, P x y z ↔ P y x z)
    {x y z : ℝ} (hx : x ≤ z) (hy : y ≤ z) : SortGood P x y z ↔ P x y z := by
  rcases le_total x y with h|h
  · exact sortGood_of_le P h hy
  · exact (sortGood12 ..).trans ((sortGood_of_le P h hx).trans (hP ..))

def event2 (P : ℝ → ℝ → ℝ → Prop) : Set (ℝ × ℝ) := {p | SortGood P (chord 0 p.1) (chord p.1 p.2) (chord 0 p.2)}
def event3 (P : ℝ → ℝ → ℝ → Prop) : Set (ℝ × ℝ × ℝ) := {p | SortGood P (chord p.1 p.2.1) (chord p.2.1 p.2.2) (chord p.1 p.2.2)}
lemma event3Shift (P : ℝ → ℝ → ℝ → Prop) (r x y : ℝ) : (r,x,y) ∈ event3 P ↔ (x-r,y-r) ∈ event2 P := by
  change SortGood P _ _ _ ↔ SortGood P (chord 0 (x-r)) (chord (x-r) (y-r)) (chord 0 (y-r))
  rw [show chord 0 (x-r) = chord r x by simpa using chordShift r x r,
    show chord 0 (y-r) = chord r y by simpa using chordShift r y r,chordShift]
lemma event2Swap (P : ℝ → ℝ → ℝ → Prop) (u v : ℝ) : (u,v) ∈ event2 P ↔ (v,u) ∈ event2 P := by
  change SortGood P _ _ _ ↔ SortGood P _ _ _
  rw [chordSwap u v]
  exact sortGood13 ..
lemma event3Meas (P : ℝ → ℝ → ℝ → Prop) (h : MeasurableSet (event2 P)) : MeasurableSet (event3 P) := by
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => (p.2.1-p.1,p.2.2-p.1)) := by fun_prop
  convert hm h using 1
  ext ⟨r,x,y⟩
  exact event3Shift P r x y
def F (P : ℝ → ℝ → ℝ → Prop) (x y : ℝ) : ℝ := (event2 P).indicator 1 (x,y)
lemma Fperiod1 (P : ℝ → ℝ → ℝ → Prop) (y : ℝ) : Function.Periodic (fun x => F P x y) len := by
  intro x
  have e : (x+len,y) ∈ event2 P ↔ (x,y) ∈ event2 P := by
    change SortGood P (chord 0 (x+len)) (chord (x+len) y) _ ↔ SortGood P _ _ _
    rw [chordPeriod',chordPeriod]
  classical
  simp [F,Set.indicator,e]
lemma Fperiod2 (P : ℝ → ℝ → ℝ → Prop) (x : ℝ) : Function.Periodic (fun y => F P x y) len := by
  intro y
  have e : (x,y+len) ∈ event2 P ↔ (x,y) ∈ event2 P := by
    change SortGood P _ (chord x (y+len)) (chord 0 (y+len)) ↔ SortGood P _ _ _
    rw [chordPeriod',chordPeriod']
  classical
  simp [F,Set.indicator,e]
lemma integralShift (P : ℝ → ℝ → ℝ → Prop) (r : ℝ) :
    (∫ x, ∫ y, F P (x-r) (y-r) ∂band ∂band) = ∫ x, ∫ y, F P x y ∂band ∂band := by
  calc
    _ = ∫ x, ∫ y, F P (x-r) y ∂band ∂band := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => periodInt (Fperiod2 P (x-r)) r
    _ = _ := by
      apply periodInt (f := fun t => ∫ y, F P t y ∂band)
      intro t
      apply integral_congr_ae
      exact ae_of_all _ fun y => Fperiod1 P y t
lemma rotation (P : ℝ → ℝ → ℝ → Prop) (he : MeasurableSet (event2 P)) :
    volume.real ((arc ×ˢ arc ×ˢ arc) ∩ event3 P) = len * volume.real ((arc ×ˢ arc) ∩ event2 P) := by
  have h3 := event3Meas P he
  have hi : Integrable ((event3 P).indicator (1 : (ℝ × ℝ × ℝ) → ℝ)) (band.prod (band.prod band)) :=
    (integrable_const (1:ℝ)).indicator h3
  have h2 : Integrable ((event2 P).indicator (1 : (ℝ × ℝ) → ℝ)) (band.prod band) :=
    (integrable_const (1:ℝ)).indicator he
  have hrestrict : band.prod band = volume.restrict (arc ×ˢ arc) := Measure.prod_restrict ..
  have hrestrict3 : band.prod (band.prod band) = volume.restrict (arc ×ˢ arc ×ˢ arc) := by
    rw [hrestrict]; exact Measure.prod_restrict ..
  rw [inter_comm (arc ×ˢ arc ×ˢ arc),inter_comm (arc ×ˢ arc),← measureReal_restrict_apply h3,
    ← measureReal_restrict_apply he,← hrestrict3,← hrestrict,← integral_indicator_one h3,integral_prod _ hi]
  have hF (r x y : ℝ) : (event3 P).indicator (1 : (ℝ × ℝ × ℝ) → ℝ) (r,x,y) = F P (x-r) (y-r) := by
    classical
    simp [F,Set.indicator,event3Shift]
  have hslice (r : ℝ) : Integrable (fun xy : ℝ × ℝ => (event3 P).indicator (1 : (ℝ × ℝ × ℝ) → ℝ) (r,xy)) (band.prod band) := by
    have hm : Measurable (fun xy : ℝ × ℝ => (r,xy)) := by fun_prop
    exact (integrable_const (1:ℝ)).indicator (hm h3)
  have hinner (r : ℝ) : (∫ xy, (event3 P).indicator (1 : (ℝ × ℝ × ℝ) → ℝ) (r,xy) ∂(band.prod band)) = (band.prod band).real (event2 P) := by
    rw [integral_prod _ (hslice r)]
    simp_rw [hF,integralShift]
    unfold F
    rw [← integral_prod _ h2,integral_indicator_one he]
  simp_rw [hinner]
  rw [integral_const,bandMass,smul_eq_mul]

lemma planeEdge : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 := by
  change ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), _
  have m1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0} := measurableSet_eq_fun measurable_fst measurable_const
  have m2 : MeasurableSet {p : ℝ × ℝ | p.2 = 0} := measurableSet_eq_fun measurable_snd measurable_const
  have m3 : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := measurableSet_eq_fun measurable_fst measurable_snd
  apply (Measure.ae_prod_iff_ae_ae (m1.compl.inter (m2.compl.inter m3.compl))).2
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  filter_upwards [volume.ae_ne 0,volume.ae_ne x] with y hy hxy
  exact ⟨hx,hy,hxy.symm⟩
lemma swapArea (U : Set (ℝ × ℝ)) : volume (Prod.swap ⁻¹' U) = volume U :=
  (Measure.measurePreserving_swap (μ := volume) (ν := volume)).measure_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding U

def angles : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < π}
lemma angleMeas : MeasurableSet angles :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
lemma anglesPos {p : ℝ × ℝ} (hp : p ∈ angles) :
    0 < sin p.1 ∧ 0 < sin p.2 ∧ 0 < sin (p.1+p.2) := by
  obtain ⟨h1,h2,h3⟩ := hp
  exact ⟨sin_pos_of_pos_of_lt_pi h1 (by linarith),sin_pos_of_pos_of_lt_pi h2 (by linarith),sin_pos_of_pos_of_lt_pi (by linarith) h3⟩
def AEvent (P : ℝ → ℝ → ℝ → Prop) := {p ∈ angles | SortGood P (sin p.1) (sin p.2) (sin (p.1+p.2))}
def shear : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![2,0;2,2]
lemma shearApply (p : ℝ × ℝ) : shear p = (2*p.1,2*(p.1+p.2)) := by
  change shear.toContinuousLinearMap p = _
  rw [shear,Matrix.toLin_finTwoProd_toContinuousLinearMap]
  ext <;> simp [smul_eq_mul] <;> ring
lemma shearArea (s : Set (ℝ × ℝ)) : volume (shear '' s) = 4 * volume s := by
  rw [Measure.addHaar_image_linearMap]
  norm_num [shear,LinearMap.det_toLin,Matrix.det_fin_two_of]
lemma shearEvent (P : ℝ → ℝ → ℝ → Prop) (hm : ∀ x y z, P (2*x) (2*y) (2*z) ↔ P x y z) :
    shear '' AEvent P = {p ∈ event2 P | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < len} := by
  have key {p : ℝ × ℝ} (hp : p ∈ angles) : shear p ∈ event2 P ↔ SortGood P (sin p.1) (sin p.2) (sin (p.1+p.2)) := by
    obtain ⟨h1,h2,h3⟩ := anglesPos hp
    rw [shearApply]
    change SortGood P (chord 0 (2*p.1)) (chord (2*p.1) (2*(p.1+p.2))) (chord 0 (2*(p.1+p.2))) ↔ _
    rw [chord,chord,chord,show (0-2*p.1)/2 = -p.1 by ring,show (2*p.1-2*(p.1+p.2))/2 = -p.2 by ring,
      show (0-2*(p.1+p.2))/2 = -(p.1+p.2) by ring]
    simpa only [sin_neg,abs_neg,abs_of_pos h1,abs_of_pos h2,abs_of_pos h3] using sortGoodMul P (by norm_num : (0:ℝ) ≤ 2) hm (sin p.1) (sin p.2) (sin (p.1+p.2))
  ext ⟨x,y⟩
  constructor
  · rintro ⟨p,⟨hp,he⟩,hxy⟩
    rw [← hxy]
    refine ⟨(key hp).2 he,?_⟩
    rw [shearApply]
    exact ⟨by linarith [hp.1],by linarith [hp.2.1],by linarith [hp.2.2]⟩
  · rintro ⟨he,hx,hxy,hy⟩
    let p : ℝ × ℝ := (x/2,(y-x)/2)
    have hp : p ∈ angles := ⟨by dsimp [p]; linarith,by dsimp [p]; linarith,by dsimp [p,len] at *; linarith⟩
    have e : shear p = (x,y) := by rw [shearApply]; apply Prod.ext <;> dsimp [p] <;> ring
    exact ⟨p,⟨hp,(key hp).1 (e ▸ he)⟩,e⟩
lemma squareArea (P : ℝ → ℝ → ℝ → Prop) (he : MeasurableSet (event2 P))
    (hm : ∀ x y z, P (2*x) (2*y) (2*z) ↔ P x y z) :
    volume ((arc ×ˢ arc) ∩ event2 P) = 8 * volume (AEvent P) := by
  let U := shear '' AEvent P
  have hu : U = {p ∈ event2 P | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < len} := shearEvent P hm
  have mU : MeasurableSet U := by
    rw [hu]
    exact he.inter ((measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_lt measurable_snd measurable_const)))
  have hdis : Disjoint U (Prod.swap ⁻¹' U) := by
    rw [Set.disjoint_left,hu]
    exact fun p h1 h2 => lt_asymm h1.2.2.1 h2.2.2.1
  have hset : (show Set (ℝ × ℝ) from (arc ×ˢ arc) ∩ event2 P) =ᵐ[(volume : Measure (ℝ × ℝ))]
      (show Set (ℝ × ℝ) from U ∪ (Prod.swap ⁻¹' U)) := by
    filter_upwards [planeEdge] with p hp
    apply propext
    rw [hu]
    change ((0 ≤ p.1 ∧ p.1 < len) ∧ (0 ≤ p.2 ∧ p.2 < len)) ∧ p ∈ event2 P ↔
      (p ∈ event2 P ∧ 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < len) ∨ (p.swap ∈ event2 P ∧ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < len)
    have hh : p.swap ∈ event2 P ↔ p ∈ event2 P := by
      rcases p with ⟨x,y⟩
      exact (event2Swap P x y).symm
    rw [hh]
    grind
  rw [measure_congr hset,measure_union hdis (measurable_swap mU),swapArea,show volume U = 4 * volume (AEvent P) from shearArea _]
  ring

def logs (p : ℝ × ℝ) : ℝ × ℝ :=
  (log (sin p.2) - log (sin p.1), log (sin (p.1+p.2)) - log (sin p.1))
def tri (x y z : ℝ) := x < y+z ∧ y < x+z ∧ z < x+y
def shape : Set (ℝ × ℝ) := {p | tri 1 (exp p.1) (exp p.2)}
lemma expLogs {p : ℝ × ℝ} (hp : p ∈ angles) :
    exp (logs p).1 = sin p.2 / sin p.1 ∧ exp (logs p).2 = sin (p.1+p.2) / sin p.1 := by
  obtain ⟨h1,h2,h3⟩ := anglesPos hp
  simp [logs,exp_sub,exp_log,h1,h2,h3]
lemma sinTriangle {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u+v < π) :
    sin (u+v) < sin u + sin v := by
  have h1 := sin_pos_of_pos_of_lt_pi hu (by linarith)
  have h2 := sin_pos_of_pos_of_lt_pi hv (by linarith)
  have h3 : cos v < 1 := by simpa using strictAntiOn_cos (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩) (show v ∈ Icc 0 π from ⟨hv.le,by linarith⟩) hv
  rw [sin_add]
  nlinarith [mul_pos h1 (sub_pos.mpr h3),mul_nonneg h2.le (sub_nonneg.mpr (cos_le_one u))]
lemma logsMaps {p : ℝ × ℝ} (hp : p ∈ angles) : logs p ∈ shape := by
  obtain ⟨h1,h2,h3⟩ := anglesPos hp
  obtain ⟨e1,e2⟩ := expLogs hp
  let w := π - (p.1+p.2)
  have hw : sin w = sin (p.1+p.2) := sin_pi_sub _
  have h4 : 0 < w := sub_pos.mpr hp.2.2
  have e3 : sin (p.2+w) = sin p.1 := by rw [show p.2+w=π-p.1 by dsimp [w]; ring,sin_pi_sub]
  have e4 : sin (p.1+w) = sin p.2 := by rw [show p.1+w=π-p.2 by dsimp [w]; ring,sin_pi_sub]
  have t1 := sinTriangle hp.2.1 h4 (show p.2+w<π by dsimp [w]; linarith [hp.1])
  have t2 := sinTriangle hp.1 h4 (show p.1+w<π by dsimp [w]; linarith [hp.2.1])
  rw [e3,hw] at t1
  rw [e4,hw] at t2
  have t3 := sinTriangle hp.1 hp.2.1 hp.2.2
  change tri 1 _ _
  rw [e1,e2]
  unfold tri
  constructor
  · rw [← add_div,lt_div_iff₀ h1]; linarith
  constructor
  · field_simp; linarith
  · field_simp; linarith
lemma cosCoords {p : ℝ × ℝ} (hp : p ∈ angles) {s t : ℝ}
    (hs : sin p.2 = s * sin p.1) (ht : sin (p.1+p.2) = t * sin p.1) :
    cos p.2 = t - s*cos p.1 ∧ 2*s*t*cos p.1 = s^2+t^2-1 := by
  have h1 := (anglesPos hp).1
  rw [sin_add,hs] at ht
  have h : cos p.2 = t - s*cos p.1 := by
    apply (mul_left_cancel₀ h1.ne'); linarith only [show sin p.1 * cos p.2 = t*sin p.1 - cos p.1 * (s*sin p.1) by linarith]
  refine ⟨h,?_⟩
  have h2 := sin_sq_add_cos_sq p.2
  rw [hs,h] at h2
  nlinarith [show s^2 * (sin p.1 ^2 + cos p.1 ^2) = s^2 by rw [sin_sq_add_cos_sq,mul_one]]
lemma logsInj : InjOn logs angles := by
  intro p hp q hq eq
  let s := exp (logs p).1
  let t := exp (logs p).2
  have hs : 0 < s := exp_pos _
  have ht : 0 < t := exp_pos _
  obtain ⟨p1,p2⟩ := expLogs hp
  obtain ⟨q1,q2⟩ := expLogs hq
  rw [← eq] at q1 q2
  have A := cosCoords hp (s := s) (t := t) ((eq_div_iff (anglesPos hp).1.ne').mp p1).symm ((eq_div_iff (anglesPos hp).1.ne').mp p2).symm
  have B := cosCoords hq (s := s) (t := t) ((eq_div_iff (anglesPos hq).1.ne').mp q1).symm ((eq_div_iff (anglesPos hq).1.ne').mp q2).symm
  have E := mul_left_cancel₀ (show 2*s*t ≠ 0 by positivity) (A.2.trans B.2.symm)
  have E' := A.1.trans ((by rw [E] : t-s*cos p.1 = t-s*cos q.1).trans B.1.symm)
  apply Prod.ext
  · exact strictAntiOn_cos.injOn ⟨hp.1.le,by linarith [hp.2.1,hp.2.2]⟩ ⟨hq.1.le,by linarith [hq.2.1,hq.2.2]⟩ E
  · exact strictAntiOn_cos.injOn ⟨hp.2.1.le,by linarith [hp.1,hp.2.2]⟩ ⟨hq.2.1.le,by linarith [hq.1,hq.2.2]⟩ E'
lemma logsSurj : SurjOn logs angles shape := by
  rintro ⟨x,y⟩ hxy
  let s := exp x
  let t := exp y
  have hs : 0 < s := exp_pos _
  have ht : 0 < t := exp_pos _
  obtain ⟨h1,h2,h3⟩ : tri 1 s t := hxy
  let C := (s^2+t^2-1)/(2*s*t)
  have den : 0 < 2*s*t := by positivity
  have lo : -1 < C := (lt_div_iff₀ den).2 (by nlinarith [mul_pos (by linarith : 0 < s+t-1) (by linarith : 0 < s+t+1)])
  have hi : C < 1 := (div_lt_iff₀ den).2 (by nlinarith [mul_pos (by linarith : 0 < 1+s-t) (by linarith : 0 < 1+t-s)])
  let D := t-s*C
  have eq : 2*s*t*C = s^2+t^2-1 := by dsimp [C]; field_simp
  have rel : D^2 + s^2*(1-C^2) = 1 := by dsimp [D]; linarith only [show (t-s*C)^2+s^2*(1-C^2)=t^2+s^2-2*s*t*C by ring,eq]
  have hpos : 0 < s^2*(1-C^2) := mul_pos (sq_pos_of_pos hs) (by nlinarith [mul_pos (sub_pos.mpr hi) (by linarith : 0 < 1+C)])
  have dlo : -1 < D := by nlinarith [sq_nonneg (D+1)]
  have dhi : D < 1 := by nlinarith [sq_nonneg (D-1)]
  let α := arccos C
  let β := arccos D
  have hα : 0 < α := arccos_pos.mpr hi
  have hβ : 0 < β := arccos_pos.mpr dhi
  have hα' : α < π := arccos_lt_pi.mpr lo
  have hβ' : β < π := arccos_lt_pi.mpr dlo
  have co : cos α = C := cos_arccos lo.le hi.le
  have co' : cos β = D := cos_arccos dlo.le dhi.le
  have sa := sin_pos_of_pos_of_lt_pi hα hα'
  have sb := sin_pos_of_pos_of_lt_pi hβ hβ'
  have sβ : sin β = s*sin α := by
    have e1 := sin_sq_add_cos_sq α
    have e2 := sin_sq_add_cos_sq β
    rw [co] at e1; rw [co'] at e2
    nlinarith [show s^2*(sin α ^2+C^2) = s^2 by rw [e1,mul_one],mul_pos hs sa,sq_nonneg (sin β - s*sin α)]
  have ssum : sin (α+β) = t*sin α := by rw [sin_add,co,co',sβ]; dsimp [D]; ring
  have hab : α+β < π := by
    by_contra! h
    have h' := sin_nonpos_of_nonpos_of_neg_pi_le (show -(α+β-π) ≤ 0 by linarith) (show -π ≤ -(α+β-π) by linarith)
    rw [show -(α+β-π)=π-(α+β) by ring,sin_pi_sub,ssum] at h'
    exact (mul_pos ht sa).not_ge h'
  refine ⟨(α,β),⟨hα,hβ,hab⟩,?_⟩
  obtain ⟨a1,a2⟩ := expLogs (p := (α,β)) ⟨hα,hβ,hab⟩
  apply Prod.ext <;> apply Real.exp_injective
  · change _ = s
    rw [a1]; dsimp only; rw [sβ]; field_simp
  · change _ = t
    rw [a2]; dsimp only; rw [ssum]; field_simp
def jac (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![-(cos p.1 / sin p.1), cos p.2 / sin p.2;
       cos (p.1+p.2) / sin (p.1+p.2) - cos p.1 / sin p.1, cos (p.1+p.2) / sin (p.1+p.2)]).toContinuousLinearMap
lemma derivLogs {p : ℝ × ℝ} (hp : p ∈ angles) : HasFDerivAt logs (jac p) p := by
  obtain ⟨h1,h2,h3⟩ := anglesPos hp
  have h (z : ℝ) (hz : sin z ≠ 0) : HasDerivAt (fun t => log (sin t)) (cos z / sin z) z := by
    simpa only [div_eq_inv_mul, mul_comm] using (hasDerivAt_sin z).log hz
  have A := (h _ h1.ne').comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have B := (h _ h2.ne').comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have C := (h _ h3.ne').comp_hasFDerivAt p ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).add hasFDerivAt_snd)
  unfold jac
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (B.sub A).prodMk (C.sub A) using 1
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext <;> simp [smul_eq_mul] <;> ring
lemma detJac {p : ℝ × ℝ} (hp : p ∈ angles) : (jac p).det = 1 := by
  obtain ⟨h1,h2,h3⟩ := anglesPos hp
  unfold jac
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  field_simp [h1.ne',h2.ne',h3.ne']
  rw [sin_add,cos_add]
  nlinarith [sin_sq_add_cos_sq p.1,sin_sq_add_cos_sq p.2,
    show sin p.1 * sin p.2 * (sin p.1 ^2 + cos p.1 ^2) = sin p.1 * sin p.2 by rw [sin_sq_add_cos_sq,mul_one]]
lemma logsArea {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ angles) :
    volume (logs '' s) = volume s := by
  have H := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun p hp => (derivLogs (hsub hp)).hasFDerivWithinAt) (logsInj.mono hsub) (fun _ => (1:ℝ≥0∞))
  simp only [setLIntegral_one,mul_one] at H
  rw [H,← setLIntegral_one]
  apply setLIntegral_congr_fun hs
  intro p hp
  simp [detJac (hsub hp)]

def shapeGood (P : ℝ → ℝ → ℝ → Prop) := {p ∈ shape | SortGood P 1 (exp p.1) (exp p.2)}
lemma logsEvent (P : ℝ → ℝ → ℝ → Prop)
    (hsc : ∀ c : ℝ, 0 < c → ∀ x y z, P (c*x) (c*y) (c*z) ↔ P x y z) :
    logs '' AEvent P = shapeGood P := by
  have h {p : ℝ × ℝ} (hp : p ∈ angles) : SortGood P (sin p.1) (sin p.2) (sin (p.1+p.2)) ↔
      SortGood P 1 (exp (logs p).1) (exp (logs p).2) := by
    have hpos := (anglesPos hp).1
    obtain ⟨e1,e2⟩ := expLogs hp
    have h1 : sin p.1 * exp (logs p).1 = sin p.2 := by rw [e1]; field_simp
    have h2 : sin p.1 * exp (logs p).2 = sin (p.1+p.2) := by rw [e2]; field_simp
    simpa only [mul_one,h1,h2] using sortGoodMul P hpos.le (hsc _ hpos) 1 (exp (logs p).1) (exp (logs p).2)
  ext p
  constructor
  · rintro ⟨z,⟨hz,hg⟩,rfl⟩
    exact ⟨logsMaps hz,(h hz).1 hg⟩
  · rintro ⟨hp,hg⟩
    obtain ⟨z,hz,hz'⟩ := logsSurj hp
    exact ⟨z,⟨hz,(h hz).2 (hz' ▸ hg)⟩,hz'⟩

abbrev q (a b : ℝ) : ℂ := (a:ℂ) + (b:ℂ)*Complex.I
def pw (a b x : ℝ) : ℂ := (↑|x| : ℂ) ^ q a b
def Good (a b x y z : ℝ) := ‖pw a b z‖ ≤ ‖pw a b x + pw a b y‖
lemma goodComm (a b x y z : ℝ) : Good a b x y z ↔ Good a b y x z := by simp [Good,add_comm]
lemma pwMul (a b x y : ℝ) : pw a b (x*y) = pw a b x * pw a b y := by
  simp only [pw,abs_mul,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
lemma pwNorm {a : ℝ} (ha : 0 < a) (b x : ℝ) : ‖pw a b x‖ = |x| ^ a := by
  have hre : (q a b).re = a := by simp [q]
  have hne : (q a b).re ≠ 0 := by rw [hre]; exact ha.ne'
  rw [pw,Complex.norm_cpow_eq_rpow_re_of_nonneg (abs_nonneg _) hne,hre]
lemma goodScale {a : ℝ} (ha : 0 < a) (b : ℝ) {c : ℝ} (hc : 0 < c) (x y z : ℝ) :
    Good a b (c*x) (c*y) (c*z) ↔ Good a b x y z := by
  unfold Good
  rw [pwMul,pwMul,pwMul,← mul_add,norm_mul,norm_mul,mul_le_mul_iff_right₀]
  rw [pwNorm ha,abs_of_pos hc]
  exact rpow_pos_of_pos hc _
lemma pwMeas (a b : ℝ) : Measurable (pw a b) := by
  have hm : Measurable (fun x : ℂ => x ^ q a b) := by
    simp only [Complex.cpow_def]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul_const _))
  exact hm.comp (by fun_prop)
lemma sortMeas {D : Type*} [MeasurableSpace D] (a b : ℝ) {x y z : D → ℝ} (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    MeasurableSet {p | SortGood (Good a b) (x p) (y p) (z p)} := by
  have mx := (pwMeas a b).comp ((hx.min hy).min hz)
  have my := (pwMeas a b).comp ((hx.min hy).max ((hx.max hy).min hz))
  have mz := (pwMeas a b).comp ((hx.max hy).max hz)
  exact measurableSet_le mz.norm (mx.add my).norm
lemma eventSort (a b : ℝ) (θ : Fin 3 → ℝ) : Event (q a b) θ ↔ (θ 0,θ 1,θ 2) ∈ event3 (Good a b) := by
  have eqG {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : Holds (q a b) x y z ↔ Good a b x y z := by
    simp [Holds,Good,pw,abs_of_nonneg,hx,hy,hz]
  change Event (q a b) θ ↔ SortGood (Good a b) (chord (θ 0) (θ 1)) (chord (θ 1) (θ 2)) (chord (θ 0) (θ 2))
  simp only [Event]
  generalize hA : chord (θ 0) (θ 1) = A
  generalize hB : chord (θ 0) (θ 2) = B
  generalize hC : chord (θ 1) (θ 2) = C
  have An : 0 ≤ A := by rw [← hA]; unfold chord; positivity
  have Bn : 0 ≤ B := by rw [← hB]; unfold chord; positivity
  have Cn : 0 ≤ C := by rw [← hC]; unfold chord; positivity
  split
  · rename_i h
    exact (eqG An Bn Cn).trans (((sortGood23 ..).trans (sortGoodMax (goodComm a b) h.1 h.2))).symm
  · rename_i h
    split
    · rename_i h'
      exact (eqG An Cn Bn).trans (sortGoodMax (goodComm a b) h' (by grind)).symm
    · rename_i h'
      exact (eqG Bn Cn An).trans ((sortGoodCycle (Good a b) A C B).trans ((sortGood12 ..).trans (sortGoodMax (goodComm a b) (by grind) (by grind)))).symm

def tripleEquiv : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)
lemma tripleMP : MeasurePreserving tripleEquiv volume volume := by
  exact ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
lemma tripleApply (θ : Fin 3 → ℝ) : tripleEquiv θ = (θ 0,θ 1,θ 2) := rfl
lemma probBridge (a b : ℝ) : prob a b =
    volume.real ((arc ×ˢ arc ×ˢ arc) ∩ event3 (Good a b)) / len^3 := by
  have e : {θ : Fin 3 → ℝ | (∀ i, θ i ∈ arc) ∧ Event (q a b) θ} =
      tripleEquiv ⁻¹' ((arc ×ˢ arc ×ˢ arc) ∩ event3 (Good a b)) := by
    ext θ
    simp only [mem_preimage,tripleApply,mem_inter_iff,mem_prod,mem_ofPred_eq,eventSort]
    apply and_congr _ Iff.rfl
    constructor
    · exact fun h => ⟨h 0,h 1,h 2⟩
    · rintro ⟨h0,h1,h2⟩ i
      fin_cases i <;> assumption
  unfold prob
  change (volume {θ : Fin 3 → ℝ | (∀ i, θ i ∈ arc) ∧ Event (q a b) θ}).toReal / len^3 = _
  rw [e,tripleMP.measure_preimage_emb tripleEquiv.measurableEmbedding,measureReal_def]
lemma probArea {a : ℝ} (ha : 0 < a) (b : ℝ) :
    prob a b = 8 * volume.real (shapeGood (Good a b)) / len^2 := by
  let P := Good a b
  have sc (c : ℝ) (hc : 0 < c) := goodScale ha b hc
  have mE : MeasurableSet (event2 P) := by
    apply sortMeas <;> unfold chord <;> fun_prop
  have mA : MeasurableSet (AEvent P) := by
    apply angleMeas.inter
    apply sortMeas <;> fun_prop
  have hA : volume (AEvent P) = volume (shapeGood P) := by
    rw [← logsEvent P sc,logsArea mA (fun _ hp => hp.1)]
  rw [probBridge,rotation P mE,measureReal_def,squareArea P mE (sc 2 (by norm_num)),hA]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  change len * (8 * volume.real (shapeGood P)) / len^3 = 8 * volume.real (shapeGood P) / len^2
  field_simp [two_pi_pos.ne']
lemma shapeArea : 8 * volume shape = ENNReal.ofReal len * ENNReal.ofReal len := by
  let P : ℝ → ℝ → ℝ → Prop := fun _ _ _ => True
  have e : event2 P = univ := by ext; simp [event2,SortGood,P]
  have eA : AEvent P = angles := by ext; simp [AEvent,SortGood,P]
  have eS : shapeGood P = shape := by ext; simp [shapeGood,SortGood,P]
  have h := squareArea P (by rw [e]; exact MeasurableSet.univ) (by simp [P])
  have hL : logs '' angles = shape := by rw [← eA,logsEvent P (by simp [P]),eS]
  rw [e,inter_univ,eA,← logsArea angleMeas (Subset.rfl),hL] at h
  change (volume.prod volume) (arc ×ˢ arc) = _ at h
  rw [Measure.prod_prod,Real.volume_Ico,sub_zero] at h
  exact h.symm
lemma shapeBound : volume shape < ∞ := by
  have h : volume shape ≤ 8 * volume shape := calc
    _ = 1 * volume shape := (one_mul _).symm
    _ ≤ _ := by gcongr; norm_num
  have hh : 8 * volume shape < ∞ := by
    rw [shapeArea]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact h.trans_lt hh

lemma pwExp (a b r : ℝ) : pw a b (exp r) = Complex.exp ((r:ℂ)*q a b) := by
  rw [pw,abs_of_pos (exp_pos r),Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos r).ne'),← Complex.ofReal_log (exp_pos r).le,log_exp]
lemma pwExpNorm (a b r : ℝ) : ‖pw a b (exp r)‖ = exp (a*r) := by
  rw [pwExp,Complex.norm_exp]
  simp [q,Complex.mul_re,mul_comm]
lemma pwOne (a b : ℝ) : pw a b 1 = 1 := by simp [pw]

def triLE (x y z : ℝ) := x ≤ y+z ∧ y ≤ x+z ∧ z ≤ x+y
def weak : Set (ℝ × ℝ) := {p | triLE 1 (exp p.1) (exp p.2)}
lemma expNe (c : ℝ) : ∀ᵐ y ∂(volume : Measure ℝ), exp y ≠ c := by
  change volume {y : ℝ | ¬ exp y ≠ c} = 0
  apply Set.Subsingleton.measure_zero
  intro y hy z hz
  exact exp_injective ((not_ne_iff.mp hy).trans (not_ne_iff.mp hz).symm)
lemma weakArea : volume weak = volume shape := by
  have ae (f : ℝ → ℝ) (hf : Measurable f) : ∀ᵐ p : ℝ × ℝ, exp p.2 ≠ f p.1 := by
    change ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)), _
    exact (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (measurable_exp.comp measurable_snd) (hf.comp measurable_fst)).compl)).2
      (ae_of_all _ fun x => expNe (f x))
  apply measure_congr
  filter_upwards [ae (fun x => 1 - exp x) (by fun_prop), ae (fun x => exp x - 1) (by fun_prop), ae (fun x => 1 + exp x) (by fun_prop)] with p h1 h2 h3
  apply propext
  change triLE 1 (exp p.1) (exp p.2) ↔ tri 1 (exp p.1) (exp p.2)
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨lt_of_le_of_ne a (fun h => h1 (by linarith)), lt_of_le_of_ne b (fun h => h2 (by linarith)), lt_of_le_of_ne c h3⟩
  · exact fun h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩

def scale (a : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := a • LinearMap.id
lemma scaleApply (a : ℝ) (p : ℝ × ℝ) : scale a p = (a*p.1,a*p.2) := rfl
lemma scaleArea (a : ℝ) (s : Set (ℝ × ℝ)) : volume (scale a '' s) = ENNReal.ofReal (a^2) * volume s := by
  rw [Measure.addHaar_image_linearMap]
  simp [scale,LinearMap.det_smul,Module.finrank_prod,abs_of_nonneg (sq_nonneg a)]
lemma weakFromGood {a b : ℝ} (ha : 0 < a) {x y z : ℝ}
    (h : SortGood (Good a b) (exp x) (exp y) (exp z)) : triLE (exp (a*x)) (exp (a*y)) (exp (a*z)) := by
  have aux {u v w : ℝ} (hu : u ≤ w) (hv : v ≤ w)
      (h : SortGood (Good a b) (exp u) (exp v) (exp w)) : triLE (exp (a*u)) (exp (a*v)) (exp (a*w)) := by
    have h' := (sortGoodMax (goodComm a b) (exp_monotone hu) (exp_monotone hv)).1 h
    unfold Good at h'
    have h'' := h'.trans (norm_add_le ..)
    simp only [pwExpNorm] at h''
    exact ⟨by linarith [exp_monotone (mul_le_mul_of_nonneg_left hu ha.le), exp_pos (a*v)],
      by linarith [exp_monotone (mul_le_mul_of_nonneg_left hv ha.le), exp_pos (a*u)],h''⟩
  by_cases hz : x ≤ z ∧ y ≤ z
  · exact aux hz.1 hz.2 h
  · by_cases hy : x ≤ y
    · obtain ⟨h1,h2,h3⟩ := aux hy (by grind : z ≤ y) ((sortGood23 ..).1 h)
      exact ⟨by linarith,by linarith,by linarith⟩
    · obtain ⟨h1,h2,h3⟩ := aux (by grind : y ≤ x) (by grind : z ≤ x) ((sortGoodCycle ..).1 h)
      exact ⟨by linarith,by linarith,by linarith⟩
lemma scaledSub {a b : ℝ} (ha : 0 < a) : scale a '' shapeGood (Good a b) ⊆ weak := by
  rintro _ ⟨p,h,rfl⟩
  have h' : SortGood (Good a b) 1 (exp p.1) (exp p.2) := h.2
  rw [← exp_zero] at h'
  simpa only [scaleApply,weak,mem_ofPred_eq,mul_zero,exp_zero] using weakFromGood ha h'

lemma opposite (a b : ℝ) (hb : 0 < b) (y : ℝ) :
    pw a b (exp ((-π/b)+y)) + pw a b (exp y) =
      (1 - (↑(exp (a*(-π/b))) : ℂ)) * pw a b (exp y) := by
  rw [exp_add,pwMul,pwExp]
  have E : (↑(-π/b) : ℂ) * q a b = ↑(a*(-π/b)) + (-π:ℝ) * Complex.I := by
    calc
      _ = ↑(a*(-π/b)) + (↑((-π/b)*b):ℂ) * Complex.I := by push_cast; ring
      _ = _ := by rw [div_mul_cancel₀ _ hb.ne']
  rw [E,Complex.exp_add,← Complex.ofReal_exp]
  have C : Complex.exp ((-π:ℝ) * Complex.I) = -1 := by
    rw [show ((-π:ℝ) : ℂ) * Complex.I = -(↑π * Complex.I) by push_cast; ring,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  rw [C]
  ring
lemma gapPoint (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : ∃ p : ℝ × ℝ,
    p.1 < p.2 ∧ p.2 < 0 ∧ 1 < exp (a*p.1) + exp (a*p.2) ∧ ‖pw a b (exp p.1) + pw a b (exp p.2)‖ < 1 := by
  let d := -π/b
  have hd : d < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) hb
  let R := exp (a*d)
  have hR0 : 0 < R := exp_pos _
  have hR1 : R < 1 := exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha hd)
  let y := -log (1+R)/(2*a)
  have hl : 0 < log (1+R) := log_pos (by linarith)
  have hy : y < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hl) (by positivity)
  have hE : exp (a*y) * (1+R) = exp (log (1+R)/2) := by
    calc
      _ = exp (a*y) * exp (log (1+R)) := by rw [exp_log (by positivity)]
      _ = _ := by
        rw [← exp_add]
        congr 1
        dsimp [y]
        field_simp [ha.ne'] <;> ring <;> norm_num
  refine ⟨(d+y,y),by dsimp; linarith,hy,?_,?_⟩
  · change 1 < exp (a*(d+y)) + exp (a*y)
    rw [mul_add,exp_add,show exp (a*d) = R from rfl,show R * exp (a*y) + exp (a*y) = exp (a*y) * (1+R) by ring,hE]
    exact one_lt_exp_iff.mpr (by positivity)
  · change ‖pw a b (exp (d+y)) + pw a b (exp y)‖ < 1
    rw [opposite a b hb y,norm_mul,pwExpNorm]
    change ‖(1:ℂ) - ↑R‖ * exp (a*y) < 1
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hR1)]
    calc
      _ ≤ 1 * exp (a*y) := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ < _ := by simpa using exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg ha hy)

def gap (a b : ℝ) : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < 0 ∧ 1 < exp p.1 + exp p.2 ∧
    ‖pw a b (exp (p.1/a)) + pw a b (exp (p.2/a))‖ < 1}
lemma gapOpen (a b : ℝ) : IsOpen (gap a b) := by
  have hc : Continuous (fun p : ℝ × ℝ => ‖pw a b (exp (p.1/a)) + pw a b (exp (p.2/a))‖) := by
    simp only [pwExp]
    fun_prop
  exact (isOpen_lt continuous_fst continuous_snd).inter ((isOpen_lt continuous_snd continuous_const).inter
    ((isOpen_lt continuous_const ((continuous_exp.comp continuous_fst).add (continuous_exp.comp continuous_snd))).inter
      (isOpen_lt hc continuous_const)))
lemma gapIn (a b : ℝ) : gap a b ⊆ weak := by
  rintro p ⟨h1,h2,h3,_⟩
  exact ⟨h3.le,by linarith [exp_lt_one_iff.mpr (h1.trans h2),exp_pos p.2],by linarith [exp_lt_one_iff.mpr h2,exp_pos p.1]⟩
lemma gapNe {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (gap a b).Nonempty := by
  obtain ⟨p,h1,h2,h3,h4⟩ := gapPoint a b ha hb
  refine ⟨scale a p,mul_lt_mul_of_pos_left h1 ha,mul_neg_of_pos_of_neg ha h2,h3,?_⟩
  simpa only [scaleApply,mul_div_cancel_left₀ _ ha.ne'] using h4
lemma gapDisjoint {a b : ℝ} (ha : 0 < a) : Disjoint (scale a '' shapeGood (Good a b)) (gap a b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,h,rfl⟩ ⟨h1,h2,_,h4⟩
  have hp1 : p.1 < p.2 := (mul_lt_mul_iff_right₀ ha).1 h1
  have hp2 : p.2 < 0 := by
    by_contra! hp
    exact (not_lt_of_ge (mul_nonneg ha.le hp)) h2
  have hs : SortGood (Good a b) 1 (exp p.1) (exp p.2) := h.2
  have t := ((sortGoodCycle ..).trans (sortGood_of_le (Good a b) (exp_monotone hp1.le) (exp_le_one_iff.mpr hp2.le))).1 hs
  have hn : 1 ≤ ‖pw a b (exp p.1) + pw a b (exp p.2)‖ := by simpa only [Good,pwOne,norm_one] using t
  exact hn.not_gt (by simpa only [scaleApply,mul_div_cancel_left₀ _ ha.ne'] using h4)
lemma strictArea {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a^2 * volume.real (shapeGood (Good a b)) < volume.real shape := by
  have hf : volume weak < ∞ := weakArea ▸ shapeBound
  have hf1 := ((measure_mono (scaledSub (b := b) ha)).trans_lt hf).ne
  have hf2 := ((measure_mono (gapIn a b)).trans_lt hf).ne
  have h := measureReal_mono (union_subset (scaledSub (b := b) ha) (gapIn a b)) hf.ne
  rw [measureReal_union (gapDisjoint ha) (gapOpen a b).measurableSet hf1 hf2] at h
  simp only [measureReal_def,scaleArea,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg a),weakArea] at h
  have hpos := ENNReal.toReal_pos (ne_of_gt ((gapOpen a b).measure_pos volume (gapNe ha hb))) hf2
  change _ < (volume shape).toReal
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hpos) h
end OMA470

open OMA470

theorem OMA.solution : type_of% @OMA.S_mo_470136.main := by
  intro a b ha hb
  have ha' : 0 < a := by linarith
  rw [probArea ha']
  have H := congrArg ENNReal.toReal shapeArea
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal two_pi_pos.le] at H
  have H' : 8 * volume.real shape = len^2 := by simpa only [measureReal_def,pow_two] using H
  have hh : 8 * (a^2 * volume.real (shapeGood (Good a b))) < len^2 := by
    rw [← H']
    exact mul_lt_mul_of_pos_left (strictArea ha' hb) (by norm_num)
  apply (div_lt_div_iff₀ (sq_pos_of_pos two_pi_pos) (sq_pos_of_pos ha')).2
  calc
    _ = 8 * (a^2 * volume.real (shapeGood (Good a b))) := by ring
    _ < len^2 := hh
    _ = 1 * len^2 := (one_mul _).symm

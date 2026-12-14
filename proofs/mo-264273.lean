import OMAStatements.S_mo_264273
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proof for MathOverflow 264273, with the proposed statement from this batch. -/
noncomputable section
open OMA.S_mo_264273
namespace SharyginWork

theorem chart_identity (a b c : ℝ) :
    (12*(a-b))^2*z a b c - ((-12*(a+b))^3 +
      29*(-12*(a+b))^2*z a b c + 240*(-12*(a+b))*(z a b c)^2 +
      576*(z a b c)^3) = 576*cubic a b c := by unfold z cubic; ring

theorem finite_chart (a b c : ℝ) (hz : z a b c ≠ 0) :
    model.Equation (wx a b c) (wy a b c) ↔ cubic a b c = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [model, zero_mul, add_zero, wx, wy]
  constructor
  · intro h
    field_simp [hz] at h
    linear_combination (h - chart_identity a b c) / 576
  · intro h
    field_simp [hz]
    linear_combination chart_identity a b c + 576*h

theorem exceptional_chart (a b c : ℝ) (h : cubic a b c = 0) (hz : z a b c = 0) :
    b = -a ∧ c = 0 := by
  have hc : c = -2*(a+b) := by unfold z at hz; linarith
  rw [hc] at h
  have ht : (a+b)^3 = 0 := by unfold cubic at h; linarith only [show 3*(a+b)^3 = 0 by linear_combination h]
  have : a+b = 0 := (pow_eq_zero_iff (by decide)).mp ht
  constructor <;> linarith

theorem chart_inverse (x y : ℝ) :
    z (y-x) (-x-y) (24+4*x) = 24 ∧
    wx (y-x) (-x-y) (24+4*x) = x ∧ wy (y-x) (-x-y) (24+4*x) = y := by
  have h : z (y-x) (-x-y) (24+4*x) = 24 := by unfold z; ring
  refine ⟨h, ?_, ?_⟩ <;> simp only [wx, wy, h] <;> ring

theorem chart_inverse_projective (a b c : ℝ) (hz : z a b c ≠ 0) :
    decode (wx a b c) (wy a b c) =
      (24*a/z a b c, 24*b/z a b c, 24*c/z a b c) := by
  simp only [decode, wx, wy, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hz] <;> try unfold z
  all_goals ring

theorem construction_is_addition (P Q : model.Point) :
    constructSum (coordinates P) (coordinates Q) = coordinates (P + Q) := by
  classical
  cases P with
  | zero => cases Q <;> rfl
  | some x y hp =>
    cases Q with
    | zero => rfl
    | some X Y hq =>
      have hn (v w : ℝ) : model.negY v w = -w := by
        simp [WeierstrassCurve.Affine.negY, model]
      by_cases h : x = X ∧ y = -Y
      · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq h.1 (by simpa only [hn] using h.2)]
        simp [constructSum,coordinates,chord,h]
      · have h' : ¬(x = X ∧ y = model.negY X Y) := by simpa only [hn] using h
        rw [WeierstrassCurve.Affine.Point.add_some h']
        simp only [constructSum,coordinates,chord,if_neg h, Option.some.injEq, Prod.mk.injEq]
        have hm : model.slope x X y Y =
            (if x = X then (3*x^2+58*x+240)/(2*y) else (y-Y)/(x-X)) := by
          by_cases hx : x = X
          · have hy : y ≠ model.negY X Y := fun he => h' ⟨hx,he⟩
            rw [if_pos hx,WeierstrassCurve.Affine.slope_of_Y_ne hx hy,hn]
            simp [model]; ring
          · rw [if_neg hx,WeierstrassCurve.Affine.slope_of_X_ne hx]
        simp only [WeierstrassCurve.Affine.addY, hn, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.addX, hm]
        simp only [model, zero_mul, add_zero]
        constructor <;> first | trivial | ring

def quartic (t : ℝ) : ℝ := t*(outer-t)*(t-lo)*(hi-t)

theorem limits : 0 < lo ∧ lo < hi ∧ hi < outer := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have h0 := Real.sqrt_nonneg (17:ℝ)
  have h1 : 4 < Real.sqrt 17 := by nlinarith
  have h2 : Real.sqrt 17 < 5 := by nlinarith
  unfold lo hi outer
  exact ⟨by linarith, by linarith, by linarith⟩

theorem quartic_expand (t : ℝ) :
    4*quartic t = t*(2*(t-2)+1)*(2*(t-2)^2+(t-2)-2) := by
  unfold quartic lo hi outer
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  linear_combination (-(t*(t-3/2))/4)*h

theorem normalized_cubic (t k : ℝ) :
    cubic (1+k) (1-k) (2*(t-2)) =
      2*(t*k^2-(2*(t-2)+1)*(2*(t-2)^2+(t-2)-2)) := by unfold cubic; ring

theorem cubic_quartic (t k : ℝ) (ht : t ≠ 0) :
    cubic (1+k) (1-k) (2*(t-2)) = 0 ↔ (t*k/2)^2 = quartic t := by
  rw [normalized_cubic]
  constructor
  · intro h
    linear_combination t/8*h - (quartic_expand t)/4
  · intro h
    apply (mul_left_cancel₀ (a := t) ht)
    linear_combination 8*h + 2*(quartic_expand t)

structure Configuration where
  t : ℝ
  p : ℝ
  v : ℝ
  hlow : lo ≤ t
  hhigh : t ≤ hi
  above : 0 < p
  firstBar : p^2 = t*(outer-t)
  secondBar : v^2 = (t-lo)*(hi-t)

structure Oval where
  t : ℝ
  q : ℝ
  hlow : lo ≤ t
  hhigh : t ≤ hi
  curve : q^2 = quartic t

def toOval (s : Configuration) : Oval :=
  ⟨s.t,s.p*s.v,s.hlow,s.hhigh,by
    rw [mul_pow,s.firstBar,s.secondBar]; unfold quartic; ring⟩

theorem positiveArea (t : ℝ) (hl : lo ≤ t) (hh : t ≤ hi) : 0 < t*(outer-t) :=
  mul_pos (lt_of_lt_of_le limits.1 hl) (sub_pos.mpr (lt_of_le_of_lt hh limits.2.2))

def toLinkage (o : Oval) : Configuration :=
  let p := Real.sqrt (o.t*(outer-o.t))
  have hp : 0 < p := Real.sqrt_pos.mpr (positiveArea _ o.hlow o.hhigh)
  have hp2 : p^2 = o.t*(outer-o.t) := Real.sq_sqrt (positiveArea _ o.hlow o.hhigh).le
  ⟨o.t,p,o.q/p,o.hlow,o.hhigh,hp,hp2,by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hp.ne'), hp2, o.curve]
    unfold quartic; ring⟩

theorem linkage_roundtrip (s : Configuration) : toLinkage (toOval s) = s := by
  cases s with
  | mk t p v hl hh ha ha2 hb2 =>
    simp [toLinkage,toOval,← ha2,Real.sqrt_sq ha.le,ha.ne']

theorem oval_roundtrip (o : Oval) : toOval (toLinkage o) = o := by
  cases o with
  | mk t q hl hh hc =>
    have hn := (Real.sqrt_pos.mpr (positiveArea t hl hh)).ne'
    simp only [toLinkage,toOval, Oval.mk.injEq, true_and]
    field_simp [hn]

def linkageEquiv : Configuration ≃ Oval where
  toFun := toOval
  invFun := toLinkage
  left_inv := linkage_roundtrip
  right_inv := oval_roundtrip

def offset : ℝ := Real.sqrt hi * Real.sqrt lo

theorem rigidBars (s : Configuration) :
    let d := Real.sqrt s.t
    let ex := d/2
    let ey := s.p/(2*d)
    let fx := (s.t+offset)/(2*d)
    let fy := s.v/(2*d)
    distSq ex ey = barA^2 ∧ distSq (ex-d) ey = barA^2 ∧
    distSq fx fy = barC^2 ∧ distSq (fx-d) fy = barD^2 := by
  dsimp only
  let d := Real.sqrt s.t
  have ht := lt_of_lt_of_le limits.1 s.hlow
  have hd : d^2 = s.t := Real.sq_sqrt ht.le
  have hd0 : d ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have ha := Real.sq_sqrt (lt_trans limits.1 (lt_trans limits.2.1 limits.2.2)).le
  have hl := Real.sq_sqrt limits.1.le
  have hh := Real.sq_sqrt (lt_trans limits.1 limits.2.1).le
  change distSq (d/2) (s.p/(2*d)) = _ ∧ distSq (d/2-d) (s.p/(2*d)) = _ ∧
    distSq ((s.t+offset)/(2*d)) (s.v/(2*d)) = _ ∧
    distSq ((s.t+offset)/(2*d)-d) (s.v/(2*d)) = _
  unfold distSq barA barC barD offset
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hd0] <;>
    ring_nf <;> simp only [show d^4 = s.t^2 by rw [show d^4=(d^2)^2 by ring,hd],
      hd,ha,hl,hh,s.firstBar,s.secondBar] <;> ring

def rightRoot : ℝ := (-21+3*Real.sqrt 17)/2

theorem factorization (x : ℝ) :
    polynomial x = (x-leftRoot)*(x+8)*(x-rightRoot) := by
  unfold polynomial leftRoot rightRoot
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  linear_combination (9/4*(x+8))*h

theorem root_order : leftRoot < -8 ∧ -8 < rightRoot := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have h0 := Real.sqrt_nonneg (17:ℝ)
  have h1 : 4 < Real.sqrt 17 := by nlinarith
  unfold leftRoot rightRoot; constructor <;> linarith

theorem root_diag : leftRoot * lo = -12 ∧ rightRoot * outer = -12 := by
  unfold leftRoot rightRoot lo outer
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  constructor <;> linear_combination (3/8)*h

def middle : Set (ℝ × ℝ) := {w | w ∈ realCurve ∧ leftRoot ≤ w.1 ∧ w.1 ≤ -8}

theorem domains (x : ℝ) : 0 ≤ polynomial x ↔
    (leftRoot ≤ x ∧ x ≤ -8) ∨ rightRoot ≤ x := by
  rw [factorization]
  obtain ⟨hab,hbc⟩ := root_order
  constructor
  · intro h
    by_cases h1 : x < leftRoot
    · have hx := mul_neg_of_pos_of_neg
          (mul_pos_of_neg_of_neg (sub_neg.mpr h1) (by linarith : x+8 < 0))
          (sub_neg.mpr (by linarith : x < rightRoot))
      linarith
    by_cases h2 : x ≤ -8
    · exact Or.inl ⟨le_of_not_gt h1,h2⟩
    right
    by_contra! h3
    have hx := mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr (by linarith : leftRoot < x)) (by linarith : 0 < x+8))
      (sub_neg.mpr h3)
    linarith
  · rintro (⟨hl,hh⟩ | hr)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (by linarith)) (by linarith)
    · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

def topArc (x : ℝ) : ℝ × ℝ := (x,Real.sqrt (polynomial x))

def bottomArc (x : ℝ) : ℝ × ℝ := (x,-Real.sqrt (polynomial x))

theorem middle_arcs :
    middle = topArc '' Set.Icc leftRoot (-8) ∪ bottomArc '' Set.Icc leftRoot (-8) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨hy,hl,hh⟩
    change y^2 = polynomial x at hy
    have h := Real.sq_sqrt ((domains x).2 (Or.inl ⟨hl,hh⟩))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy.trans h.symm) with h|h
    · exact Or.inl ⟨x,⟨hl,hh⟩, by simp [topArc,h]⟩
    · exact Or.inr ⟨x,⟨hl,hh⟩, by simp [bottomArc,h]⟩
  · rintro (⟨x,hx,he⟩ | ⟨x,hx,he⟩) <;> rw [← he]
    · exact ⟨Real.sq_sqrt ((domains x).2 (Or.inl hx)),hx⟩
    · exact ⟨by change (-Real.sqrt (polynomial x))^2 = polynomial x
                rw [neg_sq, Real.sq_sqrt ((domains x).2 (Or.inl hx))],hx⟩

theorem middle_connected : IsPreconnected middle := by
  rw [middle_arcs]
  have c : Continuous polynomial := by unfold polynomial; fun_prop
  have top : Continuous topArc := continuous_id.prodMk (Real.continuous_sqrt.comp c)
  have bot : Continuous bottomArc := continuous_id.prodMk (Real.continuous_sqrt.comp c).neg
  have hv : polynomial leftRoot = 0 := by rw [factorization]; ring
  apply IsPreconnected.union (leftRoot,0) _ _ (isPreconnected_Icc.image _ top.continuousOn)
      (isPreconnected_Icc.image _ bot.continuousOn)
  · exact ⟨_, ⟨le_rfl,root_order.1.le⟩, by simp [topArc,hv]⟩
  · exact ⟨_, ⟨le_rfl,root_order.1.le⟩, by simp [bottomArc,hv]⟩

theorem middle_component :
    connectedComponentIn realCurve (leftRoot,0) = middle := by
  have h0 : (leftRoot,0) ∈ middle := by
    refine ⟨?_,le_rfl,root_order.1.le⟩
    change (0:ℝ)^2 = polynomial leftRoot
    rw [factorization]; ring
  apply Set.Subset.antisymm _ (middle_connected.subset_connectedComponentIn h0 (fun _ h => h.1))
  intro w hw
  have hwc := connectedComponentIn_subset realCurve _ hw
  have hy : w.2^2 = polynomial w.1 := hwc
  rcases (domains _).1 (hy ▸ sq_nonneg w.2) with hr|hr
  · exact ⟨hwc,hr⟩
  let m : ℝ := (-8+rightRoot)/2
  have hma : -8 < m := by dsimp [m]; linarith [root_order.2]
  have hmb : m < rightRoot := by dsimp [m]; linarith [root_order.2]
  have hIV := (isPreconnected_connectedComponentIn (F := realCurve) (x := (leftRoot,0))).intermediate_value
    (mem_connectedComponentIn h0.1) hw continuous_fst.continuousOn
  obtain ⟨p,hp,he⟩ := hIV (show m ∈ Set.Icc leftRoot w.1 from
    ⟨by linarith [root_order.1], by linarith⟩)
  have hy' : p.2^2 = polynomial p.1 := connectedComponentIn_subset realCurve _ hp
  rcases (domains _).1 (hy' ▸ sq_nonneg p.2) with ha|ha
  · exfalso; linarith [ha.2]
  · exfalso; linarith

theorem transform_quartic (t q : ℝ) (ht : t ≠ 0) :
    (24*q/t^2)^2 = polynomial (-12/t) ↔ q^2 = quartic t := by
  unfold polynomial
  have hex := quartic_expand t
  constructor
  · intro h
    field_simp [ht] at h
    linear_combination h/576 - hex/4
  · intro h
    field_simp [ht]
    linear_combination 576*h + 144*hex

def ovalAsMiddle (o : Oval) : middle :=
  have ht : 0 < o.t := lt_of_lt_of_le limits.1 o.hlow
  ⟨(-12/o.t,24*o.q/o.t^2), (transform_quartic _ _ ht.ne').2 o.curve, by
    apply (le_div_iff₀ ht).2
    calc leftRoot * o.t ≤ leftRoot * lo :=
           mul_le_mul_of_nonpos_left o.hlow (by linarith [root_order.1])
         _ = -12 := root_diag.1,
    by apply (div_le_iff₀ ht).2
       have h := o.hhigh; unfold hi at h; linarith⟩

def middleAsOval (w : middle) : Oval :=
  let x := w.val.1
  let y := w.val.2
  let t := -12/x
  have hx : x < 0 := lt_of_le_of_lt w.property.2.2 (by norm_num)
  have ht : 0 < t := div_pos_of_neg_of_neg (by norm_num) hx
  have h1 : -12/t = x := by dsimp [t]; field_simp [hx.ne']
  have h2 : 24*(y*t^2/24)/t^2=y := by field_simp [ht.ne']
  ⟨t,y*t^2/24,by
    apply (le_div_iff_of_neg hx).2
    calc -12 = lo * leftRoot := by rw [mul_comm,root_diag.1]
         _ ≤ lo*x := mul_le_mul_of_nonneg_left w.property.2.1 limits.1.le,
    by apply (div_le_iff_of_neg hx).2
       have hx' : x ≤ -8 := w.property.2.2
       unfold hi; linarith,
    by apply (transform_quartic t _ ht.ne').1; rw [h1,h2]; exact w.property.1⟩

def ovalMiddleEquiv : Oval ≃ middle where
  toFun := ovalAsMiddle
  invFun := middleAsOval
  left_inv := by
    rintro ⟨t,q,hl,hh,hc⟩
    have ht := (lt_of_lt_of_le limits.1 hl).ne'
    simp only [middleAsOval,ovalAsMiddle,Oval.mk.injEq]
    constructor <;> field_simp [ht]
  right_inv := by
    rintro ⟨⟨x,y⟩,hw⟩
    have hxx : x ≤ -8 := hw.2.2
    have hx : x ≠ 0 := by linarith
    apply Subtype.ext
    simp only [middleAsOval,ovalAsMiddle,Prod.mk.injEq]
    constructor <;> field_simp [hx]

def physical (s : Configuration) : Placement :=
  let d := Real.sqrt s.t
  have hd : 0 < d := Real.sqrt_pos.mpr (lt_of_lt_of_le limits.1 s.hlow)
  ⟨d,d/2,s.p/(2*d),(s.t+offset)/(2*d),s.v/(2*d),hd,
    div_pos s.above (by positivity), (rigidBars s).1,(rigidBars s).2.1,
    (rigidBars s).2.2.1,(rigidBars s).2.2.2⟩

theorem elbowEquations (s : Placement) :
    2*s.d*s.ex = s.d^2 ∧ 2*s.d*s.fx = s.d^2+offset ∧
    (2*s.d*s.ey)^2 = s.d^2*(outer-s.d^2) ∧
    (2*s.d*s.fy)^2 = (s.d^2-lo)*(hi-s.d^2) := by
  obtain ⟨h1,h2,h3,h4⟩ := And.intro s.ae (And.intro s.be (And.intro s.af s.bf))
  unfold distSq at h1 h2 h3 h4
  have he : 2*s.d*s.ex=s.d^2 := by linear_combination h1-h2
  have hf : 2*s.d*s.fx=s.d^2+offset := by
    unfold offset; unfold barC at h3; unfold barD at h4; linear_combination h3-h4
  refine ⟨he,hf,?_,?_⟩
  · have hA := Real.sq_sqrt (lt_trans limits.1 (lt_trans limits.2.1 limits.2.2)).le
    unfold barA at h1
    linear_combination 4*s.d^2*h1 - (2*s.d*s.ex+s.d^2)*he + s.d^2*hA
  · have hl := Real.sq_sqrt limits.1.le
    have hh := Real.sq_sqrt (lt_trans limits.1 limits.2.1).le
    unfold barC at h3; unfold offset at hf
    linear_combination 4*s.d^2*h3 -
      (2*s.d*s.fx+s.d^2+Real.sqrt hi*Real.sqrt lo)*hf +
      (s.d^2-(Real.sqrt hi)^2)*hl + (s.d^2-lo)*hh

def measured (s : Placement) : Configuration :=
  have h := elbowEquations s
  have hv : 0 ≤ (s.d^2-lo)*(hi-s.d^2) := h.2.2.2 ▸ sq_nonneg _
  ⟨s.d^2,2*s.d*s.ey,2*s.d*s.fy,by
    by_contra! hbad
    exact (not_lt_of_ge hv) (mul_neg_of_neg_of_pos (by linarith) (by linarith [limits.2.1])),
    by by_contra! hbad
       exact (not_lt_of_ge hv) (mul_neg_of_pos_of_neg (by linarith [limits.2.1]) (by linarith)),
    mul_pos (mul_pos (by norm_num) s.diagPos) s.elbowPos,h.2.2.1,h.2.2.2⟩

def physicalEquiv : Configuration ≃ Placement where
  toFun := physical
  invFun := measured
  left_inv := by
    rintro ⟨t,p,v,hl,hh,ha,hp,hv⟩
    have ht := lt_of_lt_of_le limits.1 hl
    have hd := (Real.sqrt_pos.mpr ht).ne'
    simp only [physical, measured, Configuration.mk.injEq, Real.sq_sqrt ht.le, true_and]
    constructor <;> field_simp [hd]
  right_inv := by
    intro s
    obtain ⟨he,hf,_⟩ := elbowEquations s
    cases s with
    | mk d ex ey fx fy hd hp hae hbe haf hbf =>
      dsimp only at he hf
      simp only [physical,measured,Real.sqrt_sq hd.le,Placement.mk.injEq,true_and]
      refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hd.ne'] <;> nlinarith

def placementsOnOtherComponent : Placement ≃ connectedComponentIn realCurve (leftRoot,0) :=
  physicalEquiv.symm.trans (linkageEquiv.trans (ovalMiddleEquiv.trans
    (Equiv.setCongr middle_component.symm)))

theorem nonsingular_model (x y : ℝ) : model.Equation x y ↔ model.Nonsingular x y := by
  apply model.equation_iff_nonsingular_of_Δ_ne_zero
  norm_num [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem linkage_coordinates (s : Placement) :
    (placementsOnOtherComponent s).val =
      (-12/s.d^2,24*(2*s.d*s.ey)*(2*s.d*s.fy)/(s.d^2)^2) := by
  change (-12/s.d^2, 24*((2*s.d*s.ey)*(2*s.d*s.fy))/(s.d^2)^2) = _
  congr 1; ring

theorem recover_apex (a b : ℝ) (h : 0 ≤ b^2-(apexX a b)^2) :
    distSq (apexX a b) (apexY a b) = b^2 ∧
    distSq (apexX a b-1) (apexY a b) = a^2 := by
  unfold distSq apexY; rw [Real.sq_sqrt h]; unfold apexX; constructor <;> ring

theorem drawing_exists (a b : ℝ) :
    (∃ x y : ℝ, distSq x y=b^2 ∧ distSq (x-1) y=a^2) ↔ 0 ≤ b^2-(apexX a b)^2 := by
  constructor
  · rintro ⟨x,y,h1,h2⟩
    unfold distSq at *
    have hx : x = apexX a b := by unfold apexX; linarith only [show 2*x=b^2-a^2+1 by linear_combination h1-h2]
    rw [← hx]; nlinarith [sq_nonneg y]
  · intro h
    exact ⟨_,_,recover_apex _ _ h⟩


end SharyginWork

open SharyginWork

theorem OMA.solution : type_of% @OMA.S_mo_264273.main := by
  refine ⟨?_,exceptional_chart,chart_inverse,chart_inverse_projective,construction_is_addition,
    ?_,placementsOnOtherComponent,linkage_coordinates⟩
  · intro a b c hz
    exact (nonsingular_model _ _).symm.trans (finite_chart _ _ _ hz)
  · intro a b h
    exact recover_apex _ _ ((drawing_exists _ _).1 h)

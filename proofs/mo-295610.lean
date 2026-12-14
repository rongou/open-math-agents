import OMAStatements.S_mo_295610

noncomputable section
namespace OMA.S_mo_295610

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem small_diameter_bound {p q r D ε : ℝ} (hp : 1/2 ≤ p) (hpq : p+q≤1) (hr : 0≤r)
    (he : 0 ≤ ε) (hd : 0<q → ε≤D) (hscale : r*D^2 ≤ Real.log 2) :
    q ≤ Real.exp (-r*ε^2) := by
  by_cases hq : 0<q
  · have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he (hd hq) 2) hr
    have h : Real.exp (-Real.log 2) ≤ Real.exp (-r*ε^2) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg,Real.exp_log (by norm_num : 0<(2:ℝ))] at h
    linarith
  · exact (le_of_not_gt hq).trans (Real.exp_pos _).le
end

section
open MeasureTheory Set Metric
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem mass_nonneg (μ : Measure E) (K : ConvexBody E) (A : Set E) : 0 ≤ mass μ K A :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem rate_relax {μ : Measure E} {K : ConvexBody E} {P Q r s : ℝ}
    (h : rate μ K P r) (hP : 0≤P) (hPQ : P≤Q) (hs : s≤r) : rate μ K Q s := by
  intro A B ha hb hA hB hhalf ε he hd
  apply (h A B ha hb hA hB hhalf ε he hd).trans
  apply mul_le_mul hPQ _ (Real.exp_pos _).le (hP.trans hPQ)
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg ε)])

variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem mass_scale {c : ℝ} (hc : 0<c) (K : ConvexBody E) (A : Set E) :
    mass μ (c • K) (c • A) = mass μ K A := by
  simp only [mass,ConvexBody.coe_smul,Measure.real,Measure.addHaar_smul_of_nonneg μ hc.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hc.le _)]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')

theorem scale_rate {K : ConvexBody E} {P r c : ℝ} (hc : 0<c) (h : rate μ K P r) :
    rate μ (c • K) P (r / c^2) := by
  intro A B ha hb hA hB hhalf ε he hd
  let A' := (c⁻¹) • A
  let B' := (c⁻¹) • B
  have eqA : c • A' = A := smul_inv_smul₀ hc.ne' _
  have eqB : c • B' = B := smul_inv_smul₀ hc.ne' _
  have sub {D : Set E} (hD : D ⊆ c • (K:Set E)) : c⁻¹ • D ⊆ K := by
    simpa only [inv_smul_smul₀ hc.ne'] using Set.smul_set_mono (a:=c⁻¹) hD
  have sep : ∀ x ∈ A', ∀ y ∈ B', ε/c ≤ dist x y := by
    intro x hx y hy
    have H := hd (c • x) (eqA ▸ Set.smul_mem_smul_set hx) (c • y) (eqB ▸ Set.smul_mem_smul_set hy)
    rw [dist_smul₀,Real.norm_of_nonneg hc.le] at H
    exact (div_le_iff₀' hc).mpr H
  rw [← eqA,mass_scale μ hc] at hhalf
  rw [← eqA,← eqB,mass_scale μ hc,mass_scale μ hc]
  have H := h A' B' (ha.const_smul_of_ne_zero (inv_ne_zero hc.ne'))
    (hb.const_smul_of_ne_zero (inv_ne_zero hc.ne')) (sub hA) (sub hB) hhalf (ε/c) (div_pos he hc) sep
  rwa [show -r*(ε/c)^2 = -(r/c^2)*ε^2 by ring] at H

theorem small_rate {K : ConvexBody E} {D : ℝ}
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hscale : D^2 ≤ Real.log 2)
    (hK : 0 < μ.real (K:Set E)) : rate μ K 1 1 := by
  intro A B ha hb hA hB hhalf ε he hd
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge (hd x hx x hy)) (by simpa using he)
  have hfin := K.isCompact.measure_lt_top (μ:=μ)
  have hsum : mass μ K A + mass μ K B ≤ 1 := by
    rw [mass,mass,← add_div,div_le_one hK,← measureReal_union hdisj hb
      (ne_top_of_le_ne_top hfin.ne (measure_mono hA)) (ne_top_of_le_ne_top hfin.ne (measure_mono hB))]
    exact measureReal_mono (Set.union_subset hA hB) hfin.ne
  have nonempty {S : Set E} (h : 0 < mass μ K S) : S.Nonempty := by
    by_contra! hempty
    simp [hempty,mass] at h
  have hbnd : 0 < mass μ K B → ε≤D := by
    intro hpos
    obtain ⟨x,hx⟩ := nonempty (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hhalf)
    obtain ⟨y,hy⟩ := nonempty hpos
    exact (hd x hx y hy).trans (hD x (hA hx) y (hB hy))
  apply le_trans (mul_le_of_le_one_left (mass_nonneg μ K B) (by linarith [mass_nonneg μ K B] : mass μ K A ≤ 1))
  simpa using small_diameter_bound hhalf hsum (r:=1) zero_le_one he.le hbnd (by simpa using hscale)
end

section
open Set Metric Filter
open scoped Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def blend (K L : ConvexBody E) (u v : ℝ) : ConvexBody E := u • K + v • L

theorem zero_body (K : ConvexBody E) : (0:ℝ) • K = 0 := by
  exact ConvexBody.ext (Set.zero_smul_set K.nonempty)

theorem blend_member (K L : ConvexBody E) (u v : ℝ) (w : E) :
    w ∈ blend K L u v ↔ ∃ x ∈ K, ∃ y ∈ L, u • x + v • y = w := by
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩; exact ⟨x,hx,y,hy,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩; exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩

theorem blend_dist {K L : ConvexBody E} {R S : ℝ} (hR : 0≤R) (hS : 0≤S)
    (hK : ∀ x ∈ K, ‖x‖≤R) (hL : ∀ x ∈ L, ‖x‖≤S) (a b c d : ℝ) :
    dist (blend K L a b) (blend K L c d) ≤ |a-c| * R+|b-d| * S := by
  have dir (a b c d : ℝ) (w : E) (hw : w ∈ blend K L a b) :
      ∃ z ∈ blend K L c d, dist w z ≤ |a-c| * R+|b-d| * S := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (blend_member ..).mp hw
    refine ⟨_,(blend_member ..).mpr ⟨x,hx,y,hy,rfl⟩,?_⟩
    rw [dist_eq_norm,show a • x + b • y - (c • x + d • y) = (a-c) • x + (b-d) • y by simp only [sub_smul]; abel]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs]
    gcongr <;> first | exact hK _ hx | exact hL _ hy
  apply hausdorffDist_le_of_mem_dist (by positivity) (dir a b c d)
  intro x hx
  obtain ⟨y,hy,he⟩ := dir c d a b x hx
  exact ⟨y,hy,by simpa only [abs_sub_comm c a,abs_sub_comm d b] using he⟩

theorem continuous_blend {X : Type*} [TopologicalSpace X] (K L : ConvexBody E)
    {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => blend K L (u t) (v t)) := by
  obtain ⟨R,hR,hK⟩ := K.isBounded.exists_pos_norm_le
  obtain ⟨S,hS,hL⟩ := L.isBounded.exists_pos_norm_le
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun s => blend_dist hR.le hS.le hK hL (u s) (v s) (u t) (v t))
  have h : Continuous (fun s => |u s-u t| * R+|v s-v t| * S) := by fun_prop
  simpa using (h.continuousAt (x:=t)).tendsto

def solid (K : ConvexBody E) := (interior (K:Set E)).Nonempty

theorem solid_scale {K : ConvexBody E} (hK : solid K) {c : ℝ} (hc : 0<c) : solid (c • K) := by
  unfold solid; rw [ConvexBody.coe_smul,interior_smul₀ hc.ne']; exact hK.smul_set

theorem solid_sum {K L : ConvexBody E} (h : solid L) : solid (K+L) := by
  exact (K.nonempty.add h).mono subset_interior_add_right

theorem solid_blend {K L : ConvexBody E} (hK : solid K) (hL : solid L) {s : ℝ}
    (hs : 0≤ s) (ht : s≤1) : solid (blend K L (1-s) s) := by
  rcases hs.eq_or_lt with h|h
  · subst s; simpa [blend,zero_body] using hK
  · exact solid_sum (solid_scale hL h)
end

section

def turn (t : ℝ) := max 0 (min 1 (3*t-1))
def edge (t : ℝ) := max 0 (1-3*t) + max 0 (3*t-2)
def weight (m t : ℝ) := m+(1-m)*edge t
def slope (a b t : ℝ) := (1-t)*a + t*b

theorem turn_bounds (t : ℝ) : 0 ≤ turn t ∧ turn t ≤ 1 := by
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem edge_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ edge t ∧ edge t ≤ 1 := by
  unfold edge; constructor
  · positivity
  · rcases le_total (3*t) 1 with h|h
    · rw [max_eq_right (by linarith : 0 ≤ 1-3*t),max_eq_left (by linarith : 3*t-2 ≤ 0)]; linarith
    · rw [max_eq_left (by linarith : 1-3*t ≤ 0),zero_add]
      exact max_le zero_le_one (by linarith)

theorem weight_bounds {m t : ℝ} (hm : 0 < m) (hm' : m ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < weight m t ∧ weight m t ≤ 1 := by
  have ⟨h0,h1⟩ := edge_bounds ht ht'
  unfold weight
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hm') h0],
    by nlinarith [mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr h1)]⟩

theorem phases (t m : ℝ) : turn t = 0 ∨ turn t = 1 ∨ weight m t = m := by
  by_cases hl : 3*t ≤ 1
  · left; unfold turn; rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  by_cases hr : 2 ≤ 3*t
  · right; left; unfold turn; rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  right; right; unfold weight edge
  rw [max_eq_left (by linarith : 1-3*t ≤ 0),max_eq_left (by linarith : 3*t-2 ≤ 0)]
  ring

theorem slope_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 < slope a b t := by
  unfold slope
  rcases eq_or_lt_of_le ht with h|h
  · subst t; simpa using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') ha.le) (mul_pos h hb)
end

section
open MeasureTheory Set Metric
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

def unitBody (K L : ConvexBody E) (m t : ℝ) :=
  weight m t • blend K L (1-turn t) (turn t)

theorem pos_volume (K : ConvexBody E) (h : solid K) : 0 < μ.real (K:Set E) :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior μ h).ne' K.isCompact.measure_lt_top.ne

theorem unit_solid {K L : ConvexBody E} (hK : solid K) (hL : solid L) {m t : ℝ}
    (hm : 0 < m) (hm' : m ≤ 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) : solid (unitBody K L m t) :=
  solid_scale (solid_blend hK hL (turn_bounds _).1 (turn_bounds _).2)
    (weight_bounds hm hm' h0 h1).1

theorem unit_bound (K L : ConvexBody E) {R S : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hK : ∀ x ∈ K, ‖x‖ ≤ R) (hL : ∀ x ∈ L, ‖x‖ ≤ S)
    {m s : ℝ} (hm : 0 < m) (hsmall : m*(R+S) ≤ 1/4) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∀ x ∈ m • (blend K L (1-s) s : ConvexBody E), ‖x‖ ≤ 1/4 := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := (blend_member ..).mp hw
  rw [norm_smul,Real.norm_of_nonneg hm.le]
  apply le_trans _ hsmall
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg (sub_nonneg.mpr hs')]
  have hA := mul_le_mul_of_nonneg_left (hK _ hx) (sub_nonneg.mpr hs')
  have hB := mul_le_mul_of_nonneg_left (hL _ hy) hs
  nlinarith [mul_nonneg hs hR.le, mul_nonneg (sub_nonneg.mpr hs') hS.le]

theorem unit_rates (K L : ConvexBody E) {P : ℝ} (hP : 1 ≤ P) (sK : solid K) (sL : solid L)
    (rK : rate μ K P 1) (rL : rate μ L P 1) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ t ∈ Icc (0:ℝ) 1, rate μ (unitBody K L m t) P 1 := by
  obtain ⟨R,hR,hK⟩ := K.isBounded.exists_pos_norm_le
  obtain ⟨S,hS,hL⟩ := L.isBounded.exists_pos_norm_le
  let m := min 1 ((1/4)/(R+S))
  have hm : 0 < m := lt_min zero_lt_one (div_pos (by norm_num) (add_pos hR hS))
  have hm' : m ≤ 1 := min_le_left _ _
  have hsmall : m*(R+S) ≤ 1/4 := (le_div_iff₀ (add_pos hR hS)).mp (min_le_right _ _)
  refine ⟨m,hm,hm',?_⟩
  intro t ht
  have hw := weight_bounds hm hm' ht.1 ht.2
  have shrink {J : ConvexBody E} (hJ : rate μ J P 1) : rate μ (weight m t • J) P 1 := by
    apply rate_relax (scale_rate μ hw.1 hJ) (zero_le_one.trans hP) le_rfl
    apply (le_div_iff₀ (sq_pos_of_pos hw.1)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (add_nonneg hw.1.le zero_le_one)]
  rcases phases t m with h|h|h
  · simpa only [unitBody,blend,h,sub_zero,one_smul,zero_body,add_zero] using shrink rK
  · simpa only [unitBody,blend,h,sub_self,zero_body,one_smul,zero_add] using shrink rL
  · have hb := unit_bound K L hR hS hK hL hm hsmall (turn_bounds t).1 (turn_bounds t).2
    have ss := unit_solid sK sL hm hm' ht.1 ht.2
    unfold unitBody at ss ⊢; rw [h] at ss ⊢
    apply rate_relax (P:=1) (r:=1) _ zero_le_one hP le_rfl
    apply small_rate μ (D:=1/2) _ (by nlinarith [Real.log_two_gt_d9]) (pos_volume μ _ ss)
    intro x hx y hy
    exact (dist_le_norm_add_norm x y).trans (by linarith [hb x hx,hb y hy])
end

section
open Set Metric

theorem cube_solid (n : ℕ) : solid (cube n) := by
  let U := ⋂ i : Fin n, (fun x : Space n => x i) ⁻¹' Ioo (0:ℝ) 1
  have ho : IsOpen U := isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i))
  have hs : U ⊆ (cube n : Set (Space n)) := by
    intro x hx i
    have h := mem_iInter.mp hx i
    exact ⟨h.1.le,h.2.le⟩
  have hU : U.Nonempty := ⟨WithLp.toLp 2 (fun _ : Fin n => (1/2:ℝ)), mem_iInter.mpr (fun i => by
    change (1/2:ℝ) ∈ Ioo 0 1; constructor <;> norm_num)⟩
  exact hU.mono (ho.subset_interior_iff.mpr hs)

theorem ball_solid (n : ℕ) : solid (ballBody n) :=
  (show (ball (0 : Space n) 1).Nonempty from ⟨0,mem_ball_self zero_lt_one⟩).mono
    (isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall)
end

section
open MeasureTheory Set Metric
open scoped Pointwise unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def curve (K L : ConvexBody E) (a b m : ℝ) (t : unitInterval) :=
  (Real.sqrt (slope a b t))⁻¹ • unitBody (Real.sqrt a • K) (Real.sqrt b • L) m t

theorem curve_zero (K L : ConvexBody E) {a b : ℝ} (ha : 0<a) (m : ℝ) :
    curve K L a b m 0 = K := by
  have hw : weight m 0 = 1 := by unfold weight edge; norm_num <;> ring
  simp [curve,slope,unitBody,hw,turn,blend,zero_body,inv_smul_smul₀ (Real.sqrt_pos.mpr ha).ne']

theorem curve_one (K L : ConvexBody E) {a b : ℝ} (hb : 0<b) (m : ℝ) :
    curve K L a b m 1 = L := by
  have hw : weight m 1 = 1 := by unfold weight edge; norm_num <;> ring
  have he : turn 1 = 1 := by norm_num [turn]
  simp [curve,slope,unitBody,hw,he,blend,zero_body,inv_smul_smul₀ (Real.sqrt_pos.mpr hb).ne']

theorem curve_cont (K L : ConvexBody E) {a b : ℝ} (ha : 0<a) (hb : 0<b) (m : ℝ) :
    Continuous (curve K L a b m) := by
  let W := fun t : unitInterval => (Real.sqrt (slope a b t))⁻¹ * weight m t
  have hc : Continuous W := by
    apply Continuous.mul
    · apply Continuous.inv₀
      · unfold slope; fun_prop
      · intro t; exact (Real.sqrt_pos.mpr (slope_pos ha hb t.2.1 t.2.2)).ne'
    · unfold weight edge; fun_prop
  have ht : Continuous (fun t : unitInterval => turn (t:ℝ)) := by unfold turn; fun_prop
  have h1 : Continuous (fun _ : unitInterval => (1:ℝ)) := continuous_const
  have h := continuous_blend (Real.sqrt a • K) (Real.sqrt b • L) (hc.mul (h1.sub ht)) (hc.mul ht)
  convert h using 1
  ext1 t
  simp only [curve,unitBody,blend,smul_add,smul_smul,W,Pi.mul_apply,Pi.sub_apply,Pi.ofNat_apply]
  simp [mul_assoc]

theorem interpolate (μ : Measure E) [μ.IsAddHaarMeasure] {K L : ConvexBody E}
    {a b P : ℝ} (ha : 0<a) (hb : 0<b) (hP : 1≤P) (sK : solid K) (sL : solid L)
    (hk : rate μ K P a) (hl : rate μ L P b) :
    ∃ Γ : unitInterval → ConvexBody E, Continuous Γ ∧ Γ 0=K ∧ Γ 1=L ∧
      ∀ t, solid (Γ t) ∧ 0 < μ.real (Γ t:Set E) ∧ rate μ (Γ t) P (slope a b t) := by
  have normal {J : ConvexBody E} {r : ℝ} (hr : 0<r) (h : rate μ J P r) :
      rate μ (Real.sqrt r • J) P 1 := by
    simpa only [Real.sq_sqrt hr.le,div_self hr.ne'] using scale_rate μ (Real.sqrt_pos.mpr hr) h
  have hk' := solid_scale sK (Real.sqrt_pos.mpr ha)
  have hl' := solid_scale sL (Real.sqrt_pos.mpr hb)
  obtain ⟨m,hm,hm',hunit⟩ := unit_rates μ _ _ hP hk' hl' (normal ha hk) (normal hb hl)
  refine ⟨curve K L a b m,curve_cont K L ha hb m,curve_zero K L ha m,curve_one K L hb m,?_⟩
  intro t
  have hpos := slope_pos ha hb t.2.1 t.2.2
  have hs := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hbody := solid_scale (unit_solid hk' hl' hm hm' t.2.1 t.2.2) hs
  refine ⟨hbody,pos_volume μ _ hbody,?_⟩
  simpa only [curve,inv_pow,one_div,inv_inv,Real.sq_sqrt hpos.le] using scale_rate μ hs (hunit t t.2)
end

section
open MeasureTheory Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem outside_meas (K : ConvexBody E) (A : Set E) (ε : ℝ) : MeasurableSet (outside K A ε) :=
  K.isClosed.measurableSet.diff isOpen_thickening.measurableSet

theorem outside_sep (K : ConvexBody E) (A : Set E) (ε : ℝ) :
    ∀ x ∈ A, ∀ y ∈ outside K A ε, ε ≤ dist x y := by
  intro x hx y hy
  by_contra! hh
  exact hy.2 (mem_thickening_iff.mpr ⟨x,hx,by simpa [dist_comm] using hh⟩)

theorem subset_outside (K : ConvexBody E) {A B : Set E} {ε : ℝ} (hB : B ⊆ K)
    (h : ∀ x ∈ A, ∀ y ∈ B, ε ≤ dist x y) : B ⊆ outside K A ε := by
  intro y hy
  refine ⟨hB hy,?_⟩
  rintro hh; obtain ⟨x,hx,he⟩ := mem_thickening_iff.mp hh
  exact (not_lt.mpr (h x hx y hy)) (by simpa [dist_comm] using he)

theorem mass_le {K : ConvexBody E} {A B : Set E} (h : A ⊆ B) (hK : B ⊆ K) :
    mass μ K A ≤ mass μ K B := by
  exact div_le_div_of_nonneg_right (measureReal_mono h
    (ne_top_of_le_ne_top K.isCompact.measure_lt_top.ne (measure_mono hK))) ENNReal.toReal_nonneg

theorem mass_le_one {K : ConvexBody E} {A : Set E} (h : A ⊆ K) :
    mass μ K A ≤ 1 := by
  apply le_trans (mass_le μ h (Set.Subset.rfl (s:=(K:Set E))))
  exact div_self_le_one _

theorem input_cube (K : ConvexBody E) (a : ℝ)
    (H : ∀ A : Set E, MeasurableSet A → A ⊆ K → 1/2 ≤ mass μ K A →
      ∀ ε : ℝ, 0<ε → mass μ K (outside K A ε) ≤ Real.exp (-a*ε^2)) : rate μ K 1 a := by
  intro A B hA hB ha hb hp ε he hd
  rw [one_mul]
  exact (mul_le_of_le_one_left (mass_nonneg μ K B) (mass_le_one μ ha)).trans
    ((mass_le μ (subset_outside K hb hd) diff_subset).trans (H A hA ha hp ε he))

theorem input_ball (K : ConvexBody E) (b : ℝ)
    (H : ∀ A : Set E, MeasurableSet A → A ⊆ K → 0 < mass μ K A →
      ∀ ε : ℝ, 0<ε → mass μ K (outside K A ε) ≤ Real.exp (-b*ε^2) / mass μ K A) : rate μ K 1 b := by
  intro A B hA hB ha hb hp ε he hs
  have hpos : 0 < mass μ K A := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hp
  rw [one_mul,mul_comm]
  apply (le_div_iff₀ hpos).mp
  exact (mass_le μ (subset_outside K hb hs) diff_subset).trans (H A hA ha hpos ε he)

theorem tail_from_rate {K : ConvexBody E} {r : ℝ} (h : rate μ K 1 r) (A : Set E)
    (hA : MeasurableSet A) (ha : A ⊆ K) (hp : 1/2 ≤ mass μ K A) (ε : ℝ) (he : 0<ε) :
    mass μ K (outside K A ε) ≤ Real.exp (-r*ε^2) / mass μ K A := by
  apply (le_div_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hp)).mpr
  simpa only [one_mul,mul_comm (mass μ K A)] using
    h A (outside K A ε) hA (outside_meas K A ε) ha diff_subset hp ε he (outside_sep K A ε)
end

section
open Set MeasureTheory Metric
open scoped Pointwise

theorem interval_sym (r : ℝ) (hr : 0≤r) (U : ℝ ≃ₗᵢ[ℝ] ℝ) :
    U '' (intervalBody r hr:Set ℝ) = (intervalBody r hr : Set ℝ) := by
  have iff_mem (x : ℝ) : x ∈ intervalBody r hr ↔ ‖x‖ ≤ r := abs_le.symm
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (iff_mem _).mpr ((U.norm_map y).symm ▸ (iff_mem y).mp hy)
  · intro hx
    refine ⟨U.symm x,(iff_mem _).mpr ?_,U.apply_symm_apply _⟩
    rw [U.symm.norm_map]; exact (iff_mem _).mp hx

theorem small_interval : rate volume (intervalBody (1/8) (by norm_num)) 1 1 := by
  apply small_rate volume (D:=1/4)
  · intro x hx y hy
    change x ∈ Icc (-(1/8):ℝ) (1/8) at hx
    change y ∈ Icc (-(1/8):ℝ) (1/8) at hy
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · nlinarith [Real.log_two_gt_d9]
  · simp [Measure.real,intervalBody,Real.volume_Icc]

theorem large_interval : ¬ rate volume (intervalBody 8 (by norm_num)) 1 1 := by
  intro hh
  let A := Icc (-8:ℝ) 0
  let B := Icc (4:ℝ) 8
  have hA : mass volume (intervalBody 8 (by norm_num)) A = 1/2 := by
    change (volume (Icc (-8:ℝ) 0)).toReal / (volume (Icc (-8:ℝ) 8)).toReal = _
    norm_num [Real.volume_Icc]
  have hB : mass volume (intervalBody 8 (by norm_num)) B = 1/4 := by
    change (volume (Icc (4:ℝ) 8)).toReal / (volume (Icc (-8:ℝ) 8)).toReal = _
    norm_num [Real.volume_Icc]
  have h := hh A B measurableSet_Icc measurableSet_Icc (Icc_subset_Icc le_rfl (by norm_num))
    (Icc_subset_Icc (by norm_num) le_rfl) hA.ge 4 (by norm_num) (by
      intro x hx y hy
      rw [Real.dist_eq,abs_of_nonpos (by linarith [hx.2,hy.1] : x-y ≤ 0)]
      linarith [hx.2,hy.1])
  rw [hA,hB] at h
  norm_num at h
  rw [Real.exp_neg] at h
  have hE := Real.add_one_le_exp (16:ℝ)
  have h' := (le_div_iff₀ (Real.exp_pos (16:ℝ))).mp (show (1/8:ℝ) ≤ 1/Real.exp 16 by simpa only [one_div] using h)
  linarith
end

section
open Set MeasureTheory
open scoped unitInterval

theorem full :
    (∀ (n : ℕ) (C : ℝ), 0 < (n:ℝ)*C →
      (∀ A : Set (Space n), MeasurableSet A → A ⊆ cube n →
        1/2 ≤ mass volume (cube n) A → ∀ ε : ℝ, 0<ε →
        mass volume (cube n) (outside (cube n) A ε) ≤ Real.exp (-Real.pi*ε^2)) →
      (∀ A : Set (Space n), MeasurableSet A → A ⊆ ballBody n →
        0 < mass volume (ballBody n) A → ∀ ε : ℝ, 0<ε →
        mass volume (ballBody n) (outside (ballBody n) A ε) ≤
          Real.exp (-((n:ℝ)*C)*ε^2) / mass volume (ballBody n) A) →
      ∃ Γ : unitInterval → ConvexBody (Space n),
        Continuous Γ ∧ Γ 0 = cube n ∧ Γ 1 = ballBody n ∧
        (∀ t, (interior (Γ t : Set (Space n))).Nonempty ∧ 0 < volume.real (Γ t : Set (Space n)) ∧
          ∀ A : Set (Space n), MeasurableSet A → A ⊆ Γ t → 1/2 ≤ mass volume (Γ t) A →
            ∀ ε : ℝ, 0<ε → mass volume (Γ t) (outside (Γ t) A ε) ≤
              Real.exp (-((1-(t:ℝ))*Real.pi+(t:ℝ)*((n:ℝ)*C))*ε^2) / mass volume (Γ t) A) ∧
        (Real.pi < (n:ℝ)*C → StrictMono (fun t : unitInterval =>
          (1-(t:ℝ))*Real.pi+(t:ℝ)*((n:ℝ)*C)))) ∧
    ((∀ U : ℝ ≃ₗᵢ[ℝ] ℝ,
      U '' (intervalBody (1/8) (by norm_num) : Set ℝ) = (intervalBody (1/8) (by norm_num) : Set ℝ) ∧
      U '' (intervalBody 8 (by norm_num) : Set ℝ) = (intervalBody 8 (by norm_num) : Set ℝ)) ∧
     rate volume (intervalBody (1/8) (by norm_num)) 1 1 ∧ ¬ rate volume (intervalBody 8 (by norm_num)) 1 1) := by
  constructor
  · intro n C hC hc hb
    obtain ⟨Γ,cont,c0,c1,H⟩ := interpolate volume Real.pi_pos hC le_rfl (cube_solid n) (ball_solid n)
      (input_cube volume _ _ hc) (input_ball volume _ _ hb)
    refine ⟨Γ,cont,c0,c1,?_,?_⟩
    · intro t
      obtain ⟨hi,hpos,hr⟩ := H t
      exact ⟨hi,hpos,tail_from_rate volume hr⟩
    · intro h t s hts
      have hlt : (t:ℝ) < (s:ℝ) := hts
      nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr h)]
  · exact ⟨fun U => ⟨interval_sym _ _ U,interval_sym _ _ U⟩,small_interval,large_interval⟩
end

end OMA.S_mo_295610

theorem OMA.solution : type_of% @OMA.S_mo_295610.main := by
  exact OMA.S_mo_295610.full

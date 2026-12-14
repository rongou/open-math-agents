import OMAStatements.S_mo_390620
import Mathlib

-- Credit: @IbnouT. Assisted by Codex (GPT-6).
-- Convexity propagates from an inner enclosing orbit to an outer enclosing orbit.

noncomputable section
open Set Filter Topology Complex Metric
open OMA.S_mo_390620
namespace OrbitExterior

def q0 (K : Set ℂ) (a : ℂ) : Set ℂ := {w | w = 0 ∨ a + w⁻¹ ∉ K}

private theorem q1 {K : Set ℂ} {a : ℂ} (ha : a ∈ interior K) :
    Bornology.IsBounded (q0 K a) := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  apply (Metric.isBounded_iff_subset_closedBall 0).mpr
  refine ⟨ε⁻¹, ?_⟩
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hw with he | he
  · simpa [he] using inv_nonneg.mpr hε.le
  · by_contra! hn
    apply he
    apply hb
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_inv]
    exact (inv_lt_comm₀ (lt_trans (inv_pos.mpr hε) hn) hε).mpr hn

private theorem q2 {K : Set ℂ} {a : ℂ} (hK : Bornology.IsBounded K) :
    (0 : ℂ) ∈ interior (q0 K a) := by
  obtain ⟨R,hR,hsub⟩ := hK.subset_ball_lt 0 a
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨R⁻¹, inv_pos.mpr hR, ?_⟩
  intro w hw
  by_cases hz : w = 0
  · exact Or.inl hz
  · refine Or.inr fun h => ?_
    have h1 := hsub h
    rw [Metric.mem_ball, dist_eq_norm] at h1
    simp only [add_sub_cancel_left, norm_inv] at h1
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h2 : R < ‖w‖⁻¹ := (lt_inv_comm₀ hR (norm_pos_iff.mpr hz)).mpr hw
    linarith

private theorem q3 {K : Set ℂ} {a w : ℂ}
    (hw : w ∈ closure (q0 K a)) (hne : w ≠ 0) : a+w⁻¹ ∉ interior K := by
  intro h
  have hc : ContinuousAt (fun z : ℂ => a+z⁻¹) w :=
    continuousAt_const.add (continuousAt_id.inv₀ hne)
  have hv : ∀ᶠ z : ℂ in 𝓝 w, a+z⁻¹ ∈ K := hc (mem_interior_iff_mem_nhds.mp h)
  have he : ∀ᶠ z : ℂ in 𝓝 w, z ≠ 0 := isOpen_ne.mem_nhds hne
  have hd : (q0 K a)ᶜ ∈ 𝓝 w := by
    filter_upwards [he,hv] with z h0 hz
    exact fun hh => hh.elim h0 (fun hn => hn hz)
  exact (mem_closure_iff_nhds.mp hw _ hd).elim (fun z hz => hz.1 hz.2)

private theorem q4 {K : Set ℂ} {a w : ℂ}
    (hK : Bornology.IsBounded K) (hw : w ∈ frontier (q0 K a)) :
    w ≠ 0 ∧ a+w⁻¹ ∈ frontier K := by
  have h0 : w ≠ 0 := fun he => hw.2 (he ▸ q2 hK)
  refine ⟨h0, ?_, q3 hw.1 h0⟩
  by_contra h
  have hc : ContinuousAt (fun z : ℂ => a+z⁻¹) w :=
    continuousAt_const.add (continuousAt_id.inv₀ h0)
  have hv : ∀ᶠ z : ℂ in 𝓝 w, a+z⁻¹ ∉ closure K := hc (isClosed_closure.isOpen_compl.mem_nhds h)
  apply hw.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hv] with z hz
  exact Or.inr fun hi => hz (subset_closure hi)

def q5 {k : ℕ} (α : ℝ) (c r : Fin k → ℝ) (z : ℂ) : ℂ :=
  (α : ℂ)*I - ∑ x ∈ poleLocations c r, ((totalResidue c r x : ℝ) : ℂ) / (z-(x:ℂ))^2

def q6 {k : ℕ} (α : ℝ) (c r : Fin k → ℝ) (a w : ℂ) : ℂ :=
  (α : ℂ)*I - ∑ x ∈ poleLocations c r,
    ((totalResidue c r x : ℝ) : ℂ) * (w/(1+(a-(x:ℂ))*w))^2

private theorem q7 {k : ℕ} (α : ℝ) (c r : Fin k → ℝ) (a : ℂ) {w : ℂ}
    (hw : w ≠ 0) : q6 α c r a w = q5 α c r (a+w⁻¹) := by
  unfold q6 q5
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  have h : a + w⁻¹ - (x:ℂ) = (1+(a-(x:ℂ))*w)/w := by field_simp; ring
  simp only [h,div_pow,div_div_eq_mul_div]
  ring

theorem q8 {k : ℕ} (α : ℝ) (c r : Fin k → ℝ) {K : Set ℂ} {a : ℂ}
    (hK : Bornology.IsBounded K) (ha : a ∈ interior K)
    (hp : ∀ x ∈ poleLocations c r, (x : ℂ) ∈ interior K)
    (s : ℝ) (hs : ∀ z ∈ frontier K, 0 ≤ s * (q5 α c r z).im)
    {z : ℂ} (hz : z ∉ K) : 0 ≤ s * (q5 α c r z).im := by
  let U := q0 K a
  let G := q6 α c r a
  have hd : DifferentiableOn ℂ G (closure U) := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    unfold G q6
    apply DifferentiableAt.sub (differentiableAt_const _)
    apply DifferentiableAt.fun_sum
    intro x hx
    have hden : 1+(a-(x:ℂ))*w ≠ 0 := by
      by_cases h0 : w=0
      · simp [h0]
      · have hn := q3 hw h0
        intro he
        have h : a+w⁻¹=(x:ℂ) := by
          apply (mul_right_cancel₀ h0)
          field_simp at *
          linear_combination he
        exact hn (h ▸ hp x hx)
    fun_prop (disch := assumption)
  let E := fun w => Complex.exp ((s:ℂ)*I*G w)
  have hE : DiffContOnCl ℂ E U := by
    apply DifferentiableOn.diffContOnCl
    exact Complex.differentiable_exp.comp_differentiableOn (DifferentiableOn.mul (differentiableOn_const _) hd)
  have iffSign (w : ℂ) : ‖E w‖ ≤ 1 ↔ 0 ≤ s*(G w).im := by
    simp [E, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hb (w : ℂ) (hw : w ∈ frontier U) : ‖E w‖ ≤ 1 := by
    obtain ⟨hne,hh⟩ := q4 hK hw
    apply (iffSign w).mpr
    simpa only [G,q7 α c r a hne] using hs _ hh
  have hza : z-a ≠ 0 := sub_ne_zero.mpr (fun eq => hz (eq ▸ interior_subset ha))
  have hinv : a+((z-a)⁻¹)⁻¹ = z := by simp
  have hw : (z-a)⁻¹ ∈ U := Or.inr (by rwa [hinv])
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le (q1 ha) hE hb (subset_closure hw)
  simpa only [G,q7 α c r a (inv_ne_zero hza),hinv] using (iffSign _).mp he

end OrbitExterior
end

noncomputable section
open Set Complex OMA.S_mo_390620
namespace OrbitExterior

def q9 {k : ℕ} (α : ℝ) (c r : Fin k → ℝ) (z : ℂ) : ℂ :=
  (α:ℂ)*I*z + ∑ x ∈ poleLocations c r, ((totalResidue c r x:ℝ):ℂ)/(z-(x:ℂ))

theorem q10 {k : ℕ} (α : ℝ) (c r : Fin k → ℝ) {z : ℂ}
    (hz : z ∈ regularPoints c r) : HasDerivAt (q9 α c r) (q5 α c r z) z := by
  have he (x : ℝ) (hx : x ∈ poleLocations c r) : z-(x:ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun eq => hz ⟨x,hx,eq.symm⟩
  have h1 : HasDerivAt (fun w : ℂ => (α:ℂ)*I*w) ((α:ℂ)*I) z := by
    simpa using (hasDerivAt_id z).const_mul ((α:ℂ)*I)
  have h2 (x : ℝ) (hx : x ∈ poleLocations c r) :
      HasDerivAt (fun w : ℂ => ((totalResidue c r x:ℝ):ℂ)/(w-(x:ℂ)))
        (-(((totalResidue c r x:ℝ):ℂ)/(z-(x:ℂ))^2)) z := by
    convert (hasDerivAt_const z ((totalResidue c r x:ℝ):ℂ)).div
      ((hasDerivAt_id z).sub_const (x:ℂ)) (he x hx) using 1 <;> first | rfl | (dsimp; ring)
  unfold q9
  simpa only [q5,sub_eq_add_neg,Finset.sum_neg_distrib] using h1.fun_add (HasDerivAt.fun_sum h2)

def q11 (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  (star (deriv γ t) * deriv (deriv γ) t).im

theorem q12 {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (hγ : IsEnclosingOrbit α c r γ) (t : ℝ) :
    HasDerivAt γ (q9 α c r (γ t)) t ∧ q9 α c r (γ t) ≠ 0 := by
  obtain ⟨hz,hd⟩ := hγ.2.1 t
  refine ⟨hd,fun he => ?_⟩
  exact (hγ.2.2.2 ⟨γ t,hz⟩ he).1 ⟨t,rfl⟩

theorem q13 {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (hγ : IsEnclosingOrbit α c r γ) (t : ℝ) :
    q11 γ t = Complex.normSq (q9 α c r (γ t)) * (q5 α c r (γ t)).im := by
  have eq : deriv γ = q9 α c r ∘ γ := funext fun t => (q12 hγ t).1.deriv
  have hz := (hγ.2.1 t).choose
  have hd := (q10 α c r hz).scomp t (q12 hγ t).1
  unfold q11
  rw [eq,hd.deriv]
  simp only [Function.comp_apply,smul_eq_mul,← mul_assoc,Complex.star_def,← Complex.normSq_eq_conj_mul_self]
  simp

end OrbitExterior
end

noncomputable section
open Set Filter Topology Metric OMA.S_mo_390620
namespace OrbitExterior

theorem q14 {γ : ℝ → ℂ} (hc : Continuous γ) {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic γ T) : IsCompact (range γ) := by
  have eq : range γ = γ '' Icc 0 T := by
    ext z
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨j,hj,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
      exact ⟨_,⟨hj.1,by simpa using hj.2.le⟩,hp.sub_zsmul_eq j⟩
    · rintro ⟨t,_,rfl⟩; exact ⟨t,rfl⟩
  rw [eq]
  exact isCompact_Icc.image hc

private theorem q15 {A : Set ℂ} {z : ℂ} (hz : z ∉ A) (hpos : 0 < ‖z‖)
    (hmax : ∀ y ∈ A, ‖y‖ ≤ ‖z‖) :
    ¬ Bornology.IsBounded (connectedComponentIn Aᶜ z) := by
  let ray := (fun t : ℝ => t • z) '' Ici 1
  have hr : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
  have hmem : z ∈ ray := ⟨1,by simp,one_smul _ _⟩
  have hsub : ray ⊆ Aᶜ := by
    rintro _ ⟨t,ht,rfl⟩ h
    change 1 ≤ t at ht
    rcases eq_or_lt_of_le ht with he | he
    · exact hz (by simpa [← he] using h)
    · have hn := hmax _ h
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)] at hn
      nlinarith
  intro h
  obtain ⟨R,hR,hb⟩ := (h.subset (hr.subset_connectedComponentIn hmem hsub)).subset_ball_lt 0 0
  let t := 1+R/‖z‖
  have ht : 1 ≤ t := by dsimp [t]; exact le_add_of_nonneg_right (div_nonneg hR.le hpos.le)
  have hh := hb (show t • z ∈ ray from ⟨t,ht,rfl⟩)
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<t)] at hh
  dsimp [t] at hh
  field_simp at hh
  nlinarith

theorem q16 {γ : ℝ → ℂ} {R : ℝ} (hR : 0 < R) (hb : ∀ y ∈ range γ, ‖y‖ ≤ R)
    {z : ℂ} (hz : z ∈ enclosedRegion γ) : ‖z‖ < R := by
  by_contra! he
  exact q15 hz.1 (hR.trans_le he) (fun y hy => (hb y hy).trans he) hz.2

theorem q17 {γ : ℝ → ℂ} (hc : IsCompact (range γ)) :
    Bornology.IsBounded (enclosedRegion γ) := by
  obtain ⟨R,hR,hb⟩ := hc.isBounded.subset_ball_lt 0 0
  refine isBounded_ball.subset (t := ball (0:ℂ) R) ?_
  intro z hz
  simp only [mem_ball,dist_zero_right] at *
  exact q16 hR (fun y hy => (by simpa only [mem_ball,dist_zero_right] using hb hy : ‖y‖ < R).le) hz

theorem q18 {γ : ℝ → ℂ} (hc : IsClosed (range γ)) : IsOpen (enclosedRegion γ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  apply Filter.mem_of_superset ((hc.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hz.1))
  intro y hy
  exact ⟨connectedComponentIn_subset _ _ hy, by rw [← connectedComponentIn_eq hy]; exact hz.2⟩

theorem q19 {γ : ℝ → ℂ} (hc : IsClosed (range γ)) {z : ℂ} (hz : z ∉ range γ)
    (hu : ¬ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ z)) :
    z ∉ closure (enclosedRegion γ) := by
  rw [mem_closure_iff_nhds]
  push Not
  refine ⟨connectedComponentIn (range γ)ᶜ z,
    hc.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz), ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨hw,he⟩
  exact hu (by rw [connectedComponentIn_eq hw]; exact he.2)

theorem q20 {γ : ℝ → ℂ} (hc : IsClosed (range γ)) :
    frontier (closure (enclosedRegion γ)) ⊆ range γ := by
  intro z hz
  by_contra hn
  by_cases hb : Bornology.IsBounded (connectedComponentIn (range γ)ᶜ z)
  · have hmem : z ∈ enclosedRegion γ := ⟨hn,hb⟩
    exact hz.2 (interior_mono (subset_closure : enclosedRegion γ ⊆ _) (by rwa [(q18 hc).interior_eq]))
  · exact q19 hc hn hb (by simpa using hz.1)

theorem q21 {outer inner : ℝ → ℂ} (hout : IsCompact (range outer))
    (hin : IsCompact (range inner)) (hconn : IsPreconnected (range outer))
    (hpos : ∃ z ∈ range outer, 0 < ‖z‖)
    (hn : range inner ⊆ enclosedRegion outer) :
    ∀ z ∈ range outer, z ∉ closure (enclosedRegion inner) := by
  obtain ⟨x,hx,hmax⟩ := hout.exists_isMaxOn (range_nonempty outer) continuous_norm.continuousOn
  obtain ⟨z,hz,hz0⟩ := hpos
  have h0 : 0 < ‖x‖ := hz0.trans_le (hmax hz)
  have hd : range outer ⊆ (range inner)ᶜ := fun w hw hi => (hn hi).1 hw
  have hesc := q15 (hd hx) h0 (fun w hw => (q16 h0 (fun v hv => hmax hv) (hn hw)).le)
  intro w hw
  have hcmp := hconn.subset_connectedComponentIn hx hd hw
  apply q19 hin.isClosed (hd hw)
  rwa [← connectedComponentIn_eq hcmp]

end OrbitExterior
end

noncomputable section
open Set Function Complex
namespace OrbitSecants

/-- The mean velocity on the interval from t to t+h, with the same expression at h=0. -/
def q22 (γ : ℝ → ℂ) (t h : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..1, deriv γ (t + x*h)

theorem q23 {γ : ℝ → ℂ} (hg : Continuous (deriv γ)) :
    Continuous fun p : ℝ × ℝ => q22 γ p.1 p.2 := by
  unfold q22
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hg.comp (by fun_prop)

@[simp] theorem meanV_zero (γ : ℝ → ℂ) (t : ℝ) : q22 γ t 0 = deriv γ t := by
  simp [q22]

theorem q24 {γ : ℝ → ℂ} (hd : Differentiable ℝ γ) (hc : Continuous (deriv γ))
    (t h : ℝ) : h • q22 γ t h = γ (t+h) - γ t := by
  have derivative (x : ℝ) : HasDerivAt (fun x : ℝ => γ (t+x*h)) (h • deriv γ (t+x*h)) x := by
    apply (hd _).hasDerivAt.scomp
    simpa using ((hasDerivAt_id x).mul_const h).const_add t
  have hi : Continuous (fun x : ℝ => h • deriv γ (t+x*h)) := Continuous.smul (continuous_const (y := h)) (hc.comp (show Continuous (fun x : ℝ => t+x*h) by fun_prop))
  simpa [q22, intervalIntegral.integral_smul] using
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
      (fun x _ => derivative x) (hi.intervalIntegrable _ _))

theorem q25 {γ : ℝ → ℂ} {T : ℝ} (hT : 0<T) (hp : Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) {h : ℝ} (h0 : 0<h) (h1 : h<T) (t : ℝ) : γ (t+h) ≠ γ t := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico hT t 0
  let a := t-k • T
  have ha0 : 0 ≤ a := hk.1
  have ha1 : a < T := by simpa [a] using hk.2
  have hh : γ (a+h) = γ (t+h) := by
    rw [show a+h=t+h-k • T by dsimp [a]; abel]; exact hp.sub_zsmul_eq k
  have ht : γ a = γ t := hp.sub_zsmul_eq k
  intro he
  have ea := hh.trans (he.trans ht.symm)
  by_cases b : a+h<T
  · have := hi (show a+h ∈ Ico 0 T from ⟨by linarith,b⟩) ⟨ha0,ha1⟩ ea
    linarith
  · have eq : γ (a+h-T) = γ (a+h) := hp.sub_eq _
    have := hi (show a+h-T ∈ Ico 0 T from ⟨by linarith,by linarith⟩) ⟨ha0,ha1⟩ (eq.trans ea)
    linarith

abbrev q26 := ℝ × unitInterval

def q27 (γ : ℝ → ℂ) (T : ℝ) (p : q26) : ℂ :=
  (1-p.2.val) • q22 γ p.1 (T*p.2.val) - p.2.val • q22 γ p.1 (T*p.2.val-T)

theorem q28 {γ : ℝ → ℂ} (hc : Continuous (deriv γ)) (T : ℝ) : Continuous (q27 γ T) := by
  have h1 : Continuous (fun p : q26 => q22 γ p.1 (T*p.2.val)) := (q23 hc).comp (show Continuous (fun p : q26 => (p.1,T*p.2.val)) by fun_prop)
  have h2 : Continuous (fun p : q26 => q22 γ p.1 (T*p.2.val-T)) := (q23 hc).comp (show Continuous (fun p : q26 => (p.1,T*p.2.val-T)) by fun_prop)
  unfold q27; fun_prop

@[simp] theorem raw_left (γ : ℝ → ℂ) (t T : ℝ) : q27 γ T (t,0) = deriv γ t := by simp [q27]
@[simp] theorem raw_right (γ : ℝ → ℂ) (t T : ℝ) : q27 γ T (t,1) = - deriv γ t := by simp [q27]

theorem q29 {γ : ℝ → ℂ} (hd : Differentiable ℝ γ) (hc : Continuous (deriv γ))
    {T : ℝ} (hT : 0<T) (hp : Periodic γ T) (p : q26)
    (h0 : 0<p.2.val) (h1 : p.2.val<1) :
    ∃ b : ℝ, 0 < b ∧ q27 γ T p = b • (γ (p.1+T*p.2.val)-γ p.1) := by
  let q := p.2.val
  let h := T*q
  have hh : 0 < h := mul_pos hT h0
  have hm : h<T := by dsimp [h,q]; nlinarith
  have f : q22 γ p.1 h = h⁻¹ • (γ (p.1+h)-γ p.1) := by
    rw [← q24 hd hc]; rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  have b : q22 γ p.1 (h-T) = (h-T)⁻¹ • (γ (p.1+h)-γ p.1) := by
    have e : γ (p.1+(h-T)) = γ (p.1+h) := by rw [← add_sub_assoc]; exact hp.sub_eq _
    rw [← e, ← q24 hd hc]; rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hm.ne), one_smul]
  refine ⟨(1-q)*h⁻¹ + q*(T-h)⁻¹, ?_, ?_⟩
  · have : 0 < 1-q := sub_pos.mpr h1
    have : 0 < T-h := sub_pos.mpr hm
    exact add_pos (mul_pos (sub_pos.mpr h1) (inv_pos.mpr hh)) (mul_pos h0 (inv_pos.mpr this))
  · change (1-q) • q22 γ p.1 h - q • q22 γ p.1 (h-T) = _ • _
    rw [f,b,smul_smul,smul_smul,← sub_smul]
    congr 1
    rw [show h-T = -(T-h) by ring,inv_neg]; ring

theorem q30 {γ : ℝ → ℂ} (hd : Differentiable ℝ γ) (hc : Continuous (deriv γ))
    (hv : ∀ t, deriv γ t ≠ 0) {T : ℝ} (hT : 0<T) (hp : Periodic γ T) (hi : InjOn γ (Ico 0 T))
    (p : q26) : q27 γ T p ≠ 0 := by
  obtain ⟨t,q⟩ := p
  rcases eq_or_lt_of_le q.property.1 with h|h
  · have e : q=0 := Subtype.ext h.symm
    simpa [e] using hv t
  rcases eq_or_lt_of_le q.property.2 with g|g
  · have e : q=1 := Subtype.ext g
    simpa [e] using hv t
  obtain ⟨b,hb,eb⟩ := q29 hd hc hT hp (t,q) h g
  rw [eb]
  exact smul_ne_zero hb.ne' (sub_ne_zero.mpr (q25 hT hp hi (mul_pos hT h) (by change T*q.val < T; nlinarith) t))

end OrbitSecants
end

noncomputable section
open Set Function Complex Real
namespace OrbitSecants

def q31 (z : ℂ) : ℂ := z / (‖z‖:ℂ)

theorem q32 {z : ℂ} (hz : z ≠ 0) : ‖q31 z‖ = 1 := by
  simp [q31,hz]

@[simp] theorem unitVec_neg (z : ℂ) : q31 (-z) = -q31 z := by simp [q31,neg_div]

theorem q33 {b : ℝ} (hb : 0<b) (z : ℂ) : q31 (b • z) = q31 z := by
  simp only [q31,Complex.real_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hb.ne')

def q34 (T : ℝ) (p : q26) : q26 := (p.1+T*p.2.val,unitInterval.symm p.2)

theorem q35 (T : ℝ) : Continuous (q34 T) := by unfold q34; fun_prop

theorem q36 {γ : ℝ → ℂ} {T : ℝ} (hp : Periodic γ T) : Periodic (deriv γ) T := by
  intro t
  rw [← deriv_comp_add_const]
  exact congrArg (fun f : ℝ → ℂ => deriv f t) (funext hp)

theorem q37 {γ : ℝ → ℂ} (hd : Differentiable ℝ γ) (hc : Continuous (deriv γ))
    {T : ℝ} (hT : 0<T) (hp : Periodic γ T) (p : q26) :
    q31 (q27 γ T (q34 T p)) = - q31 (q27 γ T p) := by
  obtain ⟨t,q⟩ := p
  rcases eq_or_lt_of_le q.property.1 with h|h
  · have e : q=0 := Subtype.ext h.symm
    simp [e,q34]
  rcases eq_or_lt_of_le q.property.2 with g|g
  · have e : q=1 := Subtype.ext g
    simp [e,q34,q36 hp t]
  obtain ⟨a,ha,ea⟩ := q29 hd hc hT hp (t,q) h g
  obtain ⟨b,hb,eb⟩ := q29 hd hc hT hp (q34 T (t,q)) (by change 0 < 1-q.val; linarith)
    (by change 1-q.val < 1; linarith)
  rw [ea,eb,q33 ha,q33 hb]
  dsimp [q34,unitInterval.symm]
  rw [show t+T*q.val+T*(1-q.val) = t+T by ring,hp t,← neg_sub,unitVec_neg]

def q38 {X : Type*} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f)
    (hn : ∀ x, f x ≠ 0) : C(X,Circle) where
  toFun x := ⟨q31 (f x), mem_sphere_zero_iff_norm.mpr (q32 (hn x))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact hf.div (Complex.continuous_ofReal.comp hf.norm) (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x)))

theorem q39 {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (x₀ : X)
    (h : ∀ x, Circle.exp (f x-g x) = Circle.exp (f x₀-g x₀)) :
    ∀ x, f x-g x = f x₀-g x₀ := by
  have he := Circle.isCoveringMap_exp.eq_of_comp_eq (hf.sub hg) (continuous_const (y:=f x₀-g x₀))
    (funext h) x₀ rfl
  exact congrFun he

theorem q40 {γ : ℝ → ℂ} (hd : Differentiable ℝ γ) (hc : Continuous (deriv γ))
    (hv : ∀ t, deriv γ t ≠ 0) {T : ℝ} (hT : 0<T) (hp : Periodic γ T) (hi : InjOn γ (Ico 0 T)) :
    ∃ A : q26 → ℝ, Continuous A ∧
      (∀ p, (Circle.exp (A p) : ℂ) = q31 (q27 γ T p)) ∧
      ∃ K : ℝ, ∀ p, A (q34 T p) - A p = K := by
  let F := q38 (q27 γ T) (q28 hc T) (q30 hd hc hv hT hp hi)
  let base : q26 := (0,0)
  let : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨A,⟨_,hA⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F base
    ((F base : ℂ).arg) (Circle.exp_arg _)
  have hArg (p : q26) : (Circle.exp (A p):ℂ) = q31 (q27 γ T p) :=
    congrArg (fun c : Circle => (c:ℂ)) (congrFun hA p)
  have hx (p : q26) : Circle.exp (A (q34 T p) - A p) = -1 := by
    apply Circle.ext
    rw [Circle.exp_sub,Circle.coe_div,hArg,hArg,q37 hd hc hT hp]
    have hn := q32 (q30 hd hc hv hT hp hi p)
    have hz : q31 (q27 γ T p) ≠ 0 := by intro eq; simp [eq] at hn
    simp [hz]
  refine ⟨A,A.continuous,hArg,A (q34 T base) - A base,?_⟩
  exact q39 (A.continuous.comp (q35 T)) A.continuous base (fun p => (hx p).trans (hx base).symm)

end OrbitSecants
end

noncomputable section
open Set Function Complex Real Topology
namespace OrbitSecants

theorem q41 {z : ℂ} (hz : z ≠ 0) (hi : z.im=0) :
    (-z).arg - z.arg = π ∨ (-z).arg - z.arg = -π := by
  have e : z = (z.re:ℂ) := Complex.ext rfl (by simpa using hi)
  have he : z.re ≠ 0 := fun h => hz (by rw [e,h]; simp)
  rcases lt_or_gt_of_ne he with h | h
  · right
    rw [e,← Complex.ofReal_neg]
    rw [Complex.arg_ofReal_of_neg h, Complex.arg_ofReal_of_nonneg (neg_nonneg.mpr h.le)]; ring
  · left
    rw [e,← Complex.ofReal_neg]
    rw [Complex.arg_ofReal_of_nonneg h.le, Complex.arg_ofReal_of_neg (neg_neg_of_pos h)]; ring

/-- The tangent angle of a regular simple closed plane curve makes exactly one full
q11 per period. The sign distinguishes the two orientations. -/
theorem q42 {γ : ℝ → ℂ} (hd : Differentiable ℝ γ) (hc : Continuous (deriv γ))
    (hv : ∀ t, deriv γ t ≠ 0) {T : ℝ} (hT : 0<T) (hp : Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      (∀ t, (Circle.exp (θ t) : ℂ) = q31 (deriv γ t)) ∧
      ((∀ t, θ (t+T) = θ t + 2*π) ∨ (∀ t, θ (t+T) = θ t - 2*π)) := by
  obtain ⟨A,hA,he,K,hK⟩ := q40 hd hc hv hT hp hi
  obtain ⟨z,⟨t,rfl⟩,hmin⟩ := (OrbitExterior.q14 hd.continuous hT hp).exists_isMinOn
    (range_nonempty γ) Complex.continuous_im.continuousOn
  have hmin' (u : ℝ) : (γ t).im ≤ (γ u).im := hmin ⟨u,rfl⟩
  have hder : (deriv γ t).im = 0 := by
    have hlocal : IsLocalMin (fun u => (γ u).im) t := Filter.Eventually.of_forall hmin'
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt).deriv.symm.trans hlocal.deriv_eq_zero
  let circ (q : unitInterval) := Circle.exp (A (t,q))
  have hcc : Continuous circ := Circle.exp.continuous.comp (hA.comp (continuous_const.prodMk continuous_id))
  have hnon (q : unitInterval) : 0 ≤ (circ q:ℂ).im := by
    change 0 ≤ (Circle.exp (A (t,q)) : ℂ).im
    rw [he,q31,Complex.div_ofReal_im]
    apply div_nonneg _ (norm_nonneg _)
    rcases eq_or_lt_of_le q.prop.1 with e|g
    · have e0 : q=0 := Subtype.ext e.symm
      simp [e0,hder]
    rcases eq_or_lt_of_le q.prop.2 with e|f
    · have e1 : q=1 := Subtype.ext e
      simp [e1,hder]
    obtain ⟨b,hb,eb⟩ := q29 hd hc hT hp (t,q) g f
    rw [eb]
    change 0 ≤ ((b:ℂ)*(γ (t+T*(q:ℝ))-γ t)).im
    simpa [Complex.mul_im] using mul_nonneg hb.le (sub_nonneg.mpr (hmin' (t+T*(q:ℝ))))
  let β (q : unitInterval) := (circ q:ℂ).arg
  have hbexp (q) : Circle.exp (β q) = circ q := Circle.exp_arg _
  have hbc : Continuous β := by
    have eq : β = fun q => Real.arccos (circ q:ℂ).re := funext fun q => by
      simpa [β,Circle.norm_coe] using Complex.arg_of_im_nonneg_of_ne_zero (hnon q) (Circle.coe_ne_zero (circ q))
    rw [eq]; exact Real.continuous_arccos.comp (Complex.continuous_re.comp (continuous_subtype_val.comp hcc))
  have hdiff := q39 (hA.comp (continuous_const.prodMk continuous_id)) hbc (0:unitInterval)
    (f := fun q => A (t,q)) (g := β) (fun q => by
      simp only [Circle.exp_sub,hbexp]; change circ q / circ q = circ 0 / circ 0; simp)
  have hright : A (t,1)-A (t,0) = K := by simpa [q34] using hK (t,0)
  have hβ : K = β 1-β 0 := by linarith [hdiff 1]
  have harg0 : β 0 = (q31 (deriv γ t)).arg := by
    unfold β circ; rw [he,raw_left]
  have harg1 : β 1 = (-q31 (deriv γ t)).arg := by
    unfold β circ; rw [he,raw_right,unitVec_neg]
  have nz : q31 (deriv γ t) ≠ 0 := by
    intro e; have h := q32 (hv t); simp [e] at h
  have gap := q41 nz (by simp [q31,hder])
  rw [harg1,harg0] at hβ
  have hturn (u : ℝ) : A (u+T,0)-A (u,0) = 2*K := by
    have h0 : A (u,1)-A (u,0) = K := by simpa [q34] using hK (u,0)
    have h1 : A (u+T,0)-A (u,1) = K := by simpa [q34] using hK (u,1)
    linarith
  refine ⟨fun u => A (u,0),hA.comp (continuous_id.prodMk continuous_const),fun u => ?_,?_⟩
  · simpa using he (u,0)
  · rcases gap with g|g
    · exact Or.inl (fun u => by linarith [hturn u])
    · exact Or.inr (fun u => by linarith [hturn u])

end OrbitSecants
end

noncomputable section
open Set Function Real Complex Topology Filter
namespace OrbitSecants

theorem q43 (z w : ℂ) : q31 (z/w) = q31 z/q31 w := by
  simp only [q31,norm_div,ofReal_div]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring

theorem q44 {z : ℂ} (hz : z ≠ 0) : (q31 z).arg=z.arg := by
  unfold q31
  rw [div_eq_inv_mul, ← ofReal_inv, arg_real_mul _ (inv_pos.mpr (norm_pos_iff.mpr hz))]

/-- The derivative of a continuous lifted argument is the imaginary part of the
logarithmic derivative. The local logarithm is taken at a point where its argument is one. -/
theorem q45 {v : ℝ → ℂ} {θ : ℝ → ℝ} (ht : Continuous θ)
    (hv : ∀ t, v t ≠ 0) (he : ∀ t, (Circle.exp (θ t):ℂ)=q31 (v t))
    {t : ℝ} {d : ℂ} (hd : HasDerivAt v d t) :
    HasDerivAt θ (d/(v t)).im t := by
  let f := fun x => v x / v t
  have f1 : f t=1 := div_self (hv t)
  have hdf : HasDerivAt f (d/v t) t := hd.div_const _
  have hlog := (Complex.hasDerivAt_log (z := f t) (by simp [f1])).scomp t hdf
  have hreal := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hreal' : HasDerivAt (fun x => θ t + (f x).log.im) (d/v t).im t := by
    simpa [f1,Function.comp_def, smul_eq_mul] using hreal.const_add (θ t)
  apply hreal'.congr_of_eventuallyEq
  have hn : ∀ᶠ x in 𝓝 t, θ x-θ t ∈ Ioo (-π) π :=
    (ht.continuousAt.sub continuousAt_const).preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos] : θ t-θ t ∈ Ioo (-π) π))
  filter_upwards [hn] with x hx
  have hz : f x ≠ 0 := div_ne_zero (hv x) (hv t)
  have hcircle : (Circle.exp (θ x-θ t):ℂ) = q31 (f x) := by
    rw [Circle.exp_sub,Circle.coe_div,he,he]; exact (q43 _ _).symm
  have ha := congrArg Complex.arg hcircle
  rw [Circle.arg_exp hx.1 hx.2.le,q44 hz] at ha
  rw [Complex.log_im]; linarith

theorem q46 {a b : ℂ} : (b/a).im = (star a*b).im / Complex.normSq a := by
  simp [Complex.div_im,Complex.mul_im]; ring

theorem q47 {γ : ℝ → ℂ} {θ : ℝ → ℝ} (hc : Continuous θ)
    (hv : ∀ t, deriv γ t ≠ 0) (he : ∀ t, (Circle.exp (θ t):ℂ)=q31 (deriv γ t))
    (hd : Differentiable ℝ (deriv γ)) (t : ℝ) :
    HasDerivAt θ (OrbitExterior.q11 γ t / Complex.normSq (deriv γ t)) t := by
  rw [OrbitExterior.q11,← q46]
  exact q45 hc hv he (hd t).hasDerivAt

end OrbitSecants
end

noncomputable section
open Set Function Real Complex
namespace OrbitSecants

def q48 (v z : ℂ) : ℝ := (star v * z).im

theorem q49 {v : ℝ → ℂ} {θ : ℝ → ℝ} (hv : ∀ t, v t ≠ 0)
    (he : ∀ t, (Circle.exp (θ t):ℂ)=q31 (v t)) (t u : ℝ) :
    q48 (v t) (v u) = (‖v t‖*‖v u‖) * Real.sin (θ u-θ t) := by
  have vec (a : ℝ) : v a = (‖v a‖:ℂ) * (Circle.exp (θ a) : ℂ) := by
    rw [he,q31]; field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv a))]
  have val (a : ℝ) : (Circle.exp (θ a) : ℂ) = Real.cos (θ a) + Real.sin (θ a)*I :=
    by rw [Circle.coe_exp,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  unfold q48
  conv_lhs => rw [vec t,vec u,val,val]
  simp only [Complex.star_def,Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Real.sin_sub]; ring

theorem q50 {F φ m : ℝ → ℝ} {T t : ℝ} (hT : 0<T) (hp : Periodic F T)
    (hd : ∀ u, HasDerivAt F (m u*Real.sin (φ u-φ t)) u) (hm : ∀ u, 0 ≤ m u)
    (hφ : Monotone φ) (he : φ (t+T)=φ t+2*π) (v : ℝ) : F t ≤ F v := by
  obtain ⟨u,hu,eu⟩ := hp.exists_mem_Ico hT v t
  rw [eu]
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hf : Differentiable ℝ F := fun x => (hd x).differentiableAt
  by_cases hsmall : φ u-φ t ≤ π
  · have mono : MonotoneOn F (Icc t u) := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn hf.differentiableOn (by
      intro x hx
      have hxu := interior_subset hx
      rw [(hd x).deriv]
      exact mul_nonneg (hm x) (Real.sin_nonneg_of_mem_Icc ⟨sub_nonneg.mpr (hφ hxu.1), by linarith [hφ hxu.2]⟩))
    exact mono (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1) hu.1
  · have anti : AntitoneOn F (Icc u (t+T)) := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn hf.differentiableOn (by
      intro x hx
      have hxu := interior_subset hx
      rw [(hd x).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (hm x)
      have ha : 0 ≤ (φ x-φ t)-π := by linarith [hφ hxu.1]
      have hb : (φ x-φ t)-π ≤ π := by linarith [hφ hxu.2]
      have hh := Real.sin_nonneg_of_mem_Icc ⟨ha,hb⟩
      rw [Real.sin_sub_pi] at hh; linarith)
    have hh := anti (left_mem_Icc.mpr hu.2.le) (right_mem_Icc.mpr hu.2.le) hu.2.le
    simpa [hp t] using hh

theorem q51 {γ : ℝ → ℂ} {T : ℝ} (hT : 0<T) (hp : Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hg : ContDiff ℝ 2 γ) (hv : ∀ t, deriv γ t ≠ 0)
    (hs : ∃ s : ℝ, s ≠ 0 ∧ ∀ t, 0 ≤ s*OrbitExterior.q11 γ t) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ t u, 0 ≤ s * q48 (deriv γ t) (γ u-γ t) := by
  obtain ⟨hd,_,h1⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) γ from hg)
  have hdv := (contDiff_one_iff_deriv.mp h1).1
  obtain ⟨θ,hθ,he,gap⟩ := q42 hd hdv.continuous hv hT hp hi
  have hθd := q47 hθ hv he hdv
  obtain ⟨s,hs,hsign⟩ := hs
  let G (t u : ℝ) := q48 (deriv γ t) (γ u-γ t)
  have hG (t u : ℝ) : HasDerivAt (G t) ((‖deriv γ t‖*‖deriv γ u‖)*Real.sin (θ u-θ t)) u := by
    rw [← q49 hv he]
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (((hd u).hasDerivAt.sub_const (γ t)).const_mul (star (deriv γ t)))
  have hGP (t : ℝ) : Periodic (G t) T := fun u => by simp only [G,hp u]
  have hΘ : Differentiable ℝ θ := fun x => (hθd x).differentiableAt
  rcases lt_or_gt_of_ne hs with hneg|hpos
  · have mon : Antitone θ := antitone_of_deriv_nonpos hΘ (fun t => by
      rw [(hθd t).deriv]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hsign t]) (Complex.normSq_nonneg _))
    have step (t : ℝ) : -θ (t+T) = -θ t + 2*π := by
      rcases gap with inc|dec
      · have := mon (show t≤t+T by linarith); linarith [inc t, Real.pi_pos]
      · linarith [dec t]
    refine ⟨-1,by norm_num,fun t u => ?_⟩
    have hnegG (v : ℝ) : HasDerivAt (fun w => -G t w) ((‖deriv γ t‖*‖deriv γ v‖)*Real.sin ((-θ v)-(-θ t))) v := by
      rw [show -θ v - -θ t = -(θ v-θ t) by ring,Real.sin_neg,mul_neg]; exact (hG t v).neg
    have hh := q50 (F := fun w => -G t w) (φ := fun w => -θ w) (t:=t) hT (fun v => congrArg Neg.neg (hGP t v)) hnegG
      (fun v => mul_nonneg (norm_nonneg _) (norm_nonneg _)) mon.neg (step t) u
    simpa [G,q48] using hh
  · have mon : Monotone θ := monotone_of_deriv_nonneg hΘ (fun t => by
      rw [(hθd t).deriv]; exact div_nonneg (by nlinarith [hsign t]) (Complex.normSq_nonneg _))
    have step (t : ℝ) : θ (t+T) = θ t + 2*π := by
      rcases gap with inc|dec
      · exact inc t
      · have := mon (show t≤t+T by linarith); linarith [dec t, Real.pi_pos]
    refine ⟨1,one_ne_zero,fun t u => ?_⟩
    have hh := q50 hT (hGP t) (hG t) (fun v => mul_nonneg (norm_nonneg _) (norm_nonneg _)) mon (step t) u
    simpa [G,q48] using hh
end OrbitSecants
end

noncomputable section
open Set Function Complex Topology Metric OMA.S_mo_390620
namespace OrbitSecants

def q52 (v : ℂ) : ℂ →L[ℝ] ℝ := v.re • Complex.imCLM - v.im • Complex.reCLM

theorem q53 (v z : ℂ) : q52 v z = q48 v z := by
  simp [q52,q48,Complex.mul_im]; ring

theorem q54 (v : ℂ) : q52 v (Complex.I*v) = Complex.normSq v := by
  simp [q52,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]

theorem q55 {γ : ℝ → ℂ} (L : ℂ →L[ℝ] ℝ) {b : ℝ} {n : ℂ}
    (hne : L n < 0) (h : ∀ t, b ≤ L (γ t)) {z : ℂ} (hz : z ∈ enclosedRegion γ) :
    b < L z := by
  by_contra! he
  let ray := (fun u : ℝ => z+u • n) '' Ici 0
  have hc : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
  have hm : z ∈ ray := ⟨0,by simp,by simp⟩
  have hsub : ray ⊆ (range γ)ᶜ := by
    rintro _ ⟨u,hu,rfl⟩ ⟨t,eq⟩
    change 0 ≤ u at hu
    rcases eq_or_lt_of_le hu with rfl|hg
    · exact hz.1 ⟨t,by simpa using eq⟩
    · have hh := h t
      rw [eq,map_add,map_smul,smul_eq_mul] at hh
      nlinarith
  have hn : 0 < ‖n‖ := norm_pos_iff.mpr (fun e => by simp [e] at hne)
  obtain ⟨R,hR,hb⟩ := (hz.2.subset (hc.subset_connectedComponentIn hm hsub)).subset_ball_lt 0 z
  let u := (R+1)/‖n‖
  have hu : 0 < u := div_pos (by linarith) hn
  have hh := hb (show z+u • n ∈ ray from ⟨u,hu.le,rfl⟩)
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hu] at hh
  dsimp [u] at hh; rw [div_mul_cancel₀ _ hn.ne'] at hh; linarith

theorem q56 {γ : ℝ → ℂ} (L : ℝ → ℂ →L[ℝ] ℝ)
    (hne : ∀ t, ∃ n, L t n < 0) (hs : ∀ t u, L t (γ t) ≤ L t (γ u)) :
    Convex ℝ (enclosedRegion γ) := by
  let D := {z : ℂ | ∀ t, L t (γ t) < L t z}
  have hD : Convex ℝ D := by
    intro x hx y hy a b ha hb hab t
    simp only [map_add,map_smul,smul_eq_mul]
    have h1 : L t (γ t) < L t x := hx t
    have h2 : L t (γ t) < L t y := hy t
    calc
      L t (γ t) = a*L t (γ t) + b*L t (γ t) := by rw [← add_mul,hab,one_mul]
      _ < _ := by
        rcases lt_or_eq_of_le ha with hp|he
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 hp) (mul_le_mul_of_nonneg_left h2.le hb)
        · have bp : 0<b := by linarith
          exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h1.le ha) (mul_lt_mul_of_pos_left h2 bp)
  have hin : enclosedRegion γ ⊆ D := by
    intro z hz t
    obtain ⟨n,hn⟩ := hne t
    exact q55 (L t) hn (hs t) hz
  rcases (enclosedRegion γ).eq_empty_or_nonempty with e|⟨z,hz⟩
  · rw [e]; exact convex_empty
  · have hsub : D ⊆ (range γ)ᶜ := by
      rintro w hw ⟨t,rfl⟩
      exact (lt_irrefl _ (hw t))
    have heq : enclosedRegion γ = D := subset_antisymm hin (by
      intro w hw
      have hcmp := hD.isPreconnected.subset_connectedComponentIn (hin hz) hsub hw
      exact ⟨hsub hw, by rw [← connectedComponentIn_eq hcmp]; exact hz.2⟩)
    rwa [heq]

theorem q57 {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T) (hp : Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hg : ContDiff ℝ 2 γ) (hv : ∀ t, deriv γ t ≠ 0)
    (hs : ∃ s : ℝ, s ≠ 0 ∧ ∀ t, 0 ≤ s*OrbitExterior.q11 γ t) :
    Convex ℝ (enclosedRegion γ) := by
  obtain ⟨s,h0,hside⟩ := q51 hT hp hi hg hv hs
  apply q56 (fun t => s • q52 (deriv γ t))
  · intro t
    refine ⟨(-s) • (Complex.I*deriv γ t),?_⟩
    simp only [smul_apply,map_smul,smul_eq_mul,q54]
    nlinarith [mul_pos (sq_pos_of_ne_zero h0) (Complex.normSq_pos.mpr (hv t))]
  · intro t u
    have hh := hside t u
    rw [← q53,map_sub] at hh
    simpa only [smul_apply,smul_eq_mul] using (show s*q52 (deriv γ t) (γ t) ≤ s*q52 (deriv γ t) (γ u) by linarith)

end OrbitSecants
end

noncomputable section
open Set Function Complex Real Topology Metric OMA.S_mo_390620
namespace OrbitSecants

theorem q58 {f : Circle → Circle} (hc : Continuous f) (hi : Injective f) : Surjective f := by
  intro a
  by_contra hn
  let g := fun z => -(f z / a)
  have hg : Continuous g := by unfold g; fun_prop
  have gi : Injective g := by
    intro x y hx
    apply hi
    have h : f x / a = f y / a := neg_inj.mp hx
    simpa using congrArg (fun w : Circle => w*a) h
  have hsl (x) : (g x : ℂ) ∈ slitPlane := by
    apply mem_slitPlane_iff_arg.mpr
    refine ⟨?_,Circle.coe_ne_zero _⟩
    intro he
    have hh : g x = -1 := by
      rw [← Circle.exp_arg (g x),he]; apply Circle.ext; rw [Circle.coe_exp,Complex.exp_pi_mul_I]; rfl
    change -(f x/a) = -1 at hh
    exact hn ⟨x,div_eq_one.mp (neg_inj.mp hh)⟩
  let k := fun x => (g x : ℂ).arg
  have hk : Continuous k := by
    apply continuous_iff_continuousAt.mpr; intro x
    change ContinuousAt (Complex.arg ∘ ((fun v : Circle => (v:ℂ)) ∘ g)) x
    exact ContinuousAt.comp (g := Complex.arg) (f := fun t : Circle => (g t : ℂ)) (Complex.continuousAt_arg (hsl x)) (continuous_subtype_val.comp hg).continuousAt
  have hki : Injective k := fun x y h => gi (Circle.injective_arg h)
  have claim (x : Circle) (he : k x ≤ k (-x)) : False := by
    obtain ⟨y,hy⟩ := intermediate_value_univ₂ (a := x) (b := -x) hk (hk.comp continuous_neg)
      he (by simpa using he)
    exact Circle.neg_ne_self y (hki hy).symm
  rcases le_total (k 1) (k (-1)) with h|h
  · exact claim 1 h
  · exact claim (-1) (by simpa using h)

theorem q59 {γ : ℝ → ℂ} {T : ℝ} (hT : 0<T) (hp : Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hc : Continuous γ) :
    Nonempty (Circle ≃ₜ range γ) := by
  let : Fact (0<T) := ⟨hT⟩
  let F := AddCircle.liftIco T 0 γ
  have hfc : Continuous F := AddCircle.liftIco_zero_continuous (by simpa using (hp 0).symm) hc.continuousOn
  have hfi : Injective F := by
    intro a b e
    apply (AddCircle.equivIco T 0).injective
    apply Subtype.ext
    apply hi (by simpa using ((AddCircle.equivIco T 0) a).prop) (by simpa using ((AddCircle.equivIco T 0) b).prop) e
  have hr : range F = range γ := by
    apply subset_antisymm
    · rintro _ ⟨u,rfl⟩; exact ⟨_,rfl⟩
    · rintro _ ⟨t,rfl⟩
      obtain ⟨u,hu,eq⟩ := hp.exists_mem_Ico₀ hT t
      exact ⟨u,(AddCircle.liftIco_zero_coe_apply hu).trans eq.symm⟩
  exact ⟨(AddCircle.homeomorphCircle hT.ne').symm.trans <|
    (hfc.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

theorem q60 {γ : ℝ → ℂ} {T : ℝ} (hT : 0<T) (hp : Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hc : Continuous γ) (hcv : Convex ℝ (enclosedRegion γ))
    (hn : (enclosedRegion γ).Nonempty) : range γ = frontier (enclosedRegion γ) := by
  let D := enclosedRegion γ
  have hcomp := OrbitExterior.q14 hc hT hp
  have ho : IsOpen D := OrbitExterior.q18 hcomp.isClosed
  have hb : Bornology.IsBounded D := OrbitExterior.q17 hcomp
  have hn' : (interior D).Nonempty := by rwa [ho.interior_eq]
  obtain ⟨e,_,_,he⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcv hn' hb
  have hsub : frontier D ⊆ range γ := by
    intro z hz
    by_contra h
    have hu : ¬ Bornology.IsBounded (connectedComponentIn (range γ)ᶜ z) := fun hbd =>
      hz.2 (by rw [ho.interior_eq]; exact ⟨h,hbd⟩)
    exact OrbitExterior.q19 hcomp.isClosed h hu hz.1
  let J : frontier D ≃ₜ Circle := (e.isEmbedding.homeomorphImage (frontier D)).trans
    (Homeomorph.setCongr he)
  obtain ⟨P⟩ := q59 hT hp hi hc
  let i : frontier D → range γ := Set.inclusion hsub
  have ic : Continuous i := continuous_inclusion hsub
  have ii : Injective i := Set.inclusion_injective hsub
  let f := P.symm ∘ i ∘ J.symm
  have surj := q58 (P.symm.continuous.comp (ic.comp J.symm.continuous)) (P.symm.injective.comp (ii.comp J.symm.injective))
  refine subset_antisymm ?_ hsub
  intro z hz
  obtain ⟨u,hu⟩ := surj (P.symm ⟨z,hz⟩)
  have eq : i (J.symm u) = ⟨z,hz⟩ := P.symm.injective hu
  have heq : (J.symm u).val = z := congrArg Subtype.val eq
  rw [← heq]; exact (J.symm u).prop

end OrbitSecants
end

noncomputable section
open Set Function Complex Real Topology Filter OMA.S_mo_390620
namespace OrbitSecants

private theorem q61 {F : ℝ → ℝ} {t : ℝ} (hm : IsLocalMax F t)
    (hc : ContinuousAt F t) : deriv (deriv F) t ≤ 0 := by
  by_contra! hp
  have hn := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have eq : F =ᶠ[𝓝 t] (fun _ => F t) := by
    filter_upwards [hm,hn] with y hy hy'
    exact hy.antisymm hy'
  have hzero := eq.deriv.deriv_eq
  simp at hzero
  linarith

theorem q62 (L : ℂ →L[ℝ] ℝ) {v : ℂ} (hv : L v = 0) (z : ℂ) :
    q48 v z * L (I*v) = Complex.normSq v * L z := by
  have eq : (star v*z).re • v + q48 v z • (I*v) = Complex.normSq v • z := by
    apply Complex.ext <;> simp [q48,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring
  simpa only [map_add, map_smul, hv, smul_eq_mul, mul_zero, zero_add] using congrArg L eq

theorem q63 {γ : ℝ → ℂ} {T : ℝ} (hT : 0<T) (hp : Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hg : ContDiff ℝ 2 γ) (hv : ∀ t, deriv γ t ≠ 0)
    (hcv : Convex ℝ (enclosedRegion γ)) (hn : (enclosedRegion γ).Nonempty) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ t, 0 ≤ s*OrbitExterior.q11 γ t := by
  obtain ⟨hd,_,h1⟩ := contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) γ from hg)
  have hdv := (contDiff_one_iff_deriv.mp h1).1
  have closed := (OrbitExterior.q14 hd.continuous hT hp).isClosed
  have hopen := OrbitExterior.q18 closed
  have bound := q60 hT hp hi hd.continuous hcv hn
  obtain ⟨a,ha⟩ := hn
  let N := fun t => q48 (deriv γ t) (a-γ t)
  have localSide (t : ℝ) : N t ≠ 0 ∧ 0 ≤ N t*OrbitExterior.q11 γ t := by
    have edge (u : ℝ) : γ u ∈ frontier (enclosedRegion γ) := bound ▸ mem_range_self u
    have ht : γ t ∉ enclosedRegion γ := fun h => h.1 (mem_range_self t)
    obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point hcv hopen ht
    have all (u : ℝ) : L (γ u) ≤ L (γ t) := by
      have hsub : enclosedRegion γ ⊆ {z | L z ≤ L (γ t)} := fun x hx => (hL x hx).le
      exact (closure_minimal hsub (isClosed_le L.continuous continuous_const)) (edge u).1
    let F := fun u => L (γ u)
    have hm : IsLocalMax F t := Filter.Eventually.of_forall all
    have dF (u : ℝ) : HasDerivAt F (L (deriv γ u)) u := L.hasFDerivAt.comp_hasDerivAt u (hd u).hasDerivAt
    have hperp : L (deriv γ t) = 0 := (dF t).deriv.symm.trans hm.deriv_eq_zero
    have hdF : deriv F = fun u => L (deriv γ u) := funext fun u => (dF u).deriv
    have hac : L (deriv (deriv γ) t) ≤ 0 := by
      have hh := q61 hm (dF t).continuousAt
      rw [hdF] at hh
      change deriv (L ∘ deriv γ) t ≤ 0 at hh
      rw [(L.hasFDerivAt.comp_hasDerivAt t (hdv t).hasDerivAt).deriv] at hh
      exact hh
    have hla : L (a-γ t) < 0 := by rw [map_sub]; exact sub_neg.mpr (hL _ ha)
    have hnorm := Complex.normSq_pos.mpr (hv t)
    have hN : N t * L (I*deriv γ t) < 0 :=
      (q62 L hperp _).trans_lt (mul_neg_of_pos_of_neg hnorm hla)
    have hC : OrbitExterior.q11 γ t * L (I*deriv γ t) ≤ 0 :=
      (q62 L hperp _).trans_le (mul_nonpos_of_nonneg_of_nonpos hnorm.le hac)
    rcases mul_neg_iff.mp hN with ⟨n,l⟩|⟨n,l⟩
    · exact ⟨n.ne',mul_nonneg n.le (by nlinarith)⟩
    · exact ⟨n.ne,mul_nonneg_of_nonpos_of_nonpos n.le (by nlinarith)⟩
  have hNc : Continuous N := by
    unfold N q48
    have c1 := hd.continuous; have c2 := hdv.continuous
    fun_prop
  have nozero : (0:ℝ) ∉ range N := by rintro ⟨t,h⟩; exact (localSide t).1 h
  refine ⟨N 0,(localSide 0).1,fun t => ?_⟩
  have hNt := localSide t
  rcases lt_or_gt_of_ne (localSide 0).1 with h|h
  · have ht : N t < 0 := by
      by_contra! he
      exact nozero (intermediate_value_univ (a:=0) (b:=t) hNc ⟨h.le,he⟩)
    exact mul_nonneg_of_nonpos_of_nonpos h.le (by nlinarith [hNt.2])
  · have ht : 0 < N t := by
      by_contra! he
      exact nozero (intermediate_value_univ (a:=t) (b:=0) hNc ⟨he,h.le⟩)
    exact mul_nonneg h.le (by nlinarith [hNt.2])
end OrbitSecants
end

noncomputable section
open Set Complex OMA.S_mo_390620
namespace OrbitExterior

theorem q64 {k : ℕ} {α : ℝ} {c r : Fin k → ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ) : ContDiff ℝ 2 γ := by
  have hd : Differentiable ℝ γ := fun t => (q12 h t).1.differentiableAt
  have eq : deriv γ = q9 α c r ∘ γ := funext fun t => (q12 h t).1.deriv
  have accel (t : ℝ) : HasDerivAt (deriv γ)
      (q9 α c r (γ t) * q5 α c r (γ t)) t := by
    rw [eq]
    exact (q10 α c r (h.2.1 t).choose).scomp t (q12 h t).1
  have hdd : Differentiable ℝ (deriv γ) := fun t => (accel t).differentiableAt
  change ContDiff ℝ (1+1) γ
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨hd, by simp, contDiff_one_iff_deriv.mpr ⟨hdd,?_⟩⟩
  rw [show deriv (deriv γ) = fun t => q9 α c r (γ t)*q5 α c r (γ t)
      from funext fun t => (accel t).deriv]
  have hc : Continuous (fun t => q9 α c r (γ t)) := by
    change Continuous (q9 α c r ∘ γ)
    rw [← eq]; exact hdd.continuous
  apply hc.mul
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold q5
  apply ContinuousAt.sub continuousAt_const
  apply DifferentiableAt.continuousAt (𝕜 := ℝ)
  apply DifferentiableAt.fun_sum
  intro x hx
  have hne : γ t-(x:ℂ) ≠ 0 :=
    sub_ne_zero.mpr fun e => (h.2.1 t).choose ⟨x,hx,e.symm⟩
  have hdg := hd t
  exact differentiableAt_const _ |>.div ((hdg.sub_const _).pow 2) (pow_ne_zero _ hne)

end OrbitExterior
end

noncomputable section
open Set Complex OrbitExterior OMA.S_mo_390620
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390620.main) := by
  rintro ⟨k,α,c,r,outer,ho,hbad,inner,hi,hn,hcv⟩
  obtain ⟨T,hT,hper,hinj⟩ := hi.1
  obtain ⟨S,hS,hpo,hio⟩ := ho.1
  have velocity {γ} (h : IsEnclosingOrbit α c r γ) (t : ℝ) : deriv γ t ≠ 0 := by
    rw [(q12 h t).1.deriv]; exact (q12 h t).2
  have cts {γ} (h : IsEnclosingOrbit α c r γ) : Continuous γ :=
    continuous_iff_continuousAt.mpr fun t => (q12 h t).1.continuousAt
  have ci := q14 (cts hi) hT hper
  have co := q14 (cts ho) hS hpo
  have inhabited : (enclosedRegion inner).Nonempty := by
    by_cases emp : poleLocations c r = ∅
    · have hreg : (0:ℂ) ∈ regularPoints c r := by simp [regularPoints,emp]
      refine ⟨0,hi.2.2.2 ⟨0,hreg⟩ ?_⟩
      simp [vectorField,emp]
    · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr emp
      exact ⟨(x:ℂ),hi.2.2.1 _ (fun hh => hh ⟨x,hx,rfl⟩)⟩
  obtain ⟨s,hs,hsign⟩ := OrbitSecants.q63 hT hper hinj (q64 hi) (velocity hi) hcv inhabited
  have hpos : ∃ z ∈ range outer, 0 < ‖z‖ := by
    by_contra! hh
    have eq : outer = fun _ => 0 := funext fun t =>
      norm_le_zero_iff.mp (hh _ ⟨t,rfl⟩)
    have := velocity ho 0
    simp [eq] at this
  have outer_ex := q21 co ci (isPreconnected_range (cts ho)) hpos hn
  have sign_iff {γ} (h : IsEnclosingOrbit α c r γ) (t : ℝ) :
      0 ≤ s * q11 γ t ↔ 0 ≤ s * (q5 α c r (γ t)).im := by
    rw [q13 h, mul_left_comm]
    exact mul_nonneg_iff_of_pos_left (Complex.normSq_pos.mpr (q12 h t).2)
  apply hbad
  apply OrbitSecants.q57 hS hpo hio (q64 ho) (velocity ho)
  refine ⟨s,hs,fun t => (sign_iff ho t).mpr ?_⟩
  have hpi (x : ℝ) (hx : x ∈ poleLocations c r) : (x : ℂ) ∈ enclosedRegion inner :=
    hi.2.2.1 _ (fun hh => hh ⟨x,hx,rfl⟩)
  obtain ⟨a,ha⟩ := inhabited
  have hint : enclosedRegion inner ⊆ interior (closure (enclosedRegion inner)) := by
    intro z hz
    exact interior_mono (subset_closure : enclosedRegion inner ⊆ _) (by rwa [(q18 ci.isClosed).interior_eq])
  apply q8 α c r (q17 ci).closure (hint ha) (fun x hx => hint (hpi x hx)) s _ (outer_ex _ ⟨t,rfl⟩)
  intro z hz
  obtain ⟨u,rfl⟩ := q20 ci.isClosed hz
  exact (sign_iff hi u).mp (hsign u)
end

import OMAReductions.R_mo_397934_R1

-- Reduction mo-397934.R1.H1.R1 of step mo-397934.R1.H1
-- Credit: @pRizz

/-! Retreat a retracted boundary point a short distance inward.
The vector from that interior anchor to the shell is transverse on
both boundaries. Smooth it and correct its two traces with positive weights. -/

open OMA.S_mo_397934
open InnerProductSpace
open scoped InnerProductSpace

namespace OMA.R_mo_397934_R1_H1_R1

def H1 : Prop :=
  ∀ R d, assumptions R d →
    Nonempty (({x : E | d x = 0} : Set E) ≃ₜ Metric.sphere (0:E) 1)

def H2 : Prop :=
  ∀ R d, assumptions R d →
    Nonempty (({x : E | d x = 0} : Set E) ≃ₜ Metric.sphere (0:E) 1) →
    ∃ r : C(shell R d,E), (∀ x, d (r x) = 0) ∧
      (∀ x : shell R d, d x = 0 → r x = x)

theorem main : H1 → H2 → OMA.R_mo_397934_R1.H1 := by
  intro sphere retract

  have smooth_gradient {d : E → ℝ} (hd : ContDiff ℝ (⊤ : ℕ∞) d) :
      ContDiff ℝ (⊤ : ℕ∞) (gradient d) :=
    (toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
      (hd.fderiv_right (by norm_cast))

  have inner_norm_lt {R : ℝ} {d : E → ℝ} (h : assumptions R d) {x : E} (hx : d x=0) :
      ‖x‖ < R := by
    have hx' : x ∈ {y | d y ≤ 0} := hx.le
    have hb := h.2.2.2.1 hx'
    simpa only [Metric.mem_ball,dist_zero_right] using hb

  have outer_d_pos {R : ℝ} {d : E → ℝ} (h : assumptions R d) {x : E} (hx : ‖x‖=R) :
      0 < d x := by
    by_contra! hnon
    have hb := h.2.2.2.1 (show x ∈ {y | d y ≤ 0} from hnon)
    have hlt : ‖x‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hb
    exact (ne_of_lt hlt) hx

  have cut_inner_nonneg (t : ℝ) : 0 ≤ expNegInvGlue t * t := by
    rcases le_or_gt t 0 with h | h
    · rw [expNegInvGlue.zero_of_nonpos h,zero_mul]
    · exact mul_nonneg (expNegInvGlue.nonneg _) h.le

  have smooth_boundary_gluing {R : ℝ} {d : E → ℝ} (h : assumptions R d)
      {Y : E → E} (hY : ContDiff ℝ (⊤ : ℕ∞) Y) (hn : ∀ x∈shell R d, Y x ≠ 0)
      (hi : ∀ x, d x=0 → 0 < ⟪Y x,gradient d x⟫_ℝ)
      (ho : ∀ x, ‖x‖=R → 0 < ⟪Y x,x⟫_ℝ) :
      ∃ W : E → E, ContDiffOn ℝ (⊤ : ℕ∞) W (shell R d) ∧
        (∀ x ∈ shell R d, W x ≠ 0) ∧
        (∀ x, d x=0 → ∃ c:ℝ, 0<c ∧ W x = c • gradient d x) ∧
        (∀ x, ‖x‖=R → ∃ c:ℝ, 0<c ∧ W x = c • x) := by
    let g (x : E) := R^2-‖x‖^2
    let A (x : E) := (d x)^2*(g x)^2
    let B (x : E) := (g x)^2*expNegInvGlue ⟪Y x,gradient d x⟫_ℝ
    let C (x : E) := (d x)^2*expNegInvGlue ⟪Y x,x⟫_ℝ
    let W (x : E) : E := A x • Y x + B x • gradient d x + C x • x
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.sub (contDiff_norm_sq ℝ)
    have hd := h.2.1
    have hgrad := smooth_gradient hd
    have hA : ContDiff ℝ (⊤ : ℕ∞) A := (hd.pow 2).mul (hg.pow 2)
    have hB : ContDiff ℝ (⊤ : ℕ∞) B :=
      (hg.pow 2).mul (expNegInvGlue.contDiff.comp (hY.inner ℝ hgrad))
    have hC : ContDiff ℝ (⊤ : ℕ∞) C :=
      (hd.pow 2).mul (expNegInvGlue.contDiff.comp (hY.inner ℝ contDiff_id))
    have hW : ContDiff ℝ (⊤ : ℕ∞) W :=
      ((hA.smul hY).add (hB.smul hgrad)).add (hC.smul contDiff_id)
    have hIn (x : E) (hx : d x=0) : 0 < B x ∧ W x = B x • gradient d x := by
      have hR : ‖x‖ < R := inner_norm_lt h hx
      have hgx : 0 < g x := by
        apply sub_pos.mpr
        exact pow_lt_pow_left₀ hR (norm_nonneg x) (by decide : (2:ℕ)≠0)
      refine ⟨mul_pos (sq_pos_of_pos hgx) (expNegInvGlue.pos_of_pos (hi x hx)), ?_⟩
      simp [W,A,C,hx]
    have hOut (x : E) (hx : ‖x‖=R) : 0 < C x ∧ W x = C x • x := by
      have hdx : 0 < d x := outer_d_pos h hx
      have hgx : g x=0 := by simp [g,hx]
      refine ⟨mul_pos (sq_pos_of_pos hdx) (expNegInvGlue.pos_of_pos (ho x hx)), ?_⟩
      simp [W,A,B,hgx]
    refine ⟨W,hW.contDiffOn,?_,fun x hx => ⟨B x,(hIn x hx).1,(hIn x hx).2⟩,
      fun x hx => ⟨C x,(hOut x hx).1,(hOut x hx).2⟩⟩
    intro x hx
    by_cases hd0 : d x=0
    · rw [(hIn x hd0).2]
      exact smul_ne_zero (hIn x hd0).1.ne' (h.2.2.1 x hd0)
    by_cases hR : ‖x‖=R
    · rw [(hOut x hR).2]
      exact smul_ne_zero (hOut x hR).1.ne' (norm_pos_iff.mp (hR ▸ h.1))
    have hgx : 0 < g x := by
      apply sub_pos.mpr
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx.2 hR) (norm_nonneg x) (by decide : (2:ℕ)≠0)
    have hAx : 0 < A x := mul_pos (sq_pos_of_ne_zero hd0) (sq_pos_of_pos hgx)
    have hself : 0 < ⟪Y x,Y x⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (hn x hx))
    have hB' : 0 ≤ B x * ⟪Y x,gradient d x⟫_ℝ := by
      dsimp only [B]
      rw [mul_assoc]
      exact mul_nonneg (sq_nonneg _) (cut_inner_nonneg _)
    have hC' : 0 ≤ C x * ⟪Y x,x⟫_ℝ := by
      dsimp only [C]
      rw [mul_assoc]
      exact mul_nonneg (sq_nonneg _) (cut_inner_nonneg _)
    have hpos : 0 < ⟪Y x,W x⟫_ℝ := by
      dsimp only [W]
      simp only [inner_add_right,real_inner_smul_right]
      have hprod := mul_pos hAx hself
      linarith
    intro hzero
    rw [hzero,inner_zero_right] at hpos
    exact (lt_irrefl 0) hpos

  have closed_shell {R : ℝ} {d : E → ℝ} (hd : Continuous d) :
      IsClosed (shell R d) :=
    (isClosed_le continuous_const hd).inter (isClosed_le continuous_norm continuous_const)

  have boundary_margins {K : Set E} (hk : IsCompact K) {Y N : E → E}
      (hY : Continuous Y) (hN : Continuous N)
      (hp : ∀ x∈K, 0 < ⟪Y x,N x⟫_ℝ) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ Z : E → E, (∀ x, dist (Z x) (Y x) < ε) →
        ∀ x∈K, 0 < ⟪Z x,N x⟫_ℝ := by
    let margin (x : E) := ⟪Y x,N x⟫_ℝ/(1+‖N x‖)
    have hmargin : Continuous margin := by
      exact (hY.inner hN).div (continuous_const.add hN.norm) (fun x => by positivity)
    obtain ⟨ε,hε,hεK⟩ := hk.exists_forall_le' hmargin.continuousOn
      (fun x hx => div_pos (hp x hx) (by positivity))
    refine ⟨ε,hε,?_⟩
    intro Z hZ x hx
    have hb : ε*(1+‖N x‖) ≤ ⟪Y x,N x⟫_ℝ :=
      (le_div_iff₀ (by positivity)).mp (hεK x hx)
    have hc : ‖Z x-Y x‖ ≤ ε := by rw [← dist_eq_norm]; exact (hZ x).le
    have hmul := mul_le_mul_of_nonneg_right hc (norm_nonneg (N x))
    have herr := neg_le_of_abs_le (abs_real_inner_le_norm (Z x-Y x) (N x))
    rw [inner_sub_left] at herr
    rw [mul_add,mul_one] at hb
    linarith

  have continuous_to_smooth {R : ℝ} {d : E → ℝ} (h : assumptions R d)
      {Y : E → E} (hY : Continuous Y) (hn : ∀ x∈shell R d, Y x ≠ 0)
      (hi : ∀ x, d x=0 → 0 < ⟪Y x,gradient d x⟫_ℝ)
      (ho : ∀ x, ‖x‖=R → 0 < ⟪Y x,x⟫_ℝ) :
      ∃ Z : E → E, ContDiff ℝ (⊤ : ℕ∞) Z ∧ (∀ x ∈ shell R d, Z x ≠ 0) ∧
        (∀ x, d x=0 → 0 < ⟪Z x,gradient d x⟫_ℝ) ∧
        (∀ x, ‖x‖=R → 0 < ⟪Z x,x⟫_ℝ) := by
    have hd := h.2.1.continuous
    have hcShell : IsCompact (shell R d) :=
      (isCompact_closedBall (0:E) R).of_isClosed_subset (closed_shell hd)
        (fun x hx => by simpa only [Metric.mem_closedBall,dist_zero_right] using hx.2)
    have hcInner : IsCompact {x | d x=0} :=
      hcShell.of_isClosed_subset (isClosed_eq hd continuous_const)
        (fun x hx => ⟨hx.ge,(inner_norm_lt h hx).le⟩)
    have hcOuter : IsCompact {x : E | ‖x‖=R} := by
      simpa only [Metric.sphere,dist_zero_right] using (isCompact_sphere (0:E) R)
    obtain ⟨s,hs,hsg⟩ := hcShell.exists_forall_le' hY.norm.continuousOn
      (fun x hx => norm_pos_iff.mpr (hn x hx))
    obtain ⟨u,hu,hug⟩ := boundary_margins hcInner hY (smooth_gradient h.2.1).continuous hi
    obtain ⟨v,hv,hvg⟩ := boundary_margins hcOuter hY continuous_id ho
    let ε := min s (min u v)
    have hε : 0 < ε := lt_min hs (lt_min hu hv)
    obtain ⟨Z,hZ,herr,_⟩ := Continuous.exists_contDiff_approx ⊤ hY
      (ε := fun _ => ε) continuous_const (fun _ => hε)
    refine ⟨Z,hZ,?_,?_,?_⟩
    · intro x hx hzero
      have hl := (herr x).trans_le (min_le_left s (min u v))
      rw [hzero,dist_zero_left] at hl
      exact (hsg x hx).not_gt hl
    · exact hug Z (fun x => (herr x).trans_le
        ((min_le_right s (min u v)).trans (min_le_left u v)))
    · exact hvg Z (fun x => (herr x).trans_le
        ((min_le_right s (min u v)).trans (min_le_right u v)))

  have unit_pairing_pos {v : E} (hv : v ≠ 0) : 0 < ⟪unit v,v⟫_ℝ := by
    rw [unit,real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv)) (sq_pos_of_pos (norm_pos_iff.mpr hv))

  have uniform_inward {R : ℝ} {d : E → ℝ} (h : assumptions R d) :
      ∃ τ : ℝ, 0 < τ ∧ ∀ x, d x=0 → d (x-τ • gradient d x) < 0 := by
    have hd := h.2.1
    have hg := (smooth_gradient hd).continuous
    let K : Set E := {x | d x=0}
    have hK : IsCompact K :=
      (isCompact_closedBall (0:E) R).of_isClosed_subset
        (isClosed_eq hd.continuous continuous_const)
        (fun x hx => by
          simpa only [Metric.mem_closedBall,dist_zero_right] using (inner_norm_lt h hx).le)
    let G (p : E × ℝ) :=
      ⟪gradient d (p.1-p.2 • gradient d p.1),gradient d p.1⟫_ℝ
    have hG : Continuous G :=
      (hg.comp (continuous_fst.sub (continuous_snd.smul (hg.comp continuous_fst)))).inner
        (hg.comp continuous_fst)
    let U : Set (E × ℝ) := {p | 0 < G p}
    have hU : IsOpen U := isOpen_lt continuous_const hG
    have hz : K ×ˢ ({0} : Set ℝ) ⊆ U := by
      rintro ⟨x,t⟩ ht
      obtain ⟨hx,rfl⟩ := ht
      change 0 < ⟪gradient d (x-(0:ℝ) • gradient d x),gradient d x⟫_ℝ
      rw [zero_smul,sub_zero,real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (h.2.2.1 x hx))
    obtain ⟨V,W,_,hWo,hKV,h0W,hVW⟩ := generalized_tube_lemma hK isCompact_singleton hU hz
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hWo 0 (h0W rfl)
    let τ := ε/2
    have hτ : 0 < τ := by positivity
    refine ⟨τ,hτ,?_⟩
    intro x hx
    let line (t : ℝ) := x-t • gradient d x
    have hline : Continuous line := continuous_const.sub (continuous_id.smul continuous_const)
    have hder (t : ℝ) : HasDerivAt (d ∘ line)
        (-⟪gradient d (line t),gradient d x⟫_ℝ) t := by
      have ht : HasDerivAt line (-gradient d x) t := by
        simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (gradient d x)).const_sub x
      have hdx := (hd.differentiable (by simp) (line t)).hasFDerivAt
      have hcomp := (hdx.comp_hasDerivAt t ht)
      rw [← toDual_gradient, map_neg] at hcomp
      simpa only [toDual_apply_apply] using hcomp
    have hanti : StrictAntiOn (d ∘ line) (Set.Icc 0 τ) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 τ) (hd.continuous.comp hline).continuousOn
      intro t ht
      have htt := interior_subset ht
      have hbt : t ∈ Metric.ball (0:ℝ) ε := by
        rw [Metric.mem_ball,Real.dist_eq, sub_zero,abs_of_nonneg htt.1]
        dsimp [τ] at htt
        linarith [htt.2]
      have hpos := hVW (show (x,t) ∈ V ×ˢ W from ⟨hKV hx,hball hbt⟩)
      rw [(hder t).deriv]
      exact neg_lt_zero.mpr hpos
    have hlt := hanti (show (0:ℝ) ∈ Set.Icc 0 τ from ⟨le_rfl,hτ.le⟩)
      (show τ ∈ Set.Icc 0 τ from ⟨hτ.le,le_rfl⟩) hτ
    simpa only [Function.comp_apply,line,zero_smul,sub_zero,hx] using hlt

  have from_retraction {R : ℝ} {d : E → ℝ} (h : assumptions R d)
      (r : C(shell R d,E)) (hr : ∀ x, d (r x)=0)
      (hfix : ∀ x : shell R d, d x=0 → r x=x) :
      ∃ W : E → E, ContDiffOn ℝ (⊤ : ℕ∞) W (shell R d) ∧
        (∀ x ∈ shell R d, W x ≠ 0) ∧
        (∀ x, d x=0 → ∃ c:ℝ, 0<c ∧ W x = c • gradient d x) ∧
        (∀ x, ‖x‖=R → ∃ c:ℝ, 0<c ∧ W x = c • x) := by
    obtain ⟨τ,hτ,hinner⟩ := uniform_inward h
    let anchor (x : shell R d) := r x-τ • gradient d (r x)
    have ha (x : shell R d) : d (anchor x) < 0 := hinner _ (hr x)
    have hgrad : Continuous (fun x : shell R d => gradient d (r x)) :=
      (smooth_gradient h.2.1).continuous.comp r.continuous
    have hsmul : Continuous (fun x : shell R d => τ • gradient d (r x)) :=
      (continuous_const (y := τ)).smul hgrad
    let f : C(shell R d,E) := ⟨fun x => (x:E)-anchor x,
      continuous_subtype_val.sub (r.continuous.sub hsmul)⟩
    let : TietzeExtension E := TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
    obtain ⟨Y,hY⟩ := f.exists_restrict_eq (closed_shell h.2.1.continuous)
    have hYe (x : shell R d) : Y (x:E) = (x:E)-anchor x :=
      congrArg (fun F : C(shell R d,E) => F x) hY
    have hyn (x : E) (hx : x∈shell R d) : Y x≠0 := by
      let xs : shell R d := ⟨x,hx⟩
      change Y (xs:E)≠0
      rw [hYe]
      intro hzero
      have he := sub_eq_zero.mp hzero
      have hneg : d (xs:E) < 0 := by rw [he]; exact ha xs
      exact (not_lt_of_ge hx.1) hneg
    have hyi (x : E) (hx : d x=0) : 0 < ⟪Y x,gradient d x⟫_ℝ := by
      let xs : shell R d := ⟨x,hx.ge,(inner_norm_lt h hx).le⟩
      change 0 < ⟪Y (xs:E),gradient d (xs:E)⟫_ℝ
      rw [hYe]
      dsimp only [anchor]
      rw [hfix xs hx,sub_sub_cancel,real_inner_smul_left,real_inner_self_eq_norm_sq]
      exact mul_pos hτ (sq_pos_of_pos (norm_pos_iff.mpr (h.2.2.1 x hx)))
    have hyo (x : E) (hx : ‖x‖=R) : 0 < ⟪Y x,x⟫_ℝ := by
      let xs : shell R d := ⟨x,(outer_d_pos h hx).le,hx.le⟩
      have haR : ‖anchor xs‖ < R := by
        have hm := h.2.2.2.1 (show anchor xs ∈ {x | d x≤0} from (ha xs).le)
        simpa only [Metric.mem_ball,dist_zero_right] using hm
      change 0 < ⟪Y (xs:E),x⟫_ℝ
      rw [hYe,inner_sub_left]
      change 0 < ⟪x,x⟫_ℝ - ⟪anchor xs,x⟫_ℝ
      rw [real_inner_self_eq_norm_sq]
      have hbound : ⟪anchor xs,x⟫_ℝ ≤ ‖anchor xs‖*‖x‖ := real_inner_le_norm _ _
      have hstrict : ‖anchor xs‖*‖x‖ < ‖x‖^2 := by
        rw [hx,pow_two]
        exact mul_lt_mul_of_pos_right haR h.1
      exact sub_pos.mpr (hbound.trans_lt hstrict)
    obtain ⟨Z,hZ,hZn,hZi,hZo⟩ := continuous_to_smooth h Y.continuous hyn hyi hyo
    exact smooth_boundary_gluing h hZ hZn hZi hZo

  intro R d h
  obtain ⟨r,hr,hfix⟩ := retract R d h (sphere R d h)
  exact from_retraction h r hr hfix

end OMA.R_mo_397934_R1_H1_R1

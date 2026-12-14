import OMAStatements.S_mo_335807
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
Boundary reduction for the Green function. Inside a finite upper box the
series is dominated. A jump on the finite domain forces higher fixed levels
of strictly extendible weights to accumulate. On such levels the excess
mass escapes even a moving cutoff at inverse log-perturbation scale.
-/
namespace OMA.R_mo_335807_R1
open OMA.S_mo_335807
section
open scoped Classical
open Filter Topology Set
variable {G : Type} [Group G] {S : Finset G}

lemma coeff_cont (S : Finset G) (n : ℕ) :
    Continuous (fun w : S → ℝ => convPowAtOne w n) := by
  unfold convPowAtOne
  apply continuous_finsetSum
  intro f _
  split
  · exact continuous_finsetProd _ fun i _ => continuous_apply _
  · exact continuous_const

lemma coeff_nonneg {w : S → ℝ} (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    0 ≤ convPowAtOne w n := by
  apply Finset.sum_nonneg
  intro f _
  split
  · exact Finset.prod_nonneg fun _ _ => hw _
  · exact le_rfl

lemma coeff_mono {w v : S → ℝ} (hw : ∀ i, 0 ≤ w i) (le : w ≤ v) (n : ℕ) :
    convPowAtOne w n ≤ convPowAtOne v n := by
  apply Finset.sum_le_sum
  intro f _
  split
  · exact Finset.prod_le_prod (fun _ _ => hw _) fun _ _ => le _
  · exact le_rfl

lemma green_mono {w v : S → ℝ} (hw : ∀ i, 0 ≤ w i) (le : w ≤ v) :
    green w ≤ green v :=
  ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (coeff_mono hw le n)

lemma coeff_sum {w : S → ℝ} (hw : ∀ i, 0 ≤ w i) (fin : green w ≠ ⊤) :
    Summable (convPowAtOne w) := by
  have h := ENNReal.summable_toReal (f := fun n => ENNReal.ofReal (convPowAtOne w n)) fin
  simpa only [ENNReal.toReal_ofReal (coeff_nonneg hw _)] using h

lemma green_eq {w : S → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (green w).toReal = ∑' n, convPowAtOne w n := by
  unfold green
  rw [ENNReal.tsum_toReal_eq (fun n => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun n => ENNReal.toReal_ofReal (coeff_nonneg hw n)

theorem green_box {v : S → ℝ} (hv : ∀ i, 0 ≤ v i) (fin : green v ≠ ⊤) :
    ContinuousOn (fun w : S → ℝ => (green w).toReal) (Icc 0 v) := by
  have h : ContinuousOn (fun w : S → ℝ => ∑' n, convPowAtOne w n) (Icc 0 v) := by
    apply continuousOn_tsum (u := convPowAtOne v) (fun n => (coeff_cont S n).continuousOn)
      (coeff_sum hv fin)
    intro n w hw
    have pos : ∀ i, 0 ≤ w i := hw.1
    rw [Real.norm_of_nonneg (coeff_nonneg pos n)]
    exact coeff_mono pos hw.2 n
  exact h.congr (fun w hw => green_eq hw.1)
lemma below {x y : S → ℝ} (hx : ∀ i, 0 ≤ x i) (le : x ≤ y)
    (fy : green y ≠ ⊤) :
    green x ≠ ⊤ ∧ (green x).toReal ≤ (green y).toReal := by
  have h := green_mono hx le
  have fx := ne_of_lt (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr fy))
  exact ⟨fx, (ENNReal.toReal_le_toReal fx fy).mpr h⟩

lemma green_lower {w : S → ℝ} (hw : ∀ i, 0 < w i) (fw : green w ≠ ⊤)
    (c : ℝ) (hc : c < (green w).toReal) :
    ∀ᶠ v in 𝓝 w, green v ≠ ⊤ → c < (green v).toReal := by
  let m := fun v : S → ℝ => (v ⊓ w)
  have nz : ∀ᶠ v in 𝓝 w, ∀ i, 0 < v i :=
    eventually_all.mpr (fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hw i)))
  have lim : Tendsto m (𝓝 w) (𝓝[Icc 0 w] w) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hm : Continuous m := continuous_pi fun i => (continuous_apply i).min continuous_const
      simpa [m] using hm.tendsto w
    · filter_upwards [nz] with v hv
      exact ⟨le_inf (fun i => (hv i).le) (fun i => (hw i).le),inf_le_right⟩
  have near := (green_box (fun i => (hw i).le) fw w
    ⟨fun i => (hw i).le,le_rfl⟩).tendsto.comp lim
  filter_upwards [nz,near.eventually (lt_mem_nhds hc)] with v hv h fv
  have pos : ∀ i, 0 ≤ m v i := fun i => le_inf (hv i).le (hw i).le
  exact lt_of_lt_of_le h (below pos inf_le_left fv).2

lemma inside {w u : S → ℝ} (hw : ∀ i, 0 < w i)
    (lt : ∀ i, w i < u i) (fu : green u ≠ ⊤) :
    ContinuousAt (fun v : S → ℝ => (green v).toReal) w := by
  apply (green_box (fun i => (lt_trans (hw i) (lt i)).le) fu w
    ⟨fun i => (hw i).le,fun i => (lt i).le⟩).continuousAt
  have h : ∀ᶠ v in 𝓝 w, ∀ i, v i ∈ Ioo 0 (u i) :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (Ioo_mem_nhds (hw i) (lt i))
  filter_upwards [h] with v hv
  exact ⟨fun i => (hv i).1.le,fun i => (hv i).2.le⟩
lemma lower_point {v : S → ℝ} (hv : ∀ i, 0 < v i) (fv : green v ≠ ⊤)
    {c : ℝ} (hc : c < (green v).toReal) {U : Set (S → ℝ)} (hu : U ∈ 𝓝 v) :
    ∃ u ∈ U, (∀ i, 0 < u i) ∧ (∀ i, u i < v i) ∧
      green u ≠ ⊤ ∧ c < (green u).toReal := by
  let f := fun t : ℝ => fun i => v i - t
  have lim : Tendsto f (𝓝[>] 0) (𝓝 v) := by
    have h : Continuous f := continuous_pi fun i => continuous_const.sub continuous_id
    simpa [f] using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have pos : ∀ᶠ u in 𝓝 v, ∀ i, 0 < u i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hv i))
  obtain ⟨t,ht,tu,tp,tc⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (lim.eventually ((eventually_mem_set.mpr hu).and (pos.and (green_lower hv fv c hc))))).exists
  have less (i) : f t i < v i := sub_lt_self _ ht
  have fin := (below (fun i => (tp i).le) (fun i => (less i).le) fv).1
  exact ⟨f t,tu,tp,less,fin,tc fin⟩

theorem level_approach {w : S → ℝ} (hw : ∀ i, 0 < w i) (fw : green w ≠ ⊤)
    (c : ℝ) (hc : (green w).toReal < c)
    (high : ∃ᶠ v in 𝓝 w, (∀ i, 0 < v i) ∧ green v ≠ ⊤ ∧ c < (green v).toReal) :
    w ∈ closure {x : S → ℝ | (∀ i, 0 < x i) ∧ (green x).toReal = c ∧
      ∃ v : S → ℝ, (∀ i, x i < v i) ∧ green v ≠ ⊤} := by
  rw [Metric.mem_closure_iff]
  intro ε he
  let m (v : S → ℝ) := v ⊓ w
  have cm : Continuous m := continuous_pi fun i => (continuous_apply i).min continuous_const
  let U := Metric.ball w ε ∩ m ⁻¹' (Metric.ball w ε)
  have op : IsOpen U := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage cm)
  have near : U ∈ 𝓝 w := op.mem_nhds ⟨Metric.mem_ball_self he,by simp [m,he]⟩
  obtain ⟨v,⟨hv,fv,cv⟩,vu⟩ := (high.and_eventually (eventually_mem_set.mpr near)).exists
  obtain ⟨u,hu,pu,uv,fu,cu⟩ := lower_point hv fv cv (op.mem_nhds vu)
  have pm (i) : 0 < m u i := lt_min (pu i) (hw i)
  have mu : m u ≤ u := inf_le_left
  have le := (below (fun i => (pm i).le) (show m u ≤ w from inf_le_right) fw).2
  have cvx : Convex ℝ (Icc (m u) u ∩ Metric.ball w ε) :=
    (convex_Icc _ _).inter (convex_ball w ε)
  have cont := (green_box (fun i => (pu i).le) fu).mono
    (show Icc (m u) u ∩ Metric.ball w ε ⊆ Icc 0 u from
      fun x hx => ⟨fun i => (pm i).le.trans (hx.1.1 i),hx.1.2⟩)
  obtain ⟨x,hx,eq⟩ := cvx.isPreconnected.intermediate_value
    (show m u ∈ _ from ⟨⟨le_rfl,mu⟩,hu.2⟩) (show u ∈ _ from ⟨⟨mu,le_rfl⟩,hu.1⟩)
    cont (show c ∈ _ from ⟨le.trans hc.le,cu.le⟩)
  exact ⟨x,⟨fun i => (pm i).trans_le (hx.1.1 i),eq,v,
    fun i => (hx.1.2 i).trans_lt (uv i),fv⟩,by rw [dist_comm]; exact hx.2⟩
theorem boundary_test {w : S → ℝ} (hw : ∀ i, 0 < w i) (fw : green w ≠ ⊤)
    (test : (¬∃ v : S → ℝ, (∀ i, w i < v i) ∧ green v ≠ ⊤) →
      ∀ c : ℝ, (green w).toReal < c →
      w ∉ closure {x : S → ℝ | (∀ i, 0 < x i) ∧ (green x).toReal = c ∧
        ∃ v : S → ℝ, (∀ i, x i < v i) ∧ green v ≠ ⊤}) :
    ContinuousWithinAt (fun v : S → ℝ => (green v).toReal)
      {v | (∀ i, 0 < v i) ∧ green v ≠ ⊤} w := by
  by_cases inner : ∃ v : S → ℝ, (∀ i, w i < v i) ∧ green v ≠ ⊤
  · obtain ⟨v,lt,fin⟩ := inner
    exact (inside hw lt fin).continuousWithinAt
  apply tendsto_order.mpr
  constructor
  · intro c hc
    filter_upwards [(green_lower hw fw c hc).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with v hv h
    exact hv h.2
  · intro b hb
    obtain ⟨c,hc,cb⟩ := exists_between hb
    have small : ∀ᶠ v in 𝓝 w, ¬((∀ i, 0 < v i) ∧ green v ≠ ⊤ ∧ c < (green v).toReal) := by
      by_contra h
      exact test inner c hc (level_approach hw fw c hc h)
    filter_upwards [small.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with v h hv
    exact lt_of_le_of_lt (le_of_not_gt (fun gt => h ⟨hv.1,hv.2,gt⟩)) cb
lemma coeff_exp {x w : S → ℝ} {d K : ℝ} (hx : ∀ i, 0 ≤ x i)
    (hw : ∀ i, 0 ≤ w i) (up : ∀ i, x i ≤ Real.exp d * w i)
    (n : ℕ) (short : n*d ≤ K) :
    convPowAtOne x n ≤ Real.exp K * convPowAtOne w n := by
  unfold convPowAtOne
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f _
  split
  · refine (Finset.prod_le_prod (fun i _ => hx (f i))
      (fun i _ => up (f i))).trans ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr short)
      (Finset.prod_nonneg (fun i _ => hw (f i)))
  · simp

theorem short_mass {w : S → ℝ} (hw : ∀ i, 0 < w i) (fw : green w ≠ ⊤)
    (K : ℝ) (hk : 0 ≤ K) (b : ℝ) (hb : (green w).toReal < b) :
    ∀ᶠ x in 𝓝 w, ∀ d : ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ Real.exp d * w i) →
      (∑' n : ℕ, if (n:ℝ)*d ≤ K then convPowAtOne x n else 0) < b := by
  let M (n : ℕ) := Real.exp K * convPowAtOne w n
  let f (n : ℕ) (x : S → ℝ) := min (max 0 (convPowAtOne x n)) (M n)
  have pos := fun i => (hw i).le
  have mn (n) : 0 ≤ M n := mul_nonneg (Real.exp_pos _).le (coeff_nonneg pos n)
  have ms : Summable M := (coeff_sum pos fw).mul_left _
  have nonneg (n x) : 0 ≤ f n x := le_min (le_max_left _ _) (mn n)
  have bound (n x) : ‖f n x‖ ≤ M n := by
    rw [Real.norm_of_nonneg (nonneg n x)]
    exact min_le_right _ _
  have cont : Continuous (fun x => ∑' n, f n x) :=
    continuous_tsum (fun n =>
      (continuous_const.max (coeff_cont S n)).min continuous_const) ms bound
  have eq : (∑' n, f n w) = (green w).toReal := by
    rw [green_eq pos]
    apply tsum_congr
    intro n
    unfold f M
    rw [max_eq_right (coeff_nonneg pos n),min_eq_left]
    exact le_mul_of_one_le_left (coeff_nonneg pos n) (Real.one_le_exp hk)
  rw [← eq] at hb
  filter_upwards [cont.continuousAt.eventually (gt_mem_nhds hb)] with x h
  intro d hx up
  have fs : Summable (fun n => f n x) :=
    Summable.of_norm_bounded ms (fun n => bound n x)
  let g (n : ℕ) := if (n:ℝ)*d ≤ K then convPowAtOne x n else 0
  have gn (n) : 0 ≤ g n := by unfold g; split; exact coeff_nonneg hx n; exact le_rfl
  have gf (n) : g n ≤ f n x := by
    unfold g
    split
    · exact le_min (le_max_right _ _) (coeff_exp hx pos up n (by assumption))
    · exact nonneg n x
  have gs := Summable.of_nonneg_of_le gn gf fs
  exact lt_of_le_of_lt (gs.tsum_le_tsum gf fs) h
lemma tilt (χ : G →* ℝ) (w : S → ℝ) :
    green (fun i : S => χ i * w i) = green w := by
  unfold green
  apply tsum_congr
  intro n
  congr 1
  unfold convPowAtOne
  apply Finset.sum_congr rfl
  intro f _
  split
  · rename_i he
    have hh := congrArg χ he
    rw [map_list_prod,List.map_ofFn,List.prod_ofFn,map_one] at hh
    rw [Finset.prod_mul_distrib]
    change (∏ i, χ (f i)) = 1 at hh
    rw [hh,one_mul]
  · rfl

theorem tail_test {w : S → ℝ} (hw : ∀ i, 0 < w i) (fw : green w ≠ ⊤)
    (test : (¬∃ v : S → ℝ, (∀ i, w i < v i) ∧ green v ≠ ⊤) →
      ∀ c : ℝ, (green w).toReal < c →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 w, (∀ i, 0 < x i) → (green x).toReal = c →
        (∃ v : S → ℝ, (∀ i, x i < v i) ∧ green v ≠ ⊤) →
        ∃ d : ℝ, (∀ i, x i ≤ Real.exp d * w i) ∧
          (∑' n : ℕ, if K < (n:ℝ)*d then convPowAtOne x n else 0) ≤
            (c-(green w).toReal)/2) :
    ContinuousWithinAt (fun v : S → ℝ => (green v).toReal)
      {v | (∀ i, 0 < v i) ∧ green v ≠ ⊤} w := by
  apply boundary_test hw fw
  intro critical c hc cl
  obtain ⟨K,hk,tail⟩ := test critical c hc
  have small := short_mass hw fw K hk ((c+(green w).toReal)/2) (by linarith)
  obtain ⟨x,⟨hx,eq,inside⟩,h1,h2⟩ :=
    (mem_closure_iff_frequently.mp cl |>.and_eventually (tail.and small)).exists
  obtain ⟨d,up,ht⟩ := h1 hx eq inside
  have pos := fun i => (hx i).le
  have hs := h2 d pos up
  obtain ⟨v,hv,fv⟩ := inside
  have fx := (below pos (fun i => (hv i).le) fv).1
  let L (n : ℕ) := if K < (n:ℝ)*d then convPowAtOne x n else 0
  let A (n : ℕ) := if (n:ℝ)*d ≤ K then convPowAtOne x n else 0
  have sl : Summable L := Summable.of_nonneg_of_le
    (fun n => by unfold L; split; exact coeff_nonneg pos n; exact le_rfl)
    (fun n => by unfold L; split; exact le_rfl; exact coeff_nonneg pos n) (coeff_sum pos fx)
  have sa : Summable A := Summable.of_nonneg_of_le
    (fun n => by unfold A; split; exact coeff_nonneg pos n; exact le_rfl)
    (fun n => by unfold A; split; exact le_rfl; exact coeff_nonneg pos n) (coeff_sum pos fx)
  have total : (∑' n, L n) + (∑' n, A n) = c := by
    rw [← sl.tsum_add sa, ← eq, green_eq pos]
    apply tsum_congr
    intro n
    by_cases h : K < (n:ℝ)*d
    · simp [L,A,h,not_le.mpr h]
    · simp [L,A,h,le_of_not_gt h]
  change (∑' n, L n) ≤ _ at ht
  change (∑' n, A n) < _ at hs
  linarith
end

open Filter Topology Set

/-- A local summable return bound at critical probability measures. -/
def H1 : Prop := ∀ (G : Type) [Group G] (S : Finset G),
  Submonoid.closure (S : Set G) = ⊤ →
  ∀ w : S → ℝ, (∀ i, 0 < w i) → green w ≠ ⊤ → (∑ i, w i) = 1 →
  (¬∃ v : S → ℝ, (∀ i, w i < v i) ∧ green v ≠ ⊤) →
  ∃ M : ℕ → ℝ, Summable M ∧ ∀ᶠ x in 𝓝 w, (∀ i, 0 < x i) → green x ≠ ⊤ →
    ∀ n, convPowAtOne x n ≤ M n

/-- Long-loop bound at critical weights admitting no probability tilt.
Only interior weights on an exact level above the base value are tested. -/
def H2 : Prop := ∀ (G : Type) [Group G] (S : Finset G),
  Submonoid.closure (S : Set G) = ⊤ →
  ∀ w : S → ℝ, (∀ i, 0 < w i) → green w ≠ ⊤ →
  (¬∃ χ : G →* ℝ, (∀ g, 0 < χ g) ∧ (∑ i : S, χ i * w i) = 1) →
  (¬∃ v : S → ℝ, (∀ i, w i < v i) ∧ green v ≠ ⊤) →
  ∀ c : ℝ, (green w).toReal < c →
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 w, (∀ i, 0 < x i) → (green x).toReal = c →
    (∃ v : S → ℝ, (∀ i, x i < v i) ∧ green v ≠ ⊤) →
    ∃ d : ℝ, (∀ i, x i ≤ Real.exp d * w i) ∧
      (∑' n : ℕ, if K < (n:ℝ)*d then convPowAtOne x n else 0) ≤
        (c-(green w).toReal)/2

theorem main : H1 → H2 → type_of% @OMA.S_mo_335807.main := by
  intro prob other G inst S gen w hw
  by_cases normal : ∃ χ : G →* ℝ, (∀ g, 0 < χ g) ∧ (∑ i : S, χ i * w i) = 1
  swap
  · exact tail_test hw.1 hw.2 (other G S gen w hw.1 hw.2 normal)
  obtain ⟨χ,hχ,unit⟩ := normal
  let T (x : S → ℝ) := fun i : S => χ i * x i
  let D := {v : S → ℝ | (∀ i, 0 < v i) ∧ green v ≠ ⊤}
  have maps : MapsTo T D D := by
    intro x hx
    exact ⟨fun i => mul_pos (hχ _) (hx.1 i),by unfold T; rw [tilt]; exact hx.2⟩
  have tw := maps (show w ∈ D from hw)
  have atT : ContinuousWithinAt (fun x : S → ℝ => (green x).toReal) D (T w) := by
    by_cases extend : ∃ v : S → ℝ, (∀ i, T w i < v i) ∧ green v ≠ ⊤
    · obtain ⟨v,lt,fv⟩ := extend
      exact (inside tw.1 lt fv).continuousWithinAt
    obtain ⟨M,ms,hM⟩ := prob G S gen (T w) tw.1 tw.2 unit extend
    obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp hM
    have series : ContinuousOn (fun x : S → ℝ => ∑' n, convPowAtOne x n) (U ∩ D) := by
      apply continuousOn_tsum (u := M) (fun n => (coeff_cont S n).continuousOn) ms
      intro n x hx
      rw [Real.norm_of_nonneg (coeff_nonneg (fun i => (hx.2.1 i).le) n)]
      exact sub hx.1 hx.2.1 hx.2.2 n
    have cont : ContinuousOn (fun x : S → ℝ => (green x).toReal) (D ∩ U) := by
      rw [inter_comm]
      exact series.congr (fun x hx => green_eq (fun i => (hx.2.1 i).le))
    exact (cont (T w) ⟨tw,mem⟩).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (op.mem_nhds mem)))
  have hT : Continuous T := continuous_pi fun i => continuous_const.mul (continuous_apply i)
  have eq : (fun x : S → ℝ => (green x).toReal) =
      (fun x : S → ℝ => (green x).toReal) ∘ T := by
    funext x
    simp only [Function.comp_apply,T,tilt]
  change ContinuousWithinAt (fun x : S → ℝ => (green x).toReal) D w
  rw [eq]
  exact atT.comp hT.continuousAt.continuousWithinAt maps

end OMA.R_mo_335807_R1

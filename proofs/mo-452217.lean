import OMAStatements.S_mo_452217

-- Crux:
-- ∀ p : H × H, p ∈ genGraph → ∀ n : ℕ,
--   2 * value p.1 (leaf n) - value p.1 a - value p.1 b = p.2.2.2 n.
-- In particular, ∀ p : H × H, p ∈ genGraph →
--   Tendsto (fun n : ℕ => value p.1 (leaf n)) atTop
--     (𝓝 ((value p.1 a + value p.1 b) / 2)).

open Filter Set MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace BigOperators Interval

namespace OMA.S_mo_452217

noncomputable section

private theorem qpos (n : ℕ) : 0 < q n := by unfold q; positivity

private theorem qle (n : ℕ) : q n ≤ 1 := by
  unfold q
  exact pow_le_one₀ (by norm_num) (by norm_num)

@[simp] private theorem value_a (u : H) : value u a = u.1 := rfl
@[simp] private theorem value_b (u : H) : value u b = u.2.1 := rfl
@[simp] private theorem value_leaf (u : H) (n : ℕ) :
    value u (leaf n) = u.2.2 n / q n ^ 2 := rfl

private theorem xcases {P : X → Prop} (ha : P a) (hb : P b) (hl : ∀ n, P (leaf n)) :
    ∀ x, P x :=
  OnePoint.rec ha (fun n => Nat.casesOn n hb hl)

private theorem mem2 {s : ℕ → ℝ} : Memℓp s 2 ↔ Summable (fun n => s n ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs]

private theorem q_mem : Memℓp q 2 := by
  apply mem2.mpr
  refine (summable_geometric_of_norm_lt_one (x := (1 / 2 : ℝ) ^ 2) (by norm_num)).congr ?_
  intro n
  unfold q
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private def Q : S := ⟨q, q_mem⟩

private theorem mem_of_le {f g : ℕ → ℝ} (hg : Memℓp g 2)
    (h : ∀ n, |f n| ≤ |g n|) : Memℓp f 2 := by
  apply mem2.mpr
  refine (mem2.mp hg).of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h n) 2

private def leafTest (n : ℕ) : F := by
  refine ⟨((0, 0, lp.single 2 n (q n)), lp.single 2 n 1, lp.single 2 n 1), ?_⟩
  constructor <;> intro k <;> simp only [edge, value_a, value_b, value_leaf, sub_zero]
  all_goals
    by_cases h : k = n
    · subst k
      simp [lp.single_apply, Pi.single_apply, (qpos n).ne', pow_two, field]
    · simp [lp.single_apply, Pi.single_apply, h, Ne.symm h]

private theorem leaf_generator (p : H × H) (hp : p ∈ genGraph) (n : ℕ) :
    2 * value p.1 (leaf n) - value p.1 a - value p.1 b = p.2.2.2 n := by
  obtain ⟨u, hu, h⟩ := hp
  have he := h (leafTest n)
  change ⟪u.1.2.1, lp.single 2 n (1 : ℝ)⟫ + ⟪u.1.2.2, lp.single 2 n (1 : ℝ)⟫ =
    p.2.1 * 0 + p.2.2.1 * 0 + ⟪p.2.2.2, lp.single 2 n (q n)⟫ at he
  rw [lp.inner_single_right, lp.inner_single_right, lp.inner_single_right,
    u.2.1 n, u.2.2 n, hu] at he
  simp only [Real.inner_apply, one_mul, mul_one, mul_zero, zero_add, edge] at he
  apply mul_left_cancel₀ (qpos n).ne'
  linear_combination he

private theorem leaf_limit (p : H × H) (hp : p ∈ genGraph) :
    Tendsto (fun n => value p.1 (leaf n)) atTop (𝓝 ((value p.1 a + value p.1 b) / 2)) := by
  have hm := (mem2.mp (lp.memℓp p.2.2.2)).tendsto_atTop_zero
  have hz : Tendsto (fun n => p.2.2.2 n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hm
  have ht := (hz.add_const (value p.1 a + value p.1 b)).div_const 2
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  rw [← leaf_generator p hp]
  ring

private theorem dom_limit {u : H} (hu : u ∈ dom) :
    Tendsto (fun n => value u (leaf n)) atTop (𝓝 ((value u a + value u b) / 2)) := by
  obtain ⟨p, hp, rfl⟩ := hu
  exact leaf_limit p hp

private theorem square_hubs {u z : H} (hu : u ∈ dom) (hz : z ∈ dom) (hm : mul u u z) :
    u.1 = u.2.1 := by
  have h := tendsto_nhds_unique (dom_limit hz)
    (((dom_limit hu).mul (dom_limit hu)).congr fun n => (hm (leaf n)).symm)
  rw [hm a, hm b, value_a, value_b] at h
  nlinarith [sq_nonneg (u.1 - u.2.1)]

private def witness : F := by
  refine ⟨((2, 0, ⟨fun n => q n ^ 2, ?_⟩), -Q, Q), ?_⟩
  · exact mem_of_le q_mem fun n => by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_pos (qpos n)]
      nlinarith [mul_nonneg (qpos n).le (sub_nonneg.mpr (qle n))]
  constructor <;> intro n <;>
    simp [Q, value_leaf, edge, (qpos n).ne', lp.coeFn_neg, Pi.neg_apply] <;> ring <;> rfl

private theorem witness_gen :
    (witness.1.1, (⟪Q, Q⟫, -⟪Q, Q⟫, 0)) ∈ genGraph := by
  refine ⟨witness, rfl, fun v => ?_⟩
  have he : v.1.2.2 - v.1.2.1 = (v.1.1.1 - v.1.1.2.1) • Q := by
    apply lp.ext
    funext n
    change v.1.2.2 n - v.1.2.1 n = (v.1.1.1 - v.1.1.2.1) * q n
    rw [v.2.1, v.2.2]
    simp only [edge, value_a, value_b]
    ring
  calc
    energy witness v = ⟪Q, v.1.2.2 - v.1.2.1⟫ := by
      change ⟪-Q, v.1.2.1⟫ + ⟪Q, v.1.2.2⟫ = _
      rw [inner_neg_left, inner_sub_right]
      ring
    _ = _ := by rw [he, real_inner_smul_right]; simp [l2Inner]; ring

private theorem witness_dom : witness.1.1 ∈ dom :=
  ⟨_, witness_gen, rfl⟩

private theorem witness_bounded : bounded witness.1.1 := by
  refine ⟨2, xcases ?_ ?_ (fun n => ?_)⟩
  · norm_num [witness]
  · norm_num [witness]
  · change |q n ^ 2 / q n ^ 2| ≤ 2
    rw [div_self (pow_ne_zero _ (qpos n).ne')]
    norm_num

private theorem nonalgebra : ¬ Algebra {u ∈ dom | bounded u} := by
  intro h
  obtain ⟨z, hz, hm⟩ := h _ ⟨witness_dom, witness_bounded⟩ _ ⟨witness_dom, witness_bounded⟩
  have he := square_hubs witness_dom hz.1 hm
  norm_num [witness] at he

private theorem no_core : ¬ ∃ C : Set H, Algebra C ∧ Core C := by
  rintro ⟨C, hA, hC⟩
  have hclosed : IsClosed {p : H × H | p.1.1 = p.1.2.1} :=
    isClosed_eq (continuous_fst.fst) (continuous_fst.snd.fst)
  have hsub : {p : H × H | p ∈ genGraph ∧ p.1 ∈ C} ⊆
      {p : H × H | p.1.1 = p.1.2.1} := by
    intro p hp
    obtain ⟨z, hz, hm⟩ := hA _ hp.2 _ hp.2
    exact square_hubs (hC.1 hp.2) (hC.1 hz) hm
  have he := closure_minimal hsub hclosed (hC.2 witness_gen)
  change (2 : ℝ) = 0 at he
  norm_num at he

-- The two hubs and the leaves give the decomposition of sums over X.
private def xEquiv : Unit ⊕ (Unit ⊕ ℕ) ≃ X where
  toFun := Sum.elim (fun _ => a) (Sum.elim (fun _ => b) leaf)
  invFun := OnePoint.rec (Sum.inl ()) (fun n => Nat.casesOn n (Sum.inr (Sum.inl ()))
    (fun k => Sum.inr (Sum.inr k)))
  left_inv := by rintro (⟨⟩ | ⟨⟩ | n) <;> rfl
  right_inv := xcases rfl rfl (fun _ => rfl)

private theorem x_summable {f : X → ℝ} :
    Summable f ↔ Summable (fun n => f (leaf n)) := by
  rw [← xEquiv.summable_iff]
  exact ⟨fun h => h.comp_injective (Sum.inr_injective.comp Sum.inr_injective),
    fun h => Summable.sum (f ∘ xEquiv) (hasSum_unique (fun _ : Unit => f a)).summable
      (Summable.sum (f ∘ xEquiv ∘ Sum.inr)
        (hasSum_unique (fun _ : Unit => f b)).summable h)⟩

private theorem x_tsum (f : X → ℝ) (h : Summable (fun n => f (leaf n))) :
    ∑' x, f x = f a + f b + ∑' n, f (leaf n) := by
  rw [← xEquiv.tsum_eq f]
  rw [Summable.tsum_sum (f := fun t => f (xEquiv t))
    (hasSum_unique (fun _ : Unit => f a)).summable
    (Summable.sum (f ∘ xEquiv ∘ Sum.inr)
      (hasSum_unique (fun _ : Unit => f b)).summable h)]
  rw [Summable.tsum_sum (f := fun t => f (xEquiv (Sum.inr t)))
    (hasSum_unique (fun _ : Unit => f b)).summable h]
  simp [xEquiv, add_assoc]

private theorem q_tendsto : Tendsto q atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)

private theorem embed_x : ∃ e : X → ℝ, Continuous e ∧ Function.Injective e := by
  let e : X → ℝ := OnePoint.rec 0 q
  refine ⟨e, (OnePoint.continuous_iff_from_nat e).mpr q_tendsto, ?_⟩
  intro x y
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · intro; rfl
  · exact fun h => ((qpos _).ne' h.symm).elim
  · exact fun h => ((qpos _).ne' h).elim
  · rename_i i j
    intro h
    congr 1
    refine StrictAnti.injective (f := q) (fun m n hmn => ?_) h
    exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn

@[simp] private theorem mass_a : mass a = 1 := rfl
@[simp] private theorem mass_b : mass b = 1 := rfl
@[simp] private theorem mass_leaf (n : ℕ) : mass (leaf n) = q n ^ 4 := rfl

private theorem mass_pos : ∀ x, 0 < mass x :=
  xcases (by simp) (by simp) (fun n => by rw [mass_leaf]; exact pow_pos (qpos n) _)

private theorem mass_sum : Summable mass := by
  apply x_summable.mpr
  simp only [mass_leaf]
  refine (mem2.mp q_mem).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have h := pow_le_one₀ (qpos n).le (qle n) (n := 2)
  nlinarith [sq_nonneg (q n), mul_nonneg (sq_nonneg (q n)) (sub_nonneg.mpr h)]

private theorem repH (f : X → ℝ) :
    Summable (fun x => mass x * f x ^ 2) ↔ ∃ u : H, value u = f := by
  have he (n : ℕ) : (q n ^ 2 * f (leaf n)) ^ 2 = mass (leaf n) * f (leaf n) ^ 2 := by
    rw [mass_leaf]
    ring
  rw [x_summable, show (fun n => mass (leaf n) * f (leaf n) ^ 2) =
    (fun n => (q n ^ 2 * f (leaf n)) ^ 2) from funext fun n => (he n).symm, ← mem2]
  constructor
  · intro h
    refine ⟨(f a, f b, ⟨_, h⟩), funext (xcases rfl rfl (fun n => ?_))⟩
    change (q n ^ 2 * f (leaf n)) / q n ^ 2 = _
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (qpos n).ne')
  · rintro ⟨u, rfl⟩
    convert lp.memℓp u.2.2 using 1
    funext n
    rw [value_leaf, mul_div_cancel₀ _ (pow_ne_zero _ (qpos n).ne')]

private theorem innerH (u v : H) :
    l2Inner u v = ∑' x, mass x * value u x * value v x := by
  have h (n : ℕ) : mass (leaf n) * value u (leaf n) * value v (leaf n) =
      u.2.2 n * v.2.2 n := by
    simp only [mass_leaf, value_leaf]
    field_simp [(qpos n).ne']
    <;> ring
  rw [x_tsum _ ((lp.summable_inner (𝕜 := ℝ) u.2.2 v.2.2).congr
    fun n => by rw [h, Real.inner_apply])]
  simp only [l2Inner, mass_a, mass_b, value_a, value_b, one_mul, h,
    lp.inner_eq_tsum, Real.inner_apply]

private theorem value_add (u v : H) (x : X) :
    value (u + v) x = value u x + value v x :=
  xcases (P := fun x => value (u + v) x = value u x + value v x) rfl rfl
    (fun n => by
      change (u.2.2 n + v.2.2 n) / q n ^ 2 = _
      rw [add_div, value_leaf, value_leaf]) x

private theorem value_smul (r : ℝ) (u : H) (x : X) :
    value (r • u) x = r * value u x :=
  xcases (P := fun x => value (r • u) x = r * value u x) rfl rfl
    (fun n => by
      change (r * u.2.2 n) / q n ^ 2 = _
      rw [mul_div_assoc, value_leaf]) x

private theorem graph_submodule : ∃ V : Submodule ℝ Ambient, (V : Set Ambient) = formGraph := by
  refine ⟨{ carrier := formGraph, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }, rfl⟩
  · intro u v hu hv
    have hu' : (∀ n, u.2.1 n = edge a u.1 n) ∧ (∀ n, u.2.2 n = edge b u.1 n) := hu
    have hv' : (∀ n, v.2.1 n = edge a v.1 n) ∧ (∀ n, v.2.2 n = edge b v.1 n) := hv
    constructor
    · intro n
      change u.2.1 n + v.2.1 n = edge a (u.1 + v.1) n
      rw [hu'.1, hv'.1]
      simp only [edge, value_add]
      ring
    · intro n
      change u.2.2 n + v.2.2 n = edge b (u.1 + v.1) n
      rw [hu'.2, hv'.2]
      simp only [edge, value_add]
      ring
  · constructor <;> intro n <;> simp [edge, value_leaf]
  · intro r u hu
    have hu' : (∀ n, u.2.1 n = edge a u.1 n) ∧ (∀ n, u.2.2 n = edge b u.1 n) := hu
    constructor
    · intro n
      change r * u.2.1 n = edge a (r • u.1) n
      rw [hu'.1]
      simp only [edge, value_smul]
      ring
    · intro n
      change r * u.2.2 n = edge b (r • u.1) n
      rw [hu'.2]
      simp only [edge, value_smul]
      ring

private theorem eval_cont (n : ℕ) : Continuous (fun u : S => u n) := by
  apply (show LipschitzWith 1 (fun u : S => u n) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, lp.coeFn_sub, Pi.sub_apply] using
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (u - v) n

private theorem cont_value (x : X) : Continuous (fun u : H => value u x) := by
  apply xcases (P := fun x => Continuous (fun u : H => value u x)) ?_ ?_ ?_ x
  · exact continuous_fst
  · exact continuous_snd.fst
  · intro n
    exact ((eval_cont n).comp continuous_snd.snd).div_const _

private theorem cont_edge (h : X) (n : ℕ) : Continuous (fun u : H => edge h u n) :=
  continuous_const.mul ((cont_value _).sub (cont_value _))

private theorem graph_closed : IsClosed formGraph := by
  have he : formGraph =
      (⋂ n, {p : Ambient | p.2.1 n = edge a p.1 n}) ∩
      (⋂ n, {p : Ambient | p.2.2 n = edge b p.1 n}) := by
    ext p
    simp [formGraph]
  rw [he]
  exact (isClosed_iInter fun n => isClosed_eq ((eval_cont n).comp continuous_snd.fst)
    ((cont_edge a n).comp continuous_fst)).inter
      (isClosed_iInter fun n => isClosed_eq ((eval_cont n).comp continuous_snd.snd)
        ((cont_edge b n).comp continuous_fst))

private theorem energy_nonneg (u : F) : 0 ≤ energy u u :=
  add_nonneg real_inner_self_nonneg real_inner_self_nonneg

-- The a-edge coordinate parametrizes the form graph once the hub values are fixed.
private def scaleQ (c : S) : S :=
  ⟨fun n => q n * c n, mem_of_le (lp.memℓp c) fun n => by
    rw [abs_mul, abs_of_pos (qpos n)]
    exact mul_le_of_le_one_left (abs_nonneg _) (qle n)⟩

private theorem scaleQ_cont : Continuous scaleQ := by
  apply (show LipschitzWith 1 scaleQ from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro c d
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  change ‖q n * c n - q n * d n‖ ≤ ‖c n - d n‖
  rw [← mul_sub, norm_mul, Real.norm_eq_abs (q n), abs_of_pos (qpos n)]
  exact mul_le_of_le_one_left (norm_nonneg _) (qle n)

private def buildH (A B : ℝ) (c : S) : H :=
  (A, B, scaleQ (c + A • Q))

private theorem buildH_leaf (A B : ℝ) (c : S) (n : ℕ) :
    value (buildH A B c) (leaf n) = A + c n / q n := by
  change q n * (c n + A * q n) / q n ^ 2 = _
  field_simp [(qpos n).ne']
  <;> ring

private def build (A B : ℝ) (c : S) : F :=
  ⟨(buildH A B c, c, c + (A - B) • Q), by
    constructor
    · intro n
      change c n = edge a (buildH A B c) n
      rw [edge, buildH_leaf]
      change c n = q n * (A + c n / q n - A)
      field_simp [(qpos n).ne']
      <;> ring
    · intro n
      change c n + (A - B) * q n = edge b (buildH A B c) n
      rw [edge, buildH_leaf]
      change c n + (A - B) * q n = q n * (A + c n / q n - B)
      field_simp [(qpos n).ne']
      <;> ring⟩

private theorem build_cont (A B : ℝ) : Continuous (build A B) := by
  apply Continuous.subtype_mk
  exact (continuous_const.prodMk (continuous_const.prodMk
    (scaleQ_cont.comp (continuous_id.add continuous_const)))).prodMk
      (continuous_id.prodMk (continuous_id.add continuous_const))

private theorem value_inj : Function.Injective value := by
  intro u v h
  have ha := congrFun h a
  have hb := congrFun h b
  change u.1 = v.1 at ha
  change u.2.1 = v.2.1 at hb
  refine Prod.ext ha (Prod.ext hb (lp.ext ?_))
  funext n
  have he := congrFun h (leaf n)
  rw [value_leaf, value_leaf] at he
  exact (div_left_inj' (pow_ne_zero _ (qpos n).ne')).mp he

private theorem build_recover (u : F) :
    build u.1.1.1 u.1.1.2.1 u.1.2.1 = u := by
  apply Subtype.ext
  refine Prod.ext (value_inj (funext (xcases rfl rfl (fun n => ?_)))) (Prod.ext rfl ?_)
  · change value (buildH _ _ _) (leaf n) = _
    rw [buildH_leaf, u.2.1 n, edge, value_a]
    field_simp [(qpos n).ne']
    <;> ring
  · apply lp.ext
    funext n
    change u.1.2.1 n + (u.1.1.1 - u.1.1.2.1) * q n = u.1.2.2 n
    rw [u.2.1, u.2.2]
    simp only [edge, value_a, value_b]
    ring

private theorem weighted_form (u : F) : Memℓp (fun n => q n * value u.1.1 (leaf n)) 2 := by
  convert lp.memℓp (u.1.2.1 + u.1.1.1 • Q) using 1
  funext n
  change q n * value u.1.1 (leaf n) = u.1.2.1 n + u.1.1.1 * q n
  rw [u.2.1, edge, value_a]
  ring

private theorem form_exists (f : X → ℝ)
    (hf : Memℓp (fun n => q n * f (leaf n)) 2) :
    ∃ u : F, value u.1.1 = f := by
  let s : S := ⟨_, hf⟩
  refine ⟨build (f a) (f b) (s - f a • Q), funext (xcases rfl rfl (fun n => ?_))⟩
  change value (buildH _ _ _) (leaf n) = _
  rw [buildH_leaf]
  change f a + (q n * f (leaf n) - f a * q n) / q n = _
  field_simp [(qpos n).ne']
  <;> ring

private theorem form_bounded (f : X → ℝ) (K : ℝ) (hK : ∀ x, |f x| ≤ K) :
    ∃ u : F, value u.1.1 = f := by
  apply form_exists
  refine mem_of_le (lp.memℓp (K • Q : S)) fun n => ?_
  change |q n * f (leaf n)| ≤ |K * q n|
  have hk := (abs_nonneg _).trans (hK a)
  simp only [abs_mul, abs_of_nonneg hk, abs_of_pos (qpos n), mul_comm K]
  exact mul_le_mul_of_nonneg_left (hK _) (qpos n).le

private theorem continuous_in_form (f : C(X, ℝ)) : ∃ u : F, value u.1.1 = f :=
  form_bounded f ‖f‖ (fun x => f.norm_coe_le_norm x)

private def cutoff (s : S) (N : ℕ) : S :=
  ∑ n ∈ Finset.range N, lp.single 2 n (s n)

private theorem cutoff_eval (s : S) (N k : ℕ) :
    cutoff s N k = if k < N then s k else 0 := by
  classical
  have h (t : Finset ℕ) : (∑ i ∈ t, (lp.single 2 i (s i) : S)) k =
      ∑ i ∈ t, (lp.single 2 i (s i) : S) k := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, ih]
  rw [cutoff, h]
  simp [lp.single_apply, Pi.single_apply, Finset.sum_ite_eq', eq_comm (b := k)]

private theorem cutoff_limit (s : S) : Tendsto (cutoff s) atTop (𝓝 s) :=
  (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) s).tendsto_sum_nat

private theorem form_dense : Dense (Set.range fun u : F => u.1.1) := by
  intro u
  have h : Tendsto (fun N => (u.1, u.2.1, cutoff u.2.2 N) : ℕ → H) atTop (𝓝 u) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (cutoff_limit u.2.2))
  apply mem_closure_of_tendsto h
  apply Eventually.of_forall
  intro N
  let z : H := (u.1, u.2.1, cutoff u.2.2 N)
  have hz : Memℓp (fun n => q n * value z (leaf n)) 2 := by
    apply mem2.mpr
    apply summable_of_ne_finset_zero (s := Finset.range N)
    intro n hn
    rw [Finset.mem_range] at hn
    rw [value_leaf]
    change (q n * (cutoff u.2.2 N n / q n ^ 2)) ^ 2 = 0
    simp [cutoff_eval, hn]
  obtain ⟨v, hv⟩ := form_exists (value z) hz
  exact ⟨v, value_inj hv⟩

private theorem continuous_of_eventual_leaf (f : X → ℝ) (N : ℕ)
    (hf : ∀ n ≥ N, f (leaf n) = f a) : Continuous f := by
  apply (OnePoint.continuous_iff_from_nat f).mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (N + 1)] with i hi
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, by omega⟩
  exact (hf n (by omega)).symm

private theorem continuous_form_dense : Dense {u : F | Continuous (value u.1.1)} := by
  intro u
  let v (N : ℕ) : F := build u.1.1.1 u.1.1.2.1 (cutoff u.1.2.1 N)
  have h := ((build_cont u.1.1.1 u.1.1.2.1).tendsto u.1.2.1).comp (cutoff_limit u.1.2.1)
  rw [build_recover] at h
  apply mem_closure_of_tendsto (show Tendsto v atTop (𝓝 u) from h)
  apply Eventually.of_forall
  intro N
  apply continuous_of_eventual_leaf _ N
  intro n hn
  change value (buildH _ _ _) (leaf n) = u.1.1.1
  rw [buildH_leaf, cutoff_eval, if_neg (not_lt.mpr hn), zero_div, add_zero]

private theorem clip_diff (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  have h (a b : ℝ) : clip a - clip b ≤ |a - b| := by
    have h₁ := le_abs_self (a - b)
    have h₂ := abs_nonneg (a - b)
    unfold clip
    grind [min_def, max_def]
  refine abs_le.mpr ⟨?_, h x y⟩
  have he := h y x
  rw [abs_sub_comm y x] at he
  linarith

private theorem clip_contract (u : F) :
    ∃ v : F, (∀ x, value v.1.1 x = clip (value u.1.1 x)) ∧ energy v v ≤ energy u u := by
  obtain ⟨v, hv⟩ := form_bounded (fun x => clip (value u.1.1 x)) 1
    (fun x => by
      apply abs_le.mpr
      unfold clip
      grind [min_def, max_def])
  refine ⟨v, congrFun hv, ?_⟩
  have he (h : X) (n : ℕ) : |edge h v.1.1 n| ≤ |edge h u.1.1 n| := by
    simp only [edge, abs_mul, congrFun hv]
    exact mul_le_mul_of_nonneg_left (clip_diff _ _) (abs_nonneg _)
  have h1 : ‖v.1.2.1‖ ≤ ‖u.1.2.1‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    simpa only [Real.norm_eq_abs, v.2.1, u.2.1] using he a
  have h2 : ‖v.1.2.2‖ ≤ ‖u.1.2.2‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    simpa only [Real.norm_eq_abs, v.2.2, u.2.2] using he b
  simp only [energy, real_inner_self_eq_norm_sq]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 _) (pow_le_pow_left₀ (norm_nonneg _) h2 _)

private theorem form_mul (u v : F) (hv : bounded v.1.1) :
    ∃ z : F, mul u.1.1 v.1.1 z.1.1 := by
  obtain ⟨K, hK⟩ := hv
  have hm : Memℓp (fun n => q n * (value u.1.1 (leaf n) * value v.1.1 (leaf n))) 2 := by
    let s : S := ⟨_, weighted_form u⟩
    refine mem_of_le (lp.memℓp (K • s : S)) fun n => ?_
    change |q n * (value u.1.1 (leaf n) * value v.1.1 (leaf n))| ≤
      |K * (q n * value u.1.1 (leaf n))|
    rw [← mul_assoc, abs_mul (q n * _) _, abs_mul K,
      abs_of_nonneg ((abs_nonneg _).trans (hK a)), mul_comm K]
    exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _)
  obtain ⟨z, hz⟩ := form_exists (fun x => value u.1.1 x * value v.1.1 x) hm
  exact ⟨z, fun x => congrFun hz x⟩

-- The leaf terms are products of square-summable edge coordinates.
private def absSeq (c : S) : S :=
  ⟨fun n => |c n|, mem_of_le (lp.memℓp c) fun n => by rw [abs_abs]⟩

private theorem absSeq_norm (c : S) : ‖absSeq c‖ = ‖c‖ := by
  apply le_antisymm <;> apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) <;> intro n
  · change ‖|c n|‖ ≤ ‖c n‖
    simp [Real.norm_eq_abs]
  · change ‖c n‖ ≤ ‖|c n|‖
    simp [Real.norm_eq_abs]

private theorem sum_prod (c d : S) : Summable (fun n => c n * d n) := by
  simpa only [Real.inner_apply] using lp.summable_inner (𝕜 := ℝ) c d

private theorem sum_abs_prod (c d : S) : Summable (fun n => |c n * d n|) := by
  simp only [abs_mul]
  exact sum_prod (absSeq c) (absSeq d)

private theorem tsum_abs_prod (c d : S) :
    (∑' n, |c n * d n|) ≤ ‖c‖ * ‖d‖ := by
  calc
    (∑' n, |c n * d n|) = ⟪absSeq c, absSeq d⟫ := by
      rw [lp.inner_eq_tsum]
      simp only [Real.inner_apply, abs_mul]
      rfl
    _ ≤ _ := by
      simpa only [absSeq_norm] using real_inner_le_norm (absSeq c) (absSeq d)

private def aTerm (u v : F) (n : ℕ) : ℝ := u.1.2.1 n * v.1.2.1 n
private def bTerm (u v : F) (n : ℕ) : ℝ := u.1.2.2 n * v.1.2.2 n
private def bothTerms (u v : F) (n : ℕ) : ℝ := aTerm u v n + bTerm u v n

private theorem both_summable (u v : F) : Summable (bothTerms u v) :=
  (sum_prod u.1.2.1 v.1.2.1).add (sum_prod u.1.2.2 v.1.2.2)

private theorem energy_tsum (u v : F) : energy u v = ∑' n, bothTerms u v n := by
  change energy u v = ∑' n, (u.1.2.1 n * v.1.2.1 n + u.1.2.2 n * v.1.2.2 n)
  rw [(sum_prod u.1.2.1 v.1.2.1).tsum_add (sum_prod u.1.2.2 v.1.2.2)]
  simp only [energy, lp.inner_eq_tsum, Real.inner_apply]

set_option maxHeartbeats 800000 in
private theorem gamma_bound (u v : F) : Summable (fun x => |gammaMass u v x|) ∧
    (∑' x, |gammaMass u v x|) ≤
      2 * (‖u.1.2.1‖ * ‖v.1.2.1‖ + ‖u.1.2.2‖ * ‖v.1.2.2‖) := by
  have ha := sum_abs_prod u.1.2.1 v.1.2.1
  have hb := sum_abs_prod u.1.2.2 v.1.2.2
  have hle (n : ℕ) : |gammaMass u v (leaf n)| ≤ |aTerm u v n| + |bTerm u v n| :=
    abs_add_le _ _
  have hs : Summable (fun n => |gammaMass u v (leaf n)|) :=
    (ha.add hb).of_nonneg_of_le (fun n => abs_nonneg _) hle
  refine ⟨x_summable.mpr hs, ?_⟩
  rw [x_tsum _ hs]
  have h := hs.tsum_le_tsum hle (ha.add hb)
  change (∑' n, |gammaMass u v (leaf n)|) ≤
    ∑' n, (|u.1.2.1 n * v.1.2.1 n| + |u.1.2.2 n * v.1.2.2 n|) at h
  rw [ha.tsum_add hb] at h
  change |⟪u.1.2.1, v.1.2.1⟫| + |⟪u.1.2.2, v.1.2.2⟫| +
    (∑' n, |gammaMass u v (leaf n)|) ≤ _
  linarith [abs_real_inner_le_norm u.1.2.1 v.1.2.1, abs_real_inner_le_norm u.1.2.2 v.1.2.2,
    tsum_abs_prod u.1.2.1 v.1.2.1, tsum_abs_prod u.1.2.2 v.1.2.2]

set_option maxHeartbeats 800000 in
private theorem gamma_product (f g h : F) (_ : bounded f.1.1) (hg : bounded g.1.1)
    (hh : bounded h.1.1) :
    ∃ fh gh fg : F,
      mul f.1.1 h.1.1 fh.1.1 ∧ mul g.1.1 h.1.1 gh.1.1 ∧ mul f.1.1 g.1.1 fg.1.1 ∧
      energy fh g + energy gh f - energy h fg =
        ∑' x, value h.1.1 x * gammaMass f g x := by
  obtain ⟨fh, hfh⟩ := form_mul f h hh
  obtain ⟨gh, hgh⟩ := form_mul g h hh
  obtain ⟨fg, hfg⟩ := form_mul f g hg
  refine ⟨fh, gh, fg, hfh, hgh, hfg, ?_⟩
  unfold mul at hfh hgh hfg
  have hcoord (n : ℕ) :
      bothTerms fh g n + bothTerms gh f n - bothTerms h fg n =
        (value h.1.1 a * aTerm f g n + value h.1.1 b * bTerm f g n) +
          value h.1.1 (leaf n) * gammaMass f g (leaf n) := by
    change _ = _ + value h.1.1 (leaf n) * bothTerms f g n
    simp only [bothTerms, aTerm, bTerm, fh.2.1, fh.2.2, gh.2.1, gh.2.2,
      fg.2.1, fg.2.2, f.2.1, f.2.2, g.2.1, g.2.2, h.2.1, h.2.2, edge,
      hfh, hgh, hfg]
    ring
  have ha : Summable (fun n => value h.1.1 a * aTerm f g n) :=
    (sum_prod f.1.2.1 g.1.2.1).mul_left (value h.1.1 a)
  have hb : Summable (fun n => value h.1.1 b * bTerm f g n) :=
    (sum_prod f.1.2.2 g.1.2.2).mul_left (value h.1.1 b)
  have hea : (∑' n, aTerm f g n) = gammaMass f g a := by
    change _ = ⟪f.1.2.1, g.1.2.1⟫
    simp only [lp.inner_eq_tsum, Real.inner_apply, aTerm]
  have heb : (∑' n, bTerm f g n) = gammaMass f g b := by
    change _ = ⟪f.1.2.2, g.1.2.2⟫
    simp only [lp.inner_eq_tsum, Real.inner_apply, bTerm]
  have hl : Summable (fun n => value h.1.1 (leaf n) * gammaMass f g (leaf n)) := by
    obtain ⟨K, hK⟩ := hh
    apply Summable.of_norm_bounded
      ((x_summable.mp (gamma_bound f g).1).mul_left K)
    intro n
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
  rw [x_tsum _ hl, energy_tsum fh g, energy_tsum gh f, energy_tsum h fg]
  rw [← (both_summable fh g).tsum_add (both_summable gh f),
    ← ((both_summable fh g).add (both_summable gh f)).tsum_sub (both_summable h fg)]
  rw [tsum_congr hcoord, (ha.add hb).tsum_add hl, ha.tsum_add hb]
  rw [tsum_mul_left, tsum_mul_left, hea, heb]

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

private theorem bound_closed (K : ℝ) : IsClosed {f : LOne μ | hasEssentialBound f K} := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hfg : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ K := ae_all_iff.mpr hf
  filter_upwards [hfg, hns] with x hx hlim
  exact le_of_tendsto ((continuous_abs.tendsto _).comp hlim)
    (Eventually.of_forall fun n => hx (ns n))

private theorem bound_convex (K : ℝ) : Convex ℝ {f : LOne μ | hasEssentialBound f K} := by
  intro f hf g hg c d hc hd hcd
  change ∀ᵐ x ∂μ, |(c • f + d • g : LOne μ) x| ≤ K
  filter_upwards [hf, hg, Lp.coeFn_add (c • f) (d • g),
    Lp.coeFn_smul c f, Lp.coeFn_smul d g] with x hx hy hadd hcf hdg
  change (c • f + d • g : LOne μ) x = (c • f : LOne μ) x + (d • g : LOne μ) x at hadd
  change (c • f : LOne μ) x = c * f x at hcf
  change (d • g : LOne μ) x = d * g x at hdg
  rw [hadd, hcf, hdg]
  calc
    |c * f x + d * g x| ≤ |c * f x| + |d * g x| := abs_add_le _ _
    _ = c * |f x| + d * |g x| := by simp [abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
    _ ≤ c * K + d * K := add_le_add
      (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
    _ = K := by rw [← add_mul, hcd, one_mul]

private theorem lOne_bounded_dense : Dense {f : LOne μ | ∃ K, hasEssentialBound f K} := by
  have hd : DenseRange ((↑) : Lp.simpleFunc ℝ 1 μ → LOne μ) :=
    Lp.simpleFunc.denseRange ENNReal.one_ne_top
  apply hd.mono
  rintro f ⟨g, rfl⟩
  let s := Lp.simpleFunc.toSimpleFunc g
  obtain ⟨K, hK⟩ : BddAbove (Set.range (fun x => |s x|)) :=
    ((s.finite_range.image abs).subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨s x, ⟨x, rfl⟩, rfl⟩)).bddAbove
  refine ⟨K, ?_⟩
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun g] with x hx
  exact hx ▸ hK ⟨x, rfl⟩

-- Time averages lie in the generator graph and preserve essential bounds.
private def primitive (T : LOneMarkovSemigroup μ) (f : LOne μ) (s : ℝ) : LOne μ :=
  ∫ t in 0..s, T.op t f

private theorem primitive_deriv (T : LOneMarkovSemigroup μ) (f : LOne μ) (s : ℝ) :
    HasDerivAt (primitive T f) (T.op s f) s :=
  intervalIntegral.integral_hasDerivAt_right ((T.orbit_continuous f).intervalIntegrable 0 s)
    ((T.orbit_continuous f).stronglyMeasurableAtFilter volume (𝓝 s))
    (T.orbit_continuous f).continuousAt

private def avgPair (T : LOneMarkovSemigroup μ) (δ : ℝ) (f : LOne μ) : LOne μ × LOne μ :=
  (δ⁻¹ • primitive T f δ, δ⁻¹ • (f - T.op δ f))

private theorem avg_bound (T : LOneMarkovSemigroup μ) {δ : ℝ} (hδ : 0 < δ)
    {f : LOne μ} {K : ℝ} (hf : hasEssentialBound f K) :
    hasEssentialBound (avgPair T δ f).1 K := by
  have hvol : (volume.restrict (Ioc (0 : ℝ) δ)) univ = ENNReal.ofReal δ := by
    simp [Measure.restrict_apply_univ, Real.volume_Ioc]
  haveI : NeZero (volume.restrict (Ioc (0 : ℝ) δ)) :=
    ⟨fun h => (ENNReal.ofReal_pos.mpr hδ).ne' (by simpa [h] using hvol.symm)⟩
  have hs : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) δ),
      T.op t f ∈ {f : LOne μ | hasEssentialBound f K} := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun t ht => T.preserves_bound ht.1.le hf
  have he := (bound_convex (μ := μ) K).average_mem (bound_closed K) hs
    ((T.orbit_continuous f).intervalIntegrable 0 δ).1
  simpa [average_eq, measureReal_def, hvol, ENNReal.toReal_ofReal hδ.le, primitive, avgPair,
    intervalIntegral.integral_of_le hδ.le] using he

private theorem avg_in_graph (T : LOneMarkovSemigroup μ) {δ : ℝ} (hδ : 0 ≤ δ) (f : LOne μ) :
    avgPair T δ f ∈ lOneGenGraph T := by
  have hshift (t : ℝ) (ht : 0 ≤ t) :
      T.op t (primitive T f δ) = primitive T f (δ + t) - primitive T f t := by
    unfold primitive
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((T.orbit_continuous f).intervalIntegrable 0 δ)]
    have he : (∫ x in 0..δ, T.op t (T.op x f)) = ∫ x in 0..δ, T.op (x + t) f := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hδ] at hx
      change T.op t (T.op x f) = T.op (x + t) f
      rw [add_comm, T.at_add ht hx.1]
    rw [he, intervalIntegral.integral_comp_add_right (fun x => T.op x f), zero_add]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      ((T.orbit_continuous f).intervalIntegrable 0 t)
      ((T.orbit_continuous f).intervalIntegrable t (δ + t)))
  have hd₁ : HasDerivAt (fun t : ℝ => primitive T f (δ + t)) (T.op δ f) 0 := by
    simpa only [add_zero] using HasDerivAt.comp_const_add δ 0 (primitive_deriv T f (δ + 0))
  have hd₂ : HasDerivAt (fun t : ℝ => primitive T f t) f 0 := by
    simpa only [T.at_zero] using primitive_deriv T f 0
  have hd : HasDerivAt
      (fun t : ℝ => δ⁻¹ • (primitive T f δ - (primitive T f (δ + t) - primitive T f t)))
      (δ⁻¹ • (f - T.op δ f)) 0 := by
    have he := (((hasDerivAt_const (0 : ℝ) (primitive T f δ)).sub (hd₁.sub hd₂)).const_smul δ⁻¹)
    rw [zero_sub, neg_sub] at he
    exact he.congr_of_eventuallyEq (Eventually.of_forall fun t => by rfl)
  apply hd.tendsto_slope_zero_right.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  change 0 < t at ht
  dsimp [avgPair]
  rw [map_smul, ← smul_sub, hshift t ht.le]
  simp [primitive, smul_sub]

private theorem avg_cont (T : LOneMarkovSemigroup μ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (avgPair T δ) := by
  have hprim : Continuous (primitive T · δ) := by
    apply (show LipschitzWith (Real.toNNReal δ) (primitive T · δ) from ?_).continuous
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [dist_eq_norm, Real.coe_toNNReal _ hδ.le]
    rw [primitive, primitive, ← intervalIntegral.integral_sub
      ((T.orbit_continuous f).intervalIntegrable 0 δ)
      ((T.orbit_continuous g).intervalIntegrable 0 δ)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => T.op t f - T.op t g) (a := 0) (b := δ) (C := ‖f - g‖) (by
        intro t ht
        rw [uIoc_of_le hδ.le] at ht
        rw [← map_sub]
        exact T.contraction ht.1.le _)
    simpa only [sub_zero, abs_of_pos hδ, mul_comm] using h
  exact (hprim.const_smul δ⁻¹).prodMk ((continuous_id.sub (T.op δ).continuous).const_smul δ⁻¹)

private theorem lOne_graph_dense (T : LOneMarkovSemigroup μ) : boundedGraphDense T := by
  intro p hp
  have hav (δ : ℝ) (hδ : 0 < δ) :
      avgPair T δ p.1 ∈ closure {q | q ∈ lOneGenGraph T ∧ ∃ K, hasEssentialBound q.1 K} := by
    let D : Set (LOne μ) := {f | ∃ K, hasEssentialBound f K}
    haveI : (𝓝[D] p.1).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (lOne_bounded_dense p.1)
    have ht : Tendsto (avgPair T δ) (𝓝[D] p.1) (𝓝 (avgPair T δ p.1)) :=
      (avg_cont T hδ).continuousAt.mono_left nhdsWithin_le_nhds
    apply mem_closure_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (a := p.1) (s := D)] with f hf
    obtain ⟨K, hK⟩ := hf
    exact ⟨avg_in_graph T hδ.le f, K, avg_bound T hδ hK⟩
  have hf := (primitive_deriv T p.1 0).tendsto_slope_zero_right
  rw [T.at_zero] at hf
  have hf' : Tendsto (fun δ : ℝ => δ⁻¹ • primitive T p.1 δ) (𝓝[>] 0) (𝓝 p.1) := by
    simpa [primitive] using hf
  have hg : Tendsto (fun δ : ℝ => δ⁻¹ • (p.1 - T.op δ p.1)) (𝓝[>] 0) (𝓝 p.2) := hp
  exact isClosed_closure.mem_of_tendsto (hf'.prodMk_nhds hg) (by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with δ hδ
    exact hav δ hδ)


end
end OMA.S_mo_452217

open OMA.S_mo_452217 in
theorem OMA.solution : type_of% @OMA.S_mo_452217.main := by
  refine ⟨embed_x, mass_pos, mass_sum, repH, innerH, graph_submodule, energy_nonneg, graph_closed,
    form_dense, continuous_form_dense, continuous_in_form, clip_contract, gamma_bound,
    gamma_product, nonalgebra, no_core, ?_⟩
  intro α _ μ _ T
  exact lOne_graph_dense T

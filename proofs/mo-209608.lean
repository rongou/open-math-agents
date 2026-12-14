import OMAStatements.S_mo_209608
import Mathlib

open Filter Topology

namespace OMA.Aux209608

abbrev Q := ℕ → unitInterval
abbrev E := C(Q, ℝ)

def pt (j : ℕ) : Q := fun i => if i = j then 1 else 0

def ev (j : ℕ) : StrongDual ℝ E := ContinuousMap.evalCLM ℝ (pt j)

lemma ev_apply (j : ℕ) (f : E) : ev j f = f (pt j) := rfl

lemma norm_ev_le (j : ℕ) : ‖ev j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun f => by rw [ev_apply, one_mul]; exact f.norm_coe_le_norm (pt j))

noncomputable def cf (t : ℝ) (j : ℕ) : ℝ := (t / 4) ^ j

lemma abs_cf_le (t : unitInterval) (j : ℕ) : |cf t j| ≤ (1/4 : ℝ) ^ j := by
  unfold cf
  rw [abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [abs_div, abs_of_nonneg t.2.1]
  norm_num
  linarith [t.2.2]

lemma summ_term (t : unitInterval) (f : E) : Summable (fun j => cf t j * f (pt j)) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => (1/4 : ℝ) ^ j * ‖f‖)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _) (fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_cf_le t j) (by simpa using f.norm_coe_le_norm (pt j)) (abs_nonneg _)
    (by positivity)

noncomputable def muL (t : unitInterval) : E →ₗ[ℝ] ℝ where
  toFun f := ∑' j, cf t j * f (pt j)
  map_add' f g := by
    simp only [ContinuousMap.add_apply, mul_add]
    exact (summ_term t f).tsum_add (summ_term t g)
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← tsum_mul_left]
    congr 1; ext j; ring

lemma muL_bound (t : unitInterval) (f : E) : ‖muL t f‖ ≤ 2 * ‖f‖ := by
  have hb : Summable (fun j : ℕ => (1/2 : ℝ) ^ j * ‖f‖) := (summable_geometric_two).mul_right _
  have hn : ∀ j, ‖cf t j * f (pt j)‖ ≤ (1/2 : ℝ) ^ j * ‖f‖ := by
    intro j
    rw [Real.norm_eq_abs, abs_mul]
    have h4 : (1/4 : ℝ) ^ j ≤ (1/2 : ℝ) ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    exact mul_le_mul ((abs_cf_le t j).trans h4) (by simpa using f.norm_coe_le_norm (pt j))
      (abs_nonneg _) (by positivity)
  calc ‖muL t f‖ = ‖∑' j, cf t j * f (pt j)‖ := rfl
    _ ≤ ∑' j : ℕ, (1/2 : ℝ) ^ j * ‖f‖ := tsum_of_norm_bounded hb.hasSum hn
    _ = 2 * ‖f‖ := by rw [tsum_mul_right, tsum_geometric_two]

noncomputable def mu (t : unitInterval) : StrongDual ℝ E := (muL t).mkContinuous 2 (muL_bound t)

lemma mu_apply (t : unitInterval) (f : E) : mu t f = ∑' j, cf t j * f (pt j) := rfl

lemma pow_sub_pow_le' (s t : unitInterval) (j : ℕ) :
    |cf s j - cf t j| ≤ (1/2 : ℝ) ^ j * |(s : ℝ) - t| := by
  unfold cf
  have h1 := abs_pow_sub_pow_le ((s : ℝ) / 4) ((t : ℝ) / 4) j
  have hs : |(s : ℝ) / 4| ≤ 1/4 := by
    rw [abs_div, abs_of_nonneg s.2.1]; norm_num; linarith [s.2.2]
  have ht : |(t : ℝ) / 4| ≤ 1/4 := by
    rw [abs_div, abs_of_nonneg t.2.1]; norm_num; linarith [t.2.2]
  have hm : max |(s : ℝ) / 4| |(t : ℝ) / 4| ^ (j - 1) ≤ (1/4 : ℝ) ^ (j - 1) :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hs ht) _
  have hd : |(s : ℝ) / 4 - t / 4| = |(s : ℝ) - t| / 4 := by
    rw [← sub_div, abs_div]; norm_num
  have hj : (j : ℝ) * (1/4 : ℝ) ^ (j - 1) / 4 ≤ (1/2 : ℝ) ^ j := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
      have e1 : (1/4 : ℝ) ^ k / 4 = (1/4 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      have e2 : (2 : ℝ) ^ (k + 1) * (1/4 : ℝ) ^ (k + 1) = (1/2 : ℝ) ^ (k + 1) := by
        rw [← mul_pow]; norm_num
      calc ((k + 1 : ℕ) : ℝ) * (1/4 : ℝ) ^ k / 4 = ((k + 1 : ℕ) : ℝ) * ((1/4 : ℝ) ^ k / 4) := by ring
        _ ≤ 2 ^ (k + 1) * ((1/4 : ℝ) ^ k / 4) := by gcongr
        _ = _ := by rw [e1, e2]
  calc _ ≤ |(s : ℝ) / 4 - t / 4| * j * max |(s : ℝ) / 4| |(t : ℝ) / 4| ^ (j - 1) := h1
    _ ≤ |(s : ℝ) / 4 - t / 4| * j * (1/4 : ℝ) ^ (j - 1) := by gcongr
    _ = (j * (1/4 : ℝ) ^ (j - 1) / 4) * |(s : ℝ) - t| := by rw [hd]; ring
    _ ≤ _ := by gcongr

lemma mu_sub_le (s t : unitInterval) (f : E) :
    |mu s f - mu t f| ≤ 2 * |(s : ℝ) - t| * ‖f‖ := by
  have hb : Summable (fun j : ℕ => (1/2 : ℝ) ^ j * (|(s : ℝ) - t| * ‖f‖)) :=
    (summable_geometric_two).mul_right _
  have e : mu s f - mu t f = ∑' j, (cf s j - cf t j) * f (pt j) := by
    rw [mu_apply, mu_apply, ← (summ_term s f).tsum_sub (summ_term t f)]
    congr 1; ext1 j; ring
  rw [e]
  have hn : ∀ j, ‖(cf s j - cf t j) * f (pt j)‖ ≤ (1/2 : ℝ) ^ j * (|(s : ℝ) - t| * ‖f‖) := by
    intro j
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul (pow_sub_pow_le' s t j) (by simpa using f.norm_coe_le_norm (pt j))
      (abs_nonneg _) (by positivity)
  calc |∑' j, (cf s j - cf t j) * f (pt j)| ≤ ∑' j : ℕ, (1/2 : ℝ) ^ j * (|(s : ℝ) - t| * ‖f‖) :=
        tsum_of_norm_bounded hb.hasSum hn
    _ = 2 * |(s : ℝ) - t| * ‖f‖ := by rw [tsum_mul_right, tsum_geometric_two]; ring

lemma continuous_mu_apply (f : E) : Continuous (fun t => mu t f) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨ε / (2 * (‖f‖ + 1)), by positivity, fun t hts => ?_⟩
  rw [Real.dist_eq]
  rw [Subtype.dist_eq, Real.dist_eq] at hts
  have h1 := mu_sub_le t s f
  have hf : 0 ≤ ‖f‖ := norm_nonneg f
  calc |mu t f - mu s f| ≤ 2 * |(t : ℝ) - s| * ‖f‖ := h1
    _ ≤ 2 * |(t : ℝ) - s| * (‖f‖ + 1) := by gcongr; linarith
    _ < 2 * (ε / (2 * (‖f‖ + 1))) * (‖f‖ + 1) := by gcongr
    _ = ε := by field_simp

noncomputable def coordF (l : ℕ) : E := ⟨fun y => (y l : ℝ), by fun_prop⟩

lemma mu_coord (t : unitInterval) (l : ℕ) : mu t (coordF l) = cf t l := by
  rw [mu_apply]
  have : ∀ j, cf t j * (coordF l) (pt j) = if j = l then cf t l else 0 := by
    intro j
    simp only [coordF, ContinuousMap.coe_mk, pt]
    by_cases h : j = l
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h]; simp
  simp_rw [this]
  exact tsum_ite_eq l _

lemma mu_linIndep {q : ℕ} (t : Fin q → unitInterval) (ht : Function.Injective t) :
    LinearIndependent ℝ (fun i => ((mu (t i) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have key : ∀ l : Fin q, ∑ i, g i * ((t i : ℝ) / 4) ^ (l : ℕ) = 0 := by
    intro l
    have := LinearMap.congr_fun hg (coordF l)
    simpa [mu_coord, cf] using this
  have hinj : Function.Injective (fun i => (t i : ℝ) / 4) := by
    intro a b hab
    apply ht
    apply Subtype.ext
    have : (t a : ℝ) / 4 = t b / 4 := hab
    linarith
  have := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj key
  intro i
  exact congr_fun this i


section core
variable (h : E → E)

def Ugood (F : Set Q) (m : ℕ) (t : unitInterval) : Prop :=
  ∀ f : E, (∀ x ∈ F, |f x| < 1 / ((m : ℝ) + 1)) → |mu t (h f - h 0)| ≤ 1

def D (k m : ℕ) : Set unitInterval := {t | ∃ x : Fin k → Q, Ugood h (Set.range x) m t}

lemma Ugood_mono {F F' : Set Q} (hF : F ⊆ F') {m : ℕ} {t : unitInterval}
    (hg : Ugood h F m t) : Ugood h F' m t :=
  fun f hf => hg f (fun x hx => hf x (hF hx))

lemma D_mono {j k : ℕ} (hjk : j ≤ k) (m : ℕ) : D h j m ⊆ D h k m := by
  rintro t ⟨x, hx⟩
  refine ⟨fun i => if hi : (i : ℕ) < j then x ⟨i, hi⟩ else pt 0, Ugood_mono h ?_ hx⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, by omega⟩, by simp⟩

lemma D_closed (k m : ℕ) : IsClosed (D h k m) := by
  let Z : Set ((Fin k → Q) × unitInterval) := {p | Ugood h (Set.range p.1) m p.2}
  have hZ : IsClosed Z := by
    have : Z = ⋂ f : E, {p : (Fin k → Q) × unitInterval |
        (∀ i, |f (p.1 i)| < 1 / ((m : ℝ) + 1)) → |mu p.2 (h f - h 0)| ≤ 1} := by
      ext p
      simp only [Z, Ugood, Set.mem_ofPred_eq, Set.mem_iInter, Set.forall_mem_range]
    rw [this]
    refine isClosed_iInter (fun f => isClosed_imp ?_ ?_)
    · simp only [Set.ofPred_forall]
      refine isOpen_iInter_of_finite (fun i => ?_)
      exact isOpen_lt (by fun_prop) continuous_const
    · exact isClosed_le ((continuous_mu_apply _).comp continuous_snd).abs continuous_const
  have : D h k m = Prod.snd '' Z := by
    ext t
    simp only [D, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_eq_right, Z]
  rw [this]
  exact (hZ.isCompact.image continuous_snd).isClosed

lemma finite_of_ker (Φ : Finset (StrongDual ℝ E)) (T : Set unitInterval)
    (hT : ∀ t ∈ T, ∀ y : E, (∀ φ ∈ Φ, φ y = 0) → mu t y = 0) : T.Finite := by
  by_contra hinf
  obtain ⟨s, hsT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Φ.card + 1)
  let e := s.equivFin.symm
  let t : Fin s.card → unitInterval := fun i => (e i : unitInterval)
  have ht : Function.Injective t := fun a b hab => e.injective (Subtype.ext hab)
  have hv := mu_linIndep t ht
  let L : Φ → (E →ₗ[ℝ] ℝ) := fun φ => ((φ.1 : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
  have hmem : ∀ i, ((mu (t i) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ∈ Submodule.span ℝ (Set.range L) := by
    intro i
    apply mem_span_of_iInf_ker_le_ker
    intro y hy
    rw [Submodule.mem_iInf] at hy
    have h1 : t i ∈ T := hsT (e i).2
    rw [LinearMap.mem_ker]
    exact hT (t i) h1 y (fun φ hφ => by simpa [L] using hy ⟨φ, hφ⟩)
  have hle : Submodule.span ℝ (Set.range (fun i => ((mu (t i) : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)))
      ≤ Submodule.span ℝ (Set.range L) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range L)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range L)
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hv, Fintype.card_fin] at h1
  have h2 := finrank_range_le_card (R := ℝ) L
  simp only [Fintype.card_coe] at h2
  have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range L)) ≤ Φ.card := h2
  omega

end core


section core2
variable (h : E → E)

lemma fibre_finite
    (hB : ∀ (F : Finset Q) (δ : ℝ), 0 < δ → ∃ Φ : Finset (StrongDual ℝ E), ∃ η > 0, ∀ y : E,
      (∀ φ ∈ Φ, |φ y - φ (h 0)| < η) → ∃ f, h f = y ∧ ∀ x ∈ F, |f x| < δ)
    {k : ℕ} (x : Fin k → Q) (m : ℕ) : {t | Ugood h (Set.range x) m t}.Finite := by
  classical
  obtain ⟨Φ, η, hη, hΦ⟩ := hB (Finset.univ.image x) (1 / ((m : ℝ) + 1)) (by positivity)
  apply finite_of_ker Φ
  intro t ht y hy
  by_contra hne
  set c := mu t y with hc
  have hy' : ∀ φ ∈ Φ, |φ (h 0 + (2 / c) • y) - φ (h 0)| < η := by
    intro φ hφ
    rw [map_add, map_smul, hy φ hφ]
    simpa using hη
  obtain ⟨f, hf, hfF⟩ := hΦ _ hy'
  have h1 := ht f (by
    rintro _ ⟨i, rfl⟩
    exact hfF _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [hf, add_sub_cancel_left, map_smul, ← hc, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
  norm_num at h1

lemma cover
    (hA : ∀ (φ : StrongDual ℝ E) (f0 : E) (ε : ℝ), 0 < ε → ∃ F : Finset Q, ∃ δ > 0, ∀ f : E,
      (∀ x ∈ F, |f x - f0 x| < δ) → |φ (h f) - φ (h f0)| < ε)
    (t : unitInterval) : ∃ km : ℕ × ℕ, t ∈ D h km.1 km.2 := by
  obtain ⟨F, δ, hδ, hF⟩ := hA (mu t) 0 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨⟨F.card, m⟩, fun i => (F.equivFin.symm i : Q), ?_⟩
  intro f hf
  have := hF f (fun x hx => by
    have := hf x ⟨F.equivFin ⟨x, hx⟩, by simp⟩
    simp only [ContinuousMap.zero_apply, sub_zero]
    linarith)
  rw [map_sub]
  exact this.le

lemma baire_step
    (hA : ∀ (φ : StrongDual ℝ E) (f0 : E) (ε : ℝ), 0 < ε → ∃ F : Finset Q, ∃ δ > 0, ∀ f : E,
      (∀ x ∈ F, |f x - f0 x| < δ) → |φ (h f) - φ (h f0)| < ε) :
    ∃ km : ℕ × ℕ, (interior (D h km.1 km.2)).Nonempty := by
  refine nonempty_interior_of_iUnion_of_closed (f := fun km : ℕ × ℕ => D h km.1 km.2)
    (fun km => D_closed h km.1 km.2) ?_
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact cover h hA t

end core2

lemma bump_seq {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (p : ℕ → X) (p0 : X) (hp : Tendsto p atTop (𝓝 p0)) (hne : ∀ n, p n ≠ p0) :
    ∃ b : ℕ → C(X, ℝ), (∀ n z, 0 ≤ b n z) ∧ (∀ n, b n (p n) = 1) ∧
      ∀ z, ∀ᶠ n in atTop, b n z = 0 := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hr : ∀ n, 0 < dist (p n) p0 / 2 := fun n => by
    have := dist_pos.2 (hne n); positivity
  refine ⟨fun n => ⟨fun z => max 0 (1 - dist z (p n) / (dist (p n) p0 / 2)), by fun_prop⟩,
    fun n z => le_max_left _ _, fun n => by simp, fun z => ?_⟩
  simp only [ContinuousMap.coe_mk]
  by_cases hz : z = p0
  · subst hz
    refine Filter.Eventually.of_forall (fun n => ?_)
    have h1 := hr n
    rw [dist_comm z (p n)]
    apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ h1]
    linarith
  · have hd : 0 < dist z p0 := dist_pos.2 hz
    have hev : ∀ᶠ n in atTop, dist (p n) p0 < dist z p0 / 2 :=
      (Metric.tendsto_nhds.1 hp) _ (by positivity)
    filter_upwards [hev] with n hn
    have h1 := hr n
    apply max_eq_left
    rw [sub_nonpos, le_div_iff₀ h1]
    have := dist_triangle z (p n) p0
    linarith

lemma seq_near (G : Set unitInterval) (hG : IsOpen G) (t0 : unitInterval) (ht0 : t0 ∈ G) :
    ∃ u : ℕ → unitInterval, (∀ n, u n ∈ G) ∧ (∀ n, u n ≠ t0) ∧ Tendsto u atTop (𝓝 t0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG t0 ht0
  set e := min ε (1/2) with he
  have he0 : 0 < e := lt_min hε (by norm_num)
  have he1 : e ≤ 1/2 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have t0a := t0.2.1
  have t0b := t0.2.2
  let d : ℕ → ℝ := fun n => e / ((n : ℝ) + 2)
  have hd0 : ∀ n, 0 < d n := fun n => by positivity
  have hd1 : ∀ n, d n < e := fun n => by
    simp only [d]; rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  let v : ℕ → ℝ := fun n => if (t0 : ℝ) ≤ 1/2 then t0 + d n else t0 - d n
  have hv : ∀ n, v n ∈ Set.Icc (0 : ℝ) 1 := fun n => by
    have := hd0 n; have := hd1 n
    simp only [v]; split_ifs with hc <;> constructor <;> linarith
  have hvd : ∀ n, |v n - t0| = d n := fun n => by
    simp only [v]; split_ifs
    · rw [add_sub_cancel_left, abs_of_pos (hd0 n)]
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos (hd0 n)]
  have hdt : Tendsto d atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [d, div_eq_mul_inv] using this.inv_tendsto_atTop.const_mul e
  refine ⟨fun n => ⟨v n, hv n⟩, fun n => hball ?_, fun n hn => ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    show |v n - t0| < ε
    rw [hvd n]; linarith [hd1 n]
  · have := congrArg Subtype.val hn
    have h2 := hvd n
    simp only at this
    rw [this, sub_self, abs_zero] at h2
    linarith [hd0 n]
  · rw [tendsto_subtype_rng]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine (tendsto_congr (fun n => ?_)).2 hdt
    exact hvd n


lemma weak_seq (h : E → E)
    (hA : ∀ (φ : StrongDual ℝ E) (f0 : E) (ε : ℝ), 0 < ε → ∃ F : Finset Q, ∃ δ > 0, ∀ f : E,
      (∀ x ∈ F, |f x - f0 x| < δ) → |φ (h f) - φ (h f0)| < ε)
    (g : ℕ → E) (f0 : E) (hg : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f0 z)))
    (φ : StrongDual ℝ E) : Tendsto (fun n => φ (h (g n))) atTop (𝓝 (φ (h f0))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, δ, hδ, hF⟩ := hA φ f0 ε hε
  have hev : ∀ᶠ n in atTop, ∀ x ∈ F, |g n x - f0 x| < δ := by
    rw [Filter.eventually_all_finset]
    intro x _
    have := (Metric.tendsto_nhds.1 (hg x)) δ hδ
    simpa [Real.dist_eq] using this
  filter_upwards [hev] with n hn
  rw [Real.dist_eq]
  exact hF _ hn

lemma bdd_seq (z : ℕ → E) (hz : ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (z n)) atTop (𝓝 0)) :
    ∃ M, ∀ n, ‖z n‖ ≤ M := by
  let g : ℕ → StrongDual ℝ (StrongDual ℝ E) := fun n => NormedSpace.inclusionInDoubleDual ℝ E (z n)
  have hb : ∀ φ, ∃ C, ∀ n, ‖g n φ‖ ≤ C := by
    intro φ
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 (Metric.isBounded_range_of_tendsto _ (hz φ))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hb
  refine ⟨M, fun n => ?_⟩
  have := (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).norm_map (z n)
  rw [← this]
  exact hM n

theorem core_false (h : E → E)
    (hA : ∀ (φ : StrongDual ℝ E) (f0 : E) (ε : ℝ), 0 < ε → ∃ F : Finset Q, ∃ δ > 0, ∀ f : E,
      (∀ x ∈ F, |f x - f0 x| < δ) → |φ (h f) - φ (h f0)| < ε)
    (hB : ∀ (F : Finset Q) (δ : ℝ), 0 < δ → ∃ Φ : Finset (StrongDual ℝ E), ∃ η > 0, ∀ y : E,
      (∀ φ ∈ Φ, |φ y - φ (h 0)| < η) → ∃ f, h f = y ∧ ∀ x ∈ F, |f x| < δ) : False := by
  classical
  obtain ⟨⟨k0, m⟩, hk0⟩ := baire_step h hA
  have hex : ∃ k, (interior (D h k m)).Nonempty := ⟨k0, hk0⟩
  set k := Nat.find hex with hkdef
  have hk : (interior (D h k m)).Nonempty := Nat.find_spec hex
  have hmin : ∀ j < k, interior (D h j m) = ∅ := fun j hj =>
    Set.not_nonempty_iff_eq_empty.1 (Nat.find_min hex hj)
  set B : Set unitInterval := if k = 0 then ∅ else D h (k - 1) m with hBdef
  have hBc : IsClosed B := by
    rw [hBdef]; split_ifs
    · exact isClosed_empty
    · exact D_closed h _ _
  have hBi : interior B = ∅ := by
    rw [hBdef]; split_ifs with hk0'
    · exact interior_empty
    · exact hmin _ (by omega)
  have hBs : ∀ j < k, D h j m ⊆ B := by
    intro j hj
    rw [hBdef, if_neg (by omega)]
    exact D_mono h (by omega) m
  set c : ℝ := 1 / ((m : ℝ) + 1) with hc
  have hcpos : 0 < c := by positivity
  set G := interior (D h k m) \ B with hG
  have hGo : IsOpen G := isOpen_interior.sdiff hBc
  have hGn : G.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have : interior (D h k m) ⊆ interior B := interior_maximal hne isOpen_interior
    rw [hBi] at this
    obtain ⟨t, ht⟩ := hk
    exact this ht
  obtain ⟨t0, ht0⟩ := hGn
  obtain ⟨u, huG, hune, hut⟩ := seq_near G hGo t0 ht0
  have hx : ∀ n, ∃ x : Fin k → Q, Ugood h (Set.range x) m (u n) :=
    fun n => (interior_subset (huG n).1 : u n ∈ D h k m)
  choose x hxg using hx
  obtain ⟨x0, φ1, hφ1, hx0⟩ := CompactSpace.tendsto_subseq x
  let S : ℕ → Finset (Fin k) := fun n => Finset.univ.filter (fun i => x (φ1 n) i = x0 i)
  obtain ⟨S0, hS0⟩ := Finite.exists_infinite_fiber S
  have hfr : ∃ᶠ n in atTop, S n = S0 := Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 hS0)
  obtain ⟨φ2, hφ2, hφ2S⟩ := Filter.extraction_of_frequently_atTop hfr
  set X : ℕ → Fin k → Q := fun n => x (φ1 (φ2 n)) with hXdef
  set T : ℕ → unitInterval := fun n => u (φ1 (φ2 n)) with hTdef
  have hX : Tendsto X atTop (𝓝 x0) := hx0.comp hφ2.tendsto_atTop
  have hT : Tendsto T atTop (𝓝 t0) := hut.comp (hφ1.comp hφ2).tendsto_atTop
  have hTne : ∀ n, T n ≠ t0 := fun n => hune _
  have hXg : ∀ n, Ugood h (Set.range (X n)) m (T n) := fun n => hxg _
  have hXS : ∀ n i, X n i = x0 i ↔ i ∈ S0 := by
    intro n i
    rw [← hφ2S n]
    simp [S, X]
  -- S0 is not everything
  have hS0ne : S0 ≠ Finset.univ := by
    intro hSu
    have hXc : ∀ n, X n = x0 := fun n => funext fun i => (hXS n i).2 (by rw [hSu]; simp)
    have hfin := fibre_finite h hB x0 m
    set Fb := {t | Ugood h (Set.range x0) m t} \ {t0} with hFb
    have hFbc : IsClosed Fb := (hfin.sdiff).isClosed
    have hev : ∀ᶠ n in atTop, T n ∈ Fbᶜ :=
      hT (hFbc.isOpen_compl.mem_nhds (fun hm => hm.2 rfl))
    obtain ⟨n, hn⟩ := hev.exists
    apply hn
    refine ⟨?_, hTne n⟩
    have := hXg n
    rw [hXc n] at this
    exact this
  have hcard : S0.card < k := by
    have := (Finset.card_lt_iff_ne_univ _).2 hS0ne
    simpa using this
  -- the root
  let A : Fin S0.card → Q := fun j => x0 (S0.equivFin.symm j)
  have hnot : ¬ Ugood h (Set.range A) m t0 := by
    intro hg
    exact ht0.2 (hBs _ hcard ⟨A, hg⟩)
  simp only [Ugood, not_forall, not_le] at hnot
  obtain ⟨f0, hf0A, hf0⟩ := hnot
  have hf0S : ∀ i ∈ S0, |f0 (x0 i)| < c := by
    intro i hi
    apply hf0A
    refine ⟨S0.equivFin ⟨i, hi⟩, ?_⟩
    simp [A]
  -- bumps
  have hbump : ∀ i : Fin k, ∃ b : ℕ → C(Q, ℝ), (∀ n z, 0 ≤ b n z) ∧
      (i ∉ S0 → ∀ n, b n (X n i) = 1) ∧ ∀ z, ∀ᶠ n in atTop, b n z = 0 := by
    intro i
    by_cases hi : i ∈ S0
    · exact ⟨fun _ => 0, fun _ _ => le_refl _, fun h' => absurd hi h',
        fun _ => Filter.Eventually.of_forall (fun _ => rfl)⟩
    · obtain ⟨b, hb0, hb1, hbz⟩ := bump_seq (fun n => X n i) (x0 i)
        (tendsto_pi_nhds.1 hX i) (fun n hn => hi ((hXS n i).1 hn))
      exact ⟨b, hb0, fun _ => hb1, hbz⟩
  choose b hb0 hb1 hbz using hbump
  have hsum_nn : ∀ n z, 0 ≤ ∑ i, b i n z := fun n z => Finset.sum_nonneg (fun i _ => hb0 i n z)
  let g : ℕ → E := fun n => ⟨fun z => (1 - min 1 (∑ i, b i n z)) * f0 z, by
    have : Continuous (fun z => ∑ i, b i n z) := continuous_finsetSum _ (fun i _ => (b i n).2)
    fun_prop⟩
  have hg_apply : ∀ n z, g n z = (1 - min 1 (∑ i, b i n z)) * f0 z := fun n z => rfl
  have hgU : ∀ n, ∀ y ∈ Set.range (X n), |g n y| < c := by
    rintro n _ ⟨i, rfl⟩
    rw [hg_apply]
    by_cases hi : i ∈ S0
    · have e1 := (hXS n i).2 hi
      rw [e1, abs_mul]
      have h1 : |1 - min 1 (∑ j, b j n (x0 i))| ≤ 1 := by
        have := hsum_nn n (x0 i)
        rw [abs_le]; constructor
        · linarith [min_le_left 1 (∑ j, b j n (x0 i))]
        · linarith [le_min (zero_le_one' ℝ) this]
      calc |1 - min 1 (∑ j, b j n (x0 i))| * |f0 (x0 i)| ≤ 1 * |f0 (x0 i)| := by gcongr
        _ < c := by rw [one_mul]; exact hf0S i hi
    · have h1 : 1 ≤ ∑ j, b j n (X n i) := by
        rw [← hb1 i hi n]
        exact Finset.single_le_sum (fun j _ => hb0 j n (X n i)) (Finset.mem_univ i)
      rw [min_eq_left h1, sub_self, zero_mul, abs_zero]
      exact hcpos
  have hgle : ∀ n, |mu (T n) (h (g n) - h 0)| ≤ 1 := fun n => hXg n (g n) (hgU n)
  have hgconv : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f0 z)) := by
    intro z
    have hev : ∀ᶠ n in atTop, ∀ i, b i n z = 0 := Filter.eventually_all.2 (fun i => hbz i z)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    rw [hg_apply]
    simp [hn]
  have hC := weak_seq h hA g f0 hgconv
  set z : ℕ → E := fun n => h (g n) - h f0 with hz
  have hz0 : ∀ φ : StrongDual ℝ E, Tendsto (fun n => φ (z n)) atTop (𝓝 0) := by
    intro φ
    have := (hC φ).sub_const (φ (h f0))
    simpa [hz, map_sub] using this
  obtain ⟨M, hM⟩ := bdd_seq z hz0
  set w := h f0 - h 0 with hw
  have hTr : Tendsto (fun n => ((T n : unitInterval) : ℝ)) atTop (𝓝 (t0 : ℝ)) :=
    (continuous_subtype_val.tendsto t0).comp hT
  have hAn : Tendsto (fun n => mu (T n) (z n) - mu t0 (z n)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n => 2 * |((T n : unitInterval) : ℝ) - t0| * M) atTop (𝓝 0) := by
      have : Tendsto (fun n => |((T n : unitInterval) : ℝ) - t0|) atTop (𝓝 0) := by
        have := (hTr.sub_const (t0 : ℝ)).abs
        simpa using this
      simpa using (this.const_mul 2).mul_const M
    refine squeeze_zero_norm (fun n => ?_) hbd
    rw [Real.norm_eq_abs]
    refine (mu_sub_le (T n) t0 (z n)).trans ?_
    gcongr
    exact hM n
  have hCn : Tendsto (fun n => mu (T n) w) atTop (𝓝 (mu t0 w)) :=
    ((continuous_mu_apply w).tendsto t0).comp hT
  have hsum : Tendsto (fun n => (mu (T n) (z n) - mu t0 (z n)) + mu t0 (z n) + mu (T n) w)
      atTop (𝓝 (0 + 0 + mu t0 w)) := (hAn.add (hz0 (mu t0))).add hCn
  have heq : ∀ n, (mu (T n) (z n) - mu t0 (z n)) + mu t0 (z n) + mu (T n) w
      = mu (T n) (h (g n) - h 0) := by
    intro n
    have : h (g n) - h 0 = z n + w := by
      show h (g n) - h 0 = (h (g n) - h f0) + (h f0 - h 0)
      abel
    rw [this, map_add]; ring
  simp only [heq, zero_add] at hsum
  have hev := (hsum.abs).eventually (lt_mem_nhds hf0)
  obtain ⟨n, hn⟩ := hev.exists
  linarith [hgle n]


lemma finset_pos_min {α : Type*} (F : Finset α) (d : α → ℝ) (hd : ∀ x ∈ F, 0 < d x) :
    ∃ δ > 0, ∀ x ∈ F, δ ≤ d x := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ, hs⟩ := ih (fun x hx => hd x (Finset.mem_insert_of_mem hx))
    refine ⟨min (d a) δ, lt_min (hd a (Finset.mem_insert_self a s)) hδ, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs x hx)

lemma pi_nhds_fin {ι : Type*} (a : ι → ℝ) (V : Set (ι → ℝ)) (hV : V ∈ 𝓝 a) :
    ∃ F : Finset ι, ∃ δ > 0, ∀ b : ι → ℝ, (∀ i ∈ F, |b i - a i| < δ) → b ∈ V := by
  classical
  rw [nhds_pi] at hV
  obtain ⟨⟨I, r⟩, ⟨hI, hr⟩, hsub⟩ :=
    (Filter.hasBasis_pi (fun i => Metric.nhds_basis_ball (x := a i))).mem_iff.1 hV
  obtain ⟨δ, hδ, hδr⟩ := finset_pos_min hI.toFinset r (fun i hi => hr i (hI.mem_toFinset.1 hi))
  refine ⟨hI.toFinset, δ, hδ, fun b hb => hsub ?_⟩
  intro i hi
  have hi' : i ∈ hI.toFinset := hI.mem_toFinset.2 hi
  rw [Metric.mem_ball, Real.dist_eq]
  exact lt_of_lt_of_le (hb i hi') (hδr i hi')

def Ep : Type := E

instance instTopEp : TopologicalSpace Ep :=
  TopologicalSpace.induced (fun f : E => (f : Q → ℝ)) inferInstance

def toEp (f : E) : Ep := f
def ofEp (f : Ep) : E := f
def ofW (y : WeakSpace ℝ E) : E := y
def toW (y : E) : WeakSpace ℝ E := y

lemma nhds_Ep (f : Ep) :
    𝓝 f = Filter.comap (fun g : Ep => ((ofEp g) : Q → ℝ)) (𝓝 ((ofEp f) : Q → ℝ)) :=
  nhds_induced _ _

lemma nhds_W (y : WeakSpace ℝ E) :
    𝓝 y = Filter.comap (fun (y : WeakSpace ℝ E) (l : StrongDual ℝ E) => l (ofW y))
      (𝓝 (fun l : StrongDual ℝ E => l (ofW y))) :=
  nhds_induced _ _

lemma hA_of (e : Ep ≃ₜ WeakSpace ℝ E) :
    ∀ (φ : StrongDual ℝ E) (f0 : E) (ε : ℝ), 0 < ε → ∃ F : Finset Q, ∃ δ > 0, ∀ f : E,
      (∀ x ∈ F, |f x - f0 x| < δ) →
        |φ (ofW (e (toEp f))) - φ (ofW (e (toEp f0)))| < ε := by
  intro φ f0 ε hε
  have hφ : Continuous (fun y : WeakSpace ℝ E => φ (ofW y)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ
  have hc : Continuous (fun f : Ep => φ (ofW (e f))) := hφ.comp e.continuous
  have hmem : {f : Ep | |φ (ofW (e f)) - φ (ofW (e (toEp f0)))| < ε} ∈ 𝓝 (toEp f0) := by
    have ht := hc.tendsto (toEp f0)
    have hb : Metric.ball (φ (ofW (e (toEp f0)))) ε ∈ 𝓝 (φ (ofW (e (toEp f0)))) :=
      Metric.ball_mem_nhds _ hε
    exact ht hb
  rw [nhds_Ep, Filter.mem_comap] at hmem
  obtain ⟨V, hV, hVs⟩ := hmem
  obtain ⟨F, δ, hδ, hF⟩ := pi_nhds_fin _ V hV
  exact ⟨F, δ, hδ, fun f hf => hVs (hF _ hf)⟩

lemma hB_of (e : Ep ≃ₜ WeakSpace ℝ E) :
    ∀ (F : Finset Q) (δ : ℝ), 0 < δ → ∃ Φ : Finset (StrongDual ℝ E), ∃ η > 0, ∀ y : E,
      (∀ φ ∈ Φ, |φ y - φ (ofW (e (toEp 0)))| < η) →
        ∃ f : E, ofW (e (toEp f)) = y ∧ ∀ x ∈ F, |f x| < δ := by
  intro F δ hδ
  let U : Set Ep := {f | ∀ x ∈ F, |(ofEp f) x| < δ}
  have hU : U ∈ 𝓝 (toEp 0) := by
    rw [nhds_Ep]
    refine Filter.mem_comap.2 ⟨{g : Q → ℝ | ∀ x ∈ F, |g x| < δ}, ?_, fun f hf => hf⟩
    apply IsOpen.mem_nhds
    · simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset (fun x _ => isOpen_lt (by fun_prop) continuous_const)
    · intro x _
      show |(0 : E) x| < δ
      simpa using hδ
  have ht := e.symm.continuous.tendsto (e (toEp 0))
  rw [Homeomorph.symm_apply_apply] at ht
  have hpre : e.symm ⁻¹' U ∈ 𝓝 (e (toEp 0)) := ht hU
  rw [nhds_W, Filter.mem_comap] at hpre
  obtain ⟨V, hV, hVs⟩ := hpre
  obtain ⟨Φ, η, hη, hΦ⟩ := pi_nhds_fin _ V hV
  refine ⟨Φ, η, hη, fun y hy => ⟨ofEp (e.symm (toW y)), ?_, ?_⟩⟩
  · show ofW (e (e.symm (toW y))) = y
    rw [e.apply_symm_apply]; rfl
  · exact hVs (a := toW y) (hΦ _ hy)

theorem final : ¬ Nonempty (Ep ≃ₜ WeakSpace ℝ E) := by
  rintro ⟨e⟩
  exact core_false (fun f => ofW (e (toEp f))) (hA_of e) (hB_of e)

end OMA.Aux209608

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_209608.main) := by
  rintro ⟨e⟩
  exact OMA.Aux209608.final ⟨e⟩

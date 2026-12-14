import OMAStatements.S_mo_96538

-- Problem: resampling over Bowen balls
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_96538.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

open MeasureTheory Set
open scoped symmDiff ENNReal

namespace Mo96538

abbrev X := ℤ → Fin 3

noncomputable def ν : Measure (Fin 3) := (3:ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure ν := ⟨by
  simp only [ν, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  norm_num [ENNReal.inv_mul_cancel]⟩

noncomputable def μ : Measure X := Measure.infinitePi (fun _ : ℤ => ν)

instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def Tm (x : X) : X := fun i => x (i + 1)

lemma Tm_iter (n : ℕ) (x : X) : Tm^[n] x = fun j => x (j + n) := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]; funext j; simp only [Tm]; congr 1; push_cast; ring

lemma measurable_Tm : Measurable Tm := measurable_pi_lambda _ (fun i => measurable_pi_apply _)

lemma mp_Tm : MeasurePreserving Tm μ μ := by
  refine ⟨measurable_Tm, ?_⟩
  unfold μ
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply measurable_Tm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  have : Tm ⁻¹' ((s:Set ℤ).pi t) =
      ((s.map (Equiv.addRight (1:ℤ)).toEmbedding : Finset ℤ) : Set ℤ).pi (fun j => t (j - 1)) := by
    ext x; simp only [Tm, Set.mem_pi, Set.mem_preimage, Finset.coe_map, Equiv.coe_toEmbedding,
      Equiv.coe_addRight, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro h j ⟨i, hi, rfl⟩
      convert h i hi using 2; omega
    · intro h i hi
      convert h (i + 1) ⟨i, hi, rfl⟩ using 2; omega
  rw [this, Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_map]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  congr 2
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]
  omega

lemma abs_real_sub_le {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) := by
  have h1 := measureReal_symmDiff_eq (μ := μ) hA hB
  have h2 := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  have h3 := measureReal_inter_add_sdiff (μ := μ) (s := B) hA
  rw [Set.inter_comm] at h3
  have h4 : 0 ≤ μ.real (A \ B) := measureReal_nonneg
  have h5 : 0 ≤ μ.real (B \ A) := measureReal_nonneg
  rw [abs_le]; constructor <;> linarith

lemma indep_shift (C : Set X) (hC : C ∈ measurableCylinders (fun _ : ℤ => Fin 3)) :
    ∃ N : ℕ, ∀ n ≥ N, μ (C ∩ Tm^[n] ⁻¹' C) = μ C * μ C := by
  have hCm := MeasurableSet.of_mem_measurableCylinders hC
  obtain ⟨I, U, hU, rfl⟩ := (mem_measurableCylinders _).1 hC
  refine ⟨2 * I.sup Int.natAbs + 1, fun n hn => ?_⟩
  set J : Finset ℤ := I.map (Equiv.addRight (n:ℤ)).toEmbedding with hJ
  have hdisj : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro i hi hiJ
    rw [hJ, Finset.mem_map] at hiJ
    obtain ⟨i', hi', h⟩ := hiJ
    have h1 : i.natAbs ≤ I.sup Int.natAbs := Finset.le_sup hi
    have h2 : i'.natAbs ≤ I.sup Int.natAbs := Finset.le_sup hi'
    simp at h
    omega
  have hmem : ∀ i : I, (i:ℤ) + n ∈ J := fun i => by
    rw [hJ, Finset.mem_map]; exact ⟨i, i.2, by simp⟩
  have hind := (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℤ => ν)
    (X := fun _ => id) (fun _ => measurable_id)).indepFun_finset I J hdisj
    (fun i => measurable_pi_apply i)
  set g : (J → Fin 3) → (I → Fin 3) := fun z i => z ⟨(i:ℤ) + n, hmem i⟩ with hg
  have hgm : Measurable g := measurable_pi_lambda _ (fun i => measurable_pi_apply _)
  have e1 : Tm^[n] ⁻¹' (cylinder I U) = (fun (a : X) (j : J) => a j) ⁻¹' (g ⁻¹' U) := by
    ext x; simp [cylinder, Tm_iter, hg, Finset.restrict_def]
  have e2 : μ (Tm^[n] ⁻¹' (cylinder I U)) = μ (cylinder I U) :=
    (mp_Tm.iterate n).measure_preimage hCm.nullMeasurableSet
  have := hind.measure_inter_preimage_eq_mul U (g ⁻¹' U) hU (hgm hU)
  rw [e1] at e2 ⊢
  calc μ (cylinder I U ∩ (fun (a : X) (j : J) => a j) ⁻¹' (g ⁻¹' U))
      = μ (cylinder I U) * μ ((fun (a : X) (j : J) => a j) ⁻¹' (g ⁻¹' U)) := this
    _ = _ := by rw [e2]

lemma preErg : PreErgodic Tm μ := by
  refine ⟨fun S hS hTS => ?_⟩
  have hiter : ∀ n : ℕ, Tm^[n] ⁻¹' S = S := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hTS]
  have hp0 : 0 ≤ μ.real S := measureReal_nonneg
  have hp1 : μ.real S ≤ 1 := measureReal_le_one
  have key : ∀ ε > 0, |μ.real S - μ.real S * μ.real S| ≤ 4 * ε := by
    intro ε hε
    obtain ⟨C, hC, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      isSetRing_measurableCylinders
      ⟨{univ}, countable_singleton _, by
        rw [Set.singleton_subset_iff, mem_measurableCylinders]
        exact ⟨∅, univ, MeasurableSet.univ, by simp [cylinder]⟩, by simp⟩
      generateFrom_measurableCylinders.symm hS (ε := ENNReal.ofReal ε) (by simpa using hε)
    have hCm : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
    have hd : μ.real (C ∆ S) ≤ ε := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlt.le
      rwa [ENNReal.toReal_ofReal hε.le] at this
    obtain ⟨N, hN⟩ := indep_shift C hC
    have hcc : μ.real (C ∩ Tm^[N] ⁻¹' C) = μ.real C * μ.real C := by
      simp only [measureReal_def, hN N le_rfl, ENNReal.toReal_mul]
    have hmT : Measurable (Tm^[N]) := (mp_Tm.iterate N).measurable
    have h1 := abs_real_sub_le hCm hS
    have h2 := abs_real_sub_le (hCm.inter (hmT hCm)) (hS.inter (hmT hS))
    rw [hiter N, Set.inter_self, hcc] at h2
    have hsub : (C ∩ Tm^[N] ⁻¹' C) ∆ S ⊆ (C ∆ S) ∪ Tm^[N] ⁻¹' (C ∆ S) := by
      intro x hx
      have hxS : x ∈ S ↔ Tm^[N] x ∈ S := by
        conv_lhs => rw [← hiter N]
        rfl
      simp only [mem_symmDiff, mem_inter_iff, mem_union, mem_preimage] at hx ⊢
      tauto
    have h3 : μ.real ((C ∩ Tm^[N] ⁻¹' C) ∆ S) ≤ μ.real (C ∆ S) + μ.real (C ∆ S) := by
      refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
      have : μ.real (Tm^[N] ⁻¹' (C ∆ S)) = μ.real (C ∆ S) := by
        simp only [measureReal_def,
          (mp_Tm.iterate N).measure_preimage (hCm.symmDiff hS).nullMeasurableSet]
      rw [this]
    have hc0 : 0 ≤ μ.real C := measureReal_nonneg
    have hc1 : μ.real C ≤ 1 := measureReal_le_one
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  have hpp : μ.real S = μ.real S * μ.real S := by
    by_contra hne
    have hpos : 0 < |μ.real S - μ.real S * μ.real S| := abs_pos.2 (sub_ne_zero.2 hne)
    have := key (|μ.real S - μ.real S * μ.real S| / 8) (by positivity)
    linarith
  have h01 : μ.real S = 0 ∨ μ.real S = 1 := by
    rcases eq_or_ne (μ.real S) 0 with h | h
    · exact Or.inl h
    · right
      have : μ.real S * (μ.real S - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h
      · linarith
  rw [Filter.eventuallyConst_set']
  rcases h01 with h | h
  · left
    rw [ae_eq_empty]
    exact (measureReal_eq_zero_iff).1 h
  · right
    rw [ae_eq_univ, prob_compl_eq_zero_iff hS]
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
    exact h

lemma erg : Ergodic Tm μ := ⟨mp_Tm, preErg⟩

/-! ### The neighbourhood relation and the Bowen balls -/

def nb (a : Fin 3) : Set (Fin 3) := {b | a.val + 2 ≠ b.val ∧ b.val + 2 ≠ a.val}

def cnt (a : Fin 3) : ℕ :=
  (Finset.univ.filter (fun b : Fin 3 => a.val + 2 ≠ b.val ∧ b.val + 2 ≠ a.val)).card

def ball (n : ℕ) (x : X) : Set X := {y | ∀ i : ℕ, i < n → y i ∈ nb (x i)}

def A : Set X := {y | y 0 = 1}

lemma nu_finset (s : Finset (Fin 3)) : ν (s : Set (Fin 3)) = (3:ℝ≥0∞)⁻¹ * s.card := by
  simp [ν, Measure.count_apply_finset]

lemma nu_nb (a : Fin 3) : ν (nb a) = (3:ℝ≥0∞)⁻¹ * cnt a := by
  have : nb a = ((Finset.univ.filter
      (fun b : Fin 3 => a.val + 2 ≠ b.val ∧ b.val + 2 ≠ a.val) : Finset (Fin 3)) : Set (Fin 3)) := by
    ext b; simp [nb]
  rw [this, nu_finset]; rfl

lemma cnt_pos (a : Fin 3) : 0 < cnt a := by
  fin_cases a <;> decide

lemma nu_nb_ne_zero (a : Fin 3) : ν (nb a) ≠ 0 := by
  rw [nu_nb]
  have := cnt_pos a
  simp; omega

lemma nu_nb_ne_top (a : Fin 3) : ν (nb a) ≠ ⊤ := measure_ne_top _ _

lemma nu_one : ν {1} = (3:ℝ≥0∞)⁻¹ := by
  have := nu_finset {1}
  simpa using this

lemma one_mem_nb (a : Fin 3) : (1 : Fin 3) ∈ nb a := by
  fin_cases a <;> simp [nb]

lemma ball_eq (n : ℕ) (x : X) :
    ball n x = ((Finset.Ico (0:ℤ) n : Finset ℤ) : Set ℤ).pi (fun j => nb (x j)) := by
  ext y
  simp only [ball, mem_setOf_eq, Set.mem_pi, Finset.coe_Ico, Set.mem_Ico]
  constructor
  · rintro h j ⟨hj0, hj1⟩
    lift j to ℕ using hj0
    exact h j (by exact_mod_cast hj1)
  · intro h i hi
    exact h i ⟨by positivity, by exact_mod_cast hi⟩

lemma A_ball_eq (n : ℕ) (x : X) :
    A ∩ ball (n + 1) x = ((Finset.Ico (0:ℤ) (n + 1 : ℕ) : Finset ℤ) : Set ℤ).pi
      (fun j => if j = 0 then {1} else nb (x j)) := by
  rw [ball_eq]
  ext y
  simp only [A, mem_inter_iff, mem_setOf_eq, Set.mem_pi, Finset.coe_Ico, Set.mem_Ico]
  constructor
  · rintro ⟨h0, h⟩ j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [h0]
    · simpa [hj0] using h j hj
  · intro h
    have h0 : y 0 = 1 := by
      have := h 0 ⟨le_rfl, by positivity⟩
      simpa using this
    refine ⟨h0, fun j hj => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0; rw [h0]; exact one_mem_nb _
    · simpa [hj0] using h j hj

noncomputable def P (n : ℕ) (x : X) : ℝ≥0∞ :=
  ∏ j ∈ (Finset.Ico (0:ℤ) (n + 1 : ℕ)).erase 0, ν (nb (x j))

lemma zero_mem_Ico (n : ℕ) : (0:ℤ) ∈ Finset.Ico (0:ℤ) (n + 1 : ℕ) := by
  rw [Finset.mem_Ico]; exact ⟨le_rfl, by positivity⟩

lemma mu_ball (n : ℕ) (x : X) : μ (ball (n + 1) x) = ν (nb (x 0)) * P n x := by
  rw [ball_eq, μ, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete),
    ← Finset.mul_prod_erase _ _ (zero_mem_Ico n)]
  rfl

lemma mu_A_ball (n : ℕ) (x : X) : μ (A ∩ ball (n + 1) x) = (3:ℝ≥0∞)⁻¹ * P n x := by
  rw [A_ball_eq, μ, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete),
    ← Finset.mul_prod_erase _ _ (zero_mem_Ico n)]
  simp only [if_true, nu_one, P]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [if_neg (Finset.ne_of_mem_erase hj)]

lemma P_ne_zero (n : ℕ) (x : X) : P n x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun j _ => nu_nb_ne_zero _)

lemma P_ne_top (n : ℕ) (x : X) : P n x ≠ ⊤ :=
  ENNReal.prod_ne_top (fun j _ => nu_nb_ne_top _)

noncomputable def g (a : Fin 3) : ℝ := (3:ℝ)⁻¹ / (ν (nb a)).toReal

lemma f_val (n : ℕ) (x : X) :
    (μ (A ∩ ball (n + 1) x)).toReal / (μ (ball (n + 1) x)).toReal = g (x 0) := by
  rw [mu_ball, mu_A_ball, ENNReal.toReal_mul, ENNReal.toReal_mul, g]
  have hP : (P n x).toReal ≠ 0 := (ENNReal.toReal_pos (P_ne_zero n x) (P_ne_top n x)).ne'
  have hN : (ν (nb (x 0))).toReal ≠ 0 :=
    (ENNReal.toReal_pos (nu_nb_ne_zero _) (nu_nb_ne_top _)).ne'
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  field_simp

lemma muA : μ A = (3:ℝ≥0∞)⁻¹ := by
  have h := Measure.infinitePi_map_eval (fun _ : ℤ => ν) (0:ℤ)
  have h2 : A = (fun x : X => x 0) ⁻¹' {1} := by ext y; simp [A]
  rw [h2, μ, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 1), h, nu_one]

lemma measA : MeasurableSet A := by
  have h2 : A = (fun x : X => x 0) ⁻¹' {1} := by ext y; simp [A]
  rw [h2]; exact measurable_pi_apply 0 (measurableSet_singleton 1)

lemma g_vals : g 0 = 1 / 2 ∧ g 1 = 1 / 3 ∧ g 2 = 1 / 2 := by
  have c0 : cnt 0 = 2 := by decide
  have c1 : cnt 1 = 3 := by decide
  have c2 : cnt 2 = 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [g, nu_nb, c0]; simp [ENNReal.toReal_mul]; norm_num
  · rw [g, nu_nb, c1]; simp [ENNReal.toReal_mul]
  · rw [g, nu_nb, c2]; simp [ENNReal.toReal_mul]; norm_num

lemma int_g : ∫ x, g (x 0) ∂μ = 4 / 9 := by
  have h := Measure.infinitePi_map_eval (fun _ : ℤ => ν) (0:ℤ)
  have h1 : ∫ x, g (x 0) ∂μ = ∫ a, g a ∂ν := by
    rw [← h, μ]
    exact (integral_map (measurable_pi_apply 0).aemeasurable
      (Measurable.of_discrete.aestronglyMeasurable)).symm
  rw [h1, integral_fintype Integrable.of_finite, Fin.sum_univ_three]
  have hs : ∀ a : Fin 3, ν.real {a} = 1 / 3 := by
    intro a
    have := nu_finset {a}
    simp only [Finset.coe_singleton, Finset.card_singleton, Nat.cast_one, mul_one] at this
    simp [measureReal_def, this]
  obtain ⟨g0, g1, g2⟩ := g_vals
  rw [hs, hs, hs, g0, g1, g2]
  simp only [smul_eq_mul]
  norm_num

/-! ### The metric -/

lemma close_iff (a b : Fin 3) : |((a:ℕ):ℝ) - ((b:ℕ):ℝ)| < 2 ↔ b ∈ nb a := by
  fin_cases a <;> fin_cases b <;> simp [nb] <;> norm_num

lemma exists_metric : ∃ (m : MetricSpace X) (δ : ℝ), 0 < δ ∧
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      = (Pi.topologicalSpace : TopologicalSpace X) ∧
    ∀ x y : X, @dist X m.toDist x y < δ ↔ y 0 ∈ nb (x 0) := by
  letI d0 : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 (Metric.isBounded_of_compactSpace (s := (univ : Set X)))
  set K : ℝ := |C| + 1 with hK
  have hKpos : 0 < K := by positivity
  have hcont : Continuous (fun x : X => K * (((x 0 : Fin 3) : ℕ) : ℝ)) :=
    continuous_const.mul ((continuous_of_discreteTopology
      (f := fun a : Fin 3 => ((a : ℕ) : ℝ))).comp (continuous_apply 0))
  have hemb := isEmbedding_graph hcont
  refine ⟨(MetricSpace.induced (fun x : X => (x, K * (((x 0 : Fin 3) : ℕ) : ℝ)))
    hemb.injective inferInstance).replaceTopology hemb.eq_induced, 2 * K, by positivity, rfl, ?_⟩
  intro x y
  change max (dist x y) (dist (K * (((x 0 : Fin 3) : ℕ) : ℝ)) (K * (((y 0 : Fin 3) : ℕ) : ℝ)))
    < 2 * K ↔ _
  have h1 : dist x y < 2 * K := by
    have := hC (mem_univ x) (mem_univ y)
    have := le_abs_self C
    linarith
  rw [max_lt_iff, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hKpos, ← close_iff]
  constructor
  · rintro ⟨_, h⟩
    nlinarith
  · intro h
    exact ⟨h1, by nlinarith⟩

end Mo96538

open Mo96538 MeasureTheory Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96538.main) := by
  intro h
  obtain ⟨m, δ, hδ, htop, hd⟩ := exists_metric
  have hcomp : @CompactSpace X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [htop]; infer_instance
  have hbor : @BorelSpace X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      MeasurableSpace.pi := by
    rw [htop]; infer_instance
  have hc1 : @Continuous X X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Tm := by
    rw [htop]; exact continuous_pi (fun i => continuous_apply _)
  have hc2 : @Continuous X X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun (x : X) (i : ℤ) => x (i - 1)) := by
    rw [htop]; exact continuous_pi (fun i => continuous_apply _)
  let T : @Homeomorph X X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    @Homeomorph.mk X X m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      ⟨Tm, fun x i => x (i - 1), fun x => by funext i; simp [Tm], fun x => by funext i; simp [Tm]⟩
      hc1 hc2
  have hApos : 0 < μ A := by rw [muA]; simp
  have key := @h X m hcomp MeasurableSpace.pi hbor T μ inferInstance erg A measA hApos δ hδ
  have hball : ∀ (n : ℕ) (x : X), @OMA.S_mo_96538.bowenBall X m Tm n δ x = ball n x := by
    intro n x
    ext y
    simp only [OMA.S_mo_96538.bowenBall, mem_setOf_eq, ball, hd, Tm_iter, zero_add]
  have hev : ∀ n : ℕ, (∫ x, @OMA.S_mo_96538.f X m MeasurableSpace.pi Tm μ A δ (n + 1) x ∂μ)
      = 4 / 9 := by
    intro n
    rw [← int_g]
    congr 1
    funext x
    simp only [OMA.S_mo_96538.f]
    rw [hball]
    exact f_val n x
  have h2 := key.comp (Filter.tendsto_add_atTop_nat 1)
  have h3 : Filter.Tendsto (fun _ : ℕ => (4 / 9 : ℝ)) Filter.atTop (nhds (μ A).toReal) := by
    refine h2.congr (fun n => ?_)
    exact hev n
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  rw [muA] at h4
  simp at h4
  norm_num at h4

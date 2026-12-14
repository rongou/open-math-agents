import OMAStatements.S_mo_492357

open MeasureTheory ProbabilityTheory

noncomputable section

namespace OMAAux

abbrev P : Measure Bool := (PMF.bernoulli (1/2) (by norm_num)).toMeasure

abbrev μ : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => P)

def ξ (j : ℕ) (ω : ℕ → Bool) : ℝ := cond (ω j) 1 0

lemma ξ_meas (j : ℕ) : Measurable (ξ j) := by
  unfold ξ
  exact (measurable_of_countable (fun b : Bool => cond b (1:ℝ) 0)).comp (measurable_pi_apply j)

lemma ξ_sm (j : ℕ) : StronglyMeasurable (ξ j) := (ξ_meas j).stronglyMeasurable

lemma ξ_indep : iIndepFun ξ μ :=
  iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ (b : Bool) => cond b (1:ℝ) 0)
    (fun _ => measurable_of_countable _)

lemma ξ_int (j : ℕ) : μ[ξ j] = 1/2 := by
  have h := Measure.infinitePi_map_eval (μ := fun _ : ℕ => P) j
  have : μ[ξ j] = ∫ b, cond b (1:ℝ) 0 ∂P := by
    rw [← h, integral_map (measurable_pi_apply j).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [this, PMF.bernoulli_expectation]
  norm_num

def ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) := Filtration.natural ξ ξ_sm

def X (n : ℕ) (ω : ℕ → Bool) : ℝ := ∑ k ∈ Finset.range n, ξ (k+1) ω

lemma ξ_ad (j n : ℕ) (h : j ≤ n) : StronglyMeasurable[ℱ n] (ξ j) :=
  (Filtration.stronglyAdapted_natural ξ_sm j).mono (ℱ.mono h)

lemma X_ad : StronglyAdapted ℱ X := by
  intro n
  have : X n = ∑ k ∈ Finset.range n, ξ (k+1) := by
    funext ω; simp [X, Finset.sum_apply]
  rw [this]
  exact Finset.stronglyMeasurable_sum _ (fun k hk => ξ_ad _ _ (by simp at hk; omega))

lemma ξ_bdd (j : ℕ) (ω : ℕ → Bool) : 0 ≤ ξ j ω ∧ ξ j ω ≤ 1 := by
  unfold ξ; cases ω j <;> simp

lemma ξ_integrable (j : ℕ) : Integrable (ξ j) μ :=
  Integrable.of_bound (ξ_meas j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ξ_bdd j ω])

lemma X_int (n : ℕ) : Integrable (X n) μ := by
  have : X n = ∑ k ∈ Finset.range n, ξ (k+1) := by
    funext ω; simp [X, Finset.sum_apply]
  rw [this]
  exact integrable_finsetSum' _ (fun k _ => ξ_integrable _)

lemma X_succ (n : ℕ) : X (n+1) - X n = ξ (n+1) := by
  funext ω; simp [X, Finset.sum_range_succ]

lemma condExp_ξ (n : ℕ) : μ[ξ (n+1) | ℱ n] =ᵐ[μ] fun _ => (1/2 : ℝ) := by
  have := ξ_indep.condExp_natural_ae_eq_of_lt ξ_sm (Nat.lt_succ_self n)
  rw [ξ_int] at this
  exact this

lemma X_sub : Submartingale X ℱ μ := by
  refine submartingale_of_condExp_sub_nonneg_nat X_ad X_int (fun n => ?_)
  rw [X_succ]
  filter_upwards [condExp_ξ n] with ω h
  rw [h]; norm_num

lemma X_var (n : ℕ) : ∀ᵐ ω ∂μ, (1/4 : ℝ) ≤ condVar (ℱ n) (X (n + 1) - X n) μ ω := by
  rw [X_succ]
  have h1 : (fun ω => (ξ (n+1) ω - (μ[ξ (n+1) | ℱ n]) ω) ^ 2) =ᵐ[μ] fun _ => (1/4 : ℝ) := by
    filter_upwards [condExp_ξ n] with ω h
    rw [h]; unfold ξ; cases ω (n+1) <;> norm_num
  have h2 : condVar (ℱ n) (ξ (n+1)) μ =ᵐ[μ] μ[fun _ => (1/4:ℝ) | ℱ n] := condExp_congr_ae h1
  rw [condExp_const (ℱ.le n)] at h2
  filter_upwards [h2] with ω h
  rw [h]

end OMAAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492357.main) := by
  intro h
  obtain ⟨C, hC, hb⟩ := h OMAAux.μ OMAAux.ℱ OMAAux.X OMAAux.X_sub
    (fun n => Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun k _ => (OMAAux.ξ_bdd _ ω).1)
    ⟨1, fun n => Filter.Eventually.of_forall fun ω => by
      have e := congrFun (OMAAux.X_succ n) ω
      simp only [Pi.sub_apply] at e
      rw [e, abs_le]
      constructor <;> linarith [OMAAux.ξ_bdd (n+1) ω]⟩
    ⟨1/4, by norm_num, OMAAux.X_var⟩
  have hlt := hb 1 one_pos (1/(2*C)) (by positivity)
  have hsub : {ω : ℕ → Bool | ω 1 = false} ⊆ {ω | OMAAux.X 1 ω < 1/(2*C)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    simp [OMAAux.X, OMAAux.ξ, hω]
    positivity
  have hP : OMAAux.μ {ω : ℕ → Bool | ω 1 = false} = 1/2 := by
    have : {ω : ℕ → Bool | ω 1 = false} = (fun x : ℕ → Bool => x 1) ⁻¹' {false} := rfl
    rw [this, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton _),
      Measure.infinitePi_map_eval, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.bernoulli_apply]
    simp
  have hge : (1/2 : ℝ) ≤ OMAAux.μ.real {ω | OMAAux.X 1 ω < 1/(2*C)} := by
    have := measureReal_mono (μ := OMAAux.μ) hsub
    rw [measureReal_def, hP] at this
    simpa using this
  have : C * (1/(2*C)) / Real.sqrt (1:ℕ) = 1/2 := by
    field_simp; simp
  linarith

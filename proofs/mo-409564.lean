import OMAStatements.S_mo_409564

/-!
# Proof of mo-409564: A rank-one obstruction for the entrywise Gram square

Proves `OMA.S_mo_409564.main`:
1. Quadratic forms of `gram X` in `first d` and `uniform d` converge in probability to `1`.
2. Quadratic form of `entrywiseSquare X` in `first d` converges in probability to `1`,
   and in `uniform d` converges in probability to `3` (diagonal `1` + off-diagonal `2`).
3. Consequently, for all constants `a b : ℝ`, the operator-norm approximation error
   `entrywiseSquare X - (a • gram X + b • 1)` exceeds `1/2` with probability tending to `1`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology NNReal

namespace Proof409564

open OMA.S_mo_409564

/-! ### Basic probability measure instances and Gaussian moments -/

lemma isProb_gaussian : IsProbabilityMeasure (gaussianReal 0 1) := by infer_instance

lemma isProb_row (d : ℕ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
  Measure.pi.instIsProbabilityMeasure _

lemma isProb_sampleLaw (d : ℕ) : IsProbabilityMeasure (sampleLaw d) := by
  have : ∀ _ : Rows d, IsProbabilityMeasure (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    fun _ => isProb_row d
  exact Measure.pi.instIsProbabilityMeasure _

lemma integrable_pow_gaussian (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem : MemLp (id : ℝ → ℝ) (k : ℕ) (gaussianReal 0 1) :=
      memLp_id_gaussianReal (μ := 0) (v := 1) (k : NNReal)
    have hnorm : Integrable (fun x : ℝ => ‖x‖ ^ k) (gaussianReal 0 1) :=
      hmem.integrable_norm_pow hk
    refine hnorm.mono' (Continuous.aestronglyMeasurable (continuous_pow k)) ?_
    filter_upwards with x
    simp [Real.norm_eq_abs]

lemma integral_gaussian_zero :
    ∫ x : ℝ, x ^ 0 ∂(gaussianReal 0 1) = 1 := by
  have := isProb_gaussian
  simp

lemma integral_gaussian_one :
    ∫ x : ℝ, x ^ 1 ∂(gaussianReal 0 1) = 0 := by
  simp [integral_id_gaussianReal]

lemma integral_gaussian_two :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have hveq := variance_eq_integral (X := fun x : ℝ => x) (μ := gaussianReal 0 1)
    measurable_id.aemeasurable
  rw [hveq, integral_id_gaussianReal] at hvar
  simpa using hvar

lemma integral_gaussian_odd {k : ℕ} (hk : Odd k) :
    ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1) = 0 := by
  rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have hsym : ∀ x : ℝ, gaussianPDFReal 0 1 (-x) • (-x) ^ k =
      - (gaussianPDFReal 0 1 x • x ^ k) := by
    intro x
    rw [smul_eq_mul, smul_eq_mul, hk.neg_pow, gaussianPDFReal_def]
    dsimp only
    simp only [sub_zero, neg_sq]
    ring
  have hneg := integral_neg_eq_self (fun x : ℝ => gaussianPDFReal 0 1 x • x ^ k) volume
  have hneg2 : ∫ x : ℝ, gaussianPDFReal 0 1 (-x) • (-x) ^ k =
      - ∫ x : ℝ, gaussianPDFReal 0 1 x • x ^ k := by
    simp_rw [hsym, integral_neg]
  linarith

lemma integrable_pow_mul_exp_gaussian (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) volume := by
  have h1 : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := integrable_pow_gaussian k
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at h1
  have hm : Measurable (gaussianPDF 0 1) := by
    unfold gaussianPDF gaussianPDFReal
    fun_prop
  have hlt : ∀ᵐ x ∂volume, gaussianPDF 0 1 x < ⊤ :=
    ae_of_all _ (fun x => by simp [gaussianPDF_def])
  have h2 := (integrable_withDensity_iff hm hlt).mp h1
  have h3 : Integrable (fun x : ℝ =>
      √(2 * Real.pi * 1) * (x ^ k * (gaussianPDF 0 1 x).toReal)) volume :=
    h2.const_mul (√(2 * Real.pi * 1))
  refine h3.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [gaussianPDF_def]
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  have hpi : √(2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

lemma tendsto_pow_three_exp_atTop :
    Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hlim : Tendsto (fun x : ℝ => 4 * ((x ^ 2 / 2) ^ 2 * Real.exp (-(x ^ 2 / 2))))
      atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hhalf
    simpa [Function.comp_def, mul_zero] using h1.const_mul 4
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hpow : x ^ 3 ≤ x ^ 4 := by
      have : x ^ 3 * 1 ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hx (by positivity)
      linarith
    have hexp : -x ^ 2 / 2 = -(x ^ 2 / 2) := by ring
    rw [hexp]
    calc x ^ 3 * Real.exp (-(x ^ 2 / 2))
        ≤ x ^ 4 * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = 4 * ((x ^ 2 / 2) ^ 2 * Real.exp (-(x ^ 2 / 2))) := by ring

lemma tendsto_pow_three_exp_atBot :
    Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  have h := tendsto_pow_three_exp_atTop.comp tendsto_neg_atBot_atTop
  have hneg : Tendsto (fun x : ℝ => -(x ^ 3 * Real.exp (-x ^ 2 / 2))) atBot (𝓝 0) := by
    refine h.congr (fun x => ?_)
    simp only [Function.comp_def]
    have hsq2 : (-x) ^ 3 = -x ^ 3 := by ring
    have hexp : -(-x) ^ 2 / 2 = -x ^ 2 / 2 := by ring
    rw [hsq2, hexp]
    ring
  simpa using hneg.neg

lemma integral_gaussian_four :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  let f : ℝ → ℝ := fun x => x ^ 3 * Real.exp (-x ^ 2 / 2)
  let f' : ℝ → ℝ := fun x => (3 * x ^ 2 - x ^ 4) * Real.exp (-x ^ 2 / 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
      simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
        (Real.exp (-x ^ 2 / 2) * (-x)) x := by
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-(2 * x ^ (2 - 1)) / 2) x :=
        (hasDerivAt_pow 2 x).neg.div_const 2
      have hpow : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        rwa [show -(2 * x ^ (2 - 1)) / 2 = -x by simp; ring] at hsq
      exact hpow.exp
    have hmul : f' x = 3 * x ^ 2 * Real.exp (-x ^ 2 / 2) +
        x ^ 3 * (Real.exp (-x ^ 2 / 2) * (-x)) := by
      dsimp only [f']
      ring
    rw [hmul]
    exact h1.mul h2
  have hf' : Integrable f' volume := by
    have h2 := (integrable_pow_mul_exp_gaussian 2).const_mul 3
    have h4 := integrable_pow_mul_exp_gaussian 4
    refine (h2.sub h4).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, f']
    ring
  have hibp := integral_of_hasDerivAt_of_tendsto hderiv hf'
    tendsto_pow_three_exp_atBot tendsto_pow_three_exp_atTop
  have hsplit : ∫ x : ℝ, f' x =
      3 * (∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2)) -
      (∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2 / 2)) := by
    have hsub : (fun x : ℝ => f' x) =
        (fun x : ℝ => 3 * (x ^ 2 * Real.exp (-x ^ 2 / 2)) -
          x ^ 4 * Real.exp (-x ^ 2 / 2)) := by
      funext x; simp only [f']; ring
    rw [hsub, integral_sub ((integrable_pow_mul_exp_gaussian 2).const_mul 3)
      (integrable_pow_mul_exp_gaussian 4), integral_const_mul]
  rw [hibp, sub_self] at hsplit
  have h42 : ∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2 / 2) =
      3 * ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2) := by linarith
  have h_eq (k : ℕ) :
      ∫ x : ℝ, x ^ k ∂(gaussianReal 0 1) =
        (√(2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ k * Real.exp (-x ^ 2 / 2) := by
    rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
    have hmul : (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ k) =
        (fun x : ℝ => (√(2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-x ^ 2 / 2))) := by
      funext x; ring
    rw [hmul, integral_const_mul]
  rw [h_eq 4, h42, mul_left_comm, ← h_eq 2, integral_gaussian_two, mul_one]

/-! ### Monomial integration on the Gaussian sample matrix -/

def prodList {d : ℕ} (L : List (Rows d × Fin d)) (X : Samples d) : ℝ :=
  (L.map fun p => X p.1 p.2).prod

lemma prodList_cons {d : ℕ} (p : Rows d × Fin d) (L : List (Rows d × Fin d)) (X : Samples d) :
    prodList (p :: L) X = X p.1 p.2 * prodList L X := rfl

lemma prodList_eq_prod_pow {d : ℕ} (L : List (Rows d × Fin d)) (X : Samples d) :
    prodList L X = ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (L.count (i, k)) := by
  induction L with
  | nil => simp [prodList]
  | cons p L ih =>
    rw [prodList_cons, ih]
    have hcount : ∀ i k, (p :: L).count (i, k) =
        L.count (i, k) + if (i, k) = p then 1 else 0 := by
      intro i k
      by_cases h : (i, k) = p
      · subst h; simp [List.count_cons_self]
      · rw [List.count_cons_of_ne (Ne.symm h)]; simp [h]
    simp_rw [hcount]
    have hpow : ∀ i k, (X i k) ^ (L.count (i, k) + if (i, k) = p then 1 else 0) =
        (X i k) ^ (L.count (i, k)) * (if (i, k) = p then X i k else 1) := by
      intro i k
      split_ifs <;> simp [pow_succ]
    simp_rw [hpow, Finset.prod_mul_distrib]
    have hsingle : (∏ i : Rows d, ∏ k : Fin d, if (i, k) = p then X i k else 1) = X p.1 p.2 := by
      have hinner : ∀ i : Rows d, (∏ k : Fin d, if (i, k) = p then X i k else 1) =
          if i = p.1 then X p.1 p.2 else 1 := by
        intro i
        by_cases hi : i = p.1
        · subst hi
          rw [if_pos rfl]
          trans (∏ k : Fin d, if k = p.2 then X p.1 p.2 else 1)
          · refine Finset.prod_congr rfl fun k _ => ?_
            by_cases hk : k = p.2
            · subst hk; simp
            · have hne : (p.1, k) ≠ p := fun h => hk (congrArg Prod.snd h)
              simp [hk, hne]
          · simp
        · rw [if_neg hi]
          refine Finset.prod_eq_one fun k _ => ?_
          have hne : (i, k) ≠ p := fun h => hi (congrArg Prod.fst h)
          simp [hne]
      simp_rw [hinner]
      simp
    rw [hsingle]
    ring

lemma integrable_prodList {d : ℕ} (L : List (Rows d × Fin d)) :
    Integrable (prodList L) (sampleLaw d) := by
  have : ∀ _ : Rows d, IsProbabilityMeasure (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    fun _ => isProb_row d
  have h1 : ∀ i : Rows d, Integrable
      (fun row : Fin d → ℝ => ∏ k : Fin d, (row k) ^ (L.count (i, k)))
      (Measure.pi fun _ : Fin d => gaussianReal 0 1) := by
    intro i
    exact Integrable.fintype_prod fun k => integrable_pow_gaussian (L.count (i, k))
  have h2 := Integrable.fintype_prod h1
  have h3 : Integrable (prodList L) (Measure.pi fun _ : Rows d =>
      Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    h2.congr (ae_of_all _ fun X => (prodList_eq_prod_pow L X).symm)
  exact h3

lemma integral_prodList {d : ℕ} (L : List (Rows d × Fin d)) :
    ∫ X : Samples d, prodList L X ∂(sampleLaw d) =
      ∏ i : Rows d, ∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (i, k)) ∂(gaussianReal 0 1) := by
  have : ∀ _ : Rows d, IsProbabilityMeasure (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    fun _ => isProb_row d
  have h_eq : (fun X : Samples d => prodList L X) =
      (fun X : Samples d => ∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (L.count (i, k))) := by
    funext X; exact prodList_eq_prod_pow L X
  rw [h_eq]
  change ∫ X : Rows d → Fin d → ℝ, (∏ i : Rows d, ∏ k : Fin d, (X i k) ^ (L.count (i, k)))
      ∂(Measure.pi fun _ : Rows d => Measure.pi fun _ : Fin d => gaussianReal 0 1) =
    ∏ i : Rows d, ∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (i, k)) ∂(gaussianReal 0 1)
  rw [integral_fintype_prod_eq_prod (fun i (row : Fin d → ℝ) => ∏ k : Fin d, (row k) ^ (L.count (i, k)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact integral_fintype_prod_eq_prod (fun k (x : ℝ) => x ^ (L.count (i, k)))

lemma integral_prodList_eq_zero_of_odd {d : ℕ} (L : List (Rows d × Fin d))
    (p : Rows d × Fin d) (hp : Odd (L.count p)) :
    ∫ X : Samples d, prodList L X ∂(sampleLaw d) = 0 := by
  rw [integral_prodList]
  refine Finset.prod_eq_zero (Finset.mem_univ p.1) ?_
  refine Finset.prod_eq_zero (Finset.mem_univ p.2) ?_
  exact integral_gaussian_odd hp

lemma integral_prodList_eq_one_of_count_zero_or_two {d : ℕ} (L : List (Rows d × Fin d))
    (h : ∀ p, L.count p = 0 ∨ L.count p = 2) :
    ∫ X : Samples d, prodList L X ∂(sampleLaw d) = 1 := by
  rw [integral_prodList]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
  rcases h (i, k) with h0 | h2
  · rw [h0]; exact integral_gaussian_zero
  · rw [h2]; exact integral_gaussian_two

lemma odd_count_of_four {α : Type*} [BEq α] [LawfulBEq α] (a b c d : α)
    (h : ¬ ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    ∃ x, Odd ([a, b, c, d].count x) := by
  by_cases hab : a = b
  · subst hab
    have hcd : c ≠ d := fun h1 => h (Or.inl ⟨rfl, h1⟩)
    by_cases hca : c = a
    · subst hca
      refine ⟨d, ?_⟩
      simp [hcd, hcd.symm]
    · refine ⟨c, ?_⟩
      simp [Ne.symm hca, hcd]
  · by_cases hac : a = c
    · subst hac
      have hbd : b ≠ d := fun h1 => h (Or.inr (Or.inl ⟨rfl, h1⟩))
      refine ⟨b, ?_⟩
      simp [hab, hbd.symm]
    · by_cases had : a = d
      · subst had
        have hbc : b ≠ c := fun h1 => h (Or.inr (Or.inr ⟨rfl, h1⟩))
        refine ⟨b, ?_⟩
        simp [hab, hbc.symm]
      · refine ⟨a, ?_⟩
        simp [Ne.symm hab, Ne.symm hac, Ne.symm had]

lemma count_four_list {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] (a b c d x : α) :
    [a, b, c, d].count x =
      (if a = x then 1 else 0) + (if b = x then 1 else 0) +
      (if c = x then 1 else 0) + (if d = x then 1 else 0) := by
  have hc : ∀ u : α, ∀ L : List α, (u :: L).count x = (if u = x then 1 else 0) + L.count x := by
    intro u L
    by_cases h : u = x
    · subst h; simp [List.count_cons_self]; omega
    · rw [List.count_cons_of_ne (by simp [h]), if_neg h, zero_add]
  simp [hc]
  omega

lemma integral_prodList_two {d : ℕ} (p₁ p₂ : Rows d × Fin d) :
    ∫ X : Samples d, prodList [p₁, p₂] X ∂(sampleLaw d) = if p₁ = p₂ then 1 else 0 := by
  by_cases h : p₁ = p₂
  · subst h
    rw [if_pos rfl]
    refine integral_prodList_eq_one_of_count_zero_or_two [p₁, p₁] fun q => ?_
    by_cases hq : q = p₁
    · subst hq; simp
    · simp [Ne.symm hq]
  · rw [if_neg h]
    refine integral_prodList_eq_zero_of_odd [p₁, p₂] p₁ ?_
    simp [h]

lemma prod_four_count_range {α : Type*} [Fintype α] [BEq α] [LawfulBEq α]
    (a₁ a₂ a₃ a₄ : α) :
    (0 ≤ ∏ x : α, ∫ t : ℝ, t ^ ([a₁, a₂, a₃, a₄].count x) ∂(gaussianReal 0 1)) ∧
    (∏ x : α, ∫ t : ℝ, t ^ ([a₁, a₂, a₃, a₄].count x) ∂(gaussianReal 0 1) ≤ 3) := by
  let L := [a₁, a₂, a₃, a₄]
  have hle : ∀ x, L.count x ≤ 4 := fun x =>
    (List.count_le_length).trans (by simp [L])
  by_cases hodd : ∃ x, Odd (L.count x)
  · rcases hodd with ⟨x, hx⟩
    have hzero : ∏ y : α, ∫ t : ℝ, t ^ (L.count y) ∂(gaussianReal 0 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) (integral_gaussian_odd hx)
    rw [hzero]
    exact ⟨le_rfl, by norm_num⟩
  · push Not at hodd
    have hnn : ∀ x, 0 ≤ ∫ t : ℝ, t ^ (L.count x) ∂(gaussianReal 0 1) := by
      intro x
      have hev : Even (L.count x) := Nat.not_odd_iff_even.mp (hodd x)
      have hx4 := hle x
      rcases hev with ⟨m, hm⟩
      have hm2 : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases hm2 with rfl | rfl | rfl
      · simp [hm]
      · simp [hm, integral_gaussian_two]
      · simp [hm, integral_gaussian_four]
    refine ⟨Finset.prod_nonneg fun x _ => hnn x, ?_⟩
    by_cases h4 : ∃ x₀, L.count x₀ = 4
    · rcases h4 with ⟨x₀, hx₀⟩
      have hall : a₁ = x₀ ∧ a₂ = x₀ ∧ a₃ = x₀ ∧ a₄ = x₀ := by
        by_contra hcon
        have hlt : L.count x₀ < 4 := by
          simp only [L, List.count_cons, List.count_nil, zero_add, beq_iff_eq]
          by_cases h1 : a₁ = x₀ <;> by_cases h2 : a₂ = x₀ <;>
            by_cases h3 : a₃ = x₀ <;> by_cases h4' : a₄ = x₀
          · exact absurd ⟨h1, h2, h3, h4'⟩ hcon
          all_goals simp [h1, h2, h3, h4']
        omega
      rcases hall with ⟨ha1, ha2, ha3, ha4⟩
      have hprod : ∏ x : α, ∫ t : ℝ, t ^ (L.count x) ∂(gaussianReal 0 1) = 3 := by
        rw [Finset.prod_eq_single x₀]
        · simp [L, ha1, ha2, ha3, ha4, integral_gaussian_four]
        · intro x _ hx
          simp [L, ha1, ha2, ha3, ha4, Ne.symm hx]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hprod]
    · push Not at h4
      have h1 : ∀ x, ∫ t : ℝ, t ^ (L.count x) ∂(gaussianReal 0 1) ≤ 1 := by
        intro x
        have hev : Even (L.count x) := Nat.not_odd_iff_even.mp (hodd x)
        have hx4 := hle x
        have hne4 := h4 x
        rcases hev with ⟨m, hm⟩
        have hm2 : m = 0 ∨ m = 1 := by omega
        rcases hm2 with rfl | rfl
        · simp [hm]
        · simp [hm, integral_gaussian_two]
      calc ∏ x : α, ∫ t : ℝ, t ^ (L.count x) ∂(gaussianReal 0 1)
          ≤ ∏ _x : α, (1 : ℝ) :=
            Finset.prod_le_prod (fun x _ => hnn x) fun x _ => h1 x
        _ = 1 := by simp
        _ ≤ 3 := by norm_num

lemma integral_prodList_four_le_three {d : ℕ} (p₁ p₂ p₃ p₄ : Rows d × Fin d) :
    ∫ X : Samples d, prodList [p₁, p₂, p₃, p₄] X ∂(sampleLaw d) ≤ 3 := by
  rw [integral_prodList, ← Fintype.prod_prod_type']
  exact (prod_four_count_range (α := Rows d × Fin d) p₁ p₂ p₃ p₄).2

lemma count_two_rows {d : ℕ} (i j : Rows d) (hij : i ≠ j) (k₁ k₂ : Fin d) (r : Rows d) (k : Fin d) :
    ([(i, k₁), (j, k₁), (i, k₂), (j, k₂)].count (r, k)) =
      (if r = i then [k₁, k₂].count k else 0) + (if r = j then [k₁, k₂].count k else 0) := by
  simp only [List.count_cons, List.count_nil, zero_add, beq_iff_eq, Prod.mk.injEq]
  by_cases hri : r = i
  · subst hri
    simp [hij, hij.symm]
  · by_cases hrj : r = j
    · subst hrj
      simp [hij, hij.symm]
    · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]

lemma count_four_rows_two_pairs {d : ℕ} (i₁ j₁ i₂ j₂ : Rows d)
    (hij1 : i₁ ≠ j₁) (hij2 : i₂ ≠ j₂)
    (hi12 : i₁ ≠ i₂) (hi1j2 : i₁ ≠ j₂) (hj1i2 : j₁ ≠ i₂) (hj1j2 : j₁ ≠ j₂)
    (k₁ k₂ k₃ k₄ : Fin d) (r : Rows d) (k : Fin d) :
    ([(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂), (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)].count (r, k)) =
      (if r = i₁ then [k₁, k₂].count k else 0) + (if r = j₁ then [k₁, k₂].count k else 0) +
      (if r = i₂ then [k₃, k₄].count k else 0) + (if r = j₂ then [k₃, k₄].count k else 0) := by
  simp only [List.count_cons, List.count_nil, zero_add, beq_iff_eq, Prod.mk.injEq]
  by_cases h1 : r = i₁
  · subst h1
    simp [hij1, hij1.symm, hi12, hi12.symm, hi1j2, hi1j2.symm]
  · by_cases h2 : r = j₁
    · subst h2
      simp [hij1, hij1.symm, hj1i2, hj1i2.symm, hj1j2, hj1j2.symm]
    · by_cases h3 : r = i₂
      · subst h3
        simp [hi12, hi12.symm, hj1i2, hj1i2.symm, hij2, hij2.symm]
      · by_cases h4 : r = j₂
        · subst h4
          simp [hi1j2, hi1j2.symm, hj1j2, hj1j2.symm, hij2, hij2.symm]
        · simp [h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

lemma integral_prodList_eight_disjoint {d : ℕ}
    (i₁ j₁ i₂ j₂ : Rows d)
    (hij1 : i₁ ≠ j₁) (hij2 : i₂ ≠ j₂)
    (hi12 : i₁ ≠ i₂) (hi1j2 : i₁ ≠ j₂) (hj1i2 : j₁ ≠ i₂) (hj1j2 : j₁ ≠ j₂)
    (k₁ k₂ k₃ k₄ : Fin d) :
    ∫ X : Samples d,
        prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂),
          (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X ∂(sampleLaw d) =
      if k₁ = k₂ ∧ k₃ = k₄ then 1 else 0 := by
  let L : List (Rows d × Fin d) :=
    [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂), (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)]
  have hcnt := count_four_rows_two_pairs i₁ j₁ i₂ j₂ hij1 hij2 hi12 hi1j2 hj1i2 hj1j2 k₁ k₂ k₃ k₄
  by_cases h12 : k₁ = k₂
  · subst h12
    by_cases h34 : k₃ = k₄
    · subst h34
      rw [if_pos ⟨rfl, rfl⟩]
      refine integral_prodList_eq_one_of_count_zero_or_two L fun ⟨r, k⟩ => ?_
      rw [hcnt r k]
      by_cases h1 : r = i₁
      · subst h1
        simp only [hij1, hi12, hi1j2, ↓reduceIte, add_zero]
        by_cases hk : k = k₁ <;> simp [hk, Ne.symm]
      · by_cases h2 : r = j₁
        · subst h2
          simp only [hij1.symm, hj1i2, hj1j2, ↓reduceIte, zero_add, add_zero]
          by_cases hk : k = k₁ <;> simp [hk, Ne.symm]
        · by_cases h3 : r = i₂
          · subst h3
            simp only [hi12.symm, hj1i2.symm, hij2, ↓reduceIte, zero_add, add_zero]
            by_cases hk : k = k₃ <;> simp [hk, Ne.symm]
          · by_cases h4 : r = j₂
            · subst h4
              simp only [hi1j2.symm, hj1j2.symm, hij2.symm, ↓reduceIte, zero_add]
              by_cases hk : k = k₃ <;> simp [hk, Ne.symm]
            · simp [h1, h2, h3, h4]
    · rw [if_neg (fun h => h34 h.2)]
      refine integral_prodList_eq_zero_of_odd L (i₂, k₃) ?_
      rw [hcnt i₂ k₃]
      simp [hi12.symm, hj1i2.symm, hij2, h34]
  · rw [if_neg (fun h => h12 h.1)]
    refine integral_prodList_eq_zero_of_odd L (i₁, k₁) ?_
    rw [hcnt i₁ k₁]
    simp [hij1, hi12, hi1j2, h12]

lemma count_two_rows_four {d : ℕ} (i j : Rows d) (hij : i ≠ j) (k₁ k₂ k₃ k₄ : Fin d)
    (r : Rows d) (k : Fin d) :
    ([(i, k₁), (j, k₁), (i, k₂), (j, k₂), (i, k₃), (j, k₃), (i, k₄), (j, k₄)].count (r, k)) =
      (if r = i then [k₁, k₂, k₃, k₄].count k else 0) +
      (if r = j then [k₁, k₂, k₃, k₄].count k else 0) := by
  simp only [List.count_cons, List.count_nil, zero_add, beq_iff_eq, Prod.mk.injEq]
  by_cases hri : r = i
  · subst hri
    simp [hij, hij.symm]
  · by_cases hrj : r = j
    · subst hrj
      simp [hij, hij.symm]
    · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]

lemma integral_prodList_eight_pair_le_nine {d : ℕ}
    (i j : Rows d) (hij : i ≠ j) (k₁ k₂ k₃ k₄ : Fin d) :
    ∫ X : Samples d,
        prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂),
          (i, k₃), (j, k₃), (i, k₄), (j, k₄)] X ∂(sampleLaw d) ≤
      if (k₁ = k₂ ∧ k₃ = k₄) ∨ (k₁ = k₃ ∧ k₂ = k₄) ∨ (k₁ = k₄ ∧ k₂ = k₃) then 9 else 0 := by
  let L : List (Rows d × Fin d) :=
    [(i, k₁), (j, k₁), (i, k₂), (j, k₂), (i, k₃), (j, k₃), (i, k₄), (j, k₄)]
  have hcnt := count_two_rows_four i j hij k₁ k₂ k₃ k₄
  have hcount_i : ∀ k : Fin d, L.count (i, k) = [k₁, k₂, k₃, k₄].count k := fun k => by
    rw [hcnt i k]; simp [hij]
  have hcount_j : ∀ k : Fin d, L.count (j, k) = [k₁, k₂, k₃, k₄].count k := fun k => by
    rw [hcnt j k]; simp [hij.symm]
  have hcount_other : ∀ r : Rows d, r ≠ i → r ≠ j → ∀ k : Fin d, L.count (r, k) = 0 :=
    fun r hri hrj k => by rw [hcnt r k]; simp [hri, hrj]
  by_cases hpair : (k₁ = k₂ ∧ k₃ = k₄) ∨ (k₁ = k₃ ∧ k₂ = k₄) ∨ (k₁ = k₄ ∧ k₂ = k₃)
  · rw [if_pos hpair, integral_prodList]
    have hprod_eq :
        (∏ r : Rows d, ∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1)) =
          (∏ k : Fin d, ∫ x : ℝ, x ^ ([k₁, k₂, k₃, k₄].count k) ∂(gaussianReal 0 1)) *
          (∏ k : Fin d, ∫ x : ℝ, x ^ ([k₁, k₂, k₃, k₄].count k) ∂(gaussianReal 0 1)) := by
      have h1 : ∀ r : Rows d, r ≠ i → r ≠ j →
          (∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1)) = 1 := by
        intro r hri hrj
        refine Finset.prod_eq_one fun k _ => ?_
        simp [hcount_other r hri hrj k]
      have hs1 : (∏ r : Rows d, ∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1)) =
          (∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (i, k)) ∂(gaussianReal 0 1)) *
          ∏ r ∈ Finset.univ.erase i, ∏ k : Fin d,
            ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1) :=
        (Finset.mul_prod_erase Finset.univ
          (fun r : Rows d => ∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1))
          (Finset.mem_univ i)).symm
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hs2 : (∏ r ∈ Finset.univ.erase i, ∏ k : Fin d,
            ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1)) =
          (∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (j, k)) ∂(gaussianReal 0 1)) *
          ∏ r ∈ (Finset.univ.erase i).erase j, ∏ k : Fin d,
            ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1) :=
        (Finset.mul_prod_erase (Finset.univ.erase i)
          (fun r : Rows d => ∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1))
          hjmem).symm
      have hrest : ∏ r ∈ (Finset.univ.erase i).erase j,
          ∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (r, k)) ∂(gaussianReal 0 1) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        rw [Finset.mem_erase] at hr
        have hrj := hr.1
        rw [Finset.mem_erase] at hr
        exact h1 r hr.2.1 hrj
      rw [hs1, hs2, hrest, mul_one]
      have hi_eq : (∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (i, k)) ∂(gaussianReal 0 1)) =
          ∏ k : Fin d, ∫ x : ℝ, x ^ ([k₁, k₂, k₃, k₄].count k) ∂(gaussianReal 0 1) :=
        Finset.prod_congr rfl fun k _ => by rw [hcount_i k]
      have hj_eq : (∏ k : Fin d, ∫ x : ℝ, x ^ (L.count (j, k)) ∂(gaussianReal 0 1)) =
          ∏ k : Fin d, ∫ x : ℝ, x ^ ([k₁, k₂, k₃, k₄].count k) ∂(gaussianReal 0 1) :=
        Finset.prod_congr rfl fun k _ => by rw [hcount_j k]
      rw [hi_eq, hj_eq]
    rw [hprod_eq]
    have hrange := prod_four_count_range k₁ k₂ k₃ k₄
    nlinarith [hrange.1, hrange.2]
  · rw [if_neg hpair]
    rcases odd_count_of_four k₁ k₂ k₃ k₄ hpair with ⟨k₀, hk₀⟩
    rw [integral_prodList_eq_zero_of_odd L (i, k₀) (by rw [hcount_i k₀]; exact hk₀)]

/-! ### Helper sum identities -/

lemma sum_four_eq_pair1 {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (∑ a₁ : α, ∑ a₂ : α, ∑ a₃ : α, ∑ a₄ : α,
      if a₁ = a₂ ∧ a₃ = a₄ then c else 0) = (Fintype.card α : ℝ) ^ 2 * c := by
  have hinner : ∀ a₁ a₂ a₃ : α, (∑ a₄ : α, if a₁ = a₂ ∧ a₃ = a₄ then c else 0) =
      if a₁ = a₂ then c else 0 := by
    intro a₁ a₂ a₃
    by_cases h : a₁ = a₂
    · subst h; simp
    · simp [h]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrow : ∀ x : α, (∑ y : α, if x = y then c else 0) = c := fun x => by simp
  simp_rw [← Finset.mul_sum, hrow]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_four_eq_pair2 {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (∑ a₁ : α, ∑ a₂ : α, ∑ a₃ : α, ∑ a₄ : α,
      if a₁ = a₃ ∧ a₂ = a₄ then c else 0) = (Fintype.card α : ℝ) ^ 2 * c := by
  have hinner : ∀ a₁ a₂ : α,
      (∑ a₃ : α, ∑ a₄ : α, if a₁ = a₃ ∧ a₂ = a₄ then c else 0) = c := by
    intro a₁ a₂
    rw [Finset.sum_eq_single a₁, Finset.sum_eq_single a₂]
    · simp
    · intro a₄ _ ha4; simp [ha4.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a₃ _ ha3; simp [ha3.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp [hinner]
  ring

lemma sum_four_eq_pair3 {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (∑ a₁ : α, ∑ a₂ : α, ∑ a₃ : α, ∑ a₄ : α,
      if a₁ = a₄ ∧ a₂ = a₃ then c else 0) = (Fintype.card α : ℝ) ^ 2 * c := by
  have hinner : ∀ a₁ a₂ : α,
      (∑ a₃ : α, ∑ a₄ : α, if a₁ = a₄ ∧ a₂ = a₃ then c else 0) = c := by
    intro a₁ a₂
    rw [Finset.sum_eq_single a₂, Finset.sum_eq_single a₁]
    · simp
    · intro a₄ _ ha4; simp [ha4.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro a₃ _ ha3; simp [ha3.symm]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp [hinner]
  ring

lemma sum_four_hit1 {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (∑ a₁ : α, ∑ _j₁ : α, ∑ a₂ : α, ∑ _j₂ : α, if a₁ = a₂ then c else 0) =
      (Fintype.card α : ℝ) ^ 3 * c := by
  have h : ∀ x : α, (∑ y : α, if x = y then c else 0) = c := fun x => by simp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum, h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_four_hit2 {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (∑ a₁ : α, ∑ _j₁ : α, ∑ _a₂ : α, ∑ j₂ : α, if a₁ = j₂ then c else 0) =
      (Fintype.card α : ℝ) ^ 3 * c := by
  have h : ∀ x : α, (∑ y : α, if x = y then c else 0) = c := fun x => by simp
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_four_hit3 {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (∑ _a₁ : α, ∑ j₁ : α, ∑ a₂ : α, ∑ _j₂ : α, if j₁ = a₂ then c else 0) =
      (Fintype.card α : ℝ) ^ 3 * c := by
  have h : ∀ x : α, (∑ y : α, if x = y then c else 0) = c := fun x => by simp
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum, h]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

lemma sum_four_hit4 {α : Type*} [Fintype α] [DecidableEq α] (c : ℝ) :
    (∑ _a₁ : α, ∑ j₁ : α, ∑ _a₂ : α, ∑ j₂ : α, if j₁ = j₂ then c else 0) =
      (Fintype.card α : ℝ) ^ 3 * c := by
  have h : ∀ x : α, (∑ y : α, if x = y then c else 0) = c := fun x => by simp
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### Convergence-in-probability infrastructure -/

lemma convergesInProb_of_sq_integral_le
    (f : ∀ d, Samples d → ℝ) (L : ℝ) (d₀ : ℕ) (B : ℕ → ℝ)
    (hint : ∀ d, d₀ ≤ d → Integrable (fun X => (f d X - L) ^ 2) (sampleLaw d))
    (hbound : ∀ d, d₀ ≤ d → ∫ X, (f d X - L) ^ 2 ∂(sampleLaw d) ≤ B d)
    (htend : Tendsto B atTop (𝓝 0)) :
    ConvergesInProbability f L := by
  intro ε hε
  have hB0 : Tendsto (fun d => B d / ε ^ 2) atTop (𝓝 0) := by
    simpa [zero_div] using htend.div_const (ε ^ 2)
  refine squeeze_zero' ?_ ?_ hB0
  · filter_upwards with d
    exact ENNReal.toReal_nonneg
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    have hsub : {X : Samples d | ε < |f d X - L|} ⊆
        {X : Samples d | ε ^ 2 ≤ (f d X - L) ^ 2} := by
      intro X hX
      simp only [Set.mem_ofPred_eq] at hX ⊢
      have h1 : ε ^ 2 < |f d X - L| ^ 2 := by nlinarith
      simpa [sq_abs] using h1.le
    have hμ : ((sampleLaw d) {X | ε < |f d X - L|}).toReal ≤
        (sampleLaw d).real {X | ε ^ 2 ≤ (f d X - L) ^ 2} := by
      have := isProb_sampleLaw d
      rw [Measure.real_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hmarkov : ε ^ 2 * (sampleLaw d).real {X | ε ^ 2 ≤ (f d X - L) ^ 2} ≤
        ∫ X, (f d X - L) ^ 2 ∂(sampleLaw d) :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => sq_nonneg _) (hint d hd) (ε ^ 2)
    have hle : ε ^ 2 * ((sampleLaw d) {X | ε < |f d X - L|}).toReal ≤ B d := by
      calc ε ^ 2 * ((sampleLaw d) {X | ε < |f d X - L|}).toReal
          ≤ ε ^ 2 * (sampleLaw d).real {X | ε ^ 2 ≤ (f d X - L) ^ 2} :=
            mul_le_mul_of_nonneg_left hμ (by positivity)
        _ ≤ ∫ X, (f d X - L) ^ 2 ∂(sampleLaw d) := hmarkov
        _ ≤ B d := hbound d hd
    have hε2 : 0 < ε ^ 2 := by positivity
    exact (le_div_iff₀' hε2).mpr hle

lemma convergesInProb_add {f g : ∀ d, Samples d → ℝ} {L₁ L₂ : ℝ}
    (hf : ConvergesInProbability f L₁) (hg : ConvergesInProbability g L₂) :
    ConvergesInProbability (fun d X => f d X + g d X) (L₁ + L₂) := by
  intro ε hε
  have h1 := hf (ε / 2) (by linarith)
  have h2 := hg (ε / 2) (by linarith)
  have hsum : Tendsto (fun d => ((sampleLaw d) {X | ε / 2 < |f d X - L₁|}).toReal +
      ((sampleLaw d) {X | ε / 2 < |g d X - L₂|}).toReal) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero' ?_ ?_ hsum
  · filter_upwards with d; exact ENNReal.toReal_nonneg
  · filter_upwards with d
    have := isProb_sampleLaw d
    have hsub : {X : Samples d | ε < |(f d X + g d X) - (L₁ + L₂)|} ⊆
        {X : Samples d | ε / 2 < |f d X - L₁|} ∪ {X : Samples d | ε / 2 < |g d X - L₂|} := by
      intro X hX
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hX ⊢
      have htri : |(f d X + g d X) - (L₁ + L₂)| ≤ |f d X - L₁| + |g d X - L₂| := by
        rw [show (f d X + g d X) - (L₁ + L₂) = (f d X - L₁) + (g d X - L₂) by ring]
        exact abs_add_le _ _
      by_contra hnot
      push Not at hnot
      linarith
    calc ((sampleLaw d) {X | ε < |(f d X + g d X) - (L₁ + L₂)|}).toReal
        ≤ ((sampleLaw d) ({X | ε / 2 < |f d X - L₁|} ∪
            {X | ε / 2 < |g d X - L₂|})).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
      _ ≤ ((sampleLaw d) {X | ε / 2 < |f d X - L₁|} +
            (sampleLaw d) {X | ε / 2 < |g d X - L₂|}).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
            (measure_union_le _ _)
      _ = ((sampleLaw d) {X | ε / 2 < |f d X - L₁|}).toReal +
            ((sampleLaw d) {X | ε / 2 < |g d X - L₂|}).toReal :=
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

lemma convergesInProb_sq_one {f : ∀ d, Samples d → ℝ}
    (hf : ConvergesInProbability f 1) :
    ConvergesInProbability (fun d X => (f d X) ^ 2) 1 := by
  intro ε hε
  let δ := min (ε / 3) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  refine squeeze_zero' ?_ ?_ (hf δ hδ)
  · filter_upwards with d; exact ENNReal.toReal_nonneg
  · filter_upwards with d
    have := isProb_sampleLaw d
    have hsub : {X : Samples d | ε < |(f d X) ^ 2 - 1|} ⊆
        {X : Samples d | δ < |f d X - 1|} := by
      intro X hX
      simp only [Set.mem_ofPred_eq] at hX ⊢
      by_contra hle
      push Not at hle
      have h1 : |f d X - 1| ≤ 1 := hle.trans (min_le_right _ _)
      have h2 : |f d X - 1| ≤ ε / 3 := hle.trans (min_le_left _ _)
      have hplus : |f d X + 1| ≤ 3 := by
        have := abs_add_le (f d X - 1) 2
        rw [show (f d X - 1) + 2 = f d X + 1 by ring] at this
        norm_num at this
        linarith
      have hprod : |(f d X) ^ 2 - 1| = |f d X - 1| * |f d X + 1| := by
        rw [show (f d X) ^ 2 - 1 = (f d X - 1) * (f d X + 1) by ring, abs_mul]
      have hbound : |f d X - 1| * |f d X + 1| ≤ (ε / 3) * 3 :=
        mul_le_mul h2 hplus (abs_nonneg _) (by positivity)
      linarith
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

lemma tendsto_const_div_nat (c : ℝ) :
    Tendsto (fun d : ℕ => c / (d : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-! ### Gram matrix expansions and convergence of the four quadratic forms -/

lemma gram_eq {d : ℕ} (X : Samples d) (i j : Rows d) :
    gram X i j = (d : ℝ)⁻¹ * ∑ k : Fin d, prodList [(i, k), (j, k)] X := by
  simp only [gram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    prodList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

lemma gram_sq_eq {d : ℕ} (X : Samples d) (i j : Rows d) :
    (gram X i j) ^ 2 = (d : ℝ)⁻¹ ^ 2 *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂)] X := by
  rw [gram_eq, mul_pow, sq (∑ k : Fin d, prodList [(i, k), (j, k)] X)]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [prodList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

lemma gram_sq_mul_gram_sq_eq {d : ℕ} (X : Samples d) (i₁ j₁ i₂ j₂ : Rows d) :
    (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 = (d : ℝ)⁻¹ ^ 4 *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂),
          (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X := by
  rw [gram_sq_eq X i₁ j₁, gram_sq_eq X i₂ j₂]
  have h1 : ((d : ℝ)⁻¹ ^ 2 * ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂)] X) *
      ((d : ℝ)⁻¹ ^ 2 * ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        prodList [(i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X) =
      (d : ℝ)⁻¹ ^ 4 *
        ((∑ k₁ : Fin d, ∑ k₂ : Fin d, prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂)] X) *
         (∑ k₃ : Fin d, ∑ k₄ : Fin d, prodList [(i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X)) := by
    ring
  rw [h1]
  congr 1
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₃ _ => Finset.sum_congr rfl fun k₄ _ => ?_
  simp only [prodList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

lemma integrable_gram {d : ℕ} (i j : Rows d) :
    Integrable (fun X => gram X i j) (sampleLaw d) := by
  have h : (fun X => gram X i j) =
      fun X => (d : ℝ)⁻¹ * ∑ k : Fin d, prodList [(i, k), (j, k)] X := by
    funext X; exact gram_eq X i j
  rw [h]
  exact (integrable_finsetSum _ fun k _ => integrable_prodList [(i, k), (j, k)]).const_mul _

lemma integrable_gram_sq {d : ℕ} (i j : Rows d) :
    Integrable (fun X => (gram X i j) ^ 2) (sampleLaw d) := by
  have h : (fun X => (gram X i j) ^ 2) = fun X => (d : ℝ)⁻¹ ^ 2 *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂)] X := by
    funext X; exact gram_sq_eq X i j
  rw [h]
  refine (integrable_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ =>
      integrable_prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂)]).const_mul _

lemma integrable_gram_sq_mul {d : ℕ} (i₁ j₁ i₂ j₂ : Rows d) :
    Integrable (fun X => (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) (sampleLaw d) := by
  have h : (fun X => (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) = fun X => (d : ℝ)⁻¹ ^ 4 *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂),
          (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X := by
    funext X; exact gram_sq_mul_gram_sq_eq X i₁ j₁ i₂ j₂
  rw [h]
  refine (integrable_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ =>
      integrable_finsetSum _ fun k₃ _ =>
        integrable_finsetSum _ fun k₄ _ =>
          integrable_prodList _).const_mul _

lemma integral_gram_diag {d : ℕ} (hd : 1 ≤ d) (i : Rows d) :
    ∫ X, gram X i i ∂(sampleLaw d) = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (fun X => gram X i i) =
      fun X => (d : ℝ)⁻¹ * ∑ k : Fin d, prodList [(i, k), (i, k)] X := by
    funext X; exact gram_eq X i i
  rw [h, integral_const_mul, integral_finsetSum _ fun k _ => integrable_prodList [(i, k), (i, k)]]
  have hterm : ∀ k : Fin d, ∫ X, prodList [(i, k), (i, k)] X ∂(sampleLaw d) = 1 := fun k => by
    simp [integral_prodList_two]
  simp_rw [hterm]
  simp [hd0]

lemma integral_gram_diag_sq_le {d : ℕ} (hd : 1 ≤ d) (i : Rows d) :
    ∫ X, (gram X i i) ^ 2 ∂(sampleLaw d) ≤ 1 + 2 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (fun X => (gram X i i) ^ 2) = fun X => (d : ℝ)⁻¹ ^ 2 *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, prodList [(i, k₁), (i, k₁), (i, k₂), (i, k₂)] X := by
    funext X; exact gram_sq_eq X i i
  rw [h, integral_const_mul, integral_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_prodList _]
  have hsum_le : ∑ k₁ : Fin d, ∫ X, ∑ k₂ : Fin d,
        prodList [(i, k₁), (i, k₁), (i, k₂), (i, k₂)] X ∂(sampleLaw d) ≤
      2 * (d : ℝ) + (d : ℝ) ^ 2 := by
    have hterm : ∀ k₁ k₂ : Fin d,
        ∫ X, prodList [(i, k₁), (i, k₁), (i, k₂), (i, k₂)] X ∂(sampleLaw d) ≤
          (if k₁ = k₂ then (2 : ℝ) else 0) + 1 := by
      intro k₁ k₂
      by_cases hk : k₁ = k₂
      · subst hk
        rw [if_pos rfl]
        have h3 := integral_prodList_four_le_three (i, k₁) (i, k₁) (i, k₁) (i, k₁)
        linarith
      · rw [if_neg hk, zero_add]
        have h1 : ∫ X, prodList [(i, k₁), (i, k₁), (i, k₂), (i, k₂)] X ∂(sampleLaw d) = 1 := by
          refine integral_prodList_eq_one_of_count_zero_or_two _ fun ⟨r, k⟩ => ?_
          rw [count_four_list]
          simp only [Prod.mk.injEq]
          split_ifs <;> simp_all
        rw [h1]
    calc ∑ k₁ : Fin d, ∫ X, ∑ k₂ : Fin d,
            prodList [(i, k₁), (i, k₁), (i, k₂), (i, k₂)] X ∂(sampleLaw d)
        = ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            ∫ X, prodList [(i, k₁), (i, k₁), (i, k₂), (i, k₂)] X ∂(sampleLaw d) := by
          refine Finset.sum_congr rfl fun k₁ _ =>
            integral_finsetSum _ fun k₂ _ => integrable_prodList _
      _ ≤ ∑ k₁ : Fin d, ∑ k₂ : Fin d, ((if k₁ = k₂ then (2 : ℝ) else 0) + 1) :=
          Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ => hterm k₁ k₂
      _ = 2 * (d : ℝ) + (d : ℝ) ^ 2 := by
          simp [Finset.sum_add_distrib]
          ring
  calc (d : ℝ)⁻¹ ^ 2 * ∑ k₁ : Fin d, ∫ X, ∑ k₂ : Fin d,
        prodList [(i, k₁), (i, k₁), (i, k₂), (i, k₂)] X ∂(sampleLaw d)
      ≤ (d : ℝ)⁻¹ ^ 2 * (2 * (d : ℝ) + (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 + 2 / (d : ℝ) := by field_simp [hd0]; ring

lemma integrable_gram_diag_sub_one_sq {d : ℕ} (i : Rows d) :
    Integrable (fun X => (gram X i i - 1) ^ 2) (sampleLaw d) := by
  have := isProb_sampleLaw d
  have h : (fun X => (gram X i i - 1) ^ 2) =
      fun X => (gram X i i) ^ 2 - 2 * gram X i i + 1 := by
    funext X; ring
  rw [h]
  exact ((integrable_gram_sq i i).sub ((integrable_gram i i).const_mul 2)).add (integrable_const 1)

lemma integral_gram_diag_sub_one_sq_le {d : ℕ} (hd : 1 ≤ d) (i : Rows d) :
    ∫ X, (gram X i i - 1) ^ 2 ∂(sampleLaw d) ≤ 2 / (d : ℝ) := by
  have := isProb_sampleLaw d
  have h : (fun X => (gram X i i - 1) ^ 2) =
      fun X => (gram X i i) ^ 2 - 2 * gram X i i + 1 := by
    funext X; ring
  rw [h]
  have h12 : Integrable (fun X => (gram X i i) ^ 2 - 2 * gram X i i) (sampleLaw d) :=
    (integrable_gram_sq i i).sub ((integrable_gram i i).const_mul 2)
  rw [integral_add h12 (integrable_const 1),
    integral_sub (integrable_gram_sq i i) ((integrable_gram i i).const_mul 2),
    integral_const_mul, integral_gram_diag hd i]
  have hconst : ∫ _X : Samples d, (1 : ℝ) ∂(sampleLaw d) = 1 := by simp
  rw [hconst]
  have hsq := integral_gram_diag_sq_le hd i
  linarith

lemma quadratic_first {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Rows d) (Rows d) ℝ) :
    quadratic A (first d) = A ⟨0, by omega⟩ ⟨0, by omega⟩ := by
  let i₀ : Rows d := ⟨0, by omega⟩
  unfold quadratic first
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [hi0]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma part1_gram_first :
    ConvergesInProbability (fun d X => quadratic (gram X) (first d)) 1 := by
  refine convergesInProb_of_sq_integral_le _ 1 1 (fun d => 2 / (d : ℝ)) ?_ ?_
    (tendsto_const_div_nat 2)
  · intro d hd
    have heq : (fun X => (quadratic (gram X) (first d) - 1) ^ 2) =
        fun X => (gram X ⟨0, by omega⟩ ⟨0, by omega⟩ - 1) ^ 2 := by
      funext X; rw [quadratic_first hd]
    rw [heq]
    exact integrable_gram_diag_sub_one_sq ⟨0, by omega⟩
  · intro d hd
    have heq : (fun X => (quadratic (gram X) (first d) - 1) ^ 2) =
        fun X => (gram X ⟨0, by omega⟩ ⟨0, by omega⟩ - 1) ^ 2 := by
      funext X; rw [quadratic_first hd]
    rw [heq]
    exact integral_gram_diag_sub_one_sq_le hd ⟨0, by omega⟩

lemma part3_entrywise_first :
    ConvergesInProbability (fun d X => quadratic (entrywiseSquare X) (first d)) 1 := by
  have h1 := convergesInProb_sq_one part1_gram_first
  intro ε hε
  have h_eq : ∀ d, 1 ≤ d →
      {X : Samples d | ε < |quadratic (entrywiseSquare X) (first d) - 1|} =
      {X : Samples d | ε < |(quadratic (gram X) (first d)) ^ 2 - 1|} := by
    intro d hd
    ext X
    simp [quadratic_first hd, entrywiseSquare]
  refine (h1 ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  rw [h_eq d hd]

lemma quadratic_uniform_eq {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Rows d) (Rows d) ℝ) :
    quadratic A (uniform d) = (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ∑ j : Rows d, A i j := by
  have hpos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  unfold quadratic uniform
  have hmul : ∀ i j : Rows d,
      (Real.sqrt (2 * (d : ℝ)))⁻¹ * A i j * (Real.sqrt (2 * (d : ℝ)))⁻¹ =
        (2 * (d : ℝ))⁻¹ * A i j := by
    intro i j
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hpos.le]
  simp_rw [hmul, ← Finset.mul_sum]

lemma gram_uniform_eq {d : ℕ} (hd : 1 ≤ d) (X : Samples d) :
    quadratic (gram X) (uniform d) =
      (2 * (d : ℝ) ^ 2)⁻¹ * ∑ k : Fin d, ∑ i : Rows d, ∑ j : Rows d, prodList [(i, k), (j, k)] X := by
  rw [quadratic_uniform_eq hd]
  simp_rw [gram_eq]
  have hsum : ∑ i : Rows d, ∑ j : Rows d, (d : ℝ)⁻¹ * ∑ k : Fin d, prodList [(i, k), (j, k)] X =
      (d : ℝ)⁻¹ * ∑ k : Fin d, ∑ i : Rows d, ∑ j : Rows d, prodList [(i, k), (j, k)] X := by
    simp_rw [← Finset.mul_sum]
    congr 1
    have hcomm1 : ∀ i : Rows d,
        (∑ j : Rows d, ∑ k : Fin d, prodList [(i, k), (j, k)] X) =
          ∑ k : Fin d, ∑ j : Rows d, prodList [(i, k), (j, k)] X :=
      fun _ => Finset.sum_comm
    simp_rw [hcomm1]
    exact Finset.sum_comm
  rw [hsum, ← mul_assoc]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  field_simp [hd0]

lemma gram_uniform_sq_eq {d : ℕ} (hd : 1 ≤ d) (X : Samples d) :
    (quadratic (gram X) (uniform d)) ^ 2 = (4 * (d : ℝ) ^ 4)⁻¹ *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
          prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X := by
  rw [gram_uniform_eq hd X, mul_pow,
    show ((2 * (d : ℝ) ^ 2)⁻¹) ^ 2 = (4 * (d : ℝ) ^ 4)⁻¹ by ring,
    pow_two (∑ k : Fin d, ∑ i : Rows d, ∑ j : Rows d, prodList [(i, k), (j, k)] X)]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ => ?_
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
    Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [prodList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

lemma integrable_gram_uniform {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun X => quadratic (gram X) (uniform d)) (sampleLaw d) := by
  have heq : (fun X => quadratic (gram X) (uniform d)) =
      fun X => (2 * (d : ℝ) ^ 2)⁻¹ * ∑ k : Fin d, ∑ i : Rows d, ∑ j : Rows d,
        prodList [(i, k), (j, k)] X := by
    funext X; exact gram_uniform_eq hd X
  rw [heq]
  exact (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_prodList _).const_mul _

lemma integrable_gram_uniform_sq {d : ℕ} (hd : 1 ≤ d) :
    Integrable (fun X => (quadratic (gram X) (uniform d)) ^ 2) (sampleLaw d) := by
  have heq : (fun X => (quadratic (gram X) (uniform d)) ^ 2) = fun X => (4 * (d : ℝ) ^ 4)⁻¹ *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d,
        ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
          prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X := by
    funext X; exact gram_uniform_sq_eq hd X
  rw [heq]
  exact (integrable_finsetSum _ fun k₁ _ => integrable_finsetSum _ fun k₂ _ =>
    integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun j₁ _ =>
    integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ =>
    integrable_prodList _).const_mul _

lemma gram_uniform_col_pair_le {d : ℕ} (k₁ k₂ : Fin d) :
    ∫ X, (∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X) ∂(sampleLaw d) ≤
      (if k₁ = k₂ then 36 * (d : ℝ) ^ 2 else 0) + 4 * (d : ℝ) ^ 2 := by
  rw [integral_finsetSum Finset.univ fun i₁ _ => integrable_finsetSum Finset.univ fun j₁ _ =>
    integrable_finsetSum Finset.univ fun i₂ _ => integrable_finsetSum Finset.univ fun j₂ _ =>
    integrable_prodList _]
  have h1 : ∀ i₁ : Rows d, ∫ X, (∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
      prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X) ∂(sampleLaw d) =
      ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        ∫ X, prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X ∂(sampleLaw d) := by
    intro i₁
    rw [integral_finsetSum Finset.univ fun j₁ _ => integrable_finsetSum Finset.univ fun i₂ _ =>
      integrable_finsetSum Finset.univ fun j₂ _ => integrable_prodList _]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun i₂ _ => integrable_finsetSum Finset.univ fun j₂ _ =>
      integrable_prodList _]
    refine Finset.sum_congr rfl fun i₂ _ =>
      integral_finsetSum Finset.univ fun j₂ _ => integrable_prodList _
  simp_rw [h1]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [if_pos rfl]
    have hcell : ∀ i₁ j₁ i₂ j₂ : Rows d,
        ∫ X, prodList [(i₁, k₁), (j₁, k₁), (i₂, k₁), (j₂, k₁)] X ∂(sampleLaw d) ≤
          (if i₁ = j₁ ∧ i₂ = j₂ then (3 : ℝ) else 0) +
          (if i₁ = i₂ ∧ j₁ = j₂ then (3 : ℝ) else 0) +
          (if i₁ = j₂ ∧ j₁ = i₂ then (3 : ℝ) else 0) := by
      intro i₁ j₁ i₂ j₂
      by_cases hp : (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = i₂ ∧ j₁ = j₂) ∨ (i₁ = j₂ ∧ j₁ = i₂)
      · have h3 := integral_prodList_four_le_three (i₁, k₁) (j₁, k₁) (i₂, k₁) (j₂, k₁)
        have ha : 0 ≤ (if i₁ = j₁ ∧ i₂ = j₂ then (3 : ℝ) else 0) := by split_ifs <;> norm_num
        have hb : 0 ≤ (if i₁ = i₂ ∧ j₁ = j₂ then (3 : ℝ) else 0) := by split_ifs <;> norm_num
        have hc : 0 ≤ (if i₁ = j₂ ∧ j₁ = i₂ then (3 : ℝ) else 0) := by split_ifs <;> norm_num
        rcases hp with h | h | h
        · rw [if_pos h]; linarith
        · rw [if_pos h]; linarith
        · rw [if_pos h]; linarith
      · have hp' : ¬ ((i₁, k₁) = (j₁, k₁) ∧ (i₂, k₁) = (j₂, k₁) ∨
            (i₁, k₁) = (i₂, k₁) ∧ (j₁, k₁) = (j₂, k₁) ∨
            (i₁, k₁) = (j₂, k₁) ∧ (j₁, k₁) = (i₂, k₁)) := by
          intro hq; apply hp
          rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
          · exact Or.inr (Or.inl ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩)
          · exact Or.inr (Or.inr ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩)
        rcases odd_count_of_four (i₁, k₁) (j₁, k₁) (i₂, k₁) (j₂, k₁) hp' with ⟨p₀, hp₀⟩
        rw [integral_prodList_eq_zero_of_odd _ p₀ hp₀]
        split_ifs <;> norm_num
    calc ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
          ∫ X, prodList [(i₁, k₁), (j₁, k₁), (i₂, k₁), (j₂, k₁)] X ∂(sampleLaw d)
        ≤ ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
            ((if i₁ = j₁ ∧ i₂ = j₂ then (3 : ℝ) else 0) +
             (if i₁ = i₂ ∧ j₁ = j₂ then (3 : ℝ) else 0) +
             (if i₁ = j₂ ∧ j₁ = i₂ then (3 : ℝ) else 0)) :=
          Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun j₁ _ =>
            Finset.sum_le_sum fun i₂ _ => Finset.sum_le_sum fun j₂ _ => hcell i₁ j₁ i₂ j₂
      _ = 36 * (d : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib]
          have hs1 := sum_four_eq_pair1 (α := Rows d) (3 : ℝ)
          have hs2 := sum_four_eq_pair2 (α := Rows d) (3 : ℝ)
          have hs3 := sum_four_eq_pair3 (α := Rows d) (3 : ℝ)
          simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hs1 hs2 hs3
          linarith
      _ ≤ 36 * (d : ℝ) ^ 2 + 4 * (d : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ 4 * (d : ℝ) ^ 2 := by positivity
          linarith
  · rw [if_neg hk, zero_add]
    have hcell : ∀ i₁ j₁ i₂ j₂ : Rows d,
        ∫ X, prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X ∂(sampleLaw d) =
          if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0 := by
      intro i₁ j₁ i₂ j₂
      by_cases h1 : i₁ = j₁
      · subst h1
        by_cases h2 : i₂ = j₂
        · subst h2
          rw [if_pos ⟨rfl, rfl⟩]
          refine integral_prodList_eq_one_of_count_zero_or_two _ fun ⟨r, k⟩ => ?_
          rw [count_four_list]
          simp only [Prod.mk.injEq]
          split_ifs <;> simp_all
        · rw [if_neg (fun h => h2 h.2)]
          refine integral_prodList_eq_zero_of_odd _ (i₂, k₂) ?_
          rw [count_four_list]
          simp only [Prod.mk.injEq]
          split_ifs <;> simp_all
      · rw [if_neg (fun h => h1 h.1)]
        refine integral_prodList_eq_zero_of_odd _ (i₁, k₁) ?_
        rw [count_four_list]
        simp only [Prod.mk.injEq]
        split_ifs <;> simp_all
    simp_rw [hcell]
    have hs := sum_four_eq_pair1 (α := Rows d) (1 : ℝ)
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, mul_one] at hs
    rw [hs]
    ring_nf
    exact le_rfl

lemma part2_gram_uniform :
    ConvergesInProbability (fun d X => quadratic (gram X) (uniform d)) 1 := by
  refine convergesInProb_of_sq_integral_le _ 1 1 (fun d => 9 / (d : ℝ)) ?_ ?_
    (tendsto_const_div_nat 9)
  · intro d hd
    have := isProb_sampleLaw d
    have hsub : (fun X => (quadratic (gram X) (uniform d) - 1) ^ 2) =
        fun X => (quadratic (gram X) (uniform d)) ^ 2 - 2 * quadratic (gram X) (uniform d) + 1 := by
      funext X; ring
    rw [hsub]
    exact ((integrable_gram_uniform_sq hd).sub ((integrable_gram_uniform hd).const_mul 2)).add
      (integrable_const 1)
  · intro d hd
    have := isProb_sampleLaw d
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1_val : ∫ X, quadratic (gram X) (uniform d) ∂(sampleLaw d) = 1 := by
      have heq : (fun X => quadratic (gram X) (uniform d)) =
          fun X => (2 * (d : ℝ) ^ 2)⁻¹ * ∑ k : Fin d, ∑ i : Rows d, ∑ j : Rows d,
            prodList [(i, k), (j, k)] X := by
        funext X; exact gram_uniform_eq hd X
      rw [heq, integral_const_mul,
        integral_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun j _ => integrable_prodList _]
      have hinner : ∀ k : Fin d,
          ∫ X, ∑ i : Rows d, ∑ j : Rows d, prodList [(i, k), (j, k)] X ∂(sampleLaw d) =
            2 * (d : ℝ) := by
        intro k
        rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ =>
          integrable_prodList _]
        have hij : ∀ i : Rows d,
            ∫ X, ∑ j : Rows d, prodList [(i, k), (j, k)] X ∂(sampleLaw d) = 1 := by
          intro i
          rw [integral_finsetSum Finset.univ fun j _ => integrable_prodList _]
          have hterm : ∀ j : Rows d,
              ∫ X, prodList [(i, k), (j, k)] X ∂(sampleLaw d) = if i = j then 1 else 0 := by
            intro j
            rw [integral_prodList_two]
            simp [Prod.mk.injEq]
          simp_rw [hterm]
          simp
        simp_rw [hij]
        simp [Fintype.card_fin]
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd0]
    have h2_val : ∫ X, (quadratic (gram X) (uniform d)) ^ 2 ∂(sampleLaw d) ≤ 1 + 9 / (d : ℝ) := by
      have heq : (fun X => (quadratic (gram X) (uniform d)) ^ 2) = fun X => (4 * (d : ℝ) ^ 4)⁻¹ *
          ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
              prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X := by
        funext X; exact gram_uniform_sq_eq hd X
      rw [heq, integral_const_mul,
        integral_finsetSum Finset.univ fun k₁ _ => integrable_finsetSum Finset.univ fun k₂ _ =>
          integrable_finsetSum Finset.univ fun i₁ _ => integrable_finsetSum Finset.univ fun j₁ _ =>
          integrable_finsetSum Finset.univ fun i₂ _ => integrable_finsetSum Finset.univ fun j₂ _ =>
          integrable_prodList _]
      have hk12 : ∀ k₁ : Fin d,
          ∫ X, ∑ k₂ : Fin d, ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
            prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X ∂(sampleLaw d) =
          ∑ k₂ : Fin d, ∫ X, ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
            prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X ∂(sampleLaw d) := by
        intro k₁
        exact integral_finsetSum Finset.univ fun k₂ _ => integrable_finsetSum Finset.univ fun i₁ _ =>
          integrable_finsetSum Finset.univ fun j₁ _ => integrable_finsetSum Finset.univ fun i₂ _ =>
          integrable_finsetSum Finset.univ fun j₂ _ => integrable_prodList _
      simp_rw [hk12]
      have hsum_le : ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            ∫ X, ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
              prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X ∂(sampleLaw d) ≤
          36 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 4 := by
        calc ∑ k₁ : Fin d, ∑ k₂ : Fin d,
              ∫ X, ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
                prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X ∂(sampleLaw d)
            ≤ ∑ k₁ : Fin d, ∑ k₂ : Fin d,
                ((if k₁ = k₂ then 36 * (d : ℝ) ^ 2 else 0) + 4 * (d : ℝ) ^ 2) :=
              Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ =>
                gram_uniform_col_pair_le k₁ k₂
          _ = 36 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 4 := by
              simp [Finset.sum_add_distrib]
              ring
      calc (4 * (d : ℝ) ^ 4)⁻¹ * ∑ k₁ : Fin d, ∑ k₂ : Fin d,
            ∫ X, ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
              prodList [(i₁, k₁), (j₁, k₁), (i₂, k₂), (j₂, k₂)] X ∂(sampleLaw d)
          ≤ (4 * (d : ℝ) ^ 4)⁻¹ * (36 * (d : ℝ) ^ 3 + 4 * (d : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 + 9 / (d : ℝ) := by field_simp [hd0]; ring
    have hsub_eq : (fun X => (quadratic (gram X) (uniform d) - 1) ^ 2) =
        fun X => (quadratic (gram X) (uniform d)) ^ 2 - 2 * quadratic (gram X) (uniform d) + 1 := by
      funext X; ring
    rw [hsub_eq]
    have h12 : Integrable (fun X => (quadratic (gram X) (uniform d)) ^ 2 -
        2 * quadratic (gram X) (uniform d)) (sampleLaw d) :=
      (integrable_gram_uniform_sq hd).sub ((integrable_gram_uniform hd).const_mul 2)
    rw [integral_add h12 (integrable_const 1),
      integral_sub (integrable_gram_uniform_sq hd) ((integrable_gram_uniform hd).const_mul 2),
      integral_const_mul, h1_val]
    have hconst : ∫ _X : Samples d, (1 : ℝ) ∂(sampleLaw d) = 1 := by simp
    rw [hconst]
    linarith

/-! ### Part 4: Decomposition of the Hadamard square along uniform -/

noncomputable def diagTerm (d : ℕ) (X : Samples d) : ℝ :=
  (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, (gram X i i) ^ 2

noncomputable def offTerm (d : ℕ) (X : Samples d) : ℝ :=
  (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ∑ j : Rows d, if i = j then 0 else (gram X i j) ^ 2

lemma entrywise_uniform_split {d : ℕ} (hd : 1 ≤ d) (X : Samples d) :
    quadratic (entrywiseSquare X) (uniform d) = diagTerm d X + offTerm d X := by
  rw [quadratic_uniform_eq hd]
  simp only [entrywiseSquare, diagTerm, offTerm]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : (gram X i i) ^ 2 + ∑ j : Rows d, (if i = j then 0 else (gram X i j) ^ 2) =
      (∑ j : Rows d, (if i = j then (gram X i j) ^ 2 else 0)) +
        ∑ j : Rows d, (if i = j then 0 else (gram X i j) ^ 2) := by
    congr 1
    rw [Finset.sum_ite_eq]
    simp
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

lemma abs_sq_sub_one_le (z δ : ℝ) (hδ : 0 < δ) :
    |z ^ 2 - 1| ≤ (1 + 1 / δ) * (z - 1) ^ 2 + δ := by
  have h1 : |z ^ 2 - 1| ≤ (z - 1) ^ 2 + 2 * |z - 1| := by
    have heq : z ^ 2 - 1 = (z - 1) ^ 2 + 2 * (z - 1) := by ring
    rw [heq]
    calc |(z - 1) ^ 2 + 2 * (z - 1)|
        ≤ |(z - 1) ^ 2| + |2 * (z - 1)| := abs_add_le _ _
      _ = (z - 1) ^ 2 + 2 * |z - 1| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num)]
  have h2 : 2 * |z - 1| ≤ (1 / δ) * (z - 1) ^ 2 + δ := by
    have hsq : 0 ≤ (|z - 1| - δ) ^ 2 := sq_nonneg _
    have hsq2 : |z - 1| ^ 2 = (z - 1) ^ 2 := sq_abs _
    have hmul : δ * (2 * |z - 1|) ≤ δ * ((1 / δ) * (z - 1) ^ 2 + δ) := by
      have hdiv : δ * (1 / δ) = 1 := mul_one_div_cancel hδ.ne'
      nlinarith
    exact le_of_mul_le_mul_left hmul hδ
  linarith

lemma convergesInProb_diagTerm :
    ConvergesInProbability diagTerm 1 := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  let δ := min (ε * η / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have hδ_le : δ ≤ ε * η / 2 := min_le_left _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_const_div_nat ((1 + 1 / δ) * 2))
    (ε * η / 2) (by positivity)
  refine ⟨max 1 N, fun d hd => ?_⟩
  have hd1 : 1 ≤ d := le_trans (le_max_left 1 N) hd
  have hdN : N ≤ d := le_trans (le_max_right 1 N) hd
  have hNd := hN d hdN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNd
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have := isProb_sampleLaw d
  let g : Samples d → ℝ := fun X =>
    (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ((1 + 1 / δ) * (gram X i i - 1) ^ 2 + δ)
  have hg_int : Integrable g (sampleLaw d) := by
    refine (integrable_finsetSum _ fun i _ =>
      ((integrable_gram_diag_sub_one_sq i).const_mul _).add (integrable_const δ)).const_mul _
  have hg_le : ∫ X, g X ∂(sampleLaw d) ≤ (1 + 1 / δ) * 2 / (d : ℝ) + δ := by
    have hg_eq : g = fun X => (2 * (d : ℝ))⁻¹ *
        ∑ i : Rows d, ((1 + 1 / δ) * (gram X i i - 1) ^ 2 + δ) := rfl
    rw [hg_eq, integral_const_mul,
      integral_finsetSum (f := fun i X => (1 + 1 / δ) * (gram X i i - 1) ^ 2 + δ)
        Finset.univ (fun i _ => ((integrable_gram_diag_sub_one_sq i).const_mul _).add
          (integrable_const δ))]
    have hterm : ∀ i : Rows d,
        ∫ X, ((1 + 1 / δ) * (gram X i i - 1) ^ 2 + δ) ∂(sampleLaw d) ≤
          (1 + 1 / δ) * (2 / (d : ℝ)) + δ := by
      intro i
      rw [integral_add ((integrable_gram_diag_sub_one_sq i).const_mul _) (integrable_const δ),
        integral_const_mul]
      have hconst : ∫ _X : Samples d, δ ∂(sampleLaw d) = δ := by simp
      rw [hconst]
      have hsq := integral_gram_diag_sub_one_sq_le hd1 i
      have hpos1 : 0 ≤ 1 + 1 / δ := by positivity
      nlinarith
    calc (2 * (d : ℝ))⁻¹ * ∑ i : Rows d,
          ∫ X, ((1 + 1 / δ) * (gram X i i - 1) ^ 2 + δ) ∂(sampleLaw d)
        ≤ (2 * (d : ℝ))⁻¹ * ∑ _i : Rows d, ((1 + 1 / δ) * (2 / (d : ℝ)) + δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)
      _ = (1 + 1 / δ) * 2 / (d : ℝ) + δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hd0]
  have hpoint : ∀ X : Samples d, |diagTerm d X - 1| ≤ g X := by
    intro X
    have hdiff : diagTerm d X - 1 = (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, ((gram X i i) ^ 2 - 1) := by
      simp only [diagTerm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hd0]
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * (d : ℝ))⁻¹ * |∑ i : Rows d, ((gram X i i) ^ 2 - 1)|
        ≤ (2 * (d : ℝ))⁻¹ * ∑ i : Rows d, |(gram X i i) ^ 2 - 1| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ g X :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => abs_sq_sub_one_le (gram X i i) δ hδ) (by positivity)
  have hsub : {X : Samples d | ε < |diagTerm d X - 1|} ⊆ {X : Samples d | ε ≤ g X} := by
    intro X hX
    simp only [Set.mem_ofPred_eq] at hX ⊢
    exact hX.le.trans (hpoint X)
  have hμ : ((sampleLaw d) {X | ε < |diagTerm d X - 1|}).toReal ≤
      (sampleLaw d).real {X | ε ≤ g X} := by
    rw [Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have hmarkov : ε * (sampleLaw d).real {X | ε ≤ g X} ≤ ∫ X, g X ∂(sampleLaw d) :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => (abs_nonneg _).trans (hpoint X)) hg_int ε
  have hfinal : ((sampleLaw d) {X | ε < |diagTerm d X - 1|}).toReal < η := by
    have h1 : ε * ((sampleLaw d) {X | ε < |diagTerm d X - 1|}).toReal ≤
        (1 + 1 / δ) * 2 / (d : ℝ) + δ := by
      calc ε * ((sampleLaw d) {X | ε < |diagTerm d X - 1|}).toReal
          ≤ ε * (sampleLaw d).real {X | ε ≤ g X} := mul_le_mul_of_nonneg_left hμ hε.le
        _ ≤ ∫ X, g X ∂(sampleLaw d) := hmarkov
        _ ≤ (1 + 1 / δ) * 2 / (d : ℝ) + δ := hg_le
    have h2 : (1 + 1 / δ) * 2 / (d : ℝ) + δ < ε * η := by linarith
    have h3 : ((sampleLaw d) {X | ε < |diagTerm d X - 1|}).toReal < (ε * η) / ε :=
      (lt_div_iff₀' hε).mpr (h1.trans_lt h2)
    simpa [mul_div_cancel_left₀ η hε.ne'] using h3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact hfinal

lemma integral_gram_off_sq {d : ℕ} (hd : 1 ≤ d) {i j : Rows d} (hij : i ≠ j) :
    ∫ X, (gram X i j) ^ 2 ∂(sampleLaw d) = (d : ℝ)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : (fun X => (gram X i j) ^ 2) = fun X => (d : ℝ)⁻¹ ^ 2 *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂)] X := by
    funext X; exact gram_sq_eq X i j
  rw [h, integral_const_mul, integral_finsetSum _ fun k₁ _ =>
    integrable_finsetSum _ fun k₂ _ => integrable_prodList _]
  have hinner : ∀ k₁ : Fin d,
      ∫ X, ∑ k₂ : Fin d, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂)] X ∂(sampleLaw d) = 1 := by
    intro k₁
    rw [integral_finsetSum _ fun k₂ _ => integrable_prodList _]
    have hterm : ∀ k₂ : Fin d,
        ∫ X, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂)] X ∂(sampleLaw d) =
          if k₁ = k₂ then 1 else 0 := by
      intro k₂
      have hcnt := count_two_rows i j hij k₁ k₂
      by_cases hk : k₁ = k₂
      · subst hk
        rw [if_pos rfl]
        refine integral_prodList_eq_one_of_count_zero_or_two _ fun ⟨r, k⟩ => ?_
        rw [hcnt r k]
        by_cases hr1 : r = i
        · subst hr1; simp only [hij, ↓reduceIte, add_zero]
          by_cases hkk : k = k₁
          · subst hkk; right; simp
          · left; simp [Ne.symm hkk]
        · by_cases hr2 : r = j
          · subst hr2; simp only [hr1, ↓reduceIte, zero_add]
            by_cases hkk : k = k₁
            · subst hkk; right; simp
            · left; simp [Ne.symm hkk]
          · simp [hr1, hr2]
      · rw [if_neg hk]
        refine integral_prodList_eq_zero_of_odd _ (i, k₁) ?_
        rw [hcnt i k₁]
        simp [hij, hk]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hd0]

lemma integral_gram_off_pow_four_le {d : ℕ} (hd : 1 ≤ d) {i j : Rows d} (hij : i ≠ j) :
    ∫ X, (gram X i j) ^ 4 ∂(sampleLaw d) ≤ 27 / (d : ℝ) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_eq : (fun X => (gram X i j) ^ 4) = fun X => (d : ℝ)⁻¹ ^ 4 *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂),
          (i, k₃), (j, k₃), (i, k₄), (j, k₄)] X := by
    funext X
    rw [show (gram X i j) ^ 4 = (gram X i j) ^ 2 * (gram X i j) ^ 2 by ring]
    exact gram_sq_mul_gram_sq_eq X i j i j
  rw [h_eq, integral_const_mul, integral_finsetSum Finset.univ fun k₁ _ =>
    integrable_finsetSum Finset.univ fun k₂ _ => integrable_finsetSum Finset.univ fun k₃ _ =>
    integrable_finsetSum Finset.univ fun k₄ _ => integrable_prodList _]
  have hsplit : ∀ k₁ : Fin d,
      ∫ X, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂),
          (i, k₃), (j, k₃), (i, k₄), (j, k₄)] X ∂(sampleLaw d) =
      ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        ∫ X, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂),
          (i, k₃), (j, k₃), (i, k₄), (j, k₄)] X ∂(sampleLaw d) := by
    intro k₁
    rw [integral_finsetSum Finset.univ fun k₂ _ => integrable_finsetSum Finset.univ fun k₃ _ =>
      integrable_finsetSum Finset.univ fun k₄ _ => integrable_prodList _]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [integral_finsetSum Finset.univ fun k₃ _ => integrable_finsetSum Finset.univ fun k₄ _ =>
      integrable_prodList _]
    refine Finset.sum_congr rfl fun k₃ _ =>
      integral_finsetSum Finset.univ fun k₄ _ => integrable_prodList _
  simp_rw [hsplit]
  have hcell : ∀ k₁ k₂ k₃ k₄ : Fin d,
      ∫ X, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂),
        (i, k₃), (j, k₃), (i, k₄), (j, k₄)] X ∂(sampleLaw d) ≤
        (if k₁ = k₂ ∧ k₃ = k₄ then (9 : ℝ) else 0) +
        (if k₁ = k₃ ∧ k₂ = k₄ then (9 : ℝ) else 0) +
        (if k₁ = k₄ ∧ k₂ = k₃ then (9 : ℝ) else 0) := by
    intro k₁ k₂ k₃ k₄
    have h9 := integral_prodList_eight_pair_le_nine i j hij k₁ k₂ k₃ k₄
    by_cases hp : (k₁ = k₂ ∧ k₃ = k₄) ∨ (k₁ = k₃ ∧ k₂ = k₄) ∨ (k₁ = k₄ ∧ k₂ = k₃)
    · rw [if_pos hp] at h9
      have ha : 0 ≤ (if k₁ = k₂ ∧ k₃ = k₄ then (9 : ℝ) else 0) := by split_ifs <;> norm_num
      have hb : 0 ≤ (if k₁ = k₃ ∧ k₂ = k₄ then (9 : ℝ) else 0) := by split_ifs <;> norm_num
      have hc : 0 ≤ (if k₁ = k₄ ∧ k₂ = k₃ then (9 : ℝ) else 0) := by split_ifs <;> norm_num
      rcases hp with h | h | h
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
      · rw [if_pos h]; linarith
    · rw [if_neg hp] at h9
      have h1 : ¬ (k₁ = k₂ ∧ k₃ = k₄) := fun h => hp (Or.inl h)
      have h2 : ¬ (k₁ = k₃ ∧ k₂ = k₄) := fun h => hp (Or.inr (Or.inl h))
      have h3 : ¬ (k₁ = k₄ ∧ k₂ = k₃) := fun h => hp (Or.inr (Or.inr h))
      simpa [h1, h2, h3] using h9
  have hsum_le : ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        ∫ X, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂),
          (i, k₃), (j, k₃), (i, k₄), (j, k₄)] X ∂(sampleLaw d) ≤ 27 * (d : ℝ) ^ 2 := by
    calc ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
          ∫ X, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂),
            (i, k₃), (j, k₃), (i, k₄), (j, k₄)] X ∂(sampleLaw d)
        ≤ ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
            ((if k₁ = k₂ ∧ k₃ = k₄ then (9 : ℝ) else 0) +
             (if k₁ = k₃ ∧ k₂ = k₄ then (9 : ℝ) else 0) +
             (if k₁ = k₄ ∧ k₂ = k₃ then (9 : ℝ) else 0)) :=
          Finset.sum_le_sum fun k₁ _ => Finset.sum_le_sum fun k₂ _ =>
            Finset.sum_le_sum fun k₃ _ => Finset.sum_le_sum fun k₄ _ => hcell k₁ k₂ k₃ k₄
      _ = 27 * (d : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib]
          have hs1 := sum_four_eq_pair1 (α := Fin d) (9 : ℝ)
          have hs2 := sum_four_eq_pair2 (α := Fin d) (9 : ℝ)
          have hs3 := sum_four_eq_pair3 (α := Fin d) (9 : ℝ)
          simp only [Fintype.card_fin] at hs1 hs2 hs3
          linarith
  calc (d : ℝ)⁻¹ ^ 4 * ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        ∫ X, prodList [(i, k₁), (j, k₁), (i, k₂), (j, k₂),
          (i, k₃), (j, k₃), (i, k₄), (j, k₄)] X ∂(sampleLaw d)
      ≤ (d : ℝ)⁻¹ ^ 4 * (27 * (d : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 27 / (d : ℝ) ^ 2 := by field_simp [hd0]

lemma integral_gram_off_sq_disjoint {d : ℕ} (hd : 1 ≤ d)
    {i₁ j₁ i₂ j₂ : Rows d}
    (hij1 : i₁ ≠ j₁) (hij2 : i₂ ≠ j₂)
    (hi12 : i₁ ≠ i₂) (hi1j2 : i₁ ≠ j₂) (hj1i2 : j₁ ≠ i₂) (hj1j2 : j₁ ≠ j₂) :
    ∫ X, (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 ∂(sampleLaw d) = (d : ℝ)⁻¹ ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun X => (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) = fun X => (d : ℝ)⁻¹ ^ 4 *
      ∑ k₁ : Fin d, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂),
          (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X := by
    funext X; exact gram_sq_mul_gram_sq_eq X i₁ j₁ i₂ j₂
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun k₁ _ =>
    integrable_finsetSum Finset.univ fun k₂ _ => integrable_finsetSum Finset.univ fun k₃ _ =>
    integrable_finsetSum Finset.univ fun k₄ _ => integrable_prodList _]
  have hsplit : ∀ k₁ : Fin d,
      ∫ X, ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂),
          (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X ∂(sampleLaw d) =
      ∑ k₂ : Fin d, ∑ k₃ : Fin d, ∑ k₄ : Fin d,
        ∫ X, prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂),
          (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X ∂(sampleLaw d) := by
    intro k₁
    rw [integral_finsetSum Finset.univ fun k₂ _ => integrable_finsetSum Finset.univ fun k₃ _ =>
      integrable_finsetSum Finset.univ fun k₄ _ => integrable_prodList _]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [integral_finsetSum Finset.univ fun k₃ _ => integrable_finsetSum Finset.univ fun k₄ _ =>
      integrable_prodList _]
    refine Finset.sum_congr rfl fun k₃ _ =>
      integral_finsetSum Finset.univ fun k₄ _ => integrable_prodList _
  simp_rw [hsplit]
  have hterm : ∀ k₁ k₂ k₃ k₄ : Fin d,
      ∫ X, prodList [(i₁, k₁), (j₁, k₁), (i₁, k₂), (j₁, k₂),
        (i₂, k₃), (j₂, k₃), (i₂, k₄), (j₂, k₄)] X ∂(sampleLaw d) =
        if k₁ = k₂ ∧ k₃ = k₄ then 1 else 0 :=
    fun k₁ k₂ k₃ k₄ =>
      integral_prodList_eight_disjoint i₁ j₁ i₂ j₂ hij1 hij2 hi12 hi1j2 hj1i2 hj1j2 k₁ k₂ k₃ k₄
  simp_rw [hterm]
  have hs := sum_four_eq_pair1 (α := Fin d) (1 : ℝ)
  simp only [Fintype.card_fin, mul_one] at hs
  rw [hs]
  field_simp [hd0]

lemma offTerm_sq_eq {d : ℕ} (X : Samples d) :
    (offTerm d X) ^ 2 = (4 * (d : ℝ) ^ 2)⁻¹ *
      ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        if i₁ = j₁ ∨ i₂ = j₂ then 0 else (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 := by
  unfold offTerm
  rw [mul_pow, show ((2 * (d : ℝ))⁻¹) ^ 2 = (4 * (d : ℝ) ^ 2)⁻¹ by ring,
    pow_two (∑ i : Rows d, ∑ j : Rows d, if i = j then (0 : ℝ) else (gram X i j) ^ 2)]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
    Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, mul_comm]

lemma integrable_offTerm {d : ℕ} :
    Integrable (offTerm d) (sampleLaw d) := by
  refine (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_).const_mul _
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, integrable_gram_sq]

lemma integrable_offTerm_sq {d : ℕ} :
    Integrable (fun X => (offTerm d X) ^ 2) (sampleLaw d) := by
  have heq : (fun X => (offTerm d X) ^ 2) = fun X => (4 * (d : ℝ) ^ 2)⁻¹ *
      ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        if i₁ = j₁ ∨ i₂ = j₂ then 0 else (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 := by
    funext X; exact offTerm_sq_eq X
  rw [heq]
  refine (integrable_finsetSum _ fun i₁ _ => integrable_finsetSum _ fun j₁ _ =>
    integrable_finsetSum _ fun i₂ _ => integrable_finsetSum _ fun j₂ _ => ?_).const_mul _
  by_cases h : i₁ = j₁ ∨ i₂ = j₂
  · simp [h]
  · simp [h, integrable_gram_sq_mul]

lemma integral_offTerm {d : ℕ} (hd : 1 ≤ d) :
    ∫ X, offTerm d X ∂(sampleLaw d) = 2 - (d : ℝ)⁻¹ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold offTerm
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    by by_cases hij : i = j <;> simp [hij, integrable_gram_sq]]
  have hinner : ∀ i : Rows d,
      ∫ X, ∑ j : Rows d, (if i = j then (0 : ℝ) else (gram X i j) ^ 2) ∂(sampleLaw d) =
        (2 * (d : ℝ) - 1) * (d : ℝ)⁻¹ := by
    intro i
    rw [integral_finsetSum _ fun j _ =>
      by by_cases hij : i = j <;> simp [hij, integrable_gram_sq]]
    have hterm : ∀ j : Rows d,
        ∫ X, (if i = j then (0 : ℝ) else (gram X i j) ^ 2) ∂(sampleLaw d) =
          (d : ℝ)⁻¹ - if i = j then (d : ℝ)⁻¹ else 0 := by
      intro j
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, integral_gram_off_sq hd hij]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq Finset.univ i (fun _ => (d : ℝ)⁻¹), if_pos (Finset.mem_univ i)]
    push_cast
    ring
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hd0]

lemma integral_offTerm_sq_le {d : ℕ} (hd : 1 ≤ d) :
    ∫ X, (offTerm d X) ^ 2 ∂(sampleLaw d) ≤ 4 + 216 / (d : ℝ) := by
  have := isProb_sampleLaw d
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun X => (offTerm d X) ^ 2) = fun X => (4 * (d : ℝ) ^ 2)⁻¹ *
      ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        if i₁ = j₁ ∨ i₂ = j₂ then 0 else (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 := by
    funext X; exact offTerm_sq_eq X
  have hint_cell : ∀ i₁ j₁ i₂ j₂ : Rows d,
      Integrable (fun X => if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else
        (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) (sampleLaw d) := by
    intro i₁ j₁ i₂ j₂
    by_cases h : i₁ = j₁ ∨ i₂ = j₂
    · simp [h]
    · simp [h, integrable_gram_sq_mul]
  rw [heq, integral_const_mul, integral_finsetSum Finset.univ fun i₁ _ =>
    integrable_finsetSum Finset.univ fun j₁ _ => integrable_finsetSum Finset.univ fun i₂ _ =>
    integrable_finsetSum Finset.univ fun j₂ _ => hint_cell i₁ j₁ i₂ j₂]
  have hsplit : ∀ i₁ : Rows d,
      ∫ X, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        (if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) ∂(sampleLaw d) =
      ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        ∫ X, (if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2)
          ∂(sampleLaw d) := by
    intro i₁
    rw [integral_finsetSum Finset.univ fun j₁ _ => integrable_finsetSum Finset.univ fun i₂ _ =>
      integrable_finsetSum Finset.univ fun j₂ _ => hint_cell i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [integral_finsetSum Finset.univ fun i₂ _ => integrable_finsetSum Finset.univ fun j₂ _ =>
      hint_cell i₁ j₁ i₂ j₂]
    refine Finset.sum_congr rfl fun i₂ _ =>
      integral_finsetSum Finset.univ fun j₂ _ => hint_cell i₁ j₁ i₂ j₂
  simp_rw [hsplit]
  have hcell : ∀ i₁ j₁ i₂ j₂ : Rows d,
      ∫ X, (if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else
        (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) ∂(sampleLaw d) ≤
        (d : ℝ)⁻¹ ^ 2 +
        (if i₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) +
        (if i₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) +
        (if j₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) +
        (if j₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) := by
    intro i₁ j₁ i₂ j₂
    by_cases hdiag : i₁ = j₁ ∨ i₂ = j₂
    · have hzero : (fun X : Samples d => if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else
          (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) = fun _ => 0 := by
        funext X; rw [if_pos hdiag]
      rw [hzero, integral_zero]
      have hnn : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then 27 / (d : ℝ) ^ 2 else 0) :=
        fun P _ => by split_ifs <;> positivity
      linarith [hnn (i₁ = i₂), hnn (i₁ = j₂), hnn (j₁ = i₂), hnn (j₁ = j₂),
        show (0 : ℝ) ≤ (d : ℝ)⁻¹ ^ 2 by positivity]
    · have hfn : (fun X : Samples d => if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else
          (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) =
          fun X => (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 := by
        funext X; rw [if_neg hdiag]
      rw [hfn]
      push Not at hdiag
      by_cases hdis : i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂
      · rw [integral_gram_off_sq_disjoint hd hdiag.1 hdiag.2 hdis.1 hdis.2.1 hdis.2.2.1
          hdis.2.2.2]
        have hnn : ∀ (P : Prop) [Decidable P], 0 ≤ (if P then 27 / (d : ℝ) ^ 2 else 0) :=
          fun P _ => by split_ifs <;> positivity
        linarith [hnn (i₁ = i₂), hnn (i₁ = j₂), hnn (j₁ = i₂), hnn (j₁ = j₂)]
      · have hle_avg : ∫ X, (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 ∂(sampleLaw d) ≤
            27 / (d : ℝ) ^ 2 := by
          have hpt : ∀ X : Samples d,
              (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 ≤
                (1 / 2 : ℝ) * ((gram X i₁ j₁) ^ 4 + (gram X i₂ j₂) ^ 4) := fun X => by
            nlinarith [sq_nonneg ((gram X i₁ j₁) ^ 2 - (gram X i₂ j₂) ^ 2)]
          have h4a_int : Integrable (fun X => (gram X i₁ j₁) ^ 4) (sampleLaw d) :=
            (integrable_gram_sq_mul i₁ j₁ i₁ j₁).congr (ae_of_all _ fun X => by ring)
          have h4b_int : Integrable (fun X => (gram X i₂ j₂) ^ 4) (sampleLaw d) :=
            (integrable_gram_sq_mul i₂ j₂ i₂ j₂).congr (ae_of_all _ fun X => by ring)
          have hint_sum : Integrable (fun X =>
              (1 / 2 : ℝ) * ((gram X i₁ j₁) ^ 4 + (gram X i₂ j₂) ^ 4)) (sampleLaw d) :=
            (h4a_int.add h4b_int).const_mul _
          have h4a_le := integral_gram_off_pow_four_le hd hdiag.1
          have h4b_le := integral_gram_off_pow_four_le hd hdiag.2
          calc ∫ X, (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2 ∂(sampleLaw d)
              ≤ ∫ X, (1 / 2 : ℝ) * ((gram X i₁ j₁) ^ 4 + (gram X i₂ j₂) ^ 4) ∂(sampleLaw d) :=
                integral_mono (integrable_gram_sq_mul _ _ _ _) hint_sum hpt
            _ = (1 / 2 : ℝ) * (∫ X, (gram X i₁ j₁) ^ 4 ∂(sampleLaw d) +
                  ∫ X, (gram X i₂ j₂) ^ 4 ∂(sampleLaw d)) := by
                rw [integral_const_mul, integral_add h4a_int h4b_int]
            _ ≤ (1 / 2 : ℝ) * (27 / (d : ℝ) ^ 2 + 27 / (d : ℝ) ^ 2) := by linarith
            _ = 27 / (d : ℝ) ^ 2 := by ring
        have hhit : i₁ = i₂ ∨ i₁ = j₂ ∨ j₁ = i₂ ∨ j₁ = j₂ := by
          by_contra hcon; push Not at hcon; exact hdis hcon
        have hd2nn : 0 ≤ (d : ℝ)⁻¹ ^ 2 := by positivity
        rcases hhit with h | h | h | h
        · have h1nn : 0 ≤ (if i₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          have h2nn : 0 ≤ (if j₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          have h3nn : 0 ≤ (if j₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          rw [if_pos h]; linarith
        · have h1nn : 0 ≤ (if i₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          have h2nn : 0 ≤ (if j₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          have h3nn : 0 ≤ (if j₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          rw [if_pos h]; linarith
        · have h1nn : 0 ≤ (if i₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          have h2nn : 0 ≤ (if i₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          have h3nn : 0 ≤ (if j₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          rw [if_pos h]; linarith
        · have h1nn : 0 ≤ (if i₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          have h2nn : 0 ≤ (if i₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          have h3nn : 0 ≤ (if j₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) := by split_ifs <;> positivity
          rw [if_pos h]; linarith
  have hsum_le :
      ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        ∫ X, (if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else
          (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) ∂(sampleLaw d) ≤
      16 * (d : ℝ) ^ 2 + 864 * (d : ℝ) := by
    calc ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
          ∫ X, (if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else
            (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) ∂(sampleLaw d)
        ≤ ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
            ((d : ℝ)⁻¹ ^ 2 +
              (if i₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) +
              (if i₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0) +
              (if j₁ = i₂ then 27 / (d : ℝ) ^ 2 else 0) +
              (if j₁ = j₂ then 27 / (d : ℝ) ^ 2 else 0)) :=
          Finset.sum_le_sum fun i₁ _ => Finset.sum_le_sum fun j₁ _ =>
            Finset.sum_le_sum fun i₂ _ => Finset.sum_le_sum fun j₂ _ => hcell i₁ j₁ i₂ j₂
      _ = 16 * (d : ℝ) ^ 2 + 864 * (d : ℝ) := by
          simp only [Finset.sum_add_distrib]
          have hs0 : (∑ _i₁ : Rows d, ∑ _j₁ : Rows d, ∑ _i₂ : Rows d, ∑ _j₂ : Rows d,
              (d : ℝ)⁻¹ ^ 2) = 16 * (d : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, Nat.cast_ofNat]
            field_simp [hd0]
            ring
          have hs1 := sum_four_hit1 (α := Rows d) (27 / (d : ℝ) ^ 2)
          have hs2 := sum_four_hit2 (α := Rows d) (27 / (d : ℝ) ^ 2)
          have hs3 := sum_four_hit3 (α := Rows d) (27 / (d : ℝ) ^ 2)
          have hs4 := sum_four_hit4 (α := Rows d) (27 / (d : ℝ) ^ 2)
          simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at hs1 hs2 hs3 hs4
          have h216 : (2 * (d : ℝ)) ^ 3 * (27 / (d : ℝ) ^ 2) = 216 * (d : ℝ) := by
            field_simp [hd0]; ring
          rw [hs0, hs1, hs2, hs3, hs4, h216]
          ring
  calc (4 * (d : ℝ) ^ 2)⁻¹ * ∑ i₁ : Rows d, ∑ j₁ : Rows d, ∑ i₂ : Rows d, ∑ j₂ : Rows d,
        ∫ X, (if i₁ = j₁ ∨ i₂ = j₂ then (0 : ℝ) else
          (gram X i₁ j₁) ^ 2 * (gram X i₂ j₂) ^ 2) ∂(sampleLaw d)
      ≤ (4 * (d : ℝ) ^ 2)⁻¹ * (16 * (d : ℝ) ^ 2 + 864 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 4 + 216 / (d : ℝ) := by field_simp [hd0]; ring

lemma convergesInProb_offTerm :
    ConvergesInProbability offTerm 2 := by
  have hshift : ConvergesInProbability (fun d X => offTerm d X - (2 - (d : ℝ)⁻¹)) 0 := by
    refine convergesInProb_of_sq_integral_le _ 0 1 (fun d => 220 / (d : ℝ)) ?_ ?_
      (tendsto_const_div_nat 220)
    · intro d _hd
      have := isProb_sampleLaw d
      have hsub : (fun X => ((offTerm d X - (2 - (d : ℝ)⁻¹)) - 0) ^ 2) = fun X =>
          (offTerm d X) ^ 2 - 2 * (2 - (d : ℝ)⁻¹) * offTerm d X + (2 - (d : ℝ)⁻¹) ^ 2 := by
        funext X; ring
      rw [hsub]
      exact (integrable_offTerm_sq.sub (integrable_offTerm.const_mul _)).add (integrable_const _)
    · intro d hd
      have := isProb_sampleLaw d
      have hsub_eq : (fun X => ((offTerm d X - (2 - (d : ℝ)⁻¹)) - 0) ^ 2) = fun X =>
          (offTerm d X) ^ 2 - 2 * (2 - (d : ℝ)⁻¹) * offTerm d X + (2 - (d : ℝ)⁻¹) ^ 2 := by
        funext X; ring
      rw [hsub_eq]
      have h12 : Integrable (fun X => (offTerm d X) ^ 2 - 2 * (2 - (d : ℝ)⁻¹) * offTerm d X)
          (sampleLaw d) :=
        integrable_offTerm_sq.sub (integrable_offTerm.const_mul _)
      rw [integral_add h12 (integrable_const _),
        integral_sub integrable_offTerm_sq (integrable_offTerm.const_mul _),
        integral_const_mul, integral_offTerm hd]
      have hconst : ∫ _X : Samples d, (2 - (d : ℝ)⁻¹) ^ 2 ∂(sampleLaw d) = (2 - (d : ℝ)⁻¹) ^ 2 := by
        simp
      rw [hconst]
      have h2 := integral_offTerm_sq_le hd
      have hnonneg_d2 : 0 ≤ (d : ℝ)⁻¹ ^ 2 := by positivity
      have h4_le : 4 + 216 / (d : ℝ) - (2 - (d : ℝ)⁻¹) ^ 2 ≤ 220 / (d : ℝ) := by
        have h1 : 4 * (d : ℝ)⁻¹ = 4 / (d : ℝ) := by ring
        have h220 : 216 / (d : ℝ) + 4 / (d : ℝ) = 220 / (d : ℝ) := by ring
        have h2' : 4 + 216 / (d : ℝ) - (2 - (d : ℝ)⁻¹) ^ 2 =
            216 / (d : ℝ) + 4 * (d : ℝ)⁻¹ - (d : ℝ)⁻¹ ^ 2 := by ring
        rw [h1] at h2'
        linarith
      linarith
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hsh := hshift (ε / 2) hε2
  have hd_ev : ∀ᶠ d : ℕ in atTop, (d : ℝ)⁻¹ < ε / 2 := by
    have hinv : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    exact hinv.eventually (gt_mem_nhds hε2)
  refine squeeze_zero' ?_ ?_ hsh
  · filter_upwards with d; exact ENNReal.toReal_nonneg
  · filter_upwards [hd_ev] with d hdinv
    have := isProb_sampleLaw d
    have hsub : {X : Samples d | ε < |offTerm d X - 2|} ⊆
        {X : Samples d | ε / 2 < |(offTerm d X - (2 - (d : ℝ)⁻¹)) - 0|} := by
      intro X hX
      simp only [Set.mem_ofPred_eq, sub_zero] at hX ⊢
      have htri : |offTerm d X - 2| ≤ |offTerm d X - (2 - (d : ℝ)⁻¹)| + |(d : ℝ)⁻¹| := by
        rw [show offTerm d X - 2 = (offTerm d X - (2 - (d : ℝ)⁻¹)) - (d : ℝ)⁻¹ by ring]
        exact abs_sub _ _
      have habs : |(d : ℝ)⁻¹| < ε / 2 := by
        rwa [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
      linarith
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

lemma part4_entrywise_uniform :
    ConvergesInProbability (fun d X => quadratic (entrywiseSquare X) (uniform d)) 3 := by
  have hsum := convergesInProb_add convergesInProb_diagTerm convergesInProb_offTerm
  rw [show (1 + 2 : ℝ) = 3 by norm_num] at hsum
  intro ε hε
  refine (hsum ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have heq : {X : Samples d | ε < |diagTerm d X + offTerm d X - 3|} =
      {X : Samples d | ε < |quadratic (entrywiseSquare X) (uniform d) - 3|} := by
    ext X; simp [entrywise_uniform_split hd X]
  rw [heq]

/-! ### Part 5: Rank-one obstruction -/

local instance matrixMeasurable (ι κ : Type*) : MeasurableSpace (Matrix ι κ ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → κ → ℝ))

lemma measurable_entry {d : ℕ} (i : Rows d) (k : Fin d) :
    Measurable (fun X : Samples d => X i k) := by
  change Measurable (fun X : Rows d → Fin d → ℝ => X i k)
  exact (measurable_pi_apply k).comp (measurable_pi_apply i)

lemma measurable_quadratic_gram {d : ℕ} (v : Rows d → ℝ) :
    Measurable (fun X : Samples d => quadratic (gram X) v) := by
  unfold quadratic
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine (measurable_const.mul ?_).mul measurable_const
  simp only [gram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    (measurable_entry i k).mul (measurable_entry j k))

lemma measurable_quadratic_entrywise {d : ℕ} (v : Rows d → ℝ) :
    Measurable (fun X : Samples d => quadratic (entrywiseSquare X) v) := by
  unfold quadratic entrywiseSquare
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine (measurable_const.mul ?_).mul measurable_const
  simp only [gram, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  exact (measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    (measurable_entry i k).mul (measurable_entry j k))).pow_const 2

lemma quadratic_sub_lin {d : ℕ} (A B : Matrix (Rows d) (Rows d) ℝ) (v : Rows d → ℝ)
    (a b : ℝ) (hv : ∑ i : Rows d, (v i) ^ 2 = 1) :
    quadratic (A - (a • B + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v =
      quadratic A v - a * quadratic B v - b := by
  unfold quadratic
  have h1 : (∑ i : Rows d, ∑ j : Rows d,
      v i * (1 : Matrix (Rows d) (Rows d) ℝ) i j * v j) = 1 := by
    have hdiag : ∀ i : Rows d,
        (∑ j : Rows d, v i * (1 : Matrix (Rows d) (Rows d) ℝ) i j * v j) = (v i) ^ 2 := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hj; simp [hj.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hdiag, hv]
  have hsplit : ∀ i j : Rows d,
      v i * (A - (a • B + b • (1 : Matrix (Rows d) (Rows d) ℝ))) i j * v j =
        v i * A i j * v j - a * (v i * B i j * v j) -
          b * (v i * (1 : Matrix (Rows d) (Rows d) ℝ) i j * v j) := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1]
  ring

lemma first_norm_sq {d : ℕ} (hd : 1 ≤ d) :
    ∑ i : Rows d, (first d i) ^ 2 = 1 := by
  let i₀ : Rows d := ⟨0, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · simp [first, i₀]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [first, hi0]
  · intro hm; exact absurd (Finset.mem_univ _) hm

lemma uniform_norm_sq {d : ℕ} (hd : 1 ≤ d) :
    ∑ i : Rows d, (uniform d i) ^ 2 = 1 := by
  have hpos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  unfold uniform
  simp only [inv_pow, Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp [hpos.ne']

lemma obstruction_of_converges
    (v : ∀ d, Rows d → ℝ)
    (hv_norm : ∀ d, 1 ≤ d → ∑ i : Rows d, (v d i) ^ 2 = 1)
    {L_R L_Q : ℝ}
    (R_conv : ConvergesInProbability (fun d X => quadratic (entrywiseSquare X) (v d)) L_R)
    (Q_conv : ConvergesInProbability (fun d X => quadratic (gram X) (v d)) L_Q)
    (a b : ℝ) (hL : 1 ≤ |L_R - a * L_Q - b|) :
    Tendsto (fun d : ℕ => ((sampleLaw d) {X |
      ∃ w : Rows d → ℝ, (∑ i, (w i) ^ 2) = 1 ∧
        (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
          (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) w|}).toReal)
      atTop (𝓝 1) := by
  let L := L_R - a * L_Q - b
  let E : ∀ d, Samples d → ℝ := fun d X =>
    quadratic (entrywiseSquare X) (v d) - a * quadratic (gram X) (v d) - b
  let A : ∀ d, Set (Samples d) := fun d => {X | (1 / 2 : ℝ) < |E d X|}
  let T : ∀ d, Set (Samples d) := fun d => {X |
    ∃ w : Rows d → ℝ, (∑ i, (w i) ^ 2) = 1 ∧
      (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
        (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) w|}
  let B₁ : ∀ d, Set (Samples d) := fun d =>
    {X | (1 / 4 : ℝ) < |quadratic (entrywiseSquare X) (v d) - L_R|}
  let B₂ : ∀ d, Set (Samples d) := fun d =>
    {X | (1 / (4 * (|a| + 1)) : ℝ) < |quadratic (gram X) (v d) - L_Q|}
  have hB1 := R_conv (1 / 4) (by norm_num)
  have hB2 := Q_conv (1 / (4 * (|a| + 1))) (by positivity)
  have hAc_tendsto : Tendsto (fun d : ℕ => ((sampleLaw d) (A d)ᶜ).toReal) atTop (𝓝 0) := by
    have hsum : Tendsto (fun d => ((sampleLaw d) (B₁ d)).toReal + ((sampleLaw d) (B₂ d)).toReal)
        atTop (𝓝 0) := by
      simpa only [B₁, B₂, one_div, add_zero] using hB1.add hB2
    refine squeeze_zero' ?_ ?_ hsum
    · filter_upwards with d; exact ENNReal.toReal_nonneg
    · filter_upwards with d
      have := isProb_sampleLaw d
      have hsub : (A d)ᶜ ⊆ B₁ d ∪ B₂ d := by
        intro X hX
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, A] at hX
        simp only [Set.mem_union, Set.mem_ofPred_eq, B₁, B₂]
        by_contra hnot
        push Not at hnot
        have htri : |E d X - L| ≤
            |quadratic (entrywiseSquare X) (v d) - L_R| +
              |a| * |quadratic (gram X) (v d) - L_Q| := by
          have heq : E d X - L =
              (quadratic (entrywiseSquare X) (v d) - L_R) -
                a * (quadratic (gram X) (v d) - L_Q) := by
            dsimp only [E, L]; ring
          rw [heq]
          calc |(quadratic (entrywiseSquare X) (v d) - L_R) -
                a * (quadratic (gram X) (v d) - L_Q)|
              ≤ |quadratic (entrywiseSquare X) (v d) - L_R| +
                  |a * (quadratic (gram X) (v d) - L_Q)| := abs_sub _ _
            _ = |quadratic (entrywiseSquare X) (v d) - L_R| +
                  |a| * |quadratic (gram X) (v d) - L_Q| := by rw [abs_mul]
        have ha_bound : |a| * |quadratic (gram X) (v d) - L_Q| < 1 / 4 := by
          have h1 : |a| * |quadratic (gram X) (v d) - L_Q| ≤
              |a| * (1 / (4 * (|a| + 1))) :=
            mul_le_mul_of_nonneg_left hnot.2 (abs_nonneg a)
          have h2 : |a| * (1 / (4 * (|a| + 1))) < 1 / 4 := by
            have hpos : 0 < 4 * (|a| + 1) := by positivity
            rw [mul_one_div, div_lt_div_iff₀ hpos (by norm_num)]
            linarith
          exact h1.trans_lt h2
        have hEL : |E d X - L| < 1 / 2 := by linarith [hnot.1]
        have hL_tri : |L| ≤ |L - E d X| + |E d X| := by
          simpa using abs_sub_le L (E d X) 0
        rw [abs_sub_comm L (E d X)] at hL_tri
        linarith
      calc ((sampleLaw d) (A d)ᶜ).toReal
          ≤ ((sampleLaw d) (B₁ d ∪ B₂ d)).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ ((sampleLaw d) (B₁ d) + (sampleLaw d) (B₂ d)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
              (measure_union_le _ _)
        _ = ((sampleLaw d) (B₁ d)).toReal + ((sampleLaw d) (B₂ d)).toReal :=
            ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
  have hA_tendsto : Tendsto (fun d : ℕ => ((sampleLaw d) (A d)).toReal) atTop (𝓝 1) := by
    have heq : ∀ d : ℕ, ((sampleLaw d) (A d)).toReal = 1 - ((sampleLaw d) (A d)ᶜ).toReal := by
      intro d
      have := isProb_sampleLaw d
      have hmeasE : Measurable (E d) :=
        ((measurable_quadratic_entrywise (v d)).sub
          ((measurable_quadratic_gram (v d)).const_mul a)).sub measurable_const
      have hmeasA : MeasurableSet (A d) := measurableSet_lt measurable_const hmeasE.abs
      have hcomp := measureReal_compl (μ := sampleLaw d) hmeasA
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one] at hcomp
      linarith
    simp_rw [heq]
    simpa using tendsto_const_nhds.sub hAc_tendsto
  change Tendsto (fun d : ℕ => ((sampleLaw d) (T d)).toReal) atTop (𝓝 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hA_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have := isProb_sampleLaw d
    have hsub : A d ⊆ T d := by
      intro X hX
      simp only [Set.mem_ofPred_eq, A, T] at hX ⊢
      refine ⟨v d, hv_norm d hd, ?_⟩
      rwa [quadratic_sub_lin _ _ _ a b (hv_norm d hd)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  · filter_upwards with d
    have := isProb_sampleLaw d
    have hle : (sampleLaw d) (T d) ≤ (sampleLaw d) Set.univ := measure_mono (Set.subset_univ _)
    simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top _ _) hle

lemma part5_obstruction (a b : ℝ) :
    Tendsto (fun d : ℕ => ((sampleLaw d) {X |
      ∃ v : Rows d → ℝ, (∑ i, (v i) ^ 2) = 1 ∧
        (1 / 2 : ℝ) < |quadratic (entrywiseSquare X -
          (a • gram X + b • (1 : Matrix (Rows d) (Rows d) ℝ))) v|}).toReal)
      atTop (𝓝 1) := by
  by_cases h1 : 1 ≤ |1 - a * 1 - b|
  · exact obstruction_of_converges first (fun _ hd => first_norm_sq hd)
      part3_entrywise_first part1_gram_first a b h1
  · have h3 : 1 ≤ |3 - a * 1 - b| := by
      have htri : (2 : ℝ) = |(3 - a * 1 - b) - (1 - a * 1 - b)| := by norm_num
      have hle : |(3 - a * 1 - b) - (1 - a * 1 - b)| ≤ |3 - a * 1 - b| + |1 - a * 1 - b| :=
        abs_sub _ _
      linarith
    exact obstruction_of_converges uniform (fun _ hd => uniform_norm_sq hd)
      part4_entrywise_uniform part2_gram_uniform a b h3

end Proof409564

theorem OMA.solution : type_of% @OMA.S_mo_409564.main := by
  refine ⟨Proof409564.part1_gram_first, Proof409564.part2_gram_uniform,
    Proof409564.part3_entrywise_first, Proof409564.part4_entrywise_uniform,
    Proof409564.part5_obstruction⟩

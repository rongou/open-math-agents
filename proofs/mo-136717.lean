import OMAStatements.S_mo_136717
import Mathlib

namespace OMA.P136717

open Complex Filter Topology MeasureTheory Real

noncomputable def cN (N : ℕ) (k : ℤ) : ℂ := if 0 ≤ k then ((N.choose k.toNat : ℕ) : ℂ) else 0

lemma sep (δ : ℝ) (hδ : 0 < δ) : OMA.S_mo_136717.Separated δ (fun k : ℤ => δ * k) := by
  intro k l hkl
  have h : (1 : ℤ) ≤ |k - l| := Int.one_le_abs (sub_ne_zero.mpr hkl)
  have h' : (1 : ℝ) ≤ |(k : ℝ) - l| := by
    have : ((|k - l| : ℤ) : ℝ) = |(k : ℝ) - l| := by push_cast; rfl
    rw [← this]; exact_mod_cast h
  rw [← mul_sub, abs_mul, abs_of_pos hδ]
  nlinarith

lemma tsum_fin {E : Type*} [AddCommGroup E] [TopologicalSpace E] (N : ℕ) (F : ℤ → E)
    (hF : ∀ k, (k < 0 ∨ (N : ℤ) < k) → F k = 0) :
    ∑' k, F k = ∑ n ∈ Finset.range (N + 1), F (n : ℤ) := by
  rw [tsum_eq_sum (s := (Finset.range (N + 1)).map Nat.castEmbedding)]
  · rw [Finset.sum_map]; rfl
  · intro k hk
    apply hF
    by_contra hc
    push Not at hc
    apply hk
    rw [Finset.mem_map]
    refine ⟨k.toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · simp only [Nat.castEmbedding_apply]; omega

lemma cN_zero (N : ℕ) (k : ℤ) (hk : k < 0 ∨ (N : ℤ) < k) : cN N k = 0 := by
  unfold cN
  rcases hk with hk | hk
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma cN_nat (N n : ℕ) : cN N (n : ℤ) = ((N.choose n : ℕ) : ℂ) := by
  unfold cN; rw [if_pos (by omega)]; simp

lemma norm_sum (N : ℕ) : ∑' k, ‖cN N k‖ = 2 ^ N := by
  rw [tsum_fin N _ (fun k hk => by rw [cN_zero N k hk]; simp)]
  simp only [cN_nat, Complex.norm_natCast]
  exact_mod_cast Nat.sum_range_choose N

lemma summ (N : ℕ) : Summable (fun k => ‖cN N k‖) := by
  apply summable_of_ne_finset_zero (s := (Finset.range (N + 1)).map Nat.castEmbedding)
  intro k hk
  rw [cN_zero, norm_zero]
  by_contra hc
  push Not at hc
  apply hk
  rw [Finset.mem_map]
  refine ⟨k.toNat, ?_, ?_⟩
  · rw [Finset.mem_range]; omega
  · simp only [Nat.castEmbedding_apply]; omega

lemma inner_eq (N : ℕ) (δ f : ℝ) :
    ∑' k, cN N k * exp (2 * π * I * ((δ * k : ℝ) : ℂ) * f) =
      (1 + exp (2 * π * I * δ * f)) ^ N := by
  rw [tsum_fin N _ (fun k hk => by rw [cN_zero N k hk]; simp), add_comm (1 : ℂ), add_pow]
  apply Finset.sum_congr rfl
  intro n _
  rw [cN_nat, one_pow, mul_one, mul_comm, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma normsq (θ : ℝ) : ‖1 + exp (θ * I)‖ ^ 2 = 2 + 2 * Real.cos θ := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

noncomputable def g (δ : ℝ) (f : ℝ) : ℝ := ‖1 + exp (2 * π * I * δ * f)‖ / 2

lemma g_eq (δ f : ℝ) : g δ f = ‖1 + exp (((2 * π * δ * f : ℝ) : ℂ) * I)‖ / 2 := by
  unfold g; congr 4; push_cast; ring

lemma g_nonneg (δ f : ℝ) : 0 ≤ g δ f := by unfold g; positivity

lemma g_le (δ f : ℝ) : g δ f ≤ 1 := by
  rw [g_eq]
  have h := normsq (2 * π * δ * f)
  have hc := Real.cos_le_one (2 * π * δ * f)
  have hn := norm_nonneg (1 + exp (((2 * π * δ * f : ℝ) : ℂ) * I))
  have : ‖1 + exp (((2 * π * δ * f : ℝ) : ℂ) * I)‖ ≤ 2 := by nlinarith
  linarith

lemma g_lt (δ f : ℝ) (hδ : 0 < δ) (hf : f ∉ Set.range (fun n : ℤ => (n : ℝ) / δ)) :
    g δ f < 1 := by
  rw [g_eq]
  have h := normsq (2 * π * δ * f)
  have hc := Real.cos_le_one (2 * π * δ * f)
  have hne : Real.cos (2 * π * δ * f) ≠ 1 := by
    intro e
    rw [Real.cos_eq_one_iff] at e
    obtain ⟨n, hn⟩ := e
    apply hf
    refine ⟨n, ?_⟩
    have hp := Real.pi_pos
    field_simp
    nlinarith
  have hlt : Real.cos (2 * π * δ * f) < 1 := lt_of_le_of_ne hc hne
  have hn := norm_nonneg (1 + exp (((2 * π * δ * f : ℝ) : ℂ) * I))
  have : ‖1 + exp (((2 * π * δ * f : ℝ) : ℂ) * I)‖ < 2 := by nlinarith
  linarith

lemma g_cont (δ : ℝ) : Continuous (g δ) := by
  unfold g
  fun_prop

end OMA.P136717

open OMA.P136717 Complex Filter Topology MeasureTheory Real in
theorem OMA.solution : type_of% @OMA.S_mo_136717.main := by
  intro Ω hΩ δ hδ
  constructor
  · intro t _ c _
    rw [zero_mul]
    exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  · intro A hA
    by_contra hpos
    push Not at hpos
    have key : ∀ N : ℕ, A ≤ ∫ f in (-Ω)..Ω, g δ f ^ N := by
      intro N
      have h := hA (fun k => δ * k) (sep δ hδ) (cN N) (summ N)
      rw [norm_sum] at h
      have e : (∫ f in (-Ω)..Ω, ‖∑' k, cN N k * exp (2 * π * I * ((δ * k : ℝ) : ℂ) * f)‖) =
          ∫ f in (-Ω)..Ω, (2 : ℝ) ^ N * g δ f ^ N := by
        apply intervalIntegral.integral_congr
        intro f _
        simp only
        rw [inner_eq, norm_pow, g, div_pow]
        field_simp
      rw [e, intervalIntegral.integral_const_mul] at h
      have h2 : (0 : ℝ) < 2 ^ N := by positivity
      rw [mul_comm] at h
      exact le_of_mul_le_mul_left (by linarith) h2
    have tend : Tendsto (fun N : ℕ => ∫ f in (-Ω)..Ω, g δ f ^ N) atTop (𝓝 0) := by
      have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (μ := volume) (a := -Ω) (b := Ω) (l := atTop)
        (F := fun (N : ℕ) f => g δ f ^ N) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
        (Eventually.of_forall fun N =>
          ((g_cont δ).pow N).aestronglyMeasurable)
        (Eventually.of_forall fun N => Eventually.of_forall fun f _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (g_nonneg δ f) N)]
          exact pow_le_one₀ (g_nonneg δ f) (g_le δ f))
        intervalIntegrable_const
        (by
          have hS : volume (Set.range (fun n : ℤ => (n : ℝ) / δ)) = 0 :=
            (Set.countable_range _).measure_zero _
          filter_upwards [measure_eq_zero_iff_ae_notMem.1 hS] with f hf _
          exact tendsto_pow_atTop_nhds_zero_of_lt_one (g_nonneg δ f) (g_lt δ f hδ hf))
      simpa using this
    obtain ⟨N, hN⟩ := (tend.eventually (gt_mem_nhds hpos)).exists
    linarith [key N]

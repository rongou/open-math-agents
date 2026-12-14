import OMAReductions.R_mo_382510_R1

-- Step mo-382510.R1.H4: hypothesis H4 of reduction mo-382510.R1
-- Credit: @MatEE404
-- H4 := if f is asymptotic to C a^n n^b (C, a > 0) then f(n+1)/f(n) tends to a.
-- Proof: f(n+1)/f(n) is asymptotically equivalent to g(n+1)/g(n) for g n = C a^n n^b
-- (IsEquivalent.comp_tendsto and IsEquivalent.div), and for n >= 1 that quotient equals
-- a * (1 + 1/n)^b, which tends to a * 1^b = a.

open Filter Asymptotics
open scoped Topology

theorem OMA.solution : OMA.R_mo_382510_R1.H4 := by
  intro f C a b hC ha hf
  set g : ℕ → ℝ := fun n => C * a ^ n * (n : ℝ) ^ b with hg
  have h1 : (fun n => f (n + 1)) ~[atTop] (fun n => g (n + 1)) :=
    hf.comp_tendsto (tendsto_add_atTop_nat 1)
  have h2 := h1.div hf
  have hev : (fun n : ℕ => a * (1 + (n : ℝ)⁻¹) ^ b) =ᶠ[atTop]
      ((fun n => g (n + 1)) / g) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsplit : (1 + (n : ℝ)⁻¹) = ((n : ℝ) + 1) / n := by field_simp
    simp only [Pi.div_apply, hg]
    rw [hsplit, div_zpow, pow_succ]
    push_cast
    have hz0 : (n : ℝ) ^ b ≠ 0 := zpow_ne_zero b hn0
    have ha0 : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
    field_simp
  have hlim0 : Tendsto (fun n : ℕ => a * (1 + (n : ℝ)⁻¹) ^ b) atTop (𝓝 a) := by
    have ht : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (1 : ℝ)
    have hz : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) ^ b) atTop (𝓝 ((1 : ℝ) ^ b)) :=
      ((continuousAt_zpow₀ (1 : ℝ) b (Or.inl one_ne_zero)).tendsto).comp ht
    simpa using hz.const_mul a
  have hlim : Tendsto ((fun n => g (n + 1)) / g) atTop (𝓝 a) := hlim0.congr' hev
  exact h2.symm.tendsto_nhds hlim

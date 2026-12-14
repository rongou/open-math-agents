import OMAStatements.S_arxiv_2510_27319
import Mathlib
open OMA.S_arxiv_2510_27319 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_27319.main := by
  intro play arm t scope β ζ ψ ρ ν qρ qν hβ hζ hψ hψρ hρν hν hq hgap hpull
  set S := scopedPulls play arm t scope
  have hΔ : 0 < qρ - qν := by linarith
  have hρt : 0 < ρ * t := by linarith
  have ht : (0 : ℝ) < t := by
    by_contra h; push Not at h
    have : (t : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg t)
    rw [this, mul_zero] at hρt; exact lt_irrefl _ hρt
  have hρ : 0 < ρ := by
    by_contra h; push Not at h; nlinarith
  have hν0 : 0 < ν := by linarith
  -- part 1
  have h1 : (S.card : ℝ) ≤ 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 + 1 := by
    have hnn : 0 ≤ 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 := by positivity
    by_cases hc : S.card ≤ 1
    · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hc
      linarith
    · push Not at hc
      have hne : S.Nonempty := Finset.card_pos.1 (by omega)
      set m := S.max' hne
      have hm : m ∈ S := S.max'_mem hne
      have hsub : S.erase m ⊆ (Finset.range m).filter (fun s => play s = arm) := by
        intro s hs
        obtain ⟨hsm, hsS⟩ := Finset.mem_erase.1 hs
        have hle := S.le_max' s hsS
        have hlt : s < m := lt_of_le_of_ne hle hsm
        simp only [S, scopedPulls, Finset.mem_filter] at hsS
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hsS.2.2⟩
      have hcard : S.card - 1 ≤ priorPulls play arm m := by
        rw [← Finset.card_erase_of_mem hm]
        exact Finset.card_le_card hsub
      have hP : 0 < priorPulls play arm m := by omega
      have hP' : (0 : ℝ) < priorPulls play arm m := by exact_mod_cast hP
      have hb := hpull m hm hP
      have hs : (qρ - qν) / 2 ≤ Real.sqrt (ζ ^ 2 * β / priorPulls play arm m) := by linarith
      have hs2 := (Real.le_sqrt (by linarith) (by positivity)).1 hs
      have hPb : (priorPulls play arm m : ℝ) ≤ 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hP'] at hs2
        nlinarith
      have hc' : (S.card : ℝ) - 1 ≤ priorPulls play arm m := by
        have : ((S.card - 1 : ℕ) : ℝ) ≤ priorPulls play arm m := by exact_mod_cast hcard
        rw [Nat.cast_sub (by omega)] at this
        simpa using this
      linarith
  -- part 2
  have h2 : 4 * ζ ^ 2 * β / (qρ - qν) ^ 2 ≤ 4 * β * (ρ * t) / (ψ * ν) := by
    have hg : ζ * Real.sqrt (ν * ψ / (ρ * t)) ≤ qρ - qν := by linarith
    have hsq : ζ ^ 2 * (ν * ψ / (ρ * t)) ≤ (qρ - qν) ^ 2 := by
      have h0 : 0 ≤ ζ * Real.sqrt (ν * ψ / (ρ * t)) := by positivity
      have := mul_self_le_mul_self h0 hg
      rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)] at this
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hψν : 0 < ψ * ν := by positivity
    have key : ζ ^ 2 * (ν * ψ) ≤ (qρ - qν) ^ 2 * (ρ * t) := by
      have e : ζ ^ 2 * (ν * ψ) = ζ ^ 2 * (ν * ψ / (ρ * t)) * (ρ * t) := by field_simp
      rw [e]; exact mul_le_mul_of_nonneg_right hsq hρt.le
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ 4 * β)]
  -- part 3
  have h3 : 1 ≤ 4 * β * (ρ * t) / (ψ * ν) := by
    rw [le_div_iff₀ (by positivity)]
    have : ψ * ν ≤ ρ * t := by nlinarith
    nlinarith
  have e8 : 8 * β * (ρ * t) / (ψ * ν) = 2 * (4 * β * (ρ * t) / (ψ * ν)) := by ring
  refine ⟨h1, by linarith, by linarith⟩

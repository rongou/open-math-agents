import OMAStatements.S_mo_79605
import Mathlib

open Filter
open scoped Topology

namespace OMA.Aux79605

theorem powD (ρ : ℂ) (m n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ (z - ρ) ^ m) ρ = if n = m then (m.factorial : ℂ) else 0 := by
  have := congrFun (iteratedDeriv_comp_sub_const (n := n) (f := fun z : ℂ ↦ z ^ m) (s := ρ)) ρ
  simp only [sub_self, iteratedDeriv_fun_pow_zero] at this
  rw [this]
  split_ifs <;> simp

theorem sol : type_of% @OMA.S_mo_79605.main := by
  intro ρ hρ
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) hρ
  have hA : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  have h2 : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
    rw [(analyticOn_riemannZeta 2 (by norm_num)).analyticOrderAt_eq_zero.mpr
      (riemannZeta_ne_zero_of_one_lt_re (by norm_num))]
    simp
  have hfin : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected analyticOn_riemannZeta hpc (by norm_num) hρ1 h2
  set m := (analyticOrderAt riemannZeta ρ).toNat with hmdef
  have hm : analyticOrderAt riemannZeta ρ = m := (ENat.natCast_toNat hfin).symm
  obtain ⟨g, hg, hg0, hfg⟩ := hA.analyticOrderAt_eq_natCast.mp hm
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      have := hfg.self_of_nhds
      rw [h0, hρ] at this
      simp at this
      exact hg0 this.symm
    · exact h0
  set f : ℂ → ℂ := fun z ↦ (g z)⁻¹ with hfdef
  have hfA : AnalyticAt ℂ f ρ := hg.inv hg0
  obtain ⟨r, hr, hfr⟩ := hfA.exists_ball_analyticOnNhd
  have hgne : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  set c : ℕ → ℂ := fun j ↦ (j.factorial : ℂ)⁻¹ * iteratedDeriv j f ρ with hcdef
  -- key derivative identity
  have hkey : ∀ n, iteratedDeriv n (fun z ↦ riemannZeta z * f z) ρ =
      if n = m then (m.factorial : ℂ) else 0 := by
    intro n
    rw [← powD ρ m n]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [hfg, hgne] with z hz hz'
    rw [hz, smul_eq_mul, hfdef, mul_assoc, mul_inv_cancel₀ hz', mul_one]
  have hconv : ∀ n : ℕ, (∑ k ∈ Finset.range (n+1), OMA.S_mo_79605.zetaCoeff ρ k * c (n-k)) =
      if n = m then 1 else 0 := by
    intro n
    have hL := iteratedDeriv_fun_mul (n := n) (x := ρ) (f := riemannZeta) (g := f)
      hA.contDiffAt hfA.contDiffAt
    rw [hkey n] at hL
    have hterm : ∀ i ∈ Finset.range (n+1), OMA.S_mo_79605.zetaCoeff ρ i * c (n - i) =
        (n.factorial : ℂ)⁻¹ * ((n.choose i : ℂ) * iteratedDeriv i riemannZeta ρ *
          iteratedDeriv (n - i) f ρ) := by
      intro i hi
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hc := Nat.choose_mul_factorial_mul_factorial hi'
      have hc' : ((n.choose i : ℂ) * i.factorial * (n - i).factorial) = n.factorial := by
        exact_mod_cast hc
      simp only [OMA.S_mo_79605.zetaCoeff, hcdef]
      have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
      have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have h4 : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
      rw [← hc']
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hL]
    split_ifs with h
    · subst h
      exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _)
    · simp
  refine ⟨m, c, hmpos, hm, ?_, ?_, hconv⟩
  · -- Laurent expansion
    have hball : Metric.ball ρ r ∈ 𝓝 ρ := Metric.ball_mem_nhds ρ hr
    filter_upwards [nhdsWithin_le_nhds hfg, nhdsWithin_le_nhds hball, self_mem_nhdsWithin]
      with z hz hzb hzne
    have hT := Complex.hasSum_taylorSeries_on_ball
      (fun y hy ↦ (hfr y hy).differentiableAt.differentiableWithinAt) hzb
    have hT2 := hT.div_const ((z - ρ) ^ m)
    have hzr : z - ρ ≠ 0 := sub_ne_zero.mpr hzne
    have e1 : (fun j : ℕ ↦ c j * (z - ρ) ^ j / (z - ρ) ^ m) =
        (fun i : ℕ ↦ (i.factorial : ℂ)⁻¹ • (z - ρ) ^ i • iteratedDeriv i f ρ / (z - ρ) ^ m) := by
      funext j
      simp only [hcdef, smul_eq_mul]
      ring
    have e2 : (riemannZeta z)⁻¹ = f z / (z - ρ) ^ m := by
      rw [hz, smul_eq_mul, mul_inv, hfdef, div_eq_mul_inv, mul_comm]
    rw [e1, e2]
    exact hT2
  · -- c 0
    have hzm : OMA.S_mo_79605.zetaCoeff ρ m = g ρ := by
      have hE : iteratedDeriv m riemannZeta ρ =
          iteratedDeriv m (fun z ↦ (z - ρ) ^ m * g z) ρ :=
        Filter.EventuallyEq.iteratedDeriv_eq m (by
          filter_upwards [hfg] with z hz
          rw [hz, smul_eq_mul])
      rw [iteratedDeriv_fun_mul (by fun_prop) hg.contDiffAt] at hE
      rw [Finset.sum_eq_single m] at hE
      · simp only [OMA.S_mo_79605.zetaCoeff, hE, powD, if_true, Nat.choose_self, Nat.sub_self,
          iteratedDeriv_zero]
        have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
        field_simp
        simp
      · intro b _ hb
        simp [powD, hb]
      · intro h; simp at h
    simp only [hcdef, hzm, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_zero, hfdef]

end OMA.Aux79605

theorem OMA.solution : type_of% @OMA.S_mo_79605.main := OMA.Aux79605.sol

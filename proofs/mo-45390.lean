import OMAStatements.S_mo_45390
import Mathlib

open Filter Asymptotics Topology OMA.S_mo_45390

theorem OMA.solution : type_of% @OMA.S_mo_45390.main := by
  intro a b ha hb h c hc hcb f
  have hc1 : c < 1 := lt_of_lt_of_le hcb (min_le_right _ _)
  have hcb' : c < b := lt_of_lt_of_le hcb (min_le_left _ _)
  set g : ℝ → ℝ := fun x => a * Real.exp (b * x) with hg
  set T : ℝ → ℝ := fun x => ∑ k ∈ Finset.range ⌈x⌉₊, c ^ k * ((x - k) ^ k / k.factorial) with hTdef
  have hsplit : delayed f = delayed Real.exp + T := by
    funext x
    simp only [delayed, Pi.add_apply, T, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : iteratedDeriv k f 0 = 1 + c ^ k := by
      have := iteratedDeriv_fun_add (n := k) (x := (0:ℝ)) (f := Real.exp) (g := fun x => Real.exp (c * x))
        Real.contDiff_exp.contDiffAt ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt)
      simp only [f]
      rw [this, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, iteratedDeriv_exp_const_mul]
      simp
    rw [h1, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
    ring
  have hT : T =o[atTop] g := by
    rw [isLittleO_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity) hc1
    have hE : ∀ᶠ x in atTop, delayed Real.exp x ≤ 2 * g x := by
      have := h.isLittleO.def (show (0:ℝ) < 1 by norm_num)
      filter_upwards [this] with x hx
      have hgx : 0 < g x := by simp only [g]; positivity
      rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hgx] at hx
      have := le_abs_self (delayed Real.exp x - g x)
      linarith
    have hP : (fun x : ℝ => ∑ k ∈ Finset.range K, x ^ k) =o[atTop] g := by
      simp only [g]
      rw [isLittleO_const_mul_right_iff ha.ne']
      exact IsLittleO.fun_sum fun k _ => isLittleO_pow_exp_pos_mul_atTop k hb
    have hP' := hP.def (show 0 < ε / 2 by positivity)
    filter_upwards [hE, hP', eventually_ge_atTop (1:ℝ)] with x hEx hPx hx1
    have hgx : 0 < g x := by simp only [g]; positivity
    have hpos : ∀ k ∈ Finset.range ⌈x⌉₊, 0 ≤ (x - k) ^ k / k.factorial := by
      intro k hk
      have : (k:ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
      have : 0 ≤ x - k := by linarith
      positivity
    have hbound : T x ≤ (∑ k ∈ Finset.range K, x ^ k) + c ^ K * delayed Real.exp x := by
      have step : T x ≤ ∑ k ∈ Finset.range ⌈x⌉₊,
          ((if k < K then x ^ k else 0) + c ^ K * ((x - k) ^ k / k.factorial)) := by
        apply Finset.sum_le_sum
        intro k hk
        have ht := hpos k hk
        have hkx : (k:ℝ) < x := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
        split_ifs with hkK
        · have h1 : c ^ k ≤ 1 := pow_le_one₀ hc.le hc1.le
          have h2 : (x - k) ^ k / k.factorial ≤ x ^ k := by
            have h3 : (x - k) ^ k ≤ x ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
            have h4 : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
            calc (x - k) ^ k / k.factorial ≤ (x - k) ^ k := div_le_self (by positivity) h4
              _ ≤ x ^ k := h3
          have h5 : 0 ≤ c ^ K * ((x - k) ^ k / k.factorial) := by positivity
          nlinarith [mul_le_mul h1 h2 ht zero_le_one]
        · have : c ^ k ≤ c ^ K := pow_le_pow_of_le_one hc.le hc1.le (by omega)
          nlinarith [mul_le_mul_of_nonneg_right this ht]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at step
      have hsub : ∑ k ∈ Finset.range ⌈x⌉₊, (if k < K then x ^ k else 0) ≤ ∑ k ∈ Finset.range K, x ^ k := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_filter] at hk; exact Finset.mem_range.mpr hk.2
        · intro k _ _; positivity
      simp only [delayed, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero, one_mul]
      linarith
    have hT0 : 0 ≤ T x := by
      apply Finset.sum_nonneg; intro k hk; have := hpos k hk; positivity
    have hPnn : 0 ≤ ∑ k ∈ Finset.range K, x ^ k := Finset.sum_nonneg fun k _ => by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hT0, abs_of_pos hgx]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hPnn, abs_of_pos hgx] at hPx
    have hcK : 0 ≤ c ^ K := by positivity
    have hEnn : 0 ≤ delayed Real.exp x := by
      simp only [delayed]; exact Finset.sum_nonneg fun k hk => by
        have := hpos k hk; simpa [iteratedDeriv_eq_iterate, Real.iter_deriv_exp] using this
    nlinarith [mul_le_mul_of_nonneg_left hEx hcK, mul_le_mul_of_nonneg_right hK.le hgx.le]
  have h1 : delayed f ~[atTop] g := by
    rw [hsplit]; exact h.add_isLittleO hT
  have h2 : (fun x => a * f (b * x)) ~[atTop] g := by
    have hw : (fun x => a * Real.exp (c * (b * x))) =o[atTop] g := by
      simp only [g]
      rw [isLittleO_const_mul_right_iff ha.ne', isLittleO_const_mul_left_iff ha.ne']
      rw [Real.isLittleO_exp_comp_exp_comp]
      have hbc : 0 < b - c * b := by nlinarith
      refine (tendsto_id.const_mul_atTop hbc).congr fun x => ?_
      simp only [id]; ring
    have := (IsEquivalent.refl (u := g) (l := atTop)).add_isLittleO hw
    have e : (fun x => a * f (b * x)) = g + fun x => a * Real.exp (c * (b * x)) := by
      funext x; simp [f, g, mul_add]
    rw [e]; exact this
  exact h1.trans h2.symm


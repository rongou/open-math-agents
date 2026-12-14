import FormalConjectures.ErdosProblems.«285»

/-! Shorter proof of `Erdos285.erdos_285.variants.lb`. -/

open Real

theorem OMA.solution : type_of% @Erdos285.erdos_285.variants.lb := by
  intro f S _ h
  have he : 0 < exp 1 - 1 := by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  refine ⟨fun k => -((k : ℝ) + 1)⁻¹, ?_, fun k hk => ?_⟩
  · change (fun k : ℕ => -((k : ℝ) + 1)⁻¹) =o[Filter.atTop] (fun _ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  · obtain ⟨n, hn, h0, hsum, hlast⟩ := (h k hk).1
    have hpos (i : Fin (k + 1)) : 1 ≤ n i := Nat.pos_of_ne_zero fun hz => h0 ⟨i, hz⟩
    have hg : ∀ d (i : Fin (k + 1)) (hd : i.1 + d ≤ k), n i + d ≤ n ⟨i.1 + d, by omega⟩ := by
      intro d; induction d with
      | zero => intro i _; exact le_rfl
      | succ d ih => intro i hd; exact Nat.lt_of_le_of_lt (ih i (by omega)) (hn (Fin.lt_def.mpr (by simp)))
    have hgap (i : Fin (k + 1)) : n i + (k - i.1) ≤ f k := by
      have := hg (k - i.1) i (by omega)
      rwa [show (⟨i.1 + (k - i.1), by omega⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by simp; omega), hlast] at this
    let m := f k - k
    have hm1 : 1 ≤ m := by have := hgap 0; have := hpos 0; simp at *; omega
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hlog : log ((m : ℝ) + (k + 1 : ℕ)) - log m ≤ 1 := by
      have htel : ∑ i : Fin (k + 1), (log ((m : ℝ) + i.1 + 1) - log ((m : ℝ) + i.1)) =
          log ((m : ℝ) + (k + 1 : ℕ)) - log m := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => log ((m : ℝ) + i + 1) - log ((m : ℝ) + i))]
        simpa [add_assoc] using Finset.sum_range_sub (fun i : ℕ => log ((m : ℝ) + i)) (k + 1)
      rw [← htel]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum.ge
      have hni : (0 : ℝ) < n i := by exact_mod_cast hpos i
      have hx : (0 : ℝ) < m + i.1 := by positivity
      have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + i.1 + 1) / (m + i.1) by positivity)
      rw [log_div (by positivity) hx.ne', add_div, div_self hx.ne'] at h1
      have hle : (n i : ℝ) ≤ m + i.1 := by exact_mod_cast (by have := hgap i; omega : n i ≤ m + i.1)
      have h2 := one_div_le_one_div_of_le hni hle
      linarith
    have hexp : (m : ℝ) + (k + 1 : ℕ) ≤ exp 1 * m := by
      calc (m : ℝ) + (k + 1 : ℕ) = exp (log ((m : ℝ) + (k + 1 : ℕ))) := (exp_log (by positivity)).symm
        _ ≤ exp (1 + log m) := exp_le_exp.mpr (by linarith)
        _ = exp 1 * m := by rw [exp_add, exp_log hmpos]
    have hmN : (m : ℝ) = f k - k := by rw [Nat.cast_sub (by have := hgap 0; simp at *; omega)]
    rw [hmN] at hexp
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [show (1 + -((k : ℝ) + 1)⁻¹) * exp 1 / (exp 1 - 1) * (k + 1) = k * exp 1 / (exp 1 - 1) by field_simp; ring,
      div_le_iff₀ he]
    push_cast at hexp; linarith

import OMAStatements.S_arxiv_2512_19421
import Mathlib

theorem OMA.mvt_2512 (β α q : ℝ) (hβ : 0 < β) (h : β ≤ α) :
    ∃ ξ, β ≤ ξ ∧ ξ ≤ α ∧ α ^ q - β ^ q = q * ξ ^ (q - 1) * (α - β) := by
  rcases h.eq_or_lt with h | h
  · exact ⟨β, le_rfl, h.le, by subst h; ring⟩
  · obtain ⟨ξ, hξ, hd⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ q)
      (fun x => q * x ^ (q - 1)) h
      (fun x hx => (Real.continuousAt_rpow_const x q
        (Or.inl (ne_of_gt (lt_of_lt_of_le hβ hx.1)))).continuousWithinAt)
      (fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans hβ hx.1))))
    refine ⟨ξ, hξ.1.le, hξ.2.le, ?_⟩
    rw [hd]
    field_simp [sub_ne_zero.mpr h.ne']

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_19421.main := by
  intro c₁ c₂ α β q hc1 hβ hβα hα
  have hc2 : 0 < c₂ := by linarith
  have hc12 : c₁ ≤ c₂ := by linarith
  have hab : 0 ≤ α - β := by linarith
  obtain ⟨ξ, h1, h2, hξ⟩ := OMA.mvt_2512 β α q (by linarith) hβα
  have hξ0 : 0 < ξ := by linarith
  have hc1q : c₁ ^ q = c₁ ^ (q - 1) * c₁ := by
    rw [Real.rpow_sub_one hc1.ne']; field_simp
  have hc2q : c₂ ^ q = c₂ ^ (q - 1) * c₂ := by
    rw [Real.rpow_sub_one hc2.ne']; field_simp
  have hc1q2 : c₁ ^ (2 - q) = c₁ / c₁ ^ (q - 1) := by
    rw [show (2 : ℝ) - q = 1 - (q - 1) by ring, Real.rpow_sub hc1, Real.rpow_one]
  have hc2q2 : c₂ ^ (2 - q) = c₂ / c₂ ^ (q - 1) := by
    rw [show (2 : ℝ) - q = 1 - (q - 1) by ring, Real.rpow_sub hc2, Real.rpow_one]
  have p1 : 0 < c₁ ^ (q - 1) := Real.rpow_pos_of_pos hc1 _
  have p2 : 0 < c₂ ^ (q - 1) := Real.rpow_pos_of_pos hc2 _
  rw [hξ]
  refine ⟨fun hq => ⟨?_, ?_⟩, fun hq0 hq1 => ⟨?_, ?_⟩⟩
  · have e1 : c₁ ^ (q - 1) ≤ ξ ^ (q - 1) := Real.rpow_le_rpow hc1.le (by linarith) (by linarith)
    have e2 : c₁ ^ q / c₂ ≤ c₁ ^ (q - 1) := by
      rw [hc1q, div_le_iff₀ hc2]; nlinarith
    have : c₁ ^ q / c₂ ≤ ξ ^ (q - 1) := e2.trans e1
    have hq' : 0 ≤ q := by linarith
    gcongr
  · have e1 : ξ ^ (q - 1) ≤ c₂ ^ (q - 1) := Real.rpow_le_rpow hξ0.le (by linarith) (by linarith)
    have e2 : c₂ ^ (q - 1) ≤ c₂ ^ q / c₁ := by
      rw [hc2q, le_div_iff₀ hc1]; nlinarith
    have : ξ ^ (q - 1) ≤ c₂ ^ q / c₁ := e1.trans e2
    have hq' : 0 ≤ q := by linarith
    gcongr
  · have e1 : c₂ ^ (q - 1) ≤ ξ ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hξ0 (by linarith) (by linarith)
    have e2 : c₁ / c₂ ^ (2 - q) ≤ c₂ ^ (q - 1) := by
      rw [hc2q2, div_div_eq_mul_div, div_le_iff₀ hc2]; nlinarith
    have : c₁ / c₂ ^ (2 - q) ≤ ξ ^ (q - 1) := e2.trans e1
    gcongr
  · have e1 : ξ ^ (q - 1) ≤ c₁ ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hc1 (by linarith) (by linarith)
    have e2 : c₁ ^ (q - 1) ≤ c₂ / c₁ ^ (2 - q) := by
      rw [hc1q2, div_div_eq_mul_div, le_div_iff₀ hc1]; nlinarith
    have : ξ ^ (q - 1) ≤ c₂ / c₁ ^ (2 - q) := e1.trans e2
    gcongr

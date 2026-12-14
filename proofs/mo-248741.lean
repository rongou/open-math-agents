import OMAStatements.S_mo_248741

open OMA.S_mo_248741 Polynomial

private lemma key (a b c d : ℤ) (h0 : 0 ≤ b * d) (h1 : 0 ≤ a * d + b * c) (h2 : 0 ≤ a * c)
    (hcd : c ≠ 0 ∨ d ≠ 0) : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0) := by
  by_contra hn
  have : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by omega
  rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have : d ≤ 0 := by nlinarith
    have : 0 ≤ c := by nlinarith
    rcases hcd with h | h <;> rcases Ne.lt_or_gt h with h | h <;> nlinarith
  · have : 0 ≤ d := by nlinarith
    have : c ≤ 0 := by nlinarith
    rcases hcd with h | h <;> rcases Ne.lt_or_gt h with h | h <;> nlinarith

private lemma sameSign_of_le_one (p : ℤ[X]) (hp : p.natDegree ≤ 1)
    (h : (0 ≤ p.coeff 0 ∧ 0 ≤ p.coeff 1) ∨ (p.coeff 0 ≤ 0 ∧ p.coeff 1 ≤ 0)) : SameSign p := by
  have hz : ∀ i, 2 ≤ i → p.coeff i = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; intro i
    rcases i with _ | _ | i
    · exact h0
    · exact h1
    · rw [hz _ (by omega)]
  · right; intro i
    rcases i with _ | _ | i
    · exact h0
    · exact h1
    · rw [hz _ (by omega)]

private lemma const_case (f g h : ℤ[X]) (hf : SameSign f) (hf0 : f ≠ 0) (hfg : f = g * h)
    (hg : g.natDegree = 0) : SameSign g ∧ SameSign h := by
  set c := g.coeff 0
  have hgC : g = C c := eq_C_of_natDegree_eq_zero hg
  have hc : c ≠ 0 := by
    intro hc; apply hf0; rw [hfg, hgC, hc]; simp
  have hcoef : ∀ i, f.coeff i = c * h.coeff i := by
    intro i; rw [hfg, hgC, coeff_C_mul]
  have hgs : ∀ i, g.coeff i = if i = 0 then c else 0 := by
    intro i; rw [hgC, coeff_C]
  rcases lt_or_gt_of_ne hc with hc' | hc'
  · refine ⟨Or.inr fun i => ?_, ?_⟩
    · rw [hgs]; split_ifs <;> omega
    rcases hf with hf | hf
    · right; intro i; have := hf i; rw [hcoef] at this; nlinarith
    · left; intro i; have := hf i; rw [hcoef] at this; nlinarith
  · refine ⟨Or.inl fun i => ?_, ?_⟩
    · rw [hgs]; split_ifs <;> omega
    rcases hf with hf | hf
    · left; intro i; have := hf i; rw [hcoef] at this; nlinarith
    · right; intro i; have := hf i; rw [hcoef] at this; nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_248741.main := by
  refine ⟨?_, ?_⟩
  · intro H
    have hfac : (X ^ 3 + 1 : ℤ[X]) = (X + 1) * (X ^ 2 - X + 1) := by ring
    have hf : SameSign (X ^ 3 + 1 : ℤ[X]) := by
      left; intro i
      simp only [coeff_add, coeff_X_pow, coeff_one]
      split_ifs <;> omega
    have := (H _ _ _ hf hfac).2
    rcases this with h | h
    · have := h 1
      simp [coeff_X, coeff_one] at this
    · have := h 0
      simp [coeff_X, coeff_one] at this
  · intro f g h hf hf0 hdeg hfg
    have hg0 : g ≠ 0 := by rintro rfl; simp at hfg; exact hf0 hfg
    have hh0 : h ≠ 0 := by rintro rfl; simp at hfg; exact hf0 hfg
    have hdeg' : f.natDegree = g.natDegree + h.natDegree := by
      rw [hfg]; exact natDegree_mul hg0 hh0
    by_cases hg : g.natDegree = 0
    · exact const_case f g h hf hf0 hfg hg
    by_cases hh : h.natDegree = 0
    · have := const_case f h g hf hf0 (by rw [hfg, mul_comm]) hh
      exact ⟨this.2, this.1⟩
    have hg1 : g.natDegree ≤ 1 := by omega
    have hh1 : h.natDegree ≤ 1 := by omega
    have hg2 : g.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hh2 : h.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have e0 : f.coeff 0 = g.coeff 0 * h.coeff 0 := by
      rw [hfg, coeff_mul]; simp
    have e1 : f.coeff 1 = g.coeff 1 * h.coeff 0 + g.coeff 0 * h.coeff 1 := by
      rw [hfg, coeff_mul, Finset.Nat.antidiagonal_succ]; simp; ring
    have e2 : f.coeff 2 = g.coeff 1 * h.coeff 1 := by
      rw [hfg, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hg2, hh2]
    have hgne : g.coeff 0 ≠ 0 ∨ g.coeff 1 ≠ 0 := by
      by_contra hc; push Not at hc; apply hg0
      rw [eq_X_add_C_of_natDegree_le_one hg1, hc.1, hc.2]; simp
    have hhne : h.coeff 0 ≠ 0 ∨ h.coeff 1 ≠ 0 := by
      by_contra hc; push Not at hc; apply hh0
      rw [eq_X_add_C_of_natDegree_le_one hh1, hc.1, hc.2]; simp
    set a := g.coeff 1; set b := g.coeff 0; set c := h.coeff 1; set d := h.coeff 0
    rcases hf with hf | hf
    · have k0 := hf 0; have k1 := hf 1; have k2 := hf 2
      rw [e0] at k0; rw [e1] at k1; rw [e2] at k2
      refine ⟨sameSign_of_le_one g hg1 ?_, sameSign_of_le_one h hh1 ?_⟩
      · have := key a b c d k0 (by linarith) k2 (hhne.symm)
        rcases this with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inl ⟨q, p⟩
        · exact Or.inr ⟨q, p⟩
      · have := key c d a b (by linarith) (by linarith) (by linarith) (hgne.symm)
        rcases this with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inl ⟨q, p⟩
        · exact Or.inr ⟨q, p⟩
    · have k0 := hf 0; have k1 := hf 1; have k2 := hf 2
      rw [e0] at k0; rw [e1] at k1; rw [e2] at k2
      refine ⟨sameSign_of_le_one g hg1 ?_, sameSign_of_le_one h hh1 ?_⟩
      · have := key a b (-c) (-d) (by linarith) (by linarith) (by linarith)
          (by rcases hhne with h' | h' <;> [right; left] <;> omega)
        rcases this with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inl ⟨q, p⟩
        · exact Or.inr ⟨q, p⟩
      · have := key c d (-a) (-b) (by linarith) (by linarith) (by linarith)
          (by rcases hgne with h' | h' <;> [right; left] <;> omega)
        rcases this with ⟨p, q⟩ | ⟨p, q⟩
        · exact Or.inl ⟨q, p⟩
        · exact Or.inr ⟨q, p⟩

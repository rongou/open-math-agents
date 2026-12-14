import OMAStatements.S_mo_343730
import Mathlib
namespace OMA.S_mo_343730
open Polynomial

noncomputable def QQ (m : ℕ) : ℕ[X] := ∑ j ∈ Finset.range m, X ^ j

theorem sumNat_eq (f : ℕ → ℕ) : ∀ n, sumNat f n = ∑ j ∈ Finset.range n, f j
  | 0 => rfl
  | n + 1 => by rw [sumNat, sumNat_eq f n, Finset.sum_range_succ]

theorem ppc_eq (m r : ℕ) : ∀ k, polyPowCoeff m r k = ((QQ m) ^ r).coeff k := by
  induction r with
  | zero => intro k; simp [polyPowCoeff, coeff_one]
  | succ r ih =>
    intro k
    rw [polyPowCoeff, sumNat_eq, pow_succ', QQ, Finset.sum_mul, finset_sum_coeff]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [coeff_X_pow_mul', ← QQ, ih]

theorem coeffQ (m i : ℕ) : (QQ m).coeff i = if i < m then 1 else 0 := by
  simp [QQ, finset_sum_coeff, coeff_X_pow]

theorem natDegQ (m : ℕ) : (QQ m).natDegree ≤ m - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN; rw [coeffQ]; split_ifs <;> omega

theorem natDegQr (m r : ℕ) : ((QQ m) ^ r).natDegree ≤ r * (m - 1) :=
  le_trans natDegree_pow_le (Nat.mul_le_mul_left r (natDegQ m))

theorem reflQ (m : ℕ) : reflect (m - 1) (QQ m) = QQ m := by
  ext i
  rw [coeff_reflect, coeffQ, coeffQ]
  by_cases h : i ≤ m - 1
  · rw [revAt_le h]; split_ifs <;> omega
  · rw [revAt_eq_self_of_lt (by omega)]

theorem reflQr (m : ℕ) : ∀ r, reflect (r * (m - 1)) ((QQ m) ^ r) = (QQ m) ^ r
  | 0 => by simpa using reflect_C (1 : ℕ) 0
  | r + 1 => by
    rw [pow_succ, show (r + 1) * (m - 1) = r * (m - 1) + (m - 1) by ring,
      reflect_mul _ _ (natDegQr m r) (natDegQ m), reflQr m r, reflQ]

theorem comp3_comp3 (a : Fin 3) : comp3 (comp3 a) = a := by
  apply Fin.ext; simp [comp3]; omega

theorem compMono_inj (x y : Mono4) : compMono x = compMono y ↔ x = y := by
  constructor
  · intro h
    have := congrArg compMono h
    simpa [compMono, comp3_comp3] using this
  · rintro rfl; rfl

theorem deg_comp (m : Mono4) : monoDeg (compMono m) = 8 - monoDeg m := by
  obtain ⟨a, b, c, d⟩ := m
  simp only [monoDeg, compMono, comp3]
  have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
  omega

end OMA.S_mo_343730

open Polynomial OMA.S_mo_343730 in
/-- Explicit lattice/Picard computations; jacDim is the coefficient sequence of (1+x+...+x^(d-2))^4, so degree bound, value at 1 and palindromicity (via Polynomial.reflect) give the general claims; the socle pairing is perfect by testing against the indicator of the complementary monomial. -/
theorem OMA.solution : type_of% @OMA.S_mo_343730.main := by
  refine ⟨⟨?_, ?_⟩, ⟨⟨by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide⟩, ?_⟩, ⟨fun T V11 V02 ivhs z02 h v γ => h _, ?_⟩, ?_⟩
  · intro d hd
    dsimp only
    refine ⟨by simp [lineLatticePair], by simp [lineLatticePair], by simp [lineLatticePair],
      by simp [lineLatticePair] <;> ring, by simp [lineLatticePair] <;> ring,
      by simp [lineLatticePair] <;> ring, ?_⟩
    intro a b h
    have h1 := h (1, 0)
    have h2 := h (0, 1)
    simp only [lineLatticePair, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    have e : a * (d - 1) ^ 2 = 0 := by linear_combination h2 - (2 - d) * h1
    have hd1 : (d - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
    have ha : a = 0 := by
      rcases mul_eq_zero.mp e with h | h
      · exact h
      · exact absurd h hd1
    refine ⟨ha, ?_⟩
    rw [ha] at h1; linarith
  · decide
  · intro d hd
    have hm : d - 1 - 1 = d - 2 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      rw [jacDim, ppc_eq]
      apply coeff_eq_zero_of_natDegree_lt
      have := natDegQr (d - 1) 4
      rw [hm] at this
      omega
    · rw [sumNat_eq]
      simp only [jacDim, ppc_eq]
      have hdeg : ((QQ (d - 1)) ^ 4).natDegree < 4 * (d - 2) + 1 := by
        have := natDegQr (d - 1) 4; rw [hm] at this; omega
      have := eval_eq_sum_range' hdeg (1 : ℕ)
      simp only [one_pow, mul_one] at this
      rw [← this, eval_pow]
      simp [QQ, eval_finsetSum]
    · intro k hk
      simp only [jacDim, ppc_eq]
      have := congrArg (fun p => p.coeff k) (reflQr (d - 1) 4)
      simp only [coeff_reflect] at this
      rw [hm, revAt_le hk] at this
      exact this.symm
  · intro K _ f hf ⟨m₀, hm₀⟩
    have hdeg : monoDeg m₀ = 4 := by
      by_contra h; exact hm₀ (hf m₀ h)
    refine ⟨fun m => if m = compMono m₀ then 1 else 0, ?_, ?_⟩
    · intro m hm
      have : m ≠ compMono m₀ := by
        rintro rfl; apply hm; rw [deg_comp, hdeg]
      simp [this]
    · have hs : ∀ (h : Fin 3 → K), sumFin3 h = ∑ i, h i := by
        intro h; rw [Fin.sum_univ_three]; rfl
      have hg : ∀ x : Mono4, (if compMono x = compMono m₀ then (1 : K) else 0) =
          if x = m₀ then 1 else 0 := by
        intro x; simp only [compMono_inj]
      simp only [soclePairing, hs, hg]
      obtain ⟨a₀, b₀, c₀, d₀⟩ := m₀
      simp only [Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
      simpa [Finset.sum_ite_irrel, Finset.sum_ite_eq'] using hm₀
  · intro K _ f₂ g₂ F₃
    exact ⟨fun z w => by simp, fun t z w => by simp⟩

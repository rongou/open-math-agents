import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1
import Mathlib

/-!
# Step `Erdos1030.erdos_1030.R2.H2.R1.H2.R1.H1` — cleared denominators ⟹ real form

If for every integer precision `q ≥ 1` the pure-`ℕ` cleared-denominator inequality
`q·(R(m+1,m+1)·R(k,k)) ≤ q·(R(k+1,k+1)·R(m,m)) + R(m,m)·R(k,k)` holds eventually for `k ≤ m`,
then the real division form
`R(m+1,m+1)/R(m,m) ≤ R(k+1,k+1)/R(k,k) + δ` holds for every `δ > 0`.

Proof (elementary, carried out here): choose `q` with `1/(q+1) < δ`, apply the integer inequality at
`q+1`, cast it to `ℝ`, divide by the positive quantity `R(m,m)·R(k,k)·(q+1)` using
`a/b - c/d = (ad - cb)/(bd)`, and conclude by linear arithmetic. Positivity of the denominators is
Erdős's 1947 lower bound `R(k,k) > 0` for `k ≥ 3`. The only import is the merged reduction module that
declares the step's two hypotheses; no proof text is imported.
-/
namespace OMAStepE1030R2Cleared

open SimpleGraph

/-- Generic denominator clearing for monotone-type ratio bounds. -/
theorem real_almostNonincreasing_of_nat_cleared (a b : ℕ → ℕ) (N : ℕ)
    (hb : ∀ k : ℕ, N ≤ k → (0 : ℝ) < (b k : ℝ))
    (h : ∀ q : ℕ, 1 ≤ q → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
      q * (a m * b k) ≤ q * (a k * b m) + b m * b k) :
    ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k ≤ m →
      (a m : ℝ) / (b m : ℝ) ≤ (a k : ℝ) / (b k : ℝ) + δ := by
  intro δ hδ
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  let Q : ℕ := q + 1
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨K, hK⟩ := h Q hQ1
  refine ⟨max K N, fun k m hk hkm => ?_⟩
  have hkK : K ≤ k := le_trans (le_max_left K N) hk
  have hkN : N ≤ k := le_trans (le_max_right K N) hk
  have hmN : N ≤ m := le_trans hkN hkm
  have hbk : (0 : ℝ) < (b k : ℝ) := hb k hkN
  have hbm : (0 : ℝ) < (b m : ℝ) := hb m hmN
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQδ : 1 / (Q : ℝ) < δ := by simpa [Q] using hq
  have hreal : (Q : ℝ) * ((a m : ℝ) * (b k : ℝ)) ≤
      (Q : ℝ) * ((a k : ℝ) * (b m : ℝ)) + (b m : ℝ) * (b k : ℝ) := by
    exact_mod_cast hK k m hkK hkm
  have hkey : ((a m : ℝ) * (b k : ℝ) - (a k : ℝ) * (b m : ℝ)) * (Q : ℝ) ≤
      (b m : ℝ) * (b k : ℝ) := by nlinarith [hreal]
  have hquot : (a m : ℝ) / (b m : ℝ) - (a k : ℝ) / (b k : ℝ) ≤ 1 / (Q : ℝ) := by
    rw [div_sub_div _ _ (ne_of_gt hbm) (ne_of_gt hbk)]
    rw [div_le_div_iff₀ (mul_pos hbm hbk) hQpos]
    nlinarith [hkey]
  linarith

end OMAStepE1030R2Cleared

theorem OMA.solution : OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1.H1 := by
  intro h
  exact OMAStepE1030R2Cleared.real_almostNonincreasing_of_nat_cleared
    (fun k => SimpleGraph.classicalRamsey (k + 1) (k + 1))
    (fun k => SimpleGraph.classicalRamsey k k) 3
    (fun k hk => by
      have hpos : (0 : ℕ) < SimpleGraph.classicalRamsey k k :=
        lt_trans (by positivity) (OMA.R_Erdos1030_erdos_1030_R2.erdos_1947_lower_bound hk)
      exact_mod_cast hpos)
    h

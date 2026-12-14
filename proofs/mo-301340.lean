import OMAStatements.S_mo_301340
import Mathlib

namespace OMA.Helpers.Conv301340

open OMA.S_mo_301340 Filter
open scoped Topology

theorem path_sum (n : ℕ) : ∀ (k : ℕ) (s : State),
    ∑ w : Fin k → Fin 6, pathWeight n k s w = reactionSum n k s := by
  intro k
  induction k with
  | zero =>
    intro s
    simp [pathWeight, reactionSum]
  | succ k ih =>
    intro s
    by_cases hA : active s = 0
    · simp [pathWeight, reactionSum, hA]
    · simp only [pathWeight, reactionSum, hA, if_false]
      rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 6)).sum_comp]
      rw [Fintype.sum_prod_type]
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.mul_sum, ih]
      split_ifs with hw
      · simp [hw]
      · ring

theorem rs_succ (n t : ℕ) (s : State) : reactionSum n (t + 1) s = if active s = 0 then (success n s : ℚ) else
    (∑ j, if weight s j = 0 then 0 else
      (weight s j : ℚ) * reactionSum n t (react s j)) / (active s : ℚ) := rfl

def psi (s : State) : ℕ := 2 * (s.a + s.b + s.c) + (s.ab + s.bc + s.ca)

theorem psi_react (s : State) (j : Fin 6) (h : weight s j ≠ 0) : psi (react s j) + 3 = psi s := by
  fin_cases j <;> simp only [weight, react, psi] at h ⊢ <;>
    rcases Nat.mul_ne_zero_iff.mp h with ⟨h1, h2⟩ <;> omega

theorem exists_weight (s : State) (h : active s ≠ 0) : ∃ j, weight s j ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (Finset.sum_eq_zero (fun j _ => hc j))

theorem stable (n : ℕ) : ∀ m s, psi s ≤ 3 * m → reactionSum n (m + 1) s = reactionSum n m s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hA : active s = 0 := by
      by_contra hA
      obtain ⟨j, hj⟩ := exists_weight s hA
      have := psi_react s j hj
      omega
    simp [reactionSum, hA]
  | succ m ih =>
    intro s hs
    by_cases hA : active s = 0
    · simp [reactionSum, hA]
    · rw [rs_succ, rs_succ, if_neg hA, if_neg hA]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs with hw
      · rfl
      · rw [ih (react s j) (by have := psi_react s j hw; omega)]

theorem lin_rec (x u : ℕ → ℝ) (l U : ℝ) (h0 : 0 ≤ l) (h1 : l < 1)
    (hrec : ∀ t, x (t + 1) = l * x t + u t) (hu : Tendsto u atTop (𝓝 U)) :
    Tendsto x atTop (𝓝 (U / (1 - l))) := by
  set L := U / (1 - l) with hL
  have h1l : 0 < 1 - l := by linarith
  have hLeq : L = l * L + U := by
    rw [hL]; field_simp; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * (1 - l) / 2 := by positivity
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hu) _ hδ
  have key : ∀ k, |x (T + k) - L| ≤ l ^ k * |x T - L| + ε / 2 := by
    intro k
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hd := hT (T + k) (by omega)
      rw [Real.dist_eq] at hd
      have e1 : x (T + (k + 1)) - L = l * (x (T + k) - L) + (u (T + k) - U) := by
        rw [show T + (k + 1) = T + k + 1 by ring, hrec]; linarith
      rw [e1]
      calc |l * (x (T + k) - L) + (u (T + k) - U)|
          ≤ |l * (x (T + k) - L)| + |u (T + k) - U| := abs_add_le _ _
        _ = l * |x (T + k) - L| + |u (T + k) - U| := by rw [abs_mul, abs_of_nonneg h0]
        _ ≤ l * (l ^ k * |x T - L| + ε / 2) + ε * (1 - l) / 2 := by
            gcongr
        _ = l ^ (k + 1) * |x T - L| + ε / 2 := by ring
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hpm : Tendsto (fun k => l ^ k * |x T - L|) atTop (𝓝 0) := by
    simpa using hpow.mul_const |x T - L|
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpm) (ε / 2) (by positivity)
  refine ⟨T + K, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = T + k := ⟨t - T, by omega⟩
  have hk := hK k (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  rw [Real.dist_eq]
  have := key k
  linarith

theorem active_le_pairs (s : State) : active s ≤ pairs s := by
  unfold active pairs
  rw [Fin.sum_univ_six, Nat.choose_two_right]
  simp only [weight]
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  set N := s.a + s.b + s.c + s.ab + s.bc + s.ca + s.abc with hN
  have hNN : N * (N - 1) = N * N - N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · rw [Nat.mul_sub_one]
  rw [hNN]
  have := Nat.le_mul_self s.a
  have := Nat.le_mul_self s.b
  have := Nat.le_mul_self s.c
  have := Nat.le_mul_self s.ab
  have := Nat.le_mul_self s.bc
  have := Nat.le_mul_self s.ca
  have := Nat.le_mul_self s.abc
  have hsq : N * N = s.a * s.a + s.b * s.b + s.c * s.c + s.ab * s.ab + s.bc * s.bc + s.ca * s.ca
      + s.abc * s.abc + 2 * (s.a * s.b + s.b * s.c + s.c * s.a + s.ab * s.c + s.bc * s.a + s.ca * s.b)
      + 2 * (s.a * s.ab + s.a * s.ca + s.a * s.abc + s.b * s.ab + s.b * s.bc + s.b * s.abc
        + s.c * s.bc + s.c * s.ca + s.c * s.abc + s.ab * s.bc + s.ab * s.ca + s.ab * s.abc
        + s.bc * s.ca + s.bc * s.abc + s.ca * s.abc) := by
    rw [hN]; ring
  omega

theorem ad_succ (n t : ℕ) (s : State) : afterDraws n (t + 1) s = oneDraw (afterDraws n t) s := rfl

theorem ad_absorb (n : ℕ) (s : State) (hA : active s = 0) : ∀ t, afterDraws n t s = success n s := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [ad_succ, oneDraw, if_pos hA, ih]

theorem conv (n : ℕ) : ∀ m s, psi s ≤ 3 * m →
    Tendsto (fun t => afterDraws n t s) atTop (𝓝 (reactionSum n m s : ℝ)) := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hA : active s = 0 := by
      by_contra hA
      obtain ⟨j, hj⟩ := exists_weight s hA
      have := psi_react s j hj
      omega
    simp only [ad_absorb n s hA]
    simp [reactionSum]
  | succ m ih =>
    intro s hs
    by_cases hA : active s = 0
    · simp only [ad_absorb n s hA]
      rw [rs_succ, if_pos hA]
      simp
    · have hAP := active_le_pairs s
      have hApos : 0 < active s := Nat.pos_of_ne_zero hA
      have hP : (0 : ℝ) < pairs s := by exact_mod_cast lt_of_lt_of_le hApos hAP
      set P : ℝ := ((pairs s : ℕ) : ℝ) with hPdef
      set A : ℝ := ((active s : ℕ) : ℝ) with hAdef
      have hq : (((pairs s - active s : ℕ)) : ℝ) = P - A := by
        rw [Nat.cast_sub hAP]
      set u : ℕ → ℝ := fun t => (∑ j, (weight s j : ℝ) * afterDraws n t (react s j)) / P
      set Ssum : ℝ := ∑ j, if weight s j = 0 then (0 : ℝ) else
        (weight s j : ℝ) * (reactionSum n m (react s j) : ℝ)
      have hu : Tendsto u atTop (𝓝 (Ssum / P)) := by
        apply Tendsto.div_const
        apply tendsto_finsetSum
        intro j _
        by_cases hw : weight s j = 0
        · simp [hw]
        · rw [if_neg hw]
          exact (ih (react s j) (by have := psi_react s j hw; omega)).const_mul _
      have hrec : ∀ t, afterDraws n (t + 1) s = ((P - A) / P) * afterDraws n t s + u t := by
        intro t
        rw [ad_succ, oneDraw, if_neg hA, hq, ← hPdef]
        simp only [u]
        field_simp
      have hl0 : 0 ≤ (P - A) / P := by
        apply div_nonneg _ hP.le
        have : A ≤ P := by simp only [A, P]; exact_mod_cast hAP
        linarith
      have hA0 : (0 : ℝ) < A := by simp only [A]; exact_mod_cast hApos
      have hl1 : (P - A) / P < 1 := by
        rw [div_lt_one hP]; linarith
      have := lin_rec (fun t => afterDraws n t s) u _ _ hl0 hl1 hrec hu
      convert this using 2
      rw [rs_succ, if_neg hA]
      have e : Ssum / P / (1 - (P - A) / P) = Ssum / A := by
        have hA' : A ≠ 0 := hA0.ne'
        have hP' : P ≠ 0 := hP.ne'
        rw [one_sub_div hP', sub_sub_cancel, div_div_div_cancel_right₀ hP']
      rw [e]
      simp only [Ssum, A]
      push_cast
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> simp

theorem psi_initial (n : ℕ) : psi (initial n) = 3 * (2 * n) := by
  simp [psi, initial]; ring

end OMA.Helpers.Conv301340

open OMA.Helpers.Conv301340 in
theorem OMA.solution : type_of% @OMA.S_mo_301340.main := by
  intro n
  have h2 : OMA.S_mo_301340.conversionProbability n =
      OMA.S_mo_301340.reactionSum n (2 * n) (OMA.S_mo_301340.initial n) := by
    unfold OMA.S_mo_301340.conversionProbability
    exact path_sum n _ _
  refine ⟨?_, h2⟩
  rw [h2]
  exact conv n (2 * n) _ (le_of_eq (psi_initial n))

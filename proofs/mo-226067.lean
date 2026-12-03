import OMAStatements.S_mo_226067

/-!
The character vanishes on even residues, `χ 1 = 1` and `χ 3 = χ (-1) = -1`, so
`χ (2 m + 1) = (-1) ^ m` and the partial sum up to `N` is the Leibniz partial sum
`∑ i < N / 2, (-1) ^ i / (2 i + 1)`, which tends to `π / 4`. Limits are unique and
`π / 4 ≠ π / (2 √2)`.
-/

namespace MO226067

open OMA.S_mo_226067 Filter Topology

theorem chi_even (χ : DirichletCharacter ℂ 4) (m : ℕ) : χ ((2 * m : ℕ) : ZMod 4) = 0 := by
  refine MulChar.map_nonunit χ ?_
  rw [ZMod.isUnit_iff_coprime]
  intro h
  have h2 : 2 ∣ Nat.gcd (2 * m) 4 := Nat.dvd_gcd ⟨m, rfl⟩ ⟨2, rfl⟩
  rw [h] at h2
  exact absurd h2 (by decide)

theorem chi_odd (χ : DirichletCharacter ℂ 4) (hχ : χ (-1) = -1) (m : ℕ) :
    χ ((2 * m + 1 : ℕ) : ZMod 4) = (-1) ^ m := by
  have h4 : (4 : ZMod 4) = 0 := by decide
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have e : ((2 * (2 * j) + 1 : ℕ) : ZMod 4) = 1 := by
      push_cast
      linear_combination (j : ZMod 4) * h4
    rw [e, map_one, pow_mul, neg_one_sq, one_pow]
  · have e : ((2 * (2 * j + 1) + 1 : ℕ) : ZMod 4) = -1 := by
      push_cast
      linear_combination ((j : ZMod 4) + 1) * h4
    rw [e, hχ, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

theorem partial_even (χ : DirichletCharacter ℂ 4) (hχ : χ (-1) = -1) (m : ℕ) :
    partialL χ (2 * m)
      = ((∑ i ∈ Finset.range m, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) : ℝ) : ℂ) := by
  induction m with
  | zero => simp [partialL]
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    unfold partialL at ih ⊢
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, chi_even, chi_odd χ hχ,
      Finset.sum_range_succ, zero_div, add_zero]
    push_cast
    ring

theorem partial_eq (χ : DirichletCharacter ℂ 4) (hχ : χ (-1) = -1) (N : ℕ) :
    partialL χ N
      = ((∑ i ∈ Finset.range (N / 2), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) : ℝ) : ℂ) := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [partial_even χ hχ m, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, ← partial_even χ hχ m]
    unfold partialL
    rw [Finset.sum_range_succ, chi_even, zero_div, add_zero]

end MO226067

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_226067.main := by
  intro χ hχ
  have hhalf : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  have hlim : Tendsto (OMA.S_mo_226067.partialL χ) atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto (Real.pi / 4)).comp
      (Real.tendsto_sum_pi_div_four.comp hhalf)
    refine h1.congr fun N => ?_
    exact (MO226067.partial_eq χ hχ N).symm
  refine ⟨hlim, fun h2 => ?_⟩
  have heq := tendsto_nhds_unique hlim h2
  have hreal : Real.pi / 4 = Real.pi / (2 * Real.sqrt 2) := by exact_mod_cast heq
  have hs : Real.sqrt 2 = 2 := by
    have hpi := Real.pi_pos
    have hs0 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_div_iff (by norm_num) (by positivity)] at hreal
    nlinarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [hs] at hsq
  norm_num at hsq

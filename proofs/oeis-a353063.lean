import OMAStatements.S_oeis_a353063
import Mathlib

-- Problem: oeis-a353063
-- Upstream: https://oeis.org/A353063
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux353063
open OMA.S_oeis_a353063

theorem orbit_succ (m n : ℕ) : orbit (m + 1) n = step (orbit m n) := by
  simp [orbit, Function.iterate_succ_apply']

theorem orbit_succ' (m n : ℕ) : orbit (m + 1) n = orbit m (step n) := by
  simp [orbit, Function.iterate_succ_apply]

theorem key (m : ℕ) : ∀ k : ℕ, ∃ c : ℕ, c % 2 = 1 ∧
    (∀ t, orbit m (k + 2 ^ m * t) = orbit m k + c * t) ∧
    (∀ q, k < 2 ^ m * q → orbit m k < c * q) := by
  induction m with
  | zero =>
    intro k
    exact ⟨1, rfl, fun t => by simp [orbit], fun q h => by simpa [orbit] using h⟩
  | succ m ih =>
    intro k
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨c, hc, h1, h2⟩ := ih (k / 2)
      have e2 : step k = k / 2 := by unfold step; rw [if_pos hk]
      refine ⟨c, hc, fun t => ?_, fun q hq => ?_⟩
      · have e1 : step (k + 2 ^ (m + 1) * t) = k / 2 + 2 ^ m * t := by
          have hX : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
          rw [hX]
          generalize 2 ^ m * t = X
          unfold step
          split_ifs <;> omega
        rw [orbit_succ', orbit_succ', e1, e2, h1]
      · rw [orbit_succ', e2]
        apply h2
        have hX : 2 ^ (m + 1) * q = 2 * (2 ^ m * q) := by ring
        rw [hX] at hq
        generalize 2 ^ m * q = X at hq ⊢
        omega
    · obtain ⟨c, hc, h1, h2⟩ := ih ((3 * k + 1) / 2)
      have e2 : step k = (3 * k + 1) / 2 := by
        unfold step; rw [if_neg (by omega)]
      refine ⟨3 * c, by omega, fun t => ?_, fun q hq => ?_⟩
      · have e1 : step (k + 2 ^ (m + 1) * t) = (3 * k + 1) / 2 + 2 ^ m * (3 * t) := by
          have hX : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by ring
          have hY : 2 ^ m * (3 * t) = 3 * (2 ^ m * t) := by ring
          rw [hX, hY]
          generalize 2 ^ m * t = X
          unfold step
          split_ifs <;> omega
        rw [orbit_succ', orbit_succ', e1, e2, h1]
        ring
      · rw [orbit_succ', e2]
        have h3 : (3 * k + 1) / 2 < 2 ^ m * (3 * q) := by
          have hX : 2 ^ (m + 1) * q = 2 * (2 ^ m * q) := by ring
          have hY : 2 ^ m * (3 * q) = 3 * (2 ^ m * q) := by ring
          rw [hX] at hq
          rw [hY]
          generalize 2 ^ m * q = X at hq ⊢
          omega
        calc orbit m ((3 * k + 1) / 2) < c * (3 * q) := h2 _ h3
          _ = 3 * c * q := by ring

theorem cd_eq (m n : ℕ) : centeredDifference m n =
    if orbit m n % 2 = 0 then -(2 * (orbit m n : ℤ) + 1) else 2 * (orbit m n : ℤ) + 1 := by
  unfold centeredDifference
  rw [orbit_succ]
  generalize orbit m n = y
  unfold step
  split_ifs <;> omega

theorem tri (m k t : ℕ) : centeredDifference m (k + 2 ^ m * (t + 2)) +
    2 * centeredDifference m (k + 2 ^ m * (t + 1)) + centeredDifference m (k + 2 ^ m * t) = 0 := by
  obtain ⟨c, hc, h1, -⟩ := key m k
  rw [cd_eq, cd_eq, cd_eq, h1, h1, h1]
  have a : c * (t + 2) = c * t + 2 * c := by ring
  have b : c * (t + 1) = c * t + c := by ring
  rw [a, b]
  generalize c * t = X
  generalize orbit m k = y
  split_ifs <;> omega

theorem val (m : ℕ) (first second : ℕ → ℤ) (h : IsRow m first second) (k : ℕ)
    (hk : 0 < k) (hk2 : k < 2 ^ m) : pairedValue first second k = (orbit m k : ℚ) := by
  obtain ⟨c, hc, h1, h2⟩ := key m k
  have hy : orbit m k < c := by simpa using h2 1 (by simpa using hk2)
  dsimp only [IsRow] at h
  obtain ⟨a1, a2, -⟩ := h k hk hk2.le
  have e0 := cd_eq m k
  have e1 := cd_eq m (k + 2 ^ m)
  have h11 := h1 1
  rw [mul_one, mul_one] at h11
  rw [h11] at e1
  rw [e0] at a1 a2
  rw [e1] at a2
  have key2 : 2 * |second k| - (|first k| + 1) = 2 * (orbit m k : ℤ) := by
    split_ifs at a1 a2 <;> rcases abs_cases (second k) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rcases abs_cases (first k) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h3, h4] <;> omega
  have key3 : 2 * |(second k : ℚ)| - (|(first k : ℚ)| + 1) = 2 * (orbit m k : ℚ) := by
    exact_mod_cast key2
  unfold pairedValue
  linarith

theorem step_pos (n : ℕ) (h : 0 < n) : 0 < step n := by
  unfold step
  split_ifs <;> omega

theorem orbit_pos (k : ℕ) (hk : 0 < k) (m : ℕ) : 0 < orbit m k := by
  induction m with
  | zero => simpa [orbit] using hk
  | succ m ih => rw [orbit_succ]; exact step_pos _ ih

end OMA.Aux353063

open OMA.S_oeis_a353063 OMA.Aux353063 in
theorem OMA.solution : type_of% @OMA.S_oeis_a353063.main := by
  refine ⟨fun m => ?_, fun m first second h k hk hk2 => val m first second h k hk hk2, ?_⟩
  · refine ⟨fun k => centeredDifference m (k + 2 ^ m) + 2 * centeredDifference m k,
      fun k => (-(centeredDifference m (k + 2 ^ m) + centeredDifference m k)) / 2, ?_⟩
    dsimp only [IsRow]
    intro k hk hkL
    refine ⟨?_, rfl, fun t => tri m k t⟩
    unfold centeredDifference
    omega
  · intro H k hk
    obtain ⟨m, f, s, hr, hlt, hle⟩ := H k hk
    rw [val m f s hr k hk hlt] at hle
    have h2 : orbit m k ≤ 2 := by exact_mod_cast hle
    have h0 := orbit_pos k hk m
    have h3 : orbit m k = 1 ∨ orbit m k = 2 := by omega
    rcases h3 with h3 | h3
    · exact ⟨m, h3⟩
    · exact ⟨m + 1, by rw [orbit_succ, h3]; rfl⟩

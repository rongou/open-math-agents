-- Upstream: statements/mo-486151.lean (declaration OMA.S_mo_486151.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_486151
import Mathlib

namespace OMA.S_mo_486151

theorem ipow (a : Int) (n : Nat) : intPow a n = a ^ n := by
  induction n with
  | zero => simp [intPow]
  | succ n ih => simp [intPow, ih, pow_succ]

theorem pg3 (d : Nat) (hd : 4 ≤ d) : 3 ≤ planeGenus d := by
  unfold planeGenus
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : 3 ≤ d - 1 := by omega
  have h2 : 2 ≤ d - 2 := by omega
  nlinarith

theorem q1 : ∀ d gH g k R : Nat, 1 ≤ d → 1 ≤ k → gH ≤ planeGenus d →
    2 * gH + 2 * k = 2 * k * g + R + 2 → g ≤ planeGenus d := by
  intro d gH g k R _ hk hg he
  by_contra h
  push Not at h
  have := Nat.mul_le_mul_left k h
  nlinarith

theorem q2 : ∀ d gH g k R : Nat, 4 ≤ d → 1 ≤ k → gH ≤ planeGenus d →
    2 * gH + 2 * k = 2 * k * g + R + 2 → g = planeGenus d →
    k = 1 ∧ R = 0 ∧ gH = planeGenus d := by
  intro d gH g k R hd hk hg he hgp
  subst hgp
  have hP := pg3 d hd
  have hk1 : k = 1 := by nlinarith
  subst hk1
  omega

theorem q3 (m : Nat) (hm : 2 ≤ m) :
    2 * ((m - 1) * (m - 1)) + 2 * m = 2 * m * 0 + 2 * m * (m - 1) + 2 ∧
      1 ≤ (m - 1) * (m - 1) ∧ (m - 1) * (m - 1) < planeGenus (2 * m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have e1 : n + 2 - 1 = n + 1 := by omega
  have e2 : planeGenus (2 * (n + 2)) = (2 * n + 3) * (n + 1) := by
    unfold planeGenus
    have : (2 * (n + 2) - 1) * (2 * (n + 2) - 2) = 2 * ((2 * n + 3) * (n + 1)) := by
      rw [show 2 * (n + 2) - 1 = 2 * n + 3 by omega, show 2 * (n + 2) - 2 = 2 * (n + 1) by omega]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e1, e2]
  refine ⟨by ring, by nlinarith, by nlinarith⟩

theorem q4 (m : Nat) (hm : 2 ≤ m) (a b c e : Int)
    (H : ∀ x y z w : Int, a * dFx m x y + b * dFy m x y + c * dFz m z + e * dFw m w = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have hmn : m ≠ 0 := by omega
  have h2 : 2 * m - 1 ≠ 0 := by omega
  have h1 := H 1 0 0 0
  have h2' := H 0 1 0 0
  have h3 := H 0 0 1 0
  have h4 := H 0 0 0 1
  simp [dFx, dFy, dFz, dFw, ipow, zero_pow h2, hmn] at h1 h2' h3 h4
  exact ⟨h1, h2', h3, h4⟩

end OMA.S_mo_486151

open OMA.S_mo_486151 in
theorem OMA.solution : type_of% @OMA.S_mo_486151.main :=
  ⟨⟨q1, q2, fun d gH g k R hd hk hg he hlt =>
      lt_of_le_of_ne (q1 d gH g k R (by omega) hk hg he) (fun h => by
        obtain ⟨h1, -, h3⟩ := q2 d gH g k R hd hk hg he h
        omega)⟩,
    fun _ _ _ _ _ _ => rfl,
    ⟨q4, fun _ _ _ _ _ h => h, q3, ⟨rfl, rfl⟩⟩⟩

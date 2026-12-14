import OMAReductions.R_oeis_a007063_R1_H1_R1

-- Reduction oeis-a007063.R1.H1.R1.H1.R1 of step oeis-a007063.R1.H1.R1.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a007063_R1_H1_R1_H1_R1

/-- Even residual trajectories after the first crossing of the diagonal. -/
def H1 : Prop :=
  ∀ n M : ℕ, (∃ k : ℕ, M = 2 ^ (k + 2)) → n + 2 ≤ M → 4 * M < 6 * n + 2 →
    ∀ f : ℕ → ℕ, f 0 = 6 * n + 2 - 4 * M →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = n + t then 0
        else if f t < n + t then 2 * (n + t - f t) else 2 * (f t - (n + t)) - 1) →
      ∃ t, f t = n + t

/-- Odd residual trajectories after the first crossing of the diagonal. -/
def H2 : Prop :=
  ∀ n M : ℕ, (∃ k : ℕ, M = 2 ^ (k + 2)) → M + 2 ≤ 2 * n → 6 * n + 2 < 4 * M →
    ∀ f : ℕ → ℕ, f 0 = 4 * M - (6 * n + 3) →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = n + t then 0
        else if f t < n + t then 2 * (n + t - f t) else 2 * (f t - (n + t)) - 1) →
      ∃ t, f t = n + t

private lemma pow_bound (t : ℕ) : 2 * t + 3 ≤ 2 ^ (t + 2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have hp : 0 < 2 ^ (t + 2) := Nat.two_pow_pos _
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, Nat.pow_succ]
    omega

private lemma crossing_formula {i r : ℕ} (hi : 1 ≤ i) {f : ℕ → ℕ}
    (hf : f 0 = 2 * i - 1)
    (step : ∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1)
    (hright : ∀ t < r, 2 ^ (t + 2) < i + t + 3) :
    f r + 2 ^ (r + 2) = 2 * (i + r) + 3 := by
  induction r with
  | zero => norm_num at *; omega
  | succ r ih =>
    have hm := hright r (Nat.lt_add_one r)
    have ih' := ih (fun t ht => hright t (by omega))
    have hgt : i + r < f r := by omega
    have hs := step r
    rw [if_neg (by simp only [ne_eq, not_or]; omega)] at hs
    rw [if_neg (by omega : ¬f r < i + r)] at hs
    have hp : 2 ^ (r + 1 + 2) = 2 ^ (r + 2) * 2 := by
      rw [show r + 1 + 2 = (r + 2) + 1 by omega, Nat.pow_succ]
    omega

private lemma evenResidual {x y z M R N : ℕ}
    (hx : x < R) (hform : x + M = 2 * R + 3)
    (hy : y = 2 * (R - x)) (hz : z = 2 * (R + 1 - y))
    (hN : N = R + 2) : z = 6 * N + 2 - 4 * M := by
  omega

private lemma oddResidual {x y z M R N : ℕ}
    (hx : x < R) (hform : x + M = 2 * R + 3)
    (hy : y = 2 * (R - x)) (hgt : R + 1 < y)
    (hz : z = 2 * (y - (R + 1)) - 1)
    (hN : N = R + 2) : z = 4 * M - (6 * N + 3) := by
  omega

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R1.H1 := by
  intro h1 h2 i hi f hf step
  by_cases hi1 : i = 1
  · refine ⟨0, ?_⟩
    simp only [hi1, Nat.add_zero] at *
    omega
  have hi2 : 2 ≤ i := by omega
  let P : ℕ → Prop := fun t => i + t + 3 ≤ 2 ^ (t + 2)
  have hex : ∃ t, P t := by
    refine ⟨i, ?_⟩
    dsimp [P]
    have := pow_bound i
    omega
  let r := Nat.find hex
  have hrspec : P r := Nat.find_spec hex
  have hright (t : ℕ) (ht : t < r) : 2 ^ (t + 2) < i + t + 3 := by
    have hn := Nat.find_min hex ht
    dsimp [P] at hn
    omega
  have hr0 : 0 < r := by
    by_contra! hz
    have hr : r = 0 := by omega
    rw [hr] at hrspec
    dsimp [P] at hrspec
    norm_num at hrspec
    omega
  have hformula : f r + 2 ^ (r + 2) = 2 * (i + r) + 3 :=
    crossing_formula hi hf step hright
  let M := 2 ^ (r + 2)
  let R := i + r
  let N := R + 2
  have hM : M = 2 ^ (r + 2) := rfl
  have hR : R = i + r := rfl
  have hN : N = R + 2 := rfl
  have hformula' : f r + M = 2 * R + 3 := by
    simpa [M, R] using hformula
  have hMlower0 : R + 3 ≤ M := by
    dsimp [M, R]
    exact hrspec
  by_cases hhit : f r = i + r
  · exact ⟨r, hhit⟩
  have hfrlt : f r < R := by
    dsimp [R]
    omega
  have hMlower : N + 2 ≤ M := by
    dsimp [N]
    omega
  have hprev := hright (r - 1) (by omega)
  have he1 : r - 1 + 2 = r + 1 := by omega
  have he2 : i + (r - 1) + 3 = i + r + 2 := by omega
  rw [he1, he2] at hprev
  have hMsucc : M = 2 ^ (r + 1) * 2 := by
    dsimp [M]
    rw [show r + 2 = (r + 1) + 1 by omega, Nat.pow_succ]
  have hMupper : M + 2 ≤ 2 * N := by
    obtain ⟨q, hq⟩ : ∃ q, M = q * 2 := ⟨2 ^ (r + 1), hMsucc⟩
    dsimp [N, R]
    omega
  have hfpos : 0 < f r := by
    obtain ⟨q, hq⟩ : ∃ q, M = q * 2 := ⟨2 ^ (r + 1), hMsucc⟩
    omega
  have hs0 := step r
  rw [if_neg (by simp only [ne_eq, not_or]; omega), if_pos (by simpa [R] using hfrlt)] at hs0
  have hypos : 0 < f (r + 1) := by omega
  by_cases hhit1 : f (r + 1) = i + (r + 1)
  · exact ⟨r + 1, hhit1⟩
  by_cases hhit2 : f (r + 2) = i + (r + 2)
  · exact ⟨r + 2, hhit2⟩
  have hs1 := step (r + 1)
  rw [if_neg (by simp only [ne_eq, not_or]; omega)] at hs1
  let g : ℕ → ℕ := fun u => f (r + 2 + u)
  have hgstep : ∀ u, g (u + 1) =
      if g u = 0 ∨ g u = N + u then 0
      else if g u < N + u then 2 * (N + u - g u) else 2 * (g u - (N + u)) - 1 := by
    intro u
    simpa [g, N, R, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step (r + 2 + u)
  by_cases hleft : f (r + 1) < i + (r + 1)
  · rw [if_pos hleft] at hs1
    have hs0' : f (r + 1) = 2 * (R - f r) := by simpa [hR] using hs0
    have hs1' : f (r + 2) = 2 * (R + 1 - f (r + 1)) := by
      simpa [hR, Nat.add_assoc, show r + 1 + 1 = r + 2 by omega] using hs1
    have hz : f (r + 2) = 6 * N + 2 - 4 * M :=
      evenResidual hfrlt hformula' hs0' hs1' hN
    have hcoef : 4 * M < 6 * N + 2 := by omega
    obtain ⟨u, hu⟩ := h1 N M ⟨r, rfl⟩ hMlower hcoef g (by simpa [g] using hz) hgstep
    refine ⟨r + 2 + u, ?_⟩
    simpa only [g, N, R, Nat.add_assoc] using hu
  · have hgt : i + (r + 1) < f (r + 1) := by omega
    rw [if_neg (by omega : ¬f (r + 1) < i + (r + 1))] at hs1
    have hs0' : f (r + 1) = 2 * (R - f r) := by simpa [hR] using hs0
    have hgt' : R + 1 < f (r + 1) := by simpa [hR, Nat.add_assoc] using hgt
    have hs1' : f (r + 2) = 2 * (f (r + 1) - (R + 1)) - 1 := by
      simpa [hR, Nat.add_assoc, show r + 1 + 1 = r + 2 by omega] using hs1
    have hz : f (r + 2) = 4 * M - (6 * N + 3) :=
      oddResidual hfrlt hformula' hs0' hgt' hs1' hN
    have hcoef : 6 * N + 2 < 4 * M := by omega
    obtain ⟨u, hu⟩ := h2 N M ⟨r, rfl⟩ hMupper hcoef g (by simpa [g] using hz) hgstep
    refine ⟨r + 2 + u, ?_⟩
    simpa only [g, N, R, Nat.add_assoc] using hu

end OMA.R_oeis_a007063_R1_H1_R1_H1_R1

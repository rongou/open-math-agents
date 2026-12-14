import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3

/-!
# A Selmer bound with a one-unit margin

The first step is the p-parity comparison over the rationals (Dokchitser and
Dokchitser, Ann. of Math. 172 (2010), 567–596). The second step is quantitative:
find one prime where the Selmer corank cannot exceed the complex order by two
or more. The parity comparison removes the remaining one-unit margin.
-/

-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R2

/-- The rational p-parity theorem, in terms of the persistent p-torsion of Sha.
Once Sha[p] is finite, the classes in Sha[p] admitting lifts to all depths form
exactly the p-torsion of the divisible p-primary part. Its dimension adds to the
Mordell–Weil rank to give the p-primary Selmer corank. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ j : ℕ, 1 ≤ j → (UpperHalfPlane.qExpansion 1 f).coeff j = (E.LFunction j : ℂ)) →
    ∀ n : ℕ,
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      ∀ p : ℕ, p.Prime →
        let V := {x : E.tateShafarevich // p • x = 0 ∧
          ∀ j : ℕ, ∃ y : E.tateShafarevich, p ^ j • y = x}
        Finite V → (Module.finrank ℤ E.Point + Nat.log p (Nat.card V)) % 2 = n % 2

/-- It is enough to bound the Selmer corank by analytic order plus one at a
single prime, which can depend on the curve. No finiteness of Sha is assumed. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ j : ℕ, 1 ≤ j → (UpperHalfPlane.qExpansion 1 f).coeff j = (E.LFunction j : ℂ)) →
    ∀ n : ℕ, 2 ≤ n →
      (∀ j : ℕ, j < n → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv n (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      ∃ p : ℕ, p.Prime ∧
        let V := {x : E.tateShafarevich // p • x = 0 ∧
          ∀ j : ℕ, ∃ y : E.tateShafarevich, p ^ j • y = x}
        Finite V ∧ Module.finrank ℤ E.Point + Nat.log p (Nat.card V) ≤ n + 1

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3.H3 := by
  intro parity bound E hE N hN f hc n hn hlo hne
  obtain ⟨p, hp, hfin, hle⟩ := bound E N f hc n hn hlo hne
  have heven := parity E N f hc n hlo hne p hp hfin
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H3_R2

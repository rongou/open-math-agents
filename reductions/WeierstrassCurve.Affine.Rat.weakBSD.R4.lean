import FormalConjectures.Millennium.BSD
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R4 of The Birch and Swinnerton-Dyer (BSD) Conjecture — weakBSD
-- Split: the algebraic rank is a genuine finite rank (Mordell-Weil), the L-series has a
-- meromorphic continuation, and the order at s = 1 equals the rank of a finitely generated E(ℚ).
-- H1: Mordell-Weil over ℚ. PUBLISHED THEOREM, formalised on this repository's main.
-- H2: Hasse-Weil continuation over ℚ. PUBLISHED THEOREM (modularity: Wiles, Taylor-Wiles, BCDT).
-- H3: for a curve whose E(ℚ) is finitely generated, order at 1 = rank. OPEN for rank ≥ 2.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point →
    ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L →
      meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

theorem main : H1 → H2 → H3 → type_of% @WeierstrassCurve.Affine.Rat.weakBSD := by
  intro h1 h2 h3 E hE
  obtain ⟨L, hL⟩ := h2 E
  exact ⟨L, hL, h3 E (h1 E) L hL⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R4

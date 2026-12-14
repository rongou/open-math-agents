import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1
import Mathlib

/-! Continues @ruxiao's reduction #146562. Write Kₙ = G[2ⁿ]. The map
2ⁿ : Kₙ₊₁ → G has kernel Kₙ. Its images decrease, so when K₁ is
finite their sizes stabilize. The arithmetic comparison below uses only
finite-level torsion, with no limiting real constant in its statement.
The image filtration is the one in @olenzma's torsion_growth, reused in
the ancestor reduction. Here the analytic limit pins down its eventual
order and that order is a power of two. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R1
open Filter UpperHalfPlane ModularForm
open scoped Topology

/-- A positive normalized limit gives a power of two as its base and stabilizes
the successive finite torsion indices at precisely that base. -/
def H1 : Prop := ∀ (G : Type) [AddCommGroup G] (l : ℕ) (c : ℝ), 0 < l → 0 < c →
    let K (n : ℕ) := (nsmulAddMonoidHom (α := G) (2^n)).ker
    let I (n : ℕ) := ((nsmulAddMonoidHom (α := G) (2^n)).comp (K (n+1)).subtype).range
    Tendsto (fun n : ℕ => (Nat.card (K n) : ℝ) / (l : ℝ)^n) atTop (𝓝 c) →
    ∃ r N : ℕ, l = 2^r ∧ (∀ n, Finite (K n)) ∧
      ∀ n ≥ N, Nat.card (I n) = l

/-- The remaining arithmetic bound at arbitrarily deep finite torsion levels. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let D := Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := E.Point) 2).ker
    let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    let K (n : ℕ) := (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).ker
    let I (n : ℕ) := ((nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).comp (K (n+1)).subtype).range
    Finite (K 1) →
    ∃ᶠ n : ℕ in atTop, 2 ^ analyticOrderNatAt L 1 * T ≤ D * Nat.card (I n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1.H2 := by
  intro h1 h2 E hE level hN f hf
  dsimp only
  intro l c hl hc hlim
  obtain ⟨_,N,_,fin,idx⟩ := h1 E.tateShafarevich l c hl hc hlim
  obtain ⟨n,hn,ineq⟩ := frequently_atTop.1 (h2 E level f hf (fin 1)) N
  rw [idx n hn] at ineq
  exact ineq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R1

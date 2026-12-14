import OMAReductions.R_oeis_a197988_R1
import Mathlib
/-! Transfer counts of fixed markings along explicit equivalences. -/
-- Source: reductions/oeis-a197988.R1.lean
namespace OMA.R_oeis_a197988_R1_H2_R1
open OMA.S_oeis_a197988 PowerSeries MulAction
open scoped Pointwise
private noncomputable def corner (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 3)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 3) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}

private def fixConj {G α : Type*} [Group G] [MulAction G α] (g k : G) :
    fixedBy α (k*g*k⁻¹) ≃ fixedBy α g where
  toFun x := ⟨k⁻¹ • x.1, by
    have h := x.2
    rw [mem_fixedBy] at h ⊢
    calc g • k⁻¹ • x.1 = k⁻¹ • (k*g*k⁻¹) • x.1 := by simp only [mul_smul, inv_smul_smul]
      _ = k⁻¹ • x.1 := by rw [h]⟩
  invFun x := ⟨k • x.1, by
    have h := x.2
    rw [mem_fixedBy] at h ⊢
    simp only [mul_smul, inv_smul_smul, h]⟩
  left_inv x := Subtype.ext (smul_inv_smul k x.1)
  right_inv x := Subtype.ext (inv_smul_smul k x.1)

private noncomputable def count (n : ℕ) (g : Equiv.Perm (Fin 3)) : ℕ :=
  Nat.card (Σ c : Classes (boundary n), fixedBy ((Equiv.Perm (Fin 3)) ⧸ corner n c) g)

private theorem same (n : ℕ) (g k : Equiv.Perm (Fin 3)) :
    count n (k * g * k⁻¹) = count n g :=
  Nat.card_congr (Equiv.sigmaCongrRight fun c : Classes (boundary n) =>
    fixConj (α := (Equiv.Perm (Fin 3)) ⧸ corner n c) g k)

def H1 : Prop :=
  ∀ g : Equiv.Perm (Fin 3), g ≠ 1 → g*g = 1 →
    ∃ k : Equiv.Perm (Fin 3), g = k * Equiv.swap 0 1 * k⁻¹

def H2 : Prop :=
  (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (count n (Equiv.swap 0 1) : ℚ)) *
    ((1-X)^2*(1+X)^2*(1+X+X^2)) = X*(2*X^5+3*X^4+4*X^3+4*X^2+4*X+1)

theorem main : H1 → H2 → OMA.R_oeis_a197988_R1.H2 := by
  intro conjugate series
  refine ⟨fun n => count n (Equiv.swap 0 1), ?_, series⟩
  intro n _ g hg hgg
  obtain ⟨k, rfl⟩ := conjugate g hg hgg
  exact same n (Equiv.swap 0 1) k

end OMA.R_oeis_a197988_R1_H2_R1

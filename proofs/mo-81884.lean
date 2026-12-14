import OMAStatements.S_mo_81884
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open WeierstrassCurve

namespace TwistExample

def E₁ : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
def E₂ : WeierstrassCurve ℚ := ⟨0, 0, 0, -25, 0⟩

lemma disc₁ : E₁.Δ = 64 := by
  norm_num [E₁, Δ, b₂, b₄, b₆, b₈]

lemma disc₂ : E₂.Δ = 64 * 5 ^ 6 := by
  norm_num [E₂, Δ, b₂, b₄, b₆, b₈]

lemma twist (L : Type) [Field L] [CharZero L] [Algebra ℚ L] (x : L) (hx : x ^ 2 = 5) :
    ∃ C : VariableChange L, C • E₁.baseChange L = E₂.baseChange L := by
  have hn : x ≠ 0 := by
    intro h
    rw [h] at hx
    norm_num at hx
  have h4 : x ^ 4 = 25 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx]
    norm_num
  refine ⟨⟨(Units.mk0 x hn)⁻¹, 0, 0, 0⟩, ?_⟩
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, baseChange, WeierstrassCurve.map, E₁, E₂, h4]

lemma val64 : padicValRat 5 64 = 0 := by
  simpa using (padicValRat.of_nat (p := 5) (n := 64)).trans
    (congrArg (fun n : ℕ => (n : ℤ)) (padicValNat.eq_zero_of_not_dvd (by decide)))

end TwistExample

open TwistExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81884.main) := by
  intro h
  have e₁ : E₁.IsElliptic := by rw [isElliptic_iff, disc₁, isUnit_iff_ne_zero]; norm_num
  have e₂ : E₂.IsElliptic := by rw [isElliptic_iff, disc₂, isUnit_iff_ne_zero]; norm_num
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (5 : AlgebraicClosure ℚ) (n := 2) (by decide)
  let L := IntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))
  let y : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩
  have hy : y ^ 2 = 5 := by
    apply L.val.injective
    rw [map_pow, map_ofNat]
    exact hx
  obtain ⟨C, hC⟩ := twist L y hy
  have fin : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨D, hD⟩ := h E₁ E₂ e₁ e₂ ⟨L, inferInstance, inferInstance, fin, C, hC⟩
    5 (by decide) ⟨1, by rw [one_smul, disc₁, val64]⟩
  have v5 : padicValRat 5 5 = 1 := by
    simpa using padicValRat.self (p := 5) (by decide)
  rw [variableChange_Δ, disc₂,
    padicValRat.mul (pow_ne_zero _ (Units.ne_zero D.u⁻¹)) (by norm_num),
    padicValRat.pow, padicValRat.mul (by norm_num) (by norm_num),
    val64, padicValRat.pow, v5] at hD
  norm_num at hD
  omega

import OMAStatements.S_mo_489671
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

namespace OMA_Helpers

open MvPolynomial

private abbrev P3 := MvPolynomial (Fin 3) ℚ

private noncomputable def br3 (f g : P3) : P3 :=
  pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g +
  (pderiv 1 f * pderiv 2 g - pderiv 2 f * pderiv 1 g) +
  (pderiv 2 f * pderiv 0 g - pderiv 0 f * pderiv 2 g)

private lemma br3_antisymm (f g : P3) : br3 f g = -br3 g f := by
  simp only [br3]
  ring

private lemma br3_leibniz (f g h : P3) : br3 f (g * h) = g * br3 f h + h * br3 f g := by
  simp only [br3, Derivation.leibniz, smul_eq_mul]
  ring

private lemma pderiv_comm (i j : Fin 3) (f : P3) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
      simp only [Derivation.leibniz, map_add, smul_eq_mul, pderiv_X, Pi.single_apply, hp]
      split_ifs <;> simp <;> ring

private lemma br3_jacobi (f g h : P3) : br3 f (br3 g h) + br3 g (br3 h f) + br3 h (br3 f g) = 0 := by
  simp only [br3, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
  rw [pderiv_comm 1 0 f, pderiv_comm 2 0 f, pderiv_comm 2 1 f,
      pderiv_comm 1 0 g, pderiv_comm 2 0 g, pderiv_comm 2 1 g,
      pderiv_comm 1 0 h, pderiv_comm 2 0 h, pderiv_comm 2 1 h]
  ring

private lemma br3_not_reversible :
    ∃ x y z : P3, ∀ (c₁ c₂ c₃ : ℚ),
      br3 x y * z ≠ c₁ • br3 (x * y) z + c₂ • br3 (x * z) y + c₃ • br3 (y * z) x := by
  refine ⟨X 0, X 1, X 2, ?_⟩
  intro c₁ c₂ c₃ heq
  have hxy : br3 (X 0) (X 1) = 1 := by simp [br3, pderiv_X]
  have hyz : br3 (X 1) (X 2) = 1 := by simp [br3, pderiv_X]
  have hzx : br3 (X 2) (X 0) = 1 := by simp [br3, pderiv_X]
  have hxz : br3 (X 0) (X 2) = -1 := by rw [br3_antisymm, hzx]
  have hyx : br3 (X 1) (X 0) = -1 := by rw [br3_antisymm, hxy]
  have hzy : br3 (X 2) (X 1) = -1 := by rw [br3_antisymm, hyz]
  have h1 : br3 (X 0 * X 1) (X 2) = X 0 - X 1 := by
    rw [br3_antisymm, br3_leibniz, hzx, hzy]; ring
  have h2 : br3 (X 0 * X 2) (X 1) = X 2 - X 0 := by
    rw [br3_antisymm, br3_leibniz, hyx, hyz]; ring
  have h3 : br3 (X 1 * X 2) (X 0) = X 1 - X 2 := by
    rw [br3_antisymm, br3_leibniz, hxy, hxz]; ring
  rw [hxy, h1, h2, h3, one_mul] at heq
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin 3 => (1 : ℚ))) heq
  simp [Algebra.smul_def] at hev

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_489671.main := by
  constructor
  · intro A _ _ br hsym hleib
    have hleibL : ∀ a b c : A, br (a * b) c = a * br b c + b * br a c := by
      intro a b c
      rw [hsym, hleib, hsym c b, hsym c a]
    constructor
    · intro x y z
      have h1 : br (x * y) z = x * br y z + y * br x z := hleibL x y z
      have h2 : br (x * z) y = x * br z y + z * br x y := hleibL x z y
      have h3 : br (y * z) x = y * br z x + z * br y x := hleibL y z x
      rw [h1, h2, h3, hsym z y, hsym z x, hsym y x]
      have h2half : algebraMap ℚ A (1 / 2 : ℚ) * (2 : A) = 1 := by
        have h : (1 / 2 : ℚ) * 2 = 1 := by norm_num
        calc algebraMap ℚ A (1 / 2 : ℚ) * (2 : A)
            = algebraMap ℚ A ((1 / 2 : ℚ) * 2) := by rw [map_mul, map_ofNat]
          _ = 1 := by rw [h, map_one]
      have h2eq : (2 : ℚ) • (br x y * z) =
          (2 : ℚ) • ((-(1 / 2 : ℚ)) • (x * br y z + y * br x z) +
            (1 / 2 : ℚ) • (x * br y z + z * br x y) +
            (1 / 2 : ℚ) • (y * br x z + z * br x y)) := by
        simp only [Algebra.smul_def, map_neg, map_ofNat]
        calc (2 : A) * (br x y * z)
            = 2 * (algebraMap ℚ A (1 / 2 : ℚ) * 2) * (br x y * z) := by rw [h2half, mul_one]
          _ = 2 * (-algebraMap ℚ A (1 / 2 : ℚ) * (x * br y z + y * br x z) +
                algebraMap ℚ A (1 / 2 : ℚ) * (x * br y z + z * br x y) +
                algebraMap ℚ A (1 / 2 : ℚ) * (y * br x z + z * br x y)) := by ring
      have hmul : ((1 / 2 : ℚ) • ((2 : ℚ) • (br x y * z))) =
          ((1 / 2 : ℚ) • ((2 : ℚ) • ((-(1 / 2 : ℚ)) • (x * br y z + y * br x z) +
            (1 / 2 : ℚ) • (x * br y z + z * br x y) +
            (1 / 2 : ℚ) • (y * br x z + z * br x y)))) := congrArg ((1 / 2 : ℚ) • ·) h2eq
      simpa [smul_smul] using hmul
    · intro x₁ x₂ x₃ x₄
      rw [hleibL (x₁ * x₂) x₃ x₄, hleibL x₁ x₂ x₄,
          hleibL (x₁ * x₂) x₄ x₃, hleibL x₁ x₂ x₃,
          hleibL (x₁ * x₃) x₄ x₂, hleibL x₁ x₃ x₂,
          hleibL (x₂ * x₃) x₄ x₁, hleibL x₂ x₃ x₁,
          hleibL x₁ x₂ (x₃ * x₄), hleib x₂ x₃ x₄, hleib x₁ x₃ x₄,
          hleibL x₁ x₃ (x₂ * x₄), hleib x₃ x₂ x₄, hleib x₁ x₂ x₄,
          hleibL x₁ x₄ (x₂ * x₃), hleib x₄ x₂ x₃, hleib x₁ x₂ x₃]
      rw [hsym x₃ x₂, hsym x₄ x₂, hsym x₄ x₃, hsym x₃ x₁, hsym x₂ x₁, hsym x₄ x₁]
      ring
  · exact ⟨OMA_Helpers.P3, inferInstance, inferInstance, OMA_Helpers.br3,
      OMA_Helpers.br3_antisymm, OMA_Helpers.br3_leibniz, OMA_Helpers.br3_jacobi,
      OMA_Helpers.br3_not_reversible⟩

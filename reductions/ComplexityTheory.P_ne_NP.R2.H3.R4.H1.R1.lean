import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1

open ComplexityTheory

/-- Open hardness assumption for inverting a length-preserving permutation.
The factor 12 pays for the encoding of the image and a unary bit position. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ inv : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime inv ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
        inv ((List.replicate t false, List.replicate (2 ^ t) false), f x) = x

/-- Ask whether the unique preimage has a set bit at each position.
The verifier must be fixed independently of the decision procedure. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f → Function.Injective f →
    (∀ x, (f x).length = x.length) →
    ∃ R : (List Bool × List Bool) → Bool, IsPolyTime R ∧
      ∀ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test →
        (∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
          (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
            ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true)) →
        ∃ inv : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime inv ∧
          ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
            inv ((List.replicate t false, List.replicate (2 ^ t) false), f x) = x

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4.H1 := by
  rintro ⟨f, hf, hi, hl, hard⟩ compile
  obtain ⟨R, hR, convertTest⟩ := compile f hf hi hl
  refine ⟨R, hR, ?_⟩
  rintro ⟨test, fast, corr⟩
  exact hard (convertTest test fast corr)

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1

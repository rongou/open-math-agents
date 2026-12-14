import Mathlib

/-! # Efficiently computing (plethysm-like?)substitutions of symmetric functions
Source: https://mathoverflow.net/questions/198088 -/
namespace OMA.S_mo_198088
open scoped BigOperators
noncomputable def invert {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : ℕ → A) (i : ℕ) : A :=
  algebraMap ℚ A ((↑(i+1) : ℚ)⁻¹) *
    (g i - ∑ j ∈ (Finset.range i).attach,
      if (j.val+1) ∣ (i+1) then
        (↑(j.val+1) : A) * invert g j.val ^ ((i+1)/(j.val+1))
      else 0)
termination_by i
decreasing_by exact Finset.mem_range.mp j.property
abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℚ
noncomputable def w (m : ℕ) : ℕ → Poly m :=
  invert (fun i => ∑ k : Fin m, MvPolynomial.X k ^ (i+1))
noncomputable def image (m : ℕ) : ℕ → Poly m :=
  invert (fun i => ∑ k : Fin m, MvPolynomial.X k ^ ((k.val+1)*(i+1)))
noncomputable def formula (m n : ℕ) : ℕ → Poly m
  | 0 => image m n ^ (n+1)
  | r+1 => MvPolynomial.aeval (fun k : Fin m => image m k.val) (formula m n r)
theorem main :
    (∀ (m i : ℕ),
      (∑ j ∈ (Finset.range (i+1)).filter (fun j => (j+1) ∣ (i+1)),
          (↑(j+1) : Poly m) * w m j ^ ((i+1)/(j+1))) =
        ∑ k : Fin m, MvPolynomial.X k ^ (i+1)) ∧
    (∀ (m n r : ℕ),
      MvPolynomial.aeval (fun k : Fin m => w m k.val) (formula m n r) =
      ((MvPolynomial.aeval (fun k : Fin m => w m k.val ^ (k.val+1)))^[r+1])
        (w m n ^ (n+1))) := by sorry
end OMA.S_mo_198088

import Mathlib

/-!
# A sharpened bound for the Mellin transform of a twisted polynomial cutoff

H. A. Helfgott, https://mathoverflow.net/q/453908 (2023), CC BY-SA 4.0.
Formalization: AndrewG179. We write `a = 2π α`, so `a` ranges over all reals.
NIST DLMF 8.7.1 and 13.4.1 give the classical incomplete-gamma and Kummer
representations. The scaled lower incomplete gamma is given by its integral
on the ray, avoiding choices of branches at a=0. The improvement is to replace
`|Im s|` by the strictly larger `‖s+k+1‖` in the negative-binomial bound.
-/
namespace OMA.S_mo_453908
open Complex Finset
noncomputable section

def transform (s : ℂ) (a : ℝ) (k : ℕ) : ℂ :=
  ∫ x : ℝ in 0..1, (x : ℂ) ^ (s-1) * (1-(x : ℂ)) ^ k * Complex.exp (I * a * x)

def scaledLower (s : ℂ) (a : ℝ) : ℂ :=
  ∫ x : ℝ in 0..1, (x : ℂ) ^ (s-1) * Complex.exp (I * a * x)

theorem main : ∀ (s : ℂ) (a : ℝ) (k : ℕ), 0 < s.re →
  transform s a k = ∑ j ∈ range (k+1), (-1 : ℂ)^j * k.choose j * scaledLower (s+j) a ∧
  (|a| < ‖s + (k : ℂ) + 1‖ →
    ‖transform s a k‖ ≤ (k.factorial : ℝ) / (∏ j ∈ range (k+1), ‖s + (j : ℂ)‖) /
      (1 - |a| / ‖s + (k : ℂ) + 1‖)^(k+1)) := by
  sorry
end
end OMA.S_mo_453908

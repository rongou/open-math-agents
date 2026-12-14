import Mathlib

/-!
# Solving ODE with negative expansion power series

Source: https://mathoverflow.net/questions/140393
Credit: @bufoproover

Find the three Laurent-series components ξᵗ, ξʳ, and ξᵠ by deriving the
coefficient recurrences for the six falloffs:
- ξʳ ∂ᵣg_tt + 2g_tt ∂ₜξᵗ = O(r)
- g_tt ∂ᵣξᵗ + g_rr ∂ₜξʳ = O(1)
- g_tt ∂φξᵗ + g_φφ ∂ₜξᵠ = O(1)
- ξʳ ∂ᵣg_rr + 2g_rr ∂ᵣξʳ = O(r⁻³)
- g_rr ∂φξʳ + g_φφ ∂ᵣξᵠ = O(1)
- ξʳ ∂ᵣg_φφ + 2g_φφ ∂φξᵠ = O(r)

The first equation uses the time derivative in the expansion and recurrence
asked about in the post, rather than the radial derivative in its initial
display. The metric coefficients are g_tt = −(1 + r²/ℓ²),
g_rr = (1 + r²/ℓ²)⁻¹, and g_φφ = r², with ℓ a nonzero real constant.

The expansions are formal Laurent series in x = 1/r at r = ∞, with the
coefficient of r^n stored at index −n for n an integer. Each component has
its own upper cutoff in powers of r, independent of t and φ; negative
powers need not terminate. Coefficients are functions of real coordinates
t and φ, with no periodicity imposed. Tangential derivatives act
coefficientwise on differentiable one-variable slices, and the radial
derivative is −x² times the formal x derivative. A residual is O(r^p)
when all its coefficients of r^n for n > p vanish. No convergence is required.

In the recurrences, n indexes the power after clearing radial denominators.
Writing Q = ℓ² + r², the second, fourth, and fifth residuals are multiplied
by ℓ² Q, Q²/(2ℓ²), and Q respectively. The six recurrence ranges in order
are therefore n ≥ 2, n ≥ 3, n ≥ 1, n ≥ 2, n ≥ 3, and n ≥ 2.

A solution has no positive powers in ξᵗ or ξᵠ and no powers above r in ξʳ.
Write S for the coefficient of r in ξʳ, T and A for the coefficients of
1 and r⁻¹ in ξᵗ, and P and B for those of 1 and r⁻¹ in ξᵠ. The remaining
conditions are S + ∂ₜT = 0, S + ∂φP = 0, ∂φT = ℓ² ∂ₜP, and
∂φA = ℓ² ∂ₜB. All other coefficients are unrestricted apart from the
differentiability needed to read the system.
-/

namespace OMA.S_mo_140393

abbrev Coeff := ℝ → ℝ → ℝ

abbrev Series := LaurentSeries Coeff

noncomputable def mapCoeffs {A B : Type} [Zero A] [Zero B]
    (f : A → B) (hf : f 0 = 0) (s : LaurentSeries A) : LaurentSeries B := by
  first
  | exact HahnSeries.map (⟨f, hf⟩ : ZeroHom A B) s
  | exact HahnSeries.map f hf s
  | refine ⟨fun k => f (s.coeff k), ?_⟩
    have hs : Function.support (fun k => f (s.coeff k)) ⊆
        Function.support s.coeff := by
      intro k hk
      change f (s.coeff k) ≠ 0 at hk
      change s.coeff k ≠ 0
      intro hz
      exact hk (by rw [hz, hf])
    exact s.isPWO_support'.mono hs

noncomputable def constantCoeffs (s : LaurentSeries ℝ) : Series :=
  mapCoeffs (fun a => (fun _ _ => a : Coeff)) rfl s

noncomputable def timeDeriv (f : Coeff) : Coeff :=
  fun t φ => deriv (fun u => f u φ) t

noncomputable def angleDeriv (f : Coeff) : Coeff :=
  fun t φ => deriv (f t) φ

noncomputable def dTime (s : Series) : Series :=
  mapCoeffs timeDeriv (by
    funext t φ
    simp [timeDeriv]) s

noncomputable def dAngle (s : Series) : Series :=
  mapCoeffs angleDeriv (by
    funext t φ
    simp [angleDeriv]) s

noncomputable def dRadial (s : Series) : Series := by
  first
  | exact HahnSeries.single (2 : ℤ) (-1 : Coeff) * LaurentSeries.derivative s
  | exact HahnSeries.single (2 : ℤ) (-1 : Coeff) * LaurentSeries.derivative Coeff s
  | exact HahnSeries.single (2 : ℤ) (-1 : Coeff) *
      LaurentSeries.derivative (R := Coeff) s
  | let weighted : Series := by
      refine ⟨fun k => k • s.coeff k, ?_⟩
      have hs : Function.support (fun k => k • s.coeff k) ⊆
          Function.support s.coeff := by
        intro k hk
        change k • s.coeff k ≠ 0 at hk
        change s.coeff k ≠ 0
        intro hz
        exact hk (by rw [hz, smul_zero])
      exact s.isPWO_support'.mono hs
    exact HahnSeries.single (1 : ℤ) (-1 : Coeff) * weighted

def rCoeff (s : Series) (n : ℤ) : Coeff :=
  s.coeff (-n)

def FallsOff (p : ℤ) (s : Series) : Prop :=
  ∀ n : ℤ, p < n → rCoeff s n = 0

def DifferentiableCoeffs (s : Series) : Prop :=
  (∀ (n : ℤ) (φ : ℝ), Differentiable ℝ (fun t => rCoeff s n t φ)) ∧
  (∀ (n : ℤ) (t : ℝ), Differentiable ℝ (rCoeff s n t))

def Solves (ℓ : ℝ) (ξt ξr ξφ : Series) : Prop :=
  let m : LaurentSeries ℝ := 1 + HahnSeries.single (-2 : ℤ) (1 / ℓ ^ 2)
  let gtt : Series := constantCoeffs (-m)
  let grr : Series := constantCoeffs m⁻¹
  let gφφ : Series := HahnSeries.single (-2 : ℤ) (1 : Coeff)
  FallsOff 1 (ξr * dRadial gtt + 2 * gtt * dTime ξt) ∧
  FallsOff 0 (gtt * dRadial ξt + grr * dTime ξr) ∧
  FallsOff 0 (gtt * dAngle ξt + gφφ * dTime ξφ) ∧
  FallsOff (-3) (ξr * dRadial grr + 2 * grr * dRadial ξr) ∧
  FallsOff 0 (grr * dAngle ξr + gφφ * dRadial ξφ) ∧
  FallsOff 1 (ξr * dRadial gφφ + 2 * gφφ * dAngle ξφ)

def Recurrences (ℓ : ℝ) (ξt ξr ξφ : Series) : Prop :=
  let L : ℝ := ℓ ^ 2
  (∀ n : ℤ, 2 ≤ n →
    rCoeff ξr (n - 1) + L • timeDeriv (rCoeff ξt n) +
      timeDeriv (rCoeff ξt (n - 2)) = 0) ∧
  (∀ n : ℤ, 3 ≤ n →
    L ^ 2 • timeDeriv (rCoeff ξr n) -
      (L ^ 2 * ((n + 1 : ℤ) : ℝ)) • rCoeff ξt (n + 1) -
      (2 * L * ((n - 1 : ℤ) : ℝ)) • rCoeff ξt (n - 1) -
      ((n - 3 : ℤ) : ℝ) • rCoeff ξt (n - 3) = 0) ∧
  (∀ n : ℤ, 1 ≤ n →
    L • timeDeriv (rCoeff ξφ (n - 2)) -
      L • angleDeriv (rCoeff ξt n) -
      angleDeriv (rCoeff ξt (n - 2)) = 0) ∧
  (∀ n : ℤ, 2 ≤ n →
    ((n - 2 : ℤ) : ℝ) • rCoeff ξr (n - 1) +
      (L * ((n + 1 : ℤ) : ℝ)) • rCoeff ξr (n + 1) = 0) ∧
  (∀ n : ℤ, 3 ≤ n →
    L • angleDeriv (rCoeff ξr n) +
      (L * ((n - 1 : ℤ) : ℝ)) • rCoeff ξφ (n - 1) +
      ((n - 3 : ℤ) : ℝ) • rCoeff ξφ (n - 3) = 0) ∧
  (∀ n : ℤ, 2 ≤ n →
    rCoeff ξr (n - 1) + angleDeriv (rCoeff ξφ (n - 2)) = 0)

def SolutionCoeffs (ℓ : ℝ) (ξt ξr ξφ : Series) : Prop :=
  FallsOff 0 ξt ∧ FallsOff 1 ξr ∧ FallsOff 0 ξφ ∧
  rCoeff ξr 1 + timeDeriv (rCoeff ξt 0) = 0 ∧
  rCoeff ξr 1 + angleDeriv (rCoeff ξφ 0) = 0 ∧
  angleDeriv (rCoeff ξt 0) = (ℓ ^ 2) • timeDeriv (rCoeff ξφ 0) ∧
  angleDeriv (rCoeff ξt (-1)) = (ℓ ^ 2) • timeDeriv (rCoeff ξφ (-1))

theorem main : ∀ (ℓ : ℝ) (_ : ℓ ≠ 0) (ξt ξr ξφ : Series),
    DifferentiableCoeffs ξt → DifferentiableCoeffs ξr → DifferentiableCoeffs ξφ →
    (Solves ℓ ξt ξr ξφ ↔ Recurrences ℓ ξt ξr ξφ) ∧
    (Recurrences ℓ ξt ξr ξφ ↔ SolutionCoeffs ℓ ξt ξr ξφ) := by
  sorry

end OMA.S_mo_140393

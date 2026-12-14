import OMAStatements.S_mo_283476

/-!
# Reduction of Converse to Euclid's Fifth Postulate (mo-283476)

Credit: @bigdegenenergy

We decompose Burns and Knieper's question on complete Riemannian metrics on `ℝ²` satisfying
Playfair's fifth postulate into two complementary cases:

* `H1` (provable special case): warped-product (Fermi / Clairaut) metrics
  `ds² = dx² + f(x)² dy²` with a smooth positive warping factor `f : ℝ → (0, ∞)`.
  This classical family has Gaussian curvature `K(x, y) = -f''(x) / f(x)` of arbitrary
  (possibly oscillating) sign and includes the Euclidean plane (`f = const`), the hyperbolic
  plane in both Fermi and horocyclic coordinates (`f(x) = cosh x`, `f(x) = exp x`), catenoidal
  and asymptotically cylindrical surfaces (`f(x) = 2 + tanh x`), and periodic surfaces of
  sign-changing curvature (`f(x) = 2 + sin x`). Using Clairaut's first integral and energy
  conservation, `H1` can be proved directly without curvature-sign or conjugate-point
  hypotheses.
* `H2` (complementary open remainder): complete Riemannian metrics on `ℝ²` satisfying the fifth
  postulate that are not in orthogonal unit-speed warped-product form.

In `extract_warping_function` we show that any Riemannian metric `g` with `g₀₀ = 1`,
`g₀₁ = g₁₀ = 0`, and `g₁₁` depending only on the first coordinate `x 0` admits a smooth
strictly positive warping factor `f(u) = √(g (u, 0) 1 1)`, combining `H1` and `H2` to yield
the full statement.
-/

namespace OMA.R_mo_283476_R1

lemma extract_warping_function (g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ)
    (hg : OMA.S_mo_283476.IsRiemannianMetric g)
    (hdiag : ∀ x : Fin 2 → ℝ, g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0)
    (hinv : ∀ x y : Fin 2 → ℝ, x 0 = y 0 → g x 1 1 = g y 1 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ u : ℝ, 0 < f u) ∧
      ∀ x : Fin 2 → ℝ,
        g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2 := by
  have hg11_pos : ∀ x : Fin 2 → ℝ, 0 < g x 1 1 := by
    intro x
    simpa [Matrix.of_apply] using (hg.2.2 x).diag_pos (i := (1 : Fin 2))
  have hslice_smooth :
      ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => fun i : Fin 2 => if i = 0 then u else 0) := by
    refine contDiff_pi' fun i => ?_
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact contDiff_fun_id
    · simp only [hi, ↓reduceIte]
      exact contDiff_const
  have hh_smooth :
      ContDiff ℝ (⊤ : ℕ∞)
        (fun u : ℝ => g (fun i : Fin 2 => if i = 0 then u else 0) 1 1) :=
    (hg.1 1 1).comp hslice_smooth
  refine ⟨fun u => Real.sqrt (g (fun i : Fin 2 => if i = 0 then u else 0) 1 1), ?_, ?_, ?_⟩
  · exact hh_smooth.sqrt fun u => ne_of_gt (hg11_pos _)
  · intro u
    exact Real.sqrt_pos.mpr (hg11_pos _)
  · intro x
    obtain ⟨h00, h01, h10⟩ := hdiag x
    refine ⟨h00, h01, h10, ?_⟩
    have hx : g x 1 1 = g (fun i : Fin 2 => if i = 0 then x 0 else 0) 1 1 :=
      hinv x (fun i : Fin 2 => if i = 0 then x 0 else 0) rfl
    rw [hx, Real.sq_sqrt (le_of_lt (hg11_pos _))]

def H1 : Prop :=
  ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → (∀ u : ℝ, 0 < f u) →
    ∀ g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ,
      (∀ x : Fin 2 → ℝ,
        g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0 ∧ g x 1 1 = f (x 0) ^ 2) →
      OMA.S_mo_283476.IsRiemannianMetric g →
      OMA.S_mo_283476.IsGeodesicallyComplete g →
      OMA.S_mo_283476.FifthPostulate g →
      OMA.S_mo_283476.IsEuclideanPlane g

def H2 : Prop :=
  ∀ g : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ,
    OMA.S_mo_283476.IsRiemannianMetric g →
    OMA.S_mo_283476.IsGeodesicallyComplete g →
    OMA.S_mo_283476.FifthPostulate g →
    ¬ ((∀ x : Fin 2 → ℝ, g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0) ∧
       (∀ x y : Fin 2 → ℝ, x 0 = y 0 → g x 1 1 = g y 1 1)) →
    OMA.S_mo_283476.IsEuclideanPlane g

theorem main : H1 → H2 → type_of% @OMA.S_mo_283476.main := by
  intro h1 h2 g hg hcomp hfifth
  by_cases hw :
      (∀ x : Fin 2 → ℝ, g x 0 0 = 1 ∧ g x 0 1 = 0 ∧ g x 1 0 = 0) ∧
      (∀ x y : Fin 2 → ℝ, x 0 = y 0 → g x 1 1 = g y 1 1)
  · obtain ⟨f, hf_smooth, hf_pos, hgf⟩ := extract_warping_function g hg hw.1 hw.2
    exact h1 f hf_smooth hf_pos g hgf hg hcomp hfifth
  · exact h2 g hg hcomp hfifth hw

end OMA.R_mo_283476_R1

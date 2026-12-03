import Mathlib

namespace OMA.S_mo_330387

/-- On a one-point compact manifold, take `A = 1` and the bounded measurable
kernel `B(s) = 1` for `s ≤ 1`, zero otherwise. Its time convolution is `t`
on `[0,1]` and `1` for `t ≥ 1`, hence is not differentiable at `1`.
This shows that mere integrability of `B` cannot guarantee the pointwise
identity in MathOverflow 330387 at every positive time when positive-time
smoothness of `B` is also dropped. Almost-everywhere
or distributional versions are not addressed.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = t) ∧
    (∀ t ≥ (1 : ℝ),
      (∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = 1) ∧
    ¬ DifferentiableAt ℝ
      (fun t : ℝ => ∫ s in (0 : ℝ)..t, (Set.Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) 1 := by
  sorry

end OMA.S_mo_330387
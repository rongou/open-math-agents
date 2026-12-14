import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Mazur homeomorphism between `ℓ¹(ℕ, ℝ)` and `ℓ²(ℕ, ℝ)`

Source: https://mathoverflow.net/questions/362493 (comment by Dirk Werner on the unanswered
question, citing Mazur, *Studia Math.* 1, 83–85 (1929)).

The comment notes that $L_p(\mu)$ and $L_2(\mu)$ are explicitly homeomorphic via the Mazur map
$f \mapsto |f|^{p/2} \operatorname{sign}(f)$.

Here we formalize this for $p = 1$ and counting measure on $\mathbb{N}$, i.e., between the
sequence spaces `lp (fun _ : ℕ => ℝ) 1` and `lp (fun _ : ℕ => ℝ) 2`: there exists a
homeomorphism `e : lp (fun _ : ℕ => ℝ) 1 ≃ₜ lp (fun _ : ℕ => ℝ) 2` given coordinatewise by
`e f n = (if 0 ≤ f n then 1 else -1) * Real.sqrt |f n|` and inverse
`e.symm g n = g n * |g n|`.

Credit: @yhay81

Not stated here: general $p \in [1, \infty)$ or general measure spaces $L_p(\mu)$, or the
Sobolev space $W^{p,k}(\mathbb{R}^n)$ homeomorphism asked in the question body.
-/

namespace OMA.S_mo_362493

/-- The coordinatewise Mazur map `x ↦ sign(x) * √|x|` for `p = 1`. -/
noncomputable def mazurMap (x : ℝ) : ℝ :=
  (if 0 ≤ x then 1 else -1) * Real.sqrt |x|

/-- The inverse coordinatewise Mazur map `y ↦ y * |y|`. -/
def mazurInv (y : ℝ) : ℝ :=
  y * |y|

/-- The Mazur map defines a homeomorphism between `ℓ¹(ℕ, ℝ)` and `ℓ²(ℕ, ℝ)`. -/
theorem main :
    ∃ e : lp (fun _ : ℕ => ℝ) 1 ≃ₜ lp (fun _ : ℕ => ℝ) 2,
      (∀ f n, (e f : ℕ → ℝ) n = mazurMap ((f : ℕ → ℝ) n)) ∧
      (∀ g n, (e.symm g : ℕ → ℝ) n = mazurInv ((g : ℕ → ℝ) n)) := by
  sorry

end OMA.S_mo_362493

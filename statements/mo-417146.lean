import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Compactness of the closed L-Lipschitz ball in C([0,1]^n, R) by Arzelà-Ascoli

Source: https://mathoverflow.net/questions/417146 (question body on the unanswered question).
Credit: @yhay81

The opening paragraph of the question notes that by the Arzelà–Ascoli theorem, for every
dimension $n$ and radius $L \ge 0$, the closed $L$-Lipschitz ball
$$\{f \in C([0, 1]^n, \mathbb{R}) \mid \|f\|_\infty \le L \land \operatorname{Lip}(f) \le L\}$$
is compact in $C([0, 1]^n, \mathbb{R})$. This statement formalizes that compactness theorem
on the unit cube `K := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)`.

Not stated here: higher-order $C^{k,1}$-balls, Sobolev $W^k$-balls, or $\varepsilon$-covering
number (metric entropy) estimates.
-/

namespace OMA.S_mo_417146

/-- The closed unit cube `[0, 1]^n ⊆ (Fin n → ℝ)`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1

/-- For any `n : ℕ` and `L : NNReal`, the closed `L`-Lipschitz ball in `C(unitCube n, ℝ)` is
compact. -/
theorem main :
    ∀ (n : ℕ) (L : NNReal),
      IsCompact {f : C(unitCube n, ℝ) | (∀ x : unitCube n, |f x| ≤ L) ∧ LipschitzWith L f} := by
  sorry

end OMA.S_mo_417146

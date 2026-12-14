import Mathlib

/-!
# The loop space C^infty(S^1, R) is not normable (so no Banach/Hilbert model)
Source: https://mathoverflow.net/questions/100223

The asker wonders whether the space of smooth loops C^infty(S^1, M) carries a (pre)Hilbert
manifold structure. The charts of such a loop space are modelled on the Frechet space
V = C^infty(S^1, R^n) (smooth 1-periodic functions with the topology given by the seminorms
sup |f^(k)|, k = 0, 1, 2, ...). A Hilbert (or Banach, or normed) manifold structure compatible
with this topology would force V to be normable.

Claim (decisive for the doubt): V is not normable. Precisely, there is no seminorm q on the real
vector space V of smooth 1-periodic functions which is both continuous for the Frechet topology
(dominated by a constant times max_{j <= K} sup |f^(j)| for some K) and defines the Frechet
topology (every sup |f^(k)| is dominated by a constant times q). Here sup bounds are expressed
without suprema: `|iteratedDeriv j f t| <= M` for all t.
-/

namespace OMA.S_mo_100223

open scoped ContDiff in
/-- Smooth 1-periodic real functions, i.e. `C^infty(S^1, R)`. -/
def V : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Function.Periodic f 1}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  smul_mem' := fun c _ hf => ⟨contDiff_const.smul hf.1, fun x => by
    simp only [Pi.smul_apply, hf.2 x]⟩

theorem main : ¬ ∃ q : Seminorm ℝ V,
    (∃ (K : ℕ) (C : ℝ), ∀ (f : V) (M : ℝ),
        (∀ j ≤ K, ∀ t : ℝ, |iteratedDeriv j (f : ℝ → ℝ) t| ≤ M) → q f ≤ C * M) ∧
    (∀ k : ℕ, ∃ C : ℝ, ∀ (f : V) (t : ℝ), |iteratedDeriv k (f : ℝ → ℝ) t| ≤ C * q f) := by
  sorry

end OMA.S_mo_100223

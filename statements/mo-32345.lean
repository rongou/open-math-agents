import Mathlib
/-! # Compressed Sensing with an Unusual Basis
https://mathoverflow.net/questions/32345

At each observation time a column is the feature response (e.g. membership/feature
correlations) of a candidate node set. Model mismatch is included in the residual.
The positive guarantee uses only the lower half of a restricted isometry bound;
the obstruction applies when different communities have the same feature profile.
-/
namespace OMA.S_mo_32345
abbrev E (I : Type) := EuclideanSpace ℝ I

def Sparse {I : Type} (k : ℕ) (x : E I) : Prop :=
  ∃ s : Finset I, s.card ≤ k ∧ ∀ i ∉ s, x.ofLp i = 0

noncomputable def sense {V F : Type} {C : Finset (Finset V)}
    (profile : Finset V → E F) (x : E C) : E F :=
  ∑ c, x.ofLp c • profile c.val

theorem main : ∀ {V F T : Type} [Fintype V] [Fintype F]
    (C : Finset (Finset V)) (profile : T → Finset V → E F),
    (∀ (k : ℕ) (a : ℝ), 0 < a →
      (∀ t (z : E C), Sparse (2*k) z → a * ‖z‖ ≤ ‖sense (profile t) z‖) →
      ∀ (x est : T → E C) (data : T → E F) (ε : T → ℝ),
      (∀ t, Sparse k (x t)) → (∀ t, Sparse k (est t)) →
      (∀ t, dist (sense (profile t) (x t)) (data t) ≤ ε t) →
      (∀ t (z : E C), Sparse k z → dist (sense (profile t) (est t)) (data t) ≤
        dist (sense (profile t) z) (data t)) →
      ∀ t, dist (est t) (x t) ≤ 2 * ε t / a) ∧
    (∀ t (c d : C), c ≠ d → profile t c.val = profile t d.val →
      ¬ ∃ decode : E F → E C, ∀ z : E C, Sparse 1 z → decode (sense (profile t) z) = z) := by sorry
end OMA.S_mo_32345

import Mathlib

/-!
# Distinct detours and hereditary saturated vertex sets

Gregory Faurot, *𝒵-stable Graph Algebras*, Lemma 3.1.
https://arxiv.org/abs/2511.02760

A directed graph has distinct detours exactly when both subgraphs cut out
by a hereditary saturated vertex set have distinct detours. Paths are read
backwards from their range. A finite boundary path terminates at a source,
and a distinct detour uses at least one edge outside the original path.
-/

namespace OMA.S_arxiv_2511_02760

variable {V E : Type*}

def Within (n : Option ℕ) (i : ℕ) : Prop :=
  ∀ m, n = some m → i ≤ m

def PathIn (r s : E → V) (H : Set V) (n : Option ℕ)
    (v : ℕ → V) (e : ℕ → Option E) : Prop :=
  (∀ i, Within n i → v i ∈ H) ∧
    ∀ i, Within n (i + 1) → ∃ a, e i = some a ∧ r a = v i ∧ s a = v (i + 1)

def HasDistinctDetours (r s : E → V) (H : Set V) : Prop :=
  ∀ n v e, PathIn r s H n v e →
    Set.InjOn v {i | Within n i} →
    (∀ m, n = some m → ∀ a, r a = v m → s a ∉ H) →
    ∃ (m : ℕ) (w : ℕ → V) (f : ℕ → Option E),
      PathIn r s H (some m) w f ∧
      (∃ i, Within n i ∧ w 0 = v i) ∧
      (∃ j, Within n j ∧ w m = v j) ∧
      ∃ k < m, ∀ l, Within n (l + 1) → f k ≠ e l

theorem main : ∀ (r s : E → V) (H : Set V),
    (∀ a, r a ∈ H → s a ∈ H) →
    (∀ v, (∃ a, r a = v) → (∀ a, r a = v → s a ∈ H) → v ∈ H) →
    (HasDistinctDetours r s Set.univ ↔
      HasDistinctDetours r s H ∧ HasDistinctDetours r s Hᶜ) := by
  sorry

end OMA.S_arxiv_2511_02760

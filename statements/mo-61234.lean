import Mathlib

/-!
# Bell polytopes with nontrivial symmetries

Source: https://mathoverflow.net/questions/61234

The question asks whether a Bell polytope can have a symmetry beyond permutations
of parties and local relabelings of inputs and outputs. A disproof would rule
out any such face-preserving symmetry in every finite scenario.

Formalization notes:
* A strategy gives a deterministic output for each input of each party. Its
  conditional probability is one for the tuple of prescribed outputs and zero
  for every other tuple, as in the product of Kronecker deltas in the question.
* The Bell polytope is the real convex hull of these deterministic behaviors.
* A symmetry maps the polytope onto itself and preserves its faces in both
  directions. A face is a convex extreme subset of the polytope.
* A party permutation matches the corresponding input and output sets by
  equivalences. Outputs may be relabeled separately at each local input. The
  symmetry is nontrivial if each such relabeling disagrees with it on some
  deterministic behavior, so it induces a different permutation of the vertices.
-/

namespace OMA.S_mo_61234

abbrev Strategy {n : ℕ} (m o : Fin n → ℕ) := (i : Fin n) → Fin (m i) → Fin (o i)

abbrev Behavior {n : ℕ} (m o : Fin n → ℕ) :=
  ((i : Fin n) → Fin (m i)) → ((i : Fin n) → Fin (o i)) → ℝ

noncomputable def vertex {n : ℕ} {m o : Fin n → ℕ} (v : Strategy m o) : Behavior m o := by
  classical
  exact fun s r => if r = (fun i => v i (s i)) then 1 else 0

noncomputable def bell {n : ℕ} (m o : Fin n → ℕ) : Set (Behavior m o) :=
  convexHull ℝ (Set.range (vertex (m := m) (o := o)))

structure Relabeling {n : ℕ} (m o : Fin n → ℕ) where
  party : Equiv.Perm (Fin n)
  input (i : Fin n) : Fin (m i) ≃ Fin (m (party i))
  output (i : Fin n) (s : Fin (m i)) : Fin (o i) ≃ Fin (o (party i))

def Relabeling.act {n : ℕ} {m o : Fin n → ℕ} (L : Relabeling m o)
    (v : Strategy m o) : Strategy m o :=
  fun i s => (L.output i s).symm (v (L.party i) (L.input i s))

theorem main : ∃ (n : ℕ) (m o : Fin n → ℕ),
    0 < n ∧ (∀ i, 0 < m i ∧ 0 < o i) ∧
    ∃ T : Behavior m o ≃ Behavior m o,
      T '' bell m o = bell m o ∧
      (∀ F : Set (Behavior m o),
        (Convex ℝ F ∧ IsExtreme ℝ (bell m o) F) ↔
          (Convex ℝ (T '' F) ∧ IsExtreme ℝ (bell m o) (T '' F))) ∧
      ∀ L : Relabeling m o, ∃ v : Strategy m o, T (vertex v) ≠ vertex (L.act v) := by
  sorry

end OMA.S_mo_61234

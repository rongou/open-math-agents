import Mathlib

/-!
# The exponential integral of the metric cone

Source: https://mathoverflow.net/questions/10885/

The independent real coordinates are the labelled undirected edges, with the
ordinary product Lebesgue measure. Zero off-diagonal distances are allowed.
The right hand side is an explicit finite formula in n and the positive rate.
Clearing denominators of the unit-sum truncation gives a lattice polytope,
so a finite difference of its lattice counting polynomial supplies its volume.
The elementary bound (m!)! avoids needing a list of vertices or extreme rays.
-/
namespace OMA.S_mo_10885
open MeasureTheory Set

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def entry {n : ℕ} {R : Type*} [Zero R] (x : Edge n → R) (i j : Fin n) : R :=
  if hij : i < j then x ⟨(i,j),hij⟩
  else if hji : j < i then x ⟨(j,i),hji⟩ else 0

def triangle {n : ℕ} {R : Type*} [Zero R] [Add R] [LE R] (x : Edge n → R) : Prop :=
  ∀ i j k : Fin n, entry x i j ≤ entry x i k + entry x k j

def metricCone (n : ℕ) : Set (Edge n → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ triangle x}

noncomputable def exponentialIntegral (n : ℕ) (rate : ℝ) : ℝ :=
  ∫ x in metricCone n, Real.exp (-rate * ∑ e, x e)

/-- Number of nonnegative integer edge arrays satisfying the triangles and
having coordinate sum at most N. -/
def latticeCount (n N : ℕ) : ℕ := by
  letI (x : Edge n → Fin (N+1)) : Decidable (triangle (fun e ↦ (x e : ℕ))) := by
    unfold triangle
    infer_instance
  exact (Finset.univ.filter fun x : Edge n → Fin (N+1) ↦
    (∑ e, (x e : ℕ)) ≤ N ∧ triangle (fun e ↦ (x e : ℕ))).card

def edges (n : ℕ) : ℕ := Fintype.card (Edge n)
def dilation (n : ℕ) : ℕ := ((edges n).factorial).factorial

theorem main :
    ∀ (n : ℕ) (rate : ℝ), 0 < rate →
      exponentialIntegral n rate =
        (∑ j ∈ Finset.range (edges n + 1),
          (-1 : ℝ)^(edges n - j) * ((edges n).choose j : ℝ) *
          (latticeCount n (j * dilation n) : ℝ)) /
        (((dilation n : ℝ) * rate)^(edges n)) := by
  sorry

end OMA.S_mo_10885


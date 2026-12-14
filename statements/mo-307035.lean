import Mathlib

/-!
# Unique factorisation of prime geodesics?
Source: https://mathoverflow.net/questions/307035

One analogue: effective integral cycles of the geodesic flow. Work with oriented geodesics;
`X` models the unit tangent bundle, `π` its footpoint projection, and `φ` the time maps
of the geodesic flow. Only the flow laws are needed. A prime is a nonstationary periodic
orbit projecting injectively to the base (a simple closed geodesic). Use the whole orbit,
not a choice of initial vector. An effective cycle assigns a nonnegative passage count
to each tangent vector, constant along the flow and supported on finitely many prime
trajectories. Addition superposes the counts; traversing a trajectory twice gives count
two. Factorisation is into prime indicator functions, with unique finite exponents.
-/
namespace OMA.S_mo_307035

def PrimeOrbit {X M : Type*} (φ : ℝ → X → X) (π : X → M) :=
  {s : Set X // (∃ x : X, s = Set.range (fun t => φ t x) ∧
    (∃ T : ℝ, 0 < T ∧ φ T x = x) ∧ (∃ t : ℝ, φ t x ≠ x)) ∧ Set.InjOn π s}

noncomputable def passage {X M : Type*} {φ : ℝ → X → X} {π : X → M}
    (c : PrimeOrbit φ π →₀ ℕ) (x : X) : ℕ := by
  classical
  exact c.sum (fun p n => if x ∈ p.val then n else 0)

theorem main : ∀ {X M : Type*} (φ : ℝ → X → X) (π : X → M),
    (∀ x, φ 0 x = x) → (∀ s t x, φ (s+t) x = φ s (φ t x)) →
    ∀ w : X → ℕ, (∀ t x, w (φ t x) = w x) →
    (∃ S : Finset (PrimeOrbit φ π), ∀ x, w x ≠ 0 → ∃ p ∈ S, x ∈ p.val) →
    ∃! c : PrimeOrbit φ π →₀ ℕ, ∀ x, passage c x = w x := by
  sorry

end OMA.S_mo_307035

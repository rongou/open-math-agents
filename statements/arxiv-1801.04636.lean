import Mathlib

/-!
# Truncating the Markov and Lagrange dynamical spectra

Davi Lima and Carlos Gustavo Moreira, *Phase Transitions on the Markov and
Lagrange Dynamical Spectra*, Remark 5.2.
https://arxiv.org/abs/1801.04636

The spectra of the invariant set of points whose entire orbit lies below the
threshold are contained in the corresponding sublevel sets of the original
spectra. The two-sided iterates of the diffeomorphism are written as a ℤ-action.
The inclusions hold for any compact invariant set, including the horseshoe Λ.
-/

namespace OMA.S_arxiv_1801_04636

open Set Filter

def orbit {M : Type*} [MulAction (Multiplicative ℤ) M] (n : ℤ) (x : M) : M :=
  Multiplicative.ofAdd n • x

def truncated {M : Type*} [MulAction (Multiplicative ℤ) M]
    (K : Set M) (f : M → ℝ) (t : ℝ) : Set M :=
  {x ∈ K | ∀ n : ℤ, f (orbit n x) ≤ t}

noncomputable def lagrange {M : Type*} [MulAction (Multiplicative ℤ) M]
    (K : Set M) (f : M → ℝ) : Set ℝ :=
  (fun x => limsup (fun n : ℕ => f (orbit n x)) atTop) '' K

noncomputable def markov {M : Type*} [MulAction (Multiplicative ℤ) M]
    (K : Set M) (f : M → ℝ) : Set ℝ :=
  (fun x => ⨆ n : ℤ, f (orbit n x)) '' K

theorem main : ∀ {M : Type*} [TopologicalSpace M] [MulAction (Multiplicative ℤ) M]
    (K : Set M) (hK : IsCompact K) (hinv : ∀ x ∈ K, ∀ n : ℤ, orbit n x ∈ K)
    (f : M → ℝ) (hf : Continuous f) (t : ℝ),
    lagrange (truncated K f t) f ⊆ lagrange K f ∩ Iic t ∧
    markov (truncated K f t) f ⊆ markov K f ∩ Iic t := by
  sorry

end OMA.S_arxiv_1801_04636

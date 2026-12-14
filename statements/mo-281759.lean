import Mathlib

/-!
# When is a quotient by a strictly free group action étale?

Source: https://mathoverflow.net/questions/281759
Credit: @pankajarm

What is stated: strict freeness alone does not make the quotient map étale, even for a
diagonalizable group. For every prime p, let G = X = mu_p = Spec A over S = Spec F_p, with
A = F_p[x]/(x^p - 1), and let G act on X by translation. The ring map of the graph morphism
G x X -> X x X, (g, x) -> (g x, x), namely `graph p` : A ⊗ A -> A ⊗ A sending x ⊗ 1 to x ⊗ x and
1 ⊗ x to 1 ⊗ x, is surjective (so the graph is a closed immersion: the action is strictly free),
yet the structure map X -> S, which is the quotient map X -> X/G (X is the trivial G-torsor over S),
is not étale: A is not an étale F_p-algebra.
Reading choices: affine schemes are encoded by their coordinate rings; a morphism of affine
schemes is a closed immersion iff its ring map is surjective. A p is AdjoinRoot (X^p - 1) over
ZMod p, `act p` is the coaction x -> x ⊗ x (first factor = G), `graph p` combines it with the second
inclusion.
Asks left out: the positive part (which extra hypotheses suffice, e.g. G étale over S) is not
stated; this records the counterexample showing strict freeness is not sufficient, also for
diagonalizable G.
How it is settled: an explicit inverse of `graph p` gives surjectivity; A is not reduced since
(x - 1)^p = x^p - 1 = 0 while x - 1 ≠ 0, but étale algebras over a field are reduced.
-/

open Polynomial TensorProduct

namespace OMA.S_mo_281759

/-- coordinate ring of mu_p over F_p -/
abbrev A (p : ℕ) : Type := AdjoinRoot ((X : (ZMod p)[X]) ^ p - 1)

/-- pullback of the action map: x maps to x ⊗ x -/
noncomputable def act (p : ℕ) : A p →ₐ[ZMod p] A p ⊗[ZMod p] A p :=
  AdjoinRoot.liftAlgHom ((X : (ZMod p)[X]) ^ p - 1) (Algebra.ofId (ZMod p) _)
    (AdjoinRoot.root _ ⊗ₜ AdjoinRoot.root _) (by
      have h := AdjoinRoot.eval₂_root ((X : (ZMod p)[X]) ^ p - 1)
      simp only [eval₂_sub, eval₂_X_pow, eval₂_one, sub_eq_zero] at h
      simp [Algebra.TensorProduct.tmul_pow, h, Algebra.TensorProduct.one_def])

/-- pullback of the graph map G × X → X × X -/
noncomputable def graph (p : ℕ) : A p ⊗[ZMod p] A p →ₐ[ZMod p] A p ⊗[ZMod p] A p :=
  Algebra.TensorProduct.lift (act p) Algebra.TensorProduct.includeRight (fun _ _ => Commute.all _ _)

theorem main : ∀ p : ℕ, p.Prime →
    Function.Surjective (graph p) ∧ ¬ Algebra.Etale (ZMod p) (A p) := by sorry

end OMA.S_mo_281759

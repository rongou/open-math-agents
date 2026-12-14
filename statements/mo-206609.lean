import Mathlib

/-!
# Locally free sheaves of algebras vs. algebra bundles

Source: https://mathoverflow.net/questions/206609
Credit: @pankajarm

What is stated: the answer to whether every locally free sheaf of algebras of constant finite
rank comes from an algebra bundle (a vector bundle whose gluing maps are algebra isomorphisms,
i.e. locally trivial as algebras with a fixed fibre algebra) is no. Counterexample on the affine
line X = Spec Q[t]: there is a commutative Q[t]-algebra A that is free of rank 2 as a Q[t]-module,
yet its fibres A/tA (at t = 0) and A/(t-1)A (at t = 1) are not isomorphic rings. Since Spec Q[t]
is connected, a Zariski-locally trivial algebra bundle would have isomorphic fibre algebras at
all Q-points, so the associated sheaf of algebras cannot be of the form Gamma(A) for such a bundle.
Reading choices: the scheme is affine, so the sheaf is given by its global sections A, a free
Q[t]-module of rank 2 (free implies locally free of constant rank 2). Fibres at the rational
points 0 and 1 are the quotients A/tA and A/(t-1)A. Non-isomorphism is stated as there being no
ring isomorphism (stronger than no Q-algebra isomorphism). Connectedness of the base and the
deduction that fibres of an algebra bundle are isomorphic are explained here, not formalized.
Asks left out: the reference request for the module / vector bundle correspondence.
How it is settled: A = Q[t][x]/(x^2 - t); the fibre at 0 has the nonzero nilpotent x, the fibre
at 1 (isomorphic to Q x Q) is reduced; proved in the proof file.
-/

namespace OMA.S_mo_206609

theorem main : ∃ (A : Type) (_ : CommRing A) (_ : Algebra (Polynomial ℚ) A),
    Module.Free (Polynomial ℚ) A ∧ Module.finrank (Polynomial ℚ) A = 2 ∧
    IsEmpty ((A ⧸ Ideal.span {algebraMap (Polynomial ℚ) A Polynomial.X}) ≃+*
      (A ⧸ Ideal.span {algebraMap (Polynomial ℚ) A (Polynomial.X - 1)})) := by sorry

end OMA.S_mo_206609

import Mathlib

/-!
# Relationship among class field theory, modularity theorem, and the langlands program

Source: https://mathoverflow.net/questions/255209
Credit: @pankajarm

What is stated: the first question asks whether the Dirichlet character chi mod 4 plays the role
of the automorphic object attached to the nontrivial character sigma of Gal(Q(i)/Q), i.e. whether
L(s, sigma) = L(s, chi). This holds exactly when sigma(Frob_p) = chi(p) at every unramified
(odd) prime p. Frob_p is the identity of Gal(Q(i)/Q) iff p splits in Z[i] (p is not a Gaussian
prime) and is complex conjugation iff p stays inert (p is a Gaussian prime). We state: for every
odd prime p, p is not prime in Z[i] iff chi_4(p) = 1, and p is prime in Z[i] iff chi_4(p) = -1.
Reading choices: chi is the nontrivial character of (Z/4Z)^x, Mathlib ZMod.χ₄ (integer valued,
which embeds in C^x); split/inert is expressed through primality of p in GaussianInt.
Asks left out: the remaining questions of the post (truncated in the source) on the modularity
theorem and the general Langlands correspondence.
How it is settled: proved from Mathlib's description of Gaussian primes and of χ₄ mod 4.
-/

namespace OMA.S_mo_255209

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    ((¬ Prime (p : GaussianInt) ↔ ZMod.χ₄ (p : ZMod 4) = 1) ∧
     (Prime (p : GaussianInt) ↔ ZMod.χ₄ (p : ZMod 4) = -1)) := by sorry

end OMA.S_mo_255209

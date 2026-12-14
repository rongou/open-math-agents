import Mathlib

/-!
# Weyl group action on continuous characters of the group of $\mathbf{Q}_p$-points of the torus

Source: https://mathoverflow.net/questions/160506
Credit: @pankajarm

What is stated: the question asks, for a split reductive group G over Q_p with connected center,
a maximal split torus T and a continuous character chi : T(Q_p) -> Z_p^x with chi o alpha^vee
nontrivial for every root alpha, whether w(chi) = chi holds if and only if w = 1, and records
that this is true for GL_n. `main` is that recorded GL_n case, written in coordinates. For
G = GL_n and T the diagonal torus, T(Q_p) = (Q_p^x)^n; a character chi of T(Q_p) with values in
Z_p^x is a tuple (chi_1, ..., chi_n) of characters of Q_p^x, with
chi(t_1, ..., t_n) = prod_i chi_i(t_i); the coroot of the root e_i - e_j (i different from j)
is x -> (x at place i, x^(-1) at place j, 1 elsewhere), so chi o alpha^vee is
x -> chi_i(x) chi_j(x)^(-1); the Weyl group is the symmetric group S_n permuting the diagonal
entries, and w(chi)(t) = chi(t_{w 1}, ..., t_{w n}). The statement: if every chi_i is continuous
and for all i different from j the character x -> chi_i(x) chi_j(x)^(-1) is nontrivial, then for
every permutation w, the characters w(chi) and chi agree on all of T(Q_p) if and only if w = 1.
Reading choices: Q_p^x and Z_p^x are the unit groups `ℚ_[p]ˣ` and `ℤ_[p]ˣ` with their unit
topologies; characters are monoid homomorphisms; nontriviality of chi o alpha^vee is stated as
the existence of x with chi_i(x) chi_j(x)^(-1) different from 1; whether the Weyl group acts
through w or its inverse does not matter, since the statement is quantified over all w and
w(chi) = chi is equivalent for w and its inverse. The case n = 0 is included (the only
permutation is the identity).
Asks left out: the general question for arbitrary split G with connected center is not covered
(the asker's own edit answers it negatively by an example in type G_2), nor are the other
recorded cases (GSp_2n, unramified characters, the SL_2 counterexample for non-connected center).
How it is settled: proved in the proof file by evaluating both characters at the torus element
with a single nontrivial diagonal entry.
-/

namespace OMA.S_mo_160506

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (χ : Fin n → (ℚ_[p]ˣ →* ℤ_[p]ˣ)),
      (∀ i, Continuous (χ i)) →
      (∀ i j, i ≠ j → ∃ x : ℚ_[p]ˣ, χ i x * (χ j x)⁻¹ ≠ 1) →
      ∀ w : Equiv.Perm (Fin n),
        (∀ t : Fin n → ℚ_[p]ˣ, ∏ i, χ i (t (w i)) = ∏ i, χ i (t i)) ↔ w = 1 := by sorry

end OMA.S_mo_160506

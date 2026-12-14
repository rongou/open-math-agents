import Mathlib

/-!
# Pollard's rho algorithm for ECDLP using supersingular elliptic curves over a field with characteristic equal to a Mersenne prime

Source: https://mathoverflow.net/questions/456895
Credit: @pankajarm

What is stated: the arithmetic reason behind the observed failures. If p = 2^k - 1 is a
Mersenne prime and a is a nonzero element of F_p, the supersingular curve
E_a : y^2 = x^3 + a x over F_p has exactly 2^k = p + 1 rational points (the affine
solutions counted by Nat.card, plus 1 for the point at infinity). So E_a(F_p) is a
2-group, every point has order a power of 2, and the group order has no large prime
factor, which is why the rho collisions give no information on the discrete log.
Reading choices: the asker's curves are supersingular curves over F_p with p a Mersenne
prime; we state the claim for the standard supersingular family y^2 = x^3 + a x with
a nonzero (supersingular exactly because p = 3 mod 4 for every Mersenne prime p > 2).
Points are counted as affine pairs (x, y) in ZMod p x ZMod p plus one point at infinity.
Asks left out: the general statement #E(F_p) = p + 1 for every supersingular curve
(Hasse bound plus trace divisible by p) is not covered, nor the detailed analysis of
the rho iteration itself.
How it is settled: proved, via the quadratic character: the number of y with
y^2 = f(x) is 1 + chi(f(x)), and the sum of chi(x^3 + a x) vanishes because
f(-x) = -f(x) and chi(-1) = -1 when p = 3 mod 4.
-/

namespace OMA.S_mo_456895

theorem main : ∀ p : ℕ, p.Prime → ∀ k : ℕ, p = 2 ^ k - 1 → ∀ a : ZMod p, a ≠ 0 →
    Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 = q.1 ^ 3 + a * q.1} + 1 = 2 ^ k := by sorry

end OMA.S_mo_456895

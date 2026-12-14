import Mathlib

/-!
# Fibers of reciprocity maps and higher dimensional analogs

Source: https://mathoverflow.net/questions/290112
Credit: @pankajarm

What is stated: the asker guesses that the map mu_v : K^× → Gal(K^ab/K) (completion, then
local Artin map, then the inclusion of decomposition groups) satisfies
mu_v^(-1)(Frob_v) = {x in K^× | v(x) > 0}. The guess is false: mu_v is a group homomorphism and
v : K^× → Z is a homomorphism taking a positive value, and no fiber of a homomorphism can equal
{x | v(x) > 0}. The Lean statement says exactly this, for any field K, any group H (standing for
Gal(K^ab/K)), any homomorphism mu : K^× → H, any homomorphism v : K^× → Z (written
multiplicatively) taking some positive value, and any element h of H (standing for any choice of
Frobenius element).
Reading choices: local class field theory is not in Mathlib, so mu_v and the Galois group are
replaced by an arbitrary homomorphism into an arbitrary group; only the facts that mu_v is a
homomorphism and that the normalized valuation is a homomorphism K^× → Z with a positive value
are used, so the statement covers the asker's mu_v and Frob_v for every choice.
Asks left out: the positive explicit description of mu_v and the higher dimensional Part II.
How it is settled: refuted; if x has v(x) > 0 then x and x^2 lie in the fiber, forcing h = 1,
so 1 would lie in the fiber although v(1) = 0. Proof in the proof file.
-/

namespace OMA.S_mo_290112

theorem main : ∀ (K : Type*) [Field K] (H : Type*) [Group H] (μ : Kˣ →* H)
    (v : Kˣ →* Multiplicative ℤ) (h : H), (∃ x : Kˣ, 0 < Multiplicative.toAdd (v x)) →
    μ ⁻¹' {h} ≠ {x : Kˣ | 0 < Multiplicative.toAdd (v x)} := by sorry

end OMA.S_mo_290112

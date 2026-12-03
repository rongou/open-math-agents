import Mathlib

namespace OMA.S_mo_53075

open scoped BigOperators NumberField

/-- Returns digit `i` in the base-`p` expansion of the least nonnegative residue of `a`
modulo `k`. -/
def digit (k p : ℕ) (a : ℤ) (i : ℕ) : ℕ :=
  (a % (k : ℤ)).toNat / p ^ i % p

/-- The MathOverflow claim uses the digits of the residue of `a` modulo `k` and the unsigned
Gauss sum. The surjective reduction map with kernel `P` presents the residue field
of `P`. The character takes the specified root-of-unity value on nonzero residues,
and its powers are extended by zero at zero. The digit factorials are units at `Q`,
so the congruence is stated after clearing the denominator.
See https://mathoverflow.net/questions/53075. -/
theorem main : ∀ (k p : ℕ) (hk : 1 < k) (hp : p.Prime) (hpk : ¬ p ∣ k)
    (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsScalarTower ℚ K M]
    [IsCyclotomicExtension {k} ℚ K] [IsCyclotomicExtension {p} K M]
    (ζ : M) (hζ : IsPrimitiveRoot ζ p)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hpP : (p : 𝓞 K) ∈ P)
    (Q : Ideal (𝓞 M)) (hQ : Q.IsPrime)
    (hQP : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = P)
    (F : Type) [Field F] [Fintype F] [Algebra (ZMod p) F]
    (reduce : (𝓞 K) →+* F) (hreduce : Function.Surjective reduce)
    (hker : RingHom.ker reduce = P)
    (χ : F → 𝓞 K)
    (hχ : ∀ x ≠ 0, χ x ^ k = 1 ∧
      reduce (χ x) = x ^ ((p ^ orderOf (p : ZMod k) - 1) / k))
    (a : ℤ),
    let r := orderOf (p : ZMod k)
    let s := ∑ i ∈ Finset.range r, digit k p a i
    let t := ∏ i ∈ Finset.range r, (digit k p a i).factorial
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : DecidableEq F := Classical.decEq F
    let z := hζ.toInteger
    let G := ∑ x : F, if x = 0 then 0 else
      algebraMap (𝓞 K) (𝓞 M) (χ x ^ (((-a) % (k : ℤ)).toNat)) *
        z ^ (Algebra.trace (ZMod p) F x).val
    (t : 𝓞 M) * G - (z - 1) ^ s ∈ Q ^ (s + 1) := by sorry

end OMA.S_mo_53075

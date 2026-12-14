import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_273759

/--
Combinatorial and arithmetic data of a faithful orientation-preserving cyclic
action `ℤ/nℤ ↷ S_g` on a closed orientable surface of genus `g`:
- `h` is the genus of the quotient orbifold `S_g / (ℤ/nℤ)`;
- `k` is the number of branch points, with branch orders `m i ≥ 2` dividing `n`;
- `a i` are the local monodromy residues in `ℤ/nℤ`, of exact order `m i`
  (`Nat.gcd (a i) n = n / m i`), summing to `0 (mod n)`, and generating `ℤ/nℤ`
  when `h = 0` (the Harvey-Wiman admissibility conditions);
- `hrh` is the denominator-cleared Riemann-Hurwitz formula
  `2g - 2 = n (2h - 2 + ∑ (1 - 1/m_i))`.
-/
structure CyclicOrbifoldCover (g n : ℕ) where
  h : ℕ
  k : ℕ
  m : Fin k → ℕ
  a : Fin k → ℕ
  hm_ge : ∀ i : Fin k, 2 ≤ m i
  hm_dvd : ∀ i : Fin k, m i ∣ n
  ha_gcd : ∀ i : Fin k, Nat.gcd (a i) n = n / m i
  ha_sum : n ∣ ∑ i : Fin k, a i
  ha_gen : h = 0 → ∃ c : Fin k → ℤ, (n : ℤ) ∣ (∑ i : Fin k, c i * (a i : ℤ)) - 1
  hrh : 2 * g + 2 * n + ∑ i : Fin k, (n / m i) = 2 + 2 * n * h + n * k

/-- A group is torsion-free if no non-identity element has finite positive order. -/
def IsTorsionFree (G : Type) [Group G] : Prop :=
  ∀ (x : G) (n : ℕ), 1 ≤ n → x ^ n = 1 → x = 1

/-- An orientation-preserving `2 × 2` orthogonal (rotation) matrix `[[c, -s], [s, c]]`. -/
def IsRotationMatrix {K : Type} [Field K] (c s : K) : Prop :=
  c * c + s * s = 1

/-- Action of `[[c, -s], [s, c]]` fixing a tangent vector `(v₁, v₂)`. -/
def FixesTangentVector {K : Type} [Field K] (c s v₁ v₂ : K) : Prop :=
  c * v₁ - s * v₂ = v₁ ∧ s * v₁ + c * v₂ = v₂

/--
MathOverflow 273759 (Maximum order of finite-order elements in the mapping class group):

1. Closed orientable surface `S_g` (`g ≥ 2`, `b = 0`):
   - Wiman upper bound: every faithful orientation-preserving cyclic action `ℤ/nℤ ↷ S_g`
     (hence every finite-order element of `Mod(S_g)` via Nielsen realization) satisfies
     `n ≤ 4g + 2`.
   - Sharpness: for every `g ≥ 2`, the order `n = 4g + 2` is realized by the cyclic
     orbifold cover with quotient genus `h = 0` and branch signature `(2, 2g + 1, 4g + 2)`.
2. Pointwise-fixed boundary components (`b > 0`):
   - Any orientation-preserving linear isometry of the tangent plane at a boundary point
     fixing a nonzero boundary-tangent vector is the identity (`c = 1, s = 0`), reflecting
     why `Mod(S_{g,b})` is torsion-free when `b > 0`.
3. Punctures (`b = 0, p ≥ 0`):
   - Under any group homomorphism `φ : G →* H` with torsion-free kernel (such as the
     puncture-forgetting map `Mod(S_{g,0,p}) → Mod(S_g)` for `g ≥ 2`), every finite-order
     element satisfies `x ^ n = 1 ↔ (φ x) ^ n = 1` for all `n ≥ 1`, so finite orders are preserved
     (and if `H` is torsion-free then so is `G`).
-/
theorem main :
    (∀ (g n : ℕ), 2 ≤ g → 1 ≤ n → CyclicOrbifoldCover g n → n ≤ 4 * g + 2) ∧
    (∀ g : ℕ, 2 ≤ g → Nonempty (CyclicOrbifoldCover g (4 * g + 2))) ∧
    (∀ {K : Type} [Field K] [CharZero K] (c s v₁ v₂ : K),
      IsRotationMatrix c s → (v₁ ≠ 0 ∨ v₂ ≠ 0) →
      FixesTangentVector c s v₁ v₂ → c = 1 ∧ s = 0) ∧
    (∀ {G H : Type} [Group G] [Group H] (φ : G →* H),
      (∀ (x : G) (n : ℕ), φ x = 1 → 1 ≤ n → x ^ n = 1 → x = 1) →
      (∀ (x : G), (∃ m : ℕ, 1 ≤ m ∧ x ^ m = 1) →
        ∀ n : ℕ, 1 ≤ n → (x ^ n = 1 ↔ (φ x) ^ n = 1)) ∧
      (IsTorsionFree H → IsTorsionFree G)) := by
  sorry

end OMA.S_mo_273759

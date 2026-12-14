import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

namespace OMA.S_mo_244262

/-- Two-variable Schur polynomial `s_{(a, b)}(x1, x2)` for a partition `(a, b)` with `a >= b`,
representing the relative Schubert class `[X_{(a, b)}]` in the cohomology of the Grassmann
bundle `G_2(E_C)` in terms of the Chern roots `x1, x2` of the dual tautological subbundle `S^*`. -/
def schur2 {R : Type*} [CommRing R] (a b : Nat) (x1 x2 : R) : R :=
  (x1 * x2) ^ b * ∑ j : Fin (a - b + 1), x1 ^ (j : Nat) * x2 ^ (a - b - (j : Nat))

/-- The `k`-th elementary symmetric polynomial `e_k(z_0^2, ..., z_{n-1}^2)` in the squared
symplectic Chern roots of a rank-`n` quaternionic vector bundle `E`. -/
def elemSymSq {R : Type*} [CommRing R] : (n : Nat) → (Fin n → R) → Nat → R
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 1
  | n + 1, z, k + 1 =>
      elemSymSq n (fun i => z i.castSucc) (k + 1) +
        (z (Fin.last n)) ^ 2 * elemSymSq n (fun i => z i.castSucc) k

/-- The even Chern class `c_{2k}(E_C) = (-1)^k e_k(z_0^2, ..., z_{n-1}^2)` of the underlying
rank-`2n` complex vector bundle `E_C` of a rank-`n` quaternionic bundle `E`
(all odd Chern classes vanish since `E_C` is isomorphic to its complex conjugate). -/
def sympChern {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (k : Nat) : R :=
  (-1 : R) ^ k * elemSymSq n z k

/-- Closed-form Schubert-basis expansion of the fundamental class `[HP(E)]` of the quaternionic
projective bundle `HP(E)` inside the complex Grassmann bundle `G_2(E_C)`:
`[HP(E)] = (-1)^(n-1) * sum_{k=0}^{n-1} c_{2k}(E_C) * sum_{b=0}^{n-1-k} (-1)^b s_{(2(n-1-k)-b, b)}(S^*)`.
Every partition `(2(n-1-k)-b, b)` lies in the `2 x (2n-2)` Grassmannian box, and all odd-codimension
Schubert coefficients vanish. -/
def hpClass {R : Type*} [CommRing R] (n : Nat) (z : Fin n → R) (x1 x2 : R) : R :=
  (-1 : R) ^ (n - 1) * ∑ k : Fin n,
    sympChern n z (k : Nat) * ∑ b : Fin (n - (k : Nat)),
      (-1 : R) ^ (b : Nat) * schur2 (2 * (n - 1 - (k : Nat)) - (b : Nat)) (b : Nat) x1 x2

/-- The `2n` complex Chern roots `(z_0, -z_0, ..., z_{n-1}, -z_{n-1})` of `E_C`, indexed by
`Fin n × Bool` (`false` for `+z_r`, `true` for `-z_r`). -/
def pairedRoot {R : Type*} [CommRing R] {n : Nat} (z : Fin n → R) (p : Fin n × Bool) : R :=
  if p.2 then -z p.1 else z p.1

/-- Strict linear order on `Fin n × Bool` indexing the `C(2n, 2)` torus fixed points of `G_2(E_C)`.
The `n` pairs `(r, false) < (r, true)` are the quaternionic line fixed points in `HP(E)`. -/
def pairLt {n : Nat} (p q : Fin n × Bool) : Bool :=
  decide (p.1 < q.1) || (decide (p.1 = q.1) && !p.2 && q.2)

/-- Atiyah-Bott equivariant Gysin pushforward along `G_2(E_C) -> X`. -/
def grassmannPushforward {K : Type*} [Field K] {n : Nat} (z : Fin n → K) (g : K → K → K) : K :=
  ∑ p : Fin n × Bool, ∑ q : Fin n × Bool,
    if pairLt p q then
      g (-pairedRoot z p) (-pairedRoot z q) /
        ∏ k : Fin n × Bool,
          if k = p ∨ k = q then 1
          else (pairedRoot z k - pairedRoot z p) * (pairedRoot z k - pairedRoot z q)
    else 0

/-- Atiyah-Bott equivariant Gysin pushforward along `HP(E) -> X`. -/
def hpPushforward {K : Type*} [Field K] {n : Nat} (z : Fin n → K) (f : K → K → K) : K :=
  ∑ r : Fin n,
    f (-z r) (z r) /
      ∏ s : Fin n, if s = r then 1 else ((z s) ^ 2 - (z r) ^ 2)

/-- Complete characterization of the fundamental class `[HP(E)]` in the Schubert basis of the
complex Grassmann bundle `G_2(E_C)` for every rank `n >= 1`:
1. Divided-difference identity relating the alternating Schubert expansion `hpClass` to the
   symplectic Chern polynomial `F(T) = prod_s (z_s^2 - T)`.
2. Atiyah-Bott equivariant localization: `hpClass` equals the normal Euler class
   `prod_{s != r} (z_s^2 - z_r^2)` at each quaternionic fixed point and vanishes at every
   non-quaternionic 2-plane fixed point.
3. Equivariant Gysin pushforward / projection formula: `pi_*([HP(E)] * f) = (pi_HP)_*(iota^* f)`.
4. Explicit `n = 2` Schubert expansion resolving the missing coefficients: the coefficient of
   `[X_{(1)}]` is `0` and the coefficient of `[X_empty]` is `-c_2(E_C)` (with integral orientation
   signs `-s_{(2)} + s_{(1,1)}` on the middle-dimensional terms, reducing mod 2 to `+s_{(2)} + s_{(1,1)}`).
5. Uniqueness of the `n = 2` Schubert coefficients from equivariant localization. -/
theorem main :
    (∀ (R : Type) [CommRing R] (n : Nat), 1 ≤ n → ∀ (z : Fin n → R) (x1 x2 : R),
      (x1 ^ 2 - x2 ^ 2) * hpClass n z x1 x2 =
        -((∏ s : Fin n, ((z s) ^ 2 - x1 ^ 2)) - (∏ s : Fin n, ((z s) ^ 2 - x2 ^ 2)))) ∧
    (∀ (R : Type) [CommRing R] (n : Nat), 1 ≤ n → ∀ (z : Fin n → R) (r : Fin n),
      hpClass n z (-z r) (z r) =
        ∏ s : Fin n, if s = r then 1 else ((z s) ^ 2 - (z r) ^ 2)) ∧
    (∀ (K : Type) [Field K] (n : Nat), 1 ≤ n → ∀ (z : Fin n → K) (p q : Fin n × Bool),
      p.1 ≠ q.1 → (z p.1) ^ 2 ≠ (z q.1) ^ 2 →
      hpClass n z (-pairedRoot z p) (-pairedRoot z q) = 0) ∧
    (∀ (K : Type) [Field K] (n : Nat), 1 ≤ n → ∀ (z : Fin n → K),
      (∀ r s : Fin n, r ≠ s → (z r) ^ 2 ≠ (z s) ^ 2) →
      ∀ (f : K → K → K),
        grassmannPushforward z (fun x1 x2 => hpClass n z x1 x2 * f x1 x2) =
          hpPushforward z f) ∧
    (∀ (R : Type) [CommRing R] (z : Fin 2 → R) (x1 x2 : R),
      hpClass 2 z x1 x2 =
        -schur2 2 0 x1 x2 + schur2 1 1 x1 x2 + 0 * schur2 1 0 x1 x2 -
          sympChern 2 z 1 * schur2 0 0 x1 x2 ∧
      sympChern 2 z 1 = -((z 0) ^ 2 + (z 1) ^ 2)) ∧
    (∀ (K : Type) [Field K] (z : Fin 2 → K),
      (2 : K) ≠ 0 → z 0 ≠ 0 → z 1 ≠ 0 → (z 0) ^ 2 ≠ (z 1) ^ 2 →
      ∀ (a2 a11 a1 a0 : K),
        (∀ p q : Fin 2 × Bool, pairLt p q = true →
          a2 * schur2 2 0 (-pairedRoot z p) (-pairedRoot z q) +
          a11 * schur2 1 1 (-pairedRoot z p) (-pairedRoot z q) +
          a1 * schur2 1 0 (-pairedRoot z p) (-pairedRoot z q) +
          a0 * schur2 0 0 (-pairedRoot z p) (-pairedRoot z q) =
          hpClass 2 z (-pairedRoot z p) (-pairedRoot z q)) →
        a2 = -1 ∧ a11 = 1 ∧ a1 = 0 ∧ a0 = -sympChern 2 z 1) := by
  sorry

end OMA.S_mo_244262

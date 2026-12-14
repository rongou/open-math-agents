import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Evaluations of Kazhdan-Lusztig polynomials at q = -1 and q = 1 (mo-433731)

We formalize the exact theory of Kazhdan-Lusztig R-polynomials and P-polynomials
on Coxeter-Bruhat posets and on all symmetric groups S_n (n : ℕ), together with
their evaluations at q = 1 and q = -1:

1. General Coxeter-Bruhat systems (W, ≤, ℓ, R, P):
   - Uniqueness of Kazhdan-Lusztig polynomials P_{x,y}(q) ∈ ℤ[q] from the
     defining recurrence q^{ℓ(y)-ℓ(x)} P_{x,y}(q^{-1}) = ∑_{x≤z≤y} R_{x,z}(q) P_{z,y}(q)
     and degree bound deg P_{x,y} ≤ (ℓ(y)-ℓ(x)-1)/2 for x < y.
   - Exact q = -1 recurrence and parity dichotomy:
     ((-1)^{ℓ(y)-ℓ(x)} - 1) P_{x,y}(-1) = ∑_{x<z≤y} R_{x,z}(-1) P_{z,y}(-1),
     giving vanishing on even-length intervals and -2 P_{x,y}(-1) = ∑_{x<z≤y} R_{x,z}(-1) P_{z,y}(-1)
     on odd-length intervals.
   - Exact parity congruence P_{x,y}(1) - P_{x,y}(-1) = 2 ∑_{k odd} [q^k] P_{x,y}(q),
     and under nonnegativity of coefficients with P_{x,y}(0) = 1:
     (a) rational smoothness criterion at q = 1: P_{x,y}(1) ≥ 1 with P_{x,y}(1) = 1 ↔ P_{x,y} = 1;
     (b) even-degree criterion at q = -1: |P_{x,y}(-1)| ≤ P_{x,y}(1) with
         P_{x,y}(-1) = P_{x,y}(1) ↔ all odd-degree coefficients of P_{x,y} vanish.

2. Complete constructive realization for every symmetric group S_n = Equiv.Perm (Fin n)
   with exact Coxeter length ℓ(w) = |{(i,j) | i < j ∧ w i > w j}| and exact Bruhat order
   x ≤ y ↔ ∀ i j, |{a ≤ i | x a ≥ j}| ≤ |{a ≤ i | y a ≥ j}|:
   - Existence of R_{x,y}(q) and P_{x,y}(q) satisfying the exact Coxeter right-descent
     recurrence for every simple reflection s_k = swap(k, k+1), R-palindromy,
     exact q = 1 evaluation R_{x,y}(1) = δ_{x,y}, exact R-inversion
     ∑_{x≤z≤y} (-1)^{ℓ(z)-ℓ(x)} (R_{x,z} * R_{z,y}) = δ_{x,y}, and the exact
     Kazhdan-Lusztig defining equations for P_{x,y}(q).
   - Longest-element evaluation theorem for all n : ℕ: for w_0(i) = n - 1 - i and
     all x ∈ S_n, P_{x,w_0}(q) = 1, hence P_{x,w_0}(1) = 1 and P_{x,w_0}(-1) = 1.
   - Exact sign trichotomy of P_{x,y}(-1) in symmetric groups:
     P_{x,y}(-1) = +1 > 0 (e.g. w_0 in every S_n),
     P_{x,y}(-1) = 0 with P_{x,y}(1) = 2 (in S_4, e ≤ 3412, P = 1 + q), and
     P_{x,y}(-1) = -1 < 0 with P_{x,y}(1) = 3 (in S_5, 13425 ≤ 34512, P = 1 + 2q).
-/

namespace OMA.S_mo_433731

theorem main :
    -- Part 1: General Coxeter-Bruhat Kazhdan-Lusztig evaluations at q = 1 and q = -1
    (∀ (W : Type) [Fintype W] [DecidableEq W]
       (le : W → W → Prop) [DecidableRel le] (len : W → ℕ)
       (_hle_refl : ∀ x, le x x)
       (_hlen_lt : ∀ x y, le x y → x ≠ y → len x < len y)
       (R P : W → W → ℕ → ℤ)
       (_hR_diag : ∀ x k, R x x k = if k = 0 then 1 else 0)
       (_hR_deg : ∀ x y, le x y → ∀ k, len y - len x < k → R x y k = 0)
       (_hP_diag : ∀ x k, P x x k = if k = 0 then 1 else 0)
       (_hP_zero : ∀ x y, ¬ le x y → ∀ k, P x y k = 0)
       (_hP_deg : ∀ x y, le x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P x y k = 0)
       (_hP_kl : ∀ x y, le x y → ∀ k, k ≤ len y - len x →
         P x y (len y - len x - k) =
           ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
             ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)),
      -- 1a. Uniqueness of P from the Kazhdan-Lusztig defining equations
      (∀ P' : W → W → ℕ → ℤ,
        (∀ x k, P' x x k = if k = 0 then 1 else 0) →
        (∀ x y, ¬ le x y → ∀ k, P' x y k = 0) →
        (∀ x y, le x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P' x y k = 0) →
        (∀ x y, le x y → ∀ k, k ≤ len y - len x →
          P' x y (len y - len x - k) =
            ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y),
              ∑ i ∈ Finset.range (k + 1), R x z i * P' z y (k - i)) →
        P' = P) ∧
      -- 1b. Exact q = -1 recurrence and even/odd-length dichotomy
      (∀ x y, le x y →
        let d := len y - len x
        let evalP := fun u v (q : ℤ) => ∑ k ∈ Finset.range (len v - len u + 1), P u v k * q ^ k
        let evalR := fun u v (q : ℤ) => ∑ k ∈ Finset.range (len v - len u + 1), R u v k * q ^ k
        ((-1 : ℤ) ^ d - 1) * evalP x y (-1) =
          ∑ z ∈ Finset.univ.filter (fun z => le x z ∧ le z y ∧ z ≠ x),
            evalR x z (-1) * evalP z y (-1)) ∧
      -- 1c. Parity congruence and nonnegative-coefficient criteria at q = 1 and q = -1
      (∀ x y, le x y →
        let d := len y - len x
        let P1 := ∑ k ∈ Finset.range (d + 1), P x y k
        let Pm1 := ∑ k ∈ Finset.range (d + 1), P x y k * (-1 : ℤ) ^ k
        P1 - Pm1 = 2 * ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k % 2 = 1), P x y k ∧
        (P x y 0 = 1 → (∀ k, 0 ≤ P x y k) →
          1 ≤ P1 ∧
          (P1 = 1 ↔ ∀ k, 0 < k → P x y k = 0) ∧
          -P1 ≤ Pm1 ∧ Pm1 ≤ P1 ∧
          (Pm1 = P1 ↔ ∀ k, k % 2 = 1 → P x y k = 0)))) ∧
    -- Part 2: Complete constructive Kazhdan-Lusztig theory for all symmetric groups S_n
    (∀ n : ℕ,
      let len : Equiv.Perm (Fin n) → ℕ := fun w =>
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1)).card
      let bruhat : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop := fun x y =>
        ∀ i j : Fin n,
          (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ x a)).card ≤
          (Finset.univ.filter (fun a : Fin n => a ≤ i ∧ j ≤ y a)).card
      ∃ (R P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℕ → ℤ),
        -- 2a. Exact R-polynomial axioms and Coxeter right-descent recurrence
        (∀ x k, R x x k = if k = 0 then 1 else 0) ∧
        (∀ x y, ¬ bruhat x y → ∀ k, R x y k = 0) ∧
        (∀ x y, bruhat x y → ∀ k, len y - len x < k → R x y k = 0) ∧
        (∀ (x y : Equiv.Perm (Fin n)) (k : ℕ) (hk : k + 1 < n),
          let s : Equiv.Perm (Fin n) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩
          y ⟨k + 1, hk⟩ < y ⟨k, by omega⟩ →
          ∀ d : ℕ,
            R x y d =
              if x ⟨k + 1, hk⟩ < x ⟨k, by omega⟩ then
                R (x * s) (y * s) d
              else
                (if d = 0 then 0 else R (x * s) (y * s) (d - 1)) +
                (if d = 0 then 0 else R x (y * s) (d - 1)) - R x (y * s) d) ∧
        -- 2b. Exact q = 1 evaluation, palindromy, and R-inversion
        (∀ x y, bruhat x y →
          (∑ k ∈ Finset.range (len y - len x + 1), R x y k) = if x = y then 1 else 0) ∧
        (∀ x y, bruhat x y → ∀ k, k ≤ len y - len x →
          R x y (len y - len x - k) = (-1 : ℤ) ^ (len y - len x) * R x y k) ∧
        (∀ x y, bruhat x y → ∀ d, d ≤ len y - len x →
          (∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
            (-1 : ℤ) ^ (len z - len x) * ∑ i ∈ Finset.range (d + 1), R x z i * R z y (d - i)) =
            if x = y ∧ d = 0 then 1 else 0) ∧
        -- 2c. Exact Kazhdan-Lusztig P-polynomial defining equations
        (∀ x k, P x x k = if k = 0 then 1 else 0) ∧
        (∀ x y, ¬ bruhat x y → ∀ k, P x y k = 0) ∧
        (∀ x y, bruhat x y → x ≠ y → ∀ k, len y - len x ≤ 2 * k → P x y k = 0) ∧
        (∀ x y, bruhat x y → ∀ k, k ≤ len y - len x →
          P x y (len y - len x - k) =
            ∑ z ∈ Finset.univ.filter (fun z => bruhat x z ∧ bruhat z y),
              ∑ i ∈ Finset.range (k + 1), R x z i * P z y (k - i)) ∧
        -- 2d. Longest-element evaluation theorem for all n: P_{x, w_0}(1) = P_{x, w_0}(-1) = 1
        (∀ x : Equiv.Perm (Fin n),
          let w0 : Equiv.Perm (Fin n) :=
            { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
              invFun := fun i => ⟨n - 1 - i.val, by omega⟩
              left_inv := fun i => Fin.ext (by dsimp only; omega)
              right_inv := fun i => Fin.ext (by dsimp only; omega) }
          bruhat x w0 ∧
          (∀ k, P x w0 k = if k = 0 then 1 else 0) ∧
          (∑ k ∈ Finset.range (len w0 - len x + 1), P x w0 k) = 1 ∧
          (∑ k ∈ Finset.range (len w0 - len x + 1), P x w0 k * (-1 : ℤ) ^ k) = 1) ∧
        -- 2e. Exact sign trichotomy witnesses: P_{x,y}(-1) = 0 in S_4 and P_{x,y}(-1) = -1 in S_5
        (n = 4 → ∃ x y : Equiv.Perm (Fin n), bruhat x y ∧
          (∑ k ∈ Finset.range (len y - len x + 1), P x y k) = 2 ∧
          (∑ k ∈ Finset.range (len y - len x + 1), P x y k * (-1 : ℤ) ^ k) = 0) ∧
        (n = 5 → ∃ x y : Equiv.Perm (Fin n), bruhat x y ∧
          (∑ k ∈ Finset.range (len y - len x + 1), P x y k) = 3 ∧
          (∑ k ∈ Finset.range (len y - len x + 1), P x y k * (-1 : ℤ) ^ k) = -1)) := by
  sorry

end OMA.S_mo_433731

import Mathlib.Algebra.BigOperators.Fin

/-!
# First-principles derivation of the Beauville-Bogomolov-Fujiki pairing on `S^[n]`

Formalization of `mo-301151`: for a projective K3 surface `S` and `n ≥ 1`, let
`S^[n]` be the Hilbert scheme of `n` points on `S`, with Picard group
`Pic(S^[n]) ≅ Pic(S) ⊕ ℤ · δ` (`δ = E / 2`, where `E` is the exceptional
divisor of the Hilbert-Chow morphism `S^[n] → S^(n)`).

Rather than postulating a formula for the Beauville-Bogomolov-Fujiki (BBF)
pairing `q`, we derive the exact relation `q(L_n, L_n') = L · L'` and the
orthogonality `q(L_n, E) = q(L_n, δ) = 0` from first principles:
1. **Truncated cohomology ring of `S^n`**: working in
   `ℤ[x_1, ..., x_n] / (x_1^3, ..., x_n^3)` (modeled on `(Fin n → Fin 3) → ℤ`),
   we prove the exact multinomial formula for `(∑ i, x_i)^k` and deduce that
   the top-degree coefficient of `x_1^2 ⋯ x_n^2` in `(∑ i, x_i)^{2n}` equals
   `n! · (2n - 1)!! = (2n)! / 2^n`.
2. **Exact agreement `q(L_n, L_n') = L · L'` from `S^n → S^(n)` and the Fujiki
   relation**: for any symmetric bilinear intersection pairing `I` on `Pic(S)`
   and any symmetric bilinear form `q` on `Pic(S)` satisfying the descended
   Fujiki top-intersection identity
   `n! · (2n - 1)!! · q(L, L)^n = [x_1^2 ⋯ x_n^2](∑ x_i)^{2n} · I(L, L)^n`
   and positive on a single ample class `H` (`I H H > 0`, `q H H > 0`), we
   prove that necessarily `q(L, L') = I(L, L')` for all `L, L' ∈ Pic(S)`.
3. **Orthogonality `q(L_n, E) = 0` and `q(L_n, δ) = 0` via Fujiki polarization**:
   expanding `(q(α, α) t² + 2 q(α, E) t + q(E, E))^n` via `quadPow`, we prove
   that the `t^{2n-1}`-coefficient equals `2n · q(α, α)^{n-1} · q(α, E)`; hence
   the geometric vanishing `∫_{S^[n]} L_n^{2n-1} · E = 0` for all `L ∈ Pic(S)`
   (together with `q(H_n, H_n) > 0` for an ample class `H`) forces
   `q(L_n, E) = 0` and `q(L_n, δ) = 0` for every `L ∈ Pic(S)` (even isotropic `L`).
-/

namespace OMA.S_mo_301151

open scoped BigOperators

/-- Predicate that a `ℤ`-valued pairing on an additive abelian group is symmetric
and additive in its first (hence both) arguments. -/
def IsSymmBilinear {P : Type} [AddCommGroup P] (B : P → P → ℤ) : Prop :=
  (∀ x y, B x y = B y x) ∧
  (∀ x y z, B (x + y) z = B x z + B y z)

/-- Standard factorial `n!`. -/
def natFact : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Fujiki constant `c_{S^[n]} = (2n - 1)!! = 1 · 3 · 5 · ... · (2n - 1)`. -/
def fujikiConst : ℕ → ℕ
  | 0 => 1
  | n + 1 => (2 * n + 1) * fujikiConst n

/-- Total degree `∑ i, e i` of a multi-exponent `e : Fin n → Fin 3`. -/
def degExp {n : ℕ} (e : Fin n → Fin 3) : ℕ :=
  ∑ i : Fin n, (e i).1

/-- Product of factorials `∏ i, (e i)!` for a multi-exponent `e : Fin n → Fin 3`. -/
def denomFact {n : ℕ} (e : Fin n → Fin 3) : ℕ :=
  ∏ i : Fin n, natFact (e i).1

/-- Top-degree multi-exponent `(2, 2, ..., 2)` corresponding to `x_1^2 ⋯ x_n^2`. -/
def topExp (n : ℕ) : Fin n → Fin 3 :=
  fun _ => ⟨2, by omega⟩

/-- Multiplication by `x_i` in the truncated polynomial ring
`ℤ[x_1, ..., x_n] / (x_1^3, ..., x_n^3)`. -/
def mulVar {n : ℕ} (i : Fin n) (f : (Fin n → Fin 3) → ℤ) : (Fin n → Fin 3) → ℤ :=
  fun e =>
    if (e i).1 = 0 then 0
    else f (fun j => if j = i then ⟨(e i).1 - 1, by omega⟩ else e j)

/-- Multiplication by the symmetric sum `∑ i, x_i` in
`ℤ[x_1, ..., x_n] / (x_1^3, ..., x_n^3)`. -/
def mulSymSum {n : ℕ} (f : (Fin n → Fin 3) → ℤ) : (Fin n → Fin 3) → ℤ :=
  fun e => ∑ i : Fin n, mulVar i f e

/-- The `k`-th power `(∑ i, x_i)^k` in `ℤ[x_1, ..., x_n] / (x_1^3, ..., x_n^3)`. -/
def symSumPow (n : ℕ) : ℕ → ((Fin n → Fin 3) → ℤ)
  | 0 => fun e => if ∀ i, e i = 0 then 1 else 0
  | k + 1 => mulSymSum (symSumPow n k)

/-- Multiplication of a polynomial `p : ℕ → ℤ` by `A t² + 2 B t + C`. -/
def mulQuad (A B C : ℤ) (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => C * p 0
  | 1 => 2 * B * p 0 + C * p 1
  | d + 2 => A * p d + 2 * B * p (d + 1) + C * p (d + 2)

/-- Coefficient sequence of `(A t² + 2 B t + C)^n`. -/
def quadPow (A B C : ℤ) : ℕ → (ℕ → ℤ)
  | 0 => fun d => if d = 0 then 1 else 0
  | n + 1 => mulQuad A B C (quadPow A B C n)

theorem main :
    (∀ (n k : ℕ) (e : Fin n → Fin 3),
      (denomFact e : ℤ) * symSumPow n k e = if degExp e = k then (natFact k : ℤ) else 0) ∧
    (∀ (n : ℕ),
      2 ^ n * natFact n * fujikiConst n = natFact (2 * n) ∧
      symSumPow n (2 * n) (topExp n) = (natFact n : ℤ) * (fujikiConst n : ℤ)) ∧
    (∀ {P : Type} [AddCommGroup P] (n : ℕ), 1 ≤ n → ∀ (I q : P → P → ℤ),
      IsSymmBilinear I → IsSymmBilinear q →
      (∀ L : P, (natFact n : ℤ) * ((fujikiConst n : ℤ) * (q L L) ^ n) =
        symSumPow n (2 * n) (topExp n) * (I L L) ^ n) →
      (∃ H : P, 0 < I H H ∧ 0 < q H H) →
      ∀ L L' : P, q L L' = I L L') ∧
    ((∀ (n : ℕ) (A B C : ℤ),
        quadPow A B C n (2 * n) = A ^ n ∧
        (1 ≤ n → quadPow A B C n (2 * n - 1) = 2 * (n : ℤ) * A ^ (n - 1) * B)) ∧
      (∀ {P Q : Type} [AddCommGroup P] [AddCommGroup Q] (n : ℕ), 1 ≤ n →
        ∀ (ι : P → Q) (q : Q → Q → ℤ) (E δ : Q),
        (∀ x y, ι (x + y) = ι x + ι y) →
        E = δ + δ →
        IsSymmBilinear q →
        (∃ H : P, 0 < q (ι H) (ι H)) →
        (∀ L : P, (fujikiConst n : ℤ) *
          quadPow (q (ι L) (ι L)) (q (ι L) E) (q E E) n (2 * n - 1) = 0) →
        ∀ L : P, q (ι L) E = 0 ∧ q (ι L) δ = 0)) := by
  sorry

end OMA.S_mo_301151

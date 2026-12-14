import Mathlib.Algebra.Ring.Int.Defs

/-!
# Algorithmic Basis Construction for Root Spaces of Symmetric Kac–Moody Algebras (`mo-352072`)

Given a symmetric (Borcherds–)Kac–Moody generalized Cartan matrix `A : Fin n → Fin n → k`,
how does one algorithmically extract a basis of a positive root space `g_α` from right-normed
iterated brackets `[e_{i₁}, [e_{i₂}, […, e_{i_N}]]]`?

By Kac's Theorem 1.2 and the Gabber–Kac radical theorem, `n_+(A) = ñ_+ / r_+` where `r_+` is
the radical of the contravariant (Shapovalov) bilinear form `B_A` computed **purely recursively**
from the Chevalley–Weyl lowering operators `D_j(x) = [f_j, x]` without imposing Serre relations:
- `D_j([e_i, e_m]) = -δ_{ji} A_{im} e_m + δ_{jm} A_{mi} e_i`,
- `D_j([e_i, y]) = -δ_{ji} ⟨α_i, wt(y)⟩ y + [e_i, D_j(y)]` for `len(y) ≥ 2`,
- `B_A([e_i, u], w) = B_A(u, D_i(w))`, with base `B_A(e_i, e_j) = δ_{ij}`.

This file formalizes from first principles over any commutative ring `k`:
1. **Recursive Radical / Kernel Criterion**: A combination `x` of words of length `≥ 2` lies in
   the Shapovalov radical `ker(B_A)` if and only if `D_j(x) ∈ ker(B_A)` for every `j : Fin n`.
2. **Gram-Matrix Linear Independence Certificate**: If a candidate list `w₀, …, w_{d-1}` has
   nondegenerate Gram matrix `G_{rs} = B_A(w_r, w_s)` (`∀ c, (∀ s, ∑ c_r G_{sr} = 0) → c = 0`),
   then the candidates are linearly independent modulo `ker(B_A)`.
3. **Automatic Vanishing of Antisymmetry & All Serre Relations**: For every `i`, `[e_i, e_i]`
   and all `ad(e_i)^{r+1}(e_i)` lie in `ker(B_A)`; for every symmetric `A` with `A i i = 2` and
   `A i j = -(m : k)` (`i ≠ j`), the exact lowering identity
   `D_i(ad(e_i)^r(e_j)) = r (m + 1 - r) ad(e_i)^{r-1}(e_j)` holds for all `1 ≤ r ≤ m + 1`,
   and the Serre element `ad(e_i)^{m+1}(e_j)` lies in `ker(B_A)`.
4. **Explicit Algorithmic Basis Extraction on `sl₃`, Affine `A₁^(1)`, and Hyperbolic `H₂(3)`**:
   - `sl₃`: `B([0,1],[0,1]) = 1`; Serre kills `[0,0,1]`.
   - Affine `A₁^(1)`: `B([0,0,1],[0,0,1]) = 4`; Serre kills `[0,0,0,1]`; at `3α₀ + 2α₁`, the
     Gram matrix on `{[0,0,1,0,1], [1,0,0,0,1]}` is `[[16, 0], [0, 0]]` (rank `1`).
   - Hyperbolic `H₂(3)` (`a₁₂ = -3`): at `2α₀ + 2α₁`, the Gram matrix on `{[0,1,0,1], [1,0,0,1]}`
     is `[[48, 48], [48, 48]]` and `[0,1,0,1] - [1,0,0,1] ∈ ker(B)` (Jacobi relation detected);
     at `3α₀ + 2α₁`, the Gram matrix on `{[0,0,1,0,1], [1,0,0,0,1]}` is `[[288, 144], [144, 252]]`
     with determinant `51840 ≠ 0`, certifying an explicit 2-element basis of `g_{3α₀+2α₁}` over `ℤ`.
-/

namespace OMA.S_mo_352072

/-- A right-normed bracket word `i₁ :: … :: i_N` representing `[e_{i₁}, […, e_{i_N}]]`. -/
abbrev Word (n : ℕ) := List (Fin n)

/-- Formal `k`-linear combination of right-normed bracket words. -/
abbrev FreeComb (k : Type*) (n : ℕ) := List (k × Word n)

section ContravariantForm

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Pairing `⟨α_i, wt(w)⟩ = ∑_{j ∈ w} A i j` of a simple root with the weight of a word. -/
def rootPair (A : Fin n → Fin n → k) (i : Fin n) : Word n → k
  | [] => 0
  | j :: u => A i j + rootPair A i u

/-- Left bracketing `x ↦ [e_i, x]` on formal linear combinations of words. -/
def consComb (i : Fin n) (x : FreeComb k n) : FreeComb k n :=
  x.map (fun p => (p.1, i :: p.2))

/-- Scalar multiplication on formal linear combinations of words. -/
def scaleComb (c : k) (x : FreeComb k n) : FreeComb k n :=
  x.map (fun p => (c * p.1, p.2))

/-- Recursive Chevalley–Weyl lowering operator `D_j(w) = [f_j, w]` on a right-normed word `w`. -/
def lowerWord (A : Fin n → Fin n → k) (j : Fin n) : Word n → FreeComb k n
  | [] => []
  | [_] => []
  | [i, m] =>
      (if j = i then [(-A i m, [m])] else []) ++
      (if j = m then [(A m i, [i])] else [])
  | i :: (m :: u) =>
      (if j = i then [(-rootPair A i (m :: u), m :: u)] else []) ++
      consComb i (lowerWord A j (m :: u))

/-- Linear extension of `D_j` to `FreeComb k n`. -/
def lower (A : Fin n → Fin n → k) (j : Fin n) : FreeComb k n → FreeComb k n
  | [] => []
  | (c, w) :: xs => scaleComb c (lowerWord A j w) ++ lower A j xs

/-- Evaluate a `Word → k` functional linearly on a `FreeComb k n`. -/
def evalComb (φ : Word n → k) : FreeComb k n → k
  | [] => 0
  | (c, w) :: xs => c * φ w + evalComb φ xs

/-- Recursive contravariant (Shapovalov) bilinear form `B_A(u, w)` on right-normed words. -/
def shapWord (A : Fin n → Fin n → k) : Word n → Word n → k
  | [], _ => 0
  | [i], w =>
      match w with
      | [j] => if i = j then 1 else 0
      | _ => 0
  | i :: (m :: u), w => evalComb (shapWord A (m :: u)) (lowerWord A i w)

/-- Linear evaluation `B_A(u, x)` of the Shapovalov form against a formal combination `x`. -/
def shapComb (A : Fin n → Fin n → k) (u : Word n) (x : FreeComb k n) : k :=
  evalComb (shapWord A u) x

/-- Membership in the Shapovalov radical `ker(B_A)` (the Gabber–Kac ideal `r_+`). -/
def InRadical (A : Fin n → Fin n → k) (x : FreeComb k n) : Prop :=
  ∀ v : Word n, shapComb A v x = 0

/-- The Serre word `ad(e_i)^r(e_j) = i :: … :: i :: [j]` (`r` copies of `i` followed by `j`). -/
def serrePower (r : ℕ) (i j : Fin n) : Word n :=
  List.replicate r i ++ [j]

/-- Form the linear combination `∑_{r : Fin d} c r • w r` from a candidate list. -/
def finComb {d : ℕ} (c : Fin d → k) (ws : Fin d → Word n) : FreeComb k n :=
  (List.finRange d).map (fun r => (c r, ws r))

/-- Finite sum over `Fin d` via `List.finRange`. -/
def finSum {d : ℕ} (f : Fin d → k) : k :=
  (List.finRange d).foldr (fun r acc => f r + acc) 0

end ContravariantForm

section Rank2Examples

/-- Rank-2 symmetric Cartan matrix `[[2, a], [a, 2]]` over `ℤ`. -/
def cartan2 (a : ℤ) (i j : Fin 2) : ℤ :=
  if i = j then 2 else a

end Rank2Examples

/--
**Main Theorem (`mo-352072`)**:
1. **Adjointness, Length Grading, and Recursive Radical Criterion** (for any commutative ring `k`,
   any `n : ℕ`, and any matrix `A : Fin n → Fin n → k`):
   - `shapWord A u w = 0` whenever `u.length ≠ w.length`.
   - `shapComb A (i :: m :: u) x = shapComb A (m :: u) (lower A i x)` for all `i, m, u, x`.
   - For any `x : FreeComb k n` supported on words of length `≥ 2`,
     `InRadical A x ↔ ∀ j : Fin n, InRadical A (lower A j x)`.
2. **Gram-Matrix Linear Independence Certificate**:
   - For any candidate words `ws : Fin d → Word n`, if the Gram matrix `G s r = shapWord A (ws s) (ws r)`
     has trivial kernel (`∀ c, (∀ s, finSum (fun r => c r * G s r) = 0) → ∀ r, c r = 0`), then
     every nontrivial combination `finComb c ws` lies outside `InRadical A`.
3. **Universal Vanishing of Antisymmetry and All Serre Relations**:
   - For every `A`, `i : Fin n`, and `r : ℕ`, `[(1, List.replicate (r + 2) i)]` lies in `InRadical A`.
   - For every symmetric `A` (`∀ p q, A p q = A q p`), `i ≠ j` with `A i i = 2` and `A i j = -(m : k)`:
     for every `r : ℕ` and every `u : Word n`,
     `shapComb A u (lowerWord A i (serrePower (r + 1) i j)) = ((r + 1 : k) * ((m : k) - (r : k))) * shapWord A u (serrePower r i j)`,
     and the Serre relation `[(1, serrePower (m + 1) i j)]` lies in `InRadical A`.
4. **Explicit Algorithmic Basis Extraction on `sl₃`, Affine `A₁^(1)`, and Hyperbolic `H₂(3)`**:
   - `sl₃` (`cartan2 (-1)`): `shapWord = 1` on `[0, 1]`, and `[(1, [0, 0, 1])] ∈ InRadical`.
   - Affine `A₁^(1)` (`cartan2 (-2)`): `shapWord = 4` on `[0, 0, 1]`, `[(1, [0, 0, 0, 1])] ∈ InRadical`,
     and at `3α₀ + 2α₁` the Gram matrix on `{[0,0,1,0,1], [1,0,0,0,1]}` is `[[16, 0], [0, 0]]`.
   - Hyperbolic `H₂(3)` (`cartan2 (-3)`):
     - at `2α₀ + 2α₁`, the Gram matrix on `{[0,1,0,1], [1,0,0,1]}` is `[[48, 48], [48, 48]]` and
       `[(1, [0, 1, 0, 1]), (-1, [1, 0, 0, 1])] ∈ InRadical`;
     - at `3α₀ + 2α₁`, the Gram matrix on `{[0,0,1,0,1], [1,0,0,0,1]}` is `[[288, 144], [144, 252]]`,
       certifying that `{[0,0,1,0,1], [1,0,0,0,1]}` is linearly independent modulo `InRadical` over `ℤ`.
-/
theorem main :
    (∀ (k : Type*) [CommRing k] (n : ℕ) (A : Fin n → Fin n → k),
      (∀ u w : Word n, u.length ≠ w.length → shapWord A u w = 0) ∧
      (∀ (i m : Fin n) (u : Word n) (x : FreeComb k n),
        shapComb A (i :: m :: u) x = shapComb A (m :: u) (lower A i x)) ∧
      (∀ x : FreeComb k n, (∀ p ∈ x, 2 ≤ p.2.length) →
        (InRadical A x ↔ ∀ j : Fin n, InRadical A (lower A j x)))) ∧
    (∀ (k : Type*) [CommRing k] (n d : ℕ) (A : Fin n → Fin n → k) (ws : Fin d → Word n),
      (∀ c : Fin d → k, (∀ s : Fin d, finSum (fun r => c r * shapWord A (ws s) (ws r)) = 0) →
        ∀ r : Fin d, c r = 0) →
      ∀ c : Fin d → k, InRadical A (finComb c ws) → ∀ r : Fin d, c r = 0) ∧
    (∀ (k : Type*) [CommRing k] (n : ℕ) (A : Fin n → Fin n → k),
      (∀ (i : Fin n) (r : ℕ), InRadical A [(1, List.replicate (r + 2) i)]) ∧
      ((∀ p q : Fin n, A p q = A q p) →
        ∀ (i j : Fin n) (m : ℕ), i ≠ j → A i i = 2 → A i j = -(m : k) →
          (∀ (r : ℕ) (u : Word n),
            shapComb A u (lowerWord A i (serrePower (r + 1) i j)) =
              ((r + 1 : k) * ((m : k) - (r : k))) * shapWord A u (serrePower r i j)) ∧
          InRadical A [(1, serrePower (m + 1) i j)])) ∧
    (shapWord (cartan2 (-1)) [0, 1] [0, 1] = 1 ∧
     InRadical (cartan2 (-1)) [(1, [0, 0, 1])] ∧
     shapWord (cartan2 (-2)) [0, 0, 1] [0, 0, 1] = 4 ∧
     InRadical (cartan2 (-2)) [(1, [0, 0, 0, 1])] ∧
     shapWord (cartan2 (-2)) [0, 0, 1, 0, 1] [0, 0, 1, 0, 1] = 16 ∧
     shapWord (cartan2 (-2)) [0, 0, 1, 0, 1] [1, 0, 0, 0, 1] = 0 ∧
     shapWord (cartan2 (-2)) [1, 0, 0, 0, 1] [0, 0, 1, 0, 1] = 0 ∧
     shapWord (cartan2 (-2)) [1, 0, 0, 0, 1] [1, 0, 0, 0, 1] = 0 ∧
     shapWord (cartan2 (-3)) [0, 1, 0, 1] [0, 1, 0, 1] = 48 ∧
     shapWord (cartan2 (-3)) [0, 1, 0, 1] [1, 0, 0, 1] = 48 ∧
     shapWord (cartan2 (-3)) [1, 0, 0, 1] [0, 1, 0, 1] = 48 ∧
     shapWord (cartan2 (-3)) [1, 0, 0, 1] [1, 0, 0, 1] = 48 ∧
     InRadical (cartan2 (-3)) [(1, [0, 1, 0, 1]), (-1, [1, 0, 0, 1])] ∧
     shapWord (cartan2 (-3)) [0, 0, 1, 0, 1] [0, 0, 1, 0, 1] = 288 ∧
     shapWord (cartan2 (-3)) [0, 0, 1, 0, 1] [1, 0, 0, 0, 1] = 144 ∧
     shapWord (cartan2 (-3)) [1, 0, 0, 0, 1] [0, 0, 1, 0, 1] = 144 ∧
     shapWord (cartan2 (-3)) [1, 0, 0, 0, 1] [1, 0, 0, 0, 1] = 252 ∧
     ∀ c : Fin 2 → ℤ,
       InRadical (cartan2 (-3)) (finComb c (fun r => if r = 0 then [0, 0, 1, 0, 1] else [1, 0, 0, 0, 1])) →
       c 0 = 0 ∧ c 1 = 0) := by
  sorry

end OMA.S_mo_352072

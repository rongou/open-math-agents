import Mathlib.Data.Nat.Choose.Basic

/-!
# Semi-orthogonal decompositions and tautological restrictions under embeddings

Formalizes the complete answer to MathOverflow 157145:
Using the exact Serre cohomology dimensions `hP n p m = dim H^p(ℙ^n, 𝒪(m))` on `ℙ^n`
and Künneth cohomology dimensions `hQ p u v = dim H^p(ℙ^1 × ℙ^1, 𝒪(u, v))` on
`ℙ^1 × ℙ^1`:
1. **Exact semi-orthogonality and Serre duality on `ℙ^n`**: For `n ≥ 1`,
   `H^•(ℙ^n, 𝒪(a - b)) = 0 ↔ 1 ≤ b - a ≤ n`, and `hP n p m = hP n (n - p) (-m - n - 1)`.
2. **Beilinson's full exceptional collection (`d = 1`)**: `(𝒪(0), 𝒪(1), …, 𝒪(n))` is an
   exceptional semi-orthogonal collection of length `n + 1 = rank K_0(ℙ^n)`.
3. **Sharp obstruction for Veronese embeddings (`d ≥ 2`)**: Any semi-orthogonal
   collection of restrictions `v_d^* 𝒪(k_i) = 𝒪(d k_i)` (`i : Fin r`) satisfies
   `r ≤ n / d + 1 < n + 1` (and `r ≤ 1` whenever `d > n`), with `r = n / d + 1`
   attained; hence no Veronese embedding of degree `d ≥ 2` admits a full exceptional
   collection of restricted tautological line bundles.
4. **Exact Künneth cohomology, Serre duality, HRR, and full collection on `ℙ^1 × ℙ^1`**:
   `H^•(ℙ^1 × ℙ^1, 𝒪(u, v)) = 0 ↔ u = -1 ∨ v = -1`, Serre duality
   `hQ p u v = hQ (2 - p) (-u - 2) (-v - 2)`, Euler characteristic
   `χ(𝒪(u, v)) = (u + 1)(v + 1)`, and `[(0, 0), (1, 0), (0, 1), (1, 1)]` is a full
   exceptional collection of length `4 = rank K_0(ℙ^1 × ℙ^1)`.
5. **Sharp obstruction for `ℙ^1 × ℙ^1` embedded by any very ample `𝒪(a, b)` (`a, b ≥ 1`)**:
   Any semi-orthogonal collection of tautological restrictions `𝒪(k_i a, k_i b)`
   (`i : Fin r`) has `r ≤ 2 < 4` when `a = 1 ∨ b = 1` (attained for `a = b = 1`) and
   `r ≤ 1 < 4` when `a ≥ 2 ∧ b ≥ 2`.
-/

namespace OMA.S_mo_157145

theorem main :
    let hP : ℕ → ℕ → ℤ → ℕ := fun n p m =>
      if p = 0 then
        if 0 ≤ m then Nat.choose (m.toNat + n) n else 0
      else if p = n then
        if m ≤ -(n : ℤ) - 1 then Nat.choose ((-m - 1).toNat) n else 0
      else 0
    let hQ : ℕ → ℤ → ℤ → ℕ := fun p u v =>
      if p = 0 then hP 1 0 u * hP 1 0 v
      else if p = 1 then hP 1 0 u * hP 1 1 v + hP 1 1 u * hP 1 0 v
      else if p = 2 then hP 1 1 u * hP 1 1 v
      else 0
    -- Part 1: Exact semi-orthogonality and Serre duality on ℙ^n
    (∀ (n : ℕ), 1 ≤ n →
      (∀ (a b : ℤ), (∀ p : ℕ, hP n p (a - b) = 0) ↔ (1 ≤ b - a ∧ b - a ≤ (n : ℤ))) ∧
      (∀ (p : ℕ) (m : ℤ), p ≤ n → hP n p m = hP n (n - p) (-m - (n : ℤ) - 1)))
    ∧
    -- Part 2: Beilinson's full exceptional collection on ℙ^n of length n + 1
    (∀ (n : ℕ), 1 ≤ n →
      (∀ i : Fin (n + 1), hP n 0 ((i : ℤ) - (i : ℤ)) = 1 ∧
        ∀ p : ℕ, p ≠ 0 → hP n p ((i : ℤ) - (i : ℤ)) = 0) ∧
      (∀ i j : Fin (n + 1), i < j → ∀ p : ℕ, hP n p ((i : ℤ) - (j : ℤ)) = 0))
    ∧
    -- Part 3: Sharp obstruction for Veronese embeddings v_d : ℙ^n ↪ ℙ^N (d ≥ 2)
    (∀ (n d : ℕ), 1 ≤ n → 2 ≤ d →
      (∀ (r : ℕ) (k : Fin r → ℤ),
        (∀ i j : Fin r, i < j → ∀ p : ℕ, hP n p ((d : ℤ) * k i - (d : ℤ) * k j) = 0) →
        r ≤ n / d + 1 ∧ r < n + 1 ∧ (n < d → r ≤ 1)) ∧
      (∃ k : Fin (n / d + 1) → ℤ,
        ∀ i j : Fin (n / d + 1), i < j →
          ∀ p : ℕ, hP n p ((d : ℤ) * k i - (d : ℤ) * k j) = 0))
    ∧
    -- Part 4: Künneth semi-orthogonality, Serre duality, HRR, and full length-4 collection on ℙ^1 × ℙ^1
    ((∀ u v : ℤ, (∀ p : ℕ, hQ p u v = 0) ↔ (u = -1 ∨ v = -1)) ∧
      (∀ (p : ℕ) (u v : ℤ), p ≤ 2 → hQ p u v = hQ (2 - p) (-u - 2) (-v - 2)) ∧
      (∀ u v : ℤ, (hQ 0 u v : ℤ) - (hQ 1 u v : ℤ) + (hQ 2 u v : ℤ) = (u + 1) * (v + 1)) ∧
      (let col : Fin 4 → ℤ × ℤ := fun i =>
        match i.val with
        | 0 => (0, 0)
        | 1 => (1, 0)
        | 2 => (0, 1)
        | _ => (1, 1)
       (∀ i : Fin 4, hQ 0 ((col i).1 - (col i).1) ((col i).2 - (col i).2) = 1 ∧
         ∀ p : ℕ, p ≠ 0 → hQ p ((col i).1 - (col i).1) ((col i).2 - (col i).2) = 0) ∧
       (∀ i j : Fin 4, i < j →
         ∀ p : ℕ, hQ p ((col i).1 - (col j).1) ((col i).2 - (col j).2) = 0)))
    ∧
    -- Part 5: Sharp obstruction for ℙ^1 × ℙ^1 embedded by any very ample 𝒪(a, b) (a, b ≥ 1)
    (∀ (a b : ℕ), 1 ≤ a → 1 ≤ b →
      (∀ (r : ℕ) (k : Fin r → ℤ),
        (∀ i j : Fin r, i < j →
          ∀ p : ℕ, hQ p ((a : ℤ) * k i - (a : ℤ) * k j) ((b : ℤ) * k i - (b : ℤ) * k j) = 0) →
        r ≤ 2 ∧ r < 4 ∧ (2 ≤ a → 2 ≤ b → r ≤ 1)) ∧
      ((a = 1 ∨ b = 1) →
        ∃ k : Fin 2 → ℤ,
          ∀ i j : Fin 2, i < j →
            ∀ p : ℕ, hQ p ((a : ℤ) * k i - (a : ℤ) * k j) ((b : ℤ) * k i - (b : ℤ) * k j) = 0)) := by
  sorry

end OMA.S_mo_157145

import Mathlib

/-!
# Syzygy-closed linear Nakayama algebras and OEIS A264228

Source: https://mathoverflow.net/questions/278185

Credit: René Marczinzik

Let `A` be the algebra of upper triangular `n × n` matrices over a field and `J` its radical. The
quotients `A / I` with `I ⊆ J²` are the `n`-LNakayama algebras; there are `C_{n-1}` of them. Such an
algebra `B` is syzygy-closed if, for the minimal projective resolution `(P_k)` of `D(B)`, the
injective dimension of `P_k` is at most `k + 1` for every `k ≥ 0`. The question reports that the
numbers of syzygy-closed `n`-LNakayama algebras for `n = 1, …, 9` are the first terms of OEIS
A264228, and asks for these numbers. `main` states that they agree with A264228 for every `n ≥ 1`.

## Model

An `n`-LNakayama algebra is determined by its Kupisch series `[c₀, …, c_{n-1}]`, where `cᵢ` is the
length of the indecomposable projective `Pᵢ`: the conditions are `c_{n-1} = 1`, `cᵢ ≥ 2` for
`i < n - 1` (the ideal lies in `J²`) and `cᵢ ≤ c_{i+1} + 1`; this is `IsKupisch`.
Every indecomposable module is uniserial and is determined by its top `S_i` and its length `ℓ`
(`1 ≤ ℓ ≤ cᵢ`); its composition factors are `S_i, …, S_{i+ℓ-1}`. It is encoded as `some (i, ℓ)`,
and `none` is the zero module. Then
* `Pᵢ = (i, cᵢ)`, and the projective cover of `(i, ℓ)` is `Pᵢ`, so the syzygy of `(i, ℓ)` is
  `(i + ℓ, cᵢ - ℓ)` when `ℓ < cᵢ` and zero otherwise (`syz`);
* the injective envelope of the simple `S_s` is `(t, s + 1 - t)` with `t` least such that
  `t + c_t > s` (`injStart`, `inj`); the injective envelope of `(i, ℓ)` is that of its socle
  `S_{i+ℓ-1}`, so the cosyzygy of `(i, ℓ)` is `(t, i - t)` when `t < i` and zero otherwise (`cosyz`).
A module `M` has injective dimension at most `d` iff its `(d + 1)`-st cosyzygy is zero. The minimal
projective resolution of `D(B) = ⊕ₛ I_s` is the direct sum of those of the `I_s`, and its `k`-th term
has `Pᵢ` as a summand exactly when some `Ω^k I_s` has top `S_i`. This gives `SyzygyClosed`.

`a264228` lists the terms of A264228, the integer sequence with `a 1 = 1` whose generating function
`A(x) = ∑ a n xⁿ` satisfies `A(x)³ = A(x³ / (1 - 3x))`: comparing the coefficients of `x^m` on both
sides determines `a (m - 2)` from earlier terms, as in `a264228Next`.
-/

namespace OMA.S_mo_278185

/-- Kupisch series `[c₀, …, c_{n-1}]` of an `n`-LNakayama algebra: the last entry is `1`, every other
entry is at least `2`, and `cᵢ ≤ c_{i+1} + 1`. -/
def IsKupisch : List ℕ → Prop
  | [] => False
  | [a] => a = 1
  | a :: b :: t => 2 ≤ a ∧ a ≤ b + 1 ∧ IsKupisch (b :: t)

/-- The length `cᵢ` of the indecomposable projective `Pᵢ`. -/
def len (c : List ℕ) (i : ℕ) : ℕ := c.getD i 0

/-- The least `t` with `s < t + c_t`: the injective envelope of `S_s` has top `S_t`. -/
def injStart (c : List ℕ) (s : ℕ) : ℕ :=
  ((List.range (s + 1)).find? (fun t => decide (s < t + len c t))).getD s

/-- The indecomposable injective `I_s`, the injective envelope of the simple `S_s`. -/
def inj (c : List ℕ) (s : ℕ) : Option (ℕ × ℕ) := some (injStart c s, s + 1 - injStart c s)

/-- The syzygy `Ω` of an indecomposable module (`none` is the zero module). -/
def syz (c : List ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (i, l) => if l < len c i then some (i + l, len c i - l) else none

/-- The cosyzygy `Ω⁻¹` of an indecomposable module (`none` is the zero module). -/
def cosyz (c : List ℕ) : Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | none => none
  | some (i, l) =>
    if injStart c (i + l - 1) < i then some (injStart c (i + l - 1), i - injStart c (i + l - 1))
    else none

/-- Syzygy-closed: whenever `Pᵢ` is a summand of the `k`-th term of the minimal projective
resolution of `D(B)` (that is, `Ω^k I_s` has top `S_i`), the injective dimension of `Pᵢ` is at most
`k + 1` (that is, its `(k + 2)`-nd cosyzygy is zero). -/
def SyzygyClosed (c : List ℕ) : Prop :=
  ∀ s, s < c.length → ∀ k i l, (syz c)^[k] (inj c s) = some (i, l) →
    (cosyz c)^[k + 2] (some (i, len c i)) = none

/-- The number of syzygy-closed `n`-LNakayama algebras. -/
noncomputable def syzygyClosedCount (n : ℕ) : ℕ :=
  Set.ncard {c : List ℕ | c.length = n ∧ IsKupisch c ∧ SyzygyClosed c}

/-- Given `[a 1, …, a j]` with `j ≥ 1`, the term `a (j + 1)`: with `m = j + 3`, the coefficient of
`x^m` in `A(x)³` is `3 a (m - 2)` plus products of terms with indices at most `m - 3`, and in
`A(x³/(1 - 3x)) = ∑ₖ a k x^{3k} (1 - 3x)^{-k}` it is `∑_{3k ≤ m} a k · C(m - 2k - 1, k - 1) · 3^{m - 3k}`. -/
def a264228Next (a : List ℤ) : ℤ :=
  let m := a.length + 3
  let A : ℕ → ℤ := fun k => if 1 ≤ k then a.getD (k - 1) 0 else 0
  let S1 := ∑ k ∈ Finset.Icc 1 (m / 3), A k * (Nat.choose (m - 2 * k - 1) (k - 1) : ℤ) * 3 ^ (m - 3 * k)
  let S2 := ∑ i ∈ Finset.Icc 1 (m - 3), ∑ j ∈ Finset.Icc 1 (m - 3),
    if 1 ≤ m - i - j ∧ i + j < m ∧ m - i - j ≤ m - 3 then A i * A j * A (m - i - j) else 0
  (S1 - S2) / 3

/-- `[a 1, …, a (j + 1)]` for A264228. -/
def a264228List : ℕ → List ℤ
  | 0 => [1]
  | j + 1 => a264228List j ++ [a264228Next (a264228List j)]

/-- OEIS A264228: `1, 1, 2, 5, 13, 35, 97, 274, 785, 2275, 6656, …`. -/
def a264228 (n : ℕ) : ℤ := (a264228List n).getD (n - 1) 0

/-- The numbers of syzygy-closed `n`-LNakayama algebras are the terms of OEIS A264228. -/
theorem main : ∀ n, 1 ≤ n → (syzygyClosedCount n : ℤ) = a264228 n := by
  sorry

end OMA.S_mo_278185

import Mathlib

/-!
# Bašev's rings are associative and commutative

Source: https://arxiv.org/abs/2412.16903, Proposition (label `basevRing`) (Justin Bloom, "A
tensor-triangular property for categories of representations of restricted Lie algebras")

Let `S` be a set of natural numbers no two of which are consecutive. Let `R` be the free abelian
group with basis `x_1, x_2, ...`, write `x_0 = 0`, and define a multiplication by
`x_s x_t = 2 x_{min(s,t)}` if `s ≠ t`, `x_s x_s = 2 x_s` if `s ∉ S`, `x_s x_s = x_{s-1} + x_{s+1}`
if `s ∈ S`, extended linearly. The proposition: `R` is an associative, commutative ring admitting
a functional `f : R → ℤ` as in the paper's Lemma `basevLemma`, i.e. every product `x_m x_n` is a
nonnegative integer combination of the `x_s`, `x_1 x_2 = 2 x_1`, and the `ℤ`-linear functional
with `f(x_s) = s` satisfies `f(x_s x_t) = 2 min(s, t)`.

Conventions: `R` is `ℕ+ →₀ ℤ` (`x_s` is `Finsupp.single s 1`), `x n` below is `x_n` for every
natural number `n` (with `x 0 = 0`), `mul S` is the multiplication (bilinear by its definition,
so it distributes over addition), and `f` is the functional. Stated: associativity,
commutativity, and the properties of `f` and of the products of basis elements listed above.

Credit: @yhay81

Not stated: the paper's Lemma `greenForKlein` (every such ring arises this way), Bašev's
classification, and the paper's results on Property PC.
-/

namespace OMA.S_arxiv_2412_16903

/-- `x_n` for a natural number `n`, with `x_0 = 0`. -/
noncomputable def x (n : ℕ) : ℕ+ →₀ ℤ :=
  if 0 < n then Finsupp.single n.toPNat' 1 else 0

open Classical in
/-- The product `x_s x_t` of two basis elements. -/
noncomputable def bp (S : Set ℕ) (s t : ℕ+) : ℕ+ →₀ ℤ :=
  if (s : ℕ) = t then (if (s : ℕ) ∈ S then x (s - 1) + x (s + 1) else 2 • x s)
  else 2 • x (min (s : ℕ) t)

/-- The multiplication of `R`, extended bilinearly from the basis. -/
noncomputable def mul (S : Set ℕ) (u v : ℕ+ →₀ ℤ) : ℕ+ →₀ ℤ :=
  u.sum fun s a => v.sum fun t b => (a * b) • bp S s t

/-- The functional with `f(x_s) = s`. -/
noncomputable def f (u : ℕ+ →₀ ℤ) : ℤ := u.sum fun s a => a * (s : ℤ)

theorem main : ∀ S : Set ℕ, (∀ n, n ∈ S → n + 1 ∉ S) →
    (∀ u v w, mul S (mul S u v) w = mul S u (mul S v w)) ∧
    (∀ u v, mul S u v = mul S v u) ∧
    (∀ s t r : ℕ+, 0 ≤ mul S (Finsupp.single s 1) (Finsupp.single t 1) r) ∧
    mul S (Finsupp.single 1 1) (Finsupp.single 2 1) = 2 • Finsupp.single 1 1 ∧
    (∀ s t : ℕ+, f (mul S (Finsupp.single s 1) (Finsupp.single t 1)) = 2 * min (s : ℤ) t) := by
  sorry

end OMA.S_arxiv_2412_16903

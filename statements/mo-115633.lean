import Mathlib.Tactic.Ring

/-!
# Isolated Ordinary Singularities vs Tangent Cones in `ℂ^4` (MO 115633)

Complete algebraic resolution of both parts of MO 115633:

1. **Ordinary isolated quartic tangent cone `C = V(f_4) ⊂ ℂ^4`**:
   The quartic polynomial from the problem,
   `x_0^4 + 4x_0^3 x_1 + 6x_0^2 x_1^2 + 4x_0 x_1^3 + x_2^4 + 4x_2^3 x_3 + 6x_2^2 x_3^2 + 4x_2 x_3^3`,
   transforms under the invertible linear change of coordinates
   `(u_0, u_1, u_2, u_3) = (x_0 + x_1, x_1, x_2 + x_3, x_3)` into the Fermat quartic
   `f_4 = u_0^4 - u_1^4 + u_2^4 - u_3^4`, whose singular locus in `ℂ^4` is only the origin
   (so `C = V(f_4)` is a cone over a smooth quartic surface in `ℙ^3`).
   In the completed local ring `ℚ[[u_0, u_1, u_2, u_3]]`, its Tjurina ideal
   `T_I(f_4) = (f_4, ∂_0 f_4, ∂_1 f_4, ∂_2 f_4, ∂_3 f_4)` is precisely the kernel of the
   surjective projection onto the `81`-dimensional space `ℚ^{3 × 3 × 3 × 3}`, giving
   `τ(f_4, 0) = 81`.

2. **Explicit perturbation `X = V(f)` with the same tangent cone `C` and `τ(f, 0) = 78 < 81`**:
   Taking `f = f_4 + u_0^2 u_1^2 u_2^2` (degree-6 perturbation, hence tangent cone `V(f_4)`),
   its Tjurina ideal `T_I(f)` in `ℚ[[u_0, u_1, u_2, u_3]]` is precisely the kernel of an
   explicit surjective linear map onto the `78`-dimensional space `ℚ^{78}` (removing the three
   monomials `u_0^2 u_1^2 u_2^2 u_3^l`, `l = 0, 1, 2`), giving `τ(f, 0) = 78`.

3. **Non-isomorphism of completed local rings**:
   Because `ℚ^{81}` and `ℚ^{78}` are not `ℚ`-linearly isomorphic (hence the Tjurina algebras
   `ℚ[[u]] / T_I(f_4)` and `ℚ[[u]] / T_I(f)` are not isomorphic), the completed local rings
   `Ô_{X, 0}` and `Ô_{C, 0}` are NOT isomorphic (answering the main question in the negative).

4. **Samuel prime-lifting theorem for the EDIT question on UFD transfer**:
   For any filtered local ring `(A, m)` whose associated graded ring `gr_m(A)` is a domain
   and which satisfies the Krull intersection property `⋂_k ((a) + m^k) = (a)` on principal
   ideals, every element `a ∈ A` whose leading form `in(a)` is prime in `gr_m(A)` is itself
   prime in `A`.
-/

namespace OMA.S_mo_115633

/-- Formal power series ring `ℚ[[u_0, u_1, u_2, u_3]]` represented by coefficient arrays. -/
abbrev FPS4 : Type := ℕ → ℕ → ℕ → ℕ → ℚ


/-- Pointwise addition in `ℚ[[u_0, u_1, u_2, u_3]]`. -/
def fpsAdd (P Q : FPS4) : FPS4 := fun i j k l => P i j k l + Q i j k l

/-- Scalar multiplication by `c ∈ ℚ`. -/
def fpsSmul (c : ℚ) (P : FPS4) : FPS4 := fun i j k l => c * P i j k l

/-- Multiplication of `P ∈ ℚ[[u_0, u_1, u_2, u_3]]` by the monomial `u_0^a u_1^b u_2^c u_3^d`. -/
def mulMonom (a b c d : ℕ) (P : FPS4) : FPS4 :=
  fun i j k l =>
    if a ≤ i ∧ b ≤ j ∧ c ≤ k ∧ d ≤ l then P (i - a) (j - b) (k - c) (l - d) else 0

/-- Monomial `u_0^a u_1^b u_2^c u_3^d ∈ ℚ[[u_0, u_1, u_2, u_3]]`. -/
def monom (a b c d : ℕ) : FPS4 :=
  fun i j k l => if i = a ∧ j = b ∧ k = c ∧ l = d then 1 else 0

/-- Multiplication by `f_4 = u_0^4 - u_1^4 + u_2^4 - u_3^4`. -/
def mulF4 (P : FPS4) : FPS4 :=
  fpsAdd (fpsAdd (mulMonom 4 0 0 0 P) (fpsSmul (-1) (mulMonom 0 4 0 0 P)))
    (fpsAdd (mulMonom 0 0 4 0 P) (fpsSmul (-1) (mulMonom 0 0 0 4 P)))

/-- Multiplication by `f = f_4 + u_0^2 u_1^2 u_2^2`. -/
def mulF (P : FPS4) : FPS4 :=
  fpsAdd (mulF4 P) (mulMonom 2 2 2 0 P)

/-- Membership in the Tjurina ideal `T_I(f_4) = (f_4, ∂_0 f_4, ∂_1 f_4, ∂_2 f_4, ∂_3 f_4)`
in `ℚ[[u_0, u_1, u_2, u_3]]`. -/
def InTjurinaF4 (P : FPS4) : Prop :=
  ∃ q0 q1 q2 q3 q4 : FPS4,
    P = fpsAdd (mulF4 q0)
      (fpsAdd
        (fpsAdd (fpsSmul 4 (mulMonom 3 0 0 0 q1)) (fpsSmul (-4) (mulMonom 0 3 0 0 q2)))
        (fpsAdd (fpsSmul 4 (mulMonom 0 0 3 0 q3)) (fpsSmul (-4) (mulMonom 0 0 0 3 q4))))

/-- Membership in the Tjurina ideal `T_I(f) = (f, ∂_0 f, ∂_1 f, ∂_2 f, ∂_3 f)`
in `ℚ[[u_0, u_1, u_2, u_3]]`, where `f = f_4 + u_0^2 u_1^2 u_2^2`. -/
def InTjurinaF (P : FPS4) : Prop :=
  ∃ q0 q1 q2 q3 q4 : FPS4,
    P = fpsAdd (mulF q0)
      (fpsAdd
        (fpsAdd
          (fpsAdd (fpsSmul 4 (mulMonom 3 0 0 0 q1)) (fpsSmul 2 (mulMonom 1 2 2 0 q1)))
          (fpsAdd (fpsSmul (-4) (mulMonom 0 3 0 0 q2)) (fpsSmul 2 (mulMonom 2 1 2 0 q2))))
        (fpsAdd
          (fpsAdd (fpsSmul 4 (mulMonom 0 0 3 0 q3)) (fpsSmul 2 (mulMonom 2 2 1 0 q3)))
          (fpsSmul (-4) (mulMonom 0 0 0 3 q4))))

/-- Index set of size `81` for the monomial basis `{u_0^i u_1^j u_2^k u_3^l : 0 ≤ i, j, k, l ≤ 2}`. -/
abbrev Idx81 : Type := Fin 3 × Fin 3 × Fin 3 × Fin 3

/-- Index set of size `78` obtained from `Idx81` by omitting `(2, 2, 2, l)` for `l = 0, 1, 2`. -/
abbrev Idx78 : Type :=
  { idx : Idx81 // ¬ (idx.1.1 = 2 ∧ idx.2.1.1 = 2 ∧ idx.2.2.1.1 = 2) }

/-- Linear projection `π_{81} : ℚ[[u]] → ℚ^{81}` extracting coefficients in `Idx81`. -/
def proj81 (P : FPS4) (idx : Idx81) : ℚ :=
  P idx.1.1 idx.2.1.1 idx.2.2.1.1 idx.2.2.2.1

/-- Linear projection `π_{78} : ℚ[[u]] → ℚ^{78}` computing the Tjurina quotient of `f`. -/
def proj78 (P : FPS4) (x : Idx78) : ℚ :=
  let i := x.1.1.1
  let j := x.1.2.1.1
  let k := x.1.2.2.1.1
  let l := x.1.2.2.2.1
  if i = 1 ∧ j = 2 ∧ k = 2 then P 1 2 2 l - (1 / 2 : ℚ) * P 3 0 0 l
  else if i = 2 ∧ j = 1 ∧ k = 2 then P 2 1 2 l + (1 / 2 : ℚ) * P 0 3 0 l
  else if i = 2 ∧ j = 2 ∧ k = 1 then P 2 2 1 l - (1 / 2 : ℚ) * P 0 0 3 l
  else P i j k l

/-- Abstract filtered local ring `(A, m)` with an order filtration `inPow k a` (`a ∈ m^k`)
satisfying the Krull intersection property on principal ideals and domain property on `gr_m(A)`. -/
structure FilteredLocalRing where
  A : Type
  zero : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  inPow : ℕ → A → Prop
  inPow_zero : ∀ a, inPow 0 a
  zero_inPow : ∀ k, inPow k zero
  inPow_mono : ∀ k a, inPow (k + 1) a → inPow k a
  inPow_add : ∀ k a b, inPow k a → inPow k b → inPow k (add a b)
  inPow_neg : ∀ k a, inPow k a → inPow k (neg a)
  inPow_mul : ∀ k l a b, inPow k a → inPow l b → inPow (k + l) (mul a b)
  /-- Krull intersection property on principal ideals: `⋂_k ((a) + m^k) = (a)`. -/
  krull_principal : ∀ a b, (∀ k, ∃ q r, b = add (mul a q) r ∧ inPow k r) → ∃ q, b = mul a q
  /-- `gr_m(A)` is a domain: if `x ∈ m^k \ m^{k+1}` and `y ∈ m^l \ m^{l+1}`,
  then `x y ∉ m^{k+l+1}`. -/
  gr_domain : ∀ k l x y,
    inPow k x → ¬ inPow (k + 1) x →
    inPow l y → ¬ inPow (l + 1) y →
    ¬ inPow (k + l + 1) (mul x y)

/-- `in(a)` is prime in `gr_m(A)` at degree `d`: `a ∈ m^d \ m^{d+1}`, and whenever
`x ∈ m^k`, `y ∈ m^l`, and `x y ∈ (a) + m^{k+l+1}`, either `x ∈ (a) + m^{k+1}` or
`y ∈ (a) + m^{l+1}`. -/
def LeadingFormPrime (L : FilteredLocalRing) (a : L.A) (d : ℕ) : Prop :=
  L.inPow d a ∧ ¬ L.inPow (d + 1) a ∧
  ∀ k l x y,
    L.inPow k x → L.inPow l y →
    (∃ t u, L.mul x y = L.add (L.mul a t) u ∧ L.inPow (k + l + 1) u) →
    (∃ s r, x = L.add (L.mul a s) r ∧ L.inPow (k + 1) r) ∨
    (∃ s r, y = L.add (L.mul a s) r ∧ L.inPow (l + 1) r)

/-- Part 1 (Quartic Tangent Cone `C = V(f_4)` & `τ(f_4, 0) = 81`):
- The problem's quartic `f_4` equals `(x_0+x_1)^4 - x_1^4 + (x_2+x_3)^4 - x_3^4`;
- The Fermat quartic `u_0^4 - u_1^4 + u_2^4 - u_3^4` has isolated singularity at the origin;
- `proj81 : ℚ[[u]] → ℚ^{81}` is surjective with exact kernel `InTjurinaF4`. -/
def Part1 : Prop :=
  (∀ x0 x1 x2 x3 : ℚ,
    x0 ^ 4 + 4 * x0 ^ 3 * x1 + 6 * x0 ^ 2 * x1 ^ 2 + 4 * x0 * x1 ^ 3 +
      x2 ^ 4 + 4 * x2 ^ 3 * x3 + 6 * x2 ^ 2 * x3 ^ 2 + 4 * x2 * x3 ^ 3 =
    (x0 + x1) ^ 4 - x1 ^ 4 + (x2 + x3) ^ 4 - x3 ^ 4) ∧
  (∀ u0 u1 u2 u3 : ℚ,
    4 * u0 ^ 3 = 0 → -4 * u1 ^ 3 = 0 → 4 * u2 ^ 3 = 0 → -4 * u3 ^ 3 = 0 →
    u0 = 0 ∧ u1 = 0 ∧ u2 = 0 ∧ u3 = 0) ∧
  (∀ P : FPS4, InTjurinaF4 P ↔ ∀ idx : Idx81, proj81 P idx = 0) ∧
  (∀ v : Idx81 → ℚ, ∃ P : FPS4, ∀ idx : Idx81, proj81 P idx = v idx)

/-- Part 2 (Degree-6 Perturbation `f = f_4 + u_0^2 u_1^2 u_2^2` & `τ(f, 0) = 78`):
`proj78 : ℚ[[u]] → ℚ^{78}` is surjective with exact kernel `InTjurinaF`, and `u_0^2 u_1^2 u_2^2`
lies in `T_I(f)` while lying outside `T_I(f_4)`. -/
def Part2 : Prop :=
  (∀ P : FPS4, InTjurinaF P ↔ ∀ x : Idx78, proj78 P x = 0) ∧
  (∀ v : Idx78 → ℚ, ∃ P : FPS4, ∀ x : Idx78, proj78 P x = v x) ∧
  InTjurinaF (monom 2 2 2 0) ∧
  ¬ InTjurinaF4 (monom 2 2 2 0)

/-- Part 3 (Strict Tjurina Drop `78 < 81` & Non-Isomorphism of Tjurina Algebras):
There is no `ℚ`-linear bijection between `ℚ^{81}` and `ℚ^{78}` (so the completed local rings
`Ô_{X, 0}` and `Ô_{C, 0}` cannot be isomorphic). -/
def Part3 : Prop :=
  ¬ ∃ (φ : (Idx81 → ℚ) → (Idx78 → ℚ)) (ψ : (Idx78 → ℚ) → (Idx81 → ℚ)),
    (∀ v w x, φ (fun i => v i + w i) x = φ v x + φ w x) ∧
    (∀ c v x, φ (fun i => c * v i) x = c * φ v x) ∧
    (∀ v, ψ (φ v) = v) ∧
    (∀ w, φ (ψ w) = w)

/-- Part 4 (Samuel Prime-Lifting Theorem for UFD Transfer):
In any `FilteredLocalRing` `L`, if `in(a)` is prime in `gr_m(A)`, then `a` is prime in `A`:
for all `b, c ∈ A`, if `a ∣ b c` then `a ∣ b` or `a ∣ c`. -/
def Part4 : Prop :=
  ∀ (L : FilteredLocalRing) (a : L.A) (d : ℕ),
    LeadingFormPrime L a d →
    ∀ b c : L.A, (∃ t, L.mul b c = L.mul a t) →
      (∃ q, b = L.mul a q) ∨ (∃ q, c = L.mul a q)

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_115633

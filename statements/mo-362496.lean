import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# MathOverflow 362496: A class of unipotent group actions

We formalize the negative answer to MathOverflow 362496 (via Winkelmann's 1990
construction): for every field `k` of characteristic zero, there exists a free
algebraic action of the unipotent additive group `G = (k^2, +)` on the unipotent
additive group `X = (k^6, +)` by compositions of left translations with unipotent
linear automorphisms such that:

1. Every point of `X` has trivial stabilizer.
2. The `G`-invariant polynomial subalgebra `k[X]^G` separates all `G`-orbits on `X`.
3. There exists a `k`-algebra homomorphism `χ : k[X]^G →ₐ[k] k` that is not
   realized by evaluation at any point of `X` (so the geometric quotient `X / G`
   is strictly smaller than `Spec(k[X]^G)(k)` and is not an affine variety).
4. In particular, no `G`-invariant polynomial map `X → k^m` can simultaneously
   induce a surjection `k[T_1, ..., T_m] → k[X]^G` and be surjective onto `k^m`,
   ruling out `X / G ≅ 𝔸^m` for every `m`.
5. Realizing the double-coset formulation from the problem's update, there exists
   a 3-step nilpotent group `Γ` with abelian subgroups `G₁, G₂ ≤ Γ` satisfying
   `G₁ ∩ γ G₂ γ⁻¹ = {1}` for all `γ ∈ Γ` whose double-coset space `G₁ \ Γ / G₂`
   is in canonical bijection with the non-affine quotient `X / G`.
-/

namespace OMA.S_mo_362496

/-- An algebraic action of the additive unipotent group `(k^d, +)` on `(k^n, +)`
by compositions of left translations with unipotent linear automorphisms. -/
structure UnipotentAffineAction (k : Type) [Field k] (d n : ℕ) where
  linPart : (Fin d → k) → (Fin n → k) → (Fin n → k)
  transPart : (Fin d → k) → (Fin n → k)
  linPart_add : ∀ g x y, linPart g (x + y) = linPart g x + linPart g y
  linPart_smul : ∀ g (c : k) x, linPart g (c • x) = c • linPart g x
  linPart_zero : ∀ x, linPart 0 x = x
  linPart_comp : ∀ g₁ g₂ x, linPart g₁ (linPart g₂ x) = linPart (g₁ + g₂) x
  unipotent : ∃ m : ℕ, ∀ g x, ((fun v => linPart g v - v)^[m]) x = 0
  transPart_zero : transPart 0 = 0
  transPart_cocycle : ∀ g₁ g₂, transPart (g₁ + g₂) = linPart g₁ (transPart g₂) + transPart g₁
  poly_action : ∀ i : Fin n, ∃ P : MvPolynomial (Fin d ⊕ Fin n) k,
    ∀ g x, linPart g x i + transPart g i = MvPolynomial.eval (Sum.elim g x) P

/-- The affine-linear group action `g · x = linPart g x + transPart g`. -/
def UnipotentAffineAction.act {k : Type} [Field k] {d n : ℕ}
    (A : UnipotentAffineAction k d n) (g : Fin d → k) (x : Fin n → k) : Fin n → k :=
  A.linPart g x + A.transPart g

/-- Every point of `k^n` has trivial stabilizer under `A`. -/
def UnipotentAffineAction.IsFree {k : Type} [Field k] {d n : ℕ}
    (A : UnipotentAffineAction k d n) : Prop :=
  ∀ x g, A.act g x = x → g = 0

/-- The orbit equivalence relation on `k^n` induced by `A`. -/
def UnipotentAffineAction.SameOrbit {k : Type} [Field k] {d n : ℕ}
    (A : UnipotentAffineAction k d n) (x y : Fin n → k) : Prop :=
  ∃ g, A.act g x = y

/-- The `k`-subalgebra of `G`-invariant polynomials in `k[X_0, ..., X_{n-1}]`. -/
def UnipotentAffineAction.InvRing {k : Type} [Field k] {d n : ℕ}
    (A : UnipotentAffineAction k d n) : Subalgebra k (MvPolynomial (Fin n) k) where
  carrier := {f | ∀ g x, MvPolynomial.eval (A.act g x) f = MvPolynomial.eval x f}
  mul_mem' hf hg g x := by simp only [map_mul, hf g x, hg g x]
  add_mem' hf hg g x := by simp only [map_add, hf g x, hg g x]
  algebraMap_mem' c g x := by simp only [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

/-- Group commutator `[a, b] = a * b * a⁻¹ * b⁻¹`. -/
def grpComm {Γ : Type} [Group Γ] (a b : Γ) : Γ :=
  a * b * a⁻¹ * b⁻¹

/-- Double-coset equivalence relation `u ~ v ↔ ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, v = g₁ * u * g₂`. -/
def DoubleCosetRel {Γ : Type} [Group Γ] (G₁ G₂ : Subgroup Γ) (u v : Γ) : Prop :=
  ∃ g₁ ∈ G₁, ∃ g₂ ∈ G₂, v = g₁ * u * g₂

theorem main :
    ∀ (k : Type) [Field k] [CharZero k],
      ∃ (A : UnipotentAffineAction k 2 6),
        A.IsFree ∧
        (∀ x y : Fin 6 → k,
          (∀ f ∈ A.InvRing, MvPolynomial.eval x f = MvPolynomial.eval y f) ↔ A.SameOrbit x y) ∧
        (∃ χ : A.InvRing →ₐ[k] k,
          ∀ x : Fin 6 → k, ∃ f : A.InvRing, χ f ≠ MvPolynomial.eval x f.1) ∧
        (∀ (m : ℕ) (p : Fin m → A.InvRing),
          ¬ (Function.Surjective
              (MvPolynomial.aeval p : MvPolynomial (Fin m) k →ₐ[k] A.InvRing) ∧
            ∀ y : Fin m → k, ∃ x : Fin 6 → k, ∀ i, MvPolynomial.eval x (p i).1 = y i)) ∧
        (∃ (Γ : Type) (_ : Group Γ) (G₁ G₂ : Subgroup Γ),
          (∀ a b c d : Γ, grpComm (grpComm (grpComm a b) c) d = 1) ∧
          (∀ x ∈ G₁, ∀ y ∈ G₁, x * y = y * x) ∧
          (∀ x ∈ G₂, ∀ y ∈ G₂, x * y = y * x) ∧
          (∀ γ x : Γ, x ∈ G₁ → γ * x * γ⁻¹ ∈ G₂ → x = 1) ∧
          Nonempty (Quot (DoubleCosetRel G₁ G₂) ≃ Quot A.SameOrbit)) := by
  sorry

end OMA.S_mo_362496

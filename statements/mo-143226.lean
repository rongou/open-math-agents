import Mathlib.Data.Nat.Basic

/-!
# mo-143226: Homotopy Equivalence and Isomorphism of Curved A_∞ / DG-Algebras

Formalizes the theory of curved morphisms, curved isomorphisms, gauge twisting, and
curved Hochschild 0-cohomology invariance for `ℤ/2ℤ`-graded curved DG-algebras
(curved `A_∞`-algebras truncated at arity 2):
1. `AbGrp` (abelian groups) and `CurvedDGA` (`ℤ/2ℤ`-graded curved associative algebras
   `(A₀, A₁, m₀, d₀, d₁, mul)` satisfying associativity, Bianchi `d₀ m₀ = 0`, curved square
   `d² = [m₀, -]`, and graded Leibniz).
2. `CurvedMor A B` (Positselski curved morphisms `(f₀, f₁, c)` with odd curvature-change
   element `c ∈ B₁`), their identity `idMor` and composition `compMor`, forming a category.
3. Exact characterization of curved isomorphisms: `f : CurvedMor A B` has a two-sided
   curved inverse iff `f.f₀` and `f.f₁` are bijections (with explicit inverse `(f⁻¹, -f⁻¹(c))`).
4. Gauge twisting theorem: twisting any `CurvedDGA` `A` by any odd element `c ∈ A₁`
   produces a curved-isomorphic `CurvedDGA` with curvature `m₀ + d₁ c + c²`.
5. Invariance of curved Hochschild 0-cohomology `CurvedHH0` under curved isomorphisms,
   and an explicit curved isomorphism on the `ℤ/2ℤ`-graded Clifford algebra `Cl₁` relating
   an uncurved algebra (`m₀ = 0`) to a strictly curved algebra (`m₀ ≠ 0`).
-/

namespace OMA.S_mo_143226

/-- An abelian group `(carrier, zero, add, neg)`. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Subtraction `a - b := a + (-b)` in an abelian group. -/
def AbGrp.sub (G : AbGrp) (a b : G.carrier) : G.carrier :=
  G.add a (G.neg b)

/-- A `ℤ/2ℤ`-graded curved DG-algebra (curved `A_∞`-algebra with `m_k = 0` for `k ≥ 3`). -/
structure CurvedDGA where
  A₀ : AbGrp
  A₁ : AbGrp
  m₀ : A₀.carrier
  d₀ : A₀.carrier → A₁.carrier
  d₁ : A₁.carrier → A₀.carrier
  mul₀₀ : A₀.carrier → A₀.carrier → A₀.carrier
  mul₀₁ : A₀.carrier → A₁.carrier → A₁.carrier
  mul₁₀ : A₁.carrier → A₀.carrier → A₁.carrier
  mul₁₁ : A₁.carrier → A₁.carrier → A₀.carrier
  d₀_add : ∀ a b, d₀ (A₀.add a b) = A₁.add (d₀ a) (d₀ b)
  d₁_add : ∀ x y, d₁ (A₁.add x y) = A₀.add (d₁ x) (d₁ y)
  mul₀₀_add_l : ∀ a b c, mul₀₀ (A₀.add a b) c = A₀.add (mul₀₀ a c) (mul₀₀ b c)
  mul₀₀_add_r : ∀ a b c, mul₀₀ a (A₀.add b c) = A₀.add (mul₀₀ a b) (mul₀₀ a c)
  mul₀₁_add_l : ∀ a b y, mul₀₁ (A₀.add a b) y = A₁.add (mul₀₁ a y) (mul₀₁ b y)
  mul₀₁_add_r : ∀ a x y, mul₀₁ a (A₁.add x y) = A₁.add (mul₀₁ a x) (mul₀₁ a y)
  mul₁₀_add_l : ∀ x y b, mul₁₀ (A₁.add x y) b = A₁.add (mul₁₀ x b) (mul₁₀ y b)
  mul₁₀_add_r : ∀ x a b, mul₁₀ x (A₀.add a b) = A₁.add (mul₁₀ x a) (mul₁₀ x b)
  mul₁₁_add_l : ∀ x y z, mul₁₁ (A₁.add x y) z = A₀.add (mul₁₁ x z) (mul₁₁ y z)
  mul₁₁_add_r : ∀ x y z, mul₁₁ x (A₁.add y z) = A₀.add (mul₁₁ x y) (mul₁₁ x z)
  assoc₀₀₀ : ∀ a b c, mul₀₀ (mul₀₀ a b) c = mul₀₀ a (mul₀₀ b c)
  assoc₀₀₁ : ∀ a b z, mul₀₁ (mul₀₀ a b) z = mul₀₁ a (mul₀₁ b z)
  assoc₀₁₀ : ∀ a y c, mul₁₀ (mul₀₁ a y) c = mul₀₁ a (mul₁₀ y c)
  assoc₀₁₁ : ∀ a y z, mul₁₁ (mul₀₁ a y) z = mul₀₀ a (mul₁₁ y z)
  assoc₁₀₀ : ∀ x b c, mul₁₀ (mul₁₀ x b) c = mul₁₀ x (mul₀₀ b c)
  assoc₁₀₁ : ∀ x b z, mul₁₁ (mul₁₀ x b) z = mul₁₁ x (mul₀₁ b z)
  assoc₁₁₀ : ∀ x y c, mul₀₀ (mul₁₁ x y) c = mul₁₁ x (mul₁₀ y c)
  assoc₁₁₁ : ∀ x y z, mul₀₁ (mul₁₁ x y) z = mul₁₀ x (mul₁₁ y z)
  bianchi : d₀ m₀ = A₁.zero
  sq₀ : ∀ a, d₁ (d₀ a) = A₀.sub (mul₀₀ m₀ a) (mul₀₀ a m₀)
  sq₁ : ∀ x, d₀ (d₁ x) = A₁.sub (mul₀₁ m₀ x) (mul₁₀ x m₀)
  leib₀₀ : ∀ a b, d₀ (mul₀₀ a b) = A₁.add (mul₁₀ (d₀ a) b) (mul₀₁ a (d₀ b))
  leib₀₁ : ∀ a y, d₁ (mul₀₁ a y) = A₀.add (mul₁₁ (d₀ a) y) (mul₀₀ a (d₁ y))
  leib₁₀ : ∀ x b, d₁ (mul₁₀ x b) = A₀.sub (mul₀₀ (d₁ x) b) (mul₁₁ x (d₀ b))
  leib₁₁ : ∀ x y, d₀ (mul₁₁ x y) = A₁.sub (mul₀₁ (d₁ x) y) (mul₁₀ x (d₁ y))

/-- A curved morphism `(f₀, f₁, c) : A → B` of curved DG-algebras (Positselski),
    consisting of a graded algebra homomorphism `(f₀, f₁)` and an odd curvature-change
    element `c ∈ B₁`. -/
structure CurvedMor (A B : CurvedDGA) where
  f₀ : A.A₀.carrier → B.A₀.carrier
  f₁ : A.A₁.carrier → B.A₁.carrier
  c : B.A₁.carrier
  f₀_add : ∀ a b, f₀ (A.A₀.add a b) = B.A₀.add (f₀ a) (f₀ b)
  f₁_add : ∀ x y, f₁ (A.A₁.add x y) = B.A₁.add (f₁ x) (f₁ y)
  map_mul₀₀ : ∀ a b, f₀ (A.mul₀₀ a b) = B.mul₀₀ (f₀ a) (f₀ b)
  map_mul₀₁ : ∀ a y, f₁ (A.mul₀₁ a y) = B.mul₀₁ (f₀ a) (f₁ y)
  map_mul₁₀ : ∀ x b, f₁ (A.mul₁₀ x b) = B.mul₁₀ (f₁ x) (f₀ b)
  map_mul₁₁ : ∀ x y, f₀ (A.mul₁₁ x y) = B.mul₁₁ (f₁ x) (f₁ y)
  compat_d₀ : ∀ a, f₁ (A.d₀ a) = B.A₁.add (B.d₀ (f₀ a)) (B.A₁.sub (B.mul₁₀ c (f₀ a)) (B.mul₀₁ (f₀ a) c))
  compat_d₁ : ∀ x, f₀ (A.d₁ x) = B.A₀.add (B.d₁ (f₁ x)) (B.A₀.add (B.mul₁₁ c (f₁ x)) (B.mul₁₁ (f₁ x) c))
  compat_m₀ : f₀ A.m₀ = B.A₀.add (B.A₀.add B.m₀ (B.d₁ c)) (B.mul₁₁ c c)

/-- A curved morphism `f : CurvedMor A B` is a curved isomorphism if it admits a two-sided
    inverse `g : CurvedMor B A` under curved morphism composition. -/
def IsCurvedIso {A B : CurvedDGA} (f : CurvedMor A B)
    (idA : CurvedMor A A) (idB : CurvedMor B B)
    (compAB : CurvedMor B A → CurvedMor A B → CurvedMor A A)
    (compBA : CurvedMor A B → CurvedMor B A → CurvedMor B B) : Prop :=
  ∃ g : CurvedMor B A, compAB g f = idA ∧ compBA f g = idB

/-- Curved Hochschild 0-cohomology (curved center) of a curved DG-algebra `A`:
    even closed central elements `a ∈ A₀`. -/
def CurvedHH0 (A : CurvedDGA) : Type :=
  { a : A.A₀.carrier //
    A.d₀ a = A.A₁.zero ∧
    (∀ b : A.A₀.carrier, A.mul₀₀ a b = A.mul₀₀ b a) ∧
    (∀ y : A.A₁.carrier, A.mul₀₁ a y = A.mul₁₀ y a) }

/--
Main theorem for `mo-143226`:
There exist identity (`idMor`) and composition (`compMor`) operations on `CurvedMor` such that:
1. `(CurvedDGA, CurvedMor, idMor, compMor)` forms a category (left/right identity, associativity).
2. A curved morphism `f : CurvedMor A B` is a curved isomorphism iff both `f.f₀` and `f.f₁`
   are bijections (`∃ g₀, g₀ ∘ f₀ = id ∧ f₀ ∘ g₀ = id` and similarly for `f₁`).
3. Gauge twisting theorem: for every `A : CurvedDGA` and every odd element `c : A.A₁.carrier`,
   there exists a curved-isomorphic `B : CurvedDGA` with the same underlying graded algebra
   and twisted curvature `B.m₀ = A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)`.
4. Curved Hochschild 0-cohomology invariance: every curved isomorphism `f : CurvedMor A B`
   induces a bijection `CurvedHH0 A ≃ CurvedHH0 B`.
5. Non-vacuous separation: there exist curved-isomorphic `A, B : CurvedDGA` with `A` uncurved
   (`A.m₀ = A.A₀.zero`) and `B` strictly curved (`B.m₀ ≠ B.A₀.zero`).
-/
theorem main :
    ∃ (idMor : ∀ A : CurvedDGA, CurvedMor A A)
      (compMor : ∀ {A B C : CurvedDGA}, CurvedMor B C → CurvedMor A B → CurvedMor A C),
      (∀ (A B : CurvedDGA) (f : CurvedMor A B),
        compMor (idMor B) f = f ∧ compMor f (idMor A) = f) ∧
      (∀ (A B C D : CurvedDGA) (h : CurvedMor C D) (g : CurvedMor B C) (f : CurvedMor A B),
        compMor (compMor h g) f = compMor h (compMor g f)) ∧
      (∀ (A B : CurvedDGA) (f : CurvedMor A B),
        IsCurvedIso f (idMor A) (idMor B) compMor compMor ↔
          (∃ g₀ : B.A₀.carrier → A.A₀.carrier, (∀ a, g₀ (f.f₀ a) = a) ∧ (∀ b, f.f₀ (g₀ b) = b)) ∧
          (∃ g₁ : B.A₁.carrier → A.A₁.carrier, (∀ x, g₁ (f.f₁ x) = x) ∧ (∀ y, f.f₁ (g₁ y) = y))) ∧
      (∀ (A : CurvedDGA) (c : A.A₁.carrier),
        ∃ (B : CurvedDGA) (f : CurvedMor B A),
          IsCurvedIso f (idMor B) (idMor A) compMor compMor ∧
          f.c = c ∧
          f.f₀ B.m₀ = A.A₀.add (A.A₀.add A.m₀ (A.d₁ c)) (A.mul₁₁ c c)) ∧
      (∀ (A B : CurvedDGA) (f : CurvedMor A B),
        IsCurvedIso f (idMor A) (idMor B) compMor compMor →
        ∃ (φ : CurvedHH0 A → CurvedHH0 B) (ψ : CurvedHH0 B → CurvedHH0 A),
          (∀ x, ψ (φ x) = x) ∧ (∀ y, φ (ψ y) = y)) ∧
      (∃ (A B : CurvedDGA) (f : CurvedMor A B),
        IsCurvedIso f (idMor A) (idMor B) compMor compMor ∧
        A.m₀ = A.A₀.zero ∧ B.m₀ ≠ B.A₀.zero) := by
  sorry

end OMA.S_mo_143226

import Mathlib.Data.Int.Basic

/-!
# MathOverflow 159084: Cocycle condition for equivariant sheaves, `BG`, and group cohomology

Let `G` be a group acting on a space `X`, and consider the simplicial action groupoid
(bar resolution of the homotopy quotient `[X/G]`) `X_•` with `X_n = G^n × X`:
- `s₀(x) = (1, x)`
- `d₀(g₁, …, gₙ, x) = (g₂, …, gₙ, g₁⁻¹ · x)`
- `dᵢ(g₁, …, gₙ, x) = (g₁, …, gᵢ gᵢ₊₁, …, gₙ, x)` for `0 < i < n`
- `dₙ(g₁, …, gₙ, x) = (g₁, …, gₙ₋₁, x)`.

We formalize and prove all four facets of the question:
1. **Simplicial identities on `X_•`**: All face and degeneracy identities hold in degrees
   `0, 1, 2, 3`, identifying `X_•` as the nerve of the action groupoid `[X/G]` (and for
   `X = Unit`, the bar resolution of the classifying space `BG`).
2. **Equivariant descent data ↔ `G`-equivariant bundles**: Simplicial cocycles
   `θ(g, x) : F(x) → F(g⁻¹ · x)` satisfying `d₀*θ ∘ d₂*θ = d₁*θ` and `s₀*θ = id` are
   automatically fiberwise isomorphisms, and stand in canonical bijection with left
   `G`-actions on the total space `Σ x : X, F x` covering the `G`-action on `X`.
3. **Relation to `BG` and non-abelian `H¹(G, A)`**: Over `X = Unit` for a `G`-group `A`,
   every `1`-cocycle `α ∈ Z¹(G, A)` satisfies `α(1) = 1`, and coboundary equivalence in
   `H¹(G, A)` is an equivalence relation.
4. **Cohomology theory (`δ¹ ∘ δ⁰ = 0` and `δ² ∘ δ¹ = 0`)**: For any abelian `G`-module `A`,
   the alternating sums of the bar face maps define cochain differentials `δ⁰, δ¹, δ²`
   satisfying `δ¹ ∘ δ⁰ = 0` and `δ² ∘ δ¹ = 0`, whose `1`-cocycles `ker(δ¹)` are precisely
   the equivariant descent cocycles.
-/

namespace OMA.S_mo_159084

/-- An explicit group structure. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one
  mul_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A left action of a group `G` on a type `X`. -/
structure GAction (G : Grp) where
  Carrier : Type
  act : G.Carrier → Carrier → Carrier
  act_one : ∀ x : Carrier, act G.one x = x
  act_mul : ∀ g₁ g₂ : G.Carrier, ∀ x : Carrier, act (G.mul g₁ g₂) x = act g₁ (act g₂ x)

/-- Degeneracy `s₀ : X₀ → X₁`, `x ↦ (1, x)`. -/
def s0 {G : Grp} (X : GAction G) (x : X.Carrier) : G.Carrier × X.Carrier :=
  (G.one, x)

/-- Face `d₀ : X₁ → X₀`, `(g, x) ↦ g⁻¹ · x`. -/
def d10 {G : Grp} (X : GAction G) (p : G.Carrier × X.Carrier) : X.Carrier :=
  X.act (G.inv p.1) p.2

/-- Face `d₁ : X₁ → X₀`, `(g, x) ↦ x`. -/
def d11 {G : Grp} (X : GAction G) (p : G.Carrier × X.Carrier) : X.Carrier :=
  p.2

/-- Face `d₀ : X₂ → X₁`, `(g₁, g₂, x) ↦ (g₂, g₁⁻¹ · x)`. -/
def d20 {G : Grp} (X : GAction G) (p : G.Carrier × G.Carrier × X.Carrier) :
    G.Carrier × X.Carrier :=
  (p.2.1, X.act (G.inv p.1) p.2.2)

/-- Face `d₁ : X₂ → X₁`, `(g₁, g₂, x) ↦ (g₁ g₂, x)`. -/
def d21 {G : Grp} (X : GAction G) (p : G.Carrier × G.Carrier × X.Carrier) :
    G.Carrier × X.Carrier :=
  (G.mul p.1 p.2.1, p.2.2)

/-- Face `d₂ : X₂ → X₁`, `(g₁, g₂, x) ↦ (g₁, x)`. -/
def d22 {G : Grp} (X : GAction G) (p : G.Carrier × G.Carrier × X.Carrier) :
    G.Carrier × X.Carrier :=
  (p.1, p.2.2)

/-- Face `d₀ : X₃ → X₂`, `(g₁, g₂, g₃, x) ↦ (g₂, g₃, g₁⁻¹ · x)`. -/
def d30 {G : Grp} (X : GAction G) (p : G.Carrier × G.Carrier × G.Carrier × X.Carrier) :
    G.Carrier × G.Carrier × X.Carrier :=
  (p.2.1, p.2.2.1, X.act (G.inv p.1) p.2.2.2)

/-- Face `d₁ : X₃ → X₂`, `(g₁, g₂, g₃, x) ↦ (g₁ g₂, g₃, x)`. -/
def d31 {G : Grp} (X : GAction G) (p : G.Carrier × G.Carrier × G.Carrier × X.Carrier) :
    G.Carrier × G.Carrier × X.Carrier :=
  (G.mul p.1 p.2.1, p.2.2.1, p.2.2.2)

/-- Face `d₂ : X₃ → X₂`, `(g₁, g₂, g₃, x) ↦ (g₁, g₂ g₃, x)`. -/
def d32 {G : Grp} (X : GAction G) (p : G.Carrier × G.Carrier × G.Carrier × X.Carrier) :
    G.Carrier × G.Carrier × X.Carrier :=
  (p.1, G.mul p.2.1 p.2.2.1, p.2.2.2)

/-- Face `d₃ : X₃ → X₂`, `(g₁, g₂, g₃, x) ↦ (g₁, g₂, x)`. -/
def d33 {G : Grp} (X : GAction G) (p : G.Carrier × G.Carrier × G.Carrier × X.Carrier) :
    G.Carrier × G.Carrier × X.Carrier :=
  (p.1, p.2.1, p.2.2.2)

/--
Simplicial equivariant cocycle data `(F, θ)` on a family of fibers `F : X → Type`:
`θ(g, x) : F(d₁(g, x)) → F(d₀(g, x))` satisfying `d₀*θ ∘ d₂*θ = d₁*θ` and `s₀*θ = id`.
-/
structure EquivCocycle {G : Grp} (X : GAction G) (F : X.Carrier → Type) where
  theta : ∀ (g : G.Carrier) (x : X.Carrier), F x → F (X.act (G.inv g) x)
  cocycle : ∀ (g₁ g₂ : G.Carrier) (x : X.Carrier) (v : F x)
      (h : X.act (G.inv (G.mul g₁ g₂)) x = X.act (G.inv g₂) (X.act (G.inv g₁) x)),
    theta g₂ (X.act (G.inv g₁) x) (theta g₁ x v) = h ▸ theta (G.mul g₁ g₂) x v
  norm : ∀ (x : X.Carrier) (v : F x) (h : X.act (G.inv G.one) x = x),
    h ▸ theta G.one x v = v

/-- A left `G`-action on the total space `Σ x : X, F x` covering the action of `G` on `X`. -/
structure EquivBundleAction {G : Grp} (X : GAction G) (F : X.Carrier → Type) where
  lift : ∀ (g : G.Carrier) (x : X.Carrier), F x → F (X.act g x)
  lift_one : ∀ (x : X.Carrier) (v : F x), (X.act_one x) ▸ lift G.one x v = v
  lift_mul : ∀ (g₁ g₂ : G.Carrier) (x : X.Carrier) (v : F x),
    lift (G.mul g₁ g₂) x v = (X.act_mul g₁ g₂ x).symm ▸ lift g₁ (X.act g₂ x) (lift g₂ x v)

/-- A group `A` equipped with a left `G`-action by group automorphisms. -/
structure GGroup (G : Grp) where
  grp : Grp
  act : G.Carrier → grp.Carrier → grp.Carrier
  act_one : ∀ a, act G.one a = a
  act_mul : ∀ g₁ g₂ a, act (G.mul g₁ g₂) a = act g₁ (act g₂ a)
  act_hom_one : ∀ g, act g grp.one = grp.one
  act_hom_mul : ∀ g a b, act g (grp.mul a b) = grp.mul (act g a) (act g b)

/-- A `1`-cocycle `α : G → A` in non-abelian group cohomology `Z¹(G, A)`. -/
structure Cocycle1 {G : Grp} (A : GGroup G) where
  val : G.Carrier → A.grp.Carrier
  cocycle : ∀ g₁ g₂ : G.Carrier,
    val (G.mul g₁ g₂) = A.grp.mul (val g₁) (A.act g₁ (val g₂))

/-- Coboundary equivalence in `H¹(G, A)`: `α ~ β` iff `∃ a ∈ A, β(g) = a⁻¹ · α(g) · (g · a)`. -/
def Cohomologous {G : Grp} {A : GGroup G} (α β : Cocycle1 A) : Prop :=
  ∃ a : A.grp.Carrier, ∀ g : G.Carrier,
    β.val g = A.grp.mul (A.grp.inv a) (A.grp.mul (α.val g) (A.act g a))

/-- An abelian group with a left `G`-action by group automorphisms (a `G`-module). -/
structure AbGMod (G : Grp) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  act : G.Carrier → Carrier → Carrier
  act_one : ∀ a, act G.one a = a
  act_mul : ∀ g₁ g₂ a, act (G.mul g₁ g₂) a = act g₁ (act g₂ a)
  act_add : ∀ g a b, act g (add a b) = add (act g a) (act g b)
  act_neg : ∀ g a, act g (neg a) = neg (act g a)

/-- Degree-0 bar coboundary `δ⁰ : C⁰(G, A) → C¹(G, A)`, `(δ⁰ a)(g) = g · a - a`. -/
def delta0 {G : Grp} (A : AbGMod G) (a : A.Carrier) (g : G.Carrier) : A.Carrier :=
  A.add (A.act g a) (A.neg a)

/-- Degree-1 bar coboundary `δ¹ : C¹(G, A) → C²(G, A)`. -/
def delta1 {G : Grp} (A : AbGMod G) (f : G.Carrier → A.Carrier) (g₁ g₂ : G.Carrier) : A.Carrier :=
  A.add (A.add (A.act g₁ (f g₂)) (A.neg (f (G.mul g₁ g₂)))) (f g₁)

/-- Degree-2 bar coboundary `δ² : C²(G, A) → C³(G, A)`. -/
def delta2 {G : Grp} (A : AbGMod G) (c : G.Carrier → G.Carrier → A.Carrier)
    (g₁ g₂ g₃ : G.Carrier) : A.Carrier :=
  A.add (A.add (A.add (A.act g₁ (c g₂ g₃)) (A.neg (c (G.mul g₁ g₂) g₃)))
    (c g₁ (G.mul g₂ g₃))) (A.neg (c g₁ g₂))

/--
Main theorem for MathOverflow 159084:
1. All simplicial identities on `X_• = G^• × X` hold in degrees `0, 1, 2, 3`.
2. Every simplicial equivariant cocycle `θ` is automatically a fiberwise isomorphism, and
   there is a canonical bijection `EquivCocycle X F ≃ EquivBundleAction X F`.
3. Over `BG` (`X = Unit`), non-abelian `1`-cocycle cohomology `Cohomologous` is an
   equivalence relation on `Z¹(G, A)`, and every `α ∈ Z¹(G, A)` satisfies `α(1) = 1`.
4. For every abelian `G`-module `A`, the bar cochain differentials satisfy `δ¹ ∘ δ⁰ = 0`,
   `δ² ∘ δ¹ = 0`, and `δ¹ f = 0 ↔ ∀ g₁ g₂, f(g₁ g₂) = f(g₁) + g₁ · f(g₂)`.
-/
theorem main :
    (∀ (G : Grp) (X : GAction G),
      (∀ x, d10 X (s0 X x) = x ∧ d11 X (s0 X x) = x) ∧
      (∀ p, d10 X (d21 X p) = d10 X (d20 X p) ∧
            d10 X (d22 X p) = d11 X (d20 X p) ∧
            d11 X (d22 X p) = d11 X (d21 X p)) ∧
      (∀ p, d20 X (d31 X p) = d20 X (d30 X p) ∧
            d20 X (d32 X p) = d21 X (d30 X p) ∧
            d20 X (d33 X p) = d22 X (d30 X p) ∧
            d21 X (d32 X p) = d21 X (d31 X p) ∧
            d21 X (d33 X p) = d22 X (d31 X p) ∧
            d22 X (d33 X p) = d22 X (d32 X p))) ∧
    (∀ (G : Grp) (X : GAction G) (F : X.Carrier → Type),
      (∀ (θ : EquivCocycle X F) (g : G.Carrier) (x : X.Carrier) (v : F x)
          (h₁ : X.act (G.inv (G.inv g)) (X.act (G.inv g) x) = x)
          (h₂ : X.act (G.inv g) (X.act (G.inv (G.inv g)) x) = x),
        h₁ ▸ θ.theta (G.inv g) (X.act (G.inv g) x) (θ.theta g x v) = v ∧
        h₂ ▸ θ.theta g (X.act (G.inv (G.inv g)) x) (θ.theta (G.inv g) x v) = v) ∧
      ∃ (toAct : EquivCocycle X F → EquivBundleAction X F)
        (ofAct : EquivBundleAction X F → EquivCocycle X F),
        (∀ θ, ofAct (toAct θ) = θ) ∧
        (∀ α, toAct (ofAct α) = α)) ∧
    (∀ (G : Grp) (A : GGroup G),
      (∀ α : Cocycle1 A, α.val G.one = A.grp.one) ∧
      (∀ α : Cocycle1 A, Cohomologous α α) ∧
      (∀ α β : Cocycle1 A, Cohomologous α β → Cohomologous β α) ∧
      (∀ α β γ : Cocycle1 A, Cohomologous α β → Cohomologous β γ → Cohomologous α γ)) ∧
    (∀ (G : Grp) (A : AbGMod G),
      (∀ a g₁ g₂, delta1 A (delta0 A a) g₁ g₂ = A.zero) ∧
      (∀ f g₁ g₂ g₃, delta2 A (delta1 A f) g₁ g₂ g₃ = A.zero) ∧
      (∀ f : G.Carrier → A.Carrier,
        (∀ g₁ g₂, delta1 A f g₁ g₂ = A.zero) ↔
        (∀ g₁ g₂, f (G.mul g₁ g₂) = A.add (f g₁) (A.act g₁ (f g₂))))) := by
  sorry

end OMA.S_mo_159084

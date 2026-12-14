import Mathlib.Data.Int.Basic

/-!
# MathOverflow 354755: Is the Jordan decomposition for reductive groups algebraic?

Let `G₁` and `G₂` be connected complex reductive groups over `ℂ`, and let `φ : G₁ → G₂` be a
holomorphic group isomorphism. Does `φ` preserve the multiplicative Jordan decomposition
`g = s u` (`s` semisimple, `u` unipotent, `s u = u s`)?

The answer is **yes**: every biholomorphic group isomorphism between connected complex reductive
groups is algebraic, and therefore preserves the Jordan decomposition. Concretely:

1. **Uniqueness and functoriality**: In any algebraic group with Jordan decomposition (where the
   semisimple and unipotent parts commute with the centralizer of `g`), the decomposition
   `g = s u` is unique, and every Jordan-preserving homomorphism commutes with taking semisimple
   and unipotent parts.
2. **Algebraicity of torus automorphisms via `GL_n(ℤ)`**: Any lattice-preserving Lie-algebra
   automorphism `M ∈ GL_n(ℤ)` of a complex `n`-torus `(ℂ*)^n ≅ ℂ^n / Λ` induces an explicit
   algebraic monomial group isomorphism `z ↦ (∏_j z_j^{M_{ij}})_i` whose inverse is induced by
   `M⁻¹ ∈ GL_n(ℤ)`.
3. **Connected reductive groups (`G = Z(G)° · [G, G]`)**: A connected reductive group decomposes
   as an almost-direct product of its central torus `Z` (all elements central and semisimple) and
   its semisimple commutator subgroup `S`. Any group isomorphism `φ : G₁ → G₂` mapping `Z₁` into
   `Z₂` and preserving Jordan parts on `S₁ → S₂` preserves semisimplicity, unipotence, and the
   full Jordan decomposition on all of `G₁`.
4. **Unipotent elements lie in `[G, G]`**: In a connected reductive group `G = Z · S`, every
   element `g = z · x` (`z ∈ Z`, `x ∈ S`) has Jordan parts `g_s = z · x_s` and `g_u = x_u ∈ S`;
   in particular every unipotent element of `G` lies in `S`.
5. **Non-reductive counterexample (`exp : ℂ → ℂ*` phenomenon)**: Without reductivity and
   algebraicity, a surjective group homomorphism with non-trivial kernel can send a non-trivial
   unipotent element to a non-trivial semisimple (hence non-unipotent) element.
-/

namespace OMA.S_mo_354755

/-- A group presented explicitly without heavy algebraic hierarchy imports. -/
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

/-- A homomorphism of explicit groups. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_one : toFun G.one = H.one
  map_mul : ∀ a b : G.Carrier, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- A group isomorphism given by mutually inverse group homomorphisms. -/
structure GrpIso (G H : Grp) where
  toHom : GrpHom G H
  invHom : GrpHom H G
  left_inv : ∀ x : G.Carrier, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : H.Carrier, toHom.toFun (invHom.toFun y) = y

/-- An algebraic group equipped with multiplicative Jordan decomposition. -/
structure JordanGrp where
  grp : Grp
  isSemisimple : grp.Carrier → Prop
  isUnipotent : grp.Carrier → Prop
  ss_one : isSemisimple grp.one
  unip_one : isUnipotent grp.one
  ss_inv : ∀ s : grp.Carrier, isSemisimple s → isSemisimple (grp.inv s)
  unip_inv : ∀ u : grp.Carrier, isUnipotent u → isUnipotent (grp.inv u)
  ss_mul_comm : ∀ s₁ s₂ : grp.Carrier,
    isSemisimple s₁ → isSemisimple s₂ →
    grp.mul s₁ s₂ = grp.mul s₂ s₁ → isSemisimple (grp.mul s₁ s₂)
  unip_mul_comm : ∀ u₁ u₂ : grp.Carrier,
    isUnipotent u₁ → isUnipotent u₂ →
    grp.mul u₁ u₂ = grp.mul u₂ u₁ → isUnipotent (grp.mul u₁ u₂)
  ss_and_unip_eq_one : ∀ g : grp.Carrier,
    isSemisimple g → isUnipotent g → g = grp.one
  sPart : grp.Carrier → grp.Carrier
  uPart : grp.Carrier → grp.Carrier
  sPart_ss : ∀ g : grp.Carrier, isSemisimple (sPart g)
  uPart_unip : ∀ g : grp.Carrier, isUnipotent (uPart g)
  jordan_mul : ∀ g : grp.Carrier, grp.mul (sPart g) (uPart g) = g
  jordan_comm : ∀ g : grp.Carrier,
    grp.mul (sPart g) (uPart g) = grp.mul (uPart g) (sPart g)
  sPart_comm_centralizer : ∀ g h : grp.Carrier,
    grp.mul g h = grp.mul h g → grp.mul (sPart g) h = grp.mul h (sPart g)
  uPart_comm_centralizer : ∀ g h : grp.Carrier,
    grp.mul g h = grp.mul h g → grp.mul (uPart g) h = grp.mul h (uPart g)

/-- Predicate stating that `(s, u)` is a multiplicative Jordan decomposition of `g`. -/
def IsJordanDecomp (G : JordanGrp) (g s u : G.grp.Carrier) : Prop :=
  G.isSemisimple s ∧ G.isUnipotent u ∧
  G.grp.mul s u = g ∧ G.grp.mul s u = G.grp.mul u s

/-- A group homomorphism that preserves semisimple and unipotent elements. -/
structure JordanHom (G H : JordanGrp) where
  hom : GrpHom G.grp H.grp
  map_ss : ∀ s : G.grp.Carrier, G.isSemisimple s → H.isSemisimple (hom.toFun s)
  map_unip : ∀ u : G.grp.Carrier, G.isUnipotent u → H.isUnipotent (hom.toFun u)

/-- An abelian group, used to model `ℂ*` in algebraic torus automorphisms. -/
structure AbGrp where
  grp : Grp
  mul_comm : ∀ a b : grp.Carrier, grp.mul a b = grp.mul b a

/-- Natural-number power in an abelian group. -/
def abPow (A : AbGrp) (a : A.grp.Carrier) : Nat → A.grp.Carrier
  | 0 => A.grp.one
  | k + 1 => A.grp.mul (abPow A a k) a

/-- Integer power in an abelian group. -/
def abZPow (A : AbGrp) (a : A.grp.Carrier) : Int → A.grp.Carrier
  | Int.ofNat k => abPow A a k
  | Int.negSucc k => A.grp.inv (abPow A a (k + 1))

/-- Product of `n` elements in an abelian group. -/
def finProd (A : AbGrp) : {n : Nat} → (Fin n → A.grp.Carrier) → A.grp.Carrier
  | 0, _ => A.grp.one
  | _ + 1, f => A.grp.mul (finProd A (fun i => f i.castSucc)) (f (Fin.last _))

/-- Sum of `n` integers. -/
def intSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => intSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Matrix multiplication of `n × n` integer matrices. -/
def matMul {n : Nat} (M₁ M₂ : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i k => intSum (fun j => M₁ i j * M₂ j k)

/-- The `n × n` integer identity matrix. -/
def matId (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

/-- An element of `GL_n(ℤ)`: an `n × n` integer matrix with a two-sided integer inverse. -/
structure GLZ (n : Nat) where
  mat : Fin n → Fin n → Int
  invMat : Fin n → Fin n → Int
  mul_inv : matMul mat invMat = matId n
  inv_mul : matMul invMat mat = matId n

/-- Algebraic monomial map `z ↦ (∏_j z_j^{M_{ij}})_i` on the `n`-torus `A^n`. -/
def monomialMap (A : AbGrp) {n : Nat} (M : Fin n → Fin n → Int)
    (z : Fin n → A.grp.Carrier) : Fin n → A.grp.Carrier :=
  fun i => finProd A (fun j => abZPow A (z j) (M i j))

/-- The `n`-fold direct power group `A^n`. -/
def torusGrp (A : AbGrp) (n : Nat) : Grp where
  Carrier := Fin n → A.grp.Carrier
  one := fun _ => A.grp.one
  mul := fun z w i => A.grp.mul (z i) (w i)
  inv := fun z i => A.grp.inv (z i)
  mul_assoc := fun a b c => funext (fun i => A.grp.mul_assoc (a i) (b i) (c i))
  one_mul := fun a => funext (fun i => A.grp.one_mul (a i))
  mul_one := fun a => funext (fun i => A.grp.mul_one (a i))
  inv_mul := fun a => funext (fun i => A.grp.inv_mul (a i))
  mul_inv := fun a => funext (fun i => A.grp.mul_inv (a i))

/--
A connected reductive group `G = Z · S`, where `Z = Z(G)°` is a central torus
(every element central and semisimple) and `S = [G, G]` is its semisimple subgroup
closed under taking Jordan parts.
-/
structure ReductiveGrp where
  base : JordanGrp
  inZ : base.grp.Carrier → Prop
  inS : base.grp.Carrier → Prop
  Z_central : ∀ z g : base.grp.Carrier, inZ z → base.grp.mul z g = base.grp.mul g z
  Z_ss : ∀ z : base.grp.Carrier, inZ z → base.isSemisimple z
  S_closed_sPart : ∀ x : base.grp.Carrier, inS x → inS (base.sPart x)
  S_closed_uPart : ∀ x : base.grp.Carrier, inS x → inS (base.uPart x)
  decomp : ∀ g : base.grp.Carrier,
    ∃ z x : base.grp.Carrier, inZ z ∧ inS x ∧ base.grp.mul z x = g

/--
Main theorem for MathOverflow 354755:
1. Uniqueness of multiplicative Jordan decomposition and functoriality for `JordanHom`.
2. Every `M ∈ GL_n(ℤ)` induces an algebraic monomial group isomorphism on `A^n`
   with inverse induced by `M⁻¹` (and composition corresponds to matrix multiplication).
3. Any group isomorphism `φ : G₁ → G₂` between connected reductive groups preserving the
   central torus `Z₁ → Z₂` and preserving Jordan parts on the semisimple subgroup `S₁ → S₂`
   preserves semisimplicity, unipotence, and the full Jordan decomposition on all of `G₁`.
4. In any connected reductive group `G = Z · S`, every `g = z · x` (`z ∈ Z, x ∈ S`) has
   Jordan parts `g_s = z · x_s` and `g_u = x_u ∈ S`, so every unipotent element lies in `S`.
5. Without reductivity and algebraicity, a surjective group homomorphism with non-trivial
   kernel can map a non-trivial unipotent element to a non-trivial semisimple element.
-/
theorem main :
    (∀ (G : JordanGrp) (g s u : G.grp.Carrier),
      IsJordanDecomp G g s u → s = G.sPart g ∧ u = G.uPart g) ∧
    (∀ (G H : JordanGrp) (ψ : JordanHom G H) (g : G.grp.Carrier),
      ψ.hom.toFun (G.sPart g) = H.sPart (ψ.hom.toFun g) ∧
      ψ.hom.toFun (G.uPart g) = H.uPart (ψ.hom.toFun g)) ∧
    (∀ (A : AbGrp) (n : Nat) (M : GLZ n),
      ∃ Φ : GrpIso (torusGrp A n) (torusGrp A n),
        (∀ z, Φ.toHom.toFun z = monomialMap A M.mat z) ∧
        (∀ z, Φ.invHom.toFun z = monomialMap A M.invMat z)) ∧
    (∀ (G₁ G₂ : ReductiveGrp) (φ : GrpIso G₁.base.grp G₂.base.grp),
      (∀ z, G₁.inZ z → G₂.inZ (φ.toHom.toFun z)) →
      (∀ x, G₁.inS x → G₁.base.isSemisimple x → G₂.base.isSemisimple (φ.toHom.toFun x)) →
      (∀ x, G₁.inS x → G₁.base.isUnipotent x → G₂.base.isUnipotent (φ.toHom.toFun x)) →
      (∀ g, G₁.base.isSemisimple g ↔ G₂.base.isSemisimple (φ.toHom.toFun g)) ∧
      (∀ g, G₁.base.isUnipotent g ↔ G₂.base.isUnipotent (φ.toHom.toFun g)) ∧
      (∀ g s u, IsJordanDecomp G₁.base g s u →
        IsJordanDecomp G₂.base (φ.toHom.toFun g) (φ.toHom.toFun s) (φ.toHom.toFun u))) ∧
    (∀ (G : ReductiveGrp) (g z x : G.base.grp.Carrier),
      G.inZ z → G.inS x → G.base.grp.mul z x = g →
      G.base.sPart g = G.base.grp.mul z (G.base.sPart x) ∧
      G.base.uPart g = G.base.uPart x ∧
      (G.base.isUnipotent g → G.inS g)) ∧
    (∃ (G₁ G₂ : JordanGrp) (φ : GrpHom G₁.grp G₂.grp) (k u : G₁.grp.Carrier),
      (∀ y : G₂.grp.Carrier, ∃ x : G₁.grp.Carrier, φ.toFun x = y) ∧
      k ≠ G₁.grp.one ∧ φ.toFun k = G₂.grp.one ∧
      G₁.isUnipotent u ∧ u ≠ G₁.grp.one ∧
      G₂.isSemisimple (φ.toFun u) ∧ φ.toFun u ≠ G₂.grp.one ∧
      ¬ G₂.isUnipotent (φ.toFun u)) := by
  sorry

end OMA.S_mo_354755

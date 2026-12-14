import Mathlib

/-!
# Maulik–Nekrasov–Okounkov–Pandharipande conjecture

Source: https://en.wikipedia.org/wiki/Maulik–Nekrasov–Okounkov–Pandharipande_conjecture
Credit: @Eloitor

The linked article refers to MNOP I, arXiv:math/0312059 §§1.2–1.4.
For general nonsingular projective threefolds we use the primary correspondence
in MNOP II, arXiv:math/0406092 §§2.1–2.3, Conjectures 2 and 3 restricted
to primary fields. This is the absolute correspondence in the article,
with the original Calabi–Yau identity at d = 0 and no insertions.

## Reading the geometric definitions

* `GWCount` and `DTCount` express virtual integrals as relations, so the
  formulation does not require choices of canonical representatives. Each
  coefficient requires a presentation of the corresponding moduli problem
  over the specified X, including the universal family over nonreduced bases.
  Homology classes use integral singular chains. The insertions and virtual
  intersection calculations use rational cohomology.
* `GWAtlas` uses the quotient description of stable maps. One may frame
  the sections of a sufficiently high power of the marked relative dualizing
  sheaf twisted by the pullback of a sufficiently positive line on X.
  This construction works on disconnected domains with no constant connected
  component as well. See Fulton–Pandharipande, arXiv:alg-geom/9608011,
  and Abramovich–Graber–Olsson–Tseng, arXiv:math/0502253, for the quotient
  and embedding constructions. `DTAtlas` uses the Hilbert functor.
* `VirtualIntegral` uses the normal cone formula of Siebert,
  arXiv:math/0509076, Introduction and §4. The cone retains scheme structure.
  For integration on a component of its projective completion modulo G,
  take a generically finite scheme cover and resolve it. See Alper,
  Stacks and Moduli (31 January 2023 draft), §4.5 on covers of Deligne–Mumford stacks.
  The generic degree is measured after base change to the atlas.
* `GWCharacter` and `DTCharacter` compute the two virtual tangent classes
  by Grothendieck–Riemann–Roch on those smooth covers. Thus no comparison
  between virtual classes, or between their degrees, is built into the data.
  `Character` specifies the ordinary Chern character by the splitting principle.
* `PrimaryIdentity` compares expansions of one rational function at two
  different points. In particular the substitution is never applied to an
  arbitrary infinite Laurent series.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_wp_maulik_nekrasov_okounkov_pandharipande_conjecture

noncomputable section

abbrev pt := Spec (CommRingCat.of ℂ)
abbrev Base := Over pt
abbrev point : Base := Over.mk (𝟙 pt)
abbrev Points (X : Base) := point ⟶ X
abbrev Reg (X : Base) := ↥Γ(X.left, ⊤)

def evalReg {X : Base} (x : Points X) (s : Reg X) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (x.left.appTop s)

/-- Complex topology, characterized locally by all regular functions on affine opens. -/
def ComplexOpen {X : Base} (U : Set (Points X)) : Prop :=
  ∀ x ∈ U, ∃ (V : Base) (j : V ⟶ X) (v : Points V) (n : ℕ)
    (f : Fin n → Reg V) (W : Set (Fin n → ℂ)),
    IsAffine V.left ∧ IsOpenImmersion j.left ∧ v ≫ j = x ∧ IsOpen W ∧
    (fun i => evalReg v (f i)) ∈ W ∧
    ∀ w : Points V, (fun i => evalReg w (f i)) ∈ W → w ≫ j ∈ U

abbrev Grading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ

def projectiveSpace (n : ℕ) : Base :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n+1)) (R := ℂ)
  let c : ℂ →+* Grading n 0 :=
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ _⟩
      map_one' := Subtype.ext MvPolynomial.C.map_one
      map_zero' := Subtype.ext MvPolynomial.C.map_zero
      map_add' := fun a b => Subtype.ext (MvPolynomial.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (MvPolynomial.C.map_mul a b) }
  Over.mk (Proj.toSpecZero (Grading n) ≫ Spec.map (CommRingCat.ofHom c))

def Projective (X : Base) : Prop :=
  ∃ (n : ℕ) (j : X ⟶ projectiveSpace n), IsClosedImmersion j.left

def Dim (X : Base) (d : ℕ) : Prop := topologicalKrullDim X.left = d

def Variety (X : Base) (d : ℕ) : Prop :=
  Projective X ∧ Smooth X.hom ∧ IsIntegral X.left ∧ Dim X d

/-- An irreducible component with its reduced induced structure. -/
def Component {V X : Base} (j : V ⟶ X) : Prop :=
  IsClosedImmersion j.left ∧ IsIntegral V.left ∧
    Set.range (fun x : V.left => j.left x) ∈ irreducibleComponents X.left

/-- Scheme-theoretic multiplicity at the generic point. -/
def Multiplicity {V X : Base} (j : V ⟶ X) (m : ℕ) : Prop :=
  ∃ η : V.left, IsGenericPoint η Set.univ ∧
    let A := X.left.presheaf.stalk (j.left η)
    Module.length (↥A) (↥A) = m

abbrev plane := MvPolynomial (Fin 2) ℂ

/-- Étale local model for a node, with its smooth locus included. -/
def axes : Base :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ
    (plane ⧸ Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set plane)))))

def Nodal (C : Base) : Prop :=
  IsReduced C.left ∧ Projective C ∧
  (∀ (V : Base) (j : V ⟶ C), Component j → Dim V 1) ∧
  ∀ x : Points C, ∃ (W : Base) (w : Points W) (u : W ⟶ C),
    w ≫ u = x ∧ Etale u.left ∧
    (Smooth W.hom ∨ ∃ v : W ⟶ axes, Etale v.left)

structure MapFamily (X S : Base) (r : ℕ) where
  domain : Base
  p : domain ⟶ S
  f : domain ⟶ X
  marks : Fin r → (S ⟶ domain)
  sections : ∀ i, marks i ≫ p = 𝟙 S
  proper : IsProper p.left
  flat : Flat p.left

def MapFamily.IsBaseChange {X S T : Base} {r : ℕ}
    (A : MapFamily X S r) (B : MapFamily X T r) (h : T ⟶ S)
    (u : B.domain ⟶ A.domain) : Prop :=
  IsPullback u.left B.p.left A.p.left h.left ∧ u ≫ A.f = B.f ∧
    ∀ i, B.marks i ≫ u = h ≫ A.marks i

/-- Finite automorphism group, with no restriction on contracted irreducible
components beyond stability. Every connected component has positive degree. -/
def Stable {X : Base} {r : ℕ} (A : MapFamily X point r) : Prop :=
  Nodal A.domain ∧ Function.Injective A.marks ∧
  (∀ i, ∃ (W : Base) (j : W ⟶ A.domain) (w : Points W),
    IsOpenImmersion j.left ∧ Smooth W.hom ∧ w ≫ j = A.marks i) ∧
  Set.Finite {u : A.domain ⟶ A.domain | IsIso u ∧ u ≫ A.f = A.f ∧
    ∀ i, A.marks i ≫ u = A.marks i} ∧
  ∀ x : A.domain.left, ∃ y ∈ connectedComponent x, A.f.left y ≠ A.f.left x

/-- A flat family of closed subschemes in the common threefold.
The product is specified by a cartesian square over Spec ℂ. -/
structure IdealFamily (X S : Base) where
  ambient : Base
  fst : ambient ⟶ S
  snd : ambient ⟶ X
  product : IsPullback fst.left snd.left S.hom X.hom
  subscheme : Base
  j : subscheme ⟶ ambient
  closed : IsClosedImmersion j.left
  flat : Flat (j ≫ fst).left

def IdealFamily.IsBaseChange {X S T : Base} (A : IdealFamily X S)
    (B : IdealFamily X T) (h : T ⟶ S) : Prop :=
  ∃ (u : B.subscheme ⟶ A.subscheme),
    IsPullback u.left (B.j ≫ B.fst).left (A.j ≫ A.fst).left h.left ∧
    u ≫ A.j ≫ A.snd = B.j ≫ B.snd

/-- The arithmetic Euler characteristic for a scheme of dimension at most one.
Use an affine two-open cover and the two terms of its Čech complex. -/
def scalar (X : Base) (c : ℂ) : Reg X :=
  X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)

def Euler (C : Base) (n : ℤ) : Prop :=
  ∃ (U V W : Base) (i : U ⟶ C) (j : V ⟶ C) (a : W ⟶ U) (b : W ⟶ V),
    IsAffine U.left ∧ IsAffine V.left ∧ IsAffine W.left ∧
    IsOpenImmersion i.left ∧ IsOpenImmersion j.left ∧
    IsPullback a.left b.left i.left j.left ∧
    (∀ x : C.left, (∃ u : U.left, i.left u = x) ∨ ∃ v : V.left, j.left v = x) ∧
    ∃ (s t : ℕ) (u : Fin s → Reg U) (v : Fin s → Reg V) (w : Fin t → Reg W),
      n = (s : ℤ) - t ∧
      (∀ k, a.left.appTop (u k) = b.left.appTop (v k)) ∧
      (∀ x : Reg U, ∀ y : Reg V, a.left.appTop x = b.left.appTop y →
        ∃! c : Fin s → ℂ, x = ∑ k, scalar U (c k) * u k ∧
          y = ∑ k, scalar V (c k) * v k) ∧
      ∀ z : Reg W, ∃! c : Fin t → ℂ, ∃ (x : Reg U) (y : Reg V),
        z = a.left.appTop x - b.left.appTop y + ∑ k, scalar W (c k) * w k

/-! Integral singular chains. A simplex is evaluated only on the indicated
standard simplex. Face reindexing sums barycentric coordinates over fibers. -/

abbrev Δ (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))
abbrev Simplex (X : Base) (n : ℕ) := Δ n → Points X
abbrev Chain (X : Base) (n : ℕ) := Simplex X n →₀ ℤ

def simplexMap {m n : ℕ} (f : Fin (m+1) → Fin (n+1)) (x : Δ m) : Δ n :=
  ⟨fun i => ∑ j, if f j = i then x.val j else 0, by
    constructor
    · intro i
      exact Finset.sum_nonneg fun j _ => by split <;> [exact x.property.1 j; exact le_rfl]
    · rw [Finset.sum_comm]
      simpa using x.property.2⟩

def singular {X : Base} {n : ℕ} (c : Chain X n) : Prop :=
  ∀ s ∈ c.support, ∀ U, ComplexOpen U → IsOpen (s ⁻¹' U)

def boundary {X : Base} {n : ℕ} (c : Chain X (n+1)) : Chain X n :=
  c.sum fun s a => ∑ i : Fin (n+2),
    Finsupp.single (s ∘ simplexMap i.succAbove) ((-1 : ℤ) ^ i.val * a)

def Cycle {X : Base} : (n : ℕ) → Chain X n → Prop
  | 0, c => singular c
  | _+1, c => singular c ∧ boundary c = 0

def push {X Y : Base} {n : ℕ} (f : X ⟶ Y) (c : Chain X n) : Chain Y n :=
  c.sum fun s a => Finsupp.single (fun x => s x ≫ f) a

def Homologous {X : Base} {n : ℕ} (a b : Chain X n) : Prop :=
  ∃ c : Chain X (n+1), singular c ∧ boundary c = a - b

/-- On a connected smooth projective variety an integral top cycle represents
the complex orientation if it has local degree +1 at a point. Use a single
positively oriented simplex there. The coordinate functions are regular on an
open and the other simplices miss the chosen interior point. -/
def Fundamental (X : Base) (d : ℕ) (c : Chain X (2*d)) : Prop :=
  Variety X d ∧ Cycle _ c ∧
  ∃ (s : Simplex X (2*d)) (p : Δ (2*d)) (U : Base) (j : U ⟶ X)
    (t : Simplex U (2*d)) (z : Fin d → Reg U),
    (∀ i, 0 < p.val i) ∧ IsOpenImmersion j.left ∧
    c s = 1 ∧ (∀ r ∈ c.support, r ≠ s → s p ∉ Set.range r) ∧
    (∀ V, ComplexOpen V → IsOpen (t ⁻¹' V)) ∧
    (∀ x, t x ≫ j = s x) ∧
    ∀ x, ∀ i : Fin d, evalReg (t x) (z i) =
      (x.val ⟨2*i.val+1, by omega⟩ : ℂ) + Complex.I * (x.val ⟨2*i.val+2, by omega⟩ : ℂ)

/-- Fundamental cycle of a proper curve, including generic lengths. Push
forward a fundamental cycle of the smooth model of each component. -/
def CurveCycle (C : Base) (b : Chain C 2) : Prop :=
  Cycle _ b ∧ topologicalKrullDim C.left ≤ 1 ∧
  ∃ (n : ℕ) (V R : Fin n → Base) (j : ∀ i, V i ⟶ C)
    (f : ∀ i, R i ⟶ V i) (m : Fin n → ℕ) (c : ∀ i, Chain (R i) 2),
    (∀ i, Component (j i) ∧ Dim (V i) 1 ∧ Multiplicity (j i) (m i) ∧
      Fundamental (R i) 1 (c i) ∧
      ∃ (W : Base) (a : W ⟶ R i), IsOpenImmersion a.left ∧ Nonempty W.left ∧
        IsOpenImmersion (a ≫ f i).left) ∧
    (∀ (D : Base) (k : D ⟶ C), Component k → Dim D 1 →
      ∃! i, Set.range (fun x : D.left => k.left x) =
        Set.range (fun x : (V i).left => (j i).left x)) ∧
    Homologous b (∑ i, m i • push (f i ≫ j i) (c i))

def GWType {X : Base} {r : ℕ} (A : MapFamily X point r) (g : ℤ) (β : Chain X 2) : Prop :=
  Stable A ∧ Euler A.domain (1-g) ∧
    ∃ b, CurveCycle A.domain b ∧ Homologous (push A.f b) β

def DTType {X : Base} (A : IdealFamily X point) (n : ℤ) (β : Chain X 2) : Prop :=
  Euler A.subscheme n ∧
    ∃ b, CurveCycle A.subscheme b ∧ Homologous (push (A.j ≫ A.snd) b) β

/-! Rational singular cochains in all degrees. We need only cocycles and
equality on integral cycles. By universal coefficients over ℚ this tests
equality in cohomology. The multiplication is the Alexander–Whitney product. -/

abbrev Form (X : Base) := ∀ n : ℕ, Simplex X n → ℚ

def pair {X : Base} {n : ℕ} (a : Form X) (c : Chain X n) : ℚ :=
  c.sum fun s m => (m : ℚ) * a n s

def Closed {X : Base} (a : Form X) : Prop :=
  ∀ (n : ℕ) (c : Chain X (n+1)), singular c → pair a (boundary c) = 0

def Same {X : Base} (a b : Form X) : Prop :=
  ∀ (n : ℕ) (c : Chain X n), Cycle n c → pair a c = pair b c

def deg {X : Base} (k : ℕ) (a : Form X) : Form X :=
  fun i s => if i = k then a i s else 0

def unitForm (X : Base) : Form X := fun n _ => if n = 0 then 1 else 0

def pull {X Y : Base} (f : X ⟶ Y) (a : Form Y) : Form X :=
  fun n s => a n (fun t => s t ≫ f)

def cup {X : Base} (a b : Form X) : Form X :=
  fun n s => ∑ i : Fin (n+1),
    a i.val (s ∘ simplexMap (fun j => ⟨j.val, by omega⟩)) *
    b (n-i.val) (s ∘ simplexMap (fun j => ⟨i.val + j.val, by omega⟩))

def pot {X : Base} (a : Form X) : ℕ → Form X
  | 0 => unitForm X
  | k+1 => cup a (pot a k)

def multiply {X : Base} (l : List (Form X)) : Form X := l.foldr cup (unitForm X)

/-- Formal exponential, truncated at the dimension of the variety. -/
def expForm {X : Base} (d : ℕ) (a : Form X) : Form X :=
  ∑ k ∈ Finset.range (d+1), (k.factorial : ℚ)⁻¹ • pot a k

/-- Total Chern class from the Chern character. -/
def total {X : Base} (d : ℕ) (ch : Form X) : Form X :=
  expForm d (∑ k ∈ Finset.range d, ((-1 : ℚ)^k * k.factorial) • deg (2*(k+1)) ch)

def dual {X : Base} (d : ℕ) (ch : Form X) : Form X :=
  ∑ k ∈ Finset.range (d+1), ((-1 : ℚ)^k) • deg (2*k) ch

/-- Pushforward characterized by Poincaré duality. -/
def Gysin {X Y : Base} {d e : ℕ} (f : X ⟶ Y)
    (cx : Chain X (2*d)) (cy : Chain Y (2*e)) (a : Form X) (b : Form Y) : Prop :=
  Closed b ∧ ∀ t : Form Y, Closed t →
    pair (cup b t) cy = pair (cup a (pull f t)) cx

/-! Locally trivial vector bundles described by scalar multiplication on
the total space. A map commuting with all scalars is fiberwise linear, as
can be seen by taking its degree-one part in a trivialization. -/

structure Space (X : Base) where
  obj : Base
  proj : obj ⟶ X
  scale : ∀ {U : Base}, Reg U → (U ⟶ obj) → (U ⟶ obj)
  over_base : ∀ {U : Base} (c : Reg U) (x : U ⟶ obj), scale c x ≫ proj = x ≫ proj
  naturality : ∀ {U V : Base} (c : Reg U) (x : U ⟶ obj) (g : V ⟶ U),
    g ≫ scale c x = scale (g.left.appTop c) (g ≫ x)

def TrivialOver {X U : Base} (E : Space X) (j : U ⟶ X) (n : ℕ) : Prop :=
  ∃ (V : Base) (p : V ⟶ U) (q : V ⟶ E.obj) (z : Fin n → Reg V),
    IsPullback p.left q.left j.left E.proj.left ∧
    (∀ (T : Base) (f : T ⟶ U) (t : Fin n → Reg T), ∃! a : T ⟶ V,
      a ≫ p = f ∧ ∀ i, a.left.appTop (z i) = t i) ∧
    ∀ (T : Base) (a b : T ⟶ V) (c : Reg T),
      a ≫ p = b ≫ p → b ≫ q = E.scale c (a ≫ q) →
      ∀ i, b.left.appTop (z i) = c * a.left.appTop (z i)

def Bundle {X : Base} (E : Space X) (n : ℕ) : Prop :=
  ∀ x : X.left, ∃ (U : Base) (j : U ⟶ X), IsOpenImmersion j.left ∧
    (∃ u : U.left, j.left u = x) ∧ TrivialOver E j n

def LinearOver {X Y : Base} {E : Space X} {F : Space Y}
    (f : X ⟶ Y) (u : E.obj ⟶ F.obj) : Prop :=
  u ≫ F.proj = E.proj ≫ f ∧ ∀ (T : Base) (a : T ⟶ E.obj) (c : Reg T),
    E.scale c a ≫ u = F.scale c (a ≫ u)

def Pulled {X Y : Base} (f : X ⟶ Y) (E : Space X) (F : Space Y) : Prop :=
  ∃ u : E.obj ⟶ F.obj, LinearOver (E := E) (F := F) f u ∧
    IsPullback u.left E.proj.left F.proj.left f.left

def ShortExact {X : Base} (A B C : Space X) : Prop :=
  ∃ (i : A.obj ⟶ B.obj) (p : B.obj ⟶ C.obj),
    LinearOver (E := A) (F := B) (𝟙 X) i ∧ LinearOver (E := B) (F := C) (𝟙 X) p ∧
    Function.Injective (fun a : Points A.obj => a ≫ i) ∧
    Function.Surjective (fun b : Points B.obj => b ≫ p) ∧
    ∀ b : Points B.obj, (b ≫ p = C.scale 0 (b ≫ p)) ↔ ∃ a : Points A.obj, a ≫ i = b

def ZeroScheme {X D : Base} (E : Space X) (s : X ⟶ E.obj) (j : D ⟶ X) : Prop :=
  s ≫ E.proj = 𝟙 X ∧ IsClosedImmersion j.left ∧
  ∀ (T : Base) (f : T ⟶ X), (f ≫ s = E.scale 0 (f ≫ s)) ↔ ∃ g : T ⟶ D, g ≫ j = f

/-- A nonzero-on-nonzero fiberwise bilinear map between lines implements
a tensor product isomorphism. -/
def TensorLine {X : Base} (A B C : Space X) : Prop :=
  ∃ (W : Base) (p : W ⟶ A.obj) (q : W ⟶ B.obj) (m : W ⟶ C.obj),
    IsPullback p.left q.left A.proj.left B.proj.left ∧
    m ≫ C.proj = p ≫ A.proj ∧
    (∀ (S : Base) (u v : S ⟶ W) (a b : Reg S),
      v ≫ p = A.scale a (u ≫ p) → v ≫ q = B.scale b (u ≫ q) →
      v ≫ m = C.scale (a*b) (u ≫ m)) ∧
    ∀ x : Points W, x ≫ p ≠ A.scale 0 (x ≫ p) → x ≫ q ≠ B.scale 0 (x ≫ q) →
      x ≫ m ≠ C.scale 0 (x ≫ m)

/-- The Chern character on smooth projective varieties is determined by
functoriality, additivity and the normalization on lines. The normalization
uses smooth hyperplane sections (possibly a collection of points on curves).
Every line is a difference of very ample lines. Pullback to the complete
flag bundle is injective and gives a filtration with line quotients. -/
structure Character where
  ch : ∀ {X : Base}, Space X → Form X
  cocycle : ∀ {X : Base} (d k : ℕ) (E : Space X), Variety X d → Bundle E k →
    Closed (ch E) ∧ Same (deg 0 (ch E)) ((k : ℚ) • unitForm X)
  naturality : ∀ {X Y : Base} (d e k : ℕ) (f : X ⟶ Y) (E : Space X) (F : Space Y),
    Variety X d → Variety Y e → Bundle E k → Bundle F k → Pulled f E F →
    Same (ch E) (pull f (ch F))
  additive : ∀ {X : Base} (d k l : ℕ) (A B C : Space X),
    Variety X d → Bundle A k → Bundle B (k+l) → Bundle C l → ShortExact A B C →
    Same (ch B) (ch A + ch C)
  line : ∀ {X : Base} (d : ℕ) (A : Space X), Variety X d → Bundle A 1 →
    Same (ch A) (expForm d (deg 2 (ch A)))
  tensor : ∀ {X : Base} (d : ℕ) (A B C : Space X), Variety X d →
    Bundle A 1 → Bundle B 1 → Bundle C 1 → TensorLine A B C →
    Same (deg 2 (ch C)) (deg 2 (ch A + ch B))
  divisor : ∀ {X D : Base} (d : ℕ) (A : Space X) (s : X ⟶ A.obj)
    (j : D ⟶ X) (cx : Chain X (2*(d+1))),
    Fundamental X (d+1) cx → Bundle A 1 → ZeroScheme A s j → Smooth D.hom →
    ∀ (n : ℕ) (V : Fin n → Base) (u : ∀ i, V i ⟶ D) (c : ∀ i, Chain (V i) (2*d)),
      (∀ i, Component (u i) ∧ Fundamental (V i) d (c i)) →
      (∀ x : D.left, ∃! i, ∃ y : (V i).left, (u i).left y = x) →
      ∀ a : Form X, Closed a →
        pair (cup (deg 2 (ch A)) a) cx = ∑ i, pair (pull (u i ≫ j) a) (c i)

def todd {X : Base} (d : ℕ) (ch : Form X) : Form X :=
  expForm d ((1/2 : ℚ) • deg 2 ch -
    ∑ i ∈ Finset.range (d/2),
      (bernoulli (2*(i+1)) / (2*((i : ℚ)+1))) • deg (4*(i+1)) ch)

/-! Deformation to the normal cone. Over an affine chart with ideal I
the deformation is Spec A[t,I/t]. It is universal for maps with t regular
and I contained in (t). Scaling t inversely induces the usual cone action.
We specify that action also at zero by extension from the units. -/

def RegularParam {T : Base} (t : Reg T) : Prop :=
  ∀ (U : Base) (u : U ⟶ T), IsOpenImmersion u.left → IsAffine U.left →
    ∀ a : Reg U, u.left.appTop t * a = 0 → a = 0

def Deforms {X Y T : Base} (i : X ⟶ Y) (f : T ⟶ Y) (t : Reg T) : Prop :=
  RegularParam t ∧
  ∀ (U : Base) (u : U ⟶ T), u.left.appTop t = 0 → ∃ g : U ⟶ X, g ≫ i = u ≫ f

structure Deformation {X Y : Base} (i : X ⟶ Y) where
  obj : Base
  proj : obj ⟶ Y
  t : Reg obj
  property : Deforms i proj t
  universal : ∀ (T : Base) (f : T ⟶ Y) (s : Reg T), Deforms i f s →
    ∃! a : T ⟶ obj, a ≫ proj = f ∧ a.left.appTop t = s

def ConeFiber {X Y : Base} {i : X ⟶ Y} (C : Space X)
    (D : Deformation i) (j : C.obj ⟶ D.obj) : Prop :=
    IsClosedImmersion j.left ∧ j ≫ D.proj = C.proj ≫ i ∧
    (∀ (T : Base) (x : T ⟶ D.obj), x.left.appTop D.t = 0 ↔
      ∃ a : T ⟶ C.obj, a ≫ j = x) ∧
    ∀ (U : Base) (u : U ⟶ D.obj) (c : (Reg U)ˣ) (v : U ⟶ D.obj),
      v ≫ D.proj = u ≫ D.proj → v.left.appTop D.t = (↑c⁻¹ : Reg U) * u.left.appTop D.t →
      ∀ (T : Base) (x : T ⟶ C.obj) (b : T ⟶ U), b ≫ u = x ≫ j →
        b ≫ v = C.scale (b.left.appTop c.val) x ≫ j

def NormalCone {X Y : Base} (i : X ⟶ Y) (C : Space X) : Prop :=
  IsClosedImmersion i.left ∧
  ∃ (D : Deformation i) (j : C.obj ⟶ D.obj), ConeFiber C D j

def Tangent {X : Base} (E : Space X) : Prop :=
  ∃ (Y : Base) (a b : Y ⟶ X) (i : X ⟶ Y), IsPullback a.left b.left X.hom X.hom ∧
    i ≫ a = 𝟙 X ∧ i ≫ b = 𝟙 X ∧ NormalCone i E

/-! Present the moduli space as a quotient M/G with M closed in a smooth
G-scheme Y. We use frames of a vector bundle (rather than projective
frames) so that frame torsors are Zariski locally trivial. The Hilbert
scheme case uses the trivial group. -/

structure GroupScheme where
  obj : Base
  one : point ⟶ obj
  mul : ∀ {T : Base}, (T ⟶ obj) → (T ⟶ obj) → (T ⟶ obj)
  inv : ∀ {T : Base}, (T ⟶ obj) → (T ⟶ obj)
  naturality : ∀ {U T : Base} (u : U ⟶ T) (g h : T ⟶ obj),
    u ≫ mul g h = mul (u ≫ g) (u ≫ h)
  laws : ∀ {T : Base} (g h k : T ⟶ obj),
    mul (mul g h) k = mul g (mul h k) ∧
    mul (Over.homMk T.hom ≫ one) g = g ∧ mul g (Over.homMk T.hom ≫ one) = g ∧
    mul (inv g) g = Over.homMk T.hom ≫ one ∧ mul g (inv g) = Over.homMk T.hom ≫ one

structure Action (G : GroupScheme) (X : Base) where
  act : ∀ {T : Base}, (T ⟶ G.obj) → (T ⟶ X) → (T ⟶ X)
  unit : ∀ {T : Base} (x : T ⟶ X), act (Over.homMk T.hom ≫ G.one) x = x
  assoc : ∀ {T : Base} (g h : T ⟶ G.obj) (x : T ⟶ X),
    act (G.mul g h) x = act g (act h x)
  naturality : ∀ {U T : Base} (u : U ⟶ T) (g : T ⟶ G.obj) (x : T ⟶ X),
    u ≫ act g x = act (u ≫ g) (u ≫ x)

def Equivariant {G : GroupScheme} {X Y : Base} (a : Action G X)
    (b : Action G Y) (f : X ⟶ Y) : Prop :=
  ∀ (T : Base) (g : T ⟶ G.obj) (x : T ⟶ X), a.act g x ≫ f = b.act g (x ≫ f)

/-- Equivariance includes the action on the whole deformation, fixing
the parameter. This forces the action on the cone, including nilpotents. -/
def ConeAction {G : GroupScheme} {X Y : Base} (b : Action G Y)
    (i : X ⟶ Y) (C : Space X) (a : Action G C.obj) : Prop :=
  IsClosedImmersion i.left ∧
  ∃ (D : Deformation i) (j : C.obj ⟶ D.obj) (h : Action G D.obj),
    Equivariant h b D.proj ∧ Equivariant a h j ∧
    (∀ (T : Base) (g : T ⟶ G.obj) (x : T ⟶ D.obj),
      (h.act g x).left.appTop D.t = x.left.appTop D.t) ∧
    ConeFiber C D j

def TangentAction {G : GroupScheme} {X : Base} (a : Action G X) (E : Space X)
    (b : Action G E.obj) : Prop :=
  ∃ (Y : Base) (p q : Y ⟶ X) (i : X ⟶ Y) (h : Action G Y),
    IsPullback p.left q.left X.hom X.hom ∧ i ≫ p = 𝟙 X ∧ i ≫ q = 𝟙 X ∧
    Equivariant h a p ∧ Equivariant h a q ∧ ConeAction h i E b

structure Ambient (m : ℕ) where
  G : GroupScheme
  dimG : ℕ
  groupSmooth : Smooth G.obj.hom
  groupAffine : IsAffine G.obj.left
  connected : IsIntegral G.obj.left
  groupDim : Dim G.obj dimG
  Y : Base
  smooth : Smooth Y.hom
  finiteType : LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom
  separated : IsSeparated Y.hom
  dimensions : ∀ {V : Base} (j : V ⟶ Y), Component j → Dim V (m+dimG)
  M : Base
  i : M ⟶ Y
  actM : Action G M
  actY : Action G Y
  equiv : Equivariant actM actY i
  C : Space M
  actC : Action G C.obj
  cone : ConeAction actY i C actC

def FiniteBase (T : Base) : Prop := LocallyOfFiniteType T.hom ∧ QuasiCompact T.hom ∧ IsSeparated T.hom

structure Frames {m : ℕ} (A : Ambient m) (T : Base) where
  B : Base
  p : B ⟶ T
  y : B ⟶ A.M
  action : Action A.G B
  equiv : Equivariant action A.actM y
  fixedBase : ∀ (U : Base) (g : U ⟶ A.G.obj) (b : U ⟶ B), action.act g b ≫ p = b ≫ p
  torsor : ∀ (U : Base) (b c : U ⟶ B), b ≫ p = c ≫ p →
    ∃! g : U ⟶ A.G.obj, action.act g b = c
  localSections : ∀ t : T.left, ∃ (U : Base) (s : U ⟶ B),
    IsOpenImmersion (s ≫ p).left ∧ ∃ x : U.left, (s ≫ p).left x = t

/-- A line in C ⊕ 1 over the frame bundle. The last coordinate need
not be nonvanishing. This retains the divisor at infinity. -/
structure ConeMap {m : ℕ} (A : Ambient m) (T : Base) extends Frames A T where
  L : Space T
  line : Bundle L 1
  v : ∀ {U : Base}, (U ⟶ B) → (U ⟶ L.obj) → (U ⟶ A.C.obj)
  z : ∀ {U : Base}, (U ⟶ L.obj) → Reg U
  proj : ∀ {U : Base} (b : U ⟶ B) (l : U ⟶ L.obj), b ≫ p = l ≫ L.proj →
    v b l ≫ A.C.proj = b ≫ y
  naturalZ : ∀ {U W : Base} (l : U ⟶ L.obj) (w : W ⟶ U),
    w.left.appTop (z l) = z (w ≫ l)
  naturalV : ∀ {U W : Base} (b : U ⟶ B) (l : U ⟶ L.obj) (w : W ⟶ U),
    b ≫ p = l ≫ L.proj → w ≫ v b l = v (w ≫ b) (w ≫ l)
  scaling : ∀ {U : Base} (b : U ⟶ B) (l : U ⟶ L.obj) (a : Reg U),
    b ≫ p = l ≫ L.proj →
    v b (L.scale a l) = A.C.scale a (v b l) ∧ z (L.scale a l) = a * z l
  compatibility : ∀ {U : Base} (g : U ⟶ A.G.obj) (b : U ⟶ B) (l : U ⟶ L.obj),
    b ≫ p = l ≫ L.proj → v (action.act g b) l = A.actC.act g (v b l)
  nonvanishing : ∀ (b : Points B) (l : Points L.obj), b ≫ p = l ≫ L.proj →
    v b l = A.C.scale 0 (v b l) → z l = 0 → l = L.scale 0 l

/-- The generic degree over a cone component is computed after pulling
back to the atlas and to the affine chart with last coordinate one.
Counting frames over the fixed cone vector includes the stabilizer factor. -/
def DegreeOver {m : ℕ} {A : Ambient m} {T V : Base} (F : ConeMap A T)
    (j : V ⟶ A.C.obj) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (U : Base) (u : U ⟶ V), Nonempty U.left ∧ IsOpenImmersion u.left ∧
    ∀ x : Points U, Nonempty (Fin k ≃
      {p : Points F.B × Points F.L.obj //
        p.1 ≫ F.p = p.2 ≫ F.L.proj ∧ F.z p.2 = 1 ∧ F.v p.1 p.2 = x ≫ u ≫ j})

def Descended {m : ℕ} {A : Ambient m} {T X : Base} (F : Frames A T)
    (f : F.B ⟶ X) (E : Space X) (a : Action A.G E.obj) (V : Space T) : Prop :=
  ∃ (P : Base) (p : P ⟶ F.B) (q : P ⟶ V.obj) (h : P ⟶ E.obj),
    IsPullback p.left q.left F.p.left V.proj.left ∧
    IsPullback h.left p.left E.proj.left f.left ∧
    (∀ (S : Base) (x y : S ⟶ P) (c : Reg S), x ≫ p = y ≫ p →
      y ≫ q = V.scale c (x ≫ q) → y ≫ h = E.scale c (x ≫ h)) ∧
    ∀ (S : Base) (x y : S ⟶ P) (g : S ⟶ A.G.obj), x ≫ q = y ≫ q →
      F.action.act g (x ≫ p) = y ≫ p → a.act g (x ≫ h) = y ≫ h

/-- Character of the tangent of the smooth quotient, i.e. TY minus
the adjoint bundle. The latter is TG at the identity with conjugation. -/
def AmbientCharacter (K : Character) {m : ℕ} {A : Ambient m} {T : Base}
    (F : Frames A T) (a : Form T) : Prop :=
  ∃ (E : Space A.Y) (L : Space A.G.obj) (V W : Space T)
    (u : Action A.G E.obj) (v : Action A.G L.obj) (c : Action A.G A.G.obj),
    (∀ (S : Base) (g h : S ⟶ A.G.obj), c.act g h = A.G.mul (A.G.mul g h) (A.G.inv g)) ∧
    TangentAction A.actY E u ∧ TangentAction c L v ∧
    Bundle V (m+A.dimG) ∧ Bundle W A.dimG ∧
    Descended F (F.y ≫ A.i) E u V ∧ Descended F (Over.homMk F.B.hom ≫ A.G.one) L v W ∧
    a = K.ch V - K.ch W

def MapFamily.HasType {X S : Base} {r : ℕ} (D : MapFamily X S r)
    (g : ℤ) (β : Chain X 2) : Prop :=
  ∀ x : Points S, ∃ (B : MapFamily X point r) (u : B.domain ⟶ D.domain),
    D.IsBaseChange B x u ∧ GWType B g β

def IdealFamily.HasType {X S : Base} (D : IdealFamily X S) (n : ℤ) (β : Chain X 2) : Prop :=
  ∀ x : Points S, ∃ B : IdealFamily X point, D.IsBaseChange B x ∧ DTType B n β

/-- Quotient presentation tested on families over all finite type bases,
including nonreduced ones. Two lifts, with the specified identifications
of their families, differ by exactly one group element. -/
structure GWAtlas {m : ℕ} (A : Ambient m) (X : Base) (r : ℕ) (g : ℤ)
    (β : Chain X 2) where
  D : MapFamily X A.M r
  typeD : D.HasType g β
  act : Action A.G D.domain
  equiv : Equivariant act A.actM D.p
  marks : ∀ i, Equivariant A.actM act (D.marks i)
  fixed : ∀ (T : Base) (a : T ⟶ A.G.obj) (x : T ⟶ D.domain), act.act a x ≫ D.f = x ≫ D.f
  cover : ∀ (T : Base) (B : MapFamily X T r), FiniteBase T → B.HasType g β →
    ∀ x : T.left, ∃ (U : Base) (j : U ⟶ T) (y : U.left) (C : MapFamily X U r)
      (p : C.domain ⟶ B.domain) (u : U ⟶ A.M) (h : C.domain ⟶ D.domain),
      IsOpenImmersion j.left ∧ j.left y = x ∧ B.IsBaseChange C j p ∧ D.IsBaseChange C u h
  arrows : ∀ (T : Base) (B : MapFamily X T r) (u v : T ⟶ A.M)
    (a b : B.domain ⟶ D.domain), FiniteBase T →
    D.IsBaseChange B u a → D.IsBaseChange B v b →
    ∃! k : T ⟶ A.G.obj, A.actM.act k u = v ∧ act.act (B.p ≫ k) a = b

def GWDescent {m r : ℕ} {A : Ambient m} {X T : Base} {g : ℤ} {β : Chain X 2}
    (H : GWAtlas A X r g β) (F : Frames A T) (D : MapFamily X T r) : Prop :=
  ∃ (B : MapFamily X F.B r) (u : B.domain ⟶ D.domain) (v : B.domain ⟶ H.D.domain),
    D.IsBaseChange B F.p u ∧ H.D.IsBaseChange B F.y v ∧
    ∀ (S : Base) (x y : S ⟶ B.domain) (a : S ⟶ A.G.obj), x ≫ u = y ≫ u →
      F.action.act a (x ≫ B.p) = y ≫ B.p → H.act.act a (x ≫ v) = y ≫ v

/-- For ideal sheaves use the ordinary Hilbert scheme itself. -/
structure DTAtlas {m : ℕ} (A : Ambient m) (X : Base) (n : ℤ) (β : Chain X 2) where
  trivial : IsIso A.G.obj.hom
  D : IdealFamily X A.M
  typeD : D.HasType n β
  represents : ∀ (T : Base) (B : IdealFamily X T), FiniteBase T → B.HasType n β →
    ∃! u : T ⟶ A.M, D.IsBaseChange B u

def DTDescent {m : ℕ} {A : Ambient m} {X T : Base} {n : ℤ} {β : Chain X 2}
    (H : DTAtlas A X n β) (F : Frames A T) (D : IdealFamily X T) : Prop :=
  ∃ u : T ⟶ A.M, F.p ≫ u = F.y ∧ H.D.IsBaseChange D u

/-- Chern character of the relative virtual tangent of a family of
nodal curves, pulled back to a smooth variety R. Nodal morphisms are lci.
Use a projective embedding over the base to compute the two-term complex. -/
def RelativeTangent (K : Character) {C T R : Base} (p : C ⟶ T) (u : R ⟶ C)
    (a : Form R) : Prop :=
  ∃ (n : ℕ) (W : Base) (q : W ⟶ T) (h : W ⟶ projectiveSpace (n+1)) (j : C ⟶ W)
    (N : Space C) (P : Space (projectiveSpace (n+1))) (E F : Space R),
    IsPullback q.left h.left T.hom (projectiveSpace (n+1)).hom ∧
    j ≫ q = p ∧ NormalCone j N ∧ Tangent P ∧
    Bundle E (n+1) ∧ Bundle F n ∧ Pulled (u ≫ j ≫ h) E P ∧ Pulled u F N ∧
    a = K.ch E - K.ch F

/-- A birational map, used with smooth projective source and integral target. -/
def Resolution {X R : Base} (f : R ⟶ X) : Prop :=
  ∃ (U : Base) (a : U ⟶ R), IsOpenImmersion a.left ∧ Nonempty U.left ∧
    IsOpenImmersion (a ≫ f).left

/-- Riemann–Roch on the universal curve after base change to T.
The virtual tangent is the index of f*TX minus the derived tangent of
the domain, with one tangent line added for each moving marking.
The fundamental class of the total curve can be integrated componentwise
on resolutions. The curve is flat with reduced pure one-dimensional fibers. -/
def GWCharacter (K : Character) {X T : Base} {r m : ℕ} (TX : Space X)
    (D : MapFamily X T r) (ct : Chain T (2*m)) (a : Form T) : Prop :=
  ∃ (n : ℕ) (V R : Fin n → Base) (j : ∀ i, V i ⟶ D.domain)
    (f : ∀ i, R i ⟶ V i) (c : ∀ i, Chain (R i) (2*(m+1)))
    (w : ∀ i, Form (R i)) (b : Fin n → Form T) (l : Fin r → Form T),
    (∀ i, Component (j i) ∧ Fundamental (R i) (m+1) (c i) ∧ Resolution (f i) ∧
      RelativeTangent K D.p (f i ≫ j i) (w i) ∧
      Gysin (f i ≫ j i ≫ D.p) (c i) ct
        (cup (pull (f i ≫ j i ≫ D.f) (K.ch TX) - w i) (todd (m+1) (w i))) (b i)) ∧
    (∀ (W : Base) (k : W ⟶ D.domain), Component k →
      ∃! i, Set.range (fun x : W.left => k.left x) =
        Set.range (fun x : (V i).left => (j i).left x)) ∧
    (∀ i, RelativeTangent K D.p (D.marks i) (l i)) ∧
    a = (∑ i, b i) + ∑ i, l i

/-- A locally free resolution E₂ → E₁ → E₀ → I → 0. Exactness is
tested on sections on every affine open. Flatness of I over T and the
regular three-dimensional fibers give projective dimension at most two.
The last map is given by the fiberwise linear regular function e. -/
def IdealResolution {Y Z : Base} (j : Z ⟶ Y) (E₀ E₁ E₂ : Space Y)
    (u : E₂.obj ⟶ E₁.obj) (v : E₁.obj ⟶ E₀.obj) (e : Reg E₀.obj) : Prop :=
  LinearOver (E := E₂) (F := E₁) (𝟙 Y) u ∧ LinearOver (E := E₁) (F := E₀) (𝟙 Y) v ∧
  (∀ (U : Base) (a : U ⟶ E₀.obj) (r : Reg U),
    (E₀.scale r a).left.appTop e = r * a.left.appTop e) ∧
  ∀ (U : Base) (h : U ⟶ Y), IsAffine U.left → IsOpenImmersion h.left →
    (∀ a b : U ⟶ E₂.obj, a ≫ E₂.proj = h → b ≫ E₂.proj = h → a ≫ u = b ≫ u → a = b) ∧
    (∀ a : U ⟶ E₁.obj, a ≫ E₁.proj = h →
      (a ≫ v = E₀.scale 0 (a ≫ v) ↔ ∃ b : U ⟶ E₂.obj, b ≫ u = a)) ∧
    (∀ a : U ⟶ E₀.obj, a ≫ E₀.proj = h →
      (a.left.appTop e = 0 ↔ ∃ b : U ⟶ E₁.obj, b ≫ v = a)) ∧
    ∀ r : Reg U, (∃ a : U ⟶ E₀.obj, a ≫ E₀.proj = h ∧ a.left.appTop e = r) ↔
      ∀ (W : Base) (l : W ⟶ U) (k : W ⟶ Z), l ≫ h = k ≫ j → l.left.appTop r = 0

def IdealCharacter (K : Character) {X T : Base} (D : IdealFamily X T)
    (a : Form D.ambient) : Prop :=
  ∃ (E₀ E₁ E₂ : Space D.ambient) (i j k : ℕ)
    (u : E₂.obj ⟶ E₁.obj) (v : E₁.obj ⟶ E₀.obj) (e : Reg E₀.obj),
    Bundle E₀ i ∧ Bundle E₁ j ∧ Bundle E₂ k ∧ IdealResolution D.j E₀ E₁ E₂ u v e ∧
    a = K.ch E₀ - K.ch E₁ + K.ch E₂

/-- The trace-free self-Ext complex shifted by one, evaluated by GRR
along T × X → T. Each primary field is the slant product with −ch₂(I). -/
def DTCharacter (K : Character) {X T : Base} {m : ℕ} (TX : Space X)
    (D : IdealFamily X T) (ct : Chain T (2*m)) (γ : List (Form X))
    (a ins : Form T) : Prop :=
  ∃ (cy : Chain D.ambient (2*(m+3))) (w : Form D.ambient) (l : List (Form T)),
    Fundamental D.ambient (m+3) cy ∧ IdealCharacter K D w ∧
    Gysin D.fst cy ct
      (cup (unitForm D.ambient - cup (dual (m+3) w) w) (pull D.snd (todd 3 (K.ch TX)))) a ∧
    List.Forall₂ (fun b t => Gysin D.fst cy ct (cup (-deg 4 w) (pull D.snd b)) t) γ l ∧
    ins = multiply l

/-! Siebert's formula (arXiv:math/0509076, Theorem 4.6):
take the component of the expected dimension in
c(T ambient − T virtual) ∩ s(M, ambient).
For a quotient presentation everything in the formula is equivariant.
The Segre class uses the projective completion P(C ⊕ 1) of the normal
cone and the sum of all powers of c₁(O(1)). Each component can be
integrated on a smooth projective alteration, with the generic degree
over the stack in the denominator. The expected dimension is selected
by the degree of the insertions in the statement below. -/

def Integrand {m : ℕ} (K : Character) {A : Ambient m} {T : Base}
    (F : ConeMap A T) (ambient virtual ins : Form T) : Form T :=
  cup ins (cup (total m (ambient - virtual))
    (∑ k ∈ Finset.range (m+1), pot (-deg 2 (K.ch F.L)) k))

def VirtualIntegral {m : ℕ} (K : Character) (A : Ambient m)
    (data : ∀ (T : Base), ConeMap A T → Chain T (2*m) → Form T → Form T → Prop)
    (value : ℚ) : Prop :=
  ∃ (n : ℕ) (V T : Fin n → Base) (j : ∀ i, V i ⟶ A.C.obj)
    (F : ∀ i, ConeMap A (T i)) (c : ∀ i, Chain (T i) (2*m))
    (μ k : Fin n → ℕ) (a b t : ∀ i, Form (T i)),
    (∀ i, Component (j i) ∧ Multiplicity (j i) (μ i) ∧
      Fundamental (T i) m (c i) ∧ DegreeOver (F i) (j i) (k i) ∧
      AmbientCharacter K (F i).toFrames (a i) ∧ data (T i) (F i) (c i) (b i) (t i)) ∧
    (∀ (W : Base) (h : W ⟶ A.C.obj), Component h →
      ∃! i, Set.range (fun x : W.left => h.left x) =
        Set.range (fun x : (V i).left => (j i).left x)) ∧
    value = ∑ i, (μ i : ℚ) / k i * pair (Integrand K (F i) (a i) (b i) (t i)) (c i)

def GWCount (K : Character) {X : Base} (TX : Space X) (β : Chain X 2)
    (γ : List (Form X)) (g : ℤ) (value : ℚ) : Prop :=
  ∃ (m : ℕ) (A : Ambient m) (H : GWAtlas A X γ.length g β),
    VirtualIntegral K A (fun T F ct b t =>
      ∃ D : MapFamily X T γ.length, GWDescent H F.toFrames D ∧
        GWCharacter K TX D ct b ∧
        t = multiply (List.ofFn fun i : Fin γ.length =>
          pull (D.marks i ≫ D.f) (γ.get i))) value

def DTCount (K : Character) {X : Base} (TX : Space X) (β : Chain X 2)
    (γ : List (Form X)) (n : ℤ) (value : ℚ) : Prop :=
  ∃ (m : ℕ) (A : Ambient m) (H : DTAtlas A X n β),
    VirtualIntegral K A (fun T F ct b t =>
      ∃ D : IdealFamily X T, DTDescent H F.toFrames D ∧ DTCharacter K TX D ct γ b t) value

-- The Laurent series formulation continues the work recorded in note #2406038.
abbrev Series := HahnSeries ℤ ℂ

/-- The formal exponential exp(a u). -/
def expLinear (a : ℂ) : Series :=
  HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun n => a ^ n / (n.factorial : ℂ))

/-- For fixed curve class and ordered primary insertions, gw is indexed by
arithmetic genus, including negative genera of disconnected domains without
contracted connected components. dt and dtZero are indexed by Euler
characteristic. The latter is for zero curve class and no insertions.
The integer d is the pairing of the first Chern class of TX with the curve class.

The rational function P/Q represents the reduced DT series at q = 0.
At q = -exp(iu) we evaluate its numerator and denominator separately,
allowing a pole at q = -1. The factor (-q)^(-d/2) becomes exp(-idu/2).
-/
def PrimaryIdentity (d : ℤ) (gw dt dtZero : ℤ → ℚ) : Prop :=
  ∃ G D D₀ : Series,
    (∀ k : ℤ, G.coeff k =
      if 2 ∣ k then (gw (k / 2 + 1) : ℂ) else 0) ∧
    (∀ n : ℤ, D.coeff n = (dt n : ℂ)) ∧
    (∀ n : ℤ, D₀.coeff n = (dtZero n : ℂ)) ∧
    D₀ ≠ 0 ∧
    ∃ P Q : Polynomial ℚ,
      let q : Series := HahnSeries.single 1 1
      let t := -expLinear Complex.I
      let iu : Series := HahnSeries.single 1 Complex.I
      let ev := fun (z : Series) (p : Polynomial ℚ) => p.eval₂ (algebraMap ℚ Series) z
      ev q Q ≠ 0 ∧ ev t Q ≠ 0 ∧
      D * ev q Q = D₀ * ev q P ∧
      (-iu) ^ d * G * ev t Q = expLinear (-Complex.I * (d : ℂ) / 2) * ev t P

/-- Cohomology degrees are real degrees. The insertion list is ordered,
so odd classes keep the order in the cup product. -/
def Matches {X : Base} (d : ℤ) (γ : List (Form X)) : Prop :=
  ∃ l : List ℕ, List.Forall₂ (fun a n => Closed a ∧ Same a (deg n a)) γ l ∧
    (l.sum : ℤ) = 2 * (d + γ.length)

/-- The absolute primary GW/DT correspondence. The reduced GW side
already omits contracted connected components. On the DT side the
denominator is always computed without insertions in class zero.
The three sequences of virtual integrals are taken on the same target. -/
theorem main :
    ∀ (X : Base), Variety X 3 →
    ∀ (K : Character) (TX : Space X), Bundle TX 3 → Tangent TX →
    ∀ (β : Chain X 2), Cycle 2 β → ¬ Homologous β 0 →
    ∀ (d : ℤ), pair (K.ch TX) β = (d : ℚ) →
    ∀ (γ : List (Form X)), Matches d γ →
    ∀ (gw dt dtZero : ℤ → ℚ),
      (∀ g, GWCount K TX β γ g (gw g)) →
      (∀ n, DTCount K TX β γ n (dt n)) →
      (∀ n, DTCount K TX 0 [] n (dtZero n)) →
      PrimaryIdentity d gw dt dtZero := by
  sorry

end

end OMA.S_wp_maulik_nekrasov_okounkov_pandharipande_conjecture

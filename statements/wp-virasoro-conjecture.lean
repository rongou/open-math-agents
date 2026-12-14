import Mathlib

/-!
# Virasoro conjecture

Source: https://en.wikipedia.org/wiki/Virasoro_conjecture
Credit: @Eloitor

We use the absolute constraints of Getzler, arXiv:math/9812026 §§1–3,
with indices and super signs as in Guo, Wu and You, arXiv:2611.30566,
§1.1, equations (1.1)–(1.5) and Conjecture 1.1. We take Taylor derivatives
of Z⁻¹ Lₖ Z at zero and extract the coefficient of ℏ^(g−1) Q^β.

The geometry through VirtualIntegral is adapted from @Eloitor's local
wp-maulik-nekrasov-okounkov-pandharipande-conjecture.lean draft.
Here the domain is connected, contracted maps are included, the target
dimension is arbitrary and the cotangent lines enter the integrand.
We specify each virtual integral by geometric witnesses so there is no
choice of an abstract theory of correlators.

* Present the stable-map stack by framing sections of a sufficiently
  positive power of the marked dualizing line twisted by the pullback
  of an ample line. For quotient constructions see Fulton–Pandharipande
  (alg-geom/9608011) and Abramovich–Graber–Olsson–Tseng (math/0502253).
* Use the normal cone formula of Siebert (math/0509076, §4) and take
  projective resolutions of generically finite covers of the components
  of the projective cone completion. Degrees are measured on the atlas.
  Compute the virtual tangent character on these covers by Riemann–Roch.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_wp_virasoro_conjecture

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
components beyond stability. The domain is connected. Degree zero is allowed. -/
def Stable {X : Base} {r : ℕ} (A : MapFamily X point r) : Prop :=
  Nodal A.domain ∧ Function.Injective A.marks ∧
  (∀ i, ∃ (W : Base) (j : W ⟶ A.domain) (w : Points W),
    IsOpenImmersion j.left ∧ Smooth W.hom ∧ w ≫ j = A.marks i) ∧
  Set.Finite {u : A.domain ⟶ A.domain | IsIso u ∧ u ≫ A.f = A.f ∧
    ∀ i, A.marks i ≫ u = A.marks i} ∧
  ConnectedSpace A.domain.left

def scalar (X : Base) (c : ℂ) : Reg X :=
  X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)

/-- The arithmetic Euler characteristic for a scheme of dimension at most one.
Use an affine two-open cover and the two terms of its Čech complex. -/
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

/-! Complex singular cochains in all degrees. We need only cocycles and
equality on integral cycles. By universal coefficients over ℂ this tests
equality in cohomology. The multiplication is the Alexander–Whitney product. -/

abbrev Form (X : Base) := ∀ n : ℕ, Simplex X n → ℂ

def pair {X : Base} {n : ℕ} (a : Form X) (c : Chain X n) : ℂ :=
  c.sum fun s m => (m : ℂ) * a n s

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
  ∑ k ∈ Finset.range (d+1), (k.factorial : ℂ)⁻¹ • pot a k

/-- Total Chern class from the Chern character. -/
def total {X : Base} (d : ℕ) (ch : Form X) : Form X :=
  expForm d (∑ k ∈ Finset.range d, ((-1 : ℂ)^k * k.factorial) • deg (2*(k+1)) ch)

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
    Closed (ch E) ∧ Same (deg 0 (ch E)) ((k : ℂ) • unitForm X)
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
  expForm d ((1/2 : ℂ) • deg 2 ch -
    ∑ i ∈ Finset.range (d/2),
      (bernoulli (2*(i+1)) / (2*((i : ℂ)+1))) • deg (4*(i+1)) ch)

/-! Deformation to the normal cone. Over an affine chart with ideal I
the deformation is Spec A[t,I/t]. It is universal for maps with t regular
and I contained in (t). Scaling t inversely on the deformation induces the usual cone action.
The test map u must have regular parameter so the lift is unique.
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
      RegularParam (u.left.appTop D.t) →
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
G-scheme Y. Frames of a vector bundle give Zariski locally trivial torsors. -/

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
    (D : MapFamily X T r) (ct : Chain T (2*m)) (a : Form T)
    (l : Fin r → Form T) : Prop :=
  ∃ (n : ℕ) (V R : Fin n → Base) (j : ∀ i, V i ⟶ D.domain)
    (f : ∀ i, R i ⟶ V i) (c : ∀ i, Chain (R i) (2*(m+1)))
    (w : ∀ i, Form (R i)) (b : Fin n → Form T),
    (∀ i, Component (j i) ∧ Fundamental (R i) (m+1) (c i) ∧ Resolution (f i) ∧
      RelativeTangent K D.p (f i ≫ j i) (w i) ∧
      Gysin (f i ≫ j i ≫ D.p) (c i) ct
        (cup (pull (f i ≫ j i ≫ D.f) (K.ch TX) - w i) (todd (m+1) (w i))) (b i)) ∧
    (∀ (W : Base) (k : W ⟶ D.domain), Component k →
      ∃! i, Set.range (fun x : W.left => k.left x) =
        Set.range (fun x : (V i).left => (j i).left x)) ∧
    (∀ i, RelativeTangent K D.p (D.marks i) (l i)) ∧
    a = (∑ i, b i) + ∑ i, l i

/-! Siebert's formula (arXiv:math/0509076, Theorem 4.6):
take the component of the expected dimension in
c(T ambient − T virtual) ∩ s(M, ambient).
For a quotient presentation everything in the formula is equivariant.
The Segre class uses the projective completion P(C ⊕ 1) of the normal
cone and the sum of all powers of c₁(O(1)). Each component can be
integrated on a smooth projective alteration, with the generic degree
over the stack in the denominator. We project the insertions to twice the virtual
dimension before taking the integral. -/

def Integrand {m : ℕ} (K : Character) {A : Ambient m} {T : Base}
    (F : ConeMap A T) (ambient virtual ins : Form T) : Form T :=
  cup ins (cup (total m (ambient - virtual))
    (∑ k ∈ Finset.range (m+1), pot (-deg 2 (K.ch F.L)) k))

def VirtualIntegral {m : ℕ} (K : Character) (A : Ambient m)
    (data : ∀ (T : Base), ConeMap A T → Chain T (2*m) → Form T → Form T → Prop)
    (value : ℂ) : Prop :=
  ∃ (n : ℕ) (V T : Fin n → Base) (j : ∀ i, V i ⟶ A.C.obj)
    (F : ∀ i, ConeMap A (T i)) (c : ∀ i, Chain (T i) (2*m))
    (μ k : Fin n → ℕ) (a b t : ∀ i, Form (T i)),
    (∀ i, Component (j i) ∧ Multiplicity (j i) (μ i) ∧
      Fundamental (T i) m (c i) ∧ DegreeOver (F i) (j i) (k i) ∧
      AmbientCharacter K (F i).toFrames (a i) ∧ data (T i) (F i) (c i) (b i) (t i)) ∧
    (∀ (W : Base) (h : W ⟶ A.C.obj), Component h →
      ∃! i, Set.range (fun x : W.left => h.left x) =
        Set.range (fun x : (V i).left => (j i).left x)) ∧
    value = ∑ i, (μ i : ℂ) / k i * pair (Integrand K (F i) (a i) (b i) (t i)) (c i)

/-! ## The Hodge grading

A Hodge class of type (p,q) has a closed representative given on small
smooth simplices by integration of a smooth (p,q)-form. We use regular
local coordinates with an analytic inverse on an open neighbourhood.
The coefficients below multiply wedges of p coordinate differentials
and q conjugate coordinate differentials. Their pullback is evaluated
by a determinant, with barycentric coordinates 1 through p+q as parameters.

It suffices to test simplices inside the charts. Integrals over arbitrarily
small simplices determine a smooth form on overlaps, and the cocycle
condition gives closedness by Stokes. Subdivision and smooth approximation
then determine its periods on all cycles. -/

abbrev Coord (d : ℕ) := Fin d → ℂ
abbrev Param (n : ℕ) := Fin n → ℝ

def region (n : ℕ) : Set (Param n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

def Chart {X U : Base} {d : ℕ} (j : U ⟶ X) (W : Set (Coord d))
    (h : Coord d → Points U) : Prop :=
  IsOpenImmersion j.left ∧ IsAffine U.left ∧ IsOpen W ∧ ComplexOpen (h '' W) ∧
  (∀ a : Reg U, DifferentiableOn ℂ (fun y => evalReg (h y) a) W) ∧
  ∃ z : Fin d → Reg U, ∀ y ∈ W, ∀ i, evalReg (h y) (z i) = y i

def wedgeValue {d n : ℕ} (p : ℕ) (I : Fin n → Fin d)
    (f : Param n → Coord d) (x : Param n) : ℂ :=
  Matrix.det (Matrix.of fun i j : Fin n =>
    let z := fderiv ℝ f x (Pi.single j 1) (I i)
    if i.val < p then z else star z)

def LocalPeriod {X U : Base} {d : ℕ} (j : U ⟶ X) (W : Set (Coord d))
    (h : Coord d → Points U) (p n : ℕ) (a : Form X) : Prop :=
  ∃ b : (Fin n → Fin d) → Coord d → ℂ,
    (∀ I (k : ℕ), ContDiffOn ℝ k (b I) W) ∧
    ∀ (f : Param n → Coord d) (O : Set (Param n)), IsOpen O → region n ⊆ O →
      (∀ k : ℕ, ContDiffOn ℝ k f O) → Set.MapsTo f O W →
      a n (fun x => h (f (fun i => x.val i.succ)) ≫ j) =
        ∫ x in region n, ∑ I : Fin n → Fin d, b I (f x) * wedgeValue p I f x

def Hodge {X : Base} (d p q : ℕ) (a : Form X) : Prop :=
  Closed a ∧ Same a (deg (p+q) a) ∧
  ∀ x : Points X, ∃ (U : Base) (j : U ⟶ X) (W : Set (Coord d)) (h : Coord d → Points U),
    Chart j W h ∧ (∃ y ∈ W, h y ≫ j = x) ∧ LocalPeriod j W h p (p+q) a

/-- Coordinates are unique modulo coboundaries. The unit has a distinguished index. -/
structure HodgeBasis (X : Base) (d N : ℕ) where
  φ : Fin N → Form X
  p : Fin N → ℕ
  q : Fin N → ℕ
  unit : Fin N
  one : Same (φ unit) (unitForm X)
  types : ∀ a, Hodge d (p a) (q a) (φ a)
  basis : ∀ t : Form X, Closed t → ∃! c : Fin N → ℂ, Same t (∑ i, c i • φ i)

/-! ## Descendant coefficients -/

/-- Descendant order and cohomology basis index. -/
abbrev Mark (N : ℕ) := ℕ × Fin N

/-- The expected dimension is (1−g)(d−3) + ∫β c₁(TX) + r.
At a smooth marking the pullback of the relative tangent complex is
the tangent line, so the psi class is the negative of its first Chern class. -/
def Descendant {X : Base} {d N : ℕ} (K : Character) (TX : Space X)
    (B : HodgeBasis X d N) (g : ℕ) (β : Chain X 2) (s : List (Mark N)) (v : ℂ) : Prop :=
  ∃ e : ℤ, pair (K.ch TX) β = (e : ℂ) ∧
    let dimV : ℤ := (1 - (g : ℤ)) * ((d : ℤ) - 3) + e + s.length
    ∃ (m : ℕ) (A : Ambient m) (H : GWAtlas A X s.length g β),
      VirtualIntegral K A (fun T F ct b t =>
        ∃ (D : MapFamily X T s.length) (l : Fin s.length → Form T),
          GWDescent H F.toFrames D ∧ GWCharacter K TX D ct b l ∧
          t = if dimV < 0 then 0 else
            deg (2 * dimV.toNat) (multiply (List.ofFn fun i : Fin s.length =>
              cup (pot (-deg 2 (l i)) (s.get i).1)
                (pull (D.marks i ≫ D.f) (B.φ (s.get i).2))))) v

/-! ## The action of the half Virasoro algebra

We index the operator Lₖ by r = k+1, so that r = 0 is the string equation.
The coefficient functional on a list s applies the left derivatives
∂₁ ... ∂ₙ in that order as a product of operators (rightmost acts first).
Thus the variables in a Taylor monomial of F appear in reverse order,
as in Getzler §1.3. Repeated even derivatives already include factorials. -/

/-- The Poincaré pairing, its inverse, and all powers of cup product by c₁.
The first index of R is the input, the second is the output. -/
structure Target (X : Base) (d N : ℕ) (K : Character) (TX : Space X)
    (B : HodgeBasis X d N) where
  fundamental : Chain X (2*d)
  oriented : Fundamental X d fundamental
  η : Matrix (Fin N) (Fin N) ℂ
  invη : Matrix (Fin N) (Fin N) ℂ
  pairing : ∀ a b, η a b = pair (cup (B.φ a) (B.φ b)) fundamental
  inverse : η * invη = 1
  R : ℕ → Matrix (Fin N) (Fin N) ℂ
  powers : ∀ i a, Same (cup (pot (deg 2 (K.ch TX)) i) (B.φ a))
    (∑ b, R i a b • B.φ b)
  reps : Set (Chain X 2)
  cycles : ∀ β ∈ reps, Cycle 2 β
  complete : ∀ β : Chain X 2, Cycle 2 β → ∃! c : ↥reps, Homologous β c.val
  gw : ℕ → Chain X 2 → List (Mark N) → ℂ
  geometric : ∀ g β s, Cycle 2 β → Descendant K TX B g β s (gw g β s)

variable {X : Base} {d N : ℕ} {K : Character} {TX : Space X} {B : HodgeBasis X d N}

/-- The coefficient of uⁱ in ∏_{j=0}^{r−1} (u+x+j). -/
def bracket (r i : ℕ) (x : ℂ) : ℂ :=
  Polynomial.coeff (∏ j ∈ Finset.range r,
    (Polynomial.X + Polynomial.C (x + (j : ℂ)))) i

def weight (B : HodgeBasis X d N) (a : Fin N) : ℂ :=
  B.p a + (1 - (d : ℂ)) / 2

def parity (B : HodgeBasis X d N) (x : Mark N) : ℕ :=
  (B.p x.2 + B.q x.2) % 2

/-- Graded Leibniz rule evaluated at zero. For a derivative going to the
left factor, count all odd derivatives to its right going to the right
factor. List multiplicities retain all choices for repeated insertions. -/
def splits (B : HodgeBasis X d N) :
    List (Mark N) → List (List (Mark N) × List (Mark N) × ℂ)
  | [] => [([], [], 1)]
  | x :: xs =>
    (splits B xs).flatMap fun (u, v, sign) =>
      [(x :: u, v, sign * (-1 : ℂ) ^ (parity B x * (v.map (parity B)).sum)),
       (u, x :: v, sign)]

/-- ℏ Z⁻¹ ∂ₓ ∂ᵧ Z at a specified genus, curve class and Taylor derivative.
The connected term lowers the genus. The product term splits genus,
curve class and markings independently. For a fixed total class the
Novikov convolution has finite support by the ample degree bound.
Non-effective classes give empty stable-map spaces. -/
def second (T : Target X d N K TX B) (g : ℕ) (β : Chain X 2)
    (s : List (Mark N)) (x y : Mark N) : ℂ :=
  (if g = 0 then 0 else T.gw (g-1) β (s ++ [x,y])) +
  ∑ h ∈ Finset.range (g+1), ∑' c : ↥T.reps,
    ((splits B s).map fun (u,v,sign) =>
      sign * T.gw h c.val (u ++ [x]) * T.gw (g-h) (β - c.val) (v ++ [y])).sum

/-- Acting by tᵃₘ ∂_{m+k−i,b} replaces one slot in place. The two
variables have equal parity for a nonzero matrix entry. -/
def changeMark (T : Target X d N K TX B) (r i : ℕ)
    (g : ℕ) (β : Chain X 2) (s : List (Mark N)) (j : Fin s.length) : ℂ :=
  let m := (s.get j).1
  let a := (s.get j).2
  if m + r ≤ i then 0 else
    bracket r i (m + weight B a) *
      ∑ b, T.R i a b * T.gw g β (s.set j.val (m+r-i-1, b))

/-- First-order part including the dilaton shift at order one for the unit. -/
def linearTerm (T : Target X d N K TX B) (r : ℕ) (g : ℕ) (β : Chain X 2)
    (s : List (Mark N)) : ℂ :=
  ∑ i ∈ Finset.range (r+1),
    ((∑ j : Fin s.length, changeMark T r i g β s j) -
      bracket r i (1 + weight B B.unit) *
        ∑ b, T.R i B.unit b * T.gw g β (s ++ [(r-i,b)]))

/-- Second-order part of (1.5). The two orders sum to r−i−2.
Raising the input index uses the inverse pairing on the left. -/
def quadraticTerm (T : Target X d N K TX B) (r : ℕ) (g : ℕ) (β : Chain X 2)
    (s : List (Mark N)) : ℂ :=
  (1 / 2 : ℂ) * ∑ i ∈ Finset.range (r-1), ∑ m ∈ Finset.range (r-i-1),
    ∑ a : Fin N, ∑ b : Fin N,
      (-1 : ℂ)^(m+1) * bracket r i (-(m : ℂ) - weight B a) *
      (T.invη * T.R i) a b * second T g β s (m,a) (r-i-2-m,b)

/-- The scalar genus-one correction for L₀, with c_{−1} = 0. -/
def correction (T : Target X d N K TX B) : ℂ :=
  let ch := K.ch TX
  let c := total d ch
  ((3 - (d : ℂ)) * pair (deg (2*d) c) T.fundamental -
    2 * pair (cup (deg 2 ch) (if d = 0 then 0 else deg (2*(d-1)) c)) T.fundamental) / 48

open scoped Classical in
/-- Multiplication terms. Two derivatives of the graded symmetric
quadratic monomial cancel the factor 1/2. Both terms have class zero. -/
def scalarTerm (T : Target X d N K TX B) (r : ℕ) (g : ℕ) (β : Chain X 2)
    (s : List (Mark N)) : ℂ :=
  if Homologous β 0 then
    match s with
    | [(0,a), (0,b)] => if g = 0 then (T.η * (T.R r).transpose) a b else 0
    | [] => if r = 1 ∧ g = 1 then correction T else 0
    | _ => 0
  else 0

/-- For every smooth projective complex variety, Lₖ Z = 0 for all k ≥ −1.
Equivalently all coefficients of Z⁻¹ Lₖ Z vanish. The logarithmic form
uses only connected stable maps, with the disconnected product in second. -/
theorem main :
    ∀ (X : Base) (d : ℕ), Variety X d →
    ∀ (K : Character) (TX : Space X), Bundle TX d → Tangent TX →
    ∀ (N : ℕ) (B : HodgeBasis X d N) (T : Target X d N K TX B),
    ∀ (r g : ℕ) (β : Chain X 2), Cycle 2 β →
    ∀ s : List (Mark N),
      linearTerm T r g β s + quadraticTerm T r g β s + scalarTerm T r g β s = 0 := by
  sorry

end

end OMA.S_wp_virasoro_conjecture

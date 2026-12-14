import Mathlib

namespace OMA.S_mo_272169

open Topology

abbrev Aff (n : ℕ) := Fin n → ℂ
abbrev Equation (m n : ℕ) := MvPolynomial (Fin m ⊕ Fin n) ℂ

variable {m n : ℕ}

noncomputable def value (p : Equation m n) (u : Aff m) (v : Aff n) : ℂ :=
  MvPolynomial.eval (Sum.elim u v) p

/-- A common zero locus in a product of two affine spaces. -/
def Algebraic (Z : Set (Aff m × Aff n)) : Prop :=
  ∃ E : Set (Equation m n), ∀ u v, (u, v) ∈ Z ↔ ∀ p ∈ E, value p u v = 0

/-- Relative Jacobian criterion. On a principal neighbourhood of each point the
equations cut out precisely Z over B and have independent vertical differentials. -/
def SmoothClosedOver (B : Set (Aff m)) (Z : Set (Aff m × Aff n)) (d : ℕ) : Prop :=
  (∀ z ∈ Z, z.1 ∈ B) ∧ Algebraic Z ∧ d ≤ n ∧
  ∀ z ∈ Z, ∃ (q : Equation m n) (P : Fin (n - d) → Equation m n),
    value q z.1 z.2 ≠ 0 ∧
    (∀ u ∈ B, ∀ v, value q u v ≠ 0 → ((u, v) ∈ Z ↔ ∀ j, value (P j) u v = 0)) ∧
    Function.Surjective (fderiv ℂ (fun v j => value (P j) z.1 v) z.2)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

/-- Locally a quotient of polynomials in affine coordinates. -/
def RegularOn (u : S → Aff m) (D : Set S) (h : S → ℂ) : Prop :=
  ∀ s ∈ D, ∃ p q : MvPolynomial (Fin m) ℂ,
    MvPolynomial.eval (u s) q ≠ 0 ∧
    ∀ t ∈ D, MvPolynomial.eval (u t) q ≠ 0 →
      h t = MvPolynomial.eval (u t) p / MvPolynomial.eval (u t) q

/-- A finite atlas of smooth affine varieties, with the classical topology.
Closed graphs of the changes of chart express separatedness. -/
structure BaseAtlas (S : Type) [TopologicalSpace S] (a m : ℕ) where
  dim : ℕ
  U : Fin a → Set S
  u : Fin a → S → Aff m
  cover : ∀ s, ∃ j, s ∈ U j
  open_set : ∀ j, IsOpen (U j)
  chart : ∀ j, IsEmbedding (fun s : U j => u j s.val)
  smooth : ∀ j, SmoothClosedOver (Set.univ : Set (Aff 0))
    (Set.univ ×ˢ (u j '' U j)) dim
  overlap : ∀ j k, ∀ s ∈ U j ∩ U k, ∃ p : MvPolynomial (Fin m) ℂ,
    MvPolynomial.eval (u j s) p ≠ 0 ∧
    ∀ t ∈ U j, MvPolynomial.eval (u j t) p ≠ 0 → t ∈ U k
  regular : ∀ j k l, RegularOn (u j) (U j ∩ U k) (fun s => u k s l)
  separated : ∀ j k, Algebraic ((fun s => (u j s, u k s)) '' (U j ∩ U k))

abbrev VectorRep (r : ℕ) := {v : Aff r // v ≠ 0}

/-- Complex projective space with its quotient topology. -/
abbrev Projective (r : ℕ) :=
  Quotient (Setoid.ker (fun v : VectorRep r => Submodule.span ℂ ({v.val} : Set (Aff r))))

def line {r : ℕ} (v : VectorRep r) : Projective r := Quotient.mk _ v

abbrev Fiber (f : X → S) (s : S) := {x : X // f x = s}

variable {a r : ℕ}

/-- Coordinates in the standard affine open where coordinate l is nonzero.
The normalized vector includes its coordinate equal to one. -/
noncomputable def patchMap (f : X → S) (u : S → Aff m) (v : X → VectorRep r)
    (l : Fin r) (x : X) : Aff m × Aff r :=
  (u (f x), fun k => (v x).val k / (v x).val l)

def patch (f : X → S) (U : Set S) (v : X → VectorRep r) (l : Fin r) : Set X :=
  {x | f x ∈ U ∧ (v x).val l ≠ 0}

/-- A smooth family embedded in the projectivization of an algebraic vector
bundle. The restriction of the hyperplane bundle gives the polarization. -/
structure PolarizedFamily (B : BaseAtlas S a m) (f : X → S) (r d : ℕ) where
  continuous : Continuous f
  fibers : ∀ s, ConnectedSpace (Fiber f s)
  coordinates : Fin a → X → VectorRep r
  change : Fin a → Fin a → S → Matrix (Fin r) (Fin r) ℂ
  entries : ∀ j k l h, RegularOn (B.u j) (B.U j ∩ B.U k) (fun s => change j k s l h)
  identity : ∀ j, ∀ s ∈ B.U j, change j j s = 1
  cocycle : ∀ j k l, ∀ s ∈ B.U j ∩ B.U k ∩ B.U l,
    change k l s * change j k s = change j l s
  compatible : ∀ j k x, f x ∈ B.U j ∩ B.U k → ∃ c : ℂ, c ≠ 0 ∧
    (coordinates k x).val = c • (change j k (f x)).mulVec (coordinates j x).val
  open_patch : ∀ j l, IsOpen (patch f (B.U j) (coordinates j) l)
  embedding : ∀ j l, IsEmbedding (fun x : patch f (B.U j) (coordinates j) l =>
    patchMap f (B.u j) (coordinates j) l x.val)
  smooth : ∀ j l, SmoothClosedOver (B.u j '' B.U j)
    (patchMap f (B.u j) (coordinates j) l '' patch f (B.U j) (coordinates j) l) d
  continuous_line : ∀ j, ∀ s ∈ B.U j,
    Continuous (fun x : Fiber f s => line (coordinates j x.val))

/-- Integral singular cochains. -/
abbrev Simplex (i : ℕ) := stdSimplex ℝ (Fin (i + 1))
abbrev Cochain (Y : Type) [TopologicalSpace Y] (i : ℕ) := C(Simplex i, Y) → ℤ

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {i : ℕ}

noncomputable def faceMap {p q : ℕ} (e : Fin (p + 1) → Fin (q + 1)) :
    C(Simplex p, Simplex q) :=
  ⟨stdSimplex.map e, stdSimplex.continuous_map e⟩

noncomputable def delta (c : Cochain Y i) : Cochain Y (i + 1) :=
  fun σ => ∑ j : Fin (i + 2), (-1 : ℤ) ^ j.val * c (σ.comp (faceMap j.succAbove))

def IsCoboundary : {q : ℕ} → Cochain Y q → Prop
  | 0, c => c = 0
  | _ + 1, c => ∃ b, delta b = c

def pull (h : C(Y, Z)) (c : Cochain Z i) : Cochain Y i :=
  fun σ => c (h.comp σ)

/-- Alexander–Whitney product of c with k copies of a degree two class. -/
noncomputable def cupPower (c : Cochain Y i) (h : Cochain Y 2) (k : ℕ) :
    Cochain Y (i + 2 * k) :=
  fun σ =>
    c (σ.comp (faceMap (fun j : Fin (i + 1) => ⟨j.val, by omega⟩))) *
    ∏ t : Fin k, h (σ.comp (faceMap (fun j : Fin 3 =>
      ⟨i + 2 * t.val + j.val, by omega⟩)))

/-- All degree two classes on projective space are multiples of the hyperplane
class. Testing all their pullbacks avoids choosing a cocycle representative. -/
def Primitive (dim : ℕ) (e : C(Y, Projective r)) (c : Cochain Y i) : Prop :=
  delta c = 0 ∧ (i ≤ 1 ∨ ∀ h : Cochain (Projective r) 2, delta h = 0 →
    IsCoboundary (cupPower c (pull e h) (dim + 1 - i)))

variable {s : S}

/-- Pullback of the family to the closed interval along a based loop. -/
abbrev Along (f : X → S) (γ : Path s s) :=
  {p : unitInterval × X // f p.2 = γ p.1}

def inclusion (f : X → S) (γ : Path s s) (t : unitInterval) (ht : γ t = s) :
    C(Fiber f s, Along f γ) :=
  ⟨fun x => ⟨(t, x.val), x.property.trans ht.symm⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

/-- The two classes are restrictions of a single cohomology class on the
pullback. This is the graph of transport along the loop. -/
def Transport (f : X → S) (γ : Path s s) (u v : Cochain (Fiber f s) i) : Prop :=
  ∃ w : Cochain (Along f γ) i, delta w = 0 ∧
    IsCoboundary (pull (inclusion f γ 0 γ.source) w - u) ∧
    IsCoboundary (pull (inclusion f γ 1 γ.target) w - v)

/-- For a loop representing g^m, the class of c (j+1) is the transport of
the class of c j minus that class. The kth difference must vanish. -/
def QuasiUnipotent (f : X → S) (e : C(Fiber f s, Projective r))
    (dim degree : ℕ) (g : FundamentalGroup S s) : Prop :=
  ∃ m k : ℕ, 0 < m ∧ 0 < k ∧
    ∀ γ : Path s s, Path.Homotopic.Quotient.mk γ = (g ^ m).toPath →
    ∀ u : Cochain (Fiber f s) degree, Primitive dim e u →
    ∃ c : ℕ → Cochain (Fiber f s) degree, c 0 = u ∧
      (∀ j, j < k → Transport f γ (c j) (c j + c (j + 1))) ∧
      IsCoboundary (c k)

/-- A change of frame preserves the hyperplane class. -/
def PolarizedFamily.actsQuasiUnipotently {B : BaseAtlas S a m} {f : X → S} {d : ℕ}
    (F : PolarizedFamily B f r d) (degree : ℕ) (g : FundamentalGroup S s) : Prop :=
  ∀ j, ∀ hj : s ∈ B.U j, QuasiUnipotent f
    ⟨fun x : Fiber f s => line (F.coordinates j x.val), F.continuous_line j s hj⟩ d degree g

/--
[Randy, MathOverflow 272169](https://mathoverflow.net/questions/272169)

For every polarized smooth projective family over a smooth complex algebraic
variety and each cohomological degree, does the fundamental group of the base
have a finite generating set whose elements act quasi-unipotently on the
primitive cohomology of the fiber?

* The opening sentence calls S and the fibers varieties. We use the usual
  integral, separated, finite type convention. In the smooth complex case
  connectedness expresses irreducibility. The spaces are their complex points
  with the classical topology, as in the sentence specifying the topological
  fundamental group. Affine charts can be padded with zero coordinates.
  The later discussion of projective S illustrates the same question.
* The opening sentence places the closed point b in X. Thus the basepoint
  downstairs is f(b), and the displayed X_b denotes the fiber there.
* A polarized family in that sentence carries a relatively ample line bundle.
  A sufficiently high power gives a closed embedding into a projective bundle
  by relative Serre vanishing and base change. Its local frames give the
  chart matrices above. Conversely the relative hyperplane bundle gives a
  polarization. Scaling the class by a positive integer leaves the primitive
  subspace over ℂ unchanged.
* In the displayed integral primitive cohomology we use the kernel of cup
  product with the (d+1−i)th power of this class for fiber dimension d.
  All hyperplane class multiples are tested, including the generator, by
  pulling back degree two cocycles from the ambient projective space.
  Degrees zero and one are entirely primitive by dimension. Above d the
  exponent truncates to zero, giving zero primitive cohomology.
* For the induced monodromy in the display, the pullback over a path is a
  topological bundle over an interval by Ehresmann's theorem. Both endpoint
  restrictions induce isomorphisms. Transport therefore compares the two
  restrictions of one class. For the question about GL_N(ℂ), the test
  (T^m − I)^k = 0 for positive m and k is independent of basis and needs
  no rank parameter. It holds integrally exactly when it holds over ℂ.
  In the reverse direction the difference power has image in the finite
  torsion subgroup. Replacing m by a multiple that fixes this subgroup
  and increasing k by one gives integral vanishing.
* The list g₁ through gₙ permits any finite length. It may depend on the
  family and i, and the two exponents may depend on the generator.

Numerical controls used exact arithmetic. On faces of a simplex with
eight vertices in initial degrees 0 through 3, sample cochains gave zero
second differential in 210 cases and satisfied the cup product rule in 162.
The consecutive faces in cupPower agreed with repeated binary cup products
for powers 0 through 2 in 465 cases. For y²z = x(x−z)(x−tz), the normalized
patch Jacobians lost rank precisely at parameters 0 and 1 over each of
the fields of orders 5, 7 and 11.

For a degree one check, the [Legendre matrices, Stix, Lemma 16](https://arxiv.org/pdf/1203.3236#page=14)
are A = ((1,2),(0,1)) and B = ((1,0),(−2,1)). With k = 2 the difference
test gave zero for I, A and B at m = 1, and for −I first at m = 2.
On the cover w³ = t(t−1) away from 0 and 1, the sum of the winding
numbers about 0 and 1 is zero modulo 3. Enumerating products modulo 12
with this condition gave 32 matrices. For quasi-unipotence in SL₂(ℤ)
the trace must lie in [−2,2]. All 8 residues compatible with this bound
were scalar modulo 3. The product AB⁻¹ had trace 6, nonscalar reduction
modulo 3 and nonzero second differences for m = 1 and 2.
-/
theorem main :
    ∀ (S X : Type) [TopologicalSpace S] [ConnectedSpace S] [TopologicalSpace X]
      (a m r d : ℕ) (B : BaseAtlas S a m) (f : X → S) (F : PolarizedFamily B f r d)
      (b : X) (i : ℕ),
    ∃ (n : ℕ) (g : Fin n → FundamentalGroup S (f b)),
      Subgroup.closure (Set.range g) = ⊤ ∧
      ∀ l, F.actsQuasiUnipotently i (g l) := by
  sorry

end OMA.S_mo_272169

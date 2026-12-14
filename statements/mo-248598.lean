import Mathlib

/-!
# Higher Chow groups: a basic case

Joe asks whether the natural map from global invertible regular functions
to the integral higher Chow group CH¹(Y, 1) is always an isomorphism.
https://mathoverflow.net/questions/248598

The phrase *smooth irreducible variety over a field* is interpreted as a
smooth, separated scheme of finite type over an arbitrary field, with
irreducible source. Smoothness supplies local finite type and
quasi-compactness supplies the rest of the finite-type condition. The
phrase *group of invertible functions on Y* means units of global sections.
The case Y = Spec(k) mentioned in the question is included.

For the higher Chow group in the question, use Bloch's simplicial
complex in codimension one with integer coefficients. The coordinates
are t₀ through tₙ with sum 1, and face i sets tᵢ to zero. A generator is
the generic point of a prime divisor. Meeting all faces properly
is equivalent here to containing no vertex copy of Y, because all
faces are irreducible and every face contains a vertex. The face
multiplicity is the finite local length of the scheme-theoretic
intersection at a codimension-one point of the face. Boundaries have
finite support and are computed coefficientwise. In degree one, the
quotient identifies cycles whose difference is a degree-two boundary.

For the embedding in the question, the unit u has representative
div(1 + (u − 1)t₁) on the one-simplex. The sign convention identifies
this representative with the ratio of the defining function at vertex 1
to its value at vertex 0, which is u.

Over the fields with 3, 5 and 7 elements, numerical checks compared
face substitutions through degree two with inserting a zero
barycentric coordinate. They compared the endpoint ratios with every
unit and the three edge divisors of t₀ + u t₁ + uv t₂ with the
representatives of v, uv and u for all pairs of units. The last edge of
the divisor of (t₁ − 2)² + 2t₂ also gave a double root at t₁ = 2.

Not stated here: the parenthetical K-theory description and the request
for a reference, since the question's central claim concerns CH¹(Y, 1).
The answer cites Corollary 4.2 and Theorem 19.1 of Mazza–Voevodsky–Weibel,
Lecture Notes on Motivic Cohomology. Theorem 19.1 is stated over perfect
fields. https://www.claymath.org/wp-content/uploads/2022/03/Motivic-Cohomology.pdf
https://mathoverflow.net/a/248614

Bloch records the codimension-one computation for regular varieties in
§1 of Algebraic K-Theory, Motives, and Algebraic Cycles.
https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1990.1/ICM1990.1.ocr.pdf#page=132
-/

namespace OMA.S_mo_248598

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}

noncomputable def simplexProjection (k : Type u) [Field k] (n : ℕ) :
    Spec (CommRingCat.of (MvPolynomial (Fin n) k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom MvPolynomial.C)

noncomputable abbrev simplexOver (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) : Scheme :=
  pullback f (simplexProjection k n)

noncomputable def coordinate (n : ℕ) (i : Fin (n + 1)) : MvPolynomial (Fin n) k :=
  Fin.cases (1 - ∑ j : Fin n, MvPolynomial.X j) MvPolynomial.X i

noncomputable def vertex (f : Y ⟶ Spec (CommRingCat.of k))
    (n : ℕ) (i : Fin (n + 1)) : Y ⟶ simplexOver f n :=
  pullback.lift (𝟙 Y)
    (f ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval
      (fun j : Fin n => if j.succ = i then (1 : k) else 0)))) (by
    have h : (MvPolynomial.eval (fun j : Fin n => if j.succ = i then (1 : k) else 0)).comp
        MvPolynomial.C = RingHom.id k := by ext c; simp
    simp [simplexProjection, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

noncomputable def faceSubstitution (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    MvPolynomial (Fin n) k :=
  if j.succ = i then 0
  else if h : j.succ.val < i.val then
    coordinate n ⟨j.succ.val, by have := i.isLt; omega⟩
  else coordinate n j

noncomputable def face (f : Y ⟶ Spec (CommRingCat.of k))
    (n : ℕ) (i : Fin (n + 2)) : simplexOver f n ⟶ simplexOver f (n + 1) :=
  pullback.map f (simplexProjection k n) f (simplexProjection k (n + 1)) (𝟙 _)
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom MvPolynomial.C
      (faceSubstitution (k := k) n i)))) (𝟙 _) (by simp) (by
    have h : (MvPolynomial.eval₂Hom MvPolynomial.C
        (faceSubstitution (k := k) n i)).comp MvPolynomial.C = MvPolynomial.C := by
      ext c
      simp
    simp only [Category.comp_id, simplexProjection, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, h])

abbrev primeDivisors (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) :=
  {x : simplexOver f n // ringKrullDim ((simplexOver f n).presheaf.stalk x) = 1 ∧
    ∀ i : Fin (n + 1), ¬ Set.range (vertex f n i) ⊆ closure ({x} : Set (simplexOver f n))}

abbrev cycles (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) := primeDivisors f n →₀ ℤ

noncomputable def intersectionMultiplicity {X Z : Scheme.{u}} (ι : Z ⟶ X)
    (x : X) (a : Z) : ℤ := by
  classical
  exact if h : x ⤳ ι a then
    let divisorIdeal := Ideal.comap (X.presheaf.stalkSpecializes h).hom
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    let faceIdeal := RingHom.ker (ι.stalkMap a).hom
    (Module.length (X.presheaf.stalk (ι a))
      ((X.presheaf.stalk (ι a)) ⧸ (divisorIdeal ⊔ faceIdeal))).toNat
  else 0

noncomputable def boundary (f : Y ⟶ Spec (CommRingCat.of k)) (n : ℕ) :
    cycles f (n + 1) →+ (primeDivisors f n → ℤ) :=
  Finsupp.liftAddHom fun x =>
    AddMonoidHom.mk' (fun m a =>
      m * ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val *
        intersectionMultiplicity (face f n i) x.val a.val) (by
        intro a b
        ext x
        apply add_mul)

noncomputable def oneCycles (f : Y ⟶ Spec (CommRingCat.of k)) := (boundary f 0).ker

noncomputable def oneBoundaries (f : Y ⟶ Spec (CommRingCat.of k)) :
    AddSubgroup (oneCycles f) :=
  (boundary f 1).range.comap (Finsupp.coeFnAddHom.comp (oneCycles f).subtype)

noncomputable abbrev higherChowOne (f : Y ⟶ Spec (CommRingCat.of k)) :=
  (oneCycles f) ⧸ oneBoundaries f

noncomputable def simplexParameter (f : Y ⟶ Spec (CommRingCat.of k)) :
    Γ(simplexOver f 1, ⊤) :=
  (pullback.snd f (simplexProjection k 1)).appTop
    ((Scheme.ΓSpecIso _).inv (MvPolynomial.X (0 : Fin 1)))

noncomputable def unitDivisorCoefficient (f : Y ⟶ Spec (CommRingCat.of k))
    (a : Γ(Y, ⊤)ˣ) (x : primeDivisors f 1) : ℤ :=
  let X := simplexOver f 1
  let sectionValue : Γ(X, ⊤) :=
    1 + ((pullback.fst f (simplexProjection k 1)).appTop (a : Γ(Y, ⊤)) - 1) *
      simplexParameter f
  let germ := X.presheaf.germ ⊤ x.val trivial sectionValue
  (Module.length (X.presheaf.stalk x.val)
    ((X.presheaf.stalk x.val) ⧸ Ideal.span {germ})).toNat

theorem main :
    ∀ (k : Type u) [Field k] (Y : Scheme.{u}) [IrreducibleSpace Y]
      (f : Y ⟶ Spec (CommRingCat.of k)) [Smooth f] [QuasiCompact f] [IsSeparated f],
    ∃ e : Γ(Y, ⊤)ˣ ≃* Multiplicative (higherChowOne f), ∀ a : Γ(Y, ⊤)ˣ,
      ∃ z : oneCycles f,
        (∀ x : primeDivisors f 1, z.val x = unitDivisorCoefficient f a x) ∧
        e a = Multiplicative.ofAdd (QuotientAddGroup.mk' (oneBoundaries f) z) := by
  sorry

end OMA.S_mo_248598

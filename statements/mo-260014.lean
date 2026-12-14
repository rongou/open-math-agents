import Mathlib

/-!
# Quantum Cohomology of fiber products

Source: https://mathoverflow.net/questions/260014
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The source is a question, with no answers posted. It asserts one fact (the product formula,
  called well known there) and asks whether any general result relates the small quantum
  cohomology of a fiber product `W = X x_Y Z`, for maps `X -> Y` and `Z -> Y`, to the quantum
  cohomologies of `X`, `Y`, `Z`, and whether a quantum analogue of the Eilenberg-Moore spectral
  sequence can be hoped for. The statement below converts that question into the corresponding
  existence assertions, in the same two parts.
* Part one is the product formula of the source, the quantum Kunneth theorem of Kontsevich-Manin
  (Quantum cohomology of a product, Invent. Math. 124 (1996) 313-339): the small quantum
  cohomology of a product variety is the tensor product of the small quantum cohomologies of
  the factors, compatibly with the pullbacks from the factors.
* Part two is the hoped-for quantum Eilenberg-Moore relation. Classically, for a pullback square
  with `Y` simply connected and one map a fibration, there is a spectral sequence with
  `E2 = Tor_{H*(Y)}(H*(X), H*(Z))`-class terms converging to `H*(X x_Y Z)` (Eilenberg-Moore 1962;
  see e.g. Smith, Lectures on the Eilenberg-Moore spectral sequence, 1970). The quantum analogue
  asserted here is its abutment-level form: a finite filtration of `QH*(W)` as a module over
  `QH*(Y)` (through the common pullback from `Y`) whose graded pieces are subquotients of the
  Tor modules `Tor_p^{QH*(Y)}(QH*(X), QH*(Z))`. Differentials and higher pages are suppressed in
  this shadow form; the assertion is that these Tor modules, over the quantum ring of the base,
  are the terms relating `QH*(W)` to `QH*(X)`, `QH*(Y)`, `QH*(Z)`.
* Literature check behind part two: no general quantum Eilenberg-Moore spectral sequence and no
  general formula for quantum cohomology of an arbitrary fiber product was found. Related work
  exists for fiber bundles (fiberwise quantum cohomology of Lu, Comm. Anal. Geom. 6 (1998)
  511-588, and vertical quantum cohomology of Astashkevich-Sadov, hep-th/9401103, with base-change
  properties for pulled-back bundles), but that is not a relation for a general fiber product
  `X x_Y Z` of the kind asked in the source. Research therefore gives no proof to formalize for
  part two; part one alone would be only the special case of a fiber product over a point, which
  is not the question asked, so this is a statement-only formalization.
* Encoding: Mathlib has no small quantum cohomology of varieties, no Gromov-Witten invariants
  and no quantum product, so `HX`, `HY`, `HZ`, `HW`, `HP` below are the small quantum cohomology
  algebras (over the rationals) of varieties `X`, `Y`, `Z`, `W = X x_Y Z` and `X x Y`
  respectively, taken as primitive algebraic data, and the algebra homomorphisms are the
  pullbacks induced by the maps of varieties (contravariant), with the fiber-product identity
  `pullW_X comp pullX = pullW_Z comp pullZ` recording that both projections from `W` compose
  with the maps to `Y` compatibly. Grading and Novikov completion/parameters are suppressed, and
  Tor is the total (ungraded) Tor over `HY` in the category of `HY`-modules, via Mathlib's
  left-derived tensor product. The smoothness, projectivity and simple-connectedness comfort
  hypotheses of the classical Eilenberg-Moore theorem are part of the intended reading of the
  variety data, as in the source question, which states the maps without further hypotheses.
-/

namespace OMA.S_mo_260014

open CategoryTheory CategoryTheory.Limits

/-- Algebraic shadow of a diagram of varieties `X -> Y <- Z` with fiber product `W = X x_Y Z`
and product `X x Y`: the types are the small quantum cohomology algebras of `X`, `Y`, `Z`, `W`
and the product, and the homomorphisms are pullbacks along the structure maps and projections. -/
structure FiberProductQuantumData
    (HX HY HZ HW HP : Type)
    [CommRing HX] [CommRing HY] [CommRing HZ] [CommRing HW] [CommRing HP]
    [Algebra ℚ HX] [Algebra ℚ HY] [Algebra ℚ HZ] [Algebra ℚ HW] [Algebra ℚ HP] where
  /-- Pullback on quantum cohomology along `X -> Y`. -/
  pullX : HY →ₐ[ℚ] HX
  /-- Pullback on quantum cohomology along `Z -> Y`. -/
  pullZ : HY →ₐ[ℚ] HZ
  /-- Pullback on quantum cohomology along the projection `W -> X`. -/
  pullW_X : HX →ₐ[ℚ] HW
  /-- Pullback on quantum cohomology along the projection `W -> Z`. -/
  pullW_Z : HZ →ₐ[ℚ] HW
  /-- The two composites from `Y` to `W` agree, as they must for a fiber product. -/
  pullW_eq : pullW_X.comp pullX = pullW_Z.comp pullZ
  /-- Pullback on quantum cohomology along the projection `X x Y -> X`. -/
  pullP_X : HX →ₐ[ℚ] HP
  /-- Pullback on quantum cohomology along the projection `X x Y -> Y`. -/
  pullP_Y : HY →ₐ[ℚ] HP

/-- `QH*(X)` as a module over `QH*(Y)`, via pullback along `X -> Y`. -/
noncomputable def moduleX {HX HY HZ HW HP : Type}
    [CommRing HX] [CommRing HY] [CommRing HZ] [CommRing HW] [CommRing HP]
    [Algebra ℚ HX] [Algebra ℚ HY] [Algebra ℚ HZ] [Algebra ℚ HW] [Algebra ℚ HP]
    (D : FiberProductQuantumData HX HY HZ HW HP) : ModuleCat HY :=
  letI : Algebra HY HX := D.pullX.toRingHom.toAlgebra
  ModuleCat.of HY HX

/-- `QH*(Z)` as a module over `QH*(Y)`, via pullback along `Z -> Y`. -/
noncomputable def moduleZ {HX HY HZ HW HP : Type}
    [CommRing HX] [CommRing HY] [CommRing HZ] [CommRing HW] [CommRing HP]
    [Algebra ℚ HX] [Algebra ℚ HY] [Algebra ℚ HZ] [Algebra ℚ HW] [Algebra ℚ HP]
    (D : FiberProductQuantumData HX HY HZ HW HP) : ModuleCat HY :=
  letI : Algebra HY HZ := D.pullZ.toRingHom.toAlgebra
  ModuleCat.of HY HZ

/-- `QH*(W)` as a module over `QH*(Y)`, via pullback along either projection from the fiber
product to `Y` (the two agree by `pullW_eq`). -/
noncomputable def moduleW {HX HY HZ HW HP : Type}
    [CommRing HX] [CommRing HY] [CommRing HZ] [CommRing HW] [CommRing HP]
    [Algebra ℚ HX] [Algebra ℚ HY] [Algebra ℚ HZ] [Algebra ℚ HW] [Algebra ℚ HP]
    (D : FiberProductQuantumData HX HY HZ HW HP) : ModuleCat HY :=
  letI : Algebra HY HW := (D.pullW_X.comp D.pullX).toRingHom.toAlgebra
  ModuleCat.of HY HW

/-- The total Tor module `Tor_p^{QH*(Y)}(QH*(X), QH*(Z))`, the quantum analogue of the
`E2`-page term of the classical Eilenberg-Moore spectral sequence. -/
noncomputable def torObj {HX HY HZ HW HP : Type}
    [CommRing HX] [CommRing HY] [CommRing HZ] [CommRing HW] [CommRing HP]
    [Algebra ℚ HX] [Algebra ℚ HY] [Algebra ℚ HZ] [Algebra ℚ HW] [Algebra ℚ HP]
    (D : FiberProductQuantumData HX HY HZ HW HP) (p : ℕ) : ModuleCat HY :=
  ((Tor (ModuleCat HY) p).obj (moduleX D)).obj (moduleZ D)

theorem main :
    ∀ {HX HY HZ HW HP : Type}
      [CommRing HX] [CommRing HY] [CommRing HZ] [CommRing HW] [CommRing HP]
      [Algebra ℚ HX] [Algebra ℚ HY] [Algebra ℚ HZ] [Algebra ℚ HW] [Algebra ℚ HP]
      (D : FiberProductQuantumData HX HY HZ HW HP),
      (∃ e : (TensorProduct ℚ HX HY) ≃ₐ[ℚ] HP,
        (∀ x : HX, e (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := HX) (B := HY) x) =
          D.pullP_X x) ∧
        (∀ y : HY, e (Algebra.TensorProduct.includeRight (R := ℚ) (A := HX) (B := HY) y) =
          D.pullP_Y y)) ∧
      (∃ (F : ℕ → ModuleCat HY) (incl : ∀ p : ℕ, F (p + 1) ⟶ F p),
        (∀ p : ℕ, Mono (incl p)) ∧
        Nonempty (F 0 ≅ moduleW D) ∧
        (∃ N : ℕ, IsZero (F N)) ∧
        ∀ p : ℕ, ∃ (A : ModuleCat HY) (u : A ⟶ torObj D p) (v : A ⟶ cokernel (incl p)),
          Mono u ∧ Epi v) := by
  sorry

end OMA.S_mo_260014

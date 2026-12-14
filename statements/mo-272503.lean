import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Algebra.Field.Rat

namespace OMA.S_mo_272503

/-- A category fibered in groupoids restricted to field extensions of a base field `k`
(e.g., the restriction of an algebraic stack `X` over `Spec k` to `k`-fields). -/
structure FieldStack (k : Type) [Field k] where
  Obj : ∀ (F : Type) [Field F], (k →+* F) → Type
  Iso : ∀ {F : Type} [Field F] {s : k →+* F}, Obj F s → Obj F s → Type
  isoRefl : ∀ {F : Type} [Field F] {s : k →+* F} (x : Obj F s), Iso x x
  isoSymm : ∀ {F : Type} [Field F] {s : k →+* F} {x y : Obj F s}, Iso x y → Iso y x
  isoTrans : ∀ {F : Type} [Field F] {s : k →+* F} {x y z : Obj F s},
    Iso x y → Iso y z → Iso x z
  pull : ∀ {F E : Type} [Field F] [Field E] {sF : k →+* F} {sE : k →+* E}
    (φ : F →+* E), φ.comp sF = sE → Obj F sF → Obj E sE
  pullIso : ∀ {F E : Type} [Field F] [Field E] {sF : k →+* F} {sE : k →+* E}
    (φ : F →+* E) (h : φ.comp sF = sE) {x y : Obj F sF},
    Iso x y → Iso (pull φ h x) (pull φ h y)
  pullId : ∀ {F : Type} [Field F] {sF : k →+* F} (x : Obj F sF),
    Iso (pull (RingHom.id F) (RingHom.id_comp sF) x) x
  pullComp : ∀ {F E D : Type} [Field F] [Field E] [Field D]
    {sF : k →+* F} {sE : k →+* E} {sD : k →+* D}
    (φ : F →+* E) (hφ : φ.comp sF = sE) (ψ : E →+* D) (hψ : ψ.comp sE = sD)
    (x : Obj F sF),
    Iso (pull ψ hψ (pull φ hφ x)) (pull (ψ.comp φ) (by rw [RingHom.comp_assoc, hφ, hψ]) x)

/-- Two field-valued points `y ∈ X(F)` and `x ∈ X(L)` represent the same point of `|X|`
if they become isomorphic over a common field extension `E`. -/
def SamePoint {k : Type} [Field k] (X : FieldStack k)
    {F L : Type} [Field F] [Field L] {sF : k →+* F} {sL : k →+* L}
    (y : X.Obj F sF) (x : X.Obj L sL) : Prop :=
  ∃ (E : Type) (_ : Field E) (sE : k →+* E)
    (φ : F →+* E) (hφ : φ.comp sF = sE)
    (ψ : L →+* E) (hψ : ψ.comp sL = sE),
    Nonempty (X.Iso (X.pull φ hφ y) (X.pull ψ hψ x))

/-- A residual gerbe `G ↪ X` of a point `x ∈ X(L)` with residue field `K` (over `k`):
objects in `G` admit a canonical `k`-field map `K →+* F` (corresponding to `Spec F → G → Spec K`)
that is functorial in field extensions and invariant under isomorphism, and every field-valued
point representing the same point `|x|` lies in `G`. -/
structure ResidualGerbe {k : Type} [Field k] (X : FieldStack k)
    {L : Type} [Field L] {sL : k →+* L} (x : X.Obj L sL)
    (K : Type) [Field K] (sK : k →+* K) where
  inGerbe : ∀ {F : Type} [Field F] {sF : k →+* F}, X.Obj F sF → Prop
  mem_of_samePoint : ∀ {F : Type} [Field F] {sF : k →+* F} (y : X.Obj F sF),
    SamePoint X y x → inGerbe y
  resMap : ∀ {F : Type} [Field F] {sF : k →+* F} (y : X.Obj F sF),
    inGerbe y → K →+* F
  resMap_base : ∀ {F : Type} [Field F] {sF : k →+* F} (y : X.Obj F sF) (hy : inGerbe y),
    (resMap y hy).comp sK = sF
  resMap_pull : ∀ {F E : Type} [Field F] [Field E] {sF : k →+* F} {sE : k →+* E}
    (φ : F →+* E) (hφ : φ.comp sF = sE) (y : X.Obj F sF)
    (hy : inGerbe y) (hpy : inGerbe (X.pull φ hφ y)),
    resMap (X.pull φ hφ y) hpy = φ.comp (resMap y hy)
  resMap_iso : ∀ {F : Type} [Field F] {sF : k →+* F} {y₁ y₂ : X.Obj F sF}
    (h₁ : inGerbe y₁) (h₂ : inGerbe y₂),
    X.Iso y₁ y₂ → resMap y₁ h₁ = resMap y₂ h₂

/-- A subfield `F ⊆ L` containing `k` is an iso-field of definition for `x ∈ X(L)` if there exists
an object `y ∈ X(F)` that becomes isomorphic to `x` over some extension `E / L`. -/
def IsIsoFieldOfDef {k L : Type} [Field k] [Field L] {sL : k →+* L}
    (X : FieldStack k) (x : X.Obj L sL) (F : Subfield L) : Prop :=
  ∃ (sF : k →+* F) (_ : F.subtype.comp sF = sL) (y : X.Obj F sF)
    (E : Type) (_ : Field E) (sE : k →+* E)
    (ψ : L →+* E) (hψ : ψ.comp sL = sE),
    Nonempty (X.Iso
      (X.pull (ψ.comp F.subtype) (by rw [RingHom.comp_assoc, ‹F.subtype.comp sF = sL›, hψ]) y)
      (X.pull ψ hψ x))

/-- A subfield `F ⊆ L` containing `k` is a strict field of definition for `x ∈ X(L)` if there
exists an object `y ∈ X(F)` whose pullback along `F ↪ L` is isomorphic to `x` over `L`. -/
def IsFieldOfDef {k L : Type} [Field k] [Field L] {sL : k →+* L}
    (X : FieldStack k) (x : X.Obj L sL) (F : Subfield L) : Prop :=
  ∃ (sF : k →+* F) (hF : F.subtype.comp sF = sL) (y : X.Obj F sF),
    Nonempty (X.Iso (X.pull F.subtype hF y) x)

/-- Intersection of all iso-fields of definition of `x` inside `L` (Question 2). -/
def isoFieldIntersection {k L : Type} [Field k] [Field L] {sL : k →+* L}
    (X : FieldStack k) (x : X.Obj L sL) : Set L :=
  { a : L | ∀ F : Subfield L, IsIsoFieldOfDef X x F → a ∈ F }

/-- Intersection of all strict fields of definition of `x` inside `L` (Question 3). -/
def fieldOfModuliDef {k L : Type} [Field k] [Field L] {sL : k →+* L}
    (X : FieldStack k) (x : X.Obj L sL) : Set L :=
  { a : L | ∀ F : Subfield L, IsFieldOfDef X x F → a ∈ F }

/-- The Galois/automorphism equalizer `{ a ∈ L | ∀ σ ∈ Aut(L/k), σ^* x ≅ x → σ(a) = a }`. -/
def autoEqualizer {k L : Type} [Field k] [Field L] {sL : k →+* L}
    (X : FieldStack k) (x : X.Obj L sL) : Set L :=
  { a : L | ∀ (σ : L →+* L) (_ : Function.Bijective σ) (hσ : σ.comp sL = sL),
    Nonempty (X.Iso (X.pull σ hσ x) x) → σ a = a }

/-- The Gaussian rational field `ℚ(i)`, represented explicitly as pairs `(re, im) : ℚ × ℚ`. -/
structure Qi where
  re : ℚ
  im : ℚ
  deriving DecidableEq

/-- `2 × 2` matrices over a field `F`, used to define the Hamilton quaternion `μ₂`-gerbe. -/
structure Mat2 (F : Type) where
  a : F
  b : F
  c : F
  d : F

/-- Matrix multiplication on `Mat2 F`. -/
def Mat2.mul {F : Type} [Field F] (M N : Mat2 F) : Mat2 F :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Matrix addition on `Mat2 F`. -/
def Mat2.add {F : Type} [Field F] (M N : Mat2 F) : Mat2 F :=
  ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩

/-- Objects of the Hamilton quaternion `μ₂`-gerbe over a `ℚ`-field `F`:
pairs of `2 × 2` matrices `(I, J)` over `F` with `I² = -1`, `J² = -1`, and `IJ + JI = 0`
(i.e., splittings of the quaternion algebra `(-1, -1)_F ≅ M₂(F)`). -/
structure QuatObj (F : Type) [Field F] where
  I : Mat2 F
  J : Mat2 F
  hI : Mat2.mul I I = ⟨-1, 0, 0, -1⟩
  hJ : Mat2.mul J J = ⟨-1, 0, 0, -1⟩
  hIJ : Mat2.add (Mat2.mul I J) (Mat2.mul J I) = ⟨0, 0, 0, 0⟩

/-- Complete answer to `mo-272503` (Residual gerbe and field of moduli):
1. For any residual gerbe `G` of `x ∈ X(L)` with residue field `K`, there is a canonical
   injective `k`-field homomorphism `ι : K →+* L`.
2. Its image `Set.range ι` is always contained in `isoFieldIntersection X x`, in
   `fieldOfModuliDef X x`, and in `autoEqualizer X x` (with `isoFieldIntersection ⊆ fieldOfModuliDef`).
3. If `G` is neutral (admits a `K`-rational object becoming isomorphic to `x` over an extension `E/L`),
   then `Set.range ι = isoFieldIntersection X x`.
4. In general, `Set.range ι` can be strictly smaller than both `isoFieldIntersection` and
   `fieldOfModuliDef`: for the Hamilton quaternion `μ₂`-gerbe over `ℚ` and its splitting
   point `x₀` over `L = ℚ(i)` (with residue field `K = ℚ`), there is no object over any proper
   subfield of `ℚ(i)`, so `Set.range ι ⊂ isoFieldIntersection = fieldOfModuliDef = Set.univ`,
   whereas `autoEqualizer` recovers `Set.range ι = ℚ` exactly. -/
theorem main :
    (∀ {k L K : Type} [Field k] [Field L] [Field K]
      {sL : k →+* L} {sK : k →+* K}
      (X : FieldStack k) (x : X.Obj L sL) (G : ResidualGerbe X x K sK),
      ∃ ι : K →+* L,
        Function.Injective ι ∧
        ι.comp sK = sL ∧
        Set.range ι ⊆ isoFieldIntersection X x ∧
        isoFieldIntersection X x ⊆ fieldOfModuliDef X x ∧
        Set.range ι ⊆ autoEqualizer X x ∧
        ((∃ (y₀ : X.Obj K sK) (E : Type) (_ : Field E) (sE : k →+* E)
            (ψ : L →+* E) (hψ : ψ.comp sL = sE) (hψι : (ψ.comp ι).comp sK = sE),
            Nonempty (X.Iso (X.pull (ψ.comp ι) hψι y₀) (X.pull ψ hψ x))) →
          Set.range ι = isoFieldIntersection X x)) ∧
    (∃ (_ : Field Qi) (sQi : ℚ →+* Qi) (X : FieldStack ℚ) (x₀ : X.Obj Qi sQi)
      (G : ResidualGerbe X x₀ ℚ (RingHom.id ℚ)),
      (∀ (F : Type) [Field F] (sF : ℚ →+* F), X.Obj F sF = QuatObj F) ∧
      Function.Injective sQi ∧
      Set.range sQi ⊂ isoFieldIntersection X x₀ ∧
      Set.range sQi ⊂ fieldOfModuliDef X x₀ ∧
      isoFieldIntersection X x₀ = Set.univ ∧
      fieldOfModuliDef X x₀ = Set.univ ∧
      autoEqualizer X x₀ = Set.range sQi) := by
  sorry

end OMA.S_mo_272503

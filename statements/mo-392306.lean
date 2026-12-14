import Mathlib

namespace OMA.S_mo_392306

open scoped Pointwise

abbrev MatrixGL (n : ℕ) (R : Type) [CommRing R] :=
  Matrix.GeneralLinearGroup (Fin n) R

/-- The coordinates are the matrix entries and the inverse determinant. -/
abbrev Coordinates (n : ℕ) (R : Type) [CommRing R] :=
  MvPolynomial (Option (Fin n × Fin n)) R

noncomputable def matrixEvaluation {n : ℕ} {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) (g : MatrixGL n R) : Coordinates n A →+* R :=
  MvPolynomial.eval₂Hom f fun
    | some (i, j) => g.val i j
    | none => ↑((Matrix.GeneralLinearGroup.det g)⁻¹)

def matrixZeroSet {n : ℕ} {A R : Type} [CommRing A] [CommRing R]
    (f : A →+* R) (E : Set (Coordinates n A)) : Set (MatrixGL n R) :=
  {g | ∀ q ∈ E, matrixEvaluation f g q = 0}

noncomputable def determinantRelation (n : ℕ) : Coordinates n ℤ :=
  MvPolynomial.X none *
    Matrix.det (fun i j : Fin n => MvPolynomial.X (some (i, j))) - 1

/-- A flat affine integral group model of finite type in a closed matrix representation. -/
structure IntegralModel (n : ℕ) where
  equations : Set (Coordinates n ℤ)
  flat : Module.Flat ℤ
    (Coordinates n ℤ ⧸ Ideal.span (insert (determinantRelation n) equations))
  one_mem : ∀ (R : Type) [CommRing R],
    1 ∈ matrixZeroSet (Int.castRingHom R) equations
  mul_mem : ∀ (R : Type) [CommRing R] {x y : MatrixGL n R},
    x ∈ matrixZeroSet (Int.castRingHom R) equations →
    y ∈ matrixZeroSet (Int.castRingHom R) equations →
    x * y ∈ matrixZeroSet (Int.castRingHom R) equations
  inv_mem : ∀ (R : Type) [CommRing R] {x : MatrixGL n R},
    x ∈ matrixZeroSet (Int.castRingHom R) equations →
    x⁻¹ ∈ matrixZeroSet (Int.castRingHom R) equations

def IntegralModel.points {n : ℕ} (G : IntegralModel n) (R : Type) [CommRing R] :
    Subgroup (MatrixGL n R) where
  carrier := matrixZeroSet (Int.castRingHom R) G.equations
  one_mem' := G.one_mem R
  mul_mem' := G.mul_mem R
  inv_mem' := G.inv_mem R

def ZariskiClosed {n : ℕ} {K : Type} [Field K] (S : Set (MatrixGL n K)) : Prop :=
  ∃ E : Set (Coordinates n K), S = matrixZeroSet (RingHom.id K) E

def ZariskiConnected {n : ℕ} {K : Type} [Field K] (S : Set (MatrixGL n K)) : Prop :=
  ∀ U V : Set (MatrixGL n K), ZariskiClosed U → ZariskiClosed V →
    S ⊆ U ∪ V → Disjoint (S ∩ U) (S ∩ V) → S ⊆ U ∨ S ⊆ V

def Normalizes {H : Type} [Group H] (S U : Set H) : Prop :=
  ∀ s ∈ S, ∀ u : H, s * u * s⁻¹ ∈ U ↔ u ∈ U

abbrev Qbar := AlgebraicClosure ℚ

/-- Reductivity is tested over the algebraic closure of the generic field. -/
def GeometricallyReductive {n : ℕ} (G : IntegralModel n) : Prop :=
  ZariskiConnected (G.points Qbar : Set (MatrixGL n Qbar)) ∧
    ∀ U : Subgroup (MatrixGL n Qbar), U ≤ G.points Qbar →
      ZariskiClosed (U : Set (MatrixGL n Qbar)) → ZariskiConnected (U : Set (MatrixGL n Qbar)) →
      Normalizes (G.points Qbar : Set (MatrixGL n Qbar)) (U : Set (MatrixGL n Qbar)) →
      (∀ u ∈ U, IsNilpotent ((u : MatrixGL n Qbar).val - 1)) → U = ⊥

def GeometricTorus {n : ℕ} (H : Subgroup (MatrixGL n Qbar)) : Prop :=
  ZariskiClosed (H : Set (MatrixGL n Qbar)) ∧ ZariskiConnected (H : Set (MatrixGL n Qbar)) ∧
    ∃ c : MatrixGL n Qbar, ∀ g ∈ H, ∀ i j, i ≠ j → (c * g * c⁻¹).val i j = 0

def torusPoints {n : ℕ} (G : IntegralModel n) (T : Set (Coordinates n ℚ))
    (K : Type) [Field K] [Algebra ℚ K] : Set (MatrixGL n K) :=
  (G.points K : Set (MatrixGL n K)) ∩ matrixZeroSet (algebraMap ℚ K) T

def IsMaximalRationalTorus {n : ℕ} (G : IntegralModel n)
    (T : Set (Coordinates n ℚ)) : Prop :=
  ∃ H : Subgroup (MatrixGL n Qbar), (H : Set (MatrixGL n Qbar)) = torusPoints G T Qbar ∧
    GeometricTorus H ∧
    ∀ L : Subgroup (MatrixGL n Qbar), L ≤ G.points Qbar → GeometricTorus L → H ≤ L → L = H

def CompactModuloCenter {n : ℕ} (G : IntegralModel n) : Prop :=
  CompactSpace (↥(G.points ℝ) ⧸ Subgroup.center ↥(G.points ℝ))

noncomputable def localizationToPadic (p : ℕ) [Fact p.Prime] :
    Localization.Away (p : ℤ) →+* ℚ_[p] :=
  IsLocalization.Away.lift (g := Int.castRingHom ℚ_[p]) (p : ℤ) (by
    apply isUnit_iff_ne_zero.mpr
    change ((p : ℤ) : ℚ_[p]) ≠ 0
    exact_mod_cast (Fact.out : p.Prime).ne_zero)

def integralPointsImage {n : ℕ} (G : IntegralModel n) (p : ℕ) [Fact p.Prime] :
    Set (MatrixGL n ℚ_[p]) :=
  Matrix.GeneralLinearGroup.map (localizationToPadic p) ''
    (G.points (Localization.Away (p : ℤ)) : Set (MatrixGL n (Localization.Away (p : ℤ))))

/--
Zhang, https://mathoverflow.net/questions/392306

Given a reductive algebraic group over ℚ with an integral model whose real points
are compact modulo their center, and a maximal ℚ-torus of the generic fiber,
there exists a prime p and a nontrivial continuous homomorphism from the additive
group of ℚ_[p] to the local points. The local points of the torus normalize its
image, and the product of the p-inverted integral points with that image is
dense in the local group.

In the opening sentence, the model over ℤ is read as a flat affine group scheme
of finite type. Such models admit closed matrix representations over ℤ.
Reductive means geometrically connected with trivial connected unipotent radical.
The maximal torus in the next sentence is defined over ℚ and maximal over its
algebraic closure. The phrase homomorphism of p-adic groups gives continuity,
with the matrix subspace topology on points. The source writes the domain ℚ_p,
which is taken with addition, and explicitly specifies nontriviality.

Not stated here: The finite-adelic reformulation and the discussion with
normalization dropped, since the first paragraph asks for the local density claim.

Controls: The determinant test uses the unit group of the definite rational
Hamilton quaternion algebra, a case explicitly contemplated in the question.
For p = 2, 3, 5, 7, 11, the scalar 1 + p gives determinant residues
17, 4, 21, 29, 45 modulo 32, 9, 25, 49, 121 respectively. Each is a unit
distinct from both 1 and -1 in the corresponding residue ring. The comparison
is with the p-adic units among the possible integral determinants
±p^k.
-/
theorem main :
    ∀ (n : ℕ) (G : IntegralModel n) (T : Set (Coordinates n ℚ)),
    GeometricallyReductive G → CompactModuloCenter G → IsMaximalRationalTorus G T →
    ∃ (p : ℕ) (_ : Fact p.Prime)
      (φ : Multiplicative ℚ_[p] →* ↥(G.points ℚ_[p])),
      Continuous φ ∧ (∃ x, φ x ≠ 1) ∧
      let image : Set (MatrixGL n ℚ_[p]) := Set.range (fun x => (φ x).val)
      Normalizes (torusPoints G T ℚ_[p]) image ∧
        (G.points ℚ_[p] : Set (MatrixGL n ℚ_[p])) ⊆ closure (integralPointsImage G p * image) := by
  sorry

end OMA.S_mo_392306

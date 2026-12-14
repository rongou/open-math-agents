import Mathlib

/-!
# Endomorphism sheaves under hyperelliptic descent

Source: https://mathoverflow.net/questions/299682.

The cover has equations (y^2=x^5-x) and (z^2=t-t^5).
The two modifications have flag line spanned by the first basis vector,
at the ramification points over zero and infinity respectively.
The affine-chart presentation uses lattices in the common overlap modules.
-/

namespace OMA.S_mo_299682

open Polynomial
open scoped LaurentPolynomial

noncomputable section

abbrev P := ℂ[X]
abbrev L := LaurentPolynomial ℂ

def f : P := X ^ 5 - X
def g : P := X - X ^ 5
def h : L := LaurentPolynomial.T 5 - LaurentPolynomial.T 1

abbrev A := QuadraticAlgebra P f 0
abbrev B := QuadraticAlgebra P g 0
abbrev Cₒ := QuadraticAlgebra L h 0

def reverseChart : P →ₐ[ℂ] L :=
  (LaurentPolynomial.invert (R := ℂ)).toAlgHom.comp Polynomial.toLaurentAlg

/-- Restriction to the overlap with the odd coordinate rescaled by a unit. -/
def chartMap (d : P) (r : P →ₐ[ℂ] L) (u : L) (hu : r d = h * u ^ 2) :
    QuadraticAlgebra P d 0 →ₐ[ℂ] Cₒ where
  toFun q := ⟨r q.re, u * r q.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' p q := by ext <;> simp [mul_add]
  map_mul' p q := by
    apply QuadraticAlgebra.ext <;> simp [hu] <;> ring
  commutes' c := by
    apply QuadraticAlgebra.ext
    · change r (algebraMap ℂ P c) = algebraMap ℂ L c
      exact r.commutes c
    · change u * r 0 = 0
      simp

def leftChart : A →ₐ[ℂ] Cₒ :=
  chartMap f Polynomial.toLaurentAlg 1 (by simp [f, h])

def rightChart : B →ₐ[ℂ] Cₒ :=
  chartMap g reverseChart (LaurentPolynomial.T (-3)) (by
    have hx : reverseChart X = LaurentPolynomial.T (-1) := by simp [reverseChart]
    rw [g, map_sub, map_pow, hx, h, LaurentPolynomial.T_pow,
      LaurentPolynomial.T_pow, sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    norm_num)

def transition (n : ℤ) : Cₒ := QuadraticAlgebra.C (LaurentPolynomial.T n)

/-- Each restriction identifies the intersection with the principal open
of the corresponding affine chart where the base coordinate is invertible. -/
def principalOverlap {Q : Type} [CommRing Q] [Algebra ℂ Q]
    (r : Q →ₐ[ℂ] Cₒ) (coord : Q) : Prop :=
  letI : Algebra Q Cₒ := r.toRingHom.toAlgebra
  IsLocalization.Away coord Cₒ

abbrev Index := Fin 2
abbrev EndMatrix (R : Type) := Index → Index → R

/-- A module on the overlap and its two affine section lattices. A compatible
isomorphism restricts to both charts. -/
structure Charted (R V : Type) [CommRing R] [Algebra ℂ R]
    [AddCommGroup V] [Module R V] [Module ℂ V] where
  left : Submodule ℂ V
  right : Submodule ℂ V

structure ChartIso {R V : Type} [CommRing R] [Algebra ℂ R]
    [AddCommGroup V] [Module R V] [Module ℂ V] (S T : Charted R V) where
  overlap : V ≃ₗ[R] V
  left_iff : ∀ v, overlap v ∈ T.left ↔ v ∈ S.left
  right_iff : ∀ v, overlap v ∈ T.right ↔ v ∈ S.right

def chartLineMap (r : P →ₐ[ℂ] L) (n : ℤ) : (P × P) →ₗ[ℂ] Cₒ where
  toFun p := ⟨r p.1, LaurentPolynomial.T n * r p.2⟩
  map_add' a b := by apply QuadraticAlgebra.ext <;> simp [mul_add]
  map_smul' c a := by
    apply QuadraticAlgebra.ext
    · change r (c • a.1) = c • r a.1
      rw [map_smul]
    · change LaurentPolynomial.T n * r (c • a.2) =
        c • (LaurentPolynomial.T n * r a.2)
      rw [map_smul, mul_smul_comm]

abbrev leftLine (n : ℤ) := (chartLineMap Polynomial.toLaurentAlg n).range
abbrev rightLine (n : ℤ) := (chartLineMap reverseChart n).range

/-- The odd chart coordinates are respectively y/x and z for the
left modification, and y and z/t for the right modification. -/
def lineO : Charted Cₒ Cₒ := ⟨leftLine 0, rightLine (-3)⟩
def lineF : Charted Cₒ Cₒ := ⟨leftLine (-1), rightLine (-3)⟩
def lineG : Charted Cₒ Cₒ := ⟨leftLine 0, rightLine (-2)⟩

def vectorLattice (S T : Submodule ℂ Cₒ) : Submodule ℂ (Index → Cₒ) :=
  (S.comap (LinearMap.proj 0)) ⊓ (T.comap (LinearMap.proj 1))

def pullback : Charted Cₒ (Index → Cₒ) :=
  ⟨vectorLattice lineO.left lineO.left, vectorLattice lineO.right lineO.right⟩

def upper (S : Charted Cₒ Cₒ) : Charted Cₒ (Index → Cₒ) :=
  ⟨vectorLattice S.left lineO.left, vectorLattice S.right lineO.right⟩

def matAction (M : EndMatrix Cₒ) (v : Index → Cₒ) (i : Index) :=
  M i 0 * v 0 + M i 1 * v 1

def endLattice (V : Submodule ℂ (Index → Cₒ)) : Submodule ℂ (EndMatrix Cₒ) where
  carrier := {M | ∀ v ∈ V, matAction M v ∈ V}
  zero_mem' := by
    intro v hv
    change matAction 0 v ∈ V
    have eq : matAction 0 v = 0 := by funext i; simp [matAction]
    rw [eq]
    exact V.zero_mem
  add_mem' ha hb := by
    rename_i a b
    intro v hv
    have eq : matAction (a + b) v = matAction a v + matAction b v := by
      funext i
      simp [matAction, add_mul]
      ring
    rw [eq]
    exact V.add_mem (ha v hv) (hb v hv)
  smul_mem' c M hm := by
    intro v hv
    have eq : matAction (c • M) v = c • matAction M v := by
      funext i
      simp [matAction, smul_add]
    rw [eq]
    exact V.smul_mem c (hm v hv)

/-- Endomorphisms on an affine chart are the overlap matrices that
preserve its section lattice. -/
def endUpper (V : Charted Cₒ (Index → Cₒ)) : Charted Cₒ (EndMatrix Cₒ) :=
  ⟨endLattice V.left, endLattice V.right⟩

/-- Global sections of the internal Hom from a line to a charted module. -/
def testSections (S : Charted Cₒ Cₒ) (T : Charted Cₒ (EndMatrix Cₒ)) :
    Submodule ℂ (EndMatrix Cₒ) where
  carrier := {M | (∀ q ∈ S.left, q • M ∈ T.left) ∧
    (∀ q ∈ S.right, q • M ∈ T.right)}
  zero_mem' := by simp
  add_mem' ha hb := by
    exact ⟨fun q hq => by simpa [smul_add] using T.left.add_mem (ha.1 q hq) (hb.1 q hq),
      fun q hq => by simpa [smul_add] using T.right.add_mem (ha.2 q hq) (hb.2 q hq)⟩
  smul_mem' c M hm := by
    exact ⟨fun q hq => by simpa [smul_comm q c M] using T.left.smul_mem c (hm.1 q hq),
      fun q hq => by simpa [smul_comm q c M] using T.right.smul_mem c (hm.2 q hq)⟩

def leftBase (n : ℤ) : Submodule ℂ L :=
  (LinearMap.mulLeft ℂ (LaurentPolynomial.T n)).comp Polynomial.toLaurentAlg.toLinearMap |>.range

def rightBase (n : ℤ) : Submodule ℂ L :=
  (LinearMap.mulLeft ℂ (LaurentPolynomial.T n)).comp reverseChart.toLinearMap |>.range

/-- The downstairs bundle is trivial. A simple flag at the origin
in one chart imposes divisibility by its parameter in entry (1,0). -/
def downLattice (base flagged : Submodule ℂ L) : Submodule ℂ (EndMatrix L) :=
  ⨅ i, ⨅ j, (if i = 1 ∧ j = 0 then flagged else base).comap
    ((LinearMap.proj j).comp (LinearMap.proj i))

def downOrdinary : Charted L (EndMatrix L) :=
  ⟨downLattice (leftBase 0) (leftBase 0), downLattice (rightBase 0) (rightBase 0)⟩

def downParF : Charted L (EndMatrix L) :=
  ⟨downLattice (leftBase 0) (leftBase 1), downLattice (rightBase 0) (rightBase 0)⟩

def downParG : Charted L (EndMatrix L) :=
  ⟨downLattice (leftBase 0) (leftBase 0), downLattice (rightBase 0) (rightBase (-1))⟩

def deck (p : Cₒ) : Cₒ := ⟨p.re, -p.im⟩
def odd : Cₒ := ⟨0, 1⟩

/-- A rank-one affine lattice at the modified point has two local bases:
1 after inverting the parameter, and the modified odd generator after
inverting the complementary factor. -/
def lineChart (base modified : Submodule ℂ Cₒ) (x y m u : Cₒ) : Prop :=
  (∀ a ∈ base, ∀ b ∈ modified, a * b ∈ modified) ∧
  (∀ b, b ∈ modified ↔ ∃ a c, a ∈ base ∧ c ∈ base ∧ b = a + c * u) ∧
  x * u = y ∧ y * u = m ∧
  (∃ a b, a ∈ base ∧ b ∈ base ∧ a * x + b * m = 1)

/-- The quotient at the modified point is supported on (x,y). The
quotient map identifies it with the negative eigenspace of the fiber,
expressed here by the negative eigenvectors in fiber coordinates. -/
structure BranchQuotient (base modified : Submodule ℂ Cₒ) (x y : Cₒ) where
  residue : modified →ₗ[ℂ] ℂ
  onto : Function.Surjective residue
  exact : ∀ p : modified, residue p = 0 ↔ (p : Cₒ) ∈ base
  supported : ∀ q : modified, ∀ a : Cₒ, a = x ∨ a = y →
    ∀ hq : a * (q : Cₒ) ∈ modified, residue ⟨_, hq⟩ = 0
  fiber : modified →ₗ[ℂ] ℂ
  fiber_exact : ∀ p : modified, fiber p = 0 ↔
    ∃ a b, a ∈ modified ∧ b ∈ modified ∧ (p : Cₒ) = x * a + y * b
  fiber_neg : fiber = residue
  deck_neg : ∀ p : modified, ∀ hp : deck p ∈ modified,
    fiber ⟨deck p, hp⟩ = -fiber p

def chartStable (S : Charted Cₒ Cₒ) : Prop :=
  (∀ p ∈ S.left, deck p ∈ S.left) ∧ (∀ p ∈ S.right, deck p ∈ S.right)

/-- Both sequences are inclusions into the same overlap bundle and their
quotients have zero restriction to that overlap. At the exceptional chart
the quotient is the negative fiber of the modified summand. -/
structure Modification (S : Charted Cₒ Cₒ) (atLeft : Bool) where
  stable : chartStable S
  left_inclusion : lineO.left ≤ S.left
  right_inclusion : lineO.right ≤ S.right
  other_chart : if atLeft then S.right = lineO.right else S.left = lineO.left
  local_basis : if atLeft then
    lineChart lineO.left S.left (transition 1) odd
      (QuadraticAlgebra.C (LaurentPolynomial.T 4 - 1))
      (transition (-1) * odd)
    else
    lineChart lineO.right S.right (transition (-1)) (transition (-3) * odd)
      (QuadraticAlgebra.C (1 - LaurentPolynomial.T (-4)))
      (transition (-2) * odd)
  quotient : if atLeft then
    BranchQuotient lineO.left S.left (transition 1) odd
    else BranchQuotient lineO.right S.right (transition (-1)) (transition (-3) * odd)

/-- The affine module maps in a short exact sequence. The inclusion is
the restriction of the identity of the common overlap module. -/
structure ExactChart {V : Type} [AddCommGroup V] [Module ℂ V]
    (A B : Submodule ℂ V) (Q : Type) [AddCommGroup Q] [Module ℂ Q] where
  le : A ≤ B
  quotient : B →ₗ[ℂ] Q
  exact : Function.Exact (Submodule.inclusion le) quotient
  onto : Function.Surjective quotient

abbrev EmptyFiber := Fin 0 → ℂ

def deckVector (v : Index → Cₒ) (i : Index) : Cₒ := deck (v i)

/-- The two affine short exact sequences restrict to the same sequence
on the common localization. The overlap quotient is zero and its
restriction maps are therefore zero. -/
structure GluedExact (S : Charted Cₒ Cₒ) (Q R : Type)
    [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R] where
  left : ExactChart pullback.left (upper S).left Q
  right : ExactChart pullback.right (upper S).right R
  overlap : ExactChart (⊤ : Submodule ℂ (Index → Cₒ)) ⊤ EmptyFiber
  left_glues : ∀ v : pullback.left, ((Submodule.inclusion overlap.le ⟨v, Submodule.mem_top⟩ :
    (⊤ : Submodule ℂ (Index → Cₒ))) : Index → Cₒ) =
      (Submodule.inclusion left.le v : Index → Cₒ)
  right_glues : ∀ v : pullback.right, ((Submodule.inclusion overlap.le ⟨v, Submodule.mem_top⟩ :
    (⊤ : Submodule ℂ (Index → Cₒ))) : Index → Cₒ) =
      (Submodule.inclusion right.le v : Index → Cₒ)
  left_sign : ∀ v : (upper S).left, ∀ hv : deckVector v ∈ (upper S).left,
    left.quotient ⟨deckVector v,hv⟩ = -left.quotient v
  right_sign : ∀ v : (upper S).right, ∀ hv : deckVector v ∈ (upper S).right,
    right.quotient ⟨deckVector v,hv⟩ = -right.quotient v

/-- A single witness with the same underlying bundle and isomorphic
filtration-preserving downstairs endomorphism sheaves. -/
structure Counterexample where
  F : Charted Cₒ Cₒ
  G : Charted Cₒ Cₒ
  sequenceF : Modification F true
  sequenceG : Modification G false
  gluedF : GluedExact F ℂ EmptyFiber
  gluedG : GluedExact G EmptyFiber ℂ
  negativeF : ∀ v : (upper F).left,
    gluedF.left.quotient v = sequenceF.quotient.fiber ⟨v.val 0,v.property.1⟩
  negativeG : ∀ v : (upper G).right,
    gluedG.right.quotient v = sequenceG.quotient.fiber ⟨v.val 0,v.property.1⟩
  clearsLeft : ∀ v : Cₒ, ∃ n : ℕ, v * transition 1 ^ n ∈ lineO.left
  clearsRight : ∀ v : Cₒ, ∃ n : ℕ, v * transition (-1) ^ n ∈ lineO.right
  ordinary : ChartIso downOrdinary downOrdinary
  parabolic : ChartIso downParF downParG
  leftFlag : ∀ p : P, Polynomial.toLaurentAlg p ∈ leftBase 1 ↔ p.coeff 0 = 0
  rightFlag : ∀ p : P, reverseChart p ∈ rightBase (-1) ↔ p.coeff 0 = 0
  functorial : ChartIso (endUpper (upper F)) (endUpper (upper G)) →
    testSections F (endUpper (upper F)) ≃ₗ[ℂ] testSections F (endUpper (upper G))
  nontrivialSections : ∃ v : testSections F (endUpper (upper F)), v ≠ 0
  vanishingSections : ∀ v : testSections F (endUpper (upper G)), v = 0
  upstairs : ¬ Nonempty (ChartIso (endUpper (upper F)) (endUpper (upper G)))

theorem main :
    f.natDegree = 5 ∧ f.Separable ∧ g.Separable ∧
    principalOverlap leftChart (⟨X, 0⟩ : A) ∧
    principalOverlap rightChart (⟨X, 0⟩ : B) ∧
    Nonempty Counterexample := by
  sorry

end

end OMA.S_mo_299682

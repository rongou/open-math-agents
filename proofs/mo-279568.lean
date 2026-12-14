import OMAStatements.S_mo_279568
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Data.Int.Interval

-- Problem: Coxeter polynomials of Nakayama algebras
-- Upstream: formal-conjectures statements/mo-279568.lean:0 (declaration OMA.S_mo_279568.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

/-! The series below have equal Coxeter polynomials, but the ranks of their
symmetrized Cartan matrices over the field of seven elements are different.
We prove the congruence obstruction using the Euler pairing of shifted Hom spaces. -/

namespace OMA.MO279568

open OMA.S_mo_279568 Matrix

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Kupisch series A = (4,4,4,3,3,4,3,3,2,2,2,1). -/
def serA : Series 12 where
  length := ![4, 4, 4, 3, 3, 4, 3, 3, 2, 2, 2, 1]
  positive := by decide
  fits := by decide
  arrows := by decide
  endpoints := by
    rw [Fin.monotone_iff_le_succ]
    decide

/-- Kupisch series B = (2,3,5,4,5,5,4,3,2,2,2,1). -/
def serB : Series 12 where
  length := ![2, 3, 5, 4, 5, 5, 4, 3, 2, 2, 2, 1]
  positive := by decide
  fits := by decide
  arrows := by decide
  endpoints := by
    rw [Fin.monotone_iff_le_succ]
    decide

/-- Symmetrized Cartan matrix reduced mod 7. -/
def sym7 {n : ℕ} (s : Series n) : Matrix (Fin n) (Fin n) (ZMod 7) :=
  (cartan s + (cartan s)ᵀ).map (Int.castRingHom (ZMod 7))

def matU : Matrix (Fin 12) (Fin 10) (ZMod 7) :=
  !![2, 1, 1, 1, 0, 0, 0, 0, 0, 0; 1, 2, 1, 1, 1, 0, 0, 0, 0, 0; 1, 1, 2, 1, 1, 1, 0, 0, 0, 0;
    1, 1, 1, 2, 1, 1, 0, 0, 0, 0; 0, 1, 1, 1, 2, 1, 0, 0, 0, 0; 0, 0, 1, 1, 1, 2, 1, 1, 0, 0;
    0, 0, 0, 0, 1, 1, 1, 1, 0, 0; 0, 0, 0, 0, 0, 1, 2, 1, 1, 0; 0, 0, 0, 0, 0, 1, 1, 2, 1, 0;
    0, 0, 0, 0, 0, 0, 1, 1, 2, 1; 0, 0, 0, 0, 0, 0, 0, 0, 1, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def matV : Matrix (Fin 10) (Fin 12) (ZMod 7) :=
  !![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1; 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2;
    0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0, 5; 0, 0, 0, 1, 0, 0, 6, 0, 0, 0, 0, 5;
    0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 6; 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 4;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2]

def matQ : Matrix (Fin 11) (Fin 12) (ZMod 7) :=
  !![4, 0, 5, 5, 2, 2, 2, 5, 5, 0, 0, 0; 0, 0, 4, 4, 3, 3, 3, 4, 4, 0, 0, 0;
    5, 4, 1, 0, 3, 3, 3, 4, 4, 0, 0, 0; 5, 4, 0, 1, 3, 3, 3, 4, 4, 0, 0, 0;
    2, 3, 3, 3, 4, 6, 6, 5, 5, 4, 5, 0; 2, 3, 3, 3, 6, 2, 1, 0, 0, 5, 1, 0;
    2, 3, 3, 3, 6, 1, 2, 0, 0, 5, 1, 0; 5, 4, 4, 4, 5, 0, 0, 2, 1, 5, 1, 0;
    5, 4, 4, 4, 5, 0, 0, 1, 2, 5, 1, 0; 0, 0, 0, 0, 4, 5, 5, 5, 5, 6, 4, 0;
    0, 0, 0, 0, 5, 1, 1, 1, 1, 4, 2, 0]

def matR : Matrix (Fin 12) (Fin 11) (ZMod 7) :=
  fun i j => if i.val = j.val then 1 else 0

lemma symA_factor : sym7 serA = matU * matV := by
  decide +kernel

lemma symB_section : matQ * sym7 serB * matR = 1 := by
  decide +kernel

/-- Rank of the symmetrized Cartan matrix mod 7 separates A and B, so their
Cartan matrices are not integrally congruent. -/
lemma not_congruent (P : Matrix (Fin 12) (Fin 12) ℤ) :
    Pᵀ * cartan serA * P ≠ cartan serB := by
  intro hP
  set f := Int.castRingHom (ZMod 7)
  have hsum : cartan serB + (cartan serB)ᵀ = Pᵀ * (cartan serA + (cartan serA)ᵀ) * P := by
    rw [← hP]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_assoc]
  have hB : sym7 serB = (P.map f)ᵀ * sym7 serA * P.map f := by
    unfold sym7
    rw [hsum, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  have key : (1 : Matrix (Fin 11) (Fin 11) (ZMod 7)) =
      (matQ * (P.map f)ᵀ * matU) * (matV * P.map f * matR) := by
    rw [← symB_section, hB, symA_factor]
    simp only [Matrix.mul_assoc]
  have h1 : (1 : Matrix (Fin 11) (Fin 11) (ZMod 7)).rank = 11 := by
    rw [Matrix.rank_one, Fintype.card_fin]
  have h2 : (1 : Matrix (Fin 11) (Fin 11) (ZMod 7)).rank ≤ 10 := by
    rw [key]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  omega

/-- The two series have the same Coxeter polynomial (verified numerically:
X^12+X^11-X^10-3X^9-2X^8+2X^7+4X^6+2X^5-2X^4-3X^3-X^2+X+1). -/
def phiA : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1;
    0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -1;
    0, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 1;
    0, 0, -1, -1, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1]

def phiB : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1;
    -1, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, -1;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1;
    0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, -1, -1, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1]

def matT : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-4, -4, 2, 6, 6, -2, -8, -1, 2, 1, -2, 2;
    6, 6, -4, -10, -10, 4, 14, 2, -4, -2, 3, -4;
    -3, -3, 2, 4, 4, -3, -8, 2, 3, 4, 1, 5;
    -4, -4, 3, 8, 8, -3, -10, -4, 3, -1, -5, 0;
    2, -2, 0, -1, 1, -2, -6, 2, 5, 4, 0, 7;
    2, 4, -1, -1, -3, 2, 7, -3, -4, -4, -1, -7;
    1, 3, -2, -7, -7, 4, 11, 4, -6, 1, 7, -1;
    0, 0, 1, 3, 1, 0, 1, -3, -1, -4, -3, -4;
    -3, -1, 0, 1, -1, 1, 0, 4, -2, 3, 4, 1;
    2, -2, 0, 1, 5, -3, -9, -2, 7, 1, -4, 6;
    -2, 2, 1, 1, -1, 1, 4, 1, -3, -1, 1, -3;
    1, -1, -1, -1, 1, 0, 0, -1, 1, 0, -1, 0]

def matS : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-336, -2352, -1400, -3024, -1352, -984, -1736, -1368, -1112, -1032, -312, -360;
    0, 0, 0, 0, 96, -288, 0, 288, -96, -384, -288, 288;
    1680, -336, 56, -2352, -1048, 120, -952, -456, -520, -120, -552, -120;
    336, 2352, 952, 3024, 520, 120, 1288, 216, 376, 552, 120, -120;
    -336, -2352, -1400, -3024, -776, -696, -1736, -984, -1016, -1320, -696, -648;
    2352, 1680, 1736, -336, -424, 264, 56, 72, -1144, -264, -408, -264;
    336, 2352, 952, 3024, 616, 504, 1288, 504, 952, 840, -168, -504;
    -1344, -4032, -1904, -4032, -1136, -624, -1904, -1392, -1328, -1392, -624, -48;
    4032, 4032, 1904, 2688, 1328, 1392, 1904, 624, -208, 624, 48, -720;
    0, 1344, 784, 1344, -368, -240, 784, 912, 592, 912, -240, -432;
    2688, 1344, 0, 0, 768, 384, 0, -384, -768, -384, 384, -384;
    -1344, 1344, 784, 2688, 400, 144, 784, 528, 1168, 528, 144, 528]

lemma phiA_spec : cartan serA * phiA = -(cartan serA)ᵀ := by
  decide +kernel

lemma phiB_spec : cartan serB * phiB = -(cartan serB)ᵀ := by
  decide +kernel

lemma matT_intertwine : matT * phiA = phiB * matT := by
  decide +kernel

lemma matT_matS : matT * matS = (-1344 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by
  decide +kernel

lemma det_cartan {n : ℕ} (s : Series n) : (cartan s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp [cartan, s.positive i]
  · intro i j hij
    simp only [cartan]
    rw [if_neg]
    intro h
    exact absurd h.1 (not_le.mpr hij)

lemma charmatrix_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    M.charmatrix = Matrix.scalar (Fin n) (Polynomial.X : Polynomial ℤ) - M.map Polynomial.C :=
  rfl

lemma map_det_C {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map Polynomial.C).det = Polynomial.C M.det :=
  (RingHom.map_det Polynomial.C M).symm

lemma coxeter_eq_charpoly {n : ℕ} (s : Series n) (Φ : Matrix (Fin n) (Fin n) ℤ)
    (h : cartan s * Φ = -(cartan s)ᵀ) : coxeter s = Φ.charpoly := by
  have hM : (Matrix.of fun i j => (Polynomial.X : Polynomial ℤ) * Polynomial.C (cartan s i j) +
      Polynomial.C (cartan s j i)) = (cartan s).map Polynomial.C * Φ.charmatrix := by
    rw [charmatrix_eq, Matrix.mul_sub, ← Matrix.map_mul, h]
    ext i j
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
  unfold coxeter
  rw [hM, Matrix.det_mul, Matrix.charpoly, map_det_C, det_cartan, map_one, one_mul]

lemma det_matT_ne_zero : matT.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det matT_matS
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one] at this
  norm_num at this

lemma charpoly_eq_of_intertwine {n : ℕ} (A B T : Matrix (Fin n) (Fin n) ℤ)
    (hT : T.det ≠ 0) (h : T * A = B * T) : A.charpoly = B.charpoly := by
  have key : T.map Polynomial.C * A.charmatrix = B.charmatrix * T.map Polynomial.C := by
    rw [charmatrix_eq, charmatrix_eq, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, h]
    congr 1
    ext i j
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  have hdet := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hTC : (T.map Polynomial.C).det ≠ 0 := by
    rw [map_det_C]
    exact Polynomial.C_ne_zero.mpr hT
  exact mul_left_cancel₀ hTC (hdet.trans (mul_comm _ _))

lemma charpoly_phi : phiA.charpoly = phiB.charpoly :=
  charpoly_eq_of_intertwine phiA phiB matT det_matT_ne_zero matT_intertwine

lemma coxeter_AB : coxeter serA = coxeter serB := by
  rw [coxeter_eq_charpoly serA phiA phiA_spec, coxeter_eq_charpoly serB phiB phiB_spec,
    charpoly_phi]

/-! The Grothendieck group of a
pretriangulated category and its functoriality under triangulated functors. -/

section K0

open CategoryTheory Limits Pretriangulated ZeroObject

universe u v u' v'

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Triangle relations [X] - [Y] + [Z] for distinguished triangles X → Y → Z → X[1]. -/
def k0Rel : AddSubgroup (FreeAbelianGroup C) :=
  AddSubgroup.closure {x | ∃ T ∈ distTriang C,
    x = FreeAbelianGroup.of T.obj₁ - FreeAbelianGroup.of T.obj₂ + FreeAbelianGroup.of T.obj₃}

/-- The Grothendieck group of a pretriangulated category. -/
abbrev K0 := FreeAbelianGroup C ⧸ k0Rel C

variable {C}

/-- The class of an object in K0. -/
abbrev k0Cls (X : C) : K0 C := QuotientAddGroup.mk (FreeAbelianGroup.of X)

lemma k0Cls_rel {T : Triangle C} (hT : T ∈ distTriang C) :
    k0Cls T.obj₁ - k0Cls T.obj₂ + k0Cls T.obj₃ = 0 := by
  have : FreeAbelianGroup.of T.obj₁ - FreeAbelianGroup.of T.obj₂ + FreeAbelianGroup.of T.obj₃ ∈
      k0Rel C := AddSubgroup.subset_closure ⟨T, hT, rfl⟩
  exact (QuotientAddGroup.eq_zero_iff _).mpr this

lemma k0Cls_zero : k0Cls (0 : C) = 0 := by
  have h := k0Cls_rel (contractible_distinguished (0 : C))
  simpa using h

lemma k0Cls_iso {X Y : C} (e : X ≅ Y) : k0Cls X = k0Cls Y := by
  have hT : Triangle.mk e.hom (0 : Y ⟶ 0) 0 ∈ distTriang C := by
    refine isomorphic_distinguished _ (contractible_distinguished X) _ ?_
    exact Triangle.isoMk _ _ (Iso.refl X) e.symm (Iso.refl 0)
      (e.hom_inv_id.trans (Category.comp_id _).symm)
      (Limits.zero_comp.trans Limits.comp_zero.symm)
      (Limits.zero_comp.trans Limits.comp_zero.symm)
  have h := k0Cls_rel hT
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃, k0Cls_zero, add_zero] at h
  exact sub_eq_zero.mp h

/-- Shifting by one negates the class: rotate the contractible triangle of X. -/
lemma k0Cls_shift_one (X : C) : k0Cls ((shiftFunctor C (1 : ℤ)).obj X) = -k0Cls X := by
  have h := k0Cls_rel (rot_of_distTriang _ (contractible_distinguished X))
  simp only [Triangle.rotate_obj₁, Triangle.rotate_obj₂, Triangle.rotate_obj₃,
    contractibleTriangle_obj₁, contractibleTriangle_obj₂, contractibleTriangle_obj₃,
    k0Cls_zero, sub_zero] at h
  exact eq_neg_of_add_eq_zero_right h

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

lemma k0Rel_le_comap (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] :
    k0Rel C ≤ (k0Rel D).comap (FreeAbelianGroup.map F.obj) := by
  rw [k0Rel, AddSubgroup.closure_le]
  rintro x ⟨T, hT, rfl⟩
  apply AddSubgroup.subset_closure
  refine ⟨F.mapTriangle.obj T, F.map_distinguished T hT, ?_⟩
  simp [FreeAbelianGroup.map_of_apply]

/-- A triangulated functor induces a homomorphism of Grothendieck groups. -/
def k0Map (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] : K0 C →+ K0 D :=
  QuotientAddGroup.map _ _ (FreeAbelianGroup.map F.obj) (k0Rel_le_comap F)

lemma k0Map_cls (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (X : C) :
    k0Map F (k0Cls X) = k0Cls (F.obj X) := by
  simp [k0Map, k0Cls, FreeAbelianGroup.map_of_apply]

/-- An essentially surjective triangulated functor is surjective on K0. -/
lemma k0Map_surjective (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.EssSurj] :
    Function.Surjective (k0Map F) := by
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  suffices h : (QuotientAddGroup.mk y : K0 D) ∈ (k0Map F).range by simpa using h
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact AddSubgroup.zero_mem _
  | of Y =>
    refine ⟨k0Cls (F.objPreimage Y), ?_⟩
    rw [k0Map_cls]
    exact k0Cls_iso (F.objObjPreimageIso Y)
  | neg Y hY =>
    have := AddSubgroup.neg_mem _ hY
    simpa using this
  | add a b ha hb =>
    have := AddSubgroup.add_mem _ ha hb
    simpa using this

/-- If G ∘ F is pointwise isomorphic to the identity, then k0Map G ∘ k0Map F = id. -/
lemma k0Map_leftInverse (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (G : D ⥤ C) [G.CommShift ℤ] [G.IsTriangulated] (η : ∀ X : C, G.obj (F.obj X) ≅ X) :
    Function.LeftInverse (k0Map G) (k0Map F) := by
  intro x
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => simp
  | of X =>
    change k0Map G (k0Map F (k0Cls X)) = k0Cls X
    rw [k0Map_cls, k0Map_cls]
    exact k0Cls_iso (η X)
  | neg a ha =>
    rw [QuotientAddGroup.mk_neg, map_neg, map_neg, ha]
  | add a b ha hb =>
    rw [QuotientAddGroup.mk_add, map_add, map_add, ha, hb]

end K0

open CategoryTheory Limits Pretriangulated ZeroObject OMA.S_mo_279568
open scoped ModuleCat.Algebra
noncomputable section
open Matrix
/-! The quotient retains exactly the allowed entries. Multiplication by the
two diagonal idempotents on the left and right isolates one such entry. -/
section Corners
variable (K : Type) [Field K] {n : ℕ} (s : Series n)

lemma agree_rel {a b : Upper K n} (h : RingQuot.Rel (agree s) a b) : agree s a b := by
  induction h with
  | of h => exact h
  | add_left h ih =>
    intro i j hij
    exact congrArg (· + _) (ih i j hij)
  | mul_left h ih =>
    rename_i a b c
    intro i j hij
    change (a.val * c.val) i j = (b.val * c.val) i j
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k ≤ j
    · rw [ih i k (lt_of_le_of_lt hk hij)]
    · rw [show c.val k j = 0 from c.property (lt_of_not_ge hk), mul_zero, mul_zero]
  | mul_right h ih =>
    rename_i a b c
    intro i j hij
    change (a.val * b.val) i j = (a.val * c.val) i j
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : i ≤ k
    · rw [ih k j (lt_of_lt_of_le hij (s.endpoints hk))]
    · rw [show a.val i k = 0 from a.property (lt_of_not_ge hk), zero_mul, zero_mul]

abbrev projQ := RingQuot.mkAlgHom K (agree (K := K) s)

lemma qeq (a b : Upper K n) : projQ K s a = projQ K s b ↔ agree s a b := by
  change (projQ K s : Upper K n →+* LineAlg K s) a = (projQ K s : Upper K n →+* LineAlg K s) b ↔ _
  rw [projQ, RingQuot.mkAlgHom_coe]
  refine ⟨fun h i j hij => ?_, RingQuot.mkRingHom_rel⟩
  let f : LineAlg K s → K := fun x =>
    Quot.lift (fun m : Upper K n => m.val i j) (fun _ _ r => agree_rel K s r i j hij) x.toQuot
  rw [RingQuot.mkRingHom_def] at h
  exact congrArg f h

def unitM (i j : Fin n) (h : i ≤ j) : Upper K n :=
  ⟨Matrix.single i j 1, by
    intro a b hab
    simp only [Matrix.single_apply]
    split
    · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
      exact False.elim ((not_lt_of_ge h) hab)
    · rfl⟩

def idem (i : Fin n) : LineAlg K s := projQ K s (unitM K i i le_rfl)

lemma sandwich (a : Upper K n) (i j : Fin n) (h : i ≤ j) :
    unitM K i i le_rfl * a * unitM K j j le_rfl = a.val i j • unitM K i j h := by
  apply Subtype.ext
  change Matrix.single i i 1 * a.val * Matrix.single j j 1 = a.val i j • Matrix.single i j 1
  ext x y
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and] <;> split_ifs <;> rfl

lemma idem_sq (i : Fin n) : idem K s i * idem K s i = idem K s i := by
  unfold idem
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  change Matrix.single i i (1 : K) * Matrix.single i i 1 = Matrix.single i i 1
  ext x y
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and] <;> split_ifs <;> rfl

lemma idem_sum : ∑ i, idem K s i = 1 := by
  unfold idem
  rw [← map_sum, ← map_one (projQ K s)]
  congr 1
  apply Subtype.ext
  change (Matrix.blockTriangularSubalgebra K K (id : Fin n → Fin n)).val _ = _
  rw [map_sum]
  ext x y
  simp [unitM, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
end Corners
section Columns
variable {R : Type} [Ring R] {n : ℕ} (e : Fin n → R)

abbrev col (i : Fin n) := (LinearMap.mulRight R (e i)).range
abbrev pr (i : Fin n) := FGModuleCat.of R (col e i)
def gen (he : ∀ i, e i * e i = e i) (i : Fin n) : col e i := ⟨e i, e i, he i⟩

variable (he : ∀ i, e i * e i = e i)
include he
lemma gen_mul (i : Fin n) : e i • gen e he i = gen e he i :=
  Subtype.ext (he i)

lemma pr_ext {i : Fin n} {X : FGModuleCat.{0} R} {f g : pr e i ⟶ X}
    (h : f.hom.hom (gen e he i) = g.hom.hom (gen e he i)) : f = g := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a,ha⟩ := (show (x : col e i).val ∈ col e i from x.property)
  have hx : x = a • gen e he i := Subtype.ext ha.symm
  rw [hx, map_smul, map_smul, h]

def fromPr (i : Fin n) (X : FGModuleCat.{0} R) (x : X) : pr e i ⟶ X :=
  FGModuleCat.ofHom ((LinearMap.toSpanSingleton R X x).comp (col e i).subtype)

lemma pr_projective (i : Fin n) : Projective (pr e i) := by
  constructor
  intro X Y f p hp
  · have hepi := (forget₂ (FGModuleCat.{0} R) (ModuleCat.{0} R)).map_epi p
    have hs : Function.Surjective p.hom.hom := (ModuleCat.epi_iff_surjective _).mp hepi
    obtain ⟨x,hx⟩ := hs (f.hom.hom (gen e he i))
    refine ⟨fromPr e i X x, pr_ext e he ?_⟩
    change p.hom.hom (e i • x) = _
    rw [map_smul, hx, ← map_smul, gen_mul]

omit he in
lemma pr_detect (he : ∀ i, e i * e i = e i) (hsum : ∑ i, e i = 1) (X : FGModuleCat.{0} R)
    (h : ∀ i, Subsingleton (pr e i ⟶ X)) : IsZero X := by
  apply (IsZero.iff_id_eq_zero X).mpr
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change x = 0
  have hx (i : Fin n) : e i • x = 0 := by
    have := h i
    exact congrArg (fun f : pr e i ⟶ X => f.hom.hom (gen e he i))
      (Subsingleton.elim (fromPr e i X x) 0)
  calc
    x = (∑ i, e i) • x := by rw [hsum, one_smul]
    _ = 0 := by rw [Finset.sum_smul]; exact Finset.sum_eq_zero fun i _ => hx i

variable (K : Type) [Field K] [Algebra K R] [Module.Finite K R]

lemma pr_finite (i : Fin n) (X : FGModuleCat.{0} R) :
    Module.Finite K (pr e i ⟶ X) := by
  let f : (pr e i ⟶ X) →ₗ[K] X := {
    toFun := fun g => g.hom.hom (gen e he i)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have : Module.Finite K X := Module.Finite.trans R X
  exact Module.Finite.of_injective f fun _ _ h => pr_ext e he h

def cornerMap (i j : Fin n) (a : R) : pr e i ⟶ pr e j :=
  fromPr e i (pr e j) (a • gen e he j)

lemma eval_corner (i j : Fin n) (a : R) :
    (cornerMap e he i j a).hom.hom (gen e he i) = (⟨e i * a * e j, e i * a, rfl⟩ : col e j) :=
  Subtype.ext (mul_assoc _ _ _).symm

lemma pr_surj (i j : Fin n) (f : pr e i ⟶ pr e j) : ∃ a, f = cornerMap e he i j a := by
  obtain ⟨a,ha⟩ := (show (f.hom.hom (gen e he i) : col e j).val ∈ col e j from
    (f.hom.hom (gen e he i) : col e j).property)
  have hf : f.hom.hom (gen e he i) = a • gen e he j := Subtype.ext ha.symm
  refine ⟨a, pr_ext e he ?_⟩
  change _ = e i • (a • gen e he j)
  rw [← hf, ← map_smul, gen_mul]

lemma dim_one (i j : Fin n) (a : R) (ha : e i * a * e j ≠ 0)
    (h : ∀ b, ∃ c : K, e i * b * e j = c • (e i * a * e j)) :
    Module.finrank K (pr e i ⟶ pr e j) = 1 := by
  have hn : cornerMap e he i j a ≠ 0 := by
    intro hz
    have eq := eval_corner e he i j a
    rw [hz] at eq
    exact ha (congrArg (fun z : col e j => z.val) eq.symm)
  rw [finrank_eq_one_iff_of_nonzero _ hn, eq_top_iff]
  intro f _
  obtain ⟨b,rfl⟩ := pr_surj e he i j f
  obtain ⟨c,hc⟩ := h b
  refine Submodule.mem_span_singleton.mpr ⟨c, pr_ext e he ?_⟩
  change (algebraMap K R c) • (cornerMap e he i j a).hom.hom (gen e he i) = _
  rw [eval_corner, eval_corner]
  apply Subtype.ext
  change algebraMap K R c * (e i * a * e j) = e i * b * e j
  rw [Algebra.smul_def] at hc
  exact hc.symm

lemma dim_zero (i j : Fin n) (h : ∀ a, e i * a * e j = 0) :
    Module.finrank K (pr e i ⟶ pr e j) = 0 := by
  have := pr_finite e he K i (pr e j)
  apply Module.finrank_zero_iff.mpr
  have hz (f : pr e i ⟶ pr e j) : f = 0 := by
    obtain ⟨a,rfl⟩ := pr_surj e he i j f
    apply pr_ext e he
    rw [eval_corner]
    exact Subtype.ext (h a)
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩
end Columns

section Cartan
variable (K : Type) [Field K] {n : ℕ} (s : Series n)

lemma corner_formula (i j : Fin n) (a : Upper K n) (h : i ≤ j) :
    idem K s i * projQ K s a * idem K s j = a.val i j • projQ K s (unitM K i j h) := by
  unfold idem
  rw [← map_mul, ← map_mul, sandwich K a i j h, map_smul]

lemma cartan_dim (i j : Fin n) :
    (Module.finrank K (pr (idem K s) i ⟶ pr (idem K s) j) : ℤ) = cartan s i j := by
  unfold cartan
  split
  · rename_i hij
    norm_cast
    apply dim_one (idem K s) (idem_sq K s) K i j (projQ K s (unitM K i j hij.1))
    · rw [corner_formula K s i j _ hij.1, show (unitM K i j hij.1).val i j = 1 by simp [unitM],
        one_smul, ← map_zero (projQ K s), ne_eq, qeq]
      intro h
      have := h i j hij.2
      simp [unitM] at this
    · intro b
      obtain ⟨a,rfl⟩ := RingQuot.mkAlgHom_surjective K (agree (K := K) s) b
      exact ⟨a.val i j, by
        rw [corner_formula K s i j _ hij.1, corner_formula K s i j _ hij.1,
          show (unitM K i j hij.1).val i j = 1 by simp [unitM], one_smul]⟩
  · rename_i hij
    rw [Int.natCast_eq_zero]
    apply dim_zero (idem K s) (idem_sq K s) K
    intro b
    obtain ⟨a,rfl⟩ := RingQuot.mkAlgHom_surjective K (agree (K := K) s) b
    change idem K s i * projQ K s a * idem K s j = 0
    unfold idem
    rw [← map_mul, ← map_mul, ← map_zero (projQ K s), qeq]
    intro x y hxy
    change (Matrix.single i i (1 : K) * a.val * Matrix.single j j (1 : K)) x y = 0
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    intro hj hi
    subst x y
    exact a.property (lt_of_not_ge fun h => hij ⟨h,hxy⟩)
end Cartan

section Euler
open Module Function
/-- Alternating sum of graded dimensions. We use finite support when splitting sums. -/
def alt (f : ℤ → ℕ) : ℤ := ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * f i

lemma alt_sum {a b c : ℤ → ℕ} (hc : HasFiniteSupport c) (h : ∀ i, a i + b i = c i) :
    alt a + alt b = alt c := by
  have ha : HasFiniteSupport a := Set.Finite.subset hc fun i hi => by
    change a i ≠ 0 at hi
    change c i ≠ 0
    rw [← h]; omega
  have hb : HasFiniteSupport b := Set.Finite.subset hc fun i hi => by
    change b i ≠ 0 at hi
    change c i ≠ 0
    rw [← h]; omega
  have hs (f : ℤ → ℕ) (hf : HasFiniteSupport f) :
      HasFiniteSupport (fun i : ℤ => (i.negOnePow : ℤ) * f i) := by
    apply Set.Finite.subset hf
    intro i hi
    simp only [mem_support] at *
    intro hz
    simp [hz] at hi
  unfold alt
  rw [← finsum_add_distrib (hs a ha) (hs b hb)]
  apply finsum_congr
  intro i
  rw [← mul_add, ← Nat.cast_add, h]

lemma alt_shift (f g : ℤ → ℕ) (k : ℤ) (h : ∀ i, f (i+k) = g i) :
    alt f = (k.negOnePow : ℤ) * alt g := by
  unfold alt
  rw [← finsum_comp_equiv (Equiv.addRight k), mul_finsum]
  apply finsum_congr
  intro i
  simp [Int.negOnePow_add, h, mul_comm, mul_assoc]

variable (K : Type) [Field K]
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear K C]
  [∀ n : ℤ, (shiftFunctor C n).Linear K]

def d (X Y : C) (i : ℤ) := finrank K (X ⟶ Y⟦i⟧)
def χ (X Y : C) := alt (d K X Y)
def Good (X Y : C) : Prop :=
  (∀ i : ℤ, Module.Finite K (X ⟶ Y⟦i⟧)) ∧ HasFiniteSupport (d K X Y)

def mapLE {D : Type*} [Category D] [Preadditive D] [Linear K D]
    (F : C ⥤ D) [F.Additive] [F.Linear K] [F.Full] [F.Faithful] (X Y : C) :
    (X ⟶ Y) ≃ₗ[K] (F.obj X ⟶ F.obj Y) :=
  LinearEquiv.ofBijective (F.mapLinearMap K) ⟨F.map_injective,F.map_surjective⟩

def shLE (X Y : C) (i k : ℤ) : (X ⟶ Y⟦i⟧) ≃ₗ[K] (X⟦k⟧ ⟶ Y⟦i+k⟧) :=
  (mapLE K (shiftFunctor C k) X (Y⟦i⟧)).trans
    (Linear.homCongr K (Iso.refl _) ((shiftFunctorAdd C i k).app Y).symm)

def flipLE (X Y : C) (i : ℤ) : (X ⟶ Y⟦i⟧) ≃ₗ[K] (X⟦-i⟧ ⟶ Y) :=
  (mapLE K (shiftFunctor C (-i)) X (Y⟦i⟧)).trans
    (Linear.homCongr K (Iso.refl _) ((shiftFunctorCompIsoId C i (-i) (by omega)).app Y))

lemma good_transfer {X Y A B : C} (h : Good K X Y) (k : ℤ)
    (e : ∀ i : ℤ, (X ⟶ Y⟦i⟧) ≃ₗ[K] (A ⟶ B⟦i+k⟧)) : Good K A B := by
  constructor
  · intro i
    obtain ⟨j,rfl⟩ := (Equiv.addRight k).surjective i
    have := h.1 j
    exact Module.Finite.equiv (e j)
  · apply Set.Finite.subset (Set.Finite.image (· + k) h.2)
    intro i hi
    obtain ⟨j,rfl⟩ := (Equiv.addRight k).surjective i
    exact ⟨j,fun hz => hi ((e j).finrank_eq.symm.trans hz), rfl⟩

lemma good_left {X Y : C} (h : Good K X Y) (k : ℤ) : Good K (X⟦k⟧) Y :=
  good_transfer K h k (fun i => shLE K X Y i k)

lemma good_right {X Y : C} (h : Good K X Y) (k : ℤ) : Good K X (Y⟦k⟧) :=
  good_transfer K h (-k) (fun i =>
    Linear.homCongr K (Iso.refl _) ((shiftFunctorAdd' C k (i + -k) i (by omega)).app Y))

lemma alt_left (X Y : C) (k : ℤ) : χ K (X⟦k⟧) Y = (k.negOnePow : ℤ) * χ K X Y :=
  alt_shift _ _ k fun i => (shLE K X Y i k).finrank_eq.symm

lemma alt_right (X Y : C) (k : ℤ) : χ K X (Y⟦k⟧) = (k.negOnePow : ℤ) * χ K X Y := by
  rw [← Int.negOnePow_neg k]
  exact alt_shift _ _ (-k) fun i =>
    (Linear.homCongr K (Iso.refl X) ((shiftFunctorAdd' C k (i + -k) i (by omega)).app Y)).finrank_eq.symm

lemma mid_fin {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module K A] [Module K B] [Module K D] [Module.Finite K A] [Module.Finite K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] D) (h : Exact f g) :
    Module.Finite K B ∧ finrank K B ≤ finrank K A + finrank K D := by
  have hk : Module.Finite K g.ker := by rw [h.linearMap_ker_eq]; infer_instance
  obtain ⟨q,hq⟩ := Submodule.exists_isCompl g.ker
  have hqf := Module.Finite.equiv (g.quotKerEquivRange.symm.trans
    (Submodule.quotientEquivOfIsCompl _ _ hq))
  have hb := Module.Finite.equiv (Submodule.prodEquivOfIsCompl _ _ hq)
  refine ⟨hb, ?_⟩
  rw [← g.finrank_range_add_finrank_ker, h.linearMap_ker_eq, add_comm]
  exact Nat.add_le_add (LinearMap.finrank_range_le _) (Submodule.finrank_le _)

lemma rank_eq {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module K A] [Module K B] [Module K D] [Module.Finite K B]
    (f : A →ₗ[K] B) (g : B →ₗ[K] D) (h : Exact f g) :
    finrank K f.range + finrank K g.range = finrank K B := by
  rw [add_comm, ← h.linearMap_ker_eq, g.finrank_range_add_finrank_ker]

lemma exL (T : Triangle C) (h : T ∈ distTriang C) (W : C) :
    Exact (Linear.leftComp K W T.mor₂) (Linear.leftComp K W T.mor₁) := by
  intro x
  change T.mor₁ ≫ x = 0 ↔ ∃ y, T.mor₂ ≫ y = x
  constructor
  · exact fun hx => (T.yoneda_exact₂ h x hx).imp fun y hy => hy.symm
  · rintro ⟨y,rfl⟩
    rw [← Category.assoc,comp_distTriang_mor_zero₁₂ T h,zero_comp]

lemma exR (T : Triangle C) (h : T ∈ distTriang C) (W : C) :
    Exact (Linear.rightComp K W T.mor₁) (Linear.rightComp K W T.mor₂) := by
  intro x
  change x ≫ T.mor₂ = 0 ↔ ∃ y, y ≫ T.mor₁ = x
  constructor
  · exact fun hx => (T.coyoneda_exact₂ h x hx).imp fun y hy => hy.symm
  · rintro ⟨y,rfl⟩
    rw [Category.assoc,comp_distTriang_mor_zero₁₂ T h,comp_zero]

lemma good_mid (T : Triangle C) (h : T ∈ distTriang C) (W : C)
    (ha : Good K T.obj₁ W) (hb : Good K T.obj₃ W) : Good K T.obj₂ W := by
  have hh (i : ℤ) : Module.Finite K (T.obj₂ ⟶ W⟦i⟧) ∧
      d K T.obj₂ W i ≤ d K T.obj₃ W i + d K T.obj₁ W i := by
    have := ha.1 i
    have := hb.1 i
    exact mid_fin K _ _ (exL K T h (W⟦i⟧))
  refine ⟨fun i => (hh i).1, Set.Finite.subset (hb.2.add ha.2) ?_⟩
  intro i hi hz
  exact hi (Nat.eq_zero_of_le_zero ((hh i).2.trans_eq hz))

lemma rank_congr {A B D E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [AddCommGroup E] [Module K A] [Module K B] [Module K D] [Module K E]
    (f : A →ₗ[K] B) (g : D →ₗ[K] E) (a : A ≃ₗ[K] D) (b : B ≃ₗ[K] E)
    (h : ∀ x, b (f x) = g (a x)) : finrank K f.range = finrank K g.range := by
  apply LinearEquiv.finrank_eq (b.ofSubmodules _ _ ?_)
  rw [← LinearMap.range_comp, show b.toLinearMap.comp f = g.comp a.toLinearMap from
    LinearMap.ext h, LinearMap.range_comp_of_range_eq_top g
      (LinearMap.range_eq_top.mpr a.surjective)]

/-! Apply Hom in each direction. In each degree the ranks of the two maps
adjacent to the middle term add up to its dimension. Rotating twice accounts
for the connecting map, whose contribution cancels in the alternating sum. -/

def rL {A B : C} (f : A ⟶ B) (W : C) := alt fun i : ℤ =>
  finrank K (Linear.leftComp K (W⟦i⟧) f).range

def rR {A B : C} (f : A ⟶ B) (W : C) := alt fun i : ℤ =>
  finrank K (Linear.rightComp K (W⟦-i⟧) f).range

lemma sumL (T : Triangle C) (h : T ∈ distTriang C) (W : C) (hg : Good K T.obj₂ W) :
    rL K T.mor₁ W + rL K T.mor₂ W = χ K T.obj₂ W := by
  rw [add_comm]
  apply alt_sum hg.2
  intro i
  have := hg.1 i
  exact rank_eq K _ _ (exL K T h (W⟦i⟧))

lemma sumR (T : Triangle C) (h : T ∈ distTriang C) (W : C) (hg : Good K W T.obj₂) :
    rR K T.mor₁ W + rR K T.mor₂ W = χ K W T.obj₂ := by
  apply alt_sum hg.2
  intro i
  have := hg.1 i
  have := Module.Finite.equiv (flipLE K W T.obj₂ i)
  exact (rank_eq K _ _ (exR K T h (W⟦-i⟧))).trans (flipLE K W T.obj₂ i).finrank_eq.symm

lemma rotL {A B : C} (f : A ⟶ B) (W : C) :
    rL K (-f⟦(1:ℤ)⟧') W = -rL K f W := by
  rw [← neg_one_mul, ← show ((1:ℤ).negOnePow : ℤ) = -1 by simp]
  apply alt_shift
  intro i
  rw [show Linear.leftComp K (W⟦i+1⟧) (-f⟦(1:ℤ)⟧') =
      -Linear.leftComp K (W⟦i+1⟧) (f⟦(1:ℤ)⟧') by
        ext x; exact Preadditive.neg_comp _ _, LinearMap.range_neg]
  symm
  apply rank_congr K _ _ (shLE K B W i 1) (shLE K A W i 1)
  intro x
  simp [shLE, mapLE, Linear.homCongr, Linear.leftComp]
  exact (congrArg (fun t => t ≫ (shiftFunctorAdd C i 1).inv.app W)
    ((shiftFunctor C (1:ℤ)).map_comp f x)).trans (Category.assoc _ _ _)

def shR (X W : C) (i : ℤ) : (W⟦-i⟧ ⟶ X) ≃ₗ[K] (W⟦-(i + -1)⟧ ⟶ X⟦(1:ℤ)⟧) :=
  (mapLE K (shiftFunctor C (1:ℤ)) (W⟦-i⟧) X).trans
    (Linear.homCongr K ((shiftFunctorAdd' C (-i) 1 (-(i + -1)) (by omega)).app W).symm
      (Iso.refl _))

lemma rotR {A B : C} (f : A ⟶ B) (W : C) :
    rR K (-f⟦(1:ℤ)⟧') W = -rR K f W := by
  rw [← neg_one_mul, ← show ((-1:ℤ).negOnePow : ℤ) = -1 by simp]
  apply alt_shift
  intro i
  rw [show Linear.rightComp K (W⟦-(i + -1)⟧) (-f⟦(1:ℤ)⟧') =
      -Linear.rightComp K (W⟦-(i + -1)⟧) (f⟦(1:ℤ)⟧') by
        ext x; exact Preadditive.comp_neg _ _, LinearMap.range_neg]
  symm
  apply rank_congr K _ _ (shR K A W i) (shR K B W i)
  intro x
  simp [shR, mapLE, Linear.homCongr, Linear.rightComp]
  exact (shiftFunctor C (1:ℤ)).map_comp x f

lemma three_ranks {a b c x y z : ℤ} (hx : a + b = x) (hy : b + c = y)
    (hz : c + -a = -z) : x = z + y := by omega

lemma triL (T : Triangle C) (h : T ∈ distTriang C) (W : C)
    (a : Good K T.obj₁ W) (b : Good K T.obj₂ W) (c : Good K T.obj₃ W) :
    χ K T.obj₂ W = χ K T.obj₁ W + χ K T.obj₃ W := by
  have h₁ := sumL K T h W b
  have hr := rot_of_distTriang T h
  have h₂ := sumL K T.rotate hr W c
  have h₃ := sumL K T.rotate.rotate (rot_of_distTriang _ hr) W (good_left K a 1)
  simp only [Triangle.rotate_mor₁,Triangle.rotate_mor₂,Triangle.rotate_mor₃,
    Triangle.rotate_obj₂,Triangle.rotate_obj₃,alt_left,Int.negOnePow_one,
    Units.val_neg, Units.val_one,neg_one_mul] at h₂ h₃
  erw [rotL K T.mor₁ W] at h₃
  exact three_ranks h₁ h₂ h₃

lemma triR (T : Triangle C) (h : T ∈ distTriang C) (W : C)
    (a : Good K W T.obj₁) (b : Good K W T.obj₂) (c : Good K W T.obj₃) :
    χ K W T.obj₂ = χ K W T.obj₁ + χ K W T.obj₃ := by
  have h₁ := sumR K T h W b
  have hr := rot_of_distTriang T h
  have h₂ := sumR K T.rotate hr W c
  have h₃ := sumR K T.rotate.rotate (rot_of_distTriang _ hr) W (good_right K a 1)
  simp only [Triangle.rotate_mor₁,Triangle.rotate_mor₂,Triangle.rotate_mor₃,
    Triangle.rotate_obj₂,Triangle.rotate_obj₃,alt_right,Int.negOnePow_one,
    Units.val_neg, Units.val_one,neg_one_mul] at h₂ h₃
  erw [rotR K T.mor₁ W] at h₃
  exact three_ranks h₁ h₂ h₃

variable {n : ℕ} (P : Fin n → C)
structure Frame : Prop where
  good : ∀ i X, Good K (P i) X
  detect : ∀ X, (∀ i k, d K (P i) X k = 0) → IsZero X
  vanish : ∀ i j k, (j < i ∨ k ≠ 0) → d K (P i) (P j) k = 0
  one : ∀ i, d K (P i) (P i) 0 = 1

lemma kill_comp {W Y Z : C} [Module.Finite K (W ⟶ Y)] (f : Y ⟶ Z) (hf : f ≠ 0)
    (h : finrank K (W ⟶ Y) = 0 ∨ (finrank K (W ⟶ Y) = 1 ∧ Nonempty (W ≅ Y)))
    (g : W ⟶ Y) (hg : g ≫ f = 0) : g = 0 := by
  rcases h with hz|⟨ho,⟨e⟩⟩
  · have := finrank_zero_iff.mp hz
    exact Subsingleton.elim _ _
  · by_contra hn
    have hv := (finrank_eq_one_iff_of_nonzero g hn).mp ho
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hv.symm ▸
      (Submodule.mem_top : e.hom ∈ (⊤ : Submodule K (W ⟶ Y))) :
        e.hom ∈ Submodule.span K {g})
    apply hf
    apply (cancel_epi e.hom).mp
    rw [← hc, Linear.smul_comp, hg, smul_zero,comp_zero]

lemma frame_kill (F : Frame K P) {i j : Fin n} (hij : i ≤ j) (r k : ℤ) {X : C}
    (f : (P i)⟦-r⟧ ⟶ X) (hf : f ≠ 0)
    (g : (P j)⟦-k⟧ ⟶ ((P i)⟦-r⟧)⟦(1:ℤ)⟧)
    (hg : g ≫ f⟦(1:ℤ)⟧' = 0) : g = 0 := by
  let e := ((shiftFunctorAdd C (-r) 1).app (P i))
  let l := (Linear.homCongr K (Iso.refl (P j)) ((shiftFunctorAdd C (-r+1) k).app (P i))).trans
    ((flipLE K (P j) ((P i)⟦-r+1⟧) k).trans (Linear.homCongr K (Iso.refl _) e))
  have := (F.good j (P i)).1 (-r+1+k)
  have ht : Module.Finite K ((P j)⟦-k⟧ ⟶ ((P i)⟦-r⟧)⟦(1:ℤ)⟧) := Module.Finite.equiv l
  refine kill_comp K (f⟦(1:ℤ)⟧') (fun hz => hf ((shiftFunctor C (1:ℤ)).map_injective
    (hz.trans (Functor.map_zero _ _ _).symm))) ?_ g hg
  erw [← l.finrank_eq]
  by_cases hh : i < j ∨ -r+1+k ≠ 0
  · exact Or.inl (F.vanish j i _ hh)
  push Not at hh
  have he : i = j := le_antisymm hij hh.1
  subst j
  right
  refine ⟨?_, ⟨(shiftFunctorAdd' C (-r) 1 (-k) (by omega)).app (P i)⟩⟩
  rw [hh.2]
  exact F.one i

lemma frame_step (F : Frame K P) {i j : Fin n} (hij : i ≤ j) (r k : ℤ) {X Z : C}
    (f : (P i)⟦-r⟧ ⟶ X) (hf : f ≠ 0) (g : X ⟶ Z) (h : Z ⟶ ((P i)⟦-r⟧)⟦(1:ℤ)⟧)
    (ht : Triangle.mk f g h ∈ distTriang C) :
    d K (P j) Z k ≤ d K (P j) X k ∧
      (i = j → r = k → d K (P j) Z k < d K (P j) X k) := by
  let W := (P j)⟦-k⟧
  let m := Linear.rightComp K W g
  have hs : Function.Surjective m := by
    intro u
    have hu : u ≫ h = 0 := by
      apply frame_kill K P F hij r k f hf
      rw [Category.assoc, show h ≫ f⟦(1:ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ ht, comp_zero]
    obtain ⟨v,hv⟩ := Triangle.coyoneda_exact₂ _ (rot_of_distTriang _ ht) u hu
    exact ⟨v,hv.symm⟩
  have := (F.good j X).1 k
  have := Module.Finite.equiv (flipLE K (P j) X k)
  have hh := m.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hh
  unfold d
  rw [(flipLE K (P j) Z k).finrank_eq,(flipLE K (P j) X k).finrank_eq]
  refine ⟨Nat.le.intro hh, ?_⟩
  rintro rfl rfl
  have hmem : f ∈ m.ker := comp_distTriang_mor_zero₁₂ _ ht
  have hn : Nontrivial m.ker := ⟨⟨⟨f,hmem⟩,0, fun hz => hf (congrArg Subtype.val hz)⟩⟩
  exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right (finrank_pos (R := K) (M := m.ker))) hh

/-- Remove a nonzero map from a shifted projective at the largest vertex still
detected. Its cone decreases the total dimension there and preserves vanishing
at all larger vertices. Induct on the vertex, then on that total dimension. -/
lemma frame_ind (F : Frame K P) (Q : C → Prop)
    (hz : ∀ X, IsZero X → Q X)
    (hs : ∀ (i : Fin n) (r : ℤ) (X Z : C) (f : (P i)⟦-r⟧ ⟶ X) (g : X ⟶ Z)
      (h : Z ⟶ ((P i)⟦-r⟧)⟦(1:ℤ)⟧), Triangle.mk f g h ∈ distTriang C → Q Z → Q X)
    (X : C) : Q X := by
  classical
  suffices hh : ∀ m : ℕ, m ≤ n → ∀ Y, (∀ j : Fin n, m ≤ j.val → ∀ k, d K (P j) Y k = 0) →
      Q Y from hh n le_rfl X fun j hj => False.elim (by omega)
  intro m
  induction m with
  | zero =>
    intro _ Y hy
    exact hz Y (F.detect Y fun j => hy j (Nat.zero_le _))
  | succ m ih =>
    intro hm Y hy
    let i : Fin n := ⟨m,hm⟩
    let S := (F.good i Y).2.toFinset
    have hS : ∀ k ∉ S, d K (P i) Y k = 0 := by
      intro k hk
      exact Classical.byContradiction fun h => hk ((F.good i Y).2.mem_toFinset.mpr h)
    clear_value S
    generalize hN : ∑ k ∈ S, d K (P i) Y k = N
    induction N using Nat.strong_induction_on generalizing Y with
    | h N recN =>
      by_cases hv : ∀ k, d K (P i) Y k = 0
      · apply ih (by omega) Y
        intro j hj
        rcases eq_or_lt_of_le hj with h|h
        · have he : j = i := Fin.ext h.symm
          exact he.symm ▸ hv
        exact hy j h
      push Not at hv
      obtain ⟨r,hr⟩ := hv
      have hf : ∃ f : (P i)⟦-r⟧ ⟶ Y, f ≠ 0 := by
        by_contra! ht
        have : Subsingleton ((P i)⟦-r⟧ ⟶ Y) :=
          ⟨fun f g => (ht f).trans (ht g).symm⟩
        exact hr ((flipLE K (P i) Y r).finrank_eq.trans (finrank_eq_zero_of_subsingleton _ _))
      obtain ⟨f,hf⟩ := hf
      obtain ⟨Z,g,h,ht⟩ := distinguished_cocone_triangle f
      apply hs i r Y Z f g h ht
      have hd := fun j hij k => frame_step K P F (j := j) hij r k f hf g h ht
      apply recN (∑ k ∈ S, d K (P i) Z k) _ Z _ _ rfl
      · rw [← hN]
        exact Finset.sum_lt_sum (fun k _ => (hd i le_rfl k).1)
          ⟨r, Classical.byContradiction fun hh => hr (hS r hh), (hd i le_rfl r).2 rfl rfl⟩
      · intro j hj k
        exact Nat.eq_zero_of_le_zero ((hd j (show m ≤ j.val by omega) k).1.trans_eq (hy j hj k))
      · intro k hk
        exact Nat.eq_zero_of_le_zero ((hd i le_rfl k).1.trans_eq (hS k hk))

lemma all_good (F : Frame K P) (X Y : C) : Good K X Y := by
  apply frame_ind K P F (fun A => Good K A Y) _ _ X
  · intro A h
    have z (i : ℤ) : Subsingleton (A ⟶ Y⟦i⟧) := ⟨h.eq_of_src⟩
    refine ⟨fun i => by have := z i; infer_instance, ?_⟩
    apply Set.Finite.subset (Set.finite_empty)
    intro i hi
    have := z i
    exact False.elim (hi (finrank_eq_zero_of_subsingleton _ _))
  · intro i r A Z f g h ht hz
    exact good_mid K _ ht Y (good_left K (F.good i _) _) hz

lemma expansion (F : Frame K P) (X : C) :
    ∃ a : Fin n → ℤ, ∀ W, χ K X W = ∑ i, a i * χ K (P i) W ∧
      χ K W X = ∑ i, a i * χ K W (P i) := by
  induction X using frame_ind K P F with
  | hz A h =>
    refine ⟨0, fun W => ?_⟩
    have l (i : ℤ) : d K A W i = 0 := by
      have : Subsingleton (A ⟶ W⟦i⟧) := ⟨h.eq_of_src⟩
      exact finrank_eq_zero_of_subsingleton _ _
    have r (i : ℤ) : d K W A i = 0 := by
      have : Subsingleton (W⟦-i⟧ ⟶ A) := ⟨h.eq_of_tgt⟩
      exact (flipLE K W A i).finrank_eq.trans (finrank_eq_zero_of_subsingleton _ _)
    simp [χ, alt, l, r]
  | hs i r A Z f g h ht ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨fun j => (if j = i then ((-r).negOnePow : ℤ) else 0) + a j, fun W => ?_⟩
    have l : χ K A W = χ K ((P i)⟦-r⟧) W + χ K Z W :=
      triL K _ ht W (all_good K P F _ _) (all_good K P F _ _) (all_good K P F _ _)
    have t : χ K W A = χ K W ((P i)⟦-r⟧) + χ K W Z :=
      triR K _ ht W (all_good K P F _ _) (all_good K P F _ _) (all_good K P F _ _)
    simp [l,t,alt_left,alt_right,(ha W).1,(ha W).2,add_mul,Finset.sum_add_distrib,ite_mul]

lemma gram (F : Frame K P) (X : Fin n → C) :
    ∃ U : Matrix (Fin n) (Fin n) ℤ,
    U.transpose * (Matrix.of fun i j => χ K (P i) (P j)) * U =
      Matrix.of fun i j => χ K (X i) (X j) := by
  choose a ha using fun j => expansion K P F (X j)
  refine ⟨Matrix.of fun i j => a j i, ?_⟩
  ext i j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
  rw [(ha j (X i)).2]
  apply Finset.sum_congr rfl
  intro k _
  rw [(ha i (P k)).1, mul_comm]

lemma χ_base {X Y : C} (h : ∀ k, k ≠ 0 → d K X Y k = 0) :
    χ K X Y = d K X Y 0 := by
  unfold χ alt
  rw [finsum_eq_single _ 0 (fun i hi => by rw [h i hi]; simp)]
  simp

lemma χ_map {D : Type*} [Category D] [Preadditive D] [Linear K D] [HasShift D ℤ]
    (F : C ⥤ D) [F.Additive] [F.Linear K] [F.Full] [F.Faithful] [F.CommShift ℤ]
    (X Y : C) : χ K (F.obj X) (F.obj Y) = χ K X Y := by
  have h : d K X Y = d K (F.obj X) (F.obj Y) := by
    funext i
    exact ((mapLE K F X (Y⟦i⟧)).trans
      (Linear.homCongr K (Iso.refl _) ((F.commShiftIso i).app Y))).finrank_eq
  rw [χ,χ,h]
end Euler

open DerivedCategory DerivedCategory.TStructure Module
/-! In the bounded derived category, truncation reduces finiteness of maps
from projectives to the heart. For detection we successively lower the upper
bound until it lies below the lower bound. -/
section Stalk
variable (K : Type) [Field K] {A : Type 1} [Category.{0} A] [Abelian A]
  [HasDerivedCategory A] [Linear K A]

instance shift_linear_bd (i : ℤ) : (shiftFunctor (Bounded A) i).Linear K where
  map_smul {X Y} f r := by
    apply (Bounded.ι (C := A)).map_injective
    let I := Bounded.ι (C := A)
    have : ((shiftFunctor (Bounded A) i) ⋙ I).Linear K :=
      CategoryTheory.Functor.linear_of_iso K (I.commShiftIso i).symm
    rw [Functor.map_smul (Bounded.ι (C := A))]
    exact ((shiftFunctor (Bounded A) i) ⋙ I).map_smul r f

def stalk (M : A) : Bounded A :=
  ⟨(singleFunctor A 0).obj M, ⟨0,by infer_instance⟩, ⟨0,by infer_instance⟩⟩

def bdLE (M : A) (Y : Bounded A) (k : ℤ) :
    (stalk M ⟶ Y⟦k⟧) ≃ₗ[K] ((singleFunctor A 0).obj M ⟶ Y.obj⟦k⟧) :=
  (mapLE K Bounded.ι (stalk M) (Y⟦k⟧)).trans
    (Linear.homCongr K (Iso.refl _) ((Bounded.ι.commShiftIso k).app Y))

def stalkLE (M N : A) : (M ⟶ N) ≃ₗ[K] (stalk M ⟶ (stalk N)⟦(0:ℤ)⟧) :=
  (mapLE K (singleFunctor A 0) M N).trans
    ((Linear.homCongr K (Iso.refl _) ((shiftFunctorZero (DerivedCategory A) ℤ).app
      ((singleFunctor A 0).obj N)).symm).trans (bdLE K M (stalk N) 0).symm)

variable (M : A) [Projective M]
lemma proj_low (Y : DerivedCategory A) [Y.IsLE (-1)]
    (f : (singleFunctor A 0).obj M ⟶ Y) : f = 0 := by
  obtain ⟨L,hL,⟨e⟩⟩ := exists_iso_Q_obj_of_isLE Y (-1)
  let a := (singleFunctorIsoCompQ A 0).app M
  have hz := from_singleFunctor_obj_eq_zero_of_projective (P := M) (L := L) (i := 0)
    (a.inv ≫ f ≫ e.hom) (-1) (by decide)
  apply (cancel_epi a.inv).mp
  apply (cancel_mono e.hom).mp
  rw [Category.assoc, hz,comp_zero,zero_comp]

lemma outside (Y : Bounded A) (k : ℤ)
    (h : Y.obj.IsLE (k-1) ∨ Y.obj.IsGE (k+1)) :
    d K (stalk M) Y k = 0 := by
  unfold d
  rw [(bdLE K M Y k).finrank_eq]
  have hz (f : (singleFunctor A 0).obj M ⟶ Y.obj⟦k⟧) : f = 0 := by
    rcases h with h|h
    · have := t.isLE_shift Y.obj (k-1) k (-1)
      exact proj_low M _ f
    · have := t.isGE_shift Y.obj (k+1) k 1
      exact t.zero f 0 1
  have : Subsingleton ((singleFunctor A 0).obj M ⟶ Y.obj⟦k⟧) :=
    ⟨fun f g => (hz f).trans (hz g).symm⟩
  exact finrank_eq_zero_of_subsingleton _ _

lemma midR (T : Triangle (DerivedCategory A)) (ht : T ∈ distTriang _) (W : DerivedCategory A)
    (ha : Module.Finite K (W ⟶ T.obj₁)) (hc : Module.Finite K (W ⟶ T.obj₃)) :
    Module.Finite K (W ⟶ T.obj₂) := (mid_fin K _ _ (exR K T ht W)).1

lemma stalk_fin (hf : ∀ N : A, Module.Finite K (M ⟶ N)) (Y : DerivedCategory A) :
    Module.Finite K ((singleFunctor A 0).obj M ⟶ Y) := by
  let W := (singleFunctor A 0).obj M
  let L := (t.truncLT 1).obj Y
  have hL : L.IsLE 0 := t.isLE_truncLT_obj Y 1 0
  have h₁ : Subsingleton (W ⟶ (t.truncGE 1).obj Y) := by
    constructor
    intro f g
    exact (t.zero f 0 1).trans (t.zero g 0 1).symm
  have h₂ : Subsingleton (W ⟶ (t.truncLT 0).obj L) := by
    have := t.isLE_truncLT_obj L 0 (-1)
    exact ⟨fun f g => (proj_low M _ f).trans (proj_low M _ g).symm⟩
  obtain ⟨N,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncGE 0).obj L) 0
  have := hf N
  have h₃ : Module.Finite K (W ⟶ (t.truncGE 0).obj L) :=
    Module.Finite.equiv ((mapLE K (singleFunctor A 0) M N).trans
      (Linear.homCongr K (Iso.refl _) e.symm))
  have h₄ : Module.Finite K (W ⟶ L) :=
    midR K _ (t.triangleLTGE_distinguished 0 L) W (by change Module.Finite K (W ⟶ (t.truncLT 0).obj L); infer_instance) h₃
  exact midR K _ (t.triangleLTGE_distinguished 1 Y) W h₄ (by change Module.Finite K (W ⟶ (t.truncGE 1).obj Y); infer_instance)

lemma stalk_good (hf : ∀ N : A, Module.Finite K (M ⟶ N)) (Y : Bounded A) :
    Good K (stalk M) Y := by
  constructor
  · intro k
    have := stalk_fin K M hf (Y.obj⟦k⟧)
    exact Module.Finite.equiv (bdLE K M Y k).symm
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Y.property
    apply Set.Finite.subset (Set.finite_Icc a b)
    intro k hk
    constructor
    · by_contra! h
      exact hk (outside K M Y k (Or.inr (t.isGE_of_ge Y.obj (k+1) a (by omega))))
    · by_contra! h
      exact hk (outside K M Y k (Or.inl (t.isLE_of_le Y.obj b (k-1) (by omega))))

lemma stalk_vanish (N : A) (k : ℤ) (hk : k ≠ 0) :
    d K (stalk M) (stalk N) k = 0 := by
  apply outside
  rcases lt_or_gt_of_ne hk with h|h
  · exact Or.inr (t.isGE_of_ge ((singleFunctor A 0).obj N) (k+1) 0 (by omega))
  · exact Or.inl (t.isLE_of_le ((singleFunctor A 0).obj N) 0 (k-1) (by omega))

lemma top_zero (Y : DerivedCategory A) (hy : Subsingleton ((singleFunctor A 0).obj M ⟶ Y)) :
    Subsingleton ((singleFunctor A 0).obj M ⟶ (t.truncGE 0).obj Y) := by
  let T := (t.triangleLTGE 0).obj Y
  have ht : T ∈ distTriang _ := t.triangleLTGE_distinguished 0 Y
  have hz (f : (singleFunctor A 0).obj M ⟶ T.obj₃) : f = 0 := by
    have he : f ≫ T.mor₃ = 0 := by
      have := t.isLE_truncLT_obj Y 0 (-1)
      have : (T.obj₁⟦(1:ℤ)⟧).IsLE (-1) :=
        by
          have := t.isLE_shift ((t.truncLT 0).obj Y) (-1) 1 (-2)
          exact t.isLE_of_le (((t.truncLT 0).obj Y)⟦(1:ℤ)⟧) (-2) (-1)
      exact proj_low M _ _
    obtain ⟨g,hg⟩ := Triangle.coyoneda_exact₂ _ (rot_of_distTriang T ht) f he
    have hgz : g = 0 := hy.elim g 0
    rw [hg,hgz,zero_comp]
    rfl
  exact ⟨fun f g => (hz f).trans (hz g).symm⟩

variable {n : ℕ} (P : Fin n → A) [∀ i, Projective (P i)]
  (hf : ∀ i N, Module.Finite K (P i ⟶ N))
  (hd : ∀ N, (∀ i, Subsingleton (P i ⟶ N)) → IsZero N)
include hd hf in
lemma stalk_detect (Y : Bounded A) (hy : ∀ i k, d K (stalk (P i)) Y k = 0) : IsZero Y := by
  have drop (k : ℤ) (h : Y.obj.IsLE k) : Y.obj.IsLE (k-1) := by
    let X := Y.obj⟦k⟧
    have hX : X.IsLE 0 := t.isLE_shift Y.obj k k 0
    obtain ⟨N,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncGE 0).obj X) 0
    have hN : IsZero N := by
      apply hd
      intro i
      have := (stalk_good K (P i) (hf i) Y).1 k
      have h₁ : Subsingleton (stalk (P i) ⟶ Y⟦k⟧) := finrank_zero_iff.mp (hy i k)
      have h₂ : Subsingleton ((singleFunctor A 0).obj (P i) ⟶ X) :=
        (bdLE K (P i) Y k).symm.injective.subsingleton
      have h₃ := top_zero (P i) X h₂
      exact ((mapLE K (singleFunctor A 0) (P i) N).trans
        (Linear.homCongr K (Iso.refl _) e.symm)).injective.subsingleton
    have hL : X.IsLE (-1) :=
      (t.isLE_iff_isZero_truncGE_obj (-1) 0 (by decide) X).mpr
        (((singleFunctor A 0).map_isZero hN).of_iso e)
    exact (t.isLE_shift_iff Y.obj (k-1) k (-1)).mp hL
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := Y.property
  have hle (m : ℕ) : Y.obj.IsLE (b-m) := by
    induction m with
    | zero => simpa using hb
    | succ m ih =>
      rw [Nat.cast_succ, ← sub_sub]
      exact drop _ ih
  have hl := hle (b-a+1).toNat
  apply (IsZero.iff_id_eq_zero Y).mpr
  apply (Bounded.ι (C := A)).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact t.zero (𝟙 Y.obj) (b-↑(b-a+1).toNat) a (by omega)

include hd hf in
lemma stalk_frame (s : Series n)
    (hc : ∀ i j, (finrank K (P i ⟶ P j) : ℤ) = cartan s i j) :
    Frame K (fun i => stalk (P i)) ∧
    (Matrix.of fun i j => χ K (stalk (P i)) (stalk (P j))) = cartan s := by
  have he (i j : Fin n) : (d K (stalk (P i)) (stalk (P j)) 0 : ℤ) = cartan s i j :=
    (congrArg Nat.cast (stalkLE K (P i) (P j)).finrank_eq.symm).trans (hc i j)
  constructor
  · refine ⟨fun i => stalk_good K _ (hf i), stalk_detect K P hf hd, ?_, ?_⟩
    · intro i j k hk
      by_cases h : k = 0
      · subst k
        have hij := hk.resolve_right (by simp)
        have := he i j
        simpa [cartan,not_le.mpr hij] using this
      exact stalk_vanish K _ _ k h
    · intro i
      have := he i i
      simpa [cartan,s.positive i] using this
  · ext i j
    exact (χ_base K (stalk_vanish K (P i) (P j))).trans (he i j)
end Stalk

lemma line_frame (K : Type) [Field K] {n : ℕ} (s : Series n)
    [HasDerivedCategory (FGModuleCat.{0} (LineAlg K s))] :
    ∃ P : Fin n → Bounded (FGModuleCat.{0} (LineAlg K s)),
      Frame K P ∧ (Matrix.of fun i j => χ K (P i) (P j)) = cartan s := by
  have hp := pr_projective (idem K s) (idem_sq K s)
  exact ⟨_, stalk_frame K (pr (idem K s)) (pr_finite (idem K s) (idem_sq K s) K)
    (pr_detect (idem K s) (idem_sq K s) (idem_sum K s)) s (cartan_dim K s)⟩

end

/-- Derived invariance of the Euler form: a derived equivalence induces an integral
change of basis of Grothendieck groups congruencing the Cartan matrices
(Bastian-Holm-Ladkani, Prop. 2.6). -/
lemma derived_congruence (K : Type) [Field K] {n : ℕ} (s t : Series n)
    (h : derivedEquivalent K s t) :
    ∃ P : Matrix (Fin n) (Fin n) ℤ, Pᵀ * cartan s * P = cartan t := by
  letI := HasDerivedCategory.standard (FGModuleCat.{0} (LineAlg K s))
  letI := HasDerivedCategory.standard (FGModuleCat.{0} (LineAlg K t))
  obtain ⟨e, _hlin, hcs, htri⟩ := h
  -- The equivalence induces a surjection on Grothendieck groups.
  have _hsurj : Function.Surjective (k0Map e.functor) := k0Map_surjective e.functor
  letI : e.inverse.CommShift ℤ := e.toAdjunction.rightAdjointCommShift ℤ
  haveI : e.toAdjunction.CommShift ℤ := e.toAdjunction.commShift_of_leftAdjoint ℤ
  haveI : e.inverse.IsTriangulated := e.toAdjunction.isTriangulated_rightAdjoint
  -- Hence the equivalence induces an isomorphism of Grothendieck groups.
  have _hinj : Function.Injective (k0Map e.functor) :=
    (k0Map_leftInverse e.functor e.inverse fun X => (e.unitIso.app X).symm).injective
  let _k0e : K0 (DerivedCategory.Bounded (FGModuleCat.{0} (LineAlg K s))) ≃+
      K0 (DerivedCategory.Bounded (FGModuleCat.{0} (LineAlg K t))) :=
    AddEquiv.ofBijective (k0Map e.functor) ⟨_hinj, _hsurj⟩
  -- Expand the images of the second family of projectives in the first.
  -- The same coefficients work for both arguments of the Euler pairing.
  have := CategoryTheory.Equivalence.inverseLinear K e
  obtain ⟨P,hP,hA⟩ := line_frame K s
  obtain ⟨Q,_,hB⟩ := line_frame K t
  obtain ⟨U,hU⟩ := gram K P hP (fun i => e.inverse.obj (Q i))
  refine ⟨U, ?_⟩
  rw [← hA, ← hB, hU]
  ext i j
  exact χ_map K e.inverse (Q i) (Q j)

end OMA.MO279568

open OMA.MO279568 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279568.main) := by
  intro h
  have hd := (h ℚ 12 12 (by norm_num) (by norm_num) serA serB).2 coxeter_AB
  obtain ⟨P, hP⟩ := derived_congruence ℚ serA serB hd
  exact not_congruent P hP

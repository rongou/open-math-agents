import OMAReductions.R_mo_26916_R1
import Mathlib

namespace OMA.S_mo_26916

namespace FourSquareConnectivity

open Quaternion

section GeneratorArithmetic

variable (R : Type*) [CommRing R]

theorem quaternion_mk_mul (r i j k r' i' j' k' : R) :
    (⟨r, i, j, k⟩ : Quaternion R) * ⟨r', i', j', k'⟩ =
      ⟨r * r' - i * i' - j * j' - k * k',
        r * i' + i * r' + j * k' - k * j',
        r * j' - i * k' + j * r' + k * i',
        r * k' + i * j' - j * i' + k * r'⟩ := by
  exact Quaternion.ext _ _ (Quaternion.re_mul _ _) (Quaternion.imI_mul _ _)
    (Quaternion.imJ_mul _ _) (Quaternion.imK_mul _ _)

def normThreeA : Quaternion R := ⟨0, 1, 1, 1⟩
def normThreeB : Quaternion R := ⟨0, -1, 1, 1⟩
def normThreeC : Quaternion R := ⟨0, 1, -1, 1⟩

end GeneratorArithmetic

section SplitQuaternion

open Matrix

variable {R : Type*} [CommRing R]

def splitMatrix (a b : R) (q : Quaternion R) : Matrix (Fin 2) (Fin 2) R :=
  !![q.re + a * q.imI - b * q.imK, b * q.imI + q.imJ + a * q.imK;
     b * q.imI - q.imJ + a * q.imK, q.re - a * q.imI + b * q.imK]

theorem splitMatrix_mul (a b : R) (hs : a ^ 2 + b ^ 2 = -1)
    (x y : Quaternion R) :
    splitMatrix a b (x * y) = splitMatrix a b x * splitMatrix a b y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -(x.imI * y.imI + x.imK * y.imK) * hs
  · linear_combination (x.imK * y.imI - x.imI * y.imK) * hs
  · linear_combination (x.imI * y.imK - x.imK * y.imI) * hs
  · linear_combination -(x.imI * y.imI + x.imK * y.imK) * hs

theorem det_splitMatrix (a b : R) (hs : a ^ 2 + b ^ 2 = -1) (q : Quaternion R) :
    (splitMatrix a b q).det = normSq q := by
  simp [splitMatrix, Matrix.det_fin_two, normSq_def']
  linear_combination -(q.imI ^ 2 + q.imK ^ 2) * hs

end SplitQuaternion

section ProjectiveTransport

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

theorem rank_one_of_nonzero_singular (M : (Matrix (Fin 2) (Fin 2) F)) (hM : M ≠ 0) (hdet : M.det = 0) :
    Module.finrank F M.mulVecLin.range = 1 := by
  have hnR : M.mulVecLin.range ≠ ⊥ := by
    intro h
    apply hM
    apply Matrix.toLin'.injective
    simpa [Matrix.toLin'_apply'] using LinearMap.range_eq_bot.mp h
  have hnK : M.mulVecLin.ker ≠ ⊥ := by
    intro h
    have hi := LinearMap.ker_eq_bot.mp h
    have hu := Matrix.mulVec_injective_iff_isUnit.mp hi
    simpa [hdet] using (M.isUnit_iff_isUnit_det.mp hu)
  have hrpos : 0 < Module.finrank F M.mulVecLin.range :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hnR)
  have hkpos : 0 < Module.finrank F M.mulVecLin.ker :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hnK)
  have hdim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simp [Module.finrank_fin_fun] at hdim
  omega

noncomputable def imageLine (M : (Matrix (Fin 2) (Fin 2) F)) (hM : M ≠ 0) (hdet : M.det = 0) : (Projectivization F (Fin 2 → F)) :=
  Projectivization.mk'' M.mulVecLin.range (rank_one_of_nonzero_singular M hM hdet)

end ProjectiveTransport

section ReduceQuaternion

def reduceQuaternion (p : ℕ) (q : Quaternion ℤ) : Quaternion (ZMod p) :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

theorem reduceQuaternion_mul (p : ℕ) (x y : Quaternion ℤ) :
    reduceQuaternion p (x * y) = reduceQuaternion p x * reduceQuaternion p y := by
  have h :
      reduceQuaternion p x * reduceQuaternion p y =
        ⟨(x.re : ZMod p) * y.re - (x.imI : ZMod p) * y.imI -
          (x.imJ : ZMod p) * y.imJ - (x.imK : ZMod p) * y.imK,
         (x.re : ZMod p) * y.imI + (x.imI : ZMod p) * y.re +
          (x.imJ : ZMod p) * y.imK - (x.imK : ZMod p) * y.imJ,
         (x.re : ZMod p) * y.imJ - (x.imI : ZMod p) * y.imK +
          (x.imJ : ZMod p) * y.re + (x.imK : ZMod p) * y.imI,
         (x.re : ZMod p) * y.imK + (x.imI : ZMod p) * y.imJ -
          (x.imJ : ZMod p) * y.imI + (x.imK : ZMod p) * y.re⟩ :=
    quaternion_mk_mul (ZMod p) _ _ _ _ _ _ _ _
  rw [h]
  apply Quaternion.ext
  · change ((x * y).re : ZMod p) = _
    rw [Quaternion.re_mul]
    push_cast
    rfl
  · change ((x * y).imI : ZMod p) = _
    rw [Quaternion.imI_mul]
    push_cast
    rfl
  · change ((x * y).imJ : ZMod p) = _
    rw [Quaternion.imJ_mul]
    push_cast
    rfl
  · change ((x * y).imK : ZMod p) = _
    rw [Quaternion.imK_mul]
    push_cast
    rfl

end ReduceQuaternion

section GlobalWordTransport

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {p : ℕ} [Fact p.Prime]

def reductionMatrix (a b : ZMod p) (hs : a ^ 2 + b ^ 2 = -1) :
    Quaternion ℤ →* (Matrix (Fin 2) (Fin 2) (ZMod p)) where
  toFun q := splitMatrix a b (reduceQuaternion p q)
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reduceQuaternion, splitMatrix, Matrix.one_apply, Quaternion.re_one,
        Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  map_mul' x y := by rw [reduceQuaternion_mul, splitMatrix_mul a b hs]

end GlobalWordTransport

section TwoFixedPoints

open MulAction

def exceptionalPoints (G X : Type*) [Group G] [MulAction G X] :=
  {x : X // ∃ g : G, g ≠ 1 ∧ g • x = x}

instance (G X : Type*) [Group G] [MulAction G X] :
    MulAction G (exceptionalPoints G X) where
  smul g x := ⟨g • x.val, by
    obtain ⟨h, hne, hfix⟩ := x.property
    refine ⟨g * h * g⁻¹, ?_, ?_⟩
    · intro he
      apply hne
      have := congrArg (fun k : G => g⁻¹ * k * g) he
      simpa [mul_assoc] using this
    · simp [mul_smul, hfix]⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)

def exceptionalFixedEquiv {G X : Type*} [Group G] [MulAction G X]
    (g : G) (hne : g ≠ 1) :
    fixedBy (exceptionalPoints G X) g ≃ fixedBy X g where
  toFun x := ⟨x.val.val, congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val, ⟨g, hne, x.property⟩⟩, Subtype.ext x.property⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl

end TwoFixedPoints

section AlgebraicProjectiveLine

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable (p : ℕ) [Fact p.Prime]

end AlgebraicProjectiveLine

section NormThreeProjective

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

theorem splitMatrix_coe (a b x : F) :
    splitMatrix a b (x : Quaternion F) = Matrix.scalar (Fin 2) x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitMatrix, Matrix.scalar_apply, Matrix.diagonal_apply]

def splitMatrixHom (a b : F) (hs : a ^ 2 + b ^ 2 = -1) : Quaternion F →* (Matrix (Fin 2) (Fin 2) F) where
  toFun := splitMatrix a b
  map_one' := by
    rw [← Quaternion.coe_one, splitMatrix_coe, map_one]
  map_mul' := splitMatrix_mul a b hs

def quaternionGL (a b : F) (hs : a ^ 2 + b ^ 2 = -1) (q : Quaternion F)
    (hq : normSq q ≠ 0) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (splitMatrix a b q) (by rwa [det_splitMatrix a b hs])

def normThreeGenerator (R : Type*) [CommRing R] (k : Fin 3) : Quaternion R :=
  ![normThreeA R, normThreeB R, normThreeC R] k

variable {L : Type*} [Field L]

variable {p : ℕ} [Fact p.Prime]

end NormThreeProjective

end FourSquareConnectivity

end OMA.S_mo_26916

open OMA.S_mo_26916

namespace OMA.S6CR_mo_26916_R1

open OMA.S_mo_26916
open scoped Quaternion

def H1 : Prop := ∀ p : ℕ, p.Prime → p % 8 = 7 → ∀ x y : ℍ[ℤ],
    Quaternion.normSq x = p → Quaternion.normSq y = p →
    ∃ l : List ℍ[ℤ], (∀ a ∈ l, a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) ∧
      ∃ s : ℍ[ℤ], star y * (l.prod * x) = (p : ℍ[ℤ]) * s

def H2 : Prop := ∀ a x : ℍ[ℤ], (a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) →
    ∃ z b : ℍ[ℤ], (b.re = 0 ∧ (b.imI = 1 ∨ b.imI = -1) ∧
      (b.imJ = 1 ∨ b.imJ = -1) ∧ (b.imK = 1 ∨ b.imK = -1)) ∧ a * x = z * b

end OMA.S6CR_mo_26916_R1

namespace A9MO26916

open scoped Quaternion

def sg (t : Bool) : ℤ := if t then 1 else -1

def sgZ (t : Bool) : ZMod 3 := if t then 1 else -1

theorem cast_sg (t : Bool) : ((sg t : ℤ) : ZMod 3) = sgZ t := by
  cases t <;> simp [sg, sgZ]

theorem key : ∀ w0 w1 w2 w3 : ZMod 3, w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 0 →
    ∃ t1 t2 t3 : Bool,
      -w1 * sgZ t1 - w2 * sgZ t2 - w3 * sgZ t3 = 0 ∧
      w0 * sgZ t1 + w2 * sgZ t3 - w3 * sgZ t2 = 0 ∧
      w0 * sgZ t2 - w1 * sgZ t3 + w3 * sgZ t1 = 0 ∧
      w0 * sgZ t3 + w1 * sgZ t2 - w2 * sgZ t1 = 0 := by
  decide +kernel

theorem dvd_of_zmod (c : ℤ) (h : ((c : ℤ) : ZMod 3) = 0) : ∃ k : ℤ, c = 3 * k := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp h
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by simpa using hk⟩

theorem lift (a x : ℍ[ℤ]) (ha : a.re = 0 ∧ (a.imI = 1 ∨ a.imI = -1) ∧
      (a.imJ = 1 ∨ a.imJ = -1) ∧ (a.imK = 1 ∨ a.imK = -1)) :
    ∃ z b : ℍ[ℤ], (b.re = 0 ∧ (b.imI = 1 ∨ b.imI = -1) ∧
      (b.imJ = 1 ∨ b.imJ = -1) ∧ (b.imK = 1 ∨ b.imK = -1)) ∧ a * x = z * b := by
  obtain ⟨ha0, haI, haJ, haK⟩ := ha
  have hnorm : (a * x).re ^ 2 + (a * x).imI ^ 2 + (a * x).imJ ^ 2 + (a * x).imK ^ 2 =
      3 * (x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2) := by
    rw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, ha0]
    rcases haI with h1 | h1 <;> rcases haJ with h2 | h2 <;> rcases haK with h3 | h3 <;>
      rw [h1, h2, h3] <;> ring
  generalize a * x = w at hnorm ⊢
  have hz3 : ((w.re : ℤ) : ZMod 3) ^ 2 + ((w.imI : ℤ) : ZMod 3) ^ 2 +
      ((w.imJ : ℤ) : ZMod 3) ^ 2 + ((w.imK : ℤ) : ZMod 3) ^ 2 = 0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod 3)) hnorm
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
    rw [h]
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, zero_mul]
  obtain ⟨t1, t2, t3, e0, e1, e2, e3⟩ := key _ _ _ _ hz3
  rw [← cast_sg t1, ← cast_sg t2, ← cast_sg t3] at e0 e1 e2 e3
  obtain ⟨k0, hk0⟩ := dvd_of_zmod (-w.imI * sg t1 - w.imJ * sg t2 - w.imK * sg t3)
    (by push_cast; exact e0)
  obtain ⟨k1, hk1⟩ := dvd_of_zmod (w.re * sg t1 + w.imJ * sg t3 - w.imK * sg t2)
    (by push_cast; exact e1)
  obtain ⟨k2, hk2⟩ := dvd_of_zmod (w.re * sg t2 - w.imI * sg t3 + w.imK * sg t1)
    (by push_cast; exact e2)
  obtain ⟨k3, hk3⟩ := dvd_of_zmod (w.re * sg t3 + w.imI * sg t2 - w.imJ * sg t1)
    (by push_cast; exact e3)
  obtain ⟨z, zr, zi, zj, zk⟩ : ∃ z : ℍ[ℤ], z.re = -k0 ∧ z.imI = -k1 ∧ z.imJ = -k2 ∧ z.imK = -k3 :=
    ⟨⟨-k0, -k1, -k2, -k3⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, br, bi, bj, bk⟩ : ∃ b : ℍ[ℤ], b.re = 0 ∧ b.imI = sg t1 ∧ b.imJ = sg t2 ∧
      b.imK = sg t3 := ⟨⟨0, sg t1, sg t2, sg t3⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨z, b, ⟨br, ?_, ?_, ?_⟩, ?_⟩
  · rw [bi]; cases t1 <;> simp [sg]
  · rw [bj]; cases t2 <;> simp [sg]
  · rw [bk]; cases t3 <;> simp [sg]
  · apply Quaternion.ext
    · rw [Quaternion.re_mul, zr, zi, zj, zk, br, bi, bj, bk]
      cases t1 <;> cases t2 <;> cases t3 <;> simp only [sg] at hk0 hk1 hk2 hk3 ⊢ <;>
        simp at hk0 hk1 hk2 hk3 ⊢ <;> omega
    · rw [Quaternion.imI_mul, zr, zi, zj, zk, br, bi, bj, bk]
      cases t1 <;> cases t2 <;> cases t3 <;> simp only [sg] at hk0 hk1 hk2 hk3 ⊢ <;>
        simp at hk0 hk1 hk2 hk3 ⊢ <;> omega
    · rw [Quaternion.imJ_mul, zr, zi, zj, zk, br, bi, bj, bk]
      cases t1 <;> cases t2 <;> cases t3 <;> simp only [sg] at hk0 hk1 hk2 hk3 ⊢ <;>
        simp at hk0 hk1 hk2 hk3 ⊢ <;> omega
    · rw [Quaternion.imK_mul, zr, zi, zj, zk, br, bi, bj, bk]
      cases t1 <;> cases t2 <;> cases t3 <;> simp only [sg] at hk0 hk1 hk2 hk3 ⊢ <;>
        simp at hk0 hk1 hk2 hk3 ⊢ <;> omega

end A9MO26916

theorem OMA.solution : OMA.R_mo_26916_R1.H2 := by
  intro a x ha
  exact A9MO26916.lift a x ha


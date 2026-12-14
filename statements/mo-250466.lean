import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Real.Basic

/-!
# Exceptional symmetric spaces with quaternionic structure

Source: https://mathoverflow.net/questions/250466
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:
* The MathOverflow post presents the chain of exceptional quaternionic symmetric spaces (Wolf spaces)
  `F_I^28 ⊂ E_II^40 ⊂ E_VI^64 ⊂ E_IX^112` corresponding to `A ⊗ O~` for `A ∈ {ℝ, ℂ, ℍ, 𝕆}`
  (codimensions `12, 24, 48`), their intersections `G^+_{4,5} ⊂ G^+_{4,6} ⊂ G^+_{4,8} ⊂ G^+_{4,12}`
  with `Spin_9, Spin_10, Spin_12, Spin_16` (codimensions `4, 8, 16`), and the intersections of `F_I`
  with `Spin_9, Spin_8, Spin_7, G_2` (`G^+_{4,5}, G^+_{4,4}, G^+_{4,3}, G_2/SO_4` of dimensions
  `20, 16, 12, 8`), and asks:
  1. What explanation can be given for the dimensions `28, 40, 64, 112`?
  2. How is the quaternionic structure obtained from the `SU_2 = Sp_1` factor of `H` in `G/H` in each case?
* We formalize both parts together:
  1. **Quaternionic structure from the `Sp(1) = SU(2)` factor of `H`:** For any real symmetric pair
     `(𝔤, θ)` with `𝔤 = 𝔥 ⊕ 𝔭` (`𝔥 = ker(θ - id)`, `𝔭 = ker(θ + id)`) and decomposition
     `𝔥 = 𝔨 ⊕ ρ(𝔰𝔭(1))` where `[𝔨, ρ(𝔰𝔭(1))] = 0` and `𝔰𝔭(1) ≅ Im(ℍ)` acts on `𝔭` via `ad`
     as a quaternionic representation (`(ad(ρ q)|_𝔭)^2 = -normSq(q) • id`), the operators
     `J₁, J₂, J₃` from `(i, j, k)` satisfy the quaternion relations `J₁² = J₂² = J₃² = J₁J₂J₃ = -id`,
     equipping `𝔭` with a left `ℍ`-module structure (hence `4 ∣ finrank ℝ 𝔭`), commuting with `𝔨`,
     and with `ad(𝔥)|_𝔭` normalizing `span ℝ {J₁, J₂, J₃}` (the infinitesimal holonomy condition for
     a parallel quaternionic-Kähler structure on `G/H`).
  2. **Concrete Grassmannian Wolf spaces `G^+_{4,m}`:** For every `m ≥ 1` (including `m ∈ {5, 6, 8, 12}`
     in the chain), `𝔰𝔬(4 + m)` with the block involution `diag(I₄, -Iₘ)` realizes such a symmetric
     pair with `finrank ℝ 𝔭 = 4 * m` (`20, 24, 32, 48`) and quaternionic structure from `𝔰𝔭(1)_+ ⊂ 𝔰𝔬(4)`.
  3. **Dimension explanation for the exceptional chain:** For `k ∈ {0, 1, 2, 3}` (`a = 2^k ∈ {1, 2, 4, 8}`
     for `ℝ, ℂ, ℍ, 𝕆`), Tits' magic square formula `dim 𝔤_k = dim der(A_k) + 52 + 26 * (a - 1)` gives
     `52, 78, 133, 248`; subtracting `dim 𝔥_k = dim 𝔨_k + 3 ∈ {24, 38, 69, 136}` gives
     `dim 𝔭_k = 16 + 12 * a = 4 * (4 + 3 * a) ∈ {28, 40, 64, 112}` (codimensions `12 * a ∈ {12, 24, 48}`),
     decomposing under `Spin(8 + a)` into `G^+_{4,4+a}` of dimension `4 * (4 + a) = 16 + 4 * a`
     (`20, 24, 32, 48`, codimensions `4, 8, 16`) plus the half-spinor complement of dimension `8 * a`
     (`8, 16, 32, 64`), together with the `F_I` intersections of dimensions `20, 16, 12, 8`.
-/

namespace OMA.S_mo_250466

open scoped Matrix Quaternion

section Sp1Lie

private instance quatLieRing : LieRing ℍ[ℝ] := LieRing.ofAssociativeRing
private instance quatLieAlgebra : LieAlgebra ℝ ℍ[ℝ] :=
  LieAlgebra.ofAssociativeAlgebra

/-- The real Lie algebra `𝔰𝔭(1) ≅ 𝔰𝔲(2)` realized as pure imaginary quaternions
`{q : ℍ[ℝ] | q.re = 0}` under the commutator bracket. -/
def sp1Lie : LieSubalgebra ℝ ℍ[ℝ] where
  carrier := {q : ℍ[ℝ] | q.re = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change (x + y).re = 0
    change x.re = 0 at hx
    change y.re = 0 at hy
    simp [hx, hy]
  smul_mem' c {x} hx := by
    change (c • x).re = 0
    change x.re = 0 at hx
    simp [hx]
  lie_mem' {x y} hx hy := by
    change (x * y - y * x).re = 0
    change x.re = 0 at hx
    change y.re = 0 at hy
    simp [hx, hy]
    ring

/-- Standard imaginary quaternion basis elements in `sp1Lie`. -/
def quatI : sp1Lie := ⟨⟨0, 1, 0, 0⟩, rfl⟩
def quatJ : sp1Lie := ⟨⟨0, 0, 1, 0⟩, rfl⟩
def quatK : sp1Lie := ⟨⟨0, 0, 0, 1⟩, rfl⟩

end Sp1Lie

section SymmetricPair

private instance endLieRing {M : Type*} [AddCommGroup M] [Module ℝ M] :
    LieRing (Module.End ℝ M) :=
  LieRing.ofAssociativeRing

private instance endLieAlgebra {M : Type*} [AddCommGroup M] [Module ℝ M] :
    LieAlgebra ℝ (Module.End ℝ M) :=
  LieAlgebra.ofAssociativeAlgebra

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The `+1`-eigenspace `𝔥 = ker(θ - id)` of a Lie algebra involution `θ`, as a Lie subalgebra. -/
def hSub (θ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : LieSubalgebra ℝ 𝔤 where
  carrier := {x : 𝔤 | θ x = x}
  zero_mem' := θ.map_zero
  add_mem' {x y} hx hy := by
    change θ (x + y) = x + y
    rw [map_add, hx, hy]
  smul_mem' c {x} hx := by
    change θ (c • x) = c • x
    rw [map_smul, hx]
  lie_mem' {x y} hx hy := by
    change θ ⁅x, y⁆ = ⁅x, y⁆
    change θ x = x at hx
    change θ y = y at hy
    rw [θ.map_lie, hx, hy]

/-- The `-1`-eigenspace `𝔭 = ker(θ + id)` of a Lie algebra involution `θ`, as a real submodule. -/
def pSub (θ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : Submodule ℝ 𝔤 where
  carrier := {v : 𝔤 | θ v = -v}
  zero_mem' := by change θ 0 = -0; simp
  add_mem' {u v} hu hv := by
    change θ (u + v) = -(u + v)
    rw [map_add, hu, hv, neg_add]
  smul_mem' c {v} hv := by
    change θ (c • v) = -(c • v)
    rw [map_smul, hv, smul_neg]

/-- The isotropy representation `ad|_𝔭 : 𝔥 →ₗ⁅ℝ⁆ End_ℝ(𝔭)` of a symmetric pair. -/
def isotropyRep (θ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) :
    hSub θ →ₗ⁅ℝ⁆ Module.End ℝ (pSub θ) where
  toFun x :=
    { toFun := fun v => ⟨⁅(x : 𝔤), (v : 𝔤)⁆, by
        change θ ⁅(x : 𝔤), (v : 𝔤)⁆ = -⁅(x : 𝔤), (v : 𝔤)⁆
        rw [θ.map_lie, show θ (x : 𝔤) = (x : 𝔤) from x.2, show θ (v : 𝔤) = -(v : 𝔤) from v.2,
          lie_neg]⟩
      map_add' := fun u v => by ext; simp [lie_add]
      map_smul' := fun c v => by ext; simp [lie_smul] }
  map_add' x y := by ext v; simp [add_lie]
  map_smul' c x := by ext v; simp [smul_lie]
  map_lie' {x y} := by
    ext v
    change ⁅(⁅x, y⁆ : 𝔤), (v : 𝔤)⁆ =
      ⁅(x : 𝔤), ⁅(y : 𝔤), (v : 𝔤)⁆⁆ - ⁅(y : 𝔤), ⁅(x : 𝔤), (v : 𝔤)⁆⁆
    rw [show (⁅x, y⁆ : 𝔤) = ⁅(x : 𝔤), (y : 𝔤)⁆ from rfl, lie_lie]

/-- A symmetric pair `(𝔤, θ)` carries a Wolf-space quaternionic structure via `ρ : 𝔰𝔭(1) →ₗ⁅ℝ⁆ 𝔥`
and complementary subalgebra `𝔨 ≤ 𝔥` when `𝔥 = 𝔨 + ρ(𝔰𝔭(1))`, `[𝔨, ρ(𝔰𝔭(1))] = 0`, and
`𝔰𝔭(1)` acts on `𝔭` as a quaternionic representation (`(ad(ρ q)|_𝔭)² = -normSq(q) • id`). -/
structure WolfPairData (θ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) where
  hθ : ∀ x, θ (θ x) = x
  kSub : LieSubalgebra ℝ (hSub θ)
  sp1Hom : sp1Lie →ₗ⁅ℝ⁆ hSub θ
  comm_k_sp1 : ∀ (x : kSub) (q : sp1Lie), ⁅(x : hSub θ), sp1Hom q⁆ = 0
  span_h : kSub.toSubmodule ⊔ sp1Hom.range.toSubmodule = ⊤
  quat_action : ∀ (q : sp1Lie),
    (isotropyRep θ (sp1Hom q)) ^ 2 = -(q.1.normSq) • (1 : Module.End ℝ (pSub θ))

end SymmetricPair

section GrassmannianModel

/-- Sign matrix `diag(I₄, -Iₘ)` on `Fin 4 ⊕ Fin m`. -/
def blockSign (m : ℕ) : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (-1 : ℝ)))

/-- The Lie algebra `𝔰𝔬(4 + m)` as skew-symmetric matrices on `Fin 4 ⊕ Fin m`. -/
abbrev soLie (m : ℕ) : Type :=
  skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)

/-- Conjugation by `blockSign m` as a Lie algebra involution on `soLie m`. -/
def grassmannInvolution (m : ℕ) : soLie m →ₗ⁅ℝ⁆ soLie m where
  toFun A := ⟨blockSign m * (A : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) * blockSign m, by
    rw [mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule]
    change (blockSign m * (A : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) * blockSign m)ᵀ * 1 =
      1 * -(blockSign m * (A : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) * blockSign m)
    have hA : (A : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ)ᵀ =
        -(A : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) := by
      have h := A.2
      rw [mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule] at h
      simpa [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] using h
    have hS_T : (blockSign m)ᵀ = blockSign m := by simp [blockSign, Matrix.diagonal_transpose]
    simp only [Matrix.transpose_mul, hS_T, hA, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]⟩
  map_add' A B := by
    ext
    simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    ext
    simp
  map_lie' {A B} := by
    apply Subtype.ext
    have hSS : blockSign m * blockSign m = 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · by_cases hij : i = j <;> simp [blockSign, Matrix.one_apply, hij]
      · simp [blockSign]
      · simp [blockSign]
      · by_cases hij : i = j <;> simp [blockSign, Matrix.one_apply, hij]
    let : LieRing (Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℝ) := LieRing.ofAssociativeRing
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    calc
      blockSign m * (↑A * ↑B - ↑B * ↑A) * blockSign m
          = blockSign m * ↑A * (blockSign m * blockSign m) * ↑B * blockSign m -
            blockSign m * ↑B * (blockSign m * blockSign m) * ↑A * blockSign m := by
            rw [hSS]; noncomm_ring
      _ = (blockSign m * ↑A * blockSign m) * (blockSign m * ↑B * blockSign m) -
          (blockSign m * ↑B * blockSign m) * (blockSign m * ↑A * blockSign m) := by
            simp only [Matrix.mul_assoc]

end GrassmannianModel

section ExceptionalDimensions

/-- Real dimensions of the four normed division algebras `ℝ, ℂ, ℍ, 𝕆` indexed by `k ∈ {0, 1, 2, 3}`. -/
def divAlgDim (k : Fin 4) : ℕ := 2 ^ (k : ℕ)

/-- Real dimensions of the derivation algebras `der(ℝ), der(ℂ), der(ℍ), der(𝕆)` (`0, 0, 3, 14`). -/
def derDim : Fin 4 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 3
  | 3 => 14

/-- Tits' magic square Lie algebra dimension formula for `f₄, e₆, e₇, e₈`:
`dim 𝔤_k = dim der(A_k) + 52 + 26 * (dim A_k - 1)`. -/
def titsLieDim (k : Fin 4) : ℕ :=
  derDim k + 52 + 26 * (divAlgDim k - 1)

/-- Dimension of the complementary factor `𝔨_k` in `𝔥_k = 𝔨_k ⊕ 𝔰𝔭(1)`
(`sp(3), su(6), so(12), e_7`). -/
def wolfKDim : Fin 4 → ℕ
  | 0 => 21
  | 1 => 35
  | 2 => 66
  | 3 => 133

/-- Dimension of the oriented real Grassmannian `G^+_{p,q} = SO(p+q)/(SO(p)×SO(q))`. -/
def grassmannDim (p q : ℕ) : ℕ := p * q

end ExceptionalDimensions

theorem main :
    -- (1) General quaternionic structure from the Sp(1) = SU(2) factor of H in G/H
    (∀ {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
        (θ : 𝔤 →ₗ⁅ℝ⁆ 𝔤) (W : WolfPairData θ),
      let J₁ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatI)
      let J₂ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatJ)
      let J₃ : Module.End ℝ (pSub θ) := isotropyRep θ (W.sp1Hom quatK)
      let Q : Submodule ℝ (Module.End ℝ (pSub θ)) := Submodule.span ℝ {J₁, J₂, J₃}
      -- (1a) Quaternion relations on p = T_o(G/H) and left ℍ-module structure
      J₁ ^ 2 = -1 ∧ J₂ ^ 2 = -1 ∧ J₃ ^ 2 = -1 ∧
      J₁ * J₂ = J₃ ∧ J₂ * J₃ = J₁ ∧ J₃ * J₁ = J₂ ∧ J₁ * J₂ * J₃ = -1 ∧
      (∃ _ : Module ℍ[ℝ] (pSub θ),
        ∀ (r : ℝ) (v : pSub θ), (algebraMap ℝ ℍ[ℝ] r) • v = r • v) ∧
      -- (1b) k commutes with J₁, J₂, J₃, and ad(h)|_p normalizes Q = span{J₁, J₂, J₃}
      (∀ x : W.kSub,
        isotropyRep θ (x : hSub θ) * J₁ - J₁ * isotropyRep θ (x : hSub θ) = 0 ∧
        isotropyRep θ (x : hSub θ) * J₂ - J₂ * isotropyRep θ (x : hSub θ) = 0 ∧
        isotropyRep θ (x : hSub θ) * J₃ - J₃ * isotropyRep θ (x : hSub θ) = 0) ∧
      (∀ (x : hSub θ) (T : Module.End ℝ (pSub θ)),
        T ∈ Q → isotropyRep θ x * T - T * isotropyRep θ x ∈ Q)) ∧
    -- (2) Concrete Grassmannian Wolf spaces G^+_{4,m} in so(4+m) (including m ∈ {5, 6, 8, 12})
    (∀ m : ℕ, 1 ≤ m →
      Nonempty (WolfPairData (grassmannInvolution m)) ∧
      Module.finrank ℝ (pSub (grassmannInvolution m)) = 4 * m) ∧
    -- (3) Dimension explanation for F_I^28 ⊂ E_II^40 ⊂ E_VI^64 ⊂ E_IX^112
    ((∀ k : Fin 4,
        let a := divAlgDim k
        let dimH := wolfKDim k + 3
        let dimP := titsLieDim k - dimH
        titsLieDim k = ([52, 78, 133, 248].getD k 0) ∧
        dimH = ([24, 38, 69, 136].getD k 0) ∧
        dimP = ([28, 40, 64, 112].getD k 0) ∧
        dimP = 16 + 12 * a ∧
        dimP = 4 * (4 + 3 * a) ∧
        dimP = grassmannDim 4 (4 + a) + 8 * a ∧
        grassmannDim 4 (4 + a) = ([20, 24, 32, 48].getD k 0)) ∧
      -- Codimensions of F_I ⊂ E_II ⊂ E_VI ⊂ E_IX (12, 24, 48) and G^+_{4,4+a} (4, 8, 16)
      (∀ k : Fin 3,
        let a := 2 ^ (k : ℕ)
        (titsLieDim ⟨k + 1, by omega⟩ - (wolfKDim ⟨k + 1, by omega⟩ + 3)) -
          (titsLieDim ⟨k, by omega⟩ - (wolfKDim ⟨k, by omega⟩ + 3)) = 12 * a ∧
        grassmannDim 4 (4 + 2 * a) - grassmannDim 4 (4 + a) = 4 * a) ∧
      -- Intersections of F_I with Spin_9, Spin_8, Spin_7, G_2
      (grassmannDim 4 5 = 20 ∧ grassmannDim 4 4 = 16 ∧ grassmannDim 4 3 = 12 ∧ 14 - 6 = 8)) := by
  sorry

end OMA.S_mo_250466

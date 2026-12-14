import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace OMA.S_mo_466315

/-- Mazur's `Φ_p` finiteness condition on a profinite group `G`: for every open subgroup `H ≤ G`,
there are only finitely many continuous homomorphisms `H →* ZMod p` (equivalently, the pro-`p`
completion of every open subgroup is topologically finitely generated). -/
def SatisfiesPhiP (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) →
    letI : TopologicalSpace (ZMod p) := ⊥
    Finite {f : H →* ZMod p // Continuous f}

/-- A residual representation `ρbar : G →* GL_n(𝔽_p)` is absolutely irreducible if `n > 0` and
after base change to any field extension `ι : 𝔽_p →+* K`, the induced `K`-linear action of `G` on
`K^n` has no nontrivial proper `G`-invariant `K`-subspace. -/
def IsAbsIrreducible {p n : ℕ} {G : Type*} [Group G]
    (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)) : Prop :=
  0 < n ∧
  ∀ (K : Type) [Field K] (ι : ZMod p →+* K) (W : Submodule K (Fin n → K)),
    (∀ (g : G) (v : Fin n → K), v ∈ W →
      Matrix.mulVec (Matrix.GeneralLinearGroup.map ι (ρbar g) : Matrix (Fin n) (Fin n) K) v ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- A complete local `ℤ_p`-algebra with residue field `𝔽_p`. -/
structure CompleteLocalZpAlg (p : ℕ) [Fact p.Prime] where
  carrier : Type
  [commRing : CommRing carrier]
  [isLocal : IsLocalRing carrier]
  [isComplete : IsAdicComplete (IsLocalRing.maximalIdeal carrier) carrier]
  [algebraZp : Algebra ℤ_[p] carrier]
  res : carrier →+* ZMod p
  ker_res : RingHom.ker res = IsLocalRing.maximalIdeal carrier
  res_algebraMap : ∀ x : ℤ_[p], res (algebraMap ℤ_[p] carrier x) = PadicInt.toZMod x

instance {p : ℕ} [Fact p.Prime] (A : CompleteLocalZpAlg p) : CommRing A.carrier := A.commRing
instance {p : ℕ} [Fact p.Prime] (A : CompleteLocalZpAlg p) : IsLocalRing A.carrier := A.isLocal
instance {p : ℕ} [Fact p.Prime] (A : CompleteLocalZpAlg p) :
    IsAdicComplete (IsLocalRing.maximalIdeal A.carrier) A.carrier := A.isComplete
instance {p : ℕ} [Fact p.Prime] (A : CompleteLocalZpAlg p) : Algebra ℤ_[p] A.carrier := A.algebraZp

/-- A continuous lift of `ρbar : G →* GL_n(𝔽_p)` to a complete local `ℤ_p`-algebra `A`:
a group homomorphism `ρ : G →* GL_n(A)` reducing to `ρbar` modulo `𝔪_A` whose reduction modulo
`𝔪_A^k` is continuous (for the discrete topology) for every `k : ℕ`. -/
structure Lift {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p))
    (A : CompleteLocalZpAlg p) where
  toFun : G →* Matrix.GeneralLinearGroup (Fin n) A.carrier
  lifts : ∀ g : G, Matrix.GeneralLinearGroup.map A.res (toFun g) = ρbar g
  continuous_mod : ∀ k : ℕ,
    letI : TopologicalSpace
      (Matrix.GeneralLinearGroup (Fin n) (A.carrier ⧸ (IsLocalRing.maximalIdeal A.carrier ^ k))) := ⊥
    Continuous (fun g : G =>
      Matrix.GeneralLinearGroup.map
        (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A.carrier ^ k)) (toFun g))

/-- Two lifts of `ρbar` to `A` are strictly equivalent if they are conjugate by an element of
`ker(GL_n(A) → GL_n(𝔽_p))`. -/
def StrictEquiv {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    {ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)} {A : CompleteLocalZpAlg p}
    (ρ₁ ρ₂ : Lift ρbar A) : Prop :=
  ∃ M : Matrix.GeneralLinearGroup (Fin n) A.carrier,
    Matrix.GeneralLinearGroup.map A.res M = 1 ∧
    ∀ g : G, ρ₂.toFun g = M * ρ₁.toFun g * M⁻¹

/-- The set of deformations of `ρbar` to `A` (strict equivalence classes of continuous lifts). -/
def Deformation {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p))
    (A : CompleteLocalZpAlg p) : Type _ :=
  Quot (@StrictEquiv p n _ G _ _ ρbar A)

/-- The canonical `CompleteLocalZpAlg p` structure on `ℤ_p`. -/
noncomputable def zpAlg (p : ℕ) [Fact p.Prime] : CompleteLocalZpAlg p where
  carrier := ℤ_[p]
  res := PadicInt.toZMod
  ker_res := PadicInt.ker_toZMod
  res_algebraMap _ := rfl

/-- `ℤ_p` is the universal deformation ring of `ρbar`: there exists a universal continuous lift
`ρuniv` to `ℤ_p` such that for every complete local `ℤ_p`-algebra `A` with residue field `𝔽_p`,
pushing forward `ρuniv` along `ℤ_p`-algebra homomorphisms `f : ℤ_p →ₐ[ℤ_p] A` gives a bijection
from `ℤ_p →ₐ[ℤ_p] A` to `Deformation ρbar A`. -/
def HasUniversalDeformationRingZp {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)) : Prop :=
  ∃ ρuniv : Lift ρbar (zpAlg p),
    ∀ A : CompleteLocalZpAlg p,
      Function.Bijective (fun f : ℤ_[p] →ₐ[ℤ_[p]] A.carrier =>
        (Quot.mk (@StrictEquiv p n _ G _ _ ρbar A)
          { toFun := (Matrix.GeneralLinearGroup.map f.toRingHom).comp ρuniv.toFun
            lifts := fun g => by
              change Matrix.GeneralLinearGroup.map A.res
                (Matrix.GeneralLinearGroup.map f.toRingHom (ρuniv.toFun g)) = ρbar g
              have hcomp : A.res.comp f.toRingHom = PadicInt.toZMod := by
                ext x
                change A.res (f x) = PadicInt.toZMod x
                have hf : f x = algebraMap ℤ_[p] A.carrier x := f.commutes x
                rw [hf, A.res_algebraMap]
              have hmap : Matrix.GeneralLinearGroup.map A.res
                  (Matrix.GeneralLinearGroup.map f.toRingHom (ρuniv.toFun g)) =
                  Matrix.GeneralLinearGroup.map (A.res.comp f.toRingHom) (ρuniv.toFun g) := by
                ext i j
                rfl
              rw [hmap, hcomp]
              exact ρuniv.lifts g
            continuous_mod := fun k => by
              have hle : Ideal.map f.toRingHom (IsLocalRing.maximalIdeal ℤ_[p] ^ k) ≤
                  IsLocalRing.maximalIdeal A.carrier ^ k := by
                rw [Ideal.map_pow]
                apply Ideal.pow_right_mono
                rw [Ideal.map_le_iff_le_comap]
                intro x hx
                rw [Ideal.mem_comap, ← A.ker_res, RingHom.mem_ker]
                change A.res (f x) = 0
                have hf : f x = algebraMap ℤ_[p] A.carrier x := f.commutes x
                rw [hf, A.res_algebraMap, ← RingHom.mem_ker, PadicInt.ker_toZMod]
                exact hx
              let qmap : (ℤ_[p] ⧸ (IsLocalRing.maximalIdeal ℤ_[p] ^ k)) →+*
                  (A.carrier ⧸ (IsLocalRing.maximalIdeal A.carrier ^ k)) :=
                Ideal.quotientMap (IsLocalRing.maximalIdeal A.carrier ^ k) f.toRingHom
                  (Ideal.map_le_iff_le_comap.mp hle)
              let _ : TopologicalSpace
                (Matrix.GeneralLinearGroup (Fin n)
                  (ℤ_[p] ⧸ (IsLocalRing.maximalIdeal ℤ_[p] ^ k))) := ⊥
              let _ : TopologicalSpace
                (Matrix.GeneralLinearGroup (Fin n)
                  (A.carrier ⧸ (IsLocalRing.maximalIdeal A.carrier ^ k))) := ⊥
              have hfac :
                  (fun g : G => Matrix.GeneralLinearGroup.map
                    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A.carrier ^ k))
                    ((Matrix.GeneralLinearGroup.map f.toRingHom).comp ρuniv.toFun g)) =
                  (fun M => Matrix.GeneralLinearGroup.map qmap M) ∘
                  (fun g : G => Matrix.GeneralLinearGroup.map
                    (Ideal.Quotient.mk (IsLocalRing.maximalIdeal ℤ_[p] ^ k))
                    (ρuniv.toFun g)) := by
                funext g
                ext i j
                rfl
              rw [hfac]
              have hq : Continuous (fun M : Matrix.GeneralLinearGroup (Fin n)
                  (ℤ_[p] ⧸ (IsLocalRing.maximalIdeal ℤ_[p] ^ k)) =>
                  Matrix.GeneralLinearGroup.map qmap M) :=
                continuous_def.mpr fun _ _ => trivial
              exact hq.comp (ρuniv.continuous_mod k) } : Deformation ρbar A))

/-- The adjoint action of `G` on `M_n(𝔽_p)` via `ρbar`: `g · X = ρbar(g) * X * ρbar(g)⁻¹`. -/
noncomputable def adAction {p n : ℕ} {G : Type*} [Group G]
    (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p))
    (g : G) (X : Matrix (Fin n) (Fin n) (ZMod p)) : Matrix (Fin n) (Fin n) (ZMod p) :=
  (ρbar g : Matrix (Fin n) (Fin n) (ZMod p)) * X *
    ((ρbar g)⁻¹ : Matrix (Fin n) (Fin n) (ZMod p))

/-- `H^1(G, ad(ρbar)) = 0`: every continuous 1-cocycle `G → M_n(𝔽_p)` is a 1-coboundary. -/
def H1Vanishes {p n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)) : Prop :=
  letI : TopologicalSpace (Matrix (Fin n) (Fin n) (ZMod p)) := ⊥
  ∀ f : G → Matrix (Fin n) (Fin n) (ZMod p),
    Continuous f →
    (∀ g₁ g₂ : G, f (g₁ * g₂) = f g₁ + adAction ρbar g₁ (f g₂)) →
    ∃ X : Matrix (Fin n) (Fin n) (ZMod p), ∀ g : G, f g = adAction ρbar g X - X

/-- `H^2(G, ad(ρbar)) ≠ 0`: there exists a continuous 2-cocycle `G × G → M_n(𝔽_p)` that is not a
continuous 2-coboundary. -/
def H2Nonzero {p n : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)) : Prop :=
  letI : TopologicalSpace (Matrix (Fin n) (Fin n) (ZMod p)) := ⊥
  ∃ c : G × G → Matrix (Fin n) (Fin n) (ZMod p),
    Continuous c ∧
    (∀ g₁ g₂ g₃ : G,
      adAction ρbar g₁ (c (g₂, g₃)) - c (g₁ * g₂, g₃) + c (g₁, g₂ * g₃) - c (g₁, g₂) = 0) ∧
    ¬ ∃ b : G → Matrix (Fin n) (Fin n) (ZMod p),
      Continuous b ∧
      ∀ g₁ g₂ : G, c (g₁, g₂) = adAction ρbar g₁ (b g₂) - b (g₁ * g₂) + b g₁

/-- Negative answer to MathOverflow 466315: there exist a prime `p`, a profinite group `G`
satisfying Mazur's `Φ_p` finiteness condition, and a continuous absolutely irreducible residual
representation `ρbar : G →* GL_n(𝔽_p)` whose universal deformation ring is `R_{ρbar} = ℤ_p`
(with `h^1(G, ad(ρbar)) = 0`, so `R_{ρbar} = ℤ_p[[X_1, ..., X_h]]` with `J = 0`), yet
`H^2(G, ad(ρbar)) ≠ 0` (so `h^2(G, ad(ρbar)) > 0`). -/
theorem main :
    ∃ (p : ℕ) (_ : Fact p.Prime) (G : Type)
      (_ : Group G) (_ : TopologicalSpace G)
      (_ : IsTopologicalGroup G) (_ : CompactSpace G)
      (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (n : ℕ) (ρbar : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)),
      SatisfiesPhiP p G ∧
      (letI : TopologicalSpace (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) := ⊥
       Continuous ρbar) ∧
      IsAbsIrreducible ρbar ∧
      HasUniversalDeformationRingZp ρbar ∧
      H1Vanishes ρbar ∧
      H2Nonzero ρbar := by
  sorry

end OMA.S_mo_466315

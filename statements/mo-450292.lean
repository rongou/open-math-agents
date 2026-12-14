import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# What classifies deformations of group schemes (or Hopf algebras)?
(MathOverflow 450292)

We formalize the **Gerstenhaber-Schack bialgebra deformation cohomology** `H²_GS(H)` and
its exact classification of first-order bialgebra (and affine group scheme / Hopf algebra)
deformations over dual numbers `R[ε]/(ε²)`:
1. **Gerstenhaber-Schack Complex (`D¹_GS` and `D²_GS`)**: On any `R`-bialgebra `H`, the
   infinitesimal gauge differential `D¹_GS = (d_H^{1,1}, d_C^{1,1})` and obstruction
   differential `D²_GS = (d_H^{2,1}, d_C^{2,1} + d_H^{1,2}, d_C^{1,2})` satisfy
   `D²_GS ∘ D¹_GS = 0`, defining the second Gerstenhaber-Schack cohomology `H²_GS(H)`.
2. **Exact Classification of First-Order Deformations**: A pair `(μ₁, Δ₁)` defines an
   associative, coassociative, compatible bialgebra structure `(m + ε μ₁, Δ + ε Δ₁)` on
   `H[ε]/(ε²)` if and only if `(μ₁, Δ₁) ∈ ker(D²_GS)`.
3. **Exact Classification of Gauge Equivalence**: Two first-order deformations `(μ₁, Δ₁)`
   and `(μ₁', Δ₁')` are equivalent via a dual-number bialgebra automorphism `id + ε f` if
   and only if `(μ₁' - μ₁, Δ₁' - Δ₁) ∈ range(D¹_GS)`, yielding a canonical bijection
   between gauge-equivalence classes of first-order deformations and `H²_GS(H)`.
4. **Non-Trivial Coalgebra Deformation with Undeformed Algebra**: For every nontrivial
   commutative ring `R`, there exists an `R`-bialgebra `H` (e.g. a 4-dimensional
   cocommutative bialgebra on `R⁴`) admitting a non-trivial first-order bialgebra deformation
   `(0, Δ₁)` with zero algebra deformation (`μ₁ = 0`) that is not gauge-trivial
   (`[(0, Δ₁)] ≠ 0 ∈ H²_GS(H)`).
-/

namespace OMA.S_mo_450292

open scoped TensorProduct

/-- Tensor-product bilinear multiplication `(a ⊗ₜ b, c ⊗ₜ d) ↦ m₁ a c ⊗ₜ m₂ b d`. -/
def tensorMul {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (m₁ m₂ : M →ₗ[R] M →ₗ[R] M) :
    (M ⊗[R] M) →ₗ[R] (M ⊗[R] M) →ₗ[R] (M ⊗[R] M) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun b =>
            TensorProduct.lift
              { toFun := fun c =>
                  { toFun := fun d => m₁ a c ⊗ₜ[R] m₂ b d
                    map_add' := fun d₁ d₂ => by rw [map_add, TensorProduct.tmul_add]
                    map_smul' := fun r d => by rw [map_smul, TensorProduct.tmul_smul]; rfl }
                map_add' := fun c₁ c₂ => by
                  ext d; simp [map_add, TensorProduct.add_tmul]
                map_smul' := fun r c => by
                  ext d; simp [map_smul, TensorProduct.smul_tmul'] }
          map_add' := fun b₁ b₂ => by
            apply TensorProduct.ext'; intro c d
            simp [map_add, TensorProduct.tmul_add]
          map_smul' := fun r b => by
            apply TensorProduct.ext'; intro c d
            simp [map_smul, TensorProduct.tmul_smul] }
      map_add' := fun a₁ a₂ => by
        apply LinearMap.ext; intro b; apply TensorProduct.ext'; intro c d
        simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun r a => by
        apply LinearMap.ext; intro b; apply TensorProduct.ext'; intro c d
        simp [map_smul, TensorProduct.smul_tmul'] }

/-- An `R`-bialgebra structure on an `R`-module `M`. -/
structure BialgebraR (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] where
  mul : M →ₗ[R] M →ₗ[R] M
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  comul : M →ₗ[R] (M ⊗[R] M)
  comul_coassoc : ∀ x : M,
    TensorProduct.assoc R M M M (TensorProduct.map comul LinearMap.id (comul x)) =
      TensorProduct.map LinearMap.id comul (comul x)
  bialg_compat : ∀ x y : M, comul (mul x y) = tensorMul mul mul (comul x) (comul y)

/-- Dual-number first-order bialgebra deformation `(m + ε μ₁, Δ + ε Δ₁)` on `M[ε]/(ε²) = M × M`,
expressed directly by the three dual-number bialgebra axioms (associativity of `m_ε`,
coassociativity of `Δ_ε`, and multiplicativity of `Δ_ε` with respect to `m_ε`). -/
def IsFirstOrderBialgDef {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M)
    (μ₁ : M →ₗ[R] M →ₗ[R] M) (Δ₁ : M →ₗ[R] (M ⊗[R] M)) : Prop :=
  let mε : (M × M) → (M × M) → (M × M) := fun x y =>
    (H.mul x.1 y.1, H.mul x.1 y.2 + H.mul x.2 y.1 + μ₁ x.1 y.1)
  let Δε : (M × M) → (M ⊗[R] M) × (M ⊗[R] M) := fun x =>
    (H.comul x.1, H.comul x.2 + Δ₁ x.1)
  (∀ x y z : M × M, mε (mε x y) z = mε x (mε y z)) ∧
  (∀ x : M × M,
    (TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id (Δε x).1),
     TensorProduct.assoc R M M M
       (TensorProduct.map H.comul LinearMap.id (Δε x).2 +
         TensorProduct.map Δ₁ LinearMap.id (Δε x).1)) =
    (TensorProduct.map LinearMap.id H.comul (Δε x).1,
     TensorProduct.map LinearMap.id H.comul (Δε x).2 +
       TensorProduct.map LinearMap.id Δ₁ (Δε x).1)) ∧
  (∀ x y : M × M,
    Δε (mε x y) =
    (tensorMul H.mul H.mul (Δε x).1 (Δε y).1,
     tensorMul H.mul H.mul (Δε x).1 (Δε y).2 +
       tensorMul H.mul H.mul (Δε x).2 (Δε y).1 +
       tensorMul μ₁ H.mul (Δε x).1 (Δε y).1 +
       tensorMul H.mul μ₁ (Δε x).1 (Δε y).1))

/-- Two first-order bialgebra deformations `(μ₁, Δ₁)` and `(μ₁', Δ₁')` are gauge-equivalent
if there exists a dual-number automorphism `Φ_f(x₀, x₁) = (x₀, x₁ + f x₀)` intertwining
their deformed multiplications and comultiplications. -/
def AreGaugeEquiv {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M)
    (d d' : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) : Prop :=
  let mε : (M × M) → (M × M) → (M × M) := fun x y =>
    (H.mul x.1 y.1, H.mul x.1 y.2 + H.mul x.2 y.1 + d.1 x.1 y.1)
  let mε' : (M × M) → (M × M) → (M × M) := fun x y =>
    (H.mul x.1 y.1, H.mul x.1 y.2 + H.mul x.2 y.1 + d'.1 x.1 y.1)
  let Δε : (M × M) → (M ⊗[R] M) × (M ⊗[R] M) := fun x =>
    (H.comul x.1, H.comul x.2 + d.2 x.1)
  let Δε' : (M × M) → (M ⊗[R] M) × (M ⊗[R] M) := fun x =>
    (H.comul x.1, H.comul x.2 + d'.2 x.1)
  ∃ f : M →ₗ[R] M,
    let Φ : M × M → M × M := fun x => (x.1, x.2 + f x.1)
    (∀ x y : M × M, Φ (mε x y) = mε' (Φ x) (Φ y)) ∧
    (∀ x : M × M,
      ((Δε x).1, (Δε x).2 + TensorProduct.map f LinearMap.id (Δε x).1 +
        TensorProduct.map LinearMap.id f (Δε x).1) = Δε' (Φ x))

/-- Gerstenhaber-Schack degree-1 differential `D¹_GS : End_R(M) → C²_GS(H)`. -/
def gsDiff1 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) :
    (M →ₗ[R] M) →ₗ[R] ((M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) :=
  LinearMap.prod
    { toFun := fun f =>
        { toFun := fun x =>
            { toFun := fun y => f (H.mul x y) - H.mul x (f y) - H.mul (f x) y
              map_add' := fun y₁ y₂ => by simp only [map_add]; abel
              map_smul' := fun r y => by
                simp only [map_smul, RingHom.id_apply, smul_sub] }
          map_add' := fun x₁ x₂ => by
            ext y
            dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [LinearMap.add_apply, map_add]; abel
          map_smul' := fun r x => by
            ext y
            dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun f g => by
        ext x y
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [LinearMap.add_apply, map_add]; abel
      map_smul' := fun r f => by
        ext x y
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_sub] }
    { toFun := fun f =>
        (TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f).comp H.comul -
          H.comul.comp f
      map_add' := fun f g => by
        ext x
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
          TensorProduct.map_add_left, TensorProduct.map_add_right]
        abel
      map_smul' := fun r f => by
        ext x
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, map_smul, RingHom.id_apply,
          TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_sub, smul_add] }

/-- Hochschild `(3,1)` component of `D²_GS`. -/
def hochschildDiff2 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) :
    (M →ₗ[R] M →ₗ[R] M) →ₗ[R] (M →ₗ[R] M →ₗ[R] M →ₗ[R] M) where
  toFun μ₁ :=
    { toFun := fun x =>
        { toFun := fun y =>
            { toFun := fun z =>
                H.mul x (μ₁ y z) - μ₁ (H.mul x y) z + μ₁ x (H.mul y z) - H.mul (μ₁ x y) z
              map_add' := fun z₁ z₂ => by simp only [map_add]; abel
              map_smul' := fun r z => by
                simp only [map_smul, RingHom.id_apply, smul_add, smul_sub] }
          map_add' := fun y₁ y₂ => by
            ext z
            dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [LinearMap.add_apply, map_add]
            abel
          map_smul' := fun r y => by
            ext z
            dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
            simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_sub] }
      map_add' := fun x₁ x₂ => by
        ext y z
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [LinearMap.add_apply, map_add]
        abel
      map_smul' := fun r x => by
        ext y z
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_sub] }
  map_add' μ₁ μ₂ := by
    ext x y z
    dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [LinearMap.add_apply, map_add]
    abel
  map_smul' r μ₁ := by
    ext x y z
    dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_sub]

/-- Mixed `(2,2)` bialgebra-compatibility component of `D²_GS`. -/
def mixedDiff2 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) :
    ((M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) →ₗ[R] (M →ₗ[R] M →ₗ[R] (M ⊗[R] M)) where
  toFun d :=
    { toFun := fun x =>
        { toFun := fun y =>
            H.comul (d.1 x y) + d.2 (H.mul x y) -
              tensorMul H.mul H.mul (H.comul x) (d.2 y) -
              tensorMul H.mul H.mul (d.2 x) (H.comul y) -
              tensorMul d.1 H.mul (H.comul x) (H.comul y) -
              tensorMul H.mul d.1 (H.comul x) (H.comul y)
          map_add' := fun y₁ y₂ => by simp only [map_add]; abel
          map_smul' := fun r y => by
            simp only [map_smul, RingHom.id_apply, smul_add, smul_sub] }
      map_add' := fun x₁ x₂ => by
        ext y
        dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [LinearMap.add_apply, map_add]
        abel
      map_smul' := fun r x => by
        ext y
        dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [LinearMap.smul_apply, map_smul, RingHom.id_apply, smul_add, smul_sub] }
  map_add' d₁ d₂ := by
    ext x y
    have hL : ∀ u v : M ⊗[R] M,
        tensorMul (d₁.1 + d₂.1) H.mul u v =
          tensorMul d₁.1 H.mul u v + tensorMul d₂.1 H.mul u v := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul c e =>
          change (d₁.1 a c + d₂.1 a c) ⊗ₜ[R] H.mul b e =
            d₁.1 a c ⊗ₜ[R] H.mul b e + d₂.1 a c ⊗ₜ[R] H.mul b e
          exact TensorProduct.add_tmul _ _ _
        | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel
      | add w₁ w₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; abel
    have hR : ∀ u v : M ⊗[R] M,
        tensorMul H.mul (d₁.1 + d₂.1) u v =
          tensorMul H.mul d₁.1 u v + tensorMul H.mul d₂.1 u v := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul c e =>
          change H.mul a c ⊗ₜ[R] (d₁.1 b e + d₂.1 b e) =
            H.mul a c ⊗ₜ[R] d₁.1 b e + H.mul a c ⊗ₜ[R] d₂.1 b e
          exact TensorProduct.tmul_add _ _ _
        | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel
      | add w₁ w₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; abel
    dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, hL, hR]
    abel
  map_smul' r d := by
    ext x y
    have hL : ∀ u v : M ⊗[R] M,
        tensorMul (r • d.1) H.mul u v = r • tensorMul d.1 H.mul u v := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul c e =>
          change (r • d.1 a c) ⊗ₜ[R] H.mul b e = r • (d.1 a c ⊗ₜ[R] H.mul b e)
          exact TensorProduct.smul_tmul' _ _ _
        | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, smul_add]
      | add w₁ w₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, smul_add]
    have hR : ∀ u v : M ⊗[R] M,
        tensorMul H.mul (r • d.1) u v = r • tensorMul H.mul d.1 u v := by
      intro u v
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        induction v using TensorProduct.induction_on with
        | zero => simp
        | tmul c e =>
          change H.mul a c ⊗ₜ[R] (r • d.1 b e) = r • (H.mul a c ⊗ₜ[R] d.1 b e)
          exact TensorProduct.tmul_smul _ _ _
        | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, smul_add]
      | add w₁ w₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, smul_add]
    dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, hL, hR,
      smul_sub, smul_add, RingHom.id_apply]

/-- Cartier / coHochschild `(1,3)` component of `D²_GS`. -/
def cartierDiff2 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) :
    (M →ₗ[R] (M ⊗[R] M)) →ₗ[R] (M →ₗ[R] (M ⊗[R] (M ⊗[R] M))) where
  toFun Δ₁ :=
    (TensorProduct.assoc R M M M).toLinearMap.comp
      ((TensorProduct.map H.comul LinearMap.id).comp Δ₁ +
        (TensorProduct.map Δ₁ LinearMap.id).comp H.comul) -
    ((TensorProduct.map LinearMap.id H.comul).comp Δ₁ +
      (TensorProduct.map LinearMap.id Δ₁).comp H.comul)
  map_add' Δ₁ Δ₂ := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add,
      TensorProduct.map_add_left, TensorProduct.map_add_right]
    abel
  map_smul' r Δ₁ := by
    ext x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul, RingHom.id_apply,
      TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_sub, smul_add]
    rw [← smul_add, map_smul]

/-- Gerstenhaber-Schack degree-2 differential `D²_GS : C²_GS(H) → C³_GS(H)`. -/
def gsDiff2 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) :
    ((M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) →ₗ[R]
      ((M →ₗ[R] M →ₗ[R] M →ₗ[R] M) ×
       (M →ₗ[R] M →ₗ[R] (M ⊗[R] M)) ×
       (M →ₗ[R] (M ⊗[R] (M ⊗[R] M)))) :=
  LinearMap.prod
    ((hochschildDiff2 H).comp (LinearMap.fst R _ _))
    (LinearMap.prod (mixedDiff2 H) ((cartierDiff2 H).comp (LinearMap.snd R _ _)))

/-- The second Gerstenhaber-Schack cohomology module `H²_GS(H) = ker(D²_GS) / im(D¹_GS)`,
realized as the submodule `im(ker(D²_GS) → C²_GS(H) ⧸ im(D¹_GS))`. -/
def GSCohomology2 {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (H : BialgebraR R M) :
    Submodule R (((M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) ⧸ LinearMap.range (gsDiff1 H)) :=
  (LinearMap.ker (gsDiff2 H)).map (LinearMap.range (gsDiff1 H)).mkQ

/-- Main theorem for MO 450292 (Gerstenhaber-Schack Classification of Bialgebra Deformations):
1. `D²_GS ∘ D¹_GS = 0` for every `R`-bialgebra `H`.
2. Exact cocycle characterization: `IsFirstOrderBialgDef H μ₁ Δ₁ ↔ (μ₁, Δ₁) ∈ ker(gsDiff2 H)`.
3. Exact coboundary characterization: `AreGaugeEquiv H d d' ↔ d' - d ∈ range(gsDiff1 H)`,
   inducing a canonical bijection between `GSCohomology2 H` and gauge-equivalence classes
   of first-order bialgebra deformations.
4. Explicit non-triviality witness: for every nontrivial commutative ring `R`, there exists
   an `R`-bialgebra `H` admitting a first-order bialgebra deformation `(0, Δ₁)`
   with undeformed algebra (`μ₁ = 0`) that is not gauge-equivalent to `(0, 0)`. -/
theorem main :
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (H : BialgebraR R M)
      (f : M →ₗ[R] M), gsDiff2 H (gsDiff1 H f) = 0) ∧
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (H : BialgebraR R M)
      (μ₁ : M →ₗ[R] M →ₗ[R] M) (Δ₁ : M →ₗ[R] (M ⊗[R] M)),
      IsFirstOrderBialgDef H μ₁ Δ₁ ↔ (μ₁, Δ₁) ∈ LinearMap.ker (gsDiff2 H)) ∧
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (H : BialgebraR R M)
      (d d' : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))),
      AreGaugeEquiv H d d' ↔ d' - d ∈ LinearMap.range (gsDiff1 H)) ∧
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (H : BialgebraR R M)
      (d d' : LinearMap.ker (gsDiff2 H)),
      (⟨(LinearMap.range (gsDiff1 H)).mkQ d.1, Submodule.mem_map_of_mem d.2⟩ : GSCohomology2 H) =
        ⟨(LinearMap.range (gsDiff1 H)).mkQ d'.1, Submodule.mem_map_of_mem d'.2⟩ ↔
        AreGaugeEquiv H d.1 d'.1) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (H : BialgebraR R M)
        (Δ₁ : M →ₗ[R] (M ⊗[R] M)),
        IsFirstOrderBialgDef H 0 Δ₁ ∧
        ¬ AreGaugeEquiv H (0, 0) (0, Δ₁)) := by
  sorry

end OMA.S_mo_450292

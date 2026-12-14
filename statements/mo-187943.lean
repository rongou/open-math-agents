import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Additivity of simplicial volume
(MathOverflow 187943)

We formalize the homological `ℓ¹`-seminorm (Gromov's simplicial volume), bounded cohomology
duality, and both inequalities yielding exact additivity of simplicial volume under gluing
along amenable (e.g. torus) boundary components:
1. **Seminorm, Functoriality & Torus Vanishing**: On any seminormed real chain complex `C`,
   `simplicialNorm C i` is a non-negative seminorm on `H_i(C)`, non-increasing under norm-1
   chain maps, and vanishes on any class admitting a norm-1 self-map of degree `|d| > 1`
   (such as tori `T^n`).
2. **Gromov Duality Lower Bound**: Any `ℓ∞`-bounded cocycle `φ` of norm `≤ K` satisfies
   `|φ z| ≤ K * simplicialNorm C (i + 1) [z]`.
3. **Gluing Additivity (Thurston `≤` + Gromov-BBFIPP `≥`)**: Subadditivity from `ε`-small
   boundary matching, superadditivity from gluing norm-`≤ 1` relative bounded cocycles,
   and exact additivity `‖[M₁ ∪_T M₂]‖₁ = ‖[M₁, ∂M₁]‖₁ + ‖[M₂, ∂M₂]‖₁`.
4. **Unconditional `ℓ¹`-Direct Sum Additivity & Non-Triviality Witnesses**: Exact additivity
   on `directSumL1 C₁ C₂`, plus explicit witnesses of positive simplicial volume (`= 1`) and
   non-zero degree-`2` self-map vanishing (`= 0`).
-/

namespace OMA.S_mo_187943

/-- A non-negatively graded real chain complex equipped with an `ℓ¹`-type seminorm on each
chain group. -/
structure SeminormedChainComplex where
  obj : ℕ → Type
  addCommGroup : ∀ i, AddCommGroup (obj i)
  module : ∀ i, @Module ℝ (obj i) _ (addCommGroup i).toAddCommMonoid
  d : ∀ i, @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) (obj (i + 1)) (obj i)
      (addCommGroup (i + 1)).toAddCommMonoid (addCommGroup i).toAddCommMonoid
      (module (i + 1)) (module i)
  d_sq : ∀ i x, d i (d (i + 1) x) = 0
  norm : ∀ i, obj i → ℝ
  norm_nonneg : ∀ i x, 0 ≤ norm i x
  norm_zero : ∀ i,
    letI := addCommGroup i
    norm i 0 = 0
  norm_add_le : ∀ i x y,
    letI := addCommGroup i
    norm i (x + y) ≤ norm i x + norm i y
  norm_smul : ∀ i (r : ℝ) x,
    letI := addCommGroup i; letI := module i
    norm i (r • x) = |r| * norm i x

/-- The `i`-th real homology vector space `H_i(C)` of a seminormed chain complex `C`. -/
abbrev Homology (C : SeminormedChainComplex) : ℕ → Type
  | 0 =>
      letI := C.addCommGroup 0; letI := C.module 0
      letI := C.addCommGroup 1; letI := C.module 1
      C.obj 0 ⧸ LinearMap.range (C.d 0)
  | i + 1 =>
      letI := C.addCommGroup i; letI := C.module i
      letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
      letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
      ↥(LinearMap.ker (C.d i)) ⧸
        (LinearMap.range (C.d (i + 1))).comap (LinearMap.ker (C.d i)).subtype

/-- The `ℓ¹`-seminorm (simplicial volume) on homology `H_i(C)`: infimum of `C.norm i`
over all cycle representatives of a homology class `α`. -/
noncomputable def simplicialNorm (C : SeminormedChainComplex) :
    (i : ℕ) → Homology C i → ℝ
  | 0, α =>
      letI := C.addCommGroup 0; letI := C.module 0
      letI := C.addCommGroup 1; letI := C.module 1
      sInf {r : ℝ | ∃ z : C.obj 0, Submodule.Quotient.mk z = α ∧ r = C.norm 0 z}
  | i + 1, α =>
      letI := C.addCommGroup i; letI := C.module i
      letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
      letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
      sInf {r : ℝ | ∃ z : LinearMap.ker (C.d i),
        Submodule.Quotient.mk z = α ∧ r = C.norm (i + 1) z.1}

/-- The relative `ℓ¹`-seminorm of a relative cycle `z ∈ C_{n+1}` modulo a boundary chain
submodule `S ≤ C_{n+1}`: infimum of `C.norm (n + 1) (z + d_{n+1} b + c)` over `b ∈ C_{n+2}`
and `c ∈ S`. -/
noncomputable def relSimplicialNorm (C : SeminormedChainComplex) (n : ℕ)
    (S : letI := C.addCommGroup (n + 1); letI := C.module (n + 1); Submodule ℝ (C.obj (n + 1)))
    (z : C.obj (n + 1)) : ℝ :=
  letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
  letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
  sInf {r : ℝ | ∃ (b : C.obj (n + 2)) (c : C.obj (n + 1)),
    c ∈ S ∧ r = C.norm (n + 1) (z + C.d (n + 1) b + c)}

/-- A norm-non-increasing (`‖f(x)‖ ≤ ‖x‖`) chain map between seminormed chain complexes. -/
structure NormOneChainMap (C D : SeminormedChainComplex) where
  map : ∀ i,
    letI := C.addCommGroup i; letI := C.module i
    letI := D.addCommGroup i; letI := D.module i
    C.obj i →ₗ[ℝ] D.obj i
  comm : ∀ i x, D.d i (map (i + 1) x) = map i (C.d i x)
  norm_le : ∀ i x, D.norm i (map i x) ≤ C.norm i x

/-- The `ℝ`-linear map `H_i(C) →ₗ[ℝ] H_i(D)` induced on homology by a chain map. -/
def inducedHomology {C D : SeminormedChainComplex} (f : NormOneChainMap C D) :
    ∀ i : ℕ,
      match i with
      | 0 =>
        letI := C.addCommGroup 0; letI := C.module 0
        letI := C.addCommGroup 1; letI := C.module 1
        letI := D.addCommGroup 0; letI := D.module 0
        letI := D.addCommGroup 1; letI := D.module 1
        Homology C 0 →ₗ[ℝ] Homology D 0
      | i + 1 =>
        letI := C.addCommGroup i; letI := C.module i
        letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
        letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
        letI := D.addCommGroup i; letI := D.module i
        letI := D.addCommGroup (i + 1); letI := D.module (i + 1)
        letI := D.addCommGroup (i + 2); letI := D.module (i + 2)
        Homology C (i + 1) →ₗ[ℝ] Homology D (i + 1)
  | 0 =>
      letI := C.addCommGroup 0; letI := C.module 0
      letI := C.addCommGroup 1; letI := C.module 1
      letI := D.addCommGroup 0; letI := D.module 0
      letI := D.addCommGroup 1; letI := D.module 1
      (LinearMap.range (C.d 0)).liftQ
        ((LinearMap.range (D.d 0)).mkQ.comp (f.map 0)) (by
          rintro _ ⟨x, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨f.map 1 x, f.comm 0 x⟩)
  | i + 1 =>
      letI := C.addCommGroup i; letI := C.module i
      letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
      letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
      letI := D.addCommGroup i; letI := D.module i
      letI := D.addCommGroup (i + 1); letI := D.module (i + 1)
      letI := D.addCommGroup (i + 2); letI := D.module (i + 2)
      let fZ : LinearMap.ker (C.d i) →ₗ[ℝ] LinearMap.ker (D.d i) :=
        LinearMap.codRestrict (LinearMap.ker (D.d i))
          ((f.map (i + 1)).comp (LinearMap.ker (C.d i)).subtype) (by
            intro z
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
              f.comm i z.1, LinearMap.mem_ker.mp z.2, map_zero])
      ((LinearMap.range (C.d (i + 1))).comap (LinearMap.ker (C.d i)).subtype).liftQ
        (((LinearMap.range (D.d (i + 1))).comap (LinearMap.ker (D.d i)).subtype).mkQ.comp fZ) (by
          rintro z ⟨b, hb⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          refine ⟨f.map (i + 2) b, ?_⟩
          change D.d (i + 1) (f.map (i + 2) b) = f.map (i + 1) z.1
          rw [f.comm (i + 1) b, hb]
          rfl)

/-- An `ℓ∞`-bounded cocycle of degree `n + 1` on `C` with operator norm bounded by `K`. -/
structure BoundedCocycle (C : SeminormedChainComplex) (n : ℕ) (K : ℝ) where
  val :
    letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
    C.obj (n + 1) →ₗ[ℝ] ℝ
  cocycle : ∀ b : C.obj (n + 2), val (C.d (n + 1) b) = 0
  bound : ∀ x : C.obj (n + 1), |val x| ≤ K * C.norm (n + 1) x

/-- The `ℓ¹`-direct sum of two seminormed chain complexes: `‖(x, y)‖₁ = ‖x‖₁ + ‖y‖₁`. -/
abbrev directSumL1 (C₁ C₂ : SeminormedChainComplex) : SeminormedChainComplex where
  obj i := C₁.obj i × C₂.obj i
  addCommGroup i :=
    letI := C₁.addCommGroup i; letI := C₂.addCommGroup i
    inferInstance
  module i :=
    letI := C₁.addCommGroup i; letI := C₁.module i
    letI := C₂.addCommGroup i; letI := C₂.module i
    inferInstance
  d i :=
    letI := C₁.addCommGroup i; letI := C₁.module i
    letI := C₁.addCommGroup (i + 1); letI := C₁.module (i + 1)
    letI := C₂.addCommGroup i; letI := C₂.module i
    letI := C₂.addCommGroup (i + 1); letI := C₂.module (i + 1)
    LinearMap.prodMap (C₁.d i) (C₂.d i)
  d_sq i p := Prod.ext (C₁.d_sq i p.1) (C₂.d_sq i p.2)
  norm i p := C₁.norm i p.1 + C₂.norm i p.2
  norm_nonneg i p := add_nonneg (C₁.norm_nonneg i p.1) (C₂.norm_nonneg i p.2)
  norm_zero i := by
    let _ := C₁.addCommGroup i; let _ := C₂.addCommGroup i
    change C₁.norm i 0 + C₂.norm i 0 = 0
    rw [C₁.norm_zero i, C₂.norm_zero i, add_zero]
  norm_add_le i p q := by
    let _ := C₁.addCommGroup i; let _ := C₂.addCommGroup i
    change C₁.norm i (p.1 + q.1) + C₂.norm i (p.2 + q.2) ≤
      (C₁.norm i p.1 + C₂.norm i p.2) + (C₁.norm i q.1 + C₂.norm i q.2)
    calc C₁.norm i (p.1 + q.1) + C₂.norm i (p.2 + q.2)
        ≤ (C₁.norm i p.1 + C₁.norm i q.1) + (C₂.norm i p.2 + C₂.norm i q.2) :=
          add_le_add (C₁.norm_add_le i p.1 q.1) (C₂.norm_add_le i p.2 q.2)
      _ = (C₁.norm i p.1 + C₂.norm i p.2) + (C₁.norm i q.1 + C₂.norm i q.2) :=
          add_add_add_comm _ _ _ _
  norm_smul i r p := by
    let _ := C₁.addCommGroup i; let _ := C₁.module i
    let _ := C₂.addCommGroup i; let _ := C₂.module i
    change C₁.norm i (r • p.1) + C₂.norm i (r • p.2) = |r| * (C₁.norm i p.1 + C₂.norm i p.2)
    rw [C₁.norm_smul i r p.1, C₂.norm_smul i r p.2, mul_add]

/-- Main theorem for MO 187943 (Additivity of Simplicial Volume):
1. `simplicialNorm` is a non-negative seminorm on `H_{i+1}(C)`, non-increasing under
   norm-1 chain maps, and vanishes under any norm-1 self-map of degree `|d| > 1` (tori).
2. Gromov Duality Lower Bound: any bounded cocycle `φ` of norm `≤ K` (`0 ≤ K`) satisfies
   `|φ z| ≤ K * simplicialNorm C (n + 1) [z]`.
3. Gluing Additivity Theorem:
   - Thurston subadditivity (`≤`) from `ε`-small boundary matching;
   - Gromov-BBFIPP superadditivity (`≥`) from gluing norm-`≤ 1` relative bounded cocycles;
   - Exact additivity (`=`) when both hold.
4. Unconditional exact additivity on `ℓ¹`-direct sums `directSumL1 C₁ C₂`, plus explicit
   witnesses of positive simplicial volume (`= 1`) and non-zero degree-`2` vanishing (`= 0`). -/
theorem main :
    (∀ (C : SeminormedChainComplex) (i : ℕ),
      letI := C.addCommGroup i; letI := C.module i
      letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
      letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
      (∀ α : Homology C (i + 1), 0 ≤ simplicialNorm C (i + 1) α) ∧
      (∀ α β : Homology C (i + 1),
        simplicialNorm C (i + 1) (α + β) ≤
          simplicialNorm C (i + 1) α + simplicialNorm C (i + 1) β) ∧
      (∀ (r : ℝ) (α : Homology C (i + 1)),
        simplicialNorm C (i + 1) (r • α) = |r| * simplicialNorm C (i + 1) α)) ∧
    (∀ (C D : SeminormedChainComplex) (f : NormOneChainMap C D) (i : ℕ)
      (α : Homology C (i + 1)),
      simplicialNorm D (i + 1) (inducedHomology f (i + 1) α) ≤
        simplicialNorm C (i + 1) α) ∧
    (∀ (C : SeminormedChainComplex) (f : NormOneChainMap C C) (i : ℕ),
      letI := C.addCommGroup i; letI := C.module i
      letI := C.addCommGroup (i + 1); letI := C.module (i + 1)
      letI := C.addCommGroup (i + 2); letI := C.module (i + 2)
      ∀ (d : ℝ) (α : Homology C (i + 1)),
        1 < |d| → inducedHomology f (i + 1) α = d • α →
        simplicialNorm C (i + 1) α = 0) ∧
    (∀ (C : SeminormedChainComplex) (n : ℕ) (K : ℝ) (φ : BoundedCocycle C n K),
      letI := C.addCommGroup n; letI := C.module n
      letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
      letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
      0 ≤ K → ∀ z : LinearMap.ker (C.d n),
        |φ.val z.1| ≤ K * simplicialNorm C (n + 1) (Submodule.Quotient.mk z)) ∧
    (∀ (C₁ C₂ C : SeminormedChainComplex) (n : ℕ)
      (ι₁ : NormOneChainMap C₁ C) (ι₂ : NormOneChainMap C₂ C)
      (S₁ : letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1);
        Submodule ℝ (C₁.obj (n + 1)))
      (S₂ : letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1);
        Submodule ℝ (C₂.obj (n + 1)))
      (z₁ : C₁.obj (n + 1)) (z₂ : C₂.obj (n + 1)),
      letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1)
      letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1)
      letI := C.addCommGroup n; letI := C.module n
      letI := C.addCommGroup (n + 1); letI := C.module (n + 1)
      letI := C.addCommGroup (n + 2); letI := C.module (n + 2)
      ∀ (z : LinearMap.ker (C.d n)),
      (∀ (ε : ℝ), 0 < ε →
        ∀ (b₁ : C₁.obj (n + 2)) (c₁ : C₁.obj (n + 1)), c₁ ∈ S₁ →
        ∀ (b₂ : C₂.obj (n + 2)) (c₂ : C₂.obj (n + 1)), c₂ ∈ S₂ →
        ∃ (w : C.obj (n + 1)) (hw : C.d n (ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
            ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w) = 0),
          C.norm (n + 1) w < ε ∧
          (Submodule.Quotient.mk
            (⟨ι₁.map (n + 1) (z₁ + C₁.d (n + 1) b₁ + c₁) +
              ι₂.map (n + 1) (z₂ + C₂.d (n + 1) b₂ + c₂) + w, hw⟩ : LinearMap.ker (C.d n)) :
              Homology C (n + 1)) = Submodule.Quotient.mk z) →
      (∀ (φ₁ : BoundedCocycle C₁ n 1) (φ₂ : BoundedCocycle C₂ n 1),
        (∀ c ∈ S₁, φ₁.val c = 0) → (∀ c ∈ S₂, φ₂.val c = 0) →
        ∃ φ : BoundedCocycle C n 1, φ.val z.1 = φ₁.val z₁ + φ₂.val z₂) →
      (∀ ε : ℝ, 0 < ε →
        (∃ φ₁ : BoundedCocycle C₁ n 1,
          (∀ c ∈ S₁, φ₁.val c = 0) ∧ relSimplicialNorm C₁ n S₁ z₁ - ε < φ₁.val z₁) ∧
        (∃ φ₂ : BoundedCocycle C₂ n 1,
          (∀ c ∈ S₂, φ₂.val c = 0) ∧ relSimplicialNorm C₂ n S₂ z₂ - ε < φ₂.val z₂)) →
      simplicialNorm C (n + 1) (Submodule.Quotient.mk z) =
        relSimplicialNorm C₁ n S₁ z₁ + relSimplicialNorm C₂ n S₂ z₂) ∧
    (∀ (C₁ C₂ : SeminormedChainComplex) (n : ℕ),
      letI := C₁.addCommGroup n; letI := C₁.module n
      letI := C₁.addCommGroup (n + 1); letI := C₁.module (n + 1)
      letI := C₁.addCommGroup (n + 2); letI := C₁.module (n + 2)
      letI := C₂.addCommGroup n; letI := C₂.module n
      letI := C₂.addCommGroup (n + 1); letI := C₂.module (n + 1)
      letI := C₂.addCommGroup (n + 2); letI := C₂.module (n + 2)
      ∀ (z₁ : LinearMap.ker (C₁.d n)) (z₂ : LinearMap.ker (C₂.d n)),
        simplicialNorm (directSumL1 C₁ C₂) (n + 1)
          (Submodule.Quotient.mk (⟨(z₁.1, z₂.1), Prod.ext z₁.2 z₂.2⟩ :
            LinearMap.ker ((directSumL1 C₁ C₂).d n))) =
        simplicialNorm C₁ (n + 1) (Submodule.Quotient.mk z₁) +
          simplicialNorm C₂ (n + 1) (Submodule.Quotient.mk z₂)) ∧
    (∃ (C : SeminormedChainComplex),
      letI := C.addCommGroup 0; letI := C.module 0
      letI := C.addCommGroup 1; letI := C.module 1
      letI := C.addCommGroup 2; letI := C.module 2
      ∃ z : LinearMap.ker (C.d 0),
        simplicialNorm C 1 (Submodule.Quotient.mk z) = 1) ∧
    (∃ (C : SeminormedChainComplex) (f : NormOneChainMap C C),
      letI := C.addCommGroup 0; letI := C.module 0
      letI := C.addCommGroup 1; letI := C.module 1
      letI := C.addCommGroup 2; letI := C.module 2
      ∃ z : LinearMap.ker (C.d 0),
        (Submodule.Quotient.mk z : Homology C 1) ≠ 0 ∧
        inducedHomology f 1 (Submodule.Quotient.mk z) =
          (2 : ℝ) • Submodule.Quotient.mk z ∧
        simplicialNorm C 1 (Submodule.Quotient.mk z) = 0) := by
  sorry

end OMA.S_mo_187943

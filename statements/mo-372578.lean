import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod

namespace OMA.S_mo_372578

open Matrix LieAlgebra.SpecialLinear

/-- The nilpotent cone in `sl (Fin n) K`: traceless `n × n` matrices with `A ^ n = 0`. -/
def nilpotentCone (n : ℕ) (K : Type*) [Field K] : Set (sl (Fin n) K) :=
  {A | A.val ^ n = 0}

/-- A complete flag in `K^n`: an ascending chain of subspaces `V_0 ≤ V_1 ≤ ... ≤ V_n`
with `dim_K V_k = k`. -/
structure CompleteFlag (n : ℕ) (K : Type*) [Field K] where
  sub : Fin (n + 1) → Submodule K (Fin n → K)
  mono : Monotone sub
  finrank_eq : ∀ k : Fin (n + 1), Module.finrank K (sub k) = k.val

/-- An endomorphism `A ∈ gl_n(K)` stabilizes a complete flag `F` (i.e., its induced
fundamental vector field on the flag variety `Fl(K^n)` vanishes at `F`). -/
def StabilizesFlag {n : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (F : CompleteFlag n K) : Prop :=
  ∀ k : Fin (n + 1), ∀ v ∈ F.sub k, A.mulVec v ∈ F.sub k

/-- A rank-`r` vector bundle over a base `X` given by `GL_r(K)` transition cocycles
on an index set `U` of trivializing opens. -/
structure VectorBundleCocycle (X U : Type*) (r : ℕ) (K : Type*) [Field K] where
  g : U → U → X → Matrix.GeneralLinearGroup (Fin r) K
  cocycle : ∀ i j k x, g i j x * g j k x = g i k x
  self_eq_one : ∀ i x, g i i x = 1

/-- Adjoint conjugation by `g ∈ GL_r(K)` on `sl (Fin r) K`. -/
def conjSl {r : ℕ} {K : Type*} [Field K]
    (g : Matrix.GeneralLinearGroup (Fin r) K) (A : sl (Fin r) K) : sl (Fin r) K :=
  ⟨g.val * A.val * g⁻¹.val, by
    change Matrix.trace (g.val * A.val * g⁻¹.val) = 0
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
    exact LinearMap.mem_ker.mp A.property⟩

/-- Global sections of the adjoint Lie algebra bundle `End_0(E)` associated to a
vector bundle cocycle `E`: families `s_i : X → sl_r(K)` transforming by `Ad(g_{ij})`. -/
structure End0Section {X U : Type*} {r : ℕ} {K : Type*} [Field K]
    (E : VectorBundleCocycle X U r K) where
  sec : U → X → sl (Fin r) K
  compat : ∀ i j x, (sec i x).val = (E.g i j x).val * (sec j x).val * (E.g i j x)⁻¹.val

section End0SectionLie

variable {X U : Type*} {r : ℕ} {K : Type*} [Field K] {E : VectorBundleCocycle X U r K}

instance : Add (End0Section E) where
  add a b :=
    { sec := fun i x => a.sec i x + b.sec i x
      compat := fun i j x => by
        change (a.sec i x).val + (b.sec i x).val =
          (E.g i j x).val * ((a.sec j x).val + (b.sec j x).val) * (E.g i j x)⁻¹.val
        rw [a.compat i j x, b.compat i j x, Matrix.mul_add, Matrix.add_mul] }

instance : Zero (End0Section E) where
  zero :=
    { sec := fun _ _ => 0
      compat := fun _ _ _ => by change (0 : Matrix (Fin r) (Fin r) K) = _; simp }

instance : Neg (End0Section E) where
  neg a :=
    { sec := fun i x => -a.sec i x
      compat := fun i j x => by
        change -(a.sec i x).val = (E.g i j x).val * (-(a.sec j x).val) * (E.g i j x)⁻¹.val
        rw [a.compat i j x]; simp }

instance : AddCommGroup (End0Section E) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact add_assoc _ _ _
  zero_add a := by
    show End0Section.mk _ _ = a; cases a; congr 1; funext i x; exact zero_add _
  add_zero a := by
    show End0Section.mk _ _ = a; cases a; congr 1; funext i x; exact add_zero _
  neg_add_cancel a := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact neg_add_cancel _
  add_comm a b := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact add_comm _ _

instance : Module K (End0Section E) where
  smul c a :=
    { sec := fun i x => c • a.sec i x
      compat := fun i j x => by
        change c • (a.sec i x).val = (E.g i j x).val * (c • (a.sec j x).val) * (E.g i j x)⁻¹.val
        rw [a.compat i j x, Matrix.mul_smul, Matrix.smul_mul] }
  one_smul a := by
    show End0Section.mk _ _ = a; cases a; congr 1; funext i x; exact one_smul K _
  mul_smul c d a := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact mul_smul c d _
  smul_zero c := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact smul_zero c
  smul_add c a b := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact smul_add c _ _
  add_smul c d a := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact add_smul c d _
  zero_smul a := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact zero_smul K _

instance : Bracket (End0Section E) (End0Section E) where
  bracket a b :=
    { sec := fun i x => ⁅a.sec i x, b.sec i x⁆
      compat := fun i j x => by
        have hinv : (E.g i j x)⁻¹.val * (E.g i j x).val = 1 := Units.inv_mul (E.g i j x)
        change (a.sec i x).val * (b.sec i x).val - (b.sec i x).val * (a.sec i x).val =
          (E.g i j x).val * ((a.sec j x).val * (b.sec j x).val -
            (b.sec j x).val * (a.sec j x).val) * (E.g i j x)⁻¹.val
        rw [a.compat i j x, b.compat i j x]
        have h1 : ((E.g i j x).val * (a.sec j x).val * (E.g i j x)⁻¹.val) *
            ((E.g i j x).val * (b.sec j x).val * (E.g i j x)⁻¹.val) =
            (E.g i j x).val * ((a.sec j x).val * (b.sec j x).val) * (E.g i j x)⁻¹.val := by
          calc ((E.g i j x).val * (a.sec j x).val * (E.g i j x)⁻¹.val) *
                ((E.g i j x).val * (b.sec j x).val * (E.g i j x)⁻¹.val)
              = (E.g i j x).val * (a.sec j x).val * ((E.g i j x)⁻¹.val * (E.g i j x).val) *
                  (b.sec j x).val * (E.g i j x)⁻¹.val := by simp [Matrix.mul_assoc]
            _ = (E.g i j x).val * ((a.sec j x).val * (b.sec j x).val) * (E.g i j x)⁻¹.val := by
                  rw [hinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
        have h2 : ((E.g i j x).val * (b.sec j x).val * (E.g i j x)⁻¹.val) *
            ((E.g i j x).val * (a.sec j x).val * (E.g i j x)⁻¹.val) =
            (E.g i j x).val * ((b.sec j x).val * (a.sec j x).val) * (E.g i j x)⁻¹.val := by
          calc ((E.g i j x).val * (b.sec j x).val * (E.g i j x)⁻¹.val) *
                ((E.g i j x).val * (a.sec j x).val * (E.g i j x)⁻¹.val)
              = (E.g i j x).val * (b.sec j x).val * ((E.g i j x)⁻¹.val * (E.g i j x).val) *
                  (a.sec j x).val * (E.g i j x)⁻¹.val := by simp [Matrix.mul_assoc]
            _ = (E.g i j x).val * ((b.sec j x).val * (a.sec j x).val) * (E.g i j x)⁻¹.val := by
                  rw [hinv, Matrix.mul_one]; simp [Matrix.mul_assoc]
        rw [h1, h2, Matrix.mul_sub, Matrix.sub_mul] }

instance : LieRing (End0Section E) where
  add_lie a b c := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact add_lie _ _ _
  lie_add a b c := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact lie_add _ _ _
  lie_self a := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact lie_self _
  leibniz_lie a b c := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact leibniz_lie _ _ _

instance : LieAlgebra K (End0Section E) where
  lie_smul c a b := by
    show End0Section.mk _ _ = End0Section.mk _ _; congr 1; funext i x; exact lie_smul c _ _

end End0SectionLie

/-- Main theorem for MO 372578 (Isomorphism between `End_0(E)` and `End_0(E')` as Lie algebra
bundles via global vertical vector fields on flag bundles `Fl(E) → Fl(E')`):

1. **Nilpotent cone spanning & Lie bracket extension**: For any field `K` and `n ≥ 2`,
   the nilpotent cone `N_n(K) = {A ∈ sl_n(K) | A^n = 0}` spans `sl_n(K)` as a `K`-vector space,
   so any `K`-linear equivalence `Φ : sl_n(K) ≃ₗ[K] sl_n(K)` preserving the Lie bracket on
   nilpotent matrices extends to a Lie algebra isomorphism `sl_n(K) ≃ₗ⁅K⁆ sl_n(K)`.
2. **Exact kernel of fundamental vector fields on `Fl(K^n)` & characteristic dichotomy**:
   An endomorphism `A ∈ gl_n(K)` stabilizes every complete flag iff `A = c • 1`.
   Hence when `(n : K) ≠ 0` (e.g. `K = ℂ`), `sl_n(K)` embeds faithfully into global vector
   fields on `Fl(K^n)`; whereas when `(n : K) = 0` (witnessed by `n = 2`, `K = ZMod 2`),
   a nonzero element of `sl_n(K)` acts trivially on every complete flag.
3. **Lie algebra bundle isomorphism `End_0(E) ≃ End_0(E')`**: For any rank-`r` (`r ≥ 2`)
   vector bundle cocycles `E, E'` over `X`, any cocycle-compatible fiberwise `K`-linear
   isomorphism `Φ_{i,x} : sl_r(K) ≃ₗ[K] sl_r(K)` preserving the Lie bracket on nilpotent
   matrices (as induced by pushforward of vertical vector fields along `Fl(E) ≃ Fl(E')`)
   induces a global Lie algebra isomorphism `End0Section E ≃ₗ⁅K⁆ End0Section E'`.
4. **Inner vs. outer flag-automorphism dichotomy**: Both conjugation `Ad_g(A) = g A g⁻¹`
   (from `E' ≃ E ⊗ L`) and flag-dualization `τ(A) = -Aᵀ` (from `E' ≃ E* ⊗ L`) are Lie algebra
   automorphisms of `sl_n(K)` preserving `nilpotentCone n K` and compatible with flag
   stabilizers; moreover for `n = 3` over `ℚ`, `τ` is genuinely outer (`τ ≠ Ad_g` for all
   `g ∈ GL_3(ℚ)`). -/
theorem main :
    -- Part 1: Nilpotent cone spans sl_n(K) and nilpotent-bracket-preserving linear equivs are Lie equivs
    (∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
      Submodule.span K (nilpotentCone n K) = ⊤ ∧
      ∀ (Φ : sl (Fin n) K ≃ₗ[K] sl (Fin n) K),
        (∀ A ∈ nilpotentCone n K, ∀ B ∈ nilpotentCone n K, Φ ⁅A, B⁆ = ⁅Φ A, Φ B⁆) →
        ∃ Ψ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K, ∀ A, Ψ A = Φ A) ∧
    -- Part 2: Kernel of global vector fields on Fl(K^n) is scalar matrices + characteristic dichotomy
    ((∀ (K : Type) [Field K] (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
        (∀ F : CompleteFlag n K, StabilizesFlag A F) ↔ ∃ c : K, A = c • (1 : Matrix (Fin n) (Fin n) K)) ∧
     (∀ (K : Type) [Field K] (n : ℕ), (n : K) ≠ 0 →
        ∀ A : sl (Fin n) K, (∀ F : CompleteFlag n K, StabilizesFlag A.val F) → A = 0) ∧
     (∃ A : sl (Fin 2) (ZMod 2), A ≠ 0 ∧ ∀ F : CompleteFlag 2 (ZMod 2), StabilizesFlag A.val F)) ∧
    -- Part 3: Cocycle-compatible nilpotent-bracket-preserving bundle linear iso gives global Lie iso
    (∀ (X U K : Type) [Field K] (r : ℕ), 2 ≤ r →
      ∀ (E E' : VectorBundleCocycle X U r K)
        (Φ : U → X → (sl (Fin r) K ≃ₗ[K] sl (Fin r) K)),
        (∀ i j x (A : sl (Fin r) K),
          (Φ i x (conjSl (E.g i j x) A)).val =
            (E'.g i j x).val * (Φ j x A).val * (E'.g i j x)⁻¹.val) →
        (∀ i x, ∀ A ∈ nilpotentCone r K, ∀ B ∈ nilpotentCone r K,
          Φ i x ⁅A, B⁆ = ⁅Φ i x A, Φ i x B⁆) →
        ∃ Ψ : End0Section E ≃ₗ⁅K⁆ End0Section E',
          ∀ s i x, (Ψ s).sec i x = Φ i x (s.sec i x)) ∧
    -- Part 4: Ad_g and flag-dualization τ(A) = -Aᵀ are Lie automorphisms preserving N_n(K), and τ is outer on sl_3(ℚ)
    ((∀ (K : Type) [Field K] (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) K),
        ∃ Ad_g : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K,
          (∀ A, (Ad_g A).val = g.val * A.val * g⁻¹.val) ∧
          (∀ A ∈ nilpotentCone n K, Ad_g A ∈ nilpotentCone n K)) ∧
     (∀ (K : Type) [Field K] (n : ℕ),
        ∃ τ : sl (Fin n) K ≃ₗ⁅K⁆ sl (Fin n) K,
          (∀ A, (τ A).val = -(A.val)ᵀ) ∧
          (∀ A ∈ nilpotentCone n K, τ A ∈ nilpotentCone n K) ∧
          (∀ (A : sl (Fin n) K) (F : CompleteFlag n K), StabilizesFlag A.val F →
            ∀ k w, (∀ v ∈ F.sub k, dotProduct w v = 0) →
              ∀ v ∈ F.sub k, dotProduct ((τ A).val.mulVec w) v = 0)) ∧
     (¬ ∃ g : Matrix.GeneralLinearGroup (Fin 3) ℚ,
        ∀ A : sl (Fin 3) ℚ, -(A.val)ᵀ = g.val * A.val * g⁻¹.val)) := by
  sorry

end OMA.S_mo_372578

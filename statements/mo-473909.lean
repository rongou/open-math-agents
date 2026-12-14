import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace OMA.S_mo_473909

/-- A real vector space equipped with a symmetric bilinear form `g` and two commuting
`g`-orthogonal complex structures `Iplus, Iminus`. -/
structure BiHermitianSpace (V : Type) [AddCommGroup V] [Module ℝ V] where
  g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  g_symm : ∀ u v : V, g u v = g v u
  Iplus : V →ₗ[ℝ] V
  Iminus : V →ₗ[ℝ] V
  Iplus_sq : ∀ v : V, Iplus (Iplus v) = -v
  Iminus_sq : ∀ v : V, Iminus (Iminus v) = -v
  Iplus_orth : ∀ u v : V, g (Iplus u) (Iplus v) = g u v
  Iminus_orth : ∀ u v : V, g (Iminus u) (Iminus v) = g u v
  comm : ∀ v : V, Iplus (Iminus v) = Iminus (Iplus v)

/-- The product involution `Q = -I_+ ∘ I_-` of a commuting bi-Hermitian structure. -/
def bihermQ {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V) : V →ₗ[ℝ] V :=
  -(B.Iplus.comp B.Iminus)

/-- The fundamental 2-form `ω_+(u, v) = g(I_+ u, v)` associated to `I_+`. -/
def bihermOmegaPlus {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (u v : V) : ℝ :=
  B.g (B.Iplus u) v

/-- The fundamental 2-form `ω_-(u, v) = g(I_- u, v)` associated to `I_-`. -/
def bihermOmegaMinus {V : Type} [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V)
    (u v : V) : ℝ :=
  B.g (B.Iminus u) v

/-- Sign of the exterior wedge product `e_a ∧ e_b` in `Λ*(ℝ^4)` (`0` if overlapping). -/
def wedgeSign4 (a b : Fin 16) : ℤ :=
  if (a.val &&& b.val) ≠ 0 then 0
  else
    let inv :=
      (if (a.val / 2) % 2 = 1 ∧ (b.val / 1) % 2 = 1 then 1 else 0) +
      (if (a.val / 4) % 2 = 1 ∧ (b.val / 1) % 2 = 1 then 1 else 0) +
      (if (a.val / 4) % 2 = 1 ∧ (b.val / 2) % 2 = 1 then 1 else 0) +
      (if (a.val / 8) % 2 = 1 ∧ (b.val / 1) % 2 = 1 then 1 else 0) +
      (if (a.val / 8) % 2 = 1 ∧ (b.val / 2) % 2 = 1 then 1 else 0) +
      (if (a.val / 8) % 2 = 1 ∧ (b.val / 4) % 2 = 1 then 1 else 0)
    if inv % 2 = 0 then 1 else -1

/-- Exterior wedge product on `Λ*(ℝ^4) ≅ (Fin 16 → ℝ)`. -/
def wedge4 (u v : Fin 16 → ℝ) : Fin 16 → ℝ :=
  fun m => ∑ a : Fin 16, ∑ b : Fin 16,
    if (a.val ||| b.val) = m.val then (wedgeSign4 a b : ℝ) * u a * v b else 0

/-- Standard basis element `e_m` of `Λ*(ℝ^4)`. -/
def basis4 (m : Fin 16) : Fin 16 → ℝ :=
  fun i => if i = m then 1 else 0

/-- Bitmask `2^i` of the coordinate 1-form `dx_i` in `Λ*(ℝ^4)`. -/
def bit4 (i : Fin 4) : Fin 16 :=
  match i.val with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨4, by omega⟩
  | _ => ⟨8, by omega⟩

/-- Partial derivative `∂f/∂x_i` on `ℝ^4` via Mathlib's `deriv`. -/
noncomputable def pd (i : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

/-- Exterior derivative `dη = ∑_i dx_i ∧ ∂η/∂x_i` on `ℝ^4`. -/
noncomputable def extD4 (η : (Fin 4 → ℝ) → (Fin 16 → ℝ)) (x : Fin 4 → ℝ) : Fin 16 → ℝ :=
  fun m => ∑ i : Fin 4, wedge4 (basis4 (bit4 i)) (fun k => pd i (fun y => η y k) x) m

/-- Pullback `(I_s)^*` on `Λ*(ℝ^4)` for the standard commuting complex structures
`I_+` (`s = 1`, with `I_+(∂_0)=∂_1, I_+(∂_2)=∂_3`) and `I_-` (`s = -1`, reversing on `(x_2,x_3)`). -/
def pullbackI (s : ℝ) (u : Fin 16 → ℝ) : Fin 16 → ℝ :=
  fun m => match m.val with
    | 0 => u ⟨0, by omega⟩
    | 1 => u ⟨2, by omega⟩
    | 2 => -u ⟨1, by omega⟩
    | 3 => u ⟨3, by omega⟩
    | 4 => s * u ⟨8, by omega⟩
    | 5 => s * u ⟨10, by omega⟩
    | 6 => -s * u ⟨9, by omega⟩
    | 7 => s * u ⟨11, by omega⟩
    | 8 => -s * u ⟨4, by omega⟩
    | 9 => -s * u ⟨6, by omega⟩
    | 10 => s * u ⟨5, by omega⟩
    | 11 => -s * u ⟨7, by omega⟩
    | 12 => u ⟨12, by omega⟩
    | 13 => u ⟨14, by omega⟩
    | 14 => -u ⟨13, by omega⟩
    | 15 => u ⟨15, by omega⟩
    | _ => 0

/-- Predicate that `α : Fin 16 → ℝ` is a pure 1-form (supported on masks `1, 2, 4, 8`). -/
def IsOneForm4 (α : Fin 16 → ℝ) : Prop :=
  ∀ m : Fin 16, m.val ≠ 1 → m.val ≠ 2 → m.val ≠ 4 → m.val ≠ 8 → α m = 0

/-- Bryant's 4D bi-Hermitian fundamental 2-form `ω_s = f_1 dx_0∧dx_1 + s f_2 dx_2∧dx_3` (`s = ±1`). -/
def bryantOmega (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Fin 16 → ℝ :=
  fun m =>
    if m.val = 3 then f1 x
    else if m.val = 12 then s * f2 x
    else 0

/-- The common Lee 1-form `θ = d_{z_1}(\log f_2) + d_{z_2}(\log f_1)` of Bryant's family. -/
noncomputable def bryantLeeForm (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Fin 16 → ℝ :=
  fun m =>
    if m.val = 1 then pd 0 f2 x / f2 x
    else if m.val = 2 then pd 1 f2 x / f2 x
    else if m.val = 4 then pd 2 f1 x / f1 x
    else if m.val = 8 then pd 3 f1 x / f1 x
    else 0

/-- The Bismut torsion 3-form `H_s = -(I_s)^*(dω_s)` for `s = ±1`. -/
noncomputable def bismutH (s : ℝ) (f1 f2 : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Fin 16 → ℝ :=
  fun m => -pullbackI s (extD4 (bryantOmega s f1 f2) x) m

/-- Explicit `2πℤ^4`-periodic positive metric weight `f_1(x) = 2 + cos(x_2)` on `T^4`. -/
noncomputable def torusF1 (x : Fin 4 → ℝ) : ℝ :=
  2 + Real.cos (x 2)

/-- Explicit constant positive metric weight `f_2(x) = 1` on `T^4`. -/
def torusF2 (_ : Fin 4 → ℝ) : ℝ := 1

/-- Main theorem for MO 473909:
1. Algebraic splitting of any commuting bi-Hermitian space `(V, g, I_+, I_-)` via `Q = -I_+ I_-`.
2. Robert Bryant's 4D local normal form: for all positive functions `f_1, f_2 : ℝ^4 → ℝ_{>0}`,
   the canonical Lee forms are uniquely determined and identically equal (`θ_+ = θ_-`),
   the Bismut torsions satisfy `H_+ + H_- = 0`, and generalized Kähler (`dH_+ = 0`) is
   equivalent to `Δ_{z_2} f_1 + Δ_{z_1} f_2 = 0`.
3. Explicit compact (`2πℤ^4`-periodic on `T^4`) commuting bi-Hermitian 4-manifold with
   `θ_+ = θ_- ≠ 0` that is not generalized Kähler (`dH_+ ≠ 0`). -/
theorem main :
    (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : BiHermitianSpace V),
      (∀ v : V, bihermQ B (bihermQ B v) = v) ∧
      (∀ u v : V, B.g (bihermQ B u) v = B.g u (bihermQ B v)) ∧
      (∀ v : V, bihermQ B (B.Iplus v) = B.Iplus (bihermQ B v) ∧
                bihermQ B (B.Iminus v) = B.Iminus (bihermQ B v)) ∧
      (∀ v : V, ∃ vp vm : V,
        v = vp + vm ∧
        bihermQ B vp = vp ∧ bihermQ B vm = -vm ∧
        B.Iminus vp = B.Iplus vp ∧ B.Iminus vm = -B.Iplus vm ∧
        B.g vp vm = 0) ∧
      (∀ u up um v vp vm : V,
        u = up + um → v = vp + vm →
        bihermQ B up = up → bihermQ B um = -um →
        bihermQ B vp = vp → bihermQ B vm = -vm →
        bihermOmegaPlus B u v = bihermOmegaPlus B up vp + bihermOmegaPlus B um vm ∧
        bihermOmegaMinus B u v = bihermOmegaPlus B up vp - bihermOmegaPlus B um vm)) ∧
    (∀ (f1 f2 : (Fin 4 → ℝ) → ℝ),
      (∀ x : Fin 4 → ℝ, 0 < f1 x ∧ 0 < f2 x) →
      (∀ x : Fin 4 → ℝ, IsOneForm4 (bryantLeeForm f1 f2 x)) ∧
      (∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ (x : Fin 4 → ℝ) (α : Fin 16 → ℝ),
        IsOneForm4 α →
        (wedge4 α (bryantOmega s f1 f2 x) = extD4 (bryantOmega s f1 f2) x ↔
          α = bryantLeeForm f1 f2 x)) ∧
      (∀ x : Fin 4 → ℝ, bismutH 1 f1 f2 x + bismutH (-1) f1 f2 x = 0) ∧
      (∀ x : Fin 4 → ℝ,
        extD4 (bismutH 1 f1 f2) x =
          (fun m => if m.val = 15 then
            pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x
          else 0) ∧
        (extD4 (bismutH 1 f1 f2) x = 0 ↔
          pd 2 (pd 2 f1) x + pd 3 (pd 3 f1) x + pd 0 (pd 0 f2) x + pd 1 (pd 1 f2) x = 0))) ∧
    ((∀ x : Fin 4 → ℝ, 0 < torusF1 x ∧ 0 < torusF2 x) ∧
      (∀ (x : Fin 4 → ℝ) (k : Fin 4 → ℤ),
        torusF1 (fun i => x i + (k i : ℝ) * (2 * Real.pi)) = torusF1 x ∧
        torusF2 (fun i => x i + (k i : ℝ) * (2 * Real.pi)) = torusF2 x) ∧
      (∃ x : Fin 4 → ℝ, bryantLeeForm torusF1 torusF2 x ≠ 0) ∧
      (∃ x : Fin 4 → ℝ, extD4 (bismutH 1 torusF1 torusF2) x ≠ 0)) := by
  sorry

end OMA.S_mo_473909

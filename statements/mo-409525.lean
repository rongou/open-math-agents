import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_409525

/-- Group algebra `K[G]` of a finite group `G` over a commutative ring `K`,
    represented by its coefficient function `G → K`. -/
structure GroupAlg (K G : Type*) where
  coeff : G → K

namespace GroupAlg

instance instZero {K G : Type*} [Zero K] : Zero (GroupAlg K G) where
  zero := ⟨fun _ => 0⟩

instance instAdd {K G : Type*} [Add K] : Add (GroupAlg K G) where
  add f g := ⟨fun x => f.coeff x + g.coeff x⟩

instance instNeg {K G : Type*} [Neg K] : Neg (GroupAlg K G) where
  neg f := ⟨fun x => -f.coeff x⟩

instance instSub {K G : Type*} [Sub K] : Sub (GroupAlg K G) where
  sub f g := ⟨fun x => f.coeff x - g.coeff x⟩

instance instSMul {K G : Type*} [Mul K] : SMul K (GroupAlg K G) where
  smul c f := ⟨fun x => c * f.coeff x⟩

instance instAddCommGroup {K G : Type*} [AddCommGroup K] : AddCommGroup (GroupAlg K G) where
  add_assoc a b c := by
    rcases a with ⟨fa⟩; rcases b with ⟨fb⟩; rcases c with ⟨fc⟩
    apply congrArg GroupAlg.mk; funext x; exact add_assoc _ _ _
  zero_add a := by
    rcases a with ⟨fa⟩
    apply congrArg GroupAlg.mk; funext x; exact zero_add _
  add_zero a := by
    rcases a with ⟨fa⟩
    apply congrArg GroupAlg.mk; funext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    rcases a with ⟨fa⟩
    apply congrArg GroupAlg.mk; funext x; exact neg_add_cancel _
  add_comm a b := by
    rcases a with ⟨fa⟩; rcases b with ⟨fb⟩
    apply congrArg GroupAlg.mk; funext x; exact add_comm _ _
  sub_eq_add_neg a b := by
    rcases a with ⟨fa⟩; rcases b with ⟨fb⟩
    apply congrArg GroupAlg.mk; funext x; exact sub_eq_add_neg _ _

/-- Standard group basis element `e_g ∈ K[G]`. -/
def basis {K G : Type*} [Zero K] [One K] [DecidableEq G] (g : G) : GroupAlg K G :=
  ⟨fun x => if x = g then 1 else 0⟩

instance instOne {K G : Type*} [Zero K] [One K] [Group G] [DecidableEq G] :
    One (GroupAlg K G) where
  one := basis 1

instance instMul {K G : Type*} [CommRing K] [Group G] [Fintype G] :
    Mul (GroupAlg K G) where
  mul f g := ⟨fun x => ∑ y : G, f.coeff y * g.coeff (y⁻¹ * x)⟩

instance instRing {K G : Type*} [CommRing K] [Group G] [Fintype G] [DecidableEq G] :
    Ring (GroupAlg K G) where
  left_distrib a b c := by
    rcases a with ⟨fa⟩; rcases b with ⟨fb⟩; rcases c with ⟨fc⟩
    apply congrArg GroupAlg.mk; funext x
    change (∑ y : G, fa y * (fb (y⁻¹ * x) + fc (y⁻¹ * x))) =
      (∑ y : G, fa y * fb (y⁻¹ * x)) + (∑ y : G, fa y * fc (y⁻¹ * x))
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    rcases a with ⟨fa⟩; rcases b with ⟨fb⟩; rcases c with ⟨fc⟩
    apply congrArg GroupAlg.mk; funext x
    change (∑ y : G, (fa y + fb y) * fc (y⁻¹ * x)) =
      (∑ y : G, fa y * fc (y⁻¹ * x)) + (∑ y : G, fb y * fc (y⁻¹ * x))
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul a := by
    rcases a with ⟨fa⟩
    apply congrArg GroupAlg.mk; funext x
    change (∑ y : G, (0 : K) * fa (y⁻¹ * x)) = 0
    simp only [zero_mul, Finset.sum_const_zero]
  mul_zero a := by
    rcases a with ⟨fa⟩
    apply congrArg GroupAlg.mk; funext x
    change (∑ y : G, fa y * (0 : K)) = 0
    simp only [mul_zero, Finset.sum_const_zero]
  mul_assoc a b c := by
    rcases a with ⟨fa⟩; rcases b with ⟨fb⟩; rcases c with ⟨fc⟩
    apply congrArg GroupAlg.mk; funext x
    change (∑ u : G, (∑ y : G, fa y * fb (y⁻¹ * u)) * fc (u⁻¹ * x)) =
      ∑ y : G, fa y * (∑ v : G, fb v * fc (v⁻¹ * (y⁻¹ * x)))
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Fintype.sum_equiv (Equiv.mulLeft y⁻¹) _ _ fun u => ?_
    rw [mul_assoc]; change fa y * (fb (y⁻¹ * u) * fc (u⁻¹ * x)) = fa y * (fb (y⁻¹ * u) * fc ((y⁻¹ * u)⁻¹ * (y⁻¹ * x)))
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  one_mul a := by
    rcases a with ⟨fa⟩
    apply congrArg GroupAlg.mk; funext x
    change (∑ y : G, (if y = (1 : G) then (1 : K) else 0) * fa (y⁻¹ * x)) = fa x
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      inv_one, one_mul]
  mul_one a := by
    rcases a with ⟨fa⟩
    apply congrArg GroupAlg.mk; funext x
    change (∑ y : G, fa y * (if y⁻¹ * x = (1 : G) then (1 : K) else 0)) = fa x
    have hsum : ∀ y : G, (fa y * if y⁻¹ * x = 1 then (1 : K) else 0) =
        if y = x then fa x else 0 := by
      intro y
      by_cases hy : y = x
      · subst hy
        simp
      · have hne : y⁻¹ * x ≠ 1 := by
          intro h
          have h1 : y⁻¹ = x⁻¹ := eq_inv_of_mul_eq_one_left h
          exact hy (inv_injective h1)
        simp [hy, hne]
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end GroupAlg

/-- Diagonal conjugation action of `π ∈ S_k` on `S_k^n`:
    `π (σ₁, ..., σₙ) π⁻¹ = (π σ₁ π⁻¹, ..., π σₙ π⁻¹)`. -/
def diagConj {k n : Nat} (π : Equiv.Perm (Fin k))
    (σ : Fin n → Equiv.Perm (Fin k)) : Fin n → Equiv.Perm (Fin k) :=
  fun i => π * σ i * π⁻¹

/-- Induced diagonal conjugation action of `S_k` on the group algebra `ℂ[S_k^n]`. -/
def conjAct {k n : Nat} (π : Equiv.Perm (Fin k))
    (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) :
    GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)) :=
  ⟨fun σ => α.coeff (diagConj π⁻¹ σ)⟩

/-- Diagonal embedding of `π ∈ S_k` into `ℂ[S_k^n]`. -/
def diagEmbed {k n : Nat} (π : Equiv.Perm (Fin k)) :
    GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)) :=
  GroupAlg.basis (fun _ => π)

/-- Linear extension of the diagonal embedding `ℂ[S_k] → ℂ[S_k^n]`. -/
def diagAlg {k n : Nat} (α : GroupAlg ℂ (Equiv.Perm (Fin k))) :
    GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)) :=
  ∑ π : Equiv.Perm (Fin k), α.coeff π • diagEmbed π

/-- Tensor-product embedding `(GroupAlg ℂ S_k)^n → GroupAlg ℂ (S_k^n)`. -/
def tensorAlg {k n : Nat} (f : Fin n → GroupAlg ℂ (Equiv.Perm (Fin k))) :
    GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)) :=
  ⟨fun σ => ∏ i : Fin n, (f i).coeff (σ i)⟩

/-- The invariant subring `ℂ[S_k^n]^{S_k}` of elements fixed by diagonal conjugation. -/
def invSubalg (k n : Nat) :
    Subring (GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) where
  carrier := {α | ∀ π : Equiv.Perm (Fin k), conjAct π α = α}
  mul_mem' := by
    intro α β hα hβ π
    apply congrArg GroupAlg.mk; funext σ
    change (∑ y : Fin n → Equiv.Perm (Fin k),
      α.coeff y * β.coeff (y⁻¹ * diagConj π⁻¹ σ)) =
      ∑ y : Fin n → Equiv.Perm (Fin k), α.coeff y * β.coeff (y⁻¹ * σ)
    refine Fintype.sum_equiv
      { toFun := fun y => diagConj π y
        invFun := fun y => diagConj π⁻¹ y
        left_inv := fun y => by funext i; simp [diagConj, mul_assoc]
        right_inv := fun y => by funext i; simp [diagConj, mul_assoc] } _ _ fun y => ?_
    dsimp only [Equiv.coe_fn_mk]
    have hy1 : α.coeff y = α.coeff (diagConj π y) := by
      have h := congrFun (congrArg GroupAlg.coeff (hα π⁻¹)) y
      have heq1 : diagConj (π⁻¹)⁻¹ y = diagConj π y := by
        funext i; simp [diagConj]
      change α.coeff (diagConj (π⁻¹)⁻¹ y) = α.coeff y at h
      rw [heq1] at h
      exact h.symm
    have hy2 : β.coeff (y⁻¹ * diagConj π⁻¹ σ) = β.coeff ((diagConj π y)⁻¹ * σ) := by
      have h := congrFun (congrArg GroupAlg.coeff (hβ π)) ((diagConj π y)⁻¹ * σ)
      have heq2 : diagConj π⁻¹ ((diagConj π y)⁻¹ * σ) = y⁻¹ * diagConj π⁻¹ σ := by
        funext i; simp [diagConj, mul_assoc]
      change β.coeff (diagConj π⁻¹ ((diagConj π y)⁻¹ * σ)) = β.coeff ((diagConj π y)⁻¹ * σ) at h
      rwa [heq2] at h
    rw [hy1, hy2]
  one_mem' := by
    intro π
    apply congrArg GroupAlg.mk; funext σ
    change (if diagConj π⁻¹ σ = 1 then (1 : ℂ) else 0) = if σ = 1 then 1 else 0
    have hiff : diagConj π⁻¹ σ = 1 ↔ σ = 1 := by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        simp only [diagConj, Pi.one_apply, inv_inv] at hi
        have h1 : π⁻¹ * (σ i * π) = 1 := by simpa [mul_assoc] using hi
        have h2 : σ i * π = π := by
          have := eq_inv_of_mul_eq_one_right h1
          simpa using this
        exact mul_right_cancel h2
      · intro h
        subst h
        funext i
        simp [diagConj]
    simp [hiff]
  add_mem' := by
    intro α β hα hβ π
    apply congrArg GroupAlg.mk; funext σ
    exact congrArg₂ (· + ·)
      (congrFun (congrArg GroupAlg.coeff (hα π)) σ)
      (congrFun (congrArg GroupAlg.coeff (hβ π)) σ)
  zero_mem' := by
    intro π
    rfl
  neg_mem' := by
    intro α hα π
    apply congrArg GroupAlg.mk; funext σ
    exact congrArg Neg.neg (congrFun (congrArg GroupAlg.coeff (hα π)) σ)

/-- The `S_k`-conjugacy orbit of `σ ∈ S_k^n`. -/
def orbitFinset {k n : Nat} (σ : Fin n → Equiv.Perm (Fin k)) :
    Finset (Fin n → Equiv.Perm (Fin k)) :=
  Finset.univ.image (fun π => diagConj π σ)

/-- The orbit sum `∑_{σ ∈ O} e_σ ∈ ℂ[S_k^n]` associated to a subset `O ⊆ S_k^n`. -/
def orbitSum {k n : Nat} (O : Finset (Fin n → Equiv.Perm (Fin k))) :
    GroupAlg ℂ (Fin n → Equiv.Perm (Fin k)) :=
  ⟨fun σ => if σ ∈ O then 1 else 0⟩

/-- `e` is a central idempotent of a ring `A`. -/
def IsCentralIdempotent {A : Type*} [Ring A] (e : A) : Prop :=
  e * e = e ∧ ∀ a : A, e * a = a * e

/-- `e` is a centrally primitive idempotent of a ring `A`. -/
def IsCentrallyPrimitive {A : Type*} [Ring A] (e : A) : Prop :=
  e ≠ 0 ∧ IsCentralIdempotent e ∧
    ∀ e₁ e₂ : A, IsCentralIdempotent e₁ → IsCentralIdempotent e₂ →
      e₁ * e₂ = 0 → e = e₁ + e₂ → e₁ = 0 ∨ e₂ = 0

/-- The three explicit Frobenius character idempotents of `ℂ[S_3]`
    (`0`: trivial, `1`: sign, `2`: standard 2-dimensional representation). -/
noncomputable def eS3 (i : Fin 3) : GroupAlg ℂ (Equiv.Perm (Fin 3)) :=
  match i with
  | 0 => ⟨fun _ => (1 : ℂ) / 6⟩
  | 1 => ⟨fun σ => (Equiv.Perm.sign σ : ℂ) / 6⟩
  | 2 => ⟨fun σ =>
      (((Finset.univ : Finset (Fin 3)).filter (fun x => σ x = x)).card : ℂ) / 3 - 1 / 3⟩

/-- MathOverflow 409525 (*invariant decomposition of `ℂ[S_k^n]^{S_k}`*):
    1. **Structure and Orbit-Sum Basis**:
       - The diagonal conjugation action is inner conjugation by `diagEmbed π`.
       - `ℂ[S_k^n]^{S_k}` is closed under `ℂ`-scalar multiplication, is the centralizer of
         `Δ(S_k)` in `ℂ[S_k^n]`, and consists precisely of the elements constant on every
         `S_k`-conjugacy orbit in `S_k^n`.
       - The orbit sums `orbitSum O` over `S_k`-orbits `O ⊆ S_k^n` form a `ℂ`-basis of
         `ℂ[S_k^n]^{S_k}`.
    2. **Central Idempotent Transfer & Product Formula**:
       For any complete orthogonal family `{e_i}_{i : Fin m}` of central idempotents of
       `ℂ[S_k]`, the products `(tensorAlg (fun r => e (idx r))) * diagAlg (e j)` lie in
       `ℂ[S_k^n]^{S_k}`, are pairwise orthogonal central idempotents of `ℂ[S_k^n]^{S_k}`,
       and sum to `1`.
    3. **Commutativity vs. Non-commutativity**:
       For `n = 1` (all `k`), `ℂ[S_k^1]^{S_k} = Z(ℂ[S_k])` is commutative;
       for `k = 3, n = 3`, `ℂ[S_3^3]^{S_3}` is non-commutative.
    4. **Complete Centrally Primitive Idempotent Decomposition for `k = 3, n = 2`**:
       The three Frobenius idempotents `eS3 0, eS3 1, eS3 2` are centrally primitive in
       `ℂ[S_3]` and sum to `1`. Forming `P3 a b c = (tensorAlg ![eS3 a, eS3 b]) * diagAlg (eS3 c)`,
       precisely 11 triples are nonzero (the Kronecker-admissible triples), the remaining 16
       vanish, and the 11 nonzero elements form a complete orthogonal family of **centrally
       primitive idempotents** of `ℂ[S_3^2]^{S_3}` summing to `1`. -/
theorem main :
    -- Part 1: Structure and orbit-sum basis of ℂ[S_k^n]^{S_k}
    (∀ (k n : Nat),
      (∀ (c : ℂ) (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n → c • α ∈ invSubalg k n) ∧
      (∀ (π : Equiv.Perm (Fin k)) (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        conjAct π α = diagEmbed π * α * diagEmbed π⁻¹) ∧
      (∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n ↔ ∀ π : Equiv.Perm (Fin k), α * diagEmbed π = diagEmbed π * α) ∧
      (∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))),
        α ∈ invSubalg k n ↔
          ∀ (π : Equiv.Perm (Fin k)) (σ : Fin n → Equiv.Perm (Fin k)),
            α.coeff (diagConj π σ) = α.coeff σ) ∧
      (let orbits : Finset (Finset (Fin n → Equiv.Perm (Fin k))) :=
        (Finset.univ : Finset (Fin n → Equiv.Perm (Fin k))).image orbitFinset
       ∀ (α : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))), α ∈ invSubalg k n →
        ∃! c : Finset (Fin n → Equiv.Perm (Fin k)) → ℂ,
          (∀ O ∉ orbits, c O = 0) ∧
          α = ∑ O ∈ orbits, c O • orbitSum O)) ∧
    -- Part 2: General central idempotent product formula in ℂ[S_k^n]^{S_k}
    (∀ (k n m : Nat) (e : Fin m → GroupAlg ℂ (Equiv.Perm (Fin k))),
      (∀ i, IsCentralIdempotent (e i)) →
      (∀ i j, i ≠ j → e i * e j = 0) →
      (∑ i : Fin m, e i) = 1 →
      ∃ P : (Fin n → Fin m) → Fin m → invSubalg k n,
        (∀ idx j, (P idx j : GroupAlg ℂ (Fin n → Equiv.Perm (Fin k))) =
          tensorAlg (fun r => e (idx r)) * diagAlg (e j)) ∧
        (∀ idx j, IsCentralIdempotent (P idx j)) ∧
        (∀ idx₁ j₁ idx₂ j₂, (idx₁, j₁) ≠ (idx₂, j₂) → P idx₁ j₁ * P idx₂ j₂ = 0) ∧
        (∑ idx : Fin n → Fin m, ∑ j : Fin m, P idx j) = 1) ∧
    -- Part 3: Commutativity for n = 1 vs. non-commutativity for k = 3, n = 3
    ((∀ (k : Nat) (α β : invSubalg k 1), α * β = β * α) ∧
     (∃ α β : invSubalg 3 3, α * β ≠ β * α)) ∧
    -- Part 4: Complete explicit centrally primitive idempotent decomposition for k = 3, n = 2
    ((∀ i : Fin 3, IsCentrallyPrimitive (eS3 i)) ∧
     (∀ i j : Fin 3, i ≠ j → eS3 i * eS3 j = 0) ∧
     (∑ i : Fin 3, eS3 i) = 1 ∧
     ∃ P3 : Fin 3 → Fin 3 → Fin 3 → invSubalg 3 2,
       (∀ a b c : Fin 3, (P3 a b c : GroupAlg ℂ (Fin 2 → Equiv.Perm (Fin 3))) =
         tensorAlg ![eS3 a, eS3 b] * diagAlg (eS3 c)) ∧
       (∀ a b c : Fin 3,
         let adm : Prop :=
           (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 0 ∧ b = 2 ∧ c = 2) ∨
           (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨
           (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
           (a = 2 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2)
         (adm → IsCentrallyPrimitive (P3 a b c)) ∧ (¬ adm → P3 a b c = 0)) ∧
       (∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3,
         (a₁, b₁, c₁) ≠ (a₂, b₂, c₂) → P3 a₁ b₁ c₁ * P3 a₂ b₂ c₂ = 0) ∧
       (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, P3 a b c) = 1) := by
  sorry

end OMA.S_mo_409525

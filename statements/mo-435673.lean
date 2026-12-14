import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.GroupTheory.Perm.Sign

/-!
# Cubical vs. Simplicial Hochschild Cohomology (MO 435673)

For any commutative ring `R`, associative `R`-algebra `S`, `S`-bimodule `M`, and degree `n : ℕ`,
we define both:
- the normalized simplicial Hochschild cochain complex and its cohomology `HHSimplicial R S M n`,
- the normalized cubical Hochschild cochain complex (built from the `R`-linear cubical bar
  resolution whose `n`-cubes are families over `Equiv.Perm (Fin n)` compatible along every
  `2`-face square) and its cohomology `HHCubical R S M n`.

The main theorem establishes that `HHCubical R S M n` is `R`-linearly isomorphic to
`HHSimplicial R S M n` in every degree `n`.
-/

open scoped TensorProduct

namespace OMA.S_mo_435673

section BarComplex

variable (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]

/-- Bundled `(n + 1)`-fold tensor power of `S` over `R` together with its `R`-module structure. -/
noncomputable def tenPowData : (n : ℕ) → Σ (T : Type _) (_ : AddCommGroup T), Module R T
  | 0 => ⟨S, inferInstance, inferInstance⟩
  | n + 1 =>
      let prev := tenPowData n
      letI : AddCommGroup prev.1 := prev.2.1
      letI : Module R prev.1 := prev.2.2
      ⟨prev.1 ⊗[R] S, inferInstance, inferInstance⟩

/-- The `(n + 1)`-fold tensor power of `S` over `R`, with `TenPow R S 0 = S`. -/
abbrev TenPow (n : ℕ) : Type _ := (tenPowData R S n).1

noncomputable instance instAddCommGroupTenPow (n : ℕ) : AddCommGroup (TenPow R S n) :=
  (tenPowData R S n).2.1

noncomputable instance instModuleTenPow (n : ℕ) : Module R (TenPow R S n) :=
  (tenPowData R S n).2.2

/-- Left multiplication by `a : S` on the first `S`-factor of `TenPow R S n`. -/
noncomputable def smulLeft (a : S) : {n : ℕ} → TenPow R S n →ₗ[R] TenPow R S n
  | 0 => LinearMap.mulLeft R a
  | n + 1 => TensorProduct.map (smulLeft a (n := n)) LinearMap.id

/-- Right multiplication by `b : S` on the last `S`-factor of `TenPow R S n`. -/
noncomputable def smulRight (b : S) : {n : ℕ} → TenPow R S n →ₗ[R] TenPow R S n
  | 0 => LinearMap.mulRight R b
  | _ + 1 => TensorProduct.map LinearMap.id (LinearMap.mulRight R b)

/-- Multiply the last two `S`-factors of `TenPow R S (n + 1)`. -/
noncomputable def mulLast {n : ℕ} : TenPow R S (n + 1) →ₗ[R] TenPow R S n :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun s => smulRight R S s x
          map_add' := fun s₁ s₂ => by
            cases n with
            | zero =>
                let x' : S := x
                exact mul_add x' s₁ s₂
            | succ m =>
                let x' : TenPow R S m ⊗[R] S := x
                have h : LinearMap.mulRight R (s₁ + s₂) =
                    LinearMap.mulRight R s₁ + LinearMap.mulRight R s₂ := by
                  ext y; simp [mul_add]
                change TensorProduct.map LinearMap.id (LinearMap.mulRight R (s₁ + s₂)) x' =
                  TensorProduct.map LinearMap.id (LinearMap.mulRight R s₁) x' +
                  TensorProduct.map LinearMap.id (LinearMap.mulRight R s₂) x'
                rw [h, TensorProduct.map_add_right, LinearMap.add_apply]
          map_smul' := fun r s => by
            cases n with
            | zero =>
                let x' : S := x
                exact mul_smul_comm r x' s
            | succ m =>
                let x' : TenPow R S m ⊗[R] S := x
                have h : LinearMap.mulRight R (r • s) = r • LinearMap.mulRight R s := by
                  ext y; simp
                change TensorProduct.map LinearMap.id (LinearMap.mulRight R (r • s)) x' =
                  r • TensorProduct.map LinearMap.id (LinearMap.mulRight R s) x'
                rw [h, TensorProduct.map_smul_right, LinearMap.smul_apply] }
      map_add' := fun x₁ x₂ => by ext s; simp
      map_smul' := fun r x => by ext s; simp }

/-- Multiply slots `k` and `k + 1` of `TenPow R S (n + 1)` (0-indexed among the `n + 2` factors of `S`). -/
noncomputable def mulSlot : {n : ℕ} → Fin (n + 1) → TenPow R S (n + 1) →ₗ[R] TenPow R S n
  | 0, _ => mulLast R S
  | _ + 1, k =>
      Fin.lastCases (mulLast R S) (fun j => TensorProduct.map (mulSlot j) LinearMap.id) k

/-- Insert `1 : S` immediately after slot `p : Fin (m + 1)` of `TenPow R S m`. -/
noncomputable def insOneAfter : {m : ℕ} → Fin (m + 1) → TenPow R S m →ₗ[R] TenPow R S (m + 1)
  | 0, _ => (TensorProduct.mk R S S).flip 1
  | m + 1, p =>
      Fin.lastCases
        ((TensorProduct.mk R (TenPow R S (m + 1)) S).flip 1)
        (fun q => TensorProduct.map (insOneAfter q) LinearMap.id)
        p

/-- The `n`-th simplicial bar bimodule `B_n^△(S) = S ⊗_R S^{⊗ n} ⊗_R S`, realized as
`TenPow R S (n + 1)`. -/
abbrev BarMod (n : ℕ) : Type _ := TenPow R S (n + 1)

/-- Insert `1 : S` at internal slot `p : Fin (n + 1)` of `BarMod R S n` (between the outer `S`-factors). -/
noncomputable def insOne {n : ℕ} (p : Fin (n + 1)) : BarMod R S n →ₗ[R] BarMod R S (n + 1) :=
  insOneAfter R S p.castSucc

/-- The simplicial bar boundary `∂_△ : BarMod R S (n + 1) →ₗ[R] BarMod R S n`. -/
noncomputable def bdyTri (n : ℕ) : BarMod R S (n + 1) →ₗ[R] BarMod R S n :=
  ∑ k : Fin (n + 2), ((-1 : ℤ) ^ k.val) • mulSlot R S k

/-- Remove `i : Fin (n + 1)` from `x : Fin (n + 1)` when `x ≠ i`, inverse to `i.succAbove`. -/
def finRemove {n : ℕ} (i x : Fin (n + 1)) (h : x ≠ i) : Fin n :=
  if hlt : x < i then
    ⟨x.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩
  else
    ⟨x.val - 1, by
      have hgt : i.val < x.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => h (Fin.ext heq.symm))
      omega⟩

/-- Prepend `i : Fin (n + 1)` to a permutation `ρ : Equiv.Perm (Fin n)`. -/
def permCons {n : ℕ} (i : Fin (n + 1)) (ρ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cons i (fun k => i.succAbove (ρ k))
  invFun := fun x => if h : x = i then 0 else (ρ.symm (finRemove i x h)).succ
  left_inv := fun k => by
    refine Fin.cases ?_ ?_ k
    · simp
    · intro j
      have hne : i.succAbove (ρ j) ≠ i := Fin.succAbove_ne i (ρ j)
      simp only [Fin.cons_succ, dif_neg hne]
      congr 1
      have hrem : finRemove i (i.succAbove (ρ j)) hne = ρ j := by
        unfold finRemove
        by_cases hlt : i.succAbove (ρ j) < i
        · rw [dif_pos hlt]
          have hc : (ρ j).castSucc < i := (Fin.succAbove_lt_iff_castSucc_lt i (ρ j)).mp hlt
          ext; simp [Fin.succAbove_of_castSucc_lt i (ρ j) hc]
        · rw [dif_neg hlt]
          have hle : i ≤ (ρ j).castSucc := by rwa [← not_lt, ← Fin.succAbove_lt_iff_castSucc_lt i (ρ j)]
          ext; simp [Fin.succAbove_of_le_castSucc i (ρ j) hle]
      rw [hrem, Equiv.symm_apply_apply]
  right_inv := fun x => by
    by_cases h : x = i
    · subst h; simp
    · simp only [dif_neg h, Fin.cons_succ, Equiv.apply_symm_apply]
      unfold finRemove
      split_ifs with hlt
      · have hc : (⟨x.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩ : Fin n).castSucc < i := hlt
        rw [Fin.succAbove_of_castSucc_lt i _ hc]; ext; rfl
      · have hgt : i.val < x.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => h (Fin.ext heq.symm))
        have hle : i ≤ (⟨x.val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [Fin.succAbove_of_le_castSucc i _ hle]; ext; simp; omega

/-- Append `i : Fin (n + 1)` to a permutation `ρ : Equiv.Perm (Fin n)`. -/
def permSnoc {n : ℕ} (ρ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.snoc (fun k => i.succAbove (ρ k)) i
  invFun := fun x => if h : x = i then Fin.last n else (ρ.symm (finRemove i x h)).castSucc
  left_inv := fun k => by
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro j
      have hne : i.succAbove (ρ j) ≠ i := Fin.succAbove_ne i (ρ j)
      simp only [Fin.snoc_castSucc, dif_neg hne]
      congr 1
      have hrem : finRemove i (i.succAbove (ρ j)) hne = ρ j := by
        unfold finRemove
        by_cases hlt : i.succAbove (ρ j) < i
        · rw [dif_pos hlt]
          have hc : (ρ j).castSucc < i := (Fin.succAbove_lt_iff_castSucc_lt i (ρ j)).mp hlt
          ext; simp [Fin.succAbove_of_castSucc_lt i (ρ j) hc]
        · rw [dif_neg hlt]
          have hle : i ≤ (ρ j).castSucc := by rwa [← not_lt, ← Fin.succAbove_lt_iff_castSucc_lt i (ρ j)]
          ext; simp [Fin.succAbove_of_le_castSucc i (ρ j) hle]
      rw [hrem, Equiv.symm_apply_apply]
  right_inv := fun x => by
    by_cases h : x = i
    · subst h; simp
    · simp only [dif_neg h, Fin.snoc_castSucc, Equiv.apply_symm_apply]
      unfold finRemove
      split_ifs with hlt
      · have hc : (⟨x.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ i.isLt)⟩ : Fin n).castSucc < i := hlt
        rw [Fin.succAbove_of_castSucc_lt i _ hc]; ext; rfl
      · have hgt : i.val < x.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => h (Fin.ext heq.symm))
        have hle : i ≤ (⟨x.val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [Fin.succAbove_of_le_castSucc i _ hle]; ext; simp; omega

/-- Remove the value `i` from a permutation `π : Equiv.Perm (Fin (n + 1))`, obtaining a
permutation of `Fin n`. -/
def permRemoveVal {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : Equiv.Perm (Fin n) where
  toFun k := finRemove i (π ((π.symm i).succAbove k)) (fun heq =>
    Fin.succAbove_ne (π.symm i) k (π.injective (heq.trans (π.apply_symm_apply i).symm)))
  invFun j := finRemove (π.symm i) (π.symm (i.succAbove j)) (fun heq =>
    Fin.succAbove_ne i j (π.symm.injective heq))
  left_inv k := by
    have hsucc : ∀ (m : Fin (n + 1)) (x : Fin (n + 1)) (hx : x ≠ m),
        m.succAbove (finRemove m x hx) = x := fun m x hx => by
      unfold finRemove
      split_ifs with hlt
      · have hc : (⟨x.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ m.isLt)⟩ : Fin n).castSucc < m := hlt
        rw [Fin.succAbove_of_castSucc_lt m _ hc]; ext; rfl
      · have hgt : m.val < x.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hx (Fin.ext heq.symm))
        have hle : m ≤ (⟨x.val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [Fin.succAbove_of_le_castSucc m _ hle]; ext; simp; omega
    have hrem : ∀ (m : Fin (n + 1)) (j : Fin n),
        finRemove m (m.succAbove j) (Fin.succAbove_ne m j) = j := fun m j => by
      unfold finRemove
      by_cases hlt : m.succAbove j < m
      · rw [dif_pos hlt]
        have hc : j.castSucc < m := (Fin.succAbove_lt_iff_castSucc_lt m j).mp hlt
        ext; simp [Fin.succAbove_of_castSucc_lt m j hc]
      · rw [dif_neg hlt]
        have hle : m ≤ j.castSucc := by rwa [← not_lt, ← Fin.succAbove_lt_iff_castSucc_lt m j]
        ext; simp [Fin.succAbove_of_le_castSucc m j hle]
    dsimp only
    simp_rw [hsucc, Equiv.symm_apply_apply]
    exact hrem (π.symm i) k
  right_inv j := by
    have hsucc : ∀ (m : Fin (n + 1)) (x : Fin (n + 1)) (hx : x ≠ m),
        m.succAbove (finRemove m x hx) = x := fun m x hx => by
      unfold finRemove
      split_ifs with hlt
      · have hc : (⟨x.val, lt_of_lt_of_le hlt (Nat.le_of_lt_succ m.isLt)⟩ : Fin n).castSucc < m := hlt
        rw [Fin.succAbove_of_castSucc_lt m _ hc]; ext; rfl
      · have hgt : m.val < x.val := lt_of_le_of_ne (not_lt.mp hlt) (fun heq => hx (Fin.ext heq.symm))
        have hle : m ≤ (⟨x.val - 1, by omega⟩ : Fin n).castSucc := by
          rw [Fin.le_iff_val_le_val]; simp; omega
        rw [Fin.succAbove_of_le_castSucc m _ hle]; ext; simp; omega
    have hrem : ∀ (m : Fin (n + 1)) (k : Fin n),
        finRemove m (m.succAbove k) (Fin.succAbove_ne m k) = k := fun m k => by
      unfold finRemove
      by_cases hlt : m.succAbove k < m
      · rw [dif_pos hlt]
        have hc : k.castSucc < m := (Fin.succAbove_lt_iff_castSucc_lt m k).mp hlt
        ext; simp [Fin.succAbove_of_castSucc_lt m k hc]
      · rw [dif_neg hlt]
        have hle : m ≤ k.castSucc := by rwa [← not_lt, ← Fin.succAbove_lt_iff_castSucc_lt m k]
        ext; simp [Fin.succAbove_of_le_castSucc m k hle]
    dsimp only
    simp_rw [hsucc, Equiv.apply_symm_apply]
    exact hrem i j

/-- The `n`-th `R`-linear cubical bar bimodule `B_n^□(S)`: families `w : Perm (Fin n) → BarMod R S n`
satisfying the `2`-face square compatibility condition along every adjacent transposition. -/
noncomputable def CubicalBar (n : ℕ) : Submodule R (Equiv.Perm (Fin n) → BarMod R S n) where
  carrier := {w | ∀ (π : Equiv.Perm (Fin n)) (k : Fin (n - 1)),
    mulSlot R S ⟨k.val + 1, by omega⟩ (w π) =
    mulSlot R S ⟨k.val + 1, by omega⟩
      (w (π * Equiv.swap (⟨k.val, by omega⟩ : Fin n) (⟨k.val + 1, by omega⟩ : Fin n)))}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun ha hb π k => by
    simp only [Pi.add_apply, map_add, ha π k, hb π k]
  smul_mem' := fun r _ ha π k => by
    simp only [Pi.smul_apply, map_smul, ha π k]

/-- Pointwise left `S`-action on `CubicalBar R S n`. -/
noncomputable def cubSmulLeft {n : ℕ} (a : S) (w : CubicalBar R S n) :
    Equiv.Perm (Fin n) → BarMod R S n :=
  fun π => smulLeft R S a (w.val π)

/-- Pointwise right `S`-action on `CubicalBar R S n`. -/
noncomputable def cubSmulRight {n : ℕ} (b : S) (w : CubicalBar R S n) :
    Equiv.Perm (Fin n) → BarMod R S n :=
  fun π => smulRight R S b (w.val π)

/-- Raw cubical bar boundary `∂_□ : CubicalBar R S (n + 1) →ₗ[R] (Perm (Fin n) → BarMod R S n)`. -/
noncomputable def bdySqRaw (n : ℕ) :
    CubicalBar R S (n + 1) →ₗ[R] (Equiv.Perm (Fin n) → BarMod R S n) where
  toFun w ρ :=
    ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) •
      (mulSlot R S 0 (w.val (permCons i ρ)) -
       mulSlot R S (Fin.last (n + 1)) (w.val (permSnoc ρ i)))
  map_add' w₁ w₂ := by
    ext ρ
    simp only [Submodule.coe_add, Pi.add_apply, map_add, add_sub_add_comm, smul_add,
      Finset.sum_add_distrib]
  map_smul' r w := by
    ext ρ
    simp only [SetLike.val_smul, Pi.smul_apply, map_smul, ← smul_sub, RingHom.id_apply]
    change ∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) •
      (LinearMap.lsmul R (BarMod R S n) r
        (mulSlot R S 0 (w.val (permCons i ρ)) -
         mulSlot R S (Fin.last (n + 1)) (w.val (permSnoc ρ i)))) =
      LinearMap.lsmul R (BarMod R S n) r
        (∑ i : Fin (n + 1), ((-1 : ℤ) ^ i.val) •
          (mulSlot R S 0 (w.val (permCons i ρ)) -
           mulSlot R S (Fin.last (n + 1)) (w.val (permSnoc ρ i))))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (map_zsmul (LinearMap.lsmul R (BarMod R S n) r) _ _).symm

/-- Cubical degeneracy map `s_i : CubicalBar R S n → (Perm (Fin (n + 1)) → BarMod R S (n + 1))`. -/
noncomputable def degenSqRaw {n : ℕ} (i : Fin (n + 1)) (w : CubicalBar R S n) :
    Equiv.Perm (Fin (n + 1)) → BarMod R S (n + 1) :=
  fun π => insOne R S (π.symm i) (w.val (permRemoveVal π i))

end BarComplex

section Cohomology

variable (R : Type*) [CommRing R] (S : Type*) [Ring S] [Algebra R S]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [Module Sᵐᵒᵖ M]
variable [IsScalarTower R S M] [IsScalarTower R Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ M]

/-- Normalized simplicial Hochschild `n`-cochains: `S`-bimodule homomorphisms
`BarMod R S n →ₗ[R] M` vanishing on all simplicial degeneracies `insOne`. -/
noncomputable def SimpCochainSub (n : ℕ) : Submodule R (BarMod R S n →ₗ[R] M) where
  carrier := {f |
    (∀ a x, f (smulLeft R S a x) = a • f x) ∧
    (∀ b x, f (smulRight R S b x) = MulOpposite.op b • f x) ∧
    (∀ (k : ℕ) (hk : n = k + 1) (p : Fin (k + 1)) (x : BarMod R S k),
      f (hk ▸ insOne R S p x) = 0)}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ _ => by simp⟩
  add_mem' := fun ⟨hl₁, hr₁, hd₁⟩ ⟨hl₂, hr₂, hd₂⟩ =>
    ⟨fun a x => by simp [hl₁, hl₂],
     fun b x => by simp [hr₁, hr₂],
     fun k hk p x => by simp [hd₁ k hk p x, hd₂ k hk p x]⟩
  smul_mem' := fun r f ⟨hl, hr, hd⟩ =>
    ⟨fun a x => by
      simp only [LinearMap.smul_apply, hl a x]
      rw [← smul_assoc, Algebra.smul_def, Algebra.commutes, mul_smul, ← algebraMap_smul S r],
     fun b x => by
      simp only [LinearMap.smul_apply, hr b x]
      rw [← smul_assoc]
      have hcomm : r • MulOpposite.op b = MulOpposite.op b * MulOpposite.op (algebraMap R S r) := by
        rw [← MulOpposite.op_smul, Algebra.smul_def, MulOpposite.op_mul]
      rw [hcomm, mul_smul]
      have h1 : MulOpposite.op (algebraMap R S r) • f x = r • f x := by
        have h2 : MulOpposite.op (algebraMap R S r) = r • (1 : Sᵐᵒᵖ) := by
          rw [← MulOpposite.op_one, ← MulOpposite.op_smul, Algebra.smul_def, mul_one]
        rw [h2, smul_assoc, one_smul]
      rw [h1],
     fun k hk p x => by simp [hd k hk p x]⟩

/-- Ambient simplicial coboundary map `d_△^n`. -/
noncomputable def dSimpPre (n : ℕ) :
    (BarMod R S n →ₗ[R] M) →ₗ[R] (BarMod R S (n + 1) →ₗ[R] M) where
  toFun f := f.comp (bdyTri R S n)
  map_add' f₁ f₂ := by ext x; simp
  map_smul' r f := by ext x; simp

/-- Normalized simplicial Hochschild `n`-cocycles. -/
noncomputable def SimpCocycles (n : ℕ) : Submodule R (BarMod R S n →ₗ[R] M) :=
  SimpCochainSub R S M n ⊓ LinearMap.ker (dSimpPre R S M n)

/-- Normalized simplicial Hochschild `n`-coboundaries. -/
noncomputable def SimpCoboundaries : (n : ℕ) → Submodule R (BarMod R S n →ₗ[R] M)
  | 0 => ⊥
  | n + 1 => Submodule.map (dSimpPre R S M n) (SimpCochainSub R S M n)

/-- The `n`-th simplicial Hochschild cohomology `R`-module `HH^n_{R,△}(S; M)`. -/
noncomputable abbrev HHSimplicial (n : ℕ) : Type _ :=
  SimpCocycles R S M n ⧸
    Submodule.comap (SimpCocycles R S M n).subtype (SimpCoboundaries R S M n)

/-- Normalized cubical Hochschild `n`-cochains: `S`-bimodule homomorphisms
`CubicalBar R S n →ₗ[R] M` vanishing on all cubical degeneracies `degenSqRaw`. -/
noncomputable def CubCochainSub (n : ℕ) : Submodule R (CubicalBar R S n →ₗ[R] M) where
  carrier := {g |
    (∀ a (w : CubicalBar R S n) (hw : cubSmulLeft R S a w ∈ CubicalBar R S n),
      g ⟨cubSmulLeft R S a w, hw⟩ = a • g w) ∧
    (∀ b (w : CubicalBar R S n) (hw : cubSmulRight R S b w ∈ CubicalBar R S n),
      g ⟨cubSmulRight R S b w, hw⟩ = MulOpposite.op b • g w) ∧
    (∀ (k : ℕ) (hk : n = k + 1) (i : Fin (k + 1)) (w : CubicalBar R S k)
      (hd : degenSqRaw R S i w ∈ CubicalBar R S (k + 1)),
      g (hk ▸ ⟨degenSqRaw R S i w, hd⟩) = 0)}
  zero_mem' := ⟨fun _ _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩
  add_mem' := fun ⟨hl₁, hr₁, hd₁⟩ ⟨hl₂, hr₂, hd₂⟩ =>
    ⟨fun a w hw => by simp [hl₁, hl₂],
     fun b w hw => by simp [hr₁, hr₂],
     fun k hk i w hd => by simp [hd₁ k hk i w hd, hd₂ k hk i w hd]⟩
  smul_mem' := fun r g ⟨hl, hr, hdeg⟩ =>
    ⟨fun a w hw => by
      simp only [LinearMap.smul_apply, hl a w hw]
      rw [← smul_assoc, Algebra.smul_def, Algebra.commutes, mul_smul, ← algebraMap_smul S r],
     fun b w hw => by
      simp only [LinearMap.smul_apply, hr b w hw]
      rw [← smul_assoc]
      have hcomm : r • MulOpposite.op b = MulOpposite.op b * MulOpposite.op (algebraMap R S r) := by
        rw [← MulOpposite.op_smul, Algebra.smul_def, MulOpposite.op_mul]
      rw [hcomm, mul_smul]
      have h1 : MulOpposite.op (algebraMap R S r) • g w = r • g w := by
        have h2 : MulOpposite.op (algebraMap R S r) = r • (1 : Sᵐᵒᵖ) := by
          rw [← MulOpposite.op_one, ← MulOpposite.op_smul, Algebra.smul_def, mul_one]
        rw [h2, smul_assoc, one_smul]
      rw [h1],
     fun k hk i w hd => by simp [hdeg k hk i w hd]⟩

/-- Normalized cubical Hochschild `n`-cocycles. -/
noncomputable def CubCocycles (n : ℕ) : Submodule R (CubicalBar R S n →ₗ[R] M) :=
  CubCochainSub R S M n ⊓
    { carrier := {g | ∀ (w : CubicalBar R S (n + 1)) (hw : bdySqRaw R S n w ∈ CubicalBar R S n),
        g ⟨bdySqRaw R S n w, hw⟩ = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun h₁ h₂ w hw => by simp [h₁ w hw, h₂ w hw]
      smul_mem' := fun r _ h w hw => by simp [h w hw] }

/-- Normalized cubical Hochschild `n`-coboundaries. -/
noncomputable def CubCoboundaries : (n : ℕ) → Submodule R (CubicalBar R S n →ₗ[R] M)
  | 0 => ⊥
  | n + 1 =>
      { carrier := {h | ∃ g ∈ CubCochainSub R S M n,
          ∀ (w : CubicalBar R S (n + 1)) (hw : bdySqRaw R S n w ∈ CubicalBar R S n),
            h w = g ⟨bdySqRaw R S n w, hw⟩}
        zero_mem' := ⟨0, Submodule.zero_mem _, fun _ _ => by simp⟩
        add_mem' := fun ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩ =>
          ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, fun w hw => by simp [h₁ w hw, h₂ w hw]⟩
        smul_mem' := fun r _ ⟨g, hg, h⟩ =>
          ⟨r • g, Submodule.smul_mem _ r hg, fun w hw => by simp [h w hw]⟩ }

/-- The `n`-th cubical Hochschild cohomology `R`-module `HH^n_{R,□}(S; M)`. -/
noncomputable abbrev HHCubical (n : ℕ) : Type _ :=
  CubCocycles R S M n ⧸
    Submodule.comap (CubCocycles R S M n).subtype (CubCoboundaries R S M n)

end Cohomology

/-- For every commutative ring `R`, associative `R`-algebra `S`, `S`-bimodule `M`, and degree
`n : ℕ`, the cubical Hochschild cohomology `R`-module `HHCubical R S M n` is `R`-linearly
isomorphic to the simplicial Hochschild cohomology `R`-module `HHSimplicial R S M n`. -/
theorem main :
    ∀ (R : Type*) [CommRing R]
      (S : Type*) [Ring S] [Algebra R S]
      (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [Module Sᵐᵒᵖ M]
      [IsScalarTower R S M] [IsScalarTower R Sᵐᵒᵖ M] [SMulCommClass S Sᵐᵒᵖ M]
      (n : ℕ),
      Nonempty (HHCubical R S M n ≃ₗ[R] HHSimplicial R S M n) := by
  sorry

end OMA.S_mo_435673

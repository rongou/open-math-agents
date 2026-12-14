import OMAStatements.S_mo_262982
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace OMA.S_mo_262982
namespace Proof

open scoped BigOperators
section Differential

variable {k A M : Type} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]

private def merge (i : ℕ) (a : ℕ → A) (j : ℕ) : A :=
  if j < i then a j else if j = i then a i * a (i + 1) else a (j + 1)

private theorem merge_merge (a : ℕ → A) (i j : ℕ) (h : i ≤ j) :
    merge j (merge i a) = merge i (merge (j + 1) a) := by
  funext t
  unfold merge
  split_ifs <;> try omega
  all_goals simp only [mul_assoc]
  all_goals repeat' first | omega | rfl | congr 1

variable [SMulCommClass A Aᵐᵒᵖ M]

private def evalPad {n : ℕ} (f : HochschildCochain k A M n) (a : ℕ → A) : M :=
  a 0 • (MulOpposite.op (a (n + 1)) • f (fun j => a (j.val + 1)))

private theorem evalPad_diff {n : ℕ} (f : HochschildCochain k A M n) (a : ℕ → A) :
    evalPad (hochschildDiff k A M n f) a =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val • evalPad f (merge i.val a) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hleft : (fun j : Fin n => merge 0 a (j.val + 1)) =
      (fun j => a (j.val + 1 + 1)) := by
    funext j
    simp [merge]
  have hright : (fun j : Fin n => merge (n + 1) a (j.val + 1)) =
      (fun j => a (j.val + 1)) := by
    funext j
    have h : j.val + 1 < n + 1 := by omega
    simp [merge, h]
  have hmid (i : Fin n) : mulAt i (fun j : Fin (n + 1) => a (j.val + 1)) =
      (fun j => merge (i.val + 1) a (j.val + 1)) := by
    funext j
    simp only [mulAt, merge, Fin.val_castSucc, Fin.val_succ, Nat.add_lt_add_iff_right,
      Nat.add_right_cancel_iff]
  have hlast (i : Fin n) : n + 1 ≠ i.val + 1 := by omega
  have hlast' (i : Fin n) : ¬ n + 1 < i.val + 1 := by omega
  have hop (x y : A) (z : M) :
      MulOpposite.op x • (y • z) = y • (MulOpposite.op x • z) :=
    (smul_comm y (MulOpposite.op x) z).symm
  have hscalar (x : A) (c : k) (z : M) : x • (c • z) = c • (x • z) :=
    smul_algebra_smul_comm _ _ _
  have hopscalar (x : A) (c : k) (z : M) :
      MulOpposite.op x • (c • z) = c • (MulOpposite.op x • z) := (smul_comm c _ _).symm
  change a 0 • (MulOpposite.op (a (n + 2)) •
    (a 1 • f (fun j => a (j.val + 1 + 1)) +
      (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • f (mulAt i (fun j => a (j.val + 1)))) +
      (-1 : k) ^ (n + 1) • (MulOpposite.op (a (n + 1)) • f (fun j => a (j.val + 1))))) = _
  simp only [evalPad, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
    pow_zero, one_smul, smul_add, Finset.smul_sum, hmid, hleft, hright]
  simp only [merge, Nat.zero_lt_succ, Nat.lt_irrefl, Nat.not_lt_zero, Nat.succ_ne_zero,
    hlast, hlast', if_true, if_false]
  simp only [add_assoc]
  simp only [hopscalar, hscalar, hop, ← mul_smul, ← MulOpposite.op_mul]

private def swapFaces {n : ℕ} (p : Fin (n + 3) × Fin (n + 2)) :
    Fin (n + 3) × Fin (n + 2) :=
  if h : p.1.val ≤ p.2.val then
    (p.2.succ, ⟨p.1.val, h.trans_lt p.2.isLt⟩)
  else
    (p.2.castSucc, ⟨p.1.val - 1, by have := p.1.isLt; omega⟩)

private theorem swapFaces_invol {n : ℕ} (p : Fin (n + 3) × Fin (n + 2)) :
    swapFaces (swapFaces p) = p := by
  rcases p with ⟨i, j⟩
  unfold swapFaces
  split <;> rename_i h
  all_goals simp only [Prod.fst, Prod.snd] at h
  · have h' : ¬ j.val + 1 ≤ i.val := by omega
    simp only [Fin.val_succ, h', dif_neg]
    congr 1 <;> apply Fin.ext <;> simp <;> omega
  · have h' : j.val ≤ i.val - 1 := by omega
    simp only [Fin.val_castSucc, h', dif_pos]
    congr 1 <;> apply Fin.ext <;> simp <;> omega

private theorem sumFaces {n : ℕ} (F : (ℕ → A) → M) (a : ℕ → A) :
    (∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
      (-1 : k) ^ i.val • ((-1 : k) ^ j.val • F (merge j.val (merge i.val a)))) = 0 := by
  classical
  rw [← Fintype.sum_prod_type (fun p : Fin (n + 3) × Fin (n + 2) =>
    (-1 : k) ^ p.1.val • ((-1 : k) ^ p.2.val • F (merge p.2.val (merge p.1.val a))))]
  let T (p : Fin (n + 3) × Fin (n + 2)) : M :=
    (-1 : k) ^ (p.1.val + p.2.val) • F (merge p.2.val (merge p.1.val a))
  simp only [← mul_smul, ← pow_add]
  change ∑ p, T p = 0
  have hcancel (i : Fin (n + 3)) (j : Fin (n + 2)) (h : i.val ≤ j.val) :
      T (i, j) + T (swapFaces (i, j)) = 0 := by
    simp only [T, swapFaces, dif_pos h, Fin.val_succ]
    rw [merge_merge a _ _ h, show j.val + 1 + i.val = i.val + j.val + 1 by omega,
      pow_succ, mul_smul, neg_one_smul, smul_neg, add_neg_cancel]
  apply Finset.sum_involution (fun p _ => swapFaces p)
  · rintro ⟨i, j⟩ _
    by_cases h : i.val ≤ j.val
    · exact hcancel i j h
    · have h' : (swapFaces (i, j)).1.val ≤ (swapFaces (i, j)).2.val := by
        simp only [swapFaces, dif_neg h, Fin.val_castSucc]
        omega
      have hh := hcancel (swapFaces (i, j)).1 (swapFaces (i, j)).2 h'
      rw [Prod.mk.eta, swapFaces_invol, add_comm] at hh
      exact hh
  · rintro ⟨i, j⟩ _ _ he
    have hv := congrArg (fun p : Fin (n + 3) × Fin (n + 2) => p.1.val) he
    by_cases h : i.val ≤ j.val
    · simp only [swapFaces, dif_pos h, Fin.val_succ] at hv
      omega
    · simp only [swapFaces, dif_neg h, Fin.val_castSucc] at hv
      omega
  · simp
  · intro p _; exact swapFaces_invol p

private theorem differential_sq (n : ℕ) :
    (hochschildDiff k A M (n + 1)).comp (hochschildDiff k A M n) = 0 := by
  apply LinearMap.ext
  intro f
  apply MultilinearMap.ext
  intro x
  let a (j : ℕ) : A := if h : j - 1 < n + 2 then
    if j = 0 then 1 else x ⟨j - 1, h⟩
    else 1
  have h : evalPad (hochschildDiff k A M (n + 1) (hochschildDiff k A M n f)) a = 0 := by
    simp_rw [evalPad_diff, Finset.smul_sum]
    exact sumFaces (k := k) (evalPad f) a
  simpa [evalPad, a] using h

end Differential

section Maps

variable {k A B : Type} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {M N : Type} [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module B N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass k Bᵐᵒᵖ N]

private def onC (f : A →ₐ[k] B) (g : N →ₗ[k] M) (n : ℕ) :
    HochschildCochain k B N n →ₗ[k] HochschildCochain k A M n where
  toFun c := g.compMultilinearMap (c.compLinearMap (fun _ => f.toLinearMap))
  map_add' _ _ := MultilinearMap.ext fun _ => g.map_add _ _
  map_smul' _ _ := MultilinearMap.ext fun _ => g.map_smul _ _

private theorem onC_diff (f : A →ₐ[k] B) (g : N →ₗ[k] M)
    (hl : ∀ (a : A) (x : N), g (f a • x) = a • g x)
    (hr : ∀ (a : A) (x : N), g (MulOpposite.op (f a) • x) = MulOpposite.op a • g x)
    (n : ℕ) (c : HochschildCochain k B N n) :
    onC f g (n + 1) (hochschildDiff k B N n c) =
      hochschildDiff k A M n (onC f g n c) := by
  apply MultilinearMap.ext
  intro a
  have hm (i : Fin n) : mulAt i (fun j => f (a j)) = fun j => f (mulAt i a j) := by
    funext j
    unfold mulAt
    split_ifs <;> simp
  change g (f (a 0) • c (fun j => f (a j.succ)) +
    (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • c (mulAt i (fun j => f (a j)))) +
    (-1 : k) ^ (n + 1) • (MulOpposite.op (f (a (Fin.last n))) •
      c (fun j => f (a j.castSucc)))) =
    a 0 • g (c (fun j => f (a j.succ))) +
    (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • g (c (fun j => f (mulAt i a j)))) +
    (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) •
      g (c (fun j => f (a j.castSucc))))
  simp only [map_add, map_sum, map_smul, hl, hr, hm]

private abbrev Z (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] (n : ℕ) :=
  LinearMap.ker (hochschildDiff k A M n)

private abbrev Bound (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] (n : ℕ) :=
  Submodule.comap (Z k A M (n + 1)).subtype (LinearMap.range (hochschildDiff k A M n))

private def onZ (F : ∀ n, HochschildCochain k B N n →ₗ[k] HochschildCochain k A M n)
    (hF : ∀ n c, F (n + 1) (hochschildDiff k B N n c) = hochschildDiff k A M n (F n c))
    (n : ℕ) : Z k B N n →ₗ[k] Z k A M n :=
  ((F n).comp (Z k B N n).subtype).codRestrict _ fun x => by
    change hochschildDiff k A M n (F n x.val) = 0
    rw [← hF, LinearMap.mem_ker.mp x.property, map_zero]

private def onHH (F : ∀ n, HochschildCochain k B N n →ₗ[k] HochschildCochain k A M n)
    (hF : ∀ n c, F (n + 1) (hochschildDiff k B N n c) = hochschildDiff k A M n (F n c)) :
    ∀ n, HochschildCohomology k B N n →ₗ[k] HochschildCohomology k A M n
  | 0 => onZ F hF 0
  | n + 1 => (Bound k B N n).mapQ (Bound k A M n) (onZ F hF (n + 1)) (by
      intro x hx
      change ∃ v, hochschildDiff k B N n v = x.val at hx
      obtain ⟨v, hv⟩ := hx
      change ∃ w, hochschildDiff k A M n w = F (n + 1) x.val
      exact ⟨F n v, (hF n v).symm.trans (congrArg (F (n + 1)) hv)⟩)

private def rep : ∀ n, Z k A M n →ₗ[k] HochschildCohomology k A M n
  | 0 => LinearMap.id
  | n + 1 => (Bound k A M n).mkQ

private theorem rep_surj (n : ℕ) : Function.Surjective (rep (k := k) (A := A) (M := M) n) := by
  cases n with
  | zero => exact fun x => ⟨x, rfl⟩
  | succ n => exact (Bound k A M n).mkQ_surjective

private theorem onHH_rep
    (F : ∀ n, HochschildCochain k B N n →ₗ[k] HochschildCochain k A M n)
    (hF : ∀ n c, F (n + 1) (hochschildDiff k B N n c) = hochschildDiff k A M n (F n c))
    (n : ℕ) (x : Z k B N n) :
    onHH F hF n (rep n x) = rep n (onZ F hF n x) := by
  cases n <;> rfl

private def dualPull (f : A →ₐ[k] B) : DualBimodule k B →ₗ[k] DualBimodule k A where
  toFun x := ⟨x.toDual.comp f.toLinearMap⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dualMap (f : A →ₐ[k] B) (n : ℕ) :
    HochschildCohomology k B (DualBimodule k B) n →ₗ[k]
      HochschildCohomology k A (DualBimodule k A) n :=
  onHH (onC f (dualPull f)) (onC_diff f (dualPull f)
    (fun a x => congrArg DualBimodule.mk (LinearMap.ext fun y => congrArg x.toDual (map_mul f y a).symm))
    (fun a x => congrArg DualBimodule.mk (LinearMap.ext fun y => congrArg x.toDual (map_mul f a y).symm))) n

private theorem dualMap_id (n : ℕ) : dualMap (AlgHom.id k A) n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := rep_surj n x
  unfold dualMap
  rw [onHH_rep]
  apply congrArg (rep n)
  apply Subtype.ext
  apply MultilinearMap.ext
  intro a
  apply congrArg DualBimodule.mk
  exact LinearMap.ext fun _ => rfl

variable {C : Type} [Ring C] [Algebra k C]

private theorem dualMap_comp (f : A →ₐ[k] B) (g : B →ₐ[k] C) (n : ℕ) :
    dualMap (g.comp f) n = (dualMap f n).comp (dualMap g n) := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := rep_surj n x
  simp only [LinearMap.comp_apply, dualMap, onHH_rep]
  apply congrArg (rep n)
  apply Subtype.ext
  apply MultilinearMap.ext
  intro a
  apply congrArg DualBimodule.mk
  exact LinearMap.ext fun _ => rfl

end Maps

section Coefficients

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]
  {M N : Type}
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass k Aᵐᵒᵖ N]

private def coeff (e : M ≃ₗ[k] N)
    (hl : ∀ (a : A) (x : M), e (a • x) = a • e x)
    (hr : ∀ (a : Aᵐᵒᵖ) (x : M), e (a • x) = a • e x)
    (n : ℕ) : HochschildCohomology k A M n ≃ₗ[k] HochschildCohomology k A N n := by
  let F := onC (AlgHom.id k A) e.toLinearMap
  let G := onC (AlgHom.id k A) e.symm.toLinearMap
  have hF := onC_diff (AlgHom.id k A) e.toLinearMap hl (fun a => hr (MulOpposite.op a))
  have hG := onC_diff (AlgHom.id k A) e.symm.toLinearMap
    (fun a x => e.injective (by
      change e (e.symm (a • x)) = e (a • e.symm x)
      rw [e.apply_symm_apply, hl, e.apply_symm_apply]))
    (fun a x => e.injective (by
      change e (e.symm (MulOpposite.op a • x)) = e (MulOpposite.op a • e.symm x)
      rw [e.apply_symm_apply, hr, e.apply_symm_apply]))
  refine { onHH F hF n with invFun := onHH G hG n, left_inv := ?_, right_inv := ?_ }
  · intro x
    obtain ⟨z, rfl⟩ := rep_surj n x
    change onHH G hG n (onHH F hF n (rep n z)) = rep n z
    rw [onHH_rep, onHH_rep]
    apply congrArg (rep n)
    apply Subtype.ext
    apply MultilinearMap.ext
    intro a
    exact e.symm_apply_apply _
  · intro x
    obtain ⟨z, rfl⟩ := rep_surj n x
    change onHH F hF n (onHH G hG n (rep n z)) = rep n z
    rw [onHH_rep, onHH_rep]
    apply congrArg (rep n)
    apply Subtype.ext
    apply MultilinearMap.ext
    intro a
    exact e.apply_symm_apply _

end Coefficients

section Zero

variable {k A M : Type} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]

private def emptyArg : Fin 0 → A := Fin.elim0

private theorem zero_cycle (c : HochschildCochain k A M 0) :
    c ∈ Z k A M 0 ↔
      ∀ a : A, a • c emptyArg = MulOpposite.op a • c emptyArg := by
  have he (x : Fin 1 → A) :
      hochschildDiff k A M 0 c x =
        x 0 • c emptyArg - MulOpposite.op (x 0) • c emptyArg := by
    have h₁ : (fun j : Fin 0 => x j.succ) = emptyArg := Subsingleton.elim _ _
    have h₂ : (fun j : Fin 0 => x j.castSucc) = emptyArg := Subsingleton.elim _ _
    change x 0 • c (fun j => x j.succ) +
      (∑ i : Fin 0, (-1 : k) ^ (i.val + 1) • c (mulAt i x)) +
      (-1 : k) ^ (0 + 1) • (MulOpposite.op (x (Fin.last 0)) • c (fun j => x j.castSucc)) = _
    simp [h₁, h₂, show Fin.last 0 = 0 from rfl, sub_eq_add_neg]
  constructor
  · intro h a
    apply sub_eq_zero.mp
    rw [← he (fun _ => a), LinearMap.mem_ker.mp h]
    rfl
  · intro h
    apply LinearMap.mem_ker.mpr
    apply MultilinearMap.ext
    intro x
    rw [he, sub_eq_zero.mpr (h (x 0))]
    rfl

private def zeroEquiv {V : Type} [AddCommGroup V] [Module k V]
    (e : M ≃ₗ[k] V) (P : Submodule k V)
    (h : ∀ m : M, e m ∈ P ↔ ∀ a : A, a • m = MulOpposite.op a • m) :
    HochschildCohomology k A M 0 ≃ₗ[k] P where
  toFun c := ⟨e (c.val emptyArg), (h _).mpr ((zero_cycle c.val).mp c.property)⟩
  invFun v := ⟨MultilinearMap.constOfIsEmpty k (fun _ : Fin 0 => A) (e.symm v.val), (zero_cycle _).mpr
    ((h _).mp (by
      change e (e.symm v.val) ∈ P
      rw [e.apply_symm_apply]
      exact v.property))⟩
  left_inv c := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro a
    change e.symm (e (c.val emptyArg)) = c.val a
    rw [e.symm_apply_apply, Subsingleton.elim emptyArg a]
  right_inv v := Subtype.ext (e.apply_symm_apply v.val)
  map_add' c d := Subtype.ext (e.map_add _ _)
  map_smul' r c := Subtype.ext (e.map_smul _ _)

private def undual : DualBimodule k A ≃ₗ[k] Module.Dual k A where
  toFun x := x.toDual
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def centerZero :
    HochschildCohomology k A A 0 ≃ₗ[k] Subalgebra.center k A :=
  zeroEquiv (LinearEquiv.refl k A) (Subalgebra.center k A).toSubmodule
    (fun m => show (m ∈ Subalgebra.center k A) ↔
      ∀ b : A, b * m = m * b from Subalgebra.mem_center_iff)

private def traceZero :
    HochschildCohomology k A (DualBimodule k A) 0 ≃ₗ[k] TraceFunctionals k A :=
  zeroEquiv (k := k) (A := A) undual (TraceFunctionals k A) (fun m => by
    change (∀ x y : A, m.toDual (x * y) = m.toDual (y * x)) ↔ _
    constructor
    · intro h a
      exact congrArg DualBimodule.mk (LinearMap.ext fun x => h x a)
    · intro h x y
      exact congrArg (fun z : DualBimodule k A => z.toDual x) (h y))

end Zero

section Triangular

variable (k : Type) [Field k]

private def upper : Subalgebra k (Matrix (Fin 2) (Fin 2) k) where
  carrier := {x | x 1 0 = 0}
  mul_mem' := by
    intro x y hx hy
    change x 1 0 = 0 at hx
    change y 1 0 = 0 at hy
    change (x * y) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  add_mem' := by
    intro x y hx hy
    change x 1 0 = 0 at hx
    change y 1 0 = 0 at hy
    change x 1 0 + y 1 0 = 0
    rw [hx, hy, add_zero]
  algebraMap_mem' r := by
    change algebraMap k (Matrix (Fin 2) (Fin 2) k) r 1 0 = 0
    simp [Algebra.algebraMap_eq_smul_one]

private abbrev U := ↥(upper k)

private def tri (a b c : k) : U k :=
  ⟨!![a, b; 0, c], rfl⟩

private def entry (i j : Fin 2) : U k →ₗ[k] k where
  toFun x := x.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem entry_tri₀ (a b c : k) : entry k 0 0 (tri k a b c) = a := rfl
private theorem entry_tri₁ (a b c : k) : entry k 0 1 (tri k a b c) = b := rfl
private theorem entry_tri₂ (a b c : k) : entry k 1 1 (tri k a b c) = c := rfl

private theorem entry_lower (x : U k) : entry k 1 0 x = 0 := x.property

private theorem entry_mul (i j : Fin 2) (x y : U k) :
    entry k i j (x * y) =
      entry k i 0 x * entry k 0 j y + entry k i 1 x * entry k 1 j y := by
  change (x.val * y.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  rfl

private theorem upper_ext {x y : U k}
    (h₀ : entry k 0 0 x = entry k 0 0 y)
    (h₁ : entry k 0 1 x = entry k 0 1 y)
    (h₂ : entry k 1 1 x = entry k 1 1 y) : x = y := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀
  · exact h₁
  · exact (entry_lower k x).trans (entry_lower k y).symm
  · exact h₂

private theorem upper_decomp (x : U k) :
    x = entry k 0 0 x • tri k 1 0 0 + entry k 0 1 x • tri k 0 1 0 +
      entry k 1 1 x • tri k 0 0 1 := by
  apply upper_ext <;> simp [entry_tri₀, entry_tri₁, entry_tri₂]

private noncomputable def centerEntry : Subalgebra.center k (U k) ≃ₗ[k] k := by
  let f : Subalgebra.center k (U k) →ₗ[k] k :=
    (entry k 0 0).comp (Subalgebra.center k (U k)).toSubmodule.subtype
  have hoff (x : Subalgebra.center k (U k)) : entry k 0 1 x.val = 0 := by
    have h := congrArg (entry k 0 1)
      ((Subalgebra.mem_center_iff.mp x.property) (tri k 1 0 0))
    simpa [entry_mul, entry_lower, entry_tri₀, entry_tri₁, entry_tri₂] using h
  have hdiag (x : Subalgebra.center k (U k)) : entry k 0 0 x.val = entry k 1 1 x.val := by
    have h := congrArg (entry k 0 1)
      ((Subalgebra.mem_center_iff.mp x.property) (tri k 0 1 0))
    simpa [entry_mul, entry_lower, entry_tri₀, entry_tri₁, entry_tri₂] using h.symm
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    apply upper_ext
    · exact h
    · rw [hoff, hoff]
    · rw [← hdiag, ← hdiag]
      exact h
  · intro r
    refine ⟨⟨algebraMap k (U k) r, Subalgebra.mem_center_iff.mpr
      (fun x => (Algebra.commutes r x).symm)⟩, ?_⟩
    change algebraMap k (Matrix (Fin 2) (Fin 2) k) r 0 0 = r
    simp [Algebra.algebraMap_eq_smul_one]

private theorem trace_off (f : TraceFunctionals k (U k)) : f.val (tri k 0 1 0) = 0 := by
  have hf : ∀ x y : U k, f.val (x * y) = f.val (y * x) := f.property
  have h₁ : tri k 1 0 0 * tri k 0 1 0 = tri k 0 1 0 := by
    apply upper_ext <;> simp [entry_mul, entry_lower, entry_tri₀, entry_tri₁, entry_tri₂]
  have h₂ : tri k 0 1 0 * tri k 1 0 0 = 0 := by
    apply upper_ext <;> simp [entry_mul, entry_lower, entry_tri₀, entry_tri₁, entry_tri₂]
  simpa only [h₁, h₂, map_zero] using hf (tri k 1 0 0) (tri k 0 1 0)

private noncomputable def traceDiag : TraceFunctionals k (U k) ≃ₗ[k] k × k := by
  let f : TraceFunctionals k (U k) →ₗ[k] k × k :=
    { toFun := fun x => (x.val (tri k 1 0 0), x.val (tri k 0 0 1))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    have h₀ : x.val (tri k 1 0 0) = y.val (tri k 1 0 0) := congrArg Prod.fst h
    have h₁ : x.val (tri k 0 0 1) = y.val (tri k 0 0 1) := congrArg Prod.snd h
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    rw [upper_decomp k a]
    simp only [map_add, map_smul, trace_off, smul_zero, add_zero, h₀, h₁]
  · rintro ⟨r, s⟩
    let l : Module.Dual k (U k) := r • entry k 0 0 + s • entry k 1 1
    have hl : l ∈ TraceFunctionals k (U k) := by
      change ∀ x y : U k, l (x * y) = l (y * x)
      intro x y
      simp only [l, LinearMap.add_apply, LinearMap.smul_apply, entry_mul, entry_lower,
        mul_zero, zero_mul, zero_add, add_zero]
      ring
    refine ⟨⟨l, hl⟩, ?_⟩
    apply Prod.ext <;> simp [f, l, entry_tri₀, entry_tri₂]

private theorem ranks :
    Module.finrank k (HochschildCohomology k (U k) (U k) 0) = 1 ∧
    Module.finrank k (HochschildCohomology k (U k) (DualBimodule k (U k)) 0) = 2 := by
  constructor
  · rw [(centerZero.trans (centerEntry k)).finrank_eq, Module.finrank_self]
  · rw [(traceZero.trans (traceDiag k)).finrank_eq, Module.finrank_prod, Module.finrank_self]

end Triangular

end Proof
end OMA.S_mo_262982

open OMA.S_mo_262982 OMA.S_mo_262982.Proof

theorem OMA.solution : type_of% @OMA.S_mo_262982.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k A M _ _ _ _ _ _ _ _ _ _ _ n
    exact differential_sq (k := k) (A := A) (M := M) n
  · intro k A _ _ _
    exact ⟨⟨centerZero⟩, ⟨traceZero⟩⟩
  · intro k _ n
    refine ⟨fun f => dualMap f n, ?_, ?_⟩
    · intro A _ _
      exact dualMap_id n
    · intro A B C _ _ _ _ _ _ f g
      exact dualMap_comp f g n
  · intro k A _ _ _ h n
    obtain ⟨e, hl, hr⟩ := h
    exact ⟨coeff e hl (fun a x => hr (MulOpposite.unop a) x) n⟩
  · intro k _
    exact ⟨U k, inferInstance, inferInstance, ranks k⟩

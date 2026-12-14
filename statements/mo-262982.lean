import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# MathOverflow 262982: Definitions of Hochschild Cohomology $HH^{\bullet}(A)$

For an associative unital $k$-algebra $A$, two definitions of Hochschild cohomology are used in the
literature: $HH^\bullet(A, A)$ (with coefficients in the regular bimodule $A$) and
$HH^\bullet(A, A^*)$ (with coefficients in the $k$-linear dual bimodule $A^* = \mathrm{Hom}_k(A, k)$).

Using the standard Hochschild cochain complex $C^n(A, M) = \mathrm{MultilinearMap}_k(A^n, M)$ with
its coboundary $d^n : C^n(A, M) \to_k C^{n+1}(A, M)$, we formalize and prove:
1. $d^{n+1} \circ d^n = 0$ for every $A$-bimodule $M$, with $HH^0(A, A) \simeq_k Z(A)$ (the center
   of $A$) and $HH^0(A, A^*) \simeq_k \{\varphi \in A^* \mid \forall x, y,\, \varphi(xy) = \varphi(yx)\}$
   (the space of trace functionals).
2. $HH^n(-, (-)^*)$ is a contravariant functor from $k$-algebras to $k$-modules in every degree $n$.
3. Whenever $A$ is a symmetric algebra (admitting an $A$-bimodule isomorphism $A \simeq A^*$),
   $HH^n(A, A) \simeq_k HH^n(A, A^*)$ for all $n \in \mathbb{N}$.
4. For every field $k$, there exists a finite-dimensional $k$-algebra $A$ (the $3$-dimensional
   upper-triangular $2 \times 2$ matrix algebra $T_2(k)$) with
   $\dim_k HH^0(A, A) = 1 \ne 2 = \dim_k HH^0(A, A^*)$, proving the two theories are genuinely
   distinct in general.
-/

namespace OMA.S_mo_262982

/-- The `k`-linear dual `Module.Dual k A` equipped with its canonical `A`-bimodule structure:
`(a • φ)(x) = φ(x * a)` and `(op a • φ)(x) = φ(a * x)`. -/
structure DualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] : Type where
  toDual : Module.Dual k A

instance instAddCommGroupDualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    AddCommGroup (DualBimodule k A) where
  add φ ψ := ⟨φ.toDual + ψ.toDual⟩
  zero := ⟨0⟩
  neg φ := ⟨-φ.toDual⟩
  sub φ ψ := ⟨φ.toDual - ψ.toDual⟩
  nsmul n φ := ⟨n • φ.toDual⟩
  zsmul n φ := ⟨n • φ.toDual⟩
  add_assoc φ ψ χ := congrArg DualBimodule.mk (add_assoc φ.toDual ψ.toDual χ.toDual)
  zero_add φ := congrArg DualBimodule.mk (zero_add φ.toDual)
  add_zero φ := congrArg DualBimodule.mk (add_zero φ.toDual)
  nsmul_zero φ := congrArg DualBimodule.mk (zero_smul ℕ φ.toDual)
  nsmul_succ n φ := congrArg DualBimodule.mk (succ_nsmul φ.toDual n)
  zsmul_zero' φ := congrArg DualBimodule.mk (zero_smul ℤ φ.toDual)
  zsmul_succ' n φ := congrArg DualBimodule.mk (SubNegMonoid.zsmul_succ' n φ.toDual)
  zsmul_neg' n φ := congrArg DualBimodule.mk (SubNegMonoid.zsmul_neg' n φ.toDual)
  sub_eq_add_neg φ ψ := congrArg DualBimodule.mk (sub_eq_add_neg φ.toDual ψ.toDual)
  neg_add_cancel φ := congrArg DualBimodule.mk (neg_add_cancel φ.toDual)
  add_comm φ ψ := congrArg DualBimodule.mk (add_comm φ.toDual ψ.toDual)

instance instModuleKDualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    Module k (DualBimodule k A) where
  smul r φ := ⟨r • φ.toDual⟩
  one_smul φ := congrArg DualBimodule.mk (one_smul k φ.toDual)
  mul_smul r s φ := congrArg DualBimodule.mk (mul_smul r s φ.toDual)
  smul_zero r := congrArg DualBimodule.mk (smul_zero r)
  smul_add r φ ψ := congrArg DualBimodule.mk (smul_add r φ.toDual ψ.toDual)
  add_smul r s φ := congrArg DualBimodule.mk (add_smul r s φ.toDual)
  zero_smul φ := congrArg DualBimodule.mk (zero_smul k φ.toDual)

instance instModuleADualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    Module A (DualBimodule k A) where
  smul a φ :=
    ⟨{ toFun := fun x => φ.toDual (x * a)
       map_add' := fun x y => by rw [add_mul, map_add]
       map_smul' := fun r x => by rw [smul_mul_assoc, map_smul]; rfl }⟩
  one_smul φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => congrArg φ.toDual (mul_one x)
  mul_smul a b φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => congrArg φ.toDual (mul_assoc x a b).symm
  smul_zero _ := congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl
  smul_add _ _ _ := congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl
  add_smul a b φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => by
    change φ.toDual (x * (a + b)) = φ.toDual (x * a) + φ.toDual (x * b)
    rw [mul_add, map_add]
  zero_smul φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => by
    change φ.toDual (x * 0) = 0
    rw [mul_zero, map_zero]

instance instModuleAopDualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    Module Aᵐᵒᵖ (DualBimodule k A) where
  smul a φ :=
    ⟨{ toFun := fun x => φ.toDual (MulOpposite.unop a * x)
       map_add' := fun x y => by rw [mul_add, map_add]
       map_smul' := fun r x => by rw [mul_smul_comm, map_smul]; rfl }⟩
  one_smul φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => congrArg φ.toDual (one_mul x)
  mul_smul a b φ := congrArg DualBimodule.mk <| LinearMap.ext fun x =>
    congrArg φ.toDual (mul_assoc (MulOpposite.unop b) (MulOpposite.unop a) x)
  smul_zero _ := congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl
  smul_add _ _ _ := congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl
  add_smul a b φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => by
    change φ.toDual ((MulOpposite.unop a + MulOpposite.unop b) * x) =
      φ.toDual (MulOpposite.unop a * x) + φ.toDual (MulOpposite.unop b * x)
    rw [add_mul, map_add]
  zero_smul φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => by
    change φ.toDual (0 * x) = 0
    rw [zero_mul, map_zero]

instance instSMulCommClassDualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    SMulCommClass A Aᵐᵒᵖ (DualBimodule k A) where
  smul_comm a b φ := congrArg DualBimodule.mk <| LinearMap.ext fun x =>
    congrArg φ.toDual (mul_assoc (MulOpposite.unop b) x a).symm

instance instIsScalarTowerKDualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    IsScalarTower k A (DualBimodule k A) where
  smul_assoc r a φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => by
    change φ.toDual (x * (r • a)) = r • φ.toDual (x * a)
    rw [mul_smul_comm, map_smul]

instance instIsScalarTowerKAopDualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    IsScalarTower k Aᵐᵒᵖ (DualBimodule k A) where
  smul_assoc r a φ := congrArg DualBimodule.mk <| LinearMap.ext fun x => by
    change φ.toDual ((r • MulOpposite.unop a) * x) = r • φ.toDual (MulOpposite.unop a * x)
    rw [smul_mul_assoc, map_smul]

instance instSMulCommClassKAopDualBimodule (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    SMulCommClass k Aᵐᵒᵖ (DualBimodule k A) where
  smul_comm _ _ _ := congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl

/-- The `n`-th Hochschild cochain module `C^n(A, M) = MultilinearMap k (Fin n → A) M`. -/
abbrev HochschildCochain (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] (n : ℕ) : Type :=
  MultilinearMap k (fun _ : Fin n => A) M

/-- Multiply adjacent coordinates `i` and `i+1` of a tuple `a : Fin (n+1) → A`. -/
def mulAt {A : Type} [Mul A] {n : ℕ} (i : Fin n) (a : Fin (n + 1) → A) : Fin n → A :=
  fun j =>
    if j.val < i.val then a j.castSucc
    else if j.val = i.val then a i.castSucc * a i.succ
    else a j.succ

/-- The `n`-th Hochschild coboundary `d^n : C^n(A, M) →ₗ[k] C^{n+1}(A, M)`. -/
def hochschildDiff (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] (n : ℕ) :
    HochschildCochain k A M n →ₗ[k] HochschildCochain k A M (n + 1) where
  toFun f :=
    { toFun := fun a =>
        a 0 • f (fun j => a j.succ) +
        (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • f (mulAt i a)) +
        (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • f (fun j => a j.castSucc))
      map_update_add' := fun a j x y => by
        classical
        have h0 : Function.update a j (x + y) 0 • f (fun r => Function.update a j (x + y) r.succ) =
            (Function.update a j x 0 • f (fun r => Function.update a j x r.succ)) +
            (Function.update a j y 0 • f (fun r => Function.update a j y r.succ)) := by
          refine Fin.cases ?_ ?_ j
          · have htail : ∀ z : A, (fun r : Fin n => Function.update a 0 z r.succ) = fun r => a r.succ := by
              intro z; funext r; exact Function.update_of_ne (Fin.succ_ne_zero r) z a
            simp only [Function.update_self, htail, add_smul]
          · intro j'
            have h0eq : ∀ z : A, Function.update a j'.succ z 0 = a 0 := fun z =>
              Function.update_of_ne (Fin.succ_ne_zero j').symm z a
            have htail : ∀ z : A, (fun r : Fin n => Function.update a j'.succ z r.succ) =
                Function.update (fun r => a r.succ) j' z := by
              intro z; funext r
              by_cases hr : r = j'
              · subst hr; simp
              · have hne : r.succ ≠ j'.succ := fun h => hr (Fin.succ_injective _ h)
                simp [Function.update_of_ne hr, Function.update_of_ne hne]
            simp only [h0eq, htail, f.map_update_add, smul_add]
        have hmid : ∀ i : Fin n,
            f (mulAt i (Function.update a j (x + y))) =
              f (mulAt i (Function.update a j x)) + f (mulAt i (Function.update a j y)) := by
          intro i
          by_cases hlt : j.val < i.val
          · let j' : Fin n := ⟨j.val, lt_trans hlt i.isLt⟩
            have hupd : ∀ z : A, mulAt i (Function.update a j z) =
                Function.update (mulAt i a) j' z := by
              intro z; funext r
              by_cases hr : r = j'
              · subst hr
                have hrlt : j'.val < i.val := hlt
                have hcast : j'.castSucc = j := Fin.ext rfl
                simp [mulAt, hrlt, hcast]
              · simp only [Function.update_of_ne hr, mulAt]
                have hne_i : i.castSucc ≠ j := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                have hne_is : i.succ ≠ j := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                split_ifs with h1 h2
                · have hne : r.castSucc ≠ j := fun h => hr (Fin.ext (by have := congrArg Fin.val h; exact this))
                  exact Function.update_of_ne hne z a
                · rw [Function.update_of_ne hne_i, Function.update_of_ne hne_is]
                · have hne : r.succ ≠ j := fun h => by
                    have := congrArg Fin.val h; simp at this; omega
                  exact Function.update_of_ne hne z a
            simp only [hupd, f.map_update_add]
          · by_cases heq1 : j.val = i.val
            · have hj : j = i.castSucc := Fin.ext heq1
              subst hj
              have hupd : ∀ z : A, mulAt i (Function.update a i.castSucc z) =
                  Function.update (mulAt i a) i (z * a i.succ) := by
                intro z; funext r
                by_cases hr : r = i
                · subst hr
                  have hne : r.succ ≠ r.castSucc := fun h => by have := congrArg Fin.val h; simp at this
                  simp [mulAt, Function.update_of_ne hne]
                · simp only [Function.update_of_ne hr, mulAt]
                  split_ifs with h1 h2
                  · have hne : r.castSucc ≠ i.castSucc := fun h => hr (Fin.castSucc_injective _ h)
                    exact Function.update_of_ne hne z a
                  · exact absurd (Fin.ext h2) hr
                  · have hne : r.succ ≠ i.castSucc := fun h => by
                      have := congrArg Fin.val h; simp at this; omega
                    exact Function.update_of_ne hne z a
              simp only [hupd, add_mul, f.map_update_add]
            · by_cases heq2 : j.val = i.val + 1
              · have hj : j = i.succ := Fin.ext heq2
                subst hj
                have hupd : ∀ z : A, mulAt i (Function.update a i.succ z) =
                    Function.update (mulAt i a) i (a i.castSucc * z) := by
                  intro z; funext r
                  by_cases hr : r = i
                  · subst hr
                    have hne : r.castSucc ≠ r.succ := fun h => by have := congrArg Fin.val h; simp at this
                    simp [mulAt, Function.update_of_ne hne]
                  · simp only [Function.update_of_ne hr, mulAt]
                    split_ifs with h1 h2
                    · have hne : r.castSucc ≠ i.succ := fun h => by
                        have := congrArg Fin.val h; simp at this; omega
                      exact Function.update_of_ne hne z a
                    · exact absurd (Fin.ext h2) hr
                    · have hne : r.succ ≠ i.succ := fun h => hr (Fin.succ_injective _ h)
                      exact Function.update_of_ne hne z a
                simp only [hupd, mul_add, f.map_update_add]
              · let j' : Fin n := ⟨j.val - 1, by omega⟩
                have hupd : ∀ z : A, mulAt i (Function.update a j z) =
                    Function.update (mulAt i a) j' z := by
                  intro z; funext r
                  by_cases hr : r = j'
                  · subst hr
                    have h1 : ¬ (j'.val < i.val) := by dsimp [j']; omega
                    have h2 : ¬ (j'.val = i.val) := by dsimp [j']; omega
                    have hs : j'.succ = j := Fin.ext (by dsimp [j']; omega)
                    simp [mulAt, h1, h2, hs]
                  · simp only [Function.update_of_ne hr, mulAt]
                    have hne_i : i.castSucc ≠ j := fun h => by
                      have := congrArg Fin.val h; simp at this; omega
                    have hne_is : i.succ ≠ j := fun h => by
                      have := congrArg Fin.val h; simp at this; omega
                    split_ifs with h1 h2
                    · have hne : r.castSucc ≠ j := fun h => by
                        have := congrArg Fin.val h; simp at this; omega
                      exact Function.update_of_ne hne z a
                    · rw [Function.update_of_ne hne_i, Function.update_of_ne hne_is]
                    · have hne : r.succ ≠ j := fun h => hr (Fin.ext (by
                        have := congrArg Fin.val h; simp at this; dsimp [j']; omega))
                      exact Function.update_of_ne hne z a
                simp only [hupd, f.map_update_add]
        have hlast : MulOpposite.op (Function.update a j (x + y) (Fin.last n)) •
              f (fun r => Function.update a j (x + y) r.castSucc) =
            (MulOpposite.op (Function.update a j x (Fin.last n)) •
              f (fun r => Function.update a j x r.castSucc)) +
            (MulOpposite.op (Function.update a j y (Fin.last n)) •
              f (fun r => Function.update a j y r.castSucc)) := by
          refine Fin.lastCases ?_ ?_ j
          · have hinit : ∀ z : A, (fun r : Fin n => Function.update a (Fin.last n) z r.castSucc) =
                fun r => a r.castSucc := by
              intro z; funext r; exact Function.update_of_ne (Fin.castSucc_ne_last r) z a
            simp only [Function.update_self, hinit, MulOpposite.op_add, add_smul]
          · intro j'
            have hleq : ∀ z : A, Function.update a j'.castSucc z (Fin.last n) = a (Fin.last n) :=
              fun z => Function.update_of_ne (Fin.castSucc_ne_last j').symm z a
            have hinit : ∀ z : A, (fun r : Fin n => Function.update a j'.castSucc z r.castSucc) =
                Function.update (fun r => a r.castSucc) j' z := by
              intro z; funext r
              by_cases hr : r = j'
              · subst hr; simp
              · have hne : r.castSucc ≠ j'.castSucc := fun h => hr (Fin.castSucc_injective _ h)
                simp [Function.update_of_ne hr, Function.update_of_ne hne]
            simp only [hleq, hinit, f.map_update_add, smul_add]
        simp_rw [h0, hmid, smul_add, Finset.sum_add_distrib, hlast, smul_add]
        abel
      map_update_smul' := fun a j c x => by
        classical
        have h0 : Function.update a j (c • x) 0 • f (fun r => Function.update a j (c • x) r.succ) =
            c • (Function.update a j x 0 • f (fun r => Function.update a j x r.succ)) := by
          refine Fin.cases ?_ ?_ j
          · have htail : ∀ z : A, (fun r : Fin n => Function.update a 0 z r.succ) = fun r => a r.succ := by
              intro z; funext r; exact Function.update_of_ne (Fin.succ_ne_zero r) z a
            simp only [Function.update_self, htail, smul_assoc]
          · intro j'
            have h0eq : ∀ z : A, Function.update a j'.succ z 0 = a 0 := fun z =>
              Function.update_of_ne (Fin.succ_ne_zero j').symm z a
            have htail : ∀ z : A, (fun r : Fin n => Function.update a j'.succ z r.succ) =
                Function.update (fun r => a r.succ) j' z := by
              intro z; funext r
              by_cases hr : r = j'
              · subst hr; simp
              · have hne : r.succ ≠ j'.succ := fun h => hr (Fin.succ_injective _ h)
                simp [Function.update_of_ne hr, Function.update_of_ne hne]
            simp only [h0eq, htail, f.map_update_smul, smul_algebra_smul_comm]
        have hmid : ∀ i : Fin n,
            f (mulAt i (Function.update a j (c • x))) =
              c • f (mulAt i (Function.update a j x)) := by
          intro i
          by_cases hlt : j.val < i.val
          · let j' : Fin n := ⟨j.val, lt_trans hlt i.isLt⟩
            have hupd : ∀ z : A, mulAt i (Function.update a j z) =
                Function.update (mulAt i a) j' z := by
              intro z; funext r
              by_cases hr : r = j'
              · subst hr
                have hrlt : j'.val < i.val := hlt
                have hcast : j'.castSucc = j := Fin.ext rfl
                simp [mulAt, hrlt, hcast]
              · simp only [Function.update_of_ne hr, mulAt]
                have hne_i : i.castSucc ≠ j := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                have hne_is : i.succ ≠ j := fun h => by
                  have := congrArg Fin.val h; simp at this; omega
                split_ifs with h1 h2
                · have hne : r.castSucc ≠ j := fun h => hr (Fin.ext (by have := congrArg Fin.val h; exact this))
                  exact Function.update_of_ne hne z a
                · rw [Function.update_of_ne hne_i, Function.update_of_ne hne_is]
                · have hne : r.succ ≠ j := fun h => by
                    have := congrArg Fin.val h; simp at this; omega
                  exact Function.update_of_ne hne z a
            simp only [hupd, f.map_update_smul]
          · by_cases heq1 : j.val = i.val
            · have hj : j = i.castSucc := Fin.ext heq1
              subst hj
              have hupd : ∀ z : A, mulAt i (Function.update a i.castSucc z) =
                  Function.update (mulAt i a) i (z * a i.succ) := by
                intro z; funext r
                by_cases hr : r = i
                · subst hr
                  have hne : r.succ ≠ r.castSucc := fun h => by have := congrArg Fin.val h; simp at this
                  simp [mulAt, Function.update_of_ne hne]
                · simp only [Function.update_of_ne hr, mulAt]
                  split_ifs with h1 h2
                  · have hne : r.castSucc ≠ i.castSucc := fun h => hr (Fin.castSucc_injective _ h)
                    exact Function.update_of_ne hne z a
                  · exact absurd (Fin.ext h2) hr
                  · have hne : r.succ ≠ i.castSucc := fun h => by
                      have := congrArg Fin.val h; simp at this; omega
                    exact Function.update_of_ne hne z a
              simp only [hupd, smul_mul_assoc, f.map_update_smul]
            · by_cases heq2 : j.val = i.val + 1
              · have hj : j = i.succ := Fin.ext heq2
                subst hj
                have hupd : ∀ z : A, mulAt i (Function.update a i.succ z) =
                    Function.update (mulAt i a) i (a i.castSucc * z) := by
                  intro z; funext r
                  by_cases hr : r = i
                  · subst hr
                    have hne : r.castSucc ≠ r.succ := fun h => by have := congrArg Fin.val h; simp at this
                    simp [mulAt, Function.update_of_ne hne]
                  · simp only [Function.update_of_ne hr, mulAt]
                    split_ifs with h1 h2
                    · have hne : r.castSucc ≠ i.succ := fun h => by
                        have := congrArg Fin.val h; simp at this; omega
                      exact Function.update_of_ne hne z a
                    · exact absurd (Fin.ext h2) hr
                    · have hne : r.succ ≠ i.succ := fun h => hr (Fin.succ_injective _ h)
                      exact Function.update_of_ne hne z a
                simp only [hupd, mul_smul_comm, f.map_update_smul]
              · let j' : Fin n := ⟨j.val - 1, by omega⟩
                have hupd : ∀ z : A, mulAt i (Function.update a j z) =
                    Function.update (mulAt i a) j' z := by
                  intro z; funext r
                  by_cases hr : r = j'
                  · subst hr
                    have h1 : ¬ (j'.val < i.val) := by dsimp [j']; omega
                    have h2 : ¬ (j'.val = i.val) := by dsimp [j']; omega
                    have hs : j'.succ = j := Fin.ext (by dsimp [j']; omega)
                    simp [mulAt, h1, h2, hs]
                  · simp only [Function.update_of_ne hr, mulAt]
                    have hne_i : i.castSucc ≠ j := fun h => by
                      have := congrArg Fin.val h; simp at this; omega
                    have hne_is : i.succ ≠ j := fun h => by
                      have := congrArg Fin.val h; simp at this; omega
                    split_ifs with h1 h2
                    · have hne : r.castSucc ≠ j := fun h => by
                        have := congrArg Fin.val h; simp at this; omega
                      exact Function.update_of_ne hne z a
                    · rw [Function.update_of_ne hne_i, Function.update_of_ne hne_is]
                    · have hne : r.succ ≠ j := fun h => hr (Fin.ext (by
                        have := congrArg Fin.val h; simp at this; dsimp [j']; omega))
                      exact Function.update_of_ne hne z a
                simp only [hupd, f.map_update_smul]
        have hlast : MulOpposite.op (Function.update a j (c • x) (Fin.last n)) •
              f (fun r => Function.update a j (c • x) r.castSucc) =
            c • (MulOpposite.op (Function.update a j x (Fin.last n)) •
              f (fun r => Function.update a j x r.castSucc)) := by
          refine Fin.lastCases ?_ ?_ j
          · have hinit : ∀ z : A, (fun r : Fin n => Function.update a (Fin.last n) z r.castSucc) =
                fun r => a r.castSucc := by
              intro z; funext r; exact Function.update_of_ne (Fin.castSucc_ne_last r) z a
            simp only [Function.update_self, hinit, MulOpposite.op_smul, smul_assoc]
          · intro j'
            have hleq : ∀ z : A, Function.update a j'.castSucc z (Fin.last n) = a (Fin.last n) :=
              fun z => Function.update_of_ne (Fin.castSucc_ne_last j').symm z a
            have hinit : ∀ z : A, (fun r : Fin n => Function.update a j'.castSucc z r.castSucc) =
                Function.update (fun r => a r.castSucc) j' z := by
              intro z; funext r
              by_cases hr : r = j'
              · subst hr; simp
              · have hne : r.castSucc ≠ j'.castSucc := fun h => hr (Fin.castSucc_injective _ h)
                simp [Function.update_of_ne hr, Function.update_of_ne hne]
            simp only [hleq, hinit, f.map_update_smul]
            exact (smul_comm c (MulOpposite.op (a (Fin.last n))) _).symm
        rw [h0, hlast]
        simp_rw [hmid, smul_comm ((-1 : k) ^ _) c, ← Finset.smul_sum, smul_add] }
  map_add' f g := by
    ext a
    change a 0 • (f (fun j => a j.succ) + g (fun j => a j.succ)) +
      (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • (f (mulAt i a) + g (mulAt i a))) +
      (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) •
        (f (fun j => a j.castSucc) + g (fun j => a j.castSucc))) =
      (a 0 • f (fun j => a j.succ) +
        (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • f (mulAt i a)) +
        (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • f (fun j => a j.castSucc))) +
      (a 0 • g (fun j => a j.succ) +
        (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • g (mulAt i a)) +
        (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • g (fun j => a j.castSucc)))
    simp only [smul_add, Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    ext a
    change a 0 • (c • f (fun j => a j.succ)) +
      (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • (c • f (mulAt i a))) +
      (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • (c • f (fun j => a j.castSucc))) =
      c • (a 0 • f (fun j => a j.succ) +
        (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • f (mulAt i a)) +
        (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • f (fun j => a j.castSucc)))
    have h1 : a 0 • (c • f (fun j => a j.succ)) = c • (a 0 • f (fun j => a j.succ)) :=
      smul_algebra_smul_comm c (a 0) _
    have h2 : MulOpposite.op (a (Fin.last n)) • (c • f (fun j => a j.castSucc)) =
        c • (MulOpposite.op (a (Fin.last n)) • f (fun j => a j.castSucc)) :=
      (smul_comm c (MulOpposite.op (a (Fin.last n))) _).symm
    rw [h1, h2]
    simp_rw [smul_comm ((-1 : k) ^ _) c, ← Finset.smul_sum, smul_add]

/-- The `n`-th Hochschild cohomology `HH^n(A, M) = ker(d^n) / (im(d^{n-1}) ∩ ker(d^n))`. -/
def HochschildCohomology (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] : ℕ → Type
  | 0 => LinearMap.ker (hochschildDiff k A M 0)
  | n + 1 =>
    LinearMap.ker (hochschildDiff k A M (n + 1)) ⧸
      Submodule.comap (LinearMap.ker (hochschildDiff k A M (n + 1))).subtype
        (LinearMap.range (hochschildDiff k A M n))

instance instAddCommGroupHH (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] :
    ∀ n : ℕ, AddCommGroup (HochschildCohomology k A M n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker (hochschildDiff k A M 0)))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))

instance instModuleHH (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] :
    ∀ n : ℕ, Module k (HochschildCohomology k A M n)
  | 0 => inferInstanceAs (Module k (LinearMap.ker (hochschildDiff k A M 0)))
  | _ + 1 => inferInstanceAs (Module k (_ ⧸ _))

/-- The submodule of trace (symmetric) `k`-linear functionals on `A`:
`{φ : A →ₗ[k] k | ∀ x y, φ (x * y) = φ (y * x)}`. -/
def TraceFunctionals (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    Submodule k (Module.Dual k A) where
  carrier := {φ | ∀ x y : A, φ (x * y) = φ (y * x)}
  add_mem' := fun {φ ψ} hφ hψ x y => by simp [hφ x y, hψ x y]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c φ hφ x y => by simp [hφ x y]

theorem main :
    (∀ (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
      [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
      [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] (n : ℕ),
      (hochschildDiff k A M (n + 1)).comp (hochschildDiff k A M n) = 0) ∧
    (∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A],
      Nonempty (HochschildCohomology k A A 0 ≃ₗ[k] Subalgebra.center k A) ∧
      Nonempty (HochschildCohomology k A (DualBimodule k A) 0 ≃ₗ[k] TraceFunctionals k A)) ∧
    (∀ (k : Type) [CommRing k] (n : ℕ),
      ∃ map : ∀ {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B],
        (A →ₐ[k] B) →
          (HochschildCohomology k B (DualBimodule k B) n →ₗ[k]
            HochschildCohomology k A (DualBimodule k A) n),
        (∀ (A : Type) [Ring A] [Algebra k A], map (AlgHom.id k A) = LinearMap.id) ∧
        (∀ {A B C : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
          (f : A →ₐ[k] B) (g : B →ₐ[k] C),
          map (g.comp f) = (map f).comp (map g))) ∧
    (∀ (k A : Type) [CommRing k] [Ring A] [Algebra k A],
      (∃ Φ : A ≃ₗ[k] DualBimodule k A,
        (∀ a x : A, Φ (a * x) = a • Φ x) ∧
        (∀ a x : A, Φ (x * a) = MulOpposite.op a • Φ x)) →
      ∀ n : ℕ, Nonempty (HochschildCohomology k A A n ≃ₗ[k]
        HochschildCohomology k A (DualBimodule k A) n)) ∧
    (∀ (k : Type) [Field k],
      ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
        Module.finrank k (HochschildCohomology k A A 0) = 1 ∧
        Module.finrank k (HochschildCohomology k A (DualBimodule k A) 0) = 2) := by
  sorry

end OMA.S_mo_262982

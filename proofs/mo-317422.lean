/-
SPDX-License-Identifier: Apache-2.0
Formal statement by huddster2000 (upstream commit 57732dfd748dbcb9959eeb171738d97646fb9c20).
Proof from @yohann-bearzi (PR #166665, commit 4d0be5a3d8e7dcfc2a1b09de5843e56b6289d0ac).
Source: https://github.com/lefttosolve2/open-math-agents/blob/4d0be5a3d8e7dcfc2a1b09de5843e56b6289d0ac/proofs/mo-317422.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_317422
import Mathlib

/-
A ring in which the strong rank condition fails first at `n = 2` (MathOverflow 317422): there is a ring `R`
such that no right `R`-module map from `R ^ 2` to `R` is injective, but some right `R`-module map from
`R ^ 3` to `R ^ 2` is injective.

1. Let `S` be the free algebra over the rationals with six generators `x i j` (`i < 2`, `j < 3`), let `ε` be
   the augmentation, and for a generator `y` let `der y` be the map with `der y (a b) = ε(a) der y (b) +
   der y (a) b` and `der y (z) = 1` or `0` for a generator `z`, as `y = z` or not.
2. Key lemma: let `X = (x i j)`, let `a` be in `S`, and let `v` be in `S ^ 3` such that both entries
   of `X v` are in the left ideal `S a`. Then all entries of `v` are in `S a`.
   Write `(X v) i = w i * a` and apply `der (x p q)`. This gives
   `v q = ε(w p) der (a) + der (w p) a` with `der = der (x p q)`, for `p = 0, 1`, and for `p ≠ i` it gives
   `0 = ε(w i) der (a) + der (w i) a`. If `ε(w 0) = 0`, the first equation for `p = 0` shows that `v q` is in
   `S a`. If `ε(w 0) ≠ 0`, the second one for `i = 0`, `p = 1` shows that `der (a)` is in `S a`, so `v q` is
   in `S a` by the first equation for `p = 1`.
3. Let `N` be the product of all left modules `S / S a` (`a` in `S`), where `S` acts on the right through
   `ε`, and let `R` be the trivial extension of `S` by `N`.
4. The matrix `X` gives an injective map from `R ^ 3` to `R ^ 2`: on `S` by step 2 with `a = 0`, and on `N`
   by step 2 for all `a`.
5. Each element of `R` is a unit or has a nonzero right annihilator. Let `a` be its component in `S`.
   If `a` is not a unit, then `1` is not in `S a` (`S` has no zero divisors), and the
   element of `N` that is the class of `1` in the factor `S / S a` and zero elsewhere is annihilated.
6. Hence a map from `R ^ 2` to `R`, `(r, s) ↦ α r + β s`, is never injective: if `α` is a unit,
   `(α⁻¹ β, -1)` is in the kernel, and otherwise `(r, 0)` with `α r = 0`.

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace M1.StrongRank

open MulOpposite

/-- The free algebra on six letters. -/
abbrev S : Type := FreeAlgebra ℚ (Fin 2 × Fin 3)

/-- The letters. -/
def x (i : Fin 2) (j : Fin 3) : S := FreeAlgebra.ι ℚ (i, j)

/-- The augmentation. -/
noncomputable def ε : S →ₐ[ℚ] ℚ := FreeAlgebra.lift ℚ fun _ => 0

/-- The algebra map that contains the derivation. -/
noncomputable def Φ (y : Fin 2 × Fin 3) : S →ₐ[ℚ] Matrix (Fin 2) (Fin 2) S :=
  FreeAlgebra.lift ℚ fun z => !![0, if y = z then 1 else 0; 0, FreeAlgebra.ι ℚ z]

lemma Φ_entries (y : Fin 2 × Fin 3) (a : S) :
    Φ y a 0 0 = algebraMap ℚ S (ε a) ∧ Φ y a 1 0 = 0 ∧ Φ y a 1 1 = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Matrix.algebraMap_matrix_apply,
      Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply, if_pos rfl,
      if_neg (by decide), if_pos rfl]
    exact ⟨rfl, rfl, rfl⟩
  | grade1 z =>
    have h1 : Φ y (FreeAlgebra.ι ℚ z) =
        !![0, if y = z then 1 else 0; 0, FreeAlgebra.ι ℚ z] := FreeAlgebra.lift_ι_apply _ _
    have h2 : ε (FreeAlgebra.ι ℚ z) = 0 := FreeAlgebra.lift_ι_apply _ _
    rw [h1, h2, map_zero]
    exact ⟨rfl, rfl, rfl⟩
  | mul a b ha hb =>
    rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, map_mul,
      mul_zero, add_zero, zero_mul, mul_zero, add_zero, zero_mul, zero_add]
    exact ⟨rfl, rfl, rfl⟩
  | add a b ha hb =>
    rw [map_add, map_add, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, ha.1, ha.2.1,
      ha.2.2, hb.1, hb.2.1, hb.2.2, map_add, add_zero]
    exact ⟨rfl, rfl, rfl⟩

/-- The derivation. -/
noncomputable def der (y : Fin 2 × Fin 3) : S →+ S where
  toFun a := Φ y a 0 1
  map_zero' := by rw [map_zero, Matrix.zero_apply]
  map_add' a b := by rw [map_add, Matrix.add_apply]

lemma der_mul (y : Fin 2 × Fin 3) (a b : S) :
    der y (a * b) = algebraMap ℚ S (ε a) * der y b + der y a * b := by
  show Φ y (a * b) 0 1 = algebraMap ℚ S (ε a) * Φ y b 0 1 + Φ y a 0 1 * b
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (Φ_entries y a).1, (Φ_entries y b).2.2]

lemma ε_x (i : Fin 2) (j : Fin 3) : ε (x i j) = 0 := FreeAlgebra.lift_ι_apply _ _

lemma der_x (y : Fin 2 × Fin 3) (i : Fin 2) (j : Fin 3) :
    der y (x i j) = if y = (i, j) then 1 else 0 := by
  have h1 : Φ y (FreeAlgebra.ι ℚ (i, j)) =
      !![0, if y = (i, j) then 1 else 0; 0, FreeAlgebra.ι ℚ (i, j)] := FreeAlgebra.lift_ι_apply _ _
  show Φ y (FreeAlgebra.ι ℚ (i, j)) 0 1 = _
  rw [h1]
  rfl

lemma der_row (p i : Fin 2) (q : Fin 3) (v : Fin 3 → S) :
    der (p, q) (∑ j, x i j * v j) = if p = i then v q else 0 := by
  rw [map_sum]
  have h : ∀ j, der (p, q) (x i j * v j) = if (p, q) = (i, j) then v j else 0 := by
    intro j
    rw [der_mul, ε_x, map_zero, zero_mul, zero_add, der_x]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun j _ => h j]
  by_cases hp : p = i
  · rw [if_pos hp, Finset.sum_eq_single q]
    · rw [if_pos (by rw [hp])]
    · intro j _ hj
      rw [if_neg fun h => hj (Prod.mk.inj h).2.symm]
    · intro h
      exact absurd (Finset.mem_univ q) h
  · rw [if_neg hp]
    exact Finset.sum_eq_zero fun j _ => if_neg fun h => hp (Prod.mk.inj h).1

/-- Step 2. -/
lemma key (a : S) (v : Fin 3 → S) (w : Fin 2 → S) (h : ∀ i, ∑ j, x i j * v j = w i * a)
    (q : Fin 3) : ∃ u, v q = u * a := by
  have h1 : ∀ p i, (if p = i then v q else 0) =
      algebraMap ℚ S (ε (w i)) * der (p, q) a + der (p, q) (w i) * a := fun p i => by
    rw [← der_row p i q v, h i, der_mul]
  by_cases h0 : ε (w 0) = 0
  · refine ⟨der (0, q) (w 0), ?_⟩
    have h2 := h1 0 0
    rw [if_pos rfl, h0, map_zero, zero_mul, zero_add] at h2
    exact h2
  · have e1 := h1 1 0
    have e2 := h1 1 1
    rw [if_neg (by decide)] at e1
    rw [if_pos rfl] at e2
    have e3 : der (1, q) a =
        -(algebraMap ℚ S (ε (w 0))⁻¹ * der (1, q) (w 0)) * a := by
      have h3 : algebraMap ℚ S (ε (w 0))⁻¹ *
          (algebraMap ℚ S (ε (w 0)) * der (1, q) a + der (1, q) (w 0) * a) = 0 := by
        rw [← e1, mul_zero]
      rw [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul] at h3
      rw [neg_mul, mul_assoc]
      exact eq_neg_of_add_eq_zero_left h3
    refine ⟨algebraMap ℚ S (ε (w 1)) * -(algebraMap ℚ S (ε (w 0))⁻¹ * der (1, q) (w 0)) +
      der (1, q) (w 1), ?_⟩
    rw [e2, e3, add_mul, mul_assoc]

/-- The left module of step 3. -/
def N : Type := (a : S) → S ⧸ Submodule.span S ({a} : Set S)

noncomputable instance : AddCommGroup N :=
  inferInstanceAs (AddCommGroup ((a : S) → S ⧸ Submodule.span S ({a} : Set S)))

noncomputable instance : Module S N :=
  inferInstanceAs (Module S ((a : S) → S ⧸ Submodule.span S ({a} : Set S)))

/-- The right action. -/
noncomputable def ρ : Sᵐᵒᵖ →+* S :=
  ((algebraMap ℚ S).comp (ε : S →+* ℚ)).fromOpposite fun a b => by
    show algebraMap ℚ S (ε a) * algebraMap ℚ S (ε b) =
      algebraMap ℚ S (ε b) * algebraMap ℚ S (ε a)
    exact Algebra.commutes (ε a) (algebraMap ℚ S (ε b))

noncomputable instance : Module Sᵐᵒᵖ N := Module.compHom N ρ

lemma op_smul (s : Sᵐᵒᵖ) (n : N) : s • n = algebraMap ℚ S (ε s.unop) • n := rfl

instance : SMulCommClass S Sᵐᵒᵖ N := ⟨fun s t n => by
  rw [op_smul, op_smul, smul_smul, smul_smul, Algebra.commutes]⟩

/-- The ring of step 3. -/
abbrev R : Type := TrivSqZeroExt S N

/-- Step 4. -/
noncomputable def emb : (Fin 3 → R) →ₗ[Rᵐᵒᵖ] (Fin 2 → R) where
  toFun r i := ∑ j, TrivSqZeroExt.inl (x i j) * r j
  map_add' r s := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c r := by
    funext i
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, RingHom.id_apply, Finset.sum_mul,
      mul_assoc]

lemma emb_injective : Function.Injective emb := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have h : ∀ i, ∑ j, (TrivSqZeroExt.inl (x i j) : R) * r j = 0 := fun i => congrFun hr i
  have hfst : ∀ i, ∑ j, x i j * (r j).fst = 0 := fun i => by
    have h1 := congrArg TrivSqZeroExt.fst (h i)
    rw [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by
      rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
  have hsnd : ∀ i, ∑ j, x i j • (r j).snd = 0 := fun i => by
    have h1 := congrArg TrivSqZeroExt.snd (h i)
    rw [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_zero] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun j _ => by
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero]
  funext q
  refine TrivSqZeroExt.ext ?_ ?_
  · obtain ⟨u, hu⟩ := key 0 (fun j => (r j).fst) (fun _ => 0)
      (fun i => by rw [hfst i, mul_zero]) q
    rw [mul_zero] at hu
    exact hu
  · funext b
    have hv : ∀ j, ∃ v : S, (Submodule.Quotient.mk v : S ⧸ Submodule.span S ({b} : Set S)) =
        (r j).snd b := fun j => Submodule.Quotient.mk_surjective _ _
    choose v hv using hv
    have hw : ∀ i, ∃ w : S, ∑ j, x i j * v j = w * b := fun i => by
      have h1 : (∑ j, x i j • (r j).snd) b = 0 := by rw [hsnd i]; rfl
      have h2 : (∑ j, x i j • (r j).snd) b = ∑ j, x i j • (r j).snd b :=
        Finset.sum_apply b Finset.univ fun j => x i j • (r j).snd
      rw [h2] at h1
      have h3 : (Submodule.Quotient.mk (∑ j, x i j * v j) :
          S ⧸ Submodule.span S ({b} : Set S)) = 0 := by
        rw [← h1]
        have h4 : (Submodule.Quotient.mk (∑ j, x i j * v j) :
            S ⧸ Submodule.span S ({b} : Set S)) =
            ∑ j, Submodule.Quotient.mk (x i j * v j) :=
          map_sum (Submodule.mkQ (Submodule.span S ({b} : Set S))) _ _
        rw [h4]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hv j, ← Submodule.Quotient.mk_smul, smul_eq_mul]
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h3
      obtain ⟨w, hw⟩ := h3
      exact ⟨w, by rw [← hw, smul_eq_mul]⟩
    choose w hw using hw
    obtain ⟨u, hu⟩ := key b v w hw q
    show (r q).snd b = 0
    rw [← hv q, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨u, by rw [hu, smul_eq_mul]⟩

/-- Step 5. -/
lemma unit_or (α : R) : IsUnit α ∨ ∃ r : R, r ≠ 0 ∧ α * r = 0 := by
  classical
  by_cases hb : ∃ b : S, b * α.fst = 1
  · left
    obtain ⟨b, hb⟩ := hb
    have hab : α.fst * b = 1 := by
      have h1 : (α.fst * b - 1) * α.fst = 0 := by
        rw [sub_mul, mul_assoc, hb, mul_one, one_mul, sub_self]
      rcases mul_eq_zero.1 h1 with h | h
      · exact sub_eq_zero.1 h
      · rw [h, mul_zero] at hb
        exact absurd hb zero_ne_one
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact ⟨⟨α.fst, b, hab, hb⟩, rfl⟩
  · right
    obtain ⟨n, hn⟩ : ∃ n : N, n = fun b => Submodule.Quotient.mk (if b = α.fst then 1 else 0) :=
      ⟨_, rfl⟩
    refine ⟨TrivSqZeroExt.inr n, fun h => hb ?_, ?_⟩
    · have h1 : n = 0 := by
        have h2 := congrArg TrivSqZeroExt.snd h
        rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h2
        exact h2
      have h2 : n α.fst = 0 := by rw [h1]; rfl
      rw [hn] at h2
      have h3 : (Submodule.Quotient.mk (if α.fst = α.fst then 1 else 0) :
          S ⧸ Submodule.span S ({α.fst} : Set S)) = 0 := h2
      rw [if_pos rfl] at h3
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h3
      obtain ⟨b, hb'⟩ := h3
      exact ⟨b, by rw [← smul_eq_mul]; exact hb'⟩
    · refine TrivSqZeroExt.ext ?_ ?_
      · rw [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, mul_zero, TrivSqZeroExt.fst_zero]
      · rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          TrivSqZeroExt.snd_zero]
        have h1 : (MulOpposite.op (0 : S)) • α.snd = 0 := by
          rw [MulOpposite.op_zero, zero_smul]
        rw [h1, add_zero]
        funext b
        show α.fst • n b = 0
        rw [hn]
        show α.fst • (Submodule.Quotient.mk (if b = α.fst then 1 else 0) :
          S ⧸ Submodule.span S ({b} : Set S)) = 0
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
        by_cases hba : b = α.fst
        · rw [if_pos hba, mul_one, ← hba]
          exact Submodule.mem_span_singleton_self b
        · rw [if_neg hba, mul_zero]
          exact Submodule.zero_mem _

/-- Step 6. -/
lemma not_injective (f : (Fin (1 + 1) → R) →ₗ[Rᵐᵒᵖ] (Fin 1 → R)) : ¬ Function.Injective f := by
  intro hf
  have hsm : ∀ (i : Fin 2) (r : R),
      f (Pi.single i r) 0 = f (Pi.single i 1) 0 * r := by
    intro i r
    have h1 : (Pi.single i r : Fin 2 → R) = MulOpposite.op r • (Pi.single i 1 : Fin 2 → R) := by
      rw [← Pi.single_smul, op_smul_eq_mul, one_mul]
    rw [h1, map_smul, Pi.smul_apply, op_smul_eq_mul]
  rcases unit_or (f (Pi.single 0 1) 0) with hu | ⟨r, hr, h⟩
  · obtain ⟨γ, hγ⟩ := hu.exists_right_inv
    have h0 : f (Pi.single 0 (γ * f (Pi.single 1 1) 0) + Pi.single 1 (-1)) = 0 := by
      funext k
      rw [Subsingleton.elim k 0, map_add, Pi.add_apply, hsm 0 (γ * f (Pi.single 1 1) 0),
        hsm 1 (-1), ← mul_assoc, hγ, one_mul, mul_neg, mul_one, add_neg_cancel]
      rfl
    have h1 := hf (h0.trans (map_zero f).symm)
    have h2 := congrFun h1 1
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide), zero_add, Pi.zero_apply,
      neg_eq_zero] at h2
    have h3 := congrArg TrivSqZeroExt.fst h2
    rw [TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_zero] at h3
    exact one_ne_zero h3
  · have h0 : f (Pi.single 0 r) = 0 := by
      funext k
      rw [Subsingleton.elim k 0, hsm, h]
      rfl
    have h1 := hf (h0.trans (map_zero f).symm)
    have h2 := congrFun h1 0
    rw [Pi.single_eq_same, Pi.zero_apply] at h2
    exact hr h2

end M1.StrongRank

open M1.StrongRank in
theorem OMA.solution : type_of% @OMA.S_mo_317422.main := by
  refine ⟨R, inferInstance, ?_, 2, by norm_num, emb, emb_injective⟩
  rintro ⟨f, hf⟩
  exact not_injective f hf

import OMAStatements.S_mo_459660
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Source: https://mathoverflow.net/questions/459660/orthogonal-representation-of-free-products-of-two-groups

Explicit construction of orthogonal representations of the free product `Γ = Monoid.Coprod A B`
from orthogonal representations of `A` and `B`, via an infinite tensor product over the
vertices `(A ∗ B)/A ⊔ (A ∗ B)/B` of the Bass-Serre tree:
1. Using `Orthonormal.exists_hilbertBasis_extension`, we identify `(H_A, ξ_A)` with
   `ℓ²(Option I_A, ℝ)` (with `ξ_A ↔ δ_none`) and `(H_B, ξ_B)` with `ℓ²(Option I_B, ℝ)`.
2. On `H = ℓ²(FinConf VA VB I_A I_B, ℝ)` (finite-support configurations over the Bass-Serre
   tree vertices), each `a ∈ A` acts by applying `π_A(a)` at the base vertex `1·A` followed
   by the global left-translation permutation by `inl a` (which fixes `1·A`), and similarly
   for `b ∈ B` at `1·B`. By `Monoid.Coprod.lift`, this defines an orthogonal representation
   `π : A ∗ B →* (H ≃ₗᵢ[ℝ] H)` whose matrix coefficient on any reduced alternating word
   `w = g_1 ⋯ g_k` factors as `∏_r φ(g_r)`.
3. For sequences of finitely supported matrix coefficients of `A` and `B` converging pointwise
   to `1`, taking `L²`-direct sums with the left regular representations `ℓ²(A)` and `ℓ²(B)`
   with weight `ε_n = 1/(n+2)` ensures strict contraction `|φ'_n(x)| ≤ 1 - ε_n < 1` off `1`,
   so applying (1) yields an explicit sequence of orthogonal representations of `A ∗ B` whose
   matrix coefficients vanish at infinity and converge pointwise to `1`.
-/

open OMA.S_mo_459660
open scoped ENNReal InnerProductSpace

namespace OMA.P_mo_459660

/-! ### Section 1: Alternating reduced words and faithful action of `Monoid.Coprod A B` -/

section ReducedWords

variable {A B : Type} [Group A] [Group B]

private def reduceConsA [DecidableEq A] (a : A) : List (A ⊕ B) → List (A ⊕ B)
  | [] => if a = 1 then [] else [.inl a]
  | .inl a' :: rest => if a * a' = 1 then rest else .inl (a * a') :: rest
  | .inr b :: rest => if a = 1 then .inr b :: rest else .inl a :: .inr b :: rest

private def reduceConsB [DecidableEq B] (b : B) : List (A ⊕ B) → List (A ⊕ B)
  | [] => if b = 1 then [] else [.inr b]
  | .inr b' :: rest => if b * b' = 1 then rest else .inr (b * b') :: rest
  | .inl a :: rest => if b = 1 then .inl a :: rest else .inr b :: .inl a :: rest

private lemma isReduced_tail {x : A ⊕ B} {w : List (A ⊕ B)} (h : IsReducedWord (x :: w)) :
    IsReducedWord w := by
  cases x with
  | inl a =>
    cases w with
    | nil => trivial
    | cons y rest =>
      cases y with
      | inl _ => exact False.elim h
      | inr b => exact h.2
  | inr b =>
    cases w with
    | nil => trivial
    | cons y rest =>
      cases y with
      | inl a => exact h.2
      | inr _ => exact False.elim h

private lemma isReduced_head_inl {a : A} {w : List (A ⊕ B)}
    (h : IsReducedWord (.inl a :: w)) : a ≠ 1 := by
  cases w with
  | nil => exact h
  | cons y _ =>
    cases y with
    | inl _ => exact False.elim h
    | inr _ => exact h.1

private lemma isReduced_head_inr {b : B} {w : List (A ⊕ B)}
    (h : IsReducedWord (.inr b :: w)) : b ≠ 1 := by
  cases w with
  | nil => exact h
  | cons y _ =>
    cases y with
    | inr _ => exact False.elim h
    | inl _ => exact h.1

private lemma isReduced_reduceConsA [DecidableEq A] (a : A) {w : List (A ⊕ B)}
    (hw : IsReducedWord w) : IsReducedWord (reduceConsA a w) := by
  cases w with
  | nil =>
    dsimp [reduceConsA]
    split_ifs with h
    · trivial
    · exact h
  | cons x rest =>
    cases x with
    | inl a' =>
      dsimp [reduceConsA]
      split_ifs with h
      · exact isReduced_tail hw
      · cases rest with
        | nil => exact h
        | cons y rest' =>
          cases y with
          | inl _ => exact False.elim hw
          | inr b => exact ⟨h, hw.2⟩
    | inr b =>
      dsimp [reduceConsA]
      split_ifs with h
      · exact hw
      · exact ⟨h, hw⟩

private lemma isReduced_reduceConsB [DecidableEq B] (b : B) {w : List (A ⊕ B)}
    (hw : IsReducedWord w) : IsReducedWord (reduceConsB b w) := by
  cases w with
  | nil =>
    dsimp [reduceConsB]
    split_ifs with h
    · trivial
    · exact h
  | cons x rest =>
    cases x with
    | inr b' =>
      dsimp [reduceConsB]
      split_ifs with h
      · exact isReduced_tail hw
      · cases rest with
        | nil => exact h
        | cons y rest' =>
          cases y with
          | inr _ => exact False.elim hw
          | inl a => exact ⟨h, hw.2⟩
    | inl a =>
      dsimp [reduceConsB]
      split_ifs with h
      · exact hw
      · exact ⟨h, hw⟩

private lemma reduceConsA_one [DecidableEq A] {w : List (A ⊕ B)} (hw : IsReducedWord w) :
    reduceConsA (1 : A) w = w := by
  cases w with
  | nil => simp [reduceConsA]
  | cons x rest =>
    cases x with
    | inl a' => simp [reduceConsA, isReduced_head_inl hw]
    | inr b => simp [reduceConsA]

private lemma reduceConsB_one [DecidableEq B] {w : List (A ⊕ B)} (hw : IsReducedWord w) :
    reduceConsB (1 : B) w = w := by
  cases w with
  | nil => simp [reduceConsB]
  | cons x rest =>
    cases x with
    | inr b' => simp [reduceConsB, isReduced_head_inr hw]
    | inl a => simp [reduceConsB]

private lemma reduceConsA_mul [DecidableEq A] (a₁ a₂ : A) {w : List (A ⊕ B)}
    (hw : IsReducedWord w) :
    reduceConsA (a₁ * a₂) w = reduceConsA a₁ (reduceConsA a₂ w) := by
  cases w with
  | nil =>
    dsimp [reduceConsA]
    by_cases h2 : a₂ = 1
    · subst h2; simp [reduceConsA]
    · simp only [h2, ↓reduceIte, reduceConsA]
  | cons x rest =>
    cases x with
    | inl a' =>
      dsimp [reduceConsA]
      by_cases h2 : a₂ * a' = 1
      · simp only [h2, ↓reduceIte]
        have hmul : a₁ * a₂ * a' = a₁ := by rw [mul_assoc, h2, mul_one]
        rw [hmul]
        cases rest with
        | nil => rfl
        | cons y rest' =>
          cases y with
          | inl _ => exact False.elim hw
          | inr b => rfl
      · simp only [h2, ↓reduceIte, reduceConsA, mul_assoc]
    | inr b =>
      dsimp [reduceConsA]
      by_cases h2 : a₂ = 1
      · subst h2; simp [reduceConsA]
      · simp only [h2, ↓reduceIte, reduceConsA]

private lemma reduceConsB_mul [DecidableEq B] (b₁ b₂ : B) {w : List (A ⊕ B)}
    (hw : IsReducedWord w) :
    reduceConsB (b₁ * b₂) w = reduceConsB b₁ (reduceConsB b₂ w) := by
  cases w with
  | nil =>
    dsimp [reduceConsB]
    by_cases h2 : b₂ = 1
    · subst h2; simp [reduceConsB]
    · simp only [h2, ↓reduceIte, reduceConsB]
  | cons x rest =>
    cases x with
    | inr b' =>
      dsimp [reduceConsB]
      by_cases h2 : b₂ * b' = 1
      · simp only [h2, ↓reduceIte]
        have hmul : b₁ * b₂ * b' = b₁ := by rw [mul_assoc, h2, mul_one]
        rw [hmul]
        cases rest with
        | nil => rfl
        | cons y rest' =>
          cases y with
          | inr _ => exact False.elim hw
          | inl a => rfl
      · simp only [h2, ↓reduceIte, reduceConsB, mul_assoc]
    | inl a =>
      dsimp [reduceConsB]
      by_cases h2 : b₂ = 1
      · subst h2; simp [reduceConsB]
      · simp only [h2, ↓reduceIte, reduceConsB]

private lemma evalWord_reduceConsA [DecidableEq A] (a : A) (w : List (A ⊕ B)) :
    evalWord (reduceConsA a w) = Monoid.Coprod.inl a * evalWord w := by
  cases w with
  | nil =>
    dsimp [reduceConsA]
    split_ifs with h
    · subst h; simp [evalWord]
    · simp [evalWord]
  | cons x rest =>
    cases x with
    | inl a' =>
      dsimp [reduceConsA]
      split_ifs with h
      · simp only [evalWord, ← mul_assoc, ← map_mul, h, map_one, one_mul]
      · simp only [evalWord, ← mul_assoc, ← map_mul]
    | inr b =>
      dsimp [reduceConsA]
      split_ifs with h
      · subst h; simp [evalWord]
      · simp [evalWord]

private lemma evalWord_reduceConsB [DecidableEq B] (b : B) (w : List (A ⊕ B)) :
    evalWord (reduceConsB b w) = Monoid.Coprod.inr b * evalWord w := by
  cases w with
  | nil =>
    dsimp [reduceConsB]
    split_ifs with h
    · subst h; simp [evalWord]
    · simp [evalWord]
  | cons x rest =>
    cases x with
    | inr b' =>
      dsimp [reduceConsB]
      split_ifs with h
      · simp only [evalWord, ← mul_assoc, ← map_mul, h, map_one, one_mul]
      · simp only [evalWord, ← mul_assoc, ← map_mul]
    | inl a =>
      dsimp [reduceConsB]
      split_ifs with h
      · subst h; simp [evalWord]
      · simp [evalWord]

private abbrev RedWord (A B : Type) [Group A] [Group B] :=
  { w : List (A ⊕ B) // IsReducedWord w }

private def actA [DecidableEq A] : A →* Equiv.Perm (RedWord A B) where
  toFun a :=
    { toFun := fun w => ⟨reduceConsA a w.1, isReduced_reduceConsA a w.2⟩
      invFun := fun w => ⟨reduceConsA a⁻¹ w.1, isReduced_reduceConsA a⁻¹ w.2⟩
      left_inv := fun w => Subtype.ext (by dsimp only; rw [← reduceConsA_mul _ _ w.2, inv_mul_cancel, reduceConsA_one w.2])
      right_inv := fun w => Subtype.ext (by dsimp only; rw [← reduceConsA_mul _ _ w.2, mul_inv_cancel, reduceConsA_one w.2]) }
  map_one' := Equiv.ext fun w => Subtype.ext (reduceConsA_one w.2)
  map_mul' a₁ a₂ := Equiv.ext fun w => Subtype.ext (reduceConsA_mul a₁ a₂ w.2)

private def actB [DecidableEq B] : B →* Equiv.Perm (RedWord A B) where
  toFun b :=
    { toFun := fun w => ⟨reduceConsB b w.1, isReduced_reduceConsB b w.2⟩
      invFun := fun w => ⟨reduceConsB b⁻¹ w.1, isReduced_reduceConsB b⁻¹ w.2⟩
      left_inv := fun w => Subtype.ext (by dsimp only; rw [← reduceConsB_mul _ _ w.2, inv_mul_cancel, reduceConsB_one w.2])
      right_inv := fun w => Subtype.ext (by dsimp only; rw [← reduceConsB_mul _ _ w.2, mul_inv_cancel, reduceConsB_one w.2]) }
  map_one' := Equiv.ext fun w => Subtype.ext (reduceConsB_one w.2)
  map_mul' b₁ b₂ := Equiv.ext fun w => Subtype.ext (reduceConsB_mul b₁ b₂ w.2)

private def wordAct [DecidableEq A] [DecidableEq B] :
    Monoid.Coprod A B →* Equiv.Perm (RedWord A B) :=
  Monoid.Coprod.lift actA actB

private lemma wordAct_evalWord [DecidableEq A] [DecidableEq B]
    (w : List (A ⊕ B)) (hw : IsReducedWord w) :
    (wordAct (evalWord w) ⟨[], trivial⟩).1 = w := by
  induction w with
  | nil => simp [evalWord, wordAct]
  | cons x rest ih =>
    have ih' := ih (isReduced_tail hw)
    cases x with
    | inl a =>
      have ha := isReduced_head_inl hw
      change (wordAct (Monoid.Coprod.inl a * evalWord rest) ⟨[], trivial⟩).1 = .inl a :: rest
      rw [map_mul, Equiv.Perm.mul_apply]; dsimp only [wordAct]; rw [Monoid.Coprod.lift_apply_inl]
      change reduceConsA a (wordAct (evalWord rest) ⟨[], trivial⟩).1 = .inl a :: rest
      rw [ih']
      cases rest with
      | nil => simp [reduceConsA, ha]
      | cons y rest' =>
        cases y with
        | inl _ => exact False.elim hw
        | inr b => simp [reduceConsA, ha]
    | inr b =>
      have hb := isReduced_head_inr hw
      change (wordAct (Monoid.Coprod.inr b * evalWord rest) ⟨[], trivial⟩).1 = .inr b :: rest
      rw [map_mul, Equiv.Perm.mul_apply]; dsimp only [wordAct]; rw [Monoid.Coprod.lift_apply_inr]
      change reduceConsB b (wordAct (evalWord rest) ⟨[], trivial⟩).1 = .inr b :: rest
      rw [ih']
      cases rest with
      | nil => simp [reduceConsB, hb]
      | cons y rest' =>
        cases y with
        | inr _ => exact False.elim hw
        | inl a => simp [reduceConsB, hb]

private lemma exists_reducedWord [DecidableEq A] [DecidableEq B] (g : Monoid.Coprod A B) :
    ∃ w : List (A ⊕ B), IsReducedWord w ∧ evalWord w = g := by
  induction g using Monoid.Coprod.induction_on' with
  | one => exact ⟨[], trivial, rfl⟩
  | inl_mul a x ih =>
    rcases ih with ⟨w, hw, rfl⟩
    exact ⟨reduceConsA a w, isReduced_reduceConsA a hw, evalWord_reduceConsA a w⟩
  | inr_mul b x ih =>
    rcases ih with ⟨w, hw, rfl⟩
    exact ⟨reduceConsB b w, isReduced_reduceConsB b hw, evalWord_reduceConsB b w⟩

private lemma evalWord_not_mem_range_inl [DecidableEq A] [DecidableEq B]
    {b : B} {rest : List (A ⊕ B)} (hw : IsReducedWord (.inr b :: rest)) :
    evalWord (.inr b :: rest) ∉ (Monoid.Coprod.inl : A →* Monoid.Coprod A B).range := by
  rintro ⟨a, ha⟩
  have h1 := congrArg (fun g => (wordAct g ⟨[], trivial⟩).1) ha
  rw [wordAct_evalWord (.inr b :: rest) hw] at h1
  have h2 : (wordAct (Monoid.Coprod.inl a) ⟨[], trivial⟩).1 = reduceConsA a ([] : List (A ⊕ B)) := by
    rw [show wordAct (Monoid.Coprod.inl a) = actA a from Monoid.Coprod.lift_apply_inl _ _ a]
    rfl
  rw [h2] at h1
  dsimp [reduceConsA] at h1
  split_ifs at h1 <;> cases h1

private lemma evalWord_not_mem_range_inr [DecidableEq A] [DecidableEq B]
    {a : A} {rest : List (A ⊕ B)} (hw : IsReducedWord (.inl a :: rest)) :
    evalWord (.inl a :: rest) ∉ (Monoid.Coprod.inr : B →* Monoid.Coprod A B).range := by
  rintro ⟨b, hb⟩
  have h1 := congrArg (fun g => (wordAct g ⟨[], trivial⟩).1) hb
  rw [wordAct_evalWord (.inl a :: rest) hw] at h1
  have h2 : (wordAct (Monoid.Coprod.inr b) ⟨[], trivial⟩).1 = reduceConsB b ([] : List (A ⊕ B)) := by
    rw [show wordAct (Monoid.Coprod.inr b) = actB b from Monoid.Coprod.lift_apply_inr _ _ b]
    rfl
  rw [h2] at h1
  dsimp [reduceConsB] at h1
  split_ifs at h1 <;> cases h1

end ReducedWords

/-! ### Section 2: `ℓ²` coordinate permutations and fiberwise isometries -/

section LpTools

private abbrev L2 (α : Type) := lp (fun _ : α => ℝ) 2

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma two_toReal_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma memℓp_two_iff {α : Type} (f : α → ℝ) :
    Memℓp f 2 ↔ Summable (fun a : α => ‖f a‖ ^ 2) := by
  rw [memℓp_gen_iff two_toReal_pos]
  have h : (fun a : α => ‖f a‖ ^ (2 : ℝ≥0∞).toReal) = fun a : α => ‖f a‖ ^ 2 := by
    funext a; rw [two_toReal_eq, Real.rpow_two]
  rw [h]

private lemma l2_norm_sq {α : Type} (f : L2 α) :
    ‖f‖ ^ 2 = ∑' a : α, ‖f a‖ ^ 2 := by
  have h1 := lp.norm_rpow_eq_tsum two_toReal_pos f
  rw [two_toReal_eq, Real.rpow_two] at h1
  have h2 : (fun a : α => ‖f a‖ ^ (2 : ℝ)) = fun a : α => ‖f a‖ ^ 2 := by
    funext a; exact Real.rpow_two _
  rwa [h2] at h1

private lemma memℓp_equiv {α β : Type} (e : α ≃ β) (f : L2 α) :
    Memℓp (fun b : β => f (e.symm b)) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  exact e.symm.summable_iff.2 ((memℓp_gen_iff two_toReal_pos).1 f.2)

private noncomputable def lpCongr {α β : Type} (e : α ≃ β) : L2 α ≃ₗᵢ[ℝ] L2 β where
  toFun f := ⟨fun b => f (e.symm b), memℓp_equiv e f⟩
  invFun f := ⟨fun a => f (e a), memℓp_equiv e.symm f⟩
  left_inv f := by ext a; simp
  right_inv f := by ext b; simp
  map_add' f g := by ext b; rfl
  map_smul' c f := by ext b; rfl
  norm_map' f := by
    set g : L2 β := ⟨fun b => f (e.symm b), memℓp_equiv e f⟩
    have hsq : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
      have h1 := lp.norm_rpow_eq_tsum two_toReal_pos g
      have h2 := lp.norm_rpow_eq_tsum two_toReal_pos f
      rw [two_toReal_eq, Real.rpow_two] at h1 h2
      rw [h1, h2]
      exact e.symm.tsum_eq (fun a => ‖f a‖ ^ (2 : ℝ))
    exact (sq_eq_sq₀ (norm_nonneg g) (norm_nonneg f)).mp hsq

private noncomputable def lpPerm {α : Type} (σ : Equiv.Perm α) : L2 α ≃ₗᵢ[ℝ] L2 α :=
  lpCongr σ

@[simp]
private lemma lpPerm_apply {α : Type} (σ : Equiv.Perm α) (f : L2 α) (a : α) :
    lpPerm σ f a = f (σ.symm a) := rfl

private lemma lpPerm_one {α : Type} : lpPerm (1 : Equiv.Perm α) = 1 := by
  ext f a; rfl

private lemma lpPerm_mul {α : Type} (σ₁ σ₂ : Equiv.Perm α) :
    lpPerm (σ₁ * σ₂) = lpPerm σ₁ * lpPerm σ₂ := by
  ext f a
  change f ((σ₁ * σ₂).symm a) = f (σ₂.symm (σ₁.symm a))
  simp [Equiv.Perm.mul_def]

private lemma memℓp_fiber {α β γ : Type} (e : α ≃ β × γ) (f : L2 α) (c : γ) :
    Memℓp (fun b : β => f (e.symm (b, c))) 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  have hf : Summable (fun p : γ × β => ‖f (e.symm (p.2, p.1))‖ ^ (2 : ℝ≥0∞).toReal) :=
    ((Equiv.prodComm γ β).trans e.symm).summable_iff.2 ((memℓp_gen_iff two_toReal_pos).1 f.2)
  exact ((summable_prod_of_nonneg (fun p => by positivity)).1 hf).1 c

private noncomputable def fiberOf {α β γ : Type} (e : α ≃ β × γ) (f : L2 α) (c : γ) : L2 β :=
  ⟨fun b => f (e.symm (b, c)), memℓp_fiber e f c⟩

private lemma l2_tsum_norm_map {β : Type} (U : L2 β ≃ₗᵢ[ℝ] L2 β) (x : L2 β) :
    (∑' b : β, ‖U x b‖ ^ 2) = ∑' b : β, ‖x b‖ ^ 2 := by
  rw [← l2_norm_sq (U x), ← l2_norm_sq x, U.norm_map]

private lemma memℓp_liftAt {α β γ : Type} (e : α ≃ β × γ) (U : L2 β ≃ₗᵢ[ℝ] L2 β) (f : L2 α) :
    Memℓp (fun a : α => U (fiberOf e f (e a).2) (e a).1) 2 := by
  rw [memℓp_two_iff]
  let φ : γ × β ≃ α := (Equiv.prodComm γ β).trans e.symm
  have hf : Summable (fun p : γ × β => ‖f (φ p)‖ ^ 2) :=
    φ.summable_iff.2 ((memℓp_two_iff (⇑f)).1 f.2)
  have hprod := (summable_prod_of_nonneg (fun p : γ × β => sq_nonneg ‖f (φ p)‖)).1 hf
  have hprod' : Summable (fun p : γ × β => ‖U (fiberOf e f p.1) p.2‖ ^ 2) := by
    rw [summable_prod_of_nonneg (fun p : γ × β => sq_nonneg ‖U (fiberOf e f p.1) p.2‖)]
    refine ⟨fun c => (memℓp_two_iff (⇑(U (fiberOf e f c)))).1 (U (fiberOf e f c)).2, ?_⟩
    have heq : (fun c : γ => ∑' b : β, ‖U (fiberOf e f c) b‖ ^ 2) =
        (fun c : γ => ∑' b : β, ‖f (φ (c, b))‖ ^ 2) := by
      funext c
      rw [l2_tsum_norm_map U (fiberOf e f c)]
      exact tsum_congr fun _ => rfl
    rw [heq]
    exact hprod.2
  exact (φ.symm.summable_iff.2 hprod').congr fun _ => rfl

private noncomputable def lpLiftAtFun {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) (f : L2 α) : L2 α :=
  ⟨fun a => U (fiberOf e f (e a).2) (e a).1, memℓp_liftAt e U f⟩

private lemma fiberOf_lpLiftAtFun {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) (f : L2 α) (c : γ) :
    fiberOf e (lpLiftAtFun e U f) c = U (fiberOf e f c) := by
  ext b
  change U (fiberOf e f (e (e.symm (b, c))).2) (e (e.symm (b, c))).1 = U (fiberOf e f c) b
  rw [e.apply_symm_apply]

private lemma lpLiftAtFun_left_inv {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) (f : L2 α) :
    lpLiftAtFun e U.symm (lpLiftAtFun e U f) = f := by
  ext a
  change U.symm (fiberOf e (lpLiftAtFun e U f) (e a).2) (e a).1 = f a
  rw [fiberOf_lpLiftAtFun, U.symm_apply_apply]
  change f (e.symm ((e a).1, (e a).2)) = f a
  rw [Prod.mk.eta, e.symm_apply_apply]

private lemma lpLiftAtFun_right_inv {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) (f : L2 α) :
    lpLiftAtFun e U (lpLiftAtFun e U.symm f) = f := by
  ext a
  change U (fiberOf e (lpLiftAtFun e U.symm f) (e a).2) (e a).1 = f a
  rw [fiberOf_lpLiftAtFun, U.apply_symm_apply]
  change f (e.symm ((e a).1, (e a).2)) = f a
  rw [Prod.mk.eta, e.symm_apply_apply]

private lemma lpLiftAtFun_add {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) (f g : L2 α) :
    lpLiftAtFun e U (f + g) = lpLiftAtFun e U f + lpLiftAtFun e U g := by
  ext a
  have hfib : fiberOf e (f + g) (e a).2 = fiberOf e f (e a).2 + fiberOf e g (e a).2 := by
    ext b; rfl
  change U (fiberOf e (f + g) (e a).2) (e a).1 =
    U (fiberOf e f (e a).2) (e a).1 + U (fiberOf e g (e a).2) (e a).1
  rw [hfib, map_add]; rfl

private lemma lpLiftAtFun_smul {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) (c : ℝ) (f : L2 α) :
    lpLiftAtFun e U (c • f) = c • lpLiftAtFun e U f := by
  ext a
  have hfib : fiberOf e (c • f) (e a).2 = c • fiberOf e f (e a).2 := by
    ext b; rfl
  change U (fiberOf e (c • f) (e a).2) (e a).1 = c * U (fiberOf e f (e a).2) (e a).1
  rw [hfib, map_smul]; rfl

private lemma l2_tsum_prod_sq {α β γ : Type} (e : α ≃ β × γ) (f : L2 α) :
    (∑' a : α, ‖f a‖ ^ 2) = ∑' c : γ, ∑' b : β, ‖fiberOf e f c b‖ ^ 2 := by
  let φ : γ × β ≃ α := (Equiv.prodComm γ β).trans e.symm
  have hsum : Summable (fun p : γ × β => ‖f (φ p)‖ ^ 2) :=
    φ.summable_iff.2 ((memℓp_two_iff (⇑f)).1 f.2)
  have hfib : ∀ c : γ, Summable (fun b : β => ‖f (φ (c, b))‖ ^ 2) := fun c =>
    (memℓp_two_iff (⇑(fiberOf e f c))).1 (fiberOf e f c).2
  rw [← φ.tsum_eq (fun a => ‖f a‖ ^ 2), hsum.tsum_prod' hfib]
  rfl

private lemma lpLiftAtFun_norm {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) (f : L2 α) :
    ‖lpLiftAtFun e U f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [l2_norm_sq, l2_norm_sq, l2_tsum_prod_sq e, l2_tsum_prod_sq e]
  refine tsum_congr fun c => ?_
  rw [fiberOf_lpLiftAtFun, l2_tsum_norm_map]

private noncomputable def lpLiftAt {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) : L2 α ≃ₗᵢ[ℝ] L2 α where
  toFun := lpLiftAtFun e U
  invFun := lpLiftAtFun e U.symm
  left_inv := lpLiftAtFun_left_inv e U
  right_inv := lpLiftAtFun_right_inv e U
  map_add' := lpLiftAtFun_add e U
  map_smul' := lpLiftAtFun_smul e U
  norm_map' := lpLiftAtFun_norm e U

@[simp]
private lemma lpLiftAt_apply {α β γ : Type} (e : α ≃ β × γ)
    (U : L2 β ≃ₗᵢ[ℝ] L2 β) (f : L2 α) (a : α) :
    lpLiftAt e U f a = U (fiberOf e f (e a).2) (e a).1 := rfl

private lemma lpLiftAt_one {α β γ : Type} (e : α ≃ β × γ) :
    lpLiftAt e (1 : L2 β ≃ₗᵢ[ℝ] L2 β) = 1 := by
  ext f a; simp [fiberOf]

private lemma lpLiftAt_mul {α β γ : Type} (e : α ≃ β × γ)
    (U₁ U₂ : L2 β ≃ₗᵢ[ℝ] L2 β) :
    lpLiftAt e (U₁ * U₂) = lpLiftAt e U₁ * lpLiftAt e U₂ := by
  ext f a
  have hfib : fiberOf e (lpLiftAt e U₂ f) (e a).2 = U₂ (fiberOf e f (e a).2) := by
    ext b; simp [fiberOf, e.apply_symm_apply]
  change U₁ (U₂ (fiberOf e f (e a).2)) (e a).1 =
    U₁ (fiberOf e (lpLiftAt e U₂ f) (e a).2) (e a).1
  rw [hfib]

end LpTools

/-! ### Section 3: Pointed Hilbert basis identifying `(H, ξ)` with `(ℓ²(Option I, ℝ), δ_none)` -/

section PointedHilbertBasis

private lemma exists_pointed_l2_equiv {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ : H) (hξ : ‖ξ‖ = 1) :
    ∃ (I : Type) (_ : DecidableEq I) (e : H ≃ₗᵢ[ℝ] L2 (Option I)),
      e ξ = lp.single 2 none (1 : ℝ) ∧ ∀ v : H, e v none = ⟪v, ξ⟫_ℝ := by
  classical
  have hs : Orthonormal ℝ ((↑) : ({ξ} : Set H) → H) := by
    rw [orthonormal_iff_ite]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rw [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy
    simp [real_inner_self_eq_norm_sq, hξ]
  obtain ⟨w, b, hsub, hb_coe⟩ := hs.exists_hilbertBasis_extension
  let ξw : w := ⟨ξ, hsub (Set.mem_singleton ξ)⟩
  let I : Type := { x : w // x ≠ ξw }
  let ew : w ≃ Option I :=
    { toFun := fun x => if hx : x = ξw then none else some ⟨x, hx⟩
      invFun := fun o => match o with | none => ξw | some y => y.1
      left_inv := fun x => by by_cases hx : x = ξw <;> simp [hx]
      right_inv := fun o => by cases o with | none => simp | some y => simp [y.2] }
  let e : H ≃ₗᵢ[ℝ] L2 (Option I) := b.repr.trans (lpCongr ew)
  have hbξ : b ξw = ξ := by rw [hb_coe]
  refine ⟨I, inferInstance, e, ?_, ?_⟩
  · ext o
    change b.repr ξ (ew.symm o) = lp.single (E := fun _ : Option I => ℝ) 2 none (1 : ℝ) o
    rw [b.repr_apply_apply, lp.coeFn_single]
    cases o with
    | none =>
      change ⟪b ξw, ξ⟫_ℝ = (1 : ℝ)
      rw [hbξ, real_inner_self_eq_norm_sq, hξ, one_pow]
    | some y =>
      change ⟪b y.1, ξ⟫_ℝ = 0
      rw [← hbξ]
      exact (orthonormal_iff_ite.1 b.orthonormal y.1 ξw).trans (if_neg y.2)
  · intro v
    change b.repr v ξw = ⟪v, ξ⟫_ℝ
    rw [b.repr_apply_apply, hbξ, real_inner_comm]

end PointedHilbertBasis

/-! ### Section 4: Bass-Serre tree infinite tensor product representation -/

section FreeProductRep

private structure FinConf (VA VB IA IB : Type) where
  fA : VA → Option IA
  fB : VB → Option IB
  hfA : {v : VA | fA v ≠ none}.Finite
  hfB : {v : VB | fB v ≠ none}.Finite

private lemma FinConf.ext {VA VB IA IB : Type} {c₁ c₂ : FinConf VA VB IA IB}
    (hA : c₁.fA = c₂.fA) (hB : c₁.fB = c₂.fB) : c₁ = c₂ := by
  cases c₁; cases c₂; cases hA; cases hB; rfl

private def vac (VA VB IA IB : Type) : FinConf VA VB IA IB where
  fA := fun _ => none
  fB := fun _ => none
  hfA := by simp
  hfB := by simp

private def splitAtA {VA VB IA IB : Type} [DecidableEq VA] (v₀ : VA) :
    FinConf VA VB IA IB ≃ Option IA × { c : FinConf VA VB IA IB // c.fA v₀ = none } where
  toFun c :=
    (c.fA v₀,
      ⟨⟨Function.update c.fA v₀ none, c.fB,
        c.hfA.subset (fun v hv => by
          simp only [Set.mem_setOf_eq, Function.update_apply] at hv ⊢
          split_ifs at hv with h
          · exact (hv rfl).elim
          · exact hv),
        c.hfB⟩, by simp⟩)
  invFun p :=
    ⟨Function.update p.2.1.fA v₀ p.1, p.2.1.fB,
      (p.2.1.hfA.union (Set.finite_singleton v₀)).subset (fun v hv => by
        simp only [Set.mem_setOf_eq, Function.update_apply] at hv
        by_cases h : v = v₀
        · exact Or.inr h
        · rw [if_neg h] at hv; exact Or.inl hv),
      p.2.1.hfB⟩
  left_inv c := by
    refine FinConf.ext (funext fun v => ?_) rfl
    simp only [Function.update_idem, Function.update_eq_self]
  right_inv p := by
    rcases p with ⟨o, ⟨c, hc⟩⟩
    refine Prod.ext (by simp) ?_
    apply Subtype.ext
    refine FinConf.ext ?_ rfl
    change Function.update (Function.update c.fA v₀ o) v₀ none = c.fA
    rw [Function.update_idem, ← hc, Function.update_eq_self]

private def splitAtB {VA VB IA IB : Type} [DecidableEq VB] (v₁ : VB) :
    FinConf VA VB IA IB ≃ Option IB × { c : FinConf VA VB IA IB // c.fB v₁ = none } where
  toFun c :=
    (c.fB v₁,
      ⟨⟨c.fA, Function.update c.fB v₁ none, c.hfA,
        c.hfB.subset (fun v hv => by
          simp only [Set.mem_setOf_eq, Function.update_apply] at hv ⊢
          split_ifs at hv with h
          · exact (hv rfl).elim
          · exact hv)⟩, by simp⟩)
  invFun p :=
    ⟨p.2.1.fA, Function.update p.2.1.fB v₁ p.1, p.2.1.hfA,
      (p.2.1.hfB.union (Set.finite_singleton v₁)).subset (fun v hv => by
        simp only [Set.mem_setOf_eq, Function.update_apply] at hv
        by_cases h : v = v₁
        · exact Or.inr h
        · rw [if_neg h] at hv; exact Or.inl hv)⟩
  left_inv c := by
    refine FinConf.ext rfl (funext fun v => ?_)
    simp only [Function.update_idem, Function.update_eq_self]
  right_inv p := by
    rcases p with ⟨o, ⟨c, hc⟩⟩
    refine Prod.ext (by simp) ?_
    apply Subtype.ext
    refine FinConf.ext rfl ?_
    change Function.update (Function.update c.fB v₁ o) v₁ none = c.fB
    rw [Function.update_idem, ← hc, Function.update_eq_self]

private def permConf {G VA VB IA IB : Type} [Group G] [MulAction G VA] [MulAction G VB]
    (g : G) : Equiv.Perm (FinConf VA VB IA IB) where
  toFun c :=
    ⟨fun v => c.fA (g⁻¹ • v), fun v => c.fB (g⁻¹ • v),
      (c.hfA.image (g • ·)).subset (fun v hv => ⟨g⁻¹ • v, hv, smul_inv_smul g v⟩),
      (c.hfB.image (g • ·)).subset (fun v hv => ⟨g⁻¹ • v, hv, smul_inv_smul g v⟩)⟩
  invFun c :=
    ⟨fun v => c.fA (g • v), fun v => c.fB (g • v),
      (c.hfA.image (g⁻¹ • ·)).subset (fun v hv => ⟨g • v, hv, inv_smul_smul g v⟩),
      (c.hfB.image (g⁻¹ • ·)).subset (fun v hv => ⟨g • v, hv, inv_smul_smul g v⟩)⟩
  left_inv c := by refine FinConf.ext (funext fun v => ?_) (funext fun v => ?_) <;> simp
  right_inv c := by refine FinConf.ext (funext fun v => ?_) (funext fun v => ?_) <;> simp

private lemma permConf_one {G VA VB IA IB : Type} [Group G] [MulAction G VA] [MulAction G VB] :
    permConf (VA := VA) (VB := VB) (IA := IA) (IB := IB) (1 : G) = 1 := by
  ext c
  refine FinConf.ext (funext fun v => ?_) (funext fun v => ?_) <;> simp [permConf]

private lemma permConf_mul {G VA VB IA IB : Type} [Group G] [MulAction G VA] [MulAction G VB]
    (g₁ g₂ : G) :
    permConf (VA := VA) (VB := VB) (IA := IA) (IB := IB) (g₁ * g₂) =
      permConf g₁ * permConf g₂ := by
  ext c
  refine FinConf.ext (funext fun v => ?_) (funext fun v => ?_) <;> simp [permConf, mul_smul]

private lemma lpPerm_comm_lpLiftAt_of_fixA {G VA VB IA IB : Type} [Group G]
    [MulAction G VA] [MulAction G VB] [DecidableEq VA]
    {g : G} {v₀ : VA} (hfix : g • v₀ = v₀) (U : L2 (Option IA) ≃ₗᵢ[ℝ] L2 (Option IA)) :
    lpPerm (permConf (VA := VA) (VB := VB) (IA := IA) (IB := IB) g) *
        lpLiftAt (splitAtA (VA := VA) (VB := VB) (IA := IA) (IB := IB) v₀) U =
      lpLiftAt (splitAtA (VA := VA) (VB := VB) (IA := IA) (IB := IB) v₀) U *
        lpPerm (permConf (VA := VA) (VB := VB) (IA := IA) (IB := IB) g) := by
  have hfix_inv : g⁻¹ • v₀ = v₀ := by
    calc g⁻¹ • v₀ = g⁻¹ • (g • v₀) := by rw [hfix]
      _ = v₀ := inv_smul_smul g v₀
  ext f c
  change lpLiftAt (splitAtA v₀) U f ((permConf g).symm c) =
    U (fiberOf (splitAtA v₀) (lpPerm (permConf g) f) (splitAtA v₀ c).2) (splitAtA v₀ c).1
  have hc1 : (splitAtA v₀ ((permConf g).symm c)).1 = (splitAtA v₀ c).1 := by
    change c.fA (g • v₀) = c.fA v₀
    rw [hfix]
  have hfib : fiberOf (splitAtA v₀) f (splitAtA v₀ ((permConf g).symm c)).2 =
      fiberOf (splitAtA v₀) (lpPerm (permConf g) f) (splitAtA v₀ c).2 := by
    ext o
    change f ((splitAtA v₀).symm (o, (splitAtA v₀ ((permConf g).symm c)).2)) =
      f ((permConf g).symm ((splitAtA v₀).symm (o, (splitAtA v₀ c).2)))
    refine congrArg f (FinConf.ext (funext fun v => ?_) rfl)
    change Function.update (Function.update (fun w => c.fA (g • w)) v₀ none) v₀ o v =
      Function.update (Function.update c.fA v₀ none) v₀ o (g • v)
    rw [Function.update_idem, Function.update_idem]
    by_cases hv : v = v₀
    · subst hv; simp [hfix]
    · have hgv : g • v ≠ v₀ := fun h => hv (by rw [← inv_smul_smul g v, h, hfix_inv])
      simp [hv, hgv]
  simp only [lpLiftAt_apply, hc1, hfib]

private lemma lpPerm_comm_lpLiftAt_of_fixB {G VA VB IA IB : Type} [Group G]
    [MulAction G VA] [MulAction G VB] [DecidableEq VB]
    {g : G} {v₁ : VB} (hfix : g • v₁ = v₁) (U : L2 (Option IB) ≃ₗᵢ[ℝ] L2 (Option IB)) :
    lpPerm (permConf (VA := VA) (VB := VB) (IA := IA) (IB := IB) g) *
        lpLiftAt (splitAtB (VA := VA) (VB := VB) (IA := IA) (IB := IB) v₁) U =
      lpLiftAt (splitAtB (VA := VA) (VB := VB) (IA := IA) (IB := IB) v₁) U *
        lpPerm (permConf (VA := VA) (VB := VB) (IA := IA) (IB := IB) g) := by
  have hfix_inv : g⁻¹ • v₁ = v₁ := by
    calc g⁻¹ • v₁ = g⁻¹ • (g • v₁) := by rw [hfix]
      _ = v₁ := inv_smul_smul g v₁
  ext f c
  change lpLiftAt (splitAtB v₁) U f ((permConf g).symm c) =
    U (fiberOf (splitAtB v₁) (lpPerm (permConf g) f) (splitAtB v₁ c).2) (splitAtB v₁ c).1
  have hc1 : (splitAtB v₁ ((permConf g).symm c)).1 = (splitAtB v₁ c).1 := by
    change c.fB (g • v₁) = c.fB v₁
    rw [hfix]
  have hfib : fiberOf (splitAtB v₁) f (splitAtB v₁ ((permConf g).symm c)).2 =
      fiberOf (splitAtB v₁) (lpPerm (permConf g) f) (splitAtB v₁ c).2 := by
    ext o
    change f ((splitAtB v₁).symm (o, (splitAtB v₁ ((permConf g).symm c)).2)) =
      f ((permConf g).symm ((splitAtB v₁).symm (o, (splitAtB v₁ c).2)))
    refine congrArg f (FinConf.ext rfl (funext fun v => ?_))
    change Function.update (Function.update (fun w => c.fB (g • w)) v₁ none) v₁ o v =
      Function.update (Function.update c.fB v₁ none) v₁ o (g • v)
    rw [Function.update_idem, Function.update_idem]
    by_cases hv : v = v₁
    · subst hv; simp [hfix]
    · have hgv : g • v ≠ v₁ := fun h => hv (by rw [← inv_smul_smul g v, h, hfix_inv])
      simp [hv, hgv]
  simp only [lpLiftAt_apply, hc1, hfib]

open Classical in
private def IsPureCoord {VA VB IA IB HA HB : Type}
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
    (eA : HA ≃ₗᵢ[ℝ] L2 (Option IA)) (eB : HB ≃ₗᵢ[ℝ] L2 (Option IB))
    (v : L2 (FinConf VA VB IA IB))
    (SA : Finset VA) (SB : Finset VB) (xA : VA → HA) (xB : VB → HB) : Prop :=
  ∀ c : FinConf VA VB IA IB,
    v c = if (∀ u, u ∉ SA → c.fA u = none) ∧ (∀ u, u ∉ SB → c.fB u = none) then
      (∏ u ∈ SA, eA (xA u) (c.fA u)) * (∏ u ∈ SB, eB (xB u) (c.fB u))
    else 0

private lemma isPureCoord_vac {VA VB IA IB HA HB : Type}
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
    [DecidableEq (FinConf VA VB IA IB)]
    (eA : HA ≃ₗᵢ[ℝ] L2 (Option IA)) (eB : HB ≃ₗᵢ[ℝ] L2 (Option IB))
    (ξA : HA) (ξB : HB) :
    IsPureCoord eA eB (lp.single 2 (vac VA VB IA IB) (1 : ℝ)) ∅ ∅ (fun _ => ξA) (fun _ => ξB) := by
  classical
  intro c
  rw [lp.coeFn_single]
  by_cases hc : c = vac VA VB IA IB
  · subst hc; simp [vac, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hc]
    have hnot : ¬ ((∀ u : VA, u ∉ (∅ : Finset VA) → c.fA u = none) ∧
        (∀ u : VB, u ∉ (∅ : Finset VB) → c.fB u = none)) := by
      rintro ⟨h1, h2⟩
      apply hc
      exact FinConf.ext (funext fun u => h1 u (Finset.notMem_empty u)) (funext fun u => h2 u (Finset.notMem_empty u))
    rw [if_neg hnot]

private lemma isPureCoord_lpPerm {G VA VB IA IB HA HB : Type} [Group G]
    [MulAction G VA] [MulAction G VB] [DecidableEq VA] [DecidableEq VB]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
    {eA : HA ≃ₗᵢ[ℝ] L2 (Option IA)} {eB : HB ≃ₗᵢ[ℝ] L2 (Option IB)}
    {v : L2 (FinConf VA VB IA IB)} {SA : Finset VA} {SB : Finset VB}
    {xA : VA → HA} {xB : VB → HB}
    (hv : IsPureCoord eA eB v SA SB xA xB) (g : G) :
    IsPureCoord eA eB (lpPerm (permConf g) v)
      (SA.image (g • ·)) (SB.image (g • ·)) (fun u => xA (g⁻¹ • u)) (fun u => xB (g⁻¹ • u)) := by
  classical
  intro c
  rw [lpPerm_apply, hv ((permConf g).symm c)]
  have hpermA : ∀ u, ((permConf g).symm c).fA u = c.fA (g • u) := fun _ => rfl
  have hpermB : ∀ u, ((permConf g).symm c).fB u = c.fB (g • u) := fun _ => rfl
  simp only [hpermA, hpermB]
  have hcond :
      ((∀ u, u ∉ SA → c.fA (g • u) = none) ∧ (∀ u, u ∉ SB → c.fB (g • u) = none)) ↔
      ((∀ u, u ∉ SA.image (g • ·) → c.fA u = none) ∧
        (∀ u, u ∉ SB.image (g • ·) → c.fB u = none)) := by
    constructor
    · rintro ⟨hA, hB⟩
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · have hmem : g⁻¹ • u ∉ SA := fun h => hu (Finset.mem_image.2 ⟨g⁻¹ • u, h, smul_inv_smul g u⟩)
        simpa [smul_inv_smul] using hA (g⁻¹ • u) hmem
      · have hmem : g⁻¹ • u ∉ SB := fun h => hu (Finset.mem_image.2 ⟨g⁻¹ • u, h, smul_inv_smul g u⟩)
        simpa [smul_inv_smul] using hB (g⁻¹ • u) hmem
    · rintro ⟨hA, hB⟩
      refine ⟨fun u hu => hA (g • u) fun h => ?_, fun u hu => hB (g • u) fun h => ?_⟩
      · rcases Finset.mem_image.1 h with ⟨u', hu', heq⟩
        exact hu ((MulAction.injective g heq) ▸ hu')
      · rcases Finset.mem_image.1 h with ⟨u', hu', heq⟩
        exact hu ((MulAction.injective g heq) ▸ hu')
  by_cases hc : (∀ u, u ∉ SA → c.fA (g • u) = none) ∧ (∀ u, u ∉ SB → c.fB (g • u) = none)
  · rw [if_pos hc, if_pos (hcond.1 hc)]
    congr 1
    · rw [Finset.prod_image (fun _ _ _ _ h => MulAction.injective g h)]
      exact Finset.prod_congr rfl fun u _ => by simp
    · rw [Finset.prod_image (fun _ _ _ _ h => MulAction.injective g h)]
      exact Finset.prod_congr rfl fun u _ => by simp
  · rw [if_neg hc, if_neg (mt hcond.2 hc)]

private lemma isPureCoord_lpLiftAtA {VA VB IA IB HA HB : Type} [DecidableEq VA] [DecidableEq IA]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
    {eA : HA ≃ₗᵢ[ℝ] L2 (Option IA)} {eB : HB ≃ₗᵢ[ℝ] L2 (Option IB)}
    {ξA : HA} (heA_ξ : eA ξA = lp.single 2 none (1 : ℝ))
    {v : L2 (FinConf VA VB IA IB)} {SA : Finset VA} {SB : Finset VB}
    {xA : VA → HA} {xB : VB → HB}
    (hv : IsPureCoord eA eB v SA SB xA xB) {v₀ : VA} (hv₀ : v₀ ∉ SA)
    (T : HA ≃ₗᵢ[ℝ] HA) :
    IsPureCoord eA eB (lpLiftAt (splitAtA v₀) ((eA.symm.trans T).trans eA) v)
      (insert v₀ SA) SB (Function.update xA v₀ (T ξA)) xB := by
  classical
  intro c
  rw [lpLiftAt_apply]
  set rest := (splitAtA v₀ c).2
  by_cases hcond : (∀ u, u ∉ insert v₀ SA → c.fA u = none) ∧ (∀ u, u ∉ SB → c.fB u = none)
  · rw [if_pos hcond]
    set lam : ℝ := (∏ u ∈ SA, eA (xA u) (c.fA u)) * (∏ u ∈ SB, eB (xB u) (c.fB u))
    have hfib : fiberOf (splitAtA v₀) v rest = lam • eA ξA := by
      ext o
      change v ((splitAtA v₀).symm (o, rest)) = lam * eA ξA o
      rw [hv, heA_ξ, lp.coeFn_single]
      have hrest_A : ∀ u, u ∉ SA → (((splitAtA v₀).symm (o, rest)).fA u = none ↔
          (u = v₀ → o = none)) := by
        intro u hu
        simp only [splitAtA, rest, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.update_apply]
        by_cases huv : u = v₀
        · simp [huv]
        · have hne : u ∉ insert v₀ SA := by simp [huv, hu]
          simp [huv, hcond.1 u hne]
      cases o with
      | none =>
        have hok : (∀ u, u ∉ SA → ((splitAtA v₀).symm (none, rest)).fA u = none) ∧
            (∀ u, u ∉ SB → ((splitAtA v₀).symm (none, rest)).fB u = none) :=
          ⟨fun u hu => (hrest_A u hu).2 (fun _ => rfl), hcond.2⟩
        rw [if_pos hok, Pi.single_eq_same, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun u hu => ?_
        have huv : u ≠ v₀ := fun h => hv₀ (by rwa [← h])
        simp [splitAtA, rest, Function.update_of_ne huv]
      | some i =>
        have hbad : ¬ ((∀ u, u ∉ SA → ((splitAtA v₀).symm (some i, rest)).fA u = none) ∧
            (∀ u, u ∉ SB → ((splitAtA v₀).symm (some i, rest)).fB u = none)) := by
          rintro ⟨hA, _⟩
          have := (hrest_A v₀ hv₀).1 (hA v₀ hv₀) rfl
          cases this
        rw [if_neg hbad, Pi.single_eq_of_ne (Option.some_ne_none i), mul_zero]
    rw [hfib, map_smul]
    change lam * eA (T (eA.symm (eA ξA))) (c.fA v₀) = _
    rw [eA.symm_apply_apply, Finset.prod_insert hv₀]
    have hprodA : (∏ u ∈ SA, eA (Function.update xA v₀ (T ξA) u) (c.fA u)) =
        ∏ u ∈ SA, eA (xA u) (c.fA u) :=
      Finset.prod_congr rfl fun u hu => by
        rw [Function.update_of_ne (fun h => hv₀ (by rwa [← h]))]
    rw [hprodA, Function.update_self]
    dsimp [lam]
    ring
  · rw [if_neg hcond]
    have hfib : fiberOf (splitAtA v₀) v rest = 0 := by
      ext o
      change v ((splitAtA v₀).symm (o, rest)) = 0
      rw [hv]
      have hbad : ¬ ((∀ u, u ∉ SA → ((splitAtA v₀).symm (o, rest)).fA u = none) ∧
          (∀ u, u ∉ SB → ((splitAtA v₀).symm (o, rest)).fB u = none)) := by
        rintro ⟨hA, hB⟩
        apply hcond
        refine ⟨fun u hu => ?_, hB⟩
        have huv : u ≠ v₀ := fun h => hu (h ▸ Finset.mem_insert_self v₀ SA)
        have huSA : u ∉ SA := fun h => hu (Finset.mem_insert_of_mem h)
        have := hA u huSA
        simpa [splitAtA, rest, Function.update_of_ne huv] using this
      rw [if_neg hbad]
    rw [hfib, map_zero]
    rfl

private lemma isPureCoord_lpLiftAtB {VA VB IA IB HA HB : Type} [DecidableEq VB] [DecidableEq IB]
    [NormedAddCommGroup HA] [InnerProductSpace ℝ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℝ HB]
    {eA : HA ≃ₗᵢ[ℝ] L2 (Option IA)} {eB : HB ≃ₗᵢ[ℝ] L2 (Option IB)}
    {ξB : HB} (heB_ξ : eB ξB = lp.single 2 none (1 : ℝ))
    {v : L2 (FinConf VA VB IA IB)} {SA : Finset VA} {SB : Finset VB}
    {xA : VA → HA} {xB : VB → HB}
    (hv : IsPureCoord eA eB v SA SB xA xB) {v₁ : VB} (hv₁ : v₁ ∉ SB)
    (T : HB ≃ₗᵢ[ℝ] HB) :
    IsPureCoord eA eB (lpLiftAt (splitAtB v₁) ((eB.symm.trans T).trans eB) v)
      SA (insert v₁ SB) xA (Function.update xB v₁ (T ξB)) := by
  classical
  intro c
  rw [lpLiftAt_apply]
  set rest := (splitAtB v₁ c).2
  by_cases hcond : (∀ u, u ∉ SA → c.fA u = none) ∧ (∀ u, u ∉ insert v₁ SB → c.fB u = none)
  · rw [if_pos hcond]
    set lam : ℝ := (∏ u ∈ SA, eA (xA u) (c.fA u)) * (∏ u ∈ SB, eB (xB u) (c.fB u))
    have hfib : fiberOf (splitAtB v₁) v rest = lam • eB ξB := by
      ext o
      change v ((splitAtB v₁).symm (o, rest)) = lam * eB ξB o
      rw [hv, heB_ξ, lp.coeFn_single]
      have hrest_B : ∀ u, u ∉ SB → (((splitAtB v₁).symm (o, rest)).fB u = none ↔
          (u = v₁ → o = none)) := by
        intro u hu
        simp only [splitAtB, rest, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.update_apply]
        by_cases huv : u = v₁
        · simp [huv]
        · have hne : u ∉ insert v₁ SB := by simp [huv, hu]
          simp [huv, hcond.2 u hne]
      cases o with
      | none =>
        have hok : (∀ u, u ∉ SA → ((splitAtB v₁).symm (none, rest)).fA u = none) ∧
            (∀ u, u ∉ SB → ((splitAtB v₁).symm (none, rest)).fB u = none) :=
          ⟨hcond.1, fun u hu => (hrest_B u hu).2 (fun _ => rfl)⟩
        rw [if_pos hok, Pi.single_eq_same, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun u hu => ?_
        have huv : u ≠ v₁ := fun h => hv₁ (by rwa [← h])
        simp [splitAtB, rest, Function.update_of_ne huv]
      | some i =>
        have hbad : ¬ ((∀ u, u ∉ SA → ((splitAtB v₁).symm (some i, rest)).fA u = none) ∧
            (∀ u, u ∉ SB → ((splitAtB v₁).symm (some i, rest)).fB u = none)) := by
          rintro ⟨_, hB⟩
          have := (hrest_B v₁ hv₁).1 (hB v₁ hv₁) rfl
          cases this
        rw [if_neg hbad, Pi.single_eq_of_ne (Option.some_ne_none i), mul_zero]
    rw [hfib, map_smul]
    change lam * eB (T (eB.symm (eB ξB))) (c.fB v₁) = _
    rw [eB.symm_apply_apply, Finset.prod_insert hv₁]
    have hprodB : (∏ u ∈ SB, eB (Function.update xB v₁ (T ξB) u) (c.fB u)) =
        ∏ u ∈ SB, eB (xB u) (c.fB u) :=
      Finset.prod_congr rfl fun u hu => by
        rw [Function.update_of_ne (fun h => hv₁ (by rwa [← h]))]
    rw [hprodB, Function.update_self]
    dsimp [lam]
    ring
  · rw [if_neg hcond]
    have hfib : fiberOf (splitAtB v₁) v rest = 0 := by
      ext o
      change v ((splitAtB v₁).symm (o, rest)) = 0
      rw [hv]
      have hbad : ¬ ((∀ u, u ∉ SA → ((splitAtB v₁).symm (o, rest)).fA u = none) ∧
          (∀ u, u ∉ SB → ((splitAtB v₁).symm (o, rest)).fB u = none)) := by
        rintro ⟨hA, hB⟩
        apply hcond
        refine ⟨hA, fun u hu => ?_⟩
        have huv : u ≠ v₁ := fun h => hu (h ▸ Finset.mem_insert_self v₁ SB)
        have huSB : u ∉ SB := fun h => hu (Finset.mem_insert_of_mem h)
        have := hB u huSB
        simpa [splitAtB, rest, Function.update_of_ne huv] using this
      rw [if_neg hbad]
    rw [hfib, map_zero]
    rfl

private theorem part1_free_product_rep
    (A B : Type) [Group A] [Group B]
    (HA : Type) [NormedAddCommGroup HA] [InnerProductSpace ℝ HA] [CompleteSpace HA]
    (HB : Type) [NormedAddCommGroup HB] [InnerProductSpace ℝ HB] [CompleteSpace HB]
    (πA : A →* (HA ≃ₗᵢ[ℝ] HA)) (ξA : HA) (hξA : ‖ξA‖ = 1)
    (πB : B →* (HB ≃ₗᵢ[ℝ] HB)) (ξB : HB) (hξB : ‖ξB‖ = 1) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (π : Monoid.Coprod A B →* (H ≃ₗᵢ[ℝ] H)) (Ω : H),
      ‖Ω‖ = 1 ∧
      ∀ w : List (A ⊕ B), IsReducedWord w →
        @inner ℝ H _ (π (evalWord w) Ω) Ω =
          prodCoeff (fun a => @inner ℝ HA _ (πA a ξA) ξA)
            (fun b => @inner ℝ HB _ (πB b ξB) ξB) w := by
  classical
  obtain ⟨IA, hIA_dec, eA, heA_ξ, heA_none⟩ := exists_pointed_l2_equiv ξA hξA
  letI : DecidableEq IA := hIA_dec
  obtain ⟨IB, hIB_dec, eB, heB_ξ, heB_none⟩ := exists_pointed_l2_equiv ξB hξB
  letI : DecidableEq IB := hIB_dec
  let Γ := Monoid.Coprod A B
  let subA : Subgroup Γ := (Monoid.Coprod.inl : A →* Γ).range
  let subB : Subgroup Γ := (Monoid.Coprod.inr : B →* Γ).range
  let VA := Γ ⧸ subA
  let VB := Γ ⧸ subB
  let baseVA : VA := QuotientGroup.mk 1
  let baseVB : VB := QuotientGroup.mk 1
  let H := L2 (FinConf VA VB IA IB)
  have hfixA : ∀ a : A, (Monoid.Coprod.inl a : Γ) • baseVA = baseVA := by
    intro a
    change (QuotientGroup.mk (Monoid.Coprod.inl a * 1) : VA) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simp only [mul_one]
    exact subA.inv_mem ⟨a, rfl⟩
  have hfixB : ∀ b : B, (Monoid.Coprod.inr b : Γ) • baseVB = baseVB := by
    intro b
    change (QuotientGroup.mk (Monoid.Coprod.inr b * 1) : VB) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]
    simp only [mul_one]
    exact subB.inv_mem ⟨b, rfl⟩
  let conjA : A →* (L2 (Option IA) ≃ₗᵢ[ℝ] L2 (Option IA)) :=
    { toFun := fun a => (eA.symm.trans (πA a)).trans eA
      map_one' := by ext f o; simp
      map_mul' := fun a₁ a₂ => by ext f o; simp }
  let conjB : B →* (L2 (Option IB) ≃ₗᵢ[ℝ] L2 (Option IB)) :=
    { toFun := fun b => (eB.symm.trans (πB b)).trans eB
      map_one' := by ext f o; simp
      map_mul' := fun b₁ b₂ => by ext f o; simp }
  let tildeA : A →* (H ≃ₗᵢ[ℝ] H) :=
    { toFun := fun a => lpPerm (permConf (Monoid.Coprod.inl a : Γ)) * lpLiftAt (splitAtA baseVA) (conjA a)
      map_one' := by simp [permConf_one, lpPerm_one, lpLiftAt_one]
      map_mul' := fun a₁ a₂ => by
        rw [map_mul, permConf_mul, lpPerm_mul, map_mul, lpLiftAt_mul]
        calc (lpPerm (permConf (Monoid.Coprod.inl a₁ : Γ)) * lpPerm (permConf (Monoid.Coprod.inl a₂ : Γ))) *
              (lpLiftAt (splitAtA baseVA) (conjA a₁) * lpLiftAt (splitAtA baseVA) (conjA a₂))
            = lpPerm (permConf (Monoid.Coprod.inl a₁ : Γ)) *
              (lpPerm (permConf (Monoid.Coprod.inl a₂ : Γ)) * lpLiftAt (splitAtA baseVA) (conjA a₁)) *
              lpLiftAt (splitAtA baseVA) (conjA a₂) := by group
          _ = lpPerm (permConf (Monoid.Coprod.inl a₁ : Γ)) *
              (lpLiftAt (splitAtA baseVA) (conjA a₁) * lpPerm (permConf (Monoid.Coprod.inl a₂ : Γ))) *
              lpLiftAt (splitAtA baseVA) (conjA a₂) := by
                rw [lpPerm_comm_lpLiftAt_of_fixA (hfixA a₂)]
          _ = (lpPerm (permConf (Monoid.Coprod.inl a₁ : Γ)) * lpLiftAt (splitAtA baseVA) (conjA a₁)) *
              (lpPerm (permConf (Monoid.Coprod.inl a₂ : Γ)) * lpLiftAt (splitAtA baseVA) (conjA a₂)) := by group }
  let tildeB : B →* (H ≃ₗᵢ[ℝ] H) :=
    { toFun := fun b => lpPerm (permConf (Monoid.Coprod.inr b : Γ)) * lpLiftAt (splitAtB baseVB) (conjB b)
      map_one' := by simp [permConf_one, lpPerm_one, lpLiftAt_one]
      map_mul' := fun b₁ b₂ => by
        rw [map_mul, permConf_mul, lpPerm_mul, map_mul, lpLiftAt_mul]
        calc (lpPerm (permConf (Monoid.Coprod.inr b₁ : Γ)) * lpPerm (permConf (Monoid.Coprod.inr b₂ : Γ))) *
              (lpLiftAt (splitAtB baseVB) (conjB b₁) * lpLiftAt (splitAtB baseVB) (conjB b₂))
            = lpPerm (permConf (Monoid.Coprod.inr b₁ : Γ)) *
              (lpPerm (permConf (Monoid.Coprod.inr b₂ : Γ)) * lpLiftAt (splitAtB baseVB) (conjB b₁)) *
              lpLiftAt (splitAtB baseVB) (conjB b₂) := by group
          _ = lpPerm (permConf (Monoid.Coprod.inr b₁ : Γ)) *
              (lpLiftAt (splitAtB baseVB) (conjB b₁) * lpPerm (permConf (Monoid.Coprod.inr b₂ : Γ))) *
              lpLiftAt (splitAtB baseVB) (conjB b₂) := by
                rw [lpPerm_comm_lpLiftAt_of_fixB (hfixB b₂)]
          _ = (lpPerm (permConf (Monoid.Coprod.inr b₁ : Γ)) * lpLiftAt (splitAtB baseVB) (conjB b₁)) *
              (lpPerm (permConf (Monoid.Coprod.inr b₂ : Γ)) * lpLiftAt (splitAtB baseVB) (conjB b₂)) := by group }
  let π : Γ →* (H ≃ₗᵢ[ℝ] H) := Monoid.Coprod.lift tildeA tildeB
  let Ω : H := lp.single 2 (vac VA VB IA IB) (1 : ℝ)
  have hΩ_norm : ‖Ω‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  have hword_pure : ∀ w : List (A ⊕ B), IsReducedWord w →
      ∃ (SA : Finset VA) (SB : Finset VB) (xA : VA → HA) (xB : VB → HB),
        IsPureCoord eA eB (π (evalWord w) Ω) SA SB xA xB ∧
        (∏ u ∈ SA, ⟪xA u, ξA⟫_ℝ) * (∏ u ∈ SB, ⟪xB u, ξB⟫_ℝ) =
          prodCoeff (fun a => ⟪πA a ξA, ξA⟫_ℝ) (fun b => ⟪πB b ξB, ξB⟫_ℝ) w ∧
        (match w with
          | [] => SA = ∅ ∧ SB = ∅
          | .inl a :: _ =>
            (∀ u ∈ SA, ∃ t : List (A ⊕ B), IsReducedWord (.inl a :: t) ∧ u = QuotientGroup.mk (evalWord (.inl a :: t))) ∧
            (∀ u ∈ SB, ∃ t : List (A ⊕ B), IsReducedWord (.inl a :: t) ∧ u = QuotientGroup.mk (evalWord (.inl a :: t)))
          | .inr b :: _ =>
            (∀ u ∈ SA, ∃ t : List (A ⊕ B), IsReducedWord (.inr b :: t) ∧ u = QuotientGroup.mk (evalWord (.inr b :: t))) ∧
            (∀ u ∈ SB, ∃ t : List (A ⊕ B), IsReducedWord (.inr b :: t) ∧ u = QuotientGroup.mk (evalWord (.inr b :: t)))) := by
    intro w
    induction w with
    | nil =>
      intro _
      refine ⟨∅, ∅, fun _ => ξA, fun _ => ξB, ?_, by simp [prodCoeff], rfl, rfl⟩
      simpa [evalWord] using isPureCoord_vac eA eB ξA ξB
    | cons x rest ih =>
      intro hw
      obtain ⟨SA, SB, xA, xB, hpure, hprod, hinv⟩ := ih (isReduced_tail hw)
      cases x with
      | inl a =>
        have ha : a ≠ 1 := isReduced_head_inl hw
        have hv0_not : baseVA ∉ SA := by
          cases rest with
          | nil =>
            rw [hinv.1]; exact Finset.notMem_empty _
          | cons y rest' =>
            cases y with
            | inl _ => exact False.elim hw
            | inr b =>
              intro h1
              rcases hinv.1 baseVA h1 with ⟨t, hbt, heq⟩
              have hmem : evalWord (.inr b :: t) ∈ subA := by
                have hq : (QuotientGroup.mk (evalWord (.inr b :: t)) : VA) = QuotientGroup.mk 1 := heq.symm
                rw [QuotientGroup.eq, mul_one] at hq
                have hinv := subA.inv_mem hq
                rw [inv_inv] at hinv
                exact hinv
              exact evalWord_not_mem_range_inl hbt hmem
        have hstep1 := isPureCoord_lpLiftAtA heA_ξ hpure hv0_not (πA a)
        have hstep2 := isPureCoord_lpPerm hstep1 (Monoid.Coprod.inl a : Γ)
        have hπ_eq : π (evalWord (.inl a :: rest)) Ω =
            lpPerm (permConf (Monoid.Coprod.inl a : Γ))
              (lpLiftAt (splitAtA baseVA) ((eA.symm.trans (πA a)).trans eA) (π (evalWord rest) Ω)) := by
          change π (Monoid.Coprod.inl a * evalWord rest) Ω = _
          rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
          dsimp only [π]
          rw [Monoid.Coprod.lift_apply_inl]
          rfl
        rw [← hπ_eq] at hstep2
        refine ⟨(insert baseVA SA).image ((Monoid.Coprod.inl a : Γ) • ·),
          SB.image ((Monoid.Coprod.inl a : Γ) • ·),
          fun u => Function.update xA baseVA (πA a ξA) ((Monoid.Coprod.inl a : Γ)⁻¹ • u),
          fun u => xB ((Monoid.Coprod.inl a : Γ)⁻¹ • u),
          hstep2, ?_, ?_, ?_⟩
        · rw [Finset.prod_image (fun _ _ _ _ h => MulAction.injective _ h),
            Finset.prod_image (fun _ _ _ _ h => MulAction.injective _ h)]
          simp only [inv_smul_smul, Finset.prod_insert hv0_not, Function.update_self]
          have hSA_eq : (∏ u ∈ SA, ⟪Function.update xA baseVA (πA a ξA) u, ξA⟫_ℝ) =
              ∏ u ∈ SA, ⟪xA u, ξA⟫_ℝ :=
            Finset.prod_congr rfl fun u hu => by
              rw [Function.update_of_ne (fun h => hv0_not (by rwa [← h]))]
          rw [hSA_eq, prodCoeff, mul_assoc, hprod]
        · intro u hu
          rcases Finset.mem_image.1 hu with ⟨u', hu', rfl⟩
          rcases Finset.mem_insert.1 hu' with rfl | hu'SA
          · refine ⟨[], ha, ?_⟩
            rw [hfixA a]
            change baseVA = QuotientGroup.mk (Monoid.Coprod.inl a * 1)
            rw [mul_one]
            exact (hfixA a).symm
          · cases rest with
            | nil => rw [hinv.1] at hu'SA; exact False.elim (Finset.notMem_empty _ hu'SA)
            | cons y rest' =>
              cases y with
              | inl _ => exact False.elim hw
              | inr b =>
                rcases hinv.1 u' hu'SA with ⟨t, hbt, rfl⟩
                exact ⟨.inr b :: t, ⟨ha, hbt⟩, rfl⟩
        · intro u hu
          rcases Finset.mem_image.1 hu with ⟨u', hu'SB, rfl⟩
          cases rest with
          | nil => rw [hinv.2] at hu'SB; exact False.elim (Finset.notMem_empty _ hu'SB)
          | cons y rest' =>
            cases y with
            | inl _ => exact False.elim hw
            | inr b =>
              rcases hinv.2 u' hu'SB with ⟨t, hbt, rfl⟩
              exact ⟨.inr b :: t, ⟨ha, hbt⟩, rfl⟩
      | inr b =>
        have hb : b ≠ 1 := isReduced_head_inr hw
        have hv1_not : baseVB ∉ SB := by
          cases rest with
          | nil =>
            rw [hinv.2]; exact Finset.notMem_empty _
          | cons y rest' =>
            cases y with
            | inr _ => exact False.elim hw
            | inl a =>
              intro h1
              rcases hinv.2 baseVB h1 with ⟨t, hat, heq⟩
              have hmem : evalWord (.inl a :: t) ∈ subB := by
                have hq : (QuotientGroup.mk (evalWord (.inl a :: t)) : VB) = QuotientGroup.mk 1 := heq.symm
                rw [QuotientGroup.eq, mul_one] at hq
                have hinv := subB.inv_mem hq
                rw [inv_inv] at hinv
                exact hinv
              exact evalWord_not_mem_range_inr hat hmem
        have hstep1 := isPureCoord_lpLiftAtB heB_ξ hpure hv1_not (πB b)
        have hstep2 := isPureCoord_lpPerm hstep1 (Monoid.Coprod.inr b : Γ)
        have hπ_eq : π (evalWord (.inr b :: rest)) Ω =
            lpPerm (permConf (Monoid.Coprod.inr b : Γ))
              (lpLiftAt (splitAtB baseVB) ((eB.symm.trans (πB b)).trans eB) (π (evalWord rest) Ω)) := by
          change π (Monoid.Coprod.inr b * evalWord rest) Ω = _
          rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
          dsimp only [π]
          rw [Monoid.Coprod.lift_apply_inr]
          rfl
        rw [← hπ_eq] at hstep2
        refine ⟨SA.image ((Monoid.Coprod.inr b : Γ) • ·),
          (insert baseVB SB).image ((Monoid.Coprod.inr b : Γ) • ·),
          fun u => xA ((Monoid.Coprod.inr b : Γ)⁻¹ • u),
          fun u => Function.update xB baseVB (πB b ξB) ((Monoid.Coprod.inr b : Γ)⁻¹ • u),
          hstep2, ?_, ?_, ?_⟩
        · rw [Finset.prod_image (fun _ _ _ _ h => MulAction.injective _ h),
            Finset.prod_image (fun _ _ _ _ h => MulAction.injective _ h)]
          simp only [inv_smul_smul, Finset.prod_insert hv1_not, Function.update_self]
          have hSB_eq : (∏ u ∈ SB, ⟪Function.update xB baseVB (πB b ξB) u, ξB⟫_ℝ) =
              ∏ u ∈ SB, ⟪xB u, ξB⟫_ℝ :=
            Finset.prod_congr rfl fun u hu => by
              rw [Function.update_of_ne (fun h => hv1_not (by rwa [← h]))]
          rw [hSB_eq, prodCoeff]
          calc (∏ u ∈ SA, ⟪xA u, ξA⟫_ℝ) * (⟪πB b ξB, ξB⟫_ℝ * ∏ u ∈ SB, ⟪xB u, ξB⟫_ℝ)
              = ⟪πB b ξB, ξB⟫_ℝ * ((∏ u ∈ SA, ⟪xA u, ξA⟫_ℝ) * (∏ u ∈ SB, ⟪xB u, ξB⟫_ℝ)) := by ring
            _ = ⟪πB b ξB, ξB⟫_ℝ * prodCoeff (fun a => ⟪πA a ξA, ξA⟫_ℝ) (fun b => ⟪πB b ξB, ξB⟫_ℝ) rest := by rw [hprod]
        · intro u hu
          rcases Finset.mem_image.1 hu with ⟨u', hu'SA, rfl⟩
          cases rest with
          | nil => rw [hinv.1] at hu'SA; exact False.elim (Finset.notMem_empty _ hu'SA)
          | cons y rest' =>
            cases y with
            | inr _ => exact False.elim hw
            | inl a =>
              rcases hinv.1 u' hu'SA with ⟨t, hat, rfl⟩
              exact ⟨.inl a :: t, ⟨hb, hat⟩, rfl⟩
        · intro u hu
          rcases Finset.mem_image.1 hu with ⟨u', hu', rfl⟩
          rcases Finset.mem_insert.1 hu' with rfl | hu'SB
          · refine ⟨[], hb, ?_⟩
            rw [hfixB b]
            change baseVB = QuotientGroup.mk (Monoid.Coprod.inr b * 1)
            rw [mul_one]
            exact (hfixB b).symm
          · cases rest with
            | nil => rw [hinv.2] at hu'SB; exact False.elim (Finset.notMem_empty _ hu'SB)
            | cons y rest' =>
              cases y with
              | inr _ => exact False.elim hw
              | inl a =>
                rcases hinv.2 u' hu'SB with ⟨t, hat, rfl⟩
                exact ⟨.inl a :: t, ⟨hb, hat⟩, rfl⟩
  refine ⟨H, inferInstance, inferInstance, inferInstance, π, Ω, hΩ_norm, ?_⟩
  intro w hw
  obtain ⟨SA, SB, xA, xB, hpure, hprod, _⟩ := hword_pure w hw
  rw [lp.inner_single_right, Real.inner_apply, mul_one, hpure (vac VA VB IA IB)]
  have hcond : (∀ u : VA, u ∉ SA → (vac VA VB IA IB).fA u = none) ∧
      (∀ u : VB, u ∉ SB → (vac VA VB IA IB).fB u = none) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [if_pos hcond]
  have hA : (∏ u ∈ SA, eA (xA u) none) = ∏ u ∈ SA, ⟪xA u, ξA⟫_ℝ :=
    Finset.prod_congr rfl fun u _ => heA_none (xA u)
  have hB : (∏ u ∈ SB, eB (xB u) none) = ∏ u ∈ SB, ⟪xB u, ξB⟫_ℝ :=
    Finset.prod_congr rfl fun u _ => heB_none (xB u)
  change (∏ u ∈ SA, eA (xA u) none) * (∏ u ∈ SB, eB (xB u) none) = _
  rw [hA, hB, hprod]

end FreeProductRep

/-! ### Section 5: Haagerup sequence via `L²`-direct sum with the left regular representation -/

section HaagerupSequence

private noncomputable def prodIsometryEquiv {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] E) (V : F ≃ₗᵢ[ℝ] F) :
    WithLp 2 (E × F) ≃ₗᵢ[ℝ] WithLp 2 (E × F) where
  toFun x := WithLp.toLp 2 (U (WithLp.ofLp x).1, V (WithLp.ofLp x).2)
  invFun x := WithLp.toLp 2 (U.symm (WithLp.ofLp x).1, V.symm (WithLp.ofLp x).2)
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp
  map_add' x y := by apply WithLp.ofLp_injective 2; ext <;> simp
  map_smul' c x := by apply WithLp.ofLp_injective 2; ext <;> simp
  norm_map' x := by
    have hsq : ‖WithLp.toLp 2 (U (WithLp.ofLp x).1, V (WithLp.ofLp x).2)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      simp [U.inner_map_map, V.inner_map_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_perturbed_rep {G H : Type} [Group G] [DecidableEq G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (π : G →* (H ≃ₗᵢ[ℝ] H)) (ξ : H) (hξ : ‖ξ‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (H' : Type) (_ : NormedAddCommGroup H') (_ : InnerProductSpace ℝ H') (_ : CompleteSpace H')
      (π' : G →* (H' ≃ₗᵢ[ℝ] H')) (ξ' : H'),
      ‖ξ'‖ = 1 ∧
      ∀ g : G, @inner ℝ H' _ (π' g ξ') ξ' =
        (1 - ε) * @inner ℝ H _ (π g ξ) ξ + (if g = 1 then ε else 0) := by
  classical
  let H' := WithLp 2 (H × L2 G)
  let reg : G →* (L2 G ≃ₗᵢ[ℝ] L2 G) :=
    { toFun := fun g => lpPerm (Equiv.mulLeft g)
      map_one' := by
        have h1 : Equiv.mulLeft (1 : G) = 1 := by ext x; simp
        rw [h1, lpPerm_one]
      map_mul' := fun g₁ g₂ => by
        have hm : Equiv.mulLeft (g₁ * g₂) = Equiv.mulLeft g₁ * Equiv.mulLeft g₂ := by
          ext x; simp [mul_assoc]
        rw [hm, lpPerm_mul] }
  let π' : G →* (H' ≃ₗᵢ[ℝ] H') :=
    { toFun := fun g => prodIsometryEquiv (π g) (reg g)
      map_one' := by
        ext x
        apply WithLp.ofLp_injective 2
        ext <;> simp [prodIsometryEquiv]
      map_mul' := fun g₁ g₂ => by
        ext x
        apply WithLp.ofLp_injective 2
        ext <;> simp [prodIsometryEquiv] }
  let δ1 : L2 G := lp.single 2 (1 : G) (1 : ℝ)
  let ξ' : H' := WithLp.toLp 2 (Real.sqrt (1 - ε) • ξ, Real.sqrt ε • δ1)
  have hδ1_norm : ‖δ1‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    norm_num
  have hinner : ∀ g : G, ⟪π' g ξ', ξ'⟫_ℝ =
      (1 - ε) * ⟪π g ξ, ξ⟫_ℝ + (if g = 1 then ε else 0) := by
    intro g
    rw [WithLp.prod_inner_apply]
    change ⟪π g (Real.sqrt (1 - ε) • ξ), Real.sqrt (1 - ε) • ξ⟫_ℝ +
      ⟪reg g (Real.sqrt ε • δ1), Real.sqrt ε • δ1⟫_ℝ = _
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    have h1 : Real.sqrt (1 - ε) * (Real.sqrt (1 - ε) * ⟪π g ξ, ξ⟫_ℝ) =
        (1 - ε) * ⟪π g ξ, ξ⟫_ℝ := by
      rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]
    have hreg : ⟪reg g δ1, δ1⟫_ℝ = if g = 1 then 1 else 0 := by
      rw [lp.inner_single_right, Real.inner_apply, mul_one]
      change lpPerm (Equiv.mulLeft g) δ1 1 = _
      rw [lpPerm_apply]
      change lp.single (E := fun _ : G => ℝ) 2 (1 : G) (1 : ℝ) (g⁻¹ * 1) = _
      rw [mul_one, lp.coeFn_single]
      by_cases hg : g = 1
      · subst hg; simp
      · have hinv : g⁻¹ ≠ (1 : G) := fun h => hg (inv_eq_one.1 h)
        simp [hg, Pi.single_eq_of_ne hinv]
    have h2 : Real.sqrt ε * (Real.sqrt ε * ⟪reg g δ1, δ1⟫_ℝ) = if g = 1 then ε else 0 := by
      rw [← mul_assoc, Real.mul_self_sqrt hε0.le, hreg]
      split_ifs <;> ring
    rw [h1, h2]
  refine ⟨H', inferInstance, inferInstance, inferInstance, π', ξ', ?_, hinner⟩
  have hsq : ‖ξ'‖ ^ 2 = 1 := by
    have h0 := hinner 1
    rw [map_one, map_one, if_pos rfl] at h0
    change ⟪ξ', ξ'⟫_ℝ = (1 - ε) * ⟪ξ, ξ⟫_ℝ + ε at h0
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one] at h0
    linarith
  have h1 : ‖ξ'‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [one_pow]; exact hsq
  exact (sq_eq_sq₀ (norm_nonneg ξ') zero_le_one).mp h1

private lemma finite_words_bounded_len {α : Type} {S : Set α} (hS : S.Finite) :
    ∀ L : ℕ, { w : List α | w.length < L ∧ ∀ x ∈ w, x ∈ S }.Finite := by
  intro L
  induction L with
  | zero =>
    have hempty : { w : List α | w.length < 0 ∧ ∀ x ∈ w, x ∈ S } = ∅ := by
      ext w; simp
    rw [hempty]
    exact Set.finite_empty
  | succ L ih =>
    have hsub : { w : List α | w.length < L + 1 ∧ ∀ x ∈ w, x ∈ S } ⊆
        insert ([] : List α)
          ((fun p : α × List α => p.1 :: p.2) '' (S ×ˢ { w : List α | w.length < L ∧ ∀ x ∈ w, x ∈ S })) := by
      intro w hw
      cases w with
      | nil => exact Set.mem_insert [] _
      | cons a rest =>
        refine Set.mem_insert_of_mem _ ⟨(a, rest), ⟨?_, ?_, ?_⟩, rfl⟩
        · exact hw.2 a (List.mem_cons_self)
        · exact Nat.lt_of_succ_lt_succ hw.1
        · exact fun x hx => hw.2 x (List.mem_cons_of_mem a hx)
    exact ((hS.prod ih).image _).insert [] |>.subset hsub

private lemma abs_prodCoeff_le {A B : Type} [Group A] [Group B]
    {φA : A → ℝ} {φB : B → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hA : ∀ a : A, a ≠ 1 → |φA a| ≤ r) (hB : ∀ b : B, b ≠ 1 → |φB b| ≤ r) :
    ∀ w : List (A ⊕ B), IsReducedWord w → |prodCoeff φA φB w| ≤ r ^ w.length := by
  intro w
  induction w with
  | nil => intro _; simp [prodCoeff]
  | cons x rest ih =>
    intro hw
    have ih' := ih (isReduced_tail hw)
    cases x with
    | inl a =>
      rw [prodCoeff, abs_mul, List.length_cons, pow_succ']
      exact mul_le_mul (hA a (isReduced_head_inl hw)) ih' (abs_nonneg _) hr0
    | inr b =>
      rw [prodCoeff, abs_mul, List.length_cons, pow_succ']
      exact mul_le_mul (hB b (isReduced_head_inr hw)) ih' (abs_nonneg _) hr0

private lemma prodCoeff_eq_zero_of_not_mem_support {A B : Type}
    {φA : A → ℝ} {φB : B → ℝ} {w : List (A ⊕ B)}
    (h : ∃ x ∈ w, match x with | .inl a => φA a = 0 | .inr b => φB b = 0) :
    prodCoeff φA φB w = 0 := by
  induction w with
  | nil =>
    rcases h with ⟨x, hx, _⟩
    cases hx
  | cons y rest ih =>
    rcases h with ⟨x, hx, hx0⟩
    rcases List.mem_cons.1 hx with rfl | hxrest
    · cases x with
      | inl a => simp [prodCoeff, hx0]
      | inr b => simp [prodCoeff, hx0]
    · cases y with
      | inl a => simp [prodCoeff, ih ⟨x, hxrest, hx0⟩]
      | inr b => simp [prodCoeff, ih ⟨x, hxrest, hx0⟩]

private theorem part2_haagerup_sequence
    (A B : Type) [Group A] [Group B]
    (HA : ℕ → Type) [∀ n, NormedAddCommGroup (HA n)] [∀ n, InnerProductSpace ℝ (HA n)]
    [∀ n, CompleteSpace (HA n)]
    (HB : ℕ → Type) [∀ n, NormedAddCommGroup (HB n)] [∀ n, InnerProductSpace ℝ (HB n)]
    [∀ n, CompleteSpace (HB n)]
    (πA : ∀ n, A →* (HA n ≃ₗᵢ[ℝ] HA n)) (ξA : ∀ n, HA n) (hξA : ∀ n, ‖ξA n‖ = 1)
    (πB : ∀ n, B →* (HB n ≃ₗᵢ[ℝ] HB n)) (ξB : ∀ n, HB n) (hξB : ∀ n, ‖ξB n‖ = 1)
    (hsuppA : ∀ n, (Function.support fun a : A => @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n)).Finite)
    (hsuppB : ∀ n, (Function.support fun b : B => @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n)).Finite)
    (htendA : ∀ a : A, Filter.Tendsto (fun n => @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n))
      Filter.atTop (nhds 1))
    (htendB : ∀ b : B, Filter.Tendsto (fun n => @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n))
      Filter.atTop (nhds 1)) :
    ∃ (H : ℕ → Type) (_ : ∀ n, NormedAddCommGroup (H n))
      (_ : ∀ n, InnerProductSpace ℝ (H n)) (_ : ∀ n, CompleteSpace (H n))
      (π : ∀ n, Monoid.Coprod A B →* (H n ≃ₗᵢ[ℝ] H n)) (Ω : ∀ n, H n),
      (∀ n, ‖Ω n‖ = 1) ∧
      (∀ n, Filter.Tendsto (fun g : Monoid.Coprod A B =>
        @inner ℝ (H n) _ (π n g (Ω n)) (Ω n)) Filter.cofinite (nhds 0)) ∧
      (∀ g : Monoid.Coprod A B, Filter.Tendsto (fun n =>
        @inner ℝ (H n) _ (π n g (Ω n)) (Ω n)) Filter.atTop (nhds 1)) := by
  classical
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_lt1 : ∀ n, ε n < 1 := fun n => by
    dsimp [ε]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hstep : ∀ n : ℕ,
      ∃ (Hn : Type) (_ : NormedAddCommGroup Hn) (_ : InnerProductSpace ℝ Hn) (_ : CompleteSpace Hn)
        (πn : Monoid.Coprod A B →* (Hn ≃ₗᵢ[ℝ] Hn)) (Ωn : Hn),
        ‖Ωn‖ = 1 ∧
        ∀ w : List (A ⊕ B), IsReducedWord w →
          @inner ℝ Hn _ (πn (evalWord w) Ωn) Ωn =
            prodCoeff
              (fun a => (1 - ε n) * @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n) + (if a = 1 then ε n else 0))
              (fun b => (1 - ε n) * @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n) + (if b = 1 then ε n else 0)) w := by
    intro n
    obtain ⟨HA', hNA', hIA', hCA', πA', ξA', hξA', hφA'⟩ :=
      exists_perturbed_rep (πA n) (ξA n) (hξA n) (hε_pos n) (hε_lt1 n)
    obtain ⟨HB', hNB', hIB', hCB', πB', ξB', hξB', hφB'⟩ :=
      exists_perturbed_rep (πB n) (ξB n) (hξB n) (hε_pos n) (hε_lt1 n)
    obtain ⟨Hn, hN, hI, hC, πn, Ωn, hΩn, hprod⟩ :=
      part1_free_product_rep A B HA' HB' πA' ξA' hξA' πB' ξB' hξB'
    refine ⟨Hn, hN, hI, hC, πn, Ωn, hΩn, fun w hw => ?_⟩
    rw [hprod w hw]
    have hfnA : (fun a => @inner ℝ HA' _ (πA' a ξA') ξA') =
        fun a => (1 - ε n) * @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n) + (if a = 1 then ε n else 0) :=
      funext hφA'
    have hfnB : (fun b => @inner ℝ HB' _ (πB' b ξB') ξB') =
        fun b => (1 - ε n) * @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n) + (if b = 1 then ε n else 0) :=
      funext hφB'
    rw [hfnA, hfnB]
  choose H hN hI hC π Ω hΩ hprod using hstep
  refine ⟨H, hN, hI, hC, π, Ω, hΩ, ?_, ?_⟩
  · intro n
    rw [Metric.tendsto_nhds]
    intro δ hδ
    rw [Filter.eventually_cofinite]
    set r : ℝ := 1 - ε n
    have hr0 : 0 ≤ r := by dsimp [r]; linarith [hε_lt1 n]
    have hr1 : r < 1 := by dsimp [r]; linarith [hε_pos n]
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hδ hr1
    let φA' : A → ℝ := fun a => r * @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n) + (if a = 1 then ε n else 0)
    let φB' : B → ℝ := fun b => r * @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n) + (if b = 1 then ε n else 0)
    have hφA'_le : ∀ a : A, a ≠ 1 → |φA' a| ≤ r := by
      intro a ha
      dsimp [φA']
      rw [if_neg ha, add_zero, abs_mul, abs_of_nonneg hr0]
      have hcs : |@inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n)| ≤ 1 := by
        calc |@inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n)|
            ≤ ‖πA n a (ξA n)‖ * ‖ξA n‖ := abs_real_inner_le_norm _ _
          _ = ‖ξA n‖ * ‖ξA n‖ := by rw [(πA n a).norm_map]
          _ = 1 := by rw [hξA n, mul_one]
      nlinarith
    have hφB'_le : ∀ b : B, b ≠ 1 → |φB' b| ≤ r := by
      intro b hb
      dsimp [φB']
      rw [if_neg hb, add_zero, abs_mul, abs_of_nonneg hr0]
      have hcs : |@inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n)| ≤ 1 := by
        calc |@inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n)|
            ≤ ‖πB n b (ξB n)‖ * ‖ξB n‖ := abs_real_inner_le_norm _ _
          _ = ‖ξB n‖ * ‖ξB n‖ := by rw [(πB n b).norm_map]
          _ = 1 := by rw [hξB n, mul_one]
      nlinarith
    let S : Set (A ⊕ B) :=
      (Sum.inl '' (Function.support fun a : A => @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n))) ∪
      (Sum.inr '' (Function.support fun b : B => @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n)))
    have hS : S.Finite := ((hsuppA n).image Sum.inl).union ((hsuppB n).image Sum.inr)
    have hW_fin : { w : List (A ⊕ B) | w.length < L ∧ ∀ x ∈ w, x ∈ S }.Finite :=
      finite_words_bounded_len hS L
    refine (hW_fin.image evalWord).subset fun g hg => ?_
    simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero, not_lt] at hg
    obtain ⟨w, hw, rfl⟩ := exists_reducedWord g
    refine ⟨w, ⟨?_, ?_⟩, rfl⟩
    · by_contra hge
      push_neg at hge
      have hle1 : |@inner ℝ (H n) _ (π n (evalWord w) (Ω n)) (Ω n)| ≤ r ^ w.length := by
        rw [hprod n w hw]
        exact abs_prodCoeff_le hr0 hφA'_le hφB'_le w hw
      have hle2 : r ^ w.length ≤ r ^ L := pow_le_pow_of_le_one hr0 hr1.le hge
      linarith
    · intro x hx
      by_contra hxS
      have hzero : @inner ℝ (H n) _ (π n (evalWord w) (Ω n)) (Ω n) = 0 := by
        rw [hprod n w hw]
        change prodCoeff φA' φB' w = 0
        rcases x with a | b
        · have hmem : a ∉ Function.support (fun a : A => @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n)) :=
            fun h => hxS (Or.inl ⟨a, h, rfl⟩)
          have h0 : @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n) = 0 := Function.notMem_support.1 hmem
          have ha1 : a ≠ 1 := by
            intro h1
            subst h1
            have h11 : @inner ℝ (HA n) _ (πA n 1 (ξA n)) (ξA n) = 1 := by
              rw [map_one]
              change @inner ℝ (HA n) _ (ξA n) (ξA n) = 1
              rw [real_inner_self_eq_norm_sq, hξA n, one_pow]
            linarith
          exact prodCoeff_eq_zero_of_not_mem_support ⟨.inl a, hx, by simp [φA', h0, ha1]⟩
        · have hmem : b ∉ Function.support (fun b : B => @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n)) :=
            fun h => hxS (Or.inr ⟨b, h, rfl⟩)
          have h0 : @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n) = 0 := Function.notMem_support.1 hmem
          have hb1 : b ≠ 1 := by
            intro h1
            subst h1
            have h11 : @inner ℝ (HB n) _ (πB n 1 (ξB n)) (ξB n) = 1 := by
              rw [map_one]
              change @inner ℝ (HB n) _ (ξB n) (ξB n) = 1
              rw [real_inner_self_eq_norm_sq, hξB n, one_pow]
            linarith
          exact prodCoeff_eq_zero_of_not_mem_support ⟨.inr b, hx, by simp [φB', h0, hb1]⟩
      rw [hzero, abs_zero] at hg
      linarith
  · intro g
    obtain ⟨w, hw, rfl⟩ := exists_reducedWord g
    have hε_tend : Filter.Tendsto ε Filter.atTop (nhds 0) := by
      have hadd : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [ε, Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hadd
    have hφA'_tend : ∀ a : A, Filter.Tendsto
        (fun n => (1 - ε n) * @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n) + (if a = 1 then ε n else 0))
        Filter.atTop (nhds 1) := by
      intro a
      have h1 : Filter.Tendsto (fun n => 1 - ε n) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hε_tend
      have h2 : Filter.Tendsto (fun n => if a = 1 then ε n else 0) Filter.atTop (nhds 0) := by
        by_cases ha : a = 1
        · simpa [ha] using hε_tend
        · simpa [ha] using (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using (h1.mul (htendA a)).add h2
    have hφB'_tend : ∀ b : B, Filter.Tendsto
        (fun n => (1 - ε n) * @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n) + (if b = 1 then ε n else 0))
        Filter.atTop (nhds 1) := by
      intro b
      have h1 : Filter.Tendsto (fun n => 1 - ε n) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hε_tend
      have h2 : Filter.Tendsto (fun n => if b = 1 then ε n else 0) Filter.atTop (nhds 0) := by
        by_cases hb : b = 1
        · simpa [hb] using hε_tend
        · simpa [hb] using (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using (h1.mul (htendB b)).add h2
    have hprod_tend : ∀ u : List (A ⊕ B), Filter.Tendsto
        (fun n => prodCoeff
          (fun a => (1 - ε n) * @inner ℝ (HA n) _ (πA n a (ξA n)) (ξA n) + (if a = 1 then ε n else 0))
          (fun b => (1 - ε n) * @inner ℝ (HB n) _ (πB n b (ξB n)) (ξB n) + (if b = 1 then ε n else 0)) u)
        Filter.atTop (nhds 1) := by
      intro u
      induction u with
      | nil => simpa [prodCoeff] using tendsto_const_nhds
      | cons x rest ih =>
        cases x with
        | inl a => simpa [prodCoeff] using (hφA'_tend a).mul ih
        | inr b => simpa [prodCoeff] using (hφB'_tend b).mul ih
    refine (hprod_tend w).congr fun n => (hprod n w hw).symm

end HaagerupSequence

end OMA.P_mo_459660

theorem OMA.solution : type_of% @OMA.S_mo_459660.main :=
  ⟨OMA.P_mo_459660.part1_free_product_rep, OMA.P_mo_459660.part2_haagerup_sequence⟩

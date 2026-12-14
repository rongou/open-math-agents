import OMAStatements.S_mo_136770
import Mathlib

/-!
# Proof of MO 136770: Every continuous circle action on `M_n(ℂ)` is inner

This file proves `OMA.S_mo_136770.main`: for every `n : ℕ` and every continuous group
homomorphism `α : Circle →* (Matrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ)`,
there exists a continuous group homomorphism `u : Circle →* Matrix.unitaryGroup (Fin n) ℂ`
such that `α ζ A = u ζ * A * star (u ζ)` for all `ζ : Circle` and `A : Matrix (Fin n) (Fin n) ℂ`.

## Attribution and Proof Outline

Posed on MathOverflow 136770 and formalized in upstream `statements/mo-136770.lean` (`@futurum-dev`).
We give a self-contained elementary proof avoiding Lie theory and cohomology:
1. Define the entrywise Fourier projections `P k A` on `AddCircle (1 : ℝ)` via `fourierCoeff`.
   Haar translation invariance yields `α ζ (P k A) = (ζ : ℂ) ^ k • P k A`, and orthogonality
   of Fourier characters shows `P k (P m A) = if k = m then P m A else 0`.
2. Nonzero spectral components `P k (B k)` are `ℂ`-linearly independent in finite-dimensional
   `M_n(ℂ)`, so `S = {k : ℤ | ∃ A, P k A ≠ 0}` is finite. Hence every entry's Fourier
   coefficients have finite support (so are summable), and `has_pointwise_sum_fourier_series_of_summable`
   yields `α (toCircle t) A = ∑ k ∈ Sfin, fourier k t • P k A` and `A = ∑ k ∈ Sfin, P k A`.
3. The finite-sum generator `D A = ∑ k ∈ Sfin, (k : ℂ) • P k A` is a `ℂ`-linear `*`-derivation:
   `D (A * B) = D A * B + A * D B` and `D (star A) = - star (D A)`.
4. For `n > 0`, the explicit matrix `H = ∑ j, D (E j 0) * E 0 j` satisfies `H * A - A * H = D A`,
   and its Hermitian part `K = (2 : ℂ)⁻¹ • (H + star H)` is Hermitian with `K * A - A * K = D A`.
5. By the spectral theorem `K.IsHermitian.spectral_theorem`, `K = U * diag(λ) * U*`. Testing `D`
   on the rank-one basis `M_{r s} = U * E r s * U*` shows `λ r - λ s ∈ ℤ` for all `r, s`.
   Setting `μ r ∈ ℤ` with `μ r = λ r - λ 0` and `u ζ = U * diag(ζ ^ μ r) * U*` gives a
   continuous unitary homomorphism implementing `α`.
-/

namespace OMA.P_mo_136770

open Matrix MeasureTheory AddCircle
open scoped BigOperators Topology

private local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-! ### Section 1: Standard matrix units -/

private def E {n : ℕ} (a b : Fin n) : Mat n := Matrix.single a b 1

private lemma E_apply {n : ℕ} (a b i j : Fin n) :
    E a b i j = if a = i ∧ b = j then 1 else 0 := by
  simp [E, Matrix.single_apply]

private lemma E_mul_E {n : ℕ} (a b c d : Fin n) :
    E a b * E c d = if b = c then E a d else 0 := by
  ext i j
  simp only [Matrix.mul_apply, E_apply]
  split_ifs with hbc
  · subst hbc
    rw [Finset.sum_eq_single b]
    · by_cases hai : a = i <;> by_cases hdj : d = j <;> simp [E_apply, hai, hdj]
    · intro k _ hkb
      have hne : ¬ (b = k) := Ne.symm hkb
      simp [hne]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · simp only [Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkb : b = k
    · subst hkb; simp [Ne.symm hbc]
    · simp [hkb]

private lemma diag_mul_E {n : ℕ} (d : Fin n → ℂ) (r s : Fin n) :
    Matrix.diagonal d * E r s = d r • E r s := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, E_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · by_cases hri : r = i <;> by_cases hsj : s = j
    · subst hri; subst hsj; simp
    · simp [hri, hsj]
    · simp [hri, hsj]
    · simp [hri, hsj]
  · intro k _ hki
    simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma E_mul_diag {n : ℕ} (d : Fin n → ℂ) (r s : Fin n) :
    E r s * Matrix.diagonal d = d s • E r s := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, E_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · by_cases hri : r = i <;> by_cases hsj : s = j
    · subst hri; subst hsj; simp
    · simp [hri, hsj]
    · simp [hri, hsj]
    · simp [hri, hsj]
  · intro k _ hkj
    simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sum_E_diag {n : ℕ} : ∑ j : Fin n, E j j = (1 : Mat n) := by
  ext i j
  simp only [Matrix.sum_apply, E_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij]
  · intro k _ hki
    simp [hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma matrix_eq_sum_E {n : ℕ} (A : Mat n) :
    A = ∑ a : Fin n, ∑ b : Fin n, A a b • E a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, E_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    apply Finset.sum_eq_zero
    intro b _
    simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### Section 2: Entrywise Fourier projections on `AddCircle (1 : ℝ)` -/

section FourierProj

variable {n : ℕ}
variable (α : Circle →* (Mat n ≃⋆ₐ[ℂ] Mat n))
variable (hcont : ∀ A : Mat n, Continuous fun ζ : Circle => α ζ A)

private noncomputable def entryMap (A : Mat n) (i j : Fin n) : C(AddCircle (1 : ℝ), ℂ) where
  toFun t := α (AddCircle.toCircle t) A i j
  continuous_toFun :=
    (continuous_apply j).comp ((continuous_apply i).comp ((hcont A).comp AddCircle.continuous_toCircle))

private noncomputable def P (k : ℤ) (A : Mat n) : Mat n :=
  Matrix.of fun i j => fourierCoeff (T := (1 : ℝ)) (entryMap α hcont A i j) k

private lemma integrable_fourier_mul_entry (k : ℤ) (A : Mat n) (i j : Fin n) :
    Integrable (fun t : AddCircle (1 : ℝ) => fourier (-k) t • entryMap α hcont A i j t)
      (haarAddCircle (T := (1 : ℝ))) :=
  ((fourier (-k)).continuous.smul (entryMap α hcont A i j).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma P_zero (k : ℤ) : P α hcont k 0 = 0 := by
  ext i j
  simp [P, fourierCoeff, entryMap]

private lemma P_add (k : ℤ) (A B : Mat n) :
    P α hcont k (A + B) = P α hcont k A + P α hcont k B := by
  ext i j
  simp only [P, Matrix.of_apply, Matrix.add_apply, fourierCoeff, entryMap, ContinuousMap.coe_mk,
    map_add, smul_add]
  exact integral_add (integrable_fourier_mul_entry α hcont k A i j)
    (integrable_fourier_mul_entry α hcont k B i j)

private lemma P_smul (k : ℤ) (c : ℂ) (A : Mat n) :
    P α hcont k (c • A) = c • P α hcont k A := by
  ext i j
  simp only [P, Matrix.of_apply, Matrix.smul_apply, fourierCoeff, entryMap, ContinuousMap.coe_mk,
    map_smul]
  have hfn : (fun t : AddCircle (1 : ℝ) => fourier (-k) t • c • α (toCircle t) A i j) =
      fun t => c • (fourier (-k) t • α (toCircle t) A i j) := by
    ext t; simp only [smul_eq_mul]; ring
  rw [hfn, integral_smul]

private lemma P_finset_sum {ι : Type*} (k : ℤ) (s : Finset ι) (f : ι → Mat n) :
    P α hcont k (∑ x ∈ s, f x) = ∑ x ∈ s, P α hcont k (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, P_add, ih, Finset.sum_insert ha]

private lemma fourier_eq_toCircle_zpow (k : ℤ) (t : AddCircle (1 : ℝ)) :
    fourier (T := (1 : ℝ)) k t = ((AddCircle.toCircle t : Circle) : ℂ) ^ k := by
  rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]

private lemma alpha_P (k : ℤ) (ζ : Circle) (A : Mat n) :
    α ζ (P α hcont k A) = ((ζ : ℂ) ^ k) • P α hcont k A := by
  obtain ⟨s, hs⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective ζ
  have hζ : AddCircle.toCircle s = ζ := by
    rwa [AddCircle.homeomorphCircle_apply] at hs
  ext i j
  have hexp : ∀ X : Mat n,
      (α ζ X) i j = ∑ a : Fin n, ∑ b : Fin n, X a b * (α ζ (E a b)) i j := by
    intro X
    conv_lhs => rw [matrix_eq_sum_E X]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hexp (P α hcont k A)]
  have hpull :
      ∑ a : Fin n, ∑ b : Fin n, (P α hcont k A a b) * (α ζ (E a b)) i j =
      ∫ t : AddCircle (1 : ℝ),
        fourier (-k) t • (α (ζ * AddCircle.toCircle t) A i j) ∂haarAddCircle := by
    let g : Fin n → Fin n → AddCircle (1 : ℝ) → ℂ := fun a b t =>
      (α ζ (E a b) i j) * (fourier (-k) t • entryMap α hcont A a b t)
    have hg_int : ∀ a b : Fin n, Integrable (g a b) (haarAddCircle (T := (1 : ℝ))) := fun a b =>
      (integrable_fourier_mul_entry α hcont k A a b).const_mul (α ζ (E a b) i j)
    have hinner : ∀ a b : Fin n,
        (P α hcont k A a b) * (α ζ (E a b)) i j =
        ∫ t : AddCircle (1 : ℝ), g a b t ∂haarAddCircle := by
      intro a b
      simp only [g]
      rw [integral_const_mul, mul_comm]
      rfl
    simp_rw [hinner]
    have hsum_b : ∀ a : Fin n,
        ∑ b : Fin n, ∫ t : AddCircle (1 : ℝ), g a b t ∂haarAddCircle =
        ∫ t : AddCircle (1 : ℝ), ∑ b : Fin n, g a b t ∂haarAddCircle := fun a =>
      (integral_finsetSum Finset.univ fun b _ => hg_int a b).symm
    simp_rw [hsum_b]
    have hint_a : ∀ a ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun t : AddCircle (1 : ℝ) => ∑ b : Fin n, g a b t)
          (haarAddCircle (T := (1 : ℝ))) := fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hg_int a b
    rw [← integral_finsetSum Finset.univ hint_a]
    congr 1; ext t
    have hcomb := hexp (α (AddCircle.toCircle t) A)
    have hmul : α ζ (α (AddCircle.toCircle t) A) = α (ζ * AddCircle.toCircle t) A := by
      rw [map_mul]; rfl
    rw [hmul] at hcomb
    rw [hcomb, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    simp only [g, entryMap, ContinuousMap.coe_mk, smul_eq_mul]
    ring
  rw [hpull]
  have hshift :
      ∫ t : AddCircle (1 : ℝ),
        fourier (-k) t • (α (ζ * AddCircle.toCircle t) A i j) ∂haarAddCircle =
      ∫ t : AddCircle (1 : ℝ),
        fourier (-k) (-s + (s + t)) • (α (AddCircle.toCircle (s + t)) A i j) ∂haarAddCircle := by
    congr 1; ext t
    rw [neg_add_cancel_left, AddCircle.toCircle_add, hζ]
  rw [hshift]
  have htrans := integral_add_left_eq_self
    (μ := haarAddCircle (T := (1 : ℝ)))
    (fun u : AddCircle (1 : ℝ) => fourier (-k) (-s + u) • (α (AddCircle.toCircle u) A i j)) s
  rw [htrans]
  have hfac : ∀ u : AddCircle (1 : ℝ),
      fourier (-k) (-s + u) • (α (AddCircle.toCircle u) A i j) =
      ((ζ : ℂ) ^ k) • (fourier (-k) u • entryMap α hcont A i j u) := by
    intro u
    have hsplit : fourier (T := (1 : ℝ)) (-k) (-s + u) =
        ((ζ : ℂ) ^ k) * fourier (T := (1 : ℝ)) (-k) u := by
      rw [fourier_eq_toCircle_zpow, fourier_eq_toCircle_zpow, AddCircle.toCircle_add,
        AddCircle.toCircle_neg, hζ, Circle.coe_mul, Circle.coe_inv, mul_zpow, _root_.inv_zpow,
        _root_.zpow_neg]
      simp [inv_inv]
    simp only [hsplit, entryMap, ContinuousMap.coe_mk, smul_eq_mul, mul_assoc]
  simp_rw [hfac]
  rw [integral_smul]
  rfl

private lemma P_of_eig {m : ℤ} {X : Mat n}
    (hX : ∀ ζ : Circle, α ζ X = ((ζ : ℂ) ^ m) • X) (k : ℤ) :
    P α hcont k X = if k = m then X else 0 := by
  ext i j
  simp only [P, Matrix.of_apply, fourierCoeff, entryMap, ContinuousMap.coe_mk]
  have hfn : ∀ t : AddCircle (1 : ℝ),
      fourier (-k) t • α (toCircle t) X i j =
      (X i j) • (fourier (-k) t • fourier (T := (1 : ℝ)) m t) := by
    intro t
    rw [hX (toCircle t), Matrix.smul_apply, ← fourier_eq_toCircle_zpow]
    simp [smul_eq_mul]; ring
  simp_rw [hfn]
  rw [integral_smul]
  have hfc : ∫ t : AddCircle (1 : ℝ), fourier (-k) t • fourier (T := (1 : ℝ)) m t ∂haarAddCircle =
      fourierCoeff (T := (1 : ℝ)) (fourier m) k := rfl
  rw [hfc, fourierCoeff_fourier]
  by_cases hkm : k = m
  · subst hkm; simp
  · simp [hkm]

private lemma P_P (k m : ℤ) (A : Mat n) :
    P α hcont k (P α hcont m A) = if k = m then P α hcont m A else 0 :=
  P_of_eig α hcont (fun ζ => alpha_P α hcont m ζ A) k

private def specSet : Set ℤ :=
  {k : ℤ | ∃ A : Mat n, P α hcont k A ≠ 0}

private lemma specSet_finite : (specSet α hcont).Finite := by
  classical
  let v : specSet α hcont → Mat n := fun k => P α hcont k.1 (Classical.choose k.2)
  have hv_ne : ∀ k : specSet α hcont, v k ≠ 0 := fun k => Classical.choose_spec k.2
  have hli : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g hsum m hm
    have hpm := congrArg (P α hcont m.1) hsum
    rw [P_zero, P_finset_sum] at hpm
    have hterm : ∀ k ∈ s, P α hcont m.1 (g k • v k) = if k = m then g m • v m else 0 := by
      intro k _
      rw [P_smul, P_P]
      by_cases hkm : k = m
      · subst hkm; simp [v]
      · have hne : m.1 ≠ k.1 := fun h => hkm (Subtype.ext h.symm)
        simp [hkm, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s m, if_pos hm] at hpm
    exact (smul_eq_zero.mp hpm).resolve_right (hv_ne m)
  have : Finite (specSet α hcont) := hli.finite
  exact Set.toFinite (specSet α hcont)

private noncomputable def specFinset : Finset ℤ :=
  (specSet_finite α hcont).toFinset

private lemma P_eq_zero_of_not_mem {k : ℤ} (hk : k ∉ specFinset α hcont) (A : Mat n) :
    P α hcont k A = 0 := by
  by_contra hne
  exact hk ((specSet_finite α hcont).mem_toFinset.mpr ⟨A, hne⟩)

private lemma alpha_eq_sum_P (ζ : Circle) (A : Mat n) :
    α ζ A = ∑ k ∈ specFinset α hcont, ((ζ : ℂ) ^ k) • P α hcont k A := by
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective ζ
  have hζ : AddCircle.toCircle t = ζ := by
    rwa [AddCircle.homeomorphCircle_apply] at ht
  ext i j
  let f := entryMap α hcont A i j
  have hzero : ∀ k : ℤ, k ∉ specFinset α hcont → fourierCoeff f k = 0 := by
    intro k hk
    have hP0 := P_eq_zero_of_not_mem α hcont hk A
    exact congrFun (congrFun hP0 i) j
  have hsumm : Summable (fourierCoeff f) :=
    summable_of_ne_finset_zero (s := specFinset α hcont) hzero
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm t
  have hfin : HasSum (fun k : ℤ => fourierCoeff f k • fourier (T := (1 : ℝ)) k t)
      (∑ k ∈ specFinset α hcont, fourierCoeff f k • fourier (T := (1 : ℝ)) k t) :=
    hasSum_sum_of_ne_finset_zero fun k hk => by rw [hzero k hk, zero_smul]
  have heq : f t = ∑ k ∈ specFinset α hcont, fourierCoeff f k • fourier (T := (1 : ℝ)) k t :=
    hpt.unique hfin
  have hft : f t = α ζ A i j := by simp [f, entryMap, hζ]
  rw [← hft, heq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, P, Matrix.of_apply, f,
    fourier_eq_toCircle_zpow, hζ, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma eq_sum_P (A : Mat n) :
    A = ∑ k ∈ specFinset α hcont, P α hcont k A := by
  have h := alpha_eq_sum_P α hcont 1 A
  simpa using h

/-! ### Section 3: Infinitesimal `*`-derivation `D` and Hermitian generator `K` -/

private noncomputable def D (A : Mat n) : Mat n :=
  ∑ k ∈ specFinset α hcont, (k : ℂ) • P α hcont k A

private lemma D_add (A B : Mat n) : D α hcont (A + B) = D α hcont A + D α hcont B := by
  simp only [D, P_add, smul_add, Finset.sum_add_distrib]

private lemma D_smul (c : ℂ) (A : Mat n) : D α hcont (c • A) = c • D α hcont A := by
  simp only [D, P_smul, Finset.smul_sum, smul_comm c]

private lemma D_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Mat n) :
    D α hcont (∑ x ∈ s, f x) = ∑ x ∈ s, D α hcont (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D, P_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, D_add, ih, Finset.sum_insert ha]

private lemma D_of_eig {m : ℤ} {X : Mat n}
    (hX : ∀ ζ : Circle, α ζ X = ((ζ : ℂ) ^ m) • X) :
    D α hcont X = (m : ℂ) • X := by
  by_cases hX0 : X = 0
  · subst hX0; simp [D, P_zero]
  · have hm_mem : m ∈ specFinset α hcont := by
      refine (specSet_finite α hcont).mem_toFinset.mpr ⟨X, ?_⟩
      rw [P_of_eig α hcont hX m, if_pos rfl]
      exact hX0
    simp only [D]
    rw [Finset.sum_eq_single m]
    · rw [P_of_eig α hcont hX m, if_pos rfl]
    · intro k _ hkm
      rw [P_of_eig α hcont hX k, if_neg hkm, smul_zero]
    · intro hm; exact absurd hm_mem hm

private lemma D_mul (A B : Mat n) :
    D α hcont (A * B) = D α hcont A * B + A * D α hcont B := by
  conv_lhs => rw [eq_sum_P α hcont A, eq_sum_P α hcont B]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, D_finset_sum]
  have hterm : ∀ j l : ℤ,
      D α hcont (P α hcont j A * P α hcont l B) =
      ((j : ℂ) • P α hcont j A) * P α hcont l B + P α hcont j A * ((l : ℂ) • P α hcont l B) := by
    intro j l
    have heig : ∀ ζ : Circle,
        α ζ (P α hcont j A * P α hcont l B) =
        ((ζ : ℂ) ^ (j + l)) • (P α hcont j A * P α hcont l B) := by
      intro ζ
      rw [map_mul, alpha_P, alpha_P, smul_mul_smul_comm, ← zpow_add₀ (Circle.coe_ne_zero ζ)]
    rw [D_of_eig α hcont heig, Int.cast_add, add_smul, smul_mul_assoc, mul_smul_comm]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.mul_sum, ← eq_sum_P α hcont B, ← Finset.sum_mul]; rfl
  · simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← eq_sum_P α hcont A]; rfl

private lemma D_star (A : Mat n) :
    D α hcont (star A) = - star (D α hcont A) := by
  conv_lhs => rw [eq_sum_P α hcont A]
  rw [star_sum, D_finset_sum]
  have hterm : ∀ j : ℤ,
      D α hcont (star (P α hcont j A)) = - star ((j : ℂ) • P α hcont j A) := by
    intro j
    have heig : ∀ ζ : Circle,
        α ζ (star (P α hcont j A)) = ((ζ : ℂ) ^ (-j)) • star (P α hcont j A) := by
      intro ζ
      rw [map_star, alpha_P, star_smul]
      congr 1
      have hconj : star ((ζ : ℂ) ^ j) = ((ζ : ℂ) ^ (-j)) := by
        rw [← Circle.coe_zpow, ← Circle.coe_zpow, Complex.star_def, ← Circle.coe_inv_eq_conj,
          _root_.zpow_neg]
      exact hconj
    rw [D_of_eig α hcont heig, star_smul]
    simp
  simp_rw [hterm, Finset.sum_neg_distrib, ← star_sum]
  rfl

private lemma exists_hermitian_gen (hn : 0 < n) :
    ∃ K : Mat n, K.IsHermitian ∧ ∀ A : Mat n, K * A - A * K = D α hcont A := by
  let i0 : Fin n := ⟨0, hn⟩
  let H : Mat n := ∑ j : Fin n, D α hcont (E j i0) * E i0 j
  have hH_E : ∀ a b : Fin n, H * E a b - E a b * H = D α hcont (E a b) := by
    intro a b
    have h1 : H * E a b = D α hcont (E a i0) * E i0 b := by
      simp only [H, Finset.sum_mul, Matrix.mul_assoc, E_mul_E]
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have h2 : E a b * H = D α hcont (E a i0) * E i0 b - D α hcont (E a b) := by
      simp only [H, Finset.mul_sum, ← Matrix.mul_assoc]
      have hsub : ∀ j : Fin n,
          E a b * D α hcont (E j i0) * E i0 j =
          D α hcont (E a b * E j i0) * E i0 j - D α hcont (E a b) * (E j i0 * E i0 j) := by
        intro j
        have hdm := D_mul α hcont (E a b) (E j i0)
        have hre : E a b * D α hcont (E j i0) =
            D α hcont (E a b * E j i0) - D α hcont (E a b) * E j i0 := by
          rw [hdm]; abel
        rw [hre, sub_mul, Matrix.mul_assoc]
      simp_rw [hsub, Finset.sum_sub_distrib]
      have h2a : ∑ j : Fin n, D α hcont (E a b * E j i0) * E i0 j =
          D α hcont (E a i0) * E i0 b := by
        rw [Finset.sum_eq_single b]
        · rw [E_mul_E, if_pos rfl]
        · intro j _ hjb
          rw [E_mul_E, if_neg (Ne.symm hjb)]
          simp only [D, P_zero, smul_zero, Finset.sum_const_zero, Matrix.zero_mul]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      have h2b : ∑ j : Fin n, D α hcont (E a b) * (E j i0 * E i0 j) = D α hcont (E a b) := by
        simp only [E_mul_E, ite_true, ← Finset.mul_sum, sum_E_diag, Matrix.mul_one]
      rw [h2a, h2b]
    rw [h1, h2]
    abel
  have hH : ∀ A : Mat n, H * A - A * H = D α hcont A := by
    intro A
    conv_lhs => rw [matrix_eq_sum_E A]
    conv_rhs => rw [matrix_eq_sum_E A]
    simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Finset.sum_sub_distrib, ← smul_sub, D_finset_sum, D_smul, hH_E]
  have hHs : ∀ A : Mat n, star H * A - A * star H = D α hcont A := by
    intro A
    have h1 := hH (star A)
    have h2 : star (H * star A - star A * H) = A * star H - star H * A := by
      simp [star_sub, star_mul]
    have h3 : star (D α hcont (star A)) = - D α hcont A := by
      rw [D_star, star_neg, star_star]
    rw [← h1] at h3
    rw [h2] at h3
    have h4 : -(A * star H - star H * A) = -(-D α hcont A) := congrArg Neg.neg h3
    simpa [neg_sub] using h4
  let K : Mat n := ((2 : ℂ)⁻¹) • (H + star H)
  refine ⟨K, ?_, ?_⟩
  · change star K = K
    simp only [K, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  · intro A
    have hlin : K * A - A * K = ((2 : ℂ)⁻¹) • ((H * A - A * H) + (star H * A - A * star H)) := by
      simp only [K, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add]
      rw [← smul_sub]
      congr 1
      abel
    rw [hlin, hH A, hHs A, ← two_smul ℂ (D α hcont A), smul_smul]
    norm_num

/-! ### Section 4: Diagonal unitary homomorphism and main assembly -/

private noncomputable def diagUnitary (μ : Fin n → ℤ) : Circle →* Matrix.unitaryGroup (Fin n) ℂ where
  toFun ζ :=
    ⟨Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)), by
      rw [Matrix.mem_unitaryGroup_iff]
      change Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)) *
          (Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)))ᴴ = 1
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      have h1 : (fun r : Fin n =>
          ((ζ ^ (μ r) : Circle) : ℂ) * (star (fun r : Fin n => ((ζ ^ (μ r) : Circle) : ℂ))) r) =
          fun _ => 1 := by
        ext r
        rw [Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
          mul_inv_cancel, Circle.coe_one]
      rw [h1, Matrix.diagonal_one]⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' ζ₁ ζ₂ := by
    apply Subtype.ext
    ext i j
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      ite_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [mul_zpow]
      · simp [hij]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma continuous_diagUnitary (μ : Fin n → ℤ) : Continuous (diagUnitary μ) := by
  refine continuous_induced_rng.mpr ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous fun ζ : Circle => (diagUnitary μ ζ : Mat n) i j
  by_cases hij : i = j
  · subst hij
    have hz : Continuous (fun ζ : Circle => ζ ^ (μ i)) := continuous_zpow (μ i)
    have heq : (fun ζ : Circle => (diagUnitary μ ζ : Mat n) i i) =
        Subtype.val ∘ fun ζ : Circle => ζ ^ (μ i) := by
      ext ζ
      change Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)) i i = ((ζ ^ (μ i) : Circle) : ℂ)
      exact Matrix.diagonal_apply_eq _ i
    rw [heq]
    exact continuous_subtype_val.comp hz
  · have heq : (fun ζ : Circle => (diagUnitary μ ζ : Mat n) i j) = fun _ => 0 := by
      ext ζ
      change Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)) i j = 0
      exact Matrix.diagonal_apply_ne _ hij
    rw [heq]
    exact continuous_const

include hcont in
private lemma main_pos (hn : 0 < n) :
    ∃ u : Circle →* Matrix.unitaryGroup (Fin n) ℂ,
      Continuous u ∧
      ∀ (ζ : Circle) (A : Mat n),
        α ζ A = (u ζ : Mat n) * A * star (u ζ : Mat n) := by
  obtain ⟨K, hK, hKD⟩ := exists_hermitian_gen α hcont hn
  let U : Matrix.unitaryGroup (Fin n) ℂ := hK.eigenvectorUnitary
  let lam : Fin n → ℝ := hK.eigenvalues
  have hK_eq : K = (U : Mat n) * Matrix.diagonal (fun r => (lam r : ℂ)) * star (U : Mat n) := by
    have hs := hK.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs
  have hU_mul : (U : Mat n) * star (U : Mat n) = 1 := Unitary.coe_mul_star_self U
  have hUs_mul : star (U : Mat n) * (U : Mat n) = 1 := Unitary.coe_star_mul_self U
  let M : Fin n → Fin n → Mat n := fun r s => (U : Mat n) * E r s * star (U : Mat n)
  have hM_ne : ∀ r s : Fin n, M r s ≠ 0 := by
    intro r s h0
    have h1 : star (U : Mat n) * M r s * (U : Mat n) = E r s := by
      simp only [M, ← Matrix.mul_assoc]
      rw [hUs_mul, Matrix.one_mul, Matrix.mul_assoc, hUs_mul, Matrix.mul_one]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at h1
    have h2 : (0 : Mat n) r s = E r s r s := congrFun (congrFun h1 r) s
    simp [E_apply] at h2
  have hDM : ∀ r s : Fin n, D α hcont (M r s) = ((lam r : ℂ) - (lam s : ℂ)) • M r s := by
    intro r s
    rw [← hKD (M r s), hK_eq]
    have hL : ((U : Mat n) * Matrix.diagonal (fun r => (lam r : ℂ)) * star (U : Mat n)) * M r s =
        (lam r : ℂ) • M r s := by
      calc ((U : Mat n) * Matrix.diagonal (fun r => (lam r : ℂ)) * star (U : Mat n)) *
            ((U : Mat n) * E r s * star (U : Mat n))
          = (U : Mat n) * Matrix.diagonal (fun r => (lam r : ℂ)) *
            (star (U : Mat n) * (U : Mat n)) * E r s * star (U : Mat n) := by
            simp only [Matrix.mul_assoc]
        _ = (U : Mat n) * (Matrix.diagonal (fun r => (lam r : ℂ)) * E r s) * star (U : Mat n) := by
            rw [hUs_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (lam r : ℂ) • M r s := by
            rw [diag_mul_E, Matrix.mul_smul, Matrix.smul_mul]
    have hR : M r s * ((U : Mat n) * Matrix.diagonal (fun r => (lam r : ℂ)) * star (U : Mat n)) =
        (lam s : ℂ) • M r s := by
      calc ((U : Mat n) * E r s * star (U : Mat n)) *
            ((U : Mat n) * Matrix.diagonal (fun r => (lam r : ℂ)) * star (U : Mat n))
          = (U : Mat n) * E r s * (star (U : Mat n) * (U : Mat n)) *
            Matrix.diagonal (fun r => (lam r : ℂ)) * star (U : Mat n) := by
            simp only [Matrix.mul_assoc]
        _ = (U : Mat n) * (E r s * Matrix.diagonal (fun r => (lam r : ℂ))) * star (U : Mat n) := by
            rw [hUs_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (lam s : ℂ) • M r s := by
            rw [E_mul_diag, Matrix.mul_smul, Matrix.smul_mul]
    rw [hL, hR, ← sub_smul]
  have hP_D : ∀ (k : ℤ) (A : Mat n), P α hcont k (D α hcont A) = (k : ℂ) • P α hcont k A := by
    intro k A
    simp only [D, P_finset_sum, P_smul]
    by_cases hk : k ∈ specFinset α hcont
    · rw [Finset.sum_eq_single k]
      · rw [P_P, if_pos rfl]
      · intro m _ hmk; rw [P_P, if_neg (Ne.symm hmk), smul_zero]
      · intro h; exact absurd hk h
    · rw [P_eq_zero_of_not_mem α hcont hk A, smul_zero]
      apply Finset.sum_eq_zero
      intro m hm
      have hne : k ≠ m := fun h => hk (h ▸ hm)
      rw [P_P, if_neg hne, smul_zero]
  have hdiff_int : ∀ r s : Fin n, ∃ k : ℤ, ((lam r : ℂ) - (lam s : ℂ)) = (k : ℂ) := by
    intro r s
    have hne : ∃ k ∈ specFinset α hcont, P α hcont k (M r s) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : M r s = 0 := by
        rw [eq_sum_P α hcont (M r s)]
        exact Finset.sum_eq_zero hall
      exact hM_ne r s hzero
    obtain ⟨k, _, hk_ne⟩ := hne
    have h1 := congrArg (P α hcont k) (hDM r s)
    rw [hP_D, P_smul] at h1
    have hsub : ((k : ℂ) - ((lam r : ℂ) - (lam s : ℂ))) • P α hcont k (M r s) = 0 := by
      rw [sub_smul, h1, sub_self]
    have hsc : (k : ℂ) - ((lam r : ℂ) - (lam s : ℂ)) = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hk_ne
    exact ⟨k, (sub_eq_zero.mp hsc).symm⟩
  let i0 : Fin n := ⟨0, hn⟩
  let μ : Fin n → ℤ := fun r => Classical.choose (hdiff_int r i0)
  have hμ : ∀ r : Fin n, (lam r : ℂ) - (lam i0 : ℂ) = (μ r : ℂ) :=
    fun r => Classical.choose_spec (hdiff_int r i0)
  have hμ_diff : ∀ r s : Fin n, (lam r : ℂ) - (lam s : ℂ) = ((μ r - μ s : ℤ) : ℂ) := by
    intro r s
    rw [Int.cast_sub, ← hμ r, ← hμ s]
    ring
  have halpha_M : ∀ (ζ : Circle) (r s : Fin n),
      α ζ (M r s) = ((ζ : ℂ) ^ (μ r - μ s)) • M r s := by
    intro ζ r s
    have hP_other : ∀ k ∈ specFinset α hcont, k ≠ μ r - μ s → P α hcont k (M r s) = 0 := by
      intro k _ hne
      have h1 := congrArg (P α hcont k) (hDM r s)
      rw [hP_D, P_smul, hμ_diff r s] at h1
      have hsub : ((k : ℂ) - ((μ r - μ s : ℤ) : ℂ)) • P α hcont k (M r s) = 0 := by
        rw [sub_smul, h1, sub_self]
      have hsc_ne : (k : ℂ) - ((μ r - μ s : ℤ) : ℂ) ≠ 0 := by
        intro h0
        exact hne (Int.cast_injective (sub_eq_zero.mp h0))
      exact (smul_eq_zero.mp hsub).resolve_left hsc_ne
    rw [alpha_eq_sum_P α hcont ζ (M r s)]
    have hsum_eq : ∑ k ∈ specFinset α hcont, ((ζ : ℂ) ^ k) • P α hcont k (M r s) =
        ((ζ : ℂ) ^ (μ r - μ s)) • ∑ k ∈ specFinset α hcont, P α hcont k (M r s) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases hkeq : k = μ r - μ s
      · subst hkeq; rfl
      · rw [hP_other k hk hkeq, smul_zero, smul_zero]
    rw [hsum_eq, ← eq_sum_P α hcont (M r s)]
  let u : Circle →* Matrix.unitaryGroup (Fin n) ℂ :=
    (MulAut.conj U).toMonoidHom.comp (diagUnitary μ)
  refine ⟨u, ?_, ?_⟩
  · have hconj_cont : Continuous (fun X : Matrix.unitaryGroup (Fin n) ℂ => U * X * U⁻¹) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hconj_cont.comp (continuous_diagUnitary μ)
  · intro ζ A
    have hU_inv : ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Mat n) = star (U : Mat n) := by
      calc ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Mat n)
          = ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Mat n) * ((U : Mat n) * star (U : Mat n)) := by
            rw [hU_mul, Matrix.mul_one]
        _ = (((U⁻¹ * U : Matrix.unitaryGroup (Fin n) ℂ) : Mat n)) * star (U : Mat n) := by
            rw [← Matrix.mul_assoc]; rfl
        _ = star (U : Mat n) := by
            rw [inv_mul_cancel]; simp
    have hu_coe : (u ζ : Mat n) =
        (U : Mat n) * Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)) * star (U : Mat n) := by
      simp [u, MulAut.conj_apply, diagUnitary, hU_inv, Matrix.mul_assoc]
    have hu_star : star (u ζ : Mat n) =
        (U : Mat n) * Matrix.diagonal (fun r => ((ζ ^ (-μ r) : Circle) : ℂ)) * star (U : Mat n) := by
      rw [hu_coe, star_mul, star_mul, star_star, Matrix.mul_assoc]
      congr 1; congr 1
      change (Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)))ᴴ = _
      rw [Matrix.diagonal_conjTranspose]
      congr 1; ext r
      rw [Pi.star_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, _root_.zpow_neg]
    have hconj_M : ∀ r s : Fin n,
        (u ζ : Mat n) * M r s * star (u ζ : Mat n) = ((ζ : ℂ) ^ (μ r - μ s)) • M r s := by
      intro r s
      rw [hu_star, hu_coe]
      calc ((U : Mat n) * Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)) * star (U : Mat n)) *
            ((U : Mat n) * E r s * star (U : Mat n)) *
            ((U : Mat n) * Matrix.diagonal (fun r => ((ζ ^ (-μ r) : Circle) : ℂ)) * star (U : Mat n))
          = (U : Mat n) * Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)) *
            (star (U : Mat n) * (U : Mat n)) * E r s * (star (U : Mat n) * (U : Mat n)) *
            Matrix.diagonal (fun r => ((ζ ^ (-μ r) : Circle) : ℂ)) * star (U : Mat n) := by
            simp only [Matrix.mul_assoc]
        _ = (U : Mat n) * (Matrix.diagonal (fun r => ((ζ ^ (μ r) : Circle) : ℂ)) * E r s *
            Matrix.diagonal (fun r => ((ζ ^ (-μ r) : Circle) : ℂ))) * star (U : Mat n) := by
            rw [hUs_mul, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (((ζ ^ (μ r) : Circle) : ℂ) * ((ζ ^ (-μ s) : Circle) : ℂ)) • M r s := by
            rw [diag_mul_E, Matrix.smul_mul, E_mul_diag]
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, M]
        _ = ((ζ : ℂ) ^ (μ r - μ s)) • M r s := by
            congr 1
            rw [Circle.coe_zpow, Circle.coe_zpow, ← zpow_add₀ (Circle.coe_ne_zero ζ), sub_eq_add_neg]
    let B : Mat n := star (U : Mat n) * A * (U : Mat n)
    have hA_eq : A = ∑ r : Fin n, ∑ s : Fin n, B r s • M r s := by
      have h1 : A = (U : Mat n) * B * star (U : Mat n) := by
        simp only [B, ← Matrix.mul_assoc]
        rw [hU_mul, Matrix.one_mul, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
      conv_lhs => rw [h1, matrix_eq_sum_E B]
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, M]
    conv_lhs => rw [hA_eq]
    conv_rhs => rw [hA_eq]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      halpha_M, hconj_M]

end FourierProj

end OMA.P_mo_136770

theorem OMA.solution : type_of% @OMA.S_mo_136770.main := by
  intro n α hcont
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, continuous_const, fun ζ A => ?_⟩
    exact Subsingleton.elim _ _
  · exact OMA.P_mo_136770.main_pos α hcont hn

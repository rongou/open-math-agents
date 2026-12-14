import OMAStatements.S_mo_118664
import Mathlib

-- Problem: mo-118664
-- Upstream: https://mathoverflow.net/questions/118664
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_118664

open Finset IncidenceAlgebra OMA.S_mo_118664

private lemma cycle_count_eq {r : ℕ} (σ : Equiv.Perm (Fin r))
    (T : Finset (Fin (r - 1))) : cyclePowerSumCoord σ T = fixedWords σ T := by
  classical
  unfold cyclePowerSumCoord fixedWords
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, and_congr_left_iff]
  intro _
  constructor
  · intro h i
    exact h (σ i) i (Equiv.Perm.SameCycle.rfl.apply_left)
  · intro h i j hij
    obtain ⟨n, rfl⟩ := hij
    have pow_fixed (τ : Equiv.Perm (Fin r)) (hτ : ∀ a, w (τ a) = w a)
        (k : ℕ) (a : Fin r) : w ((τ ^ k) a) = w a := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hτ, ih]
    symm
    cases n with
    | ofNat k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using pow_fixed σ h k i
    | negSucc k =>
      have hinv (a : Fin r) : w (σ⁻¹ a) = w a := by
        simpa using (h (σ⁻¹ a)).symm
      simpa only [zpow_negSucc, inv_pow] using pow_fixed σ⁻¹ hinv (k + 1) i

private lemma mu_finset {α : Type*} [DecidableEq α] :
    (mu ℂ : IncidenceAlgebra ℂ (Finset α)) =
      ⟨fun A B => if A ⊆ B then (-1 : ℂ) ^ (B \ A).card else 0,
        fun _ _ h => if_neg h⟩ := by
  let signs : IncidenceAlgebra ℂ (Finset α) :=
    ⟨fun A B => if A ⊆ B then (-1 : ℂ) ^ (B \ A).card else 0,
      fun _ _ h => if_neg h⟩
  change _ = signs
  have hz : signs * zeta ℂ = 1 := by
    apply IncidenceAlgebra.ext
    intro A B hAB
    classical
    calc
      (signs * zeta ℂ : IncidenceAlgebra ℂ (Finset α)) A B = ∑ D ∈ Icc A B, (-1 : ℂ) ^ (D \ A).card := by
        rw [IncidenceAlgebra.mul_apply]
        apply sum_congr rfl
        intro D hD
        obtain ⟨hAD, hDB⟩ := mem_Icc.mp hD
        simp [signs, show A ⊆ D from hAD, hDB]
      _ = ∑ D ∈ (B \ A).powerset, (-1 : ℂ) ^ D.card := by
        rw [Icc_eq_image_powerset hAB, sum_image]
        · apply sum_congr rfl
          intro D hD
          have hd : D ⊆ B \ A := mem_powerset.mp hD
          rw [union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right hd)]
        · intro D hD E hE h
          have hd : Disjoint A D := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hD)
          have he : Disjoint A E := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hE)
          simpa only [union_sdiff_cancel_left hd, union_sdiff_cancel_left he] using
            congrArg (fun U : Finset α => U \ A) h
      _ = ∏ _i ∈ B \ A, ((1 : ℂ) - 1) := by
        symm
        simpa using prod_sub (fun _ : α => (1 : ℂ)) (fun _ => 1) (B \ A)
      _ = (1 : IncidenceAlgebra ℂ (Finset α)) A B := by
        rw [IncidenceAlgebra.one_apply]
        by_cases h : A = B
        · subst B
          simp
        · have hs : (B \ A).Nonempty :=
            nonempty_iff_ne_empty.mpr fun hh => h (hAB.antisymm (sdiff_eq_empty_iff_subset.mp hh))
          obtain ⟨i, hi⟩ := hs
          rw [if_neg h]
          exact prod_eq_zero hi (sub_self _)
  exact (left_inv_eq_right_inv hz (zeta_mul_mu (𝕜 := ℂ) (α := Finset α))).symm

private lemma mu_apply_subset {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : A ⊆ B) : mu ℂ A B = (-1 : ℂ) ^ (B \ A).card := by
  rw [mu_finset]
  exact if_pos h

private lemma subset_inversion {α : Type*} [DecidableEq α] (f g : Finset α → ℂ) :
    (∀ T, f T = ∑ D ∈ T.powerset, g D) ↔
      (∀ D, g D = ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * f U) := by
  constructor
  · intro h D
    have hinv := moebius_inversion_bot g f (fun T => by rw [Iic_eq_powerset, ← h T]) D
    rw [Iic_eq_powerset] at hinv
    rw [hinv]
    apply sum_congr rfl
    intro U hU
    rw [mu_apply_subset (mem_powerset.mp hU)]
  · intro h T
    let row : IncidenceAlgebra ℂ (Finset α) :=
      ⟨fun A B => if A = ∅ then f B else 0,
        by
          intro A B hAB
          apply if_neg
          intro hA
          subst A
          exact hAB (empty_subset B)⟩
    have hrow (D : Finset α) : row ∅ D = f D := by
      change (if (∅ : Finset α) = ∅ then f D else 0) = f D
      rw [if_pos rfl]
    have hcoeff (D : Finset α) : (row * mu ℂ : IncidenceAlgebra ℂ (Finset α)) ∅ D = g D := by
      rw [IncidenceAlgebra.mul_apply, show Icc ∅ D = D.powerset from
        (Icc_bot (a := D)).trans (Iic_eq_powerset D), h D]
      apply sum_congr rfl
      intro U hU
      rw [hrow, mu_apply_subset (mem_powerset.mp hU), mul_comm]
    have hmul : (row * mu ℂ) * zeta ℂ = row := by
      rw [mul_assoc, mu_mul_zeta, mul_one]
    rw [← hrow T, ← hmul, IncidenceAlgebra.mul_apply, show Icc ∅ T = T.powerset from
      (Icc_bot (a := T)).trans (Iic_eq_powerset T)]
    apply sum_congr rfl
    intro D hD
    rw [hcoeff, zeta_of_le (mem_powerset.mp hD), mul_one]

private lemma fundamental_sum {α : Type} [Fintype α] [DecidableEq α]
    (g : Finset α → ℂ) (T : Finset α) :
    (∑ D : Finset α, g D * fundamental D T) = ∑ D ∈ T.powerset, g D := by
  simp only [fundamental, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext D
  simp

private lemma coefficient_eq {r : ℕ} (χ ψ : Equiv.Perm (Fin r) → ℂ)
    (D : Finset (Fin (r - 1))) :
    coefficient χ ψ D =
      ∑ U ∈ D.powerset, (-1 : ℂ) ^ (D \ U).card * characteristic (χ * ψ) U := by
  classical
  simp only [coefficient, characteristic, cycle_count_eq, Pi.mul_apply, div_eq_mul_inv]
  simp_rw [← mul_assoc, ← sum_mul]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro σ _
  ring

private lemma characteristic_zero :
    characteristic (r := 0) ((fun _ => 1) * (fun _ => 1)) ∅ = 1 := by
  classical
  have hw (w : Fin 0 → Fin 0) : multiplicity w = multiplicity (cutWord (r := 0) ∅) :=
    congrArg multiplicity (Subsingleton.elim _ _)
  simp [characteristic, cyclePowerSumCoord, hw]

end OMA.Aux_mo_118664

open OMA.S_mo_118664 OMA.Aux_mo_118664 in
theorem OMA.solution : type_of% @OMA.S_mo_118664.main := by
  classical
  refine ⟨?_, characteristic_zero, ?_⟩
  · intro r χ ψ
    simp only [fundamental_sum]
    refine ⟨(subset_inversion _ _).mpr (coefficient_eq χ ψ), ?_⟩
    intro c hc
    funext D
    exact ((subset_inversion _ _).mp hc D).trans (coefficient_eq χ ψ D).symm
  · simpa only [coefficient_eq, Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty,
      Finset.card_empty, pow_zero, one_mul] using characteristic_zero

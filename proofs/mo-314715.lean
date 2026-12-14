import OMAStatements.S_mo_314715
import Mathlib

-- Problem: mo-314715
-- Upstream: https://mathoverflow.net/questions/314715
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_314715

open scoped Matrix
open OMA.S_mo_314715

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
lemma positive_iff (M : Matrix I J ℝ) (hne : ∀ j, ∃ i, M i j ≠ 0) :
    (∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ j, 0 < (v ᵥ* M) j) ↔
      ∀ i j, 0 ≤ M i j := by
  constructor
  · intro h i j
    by_contra hn
    have hm : M i j < 0 := lt_of_not_ge hn
    let s : ℝ := ((fun _ : I => (1 : ℝ)) ᵥ* M) j
    let t : ℝ := (|s| + 1) / (-M i j)
    have ht : 0 < t := div_pos (by linarith [abs_nonneg s]) (neg_pos.mpr hm)
    let v : I → ℝ := (fun _ : I => 1) + Pi.single i t
    have hv (k : I) : 0 < v k := by
      by_cases hk : k = i
      · subst k
        simpa [v] using (show 0 < 1 + t by linarith)
      · simp [v, Pi.single_eq_of_ne hk]
    have hval : (v ᵥ* M) j = s + t * M i j := by
      simp [v, s, Matrix.add_vecMul, Matrix.single_vecMul, Matrix.row]
    have hprod : t * M i j = -(|s| + 1) := by
      have hh : t * (-M i j) = |s| + 1 :=
        div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hm))
      rw [mul_neg] at hh
      linarith
    have hp := h v hv j
    rw [hval, hprod] at hp
    linarith [le_abs_self s]
  · intro h v hv j
    obtain ⟨i, hi⟩ := hne j
    rw [Matrix.vecMul_apply, dotProduct]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hv k).le (h k j))
      ⟨i, Finset.mem_univ _, mul_pos (hv i) (lt_of_le_of_ne (h i j) (Ne.symm hi))⟩

omit [Fintype J] [DecidableEq J] in
lemma projection (e : J ↪ I) (w : I → ℝ) :
    w ᵥ* realEntries (inclusion e) = w ∘ e := by
  ext j
  simp [Matrix.vecMul, dotProduct, inclusion, mul_ite]

omit [Fintype I] in
lemma inclusion_apply_mul (e : J ↪ I) (D : Matrix J J ℤ) (k j : J) :
    (inclusion e * D) (e k) j = D k j := by
  simp [Matrix.mul_apply, inclusion, e.injective.eq_iff, ite_mul]

end OMA.Aux_mo_314715

open scoped Matrix
open OMA.S_mo_314715 OMA.Aux_mo_314715

theorem OMA.solution : type_of% @OMA.S_mo_314715.main := by
  intro I J _ _ _ _ e C Cinv C' Cinv' hC hCi hC'
  dsimp only
  let A : Matrix I J ℤ := Cinv * (inclusion e * C')
  change C * A = inclusion e * C' ∧
    (∀ B : Matrix I J ℤ, C * B = inclusion e * C' → B = A) ∧
    ((∀ w ∈ chamber C, w ∘ e ∈ chamber C') ↔ ∀ i j, 0 ≤ A i j)
  have hA : C * A = inclusion e * C' := by
    simp [A, ← Matrix.mul_assoc, hC]
  refine ⟨hA, ?_, ?_⟩
  · intro B hB
    calc
      B = Cinv * (C * B) := by rw [← Matrix.mul_assoc, hCi, Matrix.one_mul]
      _ = A := by rw [hB]
  · have hCiR : realEntries Cinv * realEntries C = 1 := by
      rw [← Matrix.map_mul, hCi]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have hAR : realEntries C * realEntries A =
        realEntries (inclusion e) * realEntries C' := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hA]
    have hw (w : I → ℝ) :
        (w ᵥ* realEntries C) ᵥ* realEntries A =
          (w ∘ e) ᵥ* realEntries C' := by
      rw [Matrix.vecMul_vecMul, hAR, ← Matrix.vecMul_vecMul, projection]
    have hne (j : J) : ∃ i, realEntries A i j ≠ 0 := by
      by_contra hh
      push Not at hh
      have hz (i : I) : A i j = 0 := by
        have hi := hh i
        change (↑(A i j) : ℝ) = 0 at hi
        exact_mod_cast hi
      have hz' (k : J) : C' k j = 0 := by
        rw [← inclusion_apply_mul e C' k j, ← hA]
        simp [Matrix.mul_apply, hz]
      have heq := congrFun (congrFun hC' j) j
      simp [Matrix.mul_apply, hz'] at heq
    have hpos := positive_iff (realEntries A) hne
    constructor
    · intro h
      have hv : ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ j, 0 < (v ᵥ* realEntries A) j := by
        intro v hv
        let w := v ᵥ* realEntries Cinv
        have hvc : w ᵥ* realEntries C = v := by
          simp [w, Matrix.vecMul_vecMul, hCiR]
        have hwc : w ∈ chamber C := by
          change ∀ i, 0 < (w ᵥ* realEntries C) i
          rwa [hvc]
        have hp := h w hwc
        change ∀ j, 0 < ((w ∘ e) ᵥ* realEntries C') j at hp
        rw [← hw, hvc] at hp
        exact hp
      intro i j
      have hij := hpos.mp hv i j
      change 0 ≤ (↑(A i j) : ℝ) at hij
      exact_mod_cast hij
    · intro h w hwc
      have hh : ∀ i j, 0 ≤ realEntries A i j := fun i j => by
        change 0 ≤ (↑(A i j) : ℝ)
        exact_mod_cast h i j
      have hp := hpos.mpr hh (w ᵥ* realEntries C) hwc
      change ∀ j, 0 < ((w ∘ e) ᵥ* realEntries C') j
      rwa [hw] at hp

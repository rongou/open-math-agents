import OMAStatements.S_mo_109635
import Mathlib
open OMA.S_mo_109635
theorem hd_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Cube n) :
    hammingDist (Equiv.arrowCongr σ (Equiv.refl Bool) x)
      (Equiv.arrowCongr σ (Equiv.refl Bool) y) = hammingDist x y := by
  unfold hammingDist
  apply Finset.card_equiv σ.symm
  intro i
  simp

noncomputable def permAut {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    CodeAut (∅ : Set (Cube n)) :=
  ⟨Equiv.arrowCongr σ (Equiv.refl Bool), hd_perm σ, by simp⟩

theorem permAut_inj {n : ℕ} : Function.Injective (permAut (n := n)) := by
  intro σ τ h
  have h2 := congrArg (fun e => (e.1 : Equiv.Perm _)) h
  simp only [permAut] at h2
  apply Equiv.symm_bijective.injective
  ext i
  have h4 := congrFun (congrArg (fun e : Equiv.Perm (Cube n) => e (fun j => decide (j = σ.symm i))) h2) i
  simp [Equiv.arrowCongr_apply] at h4
  rw [h4]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109635.main) := by
  rintro ⟨c, hc, N, hN⟩
  have h := hN (N + 2) (by omega) ∅ (by simp)
  have hcard : (Nat.factorial (N+2) : ℝ) ≤ Nat.card (CodeAut (∅ : Set (Cube (N+2)))) := by
    have : Finite (CodeAut (∅ : Set (Cube (N+2)))) := by
      unfold CodeAut; infer_instance
    have := Nat.card_le_card_of_injective _ (permAut_inj (n := N+2))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    exact_mod_cast this
  have hpos : (0:ℝ) < (Nat.factorial (N+2) : ℝ) := by positivity
  have hgt : (1:ℝ) < ((N+2 : ℕ) : ℝ) ^ (c * (N+2 : ℕ)) := by
    apply Real.one_lt_rpow
    · push_cast; linarith
    · positivity
  have := div_lt_self hpos hgt
  linarith

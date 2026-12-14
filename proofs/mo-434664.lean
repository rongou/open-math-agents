import OMAStatements.S_mo_434664
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_434664

theorem finSumQ_eq (n : ℕ) (f : Fin n → ℚ) : finSumQ n f = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp [finSumQ]
  | succ n ih =>
    rw [finSumQ, ih, Fin.sum_univ_succ]

theorem part_one (G : Type) (mul : G → G → G) (one : G) (inv : G → G) (σ : G → G)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (hone_mul : ∀ a, mul one a = a) (hmul_one : ∀ a, mul a one = a)
    (hinvl : ∀ a, mul (inv a) a = one) (hinvr : ∀ a, mul a (inv a) = one)
    (hσmul : ∀ a b, σ (mul a b) = mul (σ a) (σ b)) (hσinv : ∀ a, σ (inv a) = inv (σ a))
    (hσσ : ∀ a, σ (σ a) = a) :
    (∀ h, geoSym mul inv σ one h = σ h) ∧
      (∀ g, geoSym mul inv σ g g = g) ∧
      (∀ g h, geoSym mul inv σ g (geoSym mul inv σ g h) = h) ∧
      (∀ g h, geoSym mul inv σ g (geoSym mul inv σ one h) =
        mul (mul g (inv (σ g))) h) ∧
      (∀ g g' h, geoSym mul inv σ g (geoSym mul inv σ g' h) =
        mul (mul (mul g (inv (σ g))) (mul (σ g') (inv g'))) h) := by
  have hinv1 : inv one = one := by
    have := hinvl one
    rwa [hmul_one] at this
  have hσ1 : σ one = one := by
    have h1 : σ one = mul (σ one) (σ one) := by rw [← hσmul, hone_mul]
    have h2 := congrArg (mul (inv (σ one))) h1
    rw [← hassoc, hinvl, hone_mul] at h2
    exact h2.symm
  have hc1 : ∀ a x, mul (inv a) (mul a x) = x := by
    intro a x
    rw [← hassoc, hinvl, hone_mul]
  have hc2 : ∀ a x, mul a (mul (inv a) x) = x := by
    intro a x
    rw [← hassoc, hinvr, hone_mul]
  refine ⟨fun h => ?_, fun g => ?_, fun g h => ?_, fun g h => ?_, fun g g' h => ?_⟩ <;>
    simp only [geoSym, hinv1, hone_mul, hinvl, hσ1, hmul_one, hσmul, hσinv, hσσ, hassoc, hc1,
      hc2]

end OMA.S_mo_434664

open OMA.S_mo_434664 in
theorem OMA.solution : type_of% @OMA.S_mo_434664.main := by
  refine ⟨fun G mul one inv σ h1 h2 h3 h4 h5 h6 h7 h8 =>
    part_one G mul one inv σ h1 h2 h3 h4 h5 h6 h7 h8, ?_, ?_⟩
  · intro G H mulG mulH π q d Kbar Klift barPhi hq hd hπ hK x y
    simp only [finSumQ_eq, hπ, hK, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
  · refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · simp [d3Psi]
    · rintro ⟨a, b⟩
      fin_cases a <;> cases b <;> simp [d3Psi, d3Mul]
    · rintro ⟨a, b⟩ ⟨c, e⟩
      fin_cases a <;> cases b <;> fin_cases c <;> cases e <;> norm_num [d3Psi, d3Mul, Fin.ext_iff, Fin.val_add, Fin.val_sub, Fin.val_neg]
    · norm_num [d3Psi, d3Mul, Fin.ext_iff, Fin.val_add, Fin.val_sub, Fin.val_neg]
    · intro r s
      fin_cases r <;> fin_cases s <;> norm_num [eisMul, chi1, Fin.ext_iff, Fin.val_add, Fin.val_sub, Fin.val_neg]
    · intro r s
      fin_cases r <;> fin_cases s <;> norm_num [eisMul, chi1, chi2, Fin.ext_iff, Fin.val_add, Fin.val_sub, Fin.val_neg]
    · simp [chi1, Fin.ext_iff, Fin.val_neg]
    · intro r
      fin_cases r <;> norm_num [chi1, chi2, d3Psi, Fin.ext_iff, Fin.val_add, Fin.val_sub, Fin.val_neg]

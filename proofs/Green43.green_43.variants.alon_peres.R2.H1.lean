import OMAReductions.R_Green43_green_43_variants_alon_peres_R2
import Mathlib.Algebra.Field.ZMod

-- Credit: @bigdegenenergy

open Green43

theorem OMA.solution : OMA.R_Green43_green_43_variants_alon_peres_R2.H1 := by
  intro p hp hp₂ A a d hd hA
  letI : Fact p.Prime := ⟨hp⟩
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  let n : ZMod p := 2 * d⁻¹
  change ¬ HasGap (Dilate n A) 3
  have hnd : n * d = 2 := by
    dsimp [n]
    rw [mul_assoc, inv_mul_cancel₀ hd, mul_one]
  have hmem (j : ℕ) (hj : j < p / 2) : n * a + 2 * (j : ZMod p) ∈ Dilate n A := by
    apply Finset.mem_image.mpr
    refine ⟨a + (j : ZMod p) * d, ?_, ?_⟩
    · rw [hA]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · calc
        n * (a + (j : ZMod p) * d) = n * a + (n * d) * (j : ZMod p) := by ring
        _ = _ := by rw [hnd]
  rintro ⟨x, hgap⟩
  let k := (x - n * a).val
  have hk : k < p := ZMod.val_lt _
  have hx : n * a + (k : ZMod p) = x := by
    dsimp [k]
    rw [ZMod.natCast_zmod_val]
    ring
  -- Below the last two residues, round up to an even representative.
  -- From either of the last two residues, wrap to zero.
  have hhit : ∃ i : ℕ, i < 3 ∧ ∃ j : ℕ, j < p / 2 ∧
      ((k + i : ℕ) : ZMod p) = 2 * (j : ZMod p) := by
    by_cases h : k < p - 2
    · let j := (k + k % 2) / 2
      have heq : k + k % 2 = 2 * j := by dsimp [j]; omega
      refine ⟨k % 2, by omega, j, by dsimp [j]; omega, ?_⟩
      simp only [heq, Nat.cast_mul, Nat.cast_ofNat]
    · refine ⟨p - k, by omega, 0, by omega, ?_⟩
      simp [show k + (p - k) = p by omega]
  obtain ⟨i, hi, j, hj, hij⟩ := hhit
  apply hgap i hi
  rw [← hx, add_assoc, ← Nat.cast_add, hij]
  exact hmem j hj

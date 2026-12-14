import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R2.H2.R1.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H2.R2.H2.R1.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R2.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall fun N => ?_⟩
  obtain ⟨T, hTsub, hTcard, hTfree⟩ := addRothNumber_spec (s := Finset.range N)
  have hbound := Behrend.roth_lower_bound (N := N)
  have hS1 : T.image (fun x => x + 1) ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_range.mp (hTsub hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hScard : (T.image (fun x => x + 1)).card = T.card :=
    Finset.card_image_of_injective _ (fun a b h => Nat.add_right_cancel h)
  have hSfree : ((T.image (fun x => x + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    have h0 : a ∈ t := by
      rw [heq]
      exact ⟨0, by exact_mod_cast (by norm_num : (0 : ℕ) < 3), by simp⟩
    have h1 : a + d ∈ t := by
      rw [heq]
      exact ⟨1, by exact_mod_cast (by norm_num : (1 : ℕ) < 3), by simp⟩
    have h2 : a + 2 * d ∈ t := by
      rw [heq]
      exact ⟨2, by exact_mod_cast (by norm_num : (2 : ℕ) < 3), by simp⟩
    have hd : d ≠ 0 := by
      rintro rfl
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, _, rfl⟩
          simp
        · intro hx
          exact ⟨0, by exact_mod_cast (by norm_num : (0 : ℕ) < 3), by simpa using hx.symm⟩
      rw [ht1] at hcard
      simp at hcard
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ht h0))
    obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ht h1))
    obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (ht h2))
    have hxa' : x + 1 = a := hxa
    have hya' : y + 1 = a + d := hya
    have hza' : z + 1 = a + 2 * d := hza
    have hxy : x = y := hTfree (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz) (by omega)
    omega
  have hle : T.card ≤ Erdos142.r 3 N := by
    rw [← hScard]
    show (T.image (fun x => x + 1)).card ≤
      sSup {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞))}
    apply le_csSup
    · refine ⟨N, ?_⟩
      rintro m ⟨S, hS, _, rfl⟩
      simpa using Finset.card_le_card hS
    · exact ⟨T.image (fun x => x + 1), hS1, hSfree, rfl⟩
  calc (N : ℝ) * Real.exp (-4 * Real.sqrt (Real.log (N : ℝ))) ≤ (rothNumberNat N : ℝ) := hbound
    _ = (T.card : ℝ) := by rw [rothNumberNat_def, hTcard]
    _ ≤ (Erdos142.r 3 N : ℝ) := by exact_mod_cast hle

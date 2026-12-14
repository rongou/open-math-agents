import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨by omega⟩
  set S : Finset ℕ := E.image (fun x => x.val + 1) with hSdef
  have hinj : Set.InjOn (fun x : ZMod p => x.val + 1) (E : Set (ZMod p)) := by
    intro x _ y _ hxy
    simp only at hxy
    exact ZMod.val_injective p (by omega)
  have hcard : S.card = E.card := Finset.card_image_of_injOn hinj
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    have := ZMod.val_lt x
    simp only [Finset.mem_Icc]
    omega
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hAP
    exfalso
    obtain ⟨a, d, hc, rfl⟩ := hAP
    have mem : ∀ n : ℕ, n < k → a + n * d ∈ S := fun n hn =>
      ht ⟨n, by exact_mod_cast hn, by simp [smul_eq_mul]⟩
    have hval : ∀ n, n < k → ∃ e ∈ E, e.val + 1 = a + n * d := fun n hn => by
      obtain ⟨e, he, h⟩ := Finset.mem_image.mp (mem n hn)
      exact ⟨e, he, h⟩
    have hd : d ≠ 0 := by
      rintro rfl
      have hset : {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < (k : ℕ∞), a + n • (0 : ℕ) = x} = ({a} : Set ℕ) := by
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [hset] at hc
      simp at hc
      have : (k : ℕ∞) = 1 := hc.symm
      norm_cast at this
      omega
    obtain ⟨e0, _, h0⟩ := hval 0 (by omega)
    obtain ⟨e1, _, h1⟩ := hval 1 (by omega)
    have l0 := ZMod.val_lt e0
    have l1 := ZMod.val_lt e1
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    apply hE
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd (by omega) h
      omega
    · intro i hi
      obtain ⟨e, he, h⟩ := hval i hi
      have : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = ((e.val : ℕ) : ZMod p) := by
        rw [← Nat.cast_mul, ← Nat.cast_add]
        congr 1
        omega
      rw [this, ZMod.natCast_zmod_val]
      exact he
  apply le_csSup
  · refine ⟨p, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hsub, hfree, hcard⟩

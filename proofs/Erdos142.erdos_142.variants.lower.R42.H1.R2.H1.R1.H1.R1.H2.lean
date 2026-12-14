import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1

/-! Progressions in the cyclic half interval lift to natural arithmetic progressions. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro N k hN hk S hS
  let f (n : ℕ) : ZMod (2 * N) := (n - 1 : ℕ)
  have bounds {n : ℕ} (hn : n ∈ S) := Finset.mem_Icc.mp (hS hn)
  have val_f {n : ℕ} (hn : n ∈ S) : (f n).val = n - 1 := by
    have := bounds hn
    exact ZMod.val_natCast_of_lt (by omega)
  refine ⟨S.image f, Finset.card_image_of_injOn ?_, ?_⟩
  · intro m hm n hn he
    have h := congrArg ZMod.val he
    change (f m).val = (f n).val at h
    rw [val_f hm, val_f hn] at h
    have := bounds hm
    have := bounds hn
    omega
  intro a d hinj hmem
  let x (i : ℕ) := (a + i • d).val
  have lift_term (i : ℕ) (hi : i < k) :
      x i + 1 ∈ S ∧ x i < N ∧ (x i : ZMod (2 * N)) = a + i • d := by
    obtain ⟨n, hn, he⟩ := Finset.mem_image.mp (hmem ⟨i, hi⟩)
    change f n = a + i • d at he
    have hx : x i = n - 1 := by
      change (a + i • d).val = n - 1
      rw [← he, val_f hn]
    have := bounds hn
    rw [hx]
    exact ⟨by rwa [show n - 1 + 1 = n by omega], by omega, he⟩
  have h0 := lift_term 0 (by omega)
  have h1 := lift_term 1 (by omega)
  have distinct : x 0 ≠ x 1 := by
    intro he
    have eqt := congrArg (fun n : ℕ => (n : ZMod (2 * N))) he
    change (x 0 : ZMod (2 * N)) = (x 1 : ZMod (2 * N)) at eqt
    rw [h0.2.2, h1.2.2] at eqt
    have bad := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) eqt
    exact Nat.zero_ne_one (congrArg Fin.val bad)
  have step (i : ℕ) (hi : i + 1 < k) : x (i+1) + x 0 = x i + x 1 := by
    have hu := lift_term i (by omega)
    have hv := lift_term (i+1) hi
    have eqt : ((x (i+1) + x 0 : ℕ) : ZMod (2*N)) = ((x i + x 1 : ℕ) : ZMod (2*N)) := by
      rw [Nat.cast_add, Nat.cast_add, hv.2.2, h0.2.2, hu.2.2, h1.2.2]
      simp [add_mul, add_assoc, add_left_comm, add_comm]
    have h := congrArg ZMod.val eqt
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
    exact h
  by_cases h : x 0 < x 1
  · let e := x 1 - x 0
    have forward (i : ℕ) (hi : i < k) : x i = x 0 + i * e := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hs := step i hi
        have hp := ih (by omega)
        rw [Nat.succ_mul]
        dsimp [e] at *
        omega
    refine ⟨x 0 + 1, e, by dsimp [e]; omega, ?_⟩
    intro i hi
    convert (lift_term i hi).1 using 1 <;> rw [forward i hi] <;> omega
  · let e := x 0 - x 1
    have backward (i : ℕ) (hi : i < k) : x i + i * e = x 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hs := step i hi
        have hp := ih (by omega)
        rw [Nat.succ_mul]
        dsimp [e] at *
        omega
    let last := k - 1
    refine ⟨x last + 1, e, by dsimp [e]; omega, ?_⟩
    intro i hi
    have hil : i ≤ last := by dsimp [last]; omega
    have hl : last < k := by dsimp [last]; omega
    have hu := backward last hl
    have hv := backward (last-i) (by omega)
    have he : (last-i)*e + i*e = last*e := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hil]
    have hx : x last + 1 + i*e = x (last-i) + 1 := by omega
    rw [hx]
    exact (lift_term _ (by omega)).1

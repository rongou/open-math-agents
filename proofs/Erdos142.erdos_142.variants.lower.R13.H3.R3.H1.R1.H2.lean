import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R3_H1_R1.H2 := by
  classical
  intro k L p hk hL hLp hp A hfree
  let : NeZero p := ⟨hp.ne_zero⟩
  let I := Finset.Icc 1 L
  let S (x : ZMod p) := I.filter fun (j : ℕ) => x + (j : ZMod p) ∈ A
  have hbound (x : ZMod p) : (S x).card ≤ Erdos142.r k L := by
    apply le_csSup
    · refine ⟨I.card, ?_⟩
      rintro n ⟨T, hT, _, rfl⟩
      exact Finset.card_le_card hT
    refine ⟨S x, Finset.filter_subset _ _, ?_, rfl⟩
    rintro T hT ⟨a, d, hcard, hset⟩
    have hm (i : ℕ) (hi : i < k) : a + i • d ∈ S x := by
      apply hT
      rw [hset]
      exact ⟨i, by exact_mod_cast hi, rfl⟩
    have ha := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm 0 (by omega))).1).1
    have had := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm 1 (by omega))).1).2
    simp at ha had
    have hd : d ≠ 0 := by
      rintro rfl
      have ht : T = {a} := by
        rw [hset]
        ext y
        simp [show ∃ i : ℕ, i < k from ⟨0, by omega⟩, eq_comm]
      rw [ht] at hcard
      have hc : ENat.card ({a} : Set ℕ) = 1 := by simp
      have he : (1 : ℕ∞) = k := hc.symm.trans hcard
      have : 1 = k := by exact_mod_cast he
      omega
    have hdp : d < p := by omega
    apply False.elim
    apply hfree
    refine ⟨x + a, d, ?_, ?_⟩
    · intro hz
      have hv := congrArg ZMod.val hz
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hdp, hd] using hv
    · intro i hi
      simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, add_assoc] using
        (Finset.mem_filter.mp (hm i hi)).2
  have hcount (j : ℕ) :
      (∑ x : ZMod p, if x + (j : ZMod p) ∈ A then 1 else 0) = A.card := by
    calc
      _ = ∑ y : ZMod p, if y ∈ A then 1 else 0 :=
        Equiv.sum_comp (Equiv.addRight (j : ZMod p)) (fun y => if y ∈ A then 1 else 0)
      _ = _ := by simp
  calc
    L * A.card = ∑ j ∈ I, ∑ x : ZMod p, if x + (j : ZMod p) ∈ A then 1 else 0 := by
      simp [hcount, I, Nat.card_Icc]
    _ = ∑ x : ZMod p, (S x).card := by
      rw [Finset.sum_comm]
      simp [S]
    _ ≤ ∑ _x : ZMod p, Erdos142.r k L := Finset.sum_le_sum fun x _ => hbound x
    _ = _ := by simp [ZMod.card]

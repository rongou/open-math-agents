import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R3

/-! Induction on d. The map c to (c mod p, c / p) is injective. It sends the (d+1)-digit set into range((p+1)/2) times the d-digit set, since 2(c mod p) < p forces c mod p < (p+1)/2 and the digits of c/p are the higher digits of c. So each extra digit multiplies the count by at most (p+1)/2. -/

theorem OMA.p5_step (p d : ℕ) (hp : 2 ≤ p)
    {_i1 : DecidablePred fun c => ∀ r ∈ Finset.range (d + 1), 2 * ((c / p ^ r) % p) < p}
    {_i2 : DecidablePred fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p} :
    ((Finset.range (p ^ (d + 1))).filter
        (fun c => ∀ r ∈ Finset.range (d + 1), 2 * ((c / p ^ r) % p) < p)).card ≤
      ((p + 1) / 2) *
        ((Finset.range (p ^ d)).filter (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)).card := by
  have hp0 : 0 < p := by omega
  calc _ ≤ ((Finset.range ((p + 1) / 2)) ×ˢ ((Finset.range (p ^ d)).filter
          (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p))).card := by
        apply Finset.card_le_card_of_injOn (fun c => (c % p, c / p))
        · intro c hc
          have hc' := Finset.mem_coe.mp hc
          rw [Finset.mem_filter, Finset.mem_range] at hc'
          obtain ⟨hlt, hall⟩ := hc'
          apply Finset.mem_coe.mpr
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
          refine ⟨?_, ?_, ?_⟩
          · have h0 := hall 0 (by simp)
            rw [pow_zero, Nat.div_one] at h0
            show c % p < (p + 1) / 2
            omega
          · show c / p < p ^ d
            rw [Nat.div_lt_iff_lt_mul hp0, ← pow_succ]
            exact hlt
          · intro r hr
            have h1 := hall (r + 1) (by simp at hr ⊢; omega)
            show 2 * ((c / p / p ^ r) % p) < p
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
            exact h1
        · intro a _ b _ hab
          simp only [Prod.mk.injEq] at hab
          rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, hab.1, hab.2]
    _ = _ := by rw [Finset.card_product, Finset.card_range]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R2.H1 := by
  intro p d hp
  induction d with
  | zero => simp
  | succ d ih =>
    calc _ ≤ _ := OMA.p5_step p d hp
      _ ≤ (p + 1) / 2 * ((p + 1) / 2) ^ d := Nat.mul_le_mul_left _ ih
      _ = ((p + 1) / 2) ^ (d + 1) := by rw [pow_succ']

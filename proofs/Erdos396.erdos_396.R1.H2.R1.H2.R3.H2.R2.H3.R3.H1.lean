import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R3

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R4.H2.R2.H4.R1.H1`

Counts integers `c < p ^ d` whose first `d` base-`p` digits all satisfy `2 * digit < p`
by induction on `d`, peeling off the least-significant digit `c ↦ (c / p, c % p)`.
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R3.H1 := by
  intro p d hp
  induction d with
  | zero =>
    calc ((Finset.range (p ^ 0)).filter
            (fun c => ∀ r ∈ Finset.range 0, 2 * ((c / p ^ r) % p) < p)).card
        ≤ (Finset.range (p ^ 0)).card := Finset.card_filter_le _ _
      _ = ((p + 1) / 2) ^ 0 := by simp
  | succ d ih =>
    let Sd := (Finset.range (p ^ d)).filter
      (fun c => ∀ r ∈ Finset.range d, 2 * ((c / p ^ r) % p) < p)
    let Sd1 := (Finset.range (p ^ (d + 1))).filter
      (fun c => ∀ r ∈ Finset.range (d + 1), 2 * ((c / p ^ r) % p) < p)
    have hcard : Sd1.card ≤ (Sd ×ˢ Finset.range ((p + 1) / 2)).card := by
      refine Finset.card_le_card_of_injOn (fun c => (c / p, c % p)) ?_ ?_
      · intro c hc
        simp only [Sd1, Sd, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
          Finset.mem_range] at hc ⊢
        rcases hc with ⟨hclt, hcond⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [pow_succ'] at hclt
          exact Nat.div_lt_of_lt_mul hclt
        · intro r hr
          have hr1 : r + 1 < d + 1 := Nat.add_lt_add_right hr 1
          have hdiv : (c / p) / p ^ r = c / p ^ (r + 1) := by
            rw [Nat.div_div_eq_div_mul, ← pow_succ']
          rw [hdiv]
          exact hcond (r + 1) hr1
        · have h0 := hcond 0 (Nat.succ_pos d)
          simp only [pow_zero, Nat.div_one] at h0
          omega
      · intro c₁ _ c₂ _ heq
        have hq : c₁ / p = c₂ / p := congrArg Prod.fst heq
        have hr : c₁ % p = c₂ % p := congrArg Prod.snd heq
        rw [← Nat.div_add_mod c₁ p, ← Nat.div_add_mod c₂ p, hq, hr]
    have ih' : Sd.card ≤ ((p + 1) / 2) ^ d := by convert ih
    have hres : Sd1.card ≤ ((p + 1) / 2) ^ (d + 1) := by
      calc Sd1.card ≤ (Sd ×ˢ Finset.range ((p + 1) / 2)).card := hcard
        _ = Sd.card * ((p + 1) / 2) := by rw [Finset.card_product, Finset.card_range]
        _ ≤ ((p + 1) / 2) ^ d * ((p + 1) / 2) := Nat.mul_le_mul_right _ ih'
        _ = ((p + 1) / 2) ^ (d + 1) := (pow_succ _ _).symm
    convert hres

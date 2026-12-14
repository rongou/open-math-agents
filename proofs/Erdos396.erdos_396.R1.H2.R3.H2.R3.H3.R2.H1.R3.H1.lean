import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R3
open Finset

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2.H1.R3
-- Credit: @josusanmartin
-- Splitting off the top base-p digit: the numbers below p ^ d with every digit below p / 2 number at most ((p + 1) / 2) ^ d.

lemma oma_digit_mod (c p d r : ℕ) (hr : r < d) : (c % p ^ d) / p ^ r % p = c / p ^ r % p := by
  obtain ⟨m, rfl⟩ : ∃ m, d = r + (m + 1) := ⟨d - r - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero m))]

lemma oma_count (p : ℕ) (hp : 2 ≤ p) : ∀ d : ℕ, ∀ G : Finset ℕ,
    (∀ c ∈ G, c < p ^ d ∧ ∀ r < d, 2 * ((c / p ^ r) % p) < p) → G.card ≤ ((p + 1) / 2) ^ d := by
  intro d
  induction d with
  | zero =>
    intro G hG
    have hsub : G ⊆ {0} := by
      intro c hc
      have h0 := (hG c hc).1
      simp at h0
      simp [h0]
    simpa using card_le_card hsub
  | succ d ih =>
    intro G hG
    have hq : 0 < p ^ d := pow_pos (by omega) d
    have hsmall : ((range p).filter (fun x => 2 * x < p)).card ≤ (p + 1) / 2 := by
      have hsub : (range p).filter (fun x => 2 * x < p) ⊆ range ((p + 1) / 2) := by
        intro x hx
        have h2 := (mem_filter.mp hx).2
        exact mem_range.mpr (by omega)
      simpa using card_le_card hsub
    have hG' := ih ((range (p ^ d)).filter (fun c => ∀ r < d, 2 * ((c / p ^ r) % p) < p))
      (by
        intro c hc
        have h := mem_filter.mp hc
        exact ⟨mem_range.mp h.1, h.2⟩)
    have hinj : G.card ≤ (((range (p ^ d)).filter
        (fun c => ∀ r < d, 2 * ((c / p ^ r) % p) < p)) ×ˢ
        ((range p).filter (fun x => 2 * x < p))).card := by
      apply card_le_card_of_injOn (fun c => (c % p ^ d, c / p ^ d))
      · intro c hc
        try simp only [mem_coe] at hc ⊢
        obtain ⟨hc1, hc2⟩ := hG c hc
        have hclt : c < p ^ d * p := by rwa [pow_succ] at hc1
        have hdiv : c / p ^ d < p := Nat.div_lt_of_lt_mul hclt
        simp only [mem_product, mem_filter, mem_range]
        refine ⟨⟨Nat.mod_lt _ hq, ?_⟩, hdiv, ?_⟩
        · intro r hr
          rw [oma_digit_mod c p d r hr]
          exact hc2 r (by omega)
        · have hlast := hc2 d (by omega)
          rwa [Nat.mod_eq_of_lt hdiv] at hlast
      · intro a _ b _ hab
        have hh : (a % p ^ d, a / p ^ d) = (b % p ^ d, b / p ^ d) := hab
        have e1 := (Prod.mk.inj hh).1
        have e2 := (Prod.mk.inj hh).2
        rw [← Nat.mod_add_div a (p ^ d), ← Nat.mod_add_div b (p ^ d), e1, e2]
    rw [card_product] at hinj
    calc G.card ≤ _ := hinj
      _ ≤ ((p + 1) / 2) ^ d * ((p + 1) / 2) := Nat.mul_le_mul hG' hsmall
      _ = ((p + 1) / 2) ^ (d + 1) := (pow_succ _ _).symm

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R3.H1 := by
  intro p d hp
  apply oma_count p hp d
  intro c hc
  have h := mem_filter.mp hc
  exact ⟨mem_range.mp h.1, fun r hr => h.2 r (mem_range.mpr hr)⟩

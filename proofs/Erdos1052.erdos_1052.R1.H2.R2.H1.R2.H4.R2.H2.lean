import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R3.H2.R2.H2.R3.H3.R2.H2

From `(1 + 2^-a) * prod_R * prod_S = 2` (with `a = padicValNat 2 n`): the factor `1 + 2^-a` exceeds `1` and
`prod_R * prod_S > 0`, so `prod_R * prod_S < 2`. Every factor of `prod_R` is at least `1`, so
`prod_S ≤ prod_R * prod_S < 2`. Finally `prod_S = (∏ (1 + p)) / ∏ p` in `ℚ` (all `p ∈ S` are primes), which gives
`∏ (1 + p) < 2 * ∏ p` in `ℕ`. (Inside the proof the set `S` is named `P`.)

Adapted from the proof of the sibling statement Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R2.H2 (PR 64051).
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2_H4_R2.H2 := by
  intro n _hn
  dsimp only
  intro _ha hrat
  set P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1) with hPdef
  set R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1) with hRdef
  set XR : ℚ := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) with hXR
  set XP : ℚ := ∏ p ∈ P, (1 + (p : ℚ)⁻¹) with hXP
  have hPpos : ∀ p ∈ P, (0 : ℚ) < p := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)
    exact_mod_cast hp'.pos
  have hR1 : (1 : ℚ) ≤ XR := by
    have h := Finset.prod_le_prod (s := R) (f := fun _ => (1 : ℚ))
      (g := fun q : ℕ => 1 + ((q : ℚ) ^ n.factorization q)⁻¹)
      (fun _ _ => zero_le_one) (fun (q : ℕ) _ => by
        have : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
        linarith)
    simpa using h
  have hXP0 : 0 < XP := by
    apply Finset.prod_pos
    intro p hp
    have := hPpos p hp
    positivity
  have he : (0 : ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hprod0 : 0 < XR * XP := by positivity
  have h1 : XR * XP < 2 := by nlinarith
  have h2 : XP < 2 := by nlinarith
  refine ⟨h1, h2, ?_⟩
  have hPpos' : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos hPpos
  have hsplit : XP = (∏ p ∈ P, ((1 + p : ℕ) : ℚ)) / ∏ p ∈ P, (p : ℚ) := by
    rw [hXP, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have := (hPpos p hp).ne'
    push_cast
    field_simp
    ring
  rw [hsplit, div_lt_iff₀ hPpos'] at h2
  have h3 : ((∏ p ∈ P, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ P, p : ℕ) : ℚ) := by
    push_cast at h2 ⊢
    linarith
  exact_mod_cast h3

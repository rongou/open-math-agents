import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R3

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4.R1.H3

Cauchy-Schwarz cherry counting on a dense bipartite graph `E ⊆ X ×ˢ Y` extracts at least
`(η ^ 2 / 4) * n ^ 2` ordered pairs of distinct left vertices each sharing at least
`(η ^ 2 / 4) * n` common neighbors in `Y`.
-/

open Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R2_H1_R3.H3 := by
  intro η hη
  refine ⟨η ^ 2 / 4, by positivity, Nat.ceil (2 / η ^ 2) + 1, ?_⟩
  intro n X Y E hN hX hY hE hEcard
  have hη2pos : (0 : ℝ) < η ^ 2 := sq_pos_of_pos hη
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hN
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one this)
  have h2_le : (2 : ℝ) ≤ η ^ 2 * (n : ℝ) := by
    have h1 : 2 / η ^ 2 ≤ (Nat.ceil (2 / η ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / η ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) hN
    have h3 : 2 / η ^ 2 ≤ (n : ℝ) := le_trans h1 h2
    have := (div_le_iff₀ hη2pos).mp h3
    linarith
  have hY_r : (Y.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hY
  have hE_ub : (E.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : E.card ≤ n * n :=
      (Finset.card_le_card hE).trans (by rw [Finset.card_product]; exact Nat.mul_le_mul hX hY)
    have hler : (E.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hler
    nlinarith
  let d : ℝ² → ℕ := fun t => (X.filter (fun x => (x, t) ∈ E)).card
  let deg2 : ℝ² × ℝ² → ℕ := fun c => (Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card
  have hsum_d : ∑ t ∈ Y, d t = E.card := by
    have h1 : E = (X ×ˢ Y).filter (· ∈ E) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun hp => ⟨Finset.mem_product.mp (hE hp), hp⟩, fun h => h.2⟩
    rw [h1, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [d, Finset.card_filter]
  have hsum_all : ∑ c ∈ X ×ˢ X, deg2 c = ∑ t ∈ Y, d t * d t := by
    simp only [deg2, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_product]
    simp only [d, Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    by_cases h1 : (x₁, t) ∈ E <;> by_cases h2 : (x₂, t) ∈ E <;> simp [h1, h2]
  have hsum_diag : ∑ c ∈ (X ×ˢ X).filter (fun c => ¬ c.1 ≠ c.2), deg2 c = E.card := by
    have hEq : (X ×ˢ X).filter (fun c => ¬ c.1 ≠ c.2) = X.image (fun x => (x, x)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, not_not, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
    rw [hEq, Finset.sum_image]
    · simp only [deg2, and_self, Finset.card_filter]
      rw [Finset.sum_comm]
      simpa only [d, Finset.card_filter] using hsum_d
    · intro a _ b _ hab
      exact (Prod.mk.inj hab).1
  let Off := (X ×ˢ X).filter (fun c => c.1 ≠ c.2)
  have hsum_off_nat : ∑ c ∈ Off, deg2 c + E.card = ∑ t ∈ Y, d t * d t := by
    rw [← hsum_diag, Finset.sum_filter_add_sum_filter_not, hsum_all]
  have hsum_off : (∑ c ∈ Off, (deg2 c : ℝ)) + (E.card : ℝ) = ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hsum_off_nat
    push_cast at h
    have hsq : ∑ t ∈ Y, (d t : ℝ) * (d t : ℝ) = ∑ t ∈ Y, (d t : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun t _ => by ring
    linarith
  have hcs : (∑ t ∈ Y, (d t : ℝ)) ^ 2 ≤ (Y.card : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
    have hnn : 0 ≤ ∑ t ∈ Y, ∑ s ∈ Y, ((d t : ℝ) - (d s : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ t ∈ Y, ∑ s ∈ Y, ((d t : ℝ) - (d s : ℝ)) ^ 2 =
        2 * ((Y.card : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 - (∑ t ∈ Y, (d t : ℝ)) ^ 2) := by
      have hsub : ∀ t s, ((d t : ℝ) - (d s : ℝ)) ^ 2 =
          (d t : ℝ) ^ 2 - 2 * ((d t : ℝ) * (d s : ℝ)) + (d s : ℝ) ^ 2 := fun t s => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hsum_d_r : ∑ t ∈ Y, (d t : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_d
  have hsq_lb : η ^ 2 * (n : ℝ) ^ 3 ≤ ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
    have h1 : (η * (n : ℝ) ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 := by
      calc (η * (n : ℝ) ^ 2) ^ 2 = (η * (n : ℝ) ^ 2) * (η * (n : ℝ) ^ 2) := sq _
        _ ≤ (E.card : ℝ) * (E.card : ℝ) := mul_le_mul hEcard hEcard (by positivity) (by positivity)
        _ = (E.card : ℝ) ^ 2 := (sq _).symm
    have h2 : (E.card : ℝ) ^ 2 ≤ (Y.card : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
      rwa [← hsum_d_r]
    have h3 : (Y.card : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 ≤ (n : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hY_r (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h4 : (n : ℝ) * (η ^ 2 * (n : ℝ) ^ 3) ≤ (n : ℝ) * ∑ t ∈ Y, (d t : ℝ) ^ 2 := by
      nlinarith
    exact le_of_mul_le_mul_left h4 hn_pos
  have hoff_lb : η ^ 2 / 2 * (n : ℝ) ^ 3 ≤ ∑ c ∈ Off, (deg2 c : ℝ) := by
    have hn2_le : (n : ℝ) ^ 2 ≤ η ^ 2 / 2 * (n : ℝ) ^ 3 := by
      have : 2 * (n : ℝ) ^ 2 ≤ (η ^ 2 * (n : ℝ)) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right h2_le (sq_nonneg _)
      linarith
    linarith
  let κ : ℝ := η ^ 2 / 4
  let Good := (X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ κ * (n : ℝ) ≤ (deg2 c : ℝ))
  let Bad := Off.filter (fun c => ¬ κ * (n : ℝ) ≤ (deg2 c : ℝ))
  have hGood_eq : Off.filter (fun c => κ * (n : ℝ) ≤ (deg2 c : ℝ)) = Good := by
    ext c
    simp [Off, Good, Finset.mem_filter, and_assoc]
  have hsplit : ∑ c ∈ Good, (deg2 c : ℝ) + ∑ c ∈ Bad, (deg2 c : ℝ) = ∑ c ∈ Off, (deg2 c : ℝ) := by
    rw [← hGood_eq]
    exact Finset.sum_filter_add_sum_filter_not Off (fun c => κ * (n : ℝ) ≤ (deg2 c : ℝ)) (fun c => (deg2 c : ℝ))
  have hGood_ub : ∑ c ∈ Good, (deg2 c : ℝ) ≤ (Good.card : ℝ) * (n : ℝ) := by
    calc ∑ c ∈ Good, (deg2 c : ℝ)
        ≤ ∑ _c ∈ Good, (n : ℝ) := Finset.sum_le_sum fun c _ => by
          have hle : deg2 c ≤ Y.card := Finset.card_filter_le _ _
          exact le_trans (by exact_mod_cast hle) hY_r
      _ = (Good.card : ℝ) * (n : ℝ) := by simp [nsmul_eq_mul]
  have hBad_ub : ∑ c ∈ Bad, (deg2 c : ℝ) ≤ κ * (n : ℝ) ^ 3 := by
    have h1 : ∑ c ∈ Bad, (deg2 c : ℝ) ≤ (Bad.card : ℝ) * (κ * (n : ℝ)) := by
      calc ∑ c ∈ Bad, (deg2 c : ℝ)
          ≤ ∑ _c ∈ Bad, (κ * (n : ℝ)) := Finset.sum_le_sum fun c hc => by
            have hlt : ¬ κ * (n : ℝ) ≤ (deg2 c : ℝ) := (Finset.mem_filter.mp hc).2
            linarith
        _ = (Bad.card : ℝ) * (κ * (n : ℝ)) := by simp [nsmul_eq_mul]
    have hBad_card : (Bad.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hsub : Bad ⊆ X ×ˢ X := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hle : Bad.card ≤ n * n :=
        (Finset.card_le_card hsub).trans (by rw [Finset.card_product]; exact Nat.mul_le_mul hX hX)
      have hler : (Bad.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hler
      nlinarith
    have hκn_nn : 0 ≤ κ * (n : ℝ) := by positivity
    calc ∑ c ∈ Bad, (deg2 c : ℝ)
        ≤ (Bad.card : ℝ) * (κ * (n : ℝ)) := h1
      _ ≤ (n : ℝ) ^ 2 * (κ * (n : ℝ)) := mul_le_mul_of_nonneg_right hBad_card hκn_nn
      _ = κ * (n : ℝ) ^ 3 := by ring
  have hfinal : (n : ℝ) * (κ * (n : ℝ) ^ 2) ≤ (n : ℝ) * (Good.card : ℝ) := by
    have h1 : (2 * κ) * (n : ℝ) ^ 3 ≤ ∑ c ∈ Off, (deg2 c : ℝ) := by
      have hκ2 : η ^ 2 / 2 = 2 * κ := by simp [κ]; ring
      rwa [← hκ2]
    have h2 : κ * (n : ℝ) ^ 3 ≤ (Good.card : ℝ) * (n : ℝ) := by linarith
    have h3 : (n : ℝ) * (κ * (n : ℝ) ^ 2) = κ * (n : ℝ) ^ 3 := by ring
    have h4 : (n : ℝ) * (Good.card : ℝ) = (Good.card : ℝ) * (n : ℝ) := by ring
    linarith
  exact le_of_mul_le_mul_left hfinal hn_pos

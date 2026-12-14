import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R2

open Filter Real
open scoped BigOperators

-- Average translates of the word projection. Letter zero contributes the origin
-- and letter i+1 contributes (i,1). Offsets range over a box of area at most
-- 4 k N squared when N is positive.
def H1 : Prop :=
  ∀ k N : ℕ, 3 ≤ k → 0 < N → ∀ G : Finset (ℕ × ℕ),
    G ⊆ (Finset.Icc 1 (k * N)).product (Finset.Icc 1 N) →
    ∃ (A : Finset (Fin N → Fin k)) (a b c e : ℕ),
      G.card * k ^ N ≤ 4 * k * N ^ 2 * A.card ∧
      ∀ w ∈ A, ∃ p ∈ G,
        p.1 + a = c + ∑ j, ((w j).val - 1) ∧
        p.2 + b = e + ∑ j, (if (w j).val = 0 then 0 else 1 : ℕ)

-- Quantitative density Hales-Jewett, in the projected form needed here.
-- Filling all wildcard positions with the same letter increases the two
-- statistics by the number of wildcards times the contribution of that letter.
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset (Fin N → Fin k),
      (k : ℝ) ^ N < 8 * k * A.card * log (N : ℝ) ^ 4 →
      ∃ u v d : ℕ, 0 < d ∧ ∀ t < k, ∃ w ∈ A,
        (∑ j, ((w j).val - 1)) = u + (t - 1) * d ∧
        (∑ j, (if (w j).val = 0 then 0 else 1 : ℕ)) = v + (if t = 0 then 0 else d)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2.H1 := by
  intro lift lines k hk hm
  filter_upwards [lines k hk hm, eventually_gt_atTop (0 : ℕ)] with N hlines hN
  intro G hbox hlarge
  obtain ⟨A, a, b, c, e, hcount, hmap⟩ := lift k N hk hN G hbox
  have hc : (G.card : ℝ) * (k : ℝ) ^ N ≤ 4 * k * (N : ℝ) ^ 2 * A.card := by
    exact_mod_cast hcount
  have hp : 0 < (k : ℝ) ^ N := pow_pos (by exact_mod_cast (by omega : 0 < k)) _
  have hpos : 0 < (N : ℝ) ^ 2 := pow_pos (by exact_mod_cast hN) _
  have hbound : (k : ℝ) ^ N < 8 * k * A.card * log (N : ℝ) ^ 4 := by
    apply lt_of_mul_lt_mul_left (a := (N : ℝ) ^ 2)
    · nlinarith only [mul_lt_mul_of_pos_right hlarge hp,
        mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2 * log (N : ℝ) ^ 4)]
    · positivity
  obtain ⟨u, v, d, hd, hw⟩ := hlines A hbound
  obtain ⟨w, hwA, hx, hy⟩ := hw 0 (by omega)
  obtain ⟨p, hpG, hpx, hpy⟩ := hmap w hwA
  simp [hx, hy] at hpx hpy
  refine ⟨p.1, p.2, d, hd, hpG, ?_⟩
  intro i hi
  obtain ⟨z, hzA, hzx, hzy⟩ := hw (i + 1) (by omega)
  obtain ⟨q, hqG, hqx, hqy⟩ := hmap z hzA
  simp [hzx, hzy] at hqx hqy
  have heq : (p.1 + i * d, p.2 + d) = q := Prod.ext (by dsimp; omega) (by dsimp; omega)
  exact heq.symm ▸ hqG

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3_H2_R2_H1_R2

import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H3_R1_H2_R1

-- Count the distinct least prime divisors of the eligible half-successors.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (((Finset.range (n + 1)).filter fun k =>
      (12 * k + 1).Prime ∧ (6 * k + 1) * (12 * k + 1) ^ 3 ∣ n).image
        (fun k => (6 * k + 1).minFac)).card ≤ A

-- For each prime divisor p of n, control cubed prime divisors in the
-- progression where p divides the half-successor.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ, p.Prime → p ∣ n →
    ((Finset.range (n + 1)).filter fun k =>
      (12 * k + 1).Prime ∧ (12 * k + 1) ^ 3 ∣ n ∧ p ∣ 6 * k + 1).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨D, hD⟩
  refine ⟨D * A, fun n hn => ?_⟩
  let s := (Finset.range (n + 1)).filter fun k =>
    (12 * k + 1).Prime ∧ (6 * k + 1) * (12 * k + 1) ^ 3 ∣ n
  let f := fun k : ℕ => (6 * k + 1).minFac
  change s.card ≤ D * A
  apply le_trans (Finset.card_le_mul_card_image_of_maps_to
    (t := s.image f) (fun k hk => Finset.mem_image_of_mem f hk) D ?_)
  · exact Nat.mul_le_mul_left D (hA n hn)
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, hprime, hdiv⟩ := Finset.mem_filter.mp hj
    have hjpos : j ≠ 0 := by
      rintro rfl
      simp at hprime
    have hfp : (f j).Prime := Nat.minFac_prime (by omega : 6 * j + 1 ≠ 1)
    have hfn : f j ∣ n := dvd_trans (Nat.minFac_dvd _) (dvd_trans (dvd_mul_right _ _) hdiv)
    apply le_trans (Finset.card_le_card ?_) (hD n hn (f j) hfp hfn)
    intro k hk
    obtain ⟨hks, heq⟩ := Finset.mem_filter.mp hk
    obtain ⟨hr, hq, hd⟩ := Finset.mem_filter.mp hks
    exact Finset.mem_filter.mpr ⟨hr, hq, dvd_trans (dvd_mul_left _ _) hd,
      heq ▸ Nat.minFac_dvd (6 * k + 1)⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H3_R1_H2_R1

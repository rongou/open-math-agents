import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2_H2_R1

open Finset

/-- Count the repeated odd prime divisors contributed by the product of the
shifted first-power components, allowing contributions from several factors. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ q ^ 2 ∣
      ∏ r ∈ n.primeFactors.filter (fun r => n.factorization r = 1), (1 + r))).card ≤ A

/-- Count higher-power bases exhibiting a Wieferich congruence at an odd
prime factor of the number that also divides the shifted component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun r => 2 ≤ n.factorization r ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∣ 1 + r ^ n.factorization r ∧
        r ^ (q - 1) ≡ 1 [MOD q ^ 2])).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A + B, ?_⟩
  intro n hn S g hS hinj hg
  let L := S.filter (fun r => n.factorization r = 1)
  let U := S.filter (fun r => n.factorization r ≠ 1)
  have low : L.card ≤ A := by
    have injL : Set.InjOn g (L : Set ℕ) :=
      fun _ hr _ hs he => hinj (mem_filter.mp hr).1 (mem_filter.mp hs).1 he
    rw [← card_image_of_injOn injL]
    apply le_trans (card_le_card ?_) (hA n hn)
    rintro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
    obtain ⟨hs, he⟩ := mem_filter.mp hr
    obtain ⟨hq, hodd, _, hd⟩ := hg r hs
    rw [he, pow_one] at hd
    exact mem_filter.mpr ⟨hq, hodd, hd.trans (dvd_prod_of_mem (fun i : ℕ => 1 + i)
      (mem_filter.mpr ⟨hS hs, he⟩))⟩
  have high : U.card ≤ B := by
    apply le_trans (card_le_card ?_) (hB n hn)
    intro r hr
    obtain ⟨hs, he⟩ := mem_filter.mp hr
    obtain ⟨hq, hodd, hnd, hd⟩ := hg r hs
    have hpos := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors (hS hs))
      hn.2.ne' (Nat.dvd_of_mem_primeFactors (hS hs))
    have hw := OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1.exponent_or_wieferich
      (Nat.prime_of_mem_primeFactors hq) hodd hpos.ne' hd
    exact mem_filter.mpr ⟨hS hs, by omega, g r, hq, hodd,
      (dvd_pow_self (g r) (by decide : 2 ≠ 0)).trans hd, hw.resolve_left hnd⟩
  have cover : S ⊆ L ∪ U := by
    intro r hr
    by_cases he : n.factorization r = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hr, he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr, he⟩)
  exact (card_le_card cover).trans ((card_union_le L U).trans (Nat.add_le_add low high))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R2_H2_R1

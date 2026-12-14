import OMAReductions.R_Erdos672_erdos_672_R1
open Finset

/-!
The progression n, n + d, ..., n + (k - 1) d is a k-element set (d ≥ 1) which is an arithmetic
progression of length k with product q ^ p, contradicting Erdos672With k p; and p > 1.
-/

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1.H1 := by
  rintro ⟨k, p, n, d, q, hk, hp, hn, hd, hgcd, hprod⟩
  refine ⟨k, hk, p, hp.one_lt, fun hW => ?_⟩
  have hinj : Function.Injective (fun i : ℕ => n + i * d) := by
    intro i j hij
    simp only at hij
    have hmul : i * d = j * d := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hcard : ((range k).image (fun i : ℕ => n + i * d)).card = k := by
    rw [card_image_of_injective _ hinj, card_range]
  refine hW ((range k).image (fun i : ℕ => n + i * d)) hcard n (by omega) d (by omega) hgcd
    ⟨?_, ?_⟩ q ?_
  · show (((range k).image (fun i : ℕ => n + i * d) : Finset ℕ) : Set ℕ).encard = (k : ℕ∞)
    rw [Set.encard_coe_eq_coe_finsetCard, hcard]
  · ext x
    simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio, Set.mem_ofPred_eq,
      smul_eq_mul, Nat.cast_lt, exists_prop]
  · rw [prod_image (fun a _ b _ hab => hinj hab)]
    exact hprod

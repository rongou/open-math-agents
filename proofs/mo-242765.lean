import OMAStatements.S_mo_242765
open Finset

open Polynomial

namespace OMA.S_mo_242765

lemma sum_shift (n k : ℕ) :
    ∑ S ∈ ((range n).map ⟨Nat.succ, Nat.succ_injective⟩).powersetCard k, (X : ℤ[X]) ^ (∑ i ∈ S, i)
      = X ^ k * ∑ S ∈ (range n).powersetCard k, (X : ℤ[X]) ^ (∑ i ∈ S, i) := by
  rw [powersetCard_map, sum_map, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hc := (mem_powersetCard.1 hT).2
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, sum_map, Function.Embedding.coeFn_mk]
  rw [sum_congr rfl (fun x _ => Nat.succ_eq_add_one x), sum_add_distrib, sum_const, hc,
    smul_eq_mul, mul_one, pow_add, mul_comm]

theorem main_proof : ∀ n k : ℕ,
    ∑ S ∈ (range n).powersetCard k, (X : ℤ[X]) ^ (∑ i ∈ S, i) =
      X ^ (k.choose 2) * gauss n k := by
  intro n
  induction n with
  | zero =>
    intro k
    rcases k with _ | k
    · simp [gauss]
    · rw [powersetCard_eq_empty.2 (by simp)]; simp [gauss]
  | succ n ih =>
    intro k
    rcases k with _ | k
    · simp [gauss]
    · rw [range_add_one', powersetCard_succ_insert (by simp)]
      rw [sum_union]
      · rw [sum_shift, ih (k + 1), sum_image]
        · have h0 : ∀ x ∈ powersetCard k (map ⟨Nat.succ, Nat.succ_injective⟩ (range n)),
              (X : ℤ[X]) ^ (∑ i ∈ insert 0 x, i) = X ^ (∑ i ∈ x, i) := by
            intro x hx
            have : (0:ℕ) ∉ x := by
              intro h0; have := (mem_powersetCard.1 hx).1 h0; simp at this
            rw [sum_insert this, zero_add]
          rw [sum_congr rfl h0, sum_shift, ih k]
          simp only [gauss, Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_eq_add_one]
          ring
        · intro x hx y hy hxy
          have hx0 : (0:ℕ) ∉ x := by
            intro h0; have := (mem_powersetCard.1 hx).1 h0; simp at this
          have hy0 : (0:ℕ) ∉ y := by
            intro h0; have := (mem_powersetCard.1 hy).1 h0; simp at this
          rw [← erase_insert hx0, ← erase_insert hy0, hxy]
      · rw [disjoint_left]
        intro S hS hS2
        obtain ⟨x, -, rfl⟩ := mem_image.1 hS2
        have := (mem_powersetCard.1 hS).1 (mem_insert_self 0 x)
        simp at this
end OMA.S_mo_242765

theorem OMA.solution : type_of% @OMA.S_mo_242765.main := OMA.S_mo_242765.main_proof


import OMAReductions.R_mse_5150281_R1

-- Source: reductions/mse-5150281.R1.lean
/-! Cancel overlaps in positive equal-power sums and track both admissible support types. -/

namespace OMA.R_mse_5150281_R1_H2_R1

open Finset

private theorem member_pos {A : Finset ℕ} (h0 : 0 ∉ A) {a : ℕ} (ha : a ∈ A) :
    0 < (a : ℤ) := by
  have h : a ≠ 0 := fun eq => h0 (eq ▸ ha)
  exact_mod_cast Nat.pos_of_ne_zero h

private theorem signed_support {p : ℕ} (hp : Odd p) (A B : Finset ℕ)
    (hA : 0 ∉ A) (hB : 0 ∉ B) (same : ∑ a ∈ A, a ^ p = ∑ b ∈ B, b ^ p) :
    ∃ S : Finset ℤ, 0 ∉ S ∧ (∑ x ∈ S, x ^ p) = 0 ∧
      S.card = (A \ B).card + (B \ A).card ∧
      (1 ∈ A \ B → 1 ∈ S) ∧ (1 ∉ B \ A → -1 ∉ S) := by
  let positive : ℕ ↪ ℤ := ⟨fun a => (a : ℤ), fun a b h => by
    change (a : ℤ) = (b : ℤ) at h
    omega⟩
  let negative : ℕ ↪ ℤ := ⟨fun a => -(a : ℤ), fun a b h => by
    change -(a : ℤ) = -(b : ℤ) at h
    omega⟩
  let L := (A \ B).map positive
  let R := (B \ A).map negative
  have lpos {x : ℤ} (hx : x ∈ L) : 0 < x := by
    obtain ⟨a, ha, he⟩ := mem_map.mp hx
    change (a : ℤ) = x at he
    rw [← he]
    exact member_pos hA (mem_sdiff.mp ha).1
  have rneg {x : ℤ} (hx : x ∈ R) : x < 0 := by
    obtain ⟨b, hb, he⟩ := mem_map.mp hx
    change -(b : ℤ) = x at he
    rw [← he]
    exact neg_lt_zero.mpr (member_pos hB (mem_sdiff.mp hb).1)
  have apart : Disjoint L R := by
    rw [disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (lpos hx).le) (rneg hy)
  let S := L.disjUnion R apart
  refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
  · intro hz
    rcases mem_disjUnion.mp hz with hl | hr
    · exact (lt_irrefl (0 : ℤ)) (lpos hl)
    · exact (lt_irrefl (0 : ℤ)) (rneg hr)
  · have both : (∑ a ∈ A, (a : ℤ) ^ p) = ∑ b ∈ B, (b : ℤ) ^ p := by
      simpa only [Nat.cast_sum, Nat.cast_pow] using congrArg (fun a : ℕ => (a : ℤ)) same
    have left : (∑ a ∈ A, (a : ℤ) ^ p) =
        (∑ a ∈ A \ B, (a : ℤ) ^ p) + ∑ a ∈ A ∩ B, (a : ℤ) ^ p := by
      rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
    have right : (∑ b ∈ B, (b : ℤ) ^ p) =
        (∑ b ∈ B \ A, (b : ℤ) ^ p) + ∑ b ∈ A ∩ B, (b : ℤ) ^ p := by
      rw [inter_comm A B, ← sum_union (disjoint_sdiff_inter B A), sdiff_union_inter]
    rw [left, right] at both
    change (∑ x ∈ L.disjUnion R apart, x ^ p) = 0
    rw [sum_disjUnion]
    simp only [L, R, sum_map]
    change (∑ a ∈ A \ B, (a : ℤ) ^ p) + (∑ b ∈ B \ A, (-(b : ℤ)) ^ p) = 0
    simp only [hp.neg_pow, sum_neg_distrib]
    linarith only [both]
  · simp only [S, card_disjUnion, L, R, card_map]
  · intro h
    exact mem_disjUnion.mpr (Or.inl (mem_map.mpr ⟨1, h, rfl⟩))
  · intro h hn
    rcases mem_disjUnion.mp hn with hl | hr
    · have := lpos hl
      omega
    · obtain ⟨b, hb, he⟩ := mem_map.mp hr
      change -(b : ℤ) = -1 at he
      have eq : b = 1 := by omega
      exact h (eq ▸ hb)

/-- The case where three divides twice the exponent plus one. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → 7 < p → p % 3 = 1 →
  ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧
    (∑ a ∈ A, a ^ p) = (∑ b ∈ B, b ^ p) ∧
    let count := (A \ B).card + (B \ A).card
    ((Odd count ∧ count ≤ p) ∨
      (Even count ∧ count ≤ p + 1 ∧ 1 ∈ A \ B ∧ 1 ∉ B \ A))

/-- Composite twice-the-exponent-plus-one without the factor three. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → 7 < p → p % 3 = 2 → ¬ (2 * p + 1).Prime →
  ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧
    (∑ a ∈ A, a ^ p) = (∑ b ∈ B, b ^ p) ∧
    let count := (A \ B).card + (B \ A).card
    ((Odd count ∧ count ≤ p) ∨
      (Even count ∧ count ≤ p + 1 ∧ 1 ∈ A \ B ∧ 1 ∉ B \ A))

theorem main : H1 → H2 → OMA.R_mse_5150281_R1.H2 := by
  intro three other p hp odd large composite
  have cert : ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧
      (∑ a ∈ A, a ^ p) = (∑ b ∈ B, b ^ p) ∧
      let count := (A \ B).card + (B \ A).card
      ((Odd count ∧ count ≤ p) ∨
        (Even count ∧ count ≤ p + 1 ∧ 1 ∈ A \ B ∧ 1 ∉ B \ A)) := by
    by_cases residue : p % 3 = 1
    · exact three p hp odd large residue
    · have nonzero : p % 3 ≠ 0 := by
        intro h
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
        rcases (Nat.dvd_prime hp).mp hd with h1 | h2 <;> omega
      have below := Nat.mod_lt p (by decide : 0 < 3)
      exact other p hp odd large (by omega) composite
  obtain ⟨A, B, hA, hB, eq, bounded⟩ := cert
  obtain ⟨S, h0, hsum, size, includes, omits⟩ := signed_support odd A B hA hB eq
  refine ⟨S, h0, hsum, ?_⟩
  rw [size]
  rcases bounded with left | ⟨parity, bound, pos, neg⟩
  · exact Or.inl left
  · exact Or.inr ⟨parity, bound, includes pos, omits neg⟩

end OMA.R_mse_5150281_R1_H2_R1

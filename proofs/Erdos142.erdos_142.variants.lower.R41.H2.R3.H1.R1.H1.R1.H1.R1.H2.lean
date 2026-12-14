import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H2.R3.H1.R1.H1.R1.H1.R1
-- Credit: @MatEE404
-- H2 := for the tail B = {x in A : q <= x}, the residue-class counts c r = #{i in [1, N/q] : r + q i in A}
-- sum to |B|, and their squares sum to the number of pairs in B x B with equal residues mod q.
-- Proof: for r < q, i -> r + q i is a bijection onto {x in B : x mod q = r}; then fibre B and
-- the pair set by residue.

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro N q A hq hA B F c
  have hfib : ∀ r ∈ range q, ((Icc 1 (N / q)).filter fun i => r + q * i ∈ A).card
      = (B.filter fun x => x % q = r).card := by
    intro r hr
    have hrq : r < q := mem_range.mp hr
    apply Finset.card_bij (fun i _ => r + q * i)
    · intro i hi
      simp only [mem_filter, mem_Icc, B] at hi ⊢
      have h1 := Nat.mul_le_mul_left q hi.1.1
      refine ⟨⟨hi.2, by omega⟩, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrq]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hq (by omega)
    · intro x hx
      simp only [mem_filter, B] at hx
      obtain ⟨⟨hxA, hqx⟩, hxr⟩ := hx
      have hxN := (mem_Icc.mp (hA hxA)).2
      have hmd := Nat.mod_add_div x q
      refine ⟨x / q, ?_, ?_⟩
      · simp only [mem_filter, mem_Icc]
        refine ⟨⟨Nat.div_pos hqx hq, Nat.div_le_div_right hxN⟩, ?_⟩
        rw [← hxr, hmd]
        exact hxA
      · omega
  have hc : ∀ r ∈ range q, c (r, q) = ((B.filter fun x => x % q = r).card : ℝ) := by
    intro r hr
    simp only [c]
    rw [← hfib r hr]
  have hF : ∀ f : ℕ × ℕ → ℝ, ∑ p ∈ F, f p = ∑ r ∈ range q, f (r, q) := by
    intro f
    simp only [F]
    rw [sum_product]
    simp
  have hcardB : (B.card : ℝ) = ∑ r ∈ range q, ((B.filter fun x => x % q = r).card : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun x => x % q) (t := range q)
      (fun x _ => mem_range.mpr (Nat.mod_lt x hq))]
    push_cast
    rfl
  have hpairs : ((B ×ˢ B).filter fun xy => xy.1 % q = xy.2 % q).card
      = ∑ r ∈ range q, (B.filter fun x => x % q = r).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun xy : ℕ × ℕ => xy.1 % q) (t := range q)
      (fun xy _ => mem_range.mpr (Nat.mod_lt _ hq))]
    apply sum_congr rfl
    intro r _
    rw [sq, ← card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hr⟩
      exact ⟨⟨hx, hr⟩, ⟨hy, hxy.symm.trans hr⟩⟩
    · rintro ⟨⟨hx, hr⟩, ⟨hy, hr'⟩⟩
      exact ⟨⟨⟨hx, hy⟩, hr.trans hr'.symm⟩, hr⟩
  refine ⟨?_, ?_⟩
  · rw [hF, hcardB]
    exact sum_congr rfl hc
  · rw [hF, hpairs]
    push_cast
    exact sum_congr rfl fun r hr => by rw [hc r hr]

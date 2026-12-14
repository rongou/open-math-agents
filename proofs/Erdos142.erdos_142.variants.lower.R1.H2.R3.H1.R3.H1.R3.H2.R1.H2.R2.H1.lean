import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R2

open Erdos142

namespace OMA.Sol142

lemma maxCard_le (k N : ℕ) : Set.IsAPOfLengthFree.maxCard k N ≤ N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, _, rfl⟩
  simpa using Finset.card_le_card hS

lemma card_le_maxCard (k N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    simpa using Finset.card_le_card hT
  · exact ⟨S, hS, hf, rfl⟩

lemma translate (S T : Set ℕ) (c k : ℕ) (hk : 1 < k) (hf : S.IsAPOfLengthFree k)
    (hT : ∀ y ∈ T, y + c ∈ S) : T.IsAPOfLengthFree k := by
  intro t ht ⟨a, d, hcard, heq⟩
  exfalso
  have h := hf ((· + c) '' t) (by rintro _ ⟨y, hy, rfl⟩; exact hT y (ht hy)) ⟨a + c, d, ?_, ?_⟩
  · have : ((k : ℕ∞)) ≤ 1 := h
    norm_cast at this
    omega
  · rw [ENat.card_image_of_injective _ _ (add_left_injective c)]
    exact hcard
  · rw [heq]
    ext x
    constructor
    · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, (add_right_comm a (n • d) c).symm⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨a + n • d, ⟨n, hn, rfl⟩, add_right_comm a (n • d) c⟩

end OMA.Sol142

open OMA.Sol142 in
theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R3_H2_R1_H2_R2.H1 := by
  refine ⟨fun N => maxCard_le 4 N, fun q N hN => ?_⟩
  show Set.IsAPOfLengthFree.maxCard 4 (q * N) ≤ q * Set.IsAPOfLengthFree.maxCard 4 N
  conv_lhs => unfold Set.IsAPOfLengthFree.maxCard
  apply csSup_le'
  rintro _ ⟨S, hS, hf, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (x - 1) / N) (t := Finset.range q)]
  · calc ∑ j ∈ Finset.range q, (S.filter (fun x => (x - 1) / N = j)).card
          ≤ ∑ j ∈ Finset.range q, Set.IsAPOfLengthFree.maxCard 4 N := by
            apply Finset.sum_le_sum
            intro j _
            set F := S.filter (fun x => (x - 1) / N = j) with hFdef
            have hF : ∀ x ∈ F, N * j + 1 ≤ x ∧ x ≤ N * j + N := by
              intro x hx
              obtain ⟨hxS, hxj⟩ := Finset.mem_filter.1 hx
              have hx1 := (Finset.mem_Icc.1 (hS hxS)).1
              have h1 : N * j ≤ x - 1 := by rw [← hxj]; exact Nat.mul_div_le (x - 1) N
              have h2 : x - 1 < N * (j + 1) := by rw [← hxj]; exact Nat.lt_mul_div_succ (x - 1) hN
              rw [mul_add, mul_one] at h2
              generalize N * j = M at *
              omega
            rw [← Finset.card_image_of_injOn (f := fun x => x - N * j) (s := F) ?inj]
            · apply card_le_maxCard
              · intro y hy
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
                have := hF x hx
                rw [Finset.mem_Icc]
                generalize N * j = M at *
                omega
              · apply translate (S : Set ℕ) _ (N * j) 4 (by norm_num) hf
                intro y hy
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
                have := hF x hx
                have e : x - N * j + N * j = x := by generalize N * j = M at *; omega
                rw [e]
                exact Finset.mem_coe.2 (Finset.mem_filter.1 hx).1
            · intro x hx y hy hxy
              have h1 := hF x (Finset.mem_coe.1 hx)
              have h2 := hF y (Finset.mem_coe.1 hy)
              have h3 : x - N * j = y - N * j := hxy
              generalize N * j = M at *
              omega
      _ = q * Set.IsAPOfLengthFree.maxCard 4 N := by simp
  · intro x hx
    have := Finset.mem_Icc.1 (hS hx)
    rw [Finset.mem_coe, Finset.mem_range] at *
    apply Nat.div_lt_of_lt_mul
    rw [mul_comm]
    omega

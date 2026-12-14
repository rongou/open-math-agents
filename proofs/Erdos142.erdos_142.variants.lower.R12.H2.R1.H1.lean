import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1
import Mathlib
open Finset Nat Set

/-!
# Step H1: `r k N · |S| ≤ 2N · maxAPFreeCard k S` for `S ⊆ {1, …, N}` (averaging over translates)

Let `B ⊆ {1, …, N}` be `k`-AP-free with `|B| = r k N`. Sort the pairs `(s, b) ∈ S × B` by `t = s + N - b`, which
lies in `{1, …, 2N - 1}`. For a fixed `t` the pair is determined by `s`, and the set `C_t` of those `s` is a
subset of `S` that is a translate of a subset of `B`, so it is `k`-AP-free and `|C_t| ≤ maxAPFreeCard k S`. Summing
over the at most `2N` values of `t` gives `|S| |B| ≤ 2N · maxAPFreeCard k S`. For `k ≤ 1` every set is free.

The lemmas from `isAPOfLengthFree_iff` to `r_le` are copied from this fleet's own Szemerédi file (pull request
#59823, part 21, lanes `rm-ideas` and `rm-sz`). The rest was written by this fleet (lane e142-fresh-c) from the
statement.
-/

namespace E142Trans

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show encard _ = _
        rw [encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj,
          card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- The set of cardinalities whose supremum defines `Erdos142.r k N`. -/
lemma mem_cards {k N x : ℕ} :
    x ∈ {card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = x := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩

lemma cards_bddAbove (k N : ℕ) : BddAbove
    {card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨S, hS, -, rfl⟩ := mem_cards.1 hx
  simpa using Finset.card_le_card hS

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h := hAP.card
  rw [subset_empty_iff.mp ht] at h
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) :
    {card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
  ⟨0, mem_cards.2 ⟨∅, by simp, by simpa using empty_free k, by simp⟩⟩

/-- Any admissible set is a lower bound witness for `r k N`. -/
lemma card_le_r {k N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N :=
  le_csSup (cards_bddAbove k N) (mem_cards.2 ⟨S, hS, hf, rfl⟩)

/-- The supremum defining `r k N` is attained. -/
lemma exists_card_eq_r (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k N :=
  mem_cards.1 (sSup_mem (cards_nonempty k N) (cards_bddAbove k N))

/-- Trivial upper bound: `r k N ≤ N`. -/
lemma r_le (k N : ℕ) : Erdos142.r k N ≤ N := by
  obtain ⟨S, hS, -, hc⟩ := exists_card_eq_r k N
  rw [← hc]
  simpa using Finset.card_le_card hS


lemma free_of_lt_two {k : ℕ} (hk : k < 2) (S : Set ℕ) : S.IsAPOfLengthFree k := by
  interval_cases k
  · simpa using isAPOfLengthFree_zero S
  · simpa using isAPOfLengthFree_one S

lemma card_le_max {k : ℕ} {S C : Finset ℕ} (hC : C ⊆ S) (hfree : (C : Set ℕ).IsAPOfLengthFree k) :
    C.card ≤ maxAPFreeCard k S := by
  classical
  unfold maxAPFreeCard
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hC, hfree⟩)

theorem main : ∀ k N : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    Erdos142.r k N * S.card ≤ 2 * N * maxAPFreeCard k S := by
  intro k N S hS
  rcases lt_or_ge k 2 with hk | hk
  · have h1 : S.card ≤ maxAPFreeCard k S :=
      card_le_max (Finset.Subset.refl S) (free_of_lt_two hk _)
    have h2 := r_le k N
    calc Erdos142.r k N * S.card ≤ N * Finset.maxAPFreeCard k S := Nat.mul_le_mul h2 h1
      _ ≤ 2 * N * maxAPFreeCard k S := by
          have := zero_le (N * maxAPFreeCard k S)
          nlinarith
  · obtain ⟨B, hB, hBfree, hBcard⟩ := exists_card_eq_r k N
    rw [isAPOfLengthFree_iff hk] at hBfree
    have hfib : ∀ t ∈ range (2 * N),
        ((S ×ˢ B).filter (fun x => x.1 + N - x.2 = t)).card ≤ maxAPFreeCard k S := by
      intro t _
      have hCfree : ((S.filter (fun s => ∃ b ∈ B, s + N = b + t) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
        rw [isAPOfLengthFree_iff hk]
        intro a d hd hall
        have h0 := hall 0 (by omega)
        simp only [zero_mul, add_zero, coe_filter, mem_ofPred_eq] at h0
        obtain ⟨-, b0, hb0, e0⟩ := h0
        apply hBfree b0 d hd
        intro i hi
        have hi' := hall i hi
        simp only [coe_filter, mem_ofPred_eq] at hi'
        obtain ⟨-, bi, hbi, ei⟩ := hi'
        have e : b0 + i * d = bi := by omega
        rw [e]
        exact mem_coe.2 hbi
      refine le_trans ?_ (card_le_max (filter_subset _ S) hCfree)
      refine card_le_card_of_injOn Prod.fst ?_ ?_
      · intro x hx
        obtain ⟨hmem, hxt⟩ := mem_filter.1 (mem_coe.1 hx)
        obtain ⟨hxS, hxB⟩ := mem_product.1 hmem
        have hb := mem_Icc.1 (hB hxB)
        refine mem_coe.2 (mem_filter.2 ⟨hxS, x.2, hxB, ?_⟩)
        omega
      · intro x hx y hy hxy
        obtain ⟨hmx, hx2⟩ := mem_filter.1 (mem_coe.1 hx)
        obtain ⟨hmy, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
        have hbx := mem_Icc.1 (hB (mem_product.1 hmx).2)
        have hby := mem_Icc.1 (hB (mem_product.1 hmy).2)
        have h1 : x.1 = y.1 := hxy
        refine Prod.ext h1 ?_
        omega
    have hmaps : ∀ x ∈ S ×ˢ B, x.1 + N - x.2 ∈ range (2 * N) := by
      intro x hx
      obtain ⟨hxS, hxB⟩ := mem_product.1 hx
      have hs := mem_Icc.1 (hS hxS)
      have hb := mem_Icc.1 (hB hxB)
      rw [Finset.mem_range]
      omega
    have hcount := card_eq_sum_card_fiberwise hmaps
    rw [card_product] at hcount
    calc Erdos142.r k N * S.card = S.card * B.card := by rw [hBcard, mul_comm]
      _ = ∑ t ∈ range (2 * N), ((S ×ˢ B).filter (fun x => x.1 + N - x.2 = t)).card := hcount
      _ ≤ ∑ _t ∈ range (2 * N), maxAPFreeCard k S := sum_le_sum hfib
      _ = 2 * N * maxAPFreeCard k S := by simp

end E142Trans

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1.H1 :=
  E142Trans.main

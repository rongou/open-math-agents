import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Erdős 1020, middle range at `r ≥ 5`: the bucket–Chebyshev star theorem 5A

The parent step `H2` asks for the Erdős Matching Conjecture bound in the strict middle range
`r k < n < (2 k - 1) r - k + 1` for `r ≥ 5`, `k ≥ 3` and `(r, k) ≠ (5, 3)`.

Theorem 5A, proved here with no hypothesis: for every `r ≥ 3` and every `s ≥ 1`, if
`2 s + 3 (r - 1) s + 4 (r - 1) ≤ 2 n`, then `f n r (s + 1) = C(n, r) - C(n - s, r)`.

With `s = k - 1` the threshold is about `1.5 r k + 2 r`. It is below Frankl's threshold
`(2 k - 1) r - k + 1` for every `r ≥ 3` and `k ≥ 3`. The part of the middle range below it is
split into three hypotheses:

* `H1`: `k = 3`, `r ≥ 6`, `3 r < n < 5 r - 3`;
* `H2`: `k = 4`, `r ≥ 5`, `4 r < n`, `2 n < 13 r - 7`;
* `H3`: `k ≥ 5`, `r ≥ 5`, `r k < n`, `2 n < 2 (k - 1) + 3 (r - 1) (k - 1) + 4 (r - 1)`.

Method. Shift the family. Split it by its trace on the first `s + 1` vertices. The links of
the head vertices form a nested family of rank `r - 1`. A bucket–matching argument, averaged
over all permutations of the tail and closed by Chebyshev's sum inequality, bounds the nested
links by the star bound at rank `r - 1`. A sharp shadow bound controls the edges that miss the
head. The induction on the rank starts at `r = 2` with the Erdős–Gallai star bound
(`5 s + 3 ≤ 2 y`). A binomial ratio bound, proved with polynomial positivity certificates,
closes each step.

The shifting, permutation-counting and lower-bound lemmas in `Support` are copied from the
merged reduction `Erdos1020.erdos_1020.R2` (credited there to @aptimass, @Mapika and others),
so that this file imports only its parent and Mathlib.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace Support.Shifting

open Finset UV FinsetFamily

section General

variable {α : Type*} [DecidableEq α]

theorem swap_map_of_mem_notMem (i j : α) (B : Finset α) (hi : i ∈ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {j}) \ {i} := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap, mem_sdiff, mem_union, mem_singleton]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hj]
  · subst h2; simp [hi, Ne.symm hij]
  · simp [h1, h2]

theorem swap_map_of_notMem_mem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∈ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {i}) \ {j} := by
  rw [Equiv.swap_comm]
  exact swap_map_of_mem_notMem j i B hj hi

theorem swap_map_of_notMem_notMem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = B := by
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hi, hj]
  · subst h2; simp [hi, hj]
  · rfl

theorem matching_image (M : Finset (Finset α)) (hMd : (M : Set (Finset α)).Pairwise Disjoint)
    (τ : Equiv.Perm α) :
    ((M.image (fun B => B.map τ.toEmbedding) : Finset (Finset α)) : Set (Finset α)).Pairwise
      Disjoint := by
  rw [coe_image]
  rintro x ⟨B, hB, rfl⟩ y ⟨C, hC, rfl⟩ hxy
  rw [disjoint_map]
  exact hMd hB hC (fun h => hxy (by rw [h]))

/-- The (i, j)-shift does not create a k-matching. -/
theorem nomatch_compression (i j : α) (_hij : i ≠ j) (F : Finset (Finset α)) (k : ℕ)
    (hF : ¬ F.HasHypergraphMatching k) : ¬ (𝓒 {i} {j} F).HasHypergraphMatching k := by
  rintro ⟨M, hMC, hMc, hMd⟩
  by_cases hN : ∀ B ∈ M, B ∈ F
  · exact hF ⟨M, hN, hMc, hMd⟩
  push Not at hN
  obtain ⟨B0, hB0M, hB0F⟩ := hN
  have hB0C := hMC hB0M
  have hiB0 : i ∈ B0 := singleton_subset_iff.mp (le_of_mem_compression_of_notMem hB0C hB0F)
  have hjB0 : j ∉ B0 := disjoint_singleton_left.mp (disjoint_of_mem_compression_of_notMem hB0C hB0F)
  set τ := Equiv.swap i j
  have hτ : ∀ B ∈ M, B.map τ.toEmbedding ∈ F := by
    intro B hB
    by_cases hBB0 : B = B0
    · subst hBB0
      rw [swap_map_of_mem_notMem i j B hiB0 hjB0]
      have := sup_sdiff_mem_of_mem_compression_of_notMem hB0C hB0F
      simpa using this
    have hdis : Disjoint B B0 := hMd hB hB0M hBB0
    have hiB : i ∉ B := fun h => disjoint_left.mp hdis h hiB0
    by_cases hjB : j ∈ B
    · rw [swap_map_of_notMem_mem i j B hiB hjB]
      have := sup_sdiff_mem_of_mem_compression (hMC hB) (singleton_subset_iff.mpr hjB)
        (disjoint_singleton_left.mpr hiB)
      simpa using this
    · rw [swap_map_of_notMem_notMem i j B hiB hjB]
      by_contra hBF
      exact hiB (singleton_subset_iff.mp (le_of_mem_compression_of_notMem (hMC hB) hBF))
  apply hF
  refine ⟨M.image (fun B => B.map τ.toEmbedding), ?_, ?_, matching_image M hMd τ⟩
  · intro x hx
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hx
    exact hτ B hB
  · rw [card_image_of_injective _ (map_injective τ.toEmbedding), hMc]

end General

section FinN

variable {n : ℕ}

/-- total weight of a family on Fin n -/
theorem weight_compress (i j : Fin n) (A : Finset (Fin n)) (hi : i ∉ A) (hj : j ∈ A) :
    (∑ x ∈ (A ∪ {i}) \ {j}, (x : ℕ)) + (j : ℕ) = (∑ x ∈ A, (x : ℕ)) + (i : ℕ) := by
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have hset : (A ∪ {i}) \ {j} = insert i (A.erase j) := by
    ext x
    simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl h1
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨Or.inr h, h ▸ hij⟩
      · exact ⟨Or.inl h2, h1⟩
  rw [hset, sum_insert (fun h => hi (mem_of_mem_erase h))]
  have := sum_erase_add A (fun x : Fin n => (x : ℕ)) hj
  omega

theorem weight_lt (i j : Fin n) (hij : i < j) (F : Finset (Finset (Fin n)))
    (hne : 𝓒 {i} {j} F ≠ F) :
    ∑ A ∈ 𝓒 {i} {j} F, ∑ x ∈ A, (x : ℕ) < ∑ A ∈ F, ∑ x ∈ A, (x : ℕ) := by
  set D := F.filter (fun a => compress {i} {j} a ∉ F) with hD
  set K := F.filter (fun a => compress {i} {j} a ∈ F) with hK
  have hC : 𝓒 {i} {j} F = K ∪ D.image (compress {i} {j}) := by
    rw [compression, filter_image]
  have hDne : D.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hDe
    apply hne
    rw [hC, hDe, image_empty, union_empty, hK]
    apply filter_true_of_mem
    intro a ha
    by_contra hca
    have : a ∈ D := mem_filter.mpr ⟨ha, hca⟩
    rw [hDe] at this
    simp at this
  have hdisj : Disjoint K (D.image (compress {i} {j})) := by
    rw [disjoint_left]
    intro a haK haD
    obtain ⟨b, hb, rfl⟩ := mem_image.mp haD
    exact (mem_filter.mp hb).2 (mem_filter.mp haK).1
  have hinj : Set.InjOn (compress {i} {j}) (D : Set (Finset (Fin n))) := compress_injOn
  rw [hC, sum_union hdisj, sum_image hinj]
  rw [← sum_filter_add_sum_filter_not F (fun a => compress {i} {j} a ∈ F)]
  apply Nat.add_lt_add_left
  apply sum_lt_sum_of_nonempty hDne
  intro A hA
  have hAF := (mem_filter.mp hA).1
  have hcA := (mem_filter.mp hA).2
  unfold compress at hcA ⊢
  split_ifs with h
  · have hiA : i ∉ A := disjoint_singleton_left.mp h.1
    have hjA : j ∈ A := singleton_subset_iff.mp h.2
    have := weight_compress i j A hiA hjA
    have hlt : (i : ℕ) < (j : ℕ) := hij
    simp only [sup_eq_union] at this ⊢
    omega
  · rw [if_neg h] at hcA
    exact absurd hAF hcA

theorem exists_shifted_aux (r k : ℕ) : ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)),
    ∑ A ∈ F, ∑ x ∈ A, (x : ℕ) = w → (∀ e ∈ F, e.card = r) → ¬ F.HasHypergraphMatching k →
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro F hw hF hM
    by_cases hs : ∀ i j : Fin n, i < j → 𝓒 {i} {j} F = F
    · exact ⟨F, rfl, hF, hM, hs⟩
    push Not at hs
    obtain ⟨i, j, hij, hne⟩ := hs
    have hlt := weight_lt i j hij F hne
    have hF' : ∀ e ∈ 𝓒 {i} {j} F, e.card = r := by
      have hsz : (F : Set (Finset (Fin n))).Sized r := fun e he => hF e he
      have := hsz.uvCompression (u := {i}) (v := {j}) (by simp)
      exact fun e he => this he
    obtain ⟨G, hGc, hG⟩ := ih _ (hw ▸ hlt) (𝓒 {i} {j} F) rfl hF'
      (nomatch_compression i j (ne_of_lt hij) F k hM)
    exact ⟨G, by rw [hGc, card_compression], hG⟩

/-- Every r-uniform family on Fin n with no k-matching has a shifted counterpart of the same
size, still r-uniform and with no k-matching. -/
theorem exists_shifted (r k : ℕ) (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hM : ¬ F.HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G :=
  exists_shifted_aux r k _ F rfl hF hM

/-- In a shifted family, replacing an element by a smaller absent one stays in the family. -/
theorem shifted_mem (G : Finset (Finset (Fin n)))
    (hG : ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G) (A : Finset (Fin n)) (hA : A ∈ G)
    (i j : Fin n) (hij : i < j) (hi : i ∉ A) (hj : j ∈ A) : (A ∪ {i}) \ {j} ∈ G := by
  have hA' : A ∈ 𝓒 {i} {j} G := by rw [hG i j hij]; exact hA
  have := sup_sdiff_mem_of_mem_compression hA' (singleton_subset_iff.mpr hj)
    (disjoint_singleton_left.mpr hi)
  simpa using this

end FinN

end Support.Shifting
namespace Support.Shifting

open Finset UV FinsetFamily

section Induct

variable {n : ℕ}

theorem card_lt (m : ℕ) (h : m ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).card = m := by
  rw [Fin.card_filter_val_lt]
  omega

theorem card_Ico (a b : ℕ) (hab : a ≤ b) (h : b ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b)).card = b - a := by
  have h1 : (univ : Finset (Fin n)).filter (fun x : Fin n => a ≤ (x : ℕ) ∧ (x : ℕ) < b) =
      (univ.filter (fun x : Fin n => (x : ℕ) < b)) \ (univ.filter (fun x : Fin n => (x : ℕ) < a)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_lt]
    tauto
  have h2 : (univ.filter (fun x : Fin n => (x : ℕ) < a)) ⊆ (univ.filter (fun x : Fin n => (x : ℕ) < b)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  rw [h1, card_sdiff_of_subset h2, card_lt b h, card_lt a (by omega)]
theorem choose2_odd (d : ℕ) : (2 * d + 1).choose 2 = d * (2 * d + 1) := by
  rw [Nat.choose_two_right, show 2 * d + 1 - 1 = 2 * d by omega]
  rw [show (2 * d + 1) * (2 * d) = 2 * (d * (2 * d + 1)) by ring]
  omega

/-- pairs within [m] meeting [t] -/
theorem count_meet (m t : ℕ) (htm : t ≤ m) (hmn : m ≤ n) :
    ((((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).powersetCard 2).filter
      (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)).card + (m - t).choose 2 ≤ m.choose 2 := by
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set Q := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < m)
  have hQ : Q.card = m - t := card_Ico t m htm hmn
  have hQR : Q ⊆ Rm := by
    intro x hx
    simp only [Q, Rm, mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.2
  have hdis : Disjoint ((Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t))
      (Q.powersetCard 2) := by
    rw [disjoint_left]
    intro e he he2
    obtain ⟨-, x, hx, hxt⟩ := mem_filter.mp he
    have := (mem_powersetCard.mp he2).1 hx
    simp only [Q, mem_filter, mem_univ, true_and] at this
    omega
  have hU := card_le_card (union_subset
    (filter_subset (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t) (Rm.powersetCard 2))
    (powersetCard_mono hQR (n := 2)))
  rw [card_union_of_disjoint hdis, card_powersetCard, card_powersetCard, hQ,
    card_lt m hmn] at hU
  exact hU

end Induct

end Support.Shifting

namespace Support.Shifting

open Finset

theorem f_le_forall (n r k B : ℕ)
    (h : ∀ H : Finset (Finset (Fin n)), H ⊆ (univ : Finset (Fin n)).powersetCard r →
      ¬ H.HasHypergraphMatching k → H.card ≤ B) : Erdos1020.f n r k ≤ B := by
  classical
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))] at hH
  exact h H (mem_powerset.mp hH.1) hH.2

end Support.Shifting

namespace Support

open Finset Erdos1020

theorem le_f {n r k : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hM : ¬ H.HasHypergraphMatching k) : H.card ≤ f n r k := by
  unfold f Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  exact ⟨mem_powerset.mpr hH, hM⟩

theorem part2 (n r k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    n.choose r - (n - k + 1).choose r ≤ f n r k := by
  classical
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := k - 1) (by simp; omega)
  have hsub : (Tᶜ).powersetCard r ⊆ (univ : Finset (Fin n)).powersetCard r :=
    powersetCard_mono (subset_univ _)
  have h := le_f (k := k) ((univ : Finset (Fin n)).powersetCard r \ (Tᶜ).powersetCard r)
    sdiff_subset ?_
  · rw [card_sdiff_of_subset hsub, card_powersetCard, card_powersetCard, card_univ,
      Fintype.card_fin, card_compl, Fintype.card_fin, hT] at h
    have e : n - (k - 1) = n - k + 1 := by omega
    rwa [e] at h
  · rintro ⟨M, hMH, hMc, hMd⟩
    have hsub2 : M.biUnion (fun e => e ∩ T) ⊆ T := by
      intro x hx
      obtain ⟨e, -, hxe⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxe).2
    have hcard : (M.biUnion (fun e => e ∩ T)).card = ∑ e ∈ M, (e ∩ T).card :=
      card_biUnion (fun x hx y hy hxy =>
        (hMd hx hy hxy).mono inter_subset_left inter_subset_left)
    have hge : ∀ e ∈ M, 1 ≤ (e ∩ T).card := by
      intro e he
      have h1 := hMH he
      rw [mem_sdiff, mem_powersetCard, mem_powersetCard] at h1
      have hne : ¬ e ⊆ Tᶜ := fun hs => h1.2 ⟨hs, h1.1.2⟩
      obtain ⟨x, hxe, hxT⟩ := not_subset.mp hne
      have hx : x ∈ T := by simpa using hxT
      exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxe, hx⟩⟩
    have hsum : k ≤ ∑ e ∈ M, (e ∩ T).card := by
      calc k = ∑ e ∈ M, 1 := by simp [hMc]
        _ ≤ _ := sum_le_sum hge
    have h3 := card_le_card hsub2
    rw [hcard, hT] at h3
    omega

/- The permutation-counting and disjoint-block lemmas below are adapted from @Mapika. -/
/-- Two sets of the same size are carried one onto the other by a permutation. -/
lemma D_exists_perm {α : Type*} [Fintype α] [DecidableEq α] (A A' : Finset α)
    (h : A.card = A'.card) : ∃ σ : Equiv.Perm α, A.map σ.toEmbedding = A' := by
  classical
  let e : {x // x ∈ A} ≃ {x // x ∈ A'} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h])
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have h1 : e.extendSubtype y = e ⟨y, hy⟩ := e.extendSubtype_apply_of_mem y hy
    rw [Equiv.coe_toEmbedding, h1]
    exact (e ⟨y, hy⟩).2
  · rw [Finset.card_map, h]

/-- The count `(univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card` does not depend on `A` among sets of a given size. -/
lemma D_cnt_eq {α : Type*} [Fintype α] [DecidableEq α] (B A A' : Finset α)
    (h : A.card = A'.card) : (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card = (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A')).card := by
  obtain ⟨σ, rfl⟩ := D_exists_perm A A' h
  apply Finset.card_bij (fun π _ => π.trans σ)
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    rw [← hπ, Finset.map_map]
    rfl
  · intro π _ π' _ hh
    ext x
    have h2 := congrArg (fun τ : Equiv.Perm α => τ x) hh
    simpa using h2
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    refine ⟨τ.trans σ.symm, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      apply Finset.map_injective σ.toEmbedding
      rw [← hτ, Finset.map_map]
      congr 1
      ext x
      simp
    · ext x
      simp

/-- Summing `(univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card` over all `l`-sets `A` counts every permutation once. -/
lemma D_cnt_sum {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (l : ℕ)
    (hB : B.card = l) :
    ∑ A ∈ (univ : Finset α).powersetCard l, (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card = (Fintype.card α).factorial := by
  have h1 := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm α)))
    (t := (univ : Finset α).powersetCard l) (f := fun π : Equiv.Perm α => B.map π.toEmbedding)
    (by
      intro π _
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, hB]⟩))
  rw [Finset.card_univ, Fintype.card_perm] at h1
  rw [h1]

/-- `(univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card` times the number of `l`-sets is the number of permutations. -/
lemma D_cnt_mul {α : Type*} [Fintype α] [DecidableEq α] (B A : Finset α) (l : ℕ)
    (hB : B.card = l) (hA : A.card = l) :
    (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card * (Fintype.card α).choose l = (Fintype.card α).factorial := by
  rw [← D_cnt_sum B l hB]
  have h1 : ∀ A' ∈ (univ : Finset α).powersetCard l, (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A')).card = (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card := by
    intro A' hA'
    exact D_cnt_eq B A' A (by rw [(Finset.mem_powersetCard.mp hA').2, hA])
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul, Nat.mul_comm]

/-- The number of permutations carrying `B` into the family `F`. -/
lemma D_cnt_family {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α)
    (F : Finset (Finset α)) (c : ℕ) (hc : ∀ A ∈ F, (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card = c) :
    (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding ∈ F)).card = F.card * c := by
  have h1 := Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding ∈ F))
    (t := F) (f := fun π : Equiv.Perm α => B.map π.toEmbedding)
    (by
      intro π hπ
      exact (Finset.mem_filter.mp hπ).2)
  rw [h1]
  have h2 : ∀ A ∈ F, ((univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding ∈ F)).filter
      (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card = c := by
    intro A hA
    rw [← hc A hA]
    congr 1
    ext π
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h ▸ hA, h⟩
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

end Support

/- Part 1. Bucket–matching rainbow theorem for nested families (permutation averaging and
Chebyshev's sum inequality, in `ℕ`). -/

namespace BucketChebyshev

open Finset

section BucketHelpers

/-- For `i : Fin s`, the `i`-th bucket on `Fin y`: `ℓ`-subsets containing `i` as their
minimum vertex in `{0, ..., s - 1}`. -/
private def bucketSet (y ℓ s : ℕ) (hsy : s ≤ y) (i : Fin s) : Finset (Finset (Fin y)) :=
  ((univ : Finset (Fin y)).powersetCard ℓ).filter
    (fun A => ⟨i.1, lt_of_lt_of_le i.2 hsy⟩ ∈ A ∧ ∀ k : Fin y, k.1 < i.1 → k ∉ A)

/-- The last bucket on `Fin y`: `ℓ`-subsets disjoint from `{0, ..., s - 1}`. -/
private def bucketLast (y ℓ s : ℕ) : Finset (Finset (Fin y)) :=
  ((univ : Finset (Fin y)).powersetCard ℓ).filter
    (fun A => ∀ k : Fin y, k.1 < s → k ∉ A)

lemma bucketSet_subset (y ℓ s : ℕ) (hsy : s ≤ y) (i : Fin s) :
    bucketSet y ℓ s hsy i ⊆ (univ : Finset (Fin y)).powersetCard ℓ :=
  filter_subset _ _

lemma bucketLast_subset (y ℓ s : ℕ) :
    bucketLast y ℓ s ⊆ (univ : Finset (Fin y)).powersetCard ℓ :=
  filter_subset _ _

lemma bucketSet_pairwiseDisjoint (y ℓ s : ℕ) (hsy : s ≤ y) :
    (↑(univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint (bucketSet y ℓ s hsy) := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro A hi hj
  rw [bucketSet, mem_filter] at hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hj.2.2 ⟨i.1, lt_of_lt_of_le i.2 hsy⟩ hlt hi.2.1
  · exact hi.2.2 ⟨j.1, lt_of_lt_of_le j.2 hsy⟩ hgt hj.2.1

lemma bucketSet_disjoint_last (y ℓ s : ℕ) (hsy : s ≤ y) (i : Fin s) :
    Disjoint (bucketSet y ℓ s hsy i) (bucketLast y ℓ s) := by
  rw [disjoint_left]
  intro A hi hl
  rw [bucketSet, mem_filter] at hi
  rw [bucketLast, mem_filter] at hl
  exact hl.2 ⟨i.1, lt_of_lt_of_le i.2 hsy⟩ i.2 hi.2.1

lemma bucket_biUnion_disjoint_last (y ℓ s : ℕ) (hsy : s ≤ y) :
    Disjoint ((univ : Finset (Fin s)).biUnion (bucketSet y ℓ s hsy)) (bucketLast y ℓ s) := by
  rw [disjoint_left]
  intro A hA hl
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hA
  exact disjoint_left.mp (bucketSet_disjoint_last y ℓ s hsy i) hi hl

lemma bucket_partition (y ℓ s : ℕ) (hsy : s ≤ y) :
    (univ : Finset (Fin s)).biUnion (bucketSet y ℓ s hsy) ∪ bucketLast y ℓ s =
      (univ : Finset (Fin y)).powersetCard ℓ := by
  ext A
  simp only [mem_union, mem_biUnion, mem_univ, true_and, bucketSet, bucketLast, mem_filter]
  constructor
  · rintro (⟨i, hA, _⟩ | ⟨hA, _⟩) <;> exact hA
  · intro hA
    by_cases hhit : ∃ k : Fin y, k.1 < s ∧ k ∈ A
    · left
      let S : Finset (Fin y) := A.filter (fun k => k.1 < s)
      have hSne : S.Nonempty := by
        obtain ⟨k, hks, hkA⟩ := hhit
        exact ⟨k, mem_filter.mpr ⟨hkA, hks⟩⟩
      let m := S.min' hSne
      have hmS : m ∈ S := min'_mem S hSne
      have hmA : m ∈ A := (mem_filter.mp hmS).1
      have hms : m.1 < s := (mem_filter.mp hmS).2
      refine ⟨⟨m.1, hms⟩, hA, hmA, ?_⟩
      intro k hklt hkA
      have hkS : k ∈ S := mem_filter.mpr ⟨hkA, lt_trans hklt hms⟩
      have hle : m ≤ k := min'_le S k hkS
      exact not_lt_of_ge (Fin.le_iff_val_le_val.mp hle) hklt
    · right
      push Not at hhit
      exact ⟨hA, hhit⟩

lemma card_filter_ge_fin (y t : ℕ) (hty : t ≤ y) :
    ((univ : Finset (Fin y)).filter (fun x : Fin y => t ≤ x.1)).card = y - t := by
  have hcompl := card_filter_add_card_filter_not (s := (univ : Finset (Fin y)))
    (fun x : Fin y => x.1 < t)
  have hlt : ((univ : Finset (Fin y)).filter (fun x : Fin y => x.1 < t)).card = t :=
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_lt t hty
  have heq : (univ : Finset (Fin y)).filter (fun x : Fin y => ¬ x.1 < t) =
      (univ : Finset (Fin y)).filter (fun x : Fin y => t ≤ x.1) := by
    ext x; simp [not_lt]
  rw [heq, hlt, card_univ, Fintype.card_fin] at hcompl
  omega

lemma card_bucketLast (y ℓ s : ℕ) (hsy : s ≤ y) :
    (bucketLast y ℓ s).card = (y - s).choose ℓ := by
  have heq : bucketLast y ℓ s =
      ((univ : Finset (Fin y)).filter (fun x : Fin y => s ≤ x.1)).powersetCard ℓ := by
    ext A
    simp only [bucketLast, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hcard, hfor⟩
      refine ⟨?_, hcard⟩
      intro x hx
      simp only [mem_filter, mem_univ, true_and]
      by_contra hlt
      exact hfor x (not_le.mp hlt) hx
    · rintro ⟨hsub, hcard⟩
      refine ⟨hcard, ?_⟩
      intro k hks hkA
      have := (mem_filter.mp (hsub hkA)).2
      omega
  rw [heq, card_powersetCard, card_filter_ge_fin y s hsy]

lemma card_bucketSet (y ℓ s : ℕ) (hℓ : 1 ≤ ℓ) (hsy : s ≤ y) (i : Fin s) :
    (bucketSet y ℓ s hsy i).card = (y - (i.1 + 1)).choose (ℓ - 1) := by
  let v : Fin y := ⟨i.1, lt_of_lt_of_le i.2 hsy⟩
  let tail : Finset (Fin y) := (univ : Finset (Fin y)).filter (fun x : Fin y => i.1 + 1 ≤ x.1)
  have hv_not : ∀ B ∈ tail.powersetCard (ℓ - 1), v ∉ B := by
    intro B hB hvB
    have := (mem_filter.mp ((mem_powersetCard.mp hB).1 hvB)).2
    dsimp [v] at this
    omega
  have himg : bucketSet y ℓ s hsy i = (tail.powersetCard (ℓ - 1)).image (insert v) := by
    ext A
    simp only [bucketSet, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
    constructor
    · rintro ⟨hcard, hvA, hmin⟩
      refine ⟨A.erase v, ⟨?_, ?_⟩, insert_erase hvA⟩
      · intro x hx
        simp only [tail, mem_filter, mem_univ, true_and]
        have hxne : x ≠ v := (mem_erase.mp hx).1
        have hxA : x ∈ A := (mem_erase.mp hx).2
        have hnotlt : ¬ x.1 < i.1 := fun h => hmin x h hxA
        have hvalne : x.1 ≠ i.1 := fun h => hxne (Fin.ext h)
        omega
      · rw [card_erase_of_mem hvA, hcard]
    · rintro ⟨B, ⟨hBsub, hBcard⟩, rfl⟩
      have hB : B ∈ tail.powersetCard (ℓ - 1) := mem_powersetCard.mpr ⟨hBsub, hBcard⟩
      have hvB := hv_not B hB
      refine ⟨?_, mem_insert_self v B, ?_⟩
      · rw [card_insert_of_notMem hvB, hBcard]
        omega
      · intro k hklt hk
        rcases mem_insert.mp hk with rfl | hkB
        · exact lt_irrefl _ hklt
        · have := (mem_filter.mp (hBsub hkB)).2
          omega
  rw [himg, card_image_of_injOn]
  · rw [card_powersetCard, card_filter_ge_fin y (i.1 + 1) (by omega)]
  · intro B hB C hC hBC
    have hvB := hv_not B (mem_coe.mp hB)
    have hvC := hv_not C (mem_coe.mp hC)
    rw [← erase_insert hvB, ← erase_insert hvC, hBC]

lemma sum_card_bucketSet_add_last (y ℓ s : ℕ) (hsy : s ≤ y) :
    (∑ i : Fin s, (bucketSet y ℓ s hsy i).card) + (bucketLast y ℓ s).card = y.choose ℓ := by
  have hpart := congrArg Finset.card (bucket_partition y ℓ s hsy)
  rw [card_union_of_disjoint (bucket_biUnion_disjoint_last y ℓ s hsy),
    card_biUnion (bucketSet_pairwiseDisjoint y ℓ s hsy),
    card_powersetCard, card_univ, Fintype.card_fin] at hpart
  exact hpart

end BucketHelpers

section PermAveraging

/-- Number of permutations `π : Equiv.Perm (Fin y)` mapping a fixed `ℓ`-set `A` into a family
`H` of `ℓ`-sets satisfies `y.choose ℓ * |{π | A.map π ∈ H}| = (Fintype.card (Equiv.Perm (Fin y))) * H.card`. -/
lemma choose_mul_card_perm_mem {y ℓ : ℕ} (A : Finset (Fin y)) (hA : A.card = ℓ)
    (H : Finset (Finset (Fin y))) (hH : H ⊆ (univ : Finset (Fin y)).powersetCard ℓ) :
    y.choose ℓ * (univ.filter (fun π : Equiv.Perm (Fin y) => A.map π.toEmbedding ∈ H)).card =
      Fintype.card (Equiv.Perm (Fin y)) * H.card := by
  classical
  set c := (univ.filter (fun π : Equiv.Perm (Fin y) => A.map π.toEmbedding = A)).card
  have hc : ∀ B ∈ H, (univ.filter (fun π : Equiv.Perm (Fin y) => A.map π.toEmbedding = B)).card = c := by
    intro B hB
    exact OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_eq A B A
      (by rw [(mem_powersetCard.mp (hH hB)).2, hA])
  have h1 := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_family A H c hc
  have h2 := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.D_cnt_mul A A ℓ hA hA
  rw [Fintype.card_fin] at h2
  rw [h1, Fintype.card_perm, Fintype.card_fin]
  calc y.choose ℓ * (H.card * c) = H.card * (c * y.choose ℓ) := by ring
    _ = H.card * y.factorial := by rw [h2]
    _ = y.factorial * H.card := by ring

/-- Chebyshev's sum inequality in `ℕ` for an antitone sequence `a` and a monotone sequence `b`
on `Fin s`: `s * ∑ i, a i * b i ≤ (∑ i, a i) * (∑ i, b i)`. -/
lemma chebyshev_anti_mono_nat {s : ℕ} (a b : Fin s → ℕ)
    (ha : Antitone a) (hb : Monotone b) :
    s * ∑ i : Fin s, a i * b i ≤ (∑ i : Fin s, a i) * (∑ i : Fin s, b i) := by
  zify
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin s, ∑ j : Fin s,
      ((a i : ℤ) - (a j : ℤ)) * ((b j : ℤ) - (b i : ℤ)) := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    rcases le_total i j with hij | hji
    · have h1 : (0 : ℤ) ≤ (a i : ℤ) - (a j : ℤ) := sub_nonneg.mpr (Nat.cast_le.mpr (ha hij))
      have h2 : (0 : ℤ) ≤ (b j : ℤ) - (b i : ℤ) := sub_nonneg.mpr (Nat.cast_le.mpr (hb hij))
      exact mul_nonneg h1 h2
    · have h1 : (a i : ℤ) - (a j : ℤ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr (ha hji))
      have h2 : (b j : ℤ) - (b i : ℤ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr (hb hji))
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have hexpand : ∑ i : Fin s, ∑ j : Fin s,
      ((a i : ℤ) - (a j : ℤ)) * ((b j : ℤ) - (b i : ℤ)) =
      2 * ((∑ i : Fin s, (a i : ℤ)) * (∑ j : Fin s, (b j : ℤ)) -
        (s : ℤ) * ∑ i : Fin s, (a i : ℤ) * (b i : ℤ)) := by
    have hterm : ∀ i j : Fin s,
        ((a i : ℤ) - (a j : ℤ)) * ((b j : ℤ) - (b i : ℤ)) =
          (a i : ℤ) * (b j : ℤ) + (a j : ℤ) * (b i : ℤ) -
          (a i : ℤ) * (b i : ℤ) - (a j : ℤ) * (b j : ℤ) := fun i j => by ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib]
    have h1 : ∑ i : Fin s, ∑ j : Fin s, (a i : ℤ) * (b j : ℤ) =
        (∑ i : Fin s, (a i : ℤ)) * (∑ j : Fin s, (b j : ℤ)) := by
      rw [sum_mul_sum]
    have h2 : ∑ i : Fin s, ∑ j : Fin s, (a j : ℤ) * (b i : ℤ) =
        (∑ i : Fin s, (a i : ℤ)) * (∑ j : Fin s, (b j : ℤ)) := by
      rw [sum_comm, sum_mul_sum]
    have h3 : ∑ i : Fin s, ∑ _j : Fin s, (a i : ℤ) * (b i : ℤ) =
        (s : ℤ) * ∑ i : Fin s, (a i : ℤ) * (b i : ℤ) := by
      simp [sum_const, mul_sum]
    have h4 : ∑ _i : Fin s, ∑ j : Fin s, (a j : ℤ) * (b j : ℤ) =
        (s : ℤ) * ∑ j : Fin s, (a j : ℤ) * (b j : ℤ) := by
      simp [sum_const]
    rw [h1, h2, h3, h4]
    ring
  linarith

end PermAveraging

section MainTheorem

/-- The bucketed family `G(π)` associated to nested families `L 0 ⊇ ... ⊇ L s` and a permutation
`π : Equiv.Perm (Fin y)`. -/
private def bucketFamily (y ℓ s : ℕ) (hsy : s ≤ y)
    (L : Fin (s + 1) → Finset (Finset (Fin y))) (π : Equiv.Perm (Fin y)) :
    Finset (Finset (Fin y)) :=
  (univ : Finset (Fin s)).biUnion
    (fun i => (bucketSet y ℓ s hsy i).filter (fun A => A.map π.toEmbedding ∈ L i.castSucc)) ∪
    (bucketLast y ℓ s).filter (fun A => A.map π.toEmbedding ∈ L (Fin.last s))

lemma bucketFamily_subset (y ℓ s : ℕ) (hsy : s ≤ y)
    (L : Fin (s + 1) → Finset (Finset (Fin y))) (π : Equiv.Perm (Fin y)) :
    bucketFamily y ℓ s hsy L π ⊆ (univ : Finset (Fin y)).powersetCard ℓ := by
  intro A hA
  simp only [bucketFamily, mem_union, mem_biUnion, mem_univ, true_and, mem_filter] at hA
  rcases hA with ⟨i, hAi, _⟩ | ⟨hAl, _⟩
  · exact bucketSet_subset y ℓ s hsy i hAi
  · exact bucketLast_subset y ℓ s hAl

lemma bucketFamily_card (y ℓ s : ℕ) (hsy : s ≤ y)
    (L : Fin (s + 1) → Finset (Finset (Fin y))) (π : Equiv.Perm (Fin y)) :
    (bucketFamily y ℓ s hsy L π).card =
      (∑ i : Fin s, ((bucketSet y ℓ s hsy i).filter
          (fun A => A.map π.toEmbedding ∈ L i.castSucc)).card) +
        ((bucketLast y ℓ s).filter (fun A => A.map π.toEmbedding ∈ L (Fin.last s))).card := by
  unfold bucketFamily
  rw [card_union_of_disjoint, card_biUnion]
  · intro i _ j _ hij
    exact (bucketSet_pairwiseDisjoint y ℓ s hsy (mem_coe.mpr (mem_univ i))
      (mem_coe.mpr (mem_univ j)) hij).mono (filter_subset _ _) (filter_subset _ _)
  · rw [disjoint_left]
    intro A hA hl
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hA
    exact disjoint_left.mp (bucketSet_disjoint_last y ℓ s hsy i)
      (filter_subset _ _ hi) (filter_subset _ _ hl)

/-- **Core Combinatorial Step (Sorting-Free):** If nested families `L 0 ⊇ ... ⊇ L s` have no
rainbow `(s + 1)`-matching, then for every permutation `π`, the bucketed union `G(π)` has no
`(s + 1)`-matching. -/
lemma bucketFamily_no_matching {y ℓ s : ℕ} (hsy : s ≤ y)
    (L : Fin (s + 1) → Finset (Finset (Fin y)))
    (hnest : ∀ i j : Fin (s + 1), i ≤ j → L j ⊆ L i)
    (hno : ¬ ∃ f : Fin (s + 1) → Finset (Fin y),
      (∀ i, f i ∈ L i) ∧ Pairwise (fun i j => Disjoint (f i) (f j)))
    (π : Equiv.Perm (Fin y)) :
    ¬ (bucketFamily y ℓ s hsy L π).HasHypergraphMatching (s + 1) := by
  classical
  rintro ⟨M, hMsub, hMcard, hMdisj⟩
  apply hno
  -- Partition `M` into sets hitting `{0, ..., s - 1}` (`M_small`) and sets in `bucketLast` (`M_last`).
  let M_last : Finset (Finset (Fin y)) := M.filter (fun A => A ∈ bucketLast y ℓ s)
  let M_small : Finset (Finset (Fin y)) := M.filter (fun A => A ∉ bucketLast y ℓ s)
  have hM_part : M_small.card + M_last.card = s + 1 := by
    rw [← hMcard]
    have hsplit := card_filter_add_card_filter_not (s := M) (fun A => A ∈ bucketLast y ℓ s)
    change M_last.card + M_small.card = M.card at hsplit
    omega
  -- Every `A ∈ M_small` belongs to a unique `bucketSet i` with `A.map π ∈ L i.castSucc`.
  have hsmall_spec : ∀ A ∈ M_small,
      ∃ i : Fin s, A ∈ bucketSet y ℓ s hsy i ∧ A.map π.toEmbedding ∈ L i.castSucc := by
    intro A hA
    have hAM : A ∈ M := (mem_filter.mp hA).1
    have hAnot : A ∉ bucketLast y ℓ s := (mem_filter.mp hA).2
    have hAG := hMsub hAM
    simp only [bucketFamily, mem_union, mem_biUnion, mem_univ, true_and, mem_filter] at hAG
    rcases hAG with ⟨i, hAi, hAL⟩ | ⟨hAl, _⟩
    · exact ⟨i, hAi, hAL⟩
    · exact absurd hAl hAnot
  -- Every `A ∈ M_last` satisfies `A.map π ∈ L (Fin.last s)`.
  have hlast_spec : ∀ A ∈ M_last, A.map π.toEmbedding ∈ L (Fin.last s) := by
    intro A hA
    have hAM : A ∈ M := (mem_filter.mp hA).1
    have hAl : A ∈ bucketLast y ℓ s := (mem_filter.mp hA).2
    have hAG := hMsub hAM
    simp only [bucketFamily, mem_union, mem_biUnion, mem_univ, true_and, mem_filter] at hAG
    rcases hAG with ⟨i, hAi, _⟩ | ⟨_, hAL⟩
    · exact absurd hAl (disjoint_left.mp (bucketSet_disjoint_last y ℓ s hsy i) hAi)
    · exact hAL
  -- Choose the bucket index for each `A ∈ M_small` (and `Fin.last s` outside).
  let idx : Finset (Fin y) → Fin (s + 1) := fun A =>
    if hA : A ∈ M_small then (hsmall_spec A hA).choose.castSucc else Fin.last s
  have hidx_mem : ∀ A (hA : A ∈ M_small),
      A.map π.toEmbedding ∈ L (idx A) ∧
      ∃ i : Fin s, idx A = i.castSucc ∧ A ∈ bucketSet y ℓ s hsy i := by
    intro A hA
    simp only [idx, dif_pos hA]
    exact ⟨(hsmall_spec A hA).choose_spec.2, (hsmall_spec A hA).choose, rfl,
      (hsmall_spec A hA).choose_spec.1⟩
  -- `idx` is injective on `M_small`: two sets in the same `bucketSet i` share vertex `i`.
  have hidx_inj : Set.InjOn idx (M_small : Set (Finset (Fin y))) := by
    intro A hA B hB hAB
    have hAs := hidx_mem A (mem_coe.mp hA)
    have hBs := hidx_mem B (mem_coe.mp hB)
    obtain ⟨i, hi_eq, hAi⟩ := hAs.2
    obtain ⟨j, hj_eq, hBj⟩ := hBs.2
    have hij : i = j := Fin.castSucc_injective s (hi_eq.symm.trans (hAB.trans hj_eq))
    subst hij
    by_contra hne
    have hdisj : Disjoint A B :=
      hMdisj (mem_coe.mpr (mem_filter.mp (mem_coe.mp hA)).1)
        (mem_coe.mpr (mem_filter.mp (mem_coe.mp hB)).1) hne
    have hvA : (⟨i.1, lt_of_lt_of_le i.2 hsy⟩ : Fin y) ∈ A := (mem_filter.mp hAi).2.1
    have hvB : (⟨i.1, lt_of_lt_of_le i.2 hsy⟩ : Fin y) ∈ B := (mem_filter.mp hBj).2.1
    exact disjoint_left.mp hdisj hvA hvB
  -- Build the matching `M_small ≃ Used` and `M_last ≃ (univ \ Used)`.
  let Used : Finset (Fin (s + 1)) := M_small.image idx
  have hUsed_card : Used.card = M_small.card := card_image_of_injOn hidx_inj
  let Free : Finset (Fin (s + 1)) := univ \ Used
  have hFree_card : Free.card = M_last.card := by
    rw [card_sdiff_of_subset (subset_univ Used), card_univ, Fintype.card_fin, hUsed_card]
    omega
  -- Equivalence `φ : Free ≃ M_last`.
  have hcard_coe : Fintype.card Free = Fintype.card M_last := by
    simp [Fintype.card_coe, hFree_card]
  let φ : Free ≃ M_last := Fintype.equivOfCardEq hcard_coe
  -- Choose the underlying edge `e k ∈ M` for every `k : Fin (s + 1)`.
  have hUsed_exists : ∀ k ∈ Used, ∃ A ∈ M_small, idx A = k := by
    intro k hk; exact mem_image.mp hk
  let e : Fin (s + 1) → Finset (Fin y) := fun k =>
    if hk : k ∈ Used then (hUsed_exists k hk).choose
    else (φ ⟨k, mem_sdiff.mpr ⟨mem_univ k, hk⟩⟩).1
  have he_mem : ∀ k, e k ∈ M := by
    intro k
    dsimp only [e]
    split_ifs with hk
    · exact (mem_filter.mp (hUsed_exists k hk).choose_spec.1).1
    · exact (mem_filter.mp (φ ⟨k, mem_sdiff.mpr ⟨mem_univ k, hk⟩⟩).2).1
  have he_inj : Function.Injective e := by
    intro k1 k2 h12
    dsimp only [e] at h12
    split_ifs at h12 with hk1 hk2 hk2
    · have h1 := (hUsed_exists k1 hk1).choose_spec.2
      have h2 := (hUsed_exists k2 hk2).choose_spec.2
      rw [← h1, ← h2, h12]
    · have h1 := (mem_filter.mp (hUsed_exists k1 hk1).choose_spec.1).2
      have h2 := (mem_filter.mp (φ ⟨k2, mem_sdiff.mpr ⟨mem_univ k2, hk2⟩⟩).2).2
      rw [h12] at h1
      exact absurd h2 h1
    · have h1 := (mem_filter.mp (φ ⟨k1, mem_sdiff.mpr ⟨mem_univ k1, hk1⟩⟩).2).2
      have h2 := (mem_filter.mp (hUsed_exists k2 hk2).choose_spec.1).2
      rw [← h12] at h2
      exact absurd h1 h2
    · have hsub : φ ⟨k1, mem_sdiff.mpr ⟨mem_univ k1, hk1⟩⟩ =
          φ ⟨k2, mem_sdiff.mpr ⟨mem_univ k2, hk2⟩⟩ := Subtype.ext h12
      exact congrArg Subtype.val (φ.injective hsub)
  refine ⟨fun k => (e k).map π.toEmbedding, ?_, ?_⟩
  · intro k
    dsimp only [e]
    split_ifs with hk
    · have hspec := (hUsed_exists k hk).choose_spec
      have hm := (hidx_mem _ hspec.1).1
      rwa [hspec.2] at hm
    · have hl := hlast_spec _ (φ ⟨k, mem_sdiff.mpr ⟨mem_univ k, hk⟩⟩).2
      exact hnest k (Fin.last s) (Fin.le_last k) hl
  · intro k1 k2 hne
    exact (disjoint_map π.toEmbedding).mpr
      (hMdisj (mem_coe.mpr (he_mem k1)) (mem_coe.mpr (he_mem k2)) (fun h => hne (he_inj h)))

/-- **Exact Bucket–Matching Rainbow Nested EMC Theorem (Pre-Chebyshev, Pure `ℕ`).** -/
theorem bucket_rainbow_weighted {y ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hsy : s ≤ y)
    (L : Fin (s + 1) → Finset (Finset (Fin y)))
    (hunif : ∀ i, L i ⊆ (univ : Finset (Fin y)).powersetCard ℓ)
    (hnest : ∀ i j : Fin (s + 1), i ≤ j → L j ⊆ L i)
    (hno : ¬ ∃ f : Fin (s + 1) → Finset (Fin y),
      (∀ i, f i ∈ L i) ∧ Pairwise (fun i j => Disjoint (f i) (f j)))
    (hstar : ∀ G : Finset (Finset (Fin y)),
      G ⊆ (univ : Finset (Fin y)).powersetCard ℓ → ¬ G.HasHypergraphMatching (s + 1) →
      G.card ≤ y.choose ℓ - (y - s).choose ℓ) :
    (y - s).choose ℓ * (L (Fin.last s)).card ≤
      ∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) * (y.choose ℓ - (L i.castSucc).card) := by
  classical
  set P := Fintype.card (Equiv.Perm (Fin y))
  have hPpos : 0 < P := Fintype.card_pos
  -- Step 1: Upper bound on `∑ π, (G π).card` from `hstar` and `bucketFamily_no_matching`.
  have hsum_le : ∑ π : Equiv.Perm (Fin y), (bucketFamily y ℓ s hsy L π).card ≤
      P * (y.choose ℓ - (y - s).choose ℓ) := by
    calc ∑ π : Equiv.Perm (Fin y), (bucketFamily y ℓ s hsy L π).card
        ≤ ∑ _π : Equiv.Perm (Fin y), (y.choose ℓ - (y - s).choose ℓ) :=
          sum_le_sum fun π _ =>
            hstar _ (bucketFamily_subset y ℓ s hsy L π)
              (bucketFamily_no_matching hsy L hnest hno π)
      _ = P * (y.choose ℓ - (y - s).choose ℓ) := by
          rw [sum_const, card_univ, smul_eq_mul]
  -- Step 2: Double-counting identity for `y.choose ℓ * ∑ π, (G π).card`.
  have hdouble_bucket : ∀ i : Fin s,
      y.choose ℓ * ∑ π : Equiv.Perm (Fin y),
          ((bucketSet y ℓ s hsy i).filter (fun A => A.map π.toEmbedding ∈ L i.castSucc)).card =
        P * ((bucketSet y ℓ s hsy i).card * (L i.castSucc).card) := by
    intro i
    have hswap : ∑ π : Equiv.Perm (Fin y),
          ((bucketSet y ℓ s hsy i).filter (fun A => A.map π.toEmbedding ∈ L i.castSucc)).card =
        ∑ A ∈ bucketSet y ℓ s hsy i,
          (univ.filter (fun π : Equiv.Perm (Fin y) => A.map π.toEmbedding ∈ L i.castSucc)).card := by
      simp_rw [card_filter]
      exact sum_comm
    rw [hswap, mul_sum]
    have hterm : ∀ A ∈ bucketSet y ℓ s hsy i,
        y.choose ℓ * (univ.filter (fun π : Equiv.Perm (Fin y) =>
            A.map π.toEmbedding ∈ L i.castSucc)).card = P * (L i.castSucc).card := by
      intro A hA
      have hAcard : A.card = ℓ := (mem_powersetCard.mp (bucketSet_subset y ℓ s hsy i hA)).2
      exact choose_mul_card_perm_mem A hAcard (L i.castSucc) (hunif i.castSucc)
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    ring
  have hdouble_last :
      y.choose ℓ * ∑ π : Equiv.Perm (Fin y),
          ((bucketLast y ℓ s).filter (fun A => A.map π.toEmbedding ∈ L (Fin.last s))).card =
        P * ((bucketLast y ℓ s).card * (L (Fin.last s)).card) := by
    have hswap : ∑ π : Equiv.Perm (Fin y),
          ((bucketLast y ℓ s).filter (fun A => A.map π.toEmbedding ∈ L (Fin.last s))).card =
        ∑ A ∈ bucketLast y ℓ s,
          (univ.filter (fun π : Equiv.Perm (Fin y) => A.map π.toEmbedding ∈ L (Fin.last s))).card := by
      simp_rw [card_filter]
      exact sum_comm
    rw [hswap, mul_sum]
    have hterm : ∀ A ∈ bucketLast y ℓ s,
        y.choose ℓ * (univ.filter (fun π : Equiv.Perm (Fin y) =>
            A.map π.toEmbedding ∈ L (Fin.last s))).card = P * (L (Fin.last s)).card := by
      intro A hA
      have hAcard : A.card = ℓ := (mem_powersetCard.mp (bucketLast_subset y ℓ s hA)).2
      exact choose_mul_card_perm_mem A hAcard (L (Fin.last s)) (hunif (Fin.last s))
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    ring
  have hsum_eq :
      y.choose ℓ * ∑ π : Equiv.Perm (Fin y), (bucketFamily y ℓ s hsy L π).card =
        P * ((∑ i : Fin s, (bucketSet y ℓ s hsy i).card * (L i.castSucc).card) +
          (bucketLast y ℓ s).card * (L (Fin.last s)).card) := by
    simp_rw [bucketFamily_card, sum_add_distrib]
    rw [mul_add, sum_comm, mul_sum]
    rw [sum_congr rfl (fun i _ => hdouble_bucket i), hdouble_last, ← mul_sum, ← mul_add]
  -- Step 3: Cancel `P > 0` to get the pure `ℕ` weighted inequality.
  have hweighted_P :
      P * ((∑ i : Fin s, (bucketSet y ℓ s hsy i).card * (L i.castSucc).card) +
          (bucketLast y ℓ s).card * (L (Fin.last s)).card) ≤
        P * (y.choose ℓ * (y.choose ℓ - (y - s).choose ℓ)) := by
    have hm := Nat.mul_le_mul_left (y.choose ℓ) hsum_le
    rw [hsum_eq] at hm
    simpa [mul_left_comm, mul_comm] using hm
  have hweighted := Nat.le_of_mul_le_mul_left hweighted_P hPpos
  -- Step 4: Replace `bucketSet`/`bucketLast` cards and rewrite via `∑ c_i = y.choose ℓ - (y-s).choose ℓ`.
  have hpart := sum_card_bucketSet_add_last y ℓ s hsy
  rw [card_bucketLast y ℓ s hsy] at hpart hweighted
  have hsum_ci : ∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) = y.choose ℓ - (y - s).choose ℓ := by
    have hcongr : ∑ i : Fin s, (bucketSet y ℓ s hsy i).card =
        ∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) :=
      sum_congr rfl fun i _ => card_bucketSet y ℓ s hℓ hsy i
    omega
  have hL_le : ∀ i : Fin s, (L i.castSucc).card ≤ y.choose ℓ := by
    intro i
    have := card_le_card (hunif i.castSucc)
    rwa [card_powersetCard, card_univ, Fintype.card_fin] at this
  have hsum_add :
      (∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) * (L i.castSucc).card) +
      (∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) * (y.choose ℓ - (L i.castSucc).card)) =
      y.choose ℓ * (y.choose ℓ - (y - s).choose ℓ) := by
    rw [← sum_add_distrib]
    have hstep : ∀ i : Fin s,
        (y - (i.1 + 1)).choose (ℓ - 1) * (L i.castSucc).card +
          (y - (i.1 + 1)).choose (ℓ - 1) * (y.choose ℓ - (L i.castSucc).card) =
        (y - (i.1 + 1)).choose (ℓ - 1) * y.choose ℓ := by
      intro i
      rw [← mul_add, Nat.add_sub_of_le (hL_le i)]
    rw [sum_congr rfl (fun i _ => hstep i), ← sum_mul, hsum_ci, mul_comm]
  have hweighted' :
      (∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) * (L i.castSucc).card) +
        (y - s).choose ℓ * (L (Fin.last s)).card ≤
      y.choose ℓ * (y.choose ℓ - (y - s).choose ℓ) := by
    have hcongr : ∑ i : Fin s, (bucketSet y ℓ s hsy i).card * (L i.castSucc).card =
        ∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) * (L i.castSucc).card :=
      sum_congr rfl fun i _ => by rw [card_bucketSet y ℓ s hℓ hsy i]
    rwa [hcongr] at hweighted
  omega

/-- **Headline Theorem of `BucketRainbowNested.lean` (10-Line Bucket–Chebyshev Rainbow Nested EMC):**
For any nested `ℓ`-uniform families `L 0 ⊇ ... ⊇ L s` on `Fin y` with no rainbow
`(s + 1)`-matching, assuming the Star EMC bound holds at `(y, ℓ, s)`:
`s * (y - s).choose ℓ * (L (Fin.last s)).card ≤`
`  (y.choose ℓ - (y - s).choose ℓ) * ∑ i : Fin s, (y.choose ℓ - (L i.castSucc).card)`. -/
theorem bucket_rainbow_nested_emc {y ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hsy : s ≤ y)
    (L : Fin (s + 1) → Finset (Finset (Fin y)))
    (hunif : ∀ i, L i ⊆ (univ : Finset (Fin y)).powersetCard ℓ)
    (hnest : ∀ i j : Fin (s + 1), i ≤ j → L j ⊆ L i)
    (hno : ¬ ∃ f : Fin (s + 1) → Finset (Fin y),
      (∀ i, f i ∈ L i) ∧ Pairwise (fun i j => Disjoint (f i) (f j)))
    (hstar : ∀ G : Finset (Finset (Fin y)),
      G ⊆ (univ : Finset (Fin y)).powersetCard ℓ → ¬ G.HasHypergraphMatching (s + 1) →
      G.card ≤ y.choose ℓ - (y - s).choose ℓ) :
    s * (y - s).choose ℓ * (L (Fin.last s)).card ≤
      (y.choose ℓ - (y - s).choose ℓ) * ∑ i : Fin s, (y.choose ℓ - (L i.castSucc).card) := by
  have hwt := bucket_rainbow_weighted hℓ hsy L hunif hnest hno hstar
  have hanti : Antitone (fun i : Fin s => (y - (i.1 + 1)).choose (ℓ - 1)) := by
    intro i j hij
    exact Nat.choose_le_choose (ℓ - 1) (by omega)
  have hmono : Monotone (fun i : Fin s => y.choose ℓ - (L i.castSucc).card) := by
    intro i j hij
    have hsub : L j.castSucc ⊆ L i.castSucc := hnest i.castSucc j.castSucc hij
    exact Nat.sub_le_sub_left (card_le_card hsub) _
  have hcheb := chebyshev_anti_mono_nat _ _ hanti hmono
  have hpart := sum_card_bucketSet_add_last y ℓ s hsy
  rw [card_bucketLast y ℓ s hsy] at hpart
  have hsum_ci : ∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) = y.choose ℓ - (y - s).choose ℓ := by
    have hcongr : ∑ i : Fin s, (bucketSet y ℓ s hsy i).card =
        ∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) :=
      sum_congr rfl fun i _ => card_bucketSet y ℓ s hℓ hsy i
    omega
  rw [hsum_ci] at hcheb
  calc s * (y - s).choose ℓ * (L (Fin.last s)).card
      = s * ((y - s).choose ℓ * (L (Fin.last s)).card) := by ring
    _ ≤ s * ∑ i : Fin s, (y - (i.1 + 1)).choose (ℓ - 1) * (y.choose ℓ - (L i.castSucc).card) :=
        Nat.mul_le_mul_left s hwt
    _ ≤ (y.choose ℓ - (y - s).choose ℓ) * ∑ i : Fin s, (y.choose ℓ - (L i.castSucc).card) :=
        hcheb

end MainTheorem

end BucketChebyshev

/- Part 2. Erdős–Gallai star bound for graphs, closure of shifted families under the
coordinatewise order, the sharp shadow bound, the trace split and the rank-induction step
`bucket_chebyshev_step`. -/

namespace BucketChebyshev

open Finset

/- ## Section 1: Exact Erdős–Gallai Star Bound (`5 * s + 3 ≤ 2 * y`) -/

/-- Exact arithmetic comparison for Erdős–Gallai in the star regime `5 * s + 3 ≤ 2 * m`:
for any `t ≤ s`, `(m - s).choose 2 + (s - t) * (2 * (s - t) + 1) ≤ (m - t).choose 2`. -/
lemma eg_choose2_arith {m s t : ℕ} (hm : 5 * s + 3 ≤ 2 * m) (hts : t ≤ s) :
    (m - s).choose 2 + (s - t) * (2 * (s - t) + 1) ≤ (m - t).choose 2 := by
  set d := s - t
  set a := m - s
  have hmt : m - t = a + d := by omega
  rw [hmt]
  have ha : 3 * d + 3 ≤ 2 * a := by omega
  suffices h2 : 2 * (a.choose 2 + d * (2 * d + 1)) ≤ 2 * (a + d).choose 2 by omega
  have hc1 : 2 * a.choose 2 = a * (a - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
  have hc2 : 2 * (a + d).choose 2 = (a + d) * (a + d - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + d)).two_dvd
  rw [mul_add, hc1, hc2]
  have hage : 1 ≤ a := by omega
  zify [hage, (show 1 ≤ a + d by omega)]
  nlinarith

/-- Sharp shifted Erdős–Gallai theorem for `5 * s + 3 ≤ 2 * y`. -/
lemma erdos_gallai_shifted {y s : ℕ} (hy : 5 * s + 3 ≤ 2 * y)
    (L : Finset (Finset (Fin y)))
    (hL : ∀ e ∈ L, e.card = 2)
    (hsh : ∀ e ∈ L, ∀ i j : Fin y, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L)
    (hM : ¬ L.HasHypergraphMatching (s + 1)) :
    L.card + (y - s).choose 2 ≤ y.choose 2 := by
  -- Some pattern pair `{t, 2s+1-t}` (`t ≤ s`) is missing from `L`.
  have hpat : ∃ t, t ≤ s ∧ ∀ (ht1 : t < y) (ht2 : 2 * s + 1 - t < y),
      ({⟨t, ht1⟩, ⟨2 * s + 1 - t, ht2⟩} : Finset (Fin y)) ∉ L := by
    by_contra hcon
    push Not at hcon
    choose h1 h2 hmem using hcon
    apply hM
    let g : Fin (s + 1) → Finset (Fin y) := fun t =>
      {⟨t, h1 t (by omega)⟩, ⟨2 * s + 1 - t, h2 t (by omega)⟩}
    have hg : ∀ (t t' : Fin (s + 1)), t ≠ t' → Disjoint (g t) (g t') := by
      intro t t' htt
      have htt' : (t : ℕ) ≠ t' := fun h => htt (Fin.ext h)
      rw [disjoint_left]
      intro x hx hx'
      simp only [g, mem_insert, mem_singleton, Fin.ext_iff] at hx hx'
      have := t.isLt; have := t'.isLt
      omega
    have hginj : Function.Injective g := by
      intro t t' h
      by_contra hne
      have hd := hg t t' hne
      rw [h, disjoint_self_iff_empty] at hd
      have : (⟨(t' : ℕ), h1 t' (by omega)⟩ : Fin y) ∈ g t' := by simp [g]
      rw [hd] at this
      simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.mp he
      exact hmem t (by omega)
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · rw [coe_image]
      rintro x ⟨t, -, rfl⟩ y' ⟨t', -, rfl⟩ hxy
      exact hg t t' (fun h => hxy (by rw [h]))
  obtain ⟨t, hts, hmiss⟩ := hpat
  have hty : t < y := by omega
  have hqy : 2 * s + 1 - t < y := by omega
  -- Every edge meets `[t]` or lies in `[t, 2s+1-t)`.
  have hcover : ∀ e ∈ L, (∃ x ∈ e, (x : ℕ) < t) ∨
      ∀ x ∈ e, t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t := by
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨hnot, z, hz, hzc⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL e he)
    wlog hlt : a < b generalizing a b
    · exact this b a (Ne.symm hab) (by rw [pair_comm]; exact he) (by
        intro x hx; exact hnot x (by rw [pair_comm]; exact hx)) (by rw [pair_comm]; exact hz)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    have hat : t ≤ (a : ℕ) := hnot a (by simp)
    have hbt : t ≤ (b : ℕ) := hnot b (by simp)
    have hab' : (a : ℕ) < b := hlt
    have hbq : 2 * s + 1 - t ≤ (b : ℕ) := by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · have := hzc (hnot z (by simp)); omega
      · exact hzc (hnot z (by simp))
    set p : Fin y := ⟨t, hty⟩
    set q : Fin y := ⟨2 * s + 1 - t, hqy⟩
    have h1 : ({p, b} : Finset (Fin y)) ∈ L := by
      by_cases hap : (a : ℕ) = t
      · have : a = p := Fin.ext hap; rw [← this]; exact he
      · have hpa : p < a := by show (t : ℕ) < a; omega
        have := hsh {a, b} he p a hpa (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          constructor <;> simp [p] <;> omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p] at *
        omega
    have h2 : ({p, q} : Finset (Fin y)) ∈ L := by
      by_cases hbq' : (b : ℕ) = 2 * s + 1 - t
      · have : b = q := Fin.ext hbq'; rw [← this]; exact h1
      · have hqb : q < b := by show 2 * s + 1 - t < (b : ℕ); omega
        have := hsh {p, b} h1 q b hqb (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          simp only [p, q]
          omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p, q] at *
        omega
    exact hmiss hty hqy h2
  have hX := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.count_meet (n := y) y t (by omega) le_rfl
  set Ry := (univ : Finset (Fin y)).filter (fun x : Fin y => (x : ℕ) < y)
  set X := (Ry.powersetCard 2).filter (fun e : Finset (Fin y) => ∃ x ∈ e, (x : ℕ) < t)
  set I := (univ : Finset (Fin y)).filter (fun x : Fin y => t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t)
  have hLXY : L ⊆ X ∪ I.powersetCard 2 := by
    intro e he
    rw [mem_union]
    rcases hcover e he with h | h
    · left
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨?_, hL e he⟩, h⟩
      intro x _
      simp only [Ry, mem_filter, mem_univ, true_and]
      exact x.isLt
    · right
      rw [mem_powersetCard]
      refine ⟨?_, hL e he⟩
      intro x hx
      simp only [I, mem_filter, mem_univ, true_and]
      exact h x hx
  have hI : I.card = 2 * (s - t) + 1 := by
    rw [OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_Ico t (2 * s + 1 - t) (by omega) (by omega)]
    omega
  have hcardL := (card_le_card hLXY).trans (card_union_le _ _)
  rw [card_powersetCard, hI, OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.choose2_odd] at hcardL
  have hstep := eg_choose2_arith hy hts
  omega

/-- **Exact Erdős–Gallai Star EMC Theorem (`r = 2`, `5 * s + 3 ≤ 2 * y`).** -/
theorem erdos_gallai_star {y s : ℕ} (hy : 5 * s + 3 ≤ 2 * y)
    (G : Finset (Finset (Fin y)))
    (hG : G ⊆ (univ : Finset (Fin y)).powersetCard 2)
    (hM : ¬ G.HasHypergraphMatching (s + 1)) :
    G.card ≤ y.choose 2 - (y - s).choose 2 := by
  obtain ⟨H, hHc, hH2, hHM, hHs⟩ :=
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.exists_shifted 2 (s + 1) G
      (fun e he => (mem_powersetCard.mp (hG he)).2) hM
  have hle := erdos_gallai_shifted hy H hH2
    (fun e he i j hij hi hj => OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.shifted_mem H hHs e he i j hij hi hj)
    hHM
  rw [hHc] at hle
  omega

/- ## Section 2: Left-Shifted Coordinatewise Dominance & Sharp Disjoint-Crossing Shadow Bound -/

/-- Left-shiftedness predicate on `Fin y` using `insert i (A.erase j)`. -/
private def LeftShifted {y : ℕ} (F : Finset (Finset (Fin y))) : Prop :=
  ∀ A ∈ F, ∀ i j : Fin y, i < j → i ∉ A → j ∈ A → insert i (A.erase j) ∈ F

lemma leftShifted_of_compression {y : ℕ} (F : Finset (Finset (Fin y)))
    (hF : ∀ i j : Fin y, i < j → UV.compression {i} {j} F = F) :
    LeftShifted F := by
  intro A hA i j hij hi hj
  have hmem := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.shifted_mem F hF A hA i j hij hi hj
  have hset : (A ∪ {i}) \ {j} = insert i (A.erase j) := by
    have hijne : i ≠ j := ne_of_lt hij
    ext x
    simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
    constructor
    · rintro ⟨h1 | rfl, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inr rfl, hijne⟩
      · exact ⟨Or.inl h2, h1⟩
  rwa [hset] at hmem

/-- **Coordinatewise Dominance Closure for Left-Shifted Families:**
If `F` is left-shifted on `Fin y`, `H ∈ F` has card `ℓ`, and `A` has card `ℓ` with
`orderEmbOfFin A ≤ orderEmbOfFin H` pointwise, then `A ∈ F`. -/
lemma mem_of_leftShifted_of_le {y ℓ : ℕ} {F : Finset (Finset (Fin y))}
    (hsh : LeftShifted F) {A H : Finset (Fin y)} (hH : H ∈ F)
    (hAcard : A.card = ℓ) (hHcard : H.card = ℓ)
    (hle : ∀ k : Fin ℓ, A.orderEmbOfFin hAcard k ≤ H.orderEmbOfFin hHcard k) :
    A ∈ F := by
  let a := A.orderEmbOfFin hAcard
  let h := H.orderEmbOfFin hHcard
  -- Define intermediate sets `S t = {a k | k < t} ∪ {h k | k ≥ t}`.
  let S : ℕ → Finset (Fin y) := fun t =>
    (univ : Finset (Fin ℓ)).image (fun k => if k.1 < t then a k else h k)
  have hS0 : S 0 = H := by
    ext x
    simp only [S, mem_image, mem_univ, true_and, Nat.not_lt_zero, ↓reduceIte]
    constructor
    · rintro ⟨k, rfl⟩; exact orderEmbOfFin_mem H hHcard k
    · intro hx
      have hrange := range_orderEmbOfFin H hHcard
      have hx' : x ∈ Set.range (H.orderEmbOfFin hHcard) := by rw [hrange]; exact hx
      exact hx'
  have hSℓ : S ℓ = A := by
    ext x
    simp only [S, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      rw [if_pos k.isLt]
      exact orderEmbOfFin_mem A hAcard k
    · intro hx
      have hrange := range_orderEmbOfFin A hAcard
      have hx' : x ∈ Set.range (A.orderEmbOfFin hAcard) := by rw [hrange]; exact hx
      obtain ⟨k, rfl⟩ := hx'
      exact ⟨k, by rw [if_pos k.isLt]⟩
  have hstep : ∀ t ≤ ℓ, S t ∈ F := by
    intro t
    induction t with
    | zero => intro _; rw [hS0]; exact hH
    | succ t ih =>
      intro ht
      have hSt : S t ∈ F := ih (by omega)
      let kt : Fin ℓ := ⟨t, by omega⟩
      by_cases heq : a kt = h kt
      · have hsame : S (t + 1) = S t := by
          ext x
          simp only [S, mem_image, mem_univ, true_and]
          constructor <;> rintro ⟨k, rfl⟩ <;> refine ⟨k, ?_⟩
          · by_cases hk : k.1 = t
            · have : k = kt := Fin.ext hk; subst this; simp [kt, heq]
            · have : (k.1 < t + 1) ↔ (k.1 < t) := by omega
              simp [this]
          · by_cases hk : k.1 = t
            · have : k = kt := Fin.ext hk; subst this; simp [kt, heq]
            · have : (k.1 < t + 1) ↔ (k.1 < t) := by omega
              simp [this]
        rwa [hsame]
      · have hlt : a kt < h kt := lt_of_le_of_ne (hle kt) heq
        have ha_not : a kt ∉ S t := by
          intro hm
          obtain ⟨k, _, hk⟩ := mem_image.mp hm
          split_ifs at hk with hkt
          · have hlt' : k < kt := hkt
            exact (ne_of_lt (a.strictMono hlt')) hk
          · have hle' : kt ≤ k := not_lt.mp hkt
            have hle_val : h kt ≤ h k := h.monotone hle'
            exact not_lt_of_ge hle_val (hk ▸ hlt)
        have hh_mem : h kt ∈ S t := by
          rw [mem_image]
          exact ⟨kt, mem_univ kt, by simp [kt]⟩
        have hshift : insert (a kt) ((S t).erase (h kt)) ∈ F :=
          hsh (S t) hSt (a kt) (h kt) hlt ha_not hh_mem
        have hSt1 : S (t + 1) = insert (a kt) ((S t).erase (h kt)) := by
          ext x
          simp only [S, mem_insert, mem_erase, mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨k, rfl⟩
            by_cases hk : k.1 = t
            · left; have : k = kt := Fin.ext hk; subst this; simp [kt]
            · right
              have hiff : (k.1 < t + 1) ↔ (k.1 < t) := by omega
              have hval : (if k.1 < t + 1 then a k else h k) = (if k.1 < t then a k else h k) := by
                simp [hiff]
              rw [hval]
              refine ⟨?_, k, rfl⟩
              split_ifs with hkt
              · have hlt' : k < kt := hkt
                exact ne_of_lt (lt_trans (a.strictMono hlt') hlt)
              · have hgt : kt < k := by
                  show kt.1 < k.1
                  dsimp [kt]; omega
                exact ne_of_gt (h.strictMono hgt)
          · rintro (rfl | ⟨hne, k, rfl⟩)
            · exact ⟨kt, by simp [kt]⟩
            · refine ⟨k, ?_⟩
              by_cases hk : k.1 = t
              · have : k = kt := Fin.ext hk; subst this
                simp [kt] at hne
              · have hiff : (k.1 < t + 1) ↔ (k.1 < t) := by omega
                simp [hiff]
        rwa [hSt1]
  rw [← hSℓ]
  exact hstep ℓ le_rfl

/-- Every `H` in a left-shifted `ℓ`-uniform family `L_last` with no `(s + 1)`-matching hits
some prefix `[i * (s + 1) - 1]` (`1 ≤ i ≤ ℓ`) in at least `i` vertices. -/
lemma exists_prefix_crossing {y ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (hy : ℓ * (s + 1) ≤ y)
    {L_last : Finset (Finset (Fin y))}
    (hunif : L_last ⊆ (univ : Finset (Fin y)).powersetCard ℓ)
    (hsh : LeftShifted L_last)
    (hnoM : ¬ L_last.HasHypergraphMatching (s + 1))
    {H : Finset (Fin y)} (hH : H ∈ L_last) :
    ∃ i ∈ Icc 1 ℓ, i ≤ (H.filter (fun x : Fin y => x.1 < i * (s + 1) - 1)).card := by
  by_contra hcon
  push Not at hcon
  have hHcard : H.card = ℓ := (mem_powersetCard.mp (hunif hH)).2
  let h := H.orderEmbOfFin hHcard
  -- For every `k : Fin ℓ`, `(h k).1 ≥ (k.1 + 1) * (s + 1) - 1`.
  have hbound : ∀ k : Fin ℓ, (k.1 + 1) * (s + 1) - 1 ≤ (h k).1 := by
    intro k
    by_contra hlt
    have hlt' : (h k).1 < (k.1 + 1) * (s + 1) - 1 := not_le.mp hlt
    -- All `j ≤ k` satisfy `(h j).1 ≤ (h k).1 < (k.1 + 1) * (s + 1) - 1`, giving `k.1 + 1` vertices!
    let pref : Finset (Fin y) := (univ.filter (fun j : Fin ℓ => j.1 ≤ k.1)).image h
    have hpref_sub : pref ⊆ H.filter (fun x : Fin y => x.1 < (k.1 + 1) * (s + 1) - 1) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hjk : j ≤ k := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨orderEmbOfFin_mem H hHcard j, ?_⟩
      exact lt_of_le_of_lt (h.monotone hjk) hlt'
    have hpref_card : pref.card = k.1 + 1 := by
      rw [card_image_of_injective _ h.injective]
      have heq : (univ : Finset (Fin ℓ)).filter (fun j : Fin ℓ => j.1 ≤ k.1) =
          (univ : Finset (Fin ℓ)).filter (fun j : Fin ℓ => j.1 < k.1 + 1) := by
        ext j; simp
      rw [heq]
      exact OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_lt (k.1 + 1) (by omega)
    have hlt_i := hcon (k.1 + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
    have hle_i := card_le_card hpref_sub
    rw [hpref_card] at hle_i
    omega
  -- Construct the `(s + 1)` pairwise disjoint `ℓ`-sets `A m = {m + k * (s + 1) | k : Fin ℓ}` in `L_last`.
  let emb (m : Fin (s + 1)) : Fin ℓ ↪o Fin y :=
    { toFun := fun k => ⟨m.1 + k.1 * (s + 1), by
        have hk : k.1 + 1 ≤ ℓ := k.2
        have h1 : (k.1 + 1) * (s + 1) ≤ ℓ * (s + 1) := Nat.mul_le_mul_right (s + 1) hk
        have hm : m.1 < s + 1 := m.2
        nlinarith⟩
      inj' := by
        intro k1 k2 h12
        have hv : m.1 + k1.1 * (s + 1) = m.1 + k2.1 * (s + 1) := congrArg Fin.val h12
        have hmul : k1.1 * (s + 1) = k2.1 * (s + 1) := by omega
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hmul)
      map_rel_iff' := by
        intro k1 k2
        change m.1 + k1.1 * (s + 1) ≤ m.1 + k2.1 * (s + 1) ↔ k1.1 ≤ k2.1
        constructor <;> intro hle <;> nlinarith }
  let A (m : Fin (s + 1)) : Finset (Fin y) := univ.map (emb m).toEmbedding
  have hAcard : ∀ m, (A m).card = ℓ := by
    intro m; simp [A]
  have hAmem : ∀ m, A m ∈ L_last := by
    intro m
    apply mem_of_leftShifted_of_le hsh hH (hAcard m) hHcard
    intro k
    have hemb : ⇑((A m).orderEmbOfFin (hAcard m)) = ⇑(emb m) :=
      (Finset.orderEmbOfFin_unique (hAcard m)
        (fun j => mem_map.mpr ⟨j, mem_univ j, rfl⟩) (emb m).strictMono).symm
    change ((A m).orderEmbOfFin (hAcard m) k).1 ≤ (h k).1
    rw [hemb]
    have hval : (emb m k).1 = m.1 + k.1 * (s + 1) := rfl
    rw [hval]
    have hbk := hbound k
    have hm : m.1 ≤ s := by omega
    have : (k.1 + 1) * (s + 1) = k.1 * (s + 1) + s + 1 := by ring
    omega
  have hAdisj : ∀ m1 m2 : Fin (s + 1), m1 ≠ m2 → Disjoint (A m1) (A m2) := by
    intro m1 m2 hne
    rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨k1, _, rfl⟩ := mem_map.mp hx1
    obtain ⟨k2, _, hk2⟩ := mem_map.mp hx2
    have hv : m2.1 + k2.1 * (s + 1) = m1.1 + k1.1 * (s + 1) := congrArg Fin.val hk2
    have hmod := congrArg (· % (s + 1)) hv
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt m1.2, Nat.mod_eq_of_lt m2.2] at hmod
    exact hne (Fin.ext hmod.symm)
  have hAinj : Function.Injective A := by
    intro m1 m2 heq
    by_contra hne
    have hd := hAdisj m1 m2 hne
    rw [heq, disjoint_self_iff_empty] at hd
    have hneA : (A m2).Nonempty := card_pos.mp (by rw [hAcard]; omega)
    exact hneA.ne_empty hd
  apply hnoM
  refine ⟨univ.image A, ?_, ?_, ?_⟩
  · intro E hE
    obtain ⟨m, _, rfl⟩ := mem_image.mp hE
    exact hAmem m
  · rw [card_image_of_injective _ hAinj, card_univ, Fintype.card_fin]
  · rw [coe_image]
    rintro X ⟨m1, _, rfl⟩ Y ⟨m2, _, rfl⟩ hXY
    exact hAdisj m1 m2 (fun h => hXY (by rw [h]))

/-- **Sharp Disjoint-Crossing Shadow Bound:**
If `G ⊆ univ.powersetCard (ℓ + 1)` and `L_last ⊆ univ.powersetCard ℓ` on `Fin y` (`y ≥ ℓ*(s+1)`)
satisfy `∂G ⊆ L_last`, `L_last` left-shifted, and `¬ L_last.HasHypergraphMatching (s + 1)`, then
`(ℓ + 1) * G.card ≤ (ℓ * s - 1) * L_last.card`. -/
theorem sharp_shadow_bound {y ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (hy : ℓ * (s + 1) ≤ y)
    {G L_last : Finset (Finset (Fin y))}
    (hG : G ⊆ (univ : Finset (Fin y)).powersetCard (ℓ + 1))
    (hL : L_last ⊆ (univ : Finset (Fin y)).powersetCard ℓ)
    (hshadow : ∀ E ∈ G, ∀ x ∈ E, E.erase x ∈ L_last)
    (hsh : LeftShifted L_last)
    (hnoM : ¬ L_last.HasHypergraphMatching (s + 1)) :
    (ℓ + 1) * G.card ≤ (ℓ * s - 1) * L_last.card := by
  classical
  -- Prefix-crossing index sets for `E ∈ G` and `H ∈ L_last`.
  let prefCount (S : Finset (Fin y)) (i : ℕ) : ℕ :=
    (S.filter (fun x : Fin y => x.1 < i * (s + 1) - 1)).card
  let crossG (E : Finset (Fin y)) : Finset ℕ :=
    (Icc 1 ℓ).filter (fun i => i + 1 ≤ prefCount E i)
  let crossL (H : Finset (Fin y)) : Finset ℕ :=
    (Icc 1 ℓ).filter (fun i => i ≤ prefCount H i)
  have hcrossL_ne : ∀ H ∈ L_last, (crossL H).Nonempty := by
    intro H hH
    obtain ⟨i, hi, hci⟩ := exists_prefix_crossing hℓ hs hy hL hsh hnoM hH
    exact ⟨i, mem_filter.mpr ⟨hi, hci⟩⟩
  have hcrossG_ne : ∀ E ∈ G, (crossG E).Nonempty := by
    intro E hE
    have hEcard : E.card = ℓ + 1 := (mem_powersetCard.mp (hG hE)).2
    have hEne : E.Nonempty := card_pos.mp (by omega)
    let x0 := E.min' hEne
    have hx0E : x0 ∈ E := min'_mem E hEne
    have hHmem : E.erase x0 ∈ L_last := hshadow E hE x0 hx0E
    obtain ⟨i, hi, hci⟩ := exists_prefix_crossing hℓ hs hy hL hsh hnoM hHmem
    have hHpref_ne : ((E.erase x0).filter (fun x : Fin y => x.1 < i * (s + 1) - 1)).Nonempty :=
      card_pos.mp (by have := (mem_Icc.mp hi).1; omega)
    obtain ⟨z, hz⟩ := hHpref_ne
    have hzE : z ∈ E := mem_of_mem_erase (mem_filter.mp hz).1
    have hzlt : z.1 < i * (s + 1) - 1 := (mem_filter.mp hz).2
    have hx0_le : x0.1 ≤ z.1 := Fin.le_iff_val_le_val.mp (min'_le E z hzE)
    have hx0lt : x0.1 < i * (s + 1) - 1 := lt_of_le_of_lt hx0_le hzlt
    have hsub : insert x0 ((E.erase x0).filter (fun x : Fin y => x.1 < i * (s + 1) - 1)) ⊆
        E.filter (fun x : Fin y => x.1 < i * (s + 1) - 1) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact mem_filter.mpr ⟨hx0E, hx0lt⟩
      · exact mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hx').1, (mem_filter.mp hx').2⟩
    have hx0_not : x0 ∉ (E.erase x0).filter (fun x : Fin y => x.1 < i * (s + 1) - 1) := by
      intro hm; exact (notMem_erase x0 E) (mem_filter.mp hm).1
    have hcard_le := card_le_card hsub
    rw [card_insert_of_notMem hx0_not] at hcard_le
    exact ⟨i, mem_filter.mpr ⟨hi, by dsimp [prefCount] at *; omega⟩⟩
  -- Define `imax E` and `hmax H` (0 outside, `∈ Icc 1 ℓ` inside).
  let imax (E : Finset (Fin y)) : ℕ :=
    if h : (crossG E).Nonempty then (crossG E).max' h else 0
  let hmax (H : Finset (Fin y)) : ℕ :=
    if h : (crossL H).Nonempty then (crossL H).max' h else 0
  have himax_spec : ∀ E ∈ G, imax E ∈ Icc 1 ℓ ∧
      prefCount E (imax E) = imax E + 1 ∧
      ∀ j ∈ Icc 1 ℓ, imax E < j → prefCount E j ≤ j := by
    intro E hE
    have hne := hcrossG_ne E hE
    have him : imax E = (crossG E).max' hne := dif_pos hne
    have hmem : imax E ∈ crossG E := him ▸ max'_mem (crossG E) hne
    have hiIcc : imax E ∈ Icc 1 ℓ := (mem_filter.mp hmem).1
    have hge : imax E + 1 ≤ prefCount E (imax E) := (mem_filter.mp hmem).2
    have hmax_le : ∀ j ∈ Icc 1 ℓ, imax E < j → prefCount E j ≤ j := by
      intro j hj hlt
      by_contra hgt
      have hjc : j ∈ crossG E := mem_filter.mpr ⟨hj, by omega⟩
      have := le_max' (crossG E) j hjc
      omega
    have hexact : prefCount E (imax E) = imax E + 1 := by
      by_contra hneq
      have hge2 : imax E + 2 ≤ prefCount E (imax E) := by omega
      by_cases htop : imax E = ℓ
      · have hEcard : E.card = ℓ + 1 := (mem_powersetCard.mp (hG hE)).2
        have hle_E : prefCount E (imax E) ≤ E.card := card_filter_le _ _
        omega
      · have hi1 : imax E + 1 ∈ Icc 1 ℓ := mem_Icc.mpr ⟨by have := (mem_Icc.mp hiIcc).1; omega,
          by have := (mem_Icc.mp hiIcc).2; omega⟩
        have hmono : prefCount E (imax E) ≤ prefCount E (imax E + 1) := by
          apply card_le_card
          intro x hx
          rw [mem_filter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          have : (imax E + 1) * (s + 1) = imax E * (s + 1) + (s + 1) := by ring
          omega
        have hle1 := hmax_le (imax E + 1) hi1 (by omega)
        omega
    exact ⟨hiIcc, hexact, hmax_le⟩
  -- Deleting any prefix vertex of `E ∈ G` lands in `L_last` with `hmax (E.erase v) = imax E`.
  have herase_hmax : ∀ E ∈ G, ∀ v ∈ E, v.1 < imax E * (s + 1) - 1 →
      E.erase v ∈ L_last ∧ hmax (E.erase v) = imax E := by
    intro E hE v hvE hvlt
    have hHmem : E.erase v ∈ L_last := hshadow E hE v hvE
    refine ⟨hHmem, ?_⟩
    obtain ⟨hiIcc, hexact, hgt_le⟩ := himax_spec E hE
    have hne := hcrossL_ne (E.erase v) hHmem
    rw [show hmax (E.erase v) = (crossL (E.erase v)).max' hne from dif_pos hne]
    -- Helper: for any `j ≥ imax E`, deleting `v` lowers `prefCount` by exactly 1.
    have hdrop : ∀ j, imax E ≤ j → prefCount (E.erase v) j + 1 = prefCount E j := by
      intro j hj
      have hvltj : v.1 < j * (s + 1) - 1 := by
        have hmul : imax E * (s + 1) ≤ j * (s + 1) := Nat.mul_le_mul_right (s + 1) hj
        omega
      have heq : (E.erase v).filter (fun x : Fin y => x.1 < j * (s + 1) - 1) =
          (E.filter (fun x : Fin y => x.1 < j * (s + 1) - 1)).erase v := by
        ext x; simp only [mem_filter, mem_erase]; tauto
      have hv_in : v ∈ E.filter (fun x : Fin y => x.1 < j * (s + 1) - 1) :=
        mem_filter.mpr ⟨hvE, hvltj⟩
      dsimp [prefCount]
      rw [heq, card_erase_of_mem hv_in]
      have hpos : 1 ≤ (E.filter (fun x : Fin y => x.1 < j * (s + 1) - 1)).card :=
        card_pos.mpr ⟨v, hv_in⟩
      omega
    have hi_in : imax E ∈ crossL (E.erase v) := by
      rw [mem_filter]
      refine ⟨hiIcc, ?_⟩
      have hd := hdrop (imax E) le_rfl
      omega
    apply le_antisymm
    · rw [max'_le_iff]
      intro j hj
      by_contra hgt
      have hlt : imax E < j := not_le.mp hgt
      have hjIcc : j ∈ Icc 1 ℓ := (mem_filter.mp hj).1
      have hjge : j ≤ prefCount (E.erase v) j := (mem_filter.mp hj).2
      have hd := hdrop j (le_of_lt hlt)
      have hle := hgt_le j hjIcc hlt
      omega
    · exact le_max' (crossL (E.erase v)) (imax E) hi_in
  -- Per-class bound: for each `i ∈ Icc 1 ℓ`, `(i + 1) * |G_i| ≤ (i * s - 1) * |L_i|`.
  let Gc (i : ℕ) : Finset (Finset (Fin y)) := G.filter (fun E => imax E = i)
  let Lc (i : ℕ) : Finset (Finset (Fin y)) := L_last.filter (fun H => hmax H = i)
  have hclass_bound : ∀ i ∈ Icc 1 ℓ, (i + 1) * (Gc i).card ≤ (i * s - 1) * (Lc i).card := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hiℓ : i ≤ ℓ := (mem_Icc.mp hi).2
    -- Incidence set `Iset` of pairs `(E, H) ∈ Gc i × Lc i` with `∃ v ∈ E, v < i*(s+1)-1 ∧ E.erase v = H`.
    let rel (E H : Finset (Fin y)) : Prop :=
      ∃ v ∈ E, v.1 < i * (s + 1) - 1 ∧ E.erase v = H
    have hLHS : ∑ E ∈ Gc i, ((Lc i).filter (fun H => rel E H)).card = (i + 1) * (Gc i).card := by
      have hdeg : ∀ E ∈ Gc i, ((Lc i).filter (fun H => rel E H)).card = i + 1 := by
        intro E hE
        have hEG : E ∈ G := (mem_filter.mp hE).1
        have hEi : imax E = i := (mem_filter.mp hE).2
        have hprefE : prefCount E i = i + 1 := hEi ▸ (himax_spec E hEG).2.1
        have himg : (Lc i).filter (fun H => rel E H) =
            (E.filter (fun v : Fin y => v.1 < i * (s + 1) - 1)).image (fun v => E.erase v) := by
          ext H
          simp only [mem_filter, mem_image, rel]
          constructor
          · rintro ⟨_, v, hvE, hvlt, rfl⟩
            exact ⟨v, ⟨hvE, hvlt⟩, rfl⟩
          · rintro ⟨v, ⟨hvE, hvlt⟩, rfl⟩
            have her := herase_hmax E hEG v hvE (hEi.symm ▸ hvlt)
            refine ⟨mem_filter.mpr ⟨her.1, by rw [her.2, hEi]⟩, v, hvE, hvlt, rfl⟩
        rw [himg, card_image_of_injOn]
        · exact hprefE
        · intro v1 hv1 v2 hv2 heq
          dsimp only at heq
          have hv1E : v1 ∈ E := (mem_filter.mp (mem_coe.mp hv1)).1
          have hv2E : v2 ∈ E := (mem_filter.mp (mem_coe.mp hv2)).1
          by_contra hne
          have h1 : v1 ∈ E.erase v2 := mem_erase.mpr ⟨hne, hv1E⟩
          rw [← heq] at h1
          exact (notMem_erase v1 E) h1
      rw [sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_comm]
    have hRHS : ∑ H ∈ Lc i, ((Gc i).filter (fun E => rel E H)).card ≤ (i * s - 1) * (Lc i).card := by
      have hdeg : ∀ H ∈ Lc i, ((Gc i).filter (fun E => rel E H)).card ≤ i * s - 1 := by
        intro H hH
        have hHL : H ∈ L_last := (mem_filter.mp hH).1
        have hHi : hmax H = i := (mem_filter.mp hH).2
        have hne := hcrossL_ne H hHL
        have hmem_i : i ∈ crossL H := by
          have : hmax H = (crossL H).max' hne := dif_pos hne
          rw [← hHi, this]
          exact max'_mem (crossL H) hne
        have hHpref : i ≤ prefCount H i := (mem_filter.mp hmem_i).2
        let P : Finset (Fin y) := (univ : Finset (Fin y)).filter (fun v : Fin y => v.1 < i * (s + 1) - 1)
        have hPcard : P.card = i * (s + 1) - 1 := by
          apply OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.card_lt
          have : i * (s + 1) ≤ ℓ * (s + 1) := Nat.mul_le_mul_right (s + 1) hiℓ
          omega
        have hsub : (Gc i).filter (fun E => rel E H) ⊆ (P \ H).image (fun v => insert v H) := by
          intro E hE
          obtain ⟨v, hvE, hvlt, her⟩ := (mem_filter.mp hE).2
          rw [mem_image]
          refine ⟨v, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ v, hvlt⟩, ?_⟩, ?_⟩
          · rw [← her]; exact notMem_erase v E
          · rw [← her, insert_erase hvE]
        have hle1 : ((Gc i).filter (fun E => rel E H)).card ≤ (P \ H).card :=
          (card_le_card hsub).trans card_image_le
        have hPH : P ∩ H = H.filter (fun v : Fin y => v.1 < i * (s + 1) - 1) := by
          ext v; simp [P, and_comm]
        have hsdiff := card_sdiff_add_card_inter P H
        rw [hPcard, hPH] at hsdiff
        dsimp [prefCount] at hHpref
        have hmul : i * (s + 1) = i * s + i := by ring
        omega
      calc ∑ H ∈ Lc i, ((Gc i).filter (fun E => rel E H)).card
          ≤ ∑ _H ∈ Lc i, (i * s - 1) := sum_le_sum hdeg
        _ = (i * s - 1) * (Lc i).card := by rw [sum_const, smul_eq_mul, mul_comm]
    -- Double-counting equality.
    have hdouble : ∑ E ∈ Gc i, ((Lc i).filter (fun H => rel E H)).card =
        ∑ H ∈ Lc i, ((Gc i).filter (fun E => rel E H)).card := by
      simp_rw [card_filter]
      exact sum_comm
    omega
  -- Scale each class from `(i + 1, i*s - 1)` to `(ℓ + 1, ℓ*s - 1)` and sum over `i ∈ Icc 1 ℓ`.
  have hscaled : ∀ i ∈ Icc 1 ℓ, (ℓ + 1) * (Gc i).card ≤ (ℓ * s - 1) * (Lc i).card := by
    intro i hi
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    have hiℓ : i ≤ ℓ := (mem_Icc.mp hi).2
    have hcb := hclass_bound i hi
    have hcross : (ℓ + 1) * (i * s - 1) ≤ (i + 1) * (ℓ * s - 1) := by
      have his : 1 ≤ i * s := Nat.mul_pos hi1 hs
      have hℓs : 1 ≤ ℓ * s := Nat.mul_pos hℓ hs
      zify [his, hℓs]
      nlinarith
    have hmul : (i + 1) * ((ℓ + 1) * (Gc i).card) ≤ (i + 1) * ((ℓ * s - 1) * (Lc i).card) := by
      calc (i + 1) * ((ℓ + 1) * (Gc i).card)
          = (ℓ + 1) * ((i + 1) * (Gc i).card) := by ring
        _ ≤ (ℓ + 1) * ((i * s - 1) * (Lc i).card) := Nat.mul_le_mul_left (ℓ + 1) hcb
        _ = ((ℓ + 1) * (i * s - 1)) * (Lc i).card := by ring
        _ ≤ ((i + 1) * (ℓ * s - 1)) * (Lc i).card := Nat.mul_le_mul_right (Lc i).card hcross
        _ = (i + 1) * ((ℓ * s - 1) * (Lc i).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hsum_G : ∑ i ∈ Icc 1 ℓ, (Gc i).card = G.card := by
    rw [← card_eq_sum_card_fiberwise (f := imax) (t := Icc 1 ℓ)]
    intro E hE
    exact mem_coe.mpr (himax_spec E hE).1
  have hsum_L : ∑ i ∈ Icc 1 ℓ, (Lc i).card ≤ L_last.card := by
    have hdisj : (↑(Icc 1 ℓ) : Set ℕ).PairwiseDisjoint Lc := by
      intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro H hHi hHj
      have h1 := (mem_filter.mp hHi).2
      have h2 := (mem_filter.mp hHj).2
      exact hij (h1.symm.trans h2)
    rw [← card_biUnion hdisj]
    apply card_le_card
    intro H hH
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hH
    exact (mem_filter.mp hi).1
  calc (ℓ + 1) * G.card
      = (ℓ + 1) * ∑ i ∈ Icc 1 ℓ, (Gc i).card := by rw [hsum_G]
    _ = ∑ i ∈ Icc 1 ℓ, (ℓ + 1) * (Gc i).card := by rw [mul_sum]
    _ ≤ ∑ i ∈ Icc 1 ℓ, (ℓ * s - 1) * (Lc i).card := sum_le_sum hscaled
    _ = (ℓ * s - 1) * ∑ i ∈ Icc 1 ℓ, (Lc i).card := by rw [← mul_sum]
    _ ≤ (ℓ * s - 1) * L_last.card := Nat.mul_le_mul_left _ hsum_L

/-- Cleared-denominator form of the sharp shadow bound (no division by `|L_last|`):
`(L_last.card + G.card) * (ℓ + 1) ≤ ℓ * (s + 1) * L_last.card`. -/
theorem sharp_shadow_cleared {y ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s) (hy : ℓ * (s + 1) ≤ y)
    {G L_last : Finset (Finset (Fin y))}
    (hG : G ⊆ (univ : Finset (Fin y)).powersetCard (ℓ + 1))
    (hL : L_last ⊆ (univ : Finset (Fin y)).powersetCard ℓ)
    (hshadow : ∀ E ∈ G, ∀ x ∈ E, E.erase x ∈ L_last)
    (hsh : LeftShifted L_last)
    (hnoM : ¬ L_last.HasHypergraphMatching (s + 1)) :
    (L_last.card + G.card) * (ℓ + 1) ≤ ℓ * (s + 1) * L_last.card := by
  have hshb := sharp_shadow_bound hℓ hs hy hG hL hshadow hsh hnoM
  have hℓs : 1 ≤ ℓ * s := Nat.mul_pos hℓ hs
  have hsum : (ℓ + 1) + (ℓ * s - 1) = ℓ * (s + 1) := by
    have : ℓ * (s + 1) = ℓ * s + ℓ := by ring
    omega
  calc (L_last.card + G.card) * (ℓ + 1)
      = (ℓ + 1) * L_last.card + (ℓ + 1) * G.card := by ring
    _ ≤ (ℓ + 1) * L_last.card + (ℓ * s - 1) * L_last.card := Nat.add_le_add_left hshb _
    _ = ((ℓ + 1) + (ℓ * s - 1)) * L_last.card := by ring
    _ = ℓ * (s + 1) * L_last.card := by rw [hsum]

/- ## Section 3: Trace Split + Exact Pascal Counting & Master Rank-Reduction Step -/

/-- Exact Pascal counting on `Fin n`: `(ℓ + 1)`-subsets meeting `T = {0, ..., s}` in at least 2
vertices, plus `s * (n - s - 1).choose ℓ`, plus `(n - s).choose (ℓ + 1)`, equals (at most)
`n.choose (ℓ + 1)`. -/
lemma pascal_trace_count (n ℓ s : ℕ) (hsn : s + 1 ≤ n) :
    (((univ : Finset (Fin n)).powersetCard (ℓ + 1)).filter
        (fun E => 2 ≤ (E.filter (fun x : Fin n => x.1 < s + 1)).card)).card +
      s * (n - (s + 1)).choose ℓ + (n - s).choose (ℓ + 1) ≤ n.choose (ℓ + 1) := by
  let Y : Finset (Fin n) := (univ : Finset (Fin n)).filter (fun x : Fin n => s + 1 ≤ x.1)
  have hYcard : Y.card = n - (s + 1) := card_filter_ge_fin n (s + 1) hsn
  let fam0 : Finset (Finset (Fin n)) := Y.powersetCard (ℓ + 1)
  let fam1 (i : Fin (s + 1)) : Finset (Finset (Fin n)) :=
    (Y.powersetCard ℓ).image (insert ⟨i.1, lt_of_lt_of_le i.2 hsn⟩)
  have h1_card : ∀ i : Fin (s + 1), (fam1 i).card = (n - (s + 1)).choose ℓ := by
    intro i
    rw [card_image_of_injOn]
    · rw [card_powersetCard, hYcard]
    · intro B hB C hC hBC
      have hB' := (mem_powersetCard.mp (mem_coe.mp hB)).1
      have hC' := (mem_powersetCard.mp (mem_coe.mp hC)).1
      have hiB : (⟨i.1, lt_of_lt_of_le i.2 hsn⟩ : Fin n) ∉ B := fun hm => by
        have h1 : s + 1 ≤ i.1 := (mem_filter.mp (hB' hm)).2
        have h2 : i.1 < s + 1 := i.2
        omega
      have hiC : (⟨i.1, lt_of_lt_of_le i.2 hsn⟩ : Fin n) ∉ C := fun hm => by
        have h1 : s + 1 ≤ i.1 := (mem_filter.mp (hC' hm)).2
        have h2 : i.1 < s + 1 := i.2
        omega
      rw [← erase_insert hiB, ← erase_insert hiC, hBC]
  have h1_disj : (↑(univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint fam1 := by
    intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro E hEi hEj
    obtain ⟨B, _, rfl⟩ := mem_image.mp hEi
    obtain ⟨C, hC, hCB⟩ := mem_image.mp hEj
    have hi_in : (⟨i.1, lt_of_lt_of_le i.2 hsn⟩ : Fin n) ∈ insert ⟨j.1, lt_of_lt_of_le j.2 hsn⟩ C := by
      rw [hCB]; exact mem_insert_self _ _
    rcases mem_insert.mp hi_in with h | h
    · exact hij (Fin.ext (congrArg (Fin.val (n := n)) h))
    · have h1 : s + 1 ≤ i.1 := (mem_filter.mp ((mem_powersetCard.mp hC).1 h)).2
      have h2 : i.1 < s + 1 := i.2
      omega
  have h01_disj : Disjoint fam0 ((univ : Finset (Fin (s + 1))).biUnion fam1) := by
    rw [disjoint_left]
    intro E hE0 hE1
    obtain ⟨i, _, hEi⟩ := mem_biUnion.mp hE1
    obtain ⟨B, _, rfl⟩ := mem_image.mp hEi
    have hmem := (mem_powersetCard.mp hE0).1 (mem_insert_self ⟨i.1, lt_of_lt_of_le i.2 hsn⟩ B)
    have h1 : s + 1 ≤ i.1 := (mem_filter.mp hmem).2
    have h2 : i.1 < s + 1 := i.2
    omega
  have hsub : fam0 ∪ (univ : Finset (Fin (s + 1))).biUnion fam1 ⊆
      ((univ : Finset (Fin n)).powersetCard (ℓ + 1)).filter
        (fun E => ¬ 2 ≤ (E.filter (fun x : Fin n => x.1 < s + 1)).card) := by
    intro E hE
    rcases mem_union.mp hE with h0 | h1
    · have h0' := mem_powersetCard.mp h0
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, h0'.2⟩, ?_⟩
      have hemp : E.filter (fun x : Fin n => x.1 < s + 1) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        have h1 := (mem_filter.mp (h0'.1 (mem_filter.mp hx).1)).2
        have h2 := (mem_filter.mp hx).2
        omega
      rw [hemp, card_empty]; omega
    · obtain ⟨i, _, hEi⟩ := mem_biUnion.mp h1
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hEi
      have hB' := mem_powersetCard.mp hB
      have hiB : (⟨i.1, lt_of_lt_of_le i.2 hsn⟩ : Fin n) ∉ B := fun hm => by
        have h1 : s + 1 ≤ i.1 := (mem_filter.mp (hB'.1 hm)).2
        have h2 : i.1 < s + 1 := i.2
        omega
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_insert_of_notMem hiB, hB'.2]
      · have hle1 : (insert (⟨i.1, lt_of_lt_of_le i.2 hsn⟩ : Fin n) B).filter
            (fun x : Fin n => x.1 < s + 1) ⊆ {⟨i.1, lt_of_lt_of_le i.2 hsn⟩} := by
          intro x hx
          rcases mem_insert.mp (mem_filter.mp hx).1 with rfl | hxB
          · exact mem_singleton_self _
          · have := (mem_filter.mp (hB'.1 hxB)).2
            have := (mem_filter.mp hx).2
            omega
        have := card_le_card hle1
        rw [card_singleton] at this
        omega
  have htot := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n)).powersetCard (ℓ + 1))
    (fun E => 2 ≤ (E.filter (fun x : Fin n => x.1 < s + 1)).card)
  rw [card_powersetCard, card_univ, Fintype.card_fin] at htot
  have hle_sub := card_le_card hsub
  rw [card_union_of_disjoint h01_disj, card_biUnion h1_disj,
    sum_congr rfl (fun i _ => h1_card i), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, card_powersetCard, hYcard] at hle_sub
  have hpascal : (n - s).choose (ℓ + 1) = (n - (s + 1)).choose (ℓ + 1) + (n - (s + 1)).choose ℓ := by
    have hns : n - s = (n - (s + 1)) + 1 := by omega
    rw [hns, Nat.choose_succ_succ]
    ring
  have hsplit : (s + 1) * (n - (s + 1)).choose ℓ =
      s * (n - (s + 1)).choose ℓ + (n - (s + 1)).choose ℓ := by ring
  omega

/-- **Pure-`ℕ` Master Bucket–Chebyshev Rank-Reduction Step:**
For `ℓ ≥ 1`, `s ≥ 1`, `y = n - (s + 1) ≥ ℓ * (s + 1)`, if Star EMC holds at `(y, ℓ, s)` and the
binomial ratio bound `ℓ * (s + 1) * y.choose ℓ ≤ ((2 * ℓ + 1) * s + ℓ) * (y - s).choose ℓ` holds,
then every `(ℓ + 1)`-uniform family `F` on `Fin n` with no `(s + 1)`-matching satisfies
`F.card ≤ n.choose (ℓ + 1) - (n - s).choose (ℓ + 1)`. -/
theorem bucket_chebyshev_step {n ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hs : 1 ≤ s)
    (hsn : s + 1 ≤ n)
    (hy_ge : ℓ * (s + 1) ≤ n - (s + 1))
    (hstar_prev : ∀ G : Finset (Finset (Fin (n - (s + 1)))),
      G ⊆ (univ : Finset (Fin (n - (s + 1)))).powersetCard ℓ →
      ¬ G.HasHypergraphMatching (s + 1) →
      G.card ≤ (n - (s + 1)).choose ℓ - (n - (s + 1) - s).choose ℓ)
    (hratio : ℓ * (s + 1) * (n - (s + 1)).choose ℓ ≤
      ((2 * ℓ + 1) * s + ℓ) * (n - (s + 1) - s).choose ℓ)
    (F0 : Finset (Finset (Fin n)))
    (hF0 : F0 ⊆ (univ : Finset (Fin n)).powersetCard (ℓ + 1))
    (hM0 : ¬ F0.HasHypergraphMatching (s + 1)) :
    F0.card ≤ n.choose (ℓ + 1) - (n - s).choose (ℓ + 1) := by
  classical
  -- Step 1: Pass to a left-shifted family `F` of the same card.
  obtain ⟨F, hFcard, hFunif, hFM, hFcomp⟩ :=
    OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.exists_shifted (ℓ + 1) (s + 1) F0
      (fun E hE => (mem_powersetCard.mp (hF0 hE)).2) hM0
  have hFsh : LeftShifted F := leftShifted_of_compression F hFcomp
  rw [← hFcard]
  -- Step 2: Trace split on `T = {0, ..., s}` and `Y = {s+1, ..., n-1} ≃ Fin y`.
  set y := n - (s + 1)
  have hsy : s ≤ y := by nlinarith
  let embY : Fin y ↪ Fin n :=
    { toFun := fun k => ⟨k.1 + (s + 1), by omega⟩
      inj' := fun a b h => Fin.ext (by
        have hval : a.1 + (s + 1) = b.1 + (s + 1) := congrArg (Fin.val (n := n)) h
        omega) }
  let liftSet (A : Finset (Fin y)) : Finset (Fin n) := A.map embY
  let G : Finset (Finset (Fin y)) :=
    ((univ : Finset (Fin y)).powersetCard (ℓ + 1)).filter (fun A => liftSet A ∈ F)
  let L (i : Fin (s + 1)) : Finset (Finset (Fin y)) :=
    ((univ : Finset (Fin y)).powersetCard ℓ).filter
      (fun A => insert ⟨i.1, lt_of_lt_of_le i.2 hsn⟩ (liftSet A) ∈ F)
  let F_ge2 : Finset (Finset (Fin n)) :=
    F.filter (fun E => 2 ≤ (E.filter (fun x : Fin n => x.1 < s + 1)).card)
  -- Helper: any subset of `Fin n` avoiding `T` comes from `liftSet`.
  have hpull : ∀ E : Finset (Fin n), (∀ x ∈ E, s + 1 ≤ x.1) →
      ∃ A : Finset (Fin y), A.card = E.card ∧ liftSet A = E := by
    intro E hE
    let A : Finset (Fin y) := E.attach.image (fun x => ⟨x.1.1 - (s + 1), by
      have hx := hE x.1 x.2; have := x.1.isLt; omega⟩)
    have hlift : liftSet A = E := by
      ext z
      simp only [liftSet, A, mem_map, mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        have hws := hE w hw
        convert hw using 1
        apply Fin.ext; change w.1 - (s + 1) + (s + 1) = w.1; omega
      · intro hz
        have hzs := hE z hz
        refine ⟨⟨z.1 - (s + 1), by omega⟩, ⟨z, hz, rfl⟩, ?_⟩
        apply Fin.ext; change z.1 - (s + 1) + (s + 1) = z.1; omega
    refine ⟨A, ?_, hlift⟩
    have := congrArg Finset.card hlift
    simpa [liftSet] using this
  -- Partition `F` into `F_ge2`, `G.image liftSet`, and `L i` images.
  have hF_card_le : F.card ≤ F_ge2.card + (∑ i : Fin (s + 1), (L i).card) + G.card := by
    let F0' := G.image liftSet
    let F1' (i : Fin (s + 1)) := (L i).image (fun A => insert ⟨i.1, lt_of_lt_of_le i.2 hsn⟩ (liftSet A))
    have hF_sub : F ⊆ F_ge2 ∪ ((univ : Finset (Fin (s + 1))).biUnion F1' ∪ F0') := by
      intro E hE
      rw [mem_union]
      by_cases h2 : 2 ≤ (E.filter (fun x : Fin n => x.1 < s + 1)).card
      · left; exact mem_filter.mpr ⟨hE, h2⟩
      · right; rw [mem_union]
        have hcardT : (E.filter (fun x : Fin n => x.1 < s + 1)).card ≤ 1 := by omega
        by_cases h0 : (E.filter (fun x : Fin n => x.1 < s + 1)).card = 0
        · right
          have hall : ∀ x ∈ E, s + 1 ≤ x.1 := by
            intro x hx
            by_contra hlt
            have hne : (E.filter (fun z : Fin n => z.1 < s + 1)).Nonempty :=
              ⟨x, mem_filter.mpr ⟨hx, not_le.mp hlt⟩⟩
            have := card_pos.mpr hne
            omega
          obtain ⟨A, hAcard, hAlift⟩ := hpull E hall
          rw [mem_image]
          exact ⟨A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hAcard.trans (hFunif E hE)⟩,
            hAlift.symm ▸ hE⟩, hAlift⟩
        · left
          have h1 : (E.filter (fun x : Fin n => x.1 < s + 1)).card = 1 := by omega
          obtain ⟨v, hv⟩ := card_eq_one.mp h1
          have hv_mem : v ∈ E.filter (fun x : Fin n => x.1 < s + 1) := by rw [hv]; simp
          have hvE : v ∈ E := (mem_filter.mp hv_mem).1
          have hvlt : v.1 < s + 1 := (mem_filter.mp hv_mem).2
          have hall : ∀ x ∈ E.erase v, s + 1 ≤ x.1 := by
            intro x hx
            by_contra hlt
            have hx_in : x ∈ E.filter (fun z : Fin n => z.1 < s + 1) :=
              mem_filter.mpr ⟨mem_of_mem_erase hx, not_le.mp hlt⟩
            rw [hv, mem_singleton] at hx_in
            exact (mem_erase.mp hx).1 hx_in
          obtain ⟨A, hAcard, hAlift⟩ := hpull (E.erase v) hall
          have hAℓ : A.card = ℓ := by
            rw [hAcard, card_erase_of_mem hvE, hFunif E hE]; omega
          have hE_eq : insert (⟨v.1, lt_of_lt_of_le hvlt hsn⟩ : Fin n) (liftSet A) = E := by
            rw [hAlift]
            convert insert_erase hvE
          rw [mem_biUnion]
          refine ⟨⟨v.1, hvlt⟩, mem_univ _, mem_image.mpr ⟨A, mem_filter.mpr
            ⟨mem_powersetCard.mpr ⟨subset_univ _, hAℓ⟩, hE_eq.symm ▸ hE⟩, hE_eq⟩⟩
    calc F.card
        ≤ (F_ge2 ∪ ((univ : Finset (Fin (s + 1))).biUnion F1' ∪ F0')).card := card_le_card hF_sub
      _ ≤ F_ge2.card + ((univ : Finset (Fin (s + 1))).biUnion F1' ∪ F0').card := card_union_le _ _
      _ ≤ F_ge2.card + (((univ : Finset (Fin (s + 1))).biUnion F1').card + F0'.card) :=
          Nat.add_le_add_left (card_union_le _ _) _
      _ ≤ F_ge2.card + ((∑ i : Fin (s + 1), (F1' i).card) + G.card) := by
          have h1 := card_biUnion_le (s := (univ : Finset (Fin (s + 1)))) (t := F1')
          have h2 : F0'.card ≤ G.card := card_image_le
          omega
      _ ≤ F_ge2.card + ((∑ i : Fin (s + 1), (L i).card) + G.card) := by
          have h1 : ∑ i : Fin (s + 1), (F1' i).card ≤ ∑ i : Fin (s + 1), (L i).card :=
            sum_le_sum fun i _ => card_image_le
          omega
      _ = F_ge2.card + (∑ i : Fin (s + 1), (L i).card) + G.card := by omega
  -- Properties of `L` and `G`.
  have hLunif : ∀ i, L i ⊆ (univ : Finset (Fin y)).powersetCard ℓ := fun i => filter_subset _ _
  have hGunif : G ⊆ (univ : Finset (Fin y)).powersetCard (ℓ + 1) := filter_subset _ _
  have hLnest : ∀ i j : Fin (s + 1), i ≤ j → L j ⊆ L i := by
    intro i j hij A hA
    by_cases heq : i = j
    · subst heq; exact hA
    · have hlt : i < j := lt_of_le_of_ne hij heq
      have hA' := mem_filter.mp hA
      refine mem_filter.mpr ⟨hA'.1, ?_⟩
      let vi : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hsn⟩
      let vj : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hsn⟩
      have hvij : vi < vj := hlt
      have hvi_not : vi ∉ insert vj (liftSet A) := by
        intro hm
        rcases mem_insert.mp hm with h | h
        · exact (ne_of_lt hlt) (Fin.ext (congrArg (Fin.val (n := n)) h))
        · obtain ⟨z, _, hz⟩ := mem_map.mp h
          have : z.1 + (s + 1) = i.1 := congrArg (Fin.val (n := n)) hz
          have := i.isLt; omega
      have hshift := hFsh _ hA'.2 vi vj hvij hvi_not (mem_insert_self _ _)
      have hvj_not : vj ∉ liftSet A := by
        intro hm
        obtain ⟨z, _, hz⟩ := mem_map.mp hm
        have : z.1 + (s + 1) = j.1 := congrArg Fin.val hz
        have := j.isLt; omega
      rwa [erase_insert hvj_not] at hshift
  have hLno_rainbow : ¬ ∃ f : Fin (s + 1) → Finset (Fin y),
      (∀ i, f i ∈ L i) ∧ Pairwise (fun i j => Disjoint (f i) (f j)) := by
    rintro ⟨f, hfmem, hfdisj⟩
    apply hFM
    let g (i : Fin (s + 1)) : Finset (Fin n) :=
      insert ⟨i.1, lt_of_lt_of_le i.2 hsn⟩ (liftSet (f i))
    have hgdisj : ∀ i j : Fin (s + 1), i ≠ j → Disjoint (g i) (g j) := by
      intro i j hij
      rw [disjoint_left]
      intro x hxi hxj
      rcases mem_insert.mp hxi with rfl | hxi'
      · rcases mem_insert.mp hxj with h | hxj'
        · exact hij (Fin.ext (congrArg (Fin.val (n := n)) h))
        · obtain ⟨z, _, hz⟩ := mem_map.mp hxj'
          have : z.1 + (s + 1) = i.1 := congrArg (Fin.val (n := n)) hz
          have := i.isLt; omega
      · rcases mem_insert.mp hxj with h | hxj'
        · obtain ⟨z, _, hz⟩ := mem_map.mp hxi'
          have : z.1 + (s + 1) = j.1 := congrArg (Fin.val (n := n)) (hz.trans h)
          have := j.isLt; omega
        · exact disjoint_left.mp ((disjoint_map embY).mpr (hfdisj hij)) hxi' hxj'
    have hginj : Function.Injective g := by
      intro i j heq
      by_contra hne
      have hd := hgdisj i j hne
      rw [heq, disjoint_self_iff_empty] at hd
      have : (⟨j.1, lt_of_lt_of_le j.2 hsn⟩ : Fin n) ∈ g j := mem_insert_self _ _
      rw [hd] at this; simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨i, _, rfl⟩ := mem_image.mp hE
      exact (mem_filter.mp (hfmem i)).2
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · rw [coe_image]
      rintro X ⟨i, _, rfl⟩ Y ⟨j, _, rfl⟩ hXY
      exact hgdisj i j (fun h => hXY (by rw [h]))
  have hLlast_sh : LeftShifted (L (Fin.last s)) := by
    intro A hA i j hij hi hj
    have hA' := mem_filter.mp hA
    have hAcard : A.card = ℓ := (mem_powersetCard.mp hA'.1).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_insert_of_notMem (fun hm => hi (mem_of_mem_erase hm)), card_erase_of_mem hj, hAcard]
      omega
    · let vs : Fin n := ⟨(Fin.last s).1, lt_of_lt_of_le (Fin.last s).2 hsn⟩
      have hvs_val : vs.1 = s := rfl
      have hvi_not : embY i ∉ insert vs (liftSet A) := by
        intro hm
        rcases mem_insert.mp hm with h | h
        · have : i.1 + (s + 1) = s := congrArg (Fin.val (n := n)) h; omega
        · obtain ⟨z, hzA, hz⟩ := mem_map.mp h
          exact hi (embY.injective hz ▸ hzA)
      have hvj_mem : embY j ∈ insert vs (liftSet A) :=
        mem_insert_of_mem (mem_map.mpr ⟨j, hj, rfl⟩)
      have hvij : embY i < embY j := by
        show i.1 + (s + 1) < j.1 + (s + 1)
        exact Nat.add_lt_add_right hij (s + 1)
      have hshift := hFsh _ hA'.2 (embY i) (embY j) hvij hvi_not hvj_mem
      have hset : insert (embY i) ((insert vs (liftSet A)).erase (embY j)) =
          insert vs (liftSet (insert i (A.erase j))) := by
        ext x
        simp only [liftSet, mem_insert, mem_erase, mem_map]
        constructor
        · rintro (rfl | ⟨hne, rfl | ⟨z, hzA, rfl⟩⟩)
          · exact Or.inr ⟨i, Or.inl rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨z, Or.inr ⟨fun h => hne (congrArg embY h), hzA⟩, rfl⟩
        · rintro (rfl | ⟨z, hz, rfl⟩)
          · refine Or.inr ⟨?_, Or.inl rfl⟩
            intro h; have : s = j.1 + (s + 1) := congrArg (Fin.val (n := n)) h; omega
          · rcases hz with rfl | ⟨hzne, hzA⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨fun h => hzne (embY.injective h), Or.inr ⟨z, hzA, rfl⟩⟩
      rwa [hset] at hshift
  have hLlast_noM : ¬ (L (Fin.last s)).HasHypergraphMatching (s + 1) := by
    rintro ⟨M, hMsub, hMcard, hMdisj⟩
    have hcard_eq : Fintype.card (Fin (s + 1)) = Fintype.card M := by
      simp [Fintype.card_coe, hMcard]
    let e : Fin (s + 1) ≃ M := Fintype.equivOfCardEq hcard_eq
    apply hLno_rainbow
    refine ⟨fun i => (e i).1, ?_, ?_⟩
    · intro i
      exact hLnest i (Fin.last s) (Fin.le_last i) (hMsub (e i).2)
    · intro i j hij
      exact hMdisj (mem_coe.mpr (e i).2) (mem_coe.mpr (e j).2)
        (fun h => hij (e.injective (Subtype.ext h)))
  have hshadow : ∀ E ∈ G, ∀ x ∈ E, E.erase x ∈ L (Fin.last s) := by
    intro E hE x hxE
    have hE' := mem_filter.mp hE
    have hEcard : E.card = ℓ + 1 := (mem_powersetCard.mp hE'.1).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
    · rw [card_erase_of_mem hxE, hEcard]; omega
    · let vs : Fin n := ⟨(Fin.last s).1, lt_of_lt_of_le (Fin.last s).2 hsn⟩
      have hvs_lt : vs < embY x := by show s < x.1 + (s + 1); omega
      have hvs_not : vs ∉ liftSet E := by
        intro hm
        obtain ⟨z, _, hz⟩ := mem_map.mp hm
        have : z.1 + (s + 1) = s := congrArg (Fin.val (n := n)) hz; omega
      have hx_mem : embY x ∈ liftSet E := mem_map.mpr ⟨x, hxE, rfl⟩
      have hshift := hFsh _ hE'.2 vs (embY x) hvs_lt hvs_not hx_mem
      have hset : (liftSet E).erase (embY x) = liftSet (E.erase x) := by
        ext z
        simp only [liftSet, mem_erase, mem_map]
        constructor
        · rintro ⟨hne, w, hwE, rfl⟩
          exact ⟨w, ⟨fun h => hne (congrArg embY h), hwE⟩, rfl⟩
        · rintro ⟨w, ⟨hwne, hwE⟩, rfl⟩
          exact ⟨fun h => hwne (embY.injective h), w, hwE, rfl⟩
      rwa [hset] at hshift
  -- Step 3: Combine `BucketRainbowNested`, `sharp_shadow_cleared`, and `hratio` in pure `ℕ`!
  have hbucket := bucket_rainbow_nested_emc hℓ hsy L hLunif hLnest hLno_rainbow hstar_prev
  have hshad := sharp_shadow_cleared hℓ hs hy_ge hGunif (hLunif (Fin.last s)) hshadow hLlast_sh hLlast_noM
  set M := y.choose ℓ
  set C := (y - s).choose ℓ
  set D := ∑ i : Fin s, (M - (L i.castSucc).card)
  set b := (L (Fin.last s)).card
  set g := G.card
  have hC_lt_M : C < M := by
    have hlt1 : y - s < y := by omega
    have hℓle : ℓ ≤ y := by nlinarith
    have hprev : (y - s).choose ℓ ≤ (y - 1).choose ℓ := Nat.choose_le_choose ℓ (by omega)
    have hsucc : y.choose ℓ = (y - 1).choose ℓ + (y - 1).choose (ℓ - 1) := by
      have hy1 : y = (y - 1) + 1 := by omega
      have hℓ1 : ℓ = (ℓ - 1) + 1 := by omega
      conv_lhs => rw [hy1, hℓ1]
      rw [Nat.choose_succ_succ, add_comm, show (ℓ - 1).succ = ℓ by omega]
    have hpos : 0 < (y - 1).choose (ℓ - 1) := Nat.choose_pos (by omega)
    omega
  have hratio' : ℓ * (s + 1) * (M - C) ≤ (ℓ + 1) * s * C := by
    have hCle : C ≤ M := le_of_lt hC_lt_M
    have hmul_sub : ℓ * (s + 1) * (M - C) + ℓ * (s + 1) * C = ℓ * (s + 1) * M := by
      rw [← mul_add, Nat.sub_add_cancel hCle]
    have hrhs : ((2 * ℓ + 1) * s + ℓ) * C = ℓ * (s + 1) * C + (ℓ + 1) * s * C := by ring
    omega
  have hmain_mul : ((ℓ + 1) * (M - C)) * (b + g) ≤ ((ℓ + 1) * (M - C)) * D := by
    calc ((ℓ + 1) * (M - C)) * (b + g)
        = (M - C) * ((b + g) * (ℓ + 1)) := by ring
      _ ≤ (M - C) * (ℓ * (s + 1) * b) := Nat.mul_le_mul_left _ hshad
      _ = b * (ℓ * (s + 1) * (M - C)) := by ring
      _ ≤ b * ((ℓ + 1) * s * C) := Nat.mul_le_mul_left _ hratio'
      _ = (ℓ + 1) * (s * C * b) := by ring
      _ ≤ (ℓ + 1) * ((M - C) * D) := Nat.mul_le_mul_left _ hbucket
      _ = ((ℓ + 1) * (M - C)) * D := by ring
  have hpos_fac : 0 < (ℓ + 1) * (M - C) := Nat.mul_pos (by omega) (by omega)
  have hbg_le_D : b + g ≤ D := Nat.le_of_mul_le_mul_left hmain_mul hpos_fac
  -- Rewrite `D` as `s * M - ∑ i : Fin s, |L i|` and finish via `pascal_trace_count`.
  have hL_le_M : ∀ i : Fin s, (L i.castSucc).card ≤ M := by
    intro i
    have := card_le_card (hLunif i.castSucc)
    rwa [card_powersetCard, card_univ, Fintype.card_fin] at this
  have hD_add : (∑ i : Fin s, (L i.castSucc).card) + D = s * M := by
    dsimp [D]
    rw [← sum_add_distrib]
    have hstep : ∀ i : Fin s, (L i.castSucc).card + (M - (L i.castSucc).card) = M :=
      fun i => Nat.add_sub_of_le (hL_le_M i)
    rw [sum_congr rfl (fun i _ => hstep i), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_all : ∑ i : Fin (s + 1), (L i).card = (∑ i : Fin s, (L i.castSucc).card) + b :=
    Fin.sum_univ_castSucc (fun i => (L i).card)
  have hF_ge2_le : F_ge2.card ≤
      (((univ : Finset (Fin n)).powersetCard (ℓ + 1)).filter
        (fun E => 2 ≤ (E.filter (fun x : Fin n => x.1 < s + 1)).card)).card := by
    apply card_le_card
    intro E hE
    rw [mem_filter] at hE ⊢
    exact ⟨mem_powersetCard.mpr ⟨subset_univ _, hFunif E hE.1⟩, hE.2⟩
  have hpascal := pascal_trace_count n ℓ s hsn
  dsimp only [y, M, C, D, b, g] at hbg_le_D hD_add hsum_all hF_card_le
  omega

end BucketChebyshev

/- Part 3. The binomial ratio bound `ratio_bound_5A`: for `ℓ ≥ 2`, `s ≥ 1` and
`3 ℓ s + 4 ℓ ≤ 2 y + 2`, `ℓ (s + 1) C(y, ℓ) ≤ ((2 ℓ + 1) s + ℓ) C(y - s, ℓ)`. The proof uses
elementary bounds on `exp` and polynomial positivity certificates. -/

namespace BucketChebyshev

open Finset

/- Section 1: Elementary Real `exp` / `log` Bounds & Binomial Ratio Product Helpers -/

/-- For `0 ≤ u ≤ 4 / 5`, `exp u ≤ 1 + u + u^2/2 + u^3/6 + u^4/24 + u^5/90`. -/
lemma exp_le_poly5_90 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 4 / 5) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 90 := by
  let P : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 90
  let h : ℝ → ℝ := fun t => Real.exp (-t) * P t
  have hderiv : ∀ t : ℝ, HasDerivAt h (Real.exp (-t) * (t ^ 4 * (5 - 4 * t) / 360)) t := by
    intro t
    have h0 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      have hk := (hasDerivAt_pow 2 t).div_const 2
      have hv : (2 : ℕ) * t ^ (2 - 1) / 2 = t := by norm_num
      rwa [hv] at hk
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (t ^ 2 / 2) t := by
      have hk := (hasDerivAt_pow 3 t).div_const 6
      have hv : (3 : ℕ) * t ^ (3 - 1) / 6 = t ^ 2 / 2 := by norm_num; ring
      rwa [hv] at hk
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (t ^ 3 / 6) t := by
      have hk := (hasDerivAt_pow 4 t).div_const 24
      have hv : (4 : ℕ) * t ^ (4 - 1) / 24 = t ^ 3 / 6 := by norm_num; ring
      rwa [hv] at hk
    have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 90) (t ^ 4 / 18) t := by
      have hk := (hasDerivAt_pow 5 t).div_const 90
      have hv : (5 : ℕ) * t ^ (5 - 1) / 90 = t ^ 4 / 18 := by norm_num; ring
      rwa [hv] at hk
    have hP : HasDerivAt P (0 + 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 18) t :=
      ((((h0.add h1).add h2).add h3).add h4).add h5
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hmul := he.mul hP
    have hval : (-Real.exp (-t)) * P t + Real.exp (-t) * (0 + 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 18) =
        Real.exp (-t) * (t ^ 4 * (5 - 4 * t) / 360) := by dsimp only [P]; ring
    rwa [hval] at hmul
  have hmono : MonotoneOn h (Set.Icc 0 (4 / 5)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (4 / 5))
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t).deriv]
      have hmem : t ∈ Set.Icc (0 : ℝ) (4 / 5) := interior_subset ht
      have h54 : 0 ≤ 5 - 4 * t := by linarith [hmem.2]
      have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
      have ht4 : 0 ≤ t ^ 4 := by positivity
      positivity
  have hle : h 0 ≤ h u := hmono (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩) ⟨hu0, hu1⟩ hu0
  have hh0 : h 0 = 1 := by simp [h, P]
  rw [hh0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos u).le
  dsimp only [h, P] at hmul
  have hcancel : Real.exp u * (Real.exp (-u) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 90)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 90 := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  linarith

/-- Product expression for `y.choose ℓ / (y - s).choose ℓ` in `ℝ`. -/
lemma choose_ratio_eq_prod {y ℓ s : ℕ} (hsy : s + ℓ ≤ y) :
    (y.choose ℓ : ℝ) / ((y - s).choose ℓ : ℝ) =
      ∏ j ∈ range ℓ, (((y : ℝ) - j) / ((y : ℝ) - s - j)) := by
  have h1 : (ℓ.factorial : ℝ) * (y.choose ℓ : ℝ) = ∏ j ∈ range ℓ, ((y : ℝ) - j) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose y ℓ
    have hprod : (y.descFactorial ℓ : ℝ) = ∏ j ∈ range ℓ, ((y : ℝ) - j) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      refine prod_congr rfl fun j hj => ?_
      have hj' : j < ℓ := mem_range.mp hj
      rw [Nat.cast_sub (by omega)]
    rw [← hprod]
    exact_mod_cast hnat.symm
  have h2 : (ℓ.factorial : ℝ) * ((y - s).choose ℓ : ℝ) = ∏ j ∈ range ℓ, ((y : ℝ) - s - j) := by
    have hnat := Nat.descFactorial_eq_factorial_mul_choose (y - s) ℓ
    have hprod : ((y - s).descFactorial ℓ : ℝ) = ∏ j ∈ range ℓ, ((y : ℝ) - s - j) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast
      refine prod_congr rfl fun j hj => ?_
      have hj' : j < ℓ := mem_range.mp hj
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [← hprod]
    exact_mod_cast hnat.symm
  have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hcpos : ((y - s).choose ℓ : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : ℓ ≤ y - s)).ne'
  rw [prod_div_distrib, ← h1, ← h2, mul_div_mul_left _ _ hfac]

/-- Monotonicity of the binomial ratio in `y`: for any real `y₀` with `s + ℓ - 1 < y₀ ≤ y`,
`y.choose ℓ / (y - s).choose ℓ ≤ ∏_{j<ℓ} (y₀ - j) / (y₀ - s - j)`. -/
lemma choose_ratio_le_prod_real {y ℓ s : ℕ} {y0 : ℝ} (hsy : s + ℓ ≤ y)
    (hy0_gt : (s : ℝ) + (ℓ : ℝ) - 1 < y0) (hy0_le : y0 ≤ (y : ℝ)) :
    (y.choose ℓ : ℝ) / ((y - s).choose ℓ : ℝ) ≤
      ∏ j ∈ range ℓ, ((y0 - j) / (y0 - s - j)) := by
  rw [choose_ratio_eq_prod hsy]
  apply prod_le_prod
  · intro j hj
    have hj' : j < ℓ := mem_range.mp hj
    have hjr : (j : ℝ) ≤ (ℓ : ℝ) - 1 := by
      have : j + 1 ≤ ℓ := hj'
      have : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast this
      linarith
    have hd1 : 0 < (y : ℝ) - s - j := by linarith
    have hn1 : 0 ≤ (y : ℝ) - j := by linarith
    positivity
  · intro j hj
    have hj' : j < ℓ := mem_range.mp hj
    have hjr : (j : ℝ) ≤ (ℓ : ℝ) - 1 := by
      have : j + 1 ≤ ℓ := hj'
      have : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast this
      linarith
    have hd1 : 0 < (y : ℝ) - s - j := by linarith
    have hd0 : 0 < y0 - s - j := by linarith
    rw [div_le_div_iff₀ hd1 hd0]
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    nlinarith

/-- Crude exponential upper bound on `y.choose ℓ / (y - s).choose ℓ`:
`y.choose ℓ / (y - s).choose ℓ ≤ exp (ℓ * s / (y - s - ℓ + 1))`. -/
lemma choose_ratio_le_exp_crude {y ℓ s : ℕ} (hsy : s + ℓ ≤ y) :
    (y.choose ℓ : ℝ) / ((y - s).choose ℓ : ℝ) ≤
      Real.exp ((ℓ : ℝ) * (s : ℝ) / ((y : ℝ) - s - ℓ + 1)) := by
  rw [choose_ratio_eq_prod hsy]
  have hden_pos : 0 < (y : ℝ) - s - ℓ + 1 := by
    have : (s : ℝ) + (ℓ : ℝ) ≤ (y : ℝ) := by exact_mod_cast hsy
    linarith
  have hstep : ∀ j ∈ range ℓ,
      ((y : ℝ) - j) / ((y : ℝ) - s - j) ≤ Real.exp ((s : ℝ) / ((y : ℝ) - s - ℓ + 1)) := by
    intro j hj
    have hj' : j < ℓ := mem_range.mp hj
    have hjr : (j : ℝ) ≤ (ℓ : ℝ) - 1 := by
      have : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hj'
      linarith
    have hdj : 0 < (y : ℝ) - s - j := by linarith
    have hsplit : ((y : ℝ) - j) / ((y : ℝ) - s - j) = 1 + (s : ℝ) / ((y : ℝ) - s - j) := by
      field_simp [hdj.ne']; ring
    rw [hsplit]
    have hmono : (s : ℝ) / ((y : ℝ) - s - j) ≤ (s : ℝ) / ((y : ℝ) - s - ℓ + 1) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg s) hden_pos (by linarith)
    calc 1 + (s : ℝ) / ((y : ℝ) - s - j)
        ≤ 1 + (s : ℝ) / ((y : ℝ) - s - ℓ + 1) := by linarith
      _ ≤ Real.exp ((s : ℝ) / ((y : ℝ) - s - ℓ + 1)) := by
          linarith [Real.add_one_le_exp ((s : ℝ) / ((y : ℝ) - s - ℓ + 1))]
  calc ∏ j ∈ range ℓ, (((y : ℝ) - j) / ((y : ℝ) - s - j))
      ≤ ∏ _j ∈ range ℓ, Real.exp ((s : ℝ) / ((y : ℝ) - s - ℓ + 1)) := by
        apply prod_le_prod
        · intro j hj
          have hj' : j < ℓ := mem_range.mp hj
          have hjr : (j : ℝ) ≤ (ℓ : ℝ) - 1 := by
            have : (j : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hj'
            linarith
          have hdj : 0 < (y : ℝ) - s - j := by linarith
          have hnj : 0 ≤ (y : ℝ) - j := by linarith
          positivity
        · exact hstep
    _ = Real.exp ((ℓ : ℝ) * (s : ℝ) / ((y : ℝ) - s - ℓ + 1)) := by
        rw [prod_const, card_range, ← Real.exp_nat_mul]
        congr 1; ring

/-- Convert a real ratio bound back to the exact `ℕ` inequality needed by `bucket_chebyshev_step`. -/
lemma nat_ratio_of_real {y ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hsy : s + ℓ ≤ y)
    (hreal : (y.choose ℓ : ℝ) / ((y - s).choose ℓ : ℝ) ≤
      ((2 * (ℓ : ℝ) + 1) * s + ℓ) / ((ℓ : ℝ) * (s + 1))) :
    ℓ * (s + 1) * y.choose ℓ ≤ ((2 * ℓ + 1) * s + ℓ) * (y - s).choose ℓ := by
  have hcpos : (0 : ℝ) < ((y - s).choose ℓ : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : ℓ ≤ y - s)
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) * ((s : ℝ) + 1) := by positivity
  rw [div_le_div_iff₀ hcpos hℓpos] at hreal
  have hcast : ((ℓ * (s + 1) * y.choose ℓ : ℕ) : ℝ) ≤
      (((2 * ℓ + 1) * s + ℓ) * (y - s).choose ℓ : ℕ) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/- Section 2: Exact 2D Bernstein Positivity Certificates -/

theorem bernstein_5A_nonneg (v w : ℝ)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 ≤ (720 : ℝ) * ((1 + (1 + v / 4) * ((1 + w) / 2)) * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 5 -
      ((2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 5 +
        (2 * ((1 + w) / 2)) * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 4 +
        (1 / 2 : ℝ) * (2 * ((1 + w) / 2)) ^ 2 * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 3 +
        (1 / 6 : ℝ) * (2 * ((1 + w) / 2)) ^ 3 * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 2 +
        (1 / 24 : ℝ) * (2 * ((1 + w) / 2)) ^ 4 * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) +
        (1 / 90 : ℝ) * (2 * ((1 + w) / 2)) ^ 5)) := by
  have hmv : 0 ≤ 1 - v := by linarith
  have hmw : 0 ≤ 1 - w := by linarith
  let B0 : ℝ := (45 / 4 : ℝ) * w ^ 6 +
      (299 / 2 : ℝ) * w ^ 5 +
      (3275 / 4 : ℝ) * w ^ 4 +
      (2245 : ℝ) * w ^ 3 +
      (12595 / 4 : ℝ) * w ^ 2 +
      (4315 / 2 : ℝ) * w +
      (2293 / 4 : ℝ)
  have hB0 : 0 ≤ B0 := by
    have heq : B0 =
        (2293 / 4 : ℝ) * (1 - w) ^ 6 +
        (5597 : ℝ) * w * (1 - w) ^ 5 +
        (22535 : ℝ) * w ^ 2 * (1 - w) ^ 4 +
        (47880 : ℝ) * w ^ 3 * (1 - w) ^ 3 +
        (56620 : ℝ) * w ^ 4 * (1 - w) ^ 2 +
        (35344 : ℝ) * w ^ 5 * (1 - w) +
        (9104 : ℝ) * w ^ 6 := by dsimp only [B0]; ring
    rw [heq]; positivity
  let B1 : ℝ := (675 / 16 : ℝ) * w ^ 6 +
      (4371 / 8 : ℝ) * w ^ 5 +
      (48465 / 16 : ℝ) * w ^ 4 +
      (35745 / 4 : ℝ) * w ^ 3 +
      (250005 / 16 : ℝ) * w ^ 2 +
      (135675 / 8 : ℝ) * w +
      (123927 / 16 : ℝ)
  have hB1 : 0 ≤ B1 := by
    have heq : B1 =
        (123927 / 16 : ℝ) * (1 - w) ^ 6 +
        (63432 : ℝ) * w * (1 - w) ^ 5 +
        (866415 / 4 : ℝ) * w ^ 2 * (1 - w) ^ 4 +
        (395940 : ℝ) * w ^ 3 * (1 - w) ^ 3 +
        (409365 : ℝ) * w ^ 4 * (1 - w) ^ 2 +
        (227184 : ℝ) * w ^ 5 * (1 - w) +
        (52884 : ℝ) * w ^ 6 := by dsimp only [B1]; ring
    rw [heq]; positivity
  let B2 : ℝ := (2025 / 32 : ℝ) * w ^ 6 +
      (11715 / 16 : ℝ) * w ^ 5 +
      (120375 / 32 : ℝ) * w ^ 4 +
      (92085 / 8 : ℝ) * w ^ 3 +
      (874695 / 32 : ℝ) * w ^ 2 +
      (740835 / 16 : ℝ) * w +
      (876345 / 32 : ℝ)
  have hB2 : 0 ≤ B2 := by
    have heq : B2 =
        (876345 / 32 : ℝ) * (1 - w) ^ 6 +
        (1684935 / 8 : ℝ) * w * (1 - w) ^ 5 +
        (5357055 / 8 : ℝ) * w ^ 2 * (1 - w) ^ 4 +
        (1131585 : ℝ) * w ^ 3 * (1 - w) ^ 3 +
        (2152215 / 2 : ℝ) * w ^ 4 * (1 - w) ^ 2 +
        (547950 : ℝ) * w ^ 5 * (1 - w) +
        (117090 : ℝ) * w ^ 6 := by dsimp only [B2]; ring
    rw [heq]; positivity
  let B3 : ℝ := (1575 / 32 : ℝ) * w ^ 6 +
      (6605 / 16 : ℝ) * w ^ 5 +
      (39305 / 32 : ℝ) * w ^ 4 +
      (21595 / 8 : ℝ) * w ^ 3 +
      (592585 / 32 : ℝ) * w ^ 2 +
      (974125 / 16 : ℝ) * w +
      (1414375 / 32 : ℝ)
  have hB3 : 0 ≤ B3 := by
    have heq : B3 =
        (1414375 / 32 : ℝ) * (1 - w) ^ 6 +
        (2608625 / 8 : ℝ) * w * (1 - w) ^ 5 +
        (7887365 / 8 : ℝ) * w ^ 2 * (1 - w) ^ 4 +
        (1569585 : ℝ) * w ^ 3 * (1 - w) ^ 3 +
        (2784505 / 2 : ℝ) * w ^ 4 * (1 - w) ^ 2 +
        (654650 : ℝ) * w ^ 5 * (1 - w) +
        (127990 : ℝ) * w ^ 6 := by dsimp only [B3]; ring
    rw [heq]; positivity
  let B4 : ℝ := (675 / 32 : ℝ) * w ^ 6 +
      (795 / 16 : ℝ) * w ^ 5 +
      (-32535 / 32 : ℝ) * w ^ 4 +
      (-45375 / 8 : ℝ) * w ^ 3 +
      (2085 / 32 : ℝ) * w ^ 2 +
      (668115 / 16 : ℝ) * w +
      (1186095 / 32 : ℝ)
  have hB4 : 0 ≤ B4 := by
    have heq : B4 =
        (1186095 / 32 : ℝ) * (1 - w) ^ 6 +
        (264150 : ℝ) * w * (1 - w) ^ 5 +
        (6118665 / 8 : ℝ) * w ^ 2 * (1 - w) ^ 4 +
        (1153470 : ℝ) * w ^ 3 * (1 - w) ^ 3 +
        (1911825 / 2 : ℝ) * w ^ 4 * (1 - w) ^ 2 +
        (412440 : ℝ) * w ^ 5 * (1 - w) +
        (72270 : ℝ) * w ^ 6 := by dsimp only [B4]; ring
    rw [heq]; positivity
  let B5 : ℝ := (1215 / 256 : ℝ) * w ^ 6 +
      (-4929 / 128 : ℝ) * w ^ 5 +
      (-224955 / 256 : ℝ) * w ^ 4 +
      (-292155 / 64 : ℝ) * w ^ 3 +
      (-1351335 / 256 : ℝ) * w ^ 2 +
      (1823175 / 128 : ℝ) * w +
      (4042947 / 256 : ℝ)
  have hB5 : 0 ≤ B5 := by
    have heq : B5 =
        (4042947 / 256 : ℝ) * (1 - w) ^ 6 +
        (872001 / 8 : ℝ) * w * (1 - w) ^ 5 +
        (19381155 / 64 : ℝ) * w ^ 2 * (1 - w) ^ 4 +
        (1730445 / 4 : ℝ) * w ^ 3 * (1 - w) ^ 3 +
        (5329305 / 16 : ℝ) * w ^ 4 * (1 - w) ^ 2 +
        (129369 : ℝ) * w ^ 5 * (1 - w) +
        (77121 / 4 : ℝ) * w ^ 6 := by dsimp only [B5]; ring
    rw [heq]; positivity
  let B6 : ℝ := (225 / 512 : ℝ) * w ^ 6 +
      (-2873 / 256 : ℝ) * w ^ 5 +
      (-95465 / 512 : ℝ) * w ^ 4 +
      (-129895 / 128 : ℝ) * w ^ 3 +
      (-862465 / 512 : ℝ) * w ^ 2 +
      (478295 / 256 : ℝ) * w +
      (1388969 / 512 : ℝ)
  have hB6 : 0 ≤ B6 := by
    have heq : B6 =
        (1388969 / 512 : ℝ) * (1 - w) ^ 6 +
        (2322601 / 128 : ℝ) * w * (1 - w) ^ 5 +
        (6188755 / 128 : ℝ) * w ^ 2 * (1 - w) ^ 4 +
        (1042995 / 16 : ℝ) * w ^ 3 * (1 - w) ^ 3 +
        (1473215 / 32 : ℝ) * w ^ 4 * (1 - w) ^ 2 +
        (123617 / 8 : ℝ) * w ^ 5 * (1 - w) +
        (13477 / 8 : ℝ) * w ^ 6 := by dsimp only [B6]; ring
    rw [heq]; positivity
  have hmain : (720 : ℝ) * ((1 + (1 + v / 4) * ((1 + w) / 2)) * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 5 -
      ((2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 5 +
        (2 * ((1 + w) / 2)) * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 4 +
        (1 / 2 : ℝ) * (2 * ((1 + w) / 2)) ^ 2 * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 3 +
        (1 / 6 : ℝ) * (2 * ((1 + w) / 2)) ^ 3 * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) ^ 2 +
        (1 / 24 : ℝ) * (2 * ((1 + w) / 2)) ^ 4 * (2 + (1 - 2 * (v / 4)) * ((1 + w) / 2)) +
        (1 / 90 : ℝ) * (2 * ((1 + w) / 2)) ^ 5)) =
      (1 - v) ^ 6 * B0 +
      v * (1 - v) ^ 5 * B1 +
      v ^ 2 * (1 - v) ^ 4 * B2 +
      v ^ 3 * (1 - v) ^ 3 * B3 +
      v ^ 4 * (1 - v) ^ 2 * B4 +
      v ^ 5 * (1 - v) * B5 +
      v ^ 6 * B6 := by
    dsimp only [B0, B1, B2, B3, B4, B5, B6]
    ring
  rw [hmain]; positivity

/- Section 3: Exact Shifted-Monomial Small-Rank Certificates -/

lemma fixed_5A_l2 {s : ℝ} (hs : (1 : ℝ) ≤ s) :
    (2 : ℝ) * (s + 1) * (((3 / 2 : ℝ) * 2 * s + (3 : ℝ) - (0 : ℝ)) * ((3 / 2 : ℝ) * 2 * s + (3 : ℝ) - (1 : ℝ))) ≤
      ((5 : ℝ) * s + (2 : ℝ)) * (((3 / 2 : ℝ) * 2 * s + (3 : ℝ) - s - (0 : ℝ)) * ((3 / 2 : ℝ) * 2 * s + (3 : ℝ) - s - (1 : ℝ))) := by
  set u : ℝ := s - (1 : ℝ)
  have hu : 0 ≤ u := by linarith
  have hs_eq : s = (1 : ℝ) + u := by dsimp [u]; ring
  rw [hs_eq]
  suffices h : 0 ≤ ((5 : ℝ) * ((1 : ℝ) + u) + (2 : ℝ)) *
      (((3 / 2 : ℝ) * 2 * ((1 : ℝ) + u) + (3 : ℝ) - ((1 : ℝ) + u) - (0 : ℝ)) * ((3 / 2 : ℝ) * 2 * ((1 : ℝ) + u) + (3 : ℝ) - ((1 : ℝ) + u) - (1 : ℝ))) -
      (2 : ℝ) * (((1 : ℝ) + u) + 1) *
      (((3 / 2 : ℝ) * 2 * ((1 : ℝ) + u) + (3 : ℝ) - (0 : ℝ)) * ((3 / 2 : ℝ) * 2 * ((1 : ℝ) + u) + (3 : ℝ) - (1 : ℝ))) by
    linarith
  have heq : ((5 : ℝ) * ((1 : ℝ) + u) + (2 : ℝ)) *
      (((3 / 2 : ℝ) * 2 * ((1 : ℝ) + u) + (3 : ℝ) - ((1 : ℝ) + u) - (0 : ℝ)) * ((3 / 2 : ℝ) * 2 * ((1 : ℝ) + u) + (3 : ℝ) - ((1 : ℝ) + u) - (1 : ℝ))) -
      (2 : ℝ) * (((1 : ℝ) + u) + 1) *
      (((3 / 2 : ℝ) * 2 * ((1 : ℝ) + u) + (3 : ℝ) - (0 : ℝ)) * ((3 / 2 : ℝ) * 2 * ((1 : ℝ) + u) + (3 : ℝ) - (1 : ℝ))) =
      (20 : ℝ) +
      (34 : ℝ) * u +
      (16 : ℝ) * u ^ 2 +
      (2 : ℝ) * u ^ 3 := by ring
  rw [heq]; positivity

lemma fixed_5A_l3 {s : ℝ} (hs : (1 : ℝ) ≤ s) :
    (3 : ℝ) * (s + 1) * (((3 / 2 : ℝ) * 3 * s + (5 : ℝ) - (0 : ℝ)) * ((3 / 2 : ℝ) * 3 * s + (5 : ℝ) - (1 : ℝ)) * ((3 / 2 : ℝ) * 3 * s + (5 : ℝ) - (2 : ℝ))) ≤
      ((7 : ℝ) * s + (3 : ℝ)) * (((3 / 2 : ℝ) * 3 * s + (5 : ℝ) - s - (0 : ℝ)) * ((3 / 2 : ℝ) * 3 * s + (5 : ℝ) - s - (1 : ℝ)) * ((3 / 2 : ℝ) * 3 * s + (5 : ℝ) - s - (2 : ℝ))) := by
  set u : ℝ := s - (1 : ℝ)
  have hu : 0 ≤ u := by linarith
  have hs_eq : s = (1 : ℝ) + u := by dsimp [u]; ring
  rw [hs_eq]
  suffices h : 0 ≤ ((7 : ℝ) * ((1 : ℝ) + u) + (3 : ℝ)) *
      (((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - ((1 : ℝ) + u) - (0 : ℝ)) * ((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - ((1 : ℝ) + u) - (1 : ℝ)) * ((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - ((1 : ℝ) + u) - (2 : ℝ))) -
      (3 : ℝ) * (((1 : ℝ) + u) + 1) *
      (((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - (0 : ℝ)) * ((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - (1 : ℝ)) * ((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - (2 : ℝ))) by
    linarith
  have heq : ((7 : ℝ) * ((1 : ℝ) + u) + (3 : ℝ)) *
      (((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - ((1 : ℝ) + u) - (0 : ℝ)) * ((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - ((1 : ℝ) + u) - (1 : ℝ)) * ((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - ((1 : ℝ) + u) - (2 : ℝ))) -
      (3 : ℝ) * (((1 : ℝ) + u) + 1) *
      (((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - (0 : ℝ)) * ((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - (1 : ℝ)) * ((3 / 2 : ℝ) * 3 * ((1 : ℝ) + u) + (5 : ℝ) - (2 : ℝ))) =
      (510 : ℝ) +
      (4519 / 4 : ℝ) * u +
      (3421 / 4 : ℝ) * u ^ 2 +
      (1049 / 4 : ℝ) * u ^ 3 +
      (107 / 4 : ℝ) * u ^ 4 := by ring
  rw [heq]; positivity

/- Section 4: Master Binomial Ratio Bound for Theorem 5A -/

/-- **Theorem 5A Binomial Ratio Bound (`ALL ℓ ≥ 2, ALL s ≥ 1`):**
If `2 * y ≥ 3 * ℓ * s + 4 * ℓ - 2`, then
`ℓ * (s + 1) * y.choose ℓ ≤ ((2 * ℓ + 1) * s + ℓ) * (y - s).choose ℓ`. -/
theorem ratio_bound_5A {y ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (hs : 1 ≤ s)
    (hy : 3 * ℓ * s + 4 * ℓ ≤ 2 * y + 2) :
    ℓ * (s + 1) * y.choose ℓ ≤ ((2 * ℓ + 1) * s + ℓ) * (y - s).choose ℓ := by
  have hsy : s + ℓ ≤ y := by nlinarith
  apply nat_ratio_of_real (by omega) hsy
  by_cases hℓ2 : ℓ = 2
  · subst hℓ2
    set y0 : ℝ := (3 / 2 : ℝ) * 2 * (s : ℝ) + (3 : ℝ)
    have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hyr : (3 * 2 * s + 4 * 2 : ℝ) ≤ 2 * (y : ℝ) + 2 := by exact_mod_cast hy
    have hle1 := choose_ratio_le_prod_real (y0 := y0) hsy
      (by norm_num [y0]; linarith)
      (by dsimp [y0]; linarith)
    have hprod : ∏ j ∈ range 2, ((y0 - ↑j) / (y0 - ↑s - ↑j)) =
        ((y0 - (0 : ℝ)) * (y0 - (1 : ℝ))) / ((y0 - ↑s - (0 : ℝ)) * (y0 - ↑s - (1 : ℝ))) := by
      simp [Finset.prod_range_succ, mul_div_mul_comm]
    rw [hprod] at hle1
    have hden_pos : 0 < (y0 - (s : ℝ) - (0 : ℝ)) * (y0 - (s : ℝ) - (1 : ℝ)) := by
      have h0 : 0 < y0 - (s : ℝ) - 0 := by dsimp [y0]; linarith
      have h1 : 0 < y0 - (s : ℝ) - 1 := by dsimp [y0]; linarith
      positivity
    refine hle1.trans ?_
    push_cast
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hf := fixed_5A_l2 (s := (s : ℝ)) hsr
    dsimp [y0] at *; linarith
  by_cases hℓ3 : ℓ = 3
  · subst hℓ3
    set y0 : ℝ := (3 / 2 : ℝ) * 3 * (s : ℝ) + (5 : ℝ)
    have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hyr : (3 * 3 * s + 4 * 3 : ℝ) ≤ 2 * (y : ℝ) + 2 := by exact_mod_cast hy
    have hle1 := choose_ratio_le_prod_real (y0 := y0) hsy
      (by norm_num [y0]; linarith)
      (by dsimp [y0]; linarith)
    have hprod : ∏ j ∈ range 3, ((y0 - ↑j) / (y0 - ↑s - ↑j)) =
        ((y0 - (0 : ℝ)) * (y0 - (1 : ℝ)) * (y0 - (2 : ℝ))) /
        ((y0 - ↑s - (0 : ℝ)) * (y0 - ↑s - (1 : ℝ)) * (y0 - ↑s - (2 : ℝ))) := by
      simp [Finset.prod_range_succ, mul_div_mul_comm]
    rw [hprod] at hle1
    have hden_pos : 0 < (y0 - (s : ℝ) - (0 : ℝ)) * (y0 - (s : ℝ) - (1 : ℝ)) * (y0 - (s : ℝ) - (2 : ℝ)) := by
      have h1 : 0 < y0 - (s : ℝ) - 0 := by dsimp [y0]; linarith
      have h2 : 0 < y0 - (s : ℝ) - 1 := by dsimp [y0]; linarith
      have h3 : 0 < y0 - (s : ℝ) - 2 := by dsimp [y0]; linarith
      positivity
    refine hle1.trans ?_
    push_cast
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hf := fixed_5A_l3 (s := (s : ℝ)) hsr
    dsimp [y0] at *; linarith
  -- General case: `ℓ ≥ 4`, `s ≥ 1` via 2D Bernstein certificate `bernstein_5A_nonneg`!
  have hℓ4 : 4 ≤ ℓ := by omega
  have hℓr : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have hsr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hyr : (3 : ℝ) * ℓ * s + 4 * ℓ ≤ 2 * (y : ℝ) + 2 := by exact_mod_cast hy
  set x : ℝ := 1 / (ℓ : ℝ)
  set t : ℝ := (s : ℝ) / ((s : ℝ) + 1)
  set v : ℝ := 4 * x
  set w : ℝ := 2 * t - 1
  have hv0 : 0 ≤ v := by dsimp [v, x]; positivity
  have hv1 : v ≤ 1 := by
    dsimp [v, x]; rw [mul_one_div, div_le_one (by linarith)]; exact hℓr
  have hw0 : 0 ≤ w := by
    dsimp [w, t]
    have : (1 / 2 : ℝ) ≤ (s : ℝ) / ((s : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith
  have hw1 : w ≤ 1 := by
    dsimp [w, t]
    have : (s : ℝ) / ((s : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have hDpos : 0 < 2 + (1 - 2 * x) * t := by
    have hx_le : x ≤ 1 / 4 := by dsimp [x]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    nlinarith
  set u : ℝ := 2 * t / (2 + (1 - 2 * x) * t)
  have hu0 : 0 ≤ u := by dsimp [u, t]; positivity
  have hu1 : u ≤ 4 / 5 := by
    dsimp [u]
    rw [div_le_div_iff₀ hDpos (by norm_num)]
    have hx_le : x ≤ 1 / 4 := by dsimp [x]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by linarith)]; linarith
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    nlinarith
  have hexp_le : (ℓ : ℝ) * (s : ℝ) / ((y : ℝ) - s - ℓ + 1) ≤ u := by
    have hden1 : 0 < (y : ℝ) - s - ℓ + 1 := by nlinarith
    have hden2 : 0 < (3 * (ℓ : ℝ) - 2) * s + 2 * ℓ := by nlinarith
    have h1 : (ℓ : ℝ) * (s : ℝ) / ((y : ℝ) - s - ℓ + 1) ≤
        2 * (ℓ : ℝ) * (s : ℝ) / ((3 * (ℓ : ℝ) - 2) * s + 2 * ℓ) := by
      rw [div_le_div_iff₀ hden1 hden2]
      have hlin : (3 * (ℓ : ℝ) - 2) * s + 2 * ℓ ≤ 2 * ((y : ℝ) - s - ℓ + 1) := by linarith
      have hℓs : (0 : ℝ) ≤ (ℓ : ℝ) * (s : ℝ) := by positivity
      nlinarith
    have h2 : 2 * (ℓ : ℝ) * (s : ℝ) / ((3 * (ℓ : ℝ) - 2) * s + 2 * ℓ) = u := by
      dsimp [u, x, t]
      have hℓne : (ℓ : ℝ) ≠ 0 := by linarith
      have hsne : (s : ℝ) + 1 ≠ 0 := by linarith
      have hDne : 2 + (1 - 2 * (1 / (ℓ : ℝ))) * ((s : ℝ) / ((s : ℝ) + 1)) ≠ 0 := by
        simpa [x, t] using hDpos.ne'
      field_simp [hℓne, hsne, hden2.ne', hDne]
      ring
    linarith
  have hcrude := choose_ratio_le_exp_crude hsy
  have hpoly := exp_le_poly5_90 hu0 hu1
  have hbern := bernstein_5A_nonneg v w hv0 hv1 hw0 hw1
  have hx_eq : v / 4 = x := by dsimp [v]; ring
  have ht_eq : (1 + w) / 2 = t := by dsimp [w]; ring
  rw [hx_eq, ht_eq] at hbern
  have hpoly_le : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 90 ≤ 1 + (1 + x) * t := by
    have hD5 : 0 < (2 + (1 - 2 * x) * t) ^ 5 := pow_pos hDpos 5
    suffices hmul : 0 ≤ (720 : ℝ) * (2 + (1 - 2 * x) * t) ^ 5 *
        ((1 + (1 + x) * t) - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 90)) by
      have h720 : (0 : ℝ) < 720 * (2 + (1 - 2 * x) * t) ^ 5 := by positivity
      nlinarith
    have heq : (720 : ℝ) * (2 + (1 - 2 * x) * t) ^ 5 *
        ((1 + (1 + x) * t) - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 90)) =
        (720 : ℝ) * ((1 + (1 + x) * t) * (2 + (1 - 2 * x) * t) ^ 5 -
          ((2 + (1 - 2 * x) * t) ^ 5 +
            (2 * t) * (2 + (1 - 2 * x) * t) ^ 4 +
            (1 / 2 : ℝ) * (2 * t) ^ 2 * (2 + (1 - 2 * x) * t) ^ 3 +
            (1 / 6 : ℝ) * (2 * t) ^ 3 * (2 + (1 - 2 * x) * t) ^ 2 +
            (1 / 24 : ℝ) * (2 * t) ^ 4 * (2 + (1 - 2 * x) * t) +
            (1 / 90 : ℝ) * (2 * t) ^ 5)) := by
      dsimp [u]; field_simp [hDpos.ne']
    linarith
  have hrhs_eq : 1 + (1 + x) * t = ((2 * (ℓ : ℝ) + 1) * s + ℓ) / ((ℓ : ℝ) * (s + 1)) := by
    dsimp [x, t]
    have hℓne : (ℓ : ℝ) ≠ 0 := by linarith
    have hsne : (s : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hℓne, hsne]; ring
  calc (y.choose ℓ : ℝ) / ((y - s).choose ℓ : ℝ)
      ≤ Real.exp ((ℓ : ℝ) * (s : ℝ) / ((y : ℝ) - s - ℓ + 1)) := hcrude
    _ ≤ Real.exp u := Real.exp_le_exp.mpr hexp_le
    _ ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 90 := hpoly
    _ ≤ 1 + (1 + x) * t := hpoly_le
    _ = ((2 * (ℓ : ℝ) + 1) * s + ℓ) / ((ℓ : ℝ) * (s + 1)) := hrhs_eq

end BucketChebyshev

/- Part 4. Theorem 5A by induction on the rank. -/

namespace BucketChebyshev

open Finset

/- Helper: Lift a `Finset` star upper bound to exact equality for `Erdos1020.f n r (s + 1)`. -/
private lemma erdos_f_eq_star_of_card_le {n r s : ℕ} (hsn : s + 1 ≤ n)
    (hupper : ∀ F : Finset (Finset (Fin n)),
      F ⊆ (univ : Finset (Fin n)).powersetCard r → ¬ F.HasHypergraphMatching (s + 1) →
      F.card ≤ n.choose r - (n - s).choose r) :
    Erdos1020.f n r (s + 1) = n.choose r - (n - s).choose r := by
  apply le_antisymm
  · exact OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting.f_le_forall n r (s + 1) _ hupper
  · have hlo := OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.part2 n r (s + 1) (by omega) hsn
    have hsub : n - (s + 1) + 1 = n - s := by omega
    rwa [hsub] at hlo

/- Helper: Ceiling-to-linear conversion in `ℕ` for `⌈(a / d : ℚ) * m⌉₊`. -/
private lemma linear_of_nat_ceil_le {a d m k : ℕ} (hd : 0 < d)
    (h : ⌈((a : ℚ) / d) * m⌉₊ ≤ k) : a * m ≤ d * k := by
  have hq : ((a : ℚ) / d) * m ≤ (k : ℚ) := (Nat.ceil_le).mp h
  have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hmul : (a : ℚ) * (m : ℚ) ≤ (d : ℚ) * (k : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left hq hdq.le
    have h2 : (d : ℚ) * (((a : ℚ) / d) * m) = (a : ℚ) * (m : ℚ) := by
      field_simp [hdq.ne']
    linarith
  exact_mod_cast hmul

/- ## Theorem 5A: ALL `r ≥ 3`, ALL `s ≥ 1`, `n ≥ s + ⌈(3/2)(r-1)s⌉ + 2(r-1)` -/

/-- **Theorem 5A (`Finset` Card Form — ALL `r ≥ 3`, ALL `s ≥ 1`):**
If `2 * s + 3 * (r - 1) * s + 4 * (r - 1) ≤ 2 * n`, then every `r`-uniform family `F` on `Fin n`
with no `(s + 1)`-matching satisfies `F.card ≤ n.choose r - (n - s).choose r`. -/
theorem card_le_star_5A {n r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hn : 2 * s + 3 * (r - 1) * s + 4 * (r - 1) ≤ 2 * n)
    (F : Finset (Finset (Fin n)))
    (hF : F ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hM : ¬ F.HasHypergraphMatching (s + 1)) :
    F.card ≤ n.choose r - (n - s).choose r := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 3 := ⟨r - 3, by omega⟩
  induction d generalizing n with
  | zero =>
    -- Base case `r = 3`, `ℓ = 2`: `y = n - (s + 1)` satisfies `5 * s + 3 ≤ 2 * y` (Erdős–Gallai).
    have hsn : s + 1 ≤ n := by omega
    set y := n - (s + 1)
    have hy_eq : 2 * y + 2 * s + 2 = 2 * n := by omega
    have heg : 5 * s + 3 ≤ 2 * y := by omega
    have hy_ge : 2 * (s + 1) ≤ y := by omega
    have hy_rat : 3 * 2 * s + 4 * 2 ≤ 2 * y + 2 := by omega
    exact bucket_chebyshev_step (n := n) (ℓ := 2) (s := s) (by omega) hs hsn hy_ge
      (fun G hG hGM => erdos_gallai_star heg G hG hGM)
      (ratio_bound_5A (by omega) hs hy_rat) F hF hM
  | succ d ih =>
    -- Rank induction `r = d + 4`, `ℓ = d + 3`: `y = n - (s + 1)` satisfies 5A at rank `d + 3`.
    have h1 : d + 1 + 3 - 1 = d + 3 := by omega
    rw [h1] at hn
    have hsn : s + 1 ≤ n := by nlinarith
    set y := n - (s + 1)
    have hy_eq : 2 * y + 2 * s + 2 = 2 * n := by omega
    have hy_prev : 2 * s + 3 * (d + 3 - 1) * s + 4 * (d + 3 - 1) ≤ 2 * y := by
      have h2 : d + 3 - 1 = d + 2 := by omega
      rw [h2]; nlinarith
    have hy_ge : (d + 3) * (s + 1) ≤ y := by nlinarith
    have hy_rat : 3 * (d + 3) * s + 4 * (d + 3) ≤ 2 * y + 2 := by omega
    exact bucket_chebyshev_step (n := n) (ℓ := d + 3) (s := s) (by omega) hs hsn hy_ge
      (fun G hG hGM => ih G hGM (by omega) hy_prev hG)
      (ratio_bound_5A (by omega) hs hy_rat) F hF hM

/-- **Theorem 5A (`Erdos1020.f` Linear-Threshold Form — ALL `r ≥ 3`, ALL `s ≥ 1`):** -/
theorem erdos_1020_bucket_chebyshev_5A_linear {n r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hn : 2 * s + 3 * (r - 1) * s + 4 * (r - 1) ≤ 2 * n) :
    Erdos1020.f n r (s + 1) = n.choose r - (n - s).choose r := by
  have hsn : s + 1 ≤ n := by
    have : 2 ≤ r - 1 := by omega
    nlinarith
  exact erdos_f_eq_star_of_card_le hsn (fun F hF hM => card_le_star_5A hr hs hn F hF hM)

/-- **Theorem 5A (Headline Ceiling Form — ALL `r ≥ 3`, ALL `s ≥ 1`):**
For ALL `r ≥ 3` and ALL `s ≥ 1`, whenever `n ≥ s + ⌈(3/2)(r-1)s⌉ + 2(r-1)`,
`Erdos1020.f n r (s + 1) = n.choose r - (n - s).choose r`. -/
theorem erdos_1020_bucket_chebyshev_5A {n r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hn : s + ⌈((3 : ℚ) / 2) * ((r - 1) * s)⌉₊ + 2 * (r - 1) ≤ n) :
    Erdos1020.f n r (s + 1) = n.choose r - (n - s).choose r := by
  have hceil : ⌈((3 : ℚ) / 2) * ((r - 1) * s : ℕ)⌉₊ ≤ n - s - 2 * (r - 1) := by
    have hcast : (((r - 1) * s : ℕ) : ℚ) = ((r : ℚ) - 1) * (s : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast]
    omega
  have hlin := linear_of_nat_ceil_le (a := 3) (d := 2) (m := (r - 1) * s) (by omega) hceil
  have hlin' : 2 * s + 3 * (r - 1) * s + 4 * (r - 1) ≤ 2 * n := by
    have : 3 * ((r - 1) * s) = 3 * (r - 1) * s := by ring
    omega
  exact erdos_1020_bucket_chebyshev_5A_linear hr hs hlin'

/-- **Theorem 5A Corollary (`2 * n ≥ 3 * r * s + 4 * r`, ALL `r ≥ 3`, ALL `s ≥ 1`):** -/
theorem erdos_1020_bucket_chebyshev_5A_cor {n r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hn : 3 * r * s + 4 * r ≤ 2 * n) :
    Erdos1020.f n r (s + 1) = n.choose r - (n - s).choose r := by
  have hlin : 2 * s + 3 * (r - 1) * s + 4 * (r - 1) ≤ 2 * n := by
    have h1 : (r - 1) + 1 = r := by omega
    have h2 : 3 * (r - 1) * s + 3 * s = 3 * r * s := by
      calc 3 * (r - 1) * s + 3 * s = 3 * ((r - 1) + 1) * s := by ring
        _ = 3 * r * s := by rw [h1]
    have h3 : 4 * (r - 1) + 4 = 4 * r := by omega
    omega
  exact erdos_1020_bucket_chebyshev_5A_linear hr hs hlin

end BucketChebyshev

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- The strict middle range for `k = 3` (`s = 2`) and `r ≥ 6` below the threshold of 5A. -/
def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r → ∀ n : ℕ, 3 * r < n → n < 5 * r - 3 →
    Erdos1020.f n r 3 ≤ max ((3 * r - 1).choose r) (n.choose r - (n - 2).choose r)

/-- The strict middle range for `k = 4` (`s = 3`) and `r ≥ 5` below the threshold of 5A. -/
def H2 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ n : ℕ, 4 * r < n → 2 * n < 13 * r - 7 →
    Erdos1020.f n r 4 ≤ max ((4 * r - 1).choose r) (n.choose r - (n - 3).choose r)

/-- The strict middle range for `k ≥ 5` and `r ≥ 5` below the threshold of 5A. -/
def H3 : Prop :=
  ∀ r : ℕ, 5 ≤ r → ∀ n k : ℕ, 5 ≤ k → r * k < n →
    2 * n < 2 * (k - 1) + 3 * (r - 1) * (k - 1) + 4 * (r - 1) →
    Erdos1020.f n r k ≤ max ((r * k - 1).choose r) (n.choose r - (n - k + 1).choose r)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 r hr n k hk h53 hnk _hupper
  by_cases hA : 2 * (k - 1) + 3 * (r - 1) * (k - 1) + 4 * (r - 1) ≤ 2 * n
  · have hk1 : k - 1 + 1 = k := by omega
    have hkn : k ≤ n := le_of_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left k (by omega)) hnk)
    have h5A := BucketChebyshev.erdos_1020_bucket_chebyshev_5A_linear (n := n) (r := r)
      (s := k - 1) (by omega) (by omega) hA
    rw [hk1, show n - (k - 1) = n - k + 1 by omega] at h5A
    rw [h5A]
    exact le_max_right _ _
  rcases (show k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with rfl | rfl | hk5
  · have hr6 : 6 ≤ r := by omega
    have hn : n < 5 * r - 3 := by
      have : 3 * (r - 1) * (3 - 1) = 6 * (r - 1) := by
        show 3 * (r - 1) * 2 = 6 * (r - 1)
        omega
      omega
    have := h1 r hr6 n (by omega) hn
    rwa [show r * 3 = 3 * r by ring, show n - 3 + 1 = n - 2 by omega]
  · have hn : 2 * n < 13 * r - 7 := by
      have : 3 * (r - 1) * (4 - 1) = 9 * (r - 1) := by
        show 3 * (r - 1) * 3 = 9 * (r - 1)
        omega
      omega
    have := h2 r hr n (by omega) hn
    rwa [show r * 4 = 4 * r by ring, show n - 4 + 1 = n - 3 by omega]
  · exact h3 r hr n k hk5 hnk (Nat.lt_of_not_le hA)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

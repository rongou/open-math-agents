import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-
Reduces `(r = 4, k = 5)` (`OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3`) via Theorem L (`ladder_theorem_all_n`) and
Rank-2 Erdős–Gallai (`emc_rank2_all_s`) to:
- `H1`: Rank-3 EMC at `k = 5` (`s = 4`, all `n ≥ 14`),
- `H2`: the single Kleitman-point inequality `(KS_{4, 4})` at `n = 20`.
-/


/-
Reduction Erdos1020.erdos_1020.R2, credited to @aptimass.

For each uniformity and matching size it suffices to check the two consecutive
ground-set sizes at which the two construction sizes exchange order. Below the
transition, extend the ground set. Above it, use the shifted-family link induction.
The lower-rank star already dominates at the higher-rank starting point by Pascal's rule.

Averaging over partitions settles n = r * k. Convexity of the binomial
coefficients bounds the first star point by r * k + (k - 1) / 2, so for
matching sizes three and four only the star point can remain.

The shifting, transport, graph and link arguments are from the repository's
Erdos1020.erdos_1020.R1.H2.R1.H1.R1 reduction. The lower constructions are due to
@ivillar, the boundary cases to @dk8827, and the intersecting case to @rickmanelius.
-/

namespace R2SupportW4BR1.Shifting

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

end R2SupportW4BR1.Shifting

namespace R2SupportW4BR1.Shifting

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

theorem choose2_step (a B : ℕ) (hB : B ≤ a) : ∀ d, a.choose 2 + d * B ≤ (a + d).choose 2
  | 0 => by simp
  | d + 1 => by
    have ih := choose2_step a B hB d
    have h3 : (a + d + 1).choose 2 = (a + d).choose 1 + (a + d).choose 2 :=
      Nat.choose_succ_succ' (a + d) 1
    rw [show a + (d + 1) = a + d + 1 by ring, h3, Nat.choose_one_right, add_mul, one_mul]
    omega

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

/-- Erdős–Gallai for shifted graphs inside [m], in the star regime. -/
theorem eg_shifted (m s : ℕ) (hm : 3 * s + 2 ≤ m) (hmn : m ≤ n) (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m)
    (hsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L)
    (hM : ¬ L.HasHypergraphMatching (s + 1)) :
    L.card + (m - s).choose 2 ≤ m.choose 2 := by
  -- some pattern pair {t, 2s+1-t} is missing
  have hpat : ∃ t, t ≤ s ∧ ∀ (ht1 : t < n) (ht2 : 2 * s + 1 - t < n),
      ({⟨t, ht1⟩, ⟨2 * s + 1 - t, ht2⟩} : Finset (Fin n)) ∉ L := by
    by_contra hcon
    push Not at hcon
    choose h1 h2 hmem using hcon
    apply hM
    let g : Fin (s + 1) → Finset (Fin n) := fun t =>
      {⟨t, h1 t (by omega)⟩, ⟨2 * s + 1 - t, h2 t (by omega)⟩}
    have hg : ∀ (t t' : Fin (s + 1)), t ≠ t' → Disjoint (g t) (g t') := by
      intro t t' htt
      have htt' : (t : ℕ) ≠ t' := fun h => htt (Fin.ext h)
      rw [disjoint_left]
      intro x hx hx'
      simp only [g, mem_insert, mem_singleton, Fin.ext_iff] at hx hx'
      have := t.isLt
      have := t'.isLt
      omega
    have hginj : Function.Injective g := by
      intro t t' h
      by_contra hne
      have hd := hg t t' hne
      rw [h, disjoint_self_iff_empty] at hd
      have : (⟨(t' : ℕ), h1 t' (by omega)⟩ : Fin n) ∈ g t' := by simp [g]
      rw [hd] at this
      simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.mp he
      exact hmem t (by omega)
    · rw [card_image_of_injective _ hginj, card_univ, Fintype.card_fin]
    · rw [coe_image]
      rintro x ⟨t, -, rfl⟩ y ⟨t', -, rfl⟩ hxy
      exact hg t t' (fun h => hxy (by rw [h]))
  obtain ⟨t, hts, hmiss⟩ := hpat
  have htn : t < n := by omega
  have hqn : 2 * s + 1 - t < n := by omega
  -- every edge meets [t] or lies in [t, 2s+1-t)
  have hcover : ∀ e ∈ L, (∃ x ∈ e, (x : ℕ) < t) ∨
      ∀ x ∈ e, t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t := by
    intro e he
    by_contra hcon
    push Not at hcon
    obtain ⟨hnot, y, hy, hyc⟩ := hcon
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hL e he).1
    -- order the pair
    wlog hlt : a < b generalizing a b
    · exact this b a (Ne.symm hab) (by rw [pair_comm]; exact he) (by
        intro x hx; exact hnot x (by rw [pair_comm]; exact hx)) (by rw [pair_comm]; exact hy)
        (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
    have hat : t ≤ (a : ℕ) := hnot a (by simp)
    have hbt : t ≤ (b : ℕ) := hnot b (by simp)
    have hab' : (a : ℕ) < b := hlt
    have hbq : 2 * s + 1 - t ≤ (b : ℕ) := by
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · have := hyc (hnot y (by simp)); omega
      · exact hyc (hnot y (by simp))
    set p : Fin n := ⟨t, htn⟩
    set q : Fin n := ⟨2 * s + 1 - t, hqn⟩
    -- step 1: move a down to t
    have h1 : ({p, b} : Finset (Fin n)) ∈ L := by
      by_cases hap : (a : ℕ) = t
      · have : a = p := Fin.ext hap
        rw [← this]; exact he
      · have hpa : p < a := by
          show (t : ℕ) < a
          omega
        have := hsh {a, b} he p a hpa (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          constructor <;> simp [p] <;> omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p] at *
        omega
    -- step 2: move b down to 2s+1-t
    have h2 : ({p, q} : Finset (Fin n)) ∈ L := by
      by_cases hbq' : (b : ℕ) = 2 * s + 1 - t
      · have : b = q := Fin.ext hbq'
        rw [← this]; exact h1
      · have hqb : q < b := by
          show 2 * s + 1 - t < (b : ℕ)
          omega
        have := hsh {p, b} h1 q b hqb (by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          simp only [p, q]
          omega) (by simp)
        convert this using 1
        ext x
        simp only [mem_insert, mem_singleton, mem_sdiff, mem_union, Fin.ext_iff]
        simp only [p, q] at *
        omega
    exact hmiss htn hqn h2
  -- count
  have hX := count_meet m t (by omega) hmn
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  set X := (Rm.powersetCard 2).filter (fun e : Finset (Fin n) => ∃ x ∈ e, (x : ℕ) < t)
  set I := (univ : Finset (Fin n)).filter (fun x : Fin n => t ≤ (x : ℕ) ∧ (x : ℕ) < 2 * s + 1 - t)
  have hLXY : L ⊆ X ∪ I.powersetCard 2 := by
    intro e he
    rw [mem_union]
    rcases hcover e he with h | h
    · left
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨?_, (hL e he).1⟩, h⟩
      intro x hx
      simp only [Rm, mem_filter, mem_univ, true_and]
      exact (hL e he).2 x hx
    · right
      rw [mem_powersetCard]
      refine ⟨?_, (hL e he).1⟩
      intro x hx
      simp only [I, mem_filter, mem_univ, true_and]
      exact h x hx
  have hI : I.card = 2 * (s - t) + 1 := by
    rw [card_Ico t (2 * s + 1 - t) (by omega) (by omega)]
    omega
  have hcardL := (card_le_card hLXY).trans (card_union_le _ _)
  rw [card_powersetCard, hI, choose2_odd] at hcardL
  have hstep := choose2_step (m - s) (2 * (s - t) + 1) (by omega) (s - t)
  rw [show m - s + (s - t) = m - t by omega] at hstep
  have e1 : (s - t) * (2 * (s - t) + 1) = (s - t) * (2 * (s - t) + 1) := rfl
  generalize (s - t) * (2 * (s - t) + 1) = P at hcardL hstep
  omega

end Induct

end R2SupportW4BR1.Shifting

namespace R2SupportW4BR1.Shifting

open Finset UV FinsetFamily

section Gen

variable {n : ℕ}

theorem map_preimage_eq (m : ℕ) (hmn : m ≤ n) (e : Finset (Fin n)) (he : ∀ x ∈ e, (x : ℕ) < m) :
    (e.preimage (Fin.castLEEmb hmn) (Fin.castLEEmb hmn).injective.injOn).map
      (Fin.castLEEmb hmn) = e := by
  ext x
  simp only [mem_map, mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨⟨x, he x hx⟩, ?_, ?_⟩
    · have : Fin.castLEEmb hmn ⟨x, he x hx⟩ = x := Fin.ext rfl
      rw [this]; exact hx
    · exact Fin.ext rfl

/-- A family on Fin n supported on [m] is counted by f m. -/
theorem transport (m r k : ℕ) (hmn : m ≤ n) (G : Finset (Finset (Fin n)))
    (hG : ∀ e ∈ G, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) (hM : ¬ G.HasHypergraphMatching k) :
    G.card ≤ Erdos1020.f m r k := by
  classical
  set emb := Fin.castLEEmb hmn
  let pre : Finset (Fin n) → Finset (Fin m) := fun e => e.preimage emb emb.injective.injOn
  have hpre : ∀ e ∈ G, (pre e).map emb = e := fun e he => map_preimage_eq m hmn e (hG e he).2
  set G' := G.image pre
  have hinj : Set.InjOn pre (G : Set (Finset (Fin n))) := by
    intro a ha b hb hab
    rw [← hpre a ha, ← hpre b hb]
    simp only [pre] at hab ⊢
    rw [hab]
  have hcard : G'.card = G.card := card_image_of_injOn hinj
  have hG'r : ∀ e' ∈ G', e'.card = r := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    rw [← card_map emb, hpre e he]
    exact (hG e he).1
  have hM' : ¬ G'.HasHypergraphMatching k := by
    rintro ⟨M', hM'G, hM'c, hM'd⟩
    apply hM
    refine ⟨M'.image (fun e' => e'.map emb), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨e', he', rfl⟩ := mem_image.mp hx
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hM'G he')
      rw [hpre e he]; exact he
    · rw [card_image_of_injective _ (map_injective emb), hM'c]
    · rw [coe_image]
      rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ hxy
      rw [disjoint_map]
      exact hM'd ha hb (fun h => hxy (by rw [h]))
  rw [← hcard]
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin m)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  refine ⟨?_, hM'⟩
  rw [mem_powerset]
  intro e he
  rw [mem_powersetCard]
  exact ⟨subset_univ _, hG'r e he⟩

/-- the link of the top vertex v = m of a shifted family has no k-matching once 3k ≤ m -/
theorem link_nomatch (m k r : ℕ) (hm : (r + 1) * k ≤ m) (hmn : m < n) (G : Finset (Finset (Fin n)))
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) (hM : ¬ G.HasHypergraphMatching k)
    (L : Finset (Finset (Fin n)))
    (hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert (⟨m, hmn⟩ : Fin n) e ∈ G) :
    ¬ L.HasHypergraphMatching k := by
  classical
  rintro ⟨M, hML, hMc, hMd⟩
  set v : Fin n := ⟨m, hmn⟩ with hv
  set U := M.biUnion id with hUdef
  have hU : U.card ≤ r * k := by
    calc U.card ≤ ∑ e ∈ M, (id e).card := card_biUnion_le
      _ = ∑ _e ∈ M, r := sum_congr rfl (fun e he => (hL e (hML he)).1)
      _ = r * k := by rw [sum_const, smul_eq_mul, hMc, mul_comm]
  set Rm := (univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)
  have hAv : k ≤ (Rm \ U).card := by
    have h1 := le_card_sdiff U Rm
    rw [card_lt m hmn.le] at h1
    have : (r + 1) * k = r * k + k := by ring
    generalize r * k = P at hU hm this
    omega
  obtain ⟨C, hCA, hCc⟩ := exists_subset_card_eq hAv
  have hcardeq : Fintype.card {x // x ∈ M} = Fintype.card {x // x ∈ C} := by
    rw [Fintype.card_coe, Fintype.card_coe, hMc, hCc]
  let g : {x // x ∈ M} ≃ {x // x ∈ C} := Fintype.equivOfCardEq hcardeq
  have hgC : ∀ e : {x // x ∈ M}, (g e).1 ∈ Rm ∧ (g e).1 ∉ U := by
    intro e
    have := hCA (g e).2
    exact mem_sdiff.mp this
  have hgnot : ∀ e e' : {x // x ∈ M}, (g e).1 ∉ e'.1 := by
    intro e e' hc
    exact (hgC e).2 (mem_biUnion.mpr ⟨e'.1, e'.2, hc⟩)
  let φ : {x // x ∈ M} → Finset (Fin n) := fun e => insert (g e).1 e.1
  have hφd : ∀ e1 e2 : {x // x ∈ M}, e1 ≠ e2 → Disjoint (φ e1) (φ e2) := by
    intro e1 e2 hne
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [φ, mem_insert] at hx1 hx2
    rcases hx1 with h1 | h1 <;> rcases hx2 with h2 | h2
    · exact hne (g.injective (Subtype.ext (h1.symm.trans h2)))
    · exact hgnot e1 e2 (h1 ▸ h2)
    · exact hgnot e2 e1 (h2 ▸ h1)
    · exact disjoint_left.mp (hMd e1.2 e2.2 (fun h => hne (Subtype.ext h))) h1 h2
  have hφinj : Function.Injective φ := by
    intro e1 e2 h
    by_contra hne
    have hd := hφd e1 e2 hne
    rw [h, disjoint_self_iff_empty] at hd
    have : (g e2).1 ∈ φ e2 := mem_insert_self _ _
    rw [hd] at this
    simp at this
  have hφG : ∀ e : {x // x ∈ M}, φ e ∈ G := by
    intro e
    obtain ⟨-, hlt, hins⟩ := hL e.1 (hML e.2)
    set c := (g e).1
    have hcm : (c : ℕ) < m := by
      have := (hgC e).1
      simp only [Rm, mem_filter, mem_univ, true_and] at this
      exact this
    have hcv : c < v := by
      show (c : ℕ) < m
      exact hcm
    have hvnot : v ∉ e.1 := by
      intro hve
      have := hlt v hve
      simp [hv] at this
    have hcnot : c ∉ insert v e.1 := by
      rw [mem_insert, not_or]
      exact ⟨ne_of_lt hcv, hgnot e e⟩
    have := hG (insert v e.1) hins c v hcv hcnot (mem_insert_self _ _)
    convert this using 1
    ext x
    simp only [φ, mem_insert, mem_sdiff, mem_union, mem_singleton]
    constructor
    · rintro (h | h)
      · refine ⟨Or.inr h, ?_⟩
        rw [h]; exact ne_of_lt hcv
      · refine ⟨Or.inl (Or.inr h), ?_⟩
        rintro rfl; exact hvnot h
    · rintro ⟨(h | h) | h, hx⟩
      · exact absurd h hx
      · exact Or.inr h
      · exact Or.inl h
  apply hM
  refine ⟨M.attach.image φ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨e, -, rfl⟩ := mem_image.mp hx
    exact hφG e
  · rw [card_image_of_injective _ hφinj, card_attach, hMc]
  · rw [coe_image]
    rintro x ⟨a, -, rfl⟩ y ⟨b, -, rfl⟩ hxy
    exact hφd a b (fun h => hxy (by rw [h]))

theorem trace_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1))
    (G : Finset (Finset (Fin n))) (hG3 : ∀ e ∈ G, e.card = r + 1)
    (hGM : ¬ G.HasHypergraphMatching k)
    (hG : ∀ A ∈ G, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ G) :
    ∀ m, m0 ≤ m → m ≤ n →
      (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m)).card +
        (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro hmn
    have := transport m0 (r + 1) k hmn (G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m0))
      (fun e he => ⟨hG3 e (filter_subset _ _ he), (mem_filter.mp he).2⟩)
      (fun ⟨M, hMG, hMc, hMd⟩ => hGM ⟨M, hMG.trans (filter_subset _ _), hMc, hMd⟩)
    omega
  | succ m hm ih =>
    intro hmn
    have ih := ih (by omega)
    have hmlt : m < n := by omega
    set v : Fin n := ⟨m, hmlt⟩ with hv
    set Fm := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m) with hFm
    set Fm1 := G.filter (fun A : Finset (Fin n) => ∀ x ∈ A, (x : ℕ) < m + 1) with hFm1
    set Top := Fm1.filter (fun A => v ∈ A) with hTop
    have hrest : Fm1.filter (fun A => ¬ v ∈ A) = Fm := by
      ext A
      simp only [hFm, hFm1, mem_filter]
      constructor
      · rintro ⟨⟨hAG, hA⟩, hvA⟩
        refine ⟨hAG, fun x hx => ?_⟩
        have h1 := hA x hx
        have h2 : x ≠ v := fun h => hvA (h ▸ hx)
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rintro ⟨hAG, hA⟩
        refine ⟨⟨hAG, fun x hx => by have := hA x hx; omega⟩, fun hvA => ?_⟩
        have := hA v hvA
        simp [hv] at this
    have hsplit : Top.card + Fm.card = Fm1.card := by
      rw [← hrest]
      exact card_filter_add_card_filter_not _
    set L := Top.image (fun A => A.erase v) with hLdef
    have hLc : L.card = Top.card := by
      apply card_image_of_injOn
      intro A hA B hB h
      have hvA := (mem_filter.mp hA).2
      have hvB := (mem_filter.mp hB).2
      simp only at h
      rw [← insert_erase hvA, ← insert_erase hvB, h]
    have hL : ∀ e ∈ L, e.card = r ∧ (∀ x ∈ e, (x : ℕ) < m) ∧ insert v e ∈ G := by
      intro e he
      obtain ⟨A, hA, rfl⟩ := mem_image.mp he
      have hvA := (mem_filter.mp hA).2
      have hA1 := (mem_filter.mp hA).1
      have hAG := (mem_filter.mp hA1).1
      have hAlt := (mem_filter.mp hA1).2
      refine ⟨?_, ?_, ?_⟩
      · rw [card_erase_of_mem hvA, hG3 A hAG, Nat.add_sub_cancel]
      · intro x hx
        have h1 := hAlt x (mem_of_mem_erase hx)
        have h2 : x ≠ v := ne_of_mem_erase hx
        have h3 : (x : ℕ) ≠ m := fun h => h2 (Fin.ext h)
        omega
      · rw [insert_erase hvA]; exact hAG
    have hLnm := link_nomatch m k r (by omega) hmlt G hG hGM L hL
    have hLsh : ∀ e ∈ L, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L := by
      intro e he i j hij hie hje
      obtain ⟨he2, hlt, hins⟩ := hL e he
      have hjm : (j : ℕ) < m := hlt j hje
      have hiv : i ≠ v := by
        intro h
        have : (i : ℕ) = m := by rw [h]
        have : (i : ℕ) < j := hij
        omega
      have hjv : j ≠ v := by
        intro h
        have : (j : ℕ) = m := by rw [h]
        omega
      have hvnot : v ∉ e := by
        intro hve
        have := hlt v hve
        simp [hv] at this
      have hA' := hG (insert v e) hins i j hij
        (by rw [mem_insert, not_or]; exact ⟨hiv, hie⟩) (mem_insert_of_mem hje)
      rw [hLdef, mem_image]
      refine ⟨(insert v e ∪ {i}) \ {j}, ?_, ?_⟩
      · rw [hTop, mem_filter, hFm1, mem_filter]
        refine ⟨⟨hA', ?_⟩, ?_⟩
        · intro x hx
          simp only [mem_sdiff, mem_union, mem_insert, mem_singleton] at hx
          rcases hx.1 with (h | h) | h
          · rw [h]; simp [hv]
          · have := hlt x h; omega
          · rw [h]; have : (i : ℕ) < j := hij; omega
        · simp only [mem_sdiff, mem_union, mem_insert, mem_singleton]
          refine ⟨by simp, ?_⟩
          intro h
          exact hjv h.symm
      · ext x
        simp only [mem_erase, mem_sdiff, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hxv, (h | h) | h, hxj⟩
          · exact absurd h hxv
          · exact ⟨Or.inl h, hxj⟩
          · exact ⟨Or.inr h, hxj⟩
        · rintro ⟨h | h, hxj⟩
          · exact ⟨fun hx => hvnot (hx ▸ h), Or.inl (Or.inr h), hxj⟩
          · exact ⟨fun hx => hiv (h ▸ hx), Or.inr h, hxj⟩
    have hEG := hprev m (by omega) (by omega) L
      (fun e he => ⟨(hL e he).1, (hL e he).2.1⟩) hLsh hLnm
    have p1 : (m + 1).choose (r + 1) = m.choose r + m.choose (r + 1) := Nat.choose_succ_succ' m r
    have hkr : k ≤ (r + 1) * k := Nat.le_mul_of_pos_left k (by omega)
    have p2 : (m + 1 - (k - 1)).choose (r + 1) =
        (m - (k - 1)).choose r + (m - (k - 1)).choose (r + 1) := by
      rw [show m + 1 - (k - 1) = (m - (k - 1)) + 1 by omega]
      exact Nat.choose_succ_succ' _ r
    omega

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


/-- support form of the step: the claim for r on [a, n] and the base at m0 give the claim for r+1 -/
theorem support_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
    (hprev : ∀ m, a ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose r ≤ m.choose r)
    (hbase : Erdos1020.f m0 (r + 1) k + (m0 - (k - 1)).choose (r + 1) ≤ m0.choose (r + 1)) :
    ∀ m, m0 ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r + 1 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose (r + 1) ≤ m.choose (r + 1) := by
  intro m hm hmn L hL hLsh hLM
  have := trace_step k r hk a m0 ham hm0 hprev hbase L (fun e he => (hL e he).1) hLM hLsh m hm hmn
  rwa [filter_true_of_mem (fun A hA => (hL A hA).2)] at this

/-- the graph case, unconditionally -/
theorem support_two (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 2 * k + (k - 1) * (2 - 1) ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose 2 ≤ m.choose 2 := by
  intro m hm hmn L hL hLsh hLM
  exact eg_shifted m (k - 1) (by omega) hmn L hL hLsh (by rwa [show k - 1 + 1 = k by omega])

theorem f_of_support (r k : ℕ) (n : ℕ)
    (hS : ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = r ∧ ∀ x ∈ e, (x : ℕ) < n) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (n - (k - 1)).choose r ≤ n.choose r) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    Erdos1020.f n r k ≤ n.choose r - (n - k + 1).choose r := by
  apply f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hG3, hGM, hGs⟩ :=
    exists_shifted r k H (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  have key := hS G (fun e he => ⟨hG3 e he, fun x _ => x.isLt⟩)
    (fun A hA i j hij hi hj => shifted_mem G hGs A hA i j hij hi hj) hGM
  rw [hGc, show n - (k - 1) = n - k + 1 by omega] at key
  omega

/-- triple systems: the star bound at one point m0 ≥ 3k propagates upward -/
theorem from_base (k : ℕ) (hk : 1 ≤ k) (m0 : ℕ) (hm0 : 3 * k ≤ m0)
    (hbase : Erdos1020.f m0 3 k ≤ m0.choose 3 - (m0 - k + 1).choose 3) (n : ℕ) (hn : m0 ≤ n) :
    Erdos1020.f n 3 k ≤ n.choose 3 - (n - k + 1).choose 3 := by
  have hle : (m0 - k + 1).choose 3 ≤ m0.choose 3 := Nat.choose_le_choose 3 (by omega)
  have hb' : Erdos1020.f m0 (2 + 1) k + (m0 - (k - 1)).choose (2 + 1) ≤ m0.choose (2 + 1) := by
    rw [show m0 - (k - 1) = m0 - k + 1 by omega]
    show Erdos1020.f m0 3 k + (m0 - k + 1).choose 3 ≤ m0.choose 3
    omega
  apply f_of_support 3 k n _ hk (by omega)
  intro L hL hLsh hLM
  exact support_step (n := n) k 2 hk (2 * k + (k - 1) * (2 - 1)) m0 (by omega) (by omega)
    (support_two k hk) hb' n hn le_rfl L hL hLsh hLM

end Gen

end R2SupportW4BR1.Shifting

namespace R2SupportW4BR1

open Finset Erdos1020

theorem le_f {n r k : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hM : ¬ H.HasHypergraphMatching k) : H.card ≤ f n r k := by
  unfold f Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  exact ⟨mem_powerset.mpr hH, hM⟩

theorem part1 (n r k : ℕ) (hr : 1 ≤ r) (hk : 0 < k) (hn : r * k - 1 ≤ n) :
    (r * k - 1).choose r ≤ f n r k := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (n := r * k - 1) (by simpa using hn)
  have h := le_f (k := k) (S.powersetCard r) (powersetCard_mono (subset_univ S)) ?_
  · rwa [card_powersetCard, hS] at h
  · rintro ⟨M, hMH, hMc, hMd⟩
    have hsub : M.biUnion id ⊆ S := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (hMH he)).1 hxe
    have hcard : (M.biUnion id).card = ∑ e ∈ M, e.card :=
      card_biUnion (fun x hx y hy hxy => hMd hx hy hxy)
    have hsum : ∑ e ∈ M, e.card = k * r := by
      rw [sum_congr rfl (fun e he => (mem_powersetCard.mp (hMH he)).2), sum_const, hMc,
        smul_eq_mul]
    have h1 := card_le_card hsub
    rw [hcard, hsum, hS] at h1
    have h2 : 1 ≤ r * k := Nat.mul_pos hr hk
    rw [mul_comm] at h1
    omega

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

private theorem full_family_upper (n r k : ℕ) : f n r k ≤ n.choose r := by
  classical
  unfold f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))] at hH
  exact (card_le_card (mem_powerset.mp hH.1)).trans_eq (by simp)

private theorem zero_for_one (n r : ℕ) : f n r 1 = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  by_contra! hPos
  obtain ⟨e, he⟩ := card_pos.mp hPos
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching 1)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching 1))] at hH
  exact hH.2 ⟨{e}, by simpa using he, by simp, by simp [Set.pairwise_singleton]⟩

lemma case_two (r n : ℕ) (hr : 3 ≤ r) (hn : r * 2 ≤ n) :
    Erdos1020.f n r 2 ≤ max ((r * 2 - 1).choose r) (n.choose r - (n - 2 + 1).choose r) := by
  classical
  have key : Erdos1020.f n r 2 ≤ (n - 1).choose (r - 1) := by
    unfold Erdos1020.f Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H hH
    simp only [Finset.mem_filter, Finset.mem_powerset] at hH
    obtain ⟨hsub, hnot⟩ := hH
    have hsized : (H : Set (Finset (Fin n))).Sized r := by
      intro e he
      have h := hsub (Finset.mem_coe.mp he)
      rw [Finset.mem_powersetCard] at h
      exact h.2
    have hint : (H : Set (Finset (Fin n))).Intersecting := by
      intro a ha b hb hdisj
      by_cases hab : a = b
      · subst hab
        have hcard := hsized ha
        rw [Finset.disjoint_self_iff_empty] at hdisj
        rw [hdisj, Finset.card_empty] at hcard
        omega
      · apply hnot
        refine ⟨{a, b}, ?_, Finset.card_pair hab, ?_⟩
        · intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_coe.mp ha
          · exact Finset.mem_coe.mp hb
        · intro x hx y hy hxy
          rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hdisj
          · exact hdisj.symm
          · exact absurd rfl hxy
    exact Finset.erdos_ko_rado hint hsized (by omega)
  have hn1 : n - 2 + 1 = n - 1 := by omega
  rw [hn1]
  have hpascal : n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp [Nat.choose_succ_succ]
  exact le_trans key (le_trans (by omega) (le_max_right _ _))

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

/-- Pairwise disjoint blocks of a given size. -/
lemma D_exists_blocks {α : Type*} [Fintype α] [DecidableEq α] (t l : ℕ)
    (h : t * l ≤ Fintype.card α) :
    ∃ B : ℕ → Finset α, (∀ j < t, (B j).card = l) ∧
      ∀ j < t, ∀ j' < t, j ≠ j' → Disjoint (B j) (B j') := by
  obtain ⟨f⟩ : Nonempty (Fin t × Fin l ↪ α) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine ⟨fun j => if hj : j < t then
    (univ : Finset (Fin l)).image (fun x => f (⟨j, hj⟩, x)) else ∅, ?_, ?_⟩
  · intro j hj
    simp only [dif_pos hj]
    rw [Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      have := f.injective hxy
      simpa using this
  · intro j hj j' hj' hne
    simp only [dif_pos hj, dif_pos hj']
    rw [Finset.disjoint_left]
    intro a ha ha'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp ha'
    have := f.injective hy
    simp only [Prod.mk.injEq, Fin.mk.injEq] at this
    exact hne this.1.symm

/-- Each partition into k blocks misses at least one of its blocks. -/
lemma packing_density (n r k : ℕ) (hr : 0 < r) (hk : 0 < k) (hn : k*r ≤ n)
    (F : Finset (Finset (Fin n))) (hF : ∀ A ∈ F, A.card = r)
    (hM : ¬ F.HasHypergraphMatching k) :
    k * F.card ≤ (k-1) * n.choose r := by
  classical
  obtain ⟨B, hB, hdis⟩ := D_exists_blocks (α := Fin n) k r (by simpa using hn)
  let N := fun π : Equiv.Perm (Fin n) => (range k).filter (fun j => (B j).map π.toEmbedding ∈ F)
  have hN (π : Equiv.Perm (Fin n)) : (N π).card ≤ k-1 := by
    by_contra! hbad
    have heq : N π = range k := eq_of_subset_of_card_le (filter_subset _ _) (by rw [card_range]; omega)
    let b := fun j => (B j).map π.toEmbedding
    have hb (j) (hj : j ∈ range k) : b j ∈ F := by
      rw [← heq] at hj
      exact (mem_filter.mp hj).2
    have hbd (i) (hi : i ∈ range k) (j) (hj : j ∈ range k) (hne : i ≠ j) :
        Disjoint (b i) (b j) :=
      (disjoint_map π.toEmbedding).mpr (hdis i (mem_range.mp hi) j (mem_range.mp hj) hne)
    have hinj : Set.InjOn b (range k : Set ℕ) := by
      intro i hi j hj he
      by_contra hne
      have hd := hbd i hi j hj hne
      rw [he, disjoint_self_iff_empty] at hd
      have hc : (b j).card = r := by rw [show b j = _ from rfl, card_map, hB j (mem_range.mp hj)]
      rw [hd, card_empty] at hc
      omega
    apply hM
    refine ⟨(range k).image b, ?_, by rw [card_image_of_injOn hinj, card_range], ?_⟩
    · exact image_subset_iff.mpr hb
    · rw [coe_image]
      rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ hne
      exact hbd i hi j hj (fun he => hne (congrArg b he))
  let c := (univ.filter (fun π : Equiv.Perm (Fin n) =>
    (B 0).map π.toEmbedding = B 0)).card
  have hc : c * n.choose r = n.factorial := by
    simpa [c] using D_cnt_mul (B 0) (B 0) r (hB 0 hk) (hB 0 hk)
  have hcpos : 0 < c := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at hc
    exact Nat.factorial_ne_zero _ hc.symm
  have hchpos : 0 < n.choose r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hc
    exact Nat.factorial_ne_zero _ hc.symm
  have hsum : ∑ π : Equiv.Perm (Fin n), (N π).card = k * (F.card * c) := by
    have h1 (π : Equiv.Perm (Fin n)) : (N π).card =
        ∑ j ∈ range k, if (B j).map π.toEmbedding ∈ F then 1 else 0 := card_filter _ _
    rw [sum_congr rfl (fun π _ => h1 π), sum_comm]
    have h2 (j) (hj : j ∈ range k) : (∑ π : Equiv.Perm (Fin n),
        if (B j).map π.toEmbedding ∈ F then 1 else 0) = F.card * c := by
      rw [← card_filter]
      apply D_cnt_family
      intro A hA
      apply Nat.eq_of_mul_eq_mul_right hchpos
      rw [hc]
      simpa using D_cnt_mul (B j) A r (hB j (mem_range.mp hj)) (hF A hA)
    rw [sum_congr rfl h2, sum_const, card_range, smul_eq_mul]
  have total := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) (fun π _ => hN π)
  rw [hsum, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, ← hc] at total
  apply Nat.le_of_mul_le_mul_right _ hcpos
  calc k * F.card * c = k * (F.card * c) := by ring
       _ ≤ c * n.choose r * (k-1) := total
       _ = (k-1) * n.choose r * c := by ring

lemma clique_identity (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    (r*k-1).choose r = (k-1) * (r*k-1).choose (r-1) := by
  let x := (r*k-1).choose (r-1)
  have hp := Nat.choose_succ_succ (r*k-1) (r-1)
  rw [show (r*k-1).succ = r*k from Nat.sub_add_cancel (Nat.mul_pos hr hk),
    show (r-1).succ = r from Nat.sub_add_cancel hr] at hp
  have hm := Nat.choose_mul_right (m := k) (n := r) hr.ne'
  rw [Nat.mul_comm k r] at hm
  have he : k * x = (k-1) * x + x :=
    (congrArg (fun z => z * x) (Nat.sub_add_cancel hk).symm).trans (Nat.succ_mul _ _)
  exact Nat.add_left_cancel (hp.symm.trans (hm.trans (he.trans (Nat.add_comm _ _))))

lemma perfect_upper (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    Erdos1020.f (r*k) r k ≤ (r*k-1).choose r := by
  classical
  unfold Erdos1020.f Hypergraph.extremalNumber
  apply Finset.sup_le
  intro F hF
  simp only [mem_filter, mem_powerset] at hF
  have h := packing_density (r*k) r k hr hk (Nat.mul_comm k r).le F
    (fun A hA => (mem_powersetCard.mp (hF.1 hA)).2) hF.2
  have hm := Nat.choose_mul_right (m := k) (n := r) hr.ne'
  rw [Nat.mul_comm k r] at hm
  rw [hm, mul_left_comm] at h
  rw [clique_identity r k hr hk]
  exact Nat.le_of_mul_le_mul_left h hk


/-- Upper bound at the final strictly clique-dominated point. -/
lemma choose_increments (a b p d : ℕ) (hab : a ≤ b) :
    (a+d).choose p + b.choose p ≤ a.choose p + (b+d).choose p := by
  cases p with
  | zero => simp
  | succ p =>
    induction d with
    | zero => simp
    | succ d ih =>
      have hp : ∀ x, (x+(d+1)).choose (p+1) = (x+d).choose p + (x+d).choose (p+1) :=
        fun x => Nat.choose_succ_succ (x+d) p
      rw [hp a, hp b]
      have h := Nat.choose_le_choose p (show a+d ≤ b+d by omega)
      change (a+d).choose (p+1) + b.choose (p+1) ≤ a.choose (p+1) + (b+d).choose (p+1) at ih
      change (a+d).choose p + (a+d).choose (p+1) + b.choose (p+1) ≤
        a.choose (p+1) + ((b+d).choose p + (b+d).choose (p+1))
      omega

lemma choose_balanced (a p d : ℕ) :
    a.choose (p+1) + (d+1) * (a+d/2).choose p ≤ (a+(d+1)).choose (p+1) := by
  induction d using Nat.twoStepInduction generalizing a with
  | zero => simp [Nat.choose_succ_succ, Nat.add_comm]
  | one =>
    have hp : a.choose p ≤ (a+1).choose p := Nat.choose_le_choose p (Nat.le_succ a)
    simp only [show 1 / 2 = 0 from rfl, Nat.add_zero]
    change a.choose (p+1) + 2 * a.choose p ≤ ((a+1)+1).choose (p+1)
    rw [Nat.choose_succ_succ (a+1) p, Nat.choose_succ_succ a p]
    change a.choose (p+1) + 2 * a.choose p ≤ (a+1).choose p + (a.choose p + a.choose (p+1))
    omega
  | more d ih _ =>
    have hi := ih (a+1)
    let m := (d+2)/2
    have he : a+1+d/2 = a+m := by dsimp [m]; omega
    have ht : a+1+(d+1) = a+d+2 := by omega
    rw [he, ht] at hi
    have pair := choose_increments a (a+m) p m (by omega)
    have hle := Nat.choose_le_choose p (show a+m+m ≤ a+d+2 by dsimp [m]; omega)
    have hfirst : (a+1).choose (p+1) = a.choose p + a.choose (p+1) := Nat.choose_succ_succ a p
    have hlast : (a+(d+2+1)).choose (p+1) = (a+d+2).choose p + (a+d+2).choose (p+1) := by
      rw [show a+(d+2+1) = (a+d+2)+1 by omega]
      exact Nat.choose_succ_succ _ _
    rw [hfirst] at hi
    rw [hlast]
    change a.choose (p+1) + (d+2+1) * (a+m).choose p ≤ _
    rw [show d+2+1 = (d+1)+2 by omega, Nat.add_mul]
    omega

lemma star_large (r k n : ℕ) (hr : 0 < r) (hk : 2 ≤ k)
    (hn : r*k + (k-1)/2 ≤ n) :
    (r*k-1).choose r ≤ n.choose r - (n-k+1).choose r := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p+1 := ⟨r-1, by omega⟩
  rw [clique_identity (p+1) k (by omega) (by omega), Nat.add_sub_cancel]
  have hkn : k ≤ (p+1)*k := Nat.le_mul_of_pos_left k (by omega)
  have hc := Nat.choose_le_choose p (show (p+1)*k-1 ≤ n-k+1+(k-2)/2 by omega)
  have hcomp := Nat.mul_le_mul_left (k-1) hc
  have hgap := choose_balanced (n-k+1) p (k-2)
  rw [show k-2+1 = k-1 by omega, show n-k+1+(k-1) = n by omega] at hgap
  omega

lemma crossover (r k : ℕ) (hr : 0 < r) (hk : 2 ≤ k) :
    ∃ t, r*k ≤ t ∧ t ≤ r*k + (k-1)/2 ∧
      (r*k-1).choose r ≤ t.choose r - (t-k+1).choose r ∧
      ∀ m, r*k ≤ m → m < t →
        m.choose r - (m-k+1).choose r < (r*k-1).choose r := by
  classical
  let P := fun m : ℕ => r*k ≤ m ∧ (r*k-1).choose r ≤ m.choose r - (m-k+1).choose r
  have htop : P (r*k+(k-1)/2) := ⟨by omega, star_large r k _ hr hk le_rfl⟩
  have he : ∃ t, P t := ⟨_, htop⟩
  obtain ⟨hge, hdom⟩ := Nat.find_spec he
  refine ⟨Nat.find he, hge, Nat.find_min' he htop, hdom, ?_⟩
  intro m hm hmt
  exact lt_of_not_ge fun h => Nat.find_min he hmt ⟨hm,h⟩

lemma monotone_ground (m n r k : ℕ) (hmn : m ≤ n) : f m r k ≤ f n r k := by
  classical
  apply R2SupportW4BR1.Shifting.f_le_forall
  intro F hF hM
  let emb := Fin.castLEEmb hmn
  let e := (Finset.mapEmbedding emb).toEmbedding
  have he : ∀ A, e A = A.map emb := fun _ => rfl
  rw [← card_map e]
  apply le_f
  · intro A hA
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hA
    exact mem_powersetCard.mpr ⟨subset_univ _, by rw [he, card_map, (mem_powersetCard.mp (hF ha)).2]⟩
  · rintro ⟨M, hsub, hc, hd⟩
    apply hM
    let T := F.filter (fun a => e a ∈ M)
    have hT : T.map e = M := by
      ext a
      constructor
      · rintro ha
        obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hx).2
      · intro ha
        obtain ⟨x, hx, rfl⟩ := mem_map.mp (hsub ha)
        exact mem_map.mpr ⟨x, mem_filter.mpr ⟨hx, ha⟩, rfl⟩
    refine ⟨T, filter_subset _ _, by rw [← card_map e, hT, hc], ?_⟩
    intro a ha b hb hab
    exact (disjoint_map emb).mp (hd (mem_filter.mp ha).2 (mem_filter.mp hb).2 (e.injective.ne hab))

end R2SupportW4BR1



/-
# Kruskal–Katona Upper-Shadow Star Ratio (`upper_shadow_star_ratio`)

Proves cleanly from Mathlib's `Finset.kruskal_katona` and
`Finset.local_lubell_yamamoto_meshalkin_inequality_mul` that for every `k`-uniform family
`G : Finset (Finset (Fin N))` (`1 ≤ k < N`, `s ≤ N`) with `#G ≤ Star_k(N, s)`:

    `#G * Star_{k+1}(N, s) ≤ #(∂⁺ G) * Star_k(N, s)`

where `Star_k(N, s) = N.choose k - (N - s).choose k`.

Also proves the elementary binomial inequalities needed by `Lemma TopRatio` and `Theorem L`,
including `starCard_ge_clique` (`Star_k(N, s) ≥ ((s + 1) * k - 1).choose k` whenever
`N ≥ (s + 1) * k + s - 1`).
-/

namespace R4K5LadderR1

open Finset Nat
open scoped FinsetFamily

/-- Star size `Star_k(N, s) = C(N, k) - C(N - s, k)`. -/
private def starCard (N k s : ℕ) : ℕ :=
  N.choose k - (N - s).choose k

@[simp] lemma starCard_zero (N k : ℕ) : starCard N k 0 = 0 := by
  simp [starCard]

lemma starCard_succ_s {N k s : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    starCard N k (s + 1) = (N - 1).choose (k - 1) + starCard (N - 1) k s := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold starCard
  have h1 : (N' + 1).choose (k' + 1) = N'.choose k' + N'.choose (k' + 1) :=
    Nat.choose_succ_succ N' k'
  have h2 : N' + 1 - (s + 1) = N' - s := by omega
  have h3 : (N' - s).choose (k' + 1) ≤ N'.choose (k' + 1) := Nat.choose_le_choose _ (by omega)
  simp only [Nat.add_sub_cancel]
  rw [h1, h2]
  omega

lemma starCard_succ_N {N k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ N) :
    starCard (N + 1) k s = starCard N k s + starCard N (k - 1) s := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold starCard
  have h1 : (N + 1).choose (k' + 1) = N.choose k' + N.choose (k' + 1) :=
    Nat.choose_succ_succ N k'
  have h2 : (N + 1 - s).choose (k' + 1) = (N - s).choose k' + (N - s).choose (k' + 1) := by
    rw [show N + 1 - s = (N - s) + 1 by omega]
    exact Nat.choose_succ_succ (N - s) k'
  have h3 : (N - s).choose (k' + 1) ≤ N.choose (k' + 1) := Nat.choose_le_choose _ (by omega)
  have h4 : (N - s).choose k' ≤ N.choose k' := Nat.choose_le_choose _ (by omega)
  simp only [Nat.add_sub_cancel]
  rw [h1, h2]
  omega

lemma starCard_pos {N k s : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (hs : 1 ≤ s) :
    0 < starCard N k s := by
  have h1 : 1 ≤ N := by omega
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [starCard_succ_s hk h1]
  have hpos : 0 < (N - 1).choose (k - 1) := Nat.choose_pos (by omega)
  omega

lemma choose_mul_choose_le {M N k : ℕ} (hk : 1 ≤ k) (hMN : M ≤ N) :
    N.choose (k - 1) * M.choose k ≤ N.choose k * M.choose (k - 1) := by
  have hk_pos : 0 < k := by omega
  refine Nat.le_of_mul_le_mul_right ?_ hk_pos
  have hN : N.choose k * k = N.choose (k - 1) * (N - (k - 1)) := by
    have := Nat.choose_succ_right_eq N (k - 1)
    rwa [show k - 1 + 1 = k by omega] at this
  have hM : M.choose k * k = M.choose (k - 1) * (M - (k - 1)) := by
    have := Nat.choose_succ_right_eq M (k - 1)
    rwa [show k - 1 + 1 = k by omega] at this
  calc
    N.choose (k - 1) * M.choose k * k
      = N.choose (k - 1) * (M.choose k * k) := by ring
    _ = N.choose (k - 1) * (M.choose (k - 1) * (M - (k - 1))) := by rw [hM]
    _ ≤ N.choose (k - 1) * (M.choose (k - 1) * (N - (k - 1))) := by
        gcongr
    _ = (N.choose (k - 1) * (N - (k - 1))) * M.choose (k - 1) := by ring
    _ = (N.choose k * k) * M.choose (k - 1) := by rw [← hN]
    _ = N.choose k * M.choose (k - 1) * k := by ring

lemma choose_mul_starCard_le {M N k : ℕ} (s : ℕ) (hk : 1 ≤ k) (hMN : M ≤ N) :
    N.choose (k - 1) * starCard M (k + 1) s ≤ N.choose k * starCard M k s := by
  induction s generalizing M with
  | zero => simp
  | succ s ih =>
    by_cases hM : M = 0
    · subst hM; simp [starCard]
    · have hM1 : 1 ≤ M := by omega
      rw [starCard_succ_s (by omega) hM1, starCard_succ_s hk hM1]
      have h1 : N.choose (k - 1) * (M - 1).choose k ≤ N.choose k * (M - 1).choose (k - 1) :=
        choose_mul_choose_le hk (by omega)
      have h2 : N.choose (k - 1) * starCard (M - 1) (k + 1) s ≤
          N.choose k * starCard (M - 1) k s := ih (by omega)
      have h3 : (k + 1) - 1 = k := by omega
      rw [h3]
      linarith

lemma mul_choose_le_starCard {N k : ℕ} (t : ℕ) (hk : 1 ≤ k) (htN : t ≤ N) :
    t * (N - t).choose (k - 1) ≤ starCard N k t := by
  induction t generalizing N with
  | zero => simp
  | succ t ih =>
    have hN1 : 1 ≤ N := by omega
    rw [starCard_succ_s hk hN1]
    have hih := ih (N := N - 1) (by omega)
    have hle : (N - (t + 1)).choose (k - 1) ≤ (N - 1).choose (k - 1) :=
      Nat.choose_le_choose (k - 1) (by omega)
    have hsub : N - 1 - t = N - (t + 1) := by omega
    rw [hsub] at hih
    linarith

/-- For every `k ≥ 1`, `s ≥ 0`, and `N ≥ (s + 1) * k + s - 1`, the star beats the clique:
`C((s + 1) * k - 1, k) ≤ Star_k(N, s)`. -/
lemma starCard_ge_clique {N k s : ℕ} (hk : 1 ≤ k) (hN : (s + 1) * k + s - 1 ≤ N) :
    ((s + 1) * k - 1).choose k ≤ starCard N k s := by
  have hclq : ((s + 1) * k - 1).choose k = s * ((s + 1) * k - 1).choose (k - 1) := by
    have hk_pos : 0 < k := by omega
    refine Nat.eq_of_mul_eq_mul_right hk_pos ?_
    have h := Nat.choose_succ_right_eq ((s + 1) * k - 1) (k - 1)
    rw [show k - 1 + 1 = k by omega] at h
    have hsub : (s + 1) * k - 1 - (k - 1) = s * k := by
      have : k ≤ (s + 1) * k := Nat.le_mul_of_pos_left k (by omega)
      have : (s + 1) * k = s * k + k := by ring
      omega
    rw [h, hsub]
    ring
  rw [hclq]
  have hsN : s ≤ N := by
    have : k ≤ (s + 1) * k := Nat.le_mul_of_pos_left k (by omega)
    omega
  have hmono : ((s + 1) * k - 1).choose (k - 1) ≤ (N - s).choose (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  exact (Nat.mul_le_mul_left s hmono).trans (mul_choose_le_starCard s hk hsN)

/- ### Auxiliary Algebra for the Inductive Shadow Ratio -/

private lemma ratio_step_algebra {a0 b0 A B x y : ℕ}
    (hxA : x ≤ A) (hxy : x * B ≤ y * A) (hab : a0 * B ≤ b0 * A) :
    (a0 + x) * (b0 + B) ≤ (b0 + y) * (a0 + A) := by
  by_cases hA : A = 0
  · subst hA
    have hx0 : x = 0 := by omega
    subst hx0
    simp only [mul_zero, Nat.le_zero, mul_eq_zero, add_zero] at hab ⊢
    rcases hab with ha0 | hB0
    · subst ha0; simp
    · subst hB0; nlinarith
  · have hApos : 0 < A := by omega
    refine Nat.le_of_mul_le_mul_left ?_ hApos
    have h1 : x * B ≤ y * A := hxy
    have h2 : a0 * B ≤ b0 * A := hab
    have hdiff : (A - x) * (b0 * A - a0 * B) + (a0 + A) * (y * A - x * B) ≥ 0 := Nat.zero_le _
    zify [hxA, h1, h2] at h1 h2 ⊢
    nlinarith

private lemma ratio_small_algebra {a0 b0 A B x y : ℕ}
    (ha0 : 0 < a0) (hxy : x * b0 ≤ y * a0) (hab : a0 * B ≤ b0 * A) :
    x * (b0 + B) ≤ y * (a0 + A) := by
  refine Nat.le_of_mul_le_mul_left ?_ ha0
  nlinarith

/- ### Existence of a Colex Initial Segment of Given Cardinality -/

lemma exists_isInitSeg_card {N r m : ℕ} (hm : m ≤ N.choose r) :
    ∃ 𝒞 : Finset (Finset (Fin N)), Colex.IsInitSeg 𝒞 r ∧ #𝒞 = m := by
  induction m with
  | zero => exact ⟨∅, Colex.isInitSeg_empty, rfl⟩
  | succ m ih =>
    obtain ⟨𝒞, h𝒞, h𝒞c⟩ := ih (by omega)
    set U : Finset (Finset (Fin N)) := (univ : Finset (Fin N)).powersetCard r
    have h𝒞U : 𝒞 ⊆ U := fun s hs => mem_powersetCard.mpr ⟨subset_univ _, h𝒞.1 hs⟩
    have hUc : #U = N.choose r := by simp [U]
    have hne : (U \ 𝒞).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      have hsub : U ⊆ 𝒞 := sdiff_eq_empty_iff_subset.mp hemp
      have := card_le_card hsub
      omega
    obtain ⟨x, hx, hxmin⟩ := exists_min_image (U \ 𝒞) toColex hne
    have hxU : x ∈ U := (mem_sdiff.mp hx).1
    have hxC : x ∉ 𝒞 := (mem_sdiff.mp hx).2
    have hxr : #x = r := (mem_powersetCard.mp hxU).2
    refine ⟨insert x 𝒞, ⟨?_, ?_⟩, by rw [card_insert_of_notMem hxC, h𝒞c]⟩
    · intro s hs
      rcases mem_insert.mp hs with rfl | hsC
      · exact hxr
      · exact h𝒞.1 hsC
    · intro s t hs ⟨hts, htr⟩
      rcases mem_insert.mp hs with rfl | hsC
      · by_cases htC : t ∈ 𝒞
        · exact mem_insert_of_mem htC
        · exfalso
          have htU : t ∈ U \ 𝒞 := mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, htr⟩, htC⟩
          exact not_le_of_gt hts (hxmin t htU)
      · exact mem_insert_of_mem (h𝒞.2 hsC ⟨hts, htr⟩)

/- ### Embedding `Fin (N - 1) ↪ Fin N` and Shadow / Colex Preservation -/

private def castPredEmb (N : ℕ) : Fin (N - 1) ↪ Fin N :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma castPredEmb_strictMono (N : ℕ) : StrictMono (castPredEmb N) := by
  intro a b hab
  exact hab

private lemma castPredEmb_lt_last {N : ℕ} (hN : 1 ≤ N) (i : Fin (N - 1)) :
    castPredEmb N i < ⟨N - 1, by omega⟩ := by
  show i.val < N - 1
  exact i.isLt

private lemma last_notMem_map_castPredEmb {N : ℕ} (hN : 1 ≤ N) (A : Finset (Fin (N - 1))) :
    (⟨N - 1, by omega⟩ : Fin N) ∉ A.map (castPredEmb N) := by
  simp only [mem_map, not_exists, not_and]
  intro i _ hi
  have h1 : i.val = N - 1 := congrArg Fin.val hi
  have h2 : i.val < N - 1 := i.isLt
  omega

private lemma isInitSeg_powersetCard_init {N r' : ℕ} (hN : 1 ≤ N) :
    Colex.IsInitSeg
      (((univ : Finset (Fin (N - 1))).map (castPredEmb N)).powersetCard r') r' := by
  set initSet : Finset (Fin N) := (univ : Finset (Fin (N - 1))).map (castPredEmb N)
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  intro s t hs ⟨hts, htr⟩
  rw [mem_powersetCard] at hs ⊢
  refine ⟨?_, htr⟩
  intro a ha
  by_contra ha_not
  have ha_last : a = ⟨N - 1, by omega⟩ := by
    apply Fin.ext
    change a.val = N - 1
    have hlt : a.val < N := a.isLt
    by_contra hne
    apply ha_not
    rw [mem_map]
    exact ⟨⟨a.val, by omega⟩, mem_univ _, Fin.ext rfl⟩
  subst ha_last
  have hnot_s : (⟨N - 1, by omega⟩ : Fin N) ∉ s := fun hmem =>
    last_notMem_map_castPredEmb hN univ (hs.1 hmem)
  obtain ⟨b, hbs, _, hle⟩ := (Colex.toColex_le_toColex.mp hts.le) ha hnot_s
  have hb_lt : b < ⟨N - 1, by omega⟩ := by
    have hbm := hs.1 hbs
    rw [mem_map] at hbm
    obtain ⟨i, _, rfl⟩ := hbm
    exact castPredEmb_lt_last hN i
  exact not_lt_of_ge hle hb_lt

/- ### Shadow Ratio for Colex Initial Segments (by Induction on `s`) -/

lemma shadow_initSeg_star_ratio (s : ℕ) :
    ∀ {N k : ℕ}, 1 ≤ k → k < N → s ≤ N →
      ∀ (ℬ : Finset (Finset (Fin N))),
        Colex.IsInitSeg ℬ (N - k) → #ℬ ≤ starCard N k s →
        #ℬ * starCard N (k + 1) s ≤ #(∂ ℬ) * starCard N k s := by
  induction s with
  | zero =>
    intro N k _ _ _ ℬ _ hle
    simp only [starCard_zero, Nat.le_zero] at hle
    simp [hle]
  | succ s ih =>
    intro N k hk hkN hsN ℬ hℬ hℬle
    have hN1 : 1 ≤ N := by omega
    by_cases hNk1 : N = k + 1
    · -- Base rank `r' = N - k = 1`: every nonempty 1-uniform family has shadow `{∅}` of card 1.
      subst hNk1
      by_cases hℬe : ℬ = ∅
      · subst hℬe; simp
      · have hne : ℬ.Nonempty := nonempty_iff_ne_empty.mpr hℬe
        obtain ⟨A, hA⟩ := hne
        have hAc : #A = 1 := by
          have := hℬ.1 hA
          omega
        obtain ⟨a, rfl⟩ := card_eq_one.mp hAc
        have hemp : (∅ : Finset (Fin (k + 1))) ∈ ∂ ℬ := by
          rw [mem_shadow_iff]
          exact ⟨{a}, hA, a, mem_singleton_self a, erase_singleton a⟩
        have hsh_pos : 1 ≤ #(∂ ℬ) := card_pos.mpr ⟨∅, hemp⟩
        have hst1 : starCard (k + 1) (k + 1) (s + 1) = 1 := by
          unfold starCard
          rw [Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]
        rw [hst1, mul_one]
        exact hℬle.trans (Nat.le_mul_of_pos_left _ hsh_pos)
    · -- Main case `k + 1 < N`, so `k < N - 1` and `r' = N - k ≥ 2`.
      have hkN1 : k < N - 1 := by omega
      set last : Fin N := ⟨N - 1, by omega⟩
      set emb := castPredEmb N
      set initSet : Finset (Fin N) := (univ : Finset (Fin (N - 1))).map emb
      set 𝒞0 : Finset (Finset (Fin N)) := initSet.powersetCard (N - k)
      have hinit_card : #initSet = N - 1 := by simp [initSet]
      have h𝒞0_card : #𝒞0 = (N - 1).choose (k - 1) := by
        rw [card_powersetCard, hinit_card]
        have hsub : (N - 1) - (N - k) = k - 1 := by omega
        rw [← Nat.choose_symm (by omega : N - k ≤ N - 1), hsub]
      have h𝒞0_seg : Colex.IsInitSeg 𝒞0 (N - k) := isInitSeg_powersetCard_init hN1
      have hst_k : starCard N k (s + 1) = (N - 1).choose (k - 1) + starCard (N - 1) k s :=
        starCard_succ_s hk hN1
      have hst_k1 : starCard N (k + 1) (s + 1) = (N - 1).choose k + starCard (N - 1) (k + 1) s := by
        simpa using starCard_succ_s (N := N) (k := k + 1) (s := s) (by omega) hN1
      have hab : (N - 1).choose (k - 1) * starCard (N - 1) (k + 1) s ≤
          (N - 1).choose k * starCard (N - 1) k s :=
        choose_mul_starCard_le s hk le_rfl
      by_cases hsmall : #ℬ ≤ (N - 1).choose (k - 1)
      · -- Subcase 1: `ℬ ⊆ 𝒞0`, so `ℬ` lives entirely on `Fin (N - 1)`. Apply local LYM!
        have hℬsub : ℬ ⊆ 𝒞0 := by
          rcases hℬ.total h𝒞0_seg with h | h
          · exact h
          · exact (eq_of_subset_of_card_le h (by omega)).symm.subset
        let pre : Finset (Fin N) → Finset (Fin (N - 1)) :=
          fun A => (univ : Finset (Fin (N - 1))).filter (fun i => emb i ∈ A)
        have hmap_pre : ∀ A ∈ ℬ, (pre A).map emb = A := by
          intro A hA
          have hAsub : A ⊆ initSet := (mem_powersetCard.mp (hℬsub hA)).1
          ext x
          simp only [mem_map, pre, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx
            have hxI := hAsub hx
            rw [mem_map] at hxI
            obtain ⟨i, _, rfl⟩ := hxI
            exact ⟨i, hx, rfl⟩
        set ℬ' : Finset (Finset (Fin (N - 1))) := ℬ.image pre
        have hℬ'_card : #ℬ' = #ℬ := by
          refine card_image_of_injOn ?_
          intro A hA B hB hAB
          rw [← hmap_pre A hA, ← hmap_pre B hB, hAB]
        have hℬ'_sized : (ℬ' : Set (Finset (Fin (N - 1)))).Sized (N - k) := by
          intro S hS
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
          have h1 := hℬ.1 hA
          rw [← hmap_pre A hA, card_map] at h1
          exact h1
        have hlym := local_lubell_yamamoto_meshalkin_inequality_mul hℬ'_sized
        rw [Fintype.card_fin] at hlym
        -- Map `∂ ℬ'` injectively into `∂ ℬ` via `Finset.map emb`.
        have hsh_sub : (∂ ℬ').image (Finset.map emb) ⊆ ∂ ℬ := by
          intro T hT
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          rw [mem_shadow_iff] at hS ⊢
          obtain ⟨A', hA', a, ha, rfl⟩ := hS
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
          refine ⟨A, hA, emb a, ?_, ?_⟩
          · rw [← hmap_pre A hA]; exact mem_map_of_mem emb ha
          · rw [map_erase, hmap_pre A hA]
        have hsh_le : #(∂ ℬ') ≤ #(∂ ℬ) := by
          calc
            #(∂ ℬ') = #((∂ ℬ').image (Finset.map emb)) :=
              (Finset.card_image_of_injective _ (Finset.map_injective emb)).symm
            _ ≤ #(∂ ℬ) := card_le_card hsh_sub
        -- Convert local LYM into `#ℬ * C(N - 1, k) ≤ #(∂ ℬ) * C(N - 1, k - 1)`.
        have hxy : #ℬ * (N - 1).choose k ≤ #(∂ ℬ) * (N - 1).choose (k - 1) := by
          have hk_pos : 0 < k := by omega
          have hbin : (N - 1).choose k * k = (N - 1).choose (k - 1) * (N - k) := by
            have h := Nat.choose_succ_right_eq (N - 1) (k - 1)
            rw [show k - 1 + 1 = k by omega, show N - 1 - (k - 1) = N - k by omega] at h
            exact h
          have hsub_lym : N - 1 - (N - k) + 1 = k := by omega
          rw [hsub_lym, hℬ'_card] at hlym
          have hlym' : #ℬ * (N - k) ≤ #(∂ ℬ) * k :=
            hlym.trans (Nat.mul_le_mul_right k hsh_le)
          refine Nat.le_of_mul_le_mul_right ?_ hk_pos
          calc
            #ℬ * (N - 1).choose k * k
              = #ℬ * ((N - 1).choose k * k) := by ring
            _ = #ℬ * ((N - 1).choose (k - 1) * (N - k)) := by rw [hbin]
            _ = (N - 1).choose (k - 1) * (#ℬ * (N - k)) := by ring
            _ ≤ (N - 1).choose (k - 1) * (#(∂ ℬ) * k) := Nat.mul_le_mul_left _ hlym'
            _ = #(∂ ℬ) * (N - 1).choose (k - 1) * k := by ring
        rw [hst_k, hst_k1]
        exact ratio_small_algebra (Nat.choose_pos (by omega)) hxy hab
      · -- Subcase 2: `#ℬ > C(N - 1, k - 1)`, so `𝒞0 ⊆ ℬ`. Split by membership of `last`!
        have h𝒞0sub : 𝒞0 ⊆ ℬ := by
          rcases hℬ.total h𝒞0_seg with h | h
          · exfalso; have := card_le_card h; omega
          · exact h
        set ℬ1 : Finset (Finset (Fin N)) := ℬ.filter (fun A => last ∈ A)
        have hℬ_split : ℬ = 𝒞0 ∪ ℬ1 := by
          ext A
          simp only [mem_union, ℬ1, mem_filter]
          constructor
          · intro hA
            by_cases hlast : last ∈ A
            · exact Or.inr ⟨hA, hlast⟩
            · left
              rw [mem_powersetCard]
              refine ⟨?_, hℬ.1 hA⟩
              intro x hx
              rw [mem_map]
              have hxne : x ≠ last := fun heq => hlast (heq ▸ hx)
              have hxlt : x.val < N - 1 := by
                have := x.isLt
                have : x.val ≠ N - 1 := fun hv => hxne (Fin.ext hv)
                omega
              exact ⟨⟨x.val, hxlt⟩, mem_univ _, Fin.ext rfl⟩
          · rintro (hA | ⟨hA, _⟩)
            · exact h𝒞0sub hA
            · exact hA
        have hdisj : Disjoint 𝒞0 ℬ1 := by
          rw [disjoint_left]
          intro A hA0 hA1
          have hlast : last ∈ A := (mem_filter.mp hA1).2
          have hsub : A ⊆ initSet := (mem_powersetCard.mp hA0).1
          exact last_notMem_map_castPredEmb hN1 univ (hsub hlast)
        have hℬ_card : #ℬ = (N - 1).choose (k - 1) + #ℬ1 := by
          rw [hℬ_split, card_union_of_disjoint hdisj, h𝒞0_card]
        -- Transport `ℬ1` to `ℬ'` on `Fin (N - 1)` by erasing `last`.
        let pre1 : Finset (Fin N) → Finset (Fin (N - 1)) :=
          fun A => (univ : Finset (Fin (N - 1))).filter (fun i => emb i ∈ A)
        have hmap_pre1 : ∀ A ∈ ℬ1, insert last ((pre1 A).map emb) = A := by
          intro A hA
          have hlast : last ∈ A := (mem_filter.mp hA).2
          ext x
          simp only [mem_insert, mem_map, pre1, mem_filter, mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩)
            · exact hlast
            · exact hi
          · intro hx
            by_cases hxl : x = last
            · exact Or.inl hxl
            · right
              have hxlt : x.val < N - 1 := by
                have := x.isLt
                have : x.val ≠ N - 1 := fun hv => hxl (Fin.ext hv)
                omega
              exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
        set ℬ' : Finset (Finset (Fin (N - 1))) := ℬ1.image pre1
        have hℬ'_card : #ℬ' = #ℬ1 := by
          refine card_image_of_injOn ?_
          intro A hA B hB hAB
          rw [← hmap_pre1 A hA, ← hmap_pre1 B hB, hAB]
        have hℬ'_seg : Colex.IsInitSeg ℬ' (N - 1 - k) := by
          constructor
          · intro S hS
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
            have hA_card : #A = N - k := hℬ.1 (mem_filter.mp hA).1
            have hnot : last ∉ (pre1 A).map emb := last_notMem_map_castPredEmb hN1 _
            rw [← hmap_pre1 A hA, card_insert_of_notMem hnot, card_map] at hA_card
            omega
          · intro S T hS ⟨hTS, hTc⟩
            obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
            set B : Finset (Fin N) := insert last (T.map emb)
            have hnotS : last ∉ (pre1 A).map emb := last_notMem_map_castPredEmb hN1 _
            have hnotT : last ∉ T.map emb := last_notMem_map_castPredEmb hN1 _
            have hBc : #B = N - k := by
              rw [card_insert_of_notMem hnotT, card_map, hTc]; omega
            have hBA_lt : toColex B < toColex A := by
              rw [← hmap_pre1 A hA]
              have hlt_map : toColex (T.map emb) < toColex ((pre1 A).map emb) := by
                simpa [Finset.map_eq_image] using
                  (Colex.toColex_image_lt_toColex_image (castPredEmb_strictMono N)).mpr hTS
              have hsubB : ({last} : Finset (Fin N)) ⊆ B :=
                singleton_subset_iff.mpr (mem_insert_self _ _)
              have hsubA : ({last} : Finset (Fin N)) ⊆ insert last ((pre1 A).map emb) :=
                singleton_subset_iff.mpr (mem_insert_self _ _)
              rw [← Colex.toColex_sdiff_lt_toColex_sdiff hsubB hsubA]
              have hsB : B \ {last} = T.map emb := by
                simp [B, sdiff_singleton_eq_erase, erase_insert hnotT]
              have hsA : insert last ((pre1 A).map emb) \ {last} = (pre1 A).map emb := by
                simp [sdiff_singleton_eq_erase, erase_insert hnotS]
              rw [hsB, hsA]
              exact hlt_map
            have hB_mem : B ∈ ℬ := hℬ.2 (mem_filter.mp hA).1 ⟨hBA_lt, hBc⟩
            have hB1 : B ∈ ℬ1 := mem_filter.mpr ⟨hB_mem, mem_insert_self _ _⟩
            have hpreB : pre1 B = T := by
              ext i
              simp only [pre1, B, mem_filter, mem_univ, true_and, mem_insert, mem_map]
              constructor
              · rintro (heq | ⟨j, hj, hji⟩)
                · exfalso
                  have := castPredEmb_lt_last hN1 i
                  rw [heq] at this
                  exact lt_irrefl _ this
                · exact emb.injective hji ▸ hj
              · intro hi
                exact Or.inr ⟨i, hi, rfl⟩
            rw [← hpreB]
            exact mem_image_of_mem pre1 hB1
        have hℬ'_le : #ℬ' ≤ starCard (N - 1) k s := by
          rw [hℬ'_card]; omega
        -- Apply IH to `ℬ'` on `Fin (N - 1)`.
        have hih := ih hk hkN1 (by omega) ℬ' hℬ'_seg hℬ'_le
        -- Lower bound `#(∂ ℬ) ≥ C(N - 1, k) + #(∂ ℬ')` via disjoint parts without / with `last`.
        set Sh0 : Finset (Finset (Fin N)) := initSet.powersetCard (N - k - 1)
        set Sh1 : Finset (Finset (Fin N)) := (∂ ℬ').image (fun S => insert last (S.map emb))
        have hSh0_sub : Sh0 ⊆ ∂ ℬ := by
          intro T hT
          rw [mem_powersetCard] at hT
          have hsub : T ⊆ initSet := hT.1
          have hne : (initSet \ T).Nonempty := by
            have hcard : #(initSet \ T) = #initSet - #T := card_sdiff_of_subset hsub
            rw [hinit_card, hT.2] at hcard
            exact card_pos.mp (by omega)
          obtain ⟨a, ha⟩ := hne
          have haI : a ∈ initSet := (mem_sdiff.mp ha).1
          have haT : a ∉ T := (mem_sdiff.mp ha).2
          rw [mem_shadow_iff]
          refine ⟨insert a T, h𝒞0sub ?_, a, mem_insert_self a T, erase_insert haT⟩
          rw [mem_powersetCard]
          exact ⟨insert_subset haI hsub, by rw [card_insert_of_notMem haT, hT.2]; omega⟩
        have hSh1_sub : Sh1 ⊆ ∂ ℬ := by
          intro T hT
          obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
          rw [mem_shadow_iff] at hS ⊢
          obtain ⟨A', hA', a, ha, rfl⟩ := hS
          obtain ⟨A, hA1, rfl⟩ := mem_image.mp hA'
          have hne : emb a ≠ last := (castPredEmb_lt_last hN1 a).ne
          refine ⟨A, (mem_filter.mp hA1).1, emb a, ?_, ?_⟩
          · rw [← hmap_pre1 A hA1]; exact mem_insert_of_mem (mem_map_of_mem emb ha)
          · rw [map_erase, ← erase_insert_of_ne hne.symm, hmap_pre1 A hA1]
        have hSh_disj : Disjoint Sh0 Sh1 := by
          rw [disjoint_left]
          intro T hT0 hT1
          obtain ⟨S, _, rfl⟩ := mem_image.mp hT1
          have hsub : insert last (S.map emb) ⊆ initSet := (mem_powersetCard.mp hT0).1
          exact last_notMem_map_castPredEmb hN1 univ (hsub (mem_insert_self _ _))
        have hSh0_card : #Sh0 = (N - 1).choose k := by
          rw [card_powersetCard, hinit_card]
          have hsub : (N - 1) - (N - k - 1) = k := by omega
          rw [← Nat.choose_symm (by omega : N - k - 1 ≤ N - 1), hsub]
        have hSh1_card : #Sh1 = #(∂ ℬ') := by
          refine Finset.card_image_of_injective _ ?_
          intro S T hST
          have hnotS : last ∉ S.map emb := last_notMem_map_castPredEmb hN1 _
          have hnotT : last ∉ T.map emb := last_notMem_map_castPredEmb hN1 _
          have h1 : (insert last (S.map emb)).erase last = (insert last (T.map emb)).erase last :=
            congrArg (fun X => X.erase last) hST
          rw [erase_insert hnotS, erase_insert hnotT] at h1
          exact Finset.map_injective emb h1
        have hsh_ge : (N - 1).choose k + #(∂ ℬ') ≤ #(∂ ℬ) := by
          rw [← hSh0_card, ← hSh1_card, ← card_union_of_disjoint hSh_disj]
          exact card_le_card (union_subset hSh0_sub hSh1_sub)
        rw [hℬ_card, ← hℬ'_card, hst_k, hst_k1]
        have hstep := ratio_step_algebra hℬ'_le hih hab
        exact hstep.trans (Nat.mul_le_mul_right _ hsh_ge)

/- ### Main Theorem: Kruskal–Katona Upper-Shadow Star Ratio (`upper_shadow_star_ratio`) -/

/-- **Kruskal–Katona Upper-Shadow Star Ratio:**
For any `k`-uniform family `G` on `Fin N` (`1 ≤ k < N`, `s ≤ N`) with `#G ≤ Star_k(N, s)`:

    `#(∂⁺ G) * Star_k(N, s) ≥ #G * Star_{k+1}(N, s)`.
-/
theorem upper_shadow_star_ratio {N k s : ℕ}
    (hk : 1 ≤ k) (hkN : k < N) (hsN : s ≤ N)
    (G : Finset (Finset (Fin N))) (hG : (G : Set (Finset (Fin N))).Sized k)
    (hG_le : #G ≤ starCard N k s) :
    #G * starCard N (k + 1) s ≤ #(∂⁺ G) * starCard N k s := by
  -- Complement family `𝒜 = {Aᶜ : A ∈ G}` is `(N - k)`-uniform with `#𝒜 = #G` and `#(∂ 𝒜) = #(∂⁺ G)`.
  set 𝒜 : Finset (Finset (Fin N)) := G.image compl
  have h𝒜_card : #𝒜 = #G := Finset.card_image_of_injective G compl_injective
  have h𝒜_sized : (𝒜 : Set (Finset (Fin N))).Sized (N - k) := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    rw [card_compl, Fintype.card_fin, hG hA]
  have hsh_eq : #(∂ 𝒜) = #(∂⁺ G) := by
    have heq : (∂ 𝒜).image compl = ∂⁺ G := by
      ext B
      simp only [mem_image, mem_shadow_iff, mem_upShadow_iff]
      constructor
      · rintro ⟨C, ⟨A', hA', a, ha, rfl⟩, rfl⟩
        obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
        refine ⟨A, hA, a, ?_, ?_⟩
        · exact mem_compl.mp ha
        · ext x; simp
      · rintro ⟨A, hA, a, ha, rfl⟩
        refine ⟨Aᶜ.erase a, ⟨Aᶜ, mem_image_of_mem compl hA, a, mem_compl.mpr ha, rfl⟩, ?_⟩
        ext x; simp
    rw [← heq, Finset.card_image_of_injective _ compl_injective]
  have h𝒜_le_choose : #𝒜 ≤ N.choose (N - k) := by
    have h1 : #𝒜 ≤ starCard N k s := h𝒜_card.le.trans hG_le
    have h2 : starCard N k s ≤ N.choose k := Nat.sub_le _ _
    rw [Nat.choose_symm (by omega : k ≤ N)]
    exact h1.trans h2
  obtain ⟨𝒞, h𝒞_seg, h𝒞_card⟩ := exists_isInitSeg_card h𝒜_le_choose
  have hkk : #(∂ 𝒞) ≤ #(∂ 𝒜) := kruskal_katona h𝒜_sized h𝒞_card.le h𝒞_seg
  have h𝒞_le : #𝒞 ≤ starCard N k s := by rw [h𝒞_card, h𝒜_card]; exact hG_le
  have hratio := shadow_initSeg_star_ratio s hk hkN hsN 𝒞 h𝒞_seg h𝒞_le
  rw [h𝒞_card, h𝒜_card] at hratio
  rw [← hsh_eq]
  exact hratio.trans (Nat.mul_le_mul_right _ hkk)

end R4K5LadderR1


/-
# The Ladder Theorem (`Theorem L`), `Lemma TopRatio`, and Rank-2 Sanity Check (`ks_rank2_all_s`)

Pure-kernel Lean 4 formalization of F13's Ladder Theorem over the canonical
`FormalConjectures.ErdosProblems.«1020»` (`Erdos1020.f`):

1. **`lemma_top_ratio` (`Lemma TopRatio`):** For every `r ≥ 3`, `s ≥ 1`, `j ≥ 1`, and every
   shifted `r`-uniform family `F` on `Fin (m + j + 1)` (`m = (s + 1) * r - 1`) with no
   `(s + 1)`-matching, assuming the rank `r - 2` star bound on `m + j - 1` vertices:
       `a_{j+1} * Star_{r-1}(m + j - 1, s) ≤ a_j * Star_{r-1}(m + j, s)`.
2. **`ladder_chord_regime` & `ladder_theorem_all_n` (`Theorem L`):** For ALL `r ≥ 3, s ≥ 1`,
   assuming EMC holds for ranks `r - 1` and `r - 2` at matching number `s`, the single
   Kleitman-point inequality `(KS_{r,s})` implies:
   - `Chord(m + j)` for every `j ≥ 1` with `Star_r(m + j - 1, s) ≤ C(m, r)`, AND
   - `Erdos1020.f n r (s + 1) = max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r)`
     for EVERY `n ≥ (s + 1) * r - 1`!
3. **`ks_rank2_all_s`:** Unconditional proof of `(KS_{2, s})` for every `s ≥ 1`.
-/

namespace R4K5LadderR1

open Finset Nat
open scoped FinsetFamily

/- ### Core Definitions -/

/-- Left-shifted (compressed) family on `Fin n`: replacing a larger vertex `j ∈ E` by a smaller
vertex `i ∉ E` stays in `F`. -/
private def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F

/-- Erdős Matching Conjecture at fixed rank `r` and matching number `s` (forbidding `(s + 1)`-matchings)
for all `n ≥ (s + 1) * r - 1`. -/
private def EMCRank (r s : ℕ) : Prop :=
  ∀ n : ℕ, (s + 1) * r - 1 ≤ n →
    Erdos1020.f n r (s + 1) = max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r)

/-- Exact star deficit `D*_j = C(m, r) - Star_r(m + j - 1, s)` in `ℤ`, where `m = (s + 1) * r - 1`. -/
private def starDeficit (r s j : ℕ) : ℤ :=
  (((s + 1) * r - 1).choose r : ℤ) - (starCard ((s + 1) * r - 1 + j - 1) r s : ℤ)

/-- Exact integer arithmetic step `D*_{j+1} = D*_j - a*_j` for `j ≥ 1`. -/
lemma starDeficit_succ {r s j : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hj : 1 ≤ j) :
    starDeficit r s (j + 1) =
      starDeficit r s j - (starCard ((s + 1) * r - 1 + j - 1) (r - 1) s : ℤ) := by
  unfold starDeficit
  have hN : (s + 1) * r - 1 + (j + 1) - 1 = ((s + 1) * r - 1 + j - 1) + 1 := by omega
  have hsN : s ≤ (s + 1) * r - 1 + j - 1 := by
    have : (s + 1) * 1 ≤ (s + 1) * r := Nat.mul_le_mul_left (s + 1) hr
    omega
  rw [hN, starCard_succ_N hr hsN]
  push_cast
  ring

/-- `D*_1 = C((s + 1) * (r - 1), r)`. -/
lemma starDeficit_one {r s : ℕ} (hr : 1 ≤ r) :
    starDeficit r s 1 = (((s + 1) * (r - 1)).choose r : ℤ) := by
  unfold starDeficit starCard
  have h1 : (s + 1) * r - 1 + 1 - 1 = (s + 1) * r - 1 := by omega
  have h2 : (s + 1) * r - 1 - s = (s + 1) * (r - 1) := by
    have : (s + 1) * r = (s + 1) * (r - 1) + (s + 1) := by
      rw [← mul_add_one, show r - 1 + 1 = r by omega]
    omega
  have hle : ((s + 1) * (r - 1)).choose r ≤ ((s + 1) * r - 1).choose r :=
    Nat.choose_le_choose r (by omega)
  rw [h1, h2]
  omega

/-- The single Kleitman-point inequality `(KS_{r,s})` at `n = (s + 1) * r`:
`M * Star_{r-1}((s+1)r - 1, s) ≥ C((s+1)(r-1), r) * a_1` for every shifted `r`-uniform family `F`
on `Fin ((s + 1) * r)` with no `(s + 1)`-matching. -/
private def KSHyp (r s : ℕ) : Prop :=
  ∀ (hr : 1 ≤ r) (F : Finset (Finset (Fin ((s + 1) * r)))),
    (F : Set (Finset (Fin ((s + 1) * r)))).Sized r →
    IsShifted F →
    ¬ F.HasHypergraphMatching (s + 1) →
    let last : Fin ((s + 1) * r) := ⟨(s + 1) * r - 1, by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) hr
      omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := ((s + 1) * r - 1).choose r - #F0
    ((s + 1) * (r - 1)).choose r * #F1 ≤ M * starCard ((s + 1) * r - 1) (r - 1) s

/-- The `j`-th chord inequality `Chord(m + j)` (`j ≥ 1`, `m = (s + 1) * r - 1`) on `Fin (m + j)`:
`D*_j * a_j ≤ D_j * a*_j` in `ℤ`, where `D_j = K - |F_0|` and `a_j = |F_1|`. -/
private def ChordHyp (r s j : ℕ) : Prop :=
  ∀ (hr : 1 ≤ r) (hj : 1 ≤ j) (F : Finset (Finset (Fin ((s + 1) * r - 1 + j)))),
    (F : Set (Finset (Fin ((s + 1) * r - 1 + j)))).Sized r →
    IsShifted F →
    ¬ F.HasHypergraphMatching (s + 1) →
    let last : Fin ((s + 1) * r - 1 + j) := ⟨(s + 1) * r - 1 + j - 1, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let K : ℤ := (((s + 1) * r - 1).choose r : ℤ)
    starDeficit r s j * (#F1 : ℤ) ≤
      (K - (#F0 : ℤ)) * (starCard ((s + 1) * r - 1 + j - 1) (r - 1) s : ℤ)

/- ### Embedding Helpers (`Fin N ↪ Fin (N + 1)` and `Fin N ↪ Fin (N + 2)`) -/

private def embSucc (N : ℕ) : Fin N ↪ Fin (N + 1) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private def embSucc2 (N : ℕ) : Fin N ↪ Fin (N + 2) :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

private lemma embSucc_lt_last {N : ℕ} (i : Fin N) :
    embSucc N i < (⟨N, by omega⟩ : Fin (N + 1)) := by
  exact i.isLt

private lemma last_notMem_map_embSucc {N : ℕ} (A : Finset (Fin N)) :
    (⟨N, by omega⟩ : Fin (N + 1)) ∉ A.map (embSucc N) := by
  simp only [mem_map, not_exists, not_and]
  intro i _ hi
  have h1 : i.val = N := congrArg Fin.val hi
  have h2 : i.val < N := i.isLt
  omega

private lemma u_notMem_map_embSucc2 {N : ℕ} (A : Finset (Fin N)) :
    (⟨N, by omega⟩ : Fin (N + 2)) ∉ A.map (embSucc2 N) := by
  simp only [mem_map, not_exists, not_and]
  intro i _ hi
  have h1 : i.val = N := congrArg Fin.val hi
  have h2 : i.val < N := i.isLt
  omega

private lemma v_notMem_map_embSucc2 {N : ℕ} (A : Finset (Fin N)) :
    (⟨N + 1, by omega⟩ : Fin (N + 2)) ∉ A.map (embSucc2 N) := by
  simp only [mem_map, not_exists, not_and]
  intro i _ hi
  have h1 : i.val = N + 1 := congrArg Fin.val hi
  have h2 : i.val < N := i.isLt
  omega

private lemma shift_replace {n : ℕ} {F : Finset (Finset (Fin n))} (hsh : IsShifted F)
    {E : Finset (Fin n)} (hE : E ∈ F) {x y : Fin n} (hxy : x < y) (hx : x ∉ E) (hy : y ∈ E) :
    insert x (E.erase y) ∈ F := by
  have hmem := hsh E hE x y hxy hx hy
  convert hmem using 1
  ext z
  simp only [mem_insert, mem_erase, mem_sdiff, mem_union, mem_singleton]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro (rfl | ⟨hzy, hzE⟩)
    · exact ⟨Or.inr rfl, hne⟩
    · exact ⟨Or.inl hzE, hzy⟩
  · rintro ⟨hzE | rfl, hzy⟩
    · exact Or.inr ⟨hzy, hzE⟩
    · exact Or.inl rfl

/- ### Restriction, Single Link, and Double Link Matching-Number Transfer -/

private def preSucc (N : ℕ) (E : Finset (Fin (N + 1))) : Finset (Fin N) :=
  (univ : Finset (Fin N)).filter (fun i => embSucc N i ∈ E)

private def preSucc2 (N : ℕ) (E : Finset (Fin (N + 2))) : Finset (Fin N) :=
  (univ : Finset (Fin N)).filter (fun i => embSucc2 N i ∈ E)

/-- Restriction `F_0` of a shifted `r`-uniform family `F` on `Fin (N + 1)` to `Fin N` (edges not
containing `last = N`) preserves uniformity, shiftedness, and `¬ HasHypergraphMatching (s + 1)`. -/
private lemma restrict_props {N r s : ℕ} (F : Finset (Finset (Fin (N + 1))))
    (hFr : (F : Set (Finset (Fin (N + 1)))).Sized r) (hFsh : IsShifted F)
    (hFM : ¬ F.HasHypergraphMatching (s + 1)) :
    #((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∉ E)).image (preSucc N)) =
      #(F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∉ E)) ∧
    (((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∉ E)).image (preSucc N) :
      Finset (Finset (Fin N))) : Set (Finset (Fin N))).Sized r ∧
    IsShifted ((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∉ E)).image (preSucc N)) ∧
    ¬ ((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∉ E)).image (preSucc N)).HasHypergraphMatching (s + 1) := by
  set last : Fin (N + 1) := ⟨N, by omega⟩
  set pre := preSucc N
  set F0_raw := F.filter (fun E => last ∉ E)
  set F0 := F0_raw.image pre
  have hmap_pre : ∀ E ∈ F0_raw, (pre E).map (embSucc N) = E := by
    intro E hE
    have hnot : last ∉ E := (mem_filter.mp hE).2
    ext x
    simp only [mem_map, pre, preSucc, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      have hne : x ≠ last := fun heq => hnot (heq ▸ hx)
      have hxlt : x.val < N := by
        have := x.isLt
        have : x.val ≠ N := fun hv => hne (Fin.ext hv)
        omega
      exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
  have hcard : #F0 = #F0_raw := by
    refine card_image_of_injOn ?_
    intro A hA B hB hAB
    rw [← hmap_pre A hA, ← hmap_pre B hB, hAB]
  have hsized : (F0 : Set (Finset (Fin N))).Sized r := by
    intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
    have h1 := hFr (mem_filter.mp hE).1
    rw [← hmap_pre E hE, card_map] at h1
    exact h1
  have hmem_iff : ∀ A : Finset (Fin N), A ∈ F0 ↔ A.map (embSucc N) ∈ F := by
    intro A
    constructor
    · intro hA
      obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
      rw [hmap_pre E hE]
      exact (mem_filter.mp hE).1
    · intro hA
      have hAraw : A.map (embSucc N) ∈ F0_raw :=
        mem_filter.mpr ⟨hA, last_notMem_map_embSucc A⟩
      have hpre : pre (A.map (embSucc N)) = A := by
        ext i; simp [pre, preSucc]
      rw [← hpre]
      exact mem_image_of_mem pre hAraw
  have hsh : IsShifted F0 := by
    intro A hA i j hij hi hj
    rw [hmem_iff] at hA ⊢
    have h1 := hFsh (A.map (embSucc N)) hA (embSucc N i) (embSucc N j) hij
      (by simpa using hi) (by simpa using hj)
    convert h1 using 1
    ext x
    simp only [mem_map, mem_sdiff, mem_union, mem_singleton]
    constructor
    · rintro ⟨k, ⟨hkA | rfl, hkj⟩, rfl⟩
      · exact ⟨Or.inl ⟨k, hkA, rfl⟩, fun h => hkj ((embSucc N).injective h)⟩
      · exact ⟨Or.inr rfl, fun h => hkj ((embSucc N).injective h)⟩
    · rintro ⟨⟨k, hkA, rfl⟩ | rfl, hxj⟩
      · exact ⟨k, ⟨Or.inl hkA, fun h => hxj (congrArg (embSucc N) h)⟩, rfl⟩
      · exact ⟨i, ⟨Or.inr rfl, fun h => hxj (congrArg (embSucc N) h)⟩, rfl⟩
  have hnomatch : ¬ F0.HasHypergraphMatching (s + 1) := by
    rintro ⟨M, hMF0, hMc, hMdisj⟩
    apply hFM
    refine ⟨M.image (Finset.map (embSucc N)), ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hE
      exact (hmem_iff A).mp (hMF0 hA)
    · rw [Finset.card_image_of_injective _ (Finset.map_injective _), hMc]
    · intro X hX Y hY hXY
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
      have hAB : A ≠ B := fun h => hXY (by rw [h])
      have hd : Disjoint A B := hMdisj hA hB hAB
      rw [disjoint_left] at hd ⊢
      intro x hx hy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, hji⟩ := mem_map.mp hy
      have : j = i := (embSucc N).injective hji
      subst this
      exact hd hi hj
  exact ⟨hcard, hsized, hsh, hnomatch⟩

/-- Single link `L` of `last = N` in a shifted `r`-uniform `nu ≤ s` family `F` on `Fin (N + 1)`
with `(s + 1) * r - 1 ≤ N` is `(r - 1)`-uniform, has `#L = #(F.filter (last ∈ ·))`, and has no
`(s + 1)`-matching! -/
private lemma link_nomatch_shifted {N r s : ℕ} (hr : 1 ≤ r)
    (hN : (s + 1) * r - 1 ≤ N)
    (F : Finset (Finset (Fin (N + 1))))
    (hFr : (F : Set (Finset (Fin (N + 1)))).Sized r) (hFsh : IsShifted F)
    (hFM : ¬ F.HasHypergraphMatching (s + 1)) :
    #((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∈ E)).image (preSucc N)) =
      #(F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∈ E)) ∧
    (((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∈ E)).image (preSucc N) :
      Finset (Finset (Fin N))) : Set (Finset (Fin N))).Sized (r - 1) ∧
    ¬ ((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∈ E)).image (preSucc N)).HasHypergraphMatching (s + 1) := by
  set last : Fin (N + 1) := ⟨N, by omega⟩
  set pre := preSucc N
  set F1 := F.filter (fun E => last ∈ E)
  set L := F1.image pre
  have hmap_pre : ∀ E ∈ F1, insert last ((pre E).map (embSucc N)) = E := by
    intro E hE
    have hlast : last ∈ E := (mem_filter.mp hE).2
    ext x
    simp only [mem_insert, mem_map, pre, preSucc, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact hlast
      · exact hi
    · intro hx
      by_cases hxl : x = last
      · exact Or.inl hxl
      · right
        have hxlt : x.val < N := by
          have := x.isLt
          have : x.val ≠ N := fun hv => hxl (Fin.ext hv)
          omega
        exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
  have hcard : #L = #F1 := by
    refine card_image_of_injOn ?_
    intro A hA B hB hAB
    rw [← hmap_pre A hA, ← hmap_pre B hB, hAB]
  have hsized : (L : Set (Finset (Fin N))).Sized (r - 1) := by
    intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
    have h1 : #E = r := hFr (mem_filter.mp hE).1
    have hnot : last ∉ (pre E).map (embSucc N) := last_notMem_map_embSucc _
    rw [← hmap_pre E hE, card_insert_of_notMem hnot, card_map] at h1
    omega
  have hmem_map : ∀ A ∈ L, insert last (A.map (embSucc N)) ∈ F := by
    intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
    rw [hmap_pre E hE]
    exact (mem_filter.mp hE).1
  have hnomatch : ¬ L.HasHypergraphMatching (s + 1) := by
    rintro ⟨M, hML, hMc, hMdisj⟩
    have hMne : M.Nonempty := card_pos.mp (by omega)
    obtain ⟨B0, hB0⟩ := hMne
    set M' := M.erase B0
    have hM'c : #M' = s := by rw [card_erase_of_mem hB0, hMc]; omega
    set used : Finset (Fin N) := M.biUnion (fun B => B)
    have hused_card : #used = (s + 1) * (r - 1) := by
      dsimp only [used]
      rw [card_biUnion (fun a ha b hb hab => hMdisj ha hb hab)]
      have hconst : ∀ B ∈ M, #B = r - 1 := fun B hB => hsized (hML hB)
      rw [sum_const_nat hconst, hMc]
    set R : Finset (Fin N) := univ \ used
    have hRcard : s ≤ #R := by
      have h1 : #R = N - #used := by
        rw [card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
      have h2 : (s + 1) * r = (s + 1) * (r - 1) + (s + 1) := by
        rw [← Nat.mul_add_one, show r - 1 + 1 = r by omega]
      omega
    obtain ⟨R', hR'R, hR'c⟩ := exists_subset_card_eq hRcard
    have heq_card : Fintype.card {B // B ∈ M'} = Fintype.card {x // x ∈ R'} := by
      simp [hM'c, hR'c]
    let e : {B // B ∈ M'} ≃ {x // x ∈ R'} := Fintype.equivOfCardEq heq_card
    classical
    let g : Finset (Fin N) → Finset (Fin (N + 1)) := fun B =>
      if hB : B ∈ M' then insert (embSucc N (e ⟨B, hB⟩).val) (B.map (embSucc N))
      else insert last (B.map (embSucc N))
    have hg_mem : ∀ B ∈ M, g B ∈ F := by
      intro B hB
      by_cases hB' : B ∈ M'
      · simp only [g, dif_pos hB']
        set x : Fin N := (e ⟨B, hB'⟩).val
        have hxR : x ∈ R := hR'R (e ⟨B, hB'⟩).property
        have hxnotU : x ∉ used := (mem_sdiff.mp hxR).2
        have hxnotB : x ∉ B := fun hxB => hxnotU (mem_biUnion.mpr ⟨B, hB, hxB⟩)
        have hFmem := hmem_map B (hML hB)
        have hnot1 : embSucc N x ∉ insert last (B.map (embSucc N)) := by
          simp only [mem_insert, mem_map, not_or, not_exists, not_and]
          exact ⟨(embSucc_lt_last x).ne, fun i hi hix => hxnotB ((embSucc N).injective hix ▸ hi)⟩
        have hsh_mem := shift_replace hFsh hFmem (embSucc_lt_last x) hnot1 (mem_insert_self _ _)
        rwa [erase_insert (last_notMem_map_embSucc B)] at hsh_mem
      · simp only [g, dif_neg hB']
        exact hmem_map B (hML hB)
    have hg_disj : ∀ B1 ∈ M, ∀ B2 ∈ M, B1 ≠ B2 → Disjoint (g B1) (g B2) := by
      intro B1 hB1 B2 hB2 hne
      have hd12 : Disjoint B1 B2 := hMdisj hB1 hB2 hne
      have hd_map : Disjoint (B1.map (embSucc N)) (B2.map (embSucc N)) := by
        rw [disjoint_left] at hd12 ⊢
        intro z hz1 hz2
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hz1
        obtain ⟨j, hj, hji⟩ := mem_map.mp hz2
        have : j = i := (embSucc N).injective hji
        subst this; exact hd12 hi hj
      by_cases h1 : B1 ∈ M' <;> by_cases h2 : B2 ∈ M'
      · simp only [g, dif_pos h1, dif_pos h2]
        set x1 : Fin N := (e ⟨B1, h1⟩).val
        set x2 : Fin N := (e ⟨B2, h2⟩).val
        have hx12 : x1 ≠ x2 := fun heq => hne (by
          have : (⟨B1, h1⟩ : {B // B ∈ M'}) = ⟨B2, h2⟩ := e.injective (Subtype.ext heq)
          exact congrArg Subtype.val this)
        have hx1U : x1 ∉ used := (mem_sdiff.mp (hR'R (e ⟨B1, h1⟩).property)).2
        have hx2U : x2 ∉ used := (mem_sdiff.mp (hR'R (e ⟨B2, h2⟩).property)).2
        rw [disjoint_left]
        intro z hz1 hz2
        simp only [mem_insert, mem_map] at hz1 hz2
        rcases hz1 with rfl | ⟨i, hi, rfl⟩
        · rcases hz2 with h | ⟨j, hj, hji⟩
          · exact hx12 ((embSucc N).injective h)
          · exact hx1U (mem_biUnion.mpr ⟨B2, hB2, (embSucc N).injective hji ▸ hj⟩)
        · rcases hz2 with h | ⟨j, hj, hji⟩
          · exact hx2U (mem_biUnion.mpr ⟨B1, hB1, (embSucc N).injective h.symm ▸ hi⟩)
          · exact (disjoint_left.mp hd_map) (mem_map_of_mem _ hi) (hji ▸ mem_map_of_mem _ hj)
      · simp only [g, dif_pos h1, dif_neg h2]
        set x1 : Fin N := (e ⟨B1, h1⟩).val
        have hx1U : x1 ∉ used := (mem_sdiff.mp (hR'R (e ⟨B1, h1⟩).property)).2
        rw [disjoint_left]
        intro z hz1 hz2
        simp only [mem_insert, mem_map] at hz1 hz2
        rcases hz1 with rfl | ⟨i, hi, rfl⟩
        · rcases hz2 with h | ⟨j, hj, hji⟩
          · exact (embSucc_lt_last x1).ne h
          · exact hx1U (mem_biUnion.mpr ⟨B2, hB2, (embSucc N).injective hji ▸ hj⟩)
        · rcases hz2 with h | ⟨j, hj, hji⟩
          · exact (embSucc_lt_last i).ne h
          · exact (disjoint_left.mp hd_map) (mem_map_of_mem _ hi) (hji ▸ mem_map_of_mem _ hj)
      · simp only [g, dif_neg h1, dif_pos h2]
        set x2 : Fin N := (e ⟨B2, h2⟩).val
        have hx2U : x2 ∉ used := (mem_sdiff.mp (hR'R (e ⟨B2, h2⟩).property)).2
        rw [disjoint_left]
        intro z hz1 hz2
        simp only [mem_insert, mem_map] at hz1 hz2
        rcases hz1 with rfl | ⟨i, hi, rfl⟩
        · rcases hz2 with h | ⟨j, _, hji⟩
          · exact (embSucc_lt_last x2).ne.symm h
          · exact (embSucc_lt_last j).ne.symm hji.symm
        · rcases hz2 with h | ⟨j, hj, hji⟩
          · exact hx2U (mem_biUnion.mpr ⟨B1, hB1, (embSucc N).injective h.symm ▸ hi⟩)
          · exact (disjoint_left.mp hd_map) (mem_map_of_mem _ hi) (hji ▸ mem_map_of_mem _ hj)
      · exfalso
        have hB10 : B1 = B0 := by
          by_contra h; exact h1 (mem_erase.mpr ⟨h, hB1⟩)
        have hB20 : B2 = B0 := by
          by_contra h; exact h2 (mem_erase.mpr ⟨h, hB2⟩)
        exact hne (hB10.trans hB20.symm)
    have hg_injOn : Set.InjOn g M := by
      intro B1 hB1 B2 hB2 hEq
      by_contra hne
      have hd := hg_disj B1 hB1 B2 hB2 hne
      rw [hEq, disjoint_self_iff_empty] at hd
      have hne_g : (g B2).Nonempty := by
        by_cases h2 : B2 ∈ M'
        · simp only [g, dif_pos h2]; exact insert_nonempty _ _
        · simp only [g, dif_neg h2]; exact insert_nonempty _ _
      exact hne_g.ne_empty hd
    apply hFM
    refine ⟨M.image g, ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hE
      exact hg_mem B hB
    · rw [Finset.card_image_of_injOn hg_injOn, hMc]
    · intro X hX Y hY hXY
      obtain ⟨B1, hB1, rfl⟩ := mem_image.mp hX
      obtain ⟨B2, hB2, rfl⟩ := mem_image.mp hY
      exact hg_disj B1 hB1 B2 hB2 (fun h => hXY (by rw [h]))
  exact ⟨hcard, hsized, hnomatch⟩

/-- Double link `L2` of `u = N, v = N + 1` in a shifted `r`-uniform `nu ≤ s` family `F` on
`Fin (N + 2)` (`r ≥ 3`, `(s + 1) * r - 1 ≤ N`) is `(r - 2)`-uniform, has
`#L2 = #(F.filter (fun E => u ∈ E ∧ v ∈ E))`, and has no `(s + 1)`-matching! -/
private lemma double_link_nomatch_shifted {N r s : ℕ} (hr : 3 ≤ r)
    (hN : (s + 1) * r - 1 ≤ N)
    (F : Finset (Finset (Fin (N + 2))))
    (hFr : (F : Set (Finset (Fin (N + 2)))).Sized r) (hFsh : IsShifted F)
    (hFM : ¬ F.HasHypergraphMatching (s + 1)) :
    #((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 2)) ∈ E ∧ (⟨N + 1, by omega⟩ : Fin (N + 2)) ∈ E)).image (preSucc2 N)) =
      #(F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 2)) ∈ E ∧ (⟨N + 1, by omega⟩ : Fin (N + 2)) ∈ E)) ∧
    (((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 2)) ∈ E ∧ (⟨N + 1, by omega⟩ : Fin (N + 2)) ∈ E)).image (preSucc2 N) :
      Finset (Finset (Fin N))) : Set (Finset (Fin N))).Sized (r - 2) ∧
    ¬ ((F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 2)) ∈ E ∧ (⟨N + 1, by omega⟩ : Fin (N + 2)) ∈ E)).image (preSucc2 N)).HasHypergraphMatching (s + 1) := by
  set u : Fin (N + 2) := ⟨N, by omega⟩
  set v : Fin (N + 2) := ⟨N + 1, by omega⟩
  set pre := preSucc2 N
  set Fuv := F.filter (fun E => u ∈ E ∧ v ∈ E)
  set L2 := Fuv.image pre
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
  have hmap_pre : ∀ E ∈ Fuv, insert u (insert v ((pre E).map (embSucc2 N))) = E := by
    intro E hE
    have hu : u ∈ E := (mem_filter.mp hE).2.1
    have hv : v ∈ E := (mem_filter.mp hE).2.2
    ext x
    simp only [mem_insert, mem_map, pre, preSucc2, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | ⟨i, hi, rfl⟩)
      · exact hu
      · exact hv
      · exact hi
    · intro hx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · right; right
          have hxlt : x.val < N := by
            have := x.isLt
            have h1 : x.val ≠ N := fun h => hxu (Fin.ext h)
            have h2 : x.val ≠ N + 1 := fun h => hxv (Fin.ext h)
            omega
          exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
  have hcard : #L2 = #Fuv := by
    refine card_image_of_injOn ?_
    intro A hA B hB hAB
    rw [← hmap_pre A hA, ← hmap_pre B hB, hAB]
  have hsized : (L2 : Set (Finset (Fin N))).Sized (r - 2) := by
    intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
    have h1 : #E = r := hFr (mem_filter.mp hE).1
    have hnotv : v ∉ (pre E).map (embSucc2 N) := v_notMem_map_embSucc2 _
    have hnotu : u ∉ insert v ((pre E).map (embSucc2 N)) := by
      simp only [mem_insert, not_or]
      exact ⟨huv, u_notMem_map_embSucc2 _⟩
    rw [← hmap_pre E hE, card_insert_of_notMem hnotu, card_insert_of_notMem hnotv, card_map] at h1
    omega
  have hmem_map : ∀ A ∈ L2, insert u (insert v (A.map (embSucc2 N))) ∈ F := by
    intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
    rw [hmap_pre E hE]
    exact (mem_filter.mp hE).1
  have hnomatch : ¬ L2.HasHypergraphMatching (s + 1) := by
    rintro ⟨M, hML, hMc, hMdisj⟩
    have hMne : M.Nonempty := card_pos.mp (by omega)
    obtain ⟨B0, hB0⟩ := hMne
    set M' := M.erase B0
    have hM'c : #M' = s := by rw [card_erase_of_mem hB0, hMc]; omega
    set used : Finset (Fin N) := M.biUnion (fun B => B)
    have hused_card : #used = (s + 1) * (r - 2) := by
      dsimp only [used]
      rw [card_biUnion (fun a ha b hb hab => hMdisj ha hb hab)]
      have hconst : ∀ B ∈ M, #B = r - 2 := fun B hB => hsized (hML hB)
      rw [sum_const_nat hconst, hMc]
    set R : Finset (Fin N) := univ \ used
    have hRcard : 2 * s ≤ #R := by
      have h1 : #R = N - #used := by
        rw [card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
      have h2 : (s + 1) * r = (s + 1) * (r - 2) + 2 * (s + 1) := by
        rw [show 2 * (s + 1) = (s + 1) * 2 by ring, ← mul_add, show r - 2 + 2 = r by omega]
      omega
    obtain ⟨R', hR'R, hR'c⟩ := exists_subset_card_eq hRcard
    have heq_card : Fintype.card ({B // B ∈ M'} × Fin 2) = Fintype.card {x // x ∈ R'} := by
      simp [hM'c, hR'c, mul_comm]
    let e : ({B // B ∈ M'} × Fin 2) ≃ {x // x ∈ R'} := Fintype.equivOfCardEq heq_card
    classical
    let g : Finset (Fin N) → Finset (Fin (N + 2)) := fun B =>
      if hB : B ∈ M' then
        insert (embSucc2 N (e (⟨B, hB⟩, 0)).val)
          (insert (embSucc2 N (e (⟨B, hB⟩, 1)).val) (B.map (embSucc2 N)))
      else
        insert u (insert v (B.map (embSucc2 N)))
    have hlt_u : ∀ x : Fin N, embSucc2 N x < u := fun x => x.isLt
    have hlt_v : ∀ x : Fin N, embSucc2 N x < v := fun x => by
      change x.val < N + 1; have := x.isLt; omega
    have hg_mem : ∀ B ∈ M, g B ∈ F := by
      intro B hB
      by_cases hB' : B ∈ M'
      · simp only [g, dif_pos hB']
        set x0 : Fin N := (e (⟨B, hB'⟩, 0)).val
        set x1 : Fin N := (e (⟨B, hB'⟩, 1)).val
        have hx01 : x0 ≠ x1 := fun h => by
          have := e.injective (Subtype.ext h)
          have := congrArg Prod.snd this
          exact (by decide : (0 : Fin 2) ≠ 1) this
        have hx0U : x0 ∉ used := (mem_sdiff.mp (hR'R (e (⟨B, hB'⟩, 0)).property)).2
        have hx1U : x1 ∉ used := (mem_sdiff.mp (hR'R (e (⟨B, hB'⟩, 1)).property)).2
        have hx0B : x0 ∉ B := fun hx => hx0U (mem_biUnion.mpr ⟨B, hB, hx⟩)
        have hx1B : x1 ∉ B := fun hx => hx1U (mem_biUnion.mpr ⟨B, hB, hx⟩)
        have hF0 := hmem_map B (hML hB)
        have hnot_x0 : embSucc2 N x0 ∉ insert u (insert v (B.map (embSucc2 N))) := by
          simp only [mem_insert, mem_map, not_or, not_exists, not_and]
          exact ⟨(hlt_u x0).ne, (hlt_v x0).ne,
            fun i hi hix => hx0B ((embSucc2 N).injective hix ▸ hi)⟩
        have hF1 := shift_replace hFsh hF0 (hlt_u x0) hnot_x0 (mem_insert_self _ _)
        have hnotu : u ∉ insert v (B.map (embSucc2 N)) := by
          simp only [mem_insert, not_or]; exact ⟨huv, u_notMem_map_embSucc2 _⟩
        rw [erase_insert hnotu] at hF1
        have hnot_x1 : embSucc2 N x1 ∉ insert (embSucc2 N x0) (insert v (B.map (embSucc2 N))) := by
          simp only [mem_insert, mem_map, not_or, not_exists, not_and]
          exact ⟨fun h => hx01 ((embSucc2 N).injective h).symm, (hlt_v x1).ne,
            fun i hi hix => hx1B ((embSucc2 N).injective hix ▸ hi)⟩
        have hv_mem1 : v ∈ insert (embSucc2 N x0) (insert v (B.map (embSucc2 N))) :=
          mem_insert_of_mem (mem_insert_self _ _)
        have hF2 := shift_replace hFsh hF1 (hlt_v x1) hnot_x1 hv_mem1
        convert hF2 using 1
        ext z
        simp only [mem_insert, mem_erase]
        have hne_v0 : embSucc2 N x0 ≠ v := (hlt_v x0).ne
        have hne_v1 : embSucc2 N x1 ≠ v := (hlt_v x1).ne
        have hnotv : v ∉ B.map (embSucc2 N) := v_notMem_map_embSucc2 B
        constructor
        · rintro (rfl | rfl | hz)
          · exact Or.inr ⟨hne_v0, Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h => hnotv (h ▸ hz), Or.inr (Or.inr hz)⟩
        · rintro (rfl | ⟨hzv, rfl | rfl | hz⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact (hzv rfl).elim
          · exact Or.inr (Or.inr hz)
      · simp only [g, dif_neg hB']
        exact hmem_map B (hML hB)
    have hg_disj : ∀ B1 ∈ M, ∀ B2 ∈ M, B1 ≠ B2 → Disjoint (g B1) (g B2) := by
      intro B1 hB1 B2 hB2 hne
      have hd12 : Disjoint B1 B2 := hMdisj hB1 hB2 hne
      have hd_map : Disjoint (B1.map (embSucc2 N)) (B2.map (embSucc2 N)) := by
        rw [disjoint_left] at hd12 ⊢
        intro z hz1 hz2
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hz1
        obtain ⟨j, hj, hji⟩ := mem_map.mp hz2
        have : j = i := (embSucc2 N).injective hji
        subst this; exact hd12 hi hj
      by_cases h1 : B1 ∈ M' <;> by_cases h2 : B2 ∈ M'
      · simp only [g, dif_pos h1, dif_pos h2]
        have hne_e : ∀ (c1 c2 : Fin 2),
            (e (⟨B1, h1⟩, c1)).val ≠ (e (⟨B2, h2⟩, c2)).val := fun c1 c2 heq => by
          have := congrArg (fun p => p.1.val) (e.injective (Subtype.ext heq))
          exact hne this
        have hnotU1 : ∀ c : Fin 2, (e (⟨B1, h1⟩, c)).val ∉ used :=
          fun c => (mem_sdiff.mp (hR'R (e (⟨B1, h1⟩, c)).property)).2
        have hnotU2 : ∀ c : Fin 2, (e (⟨B2, h2⟩, c)).val ∉ used :=
          fun c => (mem_sdiff.mp (hR'R (e (⟨B2, h2⟩, c)).property)).2
        rw [disjoint_left]
        intro z hz1 hz2
        simp only [mem_insert, mem_map] at hz1 hz2
        rcases hz1 with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases hz2 with h | h | ⟨j, hj, hji⟩
          · exact hne_e 0 0 ((embSucc2 N).injective h)
          · exact hne_e 0 1 ((embSucc2 N).injective h)
          · exact hnotU1 0 (mem_biUnion.mpr ⟨B2, hB2, (embSucc2 N).injective hji ▸ hj⟩)
        · rcases hz2 with h | h | ⟨j, hj, hji⟩
          · exact hne_e 1 0 ((embSucc2 N).injective h)
          · exact hne_e 1 1 ((embSucc2 N).injective h)
          · exact hnotU1 1 (mem_biUnion.mpr ⟨B2, hB2, (embSucc2 N).injective hji ▸ hj⟩)
        · rcases hz2 with h | h | ⟨j, hj, hji⟩
          · exact hnotU2 0 (mem_biUnion.mpr ⟨B1, hB1, (embSucc2 N).injective h.symm ▸ hi⟩)
          · exact hnotU2 1 (mem_biUnion.mpr ⟨B1, hB1, (embSucc2 N).injective h.symm ▸ hi⟩)
          · exact (disjoint_left.mp hd_map) (mem_map_of_mem _ hi) (hji ▸ mem_map_of_mem _ hj)
      · simp only [g, dif_pos h1, dif_neg h2]
        have hnotU1 : ∀ c : Fin 2, (e (⟨B1, h1⟩, c)).val ∉ used :=
          fun c => (mem_sdiff.mp (hR'R (e (⟨B1, h1⟩, c)).property)).2
        rw [disjoint_left]
        intro z hz1 hz2
        simp only [mem_insert, mem_map] at hz1 hz2
        rcases hz1 with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases hz2 with h | h | ⟨j, hj, hji⟩
          · exact (hlt_u _).ne h
          · exact (hlt_v _).ne h
          · exact hnotU1 0 (mem_biUnion.mpr ⟨B2, hB2, (embSucc2 N).injective hji ▸ hj⟩)
        · rcases hz2 with h | h | ⟨j, hj, hji⟩
          · exact (hlt_u _).ne h
          · exact (hlt_v _).ne h
          · exact hnotU1 1 (mem_biUnion.mpr ⟨B2, hB2, (embSucc2 N).injective hji ▸ hj⟩)
        · rcases hz2 with h | h | ⟨j, hj, hji⟩
          · exact (hlt_u i).ne h
          · exact (hlt_v i).ne h
          · exact (disjoint_left.mp hd_map) (mem_map_of_mem _ hi) (hji ▸ mem_map_of_mem _ hj)
      · simp only [g, dif_neg h1, dif_pos h2]
        have hnotU2 : ∀ c : Fin 2, (e (⟨B2, h2⟩, c)).val ∉ used :=
          fun c => (mem_sdiff.mp (hR'R (e (⟨B2, h2⟩, c)).property)).2
        rw [disjoint_left]
        intro z hz1 hz2
        simp only [mem_insert, mem_map] at hz1 hz2
        rcases hz1 with rfl | rfl | ⟨i, hi, rfl⟩
        · rcases hz2 with h | h | ⟨j, _, hji⟩
          · exact (hlt_u _).ne.symm h
          · exact (hlt_u _).ne.symm h
          · exact (hlt_u j).ne.symm hji.symm
        · rcases hz2 with h | h | ⟨j, _, hji⟩
          · exact (hlt_v _).ne.symm h
          · exact (hlt_v _).ne.symm h
          · exact (hlt_v j).ne.symm hji.symm
        · rcases hz2 with h | h | ⟨j, hj, hji⟩
          · exact hnotU2 0 (mem_biUnion.mpr ⟨B1, hB1, (embSucc2 N).injective h.symm ▸ hi⟩)
          · exact hnotU2 1 (mem_biUnion.mpr ⟨B1, hB1, (embSucc2 N).injective h.symm ▸ hi⟩)
          · exact (disjoint_left.mp hd_map) (mem_map_of_mem _ hi) (hji ▸ mem_map_of_mem _ hj)
      · exfalso
        have hB10 : B1 = B0 := by by_contra h; exact h1 (mem_erase.mpr ⟨h, hB1⟩)
        have hB20 : B2 = B0 := by by_contra h; exact h2 (mem_erase.mpr ⟨h, hB2⟩)
        exact hne (hB10.trans hB20.symm)
    have hg_injOn : Set.InjOn g M := by
      intro B1 hB1 B2 hB2 hEq
      by_contra hne
      have hd := hg_disj B1 hB1 B2 hB2 hne
      rw [hEq, disjoint_self_iff_empty] at hd
      have hne_g : (g B2).Nonempty := by
        by_cases h2 : B2 ∈ M'
        · simp only [g, dif_pos h2]; exact insert_nonempty _ _
        · simp only [g, dif_neg h2]; exact insert_nonempty _ _
      exact hne_g.ne_empty hd
    apply hFM
    refine ⟨M.image g, ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hE
      exact hg_mem B hB
    · rw [Finset.card_image_of_injOn hg_injOn, hMc]
    · intro X hX Y hY hXY
      obtain ⟨B1, hB1, rfl⟩ := mem_image.mp hX
      obtain ⟨B2, hB2, rfl⟩ := mem_image.mp hY
      exact hg_disj B1 hB1 B2 hB2 (fun h => hXY (by rw [h]))
  exact ⟨hcard, hsized, hnomatch⟩

/- ### `Lemma TopRatio` (`lemma_top_ratio`) -/

/-- Core `Lemma TopRatio` on `Fin (N + 2)` (`N ≥ (s + 1) * r - 1`, `r ≥ 3`, `s ≥ 1`). -/
private lemma lemma_top_ratio_core {N r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hN_ge : (s + 1) * r - 1 ≤ N)
    (F : Finset (Finset (Fin (N + 2))))
    (hFr : (F : Set (Finset (Fin (N + 2)))).Sized r)
    (hFsh : IsShifted F)
    (hFM : ¬ F.HasHypergraphMatching (s + 1))
    (hStar2 : ∀ L : Finset (Finset (Fin N)),
      (L : Set (Finset (Fin N))).Sized (r - 2) →
      ¬ L.HasHypergraphMatching (s + 1) →
      #L ≤ starCard N (r - 2) s) :
    #(F.filter (fun E => (⟨N + 1, by omega⟩ : Fin (N + 2)) ∈ E)) * starCard N (r - 1) s ≤
      #(F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 2)) ∈ E ∧ (⟨N + 1, by omega⟩ : Fin (N + 2)) ∉ E)) *
        starCard (N + 1) (r - 1) s := by
  set u : Fin (N + 2) := ⟨N, by omega⟩
  set v : Fin (N + 2) := ⟨N + 1, by omega⟩
  have huv_lt : u < v := by show N < N + 1; omega
  have huv_ne : u ≠ v := huv_lt.ne
  set pre := preSucc2 N
  set Fu0 := F.filter (fun E => u ∈ E ∧ v ∉ E)
  set Fv0 := F.filter (fun E => v ∈ E ∧ u ∉ E)
  set Fv1 := F.filter (fun E => u ∈ E ∧ v ∈ E)
  set Fv := F.filter (fun E => v ∈ E)
  -- Partition `Fv = Fv0 ⊔ Fv1`.
  have hFv_split : #Fv = #Fv0 + #Fv1 := by
    have hun : Fv = Fv0 ∪ Fv1 := by
      ext E; simp only [Fv, Fv0, Fv1, mem_union, mem_filter]; tauto
    have hd : Disjoint Fv0 Fv1 := by
      rw [disjoint_left]; intro E h1 h2
      simp only [Fv0, Fv1, mem_filter] at h1 h2
      exact h1.2.2 h2.2.1
    rw [hun, card_union_of_disjoint hd]
  -- Define links on `Fin N`.
  set Lu0 := Fu0.image pre
  set Lv0 := Fv0.image pre
  set Lv1 := Fv1.image pre
  have hmap_u0 : ∀ E ∈ Fu0, insert u ((pre E).map (embSucc2 N)) = E := by
    intro E hE
    have hu : u ∈ E := (mem_filter.mp hE).2.1
    have hv : v ∉ E := (mem_filter.mp hE).2.2
    ext x
    simp only [mem_insert, mem_map, pre, preSucc2, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩); exact hu; exact hi
    · intro hx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        have hxv : x ≠ v := fun h => hv (h ▸ hx)
        have hxlt : x.val < N := by
          have := x.isLt
          have h1 : x.val ≠ N := fun h => hxu (Fin.ext h)
          have h2 : x.val ≠ N + 1 := fun h => hxv (Fin.ext h)
          omega
        exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
  have hmap_v0 : ∀ E ∈ Fv0, insert v ((pre E).map (embSucc2 N)) = E := by
    intro E hE
    have hv : v ∈ E := (mem_filter.mp hE).2.1
    have hu : u ∉ E := (mem_filter.mp hE).2.2
    ext x
    simp only [mem_insert, mem_map, pre, preSucc2, mem_filter, mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩); exact hv; exact hi
    · intro hx
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right
        have hxu : x ≠ u := fun h => hu (h ▸ hx)
        have hxlt : x.val < N := by
          have := x.isLt
          have h1 : x.val ≠ N := fun h => hxu (Fin.ext h)
          have h2 : x.val ≠ N + 1 := fun h => hxv (Fin.ext h)
          omega
        exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
  have hLu0_card : #Lu0 = #Fu0 := by
    refine card_image_of_injOn ?_
    intro A hA B hB hAB; rw [← hmap_u0 A hA, ← hmap_u0 B hB, hAB]
  have hLv0_card : #Lv0 = #Fv0 := by
    refine card_image_of_injOn ?_
    intro A hA B hB hAB; rw [← hmap_v0 A hA, ← hmap_v0 B hB, hAB]
  -- 1. Shiftedness gives `Lv0 ⊆ Lu0`, hence `#Fv0 ≤ #Fu0`.
  have hLv0_sub : Lv0 ⊆ Lu0 := by
    intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
    have hEF : E ∈ F := (mem_filter.mp hE).1
    have hvE : v ∈ E := (mem_filter.mp hE).2.1
    have huE : u ∉ E := (mem_filter.mp hE).2.2
    have hE' : insert u (E.erase v) ∈ F := shift_replace hFsh hEF huv_lt huE hvE
    have hE'_u0 : insert u (E.erase v) ∈ Fu0 := by
      rw [mem_filter]
      refine ⟨hE', mem_insert_self _ _, ?_⟩
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨huv_ne.symm, fun h => h.1 rfl⟩
    have hpre_eq : pre (insert u (E.erase v)) = pre E := by
      ext i
      simp only [pre, preSucc2, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
      have hiu : embSucc2 N i ≠ u := by
        intro h; have h1 : i.val = N := congrArg Fin.val h; have h2 : i.val < N := i.isLt; omega
      have hiv : embSucc2 N i ≠ v := by
        intro h; have h1 : i.val = N + 1 := congrArg Fin.val h; have h2 : i.val < N := i.isLt; omega
      simp [hiu, hiv]
    rw [← hpre_eq]
    exact mem_image_of_mem pre hE'_u0
  have hFv0_le : #Fv0 ≤ #Fu0 := by
    rw [← hLv0_card, ← hLu0_card]; exact card_le_card hLv0_sub
  -- 2. Shiftedness gives `∂⁺ Lv1 ⊆ Lu0`, hence `#(∂⁺ Lv1) ≤ #Fu0`.
  have hSh_sub : ∂⁺ Lv1 ⊆ Lu0 := by
    intro A hA
    rw [mem_upShadow_iff] at hA
    obtain ⟨B, hB, x, hxB, rfl⟩ := hA
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hB
    have hEF : E ∈ F := (mem_filter.mp hE).1
    have huE : u ∈ E := (mem_filter.mp hE).2.1
    have hvE : v ∈ E := (mem_filter.mp hE).2.2
    have hx_lt_v : embSucc2 N x < v := by
      change x.val < N + 1; have := x.isLt; omega
    have hx_notE : embSucc2 N x ∉ E := by
      intro hmem
      exact hxB (mem_filter.mpr ⟨mem_univ _, hmem⟩)
    have hE' : insert (embSucc2 N x) (E.erase v) ∈ F :=
      shift_replace hFsh hEF hx_lt_v hx_notE hvE
    have hE'_u0 : insert (embSucc2 N x) (E.erase v) ∈ Fu0 := by
      rw [mem_filter]
      refine ⟨hE', mem_insert_of_mem (mem_erase.mpr ⟨huv_ne, huE⟩), ?_⟩
      simp only [mem_insert, mem_erase, not_or]
      exact ⟨hx_lt_v.ne.symm, fun h => h.1 rfl⟩
    have hpre_eq : pre (insert (embSucc2 N x) (E.erase v)) = insert x (pre E) := by
      ext i
      simp only [pre, preSucc2, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
      have hiv : embSucc2 N i ≠ v := by
        intro h; have h1 : i.val = N + 1 := congrArg Fin.val h; have h2 : i.val < N := i.isLt; omega
      constructor
      · rintro (h | ⟨_, hi⟩)
        · exact Or.inl ((embSucc2 N).injective h)
        · exact Or.inr hi
      · rintro (rfl | hi)
        · exact Or.inl rfl
        · exact Or.inr ⟨hiv, hi⟩
    rw [← hpre_eq]
    exact mem_image_of_mem pre hE'_u0
  have hSh_le : #(∂⁺ Lv1) ≤ #Fu0 := by
    rw [← hLu0_card]; exact card_le_card hSh_sub
  -- 3. Double-link matching transfer + rank `(r - 2)` star bound + Kruskal–Katona upper shadow ratio!
  obtain ⟨hLv1_card, hLv1_sized, hLv1_nomatch⟩ :=
    double_link_nomatch_shifted hr hN_ge F hFr hFsh hFM
  have hLv1_le : #Lv1 ≤ starCard N (r - 2) s := hStar2 Lv1 hLv1_sized hLv1_nomatch
  have hk1 : 1 ≤ r - 2 := by omega
  have hkN : r - 2 < N := by
    have : 2 * r ≤ (s + 1) * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hsN : s ≤ N := by
    have : (s + 1) * 3 ≤ (s + 1) * r := Nat.mul_le_mul_left (s + 1) hr
    omega
  have hkk := upper_shadow_star_ratio hk1 hkN hsN Lv1 hLv1_sized hLv1_le
  have hr21 : r - 2 + 1 = r - 1 := by omega
  rw [hr21, hLv1_card] at hkk
  have hpart2 : #Fv1 * starCard N (r - 1) s ≤ #Fu0 * starCard N (r - 2) s :=
    hkk.trans (Nat.mul_le_mul_right _ hSh_le)
  have hpart1 : #Fv0 * starCard N (r - 1) s ≤ #Fu0 * starCard N (r - 1) s :=
    Nat.mul_le_mul_right _ hFv0_le
  have hstar_step : starCard (N + 1) (r - 1) s = starCard N (r - 1) s + starCard N (r - 2) s := by
    have := starCard_succ_N (N := N) (k := r - 1) (s := s) (by omega) hsN
    rwa [show r - 1 - 1 = r - 2 by omega] at this
  rw [hFv_split, add_mul, hstar_step, mul_add]
  exact Nat.add_le_add hpart1 hpart2

/-- **`Lemma TopRatio`:** For every `r ≥ 3`, `s ≥ 1`, `j ≥ 1`, let `m = (s + 1) * r - 1` and
`N = m + j - 1` (so `m + j + 1 = N + 2`). For every shifted `r`-uniform family `F` on `Fin (m + j + 1)`
with no `(s + 1)`-matching, assuming the rank `r - 2` star bound on `Fin N`:

    `a_{j+1} * Star_{r-1}(N, s) ≤ a_j * Star_{r-1}(N + 1, s)`

where `u = N`, `v = N + 1`, `a_j = |{E ∈ F : u ∈ E ∧ v ∉ E}|`, and `a_{j+1} = |{E ∈ F : v ∈ E}|`.
-/
theorem lemma_top_ratio {r s j : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s) (hj : 1 ≤ j)
    (F : Finset (Finset (Fin ((s + 1) * r - 1 + j + 1))))
    (hFr : (F : Set (Finset (Fin ((s + 1) * r - 1 + j + 1)))).Sized r)
    (hFsh : IsShifted F)
    (hFM : ¬ F.HasHypergraphMatching (s + 1))
    (hStar2 : ∀ L : Finset (Finset (Fin ((s + 1) * r - 1 + j - 1))),
      (L : Set (Finset (Fin ((s + 1) * r - 1 + j - 1)))).Sized (r - 2) →
      ¬ L.HasHypergraphMatching (s + 1) →
      #L ≤ starCard ((s + 1) * r - 1 + j - 1) (r - 2) s) :
    let N := (s + 1) * r - 1 + j - 1
    let u : Fin ((s + 1) * r - 1 + j + 1) := ⟨N, by omega⟩
    let v : Fin ((s + 1) * r - 1 + j + 1) := ⟨N + 1, by omega⟩
    let a_j := #(F.filter (fun E => u ∈ E ∧ v ∉ E))
    let a_j1 := #(F.filter (fun E => v ∈ E))
    a_j1 * starCard N (r - 1) s ≤ a_j * starCard (N + 1) (r - 1) s := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsub : (s + 1) * r - 1 + (j' + 1) - 1 = (s + 1) * r - 1 + j' := by omega
  have hcore := lemma_top_ratio_core (N := (s + 1) * r - 1 + j') hr hs (by omega) F hFr hFsh hFM
    (by simpa [hsub] using hStar2)
  dsimp only
  simp only [hsub]
  exact hcore

/- ### `Theorem L`: The Full All-`n` Ladder (`ladder_theorem_all_n`) -/

/-- Helper: From `EMCRank k s`, for any `N ≥ (s + 1) * k + s - 1` and any `k`-uniform family `L`
on `Fin N` with no `(s + 1)`-matching, `#L ≤ Star_k(N, s)`. -/
private lemma star_bound_of_emcRank {k s N : ℕ} (hk : 1 ≤ k)
    (hEMC : EMCRank k s) (hN : (s + 1) * k + s - 1 ≤ N)
    (L : Finset (Finset (Fin N))) (hL : (L : Set (Finset (Fin N))).Sized k)
    (hLM : ¬ L.HasHypergraphMatching (s + 1)) :
    #L ≤ starCard N k s := by
  have hN0 : (s + 1) * k - 1 ≤ N := by omega
  have hsub : L ⊆ (univ : Finset (Fin N)).powersetCard k := fun E hE =>
    mem_powersetCard.mpr ⟨subset_univ _, hL hE⟩
  have hle : #L ≤ Erdos1020.f N k (s + 1) :=
    R2SupportW4BR1.le_f L hsub hLM
  rw [hEMC N hN0] at hle
  have hdom : ((s + 1) * k - 1).choose k ≤ starCard N k s := starCard_ge_clique hk hN
  unfold starCard at hdom ⊢
  rwa [max_eq_right hdom] at hle

/-- Base equivalence: `(KS_{r,s})` implies `ChordHyp r s 1`. -/
lemma chordHyp_one_of_ksHyp {r s : ℕ} (hKS : KSHyp r s) : ChordHyp r s 1 := by
  intro hr _ F hFr hFsh hFM
  dsimp only
  have hN_eq : (s + 1) * r - 1 + 1 = (s + 1) * r := by
    have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) hr
    omega
  let e : Fin ((s + 1) * r - 1 + 1) ≃ Fin ((s + 1) * r) := finCongr hN_eq
  set F' : Finset (Finset (Fin ((s + 1) * r))) := F.image (Finset.map e.toEmbedding)
  have hF'r : (F' : Set (Finset (Fin ((s + 1) * r)))).Sized r := by
    intro A hA
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
    rw [card_map]; exact hFr hE
  have hF'sh : IsShifted F' := by
    intro A hA i j hij hi hj
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hA
    have hij' : e.symm i < e.symm j := hij
    have hi' : e.symm i ∉ E := fun h => hi (by
      have := mem_map_of_mem e.toEmbedding h
      simpa using this)
    have hj' : e.symm j ∈ E := by
      obtain ⟨k, hk, hkj⟩ := mem_map.mp hj
      have : e.symm j = k := by rw [← hkj]; exact e.symm_apply_apply k
      rwa [this]
    have hE' := hFsh E hE (e.symm i) (e.symm j) hij' hi' hj'
    refine mem_image.mpr ⟨(E ∪ {e.symm i}) \ {e.symm j}, hE', ?_⟩
    ext x
    simp only [mem_map, mem_sdiff, mem_union, mem_singleton]
    constructor
    · rintro ⟨k, ⟨hkE | rfl, hkj⟩, rfl⟩
      · exact ⟨Or.inl ⟨k, hkE, rfl⟩, fun h => hkj (by
          have : e.symm (e k) = e.symm j := congrArg e.symm h
          simpa using this)⟩
      · exact ⟨Or.inr (e.apply_symm_apply i), fun h => hkj (congrArg e.symm h)⟩
    · rintro ⟨⟨k, hkE, rfl⟩ | hxi, hxj⟩
      · exact ⟨k, ⟨Or.inl hkE, fun h => hxj (by change e k = j; rw [h, e.apply_symm_apply])⟩, rfl⟩
      · exact ⟨e.symm i, ⟨Or.inr rfl, fun h => hxj (by
          rw [hxi]
          have : e (e.symm i) = e (e.symm j) := congrArg e h
          simpa using this)⟩, by change e (e.symm i) = x; rw [hxi, e.apply_symm_apply]⟩
  have hF'M : ¬ F'.HasHypergraphMatching (s + 1) := by
    rintro ⟨M, hMF', hMc, hMd⟩
    apply hFM
    refine ⟨M.image (Finset.map e.symm.toEmbedding), ?_, ?_, ?_⟩
    · intro E hE
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hE
      obtain ⟨E0, hE0, rfl⟩ := mem_image.mp (hMF' hA)
      have heq : (E0.map e.toEmbedding).map e.symm.toEmbedding = E0 := by
        ext x; simp
      rwa [heq]
    · rw [Finset.card_image_of_injective _ (Finset.map_injective _), hMc]
    · intro X hX Y hY hXY
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
      have hd := hMd hA hB (fun h => hXY (by rw [h]))
      rw [disjoint_left] at hd ⊢
      intro x hx hy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, hji⟩ := mem_map.mp hy
      have : j = i := e.symm.injective hji
      subst this; exact hd hi hj
  have hks := hKS hr F' hF'r hF'sh hF'M
  dsimp only at hks
  set last1 : Fin ((s + 1) * r - 1 + 1) := ⟨(s + 1) * r - 1 + 1 - 1, by omega⟩
  set last2 : Fin ((s + 1) * r) := ⟨(s + 1) * r - 1, by
    have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) hr
    omega⟩
  have helast : e last1 = last2 := by
    apply Fin.ext; change (s + 1) * r - 1 + 1 - 1 = (s + 1) * r - 1; omega
  have hF0_eq : #(F'.filter (fun E => last2 ∉ E)) = #(F.filter (fun E => last1 ∉ E)) := by
    have himg : F'.filter (fun E => last2 ∉ E) =
        (F.filter (fun E => last1 ∉ E)).image (Finset.map e.toEmbedding) := by
      ext A
      simp only [F', mem_filter, mem_image]
      constructor
      · rintro ⟨⟨E, hEF, rfl⟩, hnot⟩
        refine ⟨E, ⟨hEF, fun h => hnot ?_⟩, rfl⟩
        rw [← helast]; exact mem_map_of_mem _ h
      · rintro ⟨E, ⟨hEF, hnot⟩, rfl⟩
        refine ⟨⟨E, hEF, rfl⟩, fun h => hnot ?_⟩
        obtain ⟨k, hk, hke⟩ := mem_map.mp h
        have : k = last1 := e.injective (hke.trans helast.symm)
        rwa [← this]
    rw [himg, Finset.card_image_of_injective _ (Finset.map_injective _)]
  have hF1_eq : #(F'.filter (fun E => last2 ∈ E)) = #(F.filter (fun E => last1 ∈ E)) := by
    have himg : F'.filter (fun E => last2 ∈ E) =
        (F.filter (fun E => last1 ∈ E)).image (Finset.map e.toEmbedding) := by
      ext A
      simp only [F', mem_filter, mem_image]
      constructor
      · rintro ⟨⟨E, hEF, rfl⟩, hmem⟩
        refine ⟨E, ⟨hEF, ?_⟩, rfl⟩
        obtain ⟨k, hk, hke⟩ := mem_map.mp hmem
        have : k = last1 := e.injective (hke.trans helast.symm)
        rwa [← this]
      · rintro ⟨E, ⟨hEF, hmem⟩, rfl⟩
        refine ⟨⟨E, hEF, rfl⟩, ?_⟩
        rw [← helast]; exact mem_map_of_mem _ hmem
    rw [himg, Finset.card_image_of_injective _ (Finset.map_injective _)]
  rw [hF0_eq, hF1_eq] at hks
  have hF0_le : #(F.filter (fun E => last1 ∉ E)) ≤ ((s + 1) * r - 1).choose r := by
    have hsub : F.filter (fun E => last1 ∉ E) ⊆ (univ.erase last1).powersetCard r := by
      intro E hE
      rw [mem_powersetCard]
      refine ⟨fun x hx => mem_erase.mpr ⟨fun heq => (mem_filter.mp hE).2 (heq ▸ hx), mem_univ _⟩,
        hFr (mem_filter.mp hE).1⟩
    calc
      #(F.filter (fun E => last1 ∉ E)) ≤ #((univ.erase last1).powersetCard r) := card_le_card hsub
      _ = ((s + 1) * r - 1).choose r := by
        rw [card_powersetCard, card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp
  have hD1 : starDeficit r s 1 = (((s + 1) * (r - 1)).choose r : ℤ) := starDeficit_one hr
  rw [hD1]
  have hks_z : (((s + 1) * (r - 1)).choose r : ℤ) * (#(F.filter (fun E => last1 ∈ E)) : ℤ) ≤
      ((((s + 1) * r - 1).choose r : ℤ) - (#(F.filter (fun E => last1 ∉ E)) : ℤ)) *
        (starCard ((s + 1) * r - 1) (r - 1) s : ℤ) := by
    zify [hF0_le] at hks
    exact hks
  have hsub1 : (s + 1) * r - 1 + 1 - 1 = (s + 1) * r - 1 := by omega
  simpa [hsub1, last1] using hks_z

/-- Upper bound `Erdos1020.f n r (s + 1) ≤ B` whenever every shifted `r`-uniform `nu ≤ s` family
on `Fin n` has card `≤ B`. -/
private lemma f_le_of_shifted {n r s B : ℕ}
    (h : ∀ F : Finset (Finset (Fin n)), (F : Set (Finset (Fin n))).Sized r →
      IsShifted F → ¬ F.HasHypergraphMatching (s + 1) → #F ≤ B) :
    Erdos1020.f n r (s + 1) ≤ B := by
  apply R2SupportW4BR1.Shifting.f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hGr, hGM, hGs⟩ :=
    R2SupportW4BR1.Shifting.exists_shifted r (s + 1) H
      (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  rw [← hGc]
  exact h G hGr
    (fun e he i j hij hi hj =>
      R2SupportW4BR1.Shifting.shifted_mem G hGs e he i j hij hi hj)
    hGM

/-- Unified Ladder Induction (`j ≥ 0`, `m = (s + 1) * r - 1`):
For every `j : ℕ`:
1. If `Star_r(m + j, s) ≤ C(m, r)`, then `ChordHyp r s (j + 1)` holds AND `Erdos1020.f (m + j) r (s + 1) ≤ C(m, r)`.
2. If `C(m, r) ≤ Star_r(m + j, s)`, then `Erdos1020.f (m + j) r (s + 1) ≤ Star_r(m + j, s)`. -/
private lemma ladder_induction {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hEMC1 : EMCRank (r - 1) s) (hEMC2 : EMCRank (r - 2) s) (hKS : KSHyp r s) :
    ∀ j : ℕ,
      (starCard ((s + 1) * r - 1 + j) r s ≤ ((s + 1) * r - 1).choose r →
        ChordHyp r s (j + 1) ∧ Erdos1020.f ((s + 1) * r - 1 + j) r (s + 1) ≤ ((s + 1) * r - 1).choose r) ∧
      (((s + 1) * r - 1).choose r ≤ starCard ((s + 1) * r - 1 + j) r s →
        Erdos1020.f ((s + 1) * r - 1 + j) r (s + 1) ≤ starCard ((s + 1) * r - 1 + j) r s) := by
  set m := (s + 1) * r - 1
  set K := m.choose r
  have hm_ge1 : (s + 1) * (r - 1) + s - 1 ≤ m := by
    have : (s + 1) * r = (s + 1) * (r - 1) + (s + 1) := by
      rw [← mul_add_one, show r - 1 + 1 = r by omega]
    omega
  have hm_ge2 : (s + 1) * (r - 2) + s - 1 ≤ m := by
    have : (s + 1) * r = (s + 1) * (r - 2) + 2 * (s + 1) := by
      rw [show 2 * (s + 1) = (s + 1) * 2 by ring, ← mul_add, show r - 2 + 2 = r by omega]
    omega
  -- Helper: link bound `|F_1| ≤ Star_{r-1}(N, s)` for any `N ≥ m`.
  have hlink_bound : ∀ {N : ℕ} (_hN : m ≤ N) (F : Finset (Finset (Fin (N + 1)))),
      (F : Set (Finset (Fin (N + 1)))).Sized r → IsShifted F → ¬ F.HasHypergraphMatching (s + 1) →
      #(F.filter (fun E => (⟨N, by omega⟩ : Fin (N + 1)) ∈ E)) ≤ starCard N (r - 1) s := by
    intro N hN F hFr hFsh hFM
    obtain ⟨hLcard, hLsized, hLnm⟩ := link_nomatch_shifted (by omega) hN F hFr hFsh hFM
    rw [← hLcard]
    exact star_bound_of_emcRank (by omega) hEMC1 (by omega) _ hLsized hLnm
  intro j
  induction j with
  | zero =>
    constructor
    · intro _
      refine ⟨chordHyp_one_of_ksHyp hKS, ?_⟩
      apply R2SupportW4BR1.Shifting.f_le_forall
      intro F hF _
      exact (card_le_card hF).trans_eq (by simp [m, K])
    · intro hge
      have hle : starCard m r s ≤ K := Nat.sub_le _ _
      have heq : starCard m r s = K := le_antisymm hle hge
      rw [add_zero, heq]
      apply R2SupportW4BR1.Shifting.f_le_forall
      intro F hF _
      exact (card_le_card hF).trans_eq (by simp [m, K])
  | succ j ih =>
    have hs_mj : s ≤ m + j := by
      have : (s + 1) * 3 ≤ (s + 1) * r := Nat.mul_le_mul_left (s + 1) hr
      omega
    have hstar_step : starCard (m + (j + 1)) r s =
        starCard (m + j) r s + starCard (m + j) (r - 1) s := by
      rw [← add_assoc]
      exact starCard_succ_N (by omega) hs_mj
    have ha_star_pos : 0 < starCard (m + j) (r - 1) s := by
      apply starCard_pos (by omega) _ hs
      have : 2 * r ≤ (s + 1) * r := Nat.mul_le_mul_right r (by omega)
      omega
    by_cases hprev : K ≤ starCard (m + j) r s
    · -- Already in star regime at `m + j`! Link induction advances to `m + j + 1`.
      have hgt : K < starCard (m + (j + 1)) r s := by omega
      constructor
      · intro hle; exfalso; omega
      · intro _
        have hprev_f := ih.2 hprev
        apply f_le_of_shifted
        intro F hFr hFsh hFM
        set last : Fin (m + j + 1) := ⟨m + j, by omega⟩
        set F0 := F.filter (fun E => last ∉ E)
        set F1 := F.filter (fun E => last ∈ E)
        have hF_split : #F = #F0 + #F1 := by
          have := card_filter_add_card_filter_not (s := F) (p := fun E => last ∈ E)
          dsimp only [F0, F1]
          omega
        obtain ⟨hRcard, hRsized, _, hRnm⟩ := restrict_props (N := m + j) F hFr hFsh hFM
        have hF0_le : #F0 ≤ Erdos1020.f (m + j) r (s + 1) := by
          have hRcard' : #((F.filter (fun E => last ∉ E)).image (preSucc (m + j))) = #F0 := hRcard
          rw [← hRcard']
          exact R2SupportW4BR1.le_f _
            (fun E hE => mem_powersetCard.mpr ⟨subset_univ _, hRsized hE⟩) hRnm
        have hF1_le : #F1 ≤ starCard (m + j) (r - 1) s :=
          hlink_bound (N := m + j) (by omega) F hFr hFsh hFM
        rw [hstar_step]
        omega
    · -- Still in clique regime at `m + j`: `starCard (m + j) r s < K`, so `ChordHyp r s (j + 1)` holds!
      have hchord_prev : ChordHyp r s (j + 1) := (ih.1 (by omega)).1
      -- First derive the exact key inequality on `Fin (m + j + 1)`:
      -- `((K : ℤ) - #F) * a*_{j+1} ≥ D*_{j+2} * a_{j+1}`.
      have hkey : ∀ (F : Finset (Finset (Fin (m + (j + 1))))),
          (F : Set (Finset (Fin (m + (j + 1))))).Sized r → IsShifted F →
          ¬ F.HasHypergraphMatching (s + 1) →
          let last : Fin (m + (j + 1)) := ⟨m + j, by omega⟩
          let F1 := F.filter (fun E => last ∈ E)
          starDeficit r s (j + 2) * (#F1 : ℤ) ≤
            ((K : ℤ) - (#F : ℤ)) * (starCard (m + j) (r - 1) s : ℤ) := by
        intro F hFr hFsh hFM
        have hch := hchord_prev (by omega) (by omega) F hFr hFsh hFM
        dsimp only at hch ⊢
        set last : Fin (m + (j + 1)) := ⟨m + j, by omega⟩
        set F0 := F.filter (fun E => last ∉ E)
        set F1 := F.filter (fun E => last ∈ E)
        have hF_split : #F = #F0 + #F1 := by
          have := card_filter_add_card_filter_not (s := F) (p := fun E => last ∈ E)
          dsimp only [F0, F1]
          omega
        have hDstep := starDeficit_succ (r := r) (s := s) (j := j + 1) (by omega) hs (by omega)
        have hsub1 : (s + 1) * r - 1 + (j + 1) - 1 = m + j := by omega
        rw [hsub1] at hDstep
        have hch' : starDeficit r s (j + 1) * (#F1 : ℤ) ≤
            ((K : ℤ) - (#F0 : ℤ)) * (starCard (m + j) (r - 1) s : ℤ) := by
          simpa [m, K, hsub1, last, F0, F1] using hch
        rw [hDstep, hF_split]
        push_cast
        linarith
      constructor
      · -- Case 2a: `starCard (m + j + 1) r s ≤ K` (still clique!).
        intro hle_next
        have hDnext_nonneg : 0 ≤ starDeficit r s (j + 2) := by
          unfold starDeficit
          have hsub : (s + 1) * r - 1 + (j + 2) - 1 = m + (j + 1) := by omega
          rw [hsub]
          have hKeq : ((s + 1) * r - 1).choose r = K := rfl
          rw [hKeq]
          omega
        constructor
        · -- Prove `ChordHyp r s (j + 2)` via `hkey` + `Lemma TopRatio`!
          intro _ _ G hGr hGsh hGM
          dsimp only
          -- Note `m + (j + 2)` is definitionally `(m + (j + 1)) + 1` and `(m + j) + 2`!
          set v : Fin (m + j + 2) := ⟨m + j + 1, by omega⟩
          set u : Fin (m + j + 2) := ⟨m + j, by omega⟩
          set G0 := G.filter (fun E => v ∉ E)
          set G1 := G.filter (fun E => v ∈ E)
          -- Restrict `G` to `Fin (m + j + 1)` to apply `hkey`.
          obtain ⟨hRcard, hRsized, hRsh, hRnm⟩ := restrict_props (N := m + j + 1) G hGr hGsh hGM
          set pre := preSucc (m + j + 1)
          set G0_res := G0.image pre
          have hkG0 := hkey G0_res hRsized hRsh hRnm
          dsimp only at hkG0
          -- Identify `#(G0_res.filter (last_res ∈ ·)) = #(G.filter (u ∈ E ∧ v ∉ E))`.
          set last_res : Fin (m + j + 1) := ⟨m + j, by omega⟩
          set Gu0 := G.filter (fun E => u ∈ E ∧ v ∉ E)
          have hGu0_eq : #(G0_res.filter (fun A => last_res ∈ A)) = #Gu0 := by
            have himg : G0_res.filter (fun A => last_res ∈ A) = Gu0.image pre := by
              ext A
              simp only [G0_res, G0, Gu0, mem_filter, mem_image]
              constructor
              · rintro ⟨⟨E, ⟨hEG, hvE⟩, rfl⟩, hlast⟩
                have huE : u ∈ E := (mem_filter.mp hlast).2
                exact ⟨E, ⟨hEG, huE, hvE⟩, rfl⟩
              · rintro ⟨E, ⟨hEG, huE, hvE⟩, rfl⟩
                refine ⟨⟨E, ⟨hEG, hvE⟩, rfl⟩, ?_⟩
                exact mem_filter.mpr ⟨mem_univ _, huE⟩
            rw [himg]
            refine card_image_of_injOn ?_
            intro A hA B hB hAB
            have hmap : ∀ E ∈ G0, (pre E).map (embSucc (m + j + 1)) = E := by
              intro E hE
              have hnot : v ∉ E := (mem_filter.mp hE).2
              ext x
              simp only [mem_map, pre, preSucc, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hx
                have hne : x ≠ v := fun h => hnot (h ▸ hx)
                have hxlt : x.val < m + j + 1 := by
                  have := x.isLt
                  have : x.val ≠ m + j + 1 := fun h => hne (Fin.ext h)
                  omega
                exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
            have hA0 : A ∈ G0 := mem_filter.mpr ⟨(mem_filter.mp hA).1, (mem_filter.mp hA).2.2⟩
            have hB0 : B ∈ G0 := mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_filter.mp hB).2.2⟩
            rw [← hmap A hA0, ← hmap B hB0, hAB]
          have hRcard' : #G0_res = #G0 := hRcard
          have hkG0' : starDeficit r s (j + 2) * (#Gu0 : ℤ) ≤
              ((K : ℤ) - (#G0 : ℤ)) * (starCard (m + j) (r - 1) s : ℤ) := by
            rw [← hRcard', ← hGu0_eq]
            exact hkG0
          -- Apply `Lemma TopRatio` to `G` at `N = m + j`!
          have htop : #G1 * starCard (m + j) (r - 1) s ≤ #Gu0 * starCard (m + (j + 1)) (r - 1) s :=
            lemma_top_ratio_core (N := m + j) hr hs (by omega) G hGr hGsh hGM
              (fun L hL hLM => star_bound_of_emcRank (by omega) hEMC2 (by omega) L hL hLM)
          -- Combine `hkG0` (`D*_{j+2} * a_{j+1} ≤ (K - |G0|) * a*_{j+1}`) and
          -- `htop` (`a_{j+2} * a*_{j+1} ≤ a_{j+1} * a*_{j+2}`), using `D*_{j+2} ≥ 0` and `a*_{j+1} > 0`!
          have ha_pos_z : (0 : ℤ) < (starCard (m + j) (r - 1) s : ℤ) := by exact_mod_cast ha_star_pos
          have htop_z : (#G1 : ℤ) * (starCard (m + j) (r - 1) s : ℤ) ≤
              (#Gu0 : ℤ) * (starCard (m + (j + 1)) (r - 1) s : ℤ) := by exact_mod_cast htop
          have hmul : (starDeficit r s (j + 2) * (#G1 : ℤ)) * (starCard (m + j) (r - 1) s : ℤ) ≤
              (((K : ℤ) - (#G0 : ℤ)) * (starCard (m + (j + 1)) (r - 1) s : ℤ)) *
                (starCard (m + j) (r - 1) s : ℤ) := by
            calc
              (starDeficit r s (j + 2) * (#G1 : ℤ)) * (starCard (m + j) (r - 1) s : ℤ)
                = starDeficit r s (j + 2) * ((#G1 : ℤ) * (starCard (m + j) (r - 1) s : ℤ)) := by ring
              _ ≤ starDeficit r s (j + 2) * ((#Gu0 : ℤ) * (starCard (m + (j + 1)) (r - 1) s : ℤ)) :=
                  mul_le_mul_of_nonneg_left htop_z hDnext_nonneg
              _ = (starDeficit r s (j + 2) * (#Gu0 : ℤ)) * (starCard (m + (j + 1)) (r - 1) s : ℤ) := by ring
              _ ≤ (((K : ℤ) - (#G0 : ℤ)) * (starCard (m + j) (r - 1) s : ℤ)) *
                    (starCard (m + (j + 1)) (r - 1) s : ℤ) :=
                  mul_le_mul_of_nonneg_right hkG0' (Int.natCast_nonneg _)
              _ = (((K : ℤ) - (#G0 : ℤ)) * (starCard (m + (j + 1)) (r - 1) s : ℤ)) *
                    (starCard (m + j) (r - 1) s : ℤ) := by ring
          have hres := le_of_mul_le_mul_right hmul ha_pos_z
          have hsub_idx : (s + 1) * r - 1 + (j + 2) - 1 = m + (j + 1) := by omega
          simpa [m, K, hsub_idx, v, G0, G1, add_assoc] using hres
        · -- Prove `Erdos1020.f (m + j + 1) r (s + 1) ≤ K` directly from `hkey`!
          apply f_le_of_shifted
          intro F hFr hFsh hFM
          have hkF := hkey F hFr hFsh hFM
          dsimp only at hkF
          have h0 : (0 : ℤ) ≤ starDeficit r s (j + 2) *
              (#(F.filter (fun E => (⟨m + j, by omega⟩ : Fin (m + (j + 1))) ∈ E)) : ℤ) :=
            mul_nonneg hDnext_nonneg (Int.natCast_nonneg _)
          have h1 : (0 : ℤ) ≤ ((K : ℤ) - (#F : ℤ)) * (starCard (m + j) (r - 1) s : ℤ) :=
            h0.trans hkF
          have ha_pos_z : (0 : ℤ) < (starCard (m + j) (r - 1) s : ℤ) := by exact_mod_cast ha_star_pos
          have h2 : (0 : ℤ) ≤ (K : ℤ) - (#F : ℤ) := nonneg_of_mul_nonneg_left h1 ha_pos_z
          omega
      · -- Case 2b: `K ≤ starCard (m + j + 1) r s` (crossover point `n*`!).
        intro hge_next
        have hDnext_nonpos : starDeficit r s (j + 2) ≤ 0 := by
          unfold starDeficit
          have hsub : (s + 1) * r - 1 + (j + 2) - 1 = m + (j + 1) := by omega
          rw [hsub]
          have hKeq : ((s + 1) * r - 1).choose r = K := rfl
          rw [hKeq]
          omega
        apply f_le_of_shifted
        intro F hFr hFsh hFM
        have hkF := hkey F hFr hFsh hFM
        dsimp only at hkF
        have hF1_le : #(F.filter (fun E => (⟨m + j, by omega⟩ : Fin (m + j + 1)) ∈ E)) ≤
            starCard (m + j) (r - 1) s :=
          hlink_bound (N := m + j) (by omega) F hFr hFsh hFM
        have hF1_le_z : (#(F.filter (fun E => (⟨m + j, by omega⟩ : Fin (m + (j + 1))) ∈ E)) : ℤ) ≤
            (starCard (m + j) (r - 1) s : ℤ) := by exact_mod_cast hF1_le
        have hlo : starDeficit r s (j + 2) * (starCard (m + j) (r - 1) s : ℤ) ≤
            starDeficit r s (j + 2) *
              (#(F.filter (fun E => (⟨m + j, by omega⟩ : Fin (m + (j + 1))) ∈ E)) : ℤ) :=
          mul_le_mul_of_nonpos_left hF1_le_z hDnext_nonpos
        have hcomb := hlo.trans hkF
        have ha_pos_z : (0 : ℤ) < (starCard (m + j) (r - 1) s : ℤ) := by exact_mod_cast ha_star_pos
        have hD_le : starDeficit r s (j + 2) ≤ (K : ℤ) - (#F : ℤ) :=
          le_of_mul_le_mul_right hcomb ha_pos_z
        unfold starDeficit at hD_le
        have hsub : (s + 1) * r - 1 + (j + 2) - 1 = m + (j + 1) := by omega
        have hKeq : ((s + 1) * r - 1).choose r = K := rfl
        rw [hsub, hKeq] at hD_le
        omega

/-- **Chord Regime Corollary (`ladder_chord_regime`):**
Assuming EMC for ranks `r - 1` and `r - 2` at matching number `s` (`r ≥ 3, s ≥ 1`), `(KS_{r,s})`
implies `Chord(m + j)` for EVERY `j ≥ 1` with `Star_r(m + j - 1, s) ≤ C(m, r)`. -/
theorem ladder_chord_regime {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hEMC1 : EMCRank (r - 1) s) (hEMC2 : EMCRank (r - 2) s) (hKS : KSHyp r s)
    {j : ℕ} (hj : 1 ≤ j)
    (hclq : starCard ((s + 1) * r - 1 + j - 1) r s ≤ ((s + 1) * r - 1).choose r) :
    ChordHyp r s j := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h1 : (s + 1) * r - 1 + (j' + 1) - 1 = (s + 1) * r - 1 + j' := by omega
  rw [h1] at hclq
  exact ((ladder_induction hr hs hEMC1 hEMC2 hKS j').1 hclq).1

/-- **`Theorem L` — The Full All-`n` Ladder (`ladder_theorem_all_n`):**
For ALL `r ≥ 3, s ≥ 1`, assuming EMC holds for ranks `r - 1` and `r - 2` at matching number `s`,
the single Kleitman-point inequality `(KS_{r,s})` implies the FULL Erdős Matching Conjecture
over canonical `FormalConjectures.ErdosProblems.«1020»` (`Erdos1020.f`) for EVERY `n ≥ (s + 1) * r - 1`! -/
theorem ladder_theorem_all_n {r s : ℕ} (hr : 3 ≤ r) (hs : 1 ≤ s)
    (hEMC1 : EMCRank (r - 1) s) (hEMC2 : EMCRank (r - 2) s) (hKS : KSHyp r s)
    {n : ℕ} (hn : (s + 1) * r - 1 ≤ n) :
    Erdos1020.f n r (s + 1) =
      max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r) := by
  have hlow : max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r) ≤
      Erdos1020.f n r (s + 1) := by
    have hmul : r * (s + 1) = (s + 1) * r := mul_comm r (s + 1)
    have hs1n : s + 1 ≤ n := by
      have : (s + 1) * 3 ≤ (s + 1) * r := Nat.mul_le_mul_left (s + 1) hr
      omega
    exact max_le
      (by
        have h1 := R2SupportW4BR1.part1 n r (s + 1) (by omega) (by omega) (by omega)
        rwa [hmul] at h1)
      (by
        have h2 := R2SupportW4BR1.part2 n r (s + 1) (by omega) hs1n
        rwa [show n - (s + 1) + 1 = n - s by omega] at h2)
  apply le_antisymm _ hlow
  obtain ⟨j, rfl⟩ : ∃ j, n = (s + 1) * r - 1 + j := ⟨n - ((s + 1) * r - 1), by omega⟩
  have hind := ladder_induction hr hs hEMC1 hEMC2 hKS j
  by_cases hcmp : starCard ((s + 1) * r - 1 + j) r s ≤ ((s + 1) * r - 1).choose r
  · exact (hind.1 hcmp).2.trans (le_max_left _ _)
  · exact (hind.2 (by omega)).trans (le_max_right _ _)

/- ### Graph Sanity Check (`ks_rank2_all_s`) -/

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma pair_erase_insert_left {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) :
    insert c (({a, b} : Finset α).erase a) = {c, b} := by
  rw [erase_insert (by simp [hab])]

private lemma pair_erase_insert_right {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) :
    insert c (({a, b} : Finset α).erase b) = {a, c} := by
  rw [pair_comm a b, erase_insert (by simp [hab.symm]), pair_comm]

/-- **Rank-2 Sanity Check (`ks_rank2_all_s`):**
For EVERY `s ≥ 1`, the Kleitman-point inequality `(KS_{2, s})` holds unconditionally for every
shifted graph (`2`-uniform family) on `Fin (2 * (s + 1))` with no `(s + 1)`-matching. -/
theorem ks_rank2_all_s (s : ℕ) (hs : 1 ≤ s) : KSHyp 2 s := by
  intro _ F hFr hFsh hFM
  dsimp only
  let n := (s + 1) * 2
  set last : Fin n := ⟨n - 1, by omega⟩
  set F0 := F.filter (fun E => last ∉ E)
  set F1 := F.filter (fun E => last ∈ E)
  -- Find `t ≤ s` such that `{t, 2*s + 1 - t} ∉ F` (otherwise those `s + 1` edges form an `(s + 1)`-matching).
  have hpat : ∃ t, t ≤ s ∧ ∀ (ht1 : t < n) (ht2 : 2 * s + 1 - t < n),
      ({(⟨t, ht1⟩ : Fin n), (⟨2 * s + 1 - t, ht2⟩ : Fin n)} : Finset (Fin n)) ∉ F := by
    by_contra hcon
    push Not at hcon
    choose ht1 ht2 hmem using hcon
    apply hFM
    let g : Fin (s + 1) → Finset (Fin n) := fun t =>
      {⟨t.val, ht1 t.val (by have := t.isLt; omega)⟩,
       ⟨2 * s + 1 - t.val, ht2 t.val (by have := t.isLt; omega)⟩}
    have hg_disj : ∀ t1 t2 : Fin (s + 1), t1 ≠ t2 → Disjoint (g t1) (g t2) := by
      intro t1 t2 hne
      have hne' : t1.val ≠ t2.val := fun h => hne (Fin.ext h)
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [g, mem_insert, mem_singleton, Fin.ext_iff] at hx1 hx2
      have := t1.isLt; have := t2.isLt; omega
    have hg_inj : Function.Injective g := by
      intro t1 t2 h
      by_contra hne
      have hd := hg_disj t1 t2 hne
      rw [h, disjoint_self_iff_empty] at hd
      have : (⟨t2.val, ht1 t2.val (by have := t2.isLt; omega)⟩ : Fin n) ∈ g t2 := by simp [g]
      rw [hd] at this; simp at this
    refine ⟨univ.image g, ?_, ?_, ?_⟩
    · intro E hE; obtain ⟨t, _, rfl⟩ := mem_image.mp hE
      exact hmem t.val (by have := t.isLt; omega)
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    · rw [coe_image]; rintro X ⟨t1, _, rfl⟩ Y ⟨t2, _, rfl⟩ hXY
      exact hg_disj t1 t2 (fun h => hXY (by rw [h]))
  obtain ⟨t, hts, hmiss'⟩ := hpat
  have hmiss : ({(⟨t, by omega⟩ : Fin n), (⟨2 * s + 1 - t, by omega⟩ : Fin n)} : Finset (Fin n)) ∉ F :=
    hmiss' (by omega) (by omega)
  -- Step 1: `#F1 ≤ t` (every `E ∈ F1` is `{x, last}` with `x.val < t`).
  have hF1_le_t : #F1 ≤ t := by
    let Tset : Finset (Fin n) := (univ : Finset (Fin n)).filter (fun x => x.val < t)
    have hF1_sub : F1 ⊆ Tset.image (fun x => ({x, last} : Finset (Fin n))) := by
      intro E hE
      have hEF : E ∈ F := (mem_filter.mp hE).1
      have hlast : last ∈ E := (mem_filter.mp hE).2
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hFr hEF)
      have hother : ∃ x : Fin n, ({a, b} : Finset (Fin n)) = {x, last} ∧ x ≠ last := by
        simp only [mem_insert, mem_singleton] at hlast
        rcases hlast with rfl | rfl
        · exact ⟨b, pair_comm _ _, hab.symm⟩
        · exact ⟨a, rfl, hab⟩
      obtain ⟨x, heq, hxne⟩ := hother
      rw [heq] at hEF ⊢
      refine mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      by_contra hge
      push Not at hge
      -- Shift `x → t` (if `t < x`), then `last → 2s + 1 - t` (if `2s + 1 - t < last`), reaching `{t, 2s+1-t} ∈ F`!
      set p : Fin n := ⟨t, by omega⟩
      set q : Fin n := ⟨2 * s + 1 - t, by omega⟩
      have h1 : ({p, last} : Finset (Fin n)) ∈ F := by
        by_cases hxt : x.val = t
        · have : x = p := Fin.ext hxt; rwa [← this]
        · have hpx : p < x := by show t < x.val; omega
          have hpnot : p ∉ ({x, last} : Finset (Fin n)) := by
            simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
            exact ⟨by dsimp [p]; omega, by dsimp [p, last]; omega⟩
          have hsh1 := shift_replace hFsh hEF hpx hpnot (mem_insert_self _ _)
          rwa [pair_erase_insert_left hxne] at hsh1
      have h2 : ({p, q} : Finset (Fin n)) ∈ F := by
        by_cases hqt : 2 * s + 1 - t = n - 1
        · have : q = last := Fin.ext hqt; rwa [this]
        · have hql : q < last := by show 2 * s + 1 - t < n - 1; omega
          have hqnot : q ∉ ({p, last} : Finset (Fin n)) := by
            simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
            exact ⟨by dsimp [p, q]; omega, by dsimp [q, last]; omega⟩
          have hsh2 := shift_replace hFsh h1 hql hqnot (mem_insert_of_mem (mem_singleton_self _))
          have hne_pl : p ≠ last := by intro h; have := congrArg Fin.val h; dsimp [p, last] at this; omega
          rwa [pair_erase_insert_right hne_pl] at hsh2
      exact hmiss h2
    have hTcard : #Tset = t := by
      have h := R2SupportW4BR1.Shifting.card_lt (n := n) t (by omega)
      simpa [Tset] using h
    calc
      #F1 ≤ #(Tset.image (fun x => ({x, last} : Finset (Fin n)))) := card_le_card hF1_sub
      _ ≤ #Tset := card_image_le
      _ = t := hTcard
  -- Step 2: Every `{x, y}` in `Y = {0, ..., 2s}` with `t ≤ x < y` and `2s + 1 - t ≤ y` is missing from `F0`.
  set Y : Finset (Fin n) := univ.erase last
  set allY : Finset (Finset (Fin n)) := Y.powersetCard 2
  have hYcard : #Y = 2 * s + 1 := by
    rw [card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hallY_card : #allY = (2 * s + 1).choose 2 := by
    rw [card_powersetCard, hYcard]
  have hF0_sub : F0 ⊆ allY := by
    intro E hE
    rw [mem_powersetCard]
    exact ⟨fun x hx => mem_erase.mpr ⟨fun h => (mem_filter.mp hE).2 (h ▸ hx), mem_univ _⟩,
      hFr (mem_filter.mp hE).1⟩
  set Miss : Finset (Finset (Fin n)) :=
    allY.filter (fun E => ∀ x ∈ E, t ≤ x.val ∧ ∃ y ∈ E, 2 * s + 1 - t ≤ y.val)
  have hMiss_disj : Disjoint F0 Miss := by
    rw [disjoint_left]
    intro E hEF0 hEM
    have hEF : E ∈ F := (mem_filter.mp hEF0).1
    have hcond := (mem_filter.mp hEM).2
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hFr hEF)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (by rwa [pair_comm]) (by rwa [pair_comm])
        (by rwa [pair_comm]) (by rwa [pair_comm])
        (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    have hat : t ≤ a.val := (hcond a (by simp)).1
    have hbt : t ≤ b.val := (hcond b (by simp)).1
    have hbq : 2 * s + 1 - t ≤ b.val := by
      obtain ⟨y, hy, hyq⟩ := (hcond a (by simp)).2
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with hya | hyb
      · have : y.val < b.val := hya ▸ hlt; omega
      · exact hyb ▸ hyq
    set p : Fin n := ⟨t, by omega⟩
    set q : Fin n := ⟨2 * s + 1 - t, by omega⟩
    have h1 : ({p, b} : Finset (Fin n)) ∈ F := by
      by_cases hap : a.val = t
      · have : a = p := Fin.ext hap; rwa [← this]
      · have hpa : p < a := by show t < a.val; omega
        have hpnot : p ∉ ({a, b} : Finset (Fin n)) := by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          have : a.val < b.val := hlt
          exact ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩
        have hsh1 := shift_replace hFsh hEF hpa hpnot (mem_insert_self _ _)
        rwa [pair_erase_insert_left hab] at hsh1
    have h2 : ({p, q} : Finset (Fin n)) ∈ F := by
      by_cases hbq' : b.val = 2 * s + 1 - t
      · have : b = q := Fin.ext hbq'; rwa [← this]
      · have hqb : q < b := by show 2 * s + 1 - t < b.val; omega
        have hqnot : q ∉ ({p, b} : Finset (Fin n)) := by
          simp only [mem_insert, mem_singleton, not_or, Fin.ext_iff]
          exact ⟨by dsimp [p, q]; omega, by dsimp [q]; omega⟩
        have hsh2 := shift_replace hFsh h1 hqb hqnot (mem_insert_of_mem (mem_singleton_self _))
        have hne_pb : p ≠ b := by
          intro h; have := congrArg Fin.val h; dsimp [p] at this; have : a.val < b.val := hlt; omega
        rwa [pair_erase_insert_right hne_pb] at hsh2
    exact hmiss h2
  -- Count `Miss`: contains all pairs from `A × B` plus `B.powersetCard 2`, where
  -- `A = [t, 2s + 1 - t)` (`2s + 1 - 2t` elems) and `B = [2s + 1 - t, 2s + 1)` (`t` elems).
  set A : Finset (Fin n) := univ.filter (fun x => t ≤ x.val ∧ x.val < 2 * s + 1 - t)
  set B : Finset (Fin n) := univ.filter (fun x => 2 * s + 1 - t ≤ x.val ∧ x.val < 2 * s + 1)
  have hAcard : #A = 2 * s + 1 - 2 * t := by
    have h := R2SupportW4BR1.Shifting.card_Ico (n := n) t (2 * s + 1 - t)
      (by omega) (by omega)
    simpa [A, show 2 * s + 1 - t - t = 2 * s + 1 - 2 * t by omega] using h
  have hBcard : #B = t := by
    have h := R2SupportW4BR1.Shifting.card_Ico (n := n) (2 * s + 1 - t) (2 * s + 1)
      (by omega) (by omega)
    simpa [B, show 2 * s + 1 - (2 * s + 1 - t) = t by omega] using h
  set Cross : Finset (Finset (Fin n)) := (A ×ˢ B).image (fun p => ({p.1, p.2} : Finset (Fin n)))
  set Inside : Finset (Finset (Fin n)) := B.powersetCard 2
  have hCross_card : #Cross = #A * #B := by
    rw [← card_product]
    refine card_image_of_injOn ?_
    intro p1 hp1 p2 hp2 heq
    have hp1A := (mem_filter.mp (mem_product.mp hp1).1).2
    have hp1B := (mem_filter.mp (mem_product.mp hp1).2).2
    have hp2A := (mem_filter.mp (mem_product.mp hp2).1).2
    have hp2B := (mem_filter.mp (mem_product.mp hp2).2).2
    have heq' : ({p1.1, p1.2} : Finset (Fin n)) = {p2.1, p2.2} := heq
    have h1mem : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin n)) := heq' ▸ mem_insert_self _ _
    have h2mem : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin n)) := heq' ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1mem h2mem
    ext
    · rcases h1mem with h | h
      · exact congrArg Fin.val h
      · exfalso; have := congrArg Fin.val h; omega
    · rcases h2mem with h | h
      · exfalso; have := congrArg Fin.val h; omega
      · exact congrArg Fin.val h
  have hCross_sub : Cross ⊆ Miss := by
    intro E hE
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hE
    have hx := (mem_filter.mp (mem_product.mp hxy).1).2
    have hy := (mem_filter.mp (mem_product.mp hxy).2).2
    dsimp only at hx hy
    have hne : x ≠ y := by intro h; have := congrArg Fin.val h; omega
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, card_pair hne⟩, ?_⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, mem_univ _⟩
      · exact mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, mem_univ _⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      refine ⟨by rcases hz with rfl | rfl <;> omega, y, mem_insert_of_mem (mem_singleton_self _), hy.1⟩
  have hInside_sub : Inside ⊆ Miss := by
    intro E hE
    rw [mem_powersetCard] at hE
    rw [mem_filter, mem_powersetCard]
    refine ⟨⟨?_, hE.2⟩, ?_⟩
    · intro z hz
      have hzb := (mem_filter.mp (hE.1 hz)).2
      exact mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [last] at this; omega, mem_univ _⟩
    · intro z hz
      have hzb := (mem_filter.mp (hE.1 hz)).2
      exact ⟨by omega, z, hz, hzb.1⟩
  have hCI_disj : Disjoint Cross Inside := by
    rw [disjoint_left]
    intro E hC hI
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hC
    have hx := (mem_filter.mp (mem_product.mp hxy).1).2
    have hxB := (mem_filter.mp ((mem_powersetCard.mp hI).1 (mem_insert_self _ _))).2
    omega
  have hMiss_ge : #A * #B + t.choose 2 ≤ #Miss := by
    calc
      #A * #B + t.choose 2 = #Cross + #Inside := by rw [hCross_card, card_powersetCard, hBcard]
      _ = #(Cross ∪ Inside) := (card_union_of_disjoint hCI_disj).symm
      _ ≤ #Miss := card_le_card (union_subset hCross_sub hInside_sub)
  have hM_ge : #Miss ≤ (2 * s + 1).choose 2 - #F0 := by
    have h1 : #F0 + #Miss ≤ #allY := by
      rw [← card_union_of_disjoint hMiss_disj]
      exact card_le_card (union_subset hF0_sub (filter_subset _ _))
    rw [hallY_card] at h1
    omega
  -- Step 3: Pure arithmetic: `2 * M ≥ t * (4s - 3t + 1) ≥ t * (s + 1) ≥ #F1 * (s + 1)`.
  have hstar1 : starCard ((s + 1) * 2 - 1) (2 - 1) s = s := by
    unfold starCard
    simp only [show 2 - 1 = 1 by rfl, Nat.choose_one_right]
    omega
  have hsub21 : (s + 1) * (2 - 1) = s + 1 := by omega
  have hm2 : (s + 1) * 2 - 1 = 2 * s + 1 := by omega
  rw [hstar1, hsub21, hm2]
  have h2M : (s + 1) * #F1 ≤ 2 * ((2 * s + 1).choose 2 - #F0) := by
    have h2Miss : (2 * s + 1 - 2 * t) * t * 2 + t * (t - 1) ≤ 2 * #Miss := by
      have hct := two_mul_choose_two t
      rw [hAcard, hBcard] at hMiss_ge
      omega
    have hlin : (s + 1) * t ≤ (2 * s + 1 - 2 * t) * t * 2 + t * (t - 1) := by
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have ht1 : 1 ≤ t := by omega
        have h2t : 2 * t ≤ 2 * s + 1 := by omega
        zify [ht1, h2t]
        nlinarith
    have hF1_mul : (s + 1) * #F1 ≤ (s + 1) * t := Nat.mul_le_mul_left (s + 1) hF1_le_t
    omega
  have hch_s1 : 2 * (s + 1).choose 2 = (s + 1) * s := by
    simpa [Nat.add_sub_cancel] using two_mul_choose_two (s + 1)
  have h2_ineq : 2 * ((s + 1).choose 2 * #F1) ≤ 2 * (((2 * s + 1).choose 2 - #F0) * s) := by
    calc
      2 * ((s + 1).choose 2 * #F1) = (2 * (s + 1).choose 2) * #F1 := by ring
      _ = ((s + 1) * s) * #F1 := by rw [hch_s1]
      _ = ((s + 1) * #F1) * s := by ring
      _ ≤ (2 * ((2 * s + 1).choose 2 - #F0)) * s := Nat.mul_le_mul_right s h2M
      _ = 2 * (((2 * s + 1).choose 2 - #F0) * s) := by ring
  exact Nat.le_of_mul_le_mul_left h2_ineq (by decide : 0 < 2)

end R4K5LadderR1


/-
# Ranks 1 & 2 EMC, Base Cases `(KS_{3, 1})` & `(KS_{3, 2})`, and 11-Vertex Board Inequalities

Pure-kernel Lean 4 formalization of:
1. **`emc_rank1_all_s`**: `EMCRank 1 s` for all `s ≥ 1`.
2. **`emc_rank2_all_s`**: `EMCRank 2 s` (full Erdős–Gallai) for all `s ≥ 1` and `n ≥ 2 * s + 1`.
3. **`ks_rank3_s1`**: `KSHyp 3 1` (5-vertex complement bijection).
4. **`ks_rank3_s2`**: `KSHyp 3 2` via `BoardCertData.gate32Cert_ok` + `NKStarRank2.nk_star_rank2_all_s`
   + `ks_rank3_s1`.
5. **`ValidBoard11` & `board_poly_ineq`**: Soundness bridge from `BoardCertData.boardCert{0..3}_ok`
   to the exact degree-3 polynomial inequality in `s - 3` on every valid 11-vertex board!
-/

namespace R4K5EMC12R1

open Finset Nat
open R4K5LadderR1

/- ### 1. Shared Shift & Matching Helpers -/

lemma shift_replace' {n : ℕ} {F : Finset (Finset (Fin n))} (hsh : IsShifted F)
    {E : Finset (Fin n)} (hE : E ∈ F) {x y : Fin n} (hxy : x < y) (hx : x ∉ E) (hy : y ∈ E) :
    insert x (E.erase y) ∈ F := by
  have hmem := hsh E hE x y hxy hx hy
  convert hmem using 1
  ext z
  simp only [mem_insert, mem_erase, mem_sdiff, mem_union, mem_singleton]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro (rfl | ⟨hzy, hzE⟩)
    · exact ⟨Or.inr rfl, hne⟩
    · exact ⟨Or.inl hzE, hzy⟩
  · rintro ⟨hzE | rfl, hzy⟩
    · exact Or.inr ⟨hzy, hzE⟩
    · exact Or.inl rfl

lemma f_le_of_shifted' {n r s B : ℕ}
    (h : ∀ F : Finset (Finset (Fin n)), (F : Set (Finset (Fin n))).Sized r →
      IsShifted F → ¬ F.HasHypergraphMatching (s + 1) → #F ≤ B) :
    Erdos1020.f n r (s + 1) ≤ B := by
  apply R2SupportW4BR1.Shifting.f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hGr, hGM, hGs⟩ :=
    R2SupportW4BR1.Shifting.exists_shifted r (s + 1) H
      (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  rw [← hGc]
  exact h G hGr
    (fun e he i j hij hi hj =>
      R2SupportW4BR1.Shifting.shifted_mem G hGs e he i j hij hi hj)
    hGM

lemma emc_lower_bound {n r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hn : (s + 1) * r - 1 ≤ n) :
    max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r) ≤
      Erdos1020.f n r (s + 1) := by
  have hmul : r * (s + 1) = (s + 1) * r := mul_comm r (s + 1)
  have hs1n : s + 1 ≤ n := by
    have : (s + 1) * 2 ≤ (s + 1) * r := Nat.mul_le_mul_left (s + 1) hr
    omega
  refine max_le ?_ ?_
  · have h1 := R2SupportW4BR1.part1 n r (s + 1) (by omega) (by omega) (by omega)
    rwa [hmul] at h1
  · have h2 := R2SupportW4BR1.part2 n r (s + 1) (by omega) hs1n
    rwa [show n - (s + 1) + 1 = n - s by omega] at h2

/- ### 2. `EMCRank 1 s` and `EMCRank 2 s` for ALL `s ≥ 1` -/

/-- **Rank-1 EMC (`emc_rank1_all_s`):** For every `s ≥ 1` and `n ≥ s`, `f(n, 1, s + 1) = s`. -/
theorem emc_rank1_all_s (s : ℕ) (hs : 1 ≤ s) : EMCRank 1 s := by
  intro n hn
  have hmax : max (((s + 1) * 1 - 1).choose 1) (n.choose 1 - (n - s).choose 1) = s := by
    simp only [mul_one, Nat.add_sub_cancel, Nat.choose_one_right]
    have : n - (n - s) = s := by omega
    rw [this, max_self]
  rw [hmax]
  apply le_antisymm
  · apply R2SupportW4BR1.Shifting.f_le_forall
    intro F hF hFM
    by_contra hgt
    push Not at hgt
    obtain ⟨M, hMF, hMc⟩ := Finset.exists_subset_card_eq (show s + 1 ≤ #F by omega)
    apply hFM
    refine ⟨M, hMF, hMc, ?_⟩
    intro A hA B hB hAB
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (hF (hMF hA))).2
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp (hF (hMF hB))).2
    have hab : a ≠ b := fun h => hAB (by rw [h])
    simp [hab]
  · -- Construct `s` distinct singletons in `Fin n` (`s ≤ n`) via `part1`.
    have h1 := R2SupportW4BR1.part1 n 1 (s + 1) (by omega) (by omega) (by omega)
    simpa [Nat.choose_one_right] using h1

private lemma two_mul_choose_two' (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

/-- **Rank-2 EMC (`emc_rank2_all_s` — Full Erdős–Gallai for ALL `s ≥ 1` and `n ≥ 2 * s + 1`):** -/
theorem emc_rank2_all_s (s : ℕ) (hs : 1 ≤ s) : EMCRank 2 s := by
  intro n hn
  apply le_antisymm _ (emc_lower_bound (by omega) hs hn)
  apply f_le_of_shifted'
  intro F hFr hFsh hFM
  have hn_ge : 2 * s + 1 ≤ n := by omega
  by_cases hn_eq : n = 2 * s + 1
  · subst hn_eq
    have hsub : F ⊆ (Finset.univ : Finset (Fin (2 * s + 1))).powersetCard 2 := by
      intro E hE; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hFr hE⟩
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
    exact hle.trans (by
      have : (s + 1) * 2 - 1 = 2 * s + 1 := by omega
      rw [this]; exact le_max_left _ _)
  have hn_ge2 : 2 * s + 2 ≤ n := by omega
  -- Find `t ≤ s` with `{t, 2*s + 1 - t} ∉ F` (otherwise those `s + 1` edges form an `(s + 1)`-matching!).
  have hpat : ∃ t : ℕ, ∃ (_ht : t ≤ s),
      ({(⟨t, by omega⟩ : Fin n), (⟨2 * s + 1 - t, by omega⟩ : Fin n)} : Finset (Fin n)) ∉ F := by
    by_contra hcon
    push Not at hcon
    apply hFM
    let g : Fin (s + 1) → Finset (Fin n) := fun t =>
      {⟨t.val, by have := t.isLt; omega⟩, ⟨2 * s + 1 - t.val, by have := t.isLt; omega⟩}
    have hg_disj : ∀ t1 t2 : Fin (s + 1), t1 ≠ t2 → Disjoint (g t1) (g t2) := by
      intro t1 t2 hne
      have hne' : t1.val ≠ t2.val := fun h => hne (Fin.ext h)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [g, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx1 hx2
      have := t1.isLt; have := t2.isLt; omega
    have hg_inj : Function.Injective g := by
      intro t1 t2 h
      by_contra hne
      have hd := hg_disj t1 t2 hne
      rw [h, Finset.disjoint_self_iff_empty] at hd
      have : (⟨t2.val, by have := t2.isLt; omega⟩ : Fin n) ∈ g t2 := by simp [g]
      rw [hd] at this; simp at this
    refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
    · intro E hE; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hE
      exact hcon t.val (by have := t.isLt; omega)
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.coe_image]; rintro X ⟨t1, _, rfl⟩ Y ⟨t2, _, rfl⟩ hXY
      exact hg_disj t1 t2 (fun h => hXY (by rw [h]))
  obtain ⟨t, hts, hmiss⟩ := hpat
  -- Every `E ∈ F` either meets `[0, t)` OR lies inside `[t, 2*s + 1 - t)`!
  set A : Finset (Fin n) := Finset.univ.filter (fun x => x.val < t)
  set B : Finset (Fin n) := Finset.univ.filter (fun x => t ≤ x.val ∧ x.val < 2 * s + 1 - t)
  set E1 : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard 2 \ (Finset.univ \ A).powersetCard 2
  set E2 : Finset (Finset (Fin n)) := B.powersetCard 2
  have hF_sub : F ⊆ E1 ∪ E2 := by
    intro E hE
    rw [Finset.mem_union]
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hFr hE)
    wlog hlt : a < b generalizing a b
    · rw [Finset.pair_comm]
      exact this b a hab.symm (by rwa [Finset.pair_comm]) (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    by_cases hat : a.val < t
    · left
      rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, Finset.card_pair hab⟩, fun h => ?_⟩
      have ha_sdiff := h.1 (Finset.mem_insert_self a {b})
      exact (Finset.mem_sdiff.mp ha_sdiff).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hat⟩)
    · right
      rw [Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair hab⟩
      have hblt : b.val < 2 * s + 1 - t := by
        by_contra hbge
        push Not at hbge
        set p : Fin n := ⟨t, by omega⟩
        set q : Fin n := ⟨2 * s + 1 - t, by omega⟩
        have h1 : ({p, b} : Finset (Fin n)) ∈ F := by
          by_cases hap : a.val = t
          · have : a = p := Fin.ext hap; rwa [← this]
          · have hpa : p < a := by show t < a.val; omega
            have hpnot : p ∉ ({a, b} : Finset (Fin n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
              have : a.val < b.val := hlt
              exact ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩
            have hsh1 := shift_replace' hFsh hE hpa hpnot (Finset.mem_insert_self _ _)
            rwa [Finset.erase_insert (by simp [hab])] at hsh1
        have h2 : ({p, q} : Finset (Fin n)) ∈ F := by
          by_cases hbq : b.val = 2 * s + 1 - t
          · have : b = q := Fin.ext hbq; rwa [← this]
          · have hqb : q < b := by show 2 * s + 1 - t < b.val; omega
            have hqnot : q ∉ ({p, b} : Finset (Fin n)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff]
              exact ⟨by dsimp [p, q]; omega, by dsimp [q]; omega⟩
            have hsh2 := shift_replace' hFsh h1 hqb hqnot
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hne_pb : p ≠ b := by
              intro h; have := congrArg Fin.val h; dsimp [p] at this; have : a.val < b.val := hlt; omega
            rw [Finset.pair_comm p b, Finset.erase_insert (by simp [hne_pb.symm]), Finset.pair_comm] at hsh2
            exact hsh2
        exact hmiss h2
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      have : a.val < b.val := hlt
      rcases hz with rfl | rfl <;> exact ⟨Finset.mem_univ _, by omega, by omega⟩
  have hAcard : #A = t := R2SupportW4BR1.Shifting.card_lt t (by omega)
  have hBcard : #B = 2 * s + 1 - 2 * t := by
    have h := R2SupportW4BR1.Shifting.card_Ico (n := n) t (2 * s + 1 - t)
      (by omega) (by omega)
    simpa [B, show 2 * s + 1 - t - t = 2 * s + 1 - 2 * t by omega] using h
  have hE1_card : #E1 = n.choose 2 - (n - t).choose 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono (Finset.subset_univ _)),
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hAcard]
  have hE2_card : #E2 = (2 * s + 1 - 2 * t).choose 2 := by
    rw [Finset.card_powersetCard, hBcard]
  have hF_le : #F ≤ (n.choose 2 - (n - t).choose 2) + (2 * s + 1 - 2 * t).choose 2 := by
    calc
      #F ≤ #(E1 ∪ E2) := Finset.card_le_card hF_sub
      _ ≤ #E1 + #E2 := Finset.card_union_le _ _
      _ = _ := by rw [hE1_card, hE2_card]
  -- Convexity identity in `t ∈ [0, s]`:
  -- `2 * s * g(t) ≤ 2 * (s - t) * C(2s+1, 2) + 2 * t * (C(n, 2) - C(n - s, 2))`.
  set M := max (((s + 1) * 2 - 1).choose 2) (n.choose 2 - (n - s).choose 2)
  have hM1 : (2 * s + 1).choose 2 ≤ M := by
    have : (s + 1) * 2 - 1 = 2 * s + 1 := by omega
    rw [← this]; exact le_max_left _ _
  have hM2 : n.choose 2 - (n - s).choose 2 ≤ M := le_max_right _ _
  have h2g : 2 * s * ((n.choose 2 - (n - t).choose 2) + (2 * s + 1 - 2 * t).choose 2) ≤ 2 * s * M := by
    have hc_n := two_mul_choose_two' n
    have hc_nt := two_mul_choose_two' (n - t)
    have hc_ns := two_mul_choose_two' (n - s)
    have hc_2s1 := two_mul_choose_two' (2 * s + 1)
    have hc_B := two_mul_choose_two' (2 * s + 1 - 2 * t)
    have hnt_le : (n - t).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n t)
    have hns_le : (n - s).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (Nat.sub_le n s)
    have h1 : 2 * (n.choose 2 - (n - t).choose 2) = n * (n - 1) - (n - t) * (n - t - 1) := by omega
    have h2 : 2 * (n.choose 2 - (n - s).choose 2) = n * (n - 1) - (n - s) * (n - s - 1) := by omega
    have hconv : s * (2 * (n.choose 2 - (n - t).choose 2) + 2 * (2 * s + 1 - 2 * t).choose 2) ≤
        (s - t) * (2 * (2 * s + 1).choose 2) + t * (2 * (n.choose 2 - (n - s).choose 2)) := by
      rw [h1, h2, hc_2s1, hc_B]
      have hnt_sub : (n - t) * (n - t - 1) ≤ n * (n - 1) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le_sub_right (Nat.sub_le _ _) 1)
      have hns_sub : (n - s) * (n - s - 1) ≤ n * (n - 1) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le_sub_right (Nat.sub_le _ _) 1)
      rw [show 2 * s + 1 - 1 = 2 * s by omega]
      zify [hnt_sub, hns_sub, hts, (by omega : t ≤ n), (by omega : 1 ≤ n),
        (by omega : 1 ≤ n - t), (by omega : s ≤ n), (by omega : 1 ≤ n - s),
        (by omega : 2 * t ≤ 2 * s + 1), (by omega : 1 ≤ 2 * s + 1 - 2 * t)]
      have hid : ((s : ℤ) - t) * ((2 * s + 1) * (2 * s)) +
          t * (n * (n - 1) - (n - s) * (n - s - 1)) -
          s * (n * (n - 1) - (n - t) * (n - t - 1) +
            (2 * s + 1 - 2 * t) * (2 * s + 1 - 2 * t - 1)) =
          3 * (s : ℤ) * t * (s - t) := by ring
      have hst_nn : (0 : ℤ) ≤ (s : ℤ) - t := by omega
      have hprod_nn : (0 : ℤ) ≤ 3 * (s : ℤ) * t * (s - t) := by positivity
      linarith
    have hcomb : (s - t) * (2 * (2 * s + 1).choose 2) + t * (2 * (n.choose 2 - (n - s).choose 2)) ≤
        2 * s * M := by
      have ha := Nat.mul_le_mul_left (s - t) (Nat.mul_le_mul_left 2 hM1)
      have hb := Nat.mul_le_mul_left t (Nat.mul_le_mul_left 2 hM2)
      have hst : (s - t) * (2 * M) + t * (2 * M) = 2 * s * M := by
        rw [← add_mul, Nat.sub_add_cancel hts]; ring
      omega
    have hmul_eq : 2 * s * ((n.choose 2 - (n - t).choose 2) + (2 * s + 1 - 2 * t).choose 2) =
        s * (2 * (n.choose 2 - (n - t).choose 2) + 2 * (2 * s + 1 - 2 * t).choose 2) := by ring
    omega
  exact hF_le.trans (Nat.le_of_mul_le_mul_left h2g (by omega : 0 < 2 * s))

end R4K5EMC12R1


namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

/-- Rank-3 EMC at `k = 5` (`s = 4`) for all `n ≥ 14`. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n →
    Erdos1020.f n 3 5 = max ((14 : ℕ).choose 3) (n.choose 3 - (n - 4).choose 3)

/-- The Kleitman-point inequality `(KS_{4, 4})` at `n = 20`. -/
def H2 : Prop :=
  ∀ (F : Finset (Finset (Fin 20))),
    (F : Set (Finset (Fin 20))).Sized 4 →
    (∀ E ∈ F, ∀ i j : Fin 20, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
    ¬ F.HasHypergraphMatching 5 →
    let last : Fin 20 := ⟨19, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := (19 : ℕ).choose 4 - F0.card
    (15 : ℕ).choose 4 * F1.card ≤
      M * ((19 : ℕ).choose 3 - (15 : ℕ).choose 3)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 n hn1 hn2
  have hEMC3 : R4K5LadderR1.EMCRank 3 4 := fun m hm => h1 m hm
  have hKS44 : R4K5LadderR1.KSHyp 4 4 := fun _ F hFr hFsh hFM => by
    have h := h2 F hFr hFsh hFM
    simpa [R4K5LadderR1.starCard] using h
  have hres := R4K5LadderR1.ladder_theorem_all_n (r := 4) (s := 4) (by omega) (by omega)
    hEMC3 (R4K5EMC12R1.emc_rank2_all_s 4 (by omega)) hKS44 (n := n) (by omega)
  simpa using hres.le

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

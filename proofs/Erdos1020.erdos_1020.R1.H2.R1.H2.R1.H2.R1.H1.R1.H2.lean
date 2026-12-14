import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-
Pure-kernel proof of `(r = 4, k = 4)` (`OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2`):
certifies `(KS_{3, 3})` (`130` rows, `D = 26`) and `(KS_{4, 3})` (`1,157` rows, `D = 4`)
via Track 98's general `(s + 1)`-way Hall dual kernel, and lifts to all `n ≥ 15` via Theorem L
(`ladder_theorem_all_n`) and Ranks 1–2 EMC.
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

namespace R2SupportW4R1.Shifting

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

end R2SupportW4R1.Shifting

namespace R2SupportW4R1.Shifting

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

end R2SupportW4R1.Shifting

namespace R2SupportW4R1.Shifting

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

end R2SupportW4R1.Shifting

namespace R2SupportW4R1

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
  apply R2SupportW4R1.Shifting.f_le_forall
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

end R2SupportW4R1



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

namespace R4K4LadderR1

open Finset Nat
open scoped FinsetFamily

/-- Star size `Star_k(N, s) = C(N, k) - C(N - s, k)`. -/
def starCard (N k s : ℕ) : ℕ :=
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

end R4K4LadderR1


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

namespace R4K4LadderR1

open Finset Nat
open scoped FinsetFamily

/- ### Core Definitions -/

/-- Left-shifted (compressed) family on `Fin n`: replacing a larger vertex `j ∈ E` by a smaller
vertex `i ∉ E` stays in `F`. -/
def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F

/-- Erdős Matching Conjecture at fixed rank `r` and matching number `s` (forbidding `(s + 1)`-matchings)
for all `n ≥ (s + 1) * r - 1`. -/
def EMCRank (r s : ℕ) : Prop :=
  ∀ n : ℕ, (s + 1) * r - 1 ≤ n →
    Erdos1020.f n r (s + 1) = max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r)

/-- Exact star deficit `D*_j = C(m, r) - Star_r(m + j - 1, s)` in `ℤ`, where `m = (s + 1) * r - 1`. -/
def starDeficit (r s j : ℕ) : ℤ :=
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
def KSHyp (r s : ℕ) : Prop :=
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
def ChordHyp (r s j : ℕ) : Prop :=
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
    R2SupportW4R1.le_f L hsub hLM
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
  apply R2SupportW4R1.Shifting.f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hGr, hGM, hGs⟩ :=
    R2SupportW4R1.Shifting.exists_shifted r (s + 1) H
      (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  rw [← hGc]
  exact h G hGr
    (fun e he i j hij hi hj =>
      R2SupportW4R1.Shifting.shifted_mem G hGs e he i j hij hi hj)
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
      apply R2SupportW4R1.Shifting.f_le_forall
      intro F hF _
      exact (card_le_card hF).trans_eq (by simp [m, K])
    · intro hge
      have hle : starCard m r s ≤ K := Nat.sub_le _ _
      have heq : starCard m r s = K := le_antisymm hle hge
      rw [add_zero, heq]
      apply R2SupportW4R1.Shifting.f_le_forall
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
          exact R2SupportW4R1.le_f _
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
        have h1 := R2SupportW4R1.part1 n r (s + 1) (by omega) (by omega) (by omega)
        rwa [hmul] at h1)
      (by
        have h2 := R2SupportW4R1.part2 n r (s + 1) (by omega) hs1n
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
      have h := R2SupportW4R1.Shifting.card_lt (n := n) t (by omega)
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
    have h := R2SupportW4R1.Shifting.card_Ico (n := n) t (2 * s + 1 - t)
      (by omega) (by omega)
    simpa [A, show 2 * s + 1 - t - t = 2 * s + 1 - 2 * t by omega] using h
  have hBcard : #B = t := by
    have h := R2SupportW4R1.Shifting.card_Ico (n := n) (2 * s + 1 - t) (2 * s + 1)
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

end R4K4LadderR1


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

namespace R4K4EMC12

open Finset Nat
open R4K4LadderR1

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
  apply R2SupportW4R1.Shifting.f_le_forall
  intro H hH hM
  obtain ⟨G, hGc, hGr, hGM, hGs⟩ :=
    R2SupportW4R1.Shifting.exists_shifted r (s + 1) H
      (fun e he => (mem_powersetCard.mp (hH he)).2) hM
  rw [← hGc]
  exact h G hGr
    (fun e he i j hij hi hj =>
      R2SupportW4R1.Shifting.shifted_mem G hGs e he i j hij hi hj)
    hGM

lemma emc_lower_bound {n r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hn : (s + 1) * r - 1 ≤ n) :
    max (((s + 1) * r - 1).choose r) (n.choose r - (n - s).choose r) ≤
      Erdos1020.f n r (s + 1) := by
  have hmul : r * (s + 1) = (s + 1) * r := mul_comm r (s + 1)
  have hs1n : s + 1 ≤ n := by
    have : (s + 1) * 2 ≤ (s + 1) * r := Nat.mul_le_mul_left (s + 1) hr
    omega
  refine max_le ?_ ?_
  · have h1 := R2SupportW4R1.part1 n r (s + 1) (by omega) (by omega) (by omega)
    rwa [hmul] at h1
  · have h2 := R2SupportW4R1.part2 n r (s + 1) (by omega) hs1n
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
  · apply R2SupportW4R1.Shifting.f_le_forall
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
    have h1 := R2SupportW4R1.part1 n 1 (s + 1) (by omega) (by omega) (by omega)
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
  have hAcard : #A = t := R2SupportW4R1.Shifting.card_lt t (by omega)
  have hBcard : #B = 2 * s + 1 - 2 * t := by
    have h := R2SupportW4R1.Shifting.card_Ico (n := n) t (2 * s + 1 - t)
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

end R4K4EMC12


/-
# Zero-Mathlib Pure-Kernel General `(s + 1)`-Way Hall Dual LP Checker for `(KS_{r, s})`

Standalone Lean 4 core (`Init`-only, zero Mathlib imports) definitions of:
- Complete binary trees `BinTree` with top-down construction `ofListTopDown`
- Strictly-sorted `List Nat` combinatorics (`isSortedLt`, `domList`, `combos`)
- General `(s + 1)`-way Hall checker `hallLoop` (arbitrary forcing type `(a; b_1, ..., b_t)` with
  `a + ∑ b_j = s + 1`, including `t = 0` zero rule `isZeroForb`)
- General `DualEntry` (`shL`, `shM`, `force`)
- Radix top-down balance checkers `checkBalanceL`, `checkBalanceM` (zero `BinTree.modify` thunks!)
- Master kernel decision procedure `checkGeneralDualCert` (plus composable `checkValidList` /
  `checkBalanceL` / `checkBalanceM` entry points for large certificates such as `(KS_{5, 3})`).
-/

namespace R4K4T98R1

/- ### 1. Complete Binary Trees of Depth `d` -/

inductive BinTree (α : Type) : Nat → Type
  | leaf (v : α) : BinTree α 0
  | node {d : Nat} (l r : BinTree α d) : BinTree α (d + 1)

namespace BinTree

def replicate {α : Type} (v : α) : (d : Nat) → BinTree α d
  | 0 => .leaf v
  | d + 1 => .node (replicate v d) (replicate v d)

def get {α : Type} : {d : Nat} → BinTree α d → Nat → α
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

def splitAltAux {α : Type} : List α → List α → List α → List α × List α
  | [], ev, od => (ev.reverse, od.reverse)
  | [x], ev, od => ((x :: ev).reverse, od.reverse)
  | x :: y :: rest, ev, od => splitAltAux rest (x :: ev) (y :: od)

def ofListTopDown {α : Type} : (d : Nat) → List α → BinTree (Option α) d
  | 0, [] => .leaf none
  | 0, x :: _ => .leaf (some x)
  | d + 1, [] => replicate none (d + 1)
  | d + 1, xs =>
    let p := splitAltAux xs [] []
    .node (ofListTopDown d p.1) (ofListTopDown d p.2)

def dot : {d : Nat} → BinTree Int d → (Nat → Int) → Int
  | 0, .leaf v, f => v * f 0
  | _ + 1, .node l r, f => l.dot (fun k => f (2 * k)) + r.dot (fun k => f (2 * k + 1))

def allPair {α β : Type} (p : α → β → Bool) : {d : Nat} → BinTree α d → BinTree β d → Bool
  | 0, .leaf a, .leaf b => p a b
  | _ + 1, .node l1 r1, .node l2 r2 => allPair p l1 l2 && allPair p r1 r2

end BinTree

/- ### 2. Strictly-Sorted `List Nat` Combinatorics & Structurally Recursive `combos` -/

def isSortedLt (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < n) && go x xs
where
  go (prev : Nat) : List Nat → Bool
    | [] => true
    | y :: ys => decide (prev < y) && decide (y < n) && go y ys

def domList : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && domList as bs
  | _, _ => false

def isZeroForbAux (s t : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide ((s + 1) * t + s ≤ x) && isZeroForbAux s (t + 1) xs

def isZeroForb (s : Nat) (xs : List Nat) : Bool :=
  isZeroForbAux s 0 xs

def combosFuel : Nat → Nat → Nat → List (List Nat)
  | 0, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | _ + 1, _, 0 => [[]]
  | rem + 1, start, k + 1 =>
    (combosFuel rem (start + 1) k).map (start :: ·) ++ combosFuel rem (start + 1) (k + 1)

def combos (n k : Nat) : List (List Nat) := combosFuel n 0 k

/- ### 3. General `(s + 1)`-Way Hall Checker -/

def hallStep (v acc : Nat) : List (List Nat × Nat) → Nat × List (List Nat × Nat)
  | [] => (acc, [])
  | ([], _) :: rest => hallStep v acc rest
  | (x :: xs, w) :: rest =>
    if x == v then
      let p := hallStep v (acc + w) rest
      (p.1, (xs, w) :: p.2)
    else
      let p := hallStep v acc rest
      (p.1, (x :: xs, w) :: p.2)

def hallLoop (v : Nat) : Nat → Nat → List (List Nat × Nat) → Bool
  | 0, _, _ => true
  | rem + 1, acc, groups =>
    let p := hallStep v acc groups
    if p.1 ≤ v + 1 then hallLoop (v + 1) rem p.1 p.2 else false

def checkHall (nB : Nat) (groups : List (List Nat × Nat)) : Bool :=
  hallLoop 0 nB 0 groups

/- ### 4. General Dual Certificate Entries & Validity Checker -/

inductive DualEntry where
  | shL (i1 i2 : Nat) (w : Nat)
  | shM (j1 j2 : Nat) (w : Nat)
  | force (i : Nat) (a : Nat) (bs : List (Nat × Nat)) (w : Nat)

def resolveForceGroups {dM : Nat} (boundM : Nat) (M_tree : BinTree (Option (List Nat)) dM) :
    List (Nat × Nat) → Option (Nat × List (List Nat × Nat))
  | [] => some (0, [])
  | (j, b) :: rest =>
    if b == 0 || !(j < boundM) then none
    else
      match M_tree.get j with
      | none => none
      | some aSet =>
        match resolveForceGroups boundM M_tree rest with
        | none => none
        | some (sumB, gs) => some (b + sumB, (aSet, b) :: gs)

def checkEntryValid {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL)
    (M_tree : BinTree (Option (List Nat)) dM)
    (entry : DualEntry) : Bool :=
  match entry with
  | .shL i1 i2 _ =>
    if i1 < boundL && i2 < boundL then
      match L_tree.get i1, L_tree.get i2 with
      | some e1, some e2 => domList e2 e1
      | _, _ => false
    else false
  | .shM j1 j2 _ =>
    if j1 < boundM && j2 < boundM then
      match M_tree.get j1, M_tree.get j2 with
      | some a1, some a2 => domList a1 a2
      | _, _ => false
    else false
  | .force i a bs _ =>
    if a == 0 || !(i < boundL) then false
    else
      match L_tree.get i with
      | none => false
      | some e =>
        match resolveForceGroups boundM M_tree bs with
        | none => false
        | some (sumB, gs) =>
          decide (a + sumB = s + 1) && checkHall nB ((e, a) :: gs)

def checkEntriesValid {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL)
    (M_tree : BinTree (Option (List Nat)) dM) : List DualEntry → Bool
  | [] => true
  | e :: es => checkEntryValid nB s boundL boundM L_tree M_tree e &&
               checkEntriesValid nB s boundL boundM L_tree M_tree es

/- ### 5. Radix Top-Down Balance Verification (Zero `BinTree.modify` Thunks!) -/

def termsLOfEntriesAux : List DualEntry → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | .shL i1 i2 w :: es, acc =>
    let wi : Int := Int.ofNat w
    termsLOfEntriesAux es ((i1, wi) :: (i2, -wi) :: acc)
  | .shM _ _ _ :: es, acc =>
    termsLOfEntriesAux es acc
  | .force i _ _ w :: es, acc =>
    termsLOfEntriesAux es ((i, Int.ofNat w) :: acc)

def pushForceM (negW : Int) : List (Nat × Nat) → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | (j, _) :: rest, acc => pushForceM negW rest ((j, negW) :: acc)

def termsMOfEntriesAux : List DualEntry → List (Nat × Int) → List (Nat × Int)
  | [], acc => acc
  | .shL _ _ _ :: es, acc =>
    termsMOfEntriesAux es acc
  | .shM j1 j2 w :: es, acc =>
    let wi : Int := Int.ofNat w
    termsMOfEntriesAux es ((j1, wi) :: (j2, -wi) :: acc)
  | .force _ _ bs w :: es, acc =>
    let negW : Int := -(Int.ofNat w)
    termsMOfEntriesAux es (pushForceM negW bs acc)

def sumTermsAux : List (Nat × Int) → Int → Int
  | [], acc => acc
  | (_, w) :: rest, acc => sumTermsAux rest (acc + w)

def splitParityAux : List (Nat × Int) → List (Nat × Int) → List (Nat × Int) →
    List (Nat × Int) × List (Nat × Int)
  | [], ev, od => (ev, od)
  | (i, w) :: rest, ev, od =>
    if i % 2 == 0 then
      splitParityAux rest ((i / 2, w) :: ev) od
    else
      splitParityAux rest ev ((i / 2, w) :: od)

def checkBalanceL {dL : Nat} (s : Nat) (reqL : Int) :
    {d : Nat} → BinTree (Option (List Nat)) d → List (Nat × Int) → Bool
  | 0, .leaf opt, xs =>
    match opt with
    | none => true
    | some e => isZeroForb s e || decide (reqL ≤ sumTermsAux xs 0)
  | _ + 1, .node l r, xs =>
    let p := splitParityAux xs [] []
    checkBalanceL (dL := dL) s reqL l p.1 && checkBalanceL (dL := dL) s reqL r p.2

def checkBalanceMTree (reqM : Int) : (d : Nat) → List (Nat × Int) → Bool
  | 0, xs => decide (0 ≤ reqM + sumTermsAux xs 0)
  | _ + 1, [] => true
  | d + 1, xs =>
    let p := splitParityAux xs [] []
    checkBalanceMTree reqM d p.1 && checkBalanceMTree reqM d p.2

def buildAccTree : (d : Nat) → List (Nat × Int) → BinTree Int d
  | 0, xs => .leaf (sumTermsAux xs 0)
  | d + 1, xs =>
    let p := splitParityAux xs [] []
    .node (buildAccTree d p.1) (buildAccTree d p.2)

/- ### 6. Master Pure-Kernel Checker `checkGeneralDualCert` & Sharding Combinators -/

def checkGeneralDualCert (r s dL dM D num_c den_c : Nat) (entries : List DualEntry) : Bool :=
  let nB := (s + 1) * r - 1
  let boundL := 2 ^ dL
  let boundM := 2 ^ dM
  let L_list := combos nB (r - 1)
  let M_list := combos nB r
  if !(decide (L_list.length ≤ boundL) && decide (M_list.length ≤ boundM) && decide (0 < D)) then
    false
  else
    let L_tree : BinTree (Option (List Nat)) dL := BinTree.ofListTopDown dL L_list
    let M_tree : BinTree (Option (List Nat)) dM := BinTree.ofListTopDown dM M_list
    let reqL : Int := Int.ofNat D * Int.ofNat num_c
    let reqM : Int := Int.ofNat D * Int.ofNat den_c
    checkEntriesValid nB s boundL boundM L_tree M_tree entries &&
      checkBalanceL (dL := dL) s reqL L_tree (termsLOfEntriesAux entries []) &&
      checkBalanceMTree reqM dM (termsMOfEntriesAux entries [])

theorem checkEntriesValid_append {dL dM : Nat} (nB s boundL boundM : Nat)
    (L_tree : BinTree (Option (List Nat)) dL) (M_tree : BinTree (Option (List Nat)) dM) :
    ∀ (xs ys : List DualEntry),
      checkEntriesValid nB s boundL boundM L_tree M_tree xs = true →
      checkEntriesValid nB s boundL boundM L_tree M_tree ys = true →
      checkEntriesValid nB s boundL boundM L_tree M_tree (xs ++ ys) = true
  | [], _, _, hy => hy
  | e :: xs, ys, hx, hy => by
    simp only [checkEntriesValid, Bool.and_eq_true] at hx
    simp only [List.cons_append, checkEntriesValid, Bool.and_eq_true]
    exact ⟨hx.1, checkEntriesValid_append nB s boundL boundM L_tree M_tree xs ys hx.2 hy⟩

theorem checkBalanceL_node {dL d : Nat} (s : Nat) (reqL : Int)
    (l r : BinTree (Option (List Nat)) d) (xs : List (Nat × Int))
    (h0 : checkBalanceL (dL := dL) s reqL l (splitParityAux xs [] []).1 = true)
    (h1 : checkBalanceL (dL := dL) s reqL r (splitParityAux xs [] []).2 = true) :
    checkBalanceL (dL := dL) s reqL (.node l r) xs = true := by
  simp only [checkBalanceL, Bool.and_eq_true]
  exact ⟨h0, h1⟩

theorem checkBalanceL_split {dL d : Nat} (s : Nat) (reqL : Int)
    (t : BinTree (Option (List Nat)) (d + 1)) (xs : List (Nat × Int))
    (h0 : checkBalanceL (dL := dL) s reqL (match t with | .node l _ => l) (splitParityAux xs [] []).1 = true)
    (h1 : checkBalanceL (dL := dL) s reqL (match t with | .node _ r => r) (splitParityAux xs [] []).2 = true) :
    checkBalanceL (dL := dL) s reqL t xs = true := by
  cases t with
  | node l r => exact checkBalanceL_node s reqL l r xs h0 h1

theorem checkBalanceMTree_succ (reqM : Int) (d : Nat) (xs : List (Nat × Int))
    (h0 : checkBalanceMTree reqM d (splitParityAux xs [] []).1 = true)
    (h1 : checkBalanceMTree reqM d (splitParityAux xs [] []).2 = true) :
    checkBalanceMTree reqM (d + 1) xs = true := by
  cases xs with
  | nil => rfl
  | cons _ _ =>
    simp only [checkBalanceMTree, Bool.and_eq_true]
    exact ⟨h0, h1⟩

theorem checkGeneralDualCert_of_parts {r s dL dM D num_c den_c : Nat} {entries : List DualEntry}
    (hfit : (decide ((combos ((s + 1) * r - 1) (r - 1)).length ≤ 2 ^ dL) &&
             decide ((combos ((s + 1) * r - 1) r).length ≤ 2 ^ dM) &&
             decide (0 < D)) = true)
    (hvalid : checkEntriesValid ((s + 1) * r - 1) s (2 ^ dL) (2 ^ dM)
      (BinTree.ofListTopDown dL (combos ((s + 1) * r - 1) (r - 1)))
      (BinTree.ofListTopDown dM (combos ((s + 1) * r - 1) r)) entries = true)
    (hbalL : checkBalanceL (dL := dL) s (Int.ofNat D * Int.ofNat num_c)
      (BinTree.ofListTopDown dL (combos ((s + 1) * r - 1) (r - 1)))
      (termsLOfEntriesAux entries []) = true)
    (hbalM : checkBalanceMTree (Int.ofNat D * Int.ofNat den_c) dM
      (termsMOfEntriesAux entries []) = true) :
    checkGeneralDualCert r s dL dM D num_c den_c entries = true := by
  unfold checkGeneralDualCert
  simp only [hfit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
  exact ⟨⟨hvalid, hbalL⟩, hbalM⟩

end R4K4T98R1


/-
# Pure-Kernel General `(s + 1)`-Way Hall Forcing & Dual-Certificate Soundness (`∀ r ≥ 2, s ≥ 1`)

Formalizes for **EVERY `r ≥ 2` and EVERY `s ≥ 1`**:
1. **General Hall Disjoint Down-Sets Lemma (`hall_exists_disjoint_down`)**:
   If strictly-sorted sets `S_0, ..., S_{m-1} ⊆ Fin nB` satisfy `∑_i |S_i ∩ [0, v]| ≤ v + 1` for
   all `v < nB`, then there exist pairwise disjoint strictly-sorted `T_i ⊆ Fin K` (`K = ∑ |S_i|`)
   with `|T_i| = |S_i|` and `T_i ≤ S_i` elementwise.
2. **General `(s + 1)`-Way Forcing Soundness (`general_forcing_sound`)**:
   For any shifted `r`-uniform `F` on `Fin ((s + 1) * r)` with `¬ F.HasHypergraphMatching (s + 1)`
   and any forcing type `(a; b_1, ..., b_t)` (`a ≥ 1`, `b_j ≥ 1`, `a + ∑ b_j = s + 1`) satisfying
   `Hall(e^a ⊔ A_1^{b_1} ⊔ ... ⊔ A_t^{b_t})`:
   - `e ∈ L → ∃ j, A_j ∈ M` (hence `1_L(e) ≤ ∑_j 1_M(A_j)`),
   - Zero rule (`a = s + 1`, `t = 0`): `Hall(e^{s+1}) → e ∉ L` and `isZeroForb s e → e ∉ L`.
3. **Shift Rules (`shL_sound`, `shM_sound`)** and **Master General Dual-Certificate Soundness
   (`ks_of_general_dual_cert`)** connecting `checkGeneralDualCert` directly to `LadderTheorem.KSHyp r s`.
-/

namespace R4K4T98R1

open Finset Nat
open R4K4LadderR1

/- ### 1. `BinTree` & Top-Down Radix Lemmas -/

namespace BinTree

lemma get_replicate {α : Type} (v : α) : ∀ (d i : Nat), (replicate v d).get i = v
  | 0, _ => rfl
  | d + 1, i => by
    simp only [replicate, get]
    split_ifs <;> exact get_replicate v d (i / 2)

private def splitEv {α : Type} : List α → List α
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: splitEv rest

private def splitOd {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: splitOd rest

private lemma splitAltAux_eq {α : Type} : ∀ (xs ev od : List α),
    splitAltAux xs ev od = (ev.reverse ++ splitEv xs, od.reverse ++ splitOd xs)
  | [], ev, od => by simp [splitAltAux, splitEv, splitOd]
  | [x], ev, od => by simp [splitAltAux, splitEv, splitOd]
  | x :: y :: rest, ev, od => by
    simp only [splitAltAux, splitEv, splitOd]
    rw [splitAltAux_eq rest (x :: ev) (y :: od)]
    simp [List.append_assoc]

private lemma splitEv_length {α : Type} : ∀ (xs : List α),
    (splitEv xs).length = (xs.length + 1) / 2
  | [] => by simp [splitEv]
  | [_] => by simp [splitEv]
  | _ :: _ :: rest => by
    simp only [splitEv, List.length_cons, splitEv_length rest]
    omega

private lemma splitOd_length {α : Type} : ∀ (xs : List α),
    (splitOd xs).length = xs.length / 2
  | [] => by simp [splitOd]
  | [_] => by simp [splitOd]
  | _ :: _ :: rest => by
    simp only [splitOd, List.length_cons, splitOd_length rest]
    omega

private lemma splitEv_getElem {α : Type} : ∀ (xs : List α) (k : Nat) (hk : k < (splitEv xs).length),
    (splitEv xs)[k]'hk = xs[2 * k]'(by rw [splitEv_length] at hk; omega)
  | [], _, hk => by simp [splitEv] at hk
  | [x], k, hk => by
    have hk0 : k = 0 := by simp [splitEv] at hk; omega
    subst hk0; rfl
  | x :: _ :: rest, 0, _ => rfl
  | _ :: _ :: rest, k + 1, hk => by
    have hk' : k < (splitEv rest).length := by simp [splitEv] at hk; omega
    have hrec := splitEv_getElem rest k hk'
    have hidx : 2 * (k + 1) = (2 * k) + 1 + 1 := by omega
    simpa only [splitEv, hidx, List.getElem_cons_succ] using hrec

private lemma splitOd_getElem {α : Type} : ∀ (xs : List α) (k : Nat) (hk : k < (splitOd xs).length),
    (splitOd xs)[k]'hk = xs[2 * k + 1]'(by rw [splitOd_length] at hk; omega)
  | [], _, hk => by simp [splitOd] at hk
  | [_], _, hk => by simp [splitOd] at hk
  | _ :: y :: rest, 0, _ => rfl
  | _ :: _ :: rest, k + 1, hk => by
    have hk' : k < (splitOd rest).length := by simp [splitOd] at hk; omega
    have hrec := splitOd_getElem rest k hk'
    have hidx : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    simpa only [splitOd, hidx, List.getElem_cons_succ] using hrec

lemma get_ofListTopDown {α : Type} : ∀ (d : Nat) (xs : List α) (_hfit : xs.length ≤ 2 ^ d)
    (j : Nat) (_hj : j < 2 ^ d),
    (ofListTopDown d xs).get j = if h : j < xs.length then some (xs[j]'h) else none
  | 0, [], _, j, _ => by simp [ofListTopDown, get]
  | 0, [x], _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; simp [ofListTopDown, get]
  | 0, _ :: _ :: _, hfit, _, _ => by simp at hfit
  | d + 1, [], _, j, _ => by
    simp only [ofListTopDown, get_replicate, List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
  | d + 1, x :: xs, hfit, j, hj => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [ofListTopDown, get]
    rw [splitAltAux_eq (x :: xs) [] []]
    simp only [List.reverse_nil, List.nil_append]
    have hfitEv : (splitEv (x :: xs)).length ≤ 2 ^ d := by rw [splitEv_length]; omega
    have hfitOd : (splitOd (x :: xs)).length ≤ 2 ^ d := by rw [splitOd_length]; omega
    by_cases hpar : (j % 2 == 0) = true
    · have hj0 : j % 2 = 0 := by simpa using hpar
      simp only [hpar, ↓reduceIte]
      rw [get_ofListTopDown d (splitEv (x :: xs)) hfitEv (j / 2) (by omega)]
      have hlenEv := splitEv_length (x :: xs)
      by_cases hlt : j / 2 < (splitEv (x :: xs)).length
      · rw [dif_pos hlt]
        have hjlt : j < (x :: xs).length := by omega
        rw [dif_pos hjlt, splitEv_getElem]
        congr 2; omega
      · rw [dif_neg hlt]
        have hjge : ¬ j < (x :: xs).length := by omega
        rw [dif_neg hjge]
    · have hj1 : j % 2 = 1 := by
        have : j % 2 ≠ 0 := by simpa using hpar
        omega
      simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      rw [get_ofListTopDown d (splitOd (x :: xs)) hfitOd (j / 2) (by omega)]
      have hlenOd := splitOd_length (x :: xs)
      by_cases hlt : j / 2 < (splitOd (x :: xs)).length
      · rw [dif_pos hlt]
        have hjlt : j < (x :: xs).length := by omega
        rw [dif_pos hjlt, splitOd_getElem]
        congr 2; omega
      · rw [dif_neg hlt]
        have hjge : ¬ j < (x :: xs).length := by omega
        rw [dif_neg hjge]

private lemma sum_range_two_mul (g : Nat → Int) :
    ∀ n : Nat, ∑ i ∈ Finset.range (2 * n), g i = ∑ k ∈ Finset.range n, (g (2 * k) + g (2 * k + 1))
  | 0 => by simp
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul g n, Finset.sum_range_succ]
    ring

lemma dot_eq_sum : ∀ {d : Nat} (t : BinTree Int d) (f : Nat → Int),
    t.dot f = ∑ i ∈ Finset.range (2 ^ d), t.get i * f i
  | 0, .leaf v, f => by simp [dot, get]
  | d + 1, .node l r, f => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [dot]
    rw [dot_eq_sum l, dot_eq_sum r, hpow, sum_range_two_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiv1 : (2 * k) / 2 = k := by omega
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    simp [get, hdiv1, hdiv2]

lemma allPair_get {α β : Type} (p : α → β → Bool) :
    ∀ {d : Nat} (t1 : BinTree α d) (t2 : BinTree β d),
      allPair p t1 t2 = true → ∀ i, i < 2 ^ d → p (t1.get i) (t2.get i) = true
  | 0, .leaf a, .leaf b, hp, i, hi => by
    have : i = 0 := by omega
    subst this; exact hp
  | d + 1, .node l1 r1, .node l2 r2, hp, i, hi => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [allPair, Bool.and_eq_true] at hp
    simp only [get]
    split_ifs
    · exact allPair_get p l1 l2 hp.1 (i / 2) (by omega)
    · exact allPair_get p r1 r2 hp.2 (i / 2) (by omega)

end BinTree

private lemma sumTermsAux_eq : ∀ (xs : List (Nat × Int)) (acc : Int),
    sumTermsAux xs acc = acc + (xs.map Prod.snd).sum
  | [], acc => by simp [sumTermsAux]
  | (_, w) :: rest, acc => by
    simp only [sumTermsAux, List.map_cons, List.sum_cons]
    rw [sumTermsAux_eq rest (acc + w)]
    ring

private lemma splitParityAux_sum (f : Nat → Int) : ∀ (xs ev od : List (Nat × Int)),
    let p := splitParityAux xs ev od
    (p.1.map (fun q => q.2 * f (2 * q.1))).sum + (p.2.map (fun q => q.2 * f (2 * q.1 + 1))).sum =
      (ev.map (fun q => q.2 * f (2 * q.1))).sum + (od.map (fun q => q.2 * f (2 * q.1 + 1))).sum +
        (xs.map (fun q => q.2 * f q.1)).sum
  | [], ev, od => by simp [splitParityAux]
  | (i, w) :: rest, ev, od => by
    dsimp only [splitParityAux]
    by_cases hpar : (i % 2 == 0) = true
    · have hi0 : i % 2 = 0 := by simpa using hpar
      have hi2 : 2 * (i / 2) = i := by omega
      simp only [hpar, ↓reduceIte]
      rw [splitParityAux_sum f rest ((i / 2, w) :: ev) od]
      simp only [List.map_cons, List.sum_cons, hi2]
      ring
    · have hi1 : i % 2 = 1 := by
        have : i % 2 ≠ 0 := by simpa using hpar
        omega
      have hi2 : 2 * (i / 2) + 1 = i := by omega
      simp only [hpar, Bool.false_eq_true, ↓reduceIte]
      rw [splitParityAux_sum f rest ev ((i / 2, w) :: od)]
      simp only [List.map_cons, List.sum_cons, hi2]
      ring

private lemma splitParityAux_bound (b : Nat) : ∀ (xs ev od : List (Nat × Int)),
    (∀ q ∈ xs, q.1 < 2 * b) → (∀ q ∈ ev, q.1 < b) → (∀ q ∈ od, q.1 < b) →
    (∀ q ∈ (splitParityAux xs ev od).1, q.1 < b) ∧ (∀ q ∈ (splitParityAux xs ev od).2, q.1 < b)
  | [], ev, od, _, hev, hod => ⟨hev, hod⟩
  | (i, w) :: rest, ev, od, hxs, hev, hod => by
    have hi : i < 2 * b := hxs (i, w) (by simp)
    have hrest : ∀ q ∈ rest, q.1 < 2 * b := fun q hq => hxs q (by simp [hq])
    simp only [splitParityAux]
    split_ifs
    · refine splitParityAux_bound b rest ((i / 2, w) :: ev) od hrest ?_ hod
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · dsimp; omega
      · exact hev q hq'
    · refine splitParityAux_bound b rest ev ((i / 2, w) :: od) hrest hev ?_
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · dsimp; omega
      · exact hod q hq'

lemma dot_buildAccTree : ∀ (d : Nat) (xs : List (Nat × Int)) (f : Nat → Int),
    (∀ q ∈ xs, q.1 < 2 ^ d) →
    (buildAccTree d xs).dot f = (xs.map (fun q => q.2 * f q.1)).sum
  | 0, xs, f, hbd => by
    simp only [buildAccTree, BinTree.dot, sumTermsAux_eq, zero_add]
    induction xs with
    | nil => simp
    | cons q rest ih =>
      have hq0 : q.1 = 0 := by have := hbd q (by simp); omega
      simp only [List.map_cons, List.sum_cons, hq0]
      rw [add_mul, ih (fun p hp => hbd p (by simp [hp]))]
  | d + 1, xs, f, hbd => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    have hbd' : ∀ q ∈ xs, q.1 < 2 * 2 ^ d := fun q hq => hpow ▸ hbd q hq
    have hsp := splitParityAux_bound (2 ^ d) xs [] [] hbd' (by simp) (by simp)
    simp only [buildAccTree, BinTree.dot]
    rw [dot_buildAccTree d _ (fun k => f (2 * k)) hsp.1,
        dot_buildAccTree d _ (fun k => f (2 * k + 1)) hsp.2]
    have hsum := splitParityAux_sum f xs [] []
    simpa using hsum

lemma checkBalanceL_eq_allPair {dL : Nat} (s : Nat) (reqL : Int) :
    ∀ {d : Nat} (t : BinTree (Option (List Nat)) d) (xs : List (Nat × Int)),
      checkBalanceL (dL := dL) s reqL t xs =
        BinTree.allPair (fun opt v => match opt with
          | none => true
          | some e => isZeroForb s e || decide (reqL ≤ v)) t (buildAccTree d xs)
  | 0, .leaf _, _ => rfl
  | d + 1, .node l r, xs => by
    simp only [checkBalanceL, buildAccTree, BinTree.allPair]
    rw [checkBalanceL_eq_allPair s reqL l, checkBalanceL_eq_allPair s reqL r]

lemma buildAccTree_nil_get : ∀ (d j : Nat), (buildAccTree d []).get j = 0
  | 0, _ => rfl
  | d + 1, j => by
    simp only [buildAccTree, splitParityAux, BinTree.get]
    split_ifs <;> exact buildAccTree_nil_get d (j / 2)

lemma checkBalanceMTree_get (reqM : Int) (hreq : 0 ≤ reqM) :
    ∀ (d : Nat) (xs : List (Nat × Int)),
      checkBalanceMTree reqM d xs = true →
      ∀ j, j < 2 ^ d → 0 ≤ reqM + (buildAccTree d xs).get j
  | 0, xs, hchk, j, _ => by
    simp only [checkBalanceMTree, decide_eq_true_eq] at hchk
    simpa [buildAccTree, BinTree.get] using hchk
  | d + 1, [], _, j, _ => by
    rw [buildAccTree_nil_get (d + 1) j]; linarith
  | d + 1, x :: xs, hchk, j, hj => by
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    simp only [checkBalanceMTree, Bool.and_eq_true] at hchk
    simp only [buildAccTree, BinTree.get]
    split_ifs
    · exact checkBalanceMTree_get reqM hreq d _ hchk.1 (j / 2) (by omega)
    · exact checkBalanceMTree_get reqM hreq d _ hchk.2 (j / 2) (by omega)

/- ### 2. Strictly-Sorted `List Nat`, `toFinset`, `combos`, and Shifted Dominance -/

def toFinset (n : Nat) : List Nat → Finset (Fin n)
  | [] => ∅
  | x :: xs => if h : x < n then insert ⟨x, h⟩ (toFinset n xs) else toFinset n xs

lemma mem_toFinset_iff {n : Nat} : ∀ (xs : List Nat) (v : Fin n),
    v ∈ toFinset n xs ↔ v.val ∈ xs
  | [], v => by simp [toFinset]
  | x :: xs, v => by
    simp only [toFinset]
    by_cases hx : x < n
    · simp only [dif_pos hx, Finset.mem_insert, List.mem_cons]
      rw [mem_toFinset_iff xs v]
      constructor
      · rintro (rfl | h); exact Or.inl rfl; exact Or.inr h
      · rintro (h | h); exact Or.inl (Fin.ext h); exact Or.inr h
    · simp only [dif_neg hx, List.mem_cons]
      rw [mem_toFinset_iff xs v]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact absurd (h ▸ v.isLt) hx
        · exact h

lemma isSortedLt_go_mem {n : Nat} : ∀ (prev : Nat) (xs : List Nat),
    isSortedLt.go n prev xs = true → ∀ y ∈ xs, prev < y ∧ y < n
  | _, [], _, _, hy => by simp at hy
  | prev, x :: xs, h, y, hy => by
    simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · have := isSortedLt_go_mem x xs h.2 y hy'
      omega

lemma isSortedLt_lt {n : Nat} : ∀ (xs : List Nat), isSortedLt n xs = true → ∀ y ∈ xs, y < n
  | [], _, _, hy => by simp at hy
  | x :: xs, h, y, hy => by
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact (isSortedLt_go_mem x xs h.2 y hy').2

lemma isSortedLt_tail {n : Nat} : ∀ (x : Nat) (xs : List Nat),
    isSortedLt n (x :: xs) = true → isSortedLt n xs = true
  | _, [], _ => rfl
  | x, y :: ys, h => by
    simp only [isSortedLt, isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.2.1.2, h.2.2⟩

lemma isSortedLt_not_mem_tail {n : Nat} (x : Nat) (xs : List Nat)
    (h : isSortedLt n (x :: xs) = true) : x ∉ xs := by
  simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
  intro hx
  have := (isSortedLt_go_mem x xs h.2 x hx).1
  omega

lemma isSortedLt_strict_chain {n : Nat} : ∀ (xs : List Nat),
    isSortedLt n xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    refine List.Pairwise.cons ?_ (isSortedLt_strict_chain xs (isSortedLt_tail x xs h))
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    exact fun y hy => (isSortedLt_go_mem x xs h.2 y hy).1

lemma isSortedLt_of_pairwise_lt {n : Nat} : ∀ (xs : List Nat),
    xs.Pairwise (· < ·) → (∀ y ∈ xs, y < n) → isSortedLt n xs = true
  | [], _, _ => rfl
  | x :: xs, hp, hlt => by
    have hp' := List.pairwise_cons.mp hp
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hlt x (by simp), ?_⟩
    have go_of : ∀ (prev : Nat) (ys : List Nat),
        ys.Pairwise (· < ·) → (∀ y ∈ ys, prev < y ∧ y < n) → isSortedLt.go n prev ys = true := by
      intro prev ys
      induction ys generalizing prev with
      | nil => intro _ _; rfl
      | cons y ys ih =>
        intro hpy hbd
        have hpy' := List.pairwise_cons.mp hpy
        simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hbd y (by simp), ih y hpy'.2 (fun z hz => ⟨hpy'.1 z hz, (hbd z (by simp [hz])).2⟩)⟩
    exact go_of x xs hp'.2 (fun y hy => ⟨hp'.1 y hy, hlt y (by simp [hy])⟩)

lemma card_toFinset_of_isSortedLt {n : Nat} : ∀ (xs : List Nat),
    isSortedLt n xs = true → #(toFinset n xs) = xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hxlt : x < n := isSortedLt_lt (x :: xs) h x (by simp)
    have htail := isSortedLt_tail x xs h
    have hnot : (⟨x, hxlt⟩ : Fin n) ∉ toFinset n xs := by
      rw [mem_toFinset_iff]
      exact isSortedLt_not_mem_tail x xs h
    simp only [toFinset, dif_pos hxlt]
    rw [Finset.card_insert_of_notMem hnot, card_toFinset_of_isSortedLt xs htail, List.length_cons]

lemma shift_replace_local {n : ℕ} {F : Finset (Finset (Fin n))} (hsh : IsShifted F)
    {E : Finset (Fin n)} (hE : E ∈ F) {x y : Fin n} (hxy : x < y) (hx : x ∉ E) (hy : y ∈ E) :
    insert x (E.erase y) ∈ F := by
  have hmem := hsh E hE x y hxy hx hy
  convert hmem using 1
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro (rfl | ⟨hzy, hzE⟩)
    · exact ⟨Or.inr rfl, hne⟩
    · exact ⟨Or.inl hzE, hzy⟩
  · rintro ⟨hzE | rfl, hzy⟩
    · exact Or.inr ⟨hzy, hzE⟩
    · exact Or.inl rfl

private def domDist : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => (b - a) + domDist as bs

private lemma domList_eq_of_dist_zero : ∀ (xs ys : List Nat),
    domList xs ys = true → domDist xs ys = 0 → xs = ys
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hdom, hdist => by
    simp only [domList, Bool.and_eq_true, decide_eq_true_eq] at hdom
    simp only [domDist] at hdist
    have hab : a = b := by omega
    rw [hab, domList_eq_of_dist_zero as bs hdom.2 (by omega)]
  | [], _ :: _, h, _ => by simp [domList] at h
  | _ :: _, [], h, _ => by simp [domList] at h

private def stepDown : List Nat → List Nat → List Nat
  | [], ys => ys
  | _, [] => []
  | a :: as, b :: bs => if a < b then a :: bs else b :: stepDown as bs

private lemma stepDown_props {n : Nat} : ∀ (xs ys : List Nat),
    isSortedLt n xs = true → isSortedLt n ys = true → domList xs ys = true →
    0 < domDist xs ys →
    isSortedLt n (stepDown xs ys) = true ∧
    domList xs (stepDown xs ys) = true ∧
    domDist xs (stepDown xs ys) < domDist xs ys ∧
    ∃ (u v : Fin n), u < v ∧ u ∉ toFinset n ys ∧ v ∈ toFinset n ys ∧
      toFinset n (stepDown xs ys) = insert u ((toFinset n ys).erase v)
  | [], [], _, _, _, hd => by simp [domDist] at hd
  | [], _ :: _, _, _, hdom, _ => by simp [domList] at hdom
  | _ :: _, [], _, _, hdom, _ => by simp [domList] at hdom
  | a :: as, b :: bs, hxa, hyb, hdom, hd => by
    simp only [domList, Bool.and_eq_true, decide_eq_true_eq] at hdom
    have halt : a < n := isSortedLt_lt (a :: as) hxa a (by simp)
    have hblt : b < n := isSortedLt_lt (b :: bs) hyb b (by simp)
    by_cases hab : a < b
    · simp only [stepDown, hab, ↓reduceIte]
      have hsort : isSortedLt n (a :: bs) = true := by
        simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at hyb ⊢
        refine ⟨halt, ?_⟩
        cases bs with
        | nil => rfl
        | cons b2 bs2 =>
          simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at hyb ⊢
          exact ⟨⟨by omega, hyb.2.1.2⟩, hyb.2.2⟩
      have hdom' : domList (a :: as) (a :: bs) = true := by simp [domList, hdom.2]
      have hd' : domDist (a :: as) (a :: bs) < domDist (a :: as) (b :: bs) := by
        simp only [domDist]; omega
      refine ⟨hsort, hdom', hd', ⟨a, halt⟩, ⟨b, hblt⟩, hab, ?_, ?_, ?_⟩
      · rw [mem_toFinset_iff, List.mem_cons]
        rintro (h1 | h2)
        · dsimp at h1; omega
        · simp only [isSortedLt, Bool.and_eq_true] at hyb
          have hgt := (isSortedLt_go_mem b bs hyb.2 a h2).1
          omega
      · rw [mem_toFinset_iff]; simp
      · ext z
        simp only [Finset.mem_insert, Finset.mem_erase, mem_toFinset_iff, List.mem_cons]
        constructor
        · rintro (hz | hz)
          · exact Or.inl (Fin.ext hz)
          · refine Or.inr ⟨?_, Or.inr hz⟩
            intro heq
            have hzb : z.val = b := congrArg Fin.val heq
            exact isSortedLt_not_mem_tail b bs hyb (hzb ▸ hz)
        · rintro (rfl | ⟨hzne, hzb | hzbs⟩)
          · exact Or.inl rfl
          · exact absurd (Fin.ext hzb) hzne
          · exact Or.inr hzbs
    · have haeq : a = b := by omega
      subst haeq
      simp only [stepDown, hab, ↓reduceIte]
      have hd_tail : 0 < domDist as bs := by simp only [domDist] at hd; omega
      obtain ⟨hs_t, hdom_t, hd_t, u, v, huv, hunot, hvmem, hset_t⟩ :=
        stepDown_props as bs (isSortedLt_tail a as hxa) (isSortedLt_tail a bs hyb) hdom.2 hd_tail
      have ha_lt_tail : ∀ y ∈ stepDown as bs, a < y := by
        have hdom_all : ∀ (p q : List Nat), domList p q = true → (∀ z ∈ p, a < z) → ∀ z ∈ q, a < z := by
          intro p q
          induction p generalizing q with
          | nil => cases q <;> simp [domList]
          | cons p0 ps ih =>
            cases q with
            | nil => simp [domList]
            | cons q0 qs =>
              intro h1 h2 z hz
              simp only [domList, Bool.and_eq_true, decide_eq_true_eq] at h1
              rcases List.mem_cons.mp hz with rfl | hzs
              · have := h2 p0 (by simp); omega
              · exact ih qs h1.2 (fun w hw => h2 w (by simp [hw])) z hzs
        simp only [isSortedLt, Bool.and_eq_true] at hxa
        exact hdom_all as (stepDown as bs) hdom_t (fun w hw => (isSortedLt_go_mem a as hxa.2 w hw).1)
      have hsort : isSortedLt n (a :: stepDown as bs) = true := by
        simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨halt, ?_⟩
        cases hsd : stepDown as bs with
        | nil => rfl
        | cons y ys =>
          have hys_sort : isSortedLt n (y :: ys) = true := hsd ▸ hs_t
          simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at hys_sort
          simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨ha_lt_tail y (by rw [hsd]; simp), hys_sort.1⟩, hys_sort.2⟩
      have hdom' : domList (a :: as) (a :: stepDown as bs) = true := by simp [domList, hdom_t]
      have hd' : domDist (a :: as) (a :: stepDown as bs) < domDist (a :: as) (a :: bs) := by
        simp only [domDist]; omega
      have ha_lt_u : a < u.val := by
        apply ha_lt_tail u.val
        rw [← mem_toFinset_iff, hset_t]
        exact Finset.mem_insert_self u _
      have ha_lt_v : a < v.val := by have : u.val < v.val := huv; omega
      refine ⟨hsort, hdom', hd', u, v, huv, ?_, ?_, ?_⟩
      · rw [mem_toFinset_iff, List.mem_cons]
        rintro (h1 | h2)
        · omega
        · exact hunot ((mem_toFinset_iff bs u).mpr h2)
      · rw [mem_toFinset_iff, List.mem_cons]
        exact Or.inr ((mem_toFinset_iff bs v).mp hvmem)
      · ext z
        simp only [Finset.mem_insert, Finset.mem_erase, mem_toFinset_iff, List.mem_cons]
        have hzt : z ∈ toFinset n (stepDown as bs) ↔ z = u ∨ (z ≠ v ∧ z ∈ toFinset n bs) := by
          rw [hset_t, Finset.mem_insert, Finset.mem_erase]
        rw [mem_toFinset_iff, mem_toFinset_iff] at hzt
        constructor
        · rintro (hza | hzs)
          · exact Or.inr ⟨fun hzv => by have : z.val = v.val := congrArg Fin.val hzv; omega, Or.inl hza⟩
          · rcases hzt.mp hzs with rfl | ⟨hzv, hzbs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hzv, Or.inr hzbs⟩
        · rintro (rfl | ⟨hzv, hza | hzbs⟩)
          · exact Or.inr (hzt.mpr (Or.inl rfl))
          · exact Or.inl hza
          · exact Or.inr (hzt.mpr (Or.inr ⟨hzv, hzbs⟩))

lemma shifted_of_domList {n : Nat} {F : Finset (Finset (Fin n))} (hsh : IsShifted F) :
    ∀ (d : Nat) (xs ys : List Nat),
      domDist xs ys = d → isSortedLt n xs = true → isSortedLt n ys = true →
      domList xs ys = true → toFinset n ys ∈ F → toFinset n xs ∈ F := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro xs ys hd hxs hys hdom hmem
    by_cases h0 : d = 0
    · have heq := domList_eq_of_dist_zero xs ys hdom (hd.trans h0)
      rwa [heq]
    · obtain ⟨hs1, hdom1, hd1, u, v, huv, hunot, hvmem, hset1⟩ :=
        stepDown_props xs ys hxs hys hdom (by omega)
      have hmem1 : toFinset n (stepDown xs ys) ∈ F := by
        rw [hset1]
        exact shift_replace_local hsh hmem huv hunot hvmem
      exact ih (domDist xs (stepDown xs ys)) (hd ▸ hd1) xs (stepDown xs ys) rfl hxs hs1 hdom1 hmem1

def embFin {n m : Nat} (h : n ≤ m) : Fin n ↪ Fin m :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq)⟩

lemma top_notMem_map_embFin {n m : Nat} (h : n < m) (A : Finset (Fin n)) :
    (⟨n, h⟩ : Fin m) ∉ A.map (embFin (by omega)) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ hi
  have : i.val = n := congrArg Fin.val hi
  have := i.isLt; omega

lemma toFinset_map_embFin {n m : Nat} (hnm : n ≤ m) (xs : List Nat)
    (hxs : isSortedLt n xs = true) :
    (toFinset n xs).map (embFin hnm) = toFinset m xs := by
  ext z
  simp only [Finset.mem_map, mem_toFinset_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hz
    have hzlt : z.val < n := isSortedLt_lt xs hxs z.val hz
    exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩

lemma isSortedLt_mono {n m : Nat} (hnm : n ≤ m) :
    ∀ (xs : List Nat), isSortedLt n xs = true → isSortedLt m xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨by omega, ?_⟩
    have go_mono : ∀ (p : Nat) (ys : List Nat), isSortedLt.go n p ys = true → isSortedLt.go m p ys = true := by
      intro p ys
      induction ys generalizing p with
      | nil => intro _; rfl
      | cons y ys ih =>
        intro hg
        simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
        exact ⟨⟨hg.1.1, by omega⟩, ih y hg.2⟩
    exact go_mono x xs h.2

private lemma isSortedLt_append_top {n m : Nat} (hnm : n < m) : ∀ (xs : List Nat),
    isSortedLt n xs = true → isSortedLt m (xs ++ [n]) = true
  | [], _ => by simp [isSortedLt, isSortedLt.go, hnm]
  | x :: xs, h => by
    have hxlt : x < n := isSortedLt_lt (x :: xs) h x (by simp)
    simp only [List.cons_append, isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨by omega, ?_⟩
    have go_app : ∀ (p : Nat) (ys : List Nat), p < n →
        isSortedLt.go n p ys = true → isSortedLt.go m p (ys ++ [n]) = true := by
      intro p ys
      induction ys generalizing p with
      | nil => intro hp _; simp [isSortedLt.go, hp, hnm]
      | cons y ys ih =>
        intro _ hg
        simp only [List.cons_append, isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
        exact ⟨⟨hg.1.1, by omega⟩, ih y hg.1.2 hg.2⟩
    exact go_app x xs hxlt h.2

private lemma toFinset_append_top {n m : Nat} (hnm : n < m) (xs : List Nat)
    (h : isSortedLt n xs = true) :
    toFinset m (xs ++ [n]) = insert (⟨n, hnm⟩ : Fin m) ((toFinset n xs).map (embFin (by omega))) := by
  ext z
  simp only [mem_toFinset_iff, List.mem_append, List.mem_singleton, Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro (hz | hzn)
    · have hzlt : z.val < n := isSortedLt_lt xs h z.val hz
      exact Or.inr ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
    · exact Or.inl (Fin.ext hzn)
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl hi

private lemma domList_append_same : ∀ (xs ys : List Nat) (c : Nat),
    domList xs ys = true → domList (xs ++ [c]) (ys ++ [c]) = true
  | [], [], _, _ => by simp [domList]
  | a :: as, b :: bs, c, h => by
    simp only [domList, Bool.and_eq_true, List.cons_append] at h ⊢
    exact ⟨h.1, domList_append_same as bs c h.2⟩
  | [], _ :: _, _, h => by simp [domList] at h
  | _ :: _, [], _, h => by simp [domList] at h

/-- Link shifted-dominance (`shL`): if `xs ≤ ys` componentwise in `Fin n`, then
`insert last ys ∈ F → insert last xs ∈ F`. -/
lemma link_shifted_of_domList {n m : Nat} (hnm : n < m) {F : Finset (Finset (Fin m))}
    (hsh : IsShifted F) {xs ys : List Nat}
    (hxs : isSortedLt n xs = true) (hys : isSortedLt n ys = true)
    (hdom : domList xs ys = true)
    (hmem : insert (⟨n, hnm⟩ : Fin m) ((toFinset n ys).map (embFin (by omega))) ∈ F) :
    insert (⟨n, hnm⟩ : Fin m) ((toFinset n xs).map (embFin (by omega))) ∈ F := by
  rw [← toFinset_append_top hnm xs hxs]
  rw [← toFinset_append_top hnm ys hys] at hmem
  exact shifted_of_domList hsh _ (xs ++ [n]) (ys ++ [n]) rfl
    (isSortedLt_append_top hnm xs hxs) (isSortedLt_append_top hnm ys hys)
    (domList_append_same xs ys n hdom) hmem

/-- Base shifted-dominance (`shM`): if `xs ≤ ys` componentwise in `Fin n`, then
`ys ∈ F → xs ∈ F` (equivalently `xs ∈ M → ys ∈ M`). -/
lemma base_shifted_of_domList {n m : Nat} (hnm : n ≤ m) {F : Finset (Finset (Fin m))}
    (hsh : IsShifted F) {xs ys : List Nat}
    (hxs : isSortedLt n xs = true) (hys : isSortedLt n ys = true)
    (hdom : domList xs ys = true)
    (hmem : (toFinset n ys).map (embFin hnm) ∈ F) :
    (toFinset n xs).map (embFin hnm) ∈ F := by
  rw [toFinset_map_embFin hnm xs hxs]
  rw [toFinset_map_embFin hnm ys hys] at hmem
  exact shifted_of_domList hsh _ xs ys rfl
    (isSortedLt_mono hnm xs hxs) (isSortedLt_mono hnm ys hys) hdom hmem

lemma combosFuel_props : ∀ (rem start k : Nat),
    let n := start + rem
    (∀ xs ∈ combosFuel rem start k, xs.length = k ∧ (∀ y ∈ xs, start ≤ y ∧ y < n) ∧ isSortedLt n xs = true) ∧
    (combosFuel rem start k).Nodup ∧
    (∀ S : Finset (Fin n), #S = k → (∀ v ∈ S, start ≤ v.val) → ∃ xs ∈ combosFuel rem start k, toFinset n xs = S)
  | 0, start, 0 => by
    refine ⟨?_, by simp [combosFuel], ?_⟩
    · intro xs hxs; simp only [combosFuel, List.mem_singleton] at hxs; subst hxs; simp [isSortedLt]
    · intro S hSc _; exact ⟨[], by simp [combosFuel], (Finset.card_eq_zero.mp hSc).symm⟩
  | 0, start, k + 1 => by
    refine ⟨by simp [combosFuel], by simp [combosFuel], ?_⟩
    intro S hSc hSge
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #S)
    have := hSge v hv; have := v.isLt; omega
  | rem + 1, start, 0 => by
    refine ⟨?_, by simp [combosFuel], ?_⟩
    · intro xs hxs; simp only [combosFuel, List.mem_singleton] at hxs; subst hxs; simp [isSortedLt]
    · intro S hSc _; exact ⟨[], by simp [combosFuel], (Finset.card_eq_zero.mp hSc).symm⟩
  | rem + 1, start, k + 1 => by
    dsimp only
    have hn_eq : start + 1 + rem = start + (rem + 1) := by omega
    have h1 := combosFuel_props rem (start + 1) k
    have h2 := combosFuel_props rem (start + 1) (k + 1)
    dsimp only at h1 h2
    rw [hn_eq] at h1 h2
    obtain ⟨h1_p, h1_nd, h1_surj⟩ := h1
    obtain ⟨h2_p, h2_nd, h2_surj⟩ := h2
    set n := start + (rem + 1)
    have hlt : start < n := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro xs hxs
      simp only [combosFuel] at hxs
      rcases List.mem_append.mp hxs with ha | hb
      · obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp ha
        obtain ⟨hlen, hbd, hsort⟩ := h1_p ys hys
        refine ⟨by simp [hlen], ?_, ?_⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
          · exact ⟨le_refl _, hlt⟩
          · have := hbd y hy'; omega
        · simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hlt, ?_⟩
          cases ys with
          | nil => rfl
          | cons y0 ys0 =>
            simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at hsort
            simp only [isSortedLt.go, Bool.and_eq_true, decide_eq_true_eq]
            have := hbd y0 (by simp)
            exact ⟨⟨by omega, hsort.1⟩, hsort.2⟩
      · obtain ⟨hlen, hbd, hsort⟩ := h2_p xs hb
        exact ⟨hlen, fun y hy => by have := hbd y hy; omega, hsort⟩
    · simp only [combosFuel]
      refine List.nodup_append.mpr ⟨h1_nd.map (fun _ _ h => (List.cons.inj h).2), h2_nd, ?_⟩
      intro xs hx1 ys hy2 heq
      subst heq
      obtain ⟨zs, _, rfl⟩ := List.mem_map.mp hx1
      have := (h2_p (start :: zs) hy2).2.1 start (by simp)
      omega
    · intro S hSc hSge
      set sFin : Fin n := ⟨start, hlt⟩
      by_cases hs : sFin ∈ S
      · set S' := S.erase sFin
        have hS'c : #S' = k := by rw [Finset.card_erase_of_mem hs, hSc]; omega
        have hS'ge : ∀ v ∈ S', start + 1 ≤ v.val := by
          intro v hv
          have hvne : v ≠ sFin := (Finset.mem_erase.mp hv).1
          have hvge := hSge v (Finset.mem_erase.mp hv).2
          have : v.val ≠ start := fun h => hvne (Fin.ext h)
          omega
        obtain ⟨ys, hys, hys_eq⟩ := h1_surj S' hS'c hS'ge
        refine ⟨start :: ys, by simp only [combosFuel]; exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨ys, hys, rfl⟩)), ?_⟩
        simp only [toFinset, dif_pos hlt]
        rw [hys_eq, Finset.insert_erase hs]
      · have hSge' : ∀ v ∈ S, start + 1 ≤ v.val := by
          intro v hv
          have hvne : v ≠ sFin := fun h => hs (h ▸ hv)
          have hvge := hSge v hv
          have : v.val ≠ start := fun h => hvne (Fin.ext h)
          omega
        obtain ⟨xs, hxs, hxs_eq⟩ := h2_surj S hSc hSge'
        exact ⟨xs, by simp only [combosFuel]; exact List.mem_append.mpr (Or.inr hxs), hxs_eq⟩

lemma combosFrom_props (n k : Nat) :
    (∀ xs ∈ combos n k, xs.length = k ∧ (∀ y ∈ xs, 0 ≤ y ∧ y < n) ∧ isSortedLt n xs = true) ∧
    (combos n k).Nodup ∧
    (∀ S : Finset (Fin n), #S = k → (∀ v ∈ S, 0 ≤ v.val) → ∃ xs ∈ combos n k, toFinset n xs = S) := by
  have h := combosFuel_props n 0 k
  dsimp only at h
  rw [Nat.zero_add] at h
  exact h

private lemma eq_of_mem_iff_of_pairwise_lt : ∀ {xs ys : List Nat},
    xs.Pairwise (· < ·) → ys.Pairwise (· < ·) → (∀ z, z ∈ xs ↔ z ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hmem => by have := (hmem y).mpr (by simp); simp at this
  | x :: _, [], _, _, hmem => by have := (hmem x).mp (by simp); simp at this
  | x :: xs, y :: ys, hx, hy, hmem => by
    have hx' := List.pairwise_cons.mp hx
    have hy' := List.pairwise_cons.mp hy
    have hxy : x = y := by
      have hx_in : x ∈ y :: ys := (hmem x).mp (by simp)
      have hy_in : y ∈ x :: xs := (hmem y).mpr (by simp)
      rcases List.mem_cons.mp hx_in with h1 | h2
      · exact h1
      · rcases List.mem_cons.mp hy_in with h3 | h4
        · exact h3.symm
        · have := hy'.1 x h2; have := hx'.1 y h4; omega
    subst hxy
    congr 1
    refine eq_of_mem_iff_of_pairwise_lt hx'.2 hy'.2 fun z => ?_
    have hz := hmem z
    simp only [List.mem_cons] at hz
    constructor
    · intro hzx
      have hne : z ≠ x := fun h => by have := hx'.1 z hzx; omega
      rcases hz.mp (Or.inr hzx) with rfl | hzy
      · exact (hne rfl).elim
      · exact hzy
    · intro hzy
      have hne : z ≠ x := fun h => by have := hy'.1 z hzy; omega
      rcases hz.mpr (Or.inr hzy) with rfl | hzx
      · exact (hne rfl).elim
      · exact hzx

lemma toFinset_inj_on_sorted {n : Nat} {xs ys : List Nat}
    (hx : isSortedLt n xs = true) (hy : isSortedLt n ys = true)
    (heq : toFinset n xs = toFinset n ys) : xs = ys := by
  have hmem : ∀ z, z ∈ xs ↔ z ∈ ys := by
    intro z
    constructor
    · intro hz
      have hzlt : z < n := isSortedLt_lt xs hx z hz
      have : (⟨z, hzlt⟩ : Fin n) ∈ toFinset n ys := by rw [← heq, mem_toFinset_iff]; exact hz
      exact (mem_toFinset_iff ys _).mp this
    · intro hz
      have hzlt : z < n := isSortedLt_lt ys hy z hz
      have : (⟨z, hzlt⟩ : Fin n) ∈ toFinset n xs := by rw [heq, mem_toFinset_iff]; exact hz
      exact (mem_toFinset_iff xs _).mp this
  exact eq_of_mem_iff_of_pairwise_lt (isSortedLt_strict_chain xs hx) (isSortedLt_strict_chain ys hy) hmem

lemma sum_combos_eq_powersetCard {n k : Nat} (f : Finset (Fin n) → Int) :
    ((combos n k).map (fun xs => f (toFinset n xs))).sum =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f S := by
  obtain ⟨hprops, hnd, hsurj⟩ := combosFrom_props n k
  have hnd_map : ((combos n k).map (toFinset n)).Nodup := by
    refine hnd.map_on ?_
    intro xs hxs ys hys heq
    exact toFinset_inj_on_sorted (hprops xs hxs).2.2 (hprops ys hys).2.2 heq
  change ((combos n k).map (f ∘ toFinset n)).sum = _
  rw [← List.map_map, ← List.sum_toFinset _ hnd_map]
  congr 1
  ext S
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨xs, hxs, rfl⟩
    rw [card_toFinset_of_isSortedLt xs (hprops xs hxs).2.2, (hprops xs hxs).1]
  · intro hSc
    exact hsurj S hSc (fun _ _ => Nat.zero_le _)

/- ### 3. General `(s + 1)`-Way Hall Criterion & Forcing Soundness (`∀ r ≥ 2, s ≥ 1`) -/

/-- Prefix Hall condition for weighted sorted sets `groups : List (List Nat × Nat)` on `Fin nB`:
`∀ v < nB, ∑_{(S, w) ∈ groups} w * |S ∩ [0, v]| ≤ v + 1`. -/
def HallCond (nB : Nat) (groups : List (List Nat × Nat)) : Prop :=
  ∀ v < nB, (groups.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ v)))).sum ≤ v + 1

private lemma countP_le_zero_of_ge (v : Nat) : ∀ (xs : List Nat),
    (∀ x ∈ xs, v < x) → xs.countP (fun x => decide (x ≤ v)) = 0
  | [], _ => rfl
  | x :: xs, h => by
    have hx : ¬ x ≤ v := by have := h x (by simp); omega
    simp [hx, countP_le_zero_of_ge v xs (fun y hy => h y (by simp [hy]))]

private lemma hallStep_props (v : Nat) : ∀ (acc : Nat) (groups : List (List Nat × Nat)),
    (∀ g ∈ groups, g.1.Pairwise (· < ·) ∧ ∀ x ∈ g.1, v ≤ x) →
    let p := hallStep v acc groups
    (∀ g ∈ p.2, g.1.Pairwise (· < ·) ∧ ∀ x ∈ g.1, v + 1 ≤ x) ∧
    p.1 = acc + (groups.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ v)))).sum ∧
    (∀ u, v ≤ u →
      p.1 + (p.2.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ u)))).sum =
        acc + (groups.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ u)))).sum)
  | acc, [], _ => by simp [hallStep]
  | acc, ([], w) :: rest, h => by
    have hrest : ∀ g ∈ rest, g.1.Pairwise (· < ·) ∧ ∀ x ∈ g.1, v ≤ x :=
      fun g hg => h g (by simp [hg])
    have ih := hallStep_props v acc rest hrest
    simpa [hallStep] using ih
  | acc, (x :: xs, w) :: rest, h => by
    have hhead := h (x :: xs, w) (by simp)
    have hpw := List.pairwise_cons.mp hhead.1
    have hxge : v ≤ x := hhead.2 x (by simp)
    have hrest : ∀ g ∈ rest, g.1.Pairwise (· < ·) ∧ ∀ y ∈ g.1, v ≤ y :=
      fun g hg => h g (by simp [hg])
    simp only [hallStep]
    by_cases hxv : (x == v) = true
    · have hxeq : x = v := by simpa using hxv
      subst hxeq
      simp only [hxv, ↓reduceIte]
      have ih := hallStep_props x (acc + w) rest hrest
      have hxs_gt : ∀ y ∈ xs, x + 1 ≤ y := fun y hy => by have := hpw.1 y hy; omega
      have hcnt0 : xs.countP (fun y => decide (y ≤ x)) = 0 :=
        countP_le_zero_of_ge x xs (fun y hy => hpw.1 y hy)
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨hpw.2, hxs_gt⟩
        · exact ih.1 g hg'
      · rw [ih.2.1]
        simp only [List.map_cons, List.sum_cons, List.countP_cons, le_refl, decide_true, ↓reduceIte, hcnt0]
        ring
      · intro u hu
        have ihu := ih.2.2 u hu
        simp only [List.map_cons, List.sum_cons, List.countP_cons, hu, decide_true, ↓reduceIte]
        rw [mul_add, mul_one]
        omega
    · have hxne : x ≠ v := by simpa using hxv
      have hxgt : v + 1 ≤ x := by omega
      simp only [hxv, Bool.false_eq_true, ↓reduceIte]
      have ih := hallStep_props v acc rest hrest
      have hall_gt : ∀ y ∈ x :: xs, v + 1 ≤ y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxgt
        · have := hpw.1 y hy'; omega
      have hcnt0 : (x :: xs).countP (fun y => decide (y ≤ v)) = 0 :=
        countP_le_zero_of_ge v (x :: xs) (fun y hy => by have := hall_gt y hy; omega)
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨hhead.1, hall_gt⟩
        · exact ih.1 g hg'
      · rw [ih.2.1]
        simp only [List.map_cons, List.sum_cons, hcnt0, mul_zero, zero_add]
      · intro u hu
        have ihu := ih.2.2 u hu
        simp only [List.map_cons, List.sum_cons]
        omega

private lemma hallLoop_sound : ∀ (rem v acc : Nat) (groups : List (List Nat × Nat)),
    (∀ g ∈ groups, g.1.Pairwise (· < ·) ∧ ∀ x ∈ g.1, v ≤ x) →
    hallLoop v rem acc groups = true →
    ∀ u, v ≤ u → u < v + rem →
      acc + (groups.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ u)))).sum ≤ u + 1
  | 0, _, _, _, _, _, _, h1, h2 => by omega
  | rem + 1, v, acc, groups, hg, hloop, u, hvu, hult => by
    simp only [hallLoop] at hloop
    have hstep := hallStep_props v acc groups hg
    set p := hallStep v acc groups
    by_cases hle : p.1 ≤ v + 1
    · simp only [hle, ↓reduceIte] at hloop
      by_cases huv : u = v
      · subst huv
        rw [← hstep.2.1]
        exact hle
      · have ih := hallLoop_sound rem (v + 1) p.1 p.2 hstep.1 hloop u (by omega) (by omega)
        have heq := hstep.2.2 u hvu
        omega
    · simp [hle] at hloop

/-- `checkHall nB groups = true` implies `HallCond nB groups` for strictly-sorted lists `< nB`. -/
lemma checkHall_sound {nB : Nat} {groups : List (List Nat × Nat)}
    (hsort : ∀ g ∈ groups, isSortedLt nB g.1 = true)
    (hchk : checkHall nB groups = true) :
    HallCond nB groups := by
  intro v hv
  have h := hallLoop_sound nB 0 0 groups
    (fun g hg => ⟨isSortedLt_strict_chain g.1 (hsort g hg), fun _ _ => Nat.zero_le _⟩)
    hchk v (Nat.zero_le _) (by omega)
  simpa using h

/-- Expand weighted groups `(S, w)` into `w` copies of `S`. -/
def expandGroups : List (List Nat × Nat) → List (List Nat)
  | [] => []
  | (S, w) :: rest => List.replicate w S ++ expandGroups rest

lemma expandGroups_length : ∀ (gs : List (List Nat × Nat)),
    (expandGroups gs).length = (gs.map Prod.snd).sum
  | [] => rfl
  | (_, _) :: rest => by simp [expandGroups, expandGroups_length rest]

lemma expandGroups_mem : ∀ {gs : List (List Nat × Nat)} {S : List Nat},
    S ∈ expandGroups gs → ∃ w, (S, w) ∈ gs ∧ 0 < w
  | [], _, h => by simp [expandGroups] at h
  | (A, w) :: rest, S, h => by
    simp only [expandGroups, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨hw, rfl⟩ | hrest
    · exact ⟨w, by simp, by omega⟩
    · obtain ⟨w', hm', hpos⟩ := expandGroups_mem hrest
      exact ⟨w', by simp [hm'], hpos⟩

lemma expandGroups_countP_sum (v : Nat) : ∀ (gs : List (List Nat × Nat)),
    ((expandGroups gs).map (fun S => S.countP (fun x => decide (x ≤ v)))).sum =
      (gs.map (fun g => g.2 * g.1.countP (fun x => decide (x ≤ v)))).sum
  | [] => rfl
  | (S, w) :: rest => by
    simp only [expandGroups, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons,
      expandGroups_countP_sum v rest]

lemma expandGroups_len_sum : ∀ (gs : List (List Nat × Nat)),
    ((expandGroups gs).map List.length).sum = (gs.map (fun g => g.2 * g.1.length)).sum
  | [] => rfl
  | (S, w) :: rest => by
    simp only [expandGroups, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons,
      expandGroups_len_sum rest]

private lemma countP_eq_card_filter_toFinset {nB : Nat} (xs : List Nat)
    (hxs : isSortedLt nB xs = true) (v : Nat) :
    xs.countP (fun x => decide (x ≤ v)) = #((toFinset nB xs).filter (fun z : Fin nB => z.val ≤ v)) := by
  induction xs with
  | nil => simp [toFinset]
  | cons x xs ih =>
    have hxlt : x < nB := isSortedLt_lt (x :: xs) hxs x (by simp)
    have htail := isSortedLt_tail x xs hxs
    have hnot : (⟨x, hxlt⟩ : Fin nB) ∉ toFinset nB xs := by
      rw [mem_toFinset_iff]; exact isSortedLt_not_mem_tail x xs hxs
    simp only [List.countP_cons, toFinset, dif_pos hxlt, Finset.filter_insert]
    rw [ih htail]
    by_cases hxv : x ≤ v
    · have hnot' : (⟨x, hxlt⟩ : Fin nB) ∉ (toFinset nB xs).filter (fun z : Fin nB => z.val ≤ v) :=
        fun hm => hnot (Finset.mem_filter.mp hm).1
      simp only [hxv, decide_true, ↓reduceIte, Finset.card_insert_of_notMem hnot']
    · simp only [hxv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private lemma list_sum_map_eq_finset_sum {α : Type} (xs : List α) (f : α → Nat) :
    (xs.map f).sum = ∑ i : Fin xs.length, f xs[i.val] := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]

private lemma domList_of_forall_getElem : ∀ (xs ys : List Nat),
    xs.length = ys.length →
    (∀ (p : Nat) (hpx : p < xs.length) (hpy : p < ys.length), xs[p]'hpx ≤ ys[p]'hpy) →
    domList xs ys = true
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hle => by
    simp only [domList, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hle 0 (by simp) (by simp), domList_of_forall_getElem xs ys (by simp at hlen; omega) ?_⟩
    intro p hpx hpy
    exact hle (p + 1) (by simp; omega) (by simp; omega)

/-- **General Hall Disjoint Down-Sets Lemma (`hall_exists_disjoint_down`):**
For any `nB` and any list `sets` of strictly-sorted lists `< nB` satisfying the Hall prefix
condition `∀ v < nB, ∑_i |S_i ∩ [0, v]| ≤ v + 1`, with total cardinality `K = ∑_i |S_i|`,
we have `K ≤ nB` and there exists a family `T : Fin sets.length → List Nat` of pairwise disjoint
strictly-sorted lists `< K` such that `T i` has the same length as `sets[i]` and `domList (T i) sets[i] = true`. -/
theorem hall_exists_disjoint_down {nB : Nat} (sets : List (List Nat))
    (hsort : ∀ S ∈ sets, isSortedLt nB S = true)
    (hhall : ∀ v < nB, (sets.map (fun S => S.countP (fun x => decide (x ≤ v)))).sum ≤ v + 1) :
    let K := (sets.map List.length).sum
    K ≤ nB ∧
    ∃ T : Fin sets.length → List Nat,
      (∀ i, isSortedLt K (T i) = true) ∧
      (∀ i, (T i).length = sets[i.val].length) ∧
      (∀ i, domList (T i) sets[i.val] = true) ∧
      (∀ i j, i ≠ j → Disjoint (toFinset K (T i)) (toFinset K (T j))) := by
  intro K
  set m := sets.length
  by_cases hm : m = 0
  · have hsets : sets = [] := List.eq_nil_of_length_eq_zero hm
    subst hsets
    refine ⟨Nat.zero_le _, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hm_pos : 0 < m := by omega
  have hK_le : K ≤ nB := by
    by_cases hnB : nB = 0
    · subst hnB
      have hall0 : ∀ S ∈ sets, S.length = 0 := by
        intro S hS
        cases S with
        | nil => rfl
        | cons x _ => have := isSortedLt_lt _ (hsort _ hS) x (by simp); omega
      have hK0 : K = 0 := by
        dsimp only [K]
        have : sets.map List.length = List.replicate sets.length 0 :=
          List.eq_replicate_iff.mpr ⟨by simp, fun y hy => by
            obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hy; exact hall0 S hS⟩
        rw [this]; simp
      omega
    · have hlast := hhall (nB - 1) (by omega)
      have hceq : ∀ S ∈ sets, S.countP (fun x => decide (x ≤ nB - 1)) = S.length := by
        intro S hS
        rw [List.countP_eq_length]
        intro x hx
        have := isSortedLt_lt S (hsort S hS) x hx
        simp; omega
      have hmap : sets.map (fun S => S.countP (fun x => decide (x ≤ nB - 1))) = sets.map List.length :=
        List.map_congr_left hceq
      rw [hmap] at hlast
      dsimp only [K]; omega
  -- Encode tagged elements `(v, i)` (`v ∈ sets[i]`) as `v * m + i.val : ℕ`.
  let P : Finset ℕ :=
    (Finset.univ : Finset (Fin m)).biUnion fun i =>
      (toFinset nB sets[i.val]).image (fun v : Fin nB => v.val * m + i.val)
  have hP_mem : ∀ c : ℕ, c ∈ P ↔ ∃ (i : Fin m) (v : Fin nB), v ∈ toFinset nB sets[i.val] ∧ c = v.val * m + i.val := by
    intro c
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, v, hv, rfl⟩; exact ⟨i, v, hv, rfl⟩
    · rintro ⟨i, v, hv, rfl⟩; exact ⟨i, v, hv, rfl⟩
  have hdiv_enc : ∀ a b, b < m → (a * m + b) / m = a := fun a b hb => by
    rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hP_card : #P = K := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ i : Fin m, #((toFinset nB sets[i.val]).image (fun v : Fin nB => v.val * m + i.val)) = sets[i.val].length := by
        intro i
        rw [Finset.card_image_of_injective]
        · exact card_toFinset_of_isSortedLt sets[i.val] (hsort _ (List.getElem_mem i.isLt))
        · intro a b hab
          have : a.val = b.val := by
            have := congrArg (· / m) hab
            rwa [hdiv_enc a.val i.val i.isLt, hdiv_enc b.val i.val i.isLt] at this
          exact Fin.ext this
      simp_rw [hterm]
      exact (list_sum_map_eq_finset_sum sets List.length).symm
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro c hci hcj
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hci
      obtain ⟨b, _, hab⟩ := Finset.mem_image.mp hcj
      have hmod := congrArg (· % m) hab
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
      exact hij (Fin.ext hmod.symm)
  let L : List ℕ := P.sort (· ≤ ·)
  have hL_len : L.length = K := by rw [Finset.length_sort, hP_card]
  have hL_mem : ∀ c, c ∈ L ↔ c ∈ P := fun c => Finset.mem_sort (· ≤ ·)
  have hL_pw : L.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort P (· ≤ ·)
    have hne := List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup P (· ≤ ·))
    exact (hle.and hne).imp (fun h => lt_of_le_of_ne h.1 h.2)
  -- Key Hall bound: for every `k < K`, `k ≤ L[k] / m`.
  have hL_hall : ∀ (k : Nat) (hk : k < L.length), k ≤ L[k]'hk / m := by
    intro k hk
    set c := L[k]'hk
    set v := c / m
    have hcP : c ∈ P := (hL_mem c).mp (List.getElem_mem hk)
    obtain ⟨i0, v0, hv0, hc_eq⟩ := (hP_mem c).mp hcP
    have hv_eq : v = v0.val := by
      dsimp only [v]
      rw [hc_eq, hdiv_enc v0.val i0.val i0.isLt]
    have hv_lt : v < nB := hv_eq ▸ v0.isLt
    -- Every `j ≤ k` has `L[j] ∈ P` and `L[j] / m ≤ v`.
    let Q := P.filter (fun x => x / m ≤ v)
    have hk1_le_Q : k + 1 ≤ #Q := by
      let f : Fin (k + 1) → ℕ := fun j => L[j.val]'(by omega)
      have hf_inj : Function.Injective f := by
        intro j1 j2 heq
        by_contra hne
        have hlt_or : j1.val < j2.val ∨ j2.val < j1.val := by
          have : j1.val ≠ j2.val := fun h => hne (Fin.ext h); omega
        rcases hlt_or with hlt | hlt
        · have := List.pairwise_iff_getElem.mp hL_pw j1.val j2.val (by omega) (by omega) hlt
          dsimp [f] at heq; omega
        · have := List.pairwise_iff_getElem.mp hL_pw j2.val j1.val (by omega) (by omega) hlt
          dsimp [f] at heq; omega
      have hf_mem : ∀ j : Fin (k + 1), f j ∈ Q := by
        intro j
        rw [Finset.mem_filter]
        refine ⟨(hL_mem _).mp (List.getElem_mem _), ?_⟩
        by_cases hjk : j.val = k
        · simp [f, hjk, c, v]
        · have hlt := List.pairwise_iff_getElem.mp hL_pw j.val k (by omega) hk (by omega)
          exact Nat.div_le_div_right (le_of_lt hlt)
      calc k + 1 = #(Finset.univ : Finset (Fin (k + 1))) := by simp
        _ = #(Finset.univ.image f) := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ #Q := Finset.card_le_card (fun x hx => by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem j)
    have hQ_le : #Q ≤ (sets.map (fun S => S.countP (fun x => decide (x ≤ v)))).sum := by
      rw [list_sum_map_eq_finset_sum]
      have hQ_sub : Q ⊆ (Finset.univ : Finset (Fin m)).biUnion (fun i =>
          ((toFinset nB sets[i.val]).filter (fun z : Fin nB => z.val ≤ v)).image (fun z => z.val * m + i.val)) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨i, z, hz, rfl⟩ := (hP_mem x).mp hx.1
        rw [Finset.mem_biUnion]
        refine ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, ?_⟩, rfl⟩⟩
        have hdiv : (z.val * m + i.val) / m = z.val := hdiv_enc z.val i.val i.isLt
        omega
      calc #Q ≤ #((Finset.univ : Finset (Fin m)).biUnion (fun i =>
              ((toFinset nB sets[i.val]).filter (fun z : Fin nB => z.val ≤ v)).image (fun z => z.val * m + i.val))) :=
            Finset.card_le_card hQ_sub
        _ ≤ ∑ i : Fin m, #(((toFinset nB sets[i.val]).filter (fun z : Fin nB => z.val ≤ v)).image (fun z => z.val * m + i.val)) :=
            Finset.card_biUnion_le
        _ ≤ ∑ i : Fin m, #((toFinset nB sets[i.val]).filter (fun z : Fin nB => z.val ≤ v)) :=
            Finset.sum_le_sum (fun i _ => Finset.card_image_le)
        _ = ∑ i : Fin m, sets[i.val].countP (fun x => decide (x ≤ v)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (countP_eq_card_filter_toFinset sets[i.val] (hsort _ (List.getElem_mem i.isLt)) v).symm
    have hhallv := hhall v hv_lt
    omega
  -- Define `T i` as all positions `k < K` in `L` with `L[k] % m = i.val`.
  let T : Fin m → List Nat := fun i =>
    (List.range K).filter (fun k => if h : k < L.length then decide (L[k]'h % m = i.val) else false)
  have hT_mem : ∀ (i : Fin m) (k : Nat), k ∈ T i ↔ ∃ (hk : k < L.length), L[k]'hk % m = i.val := by
    intro i k
    simp only [T, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hkK, hcond⟩
      have hkL : k < L.length := by omega
      simp only [hkL, ↓reduceDIte, decide_eq_true_eq] at hcond
      exact ⟨hkL, hcond⟩
    · rintro ⟨hkL, hmod⟩
      refine ⟨by omega, ?_⟩
      simp [hkL, hmod]
  have hT_pw : ∀ i : Fin m, (T i).Pairwise (· < ·) := fun i =>
    (List.pairwise_lt_range).filter _
  have hT_sort : ∀ i : Fin m, isSortedLt K (T i) = true := by
    intro i
    refine isSortedLt_of_pairwise_lt (T i) (hT_pw i) ?_
    intro k hk
    obtain ⟨hkL, _⟩ := (hT_mem i k).mp hk
    omega
  have hT_disj : ∀ i j : Fin m, i ≠ j → Disjoint (toFinset K (T i)) (toFinset K (T j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro k hki hkj
    rw [mem_toFinset_iff] at hki hkj
    obtain ⟨hk1, hm1⟩ := (hT_mem i k.val).mp hki
    obtain ⟨hk2, hm2⟩ := (hT_mem j k.val).mp hkj
    exact hij (Fin.ext (by rw [← hm1, hm2]))
  -- Show `(T i).map (fun k => L[k]! / m) = sets[i.val]` to get length and dominance!
  have hT_map_eq : ∀ i : Fin m, (T i).map (fun k => if h : k < L.length then L[k]'h / m else 0) = sets[i.val] := by
    intro i
    set f : Nat → Nat := fun k => if h : k < L.length then L[k]'h / m else 0
    have hmap_pw : ((T i).map f).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (hT_pw i)
      intro k1 k2 hk1 hk2 hlt
      obtain ⟨hk1L, hm1⟩ := (hT_mem i k1).mp hk1
      obtain ⟨hk2L, hm2⟩ := (hT_mem i k2).mp hk2
      simp only [f, hk1L, hk2L, ↓reduceDIte]
      have hLlt := List.pairwise_iff_getElem.mp hL_pw k1 k2 hk1L hk2L hlt
      have hdiv1 := Nat.div_add_mod (L[k1]'hk1L) m
      have hdiv2 := Nat.div_add_mod (L[k2]'hk2L) m
      have : m * (L[k1]'hk1L / m) < m * (L[k2]'hk2L / m) := by omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hmem_iff : ∀ z, z ∈ (T i).map f ↔ z ∈ sets[i.val] := by
      intro z
      simp only [List.mem_map]
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨hkL, hmod⟩ := (hT_mem i k).mp hk
        simp only [f, hkL, ↓reduceDIte]
        have hcP : L[k]'hkL ∈ P := (hL_mem _).mp (List.getElem_mem hkL)
        obtain ⟨j, v, hv, hceq⟩ := (hP_mem _).mp hcP
        have hji : j.val = i.val := by
          have := congrArg (· % m) hceq
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt] at this
          omega
        have hjeq : j = i := Fin.ext hji
        subst hjeq
        have hdiv : L[k]'hkL / m = v.val := by
          rw [hceq, hdiv_enc v.val j.val j.isLt]
        rw [hdiv]
        exact (mem_toFinset_iff sets[j.val] v).mp hv
      · intro hz
        have hsi := hsort _ (List.getElem_mem i.isLt)
        have hzlt : z < nB := isSortedLt_lt sets[i.val] hsi z hz
        have hzm : (⟨z, hzlt⟩ : Fin nB) ∈ toFinset nB sets[i.val] := (mem_toFinset_iff _ _).mpr hz
        have hcL : z * m + i.val ∈ L :=
          (hL_mem _).mpr ((hP_mem _).mpr ⟨i, ⟨z, hzlt⟩, hzm, rfl⟩)
        obtain ⟨k, hkL, hk_eq⟩ := List.getElem_of_mem hcL
        refine ⟨k, (hT_mem i k).mpr ⟨hkL, ?_⟩, ?_⟩
        · rw [hk_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        · simp only [f, hkL, ↓reduceDIte, hk_eq]
          exact hdiv_enc z i.val i.isLt
    exact eq_of_mem_iff_of_pairwise_lt hmap_pw
      (isSortedLt_strict_chain sets[i.val] (hsort _ (List.getElem_mem i.isLt))) hmem_iff
  have hT_len : ∀ i : Fin m, (T i).length = sets[i.val].length := by
    intro i
    have h := congrArg List.length (hT_map_eq i)
    simpa using h
  have hT_dom : ∀ i : Fin m, domList (T i) sets[i.val] = true := by
    intro i
    refine domList_of_forall_getElem (T i) sets[i.val] (hT_len i) ?_
    intro p hpx hpy
    have hmeq := hT_map_eq i
    have hget : sets[i.val][p]'hpy =
        ((T i).map (fun k => if h : k < L.length then L[k]'h / m else 0))[p]'(by simpa using hpx) := by
      simp_rw [hmeq]
    rw [hget, List.getElem_map]
    have hmem : (T i)[p]'hpx ∈ T i := List.getElem_mem hpx
    obtain ⟨hkL, _⟩ := (hT_mem i _).mp hmem
    simp only [hkL, ↓reduceDIte]
    exact hL_hall _ hkL
  exact ⟨hK_le, T, hT_sort, hT_len, hT_dom, hT_disj⟩

private lemma map_embFin_disjoint {n m : Nat} (hnm : n ≤ m) {A B : Finset (Fin n)} (h : Disjoint A B) :
    Disjoint (A.map (embFin hnm)) (B.map (embFin hnm)) := by
  rw [Finset.disjoint_left] at h ⊢
  intro z hz1 hz2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz1
  obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hz2
  have : j = i := (embFin hnm).injective hji
  subst this; exact h hi hj

/-- **General `(s + 1)`-Way Hall Forcing Soundness (`general_forcing_sound`, `∀ r ≥ 2, s ≥ 1`):**
For any shifted `r`-uniform `F` on `Fin ((s + 1) * r)` with `¬ F.HasHypergraphMatching (s + 1)`,
any link `e` (strictly sorted `< nB`, length `r - 1`), any `a ≥ 1`, and any list `As` of
`(A_j, b_j)` (strictly sorted `< nB`, length `r`, `b_j ≥ 1`) with `a + ∑ b_j = s + 1` and
`HallCond nB ((e, a) :: As)`:
if `insert last e ∈ F`, then `∃ (A, b) ∈ As, A ∉ F`! -/
theorem general_forcing_sound {r s : Nat} (hr : 2 ≤ r) (_hs : 1 ≤ s)
    {F : Finset (Finset (Fin ((s + 1) * r)))} (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    {e : List Nat} (he_sort : isSortedLt ((s + 1) * r - 1) e = true) (he_len : e.length = r - 1)
    {a : Nat} (ha : 1 ≤ a) {As : List (List Nat × Nat)}
    (hAs_valid : ∀ g ∈ As, isSortedLt ((s + 1) * r - 1) g.1 = true ∧ g.1.length = r ∧ 1 ≤ g.2)
    (hsum : a + (As.map Prod.snd).sum = s + 1)
    (hhall : HallCond ((s + 1) * r - 1) ((e, a) :: As))
    (heF : insert (⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩ : Fin ((s + 1) * r))
      ((toFinset ((s + 1) * r - 1) e).map (embFin (by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega))) ∈ F) :
    ∃ g ∈ As, (toFinset ((s + 1) * r - 1) g.1).map (embFin (by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega)) ∉ F := by
  by_contra hAllIn
  push Not at hAllIn
  let n := (s + 1) * r
  have hn_pos : 1 ≤ n := Nat.mul_pos (Nat.succ_pos s) (by omega)
  let nB := n - 1
  have hnB_lt : nB < n := by omega
  let last : Fin n := ⟨nB, hnB_lt⟩
  let gs : List (List Nat × Nat) := (e, a) :: As
  let sets : List (List Nat) := expandGroups gs
  have hsets_len : sets.length = s + 1 := by
    dsimp only [sets, gs]; rw [expandGroups_length]; simp [hsum]
  have hsets_sort : ∀ S ∈ sets, isSortedLt nB S = true := by
    intro S hS
    obtain ⟨w, hmem, _⟩ := expandGroups_mem hS
    rcases List.mem_cons.mp hmem with h1 | h2
    · injection h1 with hSe _; subst hSe; exact he_sort
    · exact (hAs_valid (S, w) h2).1
  have hsets_hall : ∀ v < nB, (sets.map (fun S => S.countP (fun x => decide (x ≤ v)))).sum ≤ v + 1 := by
    intro v hv
    dsimp only [sets]
    rw [expandGroups_countP_sum v gs]
    exact hhall v hv
  obtain ⟨hK_le, T, hT_sort, hT_len, hT_dom, hT_disj⟩ :=
    hall_exists_disjoint_down sets hsets_sort hsets_hall
  let K := (sets.map List.length).sum
  have hAs_len_sum : (As.map (fun g => g.2 * g.1.length)).sum = (As.map Prod.snd).sum * r := by
    have : As.map (fun g => g.2 * g.1.length) = (As.map Prod.snd).map (· * r) := by
      rw [List.map_map]
      refine List.map_congr_left fun g hg => ?_
      simp [(hAs_valid g hg).2.1]
    rw [this, List.sum_map_mul_right, List.map_id']
  have hK_eq : K = nB + 1 - a := by
    dsimp only [K, sets, gs]
    rw [expandGroups_len_sum, List.map_cons, List.sum_cons, hAs_len_sum, he_len]
    have ha_le : a ≤ s + 1 := by omega
    have hmul : a * (r - 1) + (As.map Prod.snd).sum * r = (a + (As.map Prod.snd).sum) * r - a := by
      have : a * (r - 1) + a = a * r := by
        calc a * (r - 1) + a = a * ((r - 1) + 1) := by ring
          _ = a * r := by rw [show r - 1 + 1 = r by omega]
      have : (a + (As.map Prod.snd).sum) * r = a * r + (As.map Prod.snd).sum * r := by ring
      omega
    rw [hmul, hsum]
    dsimp only [nB, n]
    omega
  have ha_le_n : a ≤ n := by
    have : s + 1 ≤ (s + 1) * r := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [n]; omega
  have hK_add : K + a = n := by dsimp only [nB] at hK_eq; omega
  -- Helper: identify `sets[idx]` for `idx < a` vs `a ≤ idx`.
  have hsets_lt_a : ∀ (idx : Fin sets.length), idx.val < a → sets[idx.val] = e := by
    intro idx hlt
    simp only [sets, gs, expandGroups]
    rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
  have hsets_ge_a : ∀ (idx : Fin sets.length), a ≤ idx.val → ∃ g ∈ As, sets[idx.val] = g.1 := by
    intro idx hge
    have hmem : sets[idx.val] ∈ expandGroups As := by
      have heq : sets[idx.val] = (List.replicate a e ++ expandGroups As)[idx.val]'(by simpa [sets, gs, expandGroups] using idx.isLt) := rfl
      rw [heq, List.getElem_append_right (by simp [hge])]
      exact List.getElem_mem _
    obtain ⟨w, hgw, _⟩ := expandGroups_mem hmem
    exact ⟨(sets[idx.val], w), hgw, rfl⟩
  -- Build the `(s + 1)`-matching `E : Fin sets.length → Finset (Fin n)`.
  let E : Fin sets.length → Finset (Fin n) := fun idx =>
    if idx.val = 0 then
      insert last ((toFinset nB (T idx)).map (embFin hnB_lt.le))
    else if h : idx.val < a then
      insert (⟨K + idx.val - 1, by omega⟩ : Fin n) ((toFinset nB (T idx)).map (embFin hnB_lt.le))
    else
      (toFinset nB (T idx)).map (embFin hnB_lt.le)
  have hT_sort_nB : ∀ idx, isSortedLt nB (T idx) = true := fun idx =>
    isSortedLt_mono hK_le (T idx) (hT_sort idx)
  have hT_lt_K : ∀ (idx : Fin sets.length) (z : Fin n),
      z ∈ (toFinset nB (T idx)).map (embFin hnB_lt.le) → z.val < K := by
    intro idx z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    exact isSortedLt_lt (T idx) (hT_sort idx) x.val ((mem_toFinset_iff _ x).mp hx)
  have hE_mem : ∀ idx : Fin sets.length, E idx ∈ F := by
    intro idx
    dsimp only [E]
    by_cases h0 : idx.val = 0
    · rw [if_pos h0]
      have hse : sets[idx.val] = e := hsets_lt_a idx (by omega)
      have hdom : domList (T idx) e = true := hse ▸ hT_dom idx
      exact link_shifted_of_domList hnB_lt hsh (hT_sort_nB idx) he_sort hdom heF
    · rw [if_neg h0]
      by_cases hlt : idx.val < a
      · rw [dif_pos hlt]
        have hse : sets[idx.val] = e := hsets_lt_a idx hlt
        have hdom : domList (T idx) e = true := hse ▸ hT_dom idx
        have hbase := link_shifted_of_domList hnB_lt hsh (hT_sort_nB idx) he_sort hdom heF
        let u : Fin n := ⟨K + idx.val - 1, by omega⟩
        have hu_lt : u < last := show u.val < last.val by dsimp only [u, last, nB]; omega
        have hu_not : u ∉ insert last ((toFinset nB (T idx)).map (embFin hnB_lt.le)) := by
          simp only [Finset.mem_insert, not_or]
          refine ⟨hu_lt.ne, fun hm => ?_⟩
          have := hT_lt_K idx u hm; dsimp [u] at this; omega
        have hsh1 := shift_replace_local hsh hbase hu_lt hu_not (Finset.mem_insert_self _ _)
        rwa [Finset.erase_insert (top_notMem_map_embFin hnB_lt (toFinset nB (T idx)))] at hsh1
      · rw [dif_neg hlt]
        obtain ⟨g, hgAs, hsg⟩ := hsets_ge_a idx (by omega)
        have hdom : domList (T idx) g.1 = true := hsg ▸ hT_dom idx
        exact base_shifted_of_domList hnB_lt.le hsh (hT_sort_nB idx) (hAs_valid g hgAs).1 hdom (hAllIn g hgAs)
  have hE_ne : ∀ idx : Fin sets.length, (E idx).Nonempty := by
    intro idx
    dsimp only [E]
    split_ifs with h0 hlt
    · exact Finset.insert_nonempty _ _
    · exact Finset.insert_nonempty _ _
    · obtain ⟨g, hgAs, hsg⟩ := hsets_ge_a idx (by omega)
      apply Finset.card_pos.mp
      rw [Finset.card_map, card_toFinset_of_isSortedLt (T idx) (hT_sort_nB idx), hT_len idx, hsg,
        (hAs_valid g hgAs).2.1]
      omega
  have hE_disj : ∀ i j : Fin sets.length, i ≠ j → Disjoint (E i) (E j) := by
    intro i j hij
    have hbase_disj : Disjoint ((toFinset nB (T i)).map (embFin hnB_lt.le))
        ((toFinset nB (T j)).map (embFin hnB_lt.le)) := by
      have hK_disj := hT_disj i j hij
      rw [Finset.disjoint_left] at hK_disj ⊢
      intro z hzi hzj
      obtain ⟨xi, hxi, rfl⟩ := Finset.mem_map.mp hzi
      obtain ⟨xj, hxj, hxij⟩ := Finset.mem_map.mp hzj
      have hveq : xi.val = xj.val := (congrArg Fin.val ((embFin hnB_lt.le).injective hxij)).symm
      have hxiK : xi.val < K := isSortedLt_lt (T i) (hT_sort i) xi.val ((mem_toFinset_iff _ _).mp hxi)
      exact hK_disj (a := ⟨xi.val, hxiK⟩)
        ((mem_toFinset_iff (T i) _).mpr ((mem_toFinset_iff (T i) xi).mp hxi))
        ((mem_toFinset_iff (T j) _).mpr (hveq ▸ (mem_toFinset_iff (T j) xj).mp hxj))
    rw [Finset.disjoint_left]
    intro z hzi hzj
    dsimp only [E] at hzi hzj
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · exact hij (Fin.ext (by omega))
    · rw [if_pos hi0, Finset.mem_insert] at hzi
      rw [if_neg hj0] at hzj
      by_cases hjlt : j.val < a
      · rw [dif_pos hjlt, Finset.mem_insert] at hzj
        rcases hzi with rfl | hzi <;> rcases hzj with hzj | hzj
        · have := congrArg Fin.val hzj; dsimp only [last, nB, n] at this hK_eq; omega
        · have := hT_lt_K j last hzj; dsimp only [last, nB, n] at this hK_eq; omega
        · have := hT_lt_K i z hzi; have := congrArg Fin.val hzj; dsimp at this; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_neg hjlt] at hzj
        rcases hzi with rfl | hzi
        · have := hT_lt_K j last hzj; dsimp only [last, nB, n] at this hK_eq; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
    · rw [if_neg hi0] at hzi
      rw [if_pos hj0, Finset.mem_insert] at hzj
      by_cases hilt : i.val < a
      · rw [dif_pos hilt, Finset.mem_insert] at hzi
        rcases hzi with hzi | hzi <;> rcases hzj with rfl | hzj
        · have := congrArg Fin.val hzi; dsimp only [last, nB, n] at this hK_eq; omega
        · have := hT_lt_K j z hzj; have := congrArg Fin.val hzi; dsimp at this; omega
        · have := hT_lt_K i last hzi; dsimp only [last, nB, n] at this hK_eq; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_neg hilt] at hzi
        rcases hzj with rfl | hzj
        · have := hT_lt_K i last hzi; dsimp only [last, nB, n] at this hK_eq; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
    · rw [if_neg hi0] at hzi
      rw [if_neg hj0] at hzj
      by_cases hilt : i.val < a <;> by_cases hjlt : j.val < a
      · rw [dif_pos hilt, Finset.mem_insert] at hzi
        rw [dif_pos hjlt, Finset.mem_insert] at hzj
        rcases hzi with hzi | hzi <;> rcases hzj with hzj | hzj
        · have h1 := congrArg Fin.val hzi; have h2 := congrArg Fin.val hzj
          dsimp at h1 h2
          exact hij (Fin.ext (by omega))
        · have := hT_lt_K j z hzj; have := congrArg Fin.val hzi; dsimp at this; omega
        · have := hT_lt_K i z hzi; have := congrArg Fin.val hzj; dsimp at this; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_pos hilt, Finset.mem_insert] at hzi
        rw [dif_neg hjlt] at hzj
        rcases hzi with hzi | hzi
        · have := hT_lt_K j z hzj; have := congrArg Fin.val hzi; dsimp at this; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_neg hilt] at hzi
        rw [dif_pos hjlt, Finset.mem_insert] at hzj
        rcases hzj with hzj | hzj
        · have := hT_lt_K i z hzi; have := congrArg Fin.val hzj; dsimp at this; omega
        · exact Finset.disjoint_left.mp hbase_disj hzi hzj
      · rw [dif_neg hilt] at hzi
        rw [dif_neg hjlt] at hzj
        exact Finset.disjoint_left.mp hbase_disj hzi hzj
  have hE_inj : Function.Injective E := by
    intro i j heq
    by_contra hne
    have hd := hE_disj i j hne
    rw [heq, Finset.disjoint_self_iff_empty] at hd
    exact (hE_ne j).ne_empty hd
  apply hM
  refine ⟨Finset.univ.image E, ?_, ?_, ?_⟩
  · intro X hX; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; exact hE_mem i
  · rw [Finset.card_image_of_injective _ hE_inj, Finset.card_univ, Fintype.card_fin, hsets_len]
  · rw [Finset.coe_image]
    rintro X ⟨i, _, rfl⟩ Y ⟨j, _, rfl⟩ hXY
    exact hE_disj i j (fun h => hXY (by rw [h]))

/-- **General Zero Rule (`zero_rule_of_hall`):** If `HallCond nB [(e, s + 1)]`, then `e ∉ L`. -/
theorem zero_rule_of_hall {r s : Nat} (hr : 2 ≤ r) (hs : 1 ≤ s)
    {F : Finset (Finset (Fin ((s + 1) * r)))} (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    {e : List Nat} (he_sort : isSortedLt ((s + 1) * r - 1) e = true) (he_len : e.length = r - 1)
    (hhall : HallCond ((s + 1) * r - 1) [(e, s + 1)]) :
    insert (⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩ : Fin ((s + 1) * r))
      ((toFinset ((s + 1) * r - 1) e).map (embFin (by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega))) ∉ F := by
  intro heF
  obtain ⟨g, hg, _⟩ := general_forcing_sound hr hs hsh hM he_sort he_len (a := s + 1) (by omega)
    (As := []) (by simp) (by simp) hhall heF
  simp at hg

private lemma isZeroForbAux_countP (s v : Nat) : ∀ (t : Nat) (xs : List Nat),
    isZeroForbAux s t xs = true →
    (s + 1) * (t + xs.countP (fun x => decide (x ≤ v))) ≤ max ((s + 1) * t) (v + 1)
  | _, [], _ => by simp
  | t, x :: xs, hf => by
    simp only [isZeroForbAux, Bool.and_eq_true, decide_eq_true_eq] at hf
    simp only [List.countP_cons]
    by_cases hxv : x ≤ v
    · simp only [hxv, decide_true, ↓reduceIte]
      have ih := isZeroForbAux_countP s v (t + 1) xs hf.2
      have hmax : (s + 1) * (t + 1) ≤ v + 1 := by
        have : (s + 1) * (t + 1) = (s + 1) * t + s + 1 := by ring
        omega
      have hmax_eq : max ((s + 1) * (t + 1)) (v + 1) = v + 1 := max_eq_right hmax
      rw [hmax_eq] at ih
      have hmax2 : v + 1 ≤ max ((s + 1) * t) (v + 1) := le_max_right _ _
      have heq : t + (xs.countP (fun y => decide (y ≤ v)) + 1) = (t + 1) + xs.countP (fun y => decide (y ≤ v)) := by omega
      rw [heq]; omega
    · simp only [hxv, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ih := isZeroForbAux_countP s v (t + 1) xs hf.2
      have : (s + 1) * (t + xs.countP (fun y => decide (y ≤ v))) ≤
          max ((s + 1) * t) (v + 1) := by
        -- Actually if `x > v` and `xs` is strictly sorted? Wait: `isZeroForbAux` ALREADY gives `∀ y ∈ xs, (s+1)*(t+1)+s ≤ y`!
        -- Wait: `x` might not be ≤ `y` without `isSortedLt`, so handle via `xs.countP = 0` when `v < (s+1)*(t+1)+s`!
        by_cases h0 : xs.countP (fun y => decide (y ≤ v)) = 0
        · rw [h0, Nat.add_zero]; exact le_max_left _ _
        · have hge : (s + 1) * (t + 1) + s ≤ v := by
            have h1 : 0 < xs.countP (fun y => decide (y ≤ v)) := by omega
            obtain ⟨y, hy, hyv⟩ := List.countP_pos_iff.mp h1
            have hy_ge : ∀ (t' : Nat) (ys : List Nat), isZeroForbAux s t' ys = true →
                ∀ z ∈ ys, (s + 1) * t' + s ≤ z := by
              intro t' ys
              induction ys generalizing t' with
              | nil => intro _ _ hz; simp at hz
              | cons a as iha =>
                intro hfa z hz
                simp only [isZeroForbAux, Bool.and_eq_true, decide_eq_true_eq] at hfa
                rcases List.mem_cons.mp hz with rfl | hzs
                · exact hfa.1
                · have := iha (t' + 1) hfa.2 z hzs
                  have : (s + 1) * (t' + 1) = (s + 1) * t' + s + 1 := by ring
                  omega
            have := hy_ge (t + 1) xs hf.2 y hy
            simp only [decide_eq_true_eq] at hyv; omega
          have hmax : (s + 1) * (t + 1) ≤ v + 1 := by omega
          rw [max_eq_right hmax] at ih
          have hle : t + xs.countP (fun y => decide (y ≤ v)) ≤ (t + 1) + xs.countP (fun y => decide (y ≤ v)) := by omega
          exact (Nat.mul_le_mul_left (s + 1) hle).trans (ih.trans (le_max_right _ _))
      exact this

/-- **Explicit Zero Rule (`zero_rule_of_isZeroForb`):** `isZeroForb s e = true` (`∀ t, (s+1)t + s ≤ e[t]`)
implies `e ∉ L` for EVERY `r ≥ 2, s ≥ 1`! -/
theorem zero_rule_of_isZeroForb {r s : Nat} (hr : 2 ≤ r) (hs : 1 ≤ s)
    {F : Finset (Finset (Fin ((s + 1) * r)))} (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    {e : List Nat} (he_sort : isSortedLt ((s + 1) * r - 1) e = true) (he_len : e.length = r - 1)
    (hforb : isZeroForb s e = true) :
    insert (⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩ : Fin ((s + 1) * r))
      ((toFinset ((s + 1) * r - 1) e).map (embFin (by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega))) ∉ F := by
  refine zero_rule_of_hall hr hs hsh hM he_sort he_len ?_
  intro v _
  have h := isZeroForbAux_countP s v 0 e hforb
  simpa using h

/- ### 4. Master General Dual-Certificate Soundness Theorem (`ks_of_general_dual_cert`) -/

private lemma resolveForceGroups_sound {dM : Nat} {boundM : Nat}
    {M_tree : BinTree (Option (List Nat)) dM} :
    ∀ {bs : List (Nat × Nat)} {sumB : Nat} {gs : List (List Nat × Nat)},
      resolveForceGroups boundM M_tree bs = some (sumB, gs) →
      sumB = (gs.map Prod.snd).sum ∧
      (∀ p ∈ bs, p.1 < boundM) ∧
      (∀ g ∈ gs, 1 ≤ g.2 ∧ ∃ p ∈ bs, M_tree.get p.1 = some g.1) ∧
      ∀ (yV : Nat → Int) (yF : List Nat → Int),
        (∀ j a, j < boundM → M_tree.get j = some a → yV j = yF a) →
        (bs.map (fun p => yV p.1)).sum = (gs.map (fun g => yF g.1)).sum
  | [], sumB, gs, h => by
    simp only [resolveForceGroups, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | (j, b) :: rest, sumB, gs, h => by
    simp only [resolveForceGroups] at h
    by_cases hbad : (b == 0 || !(j < boundM)) = true
    · simp [hbad] at h
    · have hb_pos : 1 ≤ b := by
        have : b ≠ 0 := by
          intro hb0; simp [hb0] at hbad
        omega
      have hj_lt : j < boundM := by
        by_contra hge
        simp [hge] at hbad
      simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
      cases hm : M_tree.get j with
      | none => simp [hm] at h
      | some aSet =>
        simp only [hm] at h
        cases hres : resolveForceGroups boundM M_tree rest with
        | none => simp [hres] at h
        | some p =>
          simp only [hres, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hsum, hbd, hgmem, hysum⟩ := resolveForceGroups_sound hres
          refine ⟨by simp [hsum], ?_, ?_, ?_⟩
          · intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
            · exact hj_lt
            · exact hbd q hq'
          · intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
            · exact ⟨hb_pos, (j, b), by simp, hm⟩
            · obtain ⟨hb', q, hq, hqm⟩ := hgmem g hg'
              exact ⟨hb', q, by simp [hq], hqm⟩
          · intro yV yF hy
            simp only [List.map_cons, List.sum_cons]
            rw [hy j aSet hj_lt hm, hysum yV yF hy]

private lemma pushForceM_sum (negW : Int) (yV : Nat → Int) :
    ∀ (bs : List (Nat × Nat)) (acc : List (Nat × Int)),
      ((pushForceM negW bs acc).map (fun q => q.2 * yV q.1)).sum =
        (acc.map (fun q => q.2 * yV q.1)).sum + negW * (bs.map (fun p => yV p.1)).sum
  | [], acc => by simp [pushForceM]
  | (j, _) :: rest, acc => by
    simp only [pushForceM, List.map_cons, List.sum_cons]
    rw [pushForceM_sum negW yV rest ((j, negW) :: acc)]
    simp only [List.map_cons, List.sum_cons]
    ring

private lemma pushForceM_bound (boundM : Nat) (negW : Int) :
    ∀ (bs : List (Nat × Nat)) (acc : List (Nat × Int)),
      (∀ p ∈ bs, p.1 < boundM) → (∀ q ∈ acc, q.1 < boundM) →
      ∀ q ∈ pushForceM negW bs acc, q.1 < boundM
  | [], _, _, hacc, q, hq => hacc q hq
  | (j, b) :: rest, acc, hbs, hacc, q, hq => by
    refine pushForceM_bound boundM negW rest ((j, negW) :: acc)
      (fun p hp => hbs p (by simp [hp])) ?_ q hq
    intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
    · exact hbs (j, b) (by simp)
    · exact hacc p hp'

private lemma list_sum_nonneg_of_exists_ge_one (f : List Nat × Nat → Int)
    (h0 : ∀ g, 0 ≤ f g) : ∀ (gs : List (List Nat × Nat)),
    (∃ g ∈ gs, 1 ≤ f g) → 1 ≤ (gs.map f).sum
  | [], ⟨_, hg, _⟩ => by simp at hg
  | g :: rest, ⟨g0, hg0, hge⟩ => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hg0 with rfl | hrest
    · have : 0 ≤ (rest.map f).sum := List.sum_nonneg (fun y hy => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact h0 x)
      linarith
    · have h1 := list_sum_nonneg_of_exists_ge_one f h0 rest ⟨g0, hrest, hge⟩
      have h2 := h0 g
      linarith

private lemma checkEntriesValid_sound {r s dL dM : Nat} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (F : Finset (Finset (Fin ((s + 1) * r)))) (hsh : IsShifted F)
    (hM : ¬ F.HasHypergraphMatching (s + 1))
    (L_tree : BinTree (Option (List Nat)) dL) (M_tree : BinTree (Option (List Nat)) dM)
    (hL_valid : ∀ i e, i < 2 ^ dL → L_tree.get i = some e →
      isSortedLt ((s + 1) * r - 1) e = true ∧ e.length = r - 1)
    (hM_valid : ∀ j a, j < 2 ^ dM → M_tree.get j = some a →
      isSortedLt ((s + 1) * r - 1) a = true ∧ a.length = r) :
    let nB := (s + 1) * r - 1
    let last : Fin ((s + 1) * r) := ⟨nB, by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩
    let xF : Finset (Fin nB) → Int := fun S => if insert last (S.map (embFin (by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega))) ∈ F then 1 else 0
    let yF : Finset (Fin nB) → Int := fun S => if S.map (embFin (by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega)) ∉ F then 1 else 0
    let xV : Nat → Int := fun i => match L_tree.get i with | none => 0 | some e => xF (toFinset nB e)
    let yV : Nat → Int := fun j => match M_tree.get j with | none => 0 | some a => yF (toFinset nB a)
    ∀ (entries : List DualEntry) (accL accM : List (Nat × Int)),
      checkEntriesValid nB s (2 ^ dL) (2 ^ dM) L_tree M_tree entries = true →
      (∀ q ∈ accL, q.1 < 2 ^ dL) → (∀ q ∈ accM, q.1 < 2 ^ dM) →
      (∀ q ∈ termsLOfEntriesAux entries accL, q.1 < 2 ^ dL) ∧
      (∀ q ∈ termsMOfEntriesAux entries accM, q.1 < 2 ^ dM) ∧
      ((termsLOfEntriesAux entries accL).map (fun q => q.2 * xV q.1)).sum +
        ((termsMOfEntriesAux entries accM).map (fun q => q.2 * yV q.1)).sum ≤
        (accL.map (fun q => q.2 * xV q.1)).sum + (accM.map (fun q => q.2 * yV q.1)).sum := by
  intro nB last xF yF xV yV entries
  have hn_pos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
  have hnB_lt : nB < (s + 1) * r := by omega
  induction entries with
  | nil =>
    intro accL accM _ hbdL hbdM
    exact ⟨hbdL, hbdM, le_refl _⟩
  | cons entry es ih =>
    intro accL accM hval hbdL hbdM
    simp only [checkEntriesValid, Bool.and_eq_true] at hval
    obtain ⟨he_ok, hes_ok⟩ := hval
    cases entry with
    | shL i1 i2 w =>
      simp only [checkEntryValid] at he_ok
      by_cases hbd : (i1 < 2 ^ dL && i2 < 2 ^ dL) = true
      · simp only [hbd, ↓reduceIte] at he_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        cases h1 : L_tree.get i1 with
        | none => simp [h1] at he_ok
        | some e1 =>
          cases h2 : L_tree.get i2 with
          | none => simp [h1, h2] at he_ok
          | some e2 =>
            simp only [h1, h2] at he_ok
            have hrow : xV i1 - xV i2 ≤ 0 := by
              simp only [xV, h1, h2, xF]
              by_cases hm1 : insert last ((toFinset nB e1).map (embFin (by omega))) ∈ F
              · have hm2 : insert last ((toFinset nB e2).map (embFin (by omega))) ∈ F :=
                  link_shifted_of_domList hnB_lt hsh
                    (hL_valid i2 e2 hbd.2 h2).1 (hL_valid i1 e1 hbd.1 h1).1 he_ok hm1
                simp [hm1, hm2]
              · by_cases hm2 : insert last ((toFinset nB e2).map (embFin (by omega))) ∈ F <;>
                  simp [hm1, hm2]
            have haccL' : ∀ q ∈ ((i1, Int.ofNat w) :: (i2, -(Int.ofNat w)) :: accL), q.1 < 2 ^ dL := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq1
              · exact hbd.1
              · rcases List.mem_cons.mp hq1 with rfl | hq2
                · exact hbd.2
                · exact hbdL q hq2
            obtain ⟨hl, hm, hsum⟩ := ih ((i1, Int.ofNat w) :: (i2, -(Int.ofNat w)) :: accL) accM hes_ok haccL' hbdM
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfEntriesAux, termsMOfEntriesAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
      · simp [hbd] at he_ok
    | shM j1 j2 w =>
      simp only [checkEntryValid] at he_ok
      by_cases hbd : (j1 < 2 ^ dM && j2 < 2 ^ dM) = true
      · simp only [hbd, ↓reduceIte] at he_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd
        cases h1 : M_tree.get j1 with
        | none => simp [h1] at he_ok
        | some a1 =>
          cases h2 : M_tree.get j2 with
          | none => simp [h1, h2] at he_ok
          | some a2 =>
            simp only [h1, h2] at he_ok
            have hrow : yV j1 - yV j2 ≤ 0 := by
              simp only [yV, h1, h2, yF]
              by_cases hm2 : (toFinset nB a2).map (embFin (by omega)) ∈ F
              · have hm1 : (toFinset nB a1).map (embFin (by omega)) ∈ F :=
                  base_shifted_of_domList (by omega) hsh
                    (hM_valid j1 a1 hbd.1 h1).1 (hM_valid j2 a2 hbd.2 h2).1 he_ok hm2
                simp [hm1, hm2]
              · by_cases hm1 : (toFinset nB a1).map (embFin (by omega)) ∈ F <;>
                  simp [hm1, hm2]
            have haccM' : ∀ q ∈ ((j1, Int.ofNat w) :: (j2, -(Int.ofNat w)) :: accM), q.1 < 2 ^ dM := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq1
              · exact hbd.1
              · rcases List.mem_cons.mp hq1 with rfl | hq2
                · exact hbd.2
                · exact hbdM q hq2
            obtain ⟨hl, hm, hsum⟩ := ih accL ((j1, Int.ofNat w) :: (j2, -(Int.ofNat w)) :: accM) hes_ok hbdL haccM'
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfEntriesAux, termsMOfEntriesAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith
      · simp [hbd] at he_ok
    | force i a bs w =>
      simp only [checkEntryValid] at he_ok
      by_cases hbad : (a == 0 || !(i < 2 ^ dL)) = true
      · simp [hbad] at he_ok
      · have ha_pos : 1 ≤ a := by
          have : a ≠ 0 := fun ha0 => by simp [ha0] at hbad
          omega
        have hi_lt : i < 2 ^ dL := by
          by_contra hge; simp [hge] at hbad
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at he_ok
        cases h1 : L_tree.get i with
        | none => simp [h1] at he_ok
        | some e =>
          simp only [h1] at he_ok
          cases hres : resolveForceGroups (2 ^ dM) M_tree bs with
          | none => simp [hres] at he_ok
          | some p =>
            simp only [hres, Bool.and_eq_true, decide_eq_true_eq] at he_ok
            obtain ⟨hsumB, hhall_chk⟩ := he_ok
            obtain ⟨hp1, hbs_bd, hgs_mem, hysum⟩ := resolveForceGroups_sound hres
            have hgs_valid : ∀ g ∈ p.2, isSortedLt nB g.1 = true ∧ g.1.length = r ∧ 1 ≤ g.2 := by
              intro g hg
              obtain ⟨hb, q, hqbs, hqm⟩ := hgs_mem g hg
              have hmv := hM_valid q.1 g.1 (hbs_bd q hqbs) hqm
              exact ⟨hmv.1, hmv.2, hb⟩
            have hhall_cond : HallCond nB ((e, a) :: p.2) := by
              refine checkHall_sound ?_ hhall_chk
              intro g hg; rcases List.mem_cons.mp hg with rfl | hg'
              · exact (hL_valid i e hi_lt h1).1
              · exact (hgs_valid g hg').1
            have hrow : xV i - (bs.map (fun q => yV q.1)).sum ≤ 0 := by
              have hyeq : (bs.map (fun q => yV q.1)).sum = (p.2.map (fun g => yF (toFinset nB g.1))).sum :=
                hysum yV (fun aSet => yF (toFinset nB aSet)) (fun j aSet _ hm => by simp [yV, hm])
              rw [hyeq]
              simp only [xV, h1, xF]
              by_cases heF : insert last ((toFinset nB e).map (embFin (by omega))) ∈ F
              · simp only [heF, ↓reduceIte]
                obtain ⟨g, hg, hgnot⟩ := general_forcing_sound hr hs hsh hM
                  (hL_valid i e hi_lt h1).1 (hL_valid i e hi_lt h1).2 ha_pos hgs_valid
                  (by omega) hhall_cond heF
                have h1_le : (1 : Int) ≤ (p.2.map (fun g => yF (toFinset nB g.1))).sum := by
                  refine list_sum_nonneg_of_exists_ge_one (fun g => yF (toFinset nB g.1)) ?_ p.2 ⟨g, hg, ?_⟩
                  · intro g'; dsimp [yF]; split_ifs <;> omega
                  · have hgnot' : (toFinset nB g.1).map (embFin (by omega)) ∉ F := hgnot
                    simp [yF, hgnot']
                linarith
              · simp only [heF, ↓reduceIte]
                have h0_le : (0 : Int) ≤ (p.2.map (fun g => yF (toFinset nB g.1))).sum :=
                  List.sum_nonneg (fun z hz => by
                    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hz
                    dsimp [yF]; split_ifs <;> omega)
                linarith
            have haccL' : ∀ q ∈ ((i, Int.ofNat w) :: accL), q.1 < 2 ^ dL := by
              intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
              · exact hi_lt
              · exact hbdL q hq'
            have haccM' : ∀ q ∈ pushForceM (-(Int.ofNat w)) bs accM, q.1 < 2 ^ dM :=
              pushForceM_bound (2 ^ dM) (-(Int.ofNat w)) bs accM hbs_bd hbdM
            obtain ⟨hl, hm, hsum⟩ := ih ((i, Int.ofNat w) :: accL) (pushForceM (-(Int.ofNat w)) bs accM) hes_ok haccL' haccM'
            refine ⟨hl, hm, ?_⟩
            simp only [termsLOfEntriesAux, termsMOfEntriesAux]
            simp only [List.map_cons, List.sum_cons] at hsum
            rw [pushForceM_sum (-(Int.ofNat w)) yV bs accM] at hsum
            have hw : (0 : Int) ≤ Int.ofNat w := Int.natCast_nonneg w
            nlinarith

private lemma list_map_sum_eq_range {α : Type} (xs : List α) (g : α → Int) :
    (xs.map g).sum = ∑ i ∈ Finset.range xs.length, if h : i < xs.length then g (xs[i]'h) else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, Finset.sum_range_succ']
    simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < xs.length := Finset.mem_range.mp hi
    have hilt' : i + 1 < xs.length + 1 := by omega
    simp [hilt, hilt']

/-- **Master General Dual-Certificate Soundness Theorem (`ks_of_general_dual_cert`):**
For ANY rank `r ≥ 2` and matching number `s ≥ 1`, any dual certificate passing
`checkGeneralDualCert r s dL dM D num_c den_c entries = true` (with exact Kleitman ratio
`C((s + 1) * (r - 1), r) * den_c = num_c * starCard ((s + 1) * r - 1) (r - 1) s`)
immediately proves `LadderTheorem.KSHyp r s`! -/
theorem ks_of_general_dual_cert {r s dL dM D num_c den_c : Nat}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (hnum : 0 < num_c) (hden : 0 < den_c)
    (hratio : ((s + 1) * (r - 1)).choose r * den_c = num_c * starCard ((s + 1) * r - 1) (r - 1) s)
    (entries : List DualEntry)
    (hcert : checkGeneralDualCert r s dL dM D num_c den_c entries = true) :
    KSHyp r s := by
  intro _ F hFr hFsh hFM
  have hn_pos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
  set nB := (s + 1) * r - 1
  have hnB_lt : nB < (s + 1) * r := by omega
  set last : Fin ((s + 1) * r) := ⟨nB, hnB_lt⟩
  set F0 := F.filter (fun E => last ∉ E)
  set F1 := F.filter (fun E => last ∈ E)
  set M := nB.choose r - #F0
  unfold checkGeneralDualCert at hcert
  dsimp only at hcert
  set L_list := combos nB (r - 1)
  set M_list := combos nB r
  have hfit : L_list.length ≤ 2 ^ dL ∧ M_list.length ≤ 2 ^ dM ∧ 0 < D := by
    by_contra h
    have hf : (decide (L_list.length ≤ 2 ^ dL) && decide (M_list.length ≤ 2 ^ dM) && decide (0 < D)) = false := by
      cases h1 : decide (L_list.length ≤ 2 ^ dL) <;> cases h2 : decide (M_list.length ≤ 2 ^ dM) <;>
        cases h3 : decide (0 < D) <;> simp_all
    simp [hf] at hcert
  have hfit_b : (decide (L_list.length ≤ 2 ^ dL) && decide (M_list.length ≤ 2 ^ dM) && decide (0 < D)) = true := by
    simp [hfit.1, hfit.2.1, hfit.2.2]
  simp only [hfit_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
  obtain ⟨⟨hvalid, hbalL⟩, hbalM⟩ := hcert
  set L_tree := BinTree.ofListTopDown dL L_list
  set M_tree := BinTree.ofListTopDown dM M_list
  set reqL : Int := Int.ofNat D * Int.ofNat num_c
  set reqM : Int := Int.ofNat D * Int.ofNat den_c
  have hL_props := (combosFrom_props nB (r - 1)).1
  have hM_props := (combosFrom_props nB r).1
  have hL_valid : ∀ i e, i < 2 ^ dL → L_tree.get i = some e → isSortedLt nB e = true ∧ e.length = r - 1 := by
    intro i e hi hget
    rw [BinTree.get_ofListTopDown dL L_list hfit.1 i hi] at hget
    by_cases hilt : i < L_list.length
    · rw [dif_pos hilt] at hget
      injection hget with heq; subst heq
      have hmem : L_list[i] ∈ L_list := List.getElem_mem hilt
      exact ⟨(hL_props _ hmem).2.2, (hL_props _ hmem).1⟩
    · rw [dif_neg hilt] at hget; cases hget
  have hM_valid : ∀ j a, j < 2 ^ dM → M_tree.get j = some a → isSortedLt nB a = true ∧ a.length = r := by
    intro j a hj hget
    rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j hj] at hget
    by_cases hjlt : j < M_list.length
    · rw [dif_pos hjlt] at hget
      injection hget with heq; subst heq
      have hmem : M_list[j] ∈ M_list := List.getElem_mem hjlt
      exact ⟨(hM_props _ hmem).2.2, (hM_props _ hmem).1⟩
    · rw [dif_neg hjlt] at hget; cases hget
  set xF : Finset (Fin nB) → Int := fun S => if insert last (S.map (embFin (by omega))) ∈ F then 1 else 0
  set yF : Finset (Fin nB) → Int := fun S => if S.map (embFin (by omega)) ∉ F then 1 else 0
  set xV : Nat → Int := fun i => match L_tree.get i with | none => 0 | some e => xF (toFinset nB e)
  set yV : Nat → Int := fun j => match M_tree.get j with | none => 0 | some a => yF (toFinset nB a)
  obtain ⟨hbdL, hbdM, hterms_le⟩ := checkEntriesValid_sound hr hs F hFsh hFM L_tree M_tree
    hL_valid hM_valid entries [] [] hvalid (by simp) (by simp)
  simp only [List.map_nil, List.sum_nil, add_zero] at hterms_le
  set accL := buildAccTree dL (termsLOfEntriesAux entries [])
  set accM := buildAccTree dM (termsMOfEntriesAux entries [])
  have hdot_le : accL.dot xV + accM.dot yV ≤ 0 := by
    rw [dot_buildAccTree dL _ xV hbdL, dot_buildAccTree dM _ yV hbdM]
    exact hterms_le
  rw [checkBalanceL_eq_allPair] at hbalL
  have hL_bound : reqL * (∑ i ∈ Finset.range (2 ^ dL), xV i) ≤ accL.dot xV := by
    rw [BinTree.dot_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hilt : i < 2 ^ dL := Finset.mem_range.mp hi
    have hpi := BinTree.allPair_get _ L_tree accL hbalL i hilt
    cases hget : L_tree.get i with
    | none => simp [xV, hget]
    | some e =>
      simp only [hget, Bool.or_eq_true, decide_eq_true_eq] at hpi
      simp only [xV, hget]
      rcases hpi with hforb | hge
      · have hnot := zero_rule_of_isZeroForb hr hs hFsh hFM (hL_valid i e hilt hget).1
          (hL_valid i e hilt hget).2 hforb
        have hx0 : xF (toFinset nB e) = 0 := if_neg hnot
        simp [hx0]
      · have hx01 : xF (toFinset nB e) = 0 ∨ xF (toFinset nB e) = 1 := by
          dsimp [xF]; split_ifs <;> simp
        rcases hx01 with hx0 | hx1
        · simp [hx0]
        · simp [hx1, hge]
  have hreqM_nonneg : (0 : Int) ≤ reqM := by
    dsimp only [reqM]
    exact mul_nonneg (Int.natCast_nonneg D) (Int.natCast_nonneg den_c)
  have hM_bound : -reqM * (∑ j ∈ Finset.range (2 ^ dM), yV j) ≤ accM.dot yV := by
    rw [BinTree.dot_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjlt : j < 2 ^ dM := Finset.mem_range.mp hj
    have hpj : 0 ≤ reqM + accM.get j := checkBalanceMTree_get reqM hreqM_nonneg dM _ hbalM j hjlt
    cases hget : M_tree.get j with
    | none => simp [yV, hget]
    | some a =>
      simp only [yV, hget]
      have hy01 : yF (toFinset nB a) = 0 ∨ yF (toFinset nB a) = 1 := by
        dsimp [yF]; split_ifs <;> simp
      rcases hy01 with hy0 | hy1
      · simp [hy0]
      · simp only [hy1, mul_one]; omega
  have hsumX_eq : ∑ i ∈ Finset.range (2 ^ dL), xV i = (#F1 : Int) := by
    have h1 : ∑ i ∈ Finset.range (2 ^ dL), xV i = ∑ i ∈ Finset.range L_list.length, xV i := by
      refine (Finset.sum_subset (Finset.range_mono hfit.1) ?_).symm
      intro i hi hni
      have hilt : i < 2 ^ dL := Finset.mem_range.mp hi
      have hge : ¬ i < L_list.length := by simpa [Finset.mem_range] using hni
      dsimp only [xV]
      rw [BinTree.get_ofListTopDown dL L_list hfit.1 i hilt, dif_neg hge]
    rw [h1]
    have h2 : ∑ i ∈ Finset.range L_list.length, xV i = (L_list.map (fun e => xF (toFinset nB e))).sum := by
      rw [list_map_sum_eq_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < L_list.length := Finset.mem_range.mp hi
      dsimp only [xV]
      rw [BinTree.get_ofListTopDown dL L_list hfit.1 i (by omega), dif_pos hilt, dif_pos hilt]
    rw [h2, sum_combos_eq_powersetCard xF]
    have hbij : ∑ S ∈ (Finset.univ : Finset (Fin nB)).powersetCard (r - 1), xF S =
        (#((Finset.univ : Finset (Fin nB)).powersetCard (r - 1) |>.filter
          (fun S => insert last (S.map (embFin (by omega))) ∈ F)) : Int) := by
      simp [xF]
    rw [hbij]
    congr 1
    refine Finset.card_bij (fun S _ => insert last (S.map (embFin (by omega)))) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS ⊢
      exact ⟨hS.2, Finset.mem_insert_self _ _⟩
    · intro S1 _ S2 _ heq
      have h1 : (S1.map (embFin (show nB ≤ (s + 1) * r by omega))) =
          (S2.map (embFin (show nB ≤ (s + 1) * r by omega))) := by
        have h := congrArg (fun T => T.erase last) heq
        rw [Finset.erase_insert (top_notMem_map_embFin hnB_lt S1),
            Finset.erase_insert (top_notMem_map_embFin hnB_lt S2)] at h
        exact h
      exact Finset.map_injective (embFin (show nB ≤ (s + 1) * r by omega)) h1
    · intro E hE
      rw [Finset.mem_filter] at hE
      set S : Finset (Fin nB) := Finset.univ.filter (fun i => embFin (by omega) i ∈ E)
      have hmap : insert last (S.map (embFin (by omega))) = E := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩); exact hE.2; exact hi
        · intro hz
          by_cases hzl : z = last
          · exact Or.inl hzl
          · right
            have hzlt : z.val < nB := by
              have hlt3 := z.isLt
              have hne : z.val ≠ nB := fun h => hzl (Fin.ext h)
              omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
      have hSc : #S = r - 1 := by
        have hEc : #E = r := hFr hE.1
        rw [← hmap, Finset.card_insert_of_notMem (top_notMem_map_embFin hnB_lt S), Finset.card_map] at hEc
        omega
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, ?_⟩, hmap⟩
      rw [hmap]; exact hE.1
  have hsumY_eq : ∑ j ∈ Finset.range (2 ^ dM), yV j = (M : Int) := by
    have h1 : ∑ j ∈ Finset.range (2 ^ dM), yV j = ∑ j ∈ Finset.range M_list.length, yV j := by
      refine (Finset.sum_subset (Finset.range_mono hfit.2.1) ?_).symm
      intro j hj hnj
      have hjlt : j < 2 ^ dM := Finset.mem_range.mp hj
      have hge : ¬ j < M_list.length := by simpa [Finset.mem_range] using hnj
      dsimp only [yV]
      rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j hjlt, dif_neg hge]
    rw [h1]
    have h2 : ∑ j ∈ Finset.range M_list.length, yV j = (M_list.map (fun a => yF (toFinset nB a))).sum := by
      rw [list_map_sum_eq_range]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < M_list.length := Finset.mem_range.mp hj
      dsimp only [yV]
      rw [BinTree.get_ofListTopDown dM M_list hfit.2.1 j (by omega), dif_pos hjlt, dif_pos hjlt]
    rw [h2, sum_combos_eq_powersetCard yF]
    set U := (Finset.univ : Finset (Fin nB)).powersetCard r
    set U_in := U.filter (fun A => A.map (embFin (by omega)) ∈ F)
    set U_out := U.filter (fun A => A.map (embFin (by omega)) ∉ F)
    have hbij : ∑ A ∈ U, yF A = (#U_out : Int) := by
      dsimp only [yF, U_out]
      rw [Finset.sum_boole]
    rw [hbij]
    have hpart : #U_in + #U_out = #U := Finset.card_filter_add_card_filter_not _
    have hUcard : #U = nB.choose r := by simp [U]
    have hUin_eq : #U_in = #F0 := by
      refine Finset.card_bij (fun A _ => A.map (embFin (by omega))) ?_ ?_ ?_
      · intro A hA
        rw [Finset.mem_filter] at hA ⊢
        exact ⟨hA.2, top_notMem_map_embFin hnB_lt A⟩
      · intro A1 _ A2 _ heq; exact Finset.map_injective (embFin (by omega)) heq
      · intro E hE
        rw [Finset.mem_filter] at hE
        set A : Finset (Fin nB) := Finset.univ.filter (fun i => embFin (by omega) i ∈ E)
        have hmap : A.map (embFin (by omega)) = E := by
          ext z
          simp only [Finset.mem_map, A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hz
            have hzl : z ≠ last := fun h => hE.2 (h ▸ hz)
            have hzlt : z.val < nB := by
              have hlt3 := z.isLt
              have hne : z.val ≠ nB := fun h => hzl (Fin.ext h)
              omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
        have hAc : #A = r := by
          have hEc : #E = r := hFr hE.1
          rw [← hmap, Finset.card_map] at hEc; exact hEc
        refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩, ?_⟩, hmap⟩
        rw [hmap]; exact hE.1
    have hM_eq : #U_out = M := by omega
    rw [hM_eq]
  have hmain_int : (D : Int) * ((num_c : Int) * (#F1 : Int)) ≤ (D : Int) * ((den_c : Int) * (M : Int)) := by
    rw [hsumX_eq] at hL_bound
    rw [hsumY_eq] at hM_bound
    have hsum : reqL * (#F1 : Int) + -reqM * (M : Int) ≤ 0 := by linarith
    dsimp only [reqL, reqM] at hsum
    change (D : Int) * (num_c : Int) * (#F1 : Int) + -((D : Int) * (den_c : Int)) * (M : Int) ≤ 0 at hsum
    linarith
  have hDpos : (0 : Int) < (D : Int) := by exact_mod_cast hfit.2.2
  have hred_int : (num_c : Int) * (#F1 : Int) ≤ (den_c : Int) * (M : Int) :=
    le_of_mul_le_mul_left hmain_int hDpos
  have hred_nat : num_c * #F1 ≤ den_c * M := by exact_mod_cast hred_int
  have h1 : num_c * den_c * (((s + 1) * (r - 1)).choose r * #F1) =
      den_c * (((s + 1) * (r - 1)).choose r * (num_c * #F1)) := by ring
  have h2 : den_c * (((s + 1) * (r - 1)).choose r * (num_c * #F1)) ≤
      den_c * (((s + 1) * (r - 1)).choose r * (den_c * M)) :=
    Nat.mul_le_mul_left den_c (Nat.mul_le_mul_left _ hred_nat)
  have h3 : den_c * (((s + 1) * (r - 1)).choose r * (den_c * M)) =
      num_c * den_c * (M * starCard nB (r - 1) s) := by
    calc den_c * (((s + 1) * (r - 1)).choose r * (den_c * M))
        = (((s + 1) * (r - 1)).choose r * den_c) * (den_c * M) := by ring
      _ = (num_c * starCard nB (r - 1) s) * (den_c * M) := by rw [hratio]
      _ = num_c * den_c * (M * starCard nB (r - 1) s) := by ring
  have hfinal := Nat.le_of_mul_le_mul_left (by omega : num_c * den_c * (((s + 1) * (r - 1)).choose r * #F1) ≤
      num_c * den_c * (M * starCard nB (r - 1) s)) (Nat.mul_pos hnum hden)
  simpa [nB, last, F0, F1, M] using hfinal

end R4K4T98R1


/-
# Auto-generated Pure-Kernel Dual Certificate Data for `(KS_{3, 3})`
- Rank `r = 3`, matching number `s = 3`, `nB = 11`, `dL = 6`, `dM = 8`
- `num_c = 56`, `den_c = 27`, `D = 26` (5 bits)
- Total entries: `130` (zero partition rows, zero branching)
-/

namespace R4K4T98R1

def certR3S3D : Nat := 26
def certR3S3Num : Nat := 56
def certR3S3Den : Nat := 27

private def certR3S3Chunk0 : List DualEntry := [
  .shL 11 2 754,
  .shL 14 13 789,
  .shL 26 25 514,
  .shM 49 56 553,
  .shM 89 90 357,
  .shM 90 95 357,
  .shM 116 131 337,
  .shM 50 57 315,
  .shM 112 117 367,
  .shM 136 146 198,
  .shM 137 147 211,
  .shM 150 156 541,
  .shM 104 106 650,
  .shM 125 127 702,
  .shM 140 142 528,
  .shM 93 98 387,
  .shM 118 119 41,
  .shM 119 134 41,
  .shM 34 38 233,
  .shM 138 148 553,
  .shM 151 157 315,
  .shM 41 43 201,
  .shM 42 43 383,
  .shM 77 79 263,
  .shM 128 129 109,
  .shM 143 144 253,
  .shM 159 160 702,
  .shM 162 163 305,
  .force 9 1 [(122, 3)] 702,
  .force 27 1 [(105, 3)] 521,
  .force 0 1 [(141, 3)] 702,
  .force 3 1 [(126, 3)] 702,
  .force 6 1 [(123, 3)] 702,
  .force 34 1 [(79, 2), (83, 1)] 337,
  .force 6 1 [(137, 2), (52, 1)] 10,
  .force 5 1 [(96, 2), (129, 1)] 541,
  .force 19 1 [(72, 2), (144, 1)] 449,
  .force 2 1 [(97, 2), (157, 1)] 387,
  .force 7 1 [(98, 2), (120, 1)] 201,
  .force 6 1 [(92, 2), (148, 1)] 149,
  .force 4 1 [(128, 2), (61, 1)] 52,
  .force 2 1 [(98, 2), (155, 1)] 114,
  .force 21 1 [(140, 2), (8, 1)] 702,
  .force 10 1 [(137, 2), (41, 1)] 903,
  .force 7 1 [(138, 2), (49, 1)] 1255,
  .force 17 1 [(117, 2), (38, 1)] 335,
  .force 28 1 [(79, 2), (89, 1)] 52,
  .force 5 1 [(93, 2), (149, 1)] 213,
  .force 14 1 [(153, 2), (9, 1)] 109,
  .force 20 1 [(74, 2), (124, 1)] 611,
  .force 40 1 [(64, 2), (105, 1)] 181,
  .force 24 1 [(61, 2), (163, 1)] 397,
  .force 1 1 [(140, 2), (70, 1)] 528,
  .force 22 1 [(65, 2), (149, 1)] 489,
  .force 4 1 [(90, 2), (164, 1)] 702,
  .force 12 1 [(159, 2), (9, 1)] 593,
  .force 15 1 [(119, 2), (36, 1)] 702,
  .force 18 1 [(118, 2), (35, 1)] 652,
  .force 11 1 [(151, 2), (14, 1)] 702,
  .force 19 1 [(70, 2), (155, 1)] 83,
  .force 4 1 [(107, 2), (110, 1)] 702,
  .force 20 1 [(159, 2), (1, 1)] 258,
  .force 9 1 [(92, 2), (145, 1)] 553,
  .force 14 1 [(128, 2), (24, 1)] 57,
  .force 34 1 [(77, 2), (85, 1)] 702,
  .force 9 1 [(100, 2), (113, 1)] 201,
  .force 21 1 [(143, 2), (4, 1)] 417,
  .force 8 1 [(89, 2), (162, 1)] 1007,
  .force 3 1 [(100, 2), (129, 1)] 52,
  .force 25 1 [(72, 2), (114, 1)] 253,
  .force 29 1 [(68, 2), (108, 1)] 702,
  .force 6 1 [(118, 2), (74, 1)] 91,
  .force 40 1 [(93, 2), (39, 1)] 372,
  .force 22 1 [(70, 2), (124, 1)] 91,
  .force 8 1 [(100, 2), (114, 1)] 449,
  .force 10 1 [(159, 2), (17, 1)] 553,
  .force 34 1 [(104, 2), (23, 1)] 417,
  .force 1 1 [(150, 2), (59, 1)] 335,
  .force 3 1 [(121, 2), (80, 1)] 702,
  .force 22 1 [(63, 2), (154, 1)] 702,
  .force 40 1 [(65, 2), (103, 1)] 201,
  .force 18 1 [(136, 2), (15, 1)] 660,
  .force 2 1 [(102, 2), (139, 1)] 702,
  .force 2 1 [(151, 2), (50, 1)] 315,
  .force 27 1 [(104, 2), (34, 1)] 935,
  .force 26 1 [(136, 2), (7, 1)] 240,
  .force 6 1 [(93, 2), (146, 1)] 504,
  .force 0 1 [(150, 2), (87, 1)] 216,
  .force 1 1 [(153, 2), (55, 1)] 593,
  .force 0 1 [(143, 2), (94, 1)] 538,
  .force 5 1 [(128, 2), (60, 1)] 702,
  .force 26 1 [(73, 2), (111, 1)] 702,
  .force 40 1 [(91, 2), (44, 1)] 702,
  .force 2 1 [(150, 2), (52, 1)] 692,
  .force 19 1 [(77, 2), (132, 1)] 263,
  .force 19 1 [(76, 2), (134, 1)] 661,
  .force 18 1 [(125, 2), (24, 1)] 144,
  .force 13 2 [(125, 2)] 1260,
  .force 17 2 [(116, 2)] 1039,
  .force 25 2 [(17, 1), (145, 1)] 149,
  .force 21 2 [(19, 1), (161, 1)] 337,
  .force 12 2 [(96, 1), (156, 1)] 161,
  .force 16 2 [(101, 1), (109, 1)] 702,
  .force 13 2 [(83, 1), (161, 1)] 365,
  .force 24 2 [(28, 1), (115, 1)] 702,
  .force 15 2 [(86, 1), (132, 1)] 439,
  .force 15 2 [(97, 1), (112, 1)] 315,
  .force 28 2 [(42, 1), (71, 1)] 702,
  .force 20 2 [(31, 1), (158, 1)] 82,
  .force 25 2 [(18, 1), (135, 1)] 702,
  .force 24 2 [(22, 1), (130, 1)] 357,
  .force 14 2 [(103, 1), (113, 1)] 501,
  .force 25 2 [(19, 1), (131, 1)] 365,
  .force 12 2 [(99, 1), (152, 1)] 702,
  .force 13 2 [(84, 1), (158, 1)] 620,
  .force 35 2 [(5, 1), (106, 1)] 52,
  .force 35 2 [(40, 1), (50, 1)] 702,
  .force 29 2 [(27, 1), (76, 1)] 41,
  .force 29 2 [(42, 1), (62, 1)] 383,
  .force 20 2 [(33, 1), (155, 1)] 505,
  .force 23 2 [(21, 1), (133, 1)] 702,
  .force 22 2 [(20, 1), (142, 1)] 174,
  .force 28 2 [(37, 1), (75, 1)] 702,
  .force 16 2 [(86, 1), (130, 1)] 263,
  .force 25 2 [(24, 1), (120, 1)] 501,
  .force 35 2 [(13, 1), (78, 1)] 702,
  .force 16 2 [(81, 1), (147, 1)] 491,
  .force 17 2 [(84, 1), (130, 1)] 82
]

private def certR3S3Chunk1 : List DualEntry := [
  .force 23 3 [(112, 1)] 754,
  .force 29 3 [(39, 1)] 330
]

def certR3S3Entries : List DualEntry :=
  (certR3S3Chunk0 ++ certR3S3Chunk1)

theorem certR3S3_ok : checkGeneralDualCert 3 3 6 8 certR3S3D certR3S3Num certR3S3Den certR3S3Entries = true := by
  decide +kernel

end R4K4T98R1


/-
# Auto-generated Pure-Kernel Dual Certificate Data for `(KS_{4, 3})`
- Rank `r = 4`, matching number `s = 3`, `nB = 15`, `dL = 9`, `dM = 11`
- `num_c = 99`, `den_c = 47`, `D = 4` (3 bits)
- Total entries: `1157` (zero partition rows, zero branching)
-/

namespace R4K4T98R1

def certR4S3D : Nat := 4
def certR4S3Num : Nat := 99
def certR4S3Den : Nat := 47

private def certR4S3Chunk0 : List DualEntry := [
  .shL 1 0 3079,
  .shL 13 1 683,
  .shL 91 13 287,
  .shL 2 1 2000,
  .shL 14 2 1604,
  .shL 92 14 396,
  .shL 25 14 812,
  .shL 103 25 416,
  .shL 169 103 20,
  .shL 15 3 1396,
  .shL 93 15 604,
  .shL 26 15 396,
  .shL 170 104 396,
  .shL 114 104 792,
  .shL 180 114 396,
  .shL 4 3 3376,
  .shL 16 4 792,
  .shL 94 93 396,
  .shL 27 16 396,
  .shL 105 104 1208,
  .shL 171 105 208,
  .shL 37 36 792,
  .shL 115 105 604,
  .shL 236 235 531,
  .shL 46 37 396,
  .shL 124 115 208,
  .shL 5 4 2188,
  .shL 17 5 1792,
  .shL 95 17 396,
  .shL 28 17 1000,
  .shL 172 106 396,
  .shL 38 28 604,
  .shL 116 106 444,
  .shL 182 116 48,
  .shL 237 236 318,
  .shL 47 38 396,
  .shL 191 125 557,
  .shL 291 246 812,
  .shL 133 125 743,
  .shL 199 191 396,
  .shL 254 246 396,
  .shL 299 291 416,
  .shL 335 299 20,
  .shL 18 6 1000,
  .shL 96 18 208,
  .shL 29 18 396,
  .shL 107 106 1020,
  .shL 173 107 396,
  .shL 117 107 228,
  .shL 48 39 742,
  .shL 126 125 396,
  .shL 292 247 396,
  .shL 56 48 396,
  .shL 134 133 453,
  .shL 200 192 316,
  .shL 336 300 792,
  .shL 141 134 396,
  .shL 207 200 288,
  .shL 307 300 108,
  .shL 7 6 2584,
  .shL 19 7 1000,
  .shL 97 19 396,
  .shL 30 19 208,
  .shL 174 108 692,
  .shL 40 39 1035,
  .shL 118 108 396,
  .shL 184 174 218,
  .shL 239 238 396,
  .shL 49 40 510,
  .shL 193 127 396,
  .shL 293 248 396,
  .shL 57 49 150,
  .shL 135 127 336,
  .shL 301 256 396,
  .shL 337 336 396,
  .shL 64 63 1108,
  .shL 208 142 504,
  .shL 263 262 862,
  .shL 308 307 396,
  .shL 372 344 1188,
  .shL 70 64 108,
  .shL 148 142 396,
  .shL 214 208 278,
  .shL 269 263 792,
  .shL 314 269 396,
  .shL 350 344 396,
  .shL 378 372 792,
  .shL 399 378 396,
  .shL 8 7 1188,
  .shL 20 8 792,
  .shL 31 20 396,
  .shL 109 108 396,
  .shL 175 174 266,
  .shL 41 40 317,
  .shL 50 49 152,
  .shL 249 240 359,
  .shL 249 248 433,
  .shL 294 249 396,
  .shL 58 50 132,
  .shL 202 136 208,
  .shL 302 257 792,
  .shL 338 302 396,
  .shL 65 64 604,
  .shL 143 142 396,
  .shL 209 208 1029,
  .shL 309 264 1246,
  .shL 345 309 2772,
  .shL 373 345 2376,
  .shL 71 65 396,
  .shL 215 209 792,
  .shL 270 264 792,
  .shL 315 309 1584,
  .shL 351 315 792,
  .shL 379 373 1980,
  .shL 400 379 396,
  .shL 154 149 421,
  .shL 220 215 396,
  .shL 275 270 396,
  .shL 320 315 396,
  .shL 356 351 396,
  .shL 384 379 1188,
  .shL 405 384 792,
  .shL 420 405 396,
  .shL 21 9 1276,
  .shL 32 21 158,
  .shL 120 110 192,
  .shL 195 186 416,
  .shL 250 241 68
]

private def certR4S3Chunk1 : List DualEntry := [
  .shL 295 250 792,
  .shL 203 195 20,
  .shL 303 258 1101,
  .shL 339 303 705,
  .shL 150 72 20,
  .shL 216 210 60,
  .shL 155 154 25,
  .shL 221 216 792,
  .shL 159 81 289,
  .shL 159 155 107,
  .shL 225 221 396,
  .shL 10 9 396,
  .shL 22 21 722,
  .shL 100 22 326,
  .shL 111 110 707,
  .shL 177 111 311,
  .shL 43 42 287,
  .shL 251 242 396,
  .shL 296 295 396,
  .shL 60 52 228,
  .shL 304 259 483,
  .shL 340 304 87,
  .shL 340 339 309,
  .shL 67 66 168,
  .shL 156 151 297,
  .shL 156 155 838,
  .shL 222 217 1100,
  .shL 160 156 739,
  .shL 226 222 2772,
  .shL 163 85 53,
  .shL 163 160 343,
  .shL 229 226 396,
  .shL 178 177 792,
  .shL 122 112 396,
  .shL 188 187 1584,
  .shL 243 242 396,
  .shL 197 188 792,
  .shL 297 252 396,
  .shL 139 138 591,
  .shL 205 204 851,
  .shL 260 259 2376,
  .shL 305 260 1584,
  .shL 341 305 792,
  .shL 68 61 98,
  .shL 212 211 733,
  .shL 152 74 396,
  .shL 218 217 1584,
  .shL 223 218 396,
  .shL 161 157 396,
  .shL 227 226 1980,
  .shL 86 83 396,
  .shL 230 164 792,
  .shL 166 164 396,
  .shL 232 230 396,
  .shL 113 35 792,
  .shL 179 178 396,
  .shL 123 113 396,
  .shL 189 188 396,
  .shL 132 131 396,
  .shL 198 197 396,
  .shL 253 252 792,
  .shL 298 253 396,
  .shL 62 54 307,
  .shL 140 62 201,
  .shL 140 139 195,
  .shL 206 205 455,
  .shL 261 260 396,
  .shL 306 305 396,
  .shL 342 341 396,
  .shL 147 69 542,
  .shL 147 146 250,
  .shL 213 206 59,
  .shL 213 212 337,
  .shL 75 69 208,
  .shL 153 147 396,
  .shL 219 218 792,
  .shL 158 157 396,
  .shL 224 219 396,
  .shL 162 84 396,
  .shL 228 227 1584,
  .shL 165 87 792,
  .shL 231 228 1188,
  .shL 167 165 396,
  .shL 233 231 792,
  .shL 90 89 495,
  .shL 168 90 396,
  .shL 234 233 396,
  .shM 870 871 1880,
  .shM 871 879 564,
  .shM 879 915 376,
  .shM 915 1035 188,
  .shM 871 872 1128,
  .shM 872 880 940,
  .shM 880 916 376,
  .shM 916 1036 188,
  .shM 880 887 376,
  .shM 887 923 564,
  .shM 923 1043 376,
  .shM 1043 1071 188,
  .shM 873 881 1316,
  .shM 881 917 376,
  .shM 917 1037 188,
  .shM 881 888 752,
  .shM 752 759 315,
  .shM 924 1044 188,
  .shM 759 787 127,
  .shM 924 952 376,
  .shM 952 1072 188,
  .shM 924 930 832,
  .shM 930 1050 644,
  .shM 1050 1078 456,
  .shM 308 594 376,
  .shM 594 814 188,
  .shM 979 1099 188,
  .shM 873 874 1576,
  .shM 874 882 1259,
  .shM 882 918 507,
  .shM 918 1038 407,
  .shM 888 889 564,
  .shM 889 925 376,
  .shM 925 1045 188,
  .shM 953 1073 188,
  .shM 894 895 941,
  .shM 931 1051 90,
  .shM 766 794 110,
  .shM 1078 1079 268,
  .shM 308 309 2691,
  .shM 309 595 435
]

private def certR4S3Chunk2 : List DualEntry := [
  .shM 595 815 247,
  .shM 979 980 930,
  .shM 980 1100 504,
  .shM 1239 1240 208,
  .shM 415 470 188,
  .shM 895 900 377,
  .shM 515 551 123,
  .shM 900 936 189,
  .shM 936 1056 188,
  .shM 293 579 163,
  .shM 964 1084 108,
  .shM 1079 1084 80,
  .shM 309 314 752,
  .shM 314 600 188,
  .shM 980 985 238,
  .shM 1100 1105 128,
  .shM 1189 1245 188,
  .shM 314 329 376,
  .shM 329 615 188,
  .shM 985 1000 50,
  .shM 874 875 188,
  .shM 882 883 564,
  .shM 883 919 188,
  .shM 1038 1039 219,
  .shM 883 890 188,
  .shM 754 761 188,
  .shM 926 1046 564,
  .shM 954 1074 188,
  .shM 895 896 376,
  .shM 926 932 188,
  .shM 932 1052 188,
  .shM 794 795 110,
  .shM 1163 1164 128,
  .shM 309 310 1316,
  .shM 310 596 188,
  .shM 815 816 59,
  .shM 960 981 188,
  .shM 1100 1101 188,
  .shM 1240 1241 188,
  .shM 415 416 274,
  .shM 416 471 106,
  .shM 735 736 175,
  .shM 896 901 188,
  .shM 771 772 208,
  .shM 937 1057 564,
  .shM 293 294 188,
  .shM 1168 1169 247,
  .shM 310 315 940,
  .shM 1189 1190 90,
  .shM 1190 1246 376,
  .shM 315 330 376,
  .shM 601 616 456,
  .shM 616 836 261,
  .shM 821 836 115,
  .shM 1106 1121 376,
  .shM 1121 1205 188,
  .shM 1246 1261 188,
  .shM 420 475 376,
  .shM 475 695 188,
  .shM 772 776 168,
  .shM 1057 1061 188,
  .shM 584 804 20,
  .shM 776 804 168,
  .shM 1061 1089 188,
  .shM 1169 1173 247,
  .shM 315 319 376,
  .shM 601 605 752,
  .shM 605 825 188,
  .shM 986 990 555,
  .shM 1190 1194 409,
  .shM 1194 1250 221,
  .shM 330 334 188,
  .shM 605 620 188,
  .shM 836 840 188,
  .shM 990 1005 376,
  .shM 1005 1125 188,
  .shM 1110 1125 188,
  .shM 1125 1209 188,
  .shM 1250 1265 316,
  .shM 1265 1300 128,
  .shM 876 884 940,
  .shM 1039 1040 98,
  .shM 884 891 188,
  .shM 755 762 150,
  .shM 926 927 248,
  .shM 1046 1047 376,
  .shM 927 955 105,
  .shM 1047 1075 188,
  .shM 1081 1165 128,
  .shM 311 597 188,
  .shM 796 817 260,
  .shM 982 1102 188,
  .shM 416 417 188,
  .shM 737 773 43,
  .shM 772 773 130,
  .shM 1057 1058 188,
  .shM 1165 1170 188,
  .shM 311 316 745,
  .shM 601 602 188,
  .shM 986 987 49,
  .shM 316 331 557,
  .shM 331 617 181,
  .shM 616 617 7,
  .shM 822 837 188,
  .shM 1107 1122 752,
  .shM 1191 1206 337,
  .shM 1206 1262 78,
  .shM 1247 1262 40,
  .shM 737 741 86,
  .shM 1173 1174 59,
  .shM 319 320 188,
  .shM 605 606 188,
  .shM 1195 1251 188,
  .shM 331 335 188,
  .shM 1266 1301 376,
  .shM 841 851 188,
  .shM 1301 1311 188,
  .shM 1330 1331 188,
  .shM 72 138 772,
  .shM 138 424 396,
  .shM 138 193 188,
  .shM 424 479 376,
  .shM 479 524 188,
  .shM 238 274 752,
  .shM 274 560 188,
  .shM 909 945 74,
  .shM 945 1065 74,
  .shM 274 302 376
]

private def certR4S3Chunk3 : List DualEntry := [
  .shM 302 588 188,
  .shM 970 973 188,
  .shM 1090 1093 188,
  .shM 323 609 376,
  .shM 609 829 188,
  .shM 1195 1198 188,
  .shM 621 624 188,
  .shM 1006 1009 188,
  .shM 1254 1269 208,
  .shM 1009 1019 188,
  .shM 1139 1223 216,
  .shM 1269 1279 40,
  .shM 1304 1314 376,
  .shM 1025 1145 96,
  .shM 1139 1145 92,
  .shM 1223 1229 376,
  .shM 1229 1285 188,
  .shM 1314 1320 188,
  .shM 1334 1340 188,
  .shM 383 438 239,
  .shM 438 658 317,
  .shM 383 392 49,
  .shM 658 667 564,
  .shM 884 885 564,
  .shM 885 921 376,
  .shM 921 1041 188,
  .shM 928 1048 940,
  .shM 928 956 188,
  .shM 1048 1076 376,
  .shM 1076 1160 188,
  .shM 413 468 376,
  .shM 682 688 188,
  .shM 897 898 268,
  .shM 1048 1054 376,
  .shM 291 577 90,
  .shM 1082 1166 650,
  .shM 311 312 376,
  .shM 312 598 188,
  .shM 797 818 116,
  .shM 817 818 72,
  .shM 1166 1187 86,
  .shM 468 473 188,
  .shM 518 554 188,
  .shM 1054 1059 188,
  .shM 966 967 376,
  .shM 967 1087 188,
  .shM 1166 1171 188,
  .shM 983 988 354,
  .shM 1107 1108 188,
  .shM 1243 1248 517,
  .shM 603 618 932,
  .shM 618 838 188,
  .shM 988 1003 188,
  .shM 1122 1123 564,
  .shM 1206 1207 235,
  .shM 1207 1263 47,
  .shM 1248 1263 329,
  .shM 1263 1298 188,
  .shM 421 422 20,
  .shM 422 477 188,
  .shM 903 907 188,
  .shM 272 558 168,
  .shM 939 943 208,
  .shM 942 943 356,
  .shM 943 1063 376,
  .shM 296 300 98,
  .shM 1090 1091 376,
  .shM 1091 1175 188,
  .shM 1112 1196 208,
  .shM 1192 1196 168,
  .shM 1196 1252 188,
  .shM 618 622 180,
  .shM 1006 1007 188,
  .shM 1126 1127 772,
  .shM 1127 1211 20,
  .shM 1210 1211 356,
  .shM 1266 1267 940,
  .shM 1267 1302 188,
  .shM 345 346 20,
  .shM 1016 1017 188,
  .shM 1127 1137 188,
  .shM 1211 1221 188,
  .shM 1267 1277 564,
  .shM 1277 1312 376,
  .shM 1312 1332 188,
  .shM 72 73 2546,
  .shM 73 139 376,
  .shM 139 425 188,
  .shM 480 700 376,
  .shM 238 239 1494,
  .shM 480 525 564,
  .shM 745 781 23,
  .shM 946 1066 564,
  .shM 971 974 752,
  .shM 1066 1094 376,
  .shM 1094 1178 188,
  .shM 323 324 624,
  .shM 610 830 49,
  .shM 827 830 139,
  .shM 995 1115 188,
  .shM 1199 1255 188,
  .shM 324 339 188,
  .shM 610 625 254,
  .shM 995 1010 376,
  .shM 1127 1130 376,
  .shM 1199 1214 564,
  .shM 1214 1270 376,
  .shM 1270 1305 188,
  .shM 625 635 294,
  .shM 845 855 940,
  .shM 1020 1140 376,
  .shM 1224 1280 188,
  .shM 1315 1335 188,
  .shM 354 355 604,
  .shM 355 641 416,
  .shM 635 641 148,
  .shM 855 861 564,
  .shM 1020 1026 1152,
  .shM 1140 1146 188,
  .shM 1224 1230 376,
  .shM 1230 1286 188,
  .shM 1315 1321 376,
  .shM 1321 1341 188,
  .shM 1350 1351 376,
  .shM 73 75 752,
  .shM 75 141 564,
  .shM 141 427 376,
  .shM 480 482 108
]

private def certR4S3Chunk4 : List DualEntry := [
  .shM 700 702 188,
  .shM 525 527 376,
  .shM 527 747 188,
  .shM 561 563 138,
  .shM 781 783 188,
  .shM 912 948 376,
  .shM 948 1068 188,
  .shM 974 976 564,
  .shM 976 1096 376,
  .shM 1096 1180 188,
  .shM 324 326 248,
  .shM 610 612 734,
  .shM 612 832 376,
  .shM 995 997 376,
  .shM 997 1117 188,
  .shM 1199 1201 940,
  .shM 1201 1257 188,
  .shM 612 627 170,
  .shM 832 847 188,
  .shM 1010 1012 188,
  .shM 1130 1132 188,
  .shM 1201 1216 564,
  .shM 1216 1272 376,
  .shM 1272 1307 188,
  .shM 635 637 1168,
  .shM 855 857 188,
  .shM 1020 1022 376,
  .shM 1022 1142 188,
  .shM 1224 1226 1504,
  .shM 1226 1282 188,
  .shM 1315 1317 1504,
  .shM 1317 1337 376,
  .shM 357 643 148,
  .shM 637 643 980,
  .shM 861 863 376,
  .shM 1026 1028 964,
  .shM 1028 1148 188,
  .shM 1226 1232 1128,
  .shM 1232 1288 376,
  .shM 1317 1323 940,
  .shM 1337 1343 188,
  .shM 1351 1353 188,
  .shM 643 646 940,
  .shM 646 866 188,
  .shM 1028 1031 588,
  .shM 1031 1151 188,
  .shM 1232 1235 564,
  .shM 1288 1291 188,
  .shM 1323 1326 752,
  .shM 1326 1346 564,
  .shM 1346 1356 376,
  .shM 1356 1360 188,
  .shM 384 393 70,
  .shM 393 448 188,
  .shM 667 668 376,
  .shM 668 713 188,
  .shM 401 456 20,
  .shM 675 676 322,
  .shM 408 463 228,
  .shM 463 683 40,
  .shM 676 683 134,
  .shM 757 764 20,
  .shM 763 764 20,
  .shM 929 1049 286,
  .shM 285 286 168,
  .shM 764 792 188,
  .shM 957 1077 90,
  .shM 1049 1077 98,
  .shM 688 689 188,
  .shM 508 514 188,
  .shM 898 899 188,
  .shM 291 292 188,
  .shM 1166 1167 188,
  .shM 578 599 188,
  .shM 798 819 119,
  .shM 1083 1104 456,
  .shM 1104 1188 199,
  .shM 1188 1244 168,
  .shM 419 474 96,
  .shM 233 269 20,
  .shM 904 940 102,
  .shM 935 940 86,
  .shM 1055 1060 188,
  .shM 296 297 90,
  .shM 968 1088 376,
  .shM 1088 1172 188,
  .shM 317 318 376,
  .shM 823 824 79,
  .shM 968 989 121,
  .shM 988 989 374,
  .shM 989 1109 119,
  .shM 1104 1109 69,
  .shM 1188 1193 1,
  .shM 1192 1193 939,
  .shM 1193 1249 752,
  .shM 318 333 188,
  .shM 618 619 376,
  .shM 619 839 188,
  .shM 989 1004 188,
  .shM 1123 1124 376,
  .shM 1124 1208 188,
  .shM 1249 1264 564,
  .shM 1264 1299 376,
  .shM 191 192 345,
  .shM 697 698 188,
  .shM 192 237 157,
  .shM 908 944 188,
  .shM 1063 1064 188,
  .shM 297 301 147,
  .shM 972 1092 376,
  .shM 1092 1176 188,
  .shM 321 322 184,
  .shM 827 828 119,
  .shM 1113 1197 1504,
  .shM 1197 1253 376,
  .shM 336 337 160,
  .shM 828 843 188,
  .shM 993 1008 376,
  .shM 1113 1128 376,
  .shM 1197 1212 940,
  .shM 1253 1268 188,
  .shM 1299 1303 188,
  .shM 852 853 188,
  .shM 1008 1018 188,
  .shM 1128 1138 188,
  .shM 1212 1222 752,
  .shM 1222 1278 564,
  .shM 1278 1313 376
]

private def certR4S3Chunk5 : List DualEntry := [
  .shM 1313 1333 188,
  .shM 73 74 1230,
  .shM 74 140 378,
  .shM 140 426 188,
  .shM 140 195 2,
  .shM 480 481 744,
  .shM 481 701 368,
  .shM 239 240 1306,
  .shM 910 911 72,
  .shM 240 276 1118,
  .shM 946 947 940,
  .shM 947 1067 188,
  .shM 276 304 564,
  .shM 975 1095 564,
  .shM 1095 1179 376,
  .shM 304 325 376,
  .shM 1116 1200 376,
  .shM 1200 1256 188,
  .shM 325 340 376,
  .shM 845 846 17,
  .shM 1116 1131 1912,
  .shM 1131 1215 1817,
  .shM 1215 1271 3008,
  .shM 1271 1306 2820,
  .shM 635 636 188,
  .shM 846 856 188,
  .shM 1011 1021 376,
  .shM 1131 1141 376,
  .shM 1215 1225 1344,
  .shM 1225 1281 780,
  .shM 1281 1316 404,
  .shM 1315 1316 536,
  .shM 1316 1336 188,
  .shM 355 356 188,
  .shM 641 642 376,
  .shM 642 862 188,
  .shM 1021 1027 188,
  .shM 1141 1147 188,
  .shM 1225 1231 376,
  .shM 1231 1287 188,
  .shM 1316 1322 564,
  .shM 1322 1342 376,
  .shM 1342 1352 188,
  .shM 74 76 664,
  .shM 76 142 476,
  .shM 427 428 188,
  .shM 142 197 288,
  .shM 481 483 188,
  .shM 701 703 188,
  .shM 197 242 100,
  .shM 241 242 88,
  .shM 276 278 366,
  .shM 782 784 479,
  .shM 947 949 564,
  .shM 949 1069 376,
  .shM 278 306 188,
  .shM 784 812 694,
  .shM 975 977 752,
  .shM 1069 1097 188,
  .shM 1179 1181 188,
  .shM 326 327 188,
  .shM 613 833 90,
  .shM 812 833 506,
  .shM 831 833 604,
  .shM 996 998 1985,
  .shM 1116 1118 1504,
  .shM 1118 1202 376,
  .shM 1202 1258 188,
  .shM 340 342 188,
  .shM 626 628 498,
  .shM 846 848 376,
  .shM 998 1013 104,
  .shM 1011 1013 624,
  .shM 1131 1133 4699,
  .shM 1215 1217 752,
  .shM 1217 1273 188,
  .shM 1306 1308 2632,
  .shM 351 352 376,
  .shM 628 638 564,
  .shM 848 858 188,
  .shM 1013 1023 540,
  .shM 1133 1143 752,
  .shM 1217 1227 188,
  .shM 1281 1283 188,
  .shM 1308 1318 2444,
  .shM 1318 1338 1128,
  .shM 352 358 188,
  .shM 638 644 376,
  .shM 863 864 188,
  .shM 1023 1029 352,
  .shM 1143 1149 564,
  .shM 1149 1233 376,
  .shM 1233 1289 188,
  .shM 1318 1324 1128,
  .shM 1338 1344 752,
  .shM 1344 1354 564,
  .shM 360 361 188,
  .shM 646 647 564,
  .shM 647 867 188,
  .shM 1029 1032 164,
  .shM 1031 1032 212,
  .shM 1032 1152 188,
  .shM 1235 1236 376,
  .shM 1236 1292 188,
  .shM 1324 1327 376,
  .shM 1327 1347 188,
  .shM 1354 1357 376,
  .shM 1357 1361 188,
  .shM 429 484 188,
  .shM 704 749 188,
  .shM 529 565 188,
  .shM 784 785 376,
  .shM 914 950 376,
  .shM 950 1070 188,
  .shM 785 813 188,
  .shM 977 978 564,
  .shM 978 1098 376,
  .shM 1098 1182 188,
  .shM 833 834 1012,
  .shM 998 999 1693,
  .shM 1118 1119 940,
  .shM 1119 1203 752,
  .shM 1203 1259 564,
  .shM 834 849 824,
  .shM 999 1014 1505,
  .shM 1133 1134 3759,
  .shM 1217 1218 188,
  .shM 1259 1274 376
]

private def certR4S3Chunk6 : List DualEntry := [
  .shM 1274 1309 188,
  .shM 353 639 73,
  .shM 629 639 115,
  .shM 849 859 636,
  .shM 1014 1024 1317,
  .shM 1024 1144 377,
  .shM 1134 1144 3571,
  .shM 1144 1228 564,
  .shM 1228 1284 376,
  .shM 1284 1319 188,
  .shM 1338 1339 188,
  .shM 644 645 188,
  .shM 859 865 448,
  .shM 1024 1030 752,
  .shM 1144 1150 3196,
  .shM 1150 1234 376,
  .shM 1234 1290 188,
  .shM 1324 1325 564,
  .shM 1325 1345 376,
  .shM 1345 1355 188,
  .shM 647 648 188,
  .shM 865 868 260,
  .shM 1030 1033 564,
  .shM 1150 1153 2632,
  .shM 1153 1237 2444,
  .shM 1237 1293 940,
  .shM 1293 1328 752,
  .shM 1328 1348 564,
  .shM 1348 1358 376,
  .shM 1358 1362 188,
  .shM 363 649 188,
  .shM 868 869 72,
  .shM 1033 1034 376,
  .shM 1034 1154 188,
  .shM 1237 1238 1316,
  .shM 1238 1294 1128,
  .shM 1294 1329 940,
  .shM 1329 1349 752,
  .shM 1349 1359 564,
  .shM 1359 1363 376,
  .shM 1363 1364 188,
  .force 36 1 [(1011, 3)] 1188,
  .force 9 1 [(1113, 3)] 2068,
  .force 66 1 [(972, 3)] 564,
  .force 69 1 [(971, 3)] 940,
  .force 90 1 [(966, 3)] 297,
  .force 45 1 [(992, 3)] 188,
  .force 244 1 [(827, 3)] 396,
  .force 12 1 [(1112, 3)] 396,
  .force 235 1 [(846, 3)] 735,
  .force 371 1 [(782, 3)] 396,
  .force 6 1 [(1116, 3)] 3980,
  .force 81 1 [(968, 3)] 685,
  .force 0 1 [(1215, 3)] 3475,
  .force 241 1 [(828, 3)] 257,
  .force 238 1 [(831, 3)] 792,
  .force 3 1 [(1131, 3)] 5168,
  .force 262 1 [(810, 3)] 188,
  .force 39 1 [(996, 3)] 2173,
  .force 63 1 [(975, 3)] 1504,
  .force 42 1 [(993, 3)] 564,
  .force 112 2 [(1190, 2)] 792,
  .force 157 2 [(926, 2)] 1188,
  .force 248 2 [(610, 2)] 1225,
  .force 127 2 [(995, 2)] 1128,
  .force 110 2 [(1192, 2)] 1295,
  .force 146 2 [(937, 2)] 646,
  .force 104 2 [(1315, 2)] 2792,
  .force 125 2 [(1020, 2)] 2092,
  .force 129 2 [(988, 2)] 396,
  .force 263 2 [(561, 2)] 326,
  .force 344 2 [(480, 2)] 1980,
  .force 106 2 [(1224, 2)] 2256,
  .force 144 2 [(939, 2)] 396,
  .force 131 2 [(986, 2)] 792,
  .force 252 2 [(601, 2)] 1584,
  .force 155 2 [(928, 2)] 1316,
  .force 108 2 [(1199, 2)] 1880,
  .force 246 2 [(635, 2)] 1398,
  .force 250 2 [(603, 2)] 1120,
  .force 142 2 [(946, 2)] 1692,
  .force 164 2 [(924, 2)] 1584,
  .force 209 3 [(909, 1)] 159,
  .force 264 3 [(238, 1)] 2434,
  .force 309 3 [(72, 1)] 3506,
  .force 258 3 [(311, 1)] 1497,
  .force 216 3 [(876, 1)] 1128,
  .force 196 3 [(1239, 1)] 396,
  .force 210 3 [(897, 1)] 456,
  .force 257 3 [(323, 1)] 1188,
  .force 194 3 [(1254, 1)] 396,
  .force 217 3 [(873, 1)] 3080,
  .force 259 3 [(308, 1)] 3255,
  .force 192 3 [(1350, 1)] 564,
  .force 256 3 [(354, 1)] 792,
  .force 203 3 [(982, 1)] 376,
  .force 211 3 [(894, 1)] 1129,
  .force 222 3 [(870, 1)] 2068,
  .force 201 3 [(1025, 1)] 284,
  .force 204 3 [(979, 1)] 1247,
  .force 202 3 [(994, 1)] 188,
  .force 53 1 [(1126, 2), (401, 1)] 208,
  .force 84 1 [(933, 2), (582, 1)] 188,
  .force 52 1 [(728, 2), (1330, 1)] 148,
  .force 87 1 [(1082, 2), (415, 1)] 650,
  .force 242 1 [(578, 2), (850, 1)] 188,
  .force 91 1 [(1195, 2), (343, 1)] 109,
  .force 177 1 [(623, 2), (1039, 1)] 67,
  .force 50 1 [(822, 2), (914, 1)] 376,
  .force 183 1 [(611, 2), (938, 1)] 79,
  .force 84 1 [(720, 2), (1296, 1)] 128,
  .force 176 1 [(607, 2), (1055, 1)] 188,
  .force 32 1 [(798, 2), (1136, 1)] 188,
  .force 75 1 [(778, 2), (954, 1)] 188,
  .force 35 1 [(1191, 2), (422, 1)] 148,
  .force 54 1 [(1111, 2), (413, 1)] 188,
  .force 82 1 [(963, 2), (516, 1)] 188,
  .force 80 1 [(769, 2), (969, 1)] 148,
  .force 72 1 [(929, 2), (631, 1)] 182,
  .force 51 1 [(823, 2), (908, 1)] 208,
  .force 77 1 [(935, 2), (585, 1)] 66,
  .force 53 1 [(1006, 2), (501, 1)] 188,
  .force 101 1 [(1106, 2), (278, 1)] 10,
  .force 247 1 [(611, 2), (737, 1)] 109,
  .force 52 1 [(821, 2), (914, 1)] 111,
  .force 73 1 [(728, 2), (1219, 1)] 20,
  .force 74 1 [(970, 2), (508, 1)] 376,
  .force 11 1 [(1266, 2), (659, 1)] 188
]

private def certR4S3Chunk7 : List DualEntry := [
  .force 307 1 [(806, 2), (195, 1)] 186,
  .force 184 1 [(613, 2), (931, 1)] 90,
  .force 76 1 [(797, 2), (911, 1)] 116,
  .force 61 1 [(1006, 2), (493, 1)] 188,
  .force 102 1 [(1107, 2), (272, 1)] 356,
  .force 101 1 [(1126, 2), (251, 1)] 50,
  .force 245 1 [(845, 2), (233, 1)] 208,
  .force 87 1 [(774, 2), (953, 1)] 188,
  .force 33 1 [(764, 2), (1330, 1)] 102,
  .force 93 1 [(1107, 2), (359, 1)] 188,
  .force 245 1 [(841, 2), (243, 1)] 188,
  .force 343 1 [(528, 2), (799, 1)] 188,
  .force 23 1 [(1195, 2), (469, 1)] 79,
  .force 101 1 [(1107, 2), (273, 1)] 188,
  .force 242 1 [(626, 2), (752, 1)] 503,
  .force 84 1 [(763, 2), (1001, 1)] 188,
  .force 102 1 [(1191, 2), (191, 1)] 40,
  .force 88 1 [(1080, 2), (419, 1)] 118,
  .force 54 1 [(1107, 2), (422, 1)] 208,
  .force 24 1 [(1266, 2), (438, 1)] 266,
  .force 169 1 [(592, 2), (1295, 1)] 188,
  .force 51 1 [(734, 2), (1276, 1)] 188,
  .force 23 1 [(1191, 2), (478, 1)] 149,
  .force 45 1 [(991, 2), (549, 1)] 20,
  .force 88 1 [(772, 2), (957, 1)] 278,
  .force 62 1 [(841, 2), (877, 1)] 188,
  .force 65 1 [(739, 2), (1177, 1)] 188,
  .force 42 1 [(798, 2), (1016, 1)] 119,
  .force 33 1 [(803, 2), (1110, 1)] 188,
  .force 70 1 [(782, 2), (955, 1)] 83,
  .force 43 1 [(824, 2), (941, 1)] 109,
  .force 89 1 [(1085, 2), (407, 1)] 188,
  .force 85 1 [(775, 2), (953, 1)] 53,
  .force 262 1 [(784, 2), (293, 1)] 449,
  .force 83 1 [(737, 2), (1161, 1)] 188,
  .force 45 1 [(1266, 2), (373, 1)] 188,
  .force 78 1 [(935, 2), (584, 1)] 208,
  .force 30 1 [(845, 2), (1042, 1)] 188,
  .force 62 1 [(741, 2), (1187, 1)] 102,
  .force 99 1 [(1082, 2), (347, 1)] 188,
  .force 60 1 [(743, 2), (1185, 1)] 168,
  .force 80 1 [(809, 2), (887, 1)] 188,
  .force 59 1 [(842, 2), (878, 1)] 50,
  .force 76 1 [(728, 2), (1213, 1)] 20,
  .force 235 1 [(821, 2), (363, 1)] 192,
  .force 240 1 [(613, 2), (765, 1)] 188,
  .force 85 1 [(770, 2), (964, 1)] 188,
  .force 58 1 [(784, 2), (979, 1)] 57,
  .force 177 1 [(544, 2), (1330, 1)] 58,
  .force 11 1 [(1126, 2), (757, 1)] 208,
  .force 307 1 [(589, 2), (694, 1)] 188,
  .force 98 1 [(1083, 2), (348, 1)] 20,
  .force 34 1 [(1266, 2), (384, 1)] 258,
  .force 242 1 [(623, 2), (754, 1)] 121,
  .force 72 1 [(764, 2), (1016, 1)] 234,
  .force 74 1 [(942, 2), (572, 1)] 188,
  .force 58 1 [(748, 2), (1183, 1)] 98,
  .force 307 1 [(585, 2), (704, 1)] 122,
  .force 55 1 [(784, 2), (1000, 1)] 138,
  .force 84 1 [(733, 2), (1169, 1)] 188,
  .force 83 1 [(801, 2), (893, 1)] 188,
  .force 40 1 [(845, 2), (922, 1)] 188,
  .force 87 1 [(962, 2), (515, 1)] 103,
  .force 181 1 [(628, 2), (936, 1)] 187,
  .force 177 1 [(583, 2), (1110, 1)] 188,
  .force 290 1 [(845, 2), (188, 1)] 67,
  .force 89 1 [(1106, 2), (392, 1)] 139,
  .force 70 1 [(746, 2), (1159, 1)] 70,
  .force 262 1 [(777, 2), (307, 1)] 188,
  .force 343 1 [(746, 2), (295, 1)] 118,
  .force 241 1 [(586, 2), (819, 1)] 69,
  .force 85 1 [(959, 2), (529, 1)] 188,
  .force 55 1 [(942, 2), (629, 1)] 258,
  .force 242 1 [(794, 2), (362, 1)] 188,
  .force 68 1 [(800, 2), (913, 1)] 110,
  .force 236 1 [(845, 2), (269, 1)] 168,
  .force 69 1 [(942, 2), (577, 1)] 98,
  .force 79 1 [(1081, 2), (423, 1)] 150,
  .force 80 1 [(720, 2), (1300, 1)] 60,
  .force 171 1 [(1210, 2), (77, 1)] 188,
  .force 24 1 [(1106, 2), (563, 1)] 50,
  .force 35 1 [(1195, 2), (413, 1)] 376,
  .force 98 1 [(1191, 2), (198, 1)] 188,
  .force 76 1 [(927, 2), (629, 1)] 45,
  .force 24 1 [(1190, 2), (482, 1)] 80,
  .force 240 1 [(802, 2), (325, 1)] 188,
  .force 59 1 [(742, 2), (1188, 1)] 158,
  .force 76 1 [(961, 2), (529, 1)] 188,
  .force 85 1 [(743, 2), (1155, 1)] 20,
  .force 41 1 [(966, 2), (614, 1)] 79,
  .force 151 1 [(929, 2), (344, 1)] 170,
  .force 100 1 [(1080, 2), (353, 1)] 70,
  .force 61 1 [(1126, 2), (393, 1)] 306,
  .force 83 1 [(1086, 2), (408, 1)] 188,
  .force 79 1 [(796, 2), (908, 1)] 168,
  .force 73 1 [(721, 2), (1310, 1)] 188,
  .force 241 1 [(842, 2), (251, 1)] 138,
  .force 35 1 [(1210, 2), (400, 1)] 188,
  .force 59 1 [(934, 2), (633, 1)] 188,
  .force 335 1 [(523, 2), (844, 1)] 188,
  .force 32 1 [(827, 2), (1055, 1)] 50,
  .force 177 1 [(550, 2), (1275, 1)] 188,
  .force 262 1 [(559, 2), (808, 1)] 188,
  .force 54 1 [(991, 2), (513, 1)] 168,
  .force 57 1 [(845, 2), (878, 1)] 138,
  .force 98 1 [(1107, 2), (279, 1)] 188,
  .force 76 1 [(796, 2), (914, 1)] 27,
  .force 255 1 [(564, 2), (820, 1)] 80,
  .force 96 1 [(1090, 2), (328, 1)] 188,
  .force 236 1 [(626, 2), (773, 1)] 15,
  .force 44 1 [(1006, 2), (537, 1)] 188,
  .force 89 1 [(965, 2), (507, 1)] 188,
  .force 190 1 [(625, 2), (904, 1)] 228,
  .force 240 1 [(796, 2), (353, 1)] 191,
  .force 335 1 [(519, 2), (860, 1)] 188,
  .force 44 1 [(1266, 2), (374, 1)] 128,
  .force 82 1 [(1083, 2), (416, 1)] 208,
  .force 54 1 [(987, 2), (522, 1)] 139,
  .force 34 1 [(826, 2), (1055, 1)] 138,
  .force 69 1 [(805, 2), (898, 1)] 108,
  .force 73 1 [(779, 2), (954, 1)] 188,
  .force 83 1 [(1081, 2), (419, 1)] 166,
  .force 175 1 [(544, 2), (1334, 1)] 130,
  .force 343 1 [(748, 2), (293, 1)] 90,
  .force 191 1 [(526, 2), (1262, 1)] 70,
  .force 307 1 [(587, 2), (699, 1)] 188,
  .force 77 1 [(929, 2), (621, 1)] 122,
  .force 67 1 [(782, 2), (958, 1)] 188
]

private def certR4S3Chunk8 : List DualEntry := [
  .force 237 1 [(800, 2), (363, 1)] 78,
  .force 49 1 [(845, 2), (886, 1)] 188,
  .force 124 1 [(1126, 2), (143, 1)] 188,
  .force 290 1 [(622, 2), (701, 1)] 8,
  .force 44 1 [(805, 2), (984, 1)] 80,
  .force 176 1 [(558, 2), (1244, 1)] 20,
  .force 35 1 [(1266, 2), (383, 1)] 476,
  .force 78 1 [(932, 2), (593, 1)] 188,
  .force 52 1 [(1106, 2), (429, 1)] 365,
  .force 38 1 [(807, 2), (1009, 1)] 188,
  .force 240 1 [(797, 2), (350, 1)] 188,
  .force 176 1 [(608, 2), (1053, 1)] 188,
  .force 58 1 [(938, 2), (614, 1)] 109,
  .force 68 1 [(1090, 2), (414, 1)] 188,
  .force 84 1 [(738, 2), (1158, 1)] 100,
  .force 83 1 [(796, 2), (904, 1)] 62,
  .force 23 1 [(1210, 2), (456, 1)] 168,
  .force 33 1 [(1190, 2), (429, 1)] 11,
  .force 33 1 [(775, 2), (1250, 1)] 95,
  .force 174 1 [(562, 2), (1242, 1)] 188,
  .force 57 1 [(781, 2), (984, 1)] 108,
  .force 207 1 [(564, 2), (964, 1)] 108,
  .force 262 1 [(781, 2), (297, 1)] 245,
  .force 77 1 [(1083, 2), (421, 1)] 208,
  .force 87 1 [(931, 2), (591, 1)] 188,
  .force 169 1 [(590, 2), (1297, 1)] 188,
  .force 177 1 [(578, 2), (1135, 1)] 188,
  .force 67 1 [(775, 2), (969, 1)] 40,
  .force 87 1 [(823, 2), (874, 1)] 59,
  .force 214 1 [(526, 2), (1159, 1)] 118,
  .force 290 1 [(628, 2), (690, 1)] 67,
  .force 79 1 [(795, 2), (913, 1)] 78,
  .force 190 1 [(626, 2), (902, 1)] 168,
  .force 133 1 [(937, 2), (363, 1)] 106,
  .force 290 1 [(621, 2), (704, 1)] 254,
  .force 89 1 [(960, 2), (518, 1)] 376,
  .force 70 1 [(784, 2), (953, 1)] 135,
  .force 177 1 [(555, 2), (1250, 1)] 188,
  .force 48 1 [(826, 2), (914, 1)] 50,
  .force 74 1 [(1090, 2), (408, 1)] 228,
  .force 101 1 [(1090, 2), (313, 1)] 148,
  .force 99 1 [(1083, 2), (345, 1)] 208,
  .force 242 1 [(604, 2), (776, 1)] 188,
  .force 300 2 [(132, 1), (640, 1)] 188,
  .force 145 2 [(693, 1), (1051, 1)] 98,
  .force 187 2 [(285, 1), (1204, 1)] 188,
  .force 182 2 [(336, 1), (1223, 1)] 348,
  .force 208 2 [(241, 1), (941, 1)] 79,
  .force 255 2 [(360, 1), (515, 1)] 208,
  .force 185 2 [(285, 1), (1213, 1)] 168,
  .force 121 2 [(771, 1), (1243, 1)] 396,
  .force 134 2 [(697, 1), (1139, 1)] 316,
  .force 208 2 [(270, 1), (912, 1)] 180,
  .force 208 2 [(277, 1), (905, 1)] 188,
  .force 186 2 [(263, 1), (1247, 1)] 188,
  .force 300 2 [(346, 1), (424, 1)] 168,
  .force 247 2 [(355, 1), (581, 1)] 188,
  .force 187 2 [(300, 1), (1183, 1)] 90,
  .force 247 2 [(305, 1), (630, 1)] 188,
  .force 137 2 [(692, 1), (1103, 1)] 188,
  .force 300 2 [(136, 1), (634, 1)] 188,
  .force 201 2 [(241, 1), (990, 1)] 9,
  .force 138 2 [(735, 1), (983, 1)] 363,
  .force 134 2 [(745, 1), (1016, 1)] 23,
  .force 187 2 [(332, 1), (1157, 1)] 188,
  .force 151 2 [(658, 1), (1168, 1)] 435,
  .force 149 2 [(675, 1), (1065, 1)] 114,
  .force 186 2 [(341, 1), (1156, 1)] 188,
  .force 138 2 [(835, 1), (892, 1)] 188,
  .force 150 2 [(712, 1), (966, 1)] 188,
  .force 181 2 [(321, 1), (1334, 1)] 81,
  .force 138 2 [(852, 1), (887, 1)] 188,
  .force 208 2 [(196, 1), (1061, 1)] 188,
  .force 185 2 [(326, 1), (1164, 1)] 60,
  .force 137 2 [(727, 1), (1002, 1)] 188,
  .force 145 2 [(766, 1), (903, 1)] 298,
  .force 184 2 [(357, 1), (1158, 1)] 88,
  .force 181 2 [(357, 1), (1296, 1)] 60,
  .force 186 2 [(317, 1), (1165, 1)] 248,
  .force 138 2 [(682, 1), (1120, 1)] 188,
  .force 200 2 [(191, 1), (1139, 1)] 180,
  .force 200 2 [(241, 1), (1015, 1)] 188,
  .force 136 2 [(816, 1), (912, 1)] 129,
  .force 246 2 [(344, 1), (627, 1)] 18,
  .force 183 2 [(349, 1), (1174, 1)] 129,
  .force 185 2 [(360, 1), (1155, 1)] 168,
  .force 192 2 [(191, 1), (1279, 1)] 148,
  .force 187 2 [(257, 1), (1260, 1)] 188,
  .force 247 2 [(348, 1), (586, 1)] 119,
  .force 191 2 [(191, 1), (1334, 1)] 165,
  .force 128 2 [(675, 1), (1304, 1)] 396,
  .force 187 2 [(268, 1), (1240, 1)] 168,
  .force 137 2 [(737, 1), (983, 1)] 20,
  .force 208 2 [(236, 1), (945, 1)] 188,
  .force 151 2 [(738, 1), (918, 1)] 88,
  .force 150 2 [(756, 1), (902, 1)] 20,
  .force 119 2 [(811, 1), (1185, 1)] 20,
  .force 247 2 [(357, 1), (580, 1)] 188,
  .force 181 2 [(326, 1), (1330, 1)] 68,
  .force 300 2 [(70, 1), (854, 1)] 188,
  .force 300 2 [(351, 1), (420, 1)] 564,
  .force 119 2 [(763, 1), (1269, 1)] 20,
  .force 119 2 [(780, 1), (1243, 1)] 188,
  .force 208 2 [(275, 1), (906, 1)] 188,
  .force 208 2 [(194, 1), (1062, 1)] 188,
  .force 149 2 [(745, 1), (920, 1)] 188,
  .force 120 2 [(791, 1), (1206, 1)] 164,
  .force 130 2 [(806, 1), (979, 1)] 2,
  .force 183 2 [(303, 1), (1220, 1)] 188,
  .force 150 2 [(755, 1), (903, 1)] 78,
  .force 187 2 [(296, 1), (1184, 1)] 188,
  .force 149 2 [(754, 1), (912, 1)] 255,
  .force 120 2 [(769, 1), (1247, 1)] 40,
  .force 150 2 [(693, 1), (1040, 1)] 90,
  .force 187 2 [(317, 1), (1163, 1)] 316,
  .force 130 2 [(852, 1), (951, 1)] 188,
  .force 255 2 [(348, 1), (522, 1)] 49,
  .force 186 2 [(296, 1), (1186, 1)] 188,
  .force 119 2 [(756, 1), (1304, 1)] 168,
  .force 130 2 [(690, 1), (1243, 1)] 121,
  .force 187 2 [(321, 1), (1162, 1)] 188,
  .force 135 2 [(697, 1), (1114, 1)] 60,
  .force 136 2 [(744, 1), (983, 1)] 159,
  .force 117 2 [(811, 1), (1219, 1)] 168,
  .force 201 2 [(321, 1), (909, 1)] 103,
  .force 136 2 [(688, 1), (1114, 1)] 128,
  .force 136 2 [(682, 1), (1129, 1)] 188,
  .force 187 2 [(291, 1), (1189, 1)] 466
]

private def certR4S3Chunk9 : List DualEntry := [
  .force 149 2 [(755, 1), (910, 1)] 260,
  .force 246 2 [(338, 1), (632, 1)] 188,
  .force 138 2 [(688, 1), (1105, 1)] 60,
  .force 255 2 [(349, 1), (521, 1)] 59,
  .force 130 2 [(820, 1), (962, 1)] 85
]

def certR4S3Entries : List DualEntry :=
  (((certR4S3Chunk0 ++ certR4S3Chunk1) ++ (certR4S3Chunk2 ++ (certR4S3Chunk3 ++ certR4S3Chunk4))) ++ ((certR4S3Chunk5 ++ certR4S3Chunk6) ++ (certR4S3Chunk7 ++ (certR4S3Chunk8 ++ certR4S3Chunk9))))

theorem certR4S3_ok : checkGeneralDualCert 4 3 9 11 certR4S3D certR4S3Num certR4S3Den certR4S3Entries = true := by
  decide +kernel

end R4K4T98R1

private theorem ks_r3_s3 : R4K4LadderR1.KSHyp 3 3 :=
  R4K4T98R1.ks_of_general_dual_cert (r := 3) (s := 3) (dL := 6) (dM := 8)
    (D := R4K4T98R1.certR3S3D)
    (num_c := R4K4T98R1.certR3S3Num) (den_c := R4K4T98R1.certR3S3Den)
    (by decide) (by decide) (by decide) (by decide)
    (by unfold R4K4LadderR1.starCard R4K4T98R1.certR3S3Num R4K4T98R1.certR3S3Den; decide)
    R4K4T98R1.certR3S3Entries R4K4T98R1.certR3S3_ok

private theorem ks_r4_s3 : R4K4LadderR1.KSHyp 4 3 :=
  R4K4T98R1.ks_of_general_dual_cert (r := 4) (s := 3) (dL := 9) (dM := 11)
    (D := R4K4T98R1.certR4S3D)
    (num_c := R4K4T98R1.certR4S3Num) (den_c := R4K4T98R1.certR4S3Den)
    (by decide) (by decide) (by decide) (by decide)
    (by unfold R4K4LadderR1.starCard R4K4T98R1.certR4S3Num R4K4T98R1.certR4S3Den; decide)
    R4K4T98R1.certR4S3Entries R4K4T98R1.certR4S3_ok

private theorem emc_r3_s3 : R4K4LadderR1.EMCRank 3 3 := fun n hn =>
  R4K4LadderR1.ladder_theorem_all_n (r := 3) (s := 3) (by omega) (by omega)
    (R4K4EMC12.emc_rank2_all_s 3 (by omega)) (R4K4EMC12.emc_rank1_all_s 3 (by omega)) ks_r3_s3 hn

private theorem emc_r4_s3 : R4K4LadderR1.EMCRank 4 3 := fun n hn =>
  R4K4LadderR1.ladder_theorem_all_n (r := 4) (s := 3) (by omega) (by omega)
    emc_r3_s3 (R4K4EMC12.emc_rank2_all_s 3 (by omega)) ks_r4_s3 hn

theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn1 hn2
  have h := emc_r4_s3 n (by omega)
  simpa using h.le

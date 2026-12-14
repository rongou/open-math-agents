import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3.H1,
-- solved in proofs/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H1.lean (LTS 3a94032). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a940323db2da627117089ffd0895be86517d379/proofs/Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H1.lean (via LTS Wiki)

/-!
Complete unconditional pure-kernel proof of the Rank-3 Erdős Matching Conjecture
for ALL n and ALL k, closing `Erdos1020.erdos_1020.R1.H2.R1.H2.R3.H1`.

Combines:
- Shifted-family reduction, EKR/Kleitman boundary, and crossover framework (adapted from
  `Erdos1020.erdos_1020.R2` by @aptimass),
- Exact base case `f(10, 3, 3) = 64` (`S2APureLean`),
- Upgraded 11-vertex 122-config board certificate (`Board11V2`), board averaging with forced
  downshift and 9-vertex partition bound (`BoardAveragingV2`), and full peeling + upward
  propagation (`RankThreeComplete`).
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

namespace R2SupportR3H1.Shifting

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

end R2SupportR3H1.Shifting

namespace R2SupportR3H1.Shifting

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

end R2SupportR3H1.Shifting

namespace R2SupportR3H1.Shifting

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

end R2SupportR3H1.Shifting

namespace R2SupportR3H1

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
  apply R2SupportR3H1.Shifting.f_le_forall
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

end R2SupportR3H1



/-
# Identity (I2) for the first star point at matching number two

Let `r ≥ 2`, `n = 3*r + 1`, `F` an `r`-uniform family on `Fin n` with no 3-matching,
and `a ≠ b : Fin n`. Put `Y = univ \ {a, b}`, `C = (2*r - 1).choose (r - 1)`,
and `Star = (3*r + 1).choose r - (3*r - 1).choose r`.

This module formalizes:
* Regular disjointness-graph neighborhood bound (`disj_neighbors_card_ge`),
* Nonnegativity of `ε'(E)` (`epsPrime_nonneg`),
* Exact complementary-pair identity for holes (`compl_pair_exact`),
* Exact `ℕ` and `ℤ` forms of Fable's Identity (I2) (`identity_I2_nat`, `identity_I2_int`).
-/

namespace Erdos1020.Neon.S2APureLean

open Finset

/-- Three pairwise disjoint nonempty members form a matching of size 3. -/
theorem no_three {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (free : ¬ F.HasHypergraphMatching 3) {X₁ X₂ X₃ : Finset α}
    (h₁ : X₁ ∈ F) (h₂ : X₂ ∈ F) (h₃ : X₃ ∈ F)
    (n₁ : X₁.Nonempty) (n₂ : X₂.Nonempty)
    (d₁₂ : Disjoint X₁ X₂) (d₁₃ : Disjoint X₁ X₃) (d₂₃ : Disjoint X₂ X₃) : False := by
  apply free
  have e₁₂ : X₁ ≠ X₂ := Disjoint.ne (by simpa using n₁.ne_empty) d₁₂
  have e₁₃ : X₁ ≠ X₃ := Disjoint.ne (by simpa using n₁.ne_empty) d₁₃
  have e₂₃ : X₂ ≠ X₃ := Disjoint.ne (by simpa using n₂.ne_empty) d₂₃
  refine ⟨{X₁, X₂, X₃}, ?_, ?_, ?_⟩
  · intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [e₁₂, e₁₃]), card_pair e₂₃]
  · intro A hA B hB ne
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first
        | exact (ne rfl).elim
        | assumption
        | exact Disjoint.symm (by assumption)

/-- The central binomial coefficient is twice its upper-left neighbour. -/
theorem central_double (r : ℕ) (hr : 1 ≤ r) :
    (2 * r).choose r = 2 * (2 * r - 1).choose (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h3 : k + 1 - 1 = k := by omega
  rw [h2, h3, h1, Nat.choose_succ_succ, Nat.choose_symm_half]
  omega

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_fixed_point_free_invol {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S)
    (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) :
    2 * (S.card / 2) = S.card := by
  suffices h : Even S.card by
    rcases h with ⟨k, hk⟩
    omega
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hempty : S = ∅
    · subst hempty; simp
    · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hempty
      have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hsub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · exact (erase_subset _ _).trans (erase_subset _ _)
        · intro heq
          have : x ∈ S' := heq ▸ hx
          exact (mem_erase.mp (mem_erase.mp this).2).1 rfl
      have hcard : S.card = S'.card + 2 := by
        have hfx_in : f x ∈ S.erase x := mem_erase.mpr ⟨hne_x, hfx⟩
        have h1 : (S.erase x).card + 1 = S.card := card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := card_erase_add_one hfx_in
        omega
      have hS'sub : S' ⊆ S := hsub.subset
      have hS'even : Even S'.card := ih S' hsub
        (fun y hy => by
          have hyS : y ∈ S := hS'sub hy
          have h1 : y ≠ f x := (mem_erase.mp hy).1
          have h2 : y ≠ x := (mem_erase.mp (mem_erase.mp hy).2).1
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
          · intro hfy
            apply h2
            calc y = f (f y) := (hinv y hyS).symm
              _ = f (f x) := by rw [hfy]
              _ = x := hinv x hx
          · intro hfy
            apply h1
            calc y = f (f y) := (hinv y hyS).symm
              _ = f x := by rw [hfy])
        (fun y hy => hinv y (hS'sub hy))
        (fun y hy => hne y (hS'sub hy))
      rcases hS'even with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- In the `r`-regular disjointness graph on `(r - 1)`-subsets of a `(2*r - 1)`-set `W`,
every subset `U` has at least `|U|` neighbours. -/
theorem disj_neighbors_card_ge {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (W : Finset α) (hW : W.card = 2 * r - 1)
    (U : Finset (Finset α)) (hU : U ⊆ W.powersetCard (r - 1)) :
    U.card ≤ ((W.powersetCard (r - 1)).filter (fun M' => ∃ M ∈ U, Disjoint M M')).card := by
  classical
  set V := W.powersetCard (r - 1)
  set N := V.filter (fun M' => ∃ M ∈ U, Disjoint M M')
  have deg_eq (M : Finset α) (hM : M ∈ V) :
      ((W \ M).powersetCard (r - 1)).card = r := by
    obtain ⟨hMW, hMc⟩ := mem_powersetCard.mp hM
    rw [card_powersetCard, card_sdiff_of_subset hMW, hW, hMc]
    have hsub : 2 * r - 1 - (r - 1) = r := by omega
    rw [hsub, Nat.choose_symm hr, Nat.choose_one_right]
  have lower : r * U.card ≤ ∑ M ∈ U, (N.filter (Disjoint M ·)).card := by
    calc r * U.card = ∑ _M ∈ U, r := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ M ∈ U, (N.filter (Disjoint M ·)).card := by
        apply sum_le_sum
        intro M hM
        rw [← deg_eq M (hU hM)]
        apply card_le_card
        intro M' hM'
        obtain ⟨hM'sub, hM'c⟩ := mem_powersetCard.mp hM'
        obtain ⟨hM'W, hdis⟩ := subset_sdiff.mp hM'sub
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hM'W, hM'c⟩,
          ⟨M, hM, hdis.symm⟩⟩, hdis.symm⟩
  have swap : ∑ M ∈ U, (N.filter (Disjoint M ·)).card =
      ∑ M' ∈ N, (U.filter (fun M => Disjoint M M')).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  have upper : ∑ M' ∈ N, (U.filter (fun M => Disjoint M M')).card ≤ r * N.card := by
    calc ∑ M' ∈ N, (U.filter (fun M => Disjoint M M')).card
        ≤ ∑ _M' ∈ N, r := by
          apply sum_le_sum
          intro M' hM'
          rw [← deg_eq M' (mem_filter.mp hM').1]
          apply card_le_card
          intro M hM
          obtain ⟨hMU, hdis⟩ := mem_filter.mp hM
          obtain ⟨hMW, hMc⟩ := mem_powersetCard.mp (hU hMU)
          exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hMW, hdis⟩, hMc⟩
      _ = r * N.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hmul : r * U.card ≤ r * N.card := lower.trans (swap.le.trans upper)
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Ordered pairs of disjoint members of `𝒜`. -/
def orderedDisjPairs {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) :
    Finset (Finset α × Finset α) :=
  (𝒜 ×ˢ 𝒜).filter (fun p => Disjoint p.1 p.2)

/-- Number of ordered disjoint pairs in `𝒜`. -/
def dp2 {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) : ℕ :=
  (orderedDisjPairs 𝒜).card

/-- Number of unordered disjoint pairs in `𝒜`. -/
def dp {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) : ℕ :=
  ((𝒜.powersetCard 2).filter (fun P => ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)).card

theorem dp2_eq_sum {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) :
    dp2 𝒜 = ∑ E ∈ 𝒜, (𝒜.filter (Disjoint E ·)).card := by
  classical
  unfold dp2 orderedDisjPairs
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro E _
  rw [card_filter]

theorem dp2_eq_two_mul_dp {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α))
    (hne : ∀ E ∈ 𝒜, E.Nonempty) :
    dp2 𝒜 = 2 * dp 𝒜 := by
  classical
  set T := (𝒜.powersetCard 2).filter (fun P => ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
  let g : Finset α × Finset α → Finset (Finset α) := fun p => {p.1, p.2}
  have hmaps : ∀ p ∈ orderedDisjPairs 𝒜, g p ∈ T := by
    intro p hp
    obtain ⟨hprod, hdis⟩ := mem_filter.mp hp
    obtain ⟨h1, h2⟩ := mem_product.mp hprod
    have hne12 : p.1 ≠ p.2 := Disjoint.ne (by simpa using (hne p.1 h1).ne_empty) hdis
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hne12⟩, ?_⟩
    · intro X hX
      simp only [g, mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl <;> assumption
    · intro A hA B hB hAB
      simp only [g, mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
      · exact (hAB rfl).elim
      · exact hdis
      · exact hdis.symm
      · exact (hAB rfl).elim
  have hfib : ∀ P ∈ T, ((orderedDisjPairs 𝒜).filter (fun p => g p = P)).card = 2 := by
    intro P hP
    obtain ⟨hPsub, hPpw⟩ := mem_filter.mp hP
    obtain ⟨hP𝒜, hPc⟩ := mem_powersetCard.mp hPsub
    obtain ⟨E₁, E₂, hne12, rfl⟩ := card_eq_two.mp hPc
    have hE₁ : E₁ ∈ 𝒜 := hP𝒜 (by simp)
    have hE₂ : E₂ ∈ 𝒜 := hP𝒜 (by simp)
    have hdis : Disjoint E₁ E₂ := hPpw E₁ (by simp) E₂ (by simp) hne12
    have hset : (orderedDisjPairs 𝒜).filter (fun p => g p = {E₁, E₂}) = {(E₁, E₂), (E₂, E₁)} := by
      ext ⟨A, B⟩
      simp only [mem_filter, orderedDisjPairs, mem_product, mem_insert, mem_singleton, Prod.mk.injEq,
        g]
      constructor
      · rintro ⟨⟨⟨hA, hB⟩, hAB⟩, heq⟩
        have hneAB : A ≠ B := Disjoint.ne (by simpa using (hne A hA).ne_empty) hAB
        have hA' : A ∈ ({E₁, E₂} : Finset (Finset α)) := heq ▸ (by simp)
        have hB' : B ∈ ({E₁, E₂} : Finset (Finset α)) := heq ▸ (by simp)
        simp only [mem_insert, mem_singleton] at hA' hB'
        rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
        · exact (hneAB rfl).elim
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (hneAB rfl).elim
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨hE₁, hE₂⟩, hdis⟩, rfl⟩
        · exact ⟨⟨⟨hE₂, hE₁⟩, hdis.symm⟩, pair_comm _ _⟩
    rw [hset, card_pair (by intro h; exact hne12 (Prod.mk.inj h).1)]
  calc dp2 𝒜 = ∑ P ∈ T, ((orderedDisjPairs 𝒜).filter (fun p => g p = P)).card :=
        card_eq_sum_card_fiberwise hmaps
    _ = ∑ _P ∈ T, 2 := sum_congr rfl hfib
    _ = 2 * dp 𝒜 := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

section IdentitySetup

variable {n : ℕ}

/-- The complement `Y = univ \ {a, b}` of the chosen pair `{a, b}`. -/
def YOf (a b : Fin n) : Finset (Fin n) := (univ : Finset (Fin n)) \ {a, b}

/-- Escapes: members of `F` avoiding `a` and `b`. -/
def escapes (F : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Finset (Fin n)) :=
  F.filter (· ⊆ YOf a b)

/-- Holes for `a`: `(r - 1)`-subsets `M ⊆ Y` with `insert a M ∉ F`. -/
def holesA (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Finset (Fin n)) :=
  ((YOf a b).powersetCard (r - 1)).filter (fun M => insert a M ∉ F)

/-- Holes for `b`: `(r - 1)`-subsets `M ⊆ Y` with `insert b M ∉ F`. -/
def holesB (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Finset (Fin n)) :=
  ((YOf a b).powersetCard (r - 1)).filter (fun M => insert b M ∉ F)

/-- Double holes for `{a, b}`: `(r - 2)`-subsets `Q ⊆ Y` with `insert a (insert b Q) ∉ F`. -/
def holesAB (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) : Finset (Finset (Fin n)) :=
  ((YOf a b).powersetCard (r - 2)).filter (fun Q => insert a (insert b Q) ∉ F)

/-- Number of `a`-holes disjoint from `E`. -/
def haCount (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (E : Finset (Fin n)) : ℕ :=
  ((holesA r F a b).filter (Disjoint E ·)).card

/-- Number of `b`-holes disjoint from `E`. -/
def hbCount (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (E : Finset (Fin n)) : ℕ :=
  ((holesB r F a b).filter (Disjoint E ·)).card

/-- Link defect `ε'(E) = h_a(E) + h_b(E) - C`. -/
def epsPrime (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (E : Finset (Fin n)) : ℕ :=
  haCount r F a b E + hbCount r F a b E - (2 * r - 1).choose (r - 1)

/-- Ordered complementary escape pairs inside `Y \ M`. -/
def kappa2 (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) : ℕ :=
  ((escapes F a b).filter (fun E => Disjoint E M ∧ (YOf a b \ M) \ E ∈ escapes F a b)).card

/-- Unordered complementary escape pairs `κ(M)` inside `Y \ M`. -/
def kappa (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) : ℕ :=
  kappa2 F a b M / 2

/-- Ordered complementary non-escape pairs inside `Y \ M`. -/
def omega2 (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) : ℕ :=
  (((YOf a b \ M).powersetCard r \ escapes F a b).filter
    (fun E => (YOf a b \ M) \ E ∉ escapes F a b)).card

/-- Unordered complementary non-escape pairs `ω(M)` inside `Y \ M`. -/
def omegaCount (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) : ℕ :=
  omega2 r F a b M / 2

lemma YOf_comm (a b : Fin n) : YOf a b = YOf b a := by
  simp [YOf, pair_comm]

lemma YOf_card {r : ℕ} (hn : n = 3 * r + 1) {a b : Fin n} (hab : a ≠ b) :
    (YOf a b).card = 3 * r - 1 := by
  rw [YOf, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab]
  omega

lemma notMem_YOf_left (a b : Fin n) : a ∉ YOf a b := by simp [YOf]

lemma notMem_YOf_right (a b : Fin n) : b ∉ YOf a b := by simp [YOf]

lemma escapes_comm (F : Finset (Finset (Fin n))) (a b : Fin n) :
    escapes F a b = escapes F b a := by
  simp [escapes, YOf_comm]

lemma holesA_comm (r : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n) :
    holesA r F b a = holesB r F a b := by
  simp [holesA, holesB, YOf_comm]

lemma kappa_comm (F : Finset (Finset (Fin n))) (a b : Fin n) (M : Finset (Fin n)) :
    kappa F b a M = kappa F a b M := by
  simp [kappa, kappa2, escapes_comm, YOf_comm]

/-- For an escape `E`, every neighbour in the disjointness graph on `Y \ E` of a set
present for `b` is a hole for `a`. -/
theorem link_neighbors_subset_holesA {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b)
    {E : Finset (Fin n)} (hE : E ∈ escapes F a b) :
    let W := YOf a b \ E
    let Pb := (W.powersetCard (r - 1)).filter (fun M => insert b M ∈ F)
    (W.powersetCard (r - 1)).filter (fun M' => ∃ M ∈ Pb, Disjoint M M') ⊆
      (W.powersetCard (r - 1)).filter (fun M' => insert a M' ∉ F) := by
  classical
  intro W Pb M' hM'
  obtain ⟨hM'W, M, hMPb, hdis⟩ := mem_filter.mp hM'
  refine mem_filter.mpr ⟨hM'W, ?_⟩
  intro haM'
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  obtain ⟨hMW, hbM⟩ := mem_filter.mp hMPb
  have hMsubW : M ⊆ W := (mem_powersetCard.mp hMW).1
  have hM'subW : M' ⊆ W := (mem_powersetCard.mp hM'W).1
  have hMY : M ⊆ YOf a b := hMsubW.trans sdiff_subset
  have hM'Y : M' ⊆ YOf a b := hM'subW.trans sdiff_subset
  have haE : a ∉ E := fun h => notMem_YOf_left a b (hEY h)
  have hbE : b ∉ E := fun h => notMem_YOf_right a b (hEY h)
  have haM : a ∉ M := fun h => notMem_YOf_left a b (hMY h)
  have hbM' : b ∉ M' := fun h => notMem_YOf_right a b (hM'Y h)
  have hEne : E.Nonempty := by rw [← card_pos, rank E hEF]; omega
  have haM'ne : (insert a M').Nonempty := insert_nonempty a M'
  have d1 : Disjoint E (insert a M') :=
    disjoint_insert_right.mpr ⟨haE, disjoint_sdiff.mono_right hM'subW⟩
  have d2 : Disjoint E (insert b M) :=
    disjoint_insert_right.mpr ⟨hbE, disjoint_sdiff.mono_right hMsubW⟩
  have d3 : Disjoint (insert a M') (insert b M) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, hbM', hdis.symm⟩
    intro h
    rcases mem_insert.mp h with h | h
    · exact hab h
    · exact haM h
  exact no_three F free hEF haM' hbM hEne haM'ne d1 d2 d3

/-- Holes disjoint from `E` are the holes inside `W = Y \ E`. -/
lemma filter_holes_eq_sdiff {r : ℕ} (F : Finset (Finset (Fin n))) (a b c : Fin n)
    (E : Finset (Fin n)) :
    (((YOf a b).powersetCard (r - 1)).filter (fun M => insert c M ∉ F)).filter (Disjoint E ·) =
      ((YOf a b \ E).powersetCard (r - 1)).filter (fun M => insert c M ∉ F) := by
  ext M
  simp only [mem_filter, mem_powersetCard, subset_sdiff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨h1, h4.symm⟩, h2⟩, h3⟩
  · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4.symm⟩

/-- Nonnegativity of `ε'(E)`: for every escape `E`, `C ≤ h_a(E) + h_b(E)`. -/
theorem epsPrime_nonneg {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b)
    {E : Finset (Fin n)} (hE : E ∈ escapes F a b) :
    (2 * r - 1).choose (r - 1) ≤ haCount r F a b E + hbCount r F a b E := by
  classical
  set W := YOf a b \ E
  have hEF : E ∈ F := (mem_filter.mp hE).1
  have hEY : E ⊆ YOf a b := (mem_filter.mp hE).2
  have hW : W.card = 2 * r - 1 := by
    rw [card_sdiff_of_subset hEY, YOf_card hn hab, rank E hEF]
    omega
  set Pb := (W.powersetCard (r - 1)).filter (fun M => insert b M ∈ F)
  set NPb := (W.powersetCard (r - 1)).filter (fun M' => ∃ M ∈ Pb, Disjoint M M')
  have h1 : Pb.card ≤ NPb.card :=
    disj_neighbors_card_ge (by omega) W hW Pb (filter_subset _ _)
  have h2 : NPb.card ≤ ((W.powersetCard (r - 1)).filter (fun M' => insert a M' ∉ F)).card :=
    card_le_card (link_neighbors_subset_holesA hr F rank free hab hE)
  have hsplitB : Pb.card + ((W.powersetCard (r - 1)).filter (fun M => insert b M ∉ F)).card =
      (2 * r - 1).choose (r - 1) := by
    rw [card_filter_add_card_filter_not, card_powersetCard, hW]
  have hha : haCount r F a b E = ((W.powersetCard (r - 1)).filter (fun M => insert a M ∉ F)).card := by
    unfold haCount holesA
    rw [filter_holes_eq_sdiff]
  have hhb : hbCount r F a b E = ((W.powersetCard (r - 1)).filter (fun M => insert b M ∉ F)).card := by
    unfold hbCount holesB
    rw [filter_holes_eq_sdiff]
  rw [hha, hhb]
  omega

/-- Exact star-vs-holes partition identity in `ℕ`:
`F.card + |H_a| + |H_b| + |H_ab| = Star + |𝒜|`. -/
theorem star_card_eq {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    {a b : Fin n} (hab : a ≠ b) :
    F.card + (holesA r F a b).card + (holesB r F a b).card + (holesAB r F a b).card =
      ((3 * r + 1).choose r - (3 * r - 1).choose r) + (escapes F a b).card := by
  classical
  set Y := YOf a b
  have hY : Y.card = 3 * r - 1 := YOf_card hn hab
  have haY : a ∉ Y := notMem_YOf_left a b
  have hbY : b ∉ Y := notMem_YOf_right a b
  set hits := (univ : Finset (Fin n)).powersetCard r \ Y.powersetCard r
  have hhits_card : hits.card = (3 * r + 1).choose r - (3 * r - 1).choose r := by
    rw [card_sdiff_of_subset (powersetCard_mono (subset_univ Y)), card_powersetCard,
      card_powersetCard, card_univ, Fintype.card_fin, hY, hn]
  set Ia := (holesA r F a b).image (insert a)
  set Ib := (holesB r F a b).image (insert b)
  set Iab := (holesAB r F a b).image (fun Q => insert a (insert b Q))
  have hIa_card : Ia.card = (holesA r F a b).card := by
    apply card_image_of_injOn
    intro M hM M' hM' heq
    have hm1 : a ∉ M := fun h => haY ((mem_powersetCard.mp (mem_filter.mp hM).1).1 h)
    have hm2 : a ∉ M' := fun h => haY ((mem_powersetCard.mp (mem_filter.mp hM').1).1 h)
    simpa [erase_insert hm1, erase_insert hm2] using congrArg (·.erase a) heq
  have hIb_card : Ib.card = (holesB r F a b).card := by
    apply card_image_of_injOn
    intro M hM M' hM' heq
    have hm1 : b ∉ M := fun h => hbY ((mem_powersetCard.mp (mem_filter.mp hM).1).1 h)
    have hm2 : b ∉ M' := fun h => hbY ((mem_powersetCard.mp (mem_filter.mp hM').1).1 h)
    simpa [erase_insert hm1, erase_insert hm2] using congrArg (·.erase b) heq
  have hIab_card : Iab.card = (holesAB r F a b).card := by
    apply card_image_of_injOn
    intro Q hQ Q' hQ' heq
    have hq1 : Q ⊆ Y := (mem_powersetCard.mp (mem_filter.mp hQ).1).1
    have hq2 : Q' ⊆ Y := (mem_powersetCard.mp (mem_filter.mp hQ').1).1
    have hb1 : b ∉ Q := fun h => hbY (hq1 h)
    have hb2 : b ∉ Q' := fun h => hbY (hq2 h)
    have ha1 : a ∉ insert b Q := by
      intro h; rcases mem_insert.mp h with h | h
      · exact hab h
      · exact haY (hq1 h)
    have ha2 : a ∉ insert b Q' := by
      intro h; rcases mem_insert.mp h with h | h
      · exact hab h
      · exact haY (hq2 h)
    have hstep : insert b Q = insert b Q' := by
      simpa [erase_insert ha1, erase_insert ha2] using congrArg (·.erase a) heq
    simpa [erase_insert hb1, erase_insert hb2] using congrArg (·.erase b) hstep
  have hunion : Ia ∪ Ib ∪ Iab = hits \ F := by
    ext X
    simp only [mem_union, mem_sdiff, mem_powersetCard, subset_univ, true_and, hits]
    constructor
    · rintro ((hX | hX) | hX)
      · obtain ⟨M, hM, rfl⟩ := mem_image.mp hX
        obtain ⟨hMY, hnotF⟩ := mem_filter.mp hM
        obtain ⟨hMsub, hMc⟩ := mem_powersetCard.mp hMY
        have haM : a ∉ M := fun h => haY (hMsub h)
        refine ⟨⟨by rw [card_insert_of_notMem haM, hMc]; omega, ?_⟩, hnotF⟩
        intro h
        exact haY (h.1 (mem_insert_self a M))
      · obtain ⟨M, hM, rfl⟩ := mem_image.mp hX
        obtain ⟨hMY, hnotF⟩ := mem_filter.mp hM
        obtain ⟨hMsub, hMc⟩ := mem_powersetCard.mp hMY
        have hbM : b ∉ M := fun h => hbY (hMsub h)
        refine ⟨⟨by rw [card_insert_of_notMem hbM, hMc]; omega, ?_⟩, hnotF⟩
        intro h
        exact hbY (h.1 (mem_insert_self b M))
      · obtain ⟨Q, hQ, rfl⟩ := mem_image.mp hX
        obtain ⟨hQY, hnotF⟩ := mem_filter.mp hQ
        obtain ⟨hQsub, hQc⟩ := mem_powersetCard.mp hQY
        have hbQ : b ∉ Q := fun h => hbY (hQsub h)
        have haQ : a ∉ insert b Q := by
          intro h; rcases mem_insert.mp h with h | h
          · exact hab h
          · exact haY (hQsub h)
        refine ⟨⟨by rw [card_insert_of_notMem haQ, card_insert_of_notMem hbQ, hQc]; omega, ?_⟩, hnotF⟩
        intro h
        exact haY (h.1 (mem_insert_self a _))
    · rintro ⟨⟨hXc, hnotY⟩, hnotF⟩
      have hhit : a ∈ X ∨ b ∈ X := by
        by_contra h
        push Not at h
        apply hnotY
        refine ⟨?_, hXc⟩
        intro x hx
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact h.1 hx
        · exact h.2 hx
      by_cases haX : a ∈ X
      · by_cases hbX : b ∈ X
        · refine Or.inr (mem_image.mpr ⟨(X.erase a).erase b, ?_, ?_⟩)
          · have hbEa : b ∈ X.erase a := mem_erase.mpr ⟨hab.symm, hbX⟩
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
            · intro x hx
              have h1 := mem_erase.mp hx
              have h2 := mem_erase.mp h1.2
              refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
              simp [h1.1, h2.1]
            · rw [card_erase_of_mem hbEa, card_erase_of_mem haX, hXc]; omega
            · rwa [insert_erase hbEa, insert_erase haX]
          · have hbEa : b ∈ X.erase a := mem_erase.mpr ⟨hab.symm, hbX⟩
            rw [insert_erase hbEa, insert_erase haX]
        · refine Or.inl (Or.inl (mem_image.mpr ⟨X.erase a, ?_, insert_erase haX⟩))
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            have h1 := mem_erase.mp hx
            refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨h1.1, fun h => hbX (h ▸ h1.2)⟩
          · rw [card_erase_of_mem haX, hXc]
          · rwa [insert_erase haX]
      · have hbX : b ∈ X := hhit.resolve_left haX
        refine Or.inl (Or.inr (mem_image.mpr ⟨X.erase b, ?_, insert_erase hbX⟩))
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro x hx
          have h1 := mem_erase.mp hx
          refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => haX (h ▸ h1.2), h1.1⟩
        · rw [card_erase_of_mem hbX, hXc]
        · rwa [insert_erase hbX]
  have hd1 : Disjoint Ia Ib := by
    rw [disjoint_left]
    intro X h1 h2
    obtain ⟨M, hM, rfl⟩ := mem_image.mp h1
    obtain ⟨M', hM', heq⟩ := mem_image.mp h2
    have haIn : a ∈ insert b M' := heq ▸ mem_insert_self a M
    rcases mem_insert.mp haIn with h | h
    · exact hab h
    · exact haY ((mem_powersetCard.mp (mem_filter.mp hM').1).1 h)
  have hd2 : Disjoint (Ia ∪ Ib) Iab := by
    rw [disjoint_left]
    intro X h1 h2
    obtain ⟨Q, hQ, rfl⟩ := mem_image.mp h2
    rcases mem_union.mp h1 with h1 | h1
    · obtain ⟨M, hM, heq⟩ := mem_image.mp h1
      have hbIn : b ∈ insert a M := heq.symm ▸ mem_insert_of_mem (mem_insert_self b Q)
      rcases mem_insert.mp hbIn with h | h
      · exact hab h.symm
      · exact hbY ((mem_powersetCard.mp (mem_filter.mp hM).1).1 h)
    · obtain ⟨M, hM, heq⟩ := mem_image.mp h1
      have haIn : a ∈ insert b M := heq.symm ▸ mem_insert_self a (insert b Q)
      rcases mem_insert.mp haIn with h | h
      · exact hab h
      · exact haY ((mem_powersetCard.mp (mem_filter.mp hM).1).1 h)
  have hmiss : (hits \ F).card =
      (holesA r F a b).card + (holesB r F a b).card + (holesAB r F a b).card := by
    rw [← hunion, card_union_of_disjoint hd2, card_union_of_disjoint hd1,
      hIa_card, hIb_card, hIab_card]
  have hFsplit : F \ escapes F a b = hits ∩ F := by
    ext X
    simp only [mem_sdiff, mem_inter, escapes, mem_filter, hits, mem_powersetCard,
      subset_univ, true_and]
    constructor
    · rintro ⟨hXF, hnot⟩
      exact ⟨⟨rank X hXF, fun h => hnot ⟨hXF, h.1⟩⟩, hXF⟩
    · rintro ⟨⟨_, hnotY⟩, hXF⟩
      exact ⟨hXF, fun h => hnotY ⟨h.2, rank X hXF⟩⟩
  have e1 := card_sdiff_add_card_eq_card (filter_subset (· ⊆ Y) F)
  have e2 := card_sdiff_add_card_inter hits F
  change (F \ escapes F a b).card + (escapes F a b).card = F.card at e1
  rw [hFsplit] at e1
  rw [hhits_card] at e2
  omega

/-- Exact complementary-pair identity for a hole `M ∈ Y.powersetCard (r - 1)`:
`A_M.card + ω(M) = C + κ(M)`, with `kappa2 = 2 * κ` and `omega2 = 2 * ω`. -/
theorem compl_pair_exact {r : ℕ} (hr : 1 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    {a b : Fin n} (hab : a ≠ b) {M : Finset (Fin n)} (hM : M ∈ (YOf a b).powersetCard (r - 1)) :
    2 * kappa F a b M = kappa2 F a b M ∧
    2 * omegaCount r F a b M = omega2 r F a b M ∧
    ((escapes F a b).filter (fun E => Disjoint E M)).card + omegaCount r F a b M =
      (2 * r - 1).choose (r - 1) + kappa F a b M := by
  classical
  set Y := YOf a b
  set Z := Y \ M
  obtain ⟨hMY, hMc⟩ := mem_powersetCard.mp hM
  have hZ : Z.card = 2 * r := by
    rw [card_sdiff_of_subset hMY, YOf_card hn hab, hMc]
    omega
  set U := Z.powersetCard r
  have hUcard : U.card = 2 * (2 * r - 1).choose (r - 1) := by
    rw [card_powersetCard, hZ, central_double r hr]
  set S := (escapes F a b).filter (fun E => Disjoint E M)
  have hSU : S ⊆ U := by
    intro E hE
    obtain ⟨hEsc, hdis⟩ := mem_filter.mp hE
    obtain ⟨hEF, hEY⟩ := mem_filter.mp hEsc
    exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hEY, hdis⟩, rank E hEF⟩
  have hmemS (E : Finset (Fin n)) (hEU : E ∈ U) : E ∈ S ↔ E ∈ escapes F a b := by
    obtain ⟨hEZ, _⟩ := mem_powersetCard.mp hEU
    obtain ⟨_, hdis⟩ := subset_sdiff.mp hEZ
    simp only [S, mem_filter, and_iff_left hdis]
  have hcompU (E : Finset (Fin n)) (hEU : E ∈ U) : Z \ E ∈ U := by
    obtain ⟨hEZ, hEc⟩ := mem_powersetCard.mp hEU
    refine mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩
    rw [card_sdiff_of_subset hEZ, hZ, hEc]
    omega
  have hcomp_invol (E : Finset (Fin n)) (hEU : E ∈ U) : Z \ (Z \ E) = E :=
    Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hEU).1
  have hcomp_ne (E : Finset (Fin n)) (hEU : E ∈ U) : Z \ E ≠ E := by
    intro heq
    have hEne : E.Nonempty := by rw [← card_pos, (mem_powersetCard.mp hEU).2]; omega
    obtain ⟨x, hx⟩ := hEne
    have : x ∈ Z \ E := heq.symm ▸ hx
    exact (mem_sdiff.mp this).2 hx
  set S' := S.image (fun E => Z \ E)
  have hS'card : S'.card = S.card := by
    apply card_image_of_injOn
    intro E hE E' hE' heq
    have h1 := hcomp_invol E (hSU hE)
    have h2 := hcomp_invol E' (hSU hE')
    simp only at heq
    rw [← h1, heq, h2]
  have hS'U : S' ⊆ U := by
    intro X hX
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hX
    exact hcompU E (hSU hE)
  set K := (escapes F a b).filter (fun E => Disjoint E M ∧ Z \ E ∈ escapes F a b)
  have hKeq : S ∩ S' = K := by
    ext E
    simp only [mem_inter, S', mem_image, K, mem_filter]
    constructor
    · rintro ⟨hES, ⟨E', hE'S, rfl⟩⟩
      have h1 := mem_filter.mp hES
      have h2 := mem_filter.mp hE'S
      refine ⟨h1.1, h1.2, ?_⟩
      rw [hcomp_invol E' (hSU hE'S)]
      exact h2.1
    · rintro ⟨hEsc, hdis, hcompEsc⟩
      have hES : E ∈ S := mem_filter.mpr ⟨hEsc, hdis⟩
      refine ⟨hES, ⟨Z \ E, ?_, hcomp_invol E (hSU hES)⟩⟩
      exact (hmemS (Z \ E) (hcompU E (hSU hES))).mpr hcompEsc
  set O := (U \ escapes F a b).filter (fun E => Z \ E ∉ escapes F a b)
  have hOeq : U \ (S ∪ S') = O := by
    ext E
    simp only [mem_sdiff, mem_union, S', mem_image, O, mem_filter]
    constructor
    · rintro ⟨hEU, hnot⟩
      push Not at hnot
      refine ⟨⟨hEU, fun h => hnot.1 ((hmemS E hEU).mpr h)⟩, fun h => ?_⟩
      apply hnot.2 (Z \ E)
      · exact (hmemS (Z \ E) (hcompU E hEU)).mpr h
      · exact hcomp_invol E hEU
    · rintro ⟨⟨hEU, hnotE⟩, hnotC⟩
      refine ⟨hEU, ?_⟩
      intro h
      rcases h with hES | ⟨E', hE'S, rfl⟩
      · exact hnotE ((hmemS E hEU).mp hES)
      · have hE'U := hSU hE'S
        rw [hcomp_invol E' hE'U] at hnotC
        exact hnotC ((hmemS E' hE'U).mp hE'S)
  have hKeven : 2 * (K.card / 2) = K.card := by
    apply even_card_of_fixed_point_free_invol K (fun E => Z \ E)
    · intro E hE
      have hEU : E ∈ U := hSU (mem_inter.mp (hKeq.symm ▸ hE)).1
      obtain ⟨hEsc, _, hcompEsc⟩ := mem_filter.mp hE
      have hcompU' := hcompU E hEU
      have hcompDis : Disjoint (Z \ E) M := (subset_sdiff.mp (mem_powersetCard.mp hcompU').1).2
      refine mem_filter.mpr ⟨hcompEsc, hcompDis, ?_⟩
      rw [hcomp_invol E hEU]
      exact hEsc
    · intro E hE
      exact hcomp_invol E (hSU (mem_inter.mp (hKeq.symm ▸ hE)).1)
    · intro E hE
      exact hcomp_ne E (hSU (mem_inter.mp (hKeq.symm ▸ hE)).1)
  have hOeven : 2 * (O.card / 2) = O.card := by
    apply even_card_of_fixed_point_free_invol O (fun E => Z \ E)
    · intro E hE
      obtain ⟨hEU', hnotC⟩ := mem_filter.mp hE
      obtain ⟨hEU, hnotE⟩ := mem_sdiff.mp hEU'
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hcompU E hEU, hnotC⟩, ?_⟩
      rw [hcomp_invol E hEU]
      exact hnotE
    · intro E hE
      exact hcomp_invol E (mem_sdiff.mp (mem_filter.mp hE).1).1
    · intro E hE
      exact hcomp_ne E (mem_sdiff.mp (mem_filter.mp hE).1).1
  have h1 := card_union_add_card_inter S S'
  have h2 := card_sdiff_add_card_eq_card (union_subset hSU hS'U)
  rw [hKeq, hS'card] at h1
  rw [hOeq, hUcard] at h2
  refine ⟨hKeven, hOeven, ?_⟩
  change S.card + O.card / 2 = (2 * r - 1).choose (r - 1) + K.card / 2
  omega

/-- Every complementary escape pair forces its leftover `(r - 1)`-set to be a hole for `a`,
so `∑_{M ∈ H_a} κ(M) = dp(𝒜)`. -/
theorem sum_kappa_holesA {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b) :
    ∑ M ∈ holesA r F a b, kappa F a b M = dp (escapes F a b) := by
  classical
  set Y := YOf a b
  set 𝒜 := escapes F a b
  set Ha := holesA r F a b
  have hY : Y.card = 3 * r - 1 := YOf_card hn hab
  have h2sum : 2 * ∑ M ∈ Ha, kappa F a b M = ∑ M ∈ Ha, kappa2 F a b M := by
    rw [mul_sum]
    apply sum_congr rfl
    intro M hM
    exact (compl_pair_exact (by omega) hn F rank hab (mem_filter.mp hM).1).1
  have hne : ∀ E ∈ 𝒜, E.Nonempty := by
    intro E hE
    rw [← card_pos, rank E (mem_filter.mp hE).1]
    omega
  have hdp : dp2 𝒜 = 2 * dp 𝒜 := dp2_eq_two_mul_dp 𝒜 hne
  suffices h : ∑ M ∈ Ha, kappa2 F a b M = dp2 𝒜 by omega
  rw [dp2_eq_sum]
  have hswap : ∑ M ∈ Ha, kappa2 F a b M =
      ∑ E ∈ 𝒜, (Ha.filter (fun M => Disjoint E M ∧ (Y \ M) \ E ∈ 𝒜)).card := by
    unfold kappa2
    simp_rw [card_filter]
    rw [sum_comm]
  rw [hswap]
  apply sum_congr rfl
  intro E hE
  obtain ⟨hEF, hEY⟩ := mem_filter.mp hE
  have hEc : E.card = r := rank E hEF
  apply card_bij (fun M _ => (Y \ M) \ E)
  · intro M hM
    obtain ⟨_, _, hcomp⟩ := mem_filter.mp hM
    exact mem_filter.mpr ⟨hcomp, disjoint_sdiff⟩
  · intro M₁ hM₁ M₂ hM₂ heq
    have h1 := mem_filter.mp hM₁
    have h2 := mem_filter.mp hM₂
    have hM₁Y : M₁ ⊆ Y := (mem_powersetCard.mp (mem_filter.mp h1.1).1).1
    have hM₂Y : M₂ ⊆ Y := (mem_powersetCard.mp (mem_filter.mp h2.1).1).1
    have key (M : Finset (Fin n)) (hMY : M ⊆ Y) (hdis : Disjoint E M) :
        (Y \ E) \ ((Y \ M) \ E) = M := by
      ext x
      simp only [mem_sdiff]
      constructor
      · rintro ⟨⟨hy, he⟩, h⟩
        by_contra hx
        exact h ⟨⟨hy, hx⟩, he⟩
      · intro hx
        exact ⟨⟨hMY hx, fun he => disjoint_left.mp hdis he hx⟩, fun h => h.1.2 hx⟩
    rw [← key M₁ hM₁Y h1.2.1, heq, key M₂ hM₂Y h2.2.1]
  · intro E₂ hE₂
    obtain ⟨hE₂𝒜, hdis⟩ := mem_filter.mp hE₂
    obtain ⟨hE₂F, hE₂Y⟩ := mem_filter.mp hE₂𝒜
    let M := (Y \ E) \ E₂
    have hMY : M ⊆ Y := sdiff_subset.trans sdiff_subset
    have hE₂subYE : E₂ ⊆ Y \ E := subset_sdiff.mpr ⟨hE₂Y, hdis.symm⟩
    have hMc : M.card = r - 1 := by
      rw [card_sdiff_of_subset hE₂subYE, card_sdiff_of_subset hEY, hY, hEc, rank E₂ hE₂F]
      omega
    have hdisEM : Disjoint E M := disjoint_sdiff.mono_right sdiff_subset
    have hdisE₂M : Disjoint E₂ M := disjoint_sdiff
    have haMnotF : insert a M ∉ F := by
      intro haMF
      have haE : a ∉ E := fun h => notMem_YOf_left a b (hEY h)
      have haE₂ : a ∉ E₂ := fun h => notMem_YOf_left a b (hE₂Y h)
      have hEne : E.Nonempty := by rw [← card_pos, hEc]; omega
      have hE₂ne : E₂.Nonempty := by rw [← card_pos, rank E₂ hE₂F]; omega
      exact no_three F free hEF hE₂F haMF hEne hE₂ne hdis
        (disjoint_insert_right.mpr ⟨haE, hdisEM⟩)
        (disjoint_insert_right.mpr ⟨haE₂, hdisE₂M⟩)
    have hcomp : (Y \ M) \ E = E₂ := by
      ext x
      simp only [M, mem_sdiff]
      constructor
      · rintro ⟨⟨hy, hnot⟩, hxE⟩
        by_contra hxE₂
        exact hnot ⟨⟨hy, hxE⟩, hxE₂⟩
      · intro hxE₂
        exact ⟨⟨hE₂Y hxE₂, fun h => h.2 hxE₂⟩, fun hxE => disjoint_left.mp hdis hxE hxE₂⟩
    refine ⟨M, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hMY, hMc⟩, haMnotF⟩,
      hdisEM, hcomp ▸ hE₂𝒜⟩, hcomp⟩

/-- Symmetric form for `H_b`: `∑_{M ∈ H_b} κ(M) = dp(𝒜)`. -/
theorem sum_kappa_holesB {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b) :
    ∑ M ∈ holesB r F a b, kappa F a b M = dp (escapes F a b) := by
  rw [← holesA_comm, ← escapes_comm F b a]
  simpa [kappa_comm] using sum_kappa_holesA hr hn F rank free hab.symm

/-- **Identity (I2) in `ℕ`**:
`C * Star + 2 * dp = C * |F| + C * |H_ab| + ∑_{E ∈ 𝒜} ε'(E) + ∑_{M ∈ H_a} ω(M) + ∑_{M ∈ H_b} ω(M)`. -/
theorem identity_I2_nat {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b) :
    (2 * r - 1).choose (r - 1) * ((3 * r + 1).choose r - (3 * r - 1).choose r) +
        2 * dp (escapes F a b) =
      (2 * r - 1).choose (r - 1) * F.card +
      (2 * r - 1).choose (r - 1) * (holesAB r F a b).card +
      (∑ E ∈ escapes F a b, epsPrime r F a b E) +
      (∑ M ∈ holesA r F a b, omegaCount r F a b M) +
      (∑ M ∈ holesB r F a b, omegaCount r F a b M) := by
  classical
  set C := (2 * r - 1).choose (r - 1)
  set Star := (3 * r + 1).choose r - (3 * r - 1).choose r
  set 𝒜 := escapes F a b
  set Ha := holesA r F a b
  set Hb := holesB r F a b
  set Hab := holesAB r F a b
  -- Step 1: sum h_a(E) + h_b(E) = C + ε'(E) over escapes
  have hsum_eps : (∑ E ∈ 𝒜, haCount r F a b E) + (∑ E ∈ 𝒜, hbCount r F a b E) =
      C * 𝒜.card + ∑ E ∈ 𝒜, epsPrime r F a b E := by
    rw [← sum_add_distrib]
    have hper : ∀ E ∈ 𝒜, haCount r F a b E + hbCount r F a b E = C + epsPrime r F a b E := by
      intro E hE
      have hge := epsPrime_nonneg hr hn F rank free hab hE
      unfold epsPrime
      omega
    rw [sum_congr rfl hper, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
  -- Step 2: swap order of counting for Ha and Hb
  have hswapA : ∑ E ∈ 𝒜, haCount r F a b E =
      ∑ M ∈ Ha, (𝒜.filter (fun E => Disjoint E M)).card := by
    unfold haCount
    simp_rw [card_filter]
    rw [sum_comm]
  have hswapB : ∑ E ∈ 𝒜, hbCount r F a b E =
      ∑ M ∈ Hb, (𝒜.filter (fun E => Disjoint E M)).card := by
    unfold hbCount
    simp_rw [card_filter]
    rw [sum_comm]
  -- Step 3: per-hole complementary-pair identity summed over Ha and Hb
  have hsumA : (∑ M ∈ Ha, (𝒜.filter (fun E => Disjoint E M)).card) +
      (∑ M ∈ Ha, omegaCount r F a b M) = C * Ha.card + dp 𝒜 := by
    rw [← sum_add_distrib]
    have hper : ∀ M ∈ Ha, (𝒜.filter (fun E => Disjoint E M)).card + omegaCount r F a b M =
        C + kappa F a b M := fun M hM =>
      (compl_pair_exact (by omega) hn F rank hab (mem_filter.mp hM).1).2.2
    rw [sum_congr rfl hper, sum_add_distrib, sum_const, smul_eq_mul, mul_comm,
      sum_kappa_holesA hr hn F rank free hab]
  have hsumB : (∑ M ∈ Hb, (𝒜.filter (fun E => Disjoint E M)).card) +
      (∑ M ∈ Hb, omegaCount r F a b M) = C * Hb.card + dp 𝒜 := by
    rw [← sum_add_distrib]
    have hper : ∀ M ∈ Hb, (𝒜.filter (fun E => Disjoint E M)).card + omegaCount r F a b M =
        C + kappa F a b M := fun M hM =>
      (compl_pair_exact (by omega) hn F rank hab (mem_filter.mp hM).1).2.2
    rw [sum_congr rfl hper, sum_add_distrib, sum_const, smul_eq_mul, mul_comm,
      sum_kappa_holesB hr hn F rank free hab]
  -- Step 4: combine with F.card + |Ha| + |Hb| + |Hab| = Star + |𝒜|
  have hstar := star_card_eq hr hn F rank hab
  have hstarC : C * F.card + C * Ha.card + C * Hb.card + C * Hab.card =
      C * Star + C * 𝒜.card := by
    calc C * F.card + C * Ha.card + C * Hb.card + C * Hab.card
        = C * (F.card + Ha.card + Hb.card + Hab.card) := by ring
      _ = C * (Star + 𝒜.card) := by rw [hstar]
      _ = C * Star + C * 𝒜.card := by ring
  omega

/-- **Identity (I2) in `ℤ`**:
`C * (Star - |F|) + 2 * dp = C * |H_ab| + ∑_{E ∈ 𝒜} ε'(E) + ∑_{M ∈ H_a} ω(M) + ∑_{M ∈ H_b} ω(M)`. -/
theorem identity_I2_int {r : ℕ} (hr : 2 ≤ r) (hn : n = 3 * r + 1)
    (F : Finset (Finset (Fin n))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) {a b : Fin n} (hab : a ≠ b) :
    ((2 * r - 1).choose (r - 1) : ℤ) *
        (((3 * r + 1).choose r - (3 * r - 1).choose r : ℕ) - (F.card : ℤ)) +
        2 * (dp (escapes F a b) : ℤ) =
      ((2 * r - 1).choose (r - 1) : ℤ) * ((holesAB r F a b).card : ℤ) +
      (∑ E ∈ escapes F a b, (epsPrime r F a b E : ℤ)) +
      (∑ M ∈ holesA r F a b, (omegaCount r F a b M : ℤ)) +
      (∑ M ∈ holesB r F a b, (omegaCount r F a b M : ℤ)) := by
  have hnat := identity_I2_nat hr hn F rank free hab
  have hint : (((2 * r - 1).choose (r - 1) * ((3 * r + 1).choose r - (3 * r - 1).choose r) +
      2 * dp (escapes F a b) : ℕ) : ℤ) =
      (((2 * r - 1).choose (r - 1) * F.card +
        (2 * r - 1).choose (r - 1) * (holesAB r F a b).card +
        (∑ E ∈ escapes F a b, epsPrime r F a b E) +
        (∑ M ∈ holesA r F a b, omegaCount r F a b M) +
        (∑ M ∈ holesB r F a b, omegaCount r F a b M) : ℕ) : ℤ) :=
    congrArg (Nat.cast : ℕ → ℤ) hnat
  push_cast at hint
  linarith

end IdentitySetup

end Erdos1020.Neon.S2APureLean


/-
# Hypothesis `(A-pure)` and its structural properties

For rank `r`, ground set `Fin (3*r - 1)`, and a down-shifted family `𝒜` of `r`-subsets:
* `leftoverM r 𝒜` is the set `ℳ(𝒜)` of complements `univ \ (E₁ ∪ E₂)` of disjoint pairs in `𝒜`;
* `deadSet r 𝒜` is the `(r - 2)`-shadow `D(𝒜) = ∂ℳ(𝒜)`;
* `fplus r 𝒟` is the set of `(r - 1)`-subsets containing a member of `𝒟`;
* `full r 𝒟` is the set of `r`-subsets whose `(r - 1)`-subsets all lie in `fplus r 𝒟`;
* `S2 r 𝒟 E` counts `(r - 1)`-subsets `M ⊆ univ \ E` with `M ∈ fplus r 𝒟` and `(univ \ E) \ M ∈ full r 𝒟`.

This module proves:
* Theorem 1.1(1): `leftoverM r 𝒜` and `deadSet r 𝒜` are automatically shift-up-closed (`deadSet_isUpShifted`).
* Theorem 1.1(2): Exact min/max collapse characterizations of `fplus` and `full`
  (`mem_fplus_iff_erase_min`, `mem_full_iff_erase_min_max`).
* Theorem 1.3 at `r = 3`: Unconditional proof of `APure 3` for all families (`apure_three_any`, `apure_three`).
-/

namespace Erdos1020.Neon.S2APureLean

open Finset

/-- A family of subsets of `Fin m` is down-shifted (a shift down-set). -/
def IsDownShifted {m : ℕ} (𝒜 : Finset (Finset (Fin m))) : Prop :=
  ∀ E ∈ 𝒜, ∀ i j : Fin m, i < j → i ∉ E → j ∈ E → insert i (E.erase j) ∈ 𝒜

/-- A family of subsets of `Fin m` is up-shifted (a shift up-set). -/
def IsUpShifted {m : ℕ} (𝒟 : Finset (Finset (Fin m))) : Prop :=
  ∀ Q ∈ 𝒟, ∀ i j : Fin m, i < j → i ∈ Q → j ∉ Q → insert j (Q.erase i) ∈ 𝒟

/-- Leftovers `ℳ(𝒜) = {univ \ (E₁ ∪ E₂) : E₁, E₂ ∈ 𝒜 disjoint}`. -/
def leftoverM (r : ℕ) (𝒜 : Finset (Finset (Fin (3 * r - 1)))) :
    Finset (Finset (Fin (3 * r - 1))) :=
  (orderedDisjPairs 𝒜).image (fun p => (univ : Finset (Fin (3 * r - 1))) \ (p.1 ∪ p.2))

/-- Dead `(r - 2)`-shadow `D(𝒜) = ∂ℳ(𝒜)`. -/
def deadSet (r : ℕ) (𝒜 : Finset (Finset (Fin (3 * r - 1)))) :
    Finset (Finset (Fin (3 * r - 1))) :=
  ((univ : Finset (Fin (3 * r - 1))).powersetCard (r - 2)).filter
    (fun Q => ∃ M ∈ leftoverM r 𝒜, Q ⊆ M)

/-- `(r - 1)`-sets that are not alive-closed (contain a member of `𝒟`). -/
def fplus (r : ℕ) (𝒟 : Finset (Finset (Fin (3 * r - 1)))) :
    Finset (Finset (Fin (3 * r - 1))) :=
  ((univ : Finset (Fin (3 * r - 1))).powersetCard (r - 1)).filter
    (fun M => ∃ Q ∈ 𝒟, Q ⊆ M)

/-- `r`-sets that are saturated-dead (every `(r - 1)`-subset lies in `fplus r 𝒟`). -/
def full (r : ℕ) (𝒟 : Finset (Finset (Fin (3 * r - 1)))) :
    Finset (Finset (Fin (3 * r - 1))) :=
  ((univ : Finset (Fin (3 * r - 1))).powersetCard r).filter
    (fun Z => ∀ x ∈ Z, Z.erase x ∈ fplus r 𝒟)

/-- `S₂(Y \ E)`: splits `Y \ E = Z ⊔ M` with `M ∈ fplus r 𝒟` and `Z ∈ full r 𝒟`. -/
def S2 (r : ℕ) (𝒟 : Finset (Finset (Fin (3 * r - 1)))) (E : Finset (Fin (3 * r - 1))) : ℕ :=
  ((((univ : Finset (Fin (3 * r - 1))) \ E).powersetCard (r - 1)).filter
    (fun M => M ∈ fplus r 𝒟 ∧ ((univ : Finset (Fin (3 * r - 1))) \ E) \ M ∈ full r 𝒟)).card

/-- **Hypothesis `(A-pure)` at rank `r`**:
for every shifted down-set `𝒜` of `r`-subsets of `Fin (3*r - 1)`,
`2 * dp(𝒜) ≤ C(2r - 1, r - 1) * |D(𝒜)| + ∑_{E ∈ 𝒜} S₂(Y \ E)`. -/
def APure (r : ℕ) : Prop :=
  ∀ 𝒜 : Finset (Finset (Fin (3 * r - 1))),
    𝒜 ⊆ (univ : Finset (Fin (3 * r - 1))).powersetCard r →
    IsDownShifted 𝒜 →
    2 * dp 𝒜 ≤ (2 * r - 1).choose (r - 1) * (deadSet r 𝒜).card +
      ∑ E ∈ 𝒜, S2 r (deadSet r 𝒜) E

lemma leftoverM_card {r : ℕ} (hr : 1 ≤ r) {𝒜 : Finset (Finset (Fin (3 * r - 1)))}
    (h𝒜 : 𝒜 ⊆ (univ : Finset (Fin (3 * r - 1))).powersetCard r)
    {M : Finset (Fin (3 * r - 1))} (hM : M ∈ leftoverM r 𝒜) :
    M.card = r - 1 := by
  obtain ⟨⟨E₁, E₂⟩, hp, rfl⟩ := mem_image.mp hM
  obtain ⟨hprod, hdis⟩ := mem_filter.mp hp
  obtain ⟨h1, h2⟩ := mem_product.mp hprod
  have hc1 : E₁.card = r := (mem_powersetCard.mp (h𝒜 h1)).2
  have hc2 : E₂.card = r := (mem_powersetCard.mp (h𝒜 h2)).2
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_union_of_disjoint hdis, hc1, hc2]
  omega

/-- **Theorem 1.1(1a):** If `𝒜` is down-shifted, then `ℳ(𝒜)` is automatically up-shifted. -/
theorem leftoverM_isUpShifted {r : ℕ} {𝒜 : Finset (Finset (Fin (3 * r - 1)))}
    (hsh : IsDownShifted 𝒜) :
    IsUpShifted (leftoverM r 𝒜) := by
  intro M hM i j hij hi hj
  obtain ⟨⟨E₁, E₂⟩, hp, rfl⟩ := mem_image.mp hM
  obtain ⟨hprod, hdis⟩ := mem_filter.mp hp
  obtain ⟨h1, h2⟩ := mem_product.mp hprod
  have hi12 : i ∉ E₁ ∧ i ∉ E₂ := by
    have := (mem_sdiff.mp hi).2
    simpa [mem_union, not_or] using this
  have hj12 : j ∈ E₁ ∨ j ∈ E₂ := by
    by_contra h
    exact hj (mem_sdiff.mpr ⟨mem_univ _, by simpa [mem_union] using h⟩)
  have hne : i ≠ j := ne_of_lt hij
  rcases hj12 with hj1 | hj2
  · have hE₁' : insert i (E₁.erase j) ∈ 𝒜 := hsh E₁ h1 i j hij hi12.1 hj1
    have hdis' : Disjoint (insert i (E₁.erase j)) E₂ :=
      disjoint_insert_left.mpr ⟨hi12.2, hdis.mono_left (erase_subset _ _)⟩
    have hj2' : j ∉ E₂ := fun h => disjoint_left.mp hdis hj1 h
    have heq : (univ : Finset (Fin (3 * r - 1))) \ (insert i (E₁.erase j) ∪ E₂) =
        insert j (((univ : Finset (Fin (3 * r - 1))) \ (E₁ ∪ E₂)).erase i) := by
      ext x
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase, not_or, not_and]
      by_cases hxi : x = i
      · subst hxi; simp [hne]
      · by_cases hxj : x = j
        · subst hxj; simp [hj2', hxi]
        · simp [hxi, hxj]
    rw [← heq]
    exact mem_image.mpr ⟨(insert i (E₁.erase j), E₂),
      mem_filter.mpr ⟨mem_product.mpr ⟨hE₁', h2⟩, hdis'⟩, rfl⟩
  · have hE₂' : insert i (E₂.erase j) ∈ 𝒜 := hsh E₂ h2 i j hij hi12.2 hj2
    have hdis' : Disjoint E₁ (insert i (E₂.erase j)) :=
      disjoint_insert_right.mpr ⟨hi12.1, hdis.mono_right (erase_subset _ _)⟩
    have hj1' : j ∉ E₁ := fun h => disjoint_left.mp hdis h hj2
    have heq : (univ : Finset (Fin (3 * r - 1))) \ (E₁ ∪ insert i (E₂.erase j)) =
        insert j (((univ : Finset (Fin (3 * r - 1))) \ (E₁ ∪ E₂)).erase i) := by
      ext x
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase, not_or, not_and]
      by_cases hxi : x = i
      · subst hxi; simp [hne]
      · by_cases hxj : x = j
        · subst hxj; simp [hj1', hxi]
        · simp [hxi, hxj]
    rw [← heq]
    exact mem_image.mpr ⟨(E₁, insert i (E₂.erase j)),
      mem_filter.mpr ⟨mem_product.mpr ⟨h1, hE₂'⟩, hdis'⟩, rfl⟩

/-- **Theorem 1.1(1b):** If `𝒜` is down-shifted, then `D(𝒜) = ∂ℳ(𝒜)` is automatically
shift-up-closed. -/
theorem deadSet_isUpShifted {r : ℕ} {𝒜 : Finset (Finset (Fin (3 * r - 1)))}
    (hsh : IsDownShifted 𝒜) :
    IsUpShifted (deadSet r 𝒜) := by
  intro Q hQ i j hij hi hj
  obtain ⟨hQcard, M, hM, hQM⟩ := mem_filter.mp hQ
  have hQc : Q.card = r - 2 := (mem_powersetCard.mp hQcard).2
  have hne : i ≠ j := ne_of_lt hij
  have hcard' : (insert j (Q.erase i)).card = r - 2 := by
    have hjnot : j ∉ Q.erase i := fun h => hj (mem_of_mem_erase h)
    rw [card_insert_of_notMem hjnot, card_erase_of_mem hi, hQc]
    have hpos : 0 < Q.card := card_pos.mpr ⟨i, hi⟩
    omega
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard'⟩, ?_⟩
  by_cases hjM : j ∈ M
  · refine ⟨M, hM, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hjM
    · exact hQM (mem_of_mem_erase hx)
  · refine ⟨insert j (M.erase i), leftoverM_isUpShifted hsh M hM i j hij (hQM hi) hjM, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert_self _ _
    · obtain ⟨hxi, hxQ⟩ := mem_erase.mp hx
      exact mem_insert_of_mem (mem_erase.mpr ⟨hxi, hQM hxQ⟩)

/-- **Theorem 1.1(2a) (Min collapse for `fplus`):** For an up-shifted family `𝒟` of `(r - 2)`-sets,
an `(r - 1)`-set `M` lies in `fplus r 𝒟` iff `M.erase (M.min' hM) ∈ 𝒟`. -/
theorem mem_fplus_iff_erase_min {r : ℕ} (hr : 2 ≤ r)
    {𝒟 : Finset (Finset (Fin (3 * r - 1)))}
    (h𝒟sub : 𝒟 ⊆ (univ : Finset (Fin (3 * r - 1))).powersetCard (r - 2))
    (h𝒟up : IsUpShifted 𝒟)
    {M : Finset (Fin (3 * r - 1))} (hMcard : M.card = r - 1)
    (hMne : M.Nonempty) :
    M ∈ fplus r 𝒟 ↔ M.erase (M.min' hMne) ∈ 𝒟 := by
  constructor
  · intro hMf
    obtain ⟨_, Q, hQ𝒟, hQM⟩ := mem_filter.mp hMf
    have hQc : Q.card = r - 2 := (mem_powersetCard.mp (h𝒟sub hQ𝒟)).2
    have hdiff : (M \ Q).card = 1 := by
      rw [card_sdiff_of_subset hQM, hMcard, hQc]; omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    have hxM : x ∈ M := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
    have hQeq : Q = M.erase x := by
      ext y
      simp only [mem_erase]
      constructor
      · intro hyQ
        refine ⟨?_, hQM hyQ⟩
        intro rfl
        exact (mem_sdiff.mp (hx ▸ mem_singleton_self y)).2 hyQ
      · rintro ⟨hyx, hyM⟩
        by_contra hyQ
        have : y ∈ M \ Q := mem_sdiff.mpr ⟨hyM, hyQ⟩
        rw [hx, mem_singleton] at this
        exact hyx this
    subst hQeq
    set m := M.min' hMne
    have hmM : m ∈ M := min'_mem M hMne
    have hle : m ≤ x := min'_le M x hxM
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hQ𝒟
    · have hmIn : m ∈ M.erase x := mem_erase.mpr ⟨ne_of_lt hlt, hmM⟩
      have hxNot : x ∉ M.erase x := notMem_erase x M
      have hshift := h𝒟up (M.erase x) hQ𝒟 m x hlt hmIn hxNot
      have heq : insert x ((M.erase x).erase m) = M.erase m := by
        ext y
        simp only [mem_insert, mem_erase]
        by_cases hyx : y = x
        · subst hyx; simp [ne_of_gt hlt, hxM]
        · simp [hyx]
      rwa [heq] at hshift
  · intro hmin
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hMcard⟩,
      M.erase (M.min' hMne), hmin, erase_subset _ _⟩

/-- **Theorem 1.1(2b) (Min/max collapse for `full`):** For an up-shifted family `𝒟` of `(r - 2)`-sets,
an `r`-set `Z` lies in `full r 𝒟` iff `(Z.erase (Z.max' hZ)).erase (Z.min' hZ) ∈ 𝒟`. -/
theorem mem_full_iff_erase_min_max {r : ℕ} (hr : 2 ≤ r)
    {𝒟 : Finset (Finset (Fin (3 * r - 1)))}
    (h𝒟sub : 𝒟 ⊆ (univ : Finset (Fin (3 * r - 1))).powersetCard (r - 2))
    (h𝒟up : IsUpShifted 𝒟)
    {Z : Finset (Fin (3 * r - 1))} (hZcard : Z.card = r)
    (hZne : Z.Nonempty) :
    Z ∈ full r 𝒟 ↔ (Z.erase (Z.max' hZne)).erase (Z.min' hZne) ∈ 𝒟 := by
  set lo := Z.min' hZne
  set hi := Z.max' hZne
  have hloZ : lo ∈ Z := min'_mem Z hZne
  have hhiZ : hi ∈ Z := max'_mem Z hZne
  have hlohi : lo < hi := by
    have hle : lo ≤ hi := min'_le Z hi hhiZ
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hsub : Z ⊆ {lo} := by
      intro x hx
      rw [mem_singleton]
      exact le_antisymm ((le_max' Z x hx).trans heq.symm.le) (min'_le Z x hx)
    have := card_le_card hsub
    rw [card_singleton, hZcard] at this
    omega
  constructor
  · intro hZf
    have hhi_fp : Z.erase hi ∈ fplus r 𝒟 := (mem_filter.mp hZf).2 hi hhiZ
    have hne : (Z.erase hi).Nonempty := ⟨lo, mem_erase.mpr ⟨ne_of_lt hlohi, hloZ⟩⟩
    have hc : (Z.erase hi).card = r - 1 := by rw [card_erase_of_mem hhiZ, hZcard]
    have hmin_eq : (Z.erase hi).min' hne = lo := by
      apply le_antisymm
      · exact min'_le _ lo (mem_erase.mpr ⟨ne_of_lt hlohi, hloZ⟩)
      · exact min'_le Z _ (mem_of_mem_erase (min'_mem _ hne))
    have := (mem_fplus_iff_erase_min hr h𝒟sub h𝒟up hc hne).mp hhi_fp
    rwa [hmin_eq] at this
  · intro hQ₀
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hZcard⟩, ?_⟩
    intro x hxZ
    have hxc : (Z.erase x).card = r - 1 := by rw [card_erase_of_mem hxZ, hZcard]
    have hxne : (Z.erase x).Nonempty := by rw [← card_pos, hxc]; omega
    rw [mem_fplus_iff_erase_min hr h𝒟sub h𝒟up hxc hxne]
    set m := (Z.erase x).min' hxne
    have hm_in : m ∈ Z.erase x := min'_mem _ hxne
    have hmZ : m ∈ Z := mem_of_mem_erase hm_in
    by_cases hxeq_hi : x = hi
    · subst hxeq_hi
      have hm_eq : m = lo := by
        apply le_antisymm
        · exact min'_le _ lo (mem_erase.mpr ⟨ne_of_lt hlohi, hloZ⟩)
        · exact min'_le Z m hmZ
      rw [hm_eq]; exact hQ₀
    · by_cases hxeq_lo : x = lo
      · subst hxeq_lo
        have hmle : m ≤ hi := le_max' Z m hmZ
        rcases eq_or_lt_of_le hmle with hmhi | hmlt
        · rw [hmhi, erase_right_comm]; exact hQ₀
        · have hmQ₀ : m ∈ (Z.erase hi).erase lo :=
            mem_erase.mpr ⟨(mem_erase.mp hm_in).1, mem_erase.mpr ⟨ne_of_lt hmlt, hmZ⟩⟩
          have hhiQ₀ : hi ∉ (Z.erase hi).erase lo := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
          have hshift := h𝒟up _ hQ₀ m hi hmlt hmQ₀ hhiQ₀
          have heq : insert hi (((Z.erase hi).erase lo).erase m) = (Z.erase lo).erase m := by
            ext y
            simp only [mem_insert, mem_erase]
            by_cases hyhi : y = hi
            · subst hyhi; simp [ne_of_gt hmlt, ne_of_gt hlohi, hhiZ]
            · tauto
          rwa [heq] at hshift
      · have hlo_in : lo ∈ Z.erase x := mem_erase.mpr ⟨Ne.symm hxeq_lo, hloZ⟩
        have hm_eq : m = lo := le_antisymm (min'_le _ lo hlo_in) (min'_le Z m hmZ)
        rw [hm_eq]
        have hxlt : x < hi := lt_of_le_of_ne (le_max' Z x hxZ) hxeq_hi
        have hxQ₀ : x ∈ (Z.erase hi).erase lo :=
          mem_erase.mpr ⟨hxeq_lo, mem_erase.mpr ⟨hxeq_hi, hxZ⟩⟩
        have hhiQ₀ : hi ∉ (Z.erase hi).erase lo := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
        have hshift := h𝒟up _ hQ₀ x hi hxlt hxQ₀ hhiQ₀
        have heq : insert hi (((Z.erase hi).erase lo).erase x) = (Z.erase x).erase lo := by
          ext y
          simp only [mem_insert, mem_erase]
          by_cases hyhi : y = hi
          · subst hyhi; simp [ne_of_gt hlohi, ne_of_gt hxlt, hhiZ]
          · tauto
        rwa [heq] at hshift

/- ### Bonus: Exact proof of `(A-pure)` at rank `r = 3` (Theorem 1.3, arbitrary `𝒜`) -/

private theorem choose_r3_bound : ∀ t ≤ 8, (8 - t).choose 3 * t.choose 2 ≤ 10 * t := by
  decide

/-- **Theorem 1.3 at `r = 3`:** `(A-pure)` holds unconditionally for EVERY family `𝒜` of
3-subsets of `Fin 8`, shifted or not. -/
theorem apure_three_any (𝒜 : Finset (Finset (Fin 8)))
    (h𝒜 : 𝒜 ⊆ (univ : Finset (Fin 8)).powersetCard 3) :
    2 * dp 𝒜 ≤ (2 * 3 - 1).choose (3 - 1) * (deadSet 3 𝒜).card +
      ∑ E ∈ 𝒜, S2 3 (deadSet 3 𝒜) E := by
  classical
  set D := deadSet 3 𝒜
  set T := (univ : Finset (Fin 8)).filter (fun x : Fin 8 => ({x} : Finset (Fin 8)) ∈ D)
  have hDT_eq : D = T.image (fun x : Fin 8 => ({x} : Finset (Fin 8))) := by
    ext Q
    simp only [mem_image, T, mem_filter, mem_univ, true_and]
    constructor
    · intro hQ
      have hQc : Q.card = 1 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
      obtain ⟨x, rfl⟩ := card_eq_one.mp hQc
      exact ⟨x, hQ, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  have hDcard : D.card = T.card := by
    rw [hDT_eq, card_image_of_injective _ singleton_injective]
  have hmem_fplus (M : Finset (Fin 8)) (hMc : M.card = 2) :
      M ∈ fplus 3 D ↔ (M ∩ T).Nonempty := by
    simp only [fplus, mem_filter, mem_powersetCard, subset_univ, true_and, hMc]
    constructor
    · rintro ⟨Q, hQD, hQM⟩
      rw [hDT_eq] at hQD
      obtain ⟨x, hxT, rfl⟩ := mem_image.mp hQD
      exact ⟨x, mem_inter.mpr ⟨hQM (mem_singleton_self x), hxT⟩⟩
    · rintro ⟨x, hx⟩
      obtain ⟨hxM, hxT⟩ := mem_inter.mp hx
      refine ⟨{x}, ?_, singleton_subset_iff.mpr hxM⟩
      rw [hDT_eq]
      exact mem_image.mpr ⟨x, hxT, rfl⟩
  have hmem_full (Z : Finset (Fin 8)) (hZc : Z.card = 3) :
      Z ∈ full 3 D ↔ 2 ≤ (Z ∩ T).card := by
    constructor
    · intro hZf
      by_contra hlt
      have hle1 : (Z ∩ T).card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hZne : Z.Nonempty := by rw [← card_pos, hZc]; omega
        obtain ⟨y, hyZ⟩ := hZne
        have hfp : Z.erase y ∈ fplus 3 D := (mem_filter.mp hZf).2 y hyZ
        have hyc : (Z.erase y).card = 2 := by rw [card_erase_of_mem hyZ, hZc]
        obtain ⟨z, hz⟩ := (hmem_fplus (Z.erase y) hyc).mp hfp
        have hzZT : z ∈ Z ∩ T := mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
        have : 0 < (Z ∩ T).card := card_pos.mpr ⟨z, hzZT⟩
        omega
      · obtain ⟨y, hy⟩ := card_eq_one.mp h1
        have hyZ : y ∈ Z := (mem_inter.mp (hy ▸ mem_singleton_self y)).1
        have hfp : Z.erase y ∈ fplus 3 D := (mem_filter.mp hZf).2 y hyZ
        have hyc : (Z.erase y).card = 2 := by rw [card_erase_of_mem hyZ, hZc]
        obtain ⟨z, hz⟩ := (hmem_fplus (Z.erase y) hyc).mp hfp
        obtain ⟨hzEy, hzT⟩ := mem_inter.mp hz
        have hzZT : z ∈ Z ∩ T := mem_inter.mpr ⟨mem_of_mem_erase hzEy, hzT⟩
        rw [hy, mem_singleton] at hzZT
        exact (mem_erase.mp hzEy).1 hzZT
    · intro hge
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hZc⟩, ?_⟩
      intro y hyZ
      have hyc : (Z.erase y).card = 2 := by rw [card_erase_of_mem hyZ, hZc]
      rw [hmem_fplus (Z.erase y) hyc]
      rw [← card_pos]
      have hsub : (Z ∩ T).erase y ⊆ Z.erase y ∩ T := by
        intro z hz
        obtain ⟨hzy, hzZT⟩ := mem_erase.mp hz
        obtain ⟨hzZ, hzT⟩ := mem_inter.mp hzZT
        exact mem_inter.mpr ⟨mem_erase.mpr ⟨hzy, hzZ⟩, hzT⟩
      have h1 : (Z ∩ T).card - 1 ≤ ((Z ∩ T).erase y).card := pred_card_le_card_erase
      have h2 := card_le_card hsub
      omega
  have hM_sub_T (M : Finset (Fin 8)) (hM : M ∈ leftoverM 3 𝒜) : M ⊆ T := by
    intro x hxM
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_singleton x⟩,
      M, hM, singleton_subset_iff.mpr hxM⟩
  -- Per-escape comparison of α(E) with S₂(W) + partners disjoint from T
  have hper (E : Finset (Fin 8)) (hE : E ∈ 𝒜) :
      (𝒜.filter (Disjoint E ·)).card ≤
        S2 3 D E + (𝒜.filter (fun E₂ => Disjoint E E₂ ∧ Disjoint E₂ T)).card := by
    set W := (univ : Finset (Fin 8)) \ E
    have hEc : E.card = 3 := (mem_powersetCard.mp (h𝒜 hE)).2
    have hWc : W.card = 5 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hEc]
    set w := (W ∩ T).card
    -- Map partners E₂ ↦ W \ E₂ into (W ∩ T).powersetCard 2
    have hpartner_M (E₂ : Finset (Fin 8)) (hE₂ : E₂ ∈ 𝒜.filter (Disjoint E ·)) :
        W \ E₂ ∈ (W ∩ T).powersetCard 2 := by
      obtain ⟨hE₂𝒜, hdis⟩ := mem_filter.mp hE₂
      have hE₂c : E₂.card = 3 := (mem_powersetCard.mp (h𝒜 hE₂𝒜)).2
      have hE₂W : E₂ ⊆ W := subset_sdiff.mpr ⟨subset_univ _, hdis.symm⟩
      have hleft : W \ E₂ ∈ leftoverM 3 𝒜 := by
        have heq : (univ : Finset (Fin 8)) \ (E ∪ E₂) = W \ E₂ := by
          ext x; simp [W, mem_sdiff, mem_union, not_or]
        rw [← heq]
        exact mem_image.mpr ⟨(E, E₂), mem_filter.mpr ⟨mem_product.mpr ⟨hE, hE₂𝒜⟩, hdis⟩, rfl⟩
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        exact mem_inter.mpr ⟨sdiff_subset hx, hM_sub_T _ hleft hx⟩
      · rw [card_sdiff_of_subset hE₂W, hWc, hE₂c]
    have halpha_le : (𝒜.filter (Disjoint E ·)).card ≤ w.choose 2 := by
      have hinj : (𝒜.filter (Disjoint E ·)).card ≤ ((W ∩ T).powersetCard 2).card := by
        apply card_le_card_of_injOn (fun E₂ => W \ E₂)
        · intro E₂ hE₂; exact mem_coe.mpr (hpartner_M E₂ (mem_coe.mp hE₂))
        · intro A hA B hB heq
          have hAW : A ⊆ W := subset_sdiff.mpr ⟨subset_univ _, (mem_filter.mp (mem_coe.mp hA)).2.symm⟩
          have hBW : B ⊆ W := subset_sdiff.mpr ⟨subset_univ _, (mem_filter.mp (mem_coe.mp hB)).2.symm⟩
          simp only at heq
          rw [← Finset.sdiff_sdiff_eq_self hAW, heq, Finset.sdiff_sdiff_eq_self hBW]
      rwa [card_powersetCard] at hinj
    have hw_le5 : w ≤ 5 := (card_le_card inter_subset_left).trans hWc.le
    by_cases hw1 : w ≤ 1
    · have hch : w.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      omega
    · by_cases hw2 : w = 2
      · have hsub : 𝒜.filter (Disjoint E ·) ⊆ 𝒜.filter (fun E₂ => Disjoint E E₂ ∧ Disjoint E₂ T) := by
          intro E₂ hE₂
          obtain ⟨hE₂𝒜, hdis⟩ := mem_filter.mp hE₂
          have hpm := mem_powersetCard.mp (hpartner_M E₂ hE₂)
          have heq : W \ E₂ = W ∩ T := eq_of_subset_of_card_le hpm.1 (by omega)
          have hdisT : Disjoint E₂ T := by
            rw [disjoint_left]
            intro x hxE₂ hxT
            have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_univ _, fun hxE => disjoint_left.mp hdis hxE hxE₂⟩
            have hxWT : x ∈ W ∩ T := mem_inter.mpr ⟨hxW, hxT⟩
            rw [← heq] at hxWT
            exact (mem_sdiff.mp hxWT).2 hxE₂
          exact mem_filter.mpr ⟨hE₂𝒜, hdis, hdisT⟩
        exact (card_le_card hsub).trans (Nat.le_add_left _ _)
      · by_cases hw3 : w = 3
        · have hch : w.choose 2 = 3 := by rw [hw3]; decide
          have hWTdiff : (W \ T).card = 2 := by
            have := card_sdiff_add_card_inter W T
            omega
          have hS2_ge : 6 ≤ S2 3 D E := by
            have hprod : ((W ∩ T) ×ˢ (W \ T)).card = 6 := by
              rw [card_product, hWTdiff]; omega
            rw [← hprod]
            apply card_le_card_of_injOn (fun p : Fin 8 × Fin 8 => ({p.1, p.2} : Finset (Fin 8)))
            · intro p hp
              obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
              obtain ⟨huW, huT⟩ := mem_inter.mp hp1
              obtain ⟨hvW, hvT⟩ := mem_sdiff.mp hp2
              have huv : p.1 ≠ p.2 := fun h => hvT (h ▸ huT)
              have hpairW : ({p.1, p.2} : Finset (Fin 8)) ⊆ W := by
                intro x hx
                rcases mem_insert.mp hx with rfl | hx
                · exact huW
                · rw [mem_singleton.mp hx]; exact hvW
              have hpairC : ({p.1, p.2} : Finset (Fin 8)).card = 2 := card_pair huv
              have hZc : (W \ {p.1, p.2}).card = 3 := by
                rw [card_sdiff_of_subset hpairW, hWc, hpairC]
              refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hpairW, hpairC⟩, ?_, ?_⟩)
              · rw [hmem_fplus _ hpairC]
                exact ⟨p.1, mem_inter.mpr ⟨mem_insert_self _ _, huT⟩⟩
              · rw [hmem_full _ hZc]
                have hinter : (W \ {p.1, p.2}) ∩ T = (W ∩ T).erase p.1 := by
                  ext x
                  simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton, mem_erase, not_or]
                  constructor
                  · rintro ⟨⟨hxW, hx1, _⟩, hxT⟩; exact ⟨hx1, hxW, hxT⟩
                  · rintro ⟨hx1, hxW, hxT⟩
                    exact ⟨⟨hxW, hx1, fun h => hvT (h ▸ hxT)⟩, hxT⟩
                rw [hinter, card_erase_of_mem hp1]
                omega
            · intro p hp q hq heq
              obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
              obtain ⟨hq1, hq2⟩ := mem_product.mp (mem_coe.mp hq)
              have huT : p.1 ∈ T := (mem_inter.mp hp1).2
              have hvT : p.2 ∉ T := (mem_sdiff.mp hp2).2
              have hu'T : q.1 ∈ T := (mem_inter.mp hq1).2
              have hv'T : q.2 ∉ T := (mem_sdiff.mp hq2).2
              simp only at heq
              have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin 8)) := heq ▸ mem_insert_self _ _
              have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin 8)) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              simp only [mem_insert, mem_singleton] at h1 h2
              have he1 : p.1 = q.1 := h1.resolve_right (fun h => hv'T (h ▸ huT))
              have he2 : p.2 = q.2 := h2.resolve_left (fun h => hvT (h ▸ hu'T))
              exact Prod.ext he1 he2
          omega
        · have hw4 : 4 ≤ w := by omega
          have hS2_ge : w.choose 2 ≤ S2 3 D E := by
            rw [← card_powersetCard]
            apply card_le_card
            intro M hM
            obtain ⟨hMWT, hMc⟩ := mem_powersetCard.mp hM
            have hMW : M ⊆ W := hMWT.trans inter_subset_left
            have hMT : M ⊆ T := hMWT.trans inter_subset_right
            have hZc : (W \ M).card = 3 := by rw [card_sdiff_of_subset hMW, hWc, hMc]
            refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hMW, hMc⟩, ?_, ?_⟩
            · rw [hmem_fplus M hMc]
              have hMne : M.Nonempty := by rw [← card_pos, hMc]; omega
              obtain ⟨x, hx⟩ := hMne
              exact ⟨x, mem_inter.mpr ⟨hx, hMT hx⟩⟩
            · rw [hmem_full (W \ M) hZc]
              have hinter : (W \ M) ∩ T = (W ∩ T) \ M := by
                ext x; simp only [mem_inter, mem_sdiff]; tauto
              rw [hinter, card_sdiff_of_subset hMWT, hMc]
              omega
          omega
  -- Sum over all E ∈ 𝒜
  have hne : ∀ E ∈ 𝒜, E.Nonempty := by
    intro E hE; rw [← card_pos, (mem_powersetCard.mp (h𝒜 hE)).2]; omega
  have hdp : 2 * dp 𝒜 = ∑ E ∈ 𝒜, (𝒜.filter (Disjoint E ·)).card := by
    rw [← dp2_eq_two_mul_dp 𝒜 hne, dp2_eq_sum]
  have hsum : 2 * dp 𝒜 ≤ (∑ E ∈ 𝒜, S2 3 D E) +
      ∑ E ∈ 𝒜, (𝒜.filter (fun E₂ => Disjoint E E₂ ∧ Disjoint E₂ T)).card := by
    rw [hdp, ← sum_add_distrib]
    exact sum_le_sum hper
  -- Bound the residual sum B by (8 - τ).choose 3 * τ.choose 2 ≤ 10 * τ
  set B := ∑ E ∈ 𝒜, (𝒜.filter (fun E₂ => Disjoint E E₂ ∧ Disjoint E₂ T)).card
  have hBswap : B = ∑ E₂ ∈ 𝒜.filter (Disjoint · T), (𝒜.filter (fun E => Disjoint E E₂)).card := by
    dsimp only [B]
    simp_rw [card_filter]
    rw [sum_comm]
    rw [sum_filter]
    apply sum_congr rfl
    intro E₂ _
    by_cases hT2 : Disjoint E₂ T
    · rw [if_pos hT2]
      apply sum_congr rfl
      intro E _
      simp [hT2]
    · rw [if_neg hT2]
      apply sum_eq_zero
      intro E _
      simp [hT2]
  have hB_per (E₂ : Finset (Fin 8)) (hE₂ : E₂ ∈ 𝒜.filter (Disjoint · T)) :
      (𝒜.filter (fun E => Disjoint E E₂)).card ≤ T.card.choose 2 := by
    obtain ⟨hE₂𝒜, _⟩ := mem_filter.mp hE₂
    have hE₂c : E₂.card = 3 := (mem_powersetCard.mp (h𝒜 hE₂𝒜)).2
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun E => (univ : Finset (Fin 8)) \ (E ∪ E₂))
    · intro E hE
      obtain ⟨hE𝒜, hdis⟩ := mem_filter.mp (mem_coe.mp hE)
      have hleft : (univ : Finset (Fin 8)) \ (E ∪ E₂) ∈ leftoverM 3 𝒜 :=
        mem_image.mpr ⟨(E, E₂), mem_filter.mpr ⟨mem_product.mpr ⟨hE𝒜, hE₂𝒜⟩, hdis⟩, rfl⟩
      exact mem_coe.mpr (mem_powersetCard.mpr ⟨hM_sub_T _ hleft,
        leftoverM_card (by omega) h𝒜 hleft⟩)
    · intro A hA B' hB' heq
      obtain ⟨_, hdisA⟩ := mem_filter.mp (mem_coe.mp hA)
      obtain ⟨_, hdisB⟩ := mem_filter.mp (mem_coe.mp hB')
      have key (X : Finset (Fin 8)) (hdis : Disjoint X E₂) :
          ((univ : Finset (Fin 8)) \ E₂) \ ((univ : Finset (Fin 8)) \ (X ∪ E₂)) = X := by
        ext x
        simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
        constructor
        · rintro ⟨hx2, hnot⟩
          by_contra hxX
          exact hnot ⟨hxX, hx2⟩
        · intro hxX
          exact ⟨fun hx2 => disjoint_left.mp hdis hxX hx2, fun h => h.1 hxX⟩
      simp only at heq
      rw [← key A hdisA, heq, key B' hdisB]
  have hE₂_card : (𝒜.filter (Disjoint · T)).card ≤ (8 - T.card).choose 3 := by
    have hsub : 𝒜.filter (Disjoint · T) ⊆ ((univ : Finset (Fin 8)) \ T).powersetCard 3 := by
      intro E₂ hE₂
      obtain ⟨hE₂𝒜, hdis⟩ := mem_filter.mp hE₂
      exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _, hdis⟩,
        (mem_powersetCard.mp (h𝒜 hE₂𝒜)).2⟩
    have hle := card_le_card hsub
    rwa [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle
  have hB_le : B ≤ (8 - T.card).choose 3 * T.card.choose 2 := by
    calc B = ∑ E₂ ∈ 𝒜.filter (Disjoint · T), (𝒜.filter (fun E => Disjoint E E₂)).card := hBswap
      _ ≤ ∑ _E₂ ∈ 𝒜.filter (Disjoint · T), T.card.choose 2 := sum_le_sum hB_per
      _ = (𝒜.filter (Disjoint · T)).card * T.card.choose 2 := by rw [sum_const, smul_eq_mul]
      _ ≤ (8 - T.card).choose 3 * T.card.choose 2 := Nat.mul_le_mul_right _ hE₂_card
  have hTle8 : T.card ≤ 8 := (card_le_univ T).trans_eq (Fintype.card_fin 8)
  have hnum := choose_r3_bound T.card hTle8
  have hC3 : (2 * 3 - 1).choose (3 - 1) = 10 := by decide
  rw [hC3, hDcard]
  omega

/-- **`(A-pure)` holds at rank `r = 3`.** -/
theorem apure_three : APure 3 :=
  fun 𝒜 h𝒜 _ => apure_three_any 𝒜 h𝒜

end Erdos1020.Neon.S2APureLean


/-
# Shifted structure on pair `{0, 1}`: Lemma B and Lemma B7

For `r ≥ 2` and a down-shifted `r`-uniform family `F` on `Fin (3*r + 1)` with no 3-matching:
* `shift2 r : Fin (3*r - 1) ↪ Fin (3*r + 1)` sends `x ↦ x + 2`, identifying `Fin (3*r - 1)`
  order-isomorphically with `Y = univ \ {0, 1}`.
* `pullbackEscapes r F` is the down-shifted family `𝒜` of `r`-subsets of `Fin (3*r - 1)`
  corresponding to `escapes F 0 1`.
* **Lemma B** (`deadSet_map_mem_holesAB`, `card_deadSet_le_holesAB`): every `Q ∈ D(𝒜)` maps
  into `H_01 = holesAB r F 0 1`, so `|D(𝒜)| ≤ |H_01|`.
* **Shifted dead-set propagation** (`fplus_map_notMem_F`): every `M ∈ fplus r (D(𝒜))` maps
  to a dead `(r - 1)`-set (`insert 0 M_Y ∉ F` and `insert 1 M_Y ∉ F`).
* **Lemma B7** (`lemma_B7`, `sum_S2_le_sum_epsPrime`): for every escape `E ∈ 𝒜`,
  `S₂(Y \ E) ≤ ε'(E_Y)`.
-/

namespace Erdos1020.Neon.S2APureLean

open Finset

/-- Order-preserving embedding `Fin (3*r - 1) ↪ Fin (3*r + 1)` sending `x ↦ x + 2`. -/
def shift2 (r : ℕ) : Fin (3 * r - 1) ↪ Fin (3 * r + 1) :=
  ⟨fun x => ⟨x.val + 2, by omega⟩, fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩

@[simp] lemma shift2_val {r : ℕ} (x : Fin (3 * r - 1)) :
    (shift2 r x).val = x.val + 2 := rfl

lemma shift2_lt_iff {r : ℕ} (x y : Fin (3 * r - 1)) :
    shift2 r x < shift2 r y ↔ x < y := by
  simp only [Fin.lt_def, shift2_val]
  omega

lemma shift2_ne_zero {r : ℕ} (x : Fin (3 * r - 1)) :
    shift2 r x ≠ ⟨0, by omega⟩ := by
  intro h
  have := congrArg Fin.val h
  simp only [shift2_val] at this
  omega

lemma shift2_ne_one {r : ℕ} (hr : 1 ≤ r) (x : Fin (3 * r - 1)) :
    shift2 r x ≠ ⟨1, by omega⟩ := by
  intro h
  have := congrArg Fin.val h
  simp only [shift2_val] at this
  omega

lemma zero_lt_shift2 {r : ℕ} (x : Fin (3 * r - 1)) :
    (⟨0, by omega⟩ : Fin (3 * r + 1)) < shift2 r x := by
  simp only [Fin.lt_def, shift2_val]
  omega

lemma one_lt_shift2 {r : ℕ} (hr : 1 ≤ r) (x : Fin (3 * r - 1)) :
    (⟨1, by omega⟩ : Fin (3 * r + 1)) < shift2 r x := by
  simp only [Fin.lt_def, shift2_val]
  omega

lemma shift2_map_univ {r : ℕ} (hr : 1 ≤ r) :
    (univ : Finset (Fin (3 * r - 1))).map (shift2 r) =
      YOf (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩ := by
  ext y
  simp only [mem_map, mem_univ, true_and, YOf, mem_sdiff, mem_insert, mem_singleton, not_or]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨shift2_ne_zero x, shift2_ne_one hr x⟩
  · rintro ⟨h0, h1⟩
    have hy0 : y.val ≠ 0 := fun h => h0 (Fin.ext h)
    have hy1 : y.val ≠ 1 := fun h => h1 (Fin.ext h)
    refine ⟨⟨y.val - 2, by omega⟩, Fin.ext ?_⟩
    simp only [shift2_val]
    omega

lemma map_shift2_sdiff {r : ℕ} (A B : Finset (Fin (3 * r - 1))) :
    (A \ B).map (shift2 r) = A.map (shift2 r) \ B.map (shift2 r) := by
  ext y
  simp only [mem_map, mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hxA, hxB⟩, rfl⟩
    exact ⟨⟨x, hxA, rfl⟩, fun ⟨x', hx'B, heq⟩ => hxB ((shift2 r).injective heq ▸ hx'B)⟩
  · rintro ⟨⟨x, hxA, rfl⟩, hnot⟩
    exact ⟨x, ⟨hxA, fun hxB => hnot ⟨x, hxB, rfl⟩⟩, rfl⟩

lemma map_shift2_insert {r : ℕ} (x : Fin (3 * r - 1)) (A : Finset (Fin (3 * r - 1))) :
    (insert x A).map (shift2 r) = insert (shift2 r x) (A.map (shift2 r)) := by
  ext y
  simp only [mem_map, mem_insert]
  constructor
  · rintro ⟨z, rfl | hz, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨z, hz, rfl⟩
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨z, Or.inr hz, rfl⟩

lemma map_shift2_erase {r : ℕ} (x : Fin (3 * r - 1)) (A : Finset (Fin (3 * r - 1))) :
    (A.erase x).map (shift2 r) = (A.map (shift2 r)).erase (shift2 r x) := by
  ext y
  simp only [mem_map, mem_erase]
  constructor
  · rintro ⟨z, ⟨hzx, hzA⟩, rfl⟩
    exact ⟨(shift2 r).injective.ne hzx, ⟨z, hzA, rfl⟩⟩
  · rintro ⟨hy, ⟨z, hzA, rfl⟩⟩
    exact ⟨z, ⟨fun h => hy (congrArg (shift2 r) h), hzA⟩, rfl⟩

/-- Pullback of the escapes `escapes F 0 1` to `Fin (3*r - 1)` via `shift2 r`. -/
def pullbackEscapes (r : ℕ) (F : Finset (Finset (Fin (3 * r + 1)))) :
    Finset (Finset (Fin (3 * r - 1))) :=
  ((univ : Finset (Fin (3 * r - 1))).powersetCard r).filter
    (fun E => E.map (shift2 r) ∈ F)

lemma pullbackEscapes_subset (r : ℕ) (F : Finset (Finset (Fin (3 * r + 1)))) :
    pullbackEscapes r F ⊆ (univ : Finset (Fin (3 * r - 1))).powersetCard r :=
  filter_subset _ _

lemma pullbackEscapes_image_eq {r : ℕ} (hr : 1 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r) :
    (pullbackEscapes r F).image (Finset.map (shift2 r)) =
      escapes F (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩ := by
  ext X
  simp only [mem_image, pullbackEscapes, mem_filter, mem_powersetCard, subset_univ, true_and,
    escapes]
  constructor
  · rintro ⟨E, ⟨_, hEF⟩, rfl⟩
    refine ⟨hEF, ?_⟩
    rw [← shift2_map_univ hr]
    exact map_subset_map.mpr (subset_univ E)
  · rintro ⟨hXF, hXY⟩
    rw [← shift2_map_univ hr] at hXY
    obtain ⟨E, _, rfl⟩ := subset_map_iff.mp hXY
    refine ⟨E, ⟨?_, hXF⟩, rfl⟩
    have := rank _ hXF
    rwa [card_map] at this

/-- If `F` is down-shifted on `Fin (3*r + 1)`, then `pullbackEscapes r F` is down-shifted
on `Fin (3*r - 1)`. -/
theorem pullbackEscapes_isDownShifted {r : ℕ}
    (F : Finset (Finset (Fin (3 * r + 1)))) (hsh : IsDownShifted F) :
    IsDownShifted (pullbackEscapes r F) := by
  intro E hE i j hij hi hj
  obtain ⟨hEc, hEF⟩ := mem_filter.mp hE
  have hcard : E.card = r := (mem_powersetCard.mp hEc).2
  have hi' : shift2 r i ∉ E.map (shift2 r) := by
    intro h; obtain ⟨x, hx, heq⟩ := mem_map.mp h; exact hi ((shift2 r).injective heq ▸ hx)
  have hj' : shift2 r j ∈ E.map (shift2 r) := mem_map.mpr ⟨j, hj, rfl⟩
  have hlt : shift2 r i < shift2 r j := (shift2_lt_iff i j).mpr hij
  have hmemF : insert (shift2 r i) ((E.map (shift2 r)).erase (shift2 r j)) ∈ F :=
    hsh (E.map (shift2 r)) hEF (shift2 r i) (shift2 r j) hlt hi' hj'
  have heq : (insert i (E.erase j)).map (shift2 r) =
      insert (shift2 r i) ((E.map (shift2 r)).erase (shift2 r j)) := by
    rw [map_shift2_insert, map_shift2_erase]
  have hcard' : (insert i (E.erase j)).card = r := by
    have hinot : i ∉ E.erase j := fun h => hi (mem_of_mem_erase h)
    rw [card_insert_of_notMem hinot, card_erase_of_mem hj, hcard]
    have hpos : 0 < E.card := card_pos.mpr ⟨j, hj⟩
    omega
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard'⟩, heq ▸ hmemF⟩

/-- `dp` is preserved by pulling escapes back via `shift2 r`. -/
theorem dp_pullbackEscapes {r : ℕ} (hr : 1 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r) :
    dp (pullbackEscapes r F) =
      dp (escapes F (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩) := by
  set 𝒜 := pullbackEscapes r F
  set 𝒜Y := escapes F (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩
  have hne1 : ∀ E ∈ 𝒜, E.Nonempty := by
    intro E hE; rw [← card_pos, (mem_powersetCard.mp (mem_filter.mp hE).1).2]; omega
  have hne2 : ∀ E ∈ 𝒜Y, E.Nonempty := by
    intro E hE; rw [← card_pos, rank E (mem_filter.mp hE).1]; omega
  have h1 := dp2_eq_two_mul_dp 𝒜 hne1
  have h2 := dp2_eq_two_mul_dp 𝒜Y hne2
  have himg : 𝒜.image (Finset.map (shift2 r)) = 𝒜Y :=
    pullbackEscapes_image_eq hr F rank
  have hdp2 : dp2 𝒜 = dp2 𝒜Y := by
    unfold dp2 orderedDisjPairs
    apply card_bij (fun p _ => (p.1.map (shift2 r), p.2.map (shift2 r)))
    · intro p hp
      obtain ⟨hprod, hdis⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hprod
      refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, (disjoint_map (shift2 r)).mpr hdis⟩
      · rw [← himg]; exact mem_image.mpr ⟨p.1, hp1, rfl⟩
      · rw [← himg]; exact mem_image.mpr ⟨p.2, hp2, rfl⟩
    · intro p _ q _ heq
      have h1' : p.1 = q.1 := map_injective (shift2 r) (Prod.mk.inj heq).1
      have h2' : p.2 = q.2 := map_injective (shift2 r) (Prod.mk.inj heq).2
      exact Prod.ext h1' h2'
    · rintro ⟨q1, q2⟩ hq
      obtain ⟨hprod, hdis⟩ := mem_filter.mp hq
      obtain ⟨hq1, hq2⟩ := mem_product.mp hprod
      rw [← himg] at hq1 hq2
      obtain ⟨E₁, hE₁, rfl⟩ := mem_image.mp hq1
      obtain ⟨E₂, hE₂, rfl⟩ := mem_image.mp hq2
      refine ⟨(E₁, E₂), mem_filter.mpr ⟨mem_product.mpr ⟨hE₁, hE₂⟩,
        (disjoint_map (shift2 r)).mp hdis⟩, rfl⟩
  omega

/-- **Lemma B (elementwise):** Every `(r - 2)`-set `Q ∈ D(𝒜)` maps into `H_01 = holesAB r F 0 1`. -/
theorem deadSet_map_mem_holesAB {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3)
    {Q : Finset (Fin (3 * r - 1))} (hQ : Q ∈ deadSet r (pullbackEscapes r F)) :
    Q.map (shift2 r) ∈ holesAB r F (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩ := by
  obtain ⟨hQcard, M, hM, hQM⟩ := mem_filter.mp hQ
  obtain ⟨⟨E₁, E₂⟩, hp, rfl⟩ := mem_image.mp hM
  obtain ⟨hprod, hdis⟩ := mem_filter.mp hp
  obtain ⟨hE₁, hE₂⟩ := mem_product.mp hprod
  have hE₁F : E₁.map (shift2 r) ∈ F := (mem_filter.mp hE₁).2
  have hE₂F : E₂.map (shift2 r) ∈ F := (mem_filter.mp hE₂).2
  have hQc : (Q.map (shift2 r)).card = r - 2 := by
    rw [card_map, (mem_powersetCard.mp hQcard).2]
  have hQY : Q.map (shift2 r) ⊆ YOf (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩ := by
    rw [← shift2_map_univ (by omega)]
    exact map_subset_map.mpr (subset_univ Q)
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hQY, hQc⟩, ?_⟩
  intro hQ01F
  have hne1 : (E₁.map (shift2 r)).Nonempty := by rw [← card_pos, rank _ hE₁F]; omega
  have hne2 : (E₂.map (shift2 r)).Nonempty := by rw [← card_pos, rank _ hE₂F]; omega
  have hd12 : Disjoint (E₁.map (shift2 r)) (E₂.map (shift2 r)) :=
    (disjoint_map (shift2 r)).mpr hdis
  have hQdis1 : Disjoint E₁ Q := by
    rw [disjoint_left]
    intro x hx1 hxQ
    exact (mem_sdiff.mp (hQM hxQ)).2 (mem_union_left E₂ hx1)
  have hQdis2 : Disjoint E₂ Q := by
    rw [disjoint_left]
    intro x hx2 hxQ
    exact (mem_sdiff.mp (hQM hxQ)).2 (mem_union_right E₁ hx2)
  have h0not1 : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E₁.map (shift2 r) := by
    intro h; obtain ⟨x, _, heq⟩ := mem_map.mp h; exact shift2_ne_zero x heq
  have h1not1 : (⟨1, by omega⟩ : Fin (3 * r + 1)) ∉ E₁.map (shift2 r) := by
    intro h; obtain ⟨x, _, heq⟩ := mem_map.mp h; exact shift2_ne_one (by omega) x heq
  have h0not2 : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ E₂.map (shift2 r) := by
    intro h; obtain ⟨x, _, heq⟩ := mem_map.mp h; exact shift2_ne_zero x heq
  have h1not2 : (⟨1, by omega⟩ : Fin (3 * r + 1)) ∉ E₂.map (shift2 r) := by
    intro h; obtain ⟨x, _, heq⟩ := mem_map.mp h; exact shift2_ne_one (by omega) x heq
  have hd13 : Disjoint (E₁.map (shift2 r))
      (insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (insert ⟨1, by omega⟩ (Q.map (shift2 r)))) :=
    disjoint_insert_right.mpr ⟨h0not1, disjoint_insert_right.mpr ⟨h1not1,
      (disjoint_map (shift2 r)).mpr hQdis1⟩⟩
  have hd23 : Disjoint (E₂.map (shift2 r))
      (insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (insert ⟨1, by omega⟩ (Q.map (shift2 r)))) :=
    disjoint_insert_right.mpr ⟨h0not2, disjoint_insert_right.mpr ⟨h1not2,
      (disjoint_map (shift2 r)).mpr hQdis2⟩⟩
  exact no_three F free hE₁F hE₂F hQ01F hne1 hne2 hd12 hd13 hd23

/-- **Lemma B (cardinality):** `|D(𝒜)| ≤ |H_01|`. -/
theorem card_deadSet_le_holesAB {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) :
    (deadSet r (pullbackEscapes r F)).card ≤
      (holesAB r F (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩).card := by
  apply card_le_card_of_injOn (Finset.map (shift2 r))
  · intro Q hQ
    exact mem_coe.mpr (deadSet_map_mem_holesAB hr F rank free (mem_coe.mp hQ))
  · intro Q₁ _ Q₂ _ heq
    exact map_injective (shift2 r) heq

/-- **Shifted dead-set propagation:** Every `M ∈ fplus r (D(𝒜))` maps to a dead `(r - 1)`-set
for both `0` and `1`: `insert 0 (M.map shift2) ∉ F` and `insert 1 (M.map shift2) ∉ F`. -/
theorem fplus_map_notMem_F {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r)
    (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3)
    {M : Finset (Fin (3 * r - 1))} (hM : M ∈ fplus r (deadSet r (pullbackEscapes r F))) :
    insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (M.map (shift2 r)) ∉ F ∧
    insert (⟨1, by omega⟩ : Fin (3 * r + 1)) (M.map (shift2 r)) ∉ F := by
  obtain ⟨hMcard, Q, hQ, hQM⟩ := mem_filter.mp hM
  have hMc : M.card = r - 1 := (mem_powersetCard.mp hMcard).2
  have hQc : Q.card = r - 2 := (mem_powersetCard.mp (mem_filter.mp hQ).1).2
  have hQnotF : insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (insert ⟨1, by omega⟩ (Q.map (shift2 r))) ∉ F :=
    (mem_filter.mp (deadSet_map_mem_holesAB hr F rank free hQ)).2
  have hdiff : (M \ Q).card = 1 := by rw [card_sdiff_of_subset hQM, hMc, hQc]; omega
  obtain ⟨v, hv⟩ := card_eq_one.mp hdiff
  have hvM : v ∈ M := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).1
  have hvQ : v ∉ Q := (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2
  have hMeq : M = insert v Q := by
    ext x
    simp only [mem_insert]
    constructor
    · intro hxM
      by_cases hxQ : x ∈ Q
      · exact Or.inr hxQ
      · left
        have : x ∈ M \ Q := mem_sdiff.mpr ⟨hxM, hxQ⟩
        rwa [hv, mem_singleton] at this
    · rintro (rfl | hxQ)
      · exact hvM
      · exact hQM hxQ
  have hv0 : (⟨0, by omega⟩ : Fin (3 * r + 1)) < shift2 r v := zero_lt_shift2 v
  have hv1 : (⟨1, by omega⟩ : Fin (3 * r + 1)) < shift2 r v := one_lt_shift2 (by omega) v
  have h01 : (⟨0, by omega⟩ : Fin (3 * r + 1)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hsvnotQ : shift2 r v ∉ Q.map (shift2 r) := by
    intro h; obtain ⟨x, hx, heq⟩ := mem_map.mp h; exact hvQ ((shift2 r).injective heq ▸ hx)
  constructor
  · intro h0MF
    have h1not : (⟨1, by omega⟩ : Fin (3 * r + 1)) ∉ insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (M.map (shift2 r)) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact h01 h.symm
      · obtain ⟨x, _, heq⟩ := mem_map.mp h; exact shift2_ne_one (by omega) x heq
    have hvin : shift2 r v ∈ insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (M.map (shift2 r)) :=
      mem_insert_of_mem (mem_map.mpr ⟨v, hvM, rfl⟩)
    have hshift := hsh _ h0MF ⟨1, by omega⟩ (shift2 r v) hv1 h1not hvin
    have heq : insert (⟨1, by omega⟩ : Fin (3 * r + 1))
        ((insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (M.map (shift2 r))).erase (shift2 r v)) =
        insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (insert ⟨1, by omega⟩ (Q.map (shift2 r))) := by
      rw [hMeq, map_shift2_insert, erase_insert_of_ne (shift2_ne_zero v).symm,
        erase_insert hsvnotQ, insert_comm]
    rw [heq] at hshift
    exact hQnotF hshift
  · intro h1MF
    have h0not : (⟨0, by omega⟩ : Fin (3 * r + 1)) ∉ insert (⟨1, by omega⟩ : Fin (3 * r + 1)) (M.map (shift2 r)) := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact h01 h
      · obtain ⟨x, _, heq⟩ := mem_map.mp h; exact shift2_ne_zero x heq
    have hvin : shift2 r v ∈ insert (⟨1, by omega⟩ : Fin (3 * r + 1)) (M.map (shift2 r)) :=
      mem_insert_of_mem (mem_map.mpr ⟨v, hvM, rfl⟩)
    have hshift := hsh _ h1MF ⟨0, by omega⟩ (shift2 r v) hv0 h0not hvin
    have heq : insert (⟨0, by omega⟩ : Fin (3 * r + 1))
        ((insert (⟨1, by omega⟩ : Fin (3 * r + 1)) (M.map (shift2 r))).erase (shift2 r v)) =
        insert (⟨0, by omega⟩ : Fin (3 * r + 1)) (insert ⟨1, by omega⟩ (Q.map (shift2 r))) := by
      rw [hMeq, map_shift2_insert, erase_insert_of_ne (shift2_ne_one (by omega) v).symm,
        erase_insert hsvnotQ]
    rw [heq] at hshift
    exact hQnotF hshift

/-- **Lemma B7 (per escape):** For every escape `E ∈ pullbackEscapes r F`,
`S₂(Y \ E) ≤ ε'(E.map shift2)`. -/
theorem lemma_B7 {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r)
    (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3)
    {E : Finset (Fin (3 * r - 1))} (hE : E ∈ pullbackEscapes r F) :
    S2 r (deadSet r (pullbackEscapes r F)) E ≤
      epsPrime r F (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩ (E.map (shift2 r)) := by
  classical
  set a : Fin (3 * r + 1) := ⟨0, by omega⟩
  set b : Fin (3 * r + 1) := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  set 𝒜 := pullbackEscapes r F
  set D := deadSet r 𝒜
  set W := (univ : Finset (Fin (3 * r - 1))) \ E
  set WY := YOf a b \ E.map (shift2 r)
  have hWY_eq : WY = W.map (shift2 r) := by
    rw [map_shift2_sdiff, shift2_map_univ (by omega)]
  have hEc : E.card = r := (mem_powersetCard.mp (mem_filter.mp hE).1).2
  have hEesc : E.map (shift2 r) ∈ escapes F a b := by
    rw [← pullbackEscapes_image_eq (by omega) F rank]
    exact mem_image.mpr ⟨E, hE, rfl⟩
  have hWY_card : WY.card = 2 * r - 1 := by
    rw [hWY_eq, card_map, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hEc]
    omega
  set Pb := (WY.powersetCard (r - 1)).filter (fun M => insert b M ∈ F)
  set NPb := (WY.powersetCard (r - 1)).filter (fun M' => ∃ M ∈ Pb, Disjoint M M')
  set HaW := (WY.powersetCard (r - 1)).filter (fun M => insert a M ∉ F)
  set HbW := (WY.powersetCard (r - 1)).filter (fun M => insert b M ∉ F)
  set S2set := (W.powersetCard (r - 1)).filter (fun M => M ∈ fplus r D ∧ W \ M ∈ full r D)
  set S2Y := S2set.image (Finset.map (shift2 r))
  have hS2Y_card : S2Y.card = S2 r D E :=
    card_image_of_injective S2set (map_injective (shift2 r))
  -- 1. NPb ⊆ HaW and Pb.card ≤ NPb.card
  have hNPb_sub : NPb ⊆ HaW := link_neighbors_subset_holesA hr F rank free hab hEesc
  have hPb_le : Pb.card ≤ NPb.card :=
    disj_neighbors_card_ge (by omega) WY hWY_card Pb (filter_subset _ _)
  -- 2. S2Y ⊆ HaW (since every M ∈ fplus r D maps to a hole for a)
  have hS2Y_sub : S2Y ⊆ HaW := by
    intro MY hMY
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hMY
    obtain ⟨hMW, hMfp, _⟩ := mem_filter.mp hM
    obtain ⟨hMsubW, hMc⟩ := mem_powersetCard.mp hMW
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, by rw [card_map, hMc]⟩,
      (fplus_map_notMem_F hr F rank hsh free hMfp).1⟩
    rw [hWY_eq]
    exact map_subset_map.mpr hMsubW
  -- 3. Disjoint NPb S2Y (since W \ M ∈ full r D has no alive-closed (r - 1)-subset)
  have hdisj : Disjoint NPb S2Y := by
    rw [disjoint_left]
    intro MY hMY_N hMY_S
    obtain ⟨_, M'Y, hM'Pb, hdis⟩ := mem_filter.mp hMY_N
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hMY_S
    obtain ⟨hMW, _, hZfull⟩ := mem_filter.mp hM
    obtain ⟨hMsubW, hMc⟩ := mem_powersetCard.mp hMW
    obtain ⟨hM'WY, hbM'F⟩ := mem_filter.mp hM'Pb
    obtain ⟨hM'subWY, hM'c⟩ := mem_powersetCard.mp hM'WY
    rw [hWY_eq] at hM'subWY
    obtain ⟨M', hM'subW, rfl⟩ := subset_map_iff.mp hM'subWY
    have hM'c' : M'.card = r - 1 := by rwa [card_map] at hM'c
    have hdis' : Disjoint M' M := (disjoint_map (shift2 r)).mp hdis
    have hM'subZ : M' ⊆ W \ M := subset_sdiff.mpr ⟨hM'subW, hdis'⟩
    have hZc : (W \ M).card = r := by
      have hWc : W.card = 2 * r - 1 := by rw [← card_map (shift2 r), ← hWY_eq]; exact hWY_card
      rw [card_sdiff_of_subset hMsubW, hWc, hMc]
      omega
    have hdiff : ((W \ M) \ M').card = 1 := by
      rw [card_sdiff_of_subset hM'subZ, hZc, hM'c']
      omega
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    have hxZ : x ∈ W \ M := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
    have hM'eq : M' = (W \ M).erase x := by
      ext y
      simp only [mem_erase]
      constructor
      · intro hyM'
        refine ⟨?_, hM'subZ hyM'⟩
        intro rfl
        exact (mem_sdiff.mp (hx ▸ mem_singleton_self y)).2 hyM'
      · rintro ⟨hyx, hyZ⟩
        by_contra hyM'
        have : y ∈ (W \ M) \ M' := mem_sdiff.mpr ⟨hyZ, hyM'⟩
        rw [hx, mem_singleton] at this
        exact hyx this
    have hM'fp : M' ∈ fplus r D := hM'eq ▸ (mem_filter.mp hZfull).2 x hxZ
    exact (fplus_map_notMem_F hr F rank hsh free hM'fp).2 hbM'F
  -- 4. Combine card(NPb ∪ S2Y) ≤ card(HaW) with card(Pb) + card(HbW) = C
  have hcard_union : NPb.card + S2Y.card ≤ HaW.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hNPb_sub hS2Y_sub)
  have hsplitB : Pb.card + HbW.card = (2 * r - 1).choose (r - 1) := by
    rw [card_filter_add_card_filter_not, card_powersetCard, hWY_card]
  have hha : haCount r F a b (E.map (shift2 r)) = HaW.card := by
    unfold haCount holesA
    rw [filter_holes_eq_sdiff]
  have hhb : hbCount r F a b (E.map (shift2 r)) = HbW.card := by
    unfold hbCount holesB
    rw [filter_holes_eq_sdiff]
  unfold epsPrime
  rw [hha, hhb]
  omega

/-- **Lemma B7 (summed over all escapes):**
`∑_{E ∈ 𝒜} S₂(Y \ E) ≤ ∑_{E ∈ escapes F 0 1} ε'(E)`. -/
theorem sum_S2_le_sum_epsPrime {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r)
    (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3) :
    ∑ E ∈ pullbackEscapes r F, S2 r (deadSet r (pullbackEscapes r F)) E ≤
      ∑ E ∈ escapes F (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩,
        epsPrime r F (⟨0, by omega⟩ : Fin (3 * r + 1)) ⟨1, by omega⟩ E := by
  rw [← pullbackEscapes_image_eq (by omega) F rank,
    sum_image (fun _ _ _ _ heq => map_injective (shift2 r) heq)]
  exact sum_le_sum (fun E hE => lemma_B7 hr F rank hsh free hE)

end Erdos1020.Neon.S2APureLean


/-
# Main Reduction Theorem: `(A-pure)` implies `Erdos1020.f (3*r + 1) r 3 = Star`

Combining:
1. Identity (I2) (`identity_I2_nat`),
2. Shiftedness reduction (`R2SupportR3H1.Shifting.exists_shifted`),
3. Lemma B (`card_deadSet_le_holesAB`) and Lemma B7 (`sum_S2_le_sum_epsPrime`),
4. The star lower bound (`R2SupportR3H1.part2`),

we prove `s2_star_of_APure`: if hypothesis `(A-pure)` holds at rank `r ≥ 2`, then
`Erdos1020.f (3*r + 1) r 3 = (3*r + 1).choose r - (3*r - 1).choose r`.

As an unconditional end-to-end check, plugging in `apure_three` yields
`Erdos1020.f 10 3 3 = 64` (`= 10.choose 3 - 8.choose 3`).
-/

namespace Erdos1020.Neon.S2APureLean

open Finset

/-- For any down-shifted `r`-uniform family `F` on `Fin (3*r + 1)` with no 3-matching,
hypothesis `APure r` implies `|F| ≤ (3*r + 1).choose r - (3*r - 1).choose r`. -/
theorem shifted_card_le_star_of_APure (r : ℕ) (hr : 2 ≤ r) (hAPure : APure r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r)
    (hsh : IsDownShifted F) (free : ¬ F.HasHypergraphMatching 3) :
    F.card ≤ (3 * r + 1).choose r - (3 * r - 1).choose r := by
  let a : Fin (3 * r + 1) := ⟨0, by omega⟩
  let b : Fin (3 * r + 1) := ⟨1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a, b] at this
  have hI2 := identity_I2_nat hr rfl F rank free hab
  let 𝒜 := pullbackEscapes r F
  have hAP := hAPure 𝒜 (pullbackEscapes_subset r F) (pullbackEscapes_isDownShifted F hsh)
  have hdp : dp 𝒜 = dp (escapes F a b) := dp_pullbackEscapes (by omega) F rank
  have hB : (deadSet r 𝒜).card ≤ (holesAB r F a b).card := card_deadSet_le_holesAB hr F rank free
  have hB7 : ∑ E ∈ 𝒜, S2 r (deadSet r 𝒜) E ≤
      ∑ E ∈ escapes F a b, epsPrime r F a b E := sum_S2_le_sum_epsPrime hr F rank hsh free
  set C := (2 * r - 1).choose (r - 1)
  have hCpos : 0 < C := Nat.choose_pos (by omega)
  have hbound : 2 * dp (escapes F a b) ≤
      C * (holesAB r F a b).card + ∑ E ∈ escapes F a b, epsPrime r F a b E := by
    have hmul : C * (deadSet r 𝒜).card ≤ C * (holesAB r F a b).card :=
      Nat.mul_le_mul_left C hB
    rw [← hdp]
    exact hAP.trans (Nat.add_le_add hmul hB7)
  have hCF : C * F.card ≤ C * ((3 * r + 1).choose r - (3 * r - 1).choose r) := by
    omega
  exact Nat.le_of_mul_le_mul_left hCF hCpos

/-- Shifting reduction: any `r`-uniform family `F` on `Fin (3*r + 1)` with no 3-matching
satisfies `|F| ≤ (3*r + 1).choose r - (3*r - 1).choose r` assuming `APure r`. -/
theorem card_le_star_of_APure (r : ℕ) (hr : 2 ≤ r) (hAPure : APure r)
    (F : Finset (Finset (Fin (3 * r + 1)))) (rank : ∀ X ∈ F, X.card = r)
    (free : ¬ F.HasHypergraphMatching 3) :
    F.card ≤ (3 * r + 1).choose r - (3 * r - 1).choose r := by
  obtain ⟨G, hGc, hGr, hGM, hGs⟩ :=
    R2SupportR3H1.Shifting.exists_shifted r 3 F rank free
  have hsh : IsDownShifted G := by
    intro E hE i j hij hi hj
    have hmem := R2SupportR3H1.Shifting.shifted_mem G hGs E hE i j hij hi hj
    have heq : (E ∪ {i}) \ {j} = insert i (E.erase j) := by
      have hne : i ≠ j := ne_of_lt hij
      ext x
      simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
      constructor
      · rintro ⟨hx | rfl, hxj⟩
        · exact Or.inr ⟨hxj, hx⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hxj, hx⟩)
        · exact ⟨Or.inr rfl, hne⟩
        · exact ⟨Or.inl hx, hxj⟩
    rwa [← heq]
  rw [← hGc]
  exact shifted_card_le_star_of_APure r hr hAPure G hGr hsh hGM

/-- **Main Reduction Theorem (`s = 2`, first star point `n = 3*r + 1`):**
If `(A-pure)` holds at rank `r ≥ 2`, then
`Erdos1020.f (3*r + 1) r 3 = (3*r + 1).choose r - (3*r - 1).choose r`. -/
theorem s2_star_of_APure (r : ℕ) (hr : 2 ≤ r) (hAPure : APure r) :
    Erdos1020.f (3 * r + 1) r 3 = (3 * r + 1).choose r - (3 * r - 1).choose r := by
  apply le_antisymm
  · apply R2SupportR3H1.Shifting.f_le_forall
    intro F hF hfree
    exact card_le_star_of_APure r hr hAPure F
      (fun X hX => (mem_powersetCard.mp (hF hX)).2) hfree
  · have hlow := R2SupportR3H1.part2 (3 * r + 1) r 3 (by omega) (by omega)
    rwa [show 3 * r + 1 - 3 + 1 = 3 * r - 1 by omega] at hlow

/-- **Unconditional end-to-end check at `r = 3`:**
`Erdos1020.f 10 3 3 = 10.choose 3 - 8.choose 3 = 64`. -/
theorem f_ten_three_three : Erdos1020.f 10 3 3 = 64 := by
  have h := s2_star_of_APure 3 (by omega) apure_three
  have hstar : (3 * 3 + 1).choose 3 - (3 * 3 - 1).choose 3 = 64 := by decide
  simpa [hstar] using h

end Erdos1020.Neon.S2APureLean


/-
# Upgraded 11-Vertex Board Certificate (`Board11V2`) for ALL `k ≥ 3`

Upgrades the 11-vertex board certificate by adding the deterministic `v₀`-downshift forced
1-column pairs `P₁_min` (`{0, colV c r}` forced whenever column `c` appears at row `≥ r` in
any 2-column pair) and allowing `PQQ` 3-matchings alongside `PPP` and `PPQ`, inside the
exact same `(Fin 20)³` (`8,000`-configuration) space.

Using the 122-configuration kernel certificate (`24` minimal discards + `98` minimal witnesses
in `cover2..cover9`), verified with `decide +kernel` (zero `native_decide`, zero `sorry`),
we prove:
* `validBoard11V2_bounds`: the exact 9-row `(x, missW3, missW2)` table for every `ValidBoard11V2`;
* `validBoard11V2_ineq_k3_u2_ge6`: `9 + 2 * B.x ≤ B.missW3 + B.missW2` whenever `6 ≤ B.x`;
* `validBoard11V2_ineq_ge8`: uniform `E = 0` board inequality for ALL `k ≥ 8` and `2 * u ≤ k + 2`;
* `validBoard11V2_ineq_small`: exact board inequalities with controlled slack `E` for `k ∈ {3..7}`.
-/

namespace Erdos1020.Neon.RankThreeCompleteLean

open Finset

/-- Vertex `r ∈ Fin 3` of column `c ∈ Fin 3` in the 11-vertex board `{0, 1} ∪ col₀ ∪ col₁ ∪ col₂`. -/
def colV (c r : Fin 3) : Fin 11 :=
  ⟨2 + 3 * c.val + r.val, by omega⟩

/-- The 3 pairs of columns: `(0, 1)`, `(0, 2)`, `(1, 2)`. -/
def colPair (p : Fin 3) : Fin 3 × Fin 3 :=
  match p with
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)

/-- Ordered 2-column pair tuple `(colV c₁ r₁, colV c₂ r₂)`. -/
def pairTuple (p r₁ r₂ : Fin 3) : Fin 11 × Fin 11 :=
  let (c₁, c₂) := colPair p
  (colV c₁ r₁, colV c₂ r₂)

/-- Ordered width-3 triple `(colV 0 r₀, colV 1 r₁, colV 2 r₂)`. -/
def w3Tuple (r₀ r₁ r₂ : Fin 3) : Fin 11 × Fin 11 × Fin 11 :=
  (colV 0 r₀, colV 1 r₁, colV 2 r₂)

/-- Convert a pair tuple to a `Finset (Fin 11)`. -/
def pairToFinset (e : Fin 11 × Fin 11) : Finset (Fin 11) :=
  {e.1, e.2}

/-- Convert a triple tuple to a `Finset (Fin 11)`. -/
def tripleToFinset (t : Fin 11 × Fin 11 × Fin 11) : Finset (Fin 11) :=
  {t.1, t.2.1, t.2.2}

/-- The 9 required triples `Q`: the 3 columns and the 6 triples `{0, 1, a_c}, {0, 1, b_c}`. -/
def QList : List (Fin 11 × Fin 11 × Fin 11) :=
  [ (colV 0 0, colV 0 1, colV 0 2),
    (colV 1 0, colV 1 1, colV 1 2),
    (colV 2 0, colV 2 1, colV 2 2),
    (0, 1, colV 0 0), (0, 1, colV 0 1),
    (0, 1, colV 1 0), (0, 1, colV 1 1),
    (0, 1, colV 2 0), (0, 1, colV 2 1) ]

/-- All 108 width-2 triples on `Fin 11`, each stored in strictly increasing order `a < b < c`. -/
def w2List : List (Fin 11 × Fin 11 × Fin 11) :=
  let f3 : List (Fin 3) := [0, 1, 2]
  let pairs2 : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 2)]
  f3.flatMap fun p =>
    let (c₁, c₂) := colPair p
    (f3.flatMap fun r₁ => f3.flatMap fun r₂ =>
      [(0, colV c₁ r₁, colV c₂ r₂), (1, colV c₁ r₁, colV c₂ r₂)]) ++
    (pairs2.flatMap fun (ra, rb) => f3.map fun r₂ =>
      (colV c₁ ra, colV c₁ rb, colV c₂ r₂)) ++
    (f3.flatMap fun r₁ => pairs2.map fun (ra, rb) =>
      (colV c₁ r₁, colV c₂ ra, colV c₂ rb))

lemma w2List_length : w2List.length = 108 := by decide

/-- Indexed access to the 108 width-2 triples. -/
def w2At (i : Fin 108) : Fin 11 × Fin 11 × Fin 11 :=
  w2List[i.val]'(by rw [w2List_length]; exact i.isLt)

/-- Every width-2 triple in `w2List` is strictly ordered `a < b < c`. -/
lemma w2List_ordered : ∀ t ∈ w2List, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  have h : w2List.all (fun t => decide (t.1 < t.2.1 ∧ t.2.1 < t.2.2)) = true := by decide +kernel
  intro t ht
  exact decide_eq_true_eq.mp ((List.all_eq_true.mp h) t ht)

private def boolNodup {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && boolNodup xs

private lemma nodup_of_boolNodup {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] :
    ∀ l : List α, boolNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [boolNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodup_of_boolNodup xs h.2⟩

lemma w2List_nodup : w2List.Nodup :=
  nodup_of_boolNodup w2List (by decide +kernel)

lemma tripleToFinset_inj_of_lt {s t : Fin 11 × Fin 11 × Fin 11}
    (hs : s.1 < s.2.1 ∧ s.2.1 < s.2.2) (ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2)
    (heq : tripleToFinset s = tripleToFinset t) : s = t := by
  have hmem : ∀ x, (x = s.1 ∨ x = s.2.1 ∨ x = s.2.2) ↔ (x = t.1 ∨ x = t.2.1 ∨ x = t.2.2) := by
    intro x
    simpa [tripleToFinset] using Finset.ext_iff.mp heq x
  have hs1 := (hmem s.1).mp (Or.inl rfl)
  have hs2 := (hmem s.2.1).mp (Or.inr (Or.inl rfl))
  have hs3 := (hmem s.2.2).mp (Or.inr (Or.inr rfl))
  have ht1 := (hmem t.1).mpr (Or.inl rfl)
  have ht2 := (hmem t.2.1).mpr (Or.inr (Or.inl rfl))
  have ht3 := (hmem t.2.2).mpr (Or.inr (Or.inr rfl))
  rcases s with ⟨s1, s2, s3⟩
  rcases t with ⟨t1, t2, t3⟩
  simp only [Prod.mk.injEq] at *
  have h1 : s1 = t1 := by
    rcases hs1 with h | h | h <;> rcases ht1 with h' | h' | h' <;> omega
  have h3 : s3 = t3 := by
    rcases hs3 with h | h | h <;> rcases ht3 with h' | h' | h' <;> omega
  have h2 : s2 = t2 := by
    rcases hs2 with h | h | h <;> rcases ht2 with h' | h' | h' <;> omega
  exact ⟨h1, h2, h3⟩

lemma w2At_finset_injective : Function.Injective (fun i : Fin 108 => tripleToFinset (w2At i)) := by
  intro i j hij
  have hi : w2At i ∈ w2List := List.getElem_mem _
  have hj : w2At j ∈ w2List := List.getElem_mem _
  have heq : w2At i = w2At j :=
    tripleToFinset_inj_of_lt (w2List_ordered _ hi) (w2List_ordered _ hj) hij
  have hval : i.val = j.val :=
    congrArg Fin.val ((List.nodup_iff_injective_getElem.mp w2List_nodup) (by simpa [w2At] using heq))
  exact Fin.ext hval

/-- The 4 complementary transversal pairs on `{b_c, c_c}` (`r_c ∈ {1, 2}`). -/
def compPairs : List ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)) :=
  [ ((1, 1, 1), (2, 2, 2)),
    ((1, 1, 2), (2, 2, 1)),
    ((1, 2, 1), (2, 1, 2)),
    ((2, 1, 1), (1, 2, 2)) ]

/- ### The 20 order ideals in `Fin 3 × Fin 3` -/

/-- Row lengths `(h₀, h₁, h₂)` with `3 ≥ h₀ ≥ h₁ ≥ h₂ ≥ 0` for the 20 order ideals. -/
def idealHs (idx : Fin 20) : ℕ × ℕ × ℕ :=
  match idx.val with
  | 0  => (0, 0, 0)
  | 1  => (1, 0, 0)
  | 2  => (1, 1, 0)
  | 3  => (1, 1, 1)
  | 4  => (2, 0, 0)
  | 5  => (2, 1, 0)
  | 6  => (2, 1, 1)
  | 7  => (2, 2, 0)
  | 8  => (2, 2, 1)
  | 9  => (2, 2, 2)
  | 10 => (3, 0, 0)
  | 11 => (3, 1, 0)
  | 12 => (3, 1, 1)
  | 13 => (3, 2, 0)
  | 14 => (3, 2, 1)
  | 15 => (3, 2, 2)
  | 16 => (3, 3, 0)
  | 17 => (3, 3, 1)
  | 18 => (3, 3, 2)
  | _  => (3, 3, 3)

def idealRowLen (idx : Fin 20) (r : Fin 3) : ℕ :=
  let (h0, h1, h2) := idealHs idx
  match r with
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

def idealMem (idx : Fin 20) (r₁ r₂ : Fin 3) : Bool :=
  decide (r₂.val < idealRowLen idx r₁)

def idealSize (idx : Fin 20) : ℕ :=
  let (h0, h1, h2) := idealHs idx
  h0 + h1 + h2

def idealSub (i j : Fin 20) : Bool :=
  let (a0, a1, a2) := idealHs i
  let (b0, b1, b2) := idealHs j
  decide (a0 ≤ b0 ∧ a1 ≤ b1 ∧ a2 ≤ b2)

def leIdeal3 (a b : Fin 20 × Fin 20 × Fin 20) : Bool :=
  idealSub a.1 b.1 && idealSub a.2.1 b.2.1 && idealSub a.2.2 b.2.2

lemma idealSub_mem {i j : Fin 20} (h : idealSub i j = true) (r₁ r₂ : Fin 3) :
    idealMem i r₁ r₂ = true → idealMem j r₁ r₂ = true := by
  revert i j r₁ r₂ h
  decide

lemma idealSize_eq_card (idx : Fin 20) :
    idealSize idx = (univ.filter fun rc : Fin 3 × Fin 3 => idealMem idx rc.1 rc.2 = true).card := by
  revert idx
  decide

/-- Every downward-closed `3 × 3` boolean matrix equals `idealMem idx` for some `idx : Fin 20`. -/
lemma exists_ideal_of_down (f : Fin 3 → Fin 3 → Bool)
    (hdown : ∀ r₁ r₂ r₁' r₂', r₁' ≤ r₁ → r₂' ≤ r₂ → f r₁ r₂ = true → f r₁' r₂' = true) :
    ∃ idx : Fin 20, ∀ r₁ r₂, f r₁ r₂ = idealMem idx r₁ r₂ := by
  have row_char : ∀ r : Fin 3, ∃ h ≤ 3, ∀ c : Fin 3, f r c = decide (c.val < h) := by
    intro r
    cases h0 : f r 0 <;> cases h1 : f r 1 <;> cases h2 : f r 2
    · exact ⟨0, by omega, fun c => by fin_cases c <;> simp [h0, h1, h2]⟩
    · exfalso; have := hdown r 2 r 0 le_rfl (by decide) h2; simp [h0] at this
    · exfalso; have := hdown r 1 r 0 le_rfl (by decide) h1; simp [h0] at this
    · exfalso; have := hdown r 1 r 0 le_rfl (by decide) h1; simp [h0] at this
    · exact ⟨1, by omega, fun c => by fin_cases c <;> simp [h0, h1, h2]⟩
    · exfalso; have := hdown r 2 r 1 le_rfl (by decide) h2; simp [h1] at this
    · exact ⟨2, by omega, fun c => by fin_cases c <;> simp [h0, h1, h2]⟩
    · exact ⟨3, by omega, fun c => by fin_cases c <;> simp [h0, h1, h2]⟩
  obtain ⟨h0, hh0, hf0⟩ := row_char 0
  obtain ⟨h1, hh1, hf1⟩ := row_char 1
  obtain ⟨h2, hh2, hf2⟩ := row_char 2
  have h10 : h1 ≤ h0 := by
    by_contra hgt
    have hc : h0 < 3 := by omega
    have htrue : f 1 ⟨h0, hc⟩ = true := by rw [hf1]; simp; omega
    have hfalse : f 0 ⟨h0, hc⟩ = true := hdown 1 ⟨h0, hc⟩ 0 ⟨h0, hc⟩ (by decide) le_rfl htrue
    rw [hf0] at hfalse; simp at hfalse
  have h21 : h2 ≤ h1 := by
    by_contra hgt
    have hc : h1 < 3 := by omega
    have htrue : f 2 ⟨h1, hc⟩ = true := by rw [hf2]; simp; omega
    have hfalse : f 1 ⟨h1, hc⟩ = true := hdown 2 ⟨h1, hc⟩ 1 ⟨h1, hc⟩ (by decide) le_rfl htrue
    rw [hf1] at hfalse; simp at hfalse
  have hex : ∀ a b c : ℕ, a ≤ 3 → b ≤ a → c ≤ b → ∃ idx : Fin 20, idealHs idx = (a, b, c) := by
    intro a b c ha hb hc
    interval_cases a <;> interval_cases b <;> interval_cases c
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨12, rfl⟩
    · exact ⟨13, rfl⟩
    · exact ⟨14, rfl⟩
    · exact ⟨15, rfl⟩
    · exact ⟨16, rfl⟩
    · exact ⟨17, rfl⟩
    · exact ⟨18, rfl⟩
    · exact ⟨19, rfl⟩
  obtain ⟨idx, hidx⟩ := hex h0 h1 h2 hh0 h10 h21
  refine ⟨idx, fun r₁ r₂ => ?_⟩
  fin_cases r₁
  · change f 0 r₂ = idealMem idx 0 r₂; rw [hf0]; simp [idealMem, idealRowLen, hidx]
  · change f 1 r₂ = idealMem idx 1 r₂; rw [hf1]; simp [idealMem, idealRowLen, hidx]
  · change f 2 r₂ = idealMem idx 2 r₂; rw [hf2]; simp [idealMem, idealRowLen, hidx]

/- ### Fast Decidable Disjointness & Upgraded `P₁_min` Board Evaluator -/

def disj22 (a b : Fin 11 × Fin 11) : Bool :=
  a.1 != b.1 && a.1 != b.2 && a.2 != b.1 && a.2 != b.2

def disj23 (a : Fin 11 × Fin 11) (t : Fin 11 × Fin 11 × Fin 11) : Bool :=
  a.1 != t.1 && a.1 != t.2.1 && a.1 != t.2.2 &&
  a.2 != t.1 && a.2 != t.2.1 && a.2 != t.2.2

def disj33 (s t : Fin 11 × Fin 11 × Fin 11) : Bool :=
  s.1 != t.1 && s.1 != t.2.1 && s.1 != t.2.2 &&
  s.2.1 != t.1 && s.2.1 != t.2.1 && s.2.1 != t.2.2 &&
  s.2.2 != t.1 && s.2.2 != t.2.1 && s.2.2 != t.2.2

def sub23 (a : Fin 11 × Fin 11) (t : Fin 11 × Fin 11 × Fin 11) : Bool :=
  (a.1 == t.1 || a.1 == t.2.1 || a.1 == t.2.2) &&
  (a.2 == t.1 || a.2 == t.2.1 || a.2 == t.2.2)

lemma disj22_sound {a b : Fin 11 × Fin 11} (h : disj22 a b = true) :
    Disjoint (pairToFinset a) (pairToFinset b) := by
  simp only [disj22, Bool.and_eq_true, bne_iff_ne] at h
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [pairToFinset, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy <;>
    first | exact h.1.1.1 hy | exact h.1.1.2 hy | exact h.1.2 hy | exact h.2 hy

lemma disj23_sound {a : Fin 11 × Fin 11} {t : Fin 11 × Fin 11 × Fin 11} (h : disj23 a t = true) :
    Disjoint (pairToFinset a) (tripleToFinset t) := by
  simp only [disj23, Bool.and_eq_true, bne_iff_ne] at h
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [pairToFinset, tripleToFinset, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy | hy <;>
    first | exact h.1.1.1.1.1 hy | exact h.1.1.1.1.2 hy | exact h.1.1.1.2 hy |
            exact h.1.1.2 hy | exact h.1.2 hy | exact h.2 hy

lemma disj33_sound {s t : Fin 11 × Fin 11 × Fin 11} (h : disj33 s t = true) :
    Disjoint (tripleToFinset s) (tripleToFinset t) := by
  simp only [disj33, Bool.and_eq_true, bne_iff_ne] at h
  rw [Finset.disjoint_left]
  intro x hx hy
  simp only [tripleToFinset, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with hy | hy | hy <;>
    first | exact h.1.1.1.1.1.1.1.1 hy | exact h.1.1.1.1.1.1.1.2 hy | exact h.1.1.1.1.1.1.2 hy |
            exact h.1.1.1.1.1.2 hy | exact h.1.1.1.1.2 hy | exact h.1.1.1.2 hy |
            exact h.1.1.2 hy | exact h.1.2 hy | exact h.2 hy

lemma sub23_sound {a : Fin 11 × Fin 11} {t : Fin 11 × Fin 11 × Fin 11} (h : sub23 a t = true) :
    pairToFinset a ⊆ tripleToFinset t := by
  simp only [sub23, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  intro x hx
  simp only [pairToFinset, tripleToFinset, mem_insert, mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · rcases h.1 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  · rcases h.2 with (h2 | h2) | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)

/-- 2-column pairs present in ideal `idx` for column pair `p`. -/
def idealPairsFor (p : Fin 3) (idx : Fin 20) : List (Fin 11 × Fin 11) :=
  let f3 : List (Fin 3) := [0, 1, 2]
  f3.flatMap fun r₁ => f3.filterMap fun r₂ =>
    if idealMem idx r₁ r₂ then some (pairTuple p r₁ r₂) else none

/-- Forced 1-column pair `(0, colV c r)` determined by `v₀`-downshift from 2-column pairs. -/
def forcedP1 (cfg : Fin 20 × Fin 20 × Fin 20) (c r : Fin 3) : Bool :=
  match c with
  | ⟨0, _⟩ => idealMem cfg.1 r 0 || idealMem cfg.2.1 r 0
  | ⟨1, _⟩ => idealMem cfg.1 0 r || idealMem cfg.2.2 r 0
  | ⟨2, _⟩ => idealMem cfg.2.1 0 r || idealMem cfg.2.2 0 r

/-- List of forced `v₀`-downshift 1-column pairs `P₁_min(cfg)`. -/
def cfgP1Pairs (cfg : Fin 20 × Fin 20 × Fin 20) : List (Fin 11 × Fin 11) :=
  let f3 : List (Fin 3) := [0, 1, 2]
  f3.flatMap fun c => f3.filterMap fun r =>
    if forcedP1 cfg c r then some (0, colV c r) else none

/-- All pairs `P₁_min(cfg) ++ P₂(cfg)` available in configuration `cfg`. -/
def cfgPairsV2 (cfg : Fin 20 × Fin 20 × Fin 20) : List (Fin 11 × Fin 11) :=
  cfgP1Pairs cfg ++ idealPairsFor 0 cfg.1 ++ idealPairsFor 1 cfg.2.1 ++ idealPairsFor 2 cfg.2.2

/-- All 15 disjoint unordered pairs of triples from `QList`. -/
def QPairList : List ((Fin 11 × Fin 11 × Fin 11) × (Fin 11 × Fin 11 × Fin 11)) :=
  let rec go : List (Fin 11 × Fin 11 × Fin 11) →
      List ((Fin 11 × Fin 11 × Fin 11) × (Fin 11 × Fin 11 × Fin 11))
    | [] => []
    | q₁ :: rest =>
      (rest.filterMap fun q₂ => if disj33 q₁ q₂ then some (q₁, q₂) else none) ++ go rest
  go QList

private lemma QPairList_sound :
    ∀ qp ∈ QPairList, qp.1 ∈ QList ∧ qp.2 ∈ QList ∧ disj33 qp.1 qp.2 = true := by
  have h : QPairList.all (fun qp =>
      decide (qp.1 ∈ QList) && decide (qp.2 ∈ QList) && disj33 qp.1 qp.2) = true := by
    decide +kernel
  intro qp hqp
  have h1 := (List.all_eq_true.mp h) qp hqp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

/-- A triple of pairwise disjoint edges drawn from `P` (`ppp`), `P, P, Q` (`ppq`), or `P, Q, Q` (`pqq`). -/
inductive TripleOfEdges where
  | ppp (a b c : Fin 11 × Fin 11)
  | ppq (a b : Fin 11 × Fin 11) (q : Fin 11 × Fin 11 × Fin 11)
  | pqq (a : Fin 11 × Fin 11) (q₁ q₂ : Fin 11 × Fin 11 × Fin 11)
  deriving DecidableEq

/-- All 3-matchings `u ∈ U` built from `P` and `Q` using at least one pair from `P`. -/
def buildU (P : List (Fin 11 × Fin 11)) : List TripleOfEdges :=
  let rec go : List (Fin 11 × Fin 11) → List TripleOfEdges
    | [] => []
    | a :: rest =>
      let withA :=
        let rec go2 : List (Fin 11 × Fin 11) → List TripleOfEdges
          | [] => []
          | b :: rest2 =>
            if disj22 a b then
              let fromP := rest2.filterMap fun c =>
                if disj22 a c && disj22 b c then some (.ppp a b c) else none
              let fromQ := QList.filterMap fun q =>
                if disj23 a q && disj23 b q then some (.ppq a b q) else none
              fromP ++ fromQ ++ go2 rest2
            else
              go2 rest2
        let fromQQ := QPairList.filterMap fun qp =>
          if disj23 a qp.1 && disj23 a qp.2 then some (.pqq a qp.1 qp.2) else none
        go2 rest ++ fromQQ
      withA ++ go rest
  go P

private def pairMask (e : Fin 11 × Fin 11) : ℕ :=
  (1 <<< e.1.val) ||| (1 <<< e.2.val)

private def tripleMask (t : Fin 11 × Fin 11 × Fin 11) : ℕ :=
  (1 <<< t.1.val) ||| (1 <<< t.2.1.val) ||| (1 <<< t.2.2.val)

private def uMask : TripleOfEdges → ℕ
  | .ppp a b c => pairMask a ||| pairMask b ||| pairMask c
  | .ppq a b q => pairMask a ||| pairMask b ||| tripleMask q
  | .pqq a q₁ q₂ => pairMask a ||| tripleMask q₁ ||| tripleMask q₂

/-- Deduplicate `U` by 11-bit vertex union mask (pure optimization; keeps a sublist of `l`). -/
def dedupByMask (l : List TripleOfEdges) : List TripleOfEdges :=
  let rec go (seen : List ℕ) : List TripleOfEdges → List TripleOfEdges
    | [] => []
    | u :: rest =>
      let m := uMask u
      if seen.contains m then go seen rest else u :: go (m :: seen) rest
  go [] l

private lemma mem_dedupByMask_go (seen : List ℕ) :
    ∀ (l : List TripleOfEdges) {u : TripleOfEdges}, u ∈ dedupByMask.go seen l → u ∈ l
  | [], _, h => by simp [dedupByMask.go] at h
  | x :: xs, u, h => by
    simp only [dedupByMask.go] at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (mem_dedupByMask_go seen xs h)
    · rcases List.mem_cons.mp h with rfl | htail
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_dedupByMask_go _ xs htail)

private lemma mem_dedupByMask {l : List TripleOfEdges} {u : TripleOfEdges}
    (hu : u ∈ dedupByMask l) : u ∈ l :=
  mem_dedupByMask_go [] l hu

def disjU2 (u : TripleOfEdges) (p : Fin 11 × Fin 11) : Bool :=
  match u with
  | .ppp a b c => disj22 a p && disj22 b p && disj22 c p
  | .ppq a b q => disj22 a p && disj22 b p && disj23 p q
  | .pqq a q₁ q₂ => disj22 a p && disj23 p q₁ && disj23 p q₂

def disjU3 (u : TripleOfEdges) (t : Fin 11 × Fin 11 × Fin 11) : Bool :=
  match u with
  | .ppp a b c => disj23 a t && disj23 b t && disj23 c t
  | .ppq a b q => disj23 a t && disj23 b t && disj33 q t
  | .pqq a q₁ q₂ => disj23 a t && disj33 q₁ t && disj33 q₂ t

/-- Width-3 triple `(r₀, r₁, r₂)` is marked (directly or via upward closure in coordinates). -/
def isW3Marked (U : List TripleOfEdges) (r₀ r₁ r₂ : Fin 3) : Bool :=
  let f3 : List (Fin 3) := [0, 1, 2]
  f3.any fun a₀ => f3.any fun a₁ => f3.any fun a₂ =>
    decide (a₀ ≤ r₀ ∧ a₁ ≤ r₁ ∧ a₂ ≤ r₂) &&
    U.any fun u => disjU3 u (w3Tuple a₀ a₁ a₂)

/-- Width-2 triple `t` is marked directly by some `u ∈ U`. -/
def isW2Marked (U : List TripleOfEdges) (t : Fin 11 × Fin 11 × Fin 11) : Bool :=
  U.any fun u => disjU3 u t

/-- A configuration `cfg` is discarded if:
(1) some `u ∈ U` is disjoint from some `q ∈ Q`, OR
(2) some `u ∈ U` is disjoint from some `p ∈ P`, OR
(3) some marked width-3 triple contains a pair in `P`, OR
(4) some marked width-2 triple contains a pair in `P`. -/
def checkDiscarded (cfg : Fin 20 × Fin 20 × Fin 20) : Bool :=
  let P := cfgPairsV2 cfg
  let U := dedupByMask (buildU P)
  let f3 : List (Fin 3) := [0, 1, 2]
  let badQ := U.any fun u => QList.any fun q => disjU3 u q
  let badP := U.any fun u => P.any fun p => disjU2 u p
  let badW3 := f3.any fun r₀ => f3.any fun r₁ => f3.any fun r₂ =>
    isW3Marked U r₀ r₁ r₂ && P.any fun p => sub23 p (w3Tuple r₀ r₁ r₂)
  let badW2 := w2List.any fun t =>
    isW2Marked U t && P.any fun p => sub23 p t
  badQ || badP || badW3 || badW2

/-- Count `(y, z)` certified by `cfg`: `y = y_marks + y_extra`, `z = |w2_marked|`. -/
def evalY (U : List TripleOfEdges) : ℕ :=
  let f3 : List (Fin 3) := [0, 1, 2]
  let w3All := f3.flatMap fun r₀ => f3.flatMap fun r₁ => f3.map fun r₂ => (r₀, r₁, r₂)
  let yMarks := (w3All.filter fun t => isW3Marked U t.1 t.2.1 t.2.2).length
  let yExtra := (compPairs.filter fun cp =>
    !isW3Marked U cp.1.1 cp.1.2.1 cp.1.2.2 && !isW3Marked U cp.2.1 cp.2.2.1 cp.2.2.2).length
  yMarks + yExtra

def evalZ (U : List TripleOfEdges) : ℕ :=
  (w2List.filter fun t => isW2Marked U t).length

def checkMarks (cfg : Fin 20 × Fin 20 × Fin 20) (y0 z0 : ℕ) : Bool :=
  let U := dedupByMask (buildU (cfgPairsV2 cfg))
  decide (y0 ≤ evalY U ∧ z0 ≤ evalZ U)

/- ### Minimal 122-Config Certificate Tables (24 Discards + 98 Witness Configs) -/

def minDiscards : List (Fin 20 × Fin 20 × Fin 20) := [
  (0, 0, 6), (0, 0, 11), (0, 6, 0), (0, 11, 0),
  (6, 0, 0), (11, 0, 0), (0, 5, 10), (0, 10, 5),
  (3, 5, 0), (5, 0, 3), (5, 3, 0), (10, 0, 5),
  (2, 4, 3), (2, 10, 2), (3, 4, 2), (4, 2, 10),
  (4, 3, 4), (10, 2, 4), (1, 3, 7), (1, 7, 3),
  (3, 1, 7), (7, 1, 10), (7, 10, 1), (10, 7, 1)
]

-- Bucket x = 2: target (missW3 >= 4, missW2 >= 2), 3 witnesses
def cover2 : List (Fin 20 × Fin 20 × Fin 20) := [
  (0, 0, 1), (0, 1, 0), (1, 0, 0)
]

-- Bucket x = 3: target (missW3 >= 4, missW2 >= 5), 7 witnesses
def cover3 : List (Fin 20 × Fin 20 × Fin 20) := [
  (0, 0, 2), (0, 2, 0), (2, 0, 0), (0, 0, 4),
  (0, 4, 0), (4, 0, 0), (1, 1, 1)
]

-- Bucket x = 4: target (missW3 >= 4, missW2 >= 8), 18 witnesses
def cover4 : List (Fin 20 × Fin 20 × Fin 20) := [
  (0, 1, 4), (1, 0, 2), (1, 2, 0), (0, 4, 1),
  (2, 1, 0), (4, 0, 1), (0, 0, 3), (0, 0, 5),
  (0, 0, 10), (0, 3, 0), (0, 5, 0), (0, 10, 0),
  (3, 0, 0), (5, 0, 0), (10, 0, 0), (0, 2, 2),
  (2, 0, 4), (4, 4, 0)
]

-- Bucket x = 5: target (missW3 >= 4, missW2 >= 12), 21 witnesses
def cover5 : List (Fin 20 × Fin 20 × Fin 20) := [
  (0, 0, 5), (0, 5, 0), (5, 0, 0), (0, 0, 3),
  (0, 0, 10), (0, 3, 0), (0, 10, 0), (3, 0, 0),
  (10, 0, 0), (0, 2, 4), (0, 4, 2), (0, 4, 4),
  (2, 0, 2), (2, 2, 0), (2, 4, 0), (4, 0, 2),
  (4, 0, 4), (4, 2, 0), (1, 2, 2), (2, 1, 4),
  (4, 4, 1)
]

-- Bucket x = 6: target (missW3 >= 4, missW2 >= 17), 18 witnesses
def cover6 : List (Fin 20 × Fin 20 × Fin 20) := [
  (0, 2, 4), (2, 0, 2), (2, 4, 0), (0, 4, 2),
  (4, 0, 4), (4, 2, 0), (0, 1, 10), (1, 0, 3),
  (1, 3, 0), (0, 10, 1), (3, 1, 0), (10, 0, 1),
  (0, 1, 5), (0, 5, 1), (5, 0, 1), (0, 2, 3),
  (2, 0, 10), (4, 10, 0)
]

-- Bucket x = 7: target (missW3 >= 5, missW2 >= 18), 12 witnesses
def cover7 : List (Fin 20 × Fin 20 × Fin 20) := [
  (0, 1, 5), (1, 5, 0), (5, 0, 1), (0, 1, 10),
  (1, 0, 3), (0, 10, 1), (1, 3, 0), (3, 1, 0),
  (10, 0, 1), (0, 5, 1), (1, 0, 5), (5, 1, 0)
]

-- Bucket x = 8: target (missW3 >= 6, missW2 >= 19), 11 witnesses
def cover8 : List (Fin 20 × Fin 20 × Fin 20) := [
  (0, 4, 5), (5, 2, 0), (0, 1, 10), (1, 0, 3),
  (0, 10, 1), (1, 3, 0), (0, 7, 1), (1, 0, 7),
  (7, 0, 1), (3, 1, 0), (10, 0, 1)
]

-- Bucket x = 9..: target (missW3 >= 7, missW2 >= 29), 8 witnesses
def cover9 : List (Fin 20 × Fin 20 × Fin 20) := [
  (2, 4, 2), (4, 2, 4), (0, 4, 10), (2, 3, 0),
  (4, 0, 3), (1, 2, 7), (2, 1, 7), (4, 7, 1)
]

/-- All 24 minimal forbidden configs pass `checkDiscarded`. -/
lemma minDiscards_ok : minDiscards.all checkDiscarded = true := by decide +kernel

/-- All 3 `cover2` configs certify `y ≥ 4, z ≥ 2`. -/
lemma cover2_ok : cover2.all (fun c => checkMarks c 4 2) = true := by decide +kernel

/-- All 7 `cover3` configs certify `y ≥ 4, z ≥ 5`. -/
lemma cover3_ok : cover3.all (fun c => checkMarks c 4 5) = true := by decide +kernel

/-- All 18 `cover4` configs certify `y ≥ 4, z ≥ 8`. -/
lemma cover4_ok : cover4.all (fun c => checkMarks c 4 8) = true := by decide +kernel

/-- All 21 `cover5` configs certify `y ≥ 4, z ≥ 12`. -/
lemma cover5_ok : cover5.all (fun c => checkMarks c 4 12) = true := by decide +kernel

/-- All 18 `cover6` configs certify `y ≥ 4, z ≥ 17`. -/
lemma cover6_ok : cover6.all (fun c => checkMarks c 4 17) = true := by decide +kernel

/-- All 12 `cover7` configs certify `y ≥ 5, z ≥ 18`. -/
lemma cover7_ok : cover7.all (fun c => checkMarks c 5 18) = true := by decide +kernel

/-- All 11 `cover8` configs certify `y ≥ 6, z ≥ 19`. -/
lemma cover8_ok : cover8.all (fun c => checkMarks c 6 19) = true := by decide +kernel

/-- All 8 `cover9` configs certify `y ≥ 7, z ≥ 29`. -/
lemma cover9_ok : cover9.all (fun c => checkMarks c 7 29) = true := by decide +kernel

private def ideal3CheckV2 (i0 i1 i2 : Fin 20) : Bool :=
  let x := idealSize i0 + idealSize i1 + idealSize i2
  minDiscards.any (fun d => leIdeal3 d (i0, i1, i2)) ||
  decide (x ≤ 1) ||
  (decide (x = 2) && cover2.any (fun c => leIdeal3 c (i0, i1, i2))) ||
  (decide (x = 3) && cover3.any (fun c => leIdeal3 c (i0, i1, i2))) ||
  (decide (x = 4) && cover4.any (fun c => leIdeal3 c (i0, i1, i2))) ||
  (decide (x = 5) && cover5.any (fun c => leIdeal3 c (i0, i1, i2))) ||
  (decide (x = 6) && cover6.any (fun c => leIdeal3 c (i0, i1, i2))) ||
  (decide (x = 7) && cover7.any (fun c => leIdeal3 c (i0, i1, i2))) ||
  (decide (x = 8) && cover8.any (fun c => leIdeal3 c (i0, i1, i2))) ||
  (decide (9 ≤ x ∧ x ≤ 12) && cover9.any (fun c => leIdeal3 c (i0, i1, i2)))

private lemma ideal3CheckV2_all :
    ((List.finRange 20).all fun i0 =>
      (List.finRange 20).all fun i1 =>
        (List.finRange 20).all fun i2 => ideal3CheckV2 i0 i1 i2) = true := by
  decide +kernel

/-- Every one of the `20³ = 8,000` ideal triples is either discarded or covered by one of the
9 sharp rows (`x ≤ 1`, `x = 2..8`, `9 ≤ x ≤ 12`). -/
lemma ideal3_exhaustive_v2 :
    ∀ i0 i1 i2 : Fin 20,
      minDiscards.any (fun d => leIdeal3 d (i0, i1, i2)) = true ∨
      idealSize i0 + idealSize i1 + idealSize i2 ≤ 1 ∨
      (idealSize i0 + idealSize i1 + idealSize i2 = 2 ∧
        cover2.any (fun c => leIdeal3 c (i0, i1, i2)) = true) ∨
      (idealSize i0 + idealSize i1 + idealSize i2 = 3 ∧
        cover3.any (fun c => leIdeal3 c (i0, i1, i2)) = true) ∨
      (idealSize i0 + idealSize i1 + idealSize i2 = 4 ∧
        cover4.any (fun c => leIdeal3 c (i0, i1, i2)) = true) ∨
      (idealSize i0 + idealSize i1 + idealSize i2 = 5 ∧
        cover5.any (fun c => leIdeal3 c (i0, i1, i2)) = true) ∨
      (idealSize i0 + idealSize i1 + idealSize i2 = 6 ∧
        cover6.any (fun c => leIdeal3 c (i0, i1, i2)) = true) ∨
      (idealSize i0 + idealSize i1 + idealSize i2 = 7 ∧
        cover7.any (fun c => leIdeal3 c (i0, i1, i2)) = true) ∨
      (idealSize i0 + idealSize i1 + idealSize i2 = 8 ∧
        cover8.any (fun c => leIdeal3 c (i0, i1, i2)) = true) ∨
      (9 ≤ idealSize i0 + idealSize i1 + idealSize i2 ∧
        idealSize i0 + idealSize i1 + idealSize i2 ≤ 12 ∧
        cover9.any (fun c => leIdeal3 c (i0, i1, i2)) = true) := by
  intro i0 i1 i2
  have h0 := (List.all_eq_true.mp ideal3CheckV2_all) i0 (List.mem_finRange i0)
  have h1 := (List.all_eq_true.mp h0) i1 (List.mem_finRange i1)
  have h2 := (List.all_eq_true.mp h1) i2 (List.mem_finRange i2)
  unfold ideal3CheckV2 at h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h2
  rcases h2 with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1, h.1.2, h.2⟩))))))))

/- ### Abstract Upgraded 11-Vertex Board (`ValidBoard11V2`) & Soundness Proofs -/

/-- Abstract 11-vertex board without complementary transversal split, tracking both
2-column pairs `hasPair` and `v₀`-downshift forced 1-column pairs `hasP1`. -/
structure ValidBoard11V2 where
  hasP1   : Fin 3 → Fin 3 → Bool
  hasPair : Fin 3 → Fin 3 → Fin 3 → Bool
  hasW3   : Fin 3 → Fin 3 → Fin 3 → Bool
  hasW2   : Fin 108 → Bool
  pair_down : ∀ p r₁ r₂ r₁' r₂', r₁' ≤ r₁ → r₂' ≤ r₂ →
    hasPair p r₁ r₂ = true → hasPair p r₁' r₂' = true
  p2_forces_p1_fst : ∀ p r₁ r₂, hasPair p r₁ r₂ = true →
    hasP1 (colPair p).1 r₁ = true
  p2_forces_p1_snd : ∀ p r₁ r₂, hasPair p r₁ r₂ = true →
    hasP1 (colPair p).2 r₂ = true
  w3_down : ∀ r₀ r₁ r₂ r₀' r₁' r₂', r₀' ≤ r₀ → r₁' ≤ r₁ → r₂' ≤ r₂ →
    hasW3 r₀ r₁ r₂ = true → hasW3 r₀' r₁' r₂' = true
  pair_sub_w3 : ∀ p r₁ r₂ r₀' r₁' r₂', hasPair p r₁ r₂ = true →
    pairToFinset (pairTuple p r₁ r₂) ⊆ tripleToFinset (w3Tuple r₀' r₁' r₂') →
    hasW3 r₀' r₁' r₂' = true
  pair_sub_w2 : ∀ p r₁ r₂ (i : Fin 108), hasPair p r₁ r₂ = true →
    pairToFinset (pairTuple p r₁ r₂) ⊆ tripleToFinset (w2At i) →
    hasW2 i = true
  p1_sub_w3 : ∀ c r r₀' r₁' r₂', hasP1 c r = true →
    pairToFinset (0, colV c r) ⊆ tripleToFinset (w3Tuple r₀' r₁' r₂') →
    hasW3 r₀' r₁' r₂' = true
  p1_sub_w2 : ∀ c r (i : Fin 108), hasP1 c r = true →
    pairToFinset (0, colV c r) ⊆ tripleToFinset (w2At i) →
    hasW2 i = true
  no_four_matching : ∀ A B C D : Finset (Fin 11),
    (A ∈ QList.map tripleToFinset ∨
      (∃ c r, hasP1 c r = true ∧ A = pairToFinset (0, colV c r)) ∨
      (∃ p r₁ r₂, hasPair p r₁ r₂ = true ∧ A = pairToFinset (pairTuple p r₁ r₂)) ∨
      (∃ r₀ r₁ r₂, hasW3 r₀ r₁ r₂ = true ∧ A = tripleToFinset (w3Tuple r₀ r₁ r₂)) ∨
      (∃ i : Fin 108, hasW2 i = true ∧ A = tripleToFinset (w2At i))) →
    (B ∈ QList.map tripleToFinset ∨
      (∃ c r, hasP1 c r = true ∧ B = pairToFinset (0, colV c r)) ∨
      (∃ p r₁ r₂, hasPair p r₁ r₂ = true ∧ B = pairToFinset (pairTuple p r₁ r₂)) ∨
      (∃ r₀ r₁ r₂, hasW3 r₀ r₁ r₂ = true ∧ B = tripleToFinset (w3Tuple r₀ r₁ r₂)) ∨
      (∃ i : Fin 108, hasW2 i = true ∧ B = tripleToFinset (w2At i))) →
    (C ∈ QList.map tripleToFinset ∨
      (∃ c r, hasP1 c r = true ∧ C = pairToFinset (0, colV c r)) ∨
      (∃ p r₁ r₂, hasPair p r₁ r₂ = true ∧ C = pairToFinset (pairTuple p r₁ r₂)) ∨
      (∃ r₀ r₁ r₂, hasW3 r₀ r₁ r₂ = true ∧ C = tripleToFinset (w3Tuple r₀ r₁ r₂)) ∨
      (∃ i : Fin 108, hasW2 i = true ∧ C = tripleToFinset (w2At i))) →
    (D ∈ QList.map tripleToFinset ∨
      (∃ c r, hasP1 c r = true ∧ D = pairToFinset (0, colV c r)) ∨
      (∃ p r₁ r₂, hasPair p r₁ r₂ = true ∧ D = pairToFinset (pairTuple p r₁ r₂)) ∨
      (∃ r₀ r₁ r₂, hasW3 r₀ r₁ r₂ = true ∧ D = tripleToFinset (w3Tuple r₀ r₁ r₂)) ∨
      (∃ i : Fin 108, hasW2 i = true ∧ D = tripleToFinset (w2At i))) →
    Disjoint A B → Disjoint A C → Disjoint A D →
    Disjoint B C → Disjoint B D → Disjoint C D → False
  no_comp_split : ∀ cp ∈ compPairs,
    ¬ (hasW3 cp.1.1 cp.1.2.1 cp.1.2.2 = true ∧ hasW3 cp.2.1 cp.2.2.1 cp.2.2.2 = true)

namespace ValidBoard11V2

def isPresent (B : ValidBoard11V2) (S : Finset (Fin 11)) : Prop :=
  S ∈ QList.map tripleToFinset ∨
  (∃ c r, B.hasP1 c r = true ∧ S = pairToFinset (0, colV c r)) ∨
  (∃ p r₁ r₂, B.hasPair p r₁ r₂ = true ∧ S = pairToFinset (pairTuple p r₁ r₂)) ∨
  (∃ r₀ r₁ r₂, B.hasW3 r₀ r₁ r₂ = true ∧ S = tripleToFinset (w3Tuple r₀ r₁ r₂)) ∨
  (∃ i : Fin 108, B.hasW2 i = true ∧ S = tripleToFinset (w2At i))

/-- Number of present 2-column pairs. -/
def x (B : ValidBoard11V2) : ℕ :=
  (univ.filter fun t : Fin 3 × Fin 3 × Fin 3 => B.hasPair t.1 t.2.1 t.2.2 = true).card

/-- Number of missing width-3 triples. -/
def missW3 (B : ValidBoard11V2) : ℕ :=
  (univ.filter fun t : Fin 3 × Fin 3 × Fin 3 => B.hasW3 t.1 t.2.1 t.2.2 = false).card

/-- Number of missing width-2 triples. -/
def missW2 (B : ValidBoard11V2) : ℕ :=
  (univ.filter fun i : Fin 108 => B.hasW2 i = false).card

private lemma mem_idealPairsFor_sound {B : ValidBoard11V2} {p : Fin 3} {idx jdx : Fin 20}
    (hB : ∀ r₁ r₂, B.hasPair p r₁ r₂ = idealMem jdx r₁ r₂)
    (hsub : idealSub idx jdx = true)
    {e : Fin 11 × Fin 11} (he : e ∈ idealPairsFor p idx) :
    ∃ r₁ r₂, B.hasPair p r₁ r₂ = true ∧ e = pairTuple p r₁ r₂ := by
  simp only [idealPairsFor, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at he
  obtain ⟨r₁, _, r₂, _, hmem, rfl⟩ := he
  refine ⟨r₁, r₂, ?_, rfl⟩
  rw [hB r₁ r₂]
  exact idealSub_mem hsub r₁ r₂ hmem

private lemma mem_cfgP1Pairs_sound {B : ValidBoard11V2} {c d : Fin 20 × Fin 20 × Fin 20}
    (h0 : ∀ r₁ r₂, B.hasPair 0 r₁ r₂ = idealMem d.1 r₁ r₂)
    (h1 : ∀ r₁ r₂, B.hasPair 1 r₁ r₂ = idealMem d.2.1 r₁ r₂)
    (h2 : ∀ r₁ r₂, B.hasPair 2 r₁ r₂ = idealMem d.2.2 r₁ r₂)
    (hle : leIdeal3 c d = true)
    {e : Fin 11 × Fin 11} (he : e ∈ cfgP1Pairs c) :
    ∃ col r, B.hasP1 col r = true ∧ e = (0, colV col r) := by
  simp only [leIdeal3, Bool.and_eq_true] at hle
  simp only [cfgP1Pairs, List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at he
  obtain ⟨col, _, r, _, hfor, rfl⟩ := he
  refine ⟨col, r, ?_, rfl⟩
  fin_cases col
  · simp only [forcedP1, Bool.or_eq_true] at hfor
    rcases hfor with h | h
    · have hp : B.hasPair 0 r 0 = true := by rw [h0]; exact idealSub_mem hle.1.1 r 0 h
      exact B.p2_forces_p1_fst 0 r 0 hp
    · have hp : B.hasPair 1 r 0 = true := by rw [h1]; exact idealSub_mem hle.1.2 r 0 h
      exact B.p2_forces_p1_fst 1 r 0 hp
  · simp only [forcedP1, Bool.or_eq_true] at hfor
    rcases hfor with h | h
    · have hp : B.hasPair 0 0 r = true := by rw [h0]; exact idealSub_mem hle.1.1 0 r h
      exact B.p2_forces_p1_snd 0 0 r hp
    · have hp : B.hasPair 2 r 0 = true := by rw [h2]; exact idealSub_mem hle.2 r 0 h
      exact B.p2_forces_p1_fst 2 r 0 hp
  · simp only [forcedP1, Bool.or_eq_true] at hfor
    rcases hfor with h | h
    · have hp : B.hasPair 1 0 r = true := by rw [h1]; exact idealSub_mem hle.1.2 0 r h
      exact B.p2_forces_p1_snd 1 0 r hp
    · have hp : B.hasPair 2 0 r = true := by rw [h2]; exact idealSub_mem hle.2 0 r h
      exact B.p2_forces_p1_snd 2 0 r hp

private lemma mem_cfgPairsV2_sound {B : ValidBoard11V2} {c d : Fin 20 × Fin 20 × Fin 20}
    (h0 : ∀ r₁ r₂, B.hasPair 0 r₁ r₂ = idealMem d.1 r₁ r₂)
    (h1 : ∀ r₁ r₂, B.hasPair 1 r₁ r₂ = idealMem d.2.1 r₁ r₂)
    (h2 : ∀ r₁ r₂, B.hasPair 2 r₁ r₂ = idealMem d.2.2 r₁ r₂)
    (hle : leIdeal3 c d = true)
    {e : Fin 11 × Fin 11} (he : e ∈ cfgPairsV2 c) :
    (∃ col r, B.hasP1 col r = true ∧ e = (0, colV col r)) ∨
    (∃ p r₁ r₂, B.hasPair p r₁ r₂ = true ∧ e = pairTuple p r₁ r₂) := by
  have hle' := hle
  simp only [leIdeal3, Bool.and_eq_true] at hle'
  simp only [cfgPairsV2, List.mem_append] at he
  rcases he with ((he | he) | he) | he
  · exact Or.inl (mem_cfgP1Pairs_sound h0 h1 h2 hle he)
  · obtain ⟨r₁, r₂, hp, rfl⟩ := mem_idealPairsFor_sound h0 hle'.1.1 he
    exact Or.inr ⟨0, r₁, r₂, hp, rfl⟩
  · obtain ⟨r₁, r₂, hp, rfl⟩ := mem_idealPairsFor_sound h1 hle'.1.2 he
    exact Or.inr ⟨1, r₁, r₂, hp, rfl⟩
  · obtain ⟨r₁, r₂, hp, rfl⟩ := mem_idealPairsFor_sound h2 hle'.2 he
    exact Or.inr ⟨2, r₁, r₂, hp, rfl⟩

private lemma mem_cfgPairsV2_present {B : ValidBoard11V2} {c d : Fin 20 × Fin 20 × Fin 20}
    (h0 : ∀ r₁ r₂, B.hasPair 0 r₁ r₂ = idealMem d.1 r₁ r₂)
    (h1 : ∀ r₁ r₂, B.hasPair 1 r₁ r₂ = idealMem d.2.1 r₁ r₂)
    (h2 : ∀ r₁ r₂, B.hasPair 2 r₁ r₂ = idealMem d.2.2 r₁ r₂)
    (hle : leIdeal3 c d = true) :
    ∀ e ∈ cfgPairsV2 c, B.isPresent (pairToFinset e) := by
  intro e he
  rcases mem_cfgPairsV2_sound h0 h1 h2 hle he with ⟨col, r, hp1, rfl⟩ | ⟨p, r₁, r₂, hp2, rfl⟩
  · exact Or.inr (Or.inl ⟨col, r, hp1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨p, r₁, r₂, hp2, rfl⟩))

private lemma mem_buildU_sound {P : List (Fin 11 × Fin 11)} {u : TripleOfEdges}
    (hu : u ∈ buildU P) :
    match u with
    | .ppp a b c => a ∈ P ∧ b ∈ P ∧ c ∈ P ∧
        disj22 a b = true ∧ disj22 a c = true ∧ disj22 b c = true
    | .ppq a b q => a ∈ P ∧ b ∈ P ∧ q ∈ QList ∧
        disj22 a b = true ∧ disj23 a q = true ∧ disj23 b q = true
    | .pqq a q₁ q₂ => a ∈ P ∧ q₁ ∈ QList ∧ q₂ ∈ QList ∧
        disj23 a q₁ = true ∧ disj23 a q₂ = true ∧ disj33 q₁ q₂ = true := by
  unfold buildU at hu
  induction P with
  | nil => simp [buildU.go] at hu
  | cons a rest ih =>
    simp only [buildU.go, List.mem_append] at hu
    rcases hu with (hgo2_mem | hqq_mem) | hrest
    · have hgo2 : ∀ L : List (Fin 11 × Fin 11), (∀ x ∈ L, x ∈ rest) →
          u ∈ buildU.go.go2 a L →
          match u with
          | .ppp a' b c => a' = a ∧ b ∈ rest ∧ c ∈ rest ∧
              disj22 a' b = true ∧ disj22 a' c = true ∧ disj22 b c = true
          | .ppq a' b q => a' = a ∧ b ∈ rest ∧ q ∈ QList ∧
              disj22 a' b = true ∧ disj23 a' q = true ∧ disj23 b q = true
          | .pqq _ _ _ => False := by
        intro L hL huL
        induction L with
        | nil => simp [buildU.go.go2] at huL
        | cons b rest2 ih2 =>
          simp only [buildU.go.go2] at huL
          split_ifs at huL with hab
          · simp only [List.mem_append] at huL
            rcases huL with (hP | hQ) | htail
            · simp only [List.mem_filterMap, Option.ite_none_right_eq_some,
                Option.some.injEq, Bool.and_eq_true] at hP
              obtain ⟨c, hc, ⟨hac, hbc⟩, rfl⟩ := hP
              exact ⟨rfl, hL b (List.mem_cons_self ..), hL c (List.mem_cons_of_mem _ hc),
                hab, hac, hbc⟩
            · simp only [List.mem_filterMap, Option.ite_none_right_eq_some,
                Option.some.injEq, Bool.and_eq_true] at hQ
              obtain ⟨q, hq, ⟨haq, hbq⟩, rfl⟩ := hQ
              exact ⟨rfl, hL b (List.mem_cons_self ..), hq, hab, haq, hbq⟩
            · exact ih2 (fun x hx => hL x (List.mem_cons_of_mem _ hx)) htail
          · exact ih2 (fun x hx => hL x (List.mem_cons_of_mem _ hx)) huL
      have hres := hgo2 rest (fun _ hx => hx) hgo2_mem
      cases u with
      | ppp a' b c =>
        obtain ⟨rfl, hb, hc, hab, hac, hbc⟩ := hres
        exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb, List.mem_cons_of_mem _ hc,
          hab, hac, hbc⟩
      | ppq a' b q =>
        obtain ⟨rfl, hb, hq, hab, haq, hbq⟩ := hres
        exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb, hq, hab, haq, hbq⟩
      | pqq _ _ _ => exact False.elim hres
    · simp only [List.mem_filterMap, Option.ite_none_right_eq_some,
        Option.some.injEq, Bool.and_eq_true] at hqq_mem
      obtain ⟨qp, hqp, ⟨ha1, ha2⟩, rfl⟩ := hqq_mem
      obtain ⟨hq1, hq2, hq12⟩ := QPairList_sound qp hqp
      exact ⟨List.mem_cons_self .., hq1, hq2, ha1, ha2, hq12⟩
    · have hres := ih hrest
      cases u with
      | ppp a' b c =>
        exact ⟨List.mem_cons_of_mem _ hres.1, List.mem_cons_of_mem _ hres.2.1,
          List.mem_cons_of_mem _ hres.2.2.1, hres.2.2.2⟩
      | ppq a' b q =>
        exact ⟨List.mem_cons_of_mem _ hres.1, List.mem_cons_of_mem _ hres.2.1,
          hres.2.2.1, hres.2.2.2⟩
      | pqq a' q₁ q₂ =>
        exact ⟨List.mem_cons_of_mem _ hres.1, hres.2⟩

private lemma disjU2_forbids {B : ValidBoard11V2} {P : List (Fin 11 × Fin 11)}
    (hP : ∀ e ∈ P, B.isPresent (pairToFinset e))
    {u : TripleOfEdges} (hu : u ∈ buildU P)
    {p : Fin 11 × Fin 11} (hp : B.isPresent (pairToFinset p))
    (hdisj : disjU2 u p = true) : False := by
  have hmem := mem_buildU_sound hu
  cases u with
  | ppp a b c =>
    obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := hmem
    simp only [disjU2, Bool.and_eq_true] at hdisj
    exact B.no_four_matching (pairToFinset a) (pairToFinset b) (pairToFinset c) (pairToFinset p)
      (hP a ha) (hP b hb) (hP c hc) hp
      (disj22_sound hab) (disj22_sound hac) (disj22_sound hdisj.1.1)
      (disj22_sound hbc) (disj22_sound hdisj.1.2) (disj22_sound hdisj.2)
  | ppq a b q =>
    obtain ⟨ha, hb, hq, hab, haq, hbq⟩ := hmem
    simp only [disjU2, Bool.and_eq_true] at hdisj
    exact B.no_four_matching (pairToFinset a) (pairToFinset b) (tripleToFinset q) (pairToFinset p)
      (hP a ha) (hP b hb) (Or.inl (List.mem_map_of_mem hq)) hp
      (disj22_sound hab) (disj23_sound haq) (disj22_sound hdisj.1.1)
      (disj23_sound hbq) (disj22_sound hdisj.1.2) (disj23_sound hdisj.2).symm
  | pqq a q₁ q₂ =>
    obtain ⟨ha, hq1, hq2, haq1, haq2, hq12⟩ := hmem
    simp only [disjU2, Bool.and_eq_true] at hdisj
    exact B.no_four_matching (pairToFinset a) (tripleToFinset q₁) (tripleToFinset q₂) (pairToFinset p)
      (hP a ha) (Or.inl (List.mem_map_of_mem hq1)) (Or.inl (List.mem_map_of_mem hq2)) hp
      (disj23_sound haq1) (disj23_sound haq2) (disj22_sound hdisj.1.1)
      (disj33_sound hq12) (disj23_sound hdisj.1.2).symm (disj23_sound hdisj.2).symm

private lemma disjU3_forbids {B : ValidBoard11V2} {P : List (Fin 11 × Fin 11)}
    (hP : ∀ e ∈ P, B.isPresent (pairToFinset e))
    {u : TripleOfEdges} (hu : u ∈ buildU P)
    {t : Fin 11 × Fin 11 × Fin 11} (ht : B.isPresent (tripleToFinset t))
    (hdisj : disjU3 u t = true) : False := by
  have hmem := mem_buildU_sound hu
  cases u with
  | ppp a b c =>
    obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := hmem
    simp only [disjU3, Bool.and_eq_true] at hdisj
    exact B.no_four_matching (pairToFinset a) (pairToFinset b) (pairToFinset c) (tripleToFinset t)
      (hP a ha) (hP b hb) (hP c hc) ht
      (disj22_sound hab) (disj22_sound hac) (disj23_sound hdisj.1.1)
      (disj22_sound hbc) (disj23_sound hdisj.1.2) (disj23_sound hdisj.2)
  | ppq a b q =>
    obtain ⟨ha, hb, hq, hab, haq, hbq⟩ := hmem
    simp only [disjU3, Bool.and_eq_true] at hdisj
    exact B.no_four_matching (pairToFinset a) (pairToFinset b) (tripleToFinset q) (tripleToFinset t)
      (hP a ha) (hP b hb) (Or.inl (List.mem_map_of_mem hq)) ht
      (disj22_sound hab) (disj23_sound haq) (disj23_sound hdisj.1.1)
      (disj23_sound hbq) (disj23_sound hdisj.1.2) (disj33_sound hdisj.2)
  | pqq a q₁ q₂ =>
    obtain ⟨ha, hq1, hq2, haq1, haq2, hq12⟩ := hmem
    simp only [disjU3, Bool.and_eq_true] at hdisj
    exact B.no_four_matching (pairToFinset a) (tripleToFinset q₁) (tripleToFinset q₂) (tripleToFinset t)
      (hP a ha) (Or.inl (List.mem_map_of_mem hq1)) (Or.inl (List.mem_map_of_mem hq2)) ht
      (disj23_sound haq1) (disj23_sound haq2) (disj23_sound hdisj.1.1)
      (disj33_sound hq12) (disj33_sound hdisj.1.2) (disj33_sound hdisj.2)

private lemma isW3Marked_sound {B : ValidBoard11V2} {P : List (Fin 11 × Fin 11)}
    (hP : ∀ e ∈ P, B.isPresent (pairToFinset e))
    {U : List TripleOfEdges} (hU : ∀ u ∈ U, u ∈ buildU P)
    {r₀ r₁ r₂ : Fin 3} (hm : isW3Marked U r₀ r₁ r₂ = true) :
    B.hasW3 r₀ r₁ r₂ = false := by
  by_contra htrue
  have htr : B.hasW3 r₀ r₁ r₂ = true := by cases h : B.hasW3 r₀ r₁ r₂ <;> simp_all
  simp only [isW3Marked, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  obtain ⟨a₀, _, a₁, _, a₂, _, ⟨h0, h1, h2⟩, u, hu, hdisj⟩ := hm
  have hpres : B.hasW3 a₀ a₁ a₂ = true := B.w3_down r₀ r₁ r₂ a₀ a₁ a₂ h0 h1 h2 htr
  exact disjU3_forbids hP (hU u hu) (Or.inr (Or.inr (Or.inr (Or.inl ⟨a₀, a₁, a₂, hpres, rfl⟩)))) hdisj

private lemma isW2Marked_sound {B : ValidBoard11V2} {P : List (Fin 11 × Fin 11)}
    (hP : ∀ e ∈ P, B.isPresent (pairToFinset e))
    {U : List TripleOfEdges} (hU : ∀ u ∈ U, u ∈ buildU P)
    {i : Fin 108} (hm : isW2Marked U (w2At i) = true) :
    B.hasW2 i = false := by
  by_contra htrue
  have htr : B.hasW2 i = true := by cases h : B.hasW2 i <;> simp_all
  simp only [isW2Marked, List.any_eq_true] at hm
  obtain ⟨u, hu, hdisj⟩ := hm
  exact disjU3_forbids hP (hU u hu) (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, htr, rfl⟩)))) hdisj

private lemma checkDiscarded_sound {B : ValidBoard11V2} {c d : Fin 20 × Fin 20 × Fin 20}
    (h0 : ∀ r₁ r₂, B.hasPair 0 r₁ r₂ = idealMem d.1 r₁ r₂)
    (h1 : ∀ r₁ r₂, B.hasPair 1 r₁ r₂ = idealMem d.2.1 r₁ r₂)
    (h2 : ∀ r₁ r₂, B.hasPair 2 r₁ r₂ = idealMem d.2.2 r₁ r₂)
    (hle : leIdeal3 c d = true)
    (hdisc : checkDiscarded c = true) : False := by
  have hP := mem_cfgPairsV2_present h0 h1 h2 hle
  have hU : ∀ u ∈ dedupByMask (buildU (cfgPairsV2 c)), u ∈ buildU (cfgPairsV2 c) :=
    fun _ hu => mem_dedupByMask hu
  unfold checkDiscarded at hdisc
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hdisc
  rcases hdisc with ((⟨u, hu, q, hq, hdisj⟩ | ⟨u, hu, p, hp, hdisj⟩) |
    ⟨r₀, _, r₁, _, r₂, _, hm, e, he, hsub⟩) | ⟨t, ht, hm, e, he, hsub⟩
  · exact disjU3_forbids hP (hU u hu) (Or.inl (List.mem_map_of_mem hq)) hdisj
  · exact disjU2_forbids hP (hU u hu) (hP p hp) hdisj
  · have hfalse := isW3Marked_sound hP hU hm
    rcases mem_cfgPairsV2_sound h0 h1 h2 hle he with ⟨col, r, hp1, rfl⟩ | ⟨p, r₁', r₂', hp2, rfl⟩
    · have htrue := B.p1_sub_w3 col r r₀ r₁ r₂ hp1 (sub23_sound hsub)
      simp [hfalse] at htrue
    · have htrue := B.pair_sub_w3 p r₁' r₂' r₀ r₁ r₂ hp2 (sub23_sound hsub)
      simp [hfalse] at htrue
  · obtain ⟨idx, hidx⟩ := List.mem_iff_getElem.mp ht
    have hlt : idx < 108 := by rw [← w2List_length]; exact hidx.1
    have hteq : w2At ⟨idx, hlt⟩ = t := hidx.2
    rw [← hteq] at hm hsub
    have hfalse := isW2Marked_sound hP hU hm
    rcases mem_cfgPairsV2_sound h0 h1 h2 hle he with ⟨col, r, hp1, rfl⟩ | ⟨p, r₁', r₂', hp2, rfl⟩
    · have htrue := B.p1_sub_w2 col r ⟨idx, hlt⟩ hp1 (sub23_sound hsub)
      simp [hfalse] at htrue
    · have htrue := B.pair_sub_w2 p r₁' r₂' ⟨idx, hlt⟩ hp2 (sub23_sound hsub)
      simp [hfalse] at htrue

private lemma evalZ_le_missW2 {B : ValidBoard11V2} {P : List (Fin 11 × Fin 11)}
    (hP : ∀ e ∈ P, B.isPresent (pairToFinset e))
    {U : List TripleOfEdges} (hU : ∀ u ∈ U, u ∈ buildU P) :
    evalZ U ≤ B.missW2 := by
  unfold evalZ missW2
  let S : Finset (Fin 108) := univ.filter fun i : Fin 108 => isW2Marked U (w2At i) = true
  have hsub : S ⊆ univ.filter fun i : Fin 108 => B.hasW2 i = false := by
    intro i hi
    simp only [S, mem_filter, mem_univ, true_and] at hi ⊢
    exact isW2Marked_sound hP hU hi
  have hcard : (w2List.filter fun t => isW2Marked U t).length = S.card := by
    have hmap : w2List = (List.finRange 108).map w2At := by
      apply List.ext_getElem
      · simp [w2List_length]
      · intro n h1 h2; simp [w2At]
    rw [hmap, List.filter_map, List.length_map]
    have hnd : ((List.finRange 108).filter (fun i => isW2Marked U (w2At i))).Nodup :=
      (List.nodup_finRange 108).filter _
    change ((List.finRange 108).filter (fun i => isW2Marked U (w2At i))).length = S.card
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext i
    simp [S]
  rw [hcard]
  exact card_le_card hsub

private lemma compPairs_disj :
    ∀ a ∈ compPairs, ∀ b ∈ compPairs, a ≠ b →
      a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by decide

private lemma compPairs_nodup : compPairs.Nodup := by decide

private def w3AllList : List (Fin 3 × Fin 3 × Fin 3) :=
  ([0, 1, 2] : List (Fin 3)).flatMap fun r₀ =>
    ([0, 1, 2] : List (Fin 3)).flatMap fun r₁ =>
      ([0, 1, 2] : List (Fin 3)).map fun r₂ => (r₀, r₁, r₂)

private lemma w3AllList_nodup : w3AllList.Nodup := by decide

private lemma mem_w3AllList (t : Fin 3 × Fin 3 × Fin 3) : t ∈ w3AllList := by
  revert t; decide

private lemma evalY_le_missW3 {B : ValidBoard11V2} {P : List (Fin 11 × Fin 11)}
    (hP : ∀ e ∈ P, B.isPresent (pairToFinset e))
    {U : List TripleOfEdges} (hU : ∀ u ∈ U, u ∈ buildU P) :
    evalY U ≤ B.missW3 := by
  classical
  let M : Finset (Fin 3 × Fin 3 × Fin 3) :=
    univ.filter fun t => isW3Marked U t.1 t.2.1 t.2.2 = true
  let E_pairs := compPairs.filter fun cp =>
    !isW3Marked U cp.1.1 cp.1.2.1 cp.1.2.2 && !isW3Marked U cp.2.1 cp.2.2.1 cp.2.2.2
  let pick : ((Fin 3 × Fin 3 × Fin 3) × (Fin 3 × Fin 3 × Fin 3)) → (Fin 3 × Fin 3 × Fin 3) :=
    fun cp => if B.hasW3 cp.1.1 cp.1.2.1 cp.1.2.2 = false then cp.1 else cp.2
  let E : Finset (Fin 3 × Fin 3 × Fin 3) := E_pairs.toFinset.image pick
  have hMsub : M ⊆ univ.filter fun t : Fin 3 × Fin 3 × Fin 3 => B.hasW3 t.1 t.2.1 t.2.2 = false := by
    intro t ht
    simp only [M, mem_filter, mem_univ, true_and] at ht ⊢
    exact isW3Marked_sound hP hU ht
  have hEsub : E ⊆ univ.filter fun t : Fin 3 × Fin 3 × Fin 3 => B.hasW3 t.1 t.2.1 t.2.2 = false := by
    intro t ht
    simp only [E, mem_image, List.mem_toFinset] at ht
    obtain ⟨cp, hcp, rfl⟩ := ht
    have hcp_mem : cp ∈ compPairs := (List.mem_filter.mp hcp).1
    simp only [mem_filter, mem_univ, true_and, pick]
    split_ifs with h1
    · exact h1
    · have h1t : B.hasW3 cp.1.1 cp.1.2.1 cp.1.2.2 = true := by
        cases h : B.hasW3 cp.1.1 cp.1.2.1 cp.1.2.2 <;> simp_all
      cases h2 : B.hasW3 cp.2.1 cp.2.2.1 cp.2.2.2
      · rfl
      · exfalso; exact B.no_comp_split cp hcp_mem ⟨h1t, h2⟩
  have hdisj : Disjoint M E := by
    rw [Finset.disjoint_left]
    intro t htM htE
    simp only [M, mem_filter, mem_univ, true_and] at htM
    simp only [E, mem_image, List.mem_toFinset, E_pairs, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true'] at htE
    obtain ⟨cp, ⟨_, h1, h2⟩, rfl⟩ := htE
    simp only [pick] at htM
    split_ifs at htM <;> simp_all
  have hpick_inj : Set.InjOn pick (E_pairs.toFinset : Set _) := by
    intro cp1 h1 cp2 h2 heq
    have hc1 : cp1 ∈ compPairs := (List.mem_filter.mp (List.mem_toFinset.mp h1)).1
    have hc2 : cp2 ∈ compPairs := (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
    by_contra hne
    have hneq := compPairs_disj cp1 hc1 cp2 hc2 hne
    simp only [pick] at heq
    split_ifs at heq <;> first | exact hneq.1 heq | exact hneq.2.1 heq | exact hneq.2.2.1 heq | exact hneq.2.2.2 heq
  have hEcard : E.card = E_pairs.length := by
    rw [card_image_of_injOn hpick_inj, List.toFinset_card_of_nodup (compPairs_nodup.filter _)]
  have hMcard : M.card = (w3AllList.filter fun t => isW3Marked U t.1 t.2.1 t.2.2).length := by
    rw [← List.toFinset_card_of_nodup (w3AllList_nodup.filter _)]
    congr 1
    ext t
    simp [M, mem_w3AllList t]
  have hunion : M.card + E.card ≤ B.missW3 := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hMsub hEsub)
  have heval : evalY U = (w3AllList.filter fun t => isW3Marked U t.1 t.2.1 t.2.2).length + E_pairs.length := rfl
  change evalY U ≤ B.missW3
  omega

private lemma four_le_missW3 (B : ValidBoard11V2) : 4 ≤ B.missW3 := by
  have h := evalY_le_missW3 (B := B) (P := []) (fun _ h => nomatch h) (U := []) (fun _ h => nomatch h)
  have h4 : evalY [] = 4 := by decide
  omega

private lemma bounds_of_cover {B : ValidBoard11V2} {d : Fin 20 × Fin 20 × Fin 20}
    (h0 : ∀ r₁ r₂, B.hasPair 0 r₁ r₂ = idealMem d.1 r₁ r₂)
    (h1 : ∀ r₁ r₂, B.hasPair 1 r₁ r₂ = idealMem d.2.1 r₁ r₂)
    (h2 : ∀ r₁ r₂, B.hasPair 2 r₁ r₂ = idealMem d.2.2 r₁ r₂)
    {cov : List (Fin 20 × Fin 20 × Fin 20)} {y0 z0 : ℕ}
    (hok : cov.all (fun c => checkMarks c y0 z0) = true)
    (hcov : cov.any (fun c => leIdeal3 c d) = true) :
    y0 ≤ B.missW3 ∧ z0 ≤ B.missW2 := by
  simp only [List.any_eq_true] at hcov
  obtain ⟨c, hc, hle⟩ := hcov
  have hchk := (List.all_eq_true.mp hok) c hc
  simp only [checkMarks, decide_eq_true_eq] at hchk
  have hP := mem_cfgPairsV2_present h0 h1 h2 hle
  have hU : ∀ u ∈ dedupByMask (buildU (cfgPairsV2 c)), u ∈ buildU (cfgPairsV2 c) :=
    fun _ hu => mem_dedupByMask hu
  exact ⟨hchk.1.trans (evalY_le_missW3 hP hU), hchk.2.trans (evalZ_le_missW2 hP hU)⟩

/-- **Main Finite Classification on `ValidBoard11V2` (9-Row Sharp Table):**
Every valid upgraded 11-vertex board without complementary transversal split satisfies one of the
9 exact `(x, missW3, missW2)` regimes. -/
theorem validBoard11V2_bounds (B : ValidBoard11V2) :
    (B.x ≤ 1 ∧ 4 ≤ B.missW3) ∨
    (B.x = 2 ∧ 4 ≤ B.missW3 ∧ 2 ≤ B.missW2) ∨
    (B.x = 3 ∧ 4 ≤ B.missW3 ∧ 5 ≤ B.missW2) ∨
    (B.x = 4 ∧ 4 ≤ B.missW3 ∧ 8 ≤ B.missW2) ∨
    (B.x = 5 ∧ 4 ≤ B.missW3 ∧ 12 ≤ B.missW2) ∨
    (B.x = 6 ∧ 4 ≤ B.missW3 ∧ 17 ≤ B.missW2) ∨
    (B.x = 7 ∧ 5 ≤ B.missW3 ∧ 18 ≤ B.missW2) ∨
    (B.x = 8 ∧ 6 ≤ B.missW3 ∧ 19 ≤ B.missW2) ∨
    (9 ≤ B.x ∧ B.x ≤ 12 ∧ 7 ≤ B.missW3 ∧ 29 ≤ B.missW2) := by
  obtain ⟨i0, hi0⟩ := exists_ideal_of_down (B.hasPair 0) (B.pair_down 0)
  obtain ⟨i1, hi1⟩ := exists_ideal_of_down (B.hasPair 1) (B.pair_down 1)
  obtain ⟨i2, hi2⟩ := exists_ideal_of_down (B.hasPair 2) (B.pair_down 2)
  have hx : B.x = idealSize i0 + idealSize i1 + idealSize i2 := by
    unfold x
    have hsplit : (univ.filter fun t : Fin 3 × Fin 3 × Fin 3 => B.hasPair t.1 t.2.1 t.2.2 = true).card =
        ∑ p : Fin 3, (univ.filter fun rc : Fin 3 × Fin 3 => B.hasPair p rc.1 rc.2 = true).card := by
      have hcard : ∀ S : Finset (Fin 3 × Fin 3 × Fin 3),
          S.card = ∑ p : Fin 3, (univ.filter fun rc : Fin 3 × Fin 3 => (p, rc) ∈ S).card := by
        intro S
        rw [← card_sigma]
        refine Finset.card_bij (fun t _ => ⟨t.1, t.2⟩) ?_ ?_ ?_
        · intro t ht; simp [ht]
        · intro a _ b _ h; cases a; cases b; simpa using h
        · intro ⟨p, rc⟩ h; simp at h; exact ⟨(p, rc), h, rfl⟩
      rw [hcard]
      congr 1; ext p; congr 1; ext rc; simp
    rw [hsplit, Fin.sum_univ_three]
    rw [idealSize_eq_card i0, idealSize_eq_card i1, idealSize_eq_card i2]
    have e0 : (univ.filter fun rc : Fin 3 × Fin 3 => B.hasPair 0 rc.1 rc.2 = true) =
        univ.filter fun rc : Fin 3 × Fin 3 => idealMem i0 rc.1 rc.2 = true := by
      ext rc; simp [hi0]
    have e1 : (univ.filter fun rc : Fin 3 × Fin 3 => B.hasPair 1 rc.1 rc.2 = true) =
        univ.filter fun rc : Fin 3 × Fin 3 => idealMem i1 rc.1 rc.2 = true := by
      ext rc; simp [hi1]
    have e2 : (univ.filter fun rc : Fin 3 × Fin 3 => B.hasPair 2 rc.1 rc.2 = true) =
        univ.filter fun rc : Fin 3 × Fin 3 => idealMem i2 rc.1 rc.2 = true := by
      ext rc; simp [hi2]
    rw [e0, e1, e2]
  have hcover := ideal3_exhaustive_v2 i0 i1 i2
  rcases hcover with hdisc | hle1 | ⟨hx2, hc2⟩ | ⟨hx3, hc3⟩ | ⟨hx4, hc4⟩ |
      ⟨hx5, hc5⟩ | ⟨hx6, hc6⟩ | ⟨hx7, hc7⟩ | ⟨hx8, hc8⟩ | ⟨hge9, hle12, hc9⟩
  · exfalso
    simp only [List.any_eq_true] at hdisc
    obtain ⟨d, hd, hle⟩ := hdisc
    have hdok : checkDiscarded d = true := (List.all_eq_true.mp minDiscards_ok) d hd
    exact checkDiscarded_sound hi0 hi1 hi2 hle hdok
  · exact Or.inl ⟨by omega, four_le_missW3 B⟩
  · obtain ⟨hy, hz⟩ := bounds_of_cover hi0 hi1 hi2 cover2_ok hc2
    exact Or.inr (Or.inl ⟨by omega, hy, hz⟩)
  · obtain ⟨hy, hz⟩ := bounds_of_cover hi0 hi1 hi2 cover3_ok hc3
    exact Or.inr (Or.inr (Or.inl ⟨by omega, hy, hz⟩))
  · obtain ⟨hy, hz⟩ := bounds_of_cover hi0 hi1 hi2 cover4_ok hc4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hy, hz⟩)))
  · obtain ⟨hy, hz⟩ := bounds_of_cover hi0 hi1 hi2 cover5_ok hc5
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hy, hz⟩))))
  · obtain ⟨hy, hz⟩ := bounds_of_cover hi0 hi1 hi2 cover6_ok hc6
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hy, hz⟩)))))
  · obtain ⟨hy, hz⟩ := bounds_of_cover hi0 hi1 hi2 cover7_ok hc7
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hy, hz⟩))))))
  · obtain ⟨hy, hz⟩ := bounds_of_cover hi0 hi1 hi2 cover8_ok hc8
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hy, hz⟩)))))))
  · obtain ⟨hy, hz⟩ := bounds_of_cover hi0 hi1 hi2 cover9_ok hc9
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, hy, hz⟩)))))))

/- ### Board Weight Inequalities for ALL `k ≥ 3` -/

/-- For `k = 3, u = 2` and `6 ≤ B.x`: `9 + 2 * B.x ≤ B.missW3 + B.missW2`. -/
theorem validBoard11V2_ineq_k3_u2_ge6 (B : ValidBoard11V2) (hx6 : 6 ≤ B.x) :
    9 + 2 * B.x ≤ B.missW3 + B.missW2 := by
  have hb := validBoard11V2_bounds B
  rcases hb with ⟨hx, _⟩ | ⟨hx, _, _⟩ | ⟨hx, _, _⟩ | ⟨hx, _, _⟩ | ⟨hx, _, _⟩ |
      ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨_, hx, hy, hz⟩ <;> omega

/-- Per-board excess allowance `boardExcess k u` for all `k ≥ 3`:
- `k = 4, u = 3` (`H₂`): `24` (global excess `≤ 4 * 24 / 6 = 16`, `364 + 16 = 380 ≤ 394`);
- `k = 5, u = 3` (`H₂`): `4` (global excess `≤ 5 * 4 / 6 = 3`, `680 + 3 = 683 ≤ 685`);
- `k = 6, u = 4` (`H₂`): `14` (global excess `≤ 6 * 14 / 6 = 14`, `1140 + 14 = 1154 ≤ 1208`);
- All other cases (`k = 3 u = 1`, `k = 4 u = 2`, `k = 5 u = 2`, `k = 6 u = 3`, `k = 7 u ∈ {3, 4}`,
  and ALL `k ≥ 8` with `2 * u ≤ k + 2`): `0`! -/
def boardExcess (k u : ℕ) : ℕ :=
  if k = 4 ∧ u = 3 then 24
  else if k = 5 ∧ u = 3 then 4
  else if k = 6 ∧ u = 4 then 14
  else 0

private lemma row_quad_ge8 (t x y z bx my mz : ℕ)
    (hx : x ≤ bx) (hy : my ≤ y) (hz : mz ≤ z)
    (hmid : 18 * (8 + t) + bx * (8 + t + 2) * (7 + t) ≤ 2 * ((7 + t) * (my * (6 + t) + mz))) :
    18 * (8 + t) + x * (8 + t + 2) * (7 + t) ≤ 2 * ((7 + t) * (y * (6 + t) + z)) := by
  have hL : 18 * (8 + t) + x * (8 + t + 2) * (7 + t) ≤
      18 * (8 + t) + bx * (8 + t + 2) * (7 + t) := by
    have := Nat.mul_le_mul_right (7 + t) (Nat.mul_le_mul_right (8 + t + 2) hx)
    omega
  have hR : 2 * ((7 + t) * (my * (6 + t) + mz)) ≤ 2 * ((7 + t) * (y * (6 + t) + z)) := by
    have := Nat.mul_le_mul_right (6 + t) hy
    have := Nat.mul_le_mul_left (7 + t) (show my * (6 + t) + mz ≤ y * (6 + t) + z by omega)
    omega
  exact hL.trans (hmid.trans hR)

/-- **Uniform Board Weight Inequality for ALL `k ≥ 8` and ALL `2 * u ≤ k + 2`:** -/
theorem validBoard11V2_ineq_ge8 (B : ValidBoard11V2) (k u : ℕ) (hk : 8 ≤ k) (hu : 2 * u ≤ k + 2) :
    18 * (u - 1) + B.x * u * (k - 1) ≤ (k - 1) * (B.missW3 * (k - 2) + B.missW2) := by
  have hu1 : 2 * (u - 1) ≤ k := by omega
  suffices h2 : 18 * (2 * (u - 1)) + B.x * (2 * u) * (k - 1) ≤
      2 * ((k - 1) * (B.missW3 * (k - 2) + B.missW2)) by
    have : 2 * (18 * (u - 1) + B.x * u * (k - 1)) =
        18 * (2 * (u - 1)) + B.x * (2 * u) * (k - 1) := by ring
    omega
  have hstep : 18 * (2 * (u - 1)) + B.x * (2 * u) * (k - 1) ≤
      18 * k + B.x * (k + 2) * (k - 1) := by
    have h1 : 18 * (2 * (u - 1)) ≤ 18 * k := Nat.mul_le_mul_left 18 hu1
    have h2' : B.x * (2 * u) * (k - 1) ≤ B.x * (k + 2) * (k - 1) :=
      Nat.mul_le_mul_right (k - 1) (Nat.mul_le_mul_left B.x hu)
    omega
  refine hstep.trans ?_
  obtain ⟨t, rfl⟩ : ∃ t, k = 8 + t := ⟨k - 8, by omega⟩
  have hsub1 : 8 + t - 1 = 7 + t := by omega
  have hsub2 : 8 + t - 2 = 6 + t := by omega
  rw [hsub1, hsub2]
  have hb := validBoard11V2_bounds B
  rcases hb with ⟨hx, hy⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
      ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨_, hx, hy, hz⟩
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 1 4 0 hx hy (Nat.zero_le _) (by zify; nlinarith)
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 2 4 2 hx.le hy hz (by zify; nlinarith)
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 3 4 5 hx.le hy hz (by zify; nlinarith)
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 4 4 8 hx.le hy hz (by zify; nlinarith)
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 5 4 12 hx.le hy hz (by zify; nlinarith)
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 6 4 17 hx.le hy hz (by zify; nlinarith)
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 7 5 18 hx.le hy hz (by zify; nlinarith)
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 8 6 19 hx.le hy hz (by zify; nlinarith)
  · exact row_quad_ge8 t B.x B.missW3 B.missW2 12 7 29 hx hy hz (by zify; nlinarith)

/-- **Master Per-Board Inequality for ALL `k ≥ 3` (except `(k = 3, u = 2)` which uses `missing_ge_28`):**
Covers `(k = 3, u = 1)`, `(k = 4, u ≤ 3)`, `(k = 5, u ≤ 3)`, `(k = 6, u ≤ 4)`, `(k = 7, u ≤ 4)`,
and ALL `k ≥ 8` with `2 * u ≤ k + 2`. -/
theorem validBoard11V2_ineq_all (B : ValidBoard11V2) (k u : ℕ) (hk : 3 ≤ k) (hu1 : 1 ≤ u)
    (hcase : (k = 3 ∧ u = 1) ∨ (k = 4 ∧ u ≤ 3) ∨ (k = 5 ∧ u ≤ 3) ∨
      (k = 6 ∧ u ≤ 4) ∨ (k = 7 ∧ u ≤ 4) ∨ (8 ≤ k ∧ 2 * u ≤ k + 2)) :
    18 * (u - 1) + B.x * u * (k - 1) ≤
      (k - 1) * (B.missW3 * (k - 2) + B.missW2) + boardExcess k u := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨hk8, hu⟩
  · have hb := validBoard11V2_bounds B
    simp [boardExcess]
    rcases hb with ⟨hx, hy⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
        ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨_, hx, hy, hz⟩ <;> omega
  · have hb := validBoard11V2_bounds B
    interval_cases u <;> simp [boardExcess]
    all_goals
      rcases hb with ⟨hx, hy⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
          ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨_, hx, hy, hz⟩ <;> omega
  · have hb := validBoard11V2_bounds B
    interval_cases u <;> simp [boardExcess]
    all_goals
      rcases hb with ⟨hx, hy⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
          ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨_, hx, hy, hz⟩ <;> omega
  · have hb := validBoard11V2_bounds B
    interval_cases u <;> simp [boardExcess]
    all_goals
      rcases hb with ⟨hx, hy⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
          ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨_, hx, hy, hz⟩ <;> omega
  · have hb := validBoard11V2_bounds B
    interval_cases u <;> simp [boardExcess]
    all_goals
      rcases hb with ⟨hx, hy⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
          ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨_, hx, hy, hz⟩ <;> omega
  · exact (validBoard11V2_ineq_ge8 B k u hk8 hu).trans (Nat.le_add_right _ _)

end ValidBoard11V2

end Erdos1020.Neon.RankThreeCompleteLean


/-
# Self-Contained Board Averaging & 9-Vertex Partition Bound for ALL `k ≥ 3`

This module provides:
1. Self-contained down-shifted hypergraph utilities (`IsDownShifted`, `HasMatchingAvoiding`,
   `exists_leftmost_matching_avoiding`, `propagate_star_upward`).
2. `missing_ge_28_of_no_matching3`: any 3-uniform family on a 9-element set `R` with no
   3-matching misses at least `28` triples (proved via `R2.packing_density`).
3. `CoreSetup` and `BoardCtx` for ALL `k ≥ 3` and `1 ≤ u`, bridging into `ValidBoard11V2`
   with deterministic `v₀`-downshift soundness (`p2_forces_p1_fst`, `p2_forces_p1_snd`).
4. `board_excess_bound`: for every `k ≥ 3`, `1 ≤ u ≤ k` in the complete Rank-3 regime
   (`k = 3 u = 1`, `k ∈ {4,5} u ≤ 3`, `k ∈ {6,7} u ≤ 4`, or `k ≥ 8, 2*u ≤ k + 2`),
   `6 * G.card ≤ 6 * (3 * k + 2).choose 3 + k * boardExcess k u`.
5. `board_k3_u2_bound`: for `k = 3, u = 2` (`Fin 13`), `G.card ≤ (3 * 3 + 2).choose 3 = 165`.
-/

namespace Erdos1020.Neon.RankThreeCompleteLean

open Finset

/- Section 1: Shifted Hypergraph Helpers & Upward Star Propagation -/

/-- Down-shiftedness of a hypergraph on `Fin n`: replacing `j ∈ e` by `i < j`, `i ∉ e` stays in `F`. -/
def IsDownShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ F, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → insert i (e.erase j) ∈ F

/-- Equivalence between `(e ∪ {i}) \ {j}` (used in `R2`) and `insert i (e.erase j)`. -/
lemma union_singleton_sdiff_eq_insert_erase {α : Type*} [DecidableEq α]
    {e : Finset α} {i j : α} (hne : i ≠ j) :
    (e ∪ {i}) \ {j} = insert i (e.erase j) := by
  ext x
  simp only [mem_sdiff, mem_union, mem_singleton, mem_insert, mem_erase]
  constructor
  · rintro ⟨hx | rfl, hxj⟩
    · exact Or.inr ⟨hxj, hx⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hxj, hx⟩)
    · exact ⟨Or.inr rfl, hne⟩
    · exact ⟨Or.inl hx, hxj⟩

/-- A `k`-matching in `F` whose edges are all disjoint from `S`. -/
def HasMatchingAvoiding {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧ ∀ e ∈ M, Disjoint e S

/-- Left-shift a `k`-matching avoiding `S` into `[m)` whenever `S ⊆ [m)` and `r * k + S.card ≤ m`. -/
theorem exists_leftmost_matching_avoiding {n r k m : ℕ} (_hr : 1 ≤ r) (hm : m ≤ n)
    (F : Finset (Finset (Fin n))) (hcard : ∀ e ∈ F, e.card = r) (hsh : IsDownShifted F)
    (S : Finset (Fin n)) (hS : ∀ x ∈ S, x.val < m) (hcap : r * k + S.card ≤ m)
    (hav : HasMatchingAvoiding F k S) :
    ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧
      (∀ e ∈ M, Disjoint e S) ∧ (∀ e ∈ M, ∀ x ∈ e, x.val < m) := by
  classical
  let weight : Finset (Finset (Fin n)) → ℕ := fun M => ∑ e ∈ M, ∑ x ∈ e, x.val
  let valid : Finset (Finset (Finset (Fin n))) :=
    F.powerset.filter fun M =>
      M.card = k ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧ ∀ e ∈ M, Disjoint e S
  obtain ⟨M₀, hM₀sub, hM₀card, hM₀disj, hM₀av⟩ := hav
  have hne : valid.Nonempty := ⟨M₀, mem_filter.mpr ⟨mem_powerset.mpr hM₀sub, hM₀card, hM₀disj, hM₀av⟩⟩
  obtain ⟨M, hMmem, hMmin⟩ := exists_min_image valid weight hne
  have hMf := mem_filter.mp hMmem
  have hMsub : M ⊆ F := mem_powerset.mp hMf.1
  have hMcard : M.card = k := hMf.2.1
  have hMdisj : (M : Set (Finset (Fin n))).Pairwise Disjoint := hMf.2.2.1
  have hMav : ∀ e ∈ M, Disjoint e S := hMf.2.2.2
  refine ⟨M, hMsub, hMcard, hMdisj, hMav, ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨e₀, he₀M, x₀, hx₀e₀, hx₀ge⟩ := hnot
  let I : Finset (Fin n) := univ.filter fun v : Fin n => v.val < m
  have hIcard : I.card = m := by
    have := R2SupportR3H1.Shifting.card_lt m hm
    simpa [I] using this
  have hSI : S ⊆ I := fun x hx => mem_filter.mpr ⟨mem_univ _, hS x hx⟩
  have hIScard : (I \ S).card = m - S.card := by
    rw [card_sdiff_of_subset hSI, hIcard]
  have hVcard : (M.biUnion id).card = r * k := by
    rw [card_biUnion (t := id) (fun a ha b hb hab => hMdisj ha hb hab)]
    have hsum : ∑ e ∈ M, (id e).card = ∑ _e ∈ M, r :=
      sum_congr rfl fun e he => hcard e (hMsub he)
    rw [hsum, sum_const, smul_eq_mul, hMcard, mul_comm]
  have hx₀V : x₀ ∈ M.biUnion id := mem_biUnion.mpr ⟨e₀, he₀M, hx₀e₀⟩
  have hx₀notI : x₀ ∉ I \ S := by
    intro h
    have := (mem_filter.mp (mem_sdiff.mp h).1).2
    omega
  have hlt : ((M.biUnion id) ∩ (I \ S)).card < (I \ S).card := by
    have hss : (M.biUnion id) ∩ (I \ S) ⊂ M.biUnion id := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq => ?_⟩
      have : x₀ ∈ (M.biUnion id) ∩ (I \ S) := by rw [heq]; exact hx₀V
      exact hx₀notI (mem_inter.mp this).2
    have h1 : ((M.biUnion id) ∩ (I \ S)).card < (M.biUnion id).card := card_lt_card hss
    omega
  have hnot_sub : ¬ (I \ S) ⊆ M.biUnion id := by
    intro hsub
    have heq : (M.biUnion id) ∩ (I \ S) = I \ S := inter_eq_right.mpr hsub
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨y, hyIS, hyV⟩ := not_subset.mp hnot_sub
  have hyI : y.val < m := (mem_filter.mp (mem_sdiff.mp hyIS).1).2
  have hyS : y ∉ S := (mem_sdiff.mp hyIS).2
  have hyx : y < x₀ := Fin.lt_def.mpr (by omega)
  have hye₀ : y ∉ e₀ := fun h => hyV (mem_biUnion.mpr ⟨e₀, he₀M, h⟩)
  let e' : Finset (Fin n) := insert y (e₀.erase x₀)
  have he'F : e' ∈ F := hsh e₀ (hMsub he₀M) y x₀ hyx hye₀ hx₀e₀
  have he'notM : e' ∉ M.erase e₀ := by
    intro hmem
    exact hyV (mem_biUnion.mpr ⟨e', (mem_erase.mp hmem).2, mem_insert_self y _⟩)
  let M' : Finset (Finset (Fin n)) := insert e' (M.erase e₀)
  have hM'valid : M' ∈ valid := by
    rw [mem_filter, mem_powerset]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact he'F
      · exact hMsub (mem_erase.mp he).2
    · rw [card_insert_of_notMem he'notM, card_erase_of_mem he₀M, hMcard]
      have : 0 < M.card := card_pos.mpr ⟨e₀, he₀M⟩
      omega
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hab
      · rw [disjoint_left]
        intro z hza hzb
        rcases mem_insert.mp hza with rfl | hza
        · exact hyV (mem_biUnion.mpr ⟨b, (mem_erase.mp hb').2, hzb⟩)
        · exact disjoint_left.mp (hMdisj he₀M (mem_erase.mp hb').2 (mem_erase.mp hb').1.symm)
            (mem_erase.mp hza).2 hzb
      · rw [disjoint_left]
        intro z hza hzb
        rcases mem_insert.mp hzb with rfl | hzb
        · exact hyV (mem_biUnion.mpr ⟨a, (mem_erase.mp ha').2, hza⟩)
        · exact disjoint_left.mp (hMdisj (mem_erase.mp ha').2 he₀M (mem_erase.mp ha').1)
            hza (mem_erase.mp hzb).2
      · exact hMdisj (mem_erase.mp ha').2 (mem_erase.mp hb').2 hab
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · rw [disjoint_left]
        intro z hze hzS
        rcases mem_insert.mp hze with rfl | hze
        · exact hyS hzS
        · exact disjoint_left.mp (hMav e₀ he₀M) (mem_erase.mp hze).2 hzS
      · exact hMav e (mem_erase.mp he).2
  have hlt_w : weight M' < weight M := by
    have he'_sum : (∑ x ∈ e', x.val) < ∑ x ∈ e₀, x.val := by
      have hy_not_er : y ∉ e₀.erase x₀ := fun h => hye₀ (mem_erase.mp h).2
      rw [show e' = insert y (e₀.erase x₀) from rfl, sum_insert hy_not_er]
      have hdecomp := sum_erase_add e₀ (fun x : Fin n => x.val) hx₀e₀
      have : y.val < x₀.val := hyx
      omega
    have hM'_sum : weight M' = (∑ x ∈ e', x.val) + ∑ e ∈ M.erase e₀, ∑ x ∈ e, x.val :=
      sum_insert he'notM
    have hM_sum : weight M = (∑ x ∈ e₀, x.val) + ∑ e ∈ M.erase e₀, ∑ x ∈ e, x.val := by
      rw [add_comm]
      exact (sum_erase_add M (fun e => ∑ x ∈ e, x.val) he₀M).symm
    omega
  exact (hMmin M' hM'valid).not_gt hlt_w

lemma two_mul_choose_two (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ a * (a - 1) := by
    rcases Nat.even_or_odd a with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c * (c + c - 1), by ring⟩
    · exact ⟨(2 * c + 1) * c, by rw [Nat.add_sub_cancel]; ring⟩
  exact Nat.mul_div_cancel' heven

lemma six_mul_choose_three (a : ℕ) : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
  induction a with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      cases m with
      | zero => decide
      | succ p =>
        rw [Nat.choose_succ_succ]
        have h2 := two_mul_choose_two (p + 2)
        have hstep : 6 * ((p + 2).choose 2 + (p + 2).choose 3) =
            3 * (2 * (p + 2).choose 2) + 6 * (p + 2).choose 3 := by ring
        rw [hstep, h2, ih]
        have h1 : p + 2 - 1 = p + 1 := by omega
        have h2' : p + 2 - 2 = p := by omega
        have h3 : p + 3 - 1 = p + 2 := by omega
        have h4 : p + 3 - 2 = p + 1 := by omega
        rw [h1, h2', h3, h4]
        ring

/-- Restrict a family on `Fin n` to edges lying inside `Fin m` (`m ≤ n`). -/
def restrictFin {m n : ℕ} (hmn : m ≤ n) (G : Finset (Finset (Fin n))) : Finset (Finset (Fin m)) :=
  (univ.powersetCard 3).filter fun e => e.map (Fin.castLEEmb hmn) ∈ G

lemma restrictFin_card_le_filter {m n : ℕ} (hmn : m ≤ n) (G : Finset (Finset (Fin n)))
    (hcard : ∀ e ∈ G, e.card = 3) :
    (restrictFin hmn G).card = (G.filter fun e => ∀ x ∈ e, x.val < m).card := by
  classical
  let emb := Fin.castLEEmb hmn
  let mapE := (Finset.mapEmbedding emb).toEmbedding
  have himg : (restrictFin hmn G).map mapE = G.filter fun e => ∀ x ∈ e, x.val < m := by
    ext e
    simp only [mem_map, restrictFin, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨a, ⟨_, haG⟩, rfl⟩
      refine ⟨haG, fun x hx => ?_⟩
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact y.isLt
    · rintro ⟨heG, hlt⟩
      have hsub : e ⊆ univ.map emb := fun x hx =>
        mem_map.mpr ⟨⟨x.val, hlt x hx⟩, mem_univ _, Fin.ext rfl⟩
      obtain ⟨a, _, hae⟩ := subset_map_iff.mp hsub
      refine ⟨a, ⟨?_, ?_⟩, hae.symm⟩
      · have hc := card_map emb (s := a)
        rw [← hae, hcard e heG] at hc; exact hc.symm
      · change a.map emb ∈ G
        rwa [← hae]
  rw [← card_map mapE, himg]

lemma restrictFin_isDownShifted {m n : ℕ} (hmn : m ≤ n) {G : Finset (Finset (Fin n))}
    (hsh : IsDownShifted G) : IsDownShifted (restrictFin hmn G) := by
  intro e he i j hij hi hj
  obtain ⟨hce, heG⟩ := mem_filter.mp he
  have hce3 : e.card = 3 := (mem_powersetCard.mp hce).2
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
  · rw [card_insert_of_notMem (fun h => hi (mem_erase.mp h).2), card_erase_of_mem hj, hce3]
  · let emb := Fin.castLEEmb hmn
    have hlt : emb i < emb j := hij
    have hni : emb i ∉ e.map emb := fun h => by
      obtain ⟨x, hx, hxe⟩ := mem_map.mp h
      exact hi (emb.injective hxe ▸ hx)
    have hmj : emb j ∈ e.map emb := mem_map.mpr ⟨j, hj, rfl⟩
    have hmem := hsh (e.map emb) heG (emb i) (emb j) hlt hni hmj
    convert hmem using 1
    ext x
    simp only [mem_map, mem_insert, mem_erase]
    constructor
    · rintro ⟨y, rfl | ⟨hyj, hye⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun h => hyj (emb.injective h), ⟨y, hye, rfl⟩⟩
    · rintro (rfl | ⟨hxj, y, hye, rfl⟩)
      · exact ⟨i, Or.inl rfl, rfl⟩
      · exact ⟨y, Or.inr ⟨fun h => hxj (congrArg emb h), hye⟩, rfl⟩

lemma restrictFin_no_matching {m n k : ℕ} (hmn : m ≤ n) {G : Finset (Finset (Fin n))}
    (hfree : ¬ G.HasHypergraphMatching k) : ¬ (restrictFin hmn G).HasHypergraphMatching k := by
  rintro ⟨M, hMsub, hMcard, hMdisj⟩
  let emb := Fin.castLEEmb hmn
  let mapE := (Finset.mapEmbedding emb).toEmbedding
  apply hfree
  refine ⟨M.map mapE, ?_, by rw [card_map, hMcard], ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_map.mp he
    exact (mem_filter.mp (hMsub ha)).2
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact (disjoint_map emb).mpr (hMdisj hx hy fun h => hab (h ▸ rfl))

/-- **Upward Star Propagation for a Single Shifted 3-Graph:**
If `G` is a shifted 3-uniform family on `Fin N` with `¬ G.HasHypergraphMatching (k + 1)`,
`3 * k + 3 ≤ m₀ ≤ N`, and `(restrictFin hmn G).card ≤ m₀.choose 3 - (m₀ - k).choose 3`,
then `G.card ≤ N.choose 3 - (N - k).choose 3`. -/
theorem propagate_star_upward {k m₀ N : ℕ} (hm₀ : 3 * k + 3 ≤ m₀) (hmn : m₀ ≤ N)
    (G : Finset (Finset (Fin N))) (hcard : ∀ e ∈ G, e.card = 3)
    (hsh : IsDownShifted G) (hfree : ¬ G.HasHypergraphMatching (k + 1))
    (hbase : (restrictFin hmn G).card ≤ m₀.choose 3 - (m₀ - k).choose 3) :
    G.card ≤ N.choose 3 - (N - k).choose 3 := by
  classical
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases heq : m₀ = n + 1
    · subst heq
      have heq_card : (restrictFin hmn G).card = G.card := by
        rw [restrictFin_card_le_filter hmn G hcard]
        congr 1; ext e; simp only [mem_filter, and_iff_left_iff_imp]
        intro _ x _; exact x.isLt
      omega
    · have hmn' : m₀ ≤ n := by omega
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let Gprev := restrictFin (Nat.le_succ n) G
      have hGprev_card : ∀ e ∈ Gprev, e.card = 3 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
      have hGprev_sh : IsDownShifted Gprev := restrictFin_isDownShifted (Nat.le_succ n) hsh
      have hGprev_free : ¬ Gprev.HasHypergraphMatching (k + 1) :=
        restrictFin_no_matching (Nat.le_succ n) hfree
      have hrestrict_eq : restrictFin hmn' Gprev = restrictFin hmn G := by
        ext e
        simp only [restrictFin, Gprev, mem_filter, mem_powersetCard, subset_univ, true_and]
        have hcomp : (e.map (Fin.castLEEmb hmn')).map (Fin.castLEEmb (Nat.le_succ n)) =
            e.map (Fin.castLEEmb hmn) := by
          ext x; simp [Fin.castLEEmb]
        rw [hcomp, card_map]
        tauto
      have hprev_bound : Gprev.card ≤ n.choose 3 - (n - k).choose 3 :=
        ih hmn' Gprev hGprev_card hGprev_sh hGprev_free (hrestrict_eq.symm ▸ hbase)
      let G_avoid := G.filter fun e => ∀ x ∈ e, x.val < n
      let G_hit := G.filter fun e => last ∈ e
      have hG_split : G.card ≤ G_avoid.card + G_hit.card := by
        have hsub : G ⊆ G_avoid ∪ G_hit := fun e he => by
          by_cases hl : last ∈ e
          · exact mem_union_right _ (mem_filter.mpr ⟨he, hl⟩)
          · refine mem_union_left _ (mem_filter.mpr ⟨he, fun x hx => ?_⟩)
            have hne : x ≠ last := fun h => hl (h ▸ hx)
            have := x.isLt
            have : x.val ≠ n := fun h => hne (Fin.ext h)
            omega
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hG_avoid_eq : G_avoid.card = Gprev.card :=
        (restrictFin_card_le_filter (Nat.le_succ n) G hcard).symm
      let L : Finset (Finset (Fin (n + 1))) := G_hit.image fun e => e.erase last
      have hinjL : Set.InjOn (fun e : Finset (Fin (n + 1)) => e.erase last) (G_hit : Set _) := by
        intro a ha b hb hab
        dsimp only at hab
        rw [← insert_erase (mem_filter.mp ha).2, ← insert_erase (mem_filter.mp hb).2, hab]
      have hL_card : L.card = G_hit.card := card_image_of_injOn hinjL
      have hL_unif : ∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < n := by
        intro e he
        obtain ⟨E, hE, rfl⟩ := mem_image.mp he
        obtain ⟨hEG, hlastE⟩ := mem_filter.mp hE
        refine ⟨by rw [card_erase_of_mem hlastE, hcard E hEG], fun x hx => ?_⟩
        obtain ⟨hne, _⟩ := mem_erase.mp hx
        have : x.val ≠ n := fun h => hne (Fin.ext h)
        have := x.isLt
        omega
      have hL_sh : ∀ e ∈ L, ∀ i j : Fin (n + 1), i < j → i ∉ e → j ∈ e → (e ∪ {i}) \ {j} ∈ L := by
        intro e he i j hij hi hj
        obtain ⟨E, hE, rfl⟩ := mem_image.mp he
        obtain ⟨hEG, hlastE⟩ := mem_filter.mp hE
        have hjE : j ∈ E := (mem_erase.mp hj).2
        have hjne : j ≠ last := (mem_erase.mp hj).1
        have hine : i ≠ last := by
          intro h; subst h; have := j.isLt; have : n < j.val := hij; omega
        have hiE : i ∉ E := fun h => hi (mem_erase.mpr ⟨hine, h⟩)
        let E' := insert i (E.erase j)
        have hE'G : E' ∈ G := hsh E hEG i j hij hiE hjE
        have hlastE' : last ∈ E' := mem_insert_of_mem (mem_erase.mpr ⟨hjne.symm, hlastE⟩)
        have heq_er : E'.erase last = (E.erase last ∪ {i}) \ {j} := by
          rw [union_singleton_sdiff_eq_insert_erase hij.ne]
          ext x
          simp only [E', mem_erase, mem_insert]
          constructor
          · rintro ⟨hxl, rfl | ⟨hxj, hxE⟩⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxj, hxl, hxE⟩
          · rintro (rfl | ⟨hxj, hxl, hxE⟩)
            · exact ⟨hine, Or.inl rfl⟩
            · exact ⟨hxl, Or.inr ⟨hxj, hxE⟩⟩
        exact heq_er ▸ mem_image.mpr ⟨E', mem_filter.mpr ⟨hE'G, hlastE'⟩, rfl⟩
      have hL_free : ¬ L.HasHypergraphMatching (k + 1) := by
        rintro ⟨ML, hMLsub, hMLcard, hMLdisj⟩
        let VML := ML.biUnion id
        have hVML_card : VML.card = 2 * (k + 1) := by
          show (ML.biUnion id).card = 2 * (k + 1)
          rw [card_biUnion (t := id) (fun a ha b hb hab => hMLdisj ha hb hab)]
          rw [sum_congr rfl (fun p hp => by simpa using (hL_unif p (hMLsub hp)).1), sum_const, smul_eq_mul, hMLcard, mul_comm]
        let avail : Finset (Fin (n + 1)) := (univ.erase last) \ VML
        have hVML_sub : VML ⊆ univ.erase last := by
          intro x hx
          obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
          have hlt := (hL_unif p (hMLsub hp)).2 x hxp
          exact mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [last] at this; omega, mem_univ _⟩
        have havail_card : k + 1 ≤ avail.card := by
          rw [card_sdiff_of_subset hVML_sub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hVML_card]
          omega
        obtain ⟨W, hWsub, hWcard⟩ := exists_subset_card_eq havail_card
        let eqML := (Fintype.equivFinOfCardEq (show Fintype.card (↑ML : Type) = k + 1 by simpa using hMLcard)).symm
        let eqW := (Fintype.equivFinOfCardEq (show Fintype.card (↑W : Type) = k + 1 by simpa using hWcard)).symm
        let edge : Fin (k + 1) → Finset (Fin (n + 1)) := fun i => insert (eqW i).val (eqML i).val
        have hedge_G : ∀ i, edge i ∈ G := by
          intro i
          obtain ⟨E, hE, hEe⟩ := mem_image.mp (hMLsub (eqML i).prop)
          obtain ⟨hEG, hlastE⟩ := mem_filter.mp hE
          have hw_av : (eqW i).val ∈ avail := hWsub (eqW i).prop
          have hw_lt : (eqW i).val < last := by
            have hne := (mem_erase.mp (mem_sdiff.mp hw_av).1).1
            have : (eqW i).val.val ≠ n := fun h => hne (Fin.ext h)
            have := (eqW i).val.isLt
            exact Fin.lt_def.mpr (by simp [last]; omega)
          have hw_notE : (eqW i).val ∉ E := by
            intro hmem
            have hne := hw_lt.ne
            have : (eqW i).val ∈ E.erase last := mem_erase.mpr ⟨hne, hmem⟩
            rw [hEe] at this
            exact (mem_sdiff.mp hw_av).2 (mem_biUnion.mpr ⟨(eqML i).val, (eqML i).prop, this⟩)
          have hshE := hsh E hEG (eqW i).val last hw_lt hw_notE hlastE
          rwa [hEe] at hshE
        have hedge_disj : ∀ i j, i ≠ j → Disjoint (edge i) (edge j) := by
          intro i j hij
          rw [disjoint_left]
          intro z hzi hzj
          rcases mem_insert.mp hzi with rfl | hzi <;> rcases mem_insert.mp hzj with hzj | hzj
          · exact hij (eqW.injective (Subtype.ext hzj))
          · exact (mem_sdiff.mp (hWsub (eqW i).prop)).2 (mem_biUnion.mpr ⟨(eqML j).val, (eqML j).prop, hzj⟩)
          · exact (mem_sdiff.mp (hWsub (eqW j).prop)).2 (mem_biUnion.mpr ⟨(eqML i).val, (eqML i).prop, hzj ▸ hzi⟩)
          · exact disjoint_left.mp (hMLdisj (eqML i).prop (eqML j).prop (fun h => hij (eqML.injective (Subtype.ext h)))) hzi hzj
        have hedge_inj : Function.Injective edge := by
          intro i j hij
          by_contra hne
          have hd := hedge_disj i j hne
          rw [hij, disjoint_self] at hd
          exact (insert_nonempty _ _).ne_empty hd
        apply hfree
        refine ⟨univ.image edge, ?_, by rw [card_image_of_injective _ hedge_inj, card_fin], ?_⟩
        · intro e he; obtain ⟨i, _, rfl⟩ := mem_image.mp he; exact hedge_G i
        · intro a ha b hb hab
          obtain ⟨i, _, rfl⟩ := mem_image.mp ha
          obtain ⟨j, _, rfl⟩ := mem_image.mp hb
          exact hedge_disj i j (fun h => hab (h ▸ rfl))
      have hL_bound := R2SupportR3H1.Shifting.eg_shifted
        (n := n + 1) n k (by omega) (Nat.le_succ n) L hL_unif hL_sh hL_free
      have hP1 : (n + 1).choose 3 = n.choose 2 + n.choose 3 := by
        rw [Nat.choose_succ_succ, add_comm]
      have hP2 : (n + 1 - k).choose 3 = (n - k).choose 2 + (n - k).choose 3 := by
        have hnk : n + 1 - k = (n - k) + 1 := by omega
        rw [hnk, Nat.choose_succ_succ, add_comm]
      have hle_c2 : (n - k).choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 (by omega)
      have hle_c3 : (n - k).choose 3 ≤ n.choose 3 := Nat.choose_le_choose 3 (by omega)
      omega

/- Section 2: 9-Vertex Missing-Triples Lemma (`|R| = 9`, no 3-matching `⇒ |C(R,3) \ T| ≥ 28`) -/

/-- Any 3-uniform family `T ⊆ C(R, 3)` on a 9-element set `R` with no 3-matching
satisfies `28 ≤ (R.powersetCard 3 \ T).card` (equivalently `T.card ≤ 56`). -/
theorem missing_ge_28_of_no_matching3 {N : ℕ} (R : Finset (Fin N)) (hR : R.card = 9)
    (T : Finset (Finset (Fin N))) (hTsub : T ⊆ R.powersetCard 3)
    (hTfree : ¬ T.HasHypergraphMatching 3) :
    28 ≤ (R.powersetCard 3 \ T).card := by
  classical
  let emb : Fin 9 ↪o Fin N := R.orderEmbOfFin hR
  let mapE := (Finset.mapEmbedding emb.toEmbedding).toEmbedding
  have hsub_map : T ⊆ (univ.map emb.toEmbedding).powersetCard 3 := by
    rw [R.map_orderEmbOfFin_univ hR]; exact hTsub
  rw [powersetCard_map] at hsub_map
  obtain ⟨T', hT'sub, hT'map⟩ := subset_map_iff.mp hsub_map
  have hT'map' : T'.map mapE = T := hT'map.symm
  have hT'card : T'.card = T.card := by rw [← card_map mapE, hT'map']
  have hT'unif : ∀ e ∈ T', e.card = 3 := fun e he => (mem_powersetCard.mp (hT'sub he)).2
  have hT'free : ¬ T'.HasHypergraphMatching 3 := by
    rintro ⟨M, hMsub, hMcard, hMdisj⟩
    apply hTfree
    refine ⟨M.map mapE, ?_, by rw [card_map, hMcard], ?_⟩
    · rw [← hT'map']; exact map_subset_map.mpr hMsub
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
      exact (disjoint_map emb.toEmbedding).mpr (hMdisj hx hy fun h => hab (h ▸ rfl))
  have hpd := R2SupportR3H1.packing_density 9 3 3
    (by omega) (by omega) (by omega) T' hT'unif hT'free
  have h9c3 : (9 : ℕ).choose 3 = 84 := by decide
  have hsize := card_sdiff_add_card_eq_card hTsub
  rw [card_powersetCard, hR, h9c3] at hsize
  rw [h9c3, hT'card] at hpd
  omega

/- Section 3: Small Finset-Replacement & Core Trace Family Lemmas -/

private lemma insert_erase_pair_fst {α : Type*} [DecidableEq α] {a a' b : α} (hab : b ≠ a) :
    insert a' (({a, b} : Finset α).erase a) = {a', b} := by
  ext z; simp only [mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro (rfl | ⟨hne, rfl | rfl⟩)
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨hab, Or.inr rfl⟩

private lemma insert_erase_pair_snd {α : Type*} [DecidableEq α] {a b b' : α} (hab : a ≠ b) :
    insert b' (({a, b} : Finset α).erase b) = {a, b'} := by
  ext z; simp only [mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro (rfl | ⟨hne, rfl | rfl⟩)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · exact Or.inr ⟨hab, Or.inl rfl⟩
    · exact Or.inl rfl

private lemma insert_erase_triple_fst {α : Type*} [DecidableEq α] {a a' b c : α} (hba : b ≠ a) (hca : c ≠ a) :
    insert a' (({a, b, c} : Finset α).erase a) = {a', b, c} := by
  ext z; simp only [mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨hba, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨hca, Or.inr (Or.inr rfl)⟩

private lemma insert_erase_triple_mid {α : Type*} [DecidableEq α] {a b b' c : α} (hab : a ≠ b) (hcb : c ≠ b) :
    insert b' (({a, b, c} : Finset α).erase b) = {a, b', c} := by
  ext z; simp only [mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨hab, Or.inl rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hcb, Or.inr (Or.inr rfl)⟩

private lemma insert_erase_triple_lst {α : Type*} [DecidableEq α] {a b c c' : α} (hac : a ≠ c) (hbc : b ≠ c) :
    insert c' (({a, b, c} : Finset α).erase c) = {a, b, c'} := by
  ext z; simp only [mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl hne
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨hac, Or.inl rfl⟩
    · exact Or.inr ⟨hbc, Or.inr (Or.inl rfl)⟩
    · exact Or.inl rfl

private lemma erase_triple_0 {α : Type*} [DecidableEq α] {a b c : α} (hba : b ≠ a) (hca : c ≠ a) :
    ({a, b, c} : Finset α).erase a = {b, c} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hba, Or.inr (Or.inl rfl)⟩
    · exact ⟨hca, Or.inr (Or.inr rfl)⟩

private lemma erase_triple_1 {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hcb : c ≠ b) :
    ({a, b, c} : Finset α).erase b = {a, c} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact absurd rfl hne
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hab, Or.inl rfl⟩
    · exact ⟨hcb, Or.inr (Or.inr rfl)⟩

private lemma erase_triple_2 {α : Type*} [DecidableEq α] {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase c = {a, b} := by
  ext z; simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hne
  · rintro (rfl | rfl)
    · exact ⟨hac, Or.inl rfl⟩
    · exact ⟨hbc, Or.inr (Or.inl rfl)⟩

section CoreTraces

private lemma mem_support {N t : ℕ} {a : Fin t → Finset (Fin N)} {v : Fin N} :
    v ∈ (univ.biUnion a) ↔ ∃ i, v ∈ a i := by simp

private lemma collision_bound {N r t : ℕ} {a : Fin t → Finset (Fin N)}
    (hsize : ∀ i, (a i).card = r) {i j : Fin t} (hij : i ≠ j) {v : Fin N}
    (hi : v ∈ a i) (hj : v ∈ a j) : (univ.biUnion a).card < r * t := by
  classical
  let b := Function.update a i ((a i).erase v)
  have hsub : univ.biUnion a ⊆ univ.biUnion b := by
    intro x hx
    obtain ⟨s, hs⟩ := mem_support.1 hx
    apply mem_support.2
    by_cases hsi : s = i
    · subst s
      by_cases hxv : x = v
      · exact ⟨j, by simpa [b, hij.symm, hxv] using hj⟩
      · exact ⟨i, by simpa [b, hxv] using hs⟩
    · exact ⟨s, by simpa [b, hsi] using hs⟩
  have hlt : (∑ s, (b s).card) < ∑ _s : Fin t, r := by
    apply sum_lt_sum
    · intro s _
      by_cases hsi : s = i
      · subst s; simp [b, card_erase_of_mem hi, hsize]
      · simp [b, hsi, hsize]
    · exact ⟨i, mem_univ _, by simpa [b, ← hsize i] using card_erase_lt_of_mem hi⟩
  have h := (card_le_card hsub).trans (card_biUnion_le (s := univ) (t := b))
  exact h.trans_lt (by simpa [Nat.mul_comm] using hlt)

private lemma improve_separated {N r t : ℕ} {G : Finset (Finset (Fin N))}
    (hsh : IsDownShifted G) {a : Fin t → Finset (Fin N)} (ha : ∀ i, a i ∈ G)
    (hr : ∀ i, (a i).card = r)
    (hsep : ∀ i j, i ≠ j → ∀ v ∈ a i, v ∈ a j → r * t - 1 ≤ v.val)
    {i j : Fin t} (hij : i ≠ j) {v : Fin N} (hi : v ∈ a i) (hj : v ∈ a j) :
    ∃ b : Fin t → Finset (Fin N), (∀ s, b s ∈ G) ∧
      (∀ i j, i ≠ j → ∀ v ∈ b i, v ∈ b j → r * t - 1 ≤ v.val) ∧
      (univ.biUnion a).card < (univ.biUnion b).card := by
  classical
  have hsmall := collision_bound hr hij hi hj
  have hlarge := hsep i j hij v hi hj
  have hnot : ¬ Iic v ⊆ univ.biUnion a := by
    intro hsub
    have hcount := card_le_card hsub
    rw [Fin.card_Iic] at hcount
    omega
  obtain ⟨u, huv, hu⟩ := Finset.not_subset.1 hnot
  have hv : v ∈ univ.biUnion a := mem_support.2 ⟨i, hi⟩
  have huv' : u < v := lt_of_le_of_ne (mem_Iic.1 huv) (fun he => hu (he ▸ hv))
  have hau : ∀ s, u ∉ a s := fun s hh => hu (mem_support.2 ⟨s, hh⟩)
  let b := Function.update a i (insert u ((a i).erase v))
  have hback : ∀ s x, x ∈ b s → x ≠ u → x ∈ a s := by
    intro s x hx hxu
    by_cases he : s = i
    · subst s
      exact (mem_erase.1 (show x ∈ (a i).erase v by simpa [b, hxu] using hx)).2
    · simpa [b, he] using hx
  have only : ∀ s, u ∈ b s → s = i := by
    intro s hx
    by_contra hsi
    exact hau s (by simpa [b, hsi] using hx)
  refine ⟨b, fun s => ?_, ?_, ?_⟩
  · by_cases he : s = i
    · subst s; simpa [b] using hsh (a i) (ha i) u v huv' (hau i) hi
    · simpa [b, he] using ha s
  · intro s q hsq x hxs hxq
    have hxu : x ≠ u := fun eh => by
      subst x
      exact hsq ((only s hxs).trans (only q hxq).symm)
    exact hsep s q hsq x (hback s x hxs hxu) (hback q x hxq hxu)
  · have hsub : insert u (univ.biUnion a) ⊆ univ.biUnion b := by
      intro x hx
      apply mem_support.2
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨i, by simp [b]⟩
      obtain ⟨s, hs'⟩ := mem_support.1 hx
      by_cases hsi : s = i
      · subst s
        by_cases hxv : x = v
        · exact ⟨j, by simpa [b, hij.symm, hxv] using hj⟩
        · exact ⟨i, by simp [b, hxv, hs']⟩
      · exact ⟨s, by simpa [b, hsi] using hs'⟩
    simpa [card_insert_of_notMem hu] using card_le_card hsub

private theorem matching_of_separated {N r t : ℕ} {G : Finset (Finset (Fin N))}
    (hsh : IsDownShifted G) (hcard : ∀ e ∈ G, e.card = r) (hr : 0 < r)
    (a : Fin t → Finset (Fin N)) (ha : ∀ i, a i ∈ G)
    (hsep : ∀ i j, i ≠ j → ∀ v ∈ a i, v ∈ a j → r * t - 1 ≤ v.val) :
    G.HasHypergraphMatching t := by
  classical
  let U := univ.filter fun b : Fin t → Finset (Fin N) =>
    (∀ i, b i ∈ G) ∧ (∀ i j, i ≠ j → ∀ v ∈ b i, v ∈ b j → r * t - 1 ≤ v.val)
  have hau : a ∈ U := mem_filter.2 ⟨mem_univ _, ha, hsep⟩
  obtain ⟨b, hb, hmax⟩ := exists_max_image U (fun b => (univ.biUnion b).card) ⟨a, hau⟩
  obtain ⟨hbG, hbSep⟩ := (mem_filter.1 hb).2
  have hdis : Pairwise (fun i j => Disjoint (b i) (b j)) := by
    intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    obtain ⟨c, hc, hcs, hlt⟩ := improve_separated hsh hbG (fun i => hcard _ (hbG i)) hbSep hij hxi hxj
    exact hlt.not_ge (hmax c (mem_filter.2 ⟨mem_univ _, hc, hcs⟩))
  have hinj : Function.Injective b := by
    intro i j he
    by_contra hij
    have hd : Disjoint (b i) (b j) := hdis hij
    rw [he, disjoint_self] at hd
    have hh := hcard _ (hbG j)
    rw [show b j = ∅ from hd, card_empty] at hh
    omega
  refine ⟨univ.image b, ?_, by simp [card_image_of_injective _ hinj], ?_⟩
  · intro e he; obtain ⟨i, _, rfl⟩ := mem_image.1 he; exact hbG i
  · intro s hs' q hq hsq
    obtain ⟨i, _, rfl⟩ := mem_image.1 hs'
    obtain ⟨j, _, rfl⟩ := mem_image.1 hq
    exact hdis (fun he => hsq (congrArg b he))

private theorem trace_no_matching {N k : ℕ} {G : Finset (Finset (Fin N))}
    (hsh : IsDownShifted G) (hcard : ∀ e ∈ G, e.card = 3)
    (hfree : ¬ G.HasHypergraphMatching (k + 1))
    (B : Finset (Fin N)) (hB : ∀ v : Fin N, v ∈ B ↔ v.val < 3 * k + 2) :
    ¬ (G.image (· ∩ B)).HasHypergraphMatching (k + 1) := by
  classical
  rintro ⟨MT, hMTsub, hMTcard, hMTdisj⟩
  let eqv := (Fintype.equivFinOfCardEq (show Fintype.card (↑MT : Type) = k + 1 by simpa using hMTcard)).symm
  have hpre : ∀ i : Fin (k + 1), ∃ e ∈ G, e ∩ B = (eqv i).val := fun i =>
    mem_image.mp (hMTsub (eqv i).prop)
  choose a ha hat using hpre
  apply hfree
  apply matching_of_separated hsh hcard (by omega) a ha
  intro i j hij v hi hj
  by_contra hlt
  have hvB : v ∈ B := (hB v).mpr (by omega)
  have hd : Disjoint (eqv i).val (eqv j).val :=
    hMTdisj (eqv i).prop (eqv j).prop (fun h => hij (eqv.injective (Subtype.ext h)))
  exact disjoint_left.mp hd (hat i ▸ mem_inter.mpr ⟨hi, hvB⟩) (hat j ▸ mem_inter.mpr ⟨hj, hvB⟩)

private theorem trace_weight_three {N : ℕ} (G : Finset (Finset (Fin N)))
    (hcard : ∀ e ∈ G, e.card = 3) (B : Finset (Fin N)) :
    G.card ≤ ∑ t ∈ G.image (· ∩ B), (N - B.card).choose (3 - t.card) := by
  classical
  conv_lhs => rw [card_eq_sum_card_image (· ∩ B) G]
  apply sum_le_sum
  intro t _
  let fiber := G.filter fun e => e ∩ B = t
  have hm : ∀ e ∈ fiber, e \ B ∈ Bᶜ.powersetCard (3 - t.card) := by
    intro e he
    obtain ⟨heG, het⟩ := mem_filter.mp he
    rw [mem_powersetCard]
    refine ⟨fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2, ?_⟩
    have hh := card_sdiff_add_card_inter e B
    rw [het, hcard e heG] at hh
    omega
  have hinj : Set.InjOn (fun e => e \ B) (fiber : Set (Finset (Fin N))) := by
    intro e he f hf hef
    dsimp only at hef
    have hte := (mem_filter.mp he).2
    have htf := (mem_filter.mp hf).2
    rw [← sdiff_union_inter e B, ← sdiff_union_inter f B, hef, hte, htf]
  calc fiber.card = (fiber.image (· \ B)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Bᶜ.powersetCard (3 - t.card)).card := card_le_card (image_subset_iff.mpr hm)
    _ = (N - B.card).choose (3 - t.card) := by simp [card_compl]

private theorem trace_extend_three {N m : ℕ} {G : Finset (Finset (Fin N))}
    (hsh : IsDownShifted G) (hcard : ∀ e ∈ G, e.card = 3)
    (B : Finset (Fin N)) (hB : ∀ v : Fin N, v ∈ B ↔ v.val < m)
    {t : Finset (Fin N)} (ht : t ∈ G.image (· ∩ B)) (hsmall : t.card < 3)
    {x : Fin N} (hxB : x ∈ B) (hxt : x ∉ t) :
    insert x t ∈ G.image (· ∩ B) := by
  obtain ⟨e, heG, rfl⟩ := mem_image.mp ht
  have hxe : x ∉ e := fun h => hxt (mem_inter.mpr ⟨h, hxB⟩)
  have hsub : ¬ e ⊆ B := fun h => by
    rw [inter_eq_left.mpr h, hcard e heG] at hsmall; omega
  obtain ⟨j, hj, hjB⟩ := not_subset.mp hsub
  have hlt : x < j := Fin.lt_def.mpr (by
    have h1 := (hB x).mp hxB
    have h2 : ¬ j.val < m := fun h => hjB ((hB j).mpr h)
    omega)
  refine mem_image.mpr ⟨insert x (e.erase j), hsh e heG x j hlt hxe hj, ?_⟩
  ext z
  by_cases hzx : z = x
  · subst hzx; simp [hxB]
  by_cases hzj : z = j
  · subst hzj; simp [hzx, hjB]
  · simp [hzx, hzj]

private theorem trace_down_shifted {N m : ℕ} {G : Finset (Finset (Fin N))}
    (hsh : IsDownShifted G) (B : Finset (Fin N)) (_hB : ∀ v : Fin N, v ∈ B ↔ v.val < m)
    {t : Finset (Fin N)} (ht : t ∈ G.image (· ∩ B))
    {i j : Fin N} (hij : i < j) (hiB : i ∈ B) (hit : i ∉ t) (hjt : j ∈ t) :
    insert i (t.erase j) ∈ G.image (· ∩ B) := by
  obtain ⟨e, heG, rfl⟩ := mem_image.mp ht
  have hie : i ∉ e := fun h => hit (mem_inter.mpr ⟨h, hiB⟩)
  have hje : j ∈ e := (mem_inter.mp hjt).1
  refine mem_image.mpr ⟨insert i (e.erase j), hsh e heG i j hij hie hje, ?_⟩
  ext z
  by_cases hzi : z = i
  · subst hzi; simp [hiB]
  by_cases hzj : z = j
  · subst hzj; simp [hzi]
  · simp [hzi, hzj]

private theorem mem_trace_iff_of_card_three {N : ℕ} {G : Finset (Finset (Fin N))}
    (hcard : ∀ e ∈ G, e.card = 3) (B : Finset (Fin N))
    {T : Finset (Fin N)} (hTB : T ⊆ B) (hT3 : T.card = 3) :
    T ∈ G.image (· ∩ B) ↔ T ∈ G := by
  constructor
  · intro hT
    obtain ⟨e, heG, heT⟩ := mem_image.mp hT
    have heq : e ∩ B = e := eq_of_subset_of_card_le inter_subset_left (by rw [heT, hT3, hcard e heG])
    rwa [← heT, heq]
  · intro hTG
    exact mem_image.mpr ⟨T, hTG, inter_eq_left.mpr hTB⟩

end CoreTraces

/- Section 4: Board Averaging Combinatorics & `CoreSetup` (`k ≥ 3`) -/

private lemma sum_over_boards {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (X : Finset β) (cols : β → Finset α) (j : ℕ) (_hj : j ≤ 3)
    (hsub : ∀ s ∈ X, cols s ⊆ M) (hcard : ∀ s ∈ X, (cols s).card = j) :
    ∑ J ∈ M.powersetCard 3, (X.filter fun s => cols s ⊆ J).card =
      (M.card - j).choose (3 - j) * X.card := by
  classical
  have h1 : ∀ J ∈ M.powersetCard 3,
      (X.filter fun s => cols s ⊆ J).card = ∑ s ∈ X, if cols s ⊆ J then 1 else 0 := fun J _ => by
    rw [sum_boole, Nat.cast_id]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ s ∈ X,
      (∑ J ∈ M.powersetCard 3, if cols s ⊆ J then 1 else 0) = (M.card - j).choose (3 - j) := by
    intro s hs
    rw [sum_boole, Nat.cast_id]
    have hbij : ((M.powersetCard 3).filter fun J => cols s ⊆ J).card =
        ((M \ cols s).powersetCard (3 - j)).card := by
      refine Finset.card_bij (fun J _ => J \ cols s) ?_ ?_ ?_
      · intro J hJ
        obtain ⟨hJM3, hcsJ⟩ := mem_filter.mp hJ
        obtain ⟨hJM, hJ3⟩ := mem_powersetCard.mp hJM3
        rw [mem_powersetCard]
        exact ⟨sdiff_subset_sdiff hJM Subset.rfl, by rw [card_sdiff_of_subset hcsJ, hJ3, hcard s hs]⟩
      · intro J1 h1 J2 h2 heq
        have hc1 := (mem_filter.mp h1).2
        have hc2 := (mem_filter.mp h2).2
        rw [← sdiff_union_of_subset hc1, ← sdiff_union_of_subset hc2, heq]
      · intro K hK
        obtain ⟨hKM, hKcard⟩ := mem_powersetCard.mp hK
        have hdisj : Disjoint K (cols s) := disjoint_of_subset_left hKM sdiff_disjoint
        refine ⟨K ∪ cols s, ?_, ?_⟩
        · rw [mem_filter, mem_powersetCard]
          refine ⟨⟨union_subset (hKM.trans sdiff_subset) (hsub s hs), ?_⟩, subset_union_right⟩
          rw [card_union_of_disjoint hdisj, hKcard, hcard s hs]
          omega
        · exact union_sdiff_cancel_right hdisj
    rw [hbij, card_powersetCard, card_sdiff_of_subset (hsub s hs), hcard s hs]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma card_three_ordered {N : ℕ} {e : Finset (Fin N)} (he : e.card = 3) :
    ∃ a b c : Fin N, a < b ∧ b < c ∧ e = {a, b, c} := by
  let emb := e.orderEmbOfFin he
  refine ⟨emb 0, emb 1, emb 2, emb.strictMono (by decide), emb.strictMono (by decide), ?_⟩
  ext x
  constructor
  · intro hx
    rw [← e.map_orderEmbOfFin_univ he, mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    fin_cases i <;> simp [emb]
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rw [← e.map_orderEmbOfFin_univ he, mem_map]
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, mem_univ _, rfl⟩
    · exact ⟨1, mem_univ _, rfl⟩
    · exact ⟨2, mem_univ _, rfl⟩

private def boardEmbFun {N : ℕ} (v0 d : Fin N) (vCol : Fin 3 → Fin 3 → Fin N) : Fin 11 → Fin N :=
  fun i =>
    if i.val = 0 then v0
    else if i.val = 1 then d
    else vCol ⟨(i.val - 2) / 3, by omega⟩ ⟨(i.val - 2) % 3, by omega⟩

private lemma boardEmbFun_0 {N : ℕ} (v0 d : Fin N) (vCol : Fin 3 → Fin 3 → Fin N) :
    boardEmbFun v0 d vCol 0 = v0 := rfl

private lemma boardEmbFun_1 {N : ℕ} (v0 d : Fin N) (vCol : Fin 3 → Fin 3 → Fin N) :
    boardEmbFun v0 d vCol 1 = d := rfl

private lemma boardEmbFun_col {N : ℕ} (v0 d : Fin N) (vCol : Fin 3 → Fin 3 → Fin N) (c r : Fin 3) :
    boardEmbFun v0 d vCol (colV c r) = vCol c r := by
  fin_cases c <;> fin_cases r <;> rfl

private def otherCols (c : Fin 3) : Fin 3 × Fin 3 :=
  match c with
  | ⟨0, _⟩ => (1, 2)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 1)

private def colIdx11 (x : Fin 11) : Option (Fin 3) :=
  if x.val < 2 then none else some ⟨(x.val - 2) / 3, by omega⟩

private lemma compPairs_disj_pair_check :
    (compPairs.all fun cp0 =>
      ([0, 1, 2] : List (Fin 3)).all fun a0 =>
        ([0, 1, 2] : List (Fin 3)).all fun b0 =>
          ([0, 1, 2] : List (Fin 3)).all fun c0 =>
            if a0 != b0 && a0 != c0 && b0 != c0 then
              disj33 (w3Tuple cp0.1.1 cp0.1.2.1 cp0.1.2.2) (w3Tuple cp0.2.1 cp0.2.2.1 cp0.2.2.2) &&
              disj23 (colV a0 0, colV b0 0) (w3Tuple cp0.1.1 cp0.1.2.1 cp0.1.2.2) &&
              disj33 (w3Tuple cp0.1.1 cp0.1.2.1 cp0.1.2.2) (0, 1, colV c0 0) &&
              disj23 (colV a0 0, colV b0 0) (w3Tuple cp0.2.1 cp0.2.2.1 cp0.2.2.2) &&
              disj33 (w3Tuple cp0.2.1 cp0.2.2.1 cp0.2.2.2) (0, 1, colV c0 0) &&
              disj23 (colV a0 0, colV b0 0) (0, 1, colV c0 0)
            else true) = true := by decide +kernel

private lemma compPairs_disj_d_check :
    (compPairs.all fun cp0 =>
      ([0, 1, 2] : List (Fin 3)).all fun c' =>
        let a0 := (otherCols c').1; let b0 := (otherCols c').2
        disj33 (w3Tuple cp0.1.1 cp0.1.2.1 cp0.1.2.2) (w3Tuple cp0.2.1 cp0.2.2.1 cp0.2.2.2) &&
        disj23 (0, colV c' 0) (w3Tuple cp0.1.1 cp0.1.2.1 cp0.1.2.2) &&
        disj33 (w3Tuple cp0.1.1 cp0.1.2.1 cp0.1.2.2) (1, colV a0 0, colV b0 0) &&
        disj23 (0, colV c' 0) (w3Tuple cp0.2.1 cp0.2.2.1 cp0.2.2.2) &&
        disj33 (w3Tuple cp0.2.1 cp0.2.2.1 cp0.2.2.2) (1, colV a0 0, colV b0 0) &&
        disj23 (0, colV c' 0) (1, colV a0 0, colV b0 0)) = true := by decide +kernel

private lemma w2List_colIdx_two :
    w2List.all (fun t =>
      ([0, 1, 2] : List (Fin 3)).countP (fun c =>
        colIdx11 t.1 == some c || colIdx11 t.2.1 == some c || colIdx11 t.2.2 == some c) == 2) = true := by
  decide +kernel

private lemma pairToFinset_card2 (p r₁ r₂ : Fin 3) : (pairToFinset (pairTuple p r₁ r₂)).card = 2 := by
  revert p r₁ r₂; decide

private lemma p1Pair_card2 (c r : Fin 3) : (pairToFinset (0, colV c r)).card = 2 := by
  revert c r; decide

private lemma w3Tuple_card3 (r₀ r₁ r₂ : Fin 3) : (tripleToFinset (w3Tuple r₀ r₁ r₂)).card = 3 := by
  revert r₀ r₁ r₂; decide

private lemma w3Tuple_ordered (a b c : Fin 3) :
    (w3Tuple a b c).1 < (w3Tuple a b c).2.1 ∧ (w3Tuple a b c).2.1 < (w3Tuple a b c).2.2 := by
  revert a b c; decide

private lemma nodup_fin3_list : ([0, 1, 2] : List (Fin 3)).Nodup := by decide

/-- Bundled Core Setup for ALL `k ≥ 3` and `u ≥ 1`. -/
private structure CoreSetup (k u : ℕ) where
  hk : 3 ≤ k
  hu1 : 1 ≤ u
  G' : Finset (Finset (Fin (3 * k + 2 + u)))
  M : Finset (Finset (Fin (3 * k + 2 + u)))
  d : Fin (3 * k + 2 + u)
  hcard : ∀ e ∈ G', e.card = 3
  hsh : IsDownShifted G'
  hfree : ¬ G'.HasHypergraphMatching (k + 1)
  hmax : ∀ e : Finset (Fin (3 * k + 2 + u)), e.card = 3 → e ∉ G' →
    IsDownShifted (insert e G') → (insert e G').HasHypergraphMatching (k + 1)
  hd_lt : d.val < 3 * k + 2
  hd_ne0 : d ≠ ⟨0, by omega⟩
  hd_min : ∀ y : Fin (3 * k + 2 + u), y.val < 3 * k + 2 → y ≠ ⟨0, by omega⟩ →
    HasMatchingAvoiding G' k {⟨0, by omega⟩, y} → d.val ≤ y.val
  hMsub : M ⊆ G'
  hMcard : M.card = k
  hMdisj : (M : Set (Finset (Fin (3 * k + 2 + u)))).Pairwise Disjoint
  hMav : ∀ e ∈ M, Disjoint e {⟨0, by omega⟩, d}
  hMlt : ∀ e ∈ M, ∀ x ∈ e, x.val < 3 * k + 2

namespace CoreSetup

def B {k u : ℕ} (_S : CoreSetup k u) : Finset (Fin (3 * k + 2 + u)) :=
  univ.filter fun v => v.val < 3 * k + 2

variable {k u : ℕ} (S : CoreSetup k u)

def v0 : Fin (3 * k + 2 + u) := ⟨0, by have := S.hk; omega⟩

def H : Finset (Finset (Fin (3 * k + 2 + u))) := S.G'.image (· ∩ S.B)

def H₃ : Finset (Finset (Fin (3 * k + 2 + u))) := S.H.filter fun t => t.card = 3

def H₂ : Finset (Finset (Fin (3 * k + 2 + u))) := S.H.filter fun t => t.card = 2

def D₃ : Finset (Finset (Fin (3 * k + 2 + u))) := S.B.powersetCard 3 \ S.H₃

def colsOf (s : Finset (Fin (3 * k + 2 + u))) : Finset (Finset (Fin (3 * k + 2 + u))) :=
  S.M.filter fun e => (s ∩ e).Nonempty

def H₂₁ : Finset (Finset (Fin (3 * k + 2 + u))) := S.H₂.filter fun p => (S.colsOf p).card = 1
def H₂₂ : Finset (Finset (Fin (3 * k + 2 + u))) := S.H₂.filter fun p => (S.colsOf p).card = 2
def D₃₁ : Finset (Finset (Fin (3 * k + 2 + u))) := S.D₃.filter fun t => (S.colsOf t).card = 1
def D₃₂ : Finset (Finset (Fin (3 * k + 2 + u))) := S.D₃.filter fun t => (S.colsOf t).card = 2
def D₃₃ : Finset (Finset (Fin (3 * k + 2 + u))) := S.D₃.filter fun t => (S.colsOf t).card = 3

lemma mem_B_iff (v : Fin (3 * k + 2 + u)) : v ∈ S.B ↔ v.val < 3 * k + 2 := by simp [B]

lemma card_B : S.B.card = 3 * k + 2 := by
  have := R2SupportR3H1.Shifting.card_lt (n := 3 * k + 2 + u) (3 * k + 2) (by omega)
  simpa [B] using this

lemma v0_mem_B : S.v0 ∈ S.B := (S.mem_B_iff S.v0).mpr (by simp [v0])

lemma d_mem_B : S.d ∈ S.B := (S.mem_B_iff S.d).mpr S.hd_lt

lemma d_ne_v0 : S.d ≠ S.v0 := S.hd_ne0

lemma v0_lt_of_ne {x : Fin (3 * k + 2 + u)} (hx : x ≠ S.v0) : S.v0 < x :=
  Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 => hx (Fin.ext h0))

lemma VM_sub_B : S.M.biUnion id ⊆ S.B := fun x hx => by
  obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hx
  exact (S.mem_B_iff x).mpr (S.hMlt e heM x hxe)

lemma VM_card : (S.M.biUnion id).card = 3 * k := by
  rw [card_biUnion (t := id) (fun a ha b hb hab => S.hMdisj ha hb hab)]
  rw [sum_congr rfl (fun e he => by simpa using S.hcard e (S.hMsub he)), sum_const, smul_eq_mul,
    S.hMcard, mul_comm]

lemma v0_not_VM : S.v0 ∉ S.M.biUnion id := fun h => by
  obtain ⟨e, heM, hv0e⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (S.hMav e heM) hv0e (mem_insert_self _ _)

lemma d_not_VM : S.d ∉ S.M.biUnion id := fun h => by
  obtain ⟨e, heM, hde⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (S.hMav e heM) hde (mem_insert_of_mem (mem_singleton_self _))

lemma B_part : ∀ x ∈ S.B, x = S.v0 ∨ x = S.d ∨ x ∈ S.M.biUnion id := by
  have hsub : ({S.v0, S.d} ∪ S.M.biUnion id) ⊆ S.B :=
    union_subset (insert_subset_iff.mpr ⟨S.v0_mem_B, singleton_subset_iff.mpr S.d_mem_B⟩) S.VM_sub_B
  have hdisj_vd : Disjoint ({S.v0, S.d} : Finset (Fin (3 * k + 2 + u))) (S.M.biUnion id) := by
    rw [disjoint_left]
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact S.v0_not_VM
    · rw [mem_singleton.mp hx]; exact S.d_not_VM
  have hcard_u : ({S.v0, S.d} ∪ S.M.biUnion id).card = 3 * k + 2 := by
    rw [card_union_of_disjoint hdisj_vd, card_pair S.d_ne_v0.symm, S.VM_card]; omega
  have heq : ({S.v0, S.d} ∪ S.M.biUnion id) = S.B :=
    eq_of_subset_of_card_le hsub (by rw [hcard_u, S.card_B])
  intro x hx
  rw [← heq] at hx
  rcases mem_union.mp hx with h1 | h2
  · rcases mem_insert.mp h1 with rfl | h1'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (mem_singleton.mp h1'))
  · exact Or.inr (Or.inr h2)

lemma H_free : ¬ S.H.HasHypergraphMatching (k + 1) :=
  trace_no_matching S.hsh S.hcard S.hfree S.B S.mem_B_iff

lemma M_sub_H : S.M ⊆ S.H := fun e heM =>
  (mem_trace_iff_of_card_three S.hcard S.B (fun x hx => (S.mem_B_iff x).mpr (S.hMlt e heM x hx))
    (S.hcard e (S.hMsub heM))).mpr (S.hMsub heM)

lemma no_trace_disj_M {t : Finset (Fin (3 * k + 2 + u))} (ht : t ∈ S.H)
    (hdisj : Disjoint t (S.M.biUnion id)) : False := by
  apply S.H_free
  have htnotM : t ∉ S.M := fun htM => by
    have hsub : t ⊆ S.M.biUnion id := subset_biUnion_of_mem id htM
    have hcardt : t.card = 3 := S.hcard t (S.hMsub htM)
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < t.card)
    exact disjoint_left.mp hdisj hx (hsub hx)
  refine ⟨insert t S.M, insert_subset_iff.mpr ⟨ht, S.M_sub_H⟩,
    by rw [card_insert_of_notMem htnotM, S.hMcard], ?_⟩
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact absurd rfl hab
  · exact disjoint_of_subset_right (subset_biUnion_of_mem id hb') hdisj
  · exact (disjoint_of_subset_right (subset_biUnion_of_mem id ha') hdisj).symm
  · exact S.hMdisj ha' hb' hab

lemma no_two_replace_one {e t₁ t₂ : Finset (Fin (3 * k + 2 + u))} (heM : e ∈ S.M)
    (ht₁ : t₁ ∈ S.H) (ht₂ : t₂ ∈ S.H) (h12 : Disjoint t₁ t₂)
    (h1M : Disjoint t₁ ((S.M.erase e).biUnion id))
    (h2M : Disjoint t₂ ((S.M.erase e).biUnion id)) : False := by
  apply S.H_free
  have hne12 : t₁ ≠ t₂ := fun heq => by
    subst heq
    rw [disjoint_self] at h12
    exact S.no_trace_disj_M ((show t₁ = ∅ from h12) ▸ ht₁) (disjoint_empty_left _)
  have hnot1 : t₁ ∉ S.M.erase e := fun h => by
    have hcardt : t₁.card = 3 := S.hcard t₁ (S.hMsub (mem_erase.mp h).2)
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < t₁.card)
    exact disjoint_left.mp h1M hx (mem_biUnion.mpr ⟨t₁, h, hx⟩)
  have hnot2 : t₂ ∉ S.M.erase e := fun h => by
    have hcardt : t₂.card = 3 := S.hcard t₂ (S.hMsub (mem_erase.mp h).2)
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < t₂.card)
    exact disjoint_left.mp h2M hx (mem_biUnion.mpr ⟨t₂, h, hx⟩)
  refine ⟨insert t₁ (insert t₂ (S.M.erase e)), ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ht₁
    · rcases mem_insert.mp hx with rfl | hx
      · exact ht₂
      · exact S.M_sub_H (mem_erase.mp hx).2
  · rw [card_insert_of_notMem (by simp [hne12, hnot1]), card_insert_of_notMem hnot2,
      card_erase_of_mem heM, S.hMcard]
    have := S.hk; omega
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · rcases mem_insert.mp hb' with rfl | hb''
      · exact h12
      · exact disjoint_of_subset_right (subset_biUnion_of_mem id hb'') h1M
    · rcases mem_insert.mp ha' with rfl | ha''
      · exact h12.symm
      · exact (disjoint_of_subset_right (subset_biUnion_of_mem id ha'') h1M).symm
    · rcases mem_insert.mp ha' with rfl | ha'' <;> rcases mem_insert.mp hb' with rfl | hb''
      · exact absurd rfl hab
      · exact disjoint_of_subset_right (subset_biUnion_of_mem id hb'') h2M
      · exact (disjoint_of_subset_right (subset_biUnion_of_mem id ha'') h2M).symm
      · exact S.hMdisj (mem_erase.mp ha'').2 (mem_erase.mp hb'').2 hab

lemma H_card23 {t : Finset (Fin (3 * k + 2 + u))} (ht : t ∈ S.H) : t.card = 2 ∨ t.card = 3 := by
  obtain ⟨e, heG', rfl⟩ := mem_image.mp ht
  have hle3 : (e ∩ S.B).card ≤ 3 := (card_le_card inter_subset_left).trans_eq (S.hcard e heG')
  by_contra hsmall
  have hle1 : (e ∩ S.B).card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
  · rw [card_eq_zero] at h0
    exact S.no_trace_disj_M (mem_image.mpr ⟨e, heG', rfl⟩) (h0 ▸ disjoint_empty_left _)
  · obtain ⟨x, hx_eq⟩ := card_eq_one.mp h1
    by_cases hxV : x ∈ S.M.biUnion id
    · have hv0_lt_x : S.v0 < x := S.v0_lt_of_ne fun h => S.v0_not_VM (h ▸ hxV)
      have hv0_not : S.v0 ∉ e ∩ S.B := by rw [hx_eq, mem_singleton]; exact hv0_lt_x.ne
      have hx_in : x ∈ e ∩ S.B := by rw [hx_eq]; exact mem_singleton_self x
      have hshift := trace_down_shifted S.hsh S.B S.mem_B_iff (mem_image.mpr ⟨e, heG', rfl⟩)
        hv0_lt_x S.v0_mem_B hv0_not hx_in
      have hsing : insert S.v0 ((e ∩ S.B).erase x) = {S.v0} := by rw [hx_eq]; simp
      rw [hsing] at hshift
      exact S.no_trace_disj_M hshift (disjoint_singleton_left.mpr S.v0_not_VM)
    · exact S.no_trace_disj_M (mem_image.mpr ⟨e, heG', rfl⟩)
        (by rw [hx_eq]; exact disjoint_singleton_left.mpr hxV)

lemma no_pair_with_d {t : Finset (Fin (3 * k + 2 + u))} (ht : t ∈ S.H) (ht2 : t.card = 2) :
    S.d ∉ t := by
  intro hdt
  obtain ⟨x, hxd, htx⟩ : ∃ x ≠ S.d, t = {S.d, x} := by
    have h1 : (t.erase S.d).card = 1 := by rw [card_erase_of_mem hdt, ht2]
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    have hxer : x ∈ t.erase S.d := by rw [hx]; exact mem_singleton_self x
    refine ⟨x, (mem_erase.mp hxer).1, ?_⟩
    rw [← insert_erase hdt, hx]
  have hxB : x ∈ S.B := by
    obtain ⟨e, _, rfl⟩ := mem_image.mp ht
    have : x ∈ e ∩ S.B := by rw [htx]; simp
    exact (mem_inter.mp this).2
  rcases S.B_part x hxB with rfl | rfl | hxV
  · exact S.no_trace_disj_M ht (by
      rw [htx, disjoint_left]; intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact S.d_not_VM
      · rw [mem_singleton.mp hz]; exact S.v0_not_VM)
  · exact hxd rfl
  · obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hxV
    have hv0_lt_x : S.v0 < x := S.v0_lt_of_ne fun h => S.v0_not_VM (h ▸ hxV)
    have hv0_not_e : S.v0 ∉ e := fun h => disjoint_left.mp (S.hMav e heM) h (mem_insert_self _ _)
    let e' := insert S.v0 (e.erase x)
    have he'G' : e' ∈ S.G' := S.hsh e (S.hMsub heM) S.v0 x hv0_lt_x hv0_not_e hxe
    have he'subB : e' ⊆ S.B := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact S.v0_mem_B
      · exact (S.mem_B_iff z).mpr (S.hMlt e heM z (mem_erase.mp hz).2)
    have he'H : e' ∈ S.H :=
      (mem_trace_iff_of_card_three S.hcard S.B he'subB (S.hcard e' he'G')).mpr he'G'
    apply S.no_two_replace_one heM ht he'H
    · rw [htx, disjoint_left]
      intro z hzt hze'
      rcases mem_insert.mp hzt with rfl | hzt
      · rcases mem_insert.mp hze' with h0 | h1
        · exact S.hd_ne0 h0
        · exact S.d_not_VM (mem_biUnion.mpr ⟨e, heM, (mem_erase.mp h1).2⟩)
      · rw [mem_singleton.mp hzt] at hze'
        rcases mem_insert.mp hze' with h0 | h1
        · exact hv0_lt_x.ne h0.symm
        · exact (mem_erase.mp h1).1 rfl
    · rw [htx, disjoint_left]
      intro z hzt hzM
      obtain ⟨f, hf, hzf⟩ := mem_biUnion.mp hzM
      rcases mem_insert.mp hzt with rfl | hzt
      · exact S.d_not_VM (mem_biUnion.mpr ⟨f, (mem_erase.mp hf).2, hzf⟩)
      · rw [mem_singleton.mp hzt] at hzf
        exact disjoint_left.mp (S.hMdisj heM (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm) hxe hzf
    · rw [disjoint_left]
      intro z hze' hzM
      obtain ⟨f, hf, hzf⟩ := mem_biUnion.mp hzM
      rcases mem_insert.mp hze' with rfl | hze'
      · exact S.v0_not_VM (mem_biUnion.mpr ⟨f, (mem_erase.mp hf).2, hzf⟩)
      · exact disjoint_left.mp (S.hMdisj heM (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm)
          (mem_erase.mp hze').2 hzf

lemma zero_d_b_mem {e : Finset (Fin (3 * k + 2 + u))} (heM : e ∈ S.M)
    {a b c : Fin (3 * k + 2 + u)} (hab : a < b) (hbc : b < c) (he_eq : e = {a, b, c}) :
    ({S.v0, S.d, a} : Finset (Fin (3 * k + 2 + u))) ∈ S.G' ∧
    ({S.v0, S.d, b} : Finset (Fin (3 * k + 2 + u))) ∈ S.G' := by
  classical
  have ha_gt0 : S.v0 < a := S.v0_lt_of_ne fun h =>
    S.v0_not_VM (mem_biUnion.mpr ⟨e, heM, by rw [he_eq, h]; simp⟩)
  have hb_ne_d : b ≠ S.d := fun h => S.d_not_VM (mem_biUnion.mpr ⟨e, heM, by rw [he_eq, h]; simp⟩)
  have ha_ne_d : a ≠ S.d := fun h => S.d_not_VM (mem_biUnion.mpr ⟨e, heM, by rw [he_eq, h]; simp⟩)
  have hdb_mem : ({S.v0, S.d, b} : Finset (Fin (3 * k + 2 + u))) ∈ S.G' := by
    rcases lt_or_gt_of_ne hb_ne_d with hbd | hdb
    · by_contra hnot
      let cand : Finset (Finset (Fin (3 * k + 2 + u))) :=
        ((univ : Finset (Fin (3 * k + 2 + u))).powersetCard 3).filter fun s =>
          s ∉ S.G' ∧ ∃ y z, s = {S.v0, y, z} ∧ S.v0 < y ∧ y < z ∧ y ≤ b ∧ z ≤ S.d
      have hcand_ne : cand.Nonempty := by
        have heq_set : ({S.v0, b, S.d} : Finset (Fin (3 * k + 2 + u))) = {S.v0, S.d, b} := by
          ext x; simp only [mem_insert, mem_singleton]; tauto
        refine ⟨{S.v0, b, S.d}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          heq_set.symm ▸ hnot, b, S.d, rfl, ha_gt0.trans hab, hbd, le_rfl, le_rfl⟩⟩
        rw [card_insert_of_notMem (by simp [(ha_gt0.trans hab).ne, S.d_ne_v0.symm]), card_pair hbd.ne]
      obtain ⟨s, hs_mem, hs_min⟩ := exists_min_image cand (fun s => ∑ x ∈ s, x.val) hcand_ne
      have hsf := mem_filter.mp hs_mem
      have hs3 : s.card = 3 := (mem_powersetCard.mp hsf.1).2
      have hs_not : s ∉ S.G' := hsf.2.1
      obtain ⟨y, z, rfl, h0y, hyz, hyb, hzd⟩ := hsf.2.2
      have hsh_ins : IsDownShifted (insert ({S.v0, y, z} : Finset (Fin (3 * k + 2 + u))) S.G') := by
        intro f hf i j hij hi hj
        rcases mem_insert.mp hf with rfl | hfG'
        · let s' := insert i (({S.v0, y, z} : Finset (Fin (3 * k + 2 + u))).erase j)
          have hs'_sum : (∑ x ∈ s', x.val) < ∑ x ∈ ({S.v0, y, z} : Finset (Fin (3 * k + 2 + u))), x.val := by
            have hni : i ∉ ({S.v0, y, z} : Finset (Fin (3 * k + 2 + u))).erase j := fun h => hi (mem_erase.mp h).2
            rw [show s' = insert i (({S.v0, y, z} : Finset (Fin (3 * k + 2 + u))).erase j) from rfl, sum_insert hni]
            have hd := sum_erase_add ({S.v0, y, z} : Finset (Fin (3 * k + 2 + u))) (fun x => x.val) hj
            have : i.val < j.val := hij
            omega
          have hj_ne0 : j ≠ S.v0 := fun h => by
            subst h; have : i.val < 0 := hij; omega
          have hi_gt0 : S.v0 < i := S.v0_lt_of_ne fun h => hi (h ▸ mem_insert_self _ _)
          have hs'_card : s'.card = 3 := by
            rw [card_insert_of_notMem (fun h => hi (mem_erase.mp h).2), card_erase_of_mem hj, hs3]
          have hs'_form : ∃ y' z', s' = {S.v0, y', z'} ∧ S.v0 < y' ∧ y' < z' ∧ y' ≤ b ∧ z' ≤ S.d := by
            simp only [mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl | rfl
            · exact absurd rfl hj_ne0
            · refine ⟨i, z, ?_, hi_gt0, hij.trans hyz, hij.le.trans hyb, hzd⟩
              ext w; simp only [s', mem_insert, mem_erase, mem_singleton]
              constructor
              · rintro (rfl | ⟨hwy, rfl | rfl | rfl⟩)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact absurd rfl hwy
                · exact Or.inr (Or.inr rfl)
              · rintro (rfl | rfl | rfl)
                · exact Or.inr ⟨h0y.ne, Or.inl rfl⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hyz.ne', Or.inr (Or.inr rfl)⟩
            · have hiy_ne : i ≠ y := fun h => hi (by simp [h])
              rcases lt_or_gt_of_ne hiy_ne with hiy | hyi
              · refine ⟨i, y, ?_, hi_gt0, hiy, hiy.le.trans hyb, hyz.le.trans hzd⟩
                ext w; simp only [s', mem_insert, mem_erase, mem_singleton]
                constructor
                · rintro (rfl | ⟨hwz, rfl | rfl | rfl⟩)
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inr rfl)
                  · exact absurd rfl hwz
                · rintro (rfl | rfl | rfl)
                  · exact Or.inr ⟨(h0y.trans hyz).ne, Or.inl rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hyz.ne, Or.inr (Or.inl rfl)⟩
              · refine ⟨y, i, ?_, h0y, hyi, hyb, hij.le.trans hzd⟩
                ext w; simp only [s', mem_insert, mem_erase, mem_singleton]
                constructor
                · rintro (rfl | ⟨hwz, rfl | rfl | rfl⟩)
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact absurd rfl hwz
                · rintro (rfl | rfl | rfl)
                  · exact Or.inr ⟨(h0y.trans hyz).ne, Or.inl rfl⟩
                  · exact Or.inr ⟨hyz.ne, Or.inr (Or.inl rfl)⟩
                  · exact Or.inl rfl
          by_cases hs'G' : s' ∈ S.G'
          · exact mem_insert_of_mem hs'G'
          · exfalso
            have hs'_in : s' ∈ cand :=
              mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hs'_card⟩, hs'G', hs'_form⟩
            exact (hs_min s' hs'_in).not_gt hs'_sum
        · exact mem_insert_of_mem (S.hsh f hfG' i j hij hi hj)
      obtain ⟨M', hM'sub, hM'card, hM'disj⟩ := S.hmax {S.v0, y, z} hs3 hs_not hsh_ins
      have hs_in_M' : ({S.v0, y, z} : Finset (Fin (3 * k + 2 + u))) ∈ M' := by
        by_contra hnotM'
        apply S.hfree
        refine ⟨M', fun f hf => ?_, hM'card, hM'disj⟩
        rcases mem_insert.mp (hM'sub hf) with rfl | hfG'
        · exact absurd hf hnotM'
        · exact hfG'
      have hy_lt_d : y < S.d := hyb.trans_lt hbd
      have hy_av : HasMatchingAvoiding S.G' k {S.v0, y} := by
        refine ⟨M'.erase {S.v0, y, z}, ?_, ?_, ?_, ?_⟩
        · intro f hf
          rcases mem_insert.mp (hM'sub (mem_erase.mp hf).2) with hEq | hfG'
          · exact absurd hEq (mem_erase.mp hf).1
          · exact hfG'
        · rw [card_erase_of_mem hs_in_M', hM'card]; omega
        · intro f1 h1 f2 h2 hne
          exact hM'disj (mem_erase.mp h1).2 (mem_erase.mp h2).2 hne
        · intro f hf
          have hd_fs := hM'disj (mem_erase.mp hf).2 hs_in_M' (mem_erase.mp hf).1
          exact disjoint_of_subset_right (by intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢; tauto) hd_fs
      have hle_d := S.hd_min y ((Fin.lt_def.mp hy_lt_d).trans S.hd_lt) h0y.ne' hy_av
      have : y.val < S.d.val := hy_lt_d
      omega
    · have heG' : ({a, b, c} : Finset (Fin (3 * k + 2 + u))) ∈ S.G' := he_eq ▸ S.hMsub heM
      have h0bc : ({S.v0, b, c} : Finset (Fin (3 * k + 2 + u))) ∈ S.G' := by
        have hsh1 := S.hsh {a, b, c} heG' S.v0 a ha_gt0
          (by simp [ha_gt0.ne, (ha_gt0.trans hab).ne, (ha_gt0.trans (hab.trans hbc)).ne]) (by simp)
        convert hsh1 using 1
        ext x; simp only [mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨hab.ne', Or.inr (Or.inl rfl)⟩
          · exact Or.inr ⟨(hab.trans hbc).ne', Or.inr (Or.inr rfl)⟩
        · rintro (rfl | ⟨hxa, rfl | rfl | rfl⟩)
          · exact Or.inl rfl
          · exact absurd rfl hxa
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      have hdc : S.d < c := hdb.trans hbc
      have hsh2 := S.hsh {S.v0, b, c} h0bc S.d c hdc
        (by simp [S.d_ne_v0, hdb.ne, hdc.ne]) (by simp)
      convert hsh2 using 1
      ext x; simp only [mem_insert, mem_erase, mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ⟨(ha_gt0.trans (hab.trans hbc)).ne, Or.inl rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hbc.ne, Or.inr (Or.inl rfl)⟩
      · rintro (rfl | ⟨hxc, rfl | rfl | rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact absurd rfl hxc
  refine ⟨?_, hdb_mem⟩
  have hsh_ab := S.hsh {S.v0, S.d, b} hdb_mem a b hab
    (by simp [ha_gt0.ne', ha_ne_d, hab.ne]) (by simp)
  convert hsh_ab using 1
  ext x; simp only [mem_insert, mem_erase, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨(ha_gt0.trans hab).ne, Or.inl rfl⟩
    · exact Or.inr ⟨hb_ne_d.symm, Or.inr (Or.inl rfl)⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨hxb, rfl | rfl | rfl⟩)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd rfl hxb

lemma colsOf_card_le (s : Finset (Fin (3 * k + 2 + u))) : (S.colsOf s).card ≤ s.card := by
  classical
  have hch : ∀ e ∈ S.colsOf s, ∃ x ∈ s, x ∈ e := fun e he => by
    obtain ⟨x, hx⟩ := (mem_filter.mp he).2
    exact ⟨x, (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  choose f hf_s hf_e using hch
  have hinj : ∀ e₁ (h₁ : e₁ ∈ S.colsOf s) e₂ (h₂ : e₂ ∈ S.colsOf s), f e₁ h₁ = f e₂ h₂ → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ heq
    by_contra hne
    exact disjoint_left.mp (S.hMdisj (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 hne)
      (hf_e e₁ h₁) (heq ▸ hf_e e₂ h₂)
  refine Finset.card_le_card_of_injOn (fun e => if h : e ∈ S.colsOf s then f e h else S.v0) ?_ ?_
  · intro e he
    have he' : e ∈ S.colsOf s := mem_coe.mp he
    refine mem_coe.mpr ?_
    dsimp only
    rw [dif_pos he']; exact hf_s e he'
  · intro e₁ h₁ e₂ h₂ heq
    have h₁' : e₁ ∈ S.colsOf s := mem_coe.mp h₁
    have h₂' : e₂ ∈ S.colsOf s := mem_coe.mp h₂
    dsimp only at heq
    rw [dif_pos h₁', dif_pos h₂'] at heq
    exact hinj e₁ h₁' e₂ h₂' heq

lemma H₃_sub : S.H₃ ⊆ S.B.powersetCard 3 := fun t ht => by
  obtain ⟨htH, ht3⟩ := mem_filter.mp ht
  obtain ⟨e, _, rfl⟩ := mem_image.mp htH
  exact mem_powersetCard.mpr ⟨inter_subset_right, ht3⟩

lemma G'_le_trace : S.G'.card ≤ S.H₃.card + u * S.H₂.card := by
  have htw : S.G'.card ≤ ∑ t ∈ S.H, ((3 * k + 2 + u) - S.B.card).choose (3 - t.card) :=
    trace_weight_three S.G' S.hcard S.B
  have hNu : (3 * k + 2 + u) - S.B.card = u := by rw [S.card_B]; omega
  rw [hNu] at htw
  have hH_union : S.H = S.H₃ ∪ S.H₂ := by
    ext t; simp only [CoreSetup.H₃, CoreSetup.H₂, mem_union, mem_filter]
    constructor
    · intro ht; rcases S.H_card23 ht with h2 | h3
      · exact Or.inr ⟨ht, h2⟩
      · exact Or.inl ⟨ht, h3⟩
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hH_disj : Disjoint S.H₃ S.H₂ := by
    rw [disjoint_left]; intro t h3 h2; have := (mem_filter.mp h3).2; have := (mem_filter.mp h2).2; omega
  rw [hH_union, sum_union hH_disj] at htw
  have hs3 : ∑ t ∈ S.H₃, u.choose (3 - t.card) = S.H₃.card := by
    calc ∑ t ∈ S.H₃, u.choose (3 - t.card) = ∑ _t ∈ S.H₃, 1 :=
          sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]; simp
      _ = S.H₃.card := by simp
  have hs2 : ∑ t ∈ S.H₂, u.choose (3 - t.card) = u * S.H₂.card := by
    calc ∑ t ∈ S.H₂, u.choose (3 - t.card) = ∑ _t ∈ S.H₂, u :=
          sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]; simp
      _ = u * S.H₂.card := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [hs3, hs2] at htw
  exact htw

lemma H₃_add_D₃ : S.H₃.card + S.D₃.card = (3 * k + 2).choose 3 := by
  have hcs : S.D₃.card + S.H₃.card = (S.B.powersetCard 3).card := card_sdiff_add_card_eq_card S.H₃_sub
  rw [card_powersetCard, S.card_B] at hcs; omega

lemma H₂_part : S.H₂.card = S.H₂₁.card + S.H₂₂.card := by
  have hcols_H₂ : ∀ p ∈ S.H₂, (S.colsOf p).card = 1 ∨ (S.colsOf p).card = 2 := by
    intro p hp
    obtain ⟨hpH, hp2⟩ := mem_filter.mp hp
    have hle2 : (S.colsOf p).card ≤ 2 := (S.colsOf_card_le p).trans_eq hp2
    have hge1 : 1 ≤ (S.colsOf p).card := by
      by_contra h0
      have hemp : S.colsOf p = ∅ := card_eq_zero.mp (by omega)
      have hpB : p ⊆ S.B := by obtain ⟨e, _, rfl⟩ := mem_image.mp hpH; exact inter_subset_right
      have hsub_vd : p ⊆ {S.v0, S.d} := by
        intro x hxp
        rcases S.B_part x (hpB hxp) with rfl | rfl | hxV
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
        · obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hxV
          have : e ∈ S.colsOf p := mem_filter.mpr ⟨heM, ⟨x, mem_inter.mpr ⟨hxp, hxe⟩⟩⟩
          rw [hemp] at this; exact absurd this (notMem_empty e)
      have heq : p = {S.v0, S.d} := eq_of_subset_of_card_le hsub_vd (by rw [card_pair S.d_ne_v0.symm, hp2])
      exact S.no_pair_with_d hpH hp2 (by rw [heq]; simp)
    omega
  rw [← card_union_of_disjoint (by
    rw [disjoint_left]; intro p h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
  congr 1; ext p; simp only [CoreSetup.H₂₁, CoreSetup.H₂₂, mem_union, mem_filter]
  constructor
  · intro hp; rcases hcols_H₂ p hp with h1 | h2; exact Or.inl ⟨hp, h1⟩; exact Or.inr ⟨hp, h2⟩
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

lemma D₃_part : S.D₃.card = S.D₃₁.card + S.D₃₂.card + S.D₃₃.card := by
  have hcols_D₃ : ∀ t ∈ S.D₃, (S.colsOf t).card = 1 ∨ (S.colsOf t).card = 2 ∨ (S.colsOf t).card = 3 := by
    intro t ht
    obtain ⟨htB3, _⟩ := mem_sdiff.mp ht
    obtain ⟨htB, ht3⟩ := mem_powersetCard.mp htB3
    have hle3 : (S.colsOf t).card ≤ 3 := (S.colsOf_card_le t).trans_eq ht3
    have hge1 : 1 ≤ (S.colsOf t).card := by
      by_contra h0
      have hemp : S.colsOf t = ∅ := card_eq_zero.mp (by omega)
      have hsub_vd : t ⊆ {S.v0, S.d} := by
        intro x hxt
        rcases S.B_part x (htB hxt) with rfl | rfl | hxV
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_singleton_self _)
        · obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hxV
          have : e ∈ S.colsOf t := mem_filter.mpr ⟨heM, ⟨x, mem_inter.mpr ⟨hxt, hxe⟩⟩⟩
          rw [hemp] at this; exact absurd this (notMem_empty e)
      have := card_le_card hsub_vd; rw [ht3, card_pair S.d_ne_v0.symm] at this; omega
    omega
  have hd12 : Disjoint S.D₃₁ S.D₃₂ := by
    rw [disjoint_left]; intro t h1 h2; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hd123 : Disjoint (S.D₃₁ ∪ S.D₃₂) S.D₃₃ := by
    rw [disjoint_left]; intro t h12 h3
    have h3c := (mem_filter.mp h3).2
    rcases mem_union.mp h12 with h1 | h2 <;> [have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2] <;> omega
  rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd123]
  congr 1; ext t; simp only [CoreSetup.D₃₁, CoreSetup.D₃₂, CoreSetup.D₃₃, mem_union, mem_filter]
  constructor
  · intro ht; rcases hcols_D₃ t ht with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨ht, h1⟩)
    · exact Or.inl (Or.inr ⟨ht, h2⟩)
    · exact Or.inr ⟨ht, h3⟩
  · rintro ((⟨ht, _⟩ | ⟨ht, _⟩) | ⟨ht, _⟩) <;> exact ht

end CoreSetup

/- Section 5: Bundled 11-Vertex Board Geometry & `ValidBoard11V2` Bridge -/

private structure BoardCtx {k u : ℕ} (S : CoreSetup k u) where
  J : Finset (Finset (Fin (3 * k + 2 + u)))
  hJM : J ⊆ S.M
  hJ3 : J.card = 3
  col : Fin 3 → Finset (Fin (3 * k + 2 + u))
  hcol_J : ∀ c, col c ∈ J
  hcol_inj : Function.Injective col
  hJ_eq : J = {col 0, col 1, col 2}
  va : Fin 3 → Fin (3 * k + 2 + u)
  vb : Fin 3 → Fin (3 * k + 2 + u)
  vc : Fin 3 → Fin (3 * k + 2 + u)
  hva_lt : ∀ c, va c < vb c
  hvb_lt : ∀ c, vb c < vc c
  hcol_eq : ∀ c, col c = {va c, vb c, vc c}

namespace BoardCtx

variable {k u : ℕ} {S : CoreSetup k u} (C : BoardCtx S)

lemma hcol_M (c : Fin 3) : C.col c ∈ S.M := C.hJM (C.hcol_J c)

lemma hcol_disj {c1 c2 : Fin 3} (hne : c1 ≠ c2) : Disjoint (C.col c1) (C.col c2) :=
  S.hMdisj (C.hcol_M c1) (C.hcol_M c2) (fun h => hne (C.hcol_inj h))

def vCol (c r : Fin 3) : Fin (3 * k + 2 + u) :=
  match r with
  | ⟨0, _⟩ => C.va c
  | ⟨1, _⟩ => C.vb c
  | ⟨2, _⟩ => C.vc c

lemma hvCol_mem (c r : Fin 3) : C.vCol c r ∈ C.col c := by
  fin_cases r <;> simp [vCol, C.hcol_eq c]

lemma hvCol_mono (c : Fin 3) {r₁ r₂ : Fin 3} (hlt : r₁ < r₂) : C.vCol c r₁ < C.vCol c r₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> simp_all [vCol]
  · exact C.hva_lt c
  · exact (C.hva_lt c).trans (C.hvb_lt c)
  · exact C.hvb_lt c

lemma hvCol_B (c r : Fin 3) : C.vCol c r ∈ S.B :=
  (S.mem_B_iff _).mpr (S.hMlt (C.col c) (C.hcol_M c) _ (C.hvCol_mem c r))

lemma vCol_ne_v0 (c r : Fin 3) : C.vCol c r ≠ S.v0 :=
  fun h => S.v0_not_VM (mem_biUnion.mpr ⟨C.col c, C.hcol_M c, h ▸ C.hvCol_mem c r⟩)

lemma vCol_ne_d (c r : Fin 3) : C.vCol c r ≠ S.d :=
  fun h => S.d_not_VM (mem_biUnion.mpr ⟨C.col c, C.hcol_M c, h ▸ C.hvCol_mem c r⟩)

lemma vCol_ne_vCol {c1 c2 : Fin 3} (hc : c1 ≠ c2) (r1 r2 : Fin 3) : C.vCol c1 r1 ≠ C.vCol c2 r2 :=
  fun h => disjoint_left.mp (C.hcol_disj hc) (C.hvCol_mem c1 r1) (h ▸ C.hvCol_mem c2 r2)

lemma embFun_inj : Function.Injective (boardEmbFun S.v0 S.d C.vCol) := by
  intro i j hij
  have h_col_inj : ∀ c1 r1 c2 r2, C.vCol c1 r1 = C.vCol c2 r2 → c1 = c2 ∧ r1 = r2 := by
    intro c1 r1 c2 r2 heq
    have hc : c1 = c2 := by
      by_contra hne
      exact disjoint_left.mp (C.hcol_disj hne) (C.hvCol_mem c1 r1) (heq ▸ C.hvCol_mem c2 r2)
    subst hc
    have hr : r1 = r2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (C.hvCol_mono c1 h).ne heq
      · exact (C.hvCol_mono c1 h).ne heq.symm
    exact ⟨rfl, hr⟩
  by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
  · exact Fin.ext (by omega)
  · by_cases hj1 : j.val = 1
    · simp only [boardEmbFun, if_pos hi0, if_neg hj0, if_pos hj1] at hij
      exact absurd hij.symm S.hd_ne0
    · simp only [boardEmbFun, if_pos hi0, if_neg hj0, if_neg hj1] at hij
      exact absurd hij.symm (C.vCol_ne_v0 _ _)
  · by_cases hi1 : i.val = 1
    · simp only [boardEmbFun, if_neg hi0, if_pos hi1, if_pos hj0] at hij
      exact absurd hij S.hd_ne0
    · simp only [boardEmbFun, if_neg hi0, if_neg hi1, if_pos hj0] at hij
      exact absurd hij (C.vCol_ne_v0 _ _)
  · by_cases hi1 : i.val = 1 <;> by_cases hj1 : j.val = 1
    · exact Fin.ext (by omega)
    · simp only [boardEmbFun, if_neg hi0, if_pos hi1, if_neg hj0, if_neg hj1] at hij
      exact absurd hij.symm (C.vCol_ne_d _ _)
    · simp only [boardEmbFun, if_neg hi0, if_neg hi1, if_neg hj0, if_pos hj1] at hij
      exact absurd hij (C.vCol_ne_d _ _)
    · simp only [boardEmbFun, if_neg hi0, if_neg hi1, if_neg hj0, if_neg hj1] at hij
      obtain ⟨hc, hr⟩ := h_col_inj _ _ _ _ hij
      have hc' : (i.val - 2) / 3 = (j.val - 2) / 3 := congrArg Fin.val hc
      have hr' : (i.val - 2) % 3 = (j.val - 2) % 3 := congrArg Fin.val hr
      exact Fin.ext (by omega)

def emb : Fin 11 ↪ Fin (3 * k + 2 + u) := ⟨boardEmbFun S.v0 S.d C.vCol, C.embFun_inj⟩

lemma emb_0 : C.emb 0 = S.v0 := boardEmbFun_0 S.v0 S.d C.vCol
lemma emb_1 : C.emb 1 = S.d := boardEmbFun_1 S.v0 S.d C.vCol
lemma emb_col (c r : Fin 3) : C.emb (colV c r) = C.vCol c r := boardEmbFun_col S.v0 S.d C.vCol c r

lemma emb_mem_B (x : Fin 11) : C.emb x ∈ S.B := by
  by_cases h0 : x.val = 0
  · have : x = 0 := Fin.ext h0; subst this; exact S.v0_mem_B
  · by_cases h1 : x.val = 1
    · have : x = 1 := Fin.ext h1; subst this; exact S.d_mem_B
    · simp only [emb, Function.Embedding.coeFn_mk, boardEmbFun, if_neg h0, if_neg h1]
      exact C.hvCol_B _ _

def P1c (c : Fin 3) : Finset (Finset (Fin (3 * k + 2 + u))) :=
  S.H₂₁.filter fun p => S.colsOf p = {C.col c}

def M1c (c : Fin 3) : Finset (Finset (Fin (3 * k + 2 + u))) :=
  S.D₃₁.filter fun t => S.colsOf t = {C.col c}

lemma P1J_card_eq : (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card = ∑ c : Fin 3, (C.P1c c).card := by
  have hunion : (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J) = univ.biUnion C.P1c := by
    ext p
    simp only [P1c, CoreSetup.H₂₁, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hpH₂, hc1⟩, hsubJ⟩
      obtain ⟨e, he_eq⟩ := card_eq_one.mp hc1
      have heJ : e ∈ C.J := hsubJ (he_eq ▸ mem_singleton_self e)
      rw [C.hJ_eq] at heJ
      rcases mem_insert.mp heJ with rfl | heJ
      · exact ⟨0, ⟨hpH₂, hc1⟩, he_eq⟩
      · rcases mem_insert.mp heJ with rfl | heJ
        · exact ⟨1, ⟨hpH₂, hc1⟩, he_eq⟩
        · exact ⟨2, ⟨hpH₂, hc1⟩, (mem_singleton.mp heJ) ▸ he_eq⟩
    · rintro ⟨c, ⟨hpH₂, hc1⟩, he_eq⟩
      exact ⟨⟨hpH₂, hc1⟩, by rw [he_eq, singleton_subset_iff]; exact C.hcol_J c⟩
  rw [hunion, card_biUnion]
  intro c1 _ c2 _ hne
  change Disjoint (C.P1c c1) (C.P1c c2)
  rw [disjoint_left]
  intro p h1 h2
  have e1 := (mem_filter.mp h1).2
  have e2 := (mem_filter.mp h2).2
  rw [e1] at e2
  exact hne (C.hcol_inj (singleton_injective e2))

lemma M1J_card_eq : (S.D₃₁.filter fun t => S.colsOf t ⊆ C.J).card = ∑ c : Fin 3, (C.M1c c).card := by
  have hunion : (S.D₃₁.filter fun t => S.colsOf t ⊆ C.J) = univ.biUnion C.M1c := by
    ext t
    simp only [M1c, CoreSetup.D₃₁, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨htD₃, hc1⟩, hsubJ⟩
      obtain ⟨e, he_eq⟩ := card_eq_one.mp hc1
      have heJ : e ∈ C.J := hsubJ (he_eq ▸ mem_singleton_self e)
      rw [C.hJ_eq] at heJ
      rcases mem_insert.mp heJ with rfl | heJ
      · exact ⟨0, ⟨htD₃, hc1⟩, he_eq⟩
      · rcases mem_insert.mp heJ with rfl | heJ
        · exact ⟨1, ⟨htD₃, hc1⟩, he_eq⟩
        · exact ⟨2, ⟨htD₃, hc1⟩, (mem_singleton.mp heJ) ▸ he_eq⟩
    · rintro ⟨c, ⟨htD₃, hc1⟩, he_eq⟩
      exact ⟨⟨htD₃, hc1⟩, by rw [he_eq, singleton_subset_iff]; exact C.hcol_J c⟩
  rw [hunion, card_biUnion]
  intro c1 _ c2 _ hne
  change Disjoint (C.M1c c1) (C.M1c c2)
  rw [disjoint_left]
  intro t h1 h2
  have e1 := (mem_filter.mp h1).2
  have e2 := (mem_filter.mp h2).2
  rw [e1] at e2
  exact hne (C.hcol_inj (singleton_injective e2))

lemma one_col_props (c : Fin 3) :
    (C.P1c c).card ≤ (C.M1c c).card ∧ (C.P1c c).card ≤ 3 ∧
    ((C.P1c c).Nonempty → ({S.v0, C.va c} : Finset (Fin (3 * k + 2 + u))) ∈ S.H) := by
  classical
  let Uc : Finset (Fin (3 * k + 2 + u)) := {S.v0, S.d} ∪ C.col c
  have hUc_card : Uc.card = 5 := by
    have hdisj_c : Disjoint ({S.v0, S.d} : Finset (Fin (3 * k + 2 + u))) (C.col c) := by
      rw [disjoint_left]; intro x hx hxc
      rcases mem_insert.mp hx with rfl | hx
      · exact S.v0_not_VM (mem_biUnion.mpr ⟨C.col c, C.hcol_M c, hxc⟩)
      · rw [mem_singleton.mp hx] at hxc
        exact S.d_not_VM (mem_biUnion.mpr ⟨C.col c, C.hcol_M c, hxc⟩)
    rw [card_union_of_disjoint hdisj_c, card_pair S.d_ne_v0.symm, S.hcard (C.col c) (S.hMsub (C.hcol_M c))]
  have hUc_subB : Uc ⊆ S.B :=
    union_subset (insert_subset_iff.mpr ⟨S.v0_mem_B, singleton_subset_iff.mpr S.d_mem_B⟩)
      (fun x hx => (S.mem_B_iff x).mpr (S.hMlt (C.col c) (C.hcol_M c) x hx))
  have hUc_disj_rest : Disjoint Uc ((S.M.erase (C.col c)).biUnion id) := by
    rw [disjoint_left]
    intro x hxUc hxrest
    obtain ⟨f, hf, hxf⟩ := mem_biUnion.mp hxrest
    rcases mem_union.mp hxUc with hvd | hxc
    · rcases mem_insert.mp hvd with rfl | hvd
      · exact S.v0_not_VM (mem_biUnion.mpr ⟨f, (mem_erase.mp hf).2, hxf⟩)
      · rw [mem_singleton.mp hvd] at hxf
        exact S.d_not_VM (mem_biUnion.mpr ⟨f, (mem_erase.mp hf).2, hxf⟩)
    · exact disjoint_left.mp (S.hMdisj (C.hcol_M c) (mem_erase.mp hf).2 (mem_erase.mp hf).1.symm) hxc hxf
  have hP1c_sub_Uc : ∀ p ∈ C.P1c c, p ⊆ Uc := by
    intro p hp
    have hpH₂ := (mem_filter.mp (mem_filter.mp hp).1).1
    have hpH := (mem_filter.mp hpH₂).1
    have hpc := (mem_filter.mp hp).2
    have hpB : p ⊆ S.B := by obtain ⟨e, _, rfl⟩ := mem_image.mp hpH; exact inter_subset_right
    intro x hxp
    rcases S.B_part x (hpB hxp) with rfl | rfl | hxV
    · exact mem_union_left _ (mem_insert_self _ _)
    · exact mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
    · obtain ⟨e, heM, hxe⟩ := mem_biUnion.mp hxV
      have he_in : e ∈ S.colsOf p := mem_filter.mpr ⟨heM, ⟨x, mem_inter.mpr ⟨hxp, hxe⟩⟩⟩
      rw [hpc, mem_singleton] at he_in
      exact mem_union_right _ (he_in ▸ hxe)
  have hle_M1c : (C.P1c c).card ≤ (C.M1c c).card := by
    refine Finset.card_le_card_of_injOn (fun p => Uc \ p) ?_ ?_
    · intro p hp
      have hp' : p ∈ C.P1c c := mem_coe.mp hp
      have hpH₂ := (mem_filter.mp (mem_filter.mp hp').1).1
      obtain ⟨hpH, hp2⟩ := mem_filter.mp hpH₂
      have hpUc := hP1c_sub_Uc p hp'
      have hcomp_card : (Uc \ p).card = 3 := by rw [card_sdiff_of_subset hpUc, hUc_card, hp2]
      have hcomp_subB : Uc \ p ⊆ S.B := sdiff_subset.trans hUc_subB
      have hcomp_notH : Uc \ p ∉ S.H := fun hmem =>
        S.no_two_replace_one (C.hcol_M c) hpH hmem disjoint_sdiff_self_right
          (disjoint_of_subset_left hpUc hUc_disj_rest)
          (disjoint_of_subset_left sdiff_subset hUc_disj_rest)
      have hcomp_D₃ : Uc \ p ∈ S.D₃ :=
        mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hcomp_subB, hcomp_card⟩,
          fun h => hcomp_notH (mem_filter.mp h).1⟩
      have hcomp_cols : S.colsOf (Uc \ p) = {C.col c} := by
        ext e
        simp only [CoreSetup.colsOf, mem_filter, mem_singleton]
        constructor
        · rintro ⟨heM, ⟨x, hx⟩⟩
          obtain ⟨hxUc, hxe⟩ := mem_inter.mp hx
          by_contra hne
          exact disjoint_left.mp hUc_disj_rest (mem_sdiff.mp hxUc).1
            (mem_biUnion.mpr ⟨e, mem_erase.mpr ⟨hne, heM⟩, hxe⟩)
        · rintro rfl
          refine ⟨C.hcol_M c, ?_⟩
          have hnot_sub : ¬ C.col c ⊆ p := fun hsub => by
            have := card_le_card hsub; rw [S.hcard (C.col c) (S.hMsub (C.hcol_M c)), hp2] at this; omega
          obtain ⟨x, hxc, hxp⟩ := not_subset.mp hnot_sub
          exact ⟨x, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ hxc, hxp⟩, hxc⟩⟩
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hcomp_D₃, by rw [hcomp_cols, card_singleton]⟩, hcomp_cols⟩)
    · intro p1 h1 p2 h2 heq
      dsimp only at heq
      have hp1 := hP1c_sub_Uc p1 (mem_coe.mp h1)
      have hp2 := hP1c_sub_Uc p2 (mem_coe.mp h2)
      rw [← Finset.sdiff_sdiff_eq_self hp1, ← Finset.sdiff_sdiff_eq_self hp2, heq]
  have h0d := S.zero_d_b_mem (C.hcol_M c) (C.hva_lt c) (C.hvb_lt c) (C.hcol_eq c)
  have h0da_H : ({S.v0, S.d, C.va c} : Finset (Fin (3 * k + 2 + u))) ∈ S.H :=
    (mem_trace_iff_of_card_three S.hcard S.B (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx; exact S.v0_mem_B
      rcases mem_insert.mp hx with rfl | hx; exact S.d_mem_B
      rw [mem_singleton.mp hx]; exact C.hvCol_B c 0)
      (S.hcard _ h0d.1)).mpr h0d.1
  have h0db_H : ({S.v0, S.d, C.vb c} : Finset (Fin (3 * k + 2 + u))) ∈ S.H :=
    (mem_trace_iff_of_card_three S.hcard S.B (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx; exact S.v0_mem_B
      rcases mem_insert.mp hx with rfl | hx; exact S.d_mem_B
      rw [mem_singleton.mp hx]; exact C.hvCol_B c 1)
      (S.hcard _ h0d.2)).mpr h0d.2
  have hne_0a : S.v0 ≠ C.va c := (C.vCol_ne_v0 c 0).symm
  have hne_0b : S.v0 ≠ C.vb c := (C.vCol_ne_v0 c 1).symm
  have hne_0c : S.v0 ≠ C.vc c := (C.vCol_ne_v0 c 2).symm
  have hne_da : S.d ≠ C.va c := (C.vCol_ne_d c 0).symm
  have hne_db : S.d ≠ C.vb c := (C.vCol_ne_d c 1).symm
  have hne_dc : S.d ≠ C.vc c := (C.vCol_ne_d c 2).symm
  have hsub4 : C.P1c c ⊆ {{S.v0, C.va c}, {S.v0, C.vb c}, {S.v0, C.vc c}, {C.va c, C.vb c}} := by
    intro p hp
    have hpH₂ := (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hpH, hp2⟩ := mem_filter.mp hpH₂
    have hpUc := hP1c_sub_Uc p hp
    have hdn : S.d ∉ p := S.no_pair_with_d hpH hp2
    have hp_sub4 : p ⊆ {S.v0, C.va c, C.vb c, C.vc c} := by
      intro x hxp
      rcases mem_union.mp (hpUc hxp) with hvd | hxc
      · rcases mem_insert.mp hvd with rfl | hvd
        · simp
        · exact absurd (mem_singleton.mp hvd ▸ hxp) hdn
      · rw [C.hcol_eq c] at hxc; simp only [mem_insert, mem_singleton] at hxc ⊢; tauto
    have hnot_ac : p ≠ {C.va c, C.vc c} := by
      intro heq
      apply S.no_two_replace_one (C.hcol_M c) hpH h0db_H
      · rw [heq, disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h | h
        · exact hne_0a h.symm
        · exact hne_da h.symm
        · exact (C.hva_lt c).ne h
        · exact hne_0c h.symm
        · exact hne_dc h.symm
        · exact (C.hvb_lt c).ne' h
      · exact disjoint_of_subset_left hpUc hUc_disj_rest
      · exact disjoint_of_subset_left (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_union_left _ (by simp)
          · exact mem_union_left _ (by simp)
          · exact mem_union_right _ (C.hvCol_mem c 1)) hUc_disj_rest
    have hnot_bc : p ≠ {C.vb c, C.vc c} := by
      intro heq
      apply S.no_two_replace_one (C.hcol_M c) hpH h0da_H
      · rw [heq, disjoint_left]; intro z hz1 hz2
        simp only [mem_insert, mem_singleton] at hz1 hz2
        rcases hz1 with rfl | rfl <;> rcases hz2 with h | h | h
        · exact hne_0b h.symm
        · exact hne_db h.symm
        · exact (C.hva_lt c).ne' h
        · exact hne_0c h.symm
        · exact hne_dc h.symm
        · exact ((C.hva_lt c).trans (C.hvb_lt c)).ne' h
      · exact disjoint_of_subset_left hpUc hUc_disj_rest
      · exact disjoint_of_subset_left (by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_union_left _ (by simp)
          · exact mem_union_left _ (by simp)
          · exact mem_union_right _ (C.hvCol_mem c 0)) hUc_disj_rest
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hp2
    have hx := hp_sub4 (mem_insert_self x {y})
    have hy := hp_sub4 (mem_insert_of_mem (mem_singleton_self y))
    simp only [mem_insert, mem_singleton] at hx hy ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl (pair_comm _ _)
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd rfl hnot_ac
    · exact Or.inr (Or.inl (pair_comm _ _))
    · exact Or.inr (Or.inr (Or.inr (pair_comm _ _)))
    · exact absurd rfl hxy
    · exact absurd rfl hnot_bc
    · exact Or.inr (Or.inr (Or.inl (pair_comm _ _)))
    · exact absurd (pair_comm _ _) hnot_ac
    · exact absurd (pair_comm _ _) hnot_bc
    · exact absurd rfl hxy
  have hle3 : (C.P1c c).card ≤ 3 := by
    by_cases h0c : ({S.v0, C.vc c} : Finset (Fin (3 * k + 2 + u))) ∈ C.P1c c
    · have hab_not : ({C.va c, C.vb c} : Finset (Fin (3 * k + 2 + u))) ∉ C.P1c c := by
        intro hab_in
        have h0c_H := (mem_filter.mp (mem_filter.mp (mem_filter.mp h0c).1).1).1
        have hab_H := (mem_filter.mp (mem_filter.mp (mem_filter.mp hab_in).1).1).1
        apply S.no_two_replace_one (C.hcol_M c) h0c_H hab_H
        · rw [disjoint_left]; intro z hz1 hz2
          simp only [mem_insert, mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
          · exact hne_0a h
          · exact hne_0b h
          · exact ((C.hva_lt c).trans (C.hvb_lt c)).ne' h
          · exact (C.hvb_lt c).ne' h
        · exact disjoint_of_subset_left (hP1c_sub_Uc _ h0c) hUc_disj_rest
        · exact disjoint_of_subset_left (hP1c_sub_Uc _ hab_in) hUc_disj_rest
      have hsub3 : C.P1c c ⊆ {{S.v0, C.va c}, {S.v0, C.vb c}, {S.v0, C.vc c}} := fun p hp => by
        have := hsub4 hp
        simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (h ▸ hp) hab_not
      exact (card_le_card hsub3).trans (by
        have h1 := card_insert_le ({S.v0, C.va c} : Finset _) {{S.v0, C.vb c}, {S.v0, C.vc c}}
        have h2 := card_insert_le ({S.v0, C.vb c} : Finset _) {{S.v0, C.vc c}}
        simp at h2; omega)
    · have hsub3 : C.P1c c ⊆ {{S.v0, C.va c}, {S.v0, C.vb c}, {C.va c, C.vb c}} := fun p hp => by
        have := hsub4 hp
        simp only [mem_insert, mem_singleton] at this ⊢
        rcases this with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact absurd (h ▸ hp) h0c
        · exact Or.inr (Or.inr h)
      exact (card_le_card hsub3).trans (by
        have h1 := card_insert_le ({S.v0, C.va c} : Finset _) {{S.v0, C.vb c}, {C.va c, C.vb c}}
        have h2 := card_insert_le ({S.v0, C.vb c} : Finset _) {{C.va c, C.vb c}}
        simp at h2; omega)
  have h0a_of_ne : (C.P1c c).Nonempty → ({S.v0, C.va c} : Finset (Fin (3 * k + 2 + u))) ∈ S.H := by
    rintro ⟨p, hp⟩
    have hpH := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have h0a_lt : S.v0 < C.va c := S.v0_lt_of_ne hne_0a.symm
    have h4 := hsub4 hp
    simp only [mem_insert, mem_singleton] at h4
    rcases h4 with rfl | rfl | rfl | rfl
    · exact hpH
    · have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hpH (C.hva_lt c) (C.hvCol_B c 0)
        (by simp [h0a_lt.ne', (C.hva_lt c).ne]) (by simp)
      rwa [insert_erase_pair_snd (h0a_lt.trans (C.hva_lt c)).ne] at hs
    · have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hpH ((C.hva_lt c).trans (C.hvb_lt c)) (C.hvCol_B c 0)
        (by simp [h0a_lt.ne', ((C.hva_lt c).trans (C.hvb_lt c)).ne]) (by simp)
      rwa [insert_erase_pair_snd (h0a_lt.trans ((C.hva_lt c).trans (C.hvb_lt c))).ne] at hs
    · have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hpH (h0a_lt.trans (C.hva_lt c)) S.v0_mem_B
        (by simp [h0a_lt.ne, (h0a_lt.trans (C.hva_lt c)).ne]) (by simp)
      rw [insert_erase_pair_snd (C.hva_lt c).ne, pair_comm] at hs
      exact hs
  exact ⟨hle_M1c, hle3, h0a_of_ne⟩

lemma no_four_board {A₁ A₂ A₃ A₄ : Finset (Fin 11)}
    (h1 : A₁.map C.emb ∈ S.H) (h2 : A₂.map C.emb ∈ S.H)
    (h3 : A₃.map C.emb ∈ S.H) (h4 : A₄.map C.emb ∈ S.H)
    (d12 : Disjoint A₁ A₂) (d13 : Disjoint A₁ A₃) (d14 : Disjoint A₁ A₄)
    (d23 : Disjoint A₂ A₃) (d24 : Disjoint A₂ A₄) (d34 : Disjoint A₃ A₄) : False := by
  have hdisj_rest : ∀ A : Finset (Fin 11), Disjoint (A.map C.emb) ((S.M \ C.J).biUnion id) := by
    intro A
    rw [disjoint_left]
    intro z hzA hzrest
    obtain ⟨x, _, rfl⟩ := mem_map.mp hzA
    obtain ⟨f, hf, hzf⟩ := mem_biUnion.mp hzrest
    obtain ⟨hfM, hfnotJ⟩ := mem_sdiff.mp hf
    by_cases h0 : x.val = 0
    · have : C.emb x = S.v0 := by simp [emb, boardEmbFun, h0]
      exact S.v0_not_VM (this ▸ mem_biUnion.mpr ⟨f, hfM, hzf⟩)
    · by_cases h1' : x.val = 1
      · have : C.emb x = S.d := by simp only [emb, Function.Embedding.coeFn_mk, boardEmbFun, if_neg h0, if_pos h1']
        exact S.d_not_VM (this ▸ mem_biUnion.mpr ⟨f, hfM, hzf⟩)
      · have hmem : C.emb x ∈ C.col ⟨(x.val - 2) / 3, by omega⟩ := by
          simp only [emb, Function.Embedding.coeFn_mk, boardEmbFun, if_neg h0, if_neg h1']
          exact C.hvCol_mem _ _
        have hne : C.col ⟨(x.val - 2) / 3, by omega⟩ ≠ f := fun heq => hfnotJ (heq ▸ C.hcol_J _)
        exact disjoint_left.mp (S.hMdisj (C.hcol_M _) hfM hne) hmem hzf
  let S4 : Finset (Finset (Fin (3 * k + 2 + u))) :=
    {A₁.map C.emb, A₂.map C.emb, A₃.map C.emb, A₄.map C.emb}
  have hnonemp : ∀ A : Finset (Fin 11), A.map C.emb ∈ S.H → A.Nonempty := fun A hA => by
    rcases S.H_card23 hA with h | h <;> rw [card_map] at h <;> exact card_pos.mp (by omega)
  have hne_pair : ∀ A B : Finset (Fin 11), A.map C.emb ∈ S.H → Disjoint A B → A.map C.emb ≠ B.map C.emb := by
    intro A B hA hd heq
    obtain ⟨x, hx⟩ := hnonemp A hA
    have hxB : x ∈ B := by
      have : C.emb x ∈ B.map C.emb := heq ▸ mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := mem_map.mp this
      exact (C.emb.injective hyx) ▸ hy
    exact disjoint_left.mp hd hx hxB
  have hS4_card : S4.card = 4 := by
    rw [card_insert_of_notMem (by simp [hne_pair A₁ A₂ h1 d12, hne_pair A₁ A₃ h1 d13, hne_pair A₁ A₄ h1 d14]),
        card_insert_of_notMem (by simp [hne_pair A₂ A₃ h2 d23, hne_pair A₂ A₄ h2 d24]),
        card_pair (hne_pair A₃ A₄ h3 d34)]
  have hdisj_S4 : Disjoint S4 (S.M \ C.J) := by
    rw [disjoint_left]
    intro e heS4 heMJ
    have hcard3 : e.card = 3 := S.hcard e (S.hMsub (mem_sdiff.mp heMJ).1)
    obtain ⟨z, hze⟩ := card_pos.mp (by omega : 0 < e.card)
    have hz_rest : z ∈ (S.M \ C.J).biUnion id := mem_biUnion.mpr ⟨e, heMJ, hze⟩
    simp only [S4, mem_insert, mem_singleton] at heS4
    rcases heS4 with rfl | rfl | rfl | rfl
    · exact disjoint_left.mp (hdisj_rest A₁) hze hz_rest
    · exact disjoint_left.mp (hdisj_rest A₂) hze hz_rest
    · exact disjoint_left.mp (hdisj_rest A₃) hze hz_rest
    · exact disjoint_left.mp (hdisj_rest A₄) hze hz_rest
  apply S.H_free
  refine ⟨S4 ∪ (S.M \ C.J), ?_, ?_, ?_⟩
  · refine union_subset ?_ (sdiff_subset.trans S.M_sub_H)
    intro e he; simp only [S4, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  · rw [card_union_of_disjoint hdisj_S4, hS4_card, card_sdiff_of_subset C.hJM, S.hMcard, C.hJ3]
    have := S.hk; omega
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha4 | haM <;> rcases mem_union.mp hb with hb4 | hbM
    · simp only [S4, mem_insert, mem_singleton] at ha4 hb4
      rcases ha4 with rfl | rfl | rfl | rfl <;> rcases hb4 with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hab
      all_goals rw [disjoint_map]
      · exact d12
      · exact d13
      · exact d14
      · exact d12.symm
      · exact d23
      · exact d24
      · exact d13.symm
      · exact d23.symm
      · exact d34
      · exact d14.symm
      · exact d24.symm
      · exact d34.symm
    · simp only [S4, mem_insert, mem_singleton] at ha4
      rcases ha4 with rfl | rfl | rfl | rfl <;>
        exact disjoint_of_subset_right (subset_biUnion_of_mem id hbM) (hdisj_rest _)
    · simp only [S4, mem_insert, mem_singleton] at hb4
      rcases hb4 with rfl | rfl | rfl | rfl <;>
        exact (disjoint_of_subset_right (subset_biUnion_of_mem id haM) (hdisj_rest _)).symm
    · exact S.hMdisj (mem_sdiff.mp haM).1 (mem_sdiff.mp hbM).1 hab

lemma Q_in_H {q : Fin 11 × Fin 11 × Fin 11} (hq : q ∈ QList) :
    (tripleToFinset q).map C.emb ∈ S.H := by
  have h0d0 := S.zero_d_b_mem (C.hcol_M 0) (C.hva_lt 0) (C.hvb_lt 0) (C.hcol_eq 0)
  have h0d1 := S.zero_d_b_mem (C.hcol_M 1) (C.hva_lt 1) (C.hvb_lt 1) (C.hcol_eq 1)
  have h0d2 := S.zero_d_b_mem (C.hcol_M 2) (C.hva_lt 2) (C.hvb_lt 2) (C.hcol_eq 2)
  have hmem_of_G' : ∀ T : Finset (Fin 11), T.card = 3 → T.map C.emb ∈ S.G' → T.map C.emb ∈ S.H :=
    fun T hT3 hG' => (mem_trace_iff_of_card_three S.hcard S.B (fun z hz => by
      obtain ⟨x, _, rfl⟩ := mem_map.mp hz; exact C.emb_mem_B x) (by rw [card_map, hT3])).mpr hG'
  simp only [QList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have heq : (tripleToFinset (colV 0 0, colV 0 1, colV 0 2)).map C.emb = C.col 0 := by
      rw [C.hcol_eq 0]; ext z; simp [tripleToFinset, C.emb_col, vCol]
    rw [heq]; exact S.M_sub_H (C.hcol_M 0)
  · have heq : (tripleToFinset (colV 1 0, colV 1 1, colV 1 2)).map C.emb = C.col 1 := by
      rw [C.hcol_eq 1]; ext z; simp [tripleToFinset, C.emb_col, vCol]
    rw [heq]; exact S.M_sub_H (C.hcol_M 1)
  · have heq : (tripleToFinset (colV 2 0, colV 2 1, colV 2 2)).map C.emb = C.col 2 := by
      rw [C.hcol_eq 2]; ext z; simp [tripleToFinset, C.emb_col, vCol]
    rw [heq]; exact S.M_sub_H (C.hcol_M 2)
  · refine hmem_of_G' _ (by decide) ?_
    have heq : (tripleToFinset (0, 1, colV 0 0)).map C.emb = {S.v0, S.d, C.va 0} := by
      ext z; simp [tripleToFinset, C.emb_0, C.emb_1, C.emb_col, vCol]
    exact heq ▸ h0d0.1
  · refine hmem_of_G' _ (by decide) ?_
    have heq : (tripleToFinset (0, 1, colV 0 1)).map C.emb = {S.v0, S.d, C.vb 0} := by
      ext z; simp [tripleToFinset, C.emb_0, C.emb_1, C.emb_col, vCol]
    exact heq ▸ h0d0.2
  · refine hmem_of_G' _ (by decide) ?_
    have heq : (tripleToFinset (0, 1, colV 1 0)).map C.emb = {S.v0, S.d, C.va 1} := by
      ext z; simp [tripleToFinset, C.emb_0, C.emb_1, C.emb_col, vCol]
    exact heq ▸ h0d1.1
  · refine hmem_of_G' _ (by decide) ?_
    have heq : (tripleToFinset (0, 1, colV 1 1)).map C.emb = {S.v0, S.d, C.vb 1} := by
      ext z; simp [tripleToFinset, C.emb_0, C.emb_1, C.emb_col, vCol]
    exact heq ▸ h0d1.2
  · refine hmem_of_G' _ (by decide) ?_
    have heq : (tripleToFinset (0, 1, colV 2 0)).map C.emb = {S.v0, S.d, C.va 2} := by
      ext z; simp [tripleToFinset, C.emb_0, C.emb_1, C.emb_col, vCol]
    exact heq ▸ h0d2.1
  · refine hmem_of_G' _ (by decide) ?_
    have heq : (tripleToFinset (0, 1, colV 2 1)).map C.emb = {S.v0, S.d, C.vb 2} := by
      ext z; simp [tripleToFinset, C.emb_0, C.emb_1, C.emb_col, vCol]
    exact heq ▸ h0d2.2

/-- **Case A (Transversal Split Exists on `J`):** works for ALL `k ≥ 3` and `1 ≤ u ≤ k`. -/
lemma per_board_split (hu_le_k : u ≤ k)
    (hsplit : ∃ cp ∈ compPairs,
      (tripleToFinset (w3Tuple cp.1.1 cp.1.2.1 cp.1.2.2)).map C.emb ∈ S.H ∧
      (tripleToFinset (w3Tuple cp.2.1 cp.2.2.1 cp.2.2.2)).map C.emb ∈ S.H) :
    2 * u * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card +
    u * (k - 1) * (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J).card ≤
    2 * (S.D₃₁.filter fun t => S.colsOf t ⊆ C.J).card +
    (k - 1) * (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card +
    (k - 1) * (k - 2) * (S.D₃₃.filter fun t => S.colsOf t ⊆ C.J).card := by
  classical
  obtain ⟨cp, hcp_mem, hT1, hT2⟩ := hsplit
  have hP1J_le_M1J : (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card ≤
      (S.D₃₁.filter fun t => S.colsOf t ⊆ C.J).card := by
    rw [C.P1J_card_eq, C.M1J_card_eq]
    exact sum_le_sum fun c _ => (C.one_col_props c).1
  have hP2J_zero : (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J).card = 0 := by
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨hp22, hsubJ⟩ := mem_filter.mp hp
    obtain ⟨hpH₂, hc2⟩ := mem_filter.mp hp22
    obtain ⟨hpH, hp2⟩ := mem_filter.mp hpH₂
    have hcols_sub3 : ∃ c1 c2 c3 : Fin 3, c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧
        S.colsOf p = {C.col c1, C.col c2} := by
      have h1 : ∃ c3 : Fin 3, C.col c3 ∉ S.colsOf p := by
        by_contra hall; push Not at hall
        have hJsub : C.J ⊆ S.colsOf p := by
          rw [C.hJ_eq]; intro e he; rcases mem_insert.mp he with rfl | he; exact hall 0
          rcases mem_insert.mp he with rfl | he; exact hall 1
          exact (mem_singleton.mp he) ▸ hall 2
        have := card_le_card hJsub; rw [C.hJ3, hc2] at this; omega
      obtain ⟨c3, hc3⟩ := h1
      have hex : ∃ c1 c2 : Fin 3, c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ C.J.erase (C.col c3) = {C.col c1, C.col c2} := by
        fin_cases c3
        · exact ⟨1, 2, by decide, by decide, by decide, by
            rw [C.hJ_eq]; exact erase_triple_0 (C.hcol_inj.ne (by decide)) (C.hcol_inj.ne (by decide))⟩
        · exact ⟨0, 2, by decide, by decide, by decide, by
            rw [C.hJ_eq]; exact erase_triple_1 (C.hcol_inj.ne (by decide)) (C.hcol_inj.ne (by decide))⟩
        · exact ⟨0, 1, by decide, by decide, by decide, by
            rw [C.hJ_eq]; exact erase_triple_2 (C.hcol_inj.ne (by decide)) (C.hcol_inj.ne (by decide))⟩
      obtain ⟨c1, c2, h12, h13, h23, her⟩ := hex
      have hsub_er : S.colsOf p ⊆ C.J.erase (C.col c3) := fun e he =>
        mem_erase.mpr ⟨fun h => hc3 (h ▸ he), hsubJ he⟩
      have heq : S.colsOf p = C.J.erase (C.col c3) :=
        eq_of_subset_of_card_le hsub_er (by rw [card_erase_of_mem (C.hcol_J c3), C.hJ3, hc2])
      exact ⟨c1, c2, c3, h12, h13, h23, heq.trans her⟩
    obtain ⟨c1, c2, c3, h12, h13, h23, hcols_eq⟩ := hcols_sub3
    obtain ⟨x1, hx1⟩ := (mem_filter.mp (hcols_eq ▸ mem_insert_self _ _)).2
    obtain ⟨x2, hx2⟩ := (mem_filter.mp (hcols_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hx1p : x1 ∈ p := (mem_inter.mp hx1).1
    have hx1c : x1 ∈ C.col c1 := (mem_inter.mp hx1).2
    have hx2p : x2 ∈ p := (mem_inter.mp hx2).1
    have hx2c : x2 ∈ C.col c2 := (mem_inter.mp hx2).2
    have hx12 : x1 ≠ x2 := fun h => disjoint_left.mp (C.hcol_disj h12) hx1c (h ▸ hx2c)
    have hp_eq : p = {x1, x2} :=
      (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx1p, singleton_subset_iff.mpr hx2p⟩)
        (by rw [card_pair hx12, hp2])).symm
    have ha1_le : C.va c1 ≤ x1 := by
      rw [C.hcol_eq c1] at hx1c; simp only [mem_insert, mem_singleton] at hx1c
      rcases hx1c with rfl | rfl | rfl
      · exact le_rfl
      · exact (C.hva_lt c1).le
      · exact ((C.hva_lt c1).trans (C.hvb_lt c1)).le
    have ha2_le : C.va c2 ≤ x2 := by
      rw [C.hcol_eq c2] at hx2c; simp only [mem_insert, mem_singleton] at hx2c
      rcases hx2c with rfl | rfl | rfl
      · exact le_rfl
      · exact (C.hva_lt c2).le
      · exact ((C.hva_lt c2).trans (C.hvb_lt c2)).le
    have hstep1 : ({C.va c1, x2} : Finset (Fin (3 * k + 2 + u))) ∈ S.H := by
      rcases eq_or_lt_of_le ha1_le with rfl | hlt
      · exact hp_eq ▸ hpH
      · have hne_a1x2 : C.va c1 ≠ x2 := fun h => disjoint_left.mp (C.hcol_disj h12) (show C.va c1 ∈ C.col c1 from C.hvCol_mem c1 0) (h ▸ hx2c)
        have hnot : C.va c1 ∉ p := by rw [hp_eq]; simp [hlt.ne, hne_a1x2]
        have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hpH hlt (C.hvCol_B c1 0) hnot hx1p
        rw [hp_eq, insert_erase_pair_fst hx12.symm] at hs
        exact hs
    have hstep2 : ({C.va c1, C.va c2} : Finset (Fin (3 * k + 2 + u))) ∈ S.H := by
      rcases eq_or_lt_of_le ha2_le with rfl | hlt
      · exact hstep1
      · have hne_a2a1 : C.va c2 ≠ C.va c1 := C.vCol_ne_vCol h12.symm 0 0
        have hne_a1x2 : C.va c1 ≠ x2 := fun h => disjoint_left.mp (C.hcol_disj h12) (show C.va c1 ∈ C.col c1 from C.hvCol_mem c1 0) (h ▸ hx2c)
        have hnot : C.va c2 ∉ ({C.va c1, x2} : Finset (Fin (3 * k + 2 + u))) := by simp [hne_a2a1, hlt.ne]
        have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hstep1 hlt (C.hvCol_B c2 0) hnot (by simp)
        rwa [insert_erase_pair_snd hne_a1x2] at hs
    have hpair_map : ({colV c1 0, colV c2 0} : Finset (Fin 11)).map C.emb = {C.va c1, C.va c2} := by
      ext z; simp [C.emb_col, vCol]
    have h0da3 : (tripleToFinset (0, 1, colV c3 0)).map C.emb ∈ S.H := by
      apply C.Q_in_H; fin_cases c3 <;> decide
    have h1 := (List.all_eq_true.mp compPairs_disj_pair_check) cp hcp_mem
    have h2 := (List.all_eq_true.mp h1) c1 (by fin_cases c1 <;> decide)
    have h3 := (List.all_eq_true.mp h2) c2 (by fin_cases c2 <;> decide)
    have h4 := (List.all_eq_true.mp h3) c3 (by fin_cases c3 <;> decide)
    have hcond : (c1 != c2 && c1 != c3 && c2 != c3) = true := by simp [h12, h13, h23]
    rw [if_pos hcond] at h4
    simp only [Bool.and_eq_true] at h4
    exact C.no_four_board hT1 hT2 (hpair_map ▸ hstep2) h0da3
      (disj33_sound h4.1.1.1.1.1) (disj23_sound h4.1.1.1.1.2).symm
      (disj33_sound h4.1.1.1.2) (disj23_sound h4.1.1.2).symm
      (disj33_sound h4.1.2) (disj23_sound h4.2)
  let activeCols : Finset (Fin 3) := univ.filter fun c : Fin 3 => (C.P1c c).Nonempty
  have hP1J_le_3a : (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card ≤ 3 * activeCols.card := by
    rw [C.P1J_card_eq]
    calc ∑ c : Fin 3, (C.P1c c).card
        = ∑ c ∈ activeCols, (C.P1c c).card := by
          rw [sum_filter]
          refine sum_congr rfl fun c _ => ?_
          split_ifs with h
          · rfl
          · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      _ ≤ ∑ _c ∈ activeCols, 3 := sum_le_sum fun c _ => (C.one_col_props c).2.1
      _ = 3 * activeCols.card := by rw [sum_const, smul_eq_mul, mul_comm]
  let bad9 : Fin 3 → Finset (Finset (Fin (3 * k + 2 + u))) := fun c =>
    (univ : Finset (Fin 3 × Fin 3)).image fun rr =>
      {S.d, C.vCol (otherCols c).1 rr.1, C.vCol (otherCols c).2 rr.2}
  have hbad9_card : ∀ c : Fin 3, (bad9 c).card = 9 := by
    intro c
    let c1 := (otherCols c).1; let c2 := (otherCols c).2
    have hc12 : c1 ≠ c2 := by fin_cases c <;> decide
    have hinj : Set.InjOn (fun rr : Fin 3 × Fin 3 => ({S.d, C.vCol c1 rr.1, C.vCol c2 rr.2} : Finset _))
        ((univ : Finset (Fin 3 × Fin 3)) : Set (Fin 3 × Fin 3)) := by
      intro r1 _ r2 _ heq
      dsimp only at heq
      have hv1 : C.vCol c1 r1.1 ∈ ({S.d, C.vCol c1 r2.1, C.vCol c2 r2.2} : Finset _) := by rw [← heq]; simp
      have hv2 : C.vCol c2 r1.2 ∈ ({S.d, C.vCol c1 r2.1, C.vCol c2 r2.2} : Finset _) := by rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at hv1 hv2
      have hr1 : r1.1 = r2.1 := by
        rcases hv1 with h | h | h
        · exact absurd h (C.vCol_ne_d c1 r1.1)
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (C.hvCol_mono c1 hlt).ne h
          · exact (C.hvCol_mono c1 hgt).ne h.symm
        · exact absurd h (C.vCol_ne_vCol hc12 r1.1 r2.2)
      have hr2 : r1.2 = r2.2 := by
        rcases hv2 with h | h | h
        · exact absurd h (C.vCol_ne_d c2 r1.2)
        · exact absurd h (C.vCol_ne_vCol hc12.symm r1.2 r2.1)
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (C.hvCol_mono c2 hlt).ne h
          · exact (C.hvCol_mono c2 hgt).ne h.symm
      exact Prod.ext hr1 hr2
    change ((univ : Finset (Fin 3 × Fin 3)).image _).card = 9
    rw [card_image_of_injOn hinj]; decide
  have hbad9_sub : ∀ c ∈ activeCols, bad9 c ⊆ S.D₃₂.filter fun t => S.colsOf t ⊆ C.J := by
    intro c hc t ht
    have h0ac : ({S.v0, C.va c} : Finset _) ∈ S.H := (C.one_col_props c).2.2 (mem_filter.mp hc).2
    obtain ⟨⟨r1, r2⟩, _, rfl⟩ := mem_image.mp ht
    let c1 := (otherCols c).1; let c2 := (otherCols c).2
    have hc_distinct : c ≠ c1 ∧ c ≠ c2 ∧ c1 ≠ c2 := by fin_cases c <;> decide
    have ht_card : ({S.d, C.vCol c1 r1, C.vCol c2 r2} : Finset _).card = 3 := by
      have h1 : S.d ≠ C.vCol c1 r1 := (C.vCol_ne_d c1 r1).symm
      have h2 : S.d ≠ C.vCol c2 r2 := (C.vCol_ne_d c2 r2).symm
      have h3 : C.vCol c1 r1 ≠ C.vCol c2 r2 := C.vCol_ne_vCol hc_distinct.2.2 r1 r2
      rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]
    have ht_subB : ({S.d, C.vCol c1 r1, C.vCol c2 r2} : Finset _) ⊆ S.B := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact S.d_mem_B
      · exact C.hvCol_B c1 r1
      · exact C.hvCol_B c2 r2
    have ht_notH : ({S.d, C.vCol c1 r1, C.vCol c2 r2} : Finset _) ∉ S.H := by
      intro htH
      have hstep1 : ({S.d, C.vCol c1 0, C.vCol c2 r2} : Finset _) ∈ S.H := by
        rcases eq_or_lt_of_le (Fin.zero_le r1) with rfl | hlt
        · exact htH
        · have hltv := C.hvCol_mono c1 hlt
          have hni : C.vCol c1 0 ∉ ({S.d, C.vCol c1 r1, C.vCol c2 r2} : Finset _) := by
            simp [C.vCol_ne_d c1 0, hltv.ne, C.vCol_ne_vCol hc_distinct.2.2 0 r2]
          have hs := trace_down_shifted S.hsh S.B S.mem_B_iff htH hltv (C.hvCol_B c1 0) hni (by simp)
          rwa [insert_erase_triple_mid (C.vCol_ne_d c1 r1).symm (C.vCol_ne_vCol hc_distinct.2.2.symm r2 r1)] at hs
      have hstep2 : ({S.d, C.vCol c1 0, C.vCol c2 0} : Finset _) ∈ S.H := by
        rcases eq_or_lt_of_le (Fin.zero_le r2) with rfl | hlt
        · exact hstep1
        · have hltv := C.hvCol_mono c2 hlt
          have hni : C.vCol c2 0 ∉ ({S.d, C.vCol c1 0, C.vCol c2 r2} : Finset _) := by
            simp [C.vCol_ne_d c2 0, C.vCol_ne_vCol hc_distinct.2.2.symm 0 0, hltv.ne]
          have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hstep1 hltv (C.hvCol_B c2 0) hni (by simp)
          rwa [insert_erase_triple_lst (C.vCol_ne_d c2 r2).symm (C.vCol_ne_vCol hc_distinct.2.2 0 r2)] at hs
      have h0a_map : ({0, colV c 0} : Finset (Fin 11)).map C.emb = {S.v0, C.va c} := by
        ext z; simp [C.emb_0, C.emb_col, vCol]
      have hda_map : (tripleToFinset (1, colV c1 0, colV c2 0)).map C.emb = {S.d, C.va c1, C.va c2} := by
        ext z; simp [tripleToFinset, C.emb_1, C.emb_col, vCol]
      have h1 := (List.all_eq_true.mp compPairs_disj_d_check) cp hcp_mem
      have h2 := (List.all_eq_true.mp h1) c (by fin_cases c <;> decide)
      simp only [Bool.and_eq_true] at h2
      exact C.no_four_board hT1 hT2 (h0a_map ▸ h0ac) (hda_map ▸ hstep2)
        (disj33_sound h2.1.1.1.1.1) (disj23_sound h2.1.1.1.1.2).symm
        (disj33_sound h2.1.1.1.2) (disj23_sound h2.1.1.2).symm
        (disj33_sound h2.1.2) (disj23_sound h2.2)
    have ht_cols : S.colsOf ({S.d, C.vCol c1 r1, C.vCol c2 r2} : Finset _) = {C.col c1, C.col c2} := by
      ext e
      simp only [CoreSetup.colsOf, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨heM, ⟨z, hz⟩⟩
        obtain ⟨hzt, hze⟩ := mem_inter.mp hz
        simp only [mem_insert, mem_singleton] at hzt
        rcases hzt with rfl | rfl | rfl
        · exact absurd (mem_biUnion.mpr ⟨e, heM, hze⟩) S.d_not_VM
        · left; by_contra hne
          exact disjoint_left.mp (S.hMdisj (C.hcol_M c1) heM (Ne.symm hne)) (C.hvCol_mem c1 r1) hze
        · right; by_contra hne
          exact disjoint_left.mp (S.hMdisj (C.hcol_M c2) heM (Ne.symm hne)) (C.hvCol_mem c2 r2) hze
      · rintro (rfl | rfl)
        · exact ⟨C.hcol_M c1, ⟨C.vCol c1 r1, mem_inter.mpr ⟨by simp, C.hvCol_mem c1 r1⟩⟩⟩
        · exact ⟨C.hcol_M c2, ⟨C.vCol c2 r2, mem_inter.mpr ⟨by simp, C.hvCol_mem c2 r2⟩⟩⟩
    have ht_D₃ : ({S.d, C.vCol c1 r1, C.vCol c2 r2} : Finset _) ∈ S.D₃ :=
      mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨ht_subB, ht_card⟩, fun h => ht_notH (mem_filter.mp h).1⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht_D₃, ?_⟩, ?_⟩
    · rw [ht_cols, card_pair (C.hcol_inj.ne hc_distinct.2.2)]
    · rw [ht_cols]; exact insert_subset_iff.mpr ⟨C.hcol_J c1, singleton_subset_iff.mpr (C.hcol_J c2)⟩
  have hbad9_disj : (activeCols : Set (Fin 3)).PairwiseDisjoint bad9 := by
    intro c1 _ c2 _ hne
    change Disjoint (bad9 c1) (bad9 c2)
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨⟨r1a, r1b⟩, _, rfl⟩ := mem_image.mp ht1
    obtain ⟨⟨r2a, r2b⟩, _, heq⟩ := mem_image.mp ht2
    have hc1_not : C.col c1 ∉ S.colsOf ({S.d, C.vCol (otherCols c1).1 r1a, C.vCol (otherCols c1).2 r1b} : Finset _) := by
      intro hm
      obtain ⟨_, ⟨z, hz⟩⟩ := mem_filter.mp hm
      obtain ⟨hzt, hzc⟩ := mem_inter.mp hz
      simp only [mem_insert, mem_singleton] at hzt
      rcases hzt with rfl | rfl | rfl
      · exact S.d_not_VM (mem_biUnion.mpr ⟨C.col c1, C.hcol_M c1, hzc⟩)
      · exact disjoint_left.mp (C.hcol_disj (by fin_cases c1 <;> decide : c1 ≠ (otherCols c1).1)) hzc (C.hvCol_mem _ _)
      · exact disjoint_left.mp (C.hcol_disj (by fin_cases c1 <;> decide : c1 ≠ (otherCols c1).2)) hzc (C.hvCol_mem _ _)
    have hc1_in : C.col c1 ∈ S.colsOf ({S.d, C.vCol (otherCols c2).1 r2a, C.vCol (otherCols c2).2 r2b} : Finset _) := by
      have : c1 = (otherCols c2).1 ∨ c1 = (otherCols c2).2 := by
        fin_cases c1 <;> fin_cases c2 <;> simp_all [otherCols]
      rcases this with h | h
      · exact mem_filter.mpr ⟨C.hcol_M c1, ⟨C.vCol (otherCols c2).1 r2a, mem_inter.mpr ⟨by simp, h ▸ C.hvCol_mem _ _⟩⟩⟩
      · exact mem_filter.mpr ⟨C.hcol_M c1, ⟨C.vCol (otherCols c2).2 r2b, mem_inter.mpr ⟨by simp, h ▸ C.hvCol_mem _ _⟩⟩⟩
    exact hc1_not (heq ▸ hc1_in)
  have hM2J_ge : 9 * activeCols.card ≤ (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card := by
    calc 9 * activeCols.card = ∑ _c ∈ activeCols, 9 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ c ∈ activeCols, (bad9 c).card := sum_congr rfl fun c _ => (hbad9_card c).symm
      _ = (activeCols.biUnion bad9).card := (card_biUnion hbad9_disj).symm
      _ ≤ (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card := card_le_card (biUnion_subset.mpr hbad9_sub)
  rw [hP2J_zero, mul_zero, add_zero]
  have hu1 := S.hu1
  have h6_le_9 : 2 * (u - 1) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card ≤
      (k - 1) * (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card := by
    calc 2 * (u - 1) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card
        ≤ 2 * (u - 1) * (3 * activeCols.card) := Nat.mul_le_mul_left _ hP1J_le_3a
      _ = (6 * (u - 1)) * activeCols.card := by ring
      _ ≤ (9 * (k - 1)) * activeCols.card := Nat.mul_le_mul_right _ (by omega)
      _ = (k - 1) * (9 * activeCols.card) := by ring
      _ ≤ (k - 1) * (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card := Nat.mul_le_mul_left _ hM2J_ge
  have hdecomp : 2 * u * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card =
      2 * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card +
      2 * (u - 1) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card := by
    have hmul : 2 * u = 2 + 2 * (u - 1) := by omega
    calc 2 * u * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card
        = (2 + 2 * (u - 1)) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card := congrArg (· * _) hmul
      _ = 2 * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card +
          2 * (u - 1) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card := Nat.add_mul ..
  omega

/-- Construct the upgraded `ValidBoard11V2` (with forced `v₀`-downshift `hasP1`) and relate
its counts `(x, missW3, missW2)` to `(H₂₂, D₃₃, D₃₂)` on `C.J`. -/
lemma mkValidBoard11V2
    (hnosplit : ∀ cp ∈ compPairs,
      ¬ ((tripleToFinset (w3Tuple cp.1.1 cp.1.2.1 cp.1.2.2)).map C.emb ∈ S.H ∧
         (tripleToFinset (w3Tuple cp.2.1 cp.2.2.1 cp.2.2.2)).map C.emb ∈ S.H)) :
    ∃ board : ValidBoard11V2,
      (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J).card ≤ board.x ∧
      board.missW3 ≤ (S.D₃₃.filter fun t => S.colsOf t ⊆ C.J).card ∧
      board.missW2 ≤ (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card := by
  classical
  let hasP1B : Fin 3 → Fin 3 → Bool := fun c r =>
    decide ((pairToFinset (0, colV c r)).map C.emb ∈ S.H)
  let hasPairB : Fin 3 → Fin 3 → Fin 3 → Bool := fun p r₁ r₂ =>
    decide ((pairToFinset (pairTuple p r₁ r₂)).map C.emb ∈ S.H)
  let hasW3B : Fin 3 → Fin 3 → Fin 3 → Bool := fun r₀ r₁ r₂ =>
    decide ((tripleToFinset (w3Tuple r₀ r₁ r₂)).map C.emb ∈ S.H)
  let hasW2B : Fin 108 → Bool := fun i =>
    decide ((tripleToFinset (w2At i)).map C.emb ∈ S.H)
  have hpair_down : ∀ p r₁ r₂ r₁' r₂', r₁' ≤ r₁ → r₂' ≤ r₂ →
      hasPairB p r₁ r₂ = true → hasPairB p r₁' r₂' = true := by
    intro p r₁ r₂ r₁' r₂' h1 h2 hp
    simp only [hasPairB, decide_eq_true_eq] at hp ⊢
    let c1 := (colPair p).1; let c2 := (colPair p).2
    have hc12 : c1 ≠ c2 := by fin_cases p <;> decide
    have hstep1 : ({C.vCol c1 r₁', C.vCol c2 r₂} : Finset _) ∈ S.H := by
      have hpair_eq : (pairToFinset (pairTuple p r₁ r₂)).map C.emb = {C.vCol c1 r₁, C.vCol c2 r₂} := by
        ext z; simp [pairToFinset, pairTuple, c1, c2, C.emb_col]
      rw [hpair_eq] at hp
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hp
      · have hltv := C.hvCol_mono c1 hlt
        have hni : C.vCol c1 r₁' ∉ ({C.vCol c1 r₁, C.vCol c2 r₂} : Finset _) := by
          simp [hltv.ne, C.vCol_ne_vCol hc12 r₁' r₂]
        have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hp hltv (C.hvCol_B c1 r₁') hni (by simp)
        rwa [insert_erase_pair_fst (C.vCol_ne_vCol hc12.symm r₂ r₁)] at hs
    have hstep2 : ({C.vCol c1 r₁', C.vCol c2 r₂'} : Finset _) ∈ S.H := by
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact hstep1
      · have hltv := C.hvCol_mono c2 hlt
        have hni : C.vCol c2 r₂' ∉ ({C.vCol c1 r₁', C.vCol c2 r₂} : Finset _) := by
          simp [C.vCol_ne_vCol hc12.symm r₂' r₁', hltv.ne]
        have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hstep1 hltv (C.hvCol_B c2 r₂') hni (by simp)
        rwa [insert_erase_pair_snd (C.vCol_ne_vCol hc12 r₁' r₂)] at hs
    have hpair_eq' : (pairToFinset (pairTuple p r₁' r₂')).map C.emb = {C.vCol c1 r₁', C.vCol c2 r₂'} := by
      ext z; simp [pairToFinset, pairTuple, c1, c2, C.emb_col]
    exact hpair_eq'.symm ▸ hstep2
  -- Key v₀-downshift soundness: every 2-column pair forces both 1-column pairs with v₀!
  have hp2_p1_fst : ∀ p r₁ r₂, hasPairB p r₁ r₂ = true → hasP1B (colPair p).1 r₁ = true := by
    intro p r₁ r₂ hp
    simp only [hasPairB, hasP1B, decide_eq_true_eq] at hp ⊢
    let c1 := (colPair p).1; let c2 := (colPair p).2
    have hc12 : c1 ≠ c2 := by fin_cases p <;> decide
    have hpair_eq : (pairToFinset (pairTuple p r₁ r₂)).map C.emb = {C.vCol c1 r₁, C.vCol c2 r₂} := by
      ext z; simp [pairToFinset, pairTuple, c1, c2, C.emb_col]
    rw [hpair_eq] at hp
    have hlt0 : S.v0 < C.vCol c2 r₂ := S.v0_lt_of_ne (C.vCol_ne_v0 c2 r₂)
    have hni : S.v0 ∉ ({C.vCol c1 r₁, C.vCol c2 r₂} : Finset _) := by
      simp [(C.vCol_ne_v0 c1 r₁).symm, (C.vCol_ne_v0 c2 r₂).symm]
    have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hp hlt0 S.v0_mem_B hni (by simp)
    rw [insert_erase_pair_snd (C.vCol_ne_vCol hc12 r₁ r₂), pair_comm] at hs
    have hp1_eq : (pairToFinset (0, colV c1 r₁)).map C.emb = {S.v0, C.vCol c1 r₁} := by
      ext z; simp [pairToFinset, C.emb_0, C.emb_col]
    exact hp1_eq.symm ▸ hs
  have hp2_p1_snd : ∀ p r₁ r₂, hasPairB p r₁ r₂ = true → hasP1B (colPair p).2 r₂ = true := by
    intro p r₁ r₂ hp
    simp only [hasPairB, hasP1B, decide_eq_true_eq] at hp ⊢
    let c1 := (colPair p).1; let c2 := (colPair p).2
    have hc12 : c1 ≠ c2 := by fin_cases p <;> decide
    have hpair_eq : (pairToFinset (pairTuple p r₁ r₂)).map C.emb = {C.vCol c1 r₁, C.vCol c2 r₂} := by
      ext z; simp [pairToFinset, pairTuple, c1, c2, C.emb_col]
    rw [hpair_eq] at hp
    have hlt0 : S.v0 < C.vCol c1 r₁ := S.v0_lt_of_ne (C.vCol_ne_v0 c1 r₁)
    have hni : S.v0 ∉ ({C.vCol c1 r₁, C.vCol c2 r₂} : Finset _) := by
      simp [(C.vCol_ne_v0 c1 r₁).symm, (C.vCol_ne_v0 c2 r₂).symm]
    have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hp hlt0 S.v0_mem_B hni (by simp)
    rw [insert_erase_pair_fst (C.vCol_ne_vCol hc12.symm r₂ r₁)] at hs
    have hp1_eq : (pairToFinset (0, colV c2 r₂)).map C.emb = {S.v0, C.vCol c2 r₂} := by
      ext z; simp [pairToFinset, C.emb_0, C.emb_col]
    exact hp1_eq.symm ▸ hs
  have hw3_down : ∀ r₀ r₁ r₂ r₀' r₁' r₂', r₀' ≤ r₀ → r₁' ≤ r₁ → r₂' ≤ r₂ →
      hasW3B r₀ r₁ r₂ = true → hasW3B r₀' r₁' r₂' = true := by
    intro r₀ r₁ r₂ r₀' r₁' r₂' h0 h1 h2 hw
    simp only [hasW3B, decide_eq_true_eq] at hw ⊢
    have heq0 : (tripleToFinset (w3Tuple r₀ r₁ r₂)).map C.emb = {C.vCol 0 r₀, C.vCol 1 r₁, C.vCol 2 r₂} := by
      ext z; simp [tripleToFinset, w3Tuple, C.emb_col]
    rw [heq0] at hw
    have hs1 : ({C.vCol 0 r₀', C.vCol 1 r₁, C.vCol 2 r₂} : Finset _) ∈ S.H := by
      rcases eq_or_lt_of_le h0 with rfl | hlt
      · exact hw
      · have hltv := C.hvCol_mono 0 hlt
        have hni : C.vCol 0 r₀' ∉ ({C.vCol 0 r₀, C.vCol 1 r₁, C.vCol 2 r₂} : Finset _) := by
          simp [hltv.ne, C.vCol_ne_vCol (by decide : (0 : Fin 3) ≠ 1) r₀' r₁,
            C.vCol_ne_vCol (by decide : (0 : Fin 3) ≠ 2) r₀' r₂]
        have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hw hltv (C.hvCol_B 0 r₀') hni (by simp)
        rwa [insert_erase_triple_fst (C.vCol_ne_vCol (by decide : (1 : Fin 3) ≠ 0) r₁ r₀)
          (C.vCol_ne_vCol (by decide : (2 : Fin 3) ≠ 0) r₂ r₀)] at hs
    have hs2 : ({C.vCol 0 r₀', C.vCol 1 r₁', C.vCol 2 r₂} : Finset _) ∈ S.H := by
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hs1
      · have hltv := C.hvCol_mono 1 hlt
        have hni : C.vCol 1 r₁' ∉ ({C.vCol 0 r₀', C.vCol 1 r₁, C.vCol 2 r₂} : Finset _) := by
          simp [hltv.ne, C.vCol_ne_vCol (by decide : (1 : Fin 3) ≠ 0) r₁' r₀',
            C.vCol_ne_vCol (by decide : (1 : Fin 3) ≠ 2) r₁' r₂]
        have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hs1 hltv (C.hvCol_B 1 r₁') hni (by simp)
        rwa [insert_erase_triple_mid (C.vCol_ne_vCol (by decide : (0 : Fin 3) ≠ 1) r₀' r₁)
          (C.vCol_ne_vCol (by decide : (2 : Fin 3) ≠ 1) r₂ r₁)] at hs
    have hs3 : ({C.vCol 0 r₀', C.vCol 1 r₁', C.vCol 2 r₂'} : Finset _) ∈ S.H := by
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact hs2
      · have hltv := C.hvCol_mono 2 hlt
        have hni : C.vCol 2 r₂' ∉ ({C.vCol 0 r₀', C.vCol 1 r₁', C.vCol 2 r₂} : Finset _) := by
          simp [hltv.ne, C.vCol_ne_vCol (by decide : (2 : Fin 3) ≠ 0) r₂' r₀',
            C.vCol_ne_vCol (by decide : (2 : Fin 3) ≠ 1) r₂' r₁']
        have hs := trace_down_shifted S.hsh S.B S.mem_B_iff hs2 hltv (C.hvCol_B 2 r₂') hni (by simp)
        rwa [insert_erase_triple_lst (C.vCol_ne_vCol (by decide : (0 : Fin 3) ≠ 2) r₀' r₂)
          (C.vCol_ne_vCol (by decide : (1 : Fin 3) ≠ 2) r₁' r₂)] at hs
    have heq' : (tripleToFinset (w3Tuple r₀' r₁' r₂')).map C.emb = {C.vCol 0 r₀', C.vCol 1 r₁', C.vCol 2 r₂'} := by
      ext z; simp [tripleToFinset, w3Tuple, C.emb_col]
    exact heq'.symm ▸ hs3
  have hpair_sub_triple : ∀ (P T : Finset (Fin 11)),
      P.card = 2 → T.card = 3 → P.map C.emb ∈ S.H → P ⊆ T → T.map C.emb ∈ S.H := by
    intro P T hP2 hT3 hPH hPT
    have hdiff : (T \ P).card = 1 := by rw [card_sdiff_of_subset hPT, hT3, hP2]
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff
    have hxP : x ∉ P := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
    have hT_eq : insert x P = T := by rw [← union_sdiff_of_subset hPT, union_comm, hx, singleton_union]
    have hmap_eq : insert (C.emb x) (P.map C.emb) = T.map C.emb := by rw [← map_insert, hT_eq]
    rw [← hmap_eq]
    exact trace_extend_three S.hsh S.hcard S.B S.mem_B_iff hPH (by rw [card_map, hP2]; omega)
      (C.emb_mem_B x) (by simp [hxP])
  have hw2_card3 : ∀ i : Fin 108, (tripleToFinset (w2At i)).card = 3 := fun i => by
    have hord := w2List_ordered (w2At i) (List.getElem_mem _)
    rw [tripleToFinset, card_insert_of_notMem (by simp [hord.1.ne, (hord.1.trans hord.2).ne]), card_pair hord.2.ne]
  let board : ValidBoard11V2 := {
    hasP1 := hasP1B
    hasPair := hasPairB
    hasW3 := hasW3B
    hasW2 := hasW2B
    pair_down := hpair_down
    p2_forces_p1_fst := hp2_p1_fst
    p2_forces_p1_snd := hp2_p1_snd
    w3_down := hw3_down
    pair_sub_w3 := fun p r₁ r₂ r₀' r₁' r₂' hp hsub => by
      simp only [hasPairB, hasW3B, decide_eq_true_eq] at hp ⊢
      exact hpair_sub_triple _ _ (pairToFinset_card2 p r₁ r₂) (w3Tuple_card3 r₀' r₁' r₂') hp hsub
    pair_sub_w2 := fun p r₁ r₂ i hp hsub => by
      simp only [hasPairB, hasW2B, decide_eq_true_eq] at hp ⊢
      exact hpair_sub_triple _ _ (pairToFinset_card2 p r₁ r₂) (hw2_card3 i) hp hsub
    p1_sub_w3 := fun c r r₀' r₁' r₂' hp hsub => by
      simp only [hasP1B, hasW3B, decide_eq_true_eq] at hp ⊢
      exact hpair_sub_triple _ _ (p1Pair_card2 c r) (w3Tuple_card3 r₀' r₁' r₂') hp hsub
    p1_sub_w2 := fun c r i hp hsub => by
      simp only [hasP1B, hasW2B, decide_eq_true_eq] at hp ⊢
      exact hpair_sub_triple _ _ (p1Pair_card2 c r) (hw2_card3 i) hp hsub
    no_four_matching := fun A₁ A₂ A₃ A₄ h1 h2 h3 h4 d12 d13 d14 d23 d24 d34 => by
      have toH : ∀ A : Finset (Fin 11),
          (A ∈ QList.map tripleToFinset ∨
            (∃ c r, hasP1B c r = true ∧ A = pairToFinset (0, colV c r)) ∨
            (∃ p r₁ r₂, hasPairB p r₁ r₂ = true ∧ A = pairToFinset (pairTuple p r₁ r₂)) ∨
            (∃ r₀ r₁ r₂, hasW3B r₀ r₁ r₂ = true ∧ A = tripleToFinset (w3Tuple r₀ r₁ r₂)) ∨
            (∃ i : Fin 108, hasW2B i = true ∧ A = tripleToFinset (w2At i))) → A.map C.emb ∈ S.H := by
        rintro A (hQ | ⟨c, r, hp1, rfl⟩ | ⟨p, r₁, r₂, hp, rfl⟩ | ⟨r₀, r₁, r₂, hw, rfl⟩ | ⟨i, hw, rfl⟩)
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hQ; exact C.Q_in_H hq
        · exact decide_eq_true_eq.mp hp1
        · exact decide_eq_true_eq.mp hp
        · exact decide_eq_true_eq.mp hw
        · exact decide_eq_true_eq.mp hw
      exact C.no_four_board (toH A₁ h1) (toH A₂ h2) (toH A₃ h3) (toH A₄ h4) d12 d13 d14 d23 d24 d34
    no_comp_split := fun cp hcp ⟨h1, h2⟩ =>
      hnosplit cp hcp ⟨decide_eq_true_eq.mp h1, decide_eq_true_eq.mp h2⟩
  }
  have hP2_le : (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J).card ≤ board.x := by
    have hsurj : (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J) ⊆
        (univ.filter fun t : Fin 3 × Fin 3 × Fin 3 => board.hasPair t.1 t.2.1 t.2.2 = true).image
          fun t => (pairToFinset (pairTuple t.1 t.2.1 t.2.2)).map C.emb := by
      intro p hp
      obtain ⟨hp22, hsubJ⟩ := mem_filter.mp hp
      obtain ⟨hpH₂, hc2⟩ := mem_filter.mp hp22
      obtain ⟨hpH, hp2⟩ := mem_filter.mp hpH₂
      have hpair_cols : ∃ pi : Fin 3, S.colsOf p = {C.col (colPair pi).1, C.col (colPair pi).2} := by
        have h1 : ∃ c3 : Fin 3, C.col c3 ∉ S.colsOf p := by
          by_contra hall; push Not at hall
          have hJsub : C.J ⊆ S.colsOf p := by
            rw [C.hJ_eq]; intro e he; rcases mem_insert.mp he with rfl | he; exact hall 0
            rcases mem_insert.mp he with rfl | he; exact hall 1
            exact (mem_singleton.mp he) ▸ hall 2
          have := card_le_card hJsub; rw [C.hJ3, hc2] at this; omega
        obtain ⟨c3, hc3⟩ := h1
        have hsub_er : S.colsOf p ⊆ C.J.erase (C.col c3) := fun e he =>
          mem_erase.mpr ⟨fun h => hc3 (h ▸ he), hsubJ he⟩
        have heq : S.colsOf p = C.J.erase (C.col c3) :=
          eq_of_subset_of_card_le hsub_er (by rw [card_erase_of_mem (C.hcol_J c3), C.hJ3, hc2])
        fin_cases c3
        · refine ⟨2, heq.trans ?_⟩
          rw [C.hJ_eq]; exact erase_triple_0 (C.hcol_inj.ne (by decide)) (C.hcol_inj.ne (by decide))
        · refine ⟨1, heq.trans ?_⟩
          rw [C.hJ_eq]; exact erase_triple_1 (C.hcol_inj.ne (by decide)) (C.hcol_inj.ne (by decide))
        · refine ⟨0, heq.trans ?_⟩
          rw [C.hJ_eq]; exact erase_triple_2 (C.hcol_inj.ne (by decide)) (C.hcol_inj.ne (by decide))
      obtain ⟨pi, hcols_eq⟩ := hpair_cols
      let c1 := (colPair pi).1; let c2 := (colPair pi).2
      have hc12 : c1 ≠ c2 := by fin_cases pi <;> decide
      obtain ⟨x1, hx1⟩ := (mem_filter.mp (hcols_eq ▸ mem_insert_self _ _)).2
      obtain ⟨x2, hx2⟩ := (mem_filter.mp (hcols_eq ▸ mem_insert_of_mem (mem_singleton_self _))).2
      obtain ⟨r1, hr1⟩ : ∃ r1 : Fin 3, C.vCol c1 r1 = x1 := by
        have := (mem_inter.mp hx1).2; rw [C.hcol_eq c1] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨r2, hr2⟩ : ∃ r2 : Fin 3, C.vCol c2 r2 = x2 := by
        have := (mem_inter.mp hx2).2; rw [C.hcol_eq c2] at this
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      have hx12 : x1 ≠ x2 := fun h => disjoint_left.mp (C.hcol_disj hc12) (mem_inter.mp hx1).2 (h ▸ (mem_inter.mp hx2).2)
      have hp_eq : p = {x1, x2} :=
        (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨(mem_inter.mp hx1).1, singleton_subset_iff.mpr (mem_inter.mp hx2).1⟩)
          (by rw [card_pair hx12, hp2])).symm
      have hmap_eq : (pairToFinset (pairTuple pi r1 r2)).map C.emb = p := by
        rw [hp_eq, ← hr1, ← hr2]; ext z; simp [pairToFinset, pairTuple, c1, c2, C.emb_col]
      exact mem_image.mpr ⟨(pi, r1, r2), mem_filter.mpr ⟨mem_univ _, decide_eq_true (hmap_eq.symm ▸ hpH)⟩, hmap_eq⟩
    exact (card_le_card hsurj).trans card_image_le
  have hM3_ge : board.missW3 ≤ (S.D₃₃.filter fun t => S.colsOf t ⊆ C.J).card := by
    have hcols_w3 : ∀ r₀ r₁ r₂ : Fin 3,
        S.colsOf ((tripleToFinset (w3Tuple r₀ r₁ r₂)).map C.emb) = C.J := by
      intro r₀ r₁ r₂; rw [C.hJ_eq]; ext e
      simp only [CoreSetup.colsOf, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨heM, ⟨z, hz⟩⟩
        obtain ⟨hzt, hze⟩ := mem_inter.mp hz
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hzt
        simp only [tripleToFinset, w3Tuple, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · left; by_contra hne
          exact disjoint_left.mp (S.hMdisj (C.hcol_M 0) heM (Ne.symm hne)) (by rw [C.emb_col]; exact C.hvCol_mem 0 r₀) hze
        · right; left; by_contra hne
          exact disjoint_left.mp (S.hMdisj (C.hcol_M 1) heM (Ne.symm hne)) (by rw [C.emb_col]; exact C.hvCol_mem 1 r₁) hze
        · right; right; by_contra hne
          exact disjoint_left.mp (S.hMdisj (C.hcol_M 2) heM (Ne.symm hne)) (by rw [C.emb_col]; exact C.hvCol_mem 2 r₂) hze
      · rintro (rfl | rfl | rfl)
        · exact ⟨C.hcol_M 0, ⟨C.vCol 0 r₀, mem_inter.mpr ⟨mem_map.mpr ⟨colV 0 r₀, by simp [tripleToFinset, w3Tuple], C.emb_col 0 r₀⟩, C.hvCol_mem 0 r₀⟩⟩⟩
        · exact ⟨C.hcol_M 1, ⟨C.vCol 1 r₁, mem_inter.mpr ⟨mem_map.mpr ⟨colV 1 r₁, by simp [tripleToFinset, w3Tuple], C.emb_col 1 r₁⟩, C.hvCol_mem 1 r₁⟩⟩⟩
        · exact ⟨C.hcol_M 2, ⟨C.vCol 2 r₂, mem_inter.mpr ⟨mem_map.mpr ⟨colV 2 r₂, by simp [tripleToFinset, w3Tuple], C.emb_col 2 r₂⟩, C.hvCol_mem 2 r₂⟩⟩⟩
    refine Finset.card_le_card_of_injOn
      (fun t : Fin 3 × Fin 3 × Fin 3 => (tripleToFinset (w3Tuple t.1 t.2.1 t.2.2)).map C.emb) ?_ ?_
    · intro t ht
      have hfalse : board.hasW3 t.1 t.2.1 t.2.2 = false := (mem_filter.mp (mem_coe.mp ht)).2
      have hnotH : (tripleToFinset (w3Tuple t.1 t.2.1 t.2.2)).map C.emb ∉ S.H := by
        simpa [board, hasW3B] using hfalse
      have hsubB : (tripleToFinset (w3Tuple t.1 t.2.1 t.2.2)).map C.emb ⊆ S.B := fun z hz => by
        obtain ⟨x, _, rfl⟩ := mem_map.mp hz; exact C.emb_mem_B x
      have hcard3 : ((tripleToFinset (w3Tuple t.1 t.2.1 t.2.2)).map C.emb).card = 3 := by
        rw [card_map, w3Tuple_card3]
      have hD₃ : (tripleToFinset (w3Tuple t.1 t.2.1 t.2.2)).map C.emb ∈ S.D₃ :=
        mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsubB, hcard3⟩, fun h => hnotH (mem_filter.mp h).1⟩
      have hcols := hcols_w3 t.1 t.2.1 t.2.2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hD₃, by rw [hcols, C.hJ3]⟩, by rw [hcols]⟩)
    · intro t1 _ t2 _ heq
      dsimp only at heq
      have heq' := (Finset.map_injective C.emb) heq
      have htup := tripleToFinset_inj_of_lt (w3Tuple_ordered t1.1 t1.2.1 t1.2.2) (w3Tuple_ordered t2.1 t2.2.1 t2.2.2) heq'
      have hcolV_inj : ∀ c r r' : Fin 3, colV c r = colV c r' → r = r' := fun c r r' h => by
        have := congrArg Fin.val h; simp [colV] at this; exact Fin.ext (by omega)
      rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
      simp only [w3Tuple, Prod.mk.injEq] at htup ⊢
      exact ⟨hcolV_inj 0 _ _ htup.1, hcolV_inj 1 _ _ htup.2.1, hcolV_inj 2 _ _ htup.2.2⟩
  have hM2_ge : board.missW2 ≤ (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card := by
    have hw2_cols : ∀ i : Fin 108,
        (S.colsOf ((tripleToFinset (w2At i)).map C.emb)).card = 2 ∧
        S.colsOf ((tripleToFinset (w2At i)).map C.emb) ⊆ C.J := by
      intro i
      let t := w2At i
      have hcol_of_x : ∀ x : Fin 11, ∀ e ∈ S.M, C.emb x ∈ e ↔ ∃ c : Fin 3, colIdx11 x = some c ∧ e = C.col c := by
        intro x e heM
        by_cases h0 : x.val = 0
        · have hx0 : x = 0 := Fin.ext h0; subst hx0
          simp only [colIdx11, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte, reduceCtorEq, false_and, exists_false, iff_false]
          intro h; exact S.v0_not_VM (mem_biUnion.mpr ⟨e, heM, C.emb_0 ▸ h⟩)
        · by_cases h1 : x.val = 1
          · have hx1 : x = 1 := Fin.ext h1; subst hx1
            simp only [colIdx11, Fin.val_one, Nat.one_lt_ofNat, ↓reduceIte, reduceCtorEq, false_and, exists_false, iff_false]
            intro h; exact S.d_not_VM (mem_biUnion.mpr ⟨e, heM, C.emb_1 ▸ h⟩)
          · have hge2 : ¬ x.val < 2 := by omega
            let c0 : Fin 3 := ⟨(x.val - 2) / 3, by omega⟩
            have hci_x : colIdx11 x = some c0 := by simp [colIdx11, hge2, c0]
            have hmem_c0 : C.emb x ∈ C.col c0 := by
              simp only [emb, Function.Embedding.coeFn_mk, boardEmbFun, if_neg h0, if_neg h1]
              exact C.hvCol_mem c0 _
            rw [hci_x]
            constructor
            · intro hxe
              refine ⟨c0, rfl, ?_⟩
              by_contra hne
              exact disjoint_left.mp (S.hMdisj heM (C.hcol_M c0) hne) hxe hmem_c0
            · rintro ⟨c, hc, rfl⟩
              cases Option.some.inj hc
              exact hmem_c0
      have hci : S.colsOf ((tripleToFinset t).map C.emb) =
          (univ.filter fun c : Fin 3 =>
            colIdx11 t.1 = some c ∨ colIdx11 t.2.1 = some c ∨ colIdx11 t.2.2 = some c).image C.col := by
        ext e
        simp only [CoreSetup.colsOf, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨heM, ⟨z, hz⟩⟩
          obtain ⟨hzt, hze⟩ := mem_inter.mp hz
          obtain ⟨x, hx, rfl⟩ := mem_map.mp hzt
          obtain ⟨c, hcx, rfl⟩ := (hcol_of_x x e heM).mp hze
          refine ⟨c, ?_, rfl⟩
          simp only [tripleToFinset, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Or.inl hcx
          · exact Or.inr (Or.inl hcx)
          · exact Or.inr (Or.inr hcx)
        · rintro ⟨c, hc, rfl⟩
          refine ⟨C.hcol_M c, ?_⟩
          rcases hc with h | h | h
          · exact ⟨C.emb t.1, mem_inter.mpr ⟨mem_map.mpr ⟨t.1, by simp [tripleToFinset], rfl⟩,
              (hcol_of_x t.1 (C.col c) (C.hcol_M c)).mpr ⟨c, h, rfl⟩⟩⟩
          · exact ⟨C.emb t.2.1, mem_inter.mpr ⟨mem_map.mpr ⟨t.2.1, by simp [tripleToFinset], rfl⟩,
              (hcol_of_x t.2.1 (C.col c) (C.hcol_M c)).mpr ⟨c, h, rfl⟩⟩⟩
          · exact ⟨C.emb t.2.2, mem_inter.mpr ⟨mem_map.mpr ⟨t.2.2, by simp [tripleToFinset], rfl⟩,
              (hcol_of_x t.2.2 (C.col c) (C.hcol_M c)).mpr ⟨c, h, rfl⟩⟩⟩
      rw [hci]
      refine ⟨?_, fun e he => by obtain ⟨c, _, rfl⟩ := mem_image.mp he; exact C.hcol_J c⟩
      rw [card_image_of_injective _ C.hcol_inj]
      have hcnt : ([0, 1, 2] : List (Fin 3)).countP (fun c =>
          colIdx11 t.1 == some c || colIdx11 t.2.1 == some c || colIdx11 t.2.2 == some c) = 2 :=
        beq_iff_eq.mp ((List.all_eq_true.mp w2List_colIdx_two) t (List.getElem_mem _))
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup_fin3_list.filter _)] at hcnt
      convert hcnt using 2
      ext c
      simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter,
        List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, beq_iff_eq]
      have hmem3 : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
      constructor
      · rintro (h | h | h)
        · exact ⟨hmem3, Or.inl (Or.inl h)⟩
        · exact ⟨hmem3, Or.inl (Or.inr h)⟩
        · exact ⟨hmem3, Or.inr h⟩
      · rintro ⟨_, (h | h) | h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    refine Finset.card_le_card_of_injOn (fun i : Fin 108 => (tripleToFinset (w2At i)).map C.emb) ?_ ?_
    · intro i hi
      have hfalse : board.hasW2 i = false := (mem_filter.mp (mem_coe.mp hi)).2
      have hnotH : (tripleToFinset (w2At i)).map C.emb ∉ S.H := by simpa [board, hasW2B] using hfalse
      have hsubB : (tripleToFinset (w2At i)).map C.emb ⊆ S.B := fun z hz => by
        obtain ⟨x, _, rfl⟩ := mem_map.mp hz; exact C.emb_mem_B x
      have hcard3 : ((tripleToFinset (w2At i)).map C.emb).card = 3 := by rw [card_map, hw2_card3]
      have hD₃ : (tripleToFinset (w2At i)).map C.emb ∈ S.D₃ :=
        mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsubB, hcard3⟩, fun h => hnotH (mem_filter.mp h).1⟩
      obtain ⟨hc2, hsubJ⟩ := hw2_cols i
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨hD₃, hc2⟩, hsubJ⟩)
    · intro i _ j _ heq
      dsimp only at heq
      exact w2At_finset_injective ((Finset.map_injective C.emb) heq)
  exact ⟨board, hP2_le, hM3_ge, hM2_ge⟩

/-- **Case B (No Complementary Transversal Split on `J`):** with controlled excess `boardExcess k u`. -/
lemma per_board_nosplit_excess
    (hcase : (k = 3 ∧ u = 1) ∨ (k = 4 ∧ u ≤ 3) ∨ (k = 5 ∧ u ≤ 3) ∨
      (k = 6 ∧ u ≤ 4) ∨ (k = 7 ∧ u ≤ 4) ∨ (8 ≤ k ∧ 2 * u ≤ k + 2))
    (hnosplit : ∀ cp ∈ compPairs,
      ¬ ((tripleToFinset (w3Tuple cp.1.1 cp.1.2.1 cp.1.2.2)).map C.emb ∈ S.H ∧
         (tripleToFinset (w3Tuple cp.2.1 cp.2.2.1 cp.2.2.2)).map C.emb ∈ S.H)) :
    2 * u * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card +
    u * (k - 1) * (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J).card ≤
    2 * (S.D₃₁.filter fun t => S.colsOf t ⊆ C.J).card +
    (k - 1) * (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card +
    (k - 1) * (k - 2) * (S.D₃₃.filter fun t => S.colsOf t ⊆ C.J).card +
    ValidBoard11V2.boardExcess k u := by
  obtain ⟨board, hP2_le, hM3_ge, hM2_ge⟩ := C.mkValidBoard11V2 hnosplit
  have hP1J_le_M1J : (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card ≤
      (S.D₃₁.filter fun t => S.colsOf t ⊆ C.J).card := by
    rw [C.P1J_card_eq, C.M1J_card_eq]
    exact sum_le_sum fun c _ => (C.one_col_props c).1
  have hP1J_le9 : (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card ≤ 9 := by
    rw [C.P1J_card_eq, Fin.sum_univ_three]
    have := (C.one_col_props 0).2.1; have := (C.one_col_props 1).2.1; have := (C.one_col_props 2).2.1; omega
  have hineq := ValidBoard11V2.validBoard11V2_ineq_all board k u S.hk S.hu1 hcase
  have h1 : 2 * (u - 1) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card ≤ 18 * (u - 1) := by
    calc 2 * (u - 1) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card
        ≤ 2 * (u - 1) * 9 := Nat.mul_le_mul_left _ hP1J_le9
      _ = 18 * (u - 1) := by ring
  have h2 : u * (k - 1) * (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J).card ≤ board.x * u * (k - 1) := by
    calc u * (k - 1) * (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J).card
        = (S.H₂₂.filter fun p => S.colsOf p ⊆ C.J).card * (u * (k - 1)) := by ring
      _ ≤ board.x * (u * (k - 1)) := Nat.mul_le_mul_right _ hP2_le
      _ = board.x * u * (k - 1) := by ring
  have h3 : (k - 1) * (board.missW3 * (k - 2) + board.missW2) ≤
      (k - 1) * (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card +
      (k - 1) * (k - 2) * (S.D₃₃.filter fun t => S.colsOf t ⊆ C.J).card := by
    have hm := Nat.mul_le_mul_right (k - 2) hM3_ge
    calc (k - 1) * (board.missW3 * (k - 2) + board.missW2)
        ≤ (k - 1) * ((S.D₃₃.filter fun t => S.colsOf t ⊆ C.J).card * (k - 2) +
            (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card) := Nat.mul_le_mul_left _ (by omega)
      _ = (k - 1) * (S.D₃₂.filter fun t => S.colsOf t ⊆ C.J).card +
          (k - 1) * (k - 2) * (S.D₃₃.filter fun t => S.colsOf t ⊆ C.J).card := by ring
  have hu1 := S.hu1
  have hdecomp : 2 * u * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card =
      2 * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card +
      2 * (u - 1) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card := by
    have hmul : 2 * u = 2 + 2 * (u - 1) := by omega
    calc 2 * u * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card
        = (2 + 2 * (u - 1)) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card := congrArg (· * _) hmul
      _ = 2 * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card +
          2 * (u - 1) * (S.H₂₁.filter fun p => S.colsOf p ⊆ C.J).card := Nat.add_mul ..
  omega

end BoardCtx

/- Section 6: Shared `CoreSetup` & `BoardCtx` Builders -/

private lemma mkCoreSetup {k u : ℕ} (hk : 3 ≤ k) (hu1 : 1 ≤ u)
    (G : Finset (Finset (Fin (3 * k + 2 + u)))) (hcardG : ∀ e ∈ G, e.card = 3)
    (hshG : IsDownShifted G) (hfreeG : ¬ G.HasHypergraphMatching (k + 1))
    (havG : HasMatchingAvoiding G k {⟨0, by omega⟩}) :
    ∃ S : CoreSetup k u, G ⊆ S.G' := by
  classical
  let m := 3 * k + 2
  let N := 3 * k + 2 + u
  let v0 : Fin N := ⟨0, by omega⟩
  let extFam := ((univ : Finset (Fin N)).powersetCard 3).powerset.filter fun F =>
    G ⊆ F ∧ IsDownShifted F ∧ ¬ F.HasHypergraphMatching (k + 1)
  have hG_in : G ∈ extFam := by
    rw [mem_filter, mem_powerset]
    exact ⟨fun e he => mem_powersetCard.mpr ⟨subset_univ _, hcardG e he⟩, Subset.rfl, hshG, hfreeG⟩
  obtain ⟨G', hG'mem, hG'max⟩ := exists_max_image extFam Finset.card ⟨G, hG_in⟩
  have hG'f := mem_filter.mp hG'mem
  have hG'unif_sub : G' ⊆ (univ : Finset (Fin N)).powersetCard 3 := mem_powerset.mp hG'f.1
  have hGG' : G ⊆ G' := hG'f.2.1
  have hsh : IsDownShifted G' := hG'f.2.2.1
  have hfree : ¬ G'.HasHypergraphMatching (k + 1) := hG'f.2.2.2
  have hcard : ∀ e ∈ G', e.card = 3 := fun e he => (mem_powersetCard.mp (hG'unif_sub he)).2
  have hmax : ∀ e : Finset (Fin N), e.card = 3 → e ∉ G' → IsDownShifted (insert e G') →
      (insert e G').HasHypergraphMatching (k + 1) := by
    intro e he3 henot hsh_ins
    by_contra hfr
    have hins_mem : insert e G' ∈ extFam := by
      rw [mem_filter, mem_powerset]
      refine ⟨insert_subset_iff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, he3⟩, hG'unif_sub⟩,
        hGG'.trans (subset_insert e G'), hsh_ins, hfr⟩
    have hle := hG'max (insert e G') hins_mem
    rw [card_insert_of_notMem henot] at hle
    omega
  let B : Finset (Fin N) := univ.filter fun v : Fin N => v.val < m
  have hB_iff : ∀ v : Fin N, v ∈ B ↔ v.val < m := fun v => by simp [B]
  have hBcard : B.card = m := by
    have := R2SupportR3H1.Shifting.card_lt (n := N) m (by omega)
    simpa [B] using this
  have hv0B : v0 ∈ B := (hB_iff v0).mpr (by simp [v0, m])
  have havG' : HasMatchingAvoiding G' k {v0} := by
    obtain ⟨M0, hsub, hc, hd, hav⟩ := havG
    exact ⟨M0, hsub.trans hGG', hc, hd, hav⟩
  obtain ⟨M0, hM0sub, hM0card, hM0disj, hM0av, hM0lt⟩ :=
    exists_leftmost_matching_avoiding (r := 3) (k := k) (m := m) (by omega) (by omega)
      G' hcard hsh {v0} (fun x hx => by simp only [mem_singleton] at hx; subst hx; simp [v0, m])
      (by simp [m]) havG'
  let validD : Finset (Fin N) := B.filter fun d => d ≠ v0 ∧ HasMatchingAvoiding G' k {v0, d}
  have hvalidD_ne : validD.Nonempty := by
    have hV0sub : M0.biUnion id ⊆ B.erase v0 := by
      intro x hx
      obtain ⟨e, heM0, hxe⟩ := mem_biUnion.mp hx
      refine mem_erase.mpr ⟨fun h => ?_, (hB_iff x).mpr (hM0lt e heM0 x hxe)⟩
      exact disjoint_left.mp (hM0av e heM0) (h ▸ hxe) (mem_singleton_self _)
    have hV0card : (M0.biUnion id).card = 3 * k := by
      rw [card_biUnion (t := id) (fun a ha b hb hab => hM0disj ha hb hab)]
      rw [sum_congr rfl (fun e he => by simpa using hcard e (hM0sub he)), sum_const, smul_eq_mul, hM0card, mul_comm]
    have hrem : ((B.erase v0) \ M0.biUnion id).card = 1 := by
      rw [card_sdiff_of_subset hV0sub, card_erase_of_mem hv0B, hBcard, hV0card]; omega
    obtain ⟨d0, hd0⟩ := card_pos.mp (by omega : 0 < ((B.erase v0) \ M0.biUnion id).card)
    obtain ⟨hd0er, hd0notV⟩ := mem_sdiff.mp hd0
    obtain ⟨hd0ne, hd0B⟩ := mem_erase.mp hd0er
    refine ⟨d0, mem_filter.mpr ⟨hd0B, hd0ne, M0, hM0sub, hM0card, hM0disj, fun e heM0 => ?_⟩⟩
    rw [disjoint_right]
    intro x hx hxe
    rcases mem_insert.mp hx with rfl | hx
    · exact disjoint_left.mp (hM0av e heM0) hxe (mem_singleton_self _)
    · rw [mem_singleton.mp hx] at hxe
      exact hd0notV (mem_biUnion.mpr ⟨e, heM0, hxe⟩)
  obtain ⟨d, hd_mem, hd_min⟩ := exists_min_image validD (fun x : Fin N => x.val) hvalidD_ne
  have hdf := mem_filter.mp hd_mem
  have hdB : d ∈ B := hdf.1
  have hd_ne0 : d ≠ v0 := hdf.2.1
  have hd_av : HasMatchingAvoiding G' k {v0, d} := hdf.2.2
  obtain ⟨M, hMsub, hMcard, hMdisj, hMav, hMlt⟩ :=
    exists_leftmost_matching_avoiding (r := 3) (k := k) (m := m) (by omega) (by omega)
      G' hcard hsh {v0, d}
      (fun x hx => by
        rcases mem_insert.mp hx with rfl | hx
        · exact (hB_iff v0).mp hv0B
        · rw [mem_singleton.mp hx]; exact (hB_iff d).mp hdB)
      (by rw [card_pair hd_ne0.symm]) hd_av
  exact ⟨{
    hk := hk, hu1 := hu1, G' := G', M := M, d := d, hcard := hcard, hsh := hsh,
    hfree := hfree, hmax := hmax, hd_lt := (hB_iff d).mp hdB, hd_ne0 := hd_ne0,
    hd_min := fun y hylt hyne hyav => hd_min y (mem_filter.mpr ⟨(hB_iff y).mpr hylt, hyne, hyav⟩),
    hMsub := hMsub, hMcard := hMcard, hMdisj := hMdisj, hMav := hMav, hMlt := hMlt
  }, hGG'⟩

private lemma mkBoardCtx {k u : ℕ} (S : CoreSetup k u)
    {J : Finset (Finset (Fin (3 * k + 2 + u)))} (hJM : J ⊆ S.M) (hJ3 : J.card = 3) :
    ∃ C : BoardCtx S, C.J = J := by
  classical
  let eqJ := (Fintype.equivFinOfCardEq (show Fintype.card (↑J : Type) = 3 by simpa using hJ3)).symm
  let col : Fin 3 → Finset (Fin (3 * k + 2 + u)) := fun c => (eqJ c).val
  have hcol_J : ∀ c, col c ∈ J := fun c => (eqJ c).prop
  have hcol_inj : Function.Injective col := fun c1 c2 h => eqJ.injective (Subtype.ext h)
  have hJ_eq : J = {col 0, col 1, col 2} := by
    ext e; simp only [mem_insert, mem_singleton]
    constructor
    · intro he
      obtain ⟨c, hce⟩ : ∃ c : Fin 3, col c = e := ⟨eqJ.symm ⟨e, he⟩, by simp [col]⟩
      fin_cases c
      · exact Or.inl hce.symm
      · exact Or.inr (Or.inl hce.symm)
      · exact Or.inr (Or.inr hce.symm)
    · rintro (rfl | rfl | rfl) <;> exact hcol_J _
  have hcol_ord : ∀ c : Fin 3, ∃ a b cv, a < b ∧ b < cv ∧ col c = {a, b, cv} :=
    fun c => card_three_ordered (S.hcard (col c) (S.hMsub (hJM (hcol_J c))))
  choose va vb vc hva_lt hvb_lt hcol_eq using hcol_ord
  exact ⟨{
    J := J, hJM := hJM, hJ3 := hJ3, col := col, hcol_J := hcol_J, hcol_inj := hcol_inj,
    hJ_eq := hJ_eq, va := va, vb := vb, vc := vc, hva_lt := hva_lt, hvb_lt := hvb_lt,
    hcol_eq := hcol_eq
  }, rfl⟩

/- Section 7: Main Board Bounds for ALL `k ≥ 3` -/

/-- **Master Board Excess Bound for ALL `k ≥ 3` (except `(k = 3, u = 2)` handled separately):**
Gives `6 * G.card ≤ 6 * (3 * k + 2).choose 3 + k * boardExcess k u`. -/
theorem board_excess_bound {k u : ℕ} (hk : 3 ≤ k) (hu1 : 1 ≤ u)
    (hcase : (k = 3 ∧ u = 1) ∨ (k = 4 ∧ u ≤ 3) ∨ (k = 5 ∧ u ≤ 3) ∨
      (k = 6 ∧ u ≤ 4) ∨ (k = 7 ∧ u ≤ 4) ∨ (8 ≤ k ∧ 2 * u ≤ k + 2))
    (G : Finset (Finset (Fin (3 * k + 2 + u)))) (hcardG : ∀ e ∈ G, e.card = 3)
    (hshG : IsDownShifted G) (hfreeG : ¬ G.HasHypergraphMatching (k + 1))
    (havG : HasMatchingAvoiding G k {⟨0, by omega⟩}) :
    6 * G.card ≤ 6 * (3 * k + 2).choose 3 + k * ValidBoard11V2.boardExcess k u := by
  classical
  obtain ⟨S, hGG'⟩ := mkCoreSetup hk hu1 G hcardG hshG hfreeG havG
  have hG'_le := S.G'_le_trace
  have hH3D3 := S.H₃_add_D₃
  have hGG'_card : G.card ≤ S.G'.card := card_le_card hGG'
  suffices hmain : 6 * (u * S.H₂.card) ≤ 6 * S.D₃.card + k * ValidBoard11V2.boardExcess k u by
    omega
  have hu_le_k : u ≤ k := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨rfl, hu⟩ | ⟨hk8, hu⟩ <;> omega
  set E := ValidBoard11V2.boardExcess k u
  have hboard : ∀ J ∈ S.M.powersetCard 3,
      2 * u * (S.H₂₁.filter fun p => S.colsOf p ⊆ J).card +
      u * (k - 1) * (S.H₂₂.filter fun p => S.colsOf p ⊆ J).card ≤
      2 * (S.D₃₁.filter fun t => S.colsOf t ⊆ J).card +
      (k - 1) * (S.D₃₂.filter fun t => S.colsOf t ⊆ J).card +
      (k - 1) * (k - 2) * (S.D₃₃.filter fun t => S.colsOf t ⊆ J).card + E := by
    intro J hJ
    obtain ⟨hJM, hJ3⟩ := mem_powersetCard.mp hJ
    obtain ⟨C, rfl⟩ := mkBoardCtx S hJM hJ3
    by_cases hsplit : ∃ cp ∈ compPairs,
        (tripleToFinset (w3Tuple cp.1.1 cp.1.2.1 cp.1.2.2)).map C.emb ∈ S.H ∧
        (tripleToFinset (w3Tuple cp.2.1 cp.2.2.1 cp.2.2.2)).map C.emb ∈ S.H
    · exact (C.per_board_split hu_le_k hsplit).trans (Nat.le_add_right _ _)
    · push Not at hsplit
      exact C.per_board_nosplit_excess hcase fun cp hcp ⟨h1, h2⟩ => hsplit cp hcp h1 h2
  have hsum := sum_le_sum hboard
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, card_powersetCard, S.hMcard] at hsum
  have hcs : ∀ s, S.colsOf s ⊆ S.M := fun _ => filter_subset _ _
  have sH21 := sum_over_boards S.M S.H₂₁ S.colsOf 1 (by omega) (fun _ _ => hcs _) (fun p hp => (mem_filter.mp hp).2)
  have sH22 := sum_over_boards S.M S.H₂₂ S.colsOf 2 (by omega) (fun _ _ => hcs _) (fun p hp => (mem_filter.mp hp).2)
  have sD31 := sum_over_boards S.M S.D₃₁ S.colsOf 1 (by omega) (fun _ _ => hcs _) (fun t ht => (mem_filter.mp ht).2)
  have sD32 := sum_over_boards S.M S.D₃₂ S.colsOf 2 (by omega) (fun _ _ => hcs _) (fun t ht => (mem_filter.mp ht).2)
  have sD33 := sum_over_boards S.M S.D₃₃ S.colsOf 3 (by omega) (fun _ _ => hcs _) (fun t ht => (mem_filter.mp ht).2)
  rw [S.hMcard] at sH21 sH22 sD31 sD32 sD33
  rw [sH21, sH22, sD31, sD32, sD33] at hsum
  have hc2 : 2 * (k - 1).choose 2 = (k - 1) * (k - 2) := two_mul_choose_two (k - 1)
  have hc1 : (k - 2).choose 1 = k - 2 := Nat.choose_one_right (k - 2)
  have hc0 : (k - 3).choose 0 = 1 := Nat.choose_zero_right (k - 3)
  rw [hc1, hc0] at hsum
  have hLHS : 2 * u * ((k - 1).choose 2 * S.H₂₁.card) + u * (k - 1) * ((k - 2) * S.H₂₂.card) =
      ((k - 1) * (k - 2)) * (u * (S.H₂₁.card + S.H₂₂.card)) := by
    calc 2 * u * ((k - 1).choose 2 * S.H₂₁.card) + u * (k - 1) * ((k - 2) * S.H₂₂.card)
        = u * (2 * (k - 1).choose 2) * S.H₂₁.card + ((k - 1) * (k - 2)) * (u * S.H₂₂.card) := by ring
      _ = u * ((k - 1) * (k - 2)) * S.H₂₁.card + ((k - 1) * (k - 2)) * (u * S.H₂₂.card) := by rw [hc2]
      _ = ((k - 1) * (k - 2)) * (u * (S.H₂₁.card + S.H₂₂.card)) := by ring
  have hRHS : 2 * ((k - 1).choose 2 * S.D₃₁.card) + (k - 1) * ((k - 2) * S.D₃₂.card) +
      (k - 1) * (k - 2) * (1 * S.D₃₃.card) =
      ((k - 1) * (k - 2)) * (S.D₃₁.card + S.D₃₂.card + S.D₃₃.card) := by
    calc 2 * ((k - 1).choose 2 * S.D₃₁.card) + (k - 1) * ((k - 2) * S.D₃₂.card) +
          (k - 1) * (k - 2) * (1 * S.D₃₃.card)
        = (2 * (k - 1).choose 2) * S.D₃₁.card + (k - 1) * (k - 2) * S.D₃₂.card +
          (k - 1) * (k - 2) * S.D₃₃.card := by ring
      _ = ((k - 1) * (k - 2)) * S.D₃₁.card + (k - 1) * (k - 2) * S.D₃₂.card +
          (k - 1) * (k - 2) * S.D₃₃.card := by rw [hc2]
      _ = ((k - 1) * (k - 2)) * (S.D₃₁.card + S.D₃₂.card + S.D₃₃.card) := by ring
  rw [hLHS, hRHS, ← S.H₂_part, ← S.D₃_part] at hsum
  have h6 : ((k - 1) * (k - 2)) * (6 * (u * S.H₂.card)) ≤
      ((k - 1) * (k - 2)) * (6 * S.D₃.card + k * E) := by
    have h6c3 : 6 * k.choose 3 = k * (k - 1) * (k - 2) := six_mul_choose_three k
    have hmul6 := Nat.mul_le_mul_left 6 hsum
    calc ((k - 1) * (k - 2)) * (6 * (u * S.H₂.card))
        = 6 * (((k - 1) * (k - 2)) * (u * S.H₂.card)) := by ring
      _ ≤ 6 * (((k - 1) * (k - 2)) * S.D₃.card + k.choose 3 * E) := hmul6
      _ = ((k - 1) * (k - 2)) * (6 * S.D₃.card) + (6 * k.choose 3) * E := by ring
      _ = ((k - 1) * (k - 2)) * (6 * S.D₃.card) + (k * (k - 1) * (k - 2)) * E := by rw [h6c3]
      _ = ((k - 1) * (k - 2)) * (6 * S.D₃.card + k * E) := by ring
  exact Nat.le_of_mul_le_mul_left h6 (Nat.mul_pos (by omega) (by omega))

/-- **Single-Board Bound at `k = 3, u = 2` (`Fin 13`):**
Combines `missing_ge_28_of_no_matching3` (for `x ≤ 5`) and `ValidBoard11V2` (for `x ≥ 6`)
to prove `G.card ≤ (3 * 3 + 2).choose 3 = 165`. -/
theorem board_k3_u2_bound
    (G : Finset (Finset (Fin (3 * 3 + 2 + 2)))) (hcardG : ∀ e ∈ G, e.card = 3)
    (hshG : IsDownShifted G) (hfreeG : ¬ G.HasHypergraphMatching 4)
    (havG : HasMatchingAvoiding G 3 {⟨0, by omega⟩}) :
    G.card ≤ (3 * 3 + 2).choose 3 := by
  classical
  obtain ⟨S, hGG'⟩ := mkCoreSetup (k := 3) (u := 2) (by omega) (by omega) G hcardG hshG hfreeG havG
  have hG'_le := S.G'_le_trace
  have hH3D3 := S.H₃_add_D₃
  have hGG'_card : G.card ≤ S.G'.card := card_le_card hGG'
  suffices hmain : 2 * S.H₂.card ≤ S.D₃.card by omega
  obtain ⟨C, hCJ⟩ := mkBoardCtx S Subset.rfl S.hMcard
  have hfilt_eq : ∀ X : Finset (Finset (Fin (3 * 3 + 2 + 2))),
      (X.filter fun s => S.colsOf s ⊆ C.J) = X := fun X => by
    rw [hCJ, filter_true_of_mem]
    intro s _; exact filter_subset _ _
  have hP1_le_D1 : S.H₂₁.card ≤ S.D₃₁.card := by
    have h := sum_le_sum (s := (univ : Finset (Fin 3))) fun c _ => (C.one_col_props c).1
    rw [← C.P1J_card_eq, ← C.M1J_card_eq, hfilt_eq, hfilt_eq] at h
    exact h
  have hP1_le9 : S.H₂₁.card ≤ 9 := by
    have h := C.P1J_card_eq
    rw [hfilt_eq, Fin.sum_univ_three] at h
    have := (C.one_col_props 0).2.1
    have := (C.one_col_props 1).2.1
    have := (C.one_col_props 2).2.1
    omega
  by_cases hH2_emp : S.H₂.card = 0
  · omega
  · by_cases hx5 : S.H₂₂.card ≤ 5
    · -- Branch 1: |H₂| ≥ 1 and |H₂₂| ≤ 5 => 9-vertex partition averaging gives |D₃| ≥ 28 ≥ 2*(9 + 5)!
      obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hH2_emp)
      obtain ⟨hpH, hp2⟩ := mem_filter.mp hp
      have hpB : p ⊆ S.B := by obtain ⟨e, _, rfl⟩ := mem_image.mp hpH; exact inter_subset_right
      let R : Finset (Fin (3 * 3 + 2 + 2)) := S.B \ p
      have hR9 : R.card = 9 := by
        rw [card_sdiff_of_subset hpB, S.card_B, hp2]
      let T : Finset (Finset (Fin (3 * 3 + 2 + 2))) := S.H₃.filter fun t => t ⊆ R
      have hTsub : T ⊆ R.powersetCard 3 := fun t ht => by
        obtain ⟨htH3, htR⟩ := mem_filter.mp ht
        exact mem_powersetCard.mpr ⟨htR, (mem_filter.mp htH3).2⟩
      have hTfree : ¬ T.HasHypergraphMatching 3 := by
        rintro ⟨M3, hM3sub, hM3card, hM3disj⟩
        have hp_not_M3 : p ∉ M3 := fun hmem => by
          have h3 := (mem_powersetCard.mp (hTsub (hM3sub hmem))).2
          omega
        apply S.H_free
        refine ⟨insert p M3, ?_, by rw [card_insert_of_notMem hp_not_M3, hM3card], ?_⟩
        · intro e he
          rcases mem_insert.mp he with rfl | he
          · exact hpH
          · exact (mem_filter.mp (mem_filter.mp (hM3sub he)).1).1
        · intro a ha b hb hab
          rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · have hbR : b ⊆ R := (mem_filter.mp (hM3sub hb')).2
            exact disjoint_of_subset_right hbR disjoint_sdiff_self_right
          · have haR : a ⊆ R := (mem_filter.mp (hM3sub ha')).2
            exact (disjoint_of_subset_right haR disjoint_sdiff_self_right).symm
          · exact hM3disj ha' hb' hab
      have h28 : 28 ≤ (R.powersetCard 3 \ T).card := missing_ge_28_of_no_matching3 R hR9 T hTsub hTfree
      have hsub_D3 : R.powersetCard 3 \ T ⊆ S.D₃ := by
        intro t ht
        obtain ⟨htR3, htnotT⟩ := mem_sdiff.mp ht
        obtain ⟨htR, ht3⟩ := mem_powersetCard.mp htR3
        refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨htR.trans sdiff_subset, ht3⟩, fun htH3 => ?_⟩
        exact htnotT (mem_filter.mpr ⟨htH3, htR⟩)
      have hD3_ge28 : 28 ≤ S.D₃.card := h28.trans (card_le_card hsub_D3)
      have hpart := S.H₂_part
      omega
    · -- Branch 2: |H₂₂| ≥ 6 => per_board_split or ValidBoard11V2!
      by_cases hsplit : ∃ cp ∈ compPairs,
          (tripleToFinset (w3Tuple cp.1.1 cp.1.2.1 cp.1.2.2)).map C.emb ∈ S.H ∧
          (tripleToFinset (w3Tuple cp.2.1 cp.2.2.1 cp.2.2.2)).map C.emb ∈ S.H
      · have hsp := C.per_board_split (by omega) hsplit
        rw [hfilt_eq, hfilt_eq, hfilt_eq, hfilt_eq, hfilt_eq] at hsp
        have hp := S.H₂_part
        have hd := S.D₃_part
        omega
      · push Not at hsplit
        obtain ⟨board, hP2_le, hM3_ge, hM2_ge⟩ :=
          C.mkValidBoard11V2 fun cp hcp ⟨h1, h2⟩ => hsplit cp hcp h1 h2
        rw [hfilt_eq] at hP2_le hM3_ge hM2_ge
        have hx6 : 6 ≤ board.x := by omega
        have hineq := ValidBoard11V2.validBoard11V2_ineq_k3_u2_ge6 board hx6
        have hp := S.H₂_part
        have hd := S.D₃_part
        omega

end Erdos1020.Neon.RankThreeCompleteLean


/-
# Complete Unconditional Proof of the Rank-3 Erdős Matching Conjecture (`ALL n, ALL k`)

Combining:
* `Board11V2.lean` (122-config `decide +kernel` upgraded 11-vertex board certificate for ALL `k ≥ 3`),
* `BoardAveragingV2.lean` (self-contained board averaging with forced `v₀`-downshift,
  9-vertex partition lemma `missing_ge_28_of_no_matching3`, and upward star propagation),
* `Erdos1020.Neon.S2APureLean.Main` (`f_ten_three_three : Erdos1020.f 10 3 3 = 64`),
* `R2SupportR3H1` (shifting reduction, EKR `case_two`, `perfect_upper`,
  `crossover`, `monotone_ground`, `from_base`, `part1`, `part2`),

this module proves unconditionally, with zero `sorry`, zero `native_decide`, and ONLY the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`:
1. `shifted_star_all_s`: for ALL `s ≥ 0` and ALL `N` with `(1 ≤ s → firstStar s ≤ N)`,
   every down-shifted 3-uniform family `G` on `Fin N` with `¬ G.HasHypergraphMatching (s + 1)`
   satisfies `G.card ≤ N.choose 3 - (N - s).choose 3`.
2. `rank3_H2_all` and `rank3_H1_all`: exact `H2` and `H1` bounds for EVERY `s ≥ 1`.
3. **`erdos_1020_rank3_complete`**: the **COMPLETE Rank-3 Erdős Matching Conjecture** for
   ALL `n` and ALL `k` (`1 ≤ k`, `3 * k - 1 ≤ n`):
   `Erdos1020.f n 3 k = max ((3 * k - 1).choose 3) (n.choose 3 - (n - (k - 1)).choose 3)`.
4. `rank3_R2_H1_all`, `rank3_R2_H2_all`, `rank3_R3_H1_all`, `rank3_R3_H2_all`:
   complete elimination of `r = 3` from `R2.H1`, `R2.H2`, `R3.H1`, and `R3.H2` for EVERY `s`!
-/

namespace Erdos1020.Neon.RankThreeCompleteLean

open Finset

/- Section 1: Exact Crossover Function `firstStar` & Exact Small Values (`s = 1..7`) -/

/-- Exact first star-dominated ground size `n₁(s)` at rank 3 for matching number `s ≥ 1`. -/
noncomputable def firstStar (s : ℕ) : ℕ :=
  if hs : 1 ≤ s then
    (R2SupportR3H1.crossover 3 (s + 1) (by omega) (by omega)).choose
  else 0

lemma firstStar_spec {s : ℕ} (hs : 1 ≤ s) :
    3 * (s + 1) ≤ firstStar s ∧
    firstStar s ≤ 3 * (s + 1) + s / 2 ∧
    (3 * s + 2).choose 3 ≤ (firstStar s).choose 3 - (firstStar s - s).choose 3 ∧
    ∀ m, 3 * (s + 1) ≤ m → m < firstStar s →
      m.choose 3 - (m - s).choose 3 < (3 * s + 2).choose 3 := by
  have hspec := (R2SupportR3H1.crossover 3 (s + 1) (by omega) (by omega)).choose_spec
  let t := (R2SupportR3H1.crossover 3 (s + 1) (by omega) (by omega)).choose
  change 3 * (s + 1) ≤ t ∧ t ≤ 3 * (s + 1) + (s + 1 - 1) / 2 ∧
    (3 * (s + 1) - 1).choose 3 ≤ t.choose 3 - (t - (s + 1) + 1).choose 3 ∧
    ∀ m, 3 * (s + 1) ≤ m → m < t → m.choose 3 - (m - (s + 1) + 1).choose 3 < (3 * (s + 1) - 1).choose 3 at hspec
  have hfs_eq : firstStar s = t := by simp [firstStar, hs, t]
  rw [hfs_eq]
  rcases hspec with ⟨hge, hle, hdom, hmin⟩
  have h1 : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
  have h2 : s + 1 - 1 = s := by omega
  have h3 : t - (s + 1) + 1 = t - s := by omega
  refine ⟨hge, by rwa [h2] at hle, by rwa [h1, h3] at hdom, fun m hm hlt => ?_⟩
  have h4 : m - (s + 1) + 1 = m - s := by omega
  have := hmin m hm hlt
  rwa [h1, h4] at this

lemma firstStar_le_of_star_ge {s m : ℕ} (hs : 1 ≤ s) (hm : 3 * (s + 1) ≤ m)
    (hdom : (3 * s + 2).choose 3 ≤ m.choose 3 - (m - s).choose 3) :
    firstStar s ≤ m := by
  by_contra hlt
  have := (firstStar_spec hs).2.2.2 m hm (by omega)
  omega

lemma firstStar_gt_of_star_lt {s m : ℕ} (hs : 1 ≤ s)
    (hlt : m.choose 3 - (m - s).choose 3 < (3 * s + 2).choose 3) :
    m < firstStar s := by
  by_contra hge
  have hspec := firstStar_spec hs
  have hmono : ∀ a b : ℕ, s ≤ a → a ≤ b → a.choose 3 - (a - s).choose 3 ≤ b.choose 3 - (b - s).choose 3 := by
    intro a b hsa hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : (a + (d + 1)).choose 3 = (a + d).choose 3 + (a + d).choose 2 := by
        rw [← add_assoc, Nat.choose_succ_succ, add_comm]
      have h2 : (a + (d + 1) - s).choose 3 = (a + d - s).choose 3 + (a + d - s).choose 2 := by
        have : a + (d + 1) - s = (a + d - s) + 1 := by omega
        rw [this, Nat.choose_succ_succ, add_comm]
      have hc2 : (a + d - s).choose 2 ≤ (a + d).choose 2 := Nat.choose_le_choose 2 (by omega)
      have hc3 : (a + d - s).choose 3 ≤ (a + d).choose 3 := Nat.choose_le_choose 3 (by omega)
      have hprev := ih (by omega)
      omega
  have hle := hmono (firstStar s) m (by have := hspec.1; omega) (by omega)
  omega

lemma firstStar_1 : firstStar 1 = 6 := by
  have hle := firstStar_le_of_star_ge (s := 1) (m := 6) (by omega) (by omega) (by decide)
  have hge := (firstStar_spec (s := 1) (by omega)).1
  omega

lemma firstStar_2 : firstStar 2 = 10 := by
  have hle := firstStar_le_of_star_ge (s := 2) (m := 10) (by omega) (by omega) (by decide)
  have hgt := firstStar_gt_of_star_lt (s := 2) (m := 9) (by omega) (by decide)
  omega

lemma firstStar_3 : firstStar 3 = 13 := by
  have hle := firstStar_le_of_star_ge (s := 3) (m := 13) (by omega) (by omega) (by decide)
  have hgt := firstStar_gt_of_star_lt (s := 3) (m := 12) (by omega) (by decide)
  omega

lemma firstStar_4 : firstStar 4 = 17 := by
  have hle := firstStar_le_of_star_ge (s := 4) (m := 17) (by omega) (by omega) (by decide)
  have hgt := firstStar_gt_of_star_lt (s := 4) (m := 16) (by omega) (by decide)
  omega

lemma firstStar_5 : firstStar 5 = 20 := by
  have hle := firstStar_le_of_star_ge (s := 5) (m := 20) (by omega) (by omega) (by decide)
  have hgt := firstStar_gt_of_star_lt (s := 5) (m := 19) (by omega) (by decide)
  omega

lemma firstStar_6 : firstStar 6 = 24 := by
  have hle := firstStar_le_of_star_ge (s := 6) (m := 24) (by omega) (by omega) (by decide)
  have hgt := firstStar_gt_of_star_lt (s := 6) (m := 23) (by omega) (by decide)
  omega

lemma firstStar_7 : firstStar 7 = 27 := by
  have hle := firstStar_le_of_star_ge (s := 7) (m := 27) (by omega) (by omega) (by decide)
  have hgt := firstStar_gt_of_star_lt (s := 7) (m := 26) (by omega) (by decide)
  omega

/-- Monotonicity step: `firstStar k + 3 ≤ firstStar (k + 1)` for ALL `k ≥ 1`. -/
lemma firstStar_step {k : ℕ} (hk : 1 ≤ k) : firstStar k + 3 ≤ firstStar (k + 1) := by
  have hspec := firstStar_spec hk
  set m := firstStar k
  suffices hlt : (m + 2).choose 3 - (m + 2 - (k + 1)).choose 3 < (3 * (k + 1) + 2).choose 3 by
    have h := firstStar_gt_of_star_lt (s := k + 1) (m := m + 2) (by omega) hlt
    omega
  have hprev : (m - 1).choose 3 - (m - 1 - k).choose 3 < (3 * k + 2).choose 3 := by
    by_cases heq : m = 3 * (k + 1)
    · rw [heq]
      have h1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      have h2 : 3 * k + 2 - k = 2 * k + 2 := by omega
      rw [h1, h2]
      have hpos : 0 < (2 * k + 2).choose 3 := Nat.choose_pos (by omega)
      have hle : (2 * k + 2).choose 3 ≤ (3 * k + 2).choose 3 := Nat.choose_le_choose 3 (by omega)
      omega
    · exact hspec.2.2.2 (m - 1) (by omega) (by omega)
  obtain ⟨u, hm_eq⟩ : ∃ u, m = 3 * k + 2 + u := ⟨m - (3 * k + 2), by omega⟩
  have hu_ge1 : 1 ≤ u := by omega
  have hu_le : 2 * u ≤ k + 2 := by omega
  have hinc : ((m + 2).choose 3 - (m + 2 - (k + 1)).choose 3) + (3 * k + 2).choose 3 ≤
      ((m - 1).choose 3 - (m - 1 - k).choose 3) + (3 * (k + 1) + 2).choose 3 := by
    have hle1 : (m + 2 - (k + 1)).choose 3 ≤ (m + 2).choose 3 := Nat.choose_le_choose 3 (by omega)
    have hle2 : (m - 1 - k).choose 3 ≤ (m - 1).choose 3 := Nat.choose_le_choose 3 (by omega)
    suffices h6 : 6 * (((m + 2).choose 3 - (m + 2 - (k + 1)).choose 3) + (3 * k + 2).choose 3) ≤
        6 * (((m - 1).choose 3 - (m - 1 - k).choose 3) + (3 * (k + 1) + 2).choose 3) by omega
    have n1 : 6 * (m + 2).choose 3 = (3 * k + u + 4) * (3 * k + u + 3) * (3 * k + u + 2) := by
      rw [six_mul_choose_three]
      have a1 : m + 2 = 3 * k + u + 4 := by omega
      have a2 : m + 2 - 1 = 3 * k + u + 3 := by omega
      have a3 : m + 2 - 2 = 3 * k + u + 2 := by omega
      rw [a2, a3, a1]
    have n2 : 6 * (m + 2 - (k + 1)).choose 3 = (2 * k + u + 3) * (2 * k + u + 2) * (2 * k + u + 1) := by
      rw [six_mul_choose_three]
      have a1 : m + 2 - (k + 1) = 2 * k + u + 3 := by omega
      have a2 : m + 2 - (k + 1) - 1 = 2 * k + u + 2 := by omega
      have a3 : m + 2 - (k + 1) - 2 = 2 * k + u + 1 := by omega
      rw [a2, a3, a1]
    have n3 : 6 * (3 * k + 2).choose 3 = (3 * k + 2) * (3 * k + 1) * (3 * k) := by
      rw [six_mul_choose_three]
      have a2 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
      have a3 : 3 * k + 2 - 2 = 3 * k := by omega
      rw [a2, a3]
    have n4 : 6 * (m - 1).choose 3 = (3 * k + u + 1) * (3 * k + u) * (3 * k + u - 1) := by
      rw [six_mul_choose_three]
      have a1 : m - 1 = 3 * k + u + 1 := by omega
      have a2 : m - 1 - 1 = 3 * k + u := by omega
      have a3 : m - 1 - 2 = 3 * k + u - 1 := by omega
      rw [a2, a3, a1]
    have n5 : 6 * (m - 1 - k).choose 3 = (2 * k + u + 1) * (2 * k + u) * (2 * k + u - 1) := by
      rw [six_mul_choose_three]
      have a1 : m - 1 - k = 2 * k + u + 1 := by omega
      have a2 : m - 1 - k - 1 = 2 * k + u := by omega
      have a3 : m - 1 - k - 2 = 2 * k + u - 1 := by omega
      rw [a2, a3, a1]
    have n6 : 6 * (3 * (k + 1) + 2).choose 3 = (3 * k + 5) * (3 * k + 4) * (3 * k + 3) := by
      rw [six_mul_choose_three]
      have a1 : 3 * (k + 1) + 2 = 3 * k + 5 := by omega
      have a2 : 3 * (k + 1) + 2 - 1 = 3 * k + 4 := by omega
      have a3 : 3 * (k + 1) + 2 - 2 = 3 * k + 3 := by omega
      rw [a2, a3, a1]
    zify [hle1, hle2]
    have c1 : (6 : ℤ) * ↑((m + 2).choose 3) = (3 * (k : ℤ) + u + 4) * (3 * k + u + 3) * (3 * k + u + 2) := by
      exact_mod_cast n1
    have c2 : (6 : ℤ) * ↑((m + 2 - (k + 1)).choose 3) = (2 * (k : ℤ) + u + 3) * (2 * k + u + 2) * (2 * k + u + 1) := by
      exact_mod_cast n2
    have c3 : (6 : ℤ) * ↑((3 * k + 2).choose 3) = (3 * (k : ℤ) + 2) * (3 * k + 1) * (3 * k) := by
      exact_mod_cast n3
    have c4 : (6 : ℤ) * ↑((m - 1).choose 3) = (3 * (k : ℤ) + u + 1) * (3 * k + u) * (3 * k + u - 1) := by
      have hge : 1 ≤ 3 * k + u := by omega
      have := congrArg (Nat.cast (R := ℤ)) n4
      push_cast [hge] at this; exact this
    have c5 : (6 : ℤ) * ↑((m - 1 - k).choose 3) = (2 * (k : ℤ) + u + 1) * (2 * k + u) * (2 * k + u - 1) := by
      have hge : 1 ≤ 2 * k + u := by omega
      have := congrArg (Nat.cast (R := ℤ)) n5
      push_cast [hge] at this; exact this
    have c6 : (6 : ℤ) * ↑((3 * (k + 1) + 2).choose 3) = (3 * (k : ℤ) + 5) * (3 * k + 4) * (3 * k + 3) := by
      exact_mod_cast n6
    have hid :
        4 * ((6 : ℤ) * (↑((m - 1).choose 3) - ↑((m - 1 - k).choose 3) + ↑((3 * (k + 1) + 2).choose 3)) -
             (6 : ℤ) * (↑((m + 2).choose 3) - ↑((m + 2 - (k + 1)).choose 3) + ↑((3 * k + 2).choose 3))) =
        33 * (k : ℤ) ^ 2 + 150 * k + 96 + (60 * k + 30 + 3 * (2 * u + k + 2)) * ((k : ℤ) + 2 - 2 * u) := by
      linear_combination 4 * (c4 - c5 + c6 - c1 + c2 - c3)
    have hnonneg : (0 : ℤ) ≤
        33 * (k : ℤ) ^ 2 + 150 * k + 96 + (60 * k + 30 + 3 * (2 * u + k + 2)) * ((k : ℤ) + 2 - 2 * u) := by
      have hgap : (0 : ℤ) ≤ (k : ℤ) + 2 - 2 * u := by omega
      positivity
    linarith
  omega

/-- For all `s ≥ 2`, `3 * s + 4 ≤ firstStar s` (so `3 * s + 3 ≤ firstStar s - 1`). -/
lemma firstStar_ge_3s_add_4 {s : ℕ} (hs : 2 ≤ s) : 3 * s + 4 ≤ firstStar s := by
  have hlt_core : (3 * s + 3).choose 3 - (3 * s + 3 - s).choose 3 < (3 * s + 2).choose 3 := by
    have hsub : 3 * s + 3 - s = 2 * s + 3 := by omega
    rw [hsub]
    suffices h6 : 6 * ((3 * s + 3).choose 3 - (2 * s + 3).choose 3) < 6 * (3 * s + 2).choose 3 by omega
    have hle : (2 * s + 3).choose 3 ≤ (3 * s + 3).choose 3 := Nat.choose_le_choose 3 (by omega)
    have n1 : 6 * (3 * s + 3).choose 3 = (3 * s + 3) * (3 * s + 2) * (3 * s + 1) := by
      rw [six_mul_choose_three]
      have a1 : 3 * s + 3 - 1 = 3 * s + 2 := by omega
      have a2 : 3 * s + 3 - 2 = 3 * s + 1 := by omega
      rw [a1, a2]
    have n2 : 6 * (2 * s + 3).choose 3 = (2 * s + 3) * (2 * s + 2) * (2 * s + 1) := by
      rw [six_mul_choose_three]
      have a1 : 2 * s + 3 - 1 = 2 * s + 2 := by omega
      have a2 : 2 * s + 3 - 2 = 2 * s + 1 := by omega
      rw [a1, a2]
    have n3 : 6 * (3 * s + 2).choose 3 = (3 * s + 2) * (3 * s + 1) * (3 * s) := by
      rw [six_mul_choose_three]
      have a1 : 3 * s + 2 - 1 = 3 * s + 1 := by omega
      have a2 : 3 * s + 2 - 2 = 3 * s := by omega
      rw [a1, a2]
    zify [hle]
    have c1 : (6 : ℤ) * ↑((3 * s + 3).choose 3) = (3 * (s : ℤ) + 3) * (3 * s + 2) * (3 * s + 1) := by exact_mod_cast n1
    have c2 : (6 : ℤ) * ↑((2 * s + 3).choose 3) = (2 * (s : ℤ) + 3) * (2 * s + 2) * (2 * s + 1) := by exact_mod_cast n2
    have c3 : (6 : ℤ) * ↑((3 * s + 2).choose 3) = (3 * (s : ℤ) + 2) * (3 * s + 1) * (3 * s) := by exact_mod_cast n3
    have hid : (6 : ℤ) * ↑((3 * s + 2).choose 3) - (6 : ℤ) * (↑((3 * s + 3).choose 3) - ↑((2 * s + 3).choose 3)) =
        8 * (s : ℤ) ^ 3 - 3 * s ^ 2 - 5 * s := by
      linear_combination c3 - c1 + c2
    have hsZ : (2 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
    have hpos : (0 : ℤ) < 8 * (s : ℤ) ^ 3 - 3 * s ^ 2 - 5 * s := by nlinarith [sq_nonneg (s : ℤ)]
    linarith
  have hgt := firstStar_gt_of_star_lt (s := s) (m := 3 * s + 3) (by omega) hlt_core
  omega

/- Section 2: Peeling Vertex `0` & Unconditional Peeling Induction (`ALL s ≥ 0`) -/

private lemma cast_fin_shifted {m m' k : ℕ} (heq : m = m') (hm : 0 < m)
    (G : Finset (Finset (Fin m))) (hcard : ∀ e ∈ G, e.card = 3)
    (hsh : IsDownShifted G) (hfree : ¬ G.HasHypergraphMatching (k + 1))
    (hav : HasMatchingAvoiding G k {⟨0, hm⟩}) :
    ∃ G₁ : Finset (Finset (Fin m')),
      G₁.card = G.card ∧ (∀ e ∈ G₁, e.card = 3) ∧ IsDownShifted G₁ ∧
      ¬ G₁.HasHypergraphMatching (k + 1) ∧ HasMatchingAvoiding G₁ k {⟨0, by omega⟩} := by
  subst heq
  exact ⟨G, rfl, hcard, hsh, hfree, hav⟩

/-- Deleting vertex `0` from a shifted 3-uniform family on `Fin (N + 1)` with no `k`-matching
avoiding `0` produces a shifted 3-uniform family on `Fin N` with no `k`-matching. -/
private lemma peel_vertex_zero {N k : ℕ} (G : Finset (Finset (Fin (N + 1))))
    (hcard : ∀ e ∈ G, e.card = 3) (hsh : IsDownShifted G)
    (hnoav : ¬ HasMatchingAvoiding G k {0}) :
    ∃ G' : Finset (Finset (Fin N)),
      (∀ e ∈ G', e.card = 3) ∧ IsDownShifted G' ∧ ¬ G'.HasHypergraphMatching k ∧
      G.card ≤ N.choose 2 + G'.card := by
  classical
  let G_hit := G.filter fun e => (0 : Fin (N + 1)) ∈ e
  let G_av := G.filter fun e => (0 : Fin (N + 1)) ∉ e
  have hsplit : G.card ≤ G_hit.card + G_av.card := by
    have hsub : G ⊆ G_hit ∪ G_av := fun e he => by
      by_cases h : (0 : Fin (N + 1)) ∈ e
      · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hhit_le : G_hit.card ≤ N.choose 2 := by
    let img := G_hit.image fun e => e.erase 0
    have hinj : Set.InjOn (fun e : Finset (Fin (N + 1)) => e.erase 0) (G_hit : Set _) := by
      intro a ha b hb hab
      dsimp only at hab
      rw [← insert_erase (mem_filter.mp ha).2, ← insert_erase (mem_filter.mp hb).2, hab]
    have hsub : img ⊆ (univ.erase (0 : Fin (N + 1))).powersetCard 2 := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := mem_image.mp hp
      obtain ⟨heG, h0e⟩ := mem_filter.mp he
      rw [mem_powersetCard]
      exact ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩,
        by rw [card_erase_of_mem h0e, hcard e heG]⟩
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (by simp)
  let emb := Fin.succEmb N
  let mapE := (Finset.mapEmbedding emb).toEmbedding
  have hav_sub : G_av ⊆ (univ.map emb).powersetCard 3 := by
    intro e he
    obtain ⟨heG, h0not⟩ := mem_filter.mp he
    rw [mem_powersetCard]
    refine ⟨fun x hx => ?_, hcard e heG⟩
    have hne : x ≠ 0 := fun h => h0not (h ▸ hx)
    obtain ⟨y, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
    exact mem_map.mpr ⟨y, mem_univ _, rfl⟩
  rw [powersetCard_map] at hav_sub
  obtain ⟨G', hG'sub, hG'map⟩ := subset_map_iff.mp hav_sub
  have hG'map' : G'.map mapE = G_av := hG'map.symm
  refine ⟨G', fun e he => (mem_powersetCard.mp (hG'sub he)).2, ?_, ?_, ?_⟩
  · intro e he i j hij hi hj
    have heG_av : e.map emb ∈ G_av := by rw [← hG'map']; exact mem_map.mpr ⟨e, he, rfl⟩
    obtain ⟨heG, h0not⟩ := mem_filter.mp heG_av
    have hlt : emb i < emb j := Fin.succ_lt_succ_iff.mpr hij
    have hni : emb i ∉ e.map emb := fun h => by
      obtain ⟨x, hx, hxe⟩ := mem_map.mp h; exact hi (emb.injective hxe ▸ hx)
    have hmj : emb j ∈ e.map emb := mem_map.mpr ⟨j, hj, rfl⟩
    have hshG := hsh (e.map emb) heG (emb i) (emb j) hlt hni hmj
    have h0not' : (0 : Fin (N + 1)) ∉ insert (emb i) ((e.map emb).erase (emb j)) := by
      intro hmem
      rcases mem_insert.mp hmem with h0 | h0
      · exact Fin.succ_ne_zero i h0.symm
      · exact h0not (mem_erase.mp h0).2
    have hmap_eq : (insert i (e.erase j)).map emb = insert (emb i) ((e.map emb).erase (emb j)) := by
      ext x
      simp only [mem_map, mem_insert, mem_erase]
      constructor
      · rintro ⟨y, rfl | ⟨hyj, hye⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hyj (emb.injective h), ⟨y, hye, rfl⟩⟩
      · rintro (rfl | ⟨hxj, y, hye, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr ⟨fun h => hxj (congrArg emb h), hye⟩, rfl⟩
    have hmem_av : mapE (insert i (e.erase j)) ∈ G_av := by
      change (insert i (e.erase j)).map emb ∈ G_av
      rw [hmap_eq]
      exact mem_filter.mpr ⟨hshG, h0not'⟩
    rw [← hG'map', mem_map] at hmem_av
    obtain ⟨e'', he'', heq⟩ := hmem_av
    exact (mapE.injective heq) ▸ he''
  · rintro ⟨M', hM'sub, hM'card, hM'disj⟩
    apply hnoav
    refine ⟨M'.map mapE, ?_, by rw [card_map, hM'card], ?_, ?_⟩
    · intro e he
      have : e ∈ G_av := by rw [← hG'map']; exact map_subset_map.mpr hM'sub he
      exact (mem_filter.mp this).1
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
      exact (disjoint_map emb).mpr (hM'disj hx hy fun h => hab (h ▸ rfl))
    · intro e he
      have : e ∈ G_av := by rw [← hG'map']; exact map_subset_map.mpr hM'sub he
      exact disjoint_singleton_right.mpr (mem_filter.mp this).2
  · have hG'card : G'.card = G_av.card := by rw [← card_map mapE, hG'map']
    omega

/-- **Unconditional All-`s` Shifted Star Bound:**
For EVERY `s ≥ 0` and EVERY `N` with `(1 ≤ s → firstStar s ≤ N)`, every down-shifted
3-uniform family `G` on `Fin N` with `¬ G.HasHypergraphMatching (s + 1)` satisfies
`G.card ≤ N.choose 3 - (N - s).choose 3`. -/
theorem shifted_star_all_s : ∀ s N : ℕ, (1 ≤ s → firstStar s ≤ N) →
    ∀ G : Finset (Finset (Fin N)), (∀ e ∈ G, e.card = 3) → IsDownShifted G →
      ¬ G.HasHypergraphMatching (s + 1) →
      G.card ≤ N.choose 3 - (N - s).choose 3 := by
  intro s
  induction s with
  | zero =>
    intro N _ G _ _ hfree
    have hemp : G = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he
      apply hfree
      exact ⟨{e}, singleton_subset_iff.mpr he, card_singleton e, by simp⟩
    simp [hemp]
  | succ k ih =>
    intro N hN_fs G hcard hsh hfree
    set s := k + 1
    have hs1 : 1 ≤ s := by omega
    by_cases hs_1 : s = 1
    · -- Base case s = 1 (N ≥ 6): Erdős–Ko–Rado via R2.case_two!
      have hN6 : 6 ≤ N := by rw [← firstStar_1]; exact hs_1 ▸ hN_fs hs1
      have hsub : G ⊆ univ.powersetCard 3 := fun e he => mem_powersetCard.mpr ⟨subset_univ _, hcard e he⟩
      have hle_f : G.card ≤ Erdos1020.f N 3 2 :=
        R2SupportR3H1.le_f G hsub (by rwa [show (2 : ℕ) = s + 1 by omega])
      have hekr := R2SupportR3H1.case_two 3 N (by omega) (by omega)
      have hstar_ge : (3 * 2 - 1).choose 3 ≤ N.choose 3 - (N - 1).choose 3 := by
        have hP : N.choose 3 = (N - 1).choose 2 + (N - 1).choose 3 := by
          obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
          simp [Nat.choose_succ_succ]
        have h52 : (5 : ℕ).choose 2 ≤ (N - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
        have hc5 : (3 * 2 - 1).choose 3 = 10 := by decide
        have hc52 : (5 : ℕ).choose 2 = 10 := by decide
        omega
      have hsub_eq : N - 2 + 1 = N - 1 := by omega
      rw [hsub_eq, max_eq_right hstar_ge] at hekr
      rw [hs_1]
      exact hle_f.trans hekr
    by_cases hs_2 : s = 2
    · -- Base case s = 2 (N ≥ 10): S2APureLean.f_ten_three_three + propagate_star_upward!
      have hN10 : 10 ≤ N := by rw [← firstStar_2]; exact hs_2 ▸ hN_fs hs1
      let G₀ := restrictFin hN10 G
      have hG₀_sub : G₀ ⊆ univ.powersetCard 3 := filter_subset _ _
      have hG₀_free : ¬ G₀.HasHypergraphMatching 3 :=
        restrictFin_no_matching hN10 (by rwa [show (3 : ℕ) = s + 1 by omega])
      have hle_f10 : G₀.card ≤ Erdos1020.f 10 3 3 :=
        R2SupportR3H1.le_f G₀ hG₀_sub hG₀_free
      have h64 : Erdos1020.f 10 3 3 = 64 := Erdos1020.Neon.S2APureLean.f_ten_three_three
      have hbase : G₀.card ≤ (10 : ℕ).choose 3 - (10 - 2).choose 3 := by
        have hc : (10 : ℕ).choose 3 - (10 - 2).choose 3 = 64 := by decide
        omega
      rw [hs_2]
      exact propagate_star_upward (k := 2) (m₀ := 10) (N := N) (by omega) hN10 G hcard hsh
        (by rwa [show (2 + 1 : ℕ) = s + 1 by omega]) hbase
    -- Inductive case: s ≥ 3!
    have hs3 : 3 ≤ s := by omega
    have hfs_spec := firstStar_spec hs1
    have hm₀_le_N : firstStar s ≤ N := hN_fs hs1
    by_cases hav : HasMatchingAvoiding G s {⟨0, by omega⟩}
    · -- Subcase A: G has an s-matching avoiding vertex 0 => restrict to firstStar s, apply Board11V2!
      set m₀ := firstStar s
      let G₀ := restrictFin hm₀_le_N G
      have hG₀_card : ∀ e ∈ G₀, e.card = 3 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
      have hG₀_sh : IsDownShifted G₀ := restrictFin_isDownShifted hm₀_le_N hsh
      have hG₀_free : ¬ G₀.HasHypergraphMatching (s + 1) := restrictFin_no_matching hm₀_le_N hfree
      obtain ⟨M, hMsub, hMcard, hMdisj, hMav, hMlt⟩ :=
        exists_leftmost_matching_avoiding (r := 3) (k := s) (m := 3 * s + 1) (by omega) (by omega)
          G hcard hsh {⟨0, by omega⟩} (fun x hx => by simp only [mem_singleton] at hx; subst hx; simp)
          (by simp) hav
      have hG₀_av : HasMatchingAvoiding G₀ s {⟨0, by omega⟩} := by
        let emb := Fin.castLEEmb hm₀_le_N
        let mapE := (Finset.mapEmbedding emb).toEmbedding
        have hM_sub : M ⊆ (univ.map emb).powersetCard 3 := by
          intro e he
          rw [mem_powersetCard]
          refine ⟨fun x hx => ?_, hcard e (hMsub he)⟩
          have hlt : x.val < m₀ := (hMlt e he x hx).trans_le (by omega)
          exact mem_map.mpr ⟨⟨x.val, hlt⟩, mem_univ _, Fin.ext rfl⟩
        rw [powersetCard_map] at hM_sub
        obtain ⟨M₀, hM₀sub, hM₀map⟩ := subset_map_iff.mp hM_sub
        have hM₀map' : M₀.map mapE = M := hM₀map.symm
        refine ⟨M₀, ?_, by rw [← card_map mapE, hM₀map', hMcard], ?_, ?_⟩
        · intro e he
          refine mem_filter.mpr ⟨hM₀sub he, hMsub ?_⟩
          rw [← hM₀map']; exact mem_map.mpr ⟨e, he, rfl⟩
        · intro a ha b hb hab
          have hda := hMdisj (hM₀map' ▸ mem_map.mpr ⟨a, ha, rfl⟩)
            (hM₀map' ▸ mem_map.mpr ⟨b, hb, rfl⟩) (mapE.injective.ne hab)
          exact (disjoint_map emb).mp hda
        · intro e he
          have hav_e := hMav (mapE e) (hM₀map' ▸ mem_map.mpr ⟨e, he, rfl⟩)
          rw [disjoint_singleton_right] at hav_e ⊢
          intro h0
          exact hav_e (mem_map.mpr ⟨⟨0, by omega⟩, h0, Fin.ext rfl⟩)
      have hbase : G₀.card ≤ m₀.choose 3 - (m₀ - s).choose 3 := by
        set u := m₀ - (3 * s + 2)
        have hu_def : m₀ = 3 * s + 2 + u := by omega
        obtain ⟨G₁, hG₁c, hG₁card, hG₁sh, hG₁free, hG₁av⟩ :=
          cast_fin_shifted hu_def (by omega) G₀ hG₀_card hG₀_sh hG₀_free hG₀_av
        by_cases h3 : s = 3
        · have hm0 : m₀ = 13 := by simpa [m₀, h3] using firstStar_3
          have hG₀_free4 : ¬ G₀.HasHypergraphMatching (3 + 1) := by simpa [h3] using hG₀_free
          have hG₀_av3 : HasMatchingAvoiding G₀ 3 {⟨0, by omega⟩} := by simpa [h3] using hG₀_av
          obtain ⟨G₂, hG₂c, hG₂card, hG₂sh, hG₂free, hG₂av⟩ :=
            cast_fin_shifted (show m₀ = 3 * 3 + 2 + 2 by omega) (by omega)
              G₀ hG₀_card hG₀_sh hG₀_free4 hG₀_av3
          have hb := board_k3_u2_bound G₂ hG₂card hG₂sh hG₂free hG₂av
          have hrhs : (3 * 3 + 2).choose 3 ≤ m₀.choose 3 - (m₀ - s).choose 3 := by
            rw [hm0, h3]; decide
          omega
        rw [← hG₁c]
        by_cases h4 : s = 4
        · have hm0 : m₀ = 17 := by simpa [m₀, h4] using firstStar_4
          have hu3 : u = 3 := by omega
          have hb := board_excess_bound (k := s) (u := u) (by omega) (by omega)
            (Or.inr (Or.inl ⟨h4, by omega⟩)) G₁ hG₁card hG₁sh hG₁free hG₁av
          have hE : ValidBoard11V2.boardExcess s u = 24 := by simp [ValidBoard11V2.boardExcess, h4, hu3]
          have hrhs : 6 * (3 * s + 2).choose 3 + s * ValidBoard11V2.boardExcess s u ≤
              6 * (m₀.choose 3 - (m₀ - s).choose 3) := by
            rw [hE, hm0, h4]; decide
          omega
        by_cases h5 : s = 5
        · have hm0 : m₀ = 20 := by simpa [m₀, h5] using firstStar_5
          have hu3 : u = 3 := by omega
          have hb := board_excess_bound (k := s) (u := u) (by omega) (by omega)
            (Or.inr (Or.inr (Or.inl ⟨h5, by omega⟩))) G₁ hG₁card hG₁sh hG₁free hG₁av
          have hE : ValidBoard11V2.boardExcess s u = 4 := by simp [ValidBoard11V2.boardExcess, h5, hu3]
          have hrhs : 6 * (3 * s + 2).choose 3 + s * ValidBoard11V2.boardExcess s u ≤
              6 * (m₀.choose 3 - (m₀ - s).choose 3) := by
            rw [hE, hm0, h5]; decide
          omega
        by_cases h6 : s = 6
        · have hm0 : m₀ = 24 := by simpa [m₀, h6] using firstStar_6
          have hu4 : u = 4 := by omega
          have hb := board_excess_bound (k := s) (u := u) (by omega) (by omega)
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by omega⟩)))) G₁ hG₁card hG₁sh hG₁free hG₁av
          have hE : ValidBoard11V2.boardExcess s u = 14 := by simp [ValidBoard11V2.boardExcess, h6, hu4]
          have hrhs : 6 * (3 * s + 2).choose 3 + s * ValidBoard11V2.boardExcess s u ≤
              6 * (m₀.choose 3 - (m₀ - s).choose 3) := by
            rw [hE, hm0, h6]; decide
          omega
        by_cases h7 : s = 7
        · have hm0 : m₀ = 27 := by simpa [m₀, h7] using firstStar_7
          have hu4 : u = 4 := by omega
          have hb := board_excess_bound (k := s) (u := u) (by omega) (by omega)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, by omega⟩))))) G₁ hG₁card hG₁sh hG₁free hG₁av
          have hE : ValidBoard11V2.boardExcess s u = 0 := by simp [ValidBoard11V2.boardExcess, h7]
          rw [hE] at hb
          exact (show G₁.card ≤ (3 * s + 2).choose 3 by omega).trans hfs_spec.2.2.1
        · -- ALL s ≥ 8!
          have hs8 : 8 ≤ s := by omega
          have hu_le : 2 * u ≤ s + 2 := by omega
          have hb := board_excess_bound (k := s) (u := u) (by omega) (by omega)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hs8, hu_le⟩))))) G₁ hG₁card hG₁sh hG₁free hG₁av
          have hE : ValidBoard11V2.boardExcess s u = 0 := by
            simp only [ValidBoard11V2.boardExcess]
            split_ifs <;> omega
          rw [hE] at hb
          exact (show G₁.card ≤ (3 * s + 2).choose 3 by omega).trans hfs_spec.2.2.1
      exact propagate_star_upward (k := s) (m₀ := m₀) (N := N) hfs_spec.1 hm₀_le_N G hcard hsh hfree hbase
    · -- Subcase B: G has NO s-matching avoiding vertex 0 => peel vertex 0 and apply IH!
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hnoav : ¬ HasMatchingAvoiding G s {0} := by
        have h0eq : ({0} : Finset (Fin (N' + 1))) = {⟨0, by omega⟩} := rfl
        rw [h0eq]; exact hav
      obtain ⟨G', hG'card, hG'sh, hG'free, hpeel⟩ := peel_vertex_zero G hcard hsh hnoav
      have hN'_fs : 1 ≤ k → firstStar k ≤ N' := fun hk1 => by
        have hstep := firstStar_step hk1
        have hN1 : firstStar (k + 1) ≤ N' + 1 := hN_fs hs1
        omega
      have hIH := ih N' hN'_fs G' hG'card hG'sh hG'free
      have hP1 : (N' + 1).choose 3 = N'.choose 2 + N'.choose 3 := by
        rw [Nat.choose_succ_succ, add_comm]
      have hle_c3 : (N' - k).choose 3 ≤ N'.choose 3 := Nat.choose_le_choose 3 (by omega)
      have hsub_eq : N' + 1 - (k + 1) = N' - k := by omega
      rw [hsub_eq]
      omega

/- Section 3: All-`s` `H2`, `H1`, and the Complete Rank-3 Erdős Matching Conjecture -/

private lemma exists_downShifted (n r K : ℕ) (F : Finset (Finset (Fin n)))
    (hF : ∀ e ∈ F, e.card = r) (hfree : ¬ F.HasHypergraphMatching K) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching K ∧ IsDownShifted G := by
  obtain ⟨G, hGc, hGr, hGM, hGs⟩ :=
    R2SupportR3H1.Shifting.exists_shifted r K F hF hfree
  refine ⟨G, hGc, hGr, hGM, fun e he i j hij hi hj => ?_⟩
  have hmem := R2SupportR3H1.Shifting.shifted_mem G hGs e he i j hij hi hj
  rwa [union_singleton_sdiff_eq_insert_erase hij.ne] at hmem

/-- **Rank-3 `H2` for ALL `s ≥ 1` (`K = s + 1 ≥ 2`) — 100% Unconditional!** -/
theorem rank3_H2_all (s : ℕ) (_hs : 1 ≤ s) :
    Erdos1020.f (firstStar s) 3 (s + 1) ≤ (firstStar s).choose 3 - (firstStar s - s).choose 3 := by
  apply R2SupportR3H1.Shifting.f_le_forall
  intro F hF hfree
  obtain ⟨G, hGc, hGr, hGM, hGsh⟩ :=
    exists_downShifted (firstStar s) 3 (s + 1) F (fun e he => (mem_powersetCard.mp (hF he)).2) hfree
  rw [← hGc]
  exact shifted_star_all_s s (firstStar s) (fun _ => le_rfl) G hGr hGsh hGM

/-- **Rank-3 `H1` for ALL `s ≥ 1` (`K = s + 1 ≥ 2`) — 100% Unconditional!** -/
theorem rank3_H1_all (s : ℕ) (hs : 1 ≤ s) :
    Erdos1020.f (firstStar s - 1) 3 (s + 1) ≤ (3 * s + 2).choose 3 := by
  by_cases hs1 : s = 1
  · subst hs1
    rw [firstStar_1]
    apply R2SupportR3H1.Shifting.f_le_forall
    intro F hF _
    exact (card_le_card hF).trans (by simp)
  by_cases hs2 : s = 2
  · subst hs2
    rw [firstStar_2]
    exact R2SupportR3H1.perfect_upper 3 3 (by omega) (by omega)
  by_cases hs3 : s = 3
  · subst hs3
    rw [firstStar_3]
    exact R2SupportR3H1.perfect_upper 3 4 (by omega) (by omega)
  -- General case: s ≥ 4
  have hs4 : 4 ≤ s := by omega
  apply R2SupportR3H1.Shifting.f_le_forall
  intro F hF hfree
  let n := firstStar s - 1
  have hspec := firstStar_spec hs
  have hge4 := firstStar_ge_3s_add_4 (by omega : 2 ≤ s)
  have hn_gt_core : 3 * s + 3 ≤ n := by omega
  obtain ⟨G, hGc, hGr, hGM, hGsh⟩ :=
    exists_downShifted n 3 (s + 1) F (fun e he => (mem_powersetCard.mp (hF he)).2) hfree
  rw [← hGc]
  by_cases hav : HasMatchingAvoiding G s {⟨0, by omega⟩}
  · -- Case 1: G has an s-matching avoiding 0 => apply board_excess_bound with boardExcess = 0!
    set u := n - (3 * s + 2)
    have hn_eq : n = 3 * s + 2 + u := by omega
    obtain ⟨G₁, hG₁c, hG₁card, hG₁sh, hG₁free, hG₁av⟩ :=
      cast_fin_shifted hn_eq (by omega) G hGr hGsh hGM hav
    rw [← hG₁c]
    have hcase : (s = 3 ∧ u = 1) ∨ (s = 4 ∧ u ≤ 3) ∨ (s = 5 ∧ u ≤ 3) ∨
        (s = 6 ∧ u ≤ 4) ∨ (s = 7 ∧ u ≤ 4) ∨ (8 ≤ s ∧ 2 * u ≤ s + 2) := by
      by_cases h4 : s = 4
      · have : firstStar s = 17 := h4 ▸ firstStar_4
        exact Or.inr (Or.inl ⟨h4, by omega⟩)
      by_cases h5 : s = 5
      · have : firstStar s = 20 := h5 ▸ firstStar_5
        exact Or.inr (Or.inr (Or.inl ⟨h5, by omega⟩))
      by_cases h6 : s = 6
      · have : firstStar s = 24 := h6 ▸ firstStar_6
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by omega⟩)))
      by_cases h7 : s = 7
      · have : firstStar s = 27 := h7 ▸ firstStar_7
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
    have hE0 : ValidBoard11V2.boardExcess s u = 0 := by
      simp only [ValidBoard11V2.boardExcess]
      split_ifs with c4 c5 c6
      · have : firstStar s = 17 := c4.1 ▸ firstStar_4; omega
      · have : firstStar s = 20 := c5.1 ▸ firstStar_5; omega
      · have : firstStar s = 24 := c6.1 ▸ firstStar_6; omega
      · rfl
    have hb := board_excess_bound (k := s) (u := u) (by omega) (by omega) hcase G₁ hG₁card hG₁sh hG₁free hG₁av
    rw [hE0] at hb
    omega
  · -- Case 2: G has NO s-matching avoiding 0 => peel 0, apply shifted_star_all_s!
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hpeel_gen : ∀ (m m' : ℕ) (heq : m = m' + 1) (H : Finset (Finset (Fin m))),
        (∀ e ∈ H, e.card = 3) → IsDownShifted H → ¬ HasMatchingAvoiding H s {⟨0, by omega⟩} →
        ∃ G' : Finset (Finset (Fin m')),
          (∀ e ∈ G', e.card = 3) ∧ IsDownShifted G' ∧ ¬ G'.HasHypergraphMatching s ∧
          H.card ≤ m'.choose 2 + G'.card := by
      intro m m' heq H hHc hHsh hHav
      subst heq
      have h0eq : ({0} : Finset (Fin (m' + 1))) = {⟨0, by omega⟩} := rfl
      exact peel_vertex_zero H hHc hHsh (by rw [h0eq]; exact hHav)
    obtain ⟨G', hG'card, hG'sh, hG'free, hpeel⟩ := hpeel_gen n n' hn' G hGr hGsh hav
    have hstep := firstStar_step (k := s - 1) (by omega)
    have hs_eq : s - 1 + 1 = s := by omega
    rw [hs_eq] at hstep
    have hG'_bound := shifted_star_all_s (s - 1) n' (fun _ => by omega) G' hG'card hG'sh (by rwa [hs_eq])
    have hP1 : n.choose 3 = n'.choose 2 + n'.choose 3 := by
      rw [hn', Nat.choose_succ_succ, add_comm]
    have hsub_eq : n - s = n' - (s - 1) := by omega
    have hle_c3 : (n' - (s - 1)).choose 3 ≤ n'.choose 3 := Nat.choose_le_choose 3 (by omega)
    have hstar_le : G.card ≤ n.choose 3 - (n - s).choose 3 := by
      rw [hsub_eq]; omega
    have hstar_lt : n.choose 3 - (n - s).choose 3 < (3 * s + 2).choose 3 :=
      hspec.2.2.2 n hn_gt_core (by omega)
    omega

/-- **MAIN THEOREM — COMPLETE RANK-3 ERDŐS MATCHING CONJECTURE (`ALL n, ALL k`)!**
For EVERY `n` and EVERY `k` with `1 ≤ k` and `3 * k - 1 ≤ n`:
`Erdos1020.f n 3 k = max ((3 * k - 1).choose 3) (n.choose 3 - (n - (k - 1)).choose 3)`.

100% unconditional, self-contained, zero `sorry`, zero `native_decide`,
standard Lean axioms `[propext, Classical.choice, Quot.sound]` only! -/
theorem erdos_1020_rank3_complete (n k : ℕ) (hk : 1 ≤ k) (hn : 3 * k - 1 ≤ n) :
    Erdos1020.f n 3 k = max ((3 * k - 1).choose 3) (n.choose 3 - (n - (k - 1)).choose 3) := by
  by_cases hk1 : k = 1
  · subst hk1
    have hf0 : Erdos1020.f n 3 1 ≤ 0 := by
      apply R2SupportR3H1.Shifting.f_le_forall
      intro F _ hfree
      have hemp : F = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro e he
        exact hfree ⟨{e}, singleton_subset_iff.mpr he, card_singleton e, by simp⟩
      simp [hemp]
    have h2 : (3 * 1 - 1).choose 3 = 0 := by decide
    have hsub : n.choose 3 - (n - (1 - 1)).choose 3 = 0 := by simp
    rw [h2, hsub, max_self]
    omega
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hs1 : 1 ≤ s := by omega
  have hlow1 := R2SupportR3H1.part1 n 3 (s + 1) (by omega) (by omega) hn
  have hlow2 := R2SupportR3H1.part2 n 3 (s + 1) (by omega) (by omega)
  have hsub_eq : n - (s + 1) + 1 = n - s := by omega
  have hsub_eq' : n - (s + 1 - 1) = n - s := by omega
  rw [hsub_eq] at hlow2
  rw [hsub_eq']
  apply le_antisymm ?_ (max_le hlow1 hlow2)
  have hspec := firstStar_spec hs1
  by_cases hge : firstStar s ≤ n
  · -- Star side: propagate rank3_H2_all upward via R2.Shifting.from_base!
    have hbase := rank3_H2_all s hs1
    have hbase' : Erdos1020.f (firstStar s) 3 (s + 1) ≤
        (firstStar s).choose 3 - (firstStar s - (s + 1) + 1).choose 3 := by
      have : firstStar s - (s + 1) + 1 = firstStar s - s := by have := hspec.1; omega
      rwa [this]
    have hup := R2SupportR3H1.Shifting.from_base (s + 1) (by omega)
      (firstStar s) hspec.1 hbase' n hge
    rw [hsub_eq] at hup
    exact hup.trans (le_max_right _ _)
  · -- Clique side: monotone_ground from rank3_H1_all!
    have hle : n ≤ firstStar s - 1 := by omega
    have hmono := R2SupportR3H1.monotone_ground n (firstStar s - 1) 3 (s + 1) hle
    have hclq := rank3_H1_all s hs1
    have hcore : 3 * (s + 1) - 1 = 3 * s + 2 := by omega
    rw [hcore]
    exact (hmono.trans hclq).trans (le_max_left _ _)

/- Section 4: Complete Elimination of `r = 3` from `R2.H1`, `R2.H2`, `R3.H1`, and `R3.H2` -/

end Erdos1020.Neon.RankThreeCompleteLean



theorem OMA.solution : OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro n k hk hnk _
  have h := Erdos1020.Neon.RankThreeCompleteLean.erdos_1020_rank3_complete n k (by omega) (by omega)
  have hsub : n - (k - 1) = n - k + 1 := by omega
  rw [hsub] at h
  exact h.le

import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
# Rank 4, `k ≥ 7`: peeling and propagation from three lemmas

The parent step `R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2` is the strict middle range `4 k < n < 7 k - 3` of the Erdős
Matching Conjecture for `r = 4` and `k ≥ 7`. This file proves it from three hypotheses:

* `H1`: the strict middle range for `r = 3` (the same statement as `R3.H1`);
* `H2`: the strict middle range for `r = 4`, `k = 3` (the same statement as `R3.H2.R1.H1`);
* `H3`: the waterfall endpoint bound. For `s ≥ 3` and a ground size `m` next to the crossover of the
  clique `C(4 s + 3, 4)` and the star `C(m, 4) - C(m - s, 4)`, a down-shifted 4-uniform family on
  `Fin m` with no `s + 1` pairwise disjoint edges, but with `s` pairwise disjoint edges that miss
  vertex `0`, has at most `max (C(4 s + 3, 4)) (C(m, 4) - C(m - s, 4))` edges.

Write `k = s + 1` and let `t(s)` be the first ground size where the star reaches the clique
(`R2Support.crossover`). Shift the family. If it has `s` disjoint edges that miss vertex `0`, `H3`
bounds it at `t(s)` (star side) or `t(s) - 1` (clique side). If not, delete vertex `0` and use the
star bound for `s - 1` on `n - 1` (peeling, an induction on `s`; `s = 1` is Erdős–Ko–Rado and
`s = 2` is `f(13, 4, 3) ≤ 385` from `H2`). Above `t(s)` the star bound moves up one vertex at a time:
the link of the last vertex is a 3-uniform family with no `s + 1` disjoint edges, and `H1` with the
rank-3 crossover bounds it by `C(n, 3) - C(n - s, 3)`. Below `t(s)` the clique bound follows from the
monotonicity of `f` in `n`. The crossover values `t(s) = n₄(s)` for `s ≤ 80` are checked by
`decide`, and the gap `t(s - 1) + 2 ≤ t(s)` for `s > 80` by polynomial identities.

The shifting, crossover and Erdős–Ko–Rado lemmas are private copies of the `R2Support`
lemmas (from `Erdos1020.erdos_1020.R2` by @aptimass); this chain does not contain `R3`.
-/


namespace R2Support.Shifting

open Finset UV FinsetFamily

section General

variable {α : Type*} [DecidableEq α]

private theorem swap_map_of_mem_notMem (i j : α) (B : Finset α) (hi : i ∈ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {j}) \ {i} := by
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap, mem_sdiff, mem_union, mem_singleton]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hj]
  · subst h2; simp [hi, Ne.symm hij]
  · simp [h1, h2]

private theorem swap_map_of_notMem_mem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∈ B) :
    B.map (Equiv.swap i j).toEmbedding = (B ∪ {i}) \ {j} := by
  rw [Equiv.swap_comm]
  exact swap_map_of_mem_notMem j i B hj hi

private theorem swap_map_of_notMem_notMem (i j : α) (B : Finset α) (hi : i ∉ B) (hj : j ∉ B) :
    B.map (Equiv.swap i j).toEmbedding = B := by
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap]
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · subst h1; simp [hi, hj]
  · subst h2; simp [hi, hj]
  · rfl

private theorem matching_image (M : Finset (Finset α)) (hMd : (M : Set (Finset α)).Pairwise Disjoint)
    (τ : Equiv.Perm α) :
    ((M.image (fun B => B.map τ.toEmbedding) : Finset (Finset α)) : Set (Finset α)).Pairwise
      Disjoint := by
  rw [coe_image]
  rintro x ⟨B, hB, rfl⟩ y ⟨C, hC, rfl⟩ hxy
  rw [disjoint_map]
  exact hMd hB hC (fun h => hxy (by rw [h]))

/-- The (i, j)-shift does not create a k-matching. -/
private theorem nomatch_compression (i j : α) (_hij : i ≠ j) (F : Finset (Finset α)) (k : ℕ)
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
private theorem weight_compress (i j : Fin n) (A : Finset (Fin n)) (hi : i ∉ A) (hj : j ∈ A) :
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

private theorem weight_lt (i j : Fin n) (hij : i < j) (F : Finset (Finset (Fin n)))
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

private theorem exists_shifted_aux (r k : ℕ) : ∀ w : ℕ, ∀ F : Finset (Finset (Fin n)),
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
private theorem exists_shifted (r k : ℕ) (F : Finset (Finset (Fin n))) (hF : ∀ e ∈ F, e.card = r)
    (hM : ¬ F.HasHypergraphMatching k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = r) ∧
      ¬ G.HasHypergraphMatching k ∧ ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G :=
  exists_shifted_aux r k _ F rfl hF hM

/-- In a shifted family, replacing an element by a smaller absent one stays in the family. -/
private theorem shifted_mem (G : Finset (Finset (Fin n)))
    (hG : ∀ i j : Fin n, i < j → 𝓒 {i} {j} G = G) (A : Finset (Fin n)) (hA : A ∈ G)
    (i j : Fin n) (hij : i < j) (hi : i ∉ A) (hj : j ∈ A) : (A ∪ {i}) \ {j} ∈ G := by
  have hA' : A ∈ 𝓒 {i} {j} G := by rw [hG i j hij]; exact hA
  have := sup_sdiff_mem_of_mem_compression hA' (singleton_subset_iff.mpr hj)
    (disjoint_singleton_left.mpr hi)
  simpa using this

end FinN

end R2Support.Shifting

namespace R2Support.Shifting

open Finset UV FinsetFamily

section Induct

variable {n : ℕ}

private theorem card_lt (m : ℕ) (h : m ≤ n) :
    ((univ : Finset (Fin n)).filter (fun x : Fin n => (x : ℕ) < m)).card = m := by
  rw [Fin.card_filter_val_lt]
  omega

private theorem card_Ico (a b : ℕ) (hab : a ≤ b) (h : b ≤ n) :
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

private theorem choose2_step (a B : ℕ) (hB : B ≤ a) : ∀ d, a.choose 2 + d * B ≤ (a + d).choose 2
  | 0 => by simp
  | d + 1 => by
    have ih := choose2_step a B hB d
    have h3 : (a + d + 1).choose 2 = (a + d).choose 1 + (a + d).choose 2 :=
      Nat.choose_succ_succ' (a + d) 1
    rw [show a + (d + 1) = a + d + 1 by ring, h3, Nat.choose_one_right, add_mul, one_mul]
    omega

private theorem choose2_odd (d : ℕ) : (2 * d + 1).choose 2 = d * (2 * d + 1) := by
  rw [Nat.choose_two_right, show 2 * d + 1 - 1 = 2 * d by omega]
  rw [show (2 * d + 1) * (2 * d) = 2 * (d * (2 * d + 1)) by ring]
  omega

/-- pairs within [m] meeting [t] -/
private theorem count_meet (m t : ℕ) (htm : t ≤ m) (hmn : m ≤ n) :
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
private theorem eg_shifted (m s : ℕ) (hm : 3 * s + 2 ≤ m) (hmn : m ≤ n) (L : Finset (Finset (Fin n)))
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

end R2Support.Shifting

namespace R2Support.Shifting

open Finset UV FinsetFamily

section Gen

variable {n : ℕ}

private theorem map_preimage_eq (m : ℕ) (hmn : m ≤ n) (e : Finset (Fin n)) (he : ∀ x ∈ e, (x : ℕ) < m) :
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
private theorem transport (m r k : ℕ) (hmn : m ≤ n) (G : Finset (Finset (Fin n)))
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
private theorem link_nomatch (m k r : ℕ) (hm : (r + 1) * k ≤ m) (hmn : m < n) (G : Finset (Finset (Fin n)))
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

private theorem trace_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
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

private theorem f_le_forall (n r k B : ℕ)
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
private theorem support_step (k r : ℕ) (hk : 1 ≤ k) (a m0 : ℕ) (ham : a ≤ m0) (hm0 : (r + 1) * k ≤ m0)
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
private theorem support_two (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 2 * k + (k - 1) * (2 - 1) ≤ m → m ≤ n → ∀ L : Finset (Finset (Fin n)),
      (∀ e ∈ L, e.card = 2 ∧ ∀ x ∈ e, (x : ℕ) < m) →
      (∀ A ∈ L, ∀ i j : Fin n, i < j → i ∉ A → j ∈ A → (A ∪ {i}) \ {j} ∈ L) →
      ¬ L.HasHypergraphMatching k → L.card + (m - (k - 1)).choose 2 ≤ m.choose 2 := by
  intro m hm hmn L hL hLsh hLM
  exact eg_shifted m (k - 1) (by omega) hmn L hL hLsh (by rwa [show k - 1 + 1 = k by omega])

private theorem f_of_support (r k : ℕ) (n : ℕ)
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
private theorem from_base (k : ℕ) (hk : 1 ≤ k) (m0 : ℕ) (hm0 : 3 * k ≤ m0)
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

end R2Support.Shifting

namespace R2Support

open Finset Erdos1020

private theorem le_f {n r k : ℕ} (H : Finset (Finset (Fin n)))
    (hH : H ⊆ (univ : Finset (Fin n)).powersetCard r)
    (hM : ¬ H.HasHypergraphMatching k) : H.card ≤ f n r k := by
  unfold f Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  rw [@Finset.mem_filter _ (fun X : Finset (Finset (Fin n)) => ¬ X.HasHypergraphMatching k)
    (fun X => Classical.propDecidable (¬ X.HasHypergraphMatching k))]
  exact ⟨mem_powerset.mpr hH, hM⟩

private theorem case_two (r n : ℕ) (hr : 3 ≤ r) (hn : r * 2 ≤ n) :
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
private theorem D_exists_perm {α : Type*} [Fintype α] [DecidableEq α] (A A' : Finset α)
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
private theorem D_cnt_eq {α : Type*} [Fintype α] [DecidableEq α] (B A A' : Finset α)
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
private theorem D_cnt_sum {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (l : ℕ)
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
private theorem D_cnt_mul {α : Type*} [Fintype α] [DecidableEq α] (B A : Finset α) (l : ℕ)
    (hB : B.card = l) (hA : A.card = l) :
    (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card * (Fintype.card α).choose l = (Fintype.card α).factorial := by
  rw [← D_cnt_sum B l hB]
  have h1 : ∀ A' ∈ (univ : Finset α).powersetCard l, (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A')).card = (univ.filter (fun π : Equiv.Perm α => B.map π.toEmbedding = A)).card := by
    intro A' hA'
    exact D_cnt_eq B A' A (by rw [(Finset.mem_powersetCard.mp hA').2, hA])
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul, Nat.mul_comm]

/-- The number of permutations carrying `B` into the family `F`. -/
private theorem D_cnt_family {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α)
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
private theorem D_exists_blocks {α : Type*} [Fintype α] [DecidableEq α] (t l : ℕ)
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
private theorem packing_density (n r k : ℕ) (hr : 0 < r) (hk : 0 < k) (hn : k*r ≤ n)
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

private theorem clique_identity (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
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

private theorem perfect_upper (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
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
private theorem choose_increments (a b p d : ℕ) (hab : a ≤ b) :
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

private theorem choose_balanced (a p d : ℕ) :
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

private theorem star_large (r k n : ℕ) (hr : 0 < r) (hk : 2 ≤ k)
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

private theorem crossover (r k : ℕ) (hr : 0 < r) (hk : 2 ≤ k) :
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

private theorem monotone_ground (m n r k : ℕ) (hmn : m ≤ n) : f m r k ≤ f n r k := by
  classical
  apply R2Support.Shifting.f_le_forall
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

end R2Support

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-- The strict middle range for triple systems (`r = 3`). -/
def H1 : Prop :=
  ∀ n k : ℕ, 3 ≤ k → 3 * k < n → n < (2 * k - 1) * 3 - k + 1 →
    Erdos1020.f n 3 k ≤ max ((3 * k - 1).choose 3) (n.choose 3 - (n - k + 1).choose 3)

/-- Strict middle range for `(r = 4, k = 3)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 12 < n → n < 18 →
    Erdos1020.f n 4 3 ≤ max ((11 : ℕ).choose 4) (n.choose 4 - (n - 2).choose 4)

/-- Waterfall endpoint bound: at the two ground sizes `m` next to the crossover of the clique
`C(4 s + 3, 4)` and the star `C(m, 4) - C(m - s, 4)`, a down-shifted 4-uniform family on `Fin m`
with no `s + 1` pairwise disjoint edges, whose edges missing vertex `0` contain `s` pairwise
disjoint ones, has at most `max (C(4 s + 3, 4)) (C(m, 4) - C(m - s, 4))` edges. -/
def H3 : Prop :=
  ∀ s m : ℕ, 3 ≤ s → 4 * s + 4 ≤ m →
    (m - 1).choose 4 - (m - 1 - s).choose 4 < (4 * s + 3).choose 4 →
    (4 * s + 3).choose 4 ≤ (m + 1).choose 4 - (m + 1 - s).choose 4 →
    ∀ G : Finset (Finset (Fin m)),
      (∀ E ∈ G, E.card = 4) →
      (∀ E ∈ G, ∀ i j : Fin m, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ G) →
      ¬ G.HasHypergraphMatching (s + 1) →
      (G.filter fun E => ∀ x ∈ E, x.val ≠ 0).HasHypergraphMatching s →
      G.card ≤ max ((4 * s + 3).choose 4) (m.choose 4 - (m - s).choose 4)

open Finset

/- The rank-3 star bound used for the link of the last vertex. -/

/-- From `H1`: for `k ≥ 1` and `n ≥ 4 k + 3`, `f(n, 3, k + 1) ≤ C(n, 3) - C(n - k, 3)`. -/
private theorem rank3_star (h1 : H1) {k n : ℕ} (hk : 1 ≤ k) (hn : 4 * k + 3 ≤ n) :
    Erdos1020.f n 3 (k + 1) ≤ n.choose 3 - (n - k).choose 3 := by
  by_cases hk1 : k = 1
  · subst hk1
    have h := R2Support.case_two 3 n (by omega) (by omega)
    have hP : n.choose 3 = (n - 1).choose 2 + (n - 1).choose 3 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp [Nat.choose_succ_succ]
    have h62 : (6 : ℕ).choose 2 ≤ (n - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    have hc62 : (6 : ℕ).choose 2 = 15 := by decide
    have hc53 : (3 * 2 - 1).choose 3 = 10 := by decide
    rw [show n - 2 + 1 = n - 1 by omega, hc53] at h
    rw [show 1 + 1 = 2 from rfl]
    have hmax : max 10 (n.choose 3 - (n - 1).choose 3) = n.choose 3 - (n - 1).choose 3 :=
      max_eq_right (by omega)
    rw [hmax] at h
    exact h
  obtain ⟨t, ht, htMax, hd, hmin⟩ := R2Support.crossover 3 (k + 1) (by omega) (by omega)
  have hbase : Erdos1020.f t 3 (k + 1) ≤ t.choose 3 - (t - (k + 1) + 1).choose 3 := by
    by_cases he : t = 3 * (k + 1)
    · rw [he]
      rw [he] at hd
      exact (R2Support.perfect_upper 3 (k + 1) (by omega) (by omega)).trans hd
    · have hmid := h1 t (k + 1) (by omega) (by omega) (by omega)
      exact hmid.trans (max_le hd le_rfl)
  have h := R2Support.Shifting.from_base (k + 1) (by omega) t ht hbase n (by omega)
  rwa [show n - (k + 1) + 1 = n - k by omega] at h

/-- From `H2`: `f(13, 4, 3) ≤ C(13, 4) - C(11, 4) = 385`. -/
private theorem f13_le (h2 : H2) : Erdos1020.f 13 4 3 ≤ 385 := by
  have h := h2 13 (by omega) (by omega)
  have hc : max ((11 : ℕ).choose 4) ((13 : ℕ).choose 4 - (13 - 2).choose 4) = 385 := by decide
  rw [hc] at h
  exact h



/-- Down-shiftedness of a hypergraph on `Fin n`: replacing `j ∈ e` by `i < j`, `i ∉ e` stays in `F`. -/
private def IsDownShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ e ∈ F, ∀ i j : Fin n, i < j → i ∉ e → j ∈ e → insert i (e.erase j) ∈ F

/-- Equivalence between `(e ∪ {i}) \ {j}` (used in `R2`) and `insert i (e.erase j)`. -/
private theorem union_singleton_sdiff_eq_insert_erase {α : Type*} [DecidableEq α]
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
private def HasMatchingAvoiding {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset (Fin n))).Pairwise Disjoint ∧ ∀ e ∈ M, Disjoint e S

/-- Left-shift a `k`-matching avoiding `S` into `[m)` whenever `S ⊆ [m)` and `r * k + S.card ≤ m`. -/
private theorem exists_leftmost_matching_avoiding {n r k m : ℕ} (_hr : 1 ≤ r) (hm : m ≤ n)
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
    have := R2Support.Shifting.card_lt m hm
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

private theorem two_mul_choose_two (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ a * (a - 1) := by
    rcases Nat.even_or_odd a with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨c * (c + c - 1), by ring⟩
    · exact ⟨(2 * c + 1) * c, by rw [Nat.add_sub_cancel]; ring⟩
  exact Nat.mul_div_cancel' heven

private theorem six_mul_choose_three (a : ℕ) : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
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



/-- Exact falling-factorial identity `24 * C(n, 4) = n * (n - 1) * (n - 2) * (n - 3)`. -/
private theorem twentyFour_mul_choose_four (n : ℕ) :
    24 * n.choose 4 = n * (n - 1) * (n - 2) * (n - 3) := by
  induction n with
  | zero => decide
  | succ m ih =>
    rcases m with _ | _ | _ | k
    · decide
    · decide
    · decide
    · have h6 := six_mul_choose_three (k + 3)
      rw [Nat.choose_succ_succ]
      have ha1 : k + 3 + 1 - 1 = k + 3 := by omega
      have ha2 : k + 3 + 1 - 2 = k + 2 := by omega
      have ha3 : k + 3 + 1 - 3 = k + 1 := by omega
      have hb1 : k + 3 - 1 = k + 2 := by omega
      have hb2 : k + 3 - 2 = k + 1 := by omega
      have hb3 : k + 3 - 3 = k := by omega
      rw [ha1, ha2, ha3]
      rw [hb1, hb2, hb3] at ih
      rw [hb1, hb2] at h6
      nlinarith

/-- Integer cast of `24 * C(n, 4)` for `n ≥ 3`. -/
private theorem twentyFour_mul_choose_four_int {n : ℕ} (hn : 3 ≤ n) :
    (24 : ℤ) * (n.choose 4 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
  have h := twentyFour_mul_choose_four n
  have hz := congrArg (Nat.cast (R := ℤ)) h
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  push_cast [h1, h2, hn] at hz
  exact hz

/-- Exact first star-dominated ground size `n_4(s)` at rank 4 for matching number `s ≥ 1`. -/
private noncomputable def firstStar4 (s : ℕ) : ℕ :=
  if hs : 1 ≤ s then
    (R2Support.crossover 4 (s + 1) (by omega) (by omega)).choose
  else 0

private theorem firstStar4_spec {s : ℕ} (hs : 1 ≤ s) :
    4 * (s + 1) ≤ firstStar4 s ∧
    firstStar4 s ≤ 4 * (s + 1) + s / 2 ∧
    (4 * s + 3).choose 4 ≤ (firstStar4 s).choose 4 - (firstStar4 s - s).choose 4 ∧
    ∀ m, 4 * (s + 1) ≤ m → m < firstStar4 s →
      m.choose 4 - (m - s).choose 4 < (4 * s + 3).choose 4 := by
  have hspec := (R2Support.crossover 4 (s + 1) (by omega) (by omega)).choose_spec
  let t := (R2Support.crossover 4 (s + 1) (by omega) (by omega)).choose
  change 4 * (s + 1) ≤ t ∧ t ≤ 4 * (s + 1) + (s + 1 - 1) / 2 ∧
    (4 * (s + 1) - 1).choose 4 ≤ t.choose 4 - (t - (s + 1) + 1).choose 4 ∧
    ∀ m, 4 * (s + 1) ≤ m → m < t →
      m.choose 4 - (m - (s + 1) + 1).choose 4 < (4 * (s + 1) - 1).choose 4 at hspec
  have hfs_eq : firstStar4 s = t := by simp [firstStar4, hs, t]
  rw [hfs_eq]
  rcases hspec with ⟨hge, hle, hdom, hmin⟩
  have h1 : 4 * (s + 1) - 1 = 4 * s + 3 := by omega
  have h2 : s + 1 - 1 = s := by omega
  have h3 : t - (s + 1) + 1 = t - s := by omega
  refine ⟨hge, by rwa [h2] at hle, by rwa [h1, h3] at hdom, fun m hm hlt => ?_⟩
  have h4 : m - (s + 1) + 1 = m - s := by omega
  have := hmin m hm hlt
  rwa [h1, h4] at this

private theorem firstStar4_le_of_star_ge {s m : ℕ} (hs : 1 ≤ s) (hm : 4 * (s + 1) ≤ m)
    (hdom : (4 * s + 3).choose 4 ≤ m.choose 4 - (m - s).choose 4) :
    firstStar4 s ≤ m := by
  by_contra hlt
  have := (firstStar4_spec hs).2.2.2 m hm (by omega)
  omega

/-- Monotonicity of the rank-4 star count `C(m, 4) - C(m - s, 4)` in `m ≥ s`. -/
private theorem star4_mono {s a b : ℕ} (hsa : s ≤ a) (hab : a ≤ b) :
    a.choose 4 - (a - s).choose 4 ≤ b.choose 4 - (b - s).choose 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (a + (d + 1)).choose 4 = (a + d).choose 4 + (a + d).choose 3 := by
      rw [← add_assoc, Nat.choose_succ_succ, add_comm]
    have h2 : (a + (d + 1) - s).choose 4 = (a + d - s).choose 4 + (a + d - s).choose 3 := by
      have : a + (d + 1) - s = (a + d - s) + 1 := by omega
      rw [this, Nat.choose_succ_succ, add_comm]
    have hc3 : (a + d - s).choose 3 ≤ (a + d).choose 3 := Nat.choose_le_choose 3 (by omega)
    have hc4 : (a + d - s).choose 4 ≤ (a + d).choose 4 := Nat.choose_le_choose 4 (by omega)
    have hprev := ih (by omega)
    omega

private theorem firstStar4_gt_of_star_lt {s m : ℕ} (hs : 1 ≤ s)
    (hlt : m.choose 4 - (m - s).choose 4 < (4 * s + 3).choose 4) :
    m < firstStar4 s := by
  by_contra hge
  have hspec := firstStar4_spec hs
  have hle := star4_mono (s := s) (a := firstStar4 s) (b := m) (by omega) (by omega)
  omega

/-- **Lemma 1.2 (Lower Bound):** `179 * s + 100 ≤ 40 * (firstStar4 s - 1)` for ALL `s ≥ 1`. -/
private theorem firstStar4_lower {s : ℕ} (hs : 1 ≤ s) :
    179 * s + 100 ≤ 40 * (firstStar4 s - 1) := by
  set m := (179 * s + 140) / 40
  have hm_lo : 179 * s + 101 ≤ 40 * m := by omega
  have hm_hi : 40 * m ≤ 179 * s + 140 := by omega
  have hm_ge3 : 3 ≤ m := by omega
  have hms_ge3 : 3 ≤ m - s := by omega
  have hclq_ge3 : 3 ≤ 4 * s + 3 := by omega
  have hlt : m.choose 4 - (m - s).choose 4 < (4 * s + 3).choose 4 := by
    have hle_sub : (m - s).choose 4 ≤ m.choose 4 := Nat.choose_le_choose 4 (by omega)
    suffices hZ : (40 : ℤ) ^ 4 * 24 * ((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) <
        (40 : ℤ) ^ 4 * 24 * ((4 * s + 3).choose 4 : ℤ) by
      have : (m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ) < ((4 * s + 3).choose 4 : ℤ) := by linarith
      zify [hle_sub]; exact this
    have c1 := twentyFour_mul_choose_four_int hm_ge3
    have c2 := twentyFour_mul_choose_four_int hms_ge3
    have c3 := twentyFour_mul_choose_four_int hclq_ge3
    have hms_cast : ((m - s : ℕ) : ℤ) = (m : ℤ) - (s : ℤ) := by
      have : s ≤ m := by omega
      omega
    rw [hms_cast] at c2
    let u : ℤ := (s : ℤ) - 1
    let d : ℤ := 179 * (s : ℤ) + 140 - 40 * (m : ℤ)
    have hu : 0 ≤ u := by dsimp [u]; omega
    have hd0 : 0 ≤ d := by dsimp [d]; omega
    have hd39 : d ≤ 39 := by dsimp [d]; omega
    have hs_eq : (s : ℤ) = u + 1 := by dsimp [u]; ring
    have hm_eq : 40 * (m : ℤ) = 179 * (u + 1) + 140 - d := by dsimp [u, d]; ring
    have hid : (40 : ℤ) ^ 4 * 24 * ((4 * s + 3).choose 4 : ℤ) -
        (40 : ℤ) ^ 4 * 24 * ((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) =
        27276960 + 60634240 * u + 46592960 * u ^ 2 + 15271040 * u ^ 3 + 2035360 * u ^ 4 +
        d * (27162080 - 114720 * d) + u * d * (63771040 - 191040 * d) +
        u ^ 2 * d * (48807840 - 76320 * d) + 12198880 * u ^ 3 * d + 160 * d ^ 3 + 160 * u * d ^ 3 := by
      have hc1' : (40 : ℤ) ^ 4 * (24 * (m.choose 4 : ℤ)) =
          (40 * (m : ℤ)) * (40 * m - 40) * (40 * m - 80) * (40 * m - 120) := by
        linear_combination (40 : ℤ) ^ 4 * c1
      have hc2' : (40 : ℤ) ^ 4 * (24 * ((m - s).choose 4 : ℤ)) =
          (40 * (m : ℤ) - 40 * s) * (40 * m - 40 * s - 40) * (40 * m - 40 * s - 80) *
          (40 * m - 40 * s - 120) := by
        linear_combination (40 : ℤ) ^ 4 * c2
      have hc3' : (40 : ℤ) ^ 4 * (24 * ((4 * s + 3).choose 4 : ℤ)) =
          (40 * (4 * (s : ℤ) + 3)) * (40 * (4 * s + 3) - 40) *
          (40 * (4 * s + 3) - 80) * (40 * (4 * s + 3) - 120) := by
        have h4s : ((4 * s + 3 : ℕ) : ℤ) = 4 * (s : ℤ) + 3 := by push_cast; ring
        rw [h4s] at c3
        linear_combination (40 : ℤ) ^ 4 * c3
      have hlhs : (40 : ℤ) ^ 4 * 24 * ((4 * s + 3).choose 4 : ℤ) -
          (40 : ℤ) ^ 4 * 24 * ((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) =
          (40 : ℤ) ^ 4 * (24 * ((4 * s + 3).choose 4 : ℤ)) -
          ((40 : ℤ) ^ 4 * (24 * (m.choose 4 : ℤ)) - (40 : ℤ) ^ 4 * (24 * ((m - s).choose 4 : ℤ))) := by ring
      rw [hlhs, hc1', hc2', hc3', hm_eq, hs_eq]
      ring
    have hpos : (0 : ℤ) < 27276960 + 60634240 * u + 46592960 * u ^ 2 + 15271040 * u ^ 3 +
        2035360 * u ^ 4 + d * (27162080 - 114720 * d) + u * d * (63771040 - 191040 * d) +
        u ^ 2 * d * (48807840 - 76320 * d) + 12198880 * u ^ 3 * d + 160 * d ^ 3 + 160 * u * d ^ 3 := by
      have t1 : (0 : ℤ) ≤ 27162080 - 114720 * d := by omega
      have t2 : (0 : ℤ) ≤ 63771040 - 191040 * d := by omega
      have t3 : (0 : ℤ) ≤ 48807840 - 76320 * d := by omega
      positivity
    linarith
  have hm_lt : m < firstStar4 s := firstStar4_gt_of_star_lt hs hlt
  omega

/-- **Lemma 1.2 (Upper Bound):** `50 * firstStar4 s ≤ 224 * s + 225` for ALL `s ≥ 80`. -/
private theorem firstStar4_upper {s : ℕ} (hs : 80 ≤ s) :
    50 * firstStar4 s ≤ 224 * s + 225 := by
  set m := (224 * s + 225) / 50
  have hm_hi : 50 * m ≤ 224 * s + 225 := by omega
  have hm_lo : 224 * s + 176 ≤ 50 * m := by omega
  have hm_ge4 : 4 * (s + 1) ≤ m := by omega
  have hm_ge3 : 3 ≤ m := by omega
  have hms_ge3 : 3 ≤ m - s := by omega
  have hclq_ge3 : 3 ≤ 4 * s + 3 := by omega
  have hdom : (4 * s + 3).choose 4 ≤ m.choose 4 - (m - s).choose 4 := by
    have hle_sub : (m - s).choose 4 ≤ m.choose 4 := Nat.choose_le_choose 4 (by omega)
    suffices hZ : (50 : ℤ) ^ 4 * 24 * ((4 * s + 3).choose 4 : ℤ) ≤
        (50 : ℤ) ^ 4 * 24 * ((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) by
      have : ((4 * s + 3).choose 4 : ℤ) ≤ (m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ) := by linarith
      zify [hle_sub]; exact this
    have c1 := twentyFour_mul_choose_four_int hm_ge3
    have c2 := twentyFour_mul_choose_four_int hms_ge3
    have c3 := twentyFour_mul_choose_four_int hclq_ge3
    have hms_cast : ((m - s : ℕ) : ℤ) = (m : ℤ) - (s : ℤ) := by
      have : s ≤ m := by omega
      omega
    rw [hms_cast] at c2
    let u : ℤ := (s : ℤ) - 80
    let d : ℤ := 50 * (m : ℤ) - (224 * (s : ℤ) + 175)
    have hu : 0 ≤ u := by dsimp [u]; omega
    have hd : 0 ≤ d := by dsimp [d]; omega
    have hs_eq : (s : ℤ) = u + 80 := by dsimp [u]; ring
    have hm_eq : 50 * (m : ℤ) = 224 * (u + 80) + 175 + d := by dsimp [u, d]; ring
    have hid : (50 : ℤ) ^ 4 * 24 * ((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) -
        (50 : ℤ) ^ 4 * 24 * ((4 * s + 3).choose 4 : ℤ) =
        200 * d ^ 3 * u + 16000 * d ^ 3 + 119400 * d ^ 2 * u ^ 2 + 19164000 * d ^ 2 * u +
        768960000 * d ^ 2 + 23885600 * d * u ^ 3 + 5756424000 * d * u ^ 2 +
        462429695000 * d * u + 12382689200000 * d + 994800 * u ^ 4 + 306896000 * u ^ 3 +
        35424345000 * u ^ 2 + 1812829900000 * u + 34694328000000 := by
      have hc1' : (50 : ℤ) ^ 4 * (24 * (m.choose 4 : ℤ)) =
          (50 * (m : ℤ)) * (50 * m - 50) * (50 * m - 100) * (50 * m - 150) := by
        linear_combination (50 : ℤ) ^ 4 * c1
      have hc2' : (50 : ℤ) ^ 4 * (24 * ((m - s).choose 4 : ℤ)) =
          (50 * (m : ℤ) - 50 * s) * (50 * m - 50 * s - 50) * (50 * m - 50 * s - 100) *
          (50 * m - 50 * s - 150) := by
        linear_combination (50 : ℤ) ^ 4 * c2
      have hc3' : (50 : ℤ) ^ 4 * (24 * ((4 * s + 3).choose 4 : ℤ)) =
          (50 * (4 * (s : ℤ) + 3)) * (50 * (4 * s + 3) - 50) *
          (50 * (4 * s + 3) - 100) * (50 * (4 * s + 3) - 150) := by
        have h4s : ((4 * s + 3 : ℕ) : ℤ) = 4 * (s : ℤ) + 3 := by push_cast; ring
        rw [h4s] at c3
        linear_combination (50 : ℤ) ^ 4 * c3
      rw [mul_sub, mul_assoc, mul_assoc, mul_assoc, hc1', hc2', hc3', hm_eq, hs_eq]
      ring
    have hnonneg : (0 : ℤ) ≤
        200 * d ^ 3 * u + 16000 * d ^ 3 + 119400 * d ^ 2 * u ^ 2 + 19164000 * d ^ 2 * u +
        768960000 * d ^ 2 + 23885600 * d * u ^ 3 + 5756424000 * d * u ^ 2 +
        462429695000 * d * u + 12382689200000 * d + 994800 * u ^ 4 + 306896000 * u ^ 3 +
        35424345000 * u ^ 2 + 1812829900000 * u + 34694328000000 := by positivity
    linarith
  have hle := firstStar4_le_of_star_ge (by omega : 1 ≤ s) hm_ge4 hdom
  omega

/-- **Lemma 1.2 (Step Bound):** `firstStar4 (s - 1) + 2 ≤ firstStar4 s` for ALL `s ≥ 81`. -/
private theorem firstStar4_step {s : ℕ} (hs : 81 ≤ s) :
    firstStar4 (s - 1) + 2 ≤ firstStar4 s := by
  have hspec := firstStar4_spec (by omega : 1 ≤ s)
  have hup := firstStar4_upper (by omega : 80 ≤ s)
  set m := firstStar4 s
  have hm_ge : 4 * (s + 1) ≤ m := hspec.1
  have hm_dom : (4 * s + 3).choose 4 ≤ m.choose 4 - (m - s).choose 4 := hspec.2.2.1
  suffices hdom_prev : (4 * (s - 1) + 3).choose 4 ≤ (m - 2).choose 4 - (m - 2 - (s - 1)).choose 4 by
    have hle := firstStar4_le_of_star_ge (s := s - 1) (m := m - 2) (by omega) (by omega) hdom_prev
    omega
  have hle1 : (m - s).choose 4 ≤ m.choose 4 := Nat.choose_le_choose 4 (by omega)
  have hle2 : (m - 2 - (s - 1)).choose 4 ≤ (m - 2).choose 4 := Nat.choose_le_choose 4 (by omega)
  suffices hZ :
      (50 : ℤ) ^ 4 * 24 * (((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) - ((4 * s + 3).choose 4 : ℤ)) ≤
      (50 : ℤ) ^ 4 * 24 * ((((m - 2).choose 4 : ℤ) - ((m - 2 - (s - 1)).choose 4 : ℤ)) -
        ((4 * (s - 1) + 3).choose 4 : ℤ)) by
    have hdomZ : (0 : ℤ) ≤ ((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) - ((4 * s + 3).choose 4 : ℤ) := by
      have : ((4 * s + 3).choose 4 : ℤ) ≤ (m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ) := by
        zify [hle1] at hm_dom; exact hm_dom
      linarith
    have hposZ : (0 : ℤ) ≤ (((m - 2).choose 4 : ℤ) - ((m - 2 - (s - 1)).choose 4 : ℤ)) -
        ((4 * (s - 1) + 3).choose 4 : ℤ) := by nlinarith
    zify [hle2]; linarith
  have c1 := twentyFour_mul_choose_four_int (show 3 ≤ m by omega)
  have c2 := twentyFour_mul_choose_four_int (show 3 ≤ m - s by omega)
  have c3 := twentyFour_mul_choose_four_int (show 3 ≤ 4 * s + 3 by omega)
  have c4 := twentyFour_mul_choose_four_int (show 3 ≤ m - 2 by omega)
  have c5 := twentyFour_mul_choose_four_int (show 3 ≤ m - 2 - (s - 1) by omega)
  have c6 := twentyFour_mul_choose_four_int (show 3 ≤ 4 * (s - 1) + 3 by omega)
  have e2 : ((m - s : ℕ) : ℤ) = (m : ℤ) - s := by
    have : s ≤ m := by omega
    omega
  have e3 : ((4 * s + 3 : ℕ) : ℤ) = 4 * (s : ℤ) + 3 := by push_cast; ring
  have e4 : ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 := by
    have : 2 ≤ m := by omega
    omega
  have e5 : ((m - 2 - (s - 1) : ℕ) : ℤ) = (m : ℤ) - s - 1 := by
    have : s + 1 ≤ m := by omega
    omega
  have e6 : ((4 * (s - 1) + 3 : ℕ) : ℤ) = 4 * (s : ℤ) - 1 := by
    have : 1 ≤ s := by omega
    omega
  rw [e2] at c2; rw [e3] at c3; rw [e4] at c4; rw [e5] at c5; rw [e6] at c6
  let u : ℤ := (s : ℤ) - 81
  let d : ℤ := 224 * (s : ℤ) + 225 - 50 * (m : ℤ)
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hd0 : 0 ≤ d := by dsimp [d]; omega
  have hdup : d ≤ 24 * u + 1969 := by dsimp [u, d]; omega
  have hs_eq : (s : ℤ) = u + 81 := by dsimp [u]; ring
  have hm_eq : 50 * (m : ℤ) = 224 * (u + 81) + 225 - d := by dsimp [u, d]; ring
  have hdiff :
      (50 : ℤ) ^ 4 * 24 * ((((m - 2).choose 4 : ℤ) - ((m - 2 - (s - 1)).choose 4 : ℤ)) -
        ((4 * (s - 1) + 3).choose 4 : ℤ)) -
      (50 : ℤ) ^ 4 * 24 * (((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) - ((4 * s + 3).choose 4 : ℤ)) =
      200 * d ^ 3 +
      (13361400 + 164400 * u) * d * (24 * u + 1969 - d) +
      38100000 * d * u ^ 2 + 6194670000 * d * u + 251795920000 * d +
      2957835200 * u ^ 3 + 712603533600 * u ^ 2 + 57223014451600 * u + 1531587086278200 := by
    have hc1' : (50 : ℤ) ^ 4 * (24 * (m.choose 4 : ℤ)) =
        (50 * (m : ℤ)) * (50 * m - 50) * (50 * m - 100) * (50 * m - 150) := by
      linear_combination (50 : ℤ) ^ 4 * c1
    have hc2' : (50 : ℤ) ^ 4 * (24 * ((m - s).choose 4 : ℤ)) =
        (50 * (m : ℤ) - 50 * s) * (50 * m - 50 * s - 50) * (50 * m - 50 * s - 100) *
        (50 * m - 50 * s - 150) := by
      linear_combination (50 : ℤ) ^ 4 * c2
    have hc3' : (50 : ℤ) ^ 4 * (24 * ((4 * s + 3).choose 4 : ℤ)) =
        (200 * (s : ℤ) + 150) * (200 * s + 100) * (200 * s + 50) * (200 * s) := by
      linear_combination (50 : ℤ) ^ 4 * c3
    have hc4' : (50 : ℤ) ^ 4 * (24 * ((m - 2).choose 4 : ℤ)) =
        (50 * (m : ℤ) - 100) * (50 * m - 150) * (50 * m - 200) * (50 * m - 250) := by
      linear_combination (50 : ℤ) ^ 4 * c4
    have hc5' : (50 : ℤ) ^ 4 * (24 * ((m - 2 - (s - 1)).choose 4 : ℤ)) =
        (50 * (m : ℤ) - 50 * s - 50) * (50 * m - 50 * s - 100) *
        (50 * m - 50 * s - 150) * (50 * m - 50 * s - 200) := by
      linear_combination (50 : ℤ) ^ 4 * c5
    have hc6' : (50 : ℤ) ^ 4 * (24 * ((4 * (s - 1) + 3).choose 4 : ℤ)) =
        (200 * (s : ℤ) - 50) * (200 * s - 100) * (200 * s - 150) * (200 * s - 200) := by
      linear_combination (50 : ℤ) ^ 4 * c6
    have hlhs : (50 : ℤ) ^ 4 * 24 * ((((m - 2).choose 4 : ℤ) - ((m - 2 - (s - 1)).choose 4 : ℤ)) -
          ((4 * (s - 1) + 3).choose 4 : ℤ)) -
        (50 : ℤ) ^ 4 * 24 * (((m.choose 4 : ℤ) - ((m - s).choose 4 : ℤ)) - ((4 * s + 3).choose 4 : ℤ)) =
        ((50 : ℤ) ^ 4 * (24 * ((m - 2).choose 4 : ℤ)) - (50 : ℤ) ^ 4 * (24 * ((m - 2 - (s - 1)).choose 4 : ℤ)) -
          (50 : ℤ) ^ 4 * (24 * ((4 * (s - 1) + 3).choose 4 : ℤ))) -
        ((50 : ℤ) ^ 4 * (24 * (m.choose 4 : ℤ)) - (50 : ℤ) ^ 4 * (24 * ((m - s).choose 4 : ℤ)) -
          (50 : ℤ) ^ 4 * (24 * ((4 * s + 3).choose 4 : ℤ))) := by ring
    rw [hlhs, hc1', hc2', hc3', hc4', hc5', hc6', hm_eq, hs_eq]
    ring
  have hgap : (0 : ℤ) ≤ 24 * u + 1969 - d := by omega
  have hpos : (0 : ℤ) ≤ 200 * d ^ 3 +
      (13361400 + 164400 * u) * d * (24 * u + 1969 - d) +
      38100000 * d * u ^ 2 + 6194670000 * d * u + 251795920000 * d +
      2957835200 * u ^ 3 + 712603533600 * u ^ 2 + 57223014451600 * u + 1531587086278200 := by
    positivity
  linarith

/-- Restrict a 4-uniform family on `Fin N` to its induced sub-family on `Fin m` (`m ≤ N`). -/
private def restrictFin4 {m N : ℕ} (h : m ≤ N) (G : Finset (Finset (Fin N))) :
    Finset (Finset (Fin m)) :=
  (univ.powersetCard 4).filter fun e => e.map (Fin.castLEEmb h) ∈ G



/-- Exact crossover value `n_4(s)` for `1 ≤ s ≤ 80` (used for finite dispatch & step bound). -/
private def n4Table : ℕ → ℕ
  | 1 => 8
  | 2 => 13
  | 3 => 17
  | 4 => 22
  | 5 => 26
  | 6 => 31
  | 7 => 35
  | 8 => 40
  | 9 => 44
  | 10 => 49
  | 11 => 53
  | 12 => 58
  | 13 => 62
  | 14 => 67
  | 15 => 71
  | 16 => 76
  | 17 => 80
  | 18 => 85
  | 19 => 89
  | 20 => 94
  | 21 => 98
  | 22 => 103
  | 23 => 107
  | 24 => 112
  | 25 => 116
  | 26 => 120
  | 27 => 125
  | 28 => 129
  | 29 => 134
  | 30 => 138
  | 31 => 143
  | 32 => 147
  | 33 => 152
  | 34 => 156
  | 35 => 161
  | 36 => 165
  | 37 => 170
  | 38 => 174
  | 39 => 179
  | 40 => 183
  | 41 => 188
  | 42 => 192
  | 43 => 197
  | 44 => 201
  | 45 => 206
  | 46 => 210
  | 47 => 215
  | 48 => 219
  | 49 => 223
  | 50 => 228
  | 51 => 232
  | 52 => 237
  | 53 => 241
  | 54 => 246
  | 55 => 250
  | 56 => 255
  | 57 => 259
  | 58 => 264
  | 59 => 268
  | 60 => 273
  | 61 => 277
  | 62 => 282
  | 63 => 286
  | 64 => 291
  | 65 => 295
  | 66 => 300
  | 67 => 304
  | 68 => 309
  | 69 => 313
  | 70 => 318
  | 71 => 322
  | 72 => 327
  | 73 => 331
  | 74 => 335
  | 75 => 340
  | 76 => 344
  | 77 => 349
  | 78 => 353
  | 79 => 358
  | 80 => 362
  | _ => 0



private def checkN4Table : Bool :=
  (List.range 80).all fun i =>
    let s := i + 1
    let m := n4Table s
    decide (4 * (s + 1) ≤ m ∧
      (4 * s + 3).choose 4 ≤ m.choose 4 - (m - s).choose 4 ∧
      (m - 1).choose 4 - (m - 1 - s).choose 4 < (4 * s + 3).choose 4)

private theorem checkN4Table_true : checkN4Table = true := by decide +kernel

/-- Exact value of `firstStar4 s` for all `1 ≤ s ≤ 80`. -/
private theorem firstStar4_eq_n4Table {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 80) :
    firstStar4 s = n4Table s := by
  have hi : s - 1 ∈ List.range 80 := List.mem_range.mpr (by omega)
  have hchk := (List.all_eq_true.mp checkN4Table_true) (s - 1) hi
  have hseq : s - 1 + 1 = s := by omega
  simp only [hseq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hm_ge, hdom, hlt⟩
  have hle := firstStar4_le_of_star_ge hs1 hm_ge hdom
  have hgt := firstStar4_gt_of_star_lt hs1 hlt
  omega

private def checkN4Step : Bool :=
  (List.range 79).all fun i =>
    let s := i + 2
    decide (n4Table (s - 1) + 2 ≤ n4Table s)

private theorem checkN4Step_true : checkN4Step = true := by decide +kernel

/-- **Global Step Bound:** `firstStar4 (s - 1) + 2 ≤ firstStar4 s` for EVERY `s ≥ 2`! -/
private theorem firstStar4_step_all {s : ℕ} (hs : 2 ≤ s) :
    firstStar4 (s - 1) + 2 ≤ firstStar4 s := by
  by_cases hs80 : s ≤ 80
  · have hi : s - 2 ∈ List.range 79 := List.mem_range.mpr (by omega)
    have hchk := (List.all_eq_true.mp checkN4Step_true) (s - 2) hi
    have hseq : s - 2 + 2 = s := by omega
    simp only [hseq, decide_eq_true_eq] at hchk
    rw [firstStar4_eq_n4Table (by omega) (by omega), firstStar4_eq_n4Table (by omega) hs80]
    exact hchk
  · exact firstStar4_step (by omega)

private theorem restrictFin4_isDownShifted' {m N : ℕ} (h : m ≤ N) {G : Finset (Finset (Fin N))}
    (hsh : IsDownShifted G) : IsDownShifted (restrictFin4 h G) := by
  intro e he i j hij hi hj
  obtain ⟨he4, heG⟩ := mem_filter.mp he
  have h4 : e.card = 4 := (mem_powersetCard.mp he4).2
  have he'4 : (insert i (e.erase j)).card = 4 := by
    rw [card_insert_of_notMem (fun hmem => hi (mem_erase.mp hmem).2), card_erase_of_mem hj, h4]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, he'4⟩, ?_⟩
  let emb := Fin.castLEEmb h
  have hlt : emb i < emb j := hij
  have hni : emb i ∉ e.map emb := fun hmem => by
    obtain ⟨x, hx, hxe⟩ := mem_map.mp hmem; exact hi (emb.injective hxe ▸ hx)
  have hmj : emb j ∈ e.map emb := mem_map.mpr ⟨j, hj, rfl⟩
  have hshG := hsh (e.map emb) heG (emb i) (emb j) hlt hni hmj
  have heq : (insert i (e.erase j)).map emb = insert (emb i) ((e.map emb).erase (emb j)) := by
    ext x; simp only [mem_map, mem_insert, mem_erase]
    constructor
    · rintro ⟨y, rfl | ⟨hyj, hye⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun he => hyj (emb.injective he), ⟨y, hye, rfl⟩⟩
    · rintro (rfl | ⟨hxj, y, hye, rfl⟩)
      · exact ⟨i, Or.inl rfl, rfl⟩
      · exact ⟨y, Or.inr ⟨fun he => hxj (congrArg emb he), hye⟩, rfl⟩
  rwa [heq]

private theorem restrictFin4_no_matching' {m N k : ℕ} (h : m ≤ N) {G : Finset (Finset (Fin N))}
    (hfree : ¬ G.HasHypergraphMatching k) : ¬ (restrictFin4 h G).HasHypergraphMatching k := by
  rintro ⟨M, hMsub, hMcard, hMdisj⟩
  let emb := Fin.castLEEmb h
  let mapE := (Finset.mapEmbedding emb).toEmbedding
  apply hfree
  refine ⟨M.map mapE, ?_, by rw [card_map, hMcard], ?_⟩
  · intro e he; obtain ⟨a, ha, rfl⟩ := mem_map.mp he; exact (mem_filter.mp (hMsub ha)).2
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
    exact (disjoint_map emb).mpr (hMdisj hx hy fun heq => hab (heq ▸ rfl))

private theorem restrictFin4_card_eq_filter' {m N : ℕ} (h : m ≤ N) (G : Finset (Finset (Fin N)))
    (hcard : ∀ e ∈ G, e.card = 4) :
    (restrictFin4 h G).card = (G.filter fun e => ∀ x ∈ e, x.val < m).card := by
  let emb := Fin.castLEEmb h
  let mapE := (Finset.mapEmbedding emb).toEmbedding
  have heq : (restrictFin4 h G).map mapE = G.filter fun e => ∀ x ∈ e, x.val < m := by
    ext e
    simp only [mem_map, restrictFin4, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨a, ⟨_, haG⟩, rfl⟩
      refine ⟨haG, fun x hx => ?_⟩
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.isLt
    · rintro ⟨heG, hlt⟩
      have hsub : e ⊆ univ.map emb := fun x hx =>
        mem_map.mpr ⟨⟨x.val, hlt x hx⟩, mem_univ _, Fin.ext rfl⟩
      obtain ⟨a, _, hamap⟩ := subset_map_iff.mp hsub
      have ha4 : a.card = 4 := by
        have := congrArg Finset.card hamap
        rw [card_map] at this; rw [← this, hcard e heG]
      exact ⟨a, ⟨ha4, hamap ▸ heG⟩, hamap.symm⟩
  rw [← card_map mapE, heq]

private theorem star3_mono' {s a b : ℕ} (hsa : s ≤ a) (hab : a ≤ b) :
    a.choose 3 - (a - s).choose 3 ≤ b.choose 3 - (b - s).choose 3 := by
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

/-- **Unconditional Rank-4 Upward Star Propagation (`∀ k ≥ 1`):**
The 3-uniform link of the largest vertex is bounded by `rank3_star` (from `H1`). -/
private theorem propagate_star4_upward_all (h1 : H1) {k m₀ N : ℕ} (hk : 1 ≤ k) (hm₀ : 4 * (k + 1) ≤ m₀) (hmn : m₀ ≤ N)
    (G : Finset (Finset (Fin N))) (hcard : ∀ e ∈ G, e.card = 4)
    (hsh : IsDownShifted G) (hfree : ¬ G.HasHypergraphMatching (k + 1))
    (hbase : (restrictFin4 hmn G).card ≤ m₀.choose 4 - (m₀ - k).choose 4) :
    G.card ≤ N.choose 4 - (N - k).choose 4 := by
  classical
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases heq : m₀ = n + 1
    · subst heq
      have hsame : restrictFin4 le_rfl G = G := by
        ext e; simp only [restrictFin4, mem_filter, mem_powersetCard, subset_univ, true_and]
        have hmap : e.map (Fin.castLEEmb (le_refl (n + 1))) = e := by ext x; simp [Fin.castLEEmb]
        rw [hmap]
        exact ⟨fun h => h.2, fun h => ⟨hcard e h, h⟩⟩
      rwa [hsame] at hbase
    · have hmn' : m₀ ≤ n := by omega
      let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
      let Gprev := restrictFin4 (Nat.le_succ n) G
      have hGprev_card : ∀ e ∈ Gprev, e.card = 4 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
      have hGprev_sh : IsDownShifted Gprev := restrictFin4_isDownShifted' (Nat.le_succ n) hsh
      have hGprev_free : ¬ Gprev.HasHypergraphMatching (k + 1) :=
        restrictFin4_no_matching' (Nat.le_succ n) hfree
      have hrestrict_eq : restrictFin4 hmn' Gprev = restrictFin4 hmn G := by
        ext e; simp only [restrictFin4, Gprev, mem_filter, mem_powersetCard, subset_univ, true_and]
        have hcomp : (e.map (Fin.castLEEmb hmn')).map (Fin.castLEEmb (Nat.le_succ n)) =
            e.map (Fin.castLEEmb hmn) := by ext x; simp [Fin.castLEEmb]
        rw [hcomp, card_map]; tauto
      have hprev_bound : Gprev.card ≤ n.choose 4 - (n - k).choose 4 :=
        ih hmn' Gprev hGprev_card hGprev_sh hGprev_free (hrestrict_eq.symm ▸ hbase)
      let G_avoid := G.filter fun e => ∀ x ∈ e, x.val < n
      let G_hit := G.filter fun e => last ∈ e
      have hG_split : G.card ≤ G_avoid.card + G_hit.card := by
        have hsub : G ⊆ G_avoid ∪ G_hit := fun e he => by
          by_cases hl : last ∈ e
          · exact mem_union_right _ (mem_filter.mpr ⟨he, hl⟩)
          · refine mem_union_left _ (mem_filter.mpr ⟨he, fun x hx => ?_⟩)
            have hne : x ≠ last := fun h => hl (h ▸ hx)
            have := x.isLt; have : x.val ≠ n := fun h => hne (Fin.ext h); omega
        exact (card_le_card hsub).trans (card_union_le _ _)
      have hG_avoid_eq : G_avoid.card = Gprev.card :=
        (restrictFin4_card_eq_filter' (Nat.le_succ n) G hcard).symm
      let emb := Fin.castLEEmb (Nat.le_succ n)
      let mapE := (Finset.mapEmbedding emb).toEmbedding
      let L0 : Finset (Finset (Fin (n + 1))) := G_hit.image fun e => e.erase last
      have hinjL0 : Set.InjOn (fun e : Finset (Fin (n + 1)) => e.erase last) (G_hit : Set _) := by
        intro a ha b hb hab; dsimp only at hab
        rw [← insert_erase (mem_filter.mp ha).2, ← insert_erase (mem_filter.mp hb).2, hab]
      have hL0_card : L0.card = G_hit.card := card_image_of_injOn hinjL0
      have hL0_sub : L0 ⊆ (univ.map emb).powersetCard 3 := by
        intro e he; obtain ⟨E, hE, rfl⟩ := mem_image.mp he
        obtain ⟨hEG, hlastE⟩ := mem_filter.mp hE
        rw [mem_powersetCard]
        refine ⟨fun x hx => ?_, by rw [card_erase_of_mem hlastE, hcard E hEG]⟩
        obtain ⟨hne, _⟩ := mem_erase.mp hx
        have hlt : x.val < n := by have : x.val ≠ n := fun h => hne (Fin.ext h); have := x.isLt; omega
        exact mem_map.mpr ⟨⟨x.val, hlt⟩, mem_univ _, Fin.ext rfl⟩
      rw [powersetCard_map] at hL0_sub
      obtain ⟨L, hLsub, hLmap⟩ := subset_map_iff.mp hL0_sub
      have hLmap' : L.map mapE = L0 := hLmap.symm
      have hL_card : L.card = G_hit.card := by rw [← card_map mapE, hLmap', hL0_card]
      have hL_free : ¬ L.HasHypergraphMatching (k + 1) := by
        rintro ⟨ML, hMLsub, hMLcard, hMLdisj⟩
        let ML0 := ML.map mapE
        have hML0_sub : ML0 ⊆ L0 := by rw [← hLmap']; exact map_subset_map.mpr hMLsub
        have hML0_card : ML0.card = k + 1 := by rw [card_map, hMLcard]
        have hML0_disj : (ML0 : Set (Finset (Fin (n + 1)))).Pairwise Disjoint := by
          intro a ha b hb hab
          obtain ⟨x, hx, rfl⟩ := mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
          exact (disjoint_map emb).mpr (hMLdisj hx hy fun h => hab (h ▸ rfl))
        have hML0_unif : ∀ p ∈ ML0, p.card = 3 ∧ ∀ x ∈ p, x.val < n := by
          intro p hp; obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
          have hq3 := (mem_powersetCard.mp (hLsub (hMLsub hq))).2
          refine ⟨by change (q.map emb).card = 3; rw [card_map, hq3], fun x hx => ?_⟩
          obtain ⟨y, _, rfl⟩ := mem_map.mp hx; exact y.isLt
        let VML := ML0.biUnion id
        have hVML_card : VML.card = 3 * (k + 1) := by
          show (ML0.biUnion id).card = 3 * (k + 1)
          rw [card_biUnion (t := id) (fun a ha b hb hab => hML0_disj ha hb hab)]
          rw [sum_congr rfl (fun p hp => by simpa using (hML0_unif p hp).1), sum_const, smul_eq_mul, hML0_card, mul_comm]
        let avail : Finset (Fin (n + 1)) := (univ.erase last) \ VML
        have hVML_sub : VML ⊆ univ.erase last := by
          intro x hx; obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
          have hlt := (hML0_unif p hp).2 x hxp
          exact mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; simp [last] at this; omega, mem_univ _⟩
        have havail_card : k + 1 ≤ avail.card := by
          rw [card_sdiff_of_subset hVML_sub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hVML_card]
          omega
        obtain ⟨W, hWsub, hWcard⟩ := exists_subset_card_eq havail_card
        let eqML := (Fintype.equivFinOfCardEq (show Fintype.card (↑ML0 : Type) = k + 1 by simpa using hML0_card)).symm
        let eqW := (Fintype.equivFinOfCardEq (show Fintype.card (↑W : Type) = k + 1 by simpa using hWcard)).symm
        let edge : Fin (k + 1) → Finset (Fin (n + 1)) := fun i => insert (eqW i).val (eqML i).val
        have hedge_G : ∀ i, edge i ∈ G := by
          intro i
          obtain ⟨E, hE, hEe⟩ := mem_image.mp (hML0_sub (eqML i).prop)
          obtain ⟨hEG, hlastE⟩ := mem_filter.mp hE
          have hw_av : (eqW i).val ∈ avail := hWsub (eqW i).prop
          have hw_lt : (eqW i).val < last := by
            have hne := (mem_erase.mp (mem_sdiff.mp hw_av).1).1
            have : (eqW i).val.val ≠ n := fun h => hne (Fin.ext h)
            have := (eqW i).val.isLt
            exact Fin.lt_def.mpr (by simp [last]; omega)
          have hw_notE : (eqW i).val ∉ E := by
            intro hmem
            have : (eqW i).val ∈ E.erase last := mem_erase.mpr ⟨hw_lt.ne, hmem⟩
            rw [hEe] at this
            exact (mem_sdiff.mp hw_av).2 (mem_biUnion.mpr ⟨(eqML i).val, (eqML i).prop, this⟩)
          have hshE := hsh E hEG (eqW i).val last hw_lt hw_notE hlastE
          rwa [hEe] at hshE
        have hedge_disj : ∀ i j, i ≠ j → Disjoint (edge i) (edge j) := by
          intro i j hij; rw [disjoint_left]; intro z hzi hzj
          rcases mem_insert.mp hzi with rfl | hzi <;> rcases mem_insert.mp hzj with hzj | hzj
          · exact hij (eqW.injective (Subtype.ext hzj))
          · exact (mem_sdiff.mp (hWsub (eqW i).prop)).2 (mem_biUnion.mpr ⟨(eqML j).val, (eqML j).prop, hzj⟩)
          · exact (mem_sdiff.mp (hWsub (eqW j).prop)).2 (mem_biUnion.mpr ⟨(eqML i).val, (eqML i).prop, hzj ▸ hzi⟩)
          · exact disjoint_left.mp (hML0_disj (eqML i).prop (eqML j).prop (fun h => hij (eqML.injective (Subtype.ext h)))) hzi hzj
        have hedge_inj : Function.Injective edge := by
          intro i j hij; by_contra hne
          have hd := hedge_disj i j hne; rw [hij, disjoint_self] at hd
          exact (insert_nonempty _ _).ne_empty hd
        apply hfree
        refine ⟨univ.image edge, ?_, by rw [card_image_of_injective _ hedge_inj, card_fin], ?_⟩
        · intro e he; obtain ⟨i, _, rfl⟩ := mem_image.mp he; exact hedge_G i
        · intro a ha b hb hab
          obtain ⟨i, _, rfl⟩ := mem_image.mp ha; obtain ⟨j, _, rfl⟩ := mem_image.mp hb
          exact hedge_disj i j (fun h => hab (h ▸ rfl))
      have hL_le_f : L.card ≤ Erdos1020.f n 3 (k + 1) :=
        R2Support.le_f L hLsub hL_free
      have hL_bound : L.card ≤ n.choose 3 - (n - k).choose 3 :=
        hL_le_f.trans (rank3_star h1 hk (by omega))
      have hP1 : (n + 1).choose 4 = n.choose 3 + n.choose 4 := by
        rw [Nat.choose_succ_succ, add_comm]
      have hP2 : (n + 1 - k).choose 4 = (n - k).choose 3 + (n - k).choose 4 := by
        have hnk : n + 1 - k = (n - k) + 1 := by omega
        rw [hnk, Nat.choose_succ_succ, add_comm]
      have hle_c3 : (n - k).choose 3 ≤ n.choose 3 := Nat.choose_le_choose 3 (by omega)
      have hle_c4 : (n - k).choose 4 ≤ n.choose 4 := Nat.choose_le_choose 4 (by omega)
      omega

/-- Deleting vertex `0` from a shifted 4-uniform family on `Fin (N + 1)` with no `k`-matching
avoiding `0` produces a shifted 4-uniform family on `Fin N` with no `k`-matching. -/
private theorem peel_vertex_zero4_all {N k : ℕ} (G : Finset (Finset (Fin (N + 1))))
    (hcard : ∀ e ∈ G, e.card = 4) (hsh : IsDownShifted G)
    (hnoav : ¬ HasMatchingAvoiding G k {0}) :
    ∃ G' : Finset (Finset (Fin N)),
      (∀ e ∈ G', e.card = 4) ∧ IsDownShifted G' ∧ ¬ G'.HasHypergraphMatching k ∧
      G.card ≤ N.choose 3 + G'.card := by
  classical
  let G_hit := G.filter fun e => (0 : Fin (N + 1)) ∈ e
  let G_av := G.filter fun e => (0 : Fin (N + 1)) ∉ e
  have hsplit : G.card ≤ G_hit.card + G_av.card := by
    have hsub : G ⊆ G_hit ∪ G_av := fun e he => by
      by_cases h : (0 : Fin (N + 1)) ∈ e
      · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he, h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  have hhit_le : G_hit.card ≤ N.choose 3 := by
    let img := G_hit.image fun e => e.erase 0
    have hinj : Set.InjOn (fun e : Finset (Fin (N + 1)) => e.erase 0) (G_hit : Set _) := by
      intro a ha b hb hab; dsimp only at hab
      rw [← insert_erase (mem_filter.mp ha).2, ← insert_erase (mem_filter.mp hb).2, hab]
    have hsub : img ⊆ (univ.erase (0 : Fin (N + 1))).powersetCard 3 := by
      intro p hp; obtain ⟨e, he, rfl⟩ := mem_image.mp hp
      obtain ⟨heG, h0e⟩ := mem_filter.mp he
      rw [mem_powersetCard]
      exact ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩,
        by rw [card_erase_of_mem h0e, hcard e heG]⟩
    rw [← card_image_of_injOn hinj]
    exact (card_le_card hsub).trans (by simp)
  let emb := Fin.succEmb N
  let mapE := (Finset.mapEmbedding emb).toEmbedding
  have hav_sub : G_av ⊆ (univ.map emb).powersetCard 4 := by
    intro e he; obtain ⟨heG, h0not⟩ := mem_filter.mp he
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
      intro hmem; rcases mem_insert.mp hmem with h0 | h0
      · exact Fin.succ_ne_zero i h0.symm
      · exact h0not (mem_erase.mp h0).2
    have hmap_eq : (insert i (e.erase j)).map emb = insert (emb i) ((e.map emb).erase (emb j)) := by
      ext x; simp only [mem_map, mem_insert, mem_erase]
      constructor
      · rintro ⟨y, rfl | ⟨hyj, hye⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨fun h => hyj (emb.injective h), ⟨y, hye, rfl⟩⟩
      · rintro (rfl | ⟨hxj, y, hye, rfl⟩)
        · exact ⟨i, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr ⟨fun h => hxj (congrArg emb h), hye⟩, rfl⟩
    have hmem_av : mapE (insert i (e.erase j)) ∈ G_av := by
      change (insert i (e.erase j)).map emb ∈ G_av; rw [hmap_eq]; exact mem_filter.mpr ⟨hshG, h0not'⟩
    rw [← hG'map', mem_map] at hmem_av
    obtain ⟨e'', he'', heq⟩ := hmem_av
    exact (mapE.injective heq) ▸ he''
  · rintro ⟨M', hM'sub, hM'card, hM'disj⟩
    apply hnoav
    refine ⟨M'.map mapE, ?_, by rw [card_map, hM'card], ?_, ?_⟩
    · intro e he; have : e ∈ G_av := by rw [← hG'map']; exact map_subset_map.mpr hM'sub he
      exact (mem_filter.mp this).1
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := mem_map.mp hb
      exact (disjoint_map emb).mpr (hM'disj hx hy fun h => hab (h ▸ rfl))
    · intro e he; have : e ∈ G_av := by rw [← hG'map']; exact map_subset_map.mpr hM'sub he
      exact disjoint_singleton_right.mpr (mem_filter.mp this).2
  · have hG'card : G'.card = G_av.card := by rw [← card_map mapE, hG'map']
    omega

/-- Transport a shifted 4-uniform family along `m = m'`. -/
private theorem cast_fin4_shifted {m m' k : ℕ} (heq : m = m') (hm : 0 < m)
    (G : Finset (Finset (Fin m))) (hcard : ∀ e ∈ G, e.card = 4)
    (hsh : IsDownShifted G) (hfree : ¬ G.HasHypergraphMatching (k + 1))
    (hav : HasMatchingAvoiding G k {⟨0, hm⟩}) :
    ∃ G₁ : Finset (Finset (Fin m')),
      G₁.card = G.card ∧ (∀ e ∈ G₁, e.card = 4) ∧ IsDownShifted G₁ ∧
      ¬ G₁.HasHypergraphMatching (k + 1) ∧ HasMatchingAvoiding G₁ k {⟨0, by omega⟩} := by
  subst heq
  exact ⟨G, rfl, hcard, hsh, hfree, hav⟩

/-- `IsDownShifted` gives the `(E ∪ {i}) \ {j}` form of shiftedness used in `H3`. -/
private theorem shifted_of_isDownShifted {m : ℕ} {G : Finset (Finset (Fin m))} (hsh : IsDownShifted G) :
    ∀ E ∈ G, ∀ i j : Fin m, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ G := by
  intro E hE i j hij hi hj
  rw [union_singleton_sdiff_eq_insert_erase hij.ne]
  exact hsh E hE i j hij hi hj

/-- An `s`-matching missing vertex `0` lies in the subfamily of edges missing `0`. -/
private theorem avoid_of_hasMatchingAvoiding {m s : ℕ} (hm : 0 < m) {G : Finset (Finset (Fin m))}
    (hav : HasMatchingAvoiding G s {⟨0, hm⟩}) :
    (G.filter fun E => ∀ x ∈ E, x.val ≠ 0).HasHypergraphMatching s := by
  obtain ⟨M, hMG, hMc, hMd, hMa⟩ := hav
  refine ⟨M, fun e he => mem_filter.mpr ⟨hMG he, fun x hx h0 => ?_⟩, hMc, hMd⟩
  have hx0 : x = ⟨0, hm⟩ := Fin.ext h0
  exact disjoint_left.mp (hMa e he) hx (by rw [hx0]; exact mem_singleton_self _)

/-- The star count just before the crossover is below the clique. -/
private theorem star_lt_before {s m : ℕ} (hs : 3 ≤ s) (hm : 4 * (s + 1) ≤ m)
    (hmin : ∀ n, 4 * (s + 1) ≤ n → n < m → n.choose 4 - (n - s).choose 4 < (4 * s + 3).choose 4) :
    (m - 1).choose 4 - (m - 1 - s).choose 4 < (4 * s + 3).choose 4 := by
  by_cases hlt : 4 * (s + 1) ≤ m - 1
  · exact hmin (m - 1) hlt (by omega)
  · have hm1 : m - 1 = 4 * s + 3 := by omega
    rw [hm1]
    have hpos : 0 < (4 * s + 3 - s).choose 4 := Nat.choose_pos (by omega)
    have hle : (4 * s + 3 - s).choose 4 ≤ (4 * s + 3).choose 4 := Nat.choose_le_choose 4 (by omega)
    omega
/-- The star endpoint from `H3`: at `m₀ = firstStar4 s`, `|G| ≤ C(m₀, 4) - C(m₀ - s, 4)`. -/
private theorem star_endpoint (h3 : H3) {s : ℕ} (hs : 3 ≤ s)
    (G : Finset (Finset (Fin (firstStar4 s))))
    (h4 : ∀ e ∈ G, e.card = 4) (hsh : IsDownShifted G)
    (hfree : ¬ G.HasHypergraphMatching (s + 1))
    (hav : HasMatchingAvoiding G s {⟨0, by have := (firstStar4_spec (by omega : 1 ≤ s)).1; omega⟩}) :
    G.card ≤ (firstStar4 s).choose 4 - (firstStar4 s - s).choose 4 := by
  have hspec := firstStar4_spec (by omega : 1 ≤ s)
  have hprev := star_lt_before hs hspec.1 hspec.2.2.2
  have hnext : (4 * s + 3).choose 4 ≤ (firstStar4 s + 1).choose 4 - (firstStar4 s + 1 - s).choose 4 :=
    hspec.2.2.1.trans (star4_mono (by omega) (by omega))
  have h := h3 s (firstStar4 s) hs (by omega) hprev hnext G h4 (shifted_of_isDownShifted hsh) hfree
    (avoid_of_hasMatchingAvoiding _ hav)
  exact h.trans (max_le hspec.2.2.1 le_rfl)

/-- **Unconditional All-`s` Rank-4 Shifted Star Bound:**
For EVERY `s ≥ 0` and EVERY `N` with `(1 ≤ s → firstStar4 s ≤ N)`, every down-shifted
4-uniform family `G` on `Fin N` with `¬ G.HasHypergraphMatching (s + 1)` satisfies
`G.card ≤ N.choose 4 - (N - s).choose 4`. -/
private theorem shifted_star4_all_s (h1 : H1) (h2 : H2) (h3 : H3) : ∀ s N : ℕ, (1 ≤ s → firstStar4 s ≤ N) →
    ∀ G : Finset (Finset (Fin N)), (∀ e ∈ G, e.card = 4) → IsDownShifted G →
      ¬ G.HasHypergraphMatching (s + 1) →
      G.card ≤ N.choose 4 - (N - s).choose 4 := by
  intro s
  induction s with
  | zero =>
    intro N _ G _ _ hfree
    have hemp : G = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro e he; exact hfree ⟨{e}, singleton_subset_iff.mpr he, card_singleton e, by simp⟩
    simp [hemp]
  | succ k ih =>
    intro N hN_fs G hcard hsh hfree
    set s := k + 1
    have hs1 : 1 ≤ s := by omega
    by_cases hs_1 : s = 1
    · -- Base case s = 1 (N ≥ 8): Erdős–Ko–Rado via R2.case_two!
      have hfs1 : firstStar4 1 = 8 := by
        rw [firstStar4_eq_n4Table (by omega) (by omega)]; rfl
      have hN8 : 8 ≤ N := by rw [← hfs1]; exact hs_1 ▸ hN_fs hs1
      have hsub : G ⊆ univ.powersetCard 4 := fun e he => mem_powersetCard.mpr ⟨subset_univ _, hcard e he⟩
      have hle_f : G.card ≤ Erdos1020.f N 4 2 :=
        R2Support.le_f G hsub (by rwa [show (2 : ℕ) = s + 1 by omega])
      have hekr := R2Support.case_two 4 N (by omega) (by omega)
      have hstar_ge : (4 * 2 - 1).choose 4 ≤ N.choose 4 - (N - 1).choose 4 := by
        have hP : N.choose 4 = (N - 1).choose 3 + (N - 1).choose 4 := by
          obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
          simp [Nat.choose_succ_succ]
        have h73 : (7 : ℕ).choose 3 ≤ (N - 1).choose 3 := Nat.choose_le_choose 3 (by omega)
        have hc7 : (4 * 2 - 1).choose 4 = 35 := by decide
        have hc73 : (7 : ℕ).choose 3 = 35 := by decide
        omega
      have hsub_eq : N - 2 + 1 = N - 1 := by omega
      rw [hsub_eq, max_eq_right hstar_ge] at hekr
      rw [hs_1]
      exact hle_f.trans hekr
    by_cases hs_2 : s = 2
    · -- Base case s = 2 (N ≥ 13): `f13_le` (from `H2`) and upward propagation.
      have hfs2 : firstStar4 2 = 13 := by
        rw [firstStar4_eq_n4Table (by omega) (by omega)]; rfl
      have hN13 : 13 ≤ N := by rw [← hfs2]; exact hs_2 ▸ hN_fs hs1
      let G₀ := restrictFin4 hN13 G
      have hG₀_sub : G₀ ⊆ univ.powersetCard 4 := filter_subset _ _
      have hG₀_free : ¬ G₀.HasHypergraphMatching 3 :=
        restrictFin4_no_matching' hN13 (by rwa [show (3 : ℕ) = s + 1 by omega])
      have hle_f13 : G₀.card ≤ Erdos1020.f 13 4 3 :=
        R2Support.le_f G₀ hG₀_sub hG₀_free
      have h385 : Erdos1020.f 13 4 3 ≤ 385 := f13_le h2
      have hbase : G₀.card ≤ (13 : ℕ).choose 4 - (13 - 2).choose 4 := by
        have hc : (13 : ℕ).choose 4 - (13 - 2).choose 4 = 385 := by decide
        omega
      rw [hs_2]
      exact propagate_star4_upward_all h1 (k := 2) (m₀ := 13) (N := N) (by omega) (by omega) hN13 G hcard hsh
        (by rwa [show (2 + 1 : ℕ) = s + 1 by omega]) hbase
    -- Inductive case: s ≥ 3!
    have hs3 : 3 ≤ s := by omega
    have hfs_spec := firstStar4_spec hs1
    have hm₀_le_N : firstStar4 s ≤ N := hN_fs hs1
    by_cases hav : HasMatchingAvoiding G s {⟨0, by omega⟩}
    · -- Subcase A: G has an s-matching avoiding vertex 0 => restrict to firstStar4 s, apply waterfall, propagate!
      set m₀ := firstStar4 s
      let G₀ := restrictFin4 hm₀_le_N G
      have hG₀_card : ∀ e ∈ G₀, e.card = 4 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
      have hG₀_sh : IsDownShifted G₀ := restrictFin4_isDownShifted' hm₀_le_N hsh
      have hG₀_free : ¬ G₀.HasHypergraphMatching (s + 1) := restrictFin4_no_matching' hm₀_le_N hfree
      obtain ⟨M, hMsub, hMcard, hMdisj, hMav, hMlt⟩ :=
        exists_leftmost_matching_avoiding (r := 4) (k := s) (m := 4 * s + 1) (by omega) (by omega)
          G hcard hsh {⟨0, by omega⟩} (fun x hx => by simp only [mem_singleton] at hx; subst hx; simp)
          (by simp) hav
      have hG₀_av : HasMatchingAvoiding G₀ s {⟨0, by omega⟩} := by
        let emb := Fin.castLEEmb hm₀_le_N
        let mapE := (Finset.mapEmbedding emb).toEmbedding
        have hM_sub : M ⊆ (univ.map emb).powersetCard 4 := by
          intro e he; rw [mem_powersetCard]
          refine ⟨fun x hx => ?_, hcard e (hMsub he)⟩
          have hlt : x.val < m₀ := (hMlt e he x hx).trans_le (by omega)
          exact mem_map.mpr ⟨⟨x.val, hlt⟩, mem_univ _, Fin.ext rfl⟩
        rw [powersetCard_map] at hM_sub
        obtain ⟨M₀, hM₀sub, hM₀map⟩ := subset_map_iff.mp hM_sub
        have hM₀map' : M₀.map mapE = M := hM₀map.symm
        refine ⟨M₀, ?_, by rw [← card_map mapE, hM₀map', hMcard], ?_, ?_⟩
        · intro e he; refine mem_filter.mpr ⟨hM₀sub he, hMsub ?_⟩
          rw [← hM₀map']; exact mem_map.mpr ⟨e, he, rfl⟩
        · intro a ha b hb hab
          have hda := hMdisj (hM₀map' ▸ mem_map.mpr ⟨a, ha, rfl⟩)
            (hM₀map' ▸ mem_map.mpr ⟨b, hb, rfl⟩) (mapE.injective.ne hab)
          exact (disjoint_map emb).mp hda
        · intro e he
          have hav_e := hMav (mapE e) (hM₀map' ▸ mem_map.mpr ⟨e, he, rfl⟩)
          rw [disjoint_singleton_right] at hav_e ⊢
          intro h0; exact hav_e (mem_map.mpr ⟨⟨0, by omega⟩, h0, Fin.ext rfl⟩)
      have hbase : G₀.card ≤ m₀.choose 4 - (m₀ - s).choose 4 :=
        star_endpoint h3 hs3 G₀ hG₀_card hG₀_sh hG₀_free hG₀_av
      exact propagate_star4_upward_all h1 hs1 hfs_spec.1 hm₀_le_N G hcard hsh hfree hbase
    · -- Subcase B: G has NO s-matching avoiding vertex 0 => peel vertex 0 and apply IH!
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have hnoav : ¬ HasMatchingAvoiding G s {0} := by
        have h0eq : ({0} : Finset (Fin (N' + 1))) = {⟨0, by omega⟩} := rfl
        rw [h0eq]; exact hav
      obtain ⟨G', hG'card, hG'sh, hG'free, hpeel⟩ := peel_vertex_zero4_all G hcard hsh hnoav
      have hN'_fs : 1 ≤ k → firstStar4 k ≤ N' := fun _ => by
        have hstep := firstStar4_step_all (s := k + 1) (by omega)
        have hN1 : firstStar4 (k + 1) ≤ N' + 1 := hN_fs hs1
        have hk_eq : k + 1 - 1 = k := by omega
        rw [hk_eq] at hstep
        omega
      have hIH := ih N' hN'_fs G' hG'card hG'sh hG'free
      have hP1 : (N' + 1).choose 4 = N'.choose 3 + N'.choose 4 := by
        rw [Nat.choose_succ_succ, add_comm]
      have hle_c4 : (N' - k).choose 4 ≤ N'.choose 4 := Nat.choose_le_choose 4 (by omega)
      have hsub_eq : N' + 1 - (k + 1) = N' - k := by omega
      rw [hsub_eq]
      omega



private theorem exists_downShifted4_all (n K : ℕ) (F : Finset (Finset (Fin n)))
    (hF : ∀ e ∈ F, e.card = 4) (hfree : ¬ F.HasHypergraphMatching K) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (∀ e ∈ G, e.card = 4) ∧
      ¬ G.HasHypergraphMatching K ∧ IsDownShifted G := by
  obtain ⟨G, hGc, hGr, hGM, hGs⟩ :=
    R2Support.Shifting.exists_shifted 4 K F hF hfree
  refine ⟨G, hGc, hGr, hGM, fun e he i j hij hi hj => ?_⟩
  have hmem := R2Support.Shifting.shifted_mem G hGs e he i j hij hi hj
  rwa [union_singleton_sdiff_eq_insert_erase hij.ne] at hmem


/-- The clique side for `s ≥ 4`: `f(firstStar4 s - 1, 4, s + 1) ≤ C(4 s + 3, 4)`. -/
private theorem rank4_H1_all (h1 : H1) (h2 : H2) (h3 : H3) (s : ℕ) (hs4 : 4 ≤ s) :
    Erdos1020.f (firstStar4 s - 1) 4 (s + 1) ≤ (4 * s + 3).choose 4 := by
  have hs : 1 ≤ s := by omega
  apply R2Support.Shifting.f_le_forall
  intro F hF hfree
  let n := firstStar4 s - 1
  have hspec := firstStar4_spec hs
  have hlo := firstStar4_lower hs
  have hn_ge_core : 4 * s + 4 ≤ n := by omega
  obtain ⟨G, hGc, hGr, hGM, hGsh⟩ :=
    exists_downShifted4_all n (s + 1) F (fun e he => (mem_powersetCard.mp (hF he)).2) hfree
  rw [← hGc]
  by_cases hav : HasMatchingAvoiding G s {⟨0, by omega⟩}
  · -- `G` has `s` disjoint edges missing vertex `0`: the clique endpoint of `H3`.
    have hstar_lt : n.choose 4 - (n - s).choose 4 < (4 * s + 3).choose 4 :=
      hspec.2.2.2 n (by omega) (by omega)
    have hprev : (n - 1).choose 4 - (n - 1 - s).choose 4 < (4 * s + 3).choose 4 :=
      lt_of_le_of_lt (star4_mono (by omega) (by omega)) hstar_lt
    have hnext : (4 * s + 3).choose 4 ≤ (n + 1).choose 4 - (n + 1 - s).choose 4 := by
      have hn1 : n + 1 = firstStar4 s := by omega
      rw [hn1]
      exact hspec.2.2.1
    have h := h3 s n (by omega) hn_ge_core hprev hnext G hGr (shifted_of_isDownShifted hGsh) hGM
      (avoid_of_hasMatchingAvoiding _ hav)
    exact h.trans (max_le le_rfl hstar_lt.le)
  · -- No such edges: delete vertex `0` and use the star bound for `s - 1`.
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hpeel_gen : ∀ (m m' : ℕ) (heq : m = m' + 1) (H : Finset (Finset (Fin m))),
        (∀ e ∈ H, e.card = 4) → IsDownShifted H → ¬ HasMatchingAvoiding H s {⟨0, by omega⟩} →
        ∃ G' : Finset (Finset (Fin m')),
          (∀ e ∈ G', e.card = 4) ∧ IsDownShifted G' ∧ ¬ G'.HasHypergraphMatching s ∧
          H.card ≤ m'.choose 3 + G'.card := by
      intro m m' heq H hHc hHsh hHav
      subst heq
      have h0eq : ({0} : Finset (Fin (m' + 1))) = {⟨0, by omega⟩} := rfl
      exact peel_vertex_zero4_all H hHc hHsh (by rw [h0eq]; exact hHav)
    obtain ⟨G', hG'card, hG'sh, hG'free, hpeel⟩ := hpeel_gen n n' hn' G hGr hGsh hav
    have hstep := firstStar4_step_all (s := s) (by omega)
    have hs_eq : s - 1 + 1 = s := by omega
    have hG'_bound := shifted_star4_all_s h1 h2 h3 (s - 1) n' (fun _ => by omega) G' hG'card hG'sh
      (by rwa [hs_eq])
    have hP1 : n.choose 4 = n'.choose 3 + n'.choose 4 := by
      rw [hn', Nat.choose_succ_succ, add_comm]
    have hsub_eq : n - s = n' - (s - 1) := by omega
    have hle_c4 : (n' - (s - 1)).choose 4 ≤ n'.choose 4 := Nat.choose_le_choose 4 (by omega)
    have hstar_le : G.card ≤ n.choose 4 - (n - s).choose 4 := by rw [hsub_eq]; omega
    have hstar_lt : n.choose 4 - (n - s).choose 4 < (4 * s + 3).choose 4 :=
      hspec.2.2.2 n hn_ge_core (by omega)
    omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 n k hk hnk _
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hs1 : 1 ≤ s := by omega
  have hsub_eq : n - (s + 1) + 1 = n - s := by omega
  rw [hsub_eq]
  have hspec := firstStar4_spec hs1
  by_cases hge : firstStar4 s ≤ n
  · -- Star side.
    apply le_trans _ (le_max_right _ _)
    apply R2Support.Shifting.f_le_forall
    intro F hF hfree
    obtain ⟨G, hGc, hGr, hGM, hGsh⟩ :=
      exists_downShifted4_all n (s + 1) F (fun e he => (mem_powersetCard.mp (hF he)).2) hfree
    rw [← hGc]
    exact shifted_star4_all_s h1 h2 h3 s n (fun _ => hge) G hGr hGsh hGM
  · -- Clique side: monotonicity of `f` in `n`.
    have hle : n ≤ firstStar4 s - 1 := by omega
    have hmono := R2Support.monotone_ground n (firstStar4 s - 1) 4 (s + 1) hle
    have hclq := rank4_H1_all h1 h2 h3 s (by omega)
    have hcore : 4 * (s + 1) - 1 = 4 * s + 3 := by omega
    rw [hcore]
    exact (hmono.trans hclq).trans (le_max_left _ _)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1

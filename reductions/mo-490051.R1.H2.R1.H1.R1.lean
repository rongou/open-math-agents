import OMAReductions.R_mo_490051_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
The nine-point case with a triple follows from a weighted sum of element
balances. Group sets by their part outside a fixed triple. The first weighting
can fail only if nine or ten outside triples lie on the same five-point set.
In that case the sixth outside point only occurs in outside parts of size at
least five, so a second weighting omitting that point proves the inequality.

At ten points the pairwise-intersecting triple case follows from incidence
bounds in the seven-point outside family. A second weighting handles the
exception where a point occurs only in the full outside part.

For disjoint triples, choose a pair maximizing singleton projections onto the
four remaining points. Bounds on the outside projections and checked searches
over the six inside points give the weighted balance for a maximizing pair.
The remaining cases both have at least eleven points.
-/

open Finset

namespace OMA.R_mo_490051_R1_H2_R1_H1_R1

private def balance {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (a : α) : ℤ :=
  ∑ A ∈ F, if a ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)

private theorem balance_iff {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (a : α) :
    0 ≤ balance F a ↔
      (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card := by
  have eq : balance F a =
      (∑ A ∈ F.filter (a ∈ ·), (A.card : ℤ)) -
      ∑ A ∈ F.filter (a ∉ ·), ((A.card : ℤ) + 1) := by
    simp only [balance, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases h : a ∈ A <;> simp [h]
  rw [eq, sub_nonneg]
  exact_mod_cast (Iff.rfl :
    (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card ↔
      (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card)

private theorem top_mem {n : ℕ} {F : Finset (Finset (Fin n))} (hn : 0 < n)
    (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) : univ ∈ F := by
  obtain ⟨A, hA, _⟩ := cover ⟨0, hn⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F card ⟨A, hA⟩
  have eq : (univ : Finset (Fin n)) = S := by
    ext k
    simp only [mem_univ, true_iff]
    obtain ⟨U, hU, hk⟩ := cover k
    have hu : S = S ∪ U := eq_of_subset_of_card_le subset_union_left (hmax _ (closed S hS U hU))
    rw [hu]
    exact mem_union.mpr (Or.inr hk)
  exact eq.symm ▸ hS

/-- Summing all the weighted balances counts a set once per element of the universe. -/

private def tripleFiberScore (r b : ℕ) : ℤ :=
  let k : ℤ := r
  let j : ℤ := b
  let a := k + j
  6 * (k * a - (3 - k) * (a + 1)) + (j * a - (5 - j) * (a + 1))

/-- Each nonempty fibre of deletion of the distinguished triple is union-closed
on three points and contains the full triple. -/
private theorem triple_fiber_nonnegative (b : Fin 6) :
    ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ A ∈ G, ∀ D ∈ G, A ∪ D ∈ G) →
      (∀ A ∈ G, A.card + b.val ≠ 1 ∧ A.card + b.val ≠ 2) →
      0 ≤ ∑ A ∈ G, tripleFiberScore A.card b.val := by
  fin_cases b <;> decide +kernel

private def partialBalance {α : Type*} [DecidableEq α] (C A : Finset α) : ℤ :=
  ∑ k ∈ C, if k ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)

private theorem partial_balance_formula {α : Type*} [DecidableEq α] (C A : Finset α) :
    partialBalance C A = (↑(C ∩ A).card : ℤ) * A.card -
      ((C.card : ℤ) - (C ∩ A).card) * ((A.card : ℤ) + 1) := by
  have hit : C.filter (· ∈ A) = C ∩ A := by ext k; simp
  have miss : C.filter (· ∉ A) = C \ A := filter_notMem_eq_sdiff
  have missing : (C \ A).card = C.card - (C ∩ A).card := by
    have e := card_sdiff_add_card_inter C A
    omega
  have bound : (C ∩ A).card ≤ C.card := card_le_card inter_subset_left
  calc
    _ = (∑ k ∈ C, if k ∈ A then (A.card : ℤ) else 0) -
          ∑ k ∈ C, if k ∉ A then ((A.card : ℤ) + 1) else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases hk : k ∈ A <;> simp [hk]
    _ = _ := by
      rw [← sum_filter, ← sum_filter, hit, miss, sum_const, sum_const, missing]
      simp only [nsmul_eq_mul, Nat.cast_sub bound]

/-- Total signed contribution from an `a`-element set meeting the distinguished
points in `x` points and the selected outside points in `y` points. -/
private def fiberContribution (r m w a x y : ℕ) : ℤ :=
  (w : ℤ) * ((x : ℤ) * a - ((r : ℤ) - x) * ((a : ℤ) + 1)) +
    ((y : ℤ) * a - ((m : ℤ) - y) * ((a : ℤ) + 1))

private theorem weight_fibers {n r m w : ℕ} (F : Finset (Finset (Fin n)))
    (W C : Finset (Fin n)) (hW : W.card = r) (hWF : W ∈ F)
    (hC : C.card ≤ m) (disj : Disjoint W C)
    (closed : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (allow : ℕ → Prop) (ha : ∀ A ∈ F, allow A.card)
    (lower : Finset (Fin n) → ℤ)
    (localLower : ∀ B ∈ F.image (fun A => A \ W), ∀ G : Finset (Finset (Fin r)),
      univ ∈ G → (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) →
      (∀ U ∈ G, allow (U.card + B.card)) → (∅ ∈ G → B ∈ F) →
      lower B ≤ ∑ U ∈ G, fiberContribution r m w (U.card + B.card) U.card (C ∩ B).card) :
    (∑ B ∈ F.image (fun A => A \ W), lower B) ≤
      (w : ℤ) * (∑ k ∈ W, balance F k) + ∑ k ∈ C, balance F k := by
  classical
  let e := (W.equivFinOfCardEq hW).symm
  let emb : Fin r ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let trace (A : Finset (Fin n)) : Finset (Fin r) := univ.filter fun i => emb i ∈ A
  have trace_maps (A : Finset (Fin n)) : (trace A).map emb = A ∩ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2, (e i).property⟩
    · intro hx
      obtain ⟨hxa, hxw⟩ := mem_inter.mp hx
      let i := e.symm ⟨x, hxw⟩
      have eq : emb i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxw⟩)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hxa⟩, eq⟩
  have size_trace (A : Finset (Fin n)) : (trace A).card = (A ∩ W).card := by
    rw [← trace_maps A, card_map]
  have trace_union (A D : Finset (Fin n)) : trace (A ∪ D) = trace A ∪ trace D := by
    ext x
    simp [trace]
  have trace_W : trace W = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e x).property⟩⟩
  let parts := F.image fun A => A \ W
  let weighted (A : Finset (Fin n)) : ℤ := (w : ℤ) * partialBalance W A + partialBalance C A
  have fiber_lower (B : Finset (Fin n)) (hB : B ∈ parts) :
      lower B ≤ ∑ A ∈ F.filter (fun A => A \ W = B), weighted A := by
    let fiber := F.filter (fun A => A \ W = B)
    let G := fiber.image trace
    obtain ⟨A0, hA0, eq0⟩ := mem_image.mp hB
    have all : univ ∈ G := by
      have mem : A0 ∪ W ∈ fiber := mem_filter.mpr ⟨closed A0 hA0 W hWF, by
        simp [union_sdiff_distrib, eq0]⟩
      exact mem_image.mpr ⟨A0 ∪ W, mem, by simp [trace_union, trace_W]⟩
    have join : ∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G := by
      intro U hU V hV
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hV
      obtain ⟨af, aeq⟩ := mem_filter.mp hA
      obtain ⟨xf, xeq⟩ := mem_filter.mp hX
      have mem : A ∪ X ∈ fiber := mem_filter.mpr ⟨closed A af X xf, by
        rw [union_sdiff_distrib, aeq, xeq, union_idempotent]⟩
      exact mem_image.mpr ⟨A ∪ X, mem, trace_union A X⟩
    have total (A : Finset (Fin n)) (hA : A ∈ fiber) : A.card = (trace A).card + B.card := by
      have eq := card_sdiff_add_card_inter A W
      rw [(mem_filter.mp hA).2, ← size_trace A] at eq
      omega
    have size : ∀ U ∈ G, allow (U.card + B.card) := by
      intro U hU
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
      rw [← total A hA]
      exact ha A (mem_filter.mp hA).1
    have empty : ∅ ∈ G → B ∈ F := by
      intro mem
      obtain ⟨A, hA, eq⟩ := mem_image.mp mem
      obtain ⟨af, aeq⟩ := mem_filter.mp hA
      have inter : A ∩ W = ∅ := by rw [← trace_maps A, eq, map_empty]
      have same : B = A := by
        have split := sdiff_union_inter A W
        rw [aeq, inter, union_empty] at split
        exact split
      exact same ▸ af
    have inj : Set.InjOn trace (↑fiber : Set (Finset (Fin n))) := by
      intro A hA X hX eq
      have same : A ∩ W = X ∩ W := by rw [← trace_maps A, eq, trace_maps X]
      calc
        A = (A \ W) ∪ (A ∩ W) := (sdiff_union_inter A W).symm
        _ = (X \ W) ∪ (X ∩ W) := by rw [(mem_filter.mp hA).2, (mem_filter.mp hX).2, same]
        _ = X := sdiff_union_inter X W
    have contribution (A : Finset (Fin n)) (hA : A ∈ fiber) :
        fiberContribution r m w ((trace A).card + B.card) (trace A).card (C ∩ B).card ≤
          weighted A := by
      have eqC : C ∩ A = C ∩ B := by
        rw [← (mem_filter.mp hA).2]
        ext x
        simp only [mem_inter, mem_sdiff]
        constructor
        · rintro ⟨hc, hh⟩
          exact ⟨hc, hh, fun hw => disjoint_left.mp disj hw hc⟩
        · rintro ⟨hc, hh, _⟩
          exact ⟨hc, hh⟩
      have rel := mul_le_mul_of_nonneg_right
        (show (C.card : ℤ) - (C ∩ B).card ≤ (m : ℤ) - (C ∩ B).card by omega)
        (show 0 ≤ (A.card : ℤ) + 1 by positivity)
      simp only [weighted, partial_balance_formula, inter_comm W A, ← size_trace, hW,
        eqC, fiberContribution]
      rw [total A hA, Nat.cast_add] at rel ⊢
      linarith
    change lower B ≤ ∑ A ∈ fiber, weighted A
    calc
      _ ≤ ∑ U ∈ G, fiberContribution r m w (U.card + B.card) U.card (C ∩ B).card :=
        localLower B hB G all join size empty
      _ = ∑ A ∈ fiber, fiberContribution r m w ((trace A).card + B.card) (trace A).card (C ∩ B).card :=
        sum_image inj
      _ ≤ _ := sum_le_sum contribution
  have fiber_sum : (∑ B ∈ parts, ∑ A ∈ F.filter (fun A => A \ W = B), weighted A) =
      ∑ A ∈ F, weighted A := sum_fiberwise_of_maps_to (fun A hA => mem_image_of_mem _ hA) weighted
  have sum_partial (S : Finset (Fin n)) : (∑ A ∈ F, partialBalance S A) =
      ∑ k ∈ S, balance F k := sum_comm
  calc
    _ ≤ ∑ B ∈ parts, ∑ A ∈ F.filter (fun A => A \ W = B), weighted A := sum_le_sum fiber_lower
    _ = ∑ A ∈ F, weighted A := fiber_sum
    _ = _ := by simp only [weighted, sum_add_distrib, ← mul_sum, sum_partial]

private theorem witness_of_nonnegative_weighted {n w : ℕ} (F : Finset (Finset (Fin n)))
    (W C : Finset (Fin n)) (hW : W.Nonempty) (hw : 0 < w)
    (h : 0 ≤ (w : ℤ) * (∑ k ∈ W, balance F k) + ∑ k ∈ C, balance F k) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  by_contra! noWitness
  have neg (k : Fin n) : balance F k < 0 :=
    lt_of_not_ge (fun hh => (noWitness k).not_ge ((balance_iff F k).mp hh))
  have first : (w : ℤ) * (∑ k ∈ W, balance F k) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hw) (sum_neg (fun k _ => neg k) hW)
  have second : (∑ k ∈ C, balance F k) ≤ 0 := sum_nonpos (fun k _ => (neg k).le)
  omega

private def partLower : ℕ → ℤ
  | 0 => 24
  | 1 => 87
  | 2 => 1
  | 3 => -33
  | 4 => 17
  | 5 => 55
  | 6 => 105
  | _ => 0

private theorem standard_triple_fiber (b : Fin 7) :
    ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ A ∈ G, ∀ D ∈ G, A ∪ D ∈ G) →
      (∀ A ∈ G, A.card + b.val ≠ 1 ∧ A.card + b.val ≠ 2) →
      partLower b.val ≤ ∑ A ∈ G, fiberContribution 3 6 9 (A.card + b.val) A.card b.val := by
  fin_cases b <;> decide +kernel

private theorem triple_fiber_omit_point : ∀ j : Fin 2,
    ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ A ∈ G, ∀ D ∈ G, A ∪ D ∈ G) →
      0 ≤ ∑ A ∈ G, fiberContribution 3 5 6 (A.card + (j.val + 5)) A.card (j.val + 4) := by
  intro j
  fin_cases j <;> decide +kernel

private theorem nine_triple_by_parts (F : Finset (Finset (Fin 9)))
    (W : Finset (Fin 9)) (hW : W.card = 3) (hWF : W ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noSmall : ∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2)
    (part_condition :
      (0 ≤ ∑ B ∈ F.image (fun A => A \ W), partLower B.card) ∨
      (∃ u ∈ ((univ : Finset (Fin 9)) \ W),
        ∀ B ∈ F.image (fun A => A \ W), u ∈ B → 5 ≤ B.card)) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let O := (univ : Finset (Fin 9)) \ W
  have sizeO : O.card = 6 := by
    change ((univ : Finset (Fin 9)) \ W).card = 6
    rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
  have dis : Disjoint W O := disjoint_left.mpr (fun _ hw ho => (mem_sdiff.mp ho).2 hw)
  have subs (B) (hB : B ∈ F.image (fun A => A \ W)) : B ⊆ O := by
    obtain ⟨A, _, he⟩ := mem_image.mp hB
    rw [← he]
    exact fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have nonemptyW : W.Nonempty := card_pos.mp (by omega)
  rcases part_condition with h | ⟨u, hu, permitted⟩
  · have total := weight_fibers (w := 9) (m := 6) F W O hW hWF sizeO.le dis closed
      (fun a => a ≠ 1 ∧ a ≠ 2) noSmall
      (fun B => partLower B.card) (by
        intro B hB G whole join m _
        have sub := subs B hB
        have b6 := (card_le_card sub).trans sizeO.le
        rw [inter_eq_right.mpr sub]
        exact standard_triple_fiber ⟨B.card, by omega⟩ G whole join m)
    exact witness_of_nonnegative_weighted (w := 9) F W O nonemptyW (by decide) (h.trans total)
  · let S := O.erase u
    have sizeS : S.card = 5 := by
      change (O.erase u).card = 5
      rw [card_erase_of_mem hu, sizeO]
    have disS := disjoint_of_subset_right (erase_subset u O) dis
    have total := weight_fibers (w := 6) (m := 5) F W S hW hWF sizeS.le disS closed
      (fun a => a ≠ 1 ∧ a ≠ 2) noSmall
      (fun _ => 0) (by
        intro B hB G whole join m _
        have sub := subs B hB
        have b6 := (card_le_card sub).trans sizeO.le
        by_cases ub : u ∈ B
        · have h5 := permitted B hB ub
          have eq : S ∩ B = B.erase u := by
            ext x
            simp only [S, mem_inter, mem_erase]
            aesop
          rw [eq, card_erase_of_mem ub]
          rcases (by omega : B.card = 5 ∨ B.card = 6) with b | b
          · rw [b]
            exact triple_fiber_omit_point 0 G whole join
          · rw [b]
            exact triple_fiber_omit_point 1 G whole join
        · have ss : B ⊆ S := fun x hx => mem_erase.mpr ⟨fun eq => ub (eq ▸ hx), sub hx⟩
          have b5 := (card_le_card ss).trans sizeS.le
          rw [inter_eq_right.mpr ss]
          have hh := triple_fiber_nonnegative ⟨B.card, by omega⟩ G whole join m
          simpa only [tripleFiberScore, fiberContribution, Nat.cast_add, Nat.cast_ofNat] using hh)
    apply witness_of_nonnegative_weighted (w := 6) F W S nonemptyW (by decide)
    simpa using total

namespace TripleIncidence

private def pairedTriples (i : Fin 5) : Finset (Finset (Fin 5)) :=
  {(univ : Finset (Fin 5)) \ {i, i + 1}, (univ : Finset (Fin 5)) \ {i + 2, i + 4}}

private theorem pairedTriples_cover :
    (univ : Finset (Fin 5)).biUnion pairedTriples = (univ : Finset (Fin 5)).powersetCard 3 := by
  decide +kernel

private theorem pairedTriples_union (i : Fin 5) :
    ∀ A ∈ pairedTriples i, ∀ B ∈ pairedTriples i, A ≠ B → A ∪ B = univ := by
  fin_cases i <;> decide +kernel

private theorem five_joins {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.card = 5)
    (T : Finset (Finset α)) (hT : T ⊆ U.powersetCard 3) (hlarge : 5 < T.card) :
    ∃ A ∈ T, ∃ B ∈ T, A ∪ B = U := by
  classical
  let e := (U.equivFinOfCardEq hU).symm
  let f : Fin 5 ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  have map_top : (univ : Finset (Fin 5)).map f = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    · intro hx
      exact mem_map.mpr ⟨e.symm ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
  let pieces (i : Fin 5) := (pairedTriples i).map (mapEmbedding f).toEmbedding
  have cover : (univ : Finset (Fin 5)).biUnion pieces = U.powersetCard 3 := by
    rw [← map_top, powersetCard_map, ← pairedTriples_cover]
    ext A
    constructor
    · intro hA
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hA
      obtain ⟨B, hB, rfl⟩ := mem_map.mp h
      exact mem_map.mpr ⟨B, mem_biUnion.mpr ⟨i, hi, hB⟩, rfl⟩
    · intro hA
      obtain ⟨B, hB, rfl⟩ := mem_map.mp hA
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hB
      exact mem_biUnion.mpr ⟨i, hi, mem_map.mpr ⟨B, h, rfl⟩⟩
  by_contra! noJoin
  let cells (i : Fin 5) := (pieces i).filter (· ∈ T)
  have cellSmall (i : Fin 5) : (cells i).card ≤ 1 := by
    by_contra! big
    obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp big
    obtain ⟨hAp, hAt⟩ := mem_filter.mp hA
    obtain ⟨hBp, hBt⟩ := mem_filter.mp hB
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hAp
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hBp
    have ab : a ≠ b := fun eq => hne (by rw [eq])
    apply noJoin _ hAt _ hBt
    change a.map f ∪ b.map f = U
    rw [← map_union, pairedTriples_union i a ha b hb ab, map_top]
  have sub : T ⊆ (univ : Finset (Fin 5)).biUnion cells := by
    intro A hA
    have part := hT hA
    rw [← cover] at part
    obtain ⟨i, hi, hk⟩ := mem_biUnion.mp part
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hk, hA⟩⟩
  have bound : T.card ≤ 5 := calc
    _ ≤ ((univ : Finset (Fin 5)).biUnion cells).card := card_le_card sub
    _ ≤ ∑ i : Fin 5, (cells i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 5, 1 := sum_le_sum (fun i _ => cellSmall i)
    _ = _ := by simp
  exact (not_lt_of_ge bound) hlarge

private theorem three_to_five_count {α : Type*} [DecidableEq α] (F T : Finset (Finset α))
    (W : Finset α) (hTF : T ⊆ F)
    (hT : T ⊆ W.powersetCard 3)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    Nat.choose (W.card - 3) 2 * T.card ≤
      5 * Nat.choose W.card 5 + 5 * (F.filter (fun A => A.card = 5)).card := by
  let candidates := W.powersetCard 5
  let contained (U : Finset α) := T.filter (fun A => A ⊆ U)
  have count_fives : candidates.filter (· ∈ F) ⊆ F.filter (fun A => A.card = 5) :=
    fun U hU => mem_filter.mpr ⟨(mem_filter.mp hU).2, (mem_powersetCard.mp (mem_filter.mp hU).1).2⟩
  have count_upper {U : Finset α} (hU : U ∈ candidates) :
      (contained U).card ≤ 5 + (if U ∈ F then 5 else 0) := by
    have sub : contained U ⊆ U.powersetCard 3 := by
      intro A hA
      obtain ⟨hTA, hsub⟩ := mem_filter.mp hA
      exact mem_powersetCard.mpr ⟨hsub, (mem_powersetCard.mp (hT hTA)).2⟩
    have size := (mem_powersetCard.mp hU).2
    by_cases h : U ∈ F
    · simp only [if_pos h]
      have upper := card_le_card sub
      rw [card_powersetCard, size] at upper
      exact upper
    · simp only [if_neg h, Nat.add_zero]
      by_contra! hbig
      obtain ⟨A, hA, B, hB, eq⟩ := five_joins U size (contained U) sub hbig
      have hAF : A ∈ F := hTF (mem_filter.mp hA).1
      have hBF : B ∈ F := hTF (mem_filter.mp hB).1
      exact h (eq ▸ closed A hAF B hBF)
  have count_exact : (∑ U ∈ candidates, (contained U).card) =
      Nat.choose (W.card - 3) 2 * T.card := by
    calc
      _ = ∑ U ∈ candidates, ∑ A ∈ T, if A ⊆ U then (1 : ℕ) else 0 := by
        simp only [contained, ← sum_filter]
        simp
      _ = ∑ A ∈ T, ∑ U ∈ candidates, if A ⊆ U then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _A ∈ T, Nat.choose (W.card - 3) 2 := by
        apply sum_congr rfl
        intro A hA
        obtain ⟨hAW, h3⟩ := mem_powersetCard.mp (hT hA)
        rw [← sum_filter]
        simpa [h3] using card_filter_powersetCard_subset A W 5 hAW (by omega)
      _ = _ := by simp [Nat.mul_comm]
  have count_total : (∑ U ∈ candidates, (5 + if U ∈ F then (5 : ℕ) else 0)) =
      5 * Nat.choose W.card 5 + 5 * (candidates.filter (· ∈ F)).card := by
    rw [sum_add_distrib, ← sum_filter]
    simp [candidates, card_powersetCard, Nat.mul_comm]
  rw [← count_exact]
  apply (sum_le_sum (fun U hU => count_upper hU)).trans
  rw [count_total]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 5 (card_le_card count_fives)) _

end TripleIncidence

namespace SixParts

private abbrev Ground := Fin 6
private abbrev Family := Finset (Finset Ground)

private def support (T : Family) (x : Ground) : Family :=
  T.filter (x ∈ ·)

private def minimumSupport (T : Family) (x : Ground) : Prop :=
  ∀ y, support T y ⊆ support T x → support T y = support T x

private noncomputable def minima (T : Family) : Finset Family := by
  classical
  exact (univ.filter (minimumSupport T)).image (support T)

private def incidenceClass (T Q : Family) : Finset Ground :=
  univ.filter (fun x => support T x = Q)

private theorem min_below (T : Family) (x : Ground) :
    ∃ i, minimumSupport T i ∧ support T i ⊆ support T x := by
  classical
  let eligible := univ.filter (fun i => support T i ⊆ support T x)
  obtain ⟨i, hi, hleast⟩ := exists_min_image eligible (fun j => (support T j).card)
    ⟨x, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  have hbelow := (mem_filter.mp hi).2
  refine ⟨i, ?_, hbelow⟩
  intro y hy
  exact eq_of_subset_of_card_le hy (hleast y (mem_filter.mpr ⟨mem_univ _, hy.trans hbelow⟩))

private theorem at_least_two_minima (T : Family)
    (hT : ∀ A ∈ T, A.card = 3)
    (cover : ∀ x : Ground, ∃ A ∈ T, x ∈ A) : 2 ≤ (minima T).card := by
  classical
  let above (Q : Family) : Finset Ground := univ.filter (fun x => Q ⊆ support T x)
  have bound {Q : Family} (hQ : Q ∈ minima T) : (above Q).card ≤ 3 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hQ
    obtain ⟨A, hA, hi⟩ := cover i
    have hs : A ∈ support T i := mem_filter.mpr ⟨hA, hi⟩
    have sub : above (support T i) ⊆ A := by
      intro j hj
      exact (mem_filter.mp ((mem_filter.mp hj).2 hs)).2
    exact (card_le_card sub).trans (hT A hA).le
  have covered : (univ : Finset Ground) ⊆ (minima T).biUnion above := by
    intro x _
    obtain ⟨i, hmin, hsub⟩ := min_below T x
    exact mem_biUnion.mpr ⟨support T i, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hmin⟩, rfl⟩,
      mem_filter.mpr ⟨mem_univ x, hsub⟩⟩
  have big : 6 ≤ 3 * (minima T).card := calc
    _ = (univ : Finset Ground).card := by decide
    _ ≤ ((minima T).biUnion above).card := card_le_card covered
    _ ≤ ∑ Q ∈ minima T, (above Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ minima T, 3 := sum_le_sum (fun _ hQ => bound hQ)
    _ = _ := by simp [Nat.mul_comm]
  omega

private theorem mem_of_covered {F : Family} {U : Finset Ground} (hU : U.Nonempty)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (cover : ∀ x ∈ U, ∃ A ∈ F, A ⊆ U ∧ x ∈ A) : U ∈ F := by
  classical
  let inside := F.filter (· ⊆ U)
  obtain ⟨i, hi⟩ := hU
  obtain ⟨A, hAF, hAU, _⟩ := cover i hi
  obtain ⟨B, hB, hmax⟩ := exists_max_image inside card ⟨A, mem_filter.mpr ⟨hAF, hAU⟩⟩
  have hBU := (mem_filter.mp hB).2
  have eq : U = B := by
    apply Subset.antisymm ?_ hBU
    intro x hx
    obtain ⟨C, hCF, hCU, hxC⟩ := cover x hx
    have hjoin : B ∪ C ∈ inside := mem_filter.mpr
      ⟨closed B (mem_filter.mp hB).1 C hCF, union_subset hBU hCU⟩
    have heq : B = B ∪ C := eq_of_subset_of_card_le subset_union_left (hmax _ hjoin)
    rw [heq]
    exact mem_union.mpr (Or.inr hxC)
  exact eq.symm ▸ (mem_filter.mp hB).1

private theorem class_nonempty {T : Family} {Q : Family} (hQ : Q ∈ minima T) :
    (incidenceClass T Q).Nonempty := by
  classical
  obtain ⟨i, _, rfl⟩ := mem_image.mp hQ
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

private theorem singleton_count {F T : Family} (hTF : T ⊆ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ((minima T).filter (fun Q => (incidenceClass T Q).card = 1)).card ≤
      (F.filter (fun A => A.card = 5)).card := by
  classical
  let I := univ.filter (fun i : Ground => minimumSupport T i ∧
    ∀ j, support T j = support T i → j = i)
  let fives := F.filter (fun A => A.card = 5)
  have sub : (minima T).filter (fun Q => (incidenceClass T Q).card = 1) ⊆
      I.image (support T) := by
    intro Q hQ
    obtain ⟨hQ, hcount⟩ := mem_filter.mp hQ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hQ
    obtain ⟨i, eq⟩ := card_eq_one.mp hcount
    have hj' : j ∈ incidenceClass T (support T j) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [eq] at hj'
    have hij : j = i := mem_singleton.mp hj'
    have unique (k : Ground) (hk : support T k = support T j) : k = j := by
      have hkm : k ∈ incidenceClass T (support T j) := mem_filter.mpr ⟨mem_univ _, hk⟩
      rw [eq] at hkm
      exact (mem_singleton.mp hkm).trans hij.symm
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2, unique⟩, rfl⟩
  let erasePoint (i : Ground) := (univ : Finset Ground).erase i
  have bound (i : Ground) (hi : i ∈ I) : erasePoint i ∈ fives := by
    obtain ⟨hmin, huniq⟩ := (mem_filter.mp hi).2
    have hcard : (erasePoint i).card = 5 := by
      dsimp [erasePoint]
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hne : (erasePoint i).Nonempty := card_pos.mp (hcard.symm ▸ (by decide : 0 < 5))
    refine mem_filter.mpr ⟨mem_of_covered hne closed ?_, hcard⟩
    intro x hx
    have neq : x ≠ i := (mem_erase.mp hx).1
    have noSub : ¬ support T x ⊆ support T i := fun h => neq (huniq x (hmin x h))
    obtain ⟨A, hA, hnot⟩ := not_subset.mp noSub
    obtain ⟨hAT, hxA⟩ := mem_filter.mp hA
    have ni : i ∉ A := fun h => hnot (mem_filter.mpr ⟨hAT, h⟩)
    exact ⟨A, hTF hAT, subset_erase.mpr ⟨subset_univ _, ni⟩, hxA⟩
  have inj : Function.Injective erasePoint := by
    intro i j he
    by_contra neq
    have hm : i ∈ erasePoint j := mem_erase.mpr ⟨neq, mem_univ _⟩
    rw [← he] at hm
    exact notMem_erase _ _ hm
  exact (card_le_card sub).trans (card_image_le.trans
    (card_le_card_of_injOn erasePoint bound inj.injOn))

private theorem class_disjoint {T Q P : Family} (hne : Q ≠ P) :
    Disjoint (incidenceClass T Q) (incidenceClass T P) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

private theorem class_subset_of_point {T Q : Family} {A : Finset Ground} {x : Ground}
    (hA : A ∈ T) (hxA : x ∈ A) (hxQ : x ∈ incidenceClass T Q) :
    incidenceClass T Q ⊆ A := by
  intro y hy
  have ex := (mem_filter.mp hxQ).2
  have ey := (mem_filter.mp hy).2
  have ha : A ∈ support T x := mem_filter.mpr ⟨hA, hxA⟩
  rw [ex, ← ey] at ha
  exact (mem_filter.mp ha).2

private theorem count_from_large_classes (T : Family) (hT : ∀ A ∈ T, A.card = 3)
    (K : Finset Family) (large : ∀ Q ∈ K, 1 < (incidenceClass T Q).card) :
    ∃ W : Finset Ground,
      W.card + 2 * K.card ≤ 6 ∧
      T.card ≤ Nat.choose W.card 3 + K.card * max 1 W.card := by
  classical
  let B := K.biUnion (incidenceClass T)
  let W := (univ : Finset Ground) \ B
  let extras (Q : Family) : Family :=
    if (incidenceClass T Q).card = 2 then W.image (fun a => insert a (incidenceClass T Q))
    else {incidenceClass T Q}
  let allowed := W.powersetCard 3 ∪ K.biUnion extras
  have hdis : (↑K : Set Family).PairwiseDisjoint (incidenceClass T) := by
    intro Q _ P _ hne
    exact class_disjoint hne
  have hK : 2 * K.card ≤ B.card := by
    change _ ≤ (K.biUnion (incidenceClass T)).card
    rw [card_biUnion hdis]
    have h := sum_le_sum (s := K) (f := fun _ => 2)
      (g := fun Q => (incidenceClass T Q).card) (fun Q hQ => large Q hQ)
    simpa [Nat.mul_comm] using h
  have hsum : W.card + 2 * K.card ≤ 6 := by
    change ((univ : Finset Ground) \ B).card + 2 * K.card ≤ 6
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
    have : B.card ≤ 6 := by simpa using card_le_univ B
    omega
  have sub : T ⊆ allowed := by
    intro A hA
    by_cases hinside : A ⊆ W
    · exact mem_union.mpr (Or.inl (mem_powersetCard.mpr ⟨hinside, hT A hA⟩))
    obtain ⟨x, hxA, hxW⟩ := not_subset.mp hinside
    have hxB : x ∈ B := by
      by_contra h
      exact hxW (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hxB
    let C := incidenceClass T Q
    have hCA : C ⊆ A := class_subset_of_point hA hxA hxQ
    have hC_le : C.card ≤ 3 := (card_le_card hCA).trans (hT A hA).le
    have hC_ge : 2 ≤ C.card := large Q hQ
    apply mem_union.mpr
    right
    apply mem_biUnion.mpr
    refine ⟨Q, hQ, ?_⟩
    by_cases htwo : C.card = 2
    · have hdif : (A \ C).card = 1 := by
        rw [card_sdiff_of_subset hCA, hT A hA, htwo]
      obtain ⟨z, heq⟩ := card_eq_one.mp hdif
      have hz : z ∈ A \ C := by rw [heq]; simp
      have hzA := (mem_sdiff.mp hz).1
      have hnC := (mem_sdiff.mp hz).2
      have hzW : z ∈ W := by
        apply mem_sdiff.mpr
        refine ⟨mem_univ _, ?_⟩
        intro hzB
        obtain ⟨P, hP, hzP⟩ := mem_biUnion.mp hzB
        have hne : Q ≠ P := by
          intro h
          apply hnC
          change z ∈ incidenceClass T Q
          simpa only [h] using hzP
        have hPA : incidenceClass T P ⊆ A := class_subset_of_point hA hzA hzP
        have big := card_le_card (union_subset hCA hPA)
        rw [card_union_of_disjoint (class_disjoint hne), hT A hA] at big
        have hp := large P hP
        change C.card + (incidenceClass T P).card ≤ 3 at big
        omega
      have eq : insert z C = A := by
        apply eq_of_subset_of_card_le (insert_subset hzA hCA)
        rw [card_insert_of_notMem hnC, htwo, hT A hA]
      change A ∈ (if C.card = 2 then W.image (fun a => insert a C) else {C})
      rw [if_pos htwo]
      exact mem_image.mpr ⟨z, hzW, eq⟩
    · have hsize : C.card = 3 := by omega
      have eq : C = A := eq_of_subset_of_card_le hCA (by rw [hsize, hT A hA])
      change A ∈ (if C.card = 2 then W.image (fun a => insert a C) else {C})
      rw [if_neg htwo]
      exact mem_singleton.mpr eq.symm
  have extra_card (Q : Family) : (extras Q).card ≤ max 1 W.card := by
    by_cases h2 : (incidenceClass T Q).card = 2
    · simp only [extras, if_pos h2]
      exact card_image_le.trans (le_max_right _ _)
    · simp only [extras, if_neg h2, card_singleton]
      exact le_max_left _ _
  have output_card : allowed.card ≤ Nat.choose W.card 3 + K.card * max 1 W.card := calc
    _ ≤ (W.powersetCard 3).card + (K.biUnion extras).card := card_union_le _ _
    _ ≤ Nat.choose W.card 3 + ∑ Q ∈ K, (extras Q).card := by
      rw [card_powersetCard]
      exact Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _Q ∈ K, max 1 W.card := sum_le_sum (fun Q _ => extra_card Q)
        _ = _ := by simp
  exact ⟨W, hsum, (card_le_card sub).trans output_card⟩

private def cone (T Q : Family) : Finset Ground := univ.filter fun x => Q ⊆ support T x

private theorem cone_subset {T Q : Family} {A : Finset Ground} (hA : A ∈ Q) : cone T Q ⊆ A := by
  intro x hx
  exact (mem_filter.mp ((mem_filter.mp hx).2 hA)).2

private theorem degree_bound (T : Family) (triple : ∀ A ∈ T, A.card = 3) (i : Ground)
    (hc : (cone T (support T i)).card ≤ 3) :
    (support T i).card ≤ Nat.choose (6 - (cone T (support T i)).card) (3 - (cone T (support T i)).card) := by
  let C := cone T (support T i)
  have sub : support T i ⊆ ((univ : Finset Ground).powersetCard 3).filter (C ⊆ ·) := by
    intro A ha
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ A, triple A (mem_filter.mp ha).1⟩,
      cone_subset ha⟩
  have h := card_le_card sub
  rw [card_filter_powersetCard_subset C univ 3 (subset_univ _) hc, card_univ, Fintype.card_fin] at h
  exact h

private theorem count_from_degrees (T : Family) (triple : ∀ A ∈ T, A.card = 3)
    (I : Finset Ground) : T.card ≤ Nat.choose (6 - I.card) 3 + ∑ i ∈ I, (support T i).card := by
  let rest := (univ : Finset Ground) \ I
  have sub : T ⊆ rest.powersetCard 3 ∪ I.biUnion (support T) := by
    intro A hA
    by_cases h : ∃ i ∈ I, i ∈ A
    · obtain ⟨i, hi, ia⟩ := h
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hA, ia⟩⟩))
    · exact mem_union.mpr (Or.inl (mem_powersetCard.mpr
        ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hi => h ⟨x, hi, hx⟩⟩, triple A hA⟩))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  rw [card_powersetCard]
  have size : rest.card = 6 - I.card := by
    change ((univ : Finset Ground) \ I).card = _
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]
  rw [size]
  exact Nat.add_le_add_left card_biUnion_le _

private theorem cones_at_capacity {I : Finset Ground} {d : Ground → ℕ} {m : ℕ}
    (cap : ∀ i ∈ I, d i ≤ m) (large : I.card * m ≤ ∑ i ∈ I, d i) :
    ∀ i ∈ I, d i = m := by
  intro i hi
  by_contra! ne
  have rest : (∑ j ∈ I.erase i, d j) ≤ (I.erase i).card * m := calc
    _ ≤ ∑ _j ∈ I.erase i, m := sum_le_sum (fun j hj => cap j (mem_erase.mp hj).2)
    _ = _ := by simp
  have small : d i < m := lt_of_le_of_ne (cap i hi) ne
  have total := Nat.add_lt_add_of_le_of_lt rest small
  have size : (I.erase i).card.succ = I.card := card_erase_add_one hi
  rw [sum_erase_add _ _ hi, ← Nat.succ_mul, size] at total
  exact (Nat.not_lt_of_ge large) total

private theorem singleton_minima_bounds {F T : Family}
    (hTF : T ⊆ F) (triple : ∀ A ∈ T, A.card = 3)
    (cover : ∀ x : Ground, ∃ A ∈ T, x ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (singletons : ∀ Q ∈ minima T, (incidenceClass T Q).card = 1) :
    let fiveCount := (F.filter (fun A => A.card = 5)).card
    2 ≤ fiveCount ∧ (fiveCount ≤ 2 → T.card ≤ 6) ∧ (fiveCount ≤ 3 → T.card ≤ 13) := by
  classical
  let I := (univ : Finset Ground).filter (minimumSupport T)
  let d (i : Ground) := (cone T (support T i)).card
  let g := (F.filter (fun A => A.card = 5)).card
  have eq : I.image (support T) = minima T := rfl
  have inj : Set.InjOn (support T) (↑I : Set Ground) := by
    intro i hi j hj h
    have minimum : support T i ∈ minima T := by
      rw [← eq]
      exact mem_image_of_mem _ hi
    obtain ⟨x, hx⟩ := card_eq_one.mp (singletons (support T i) minimum)
    have ai : i ∈ incidenceClass T (support T i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have aj : j ∈ incidenceClass T (support T i) := mem_filter.mpr ⟨mem_univ _, h.symm⟩
    rw [hx] at ai aj
    exact (mem_singleton.mp ai).trans (mem_singleton.mp aj).symm
  have count : I.card = (minima T).card := (card_image_of_injOn inj).symm.trans (congrArg card eq)
  have min2 : 2 ≤ I.card := count.symm ▸ at_least_two_minima T triple cover
  have maxg : I.card ≤ g := by
    have bound := singleton_count hTF closed
    have same : (minima T).filter (fun Q => (incidenceClass T Q).card = 1) = minima T :=
      filter_eq_self.mpr singletons
    rw [same, ← count] at bound
    exact bound
  have covers : (univ : Finset Ground) ⊆ I.biUnion (fun i => cone T (support T i)) := by
    intro x _
    obtain ⟨i, mini, below⟩ := min_below T x
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, mini⟩, mem_filter.mpr ⟨mem_univ _, below⟩⟩
  have sumD : 6 ≤ ∑ i ∈ I, d i := by
    have x := (card_le_card covers).trans (card_biUnion_le (s := I) (t := fun i => cone T (support T i)))
    simpa using x
  have cap (i : Ground) : d i ≤ 3 := by
    obtain ⟨A, hA, hi⟩ := cover i
    have hs : A ∈ support T i := mem_filter.mpr ⟨hA, hi⟩
    exact (card_le_card (cone_subset hs)).trans (triple A hA).le
  have tBound := count_from_degrees T triple I
  have t2 (ci : I.card = 2) : T.card ≤ 6 := by
    have saturation := cones_at_capacity (d := d) (m := 3) (fun i _ => cap i) (by rw [ci]; exact sumD)
    have upper : (∑ i ∈ I, (support T i).card) ≤ 2 := calc
      _ ≤ ∑ _i ∈ I, 1 := sum_le_sum (fun i hi => by
        have h := degree_bound T triple i (cap i)
        change _ ≤ Nat.choose (6 - d i) (3 - d i) at h
        rw [saturation i hi] at h
        exact h)
      _ = _ := by simp [ci]
    rw [ci] at tBound
    change T.card ≤ 4 + _ at tBound
    omega
  refine ⟨by omega, fun small => t2 (by change g ≤ 2 at small; omega), ?_⟩
  intro small
  change g ≤ 3 at small
  by_cases ci : I.card = 2
  · exact (t2 ci).trans (by decide)
  have ci : I.card = 3 := by omega
  by_contra! many
  have hcap2 (i : Ground) : d i ≤ 2 := by
    by_contra! big
    have h3 : d i = 3 := by have := cap i; omega
    have smallDegree := degree_bound T triple i (cap i)
    change _ ≤ Nat.choose (6 - d i) (3 - d i) at smallDegree
    rw [h3] at smallDegree
    change (support T i).card ≤ 1 at smallDegree
    have pointBound := count_from_degrees T triple {i}
    simp only [card_singleton, sum_singleton] at pointBound
    change T.card ≤ 10 + _ at pointBound
    omega
  have saturation := cones_at_capacity (d := d) (m := 2) (fun i _ => hcap2 i) (by rw [ci]; exact sumD)
  have upper : (∑ i ∈ I, (support T i).card) ≤ 12 := calc
    _ ≤ ∑ _i ∈ I, 4 := sum_le_sum (fun i hi => by
      have h := degree_bound T triple i (cap i)
      change _ ≤ Nat.choose (6 - d i) (3 - d i) at h
      rw [saturation i hi] at h
      exact h)
    _ = _ := by simp [ci]
  rw [ci] at tBound
  change T.card ≤ 1 + _ at tBound
  omega

private theorem duplicate_support_bounds {F T : Family}
    (hTF : T ⊆ F) (triple : ∀ A ∈ T, A.card = 3)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {x y : Ground} (hne : x ≠ y) (same : support T x = support T y) :
    ∃ d : ℕ, d ≤ 4 ∧ T.card ≤ 4 + d ∧
      Nat.choose d 2 ≤ (F.filter (fun A => A.card = 4)).card := by
  let C : Finset Ground := {x, y}
  let R := (univ : Finset Ground) \ C
  let third := R.filter (fun z => insert z C ∈ T)
  have c2 : C.card = 2 := by simp [C, hne]
  have r4 : R.card = 4 := by
    change ((univ : Finset Ground) \ C).card = 4
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, c2]
  have bound : third.card ≤ 4 := (card_le_card (filter_subset _ _)).trans r4.le
  have both {A : Finset Ground} (ha : A ∈ T) : x ∈ A ↔ y ∈ A := by
    constructor
    · intro hx
      have h : A ∈ support T x := mem_filter.mpr ⟨ha, hx⟩
      rw [same] at h
      exact (mem_filter.mp h).2
    · intro hy
      have h : A ∈ support T y := mem_filter.mpr ⟨ha, hy⟩
      rw [← same] at h
      exact (mem_filter.mp h).2
  have cover : T ⊆ R.powersetCard 3 ∪ third.image (fun z => insert z C) := by
    intro A ha
    by_cases hx : x ∈ A
    · have sub : C ⊆ A := insert_subset hx (singleton_subset_iff.mpr ((both ha).mp hx))
      have h1 : (A \ C).card = 1 := by rw [card_sdiff_of_subset sub, triple A ha, c2]
      obtain ⟨z, hz⟩ := card_eq_one.mp h1
      have hm : z ∈ A \ C := by simp [hz]
      have eq : insert z C = A := by
        have he := sdiff_union_inter A C
        rw [hz, inter_eq_right.mpr sub] at he
        simpa using he
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨z,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hm).2⟩, eq.symm ▸ ha⟩, eq⟩))
    · have hy := fun h => hx ((both ha).mpr h)
      have sub : A ⊆ R := by
        intro z hz
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        simp only [C, mem_insert, mem_singleton]
        rintro (rfl | rfl)
        · exact hx hz
        · exact hy hz
      exact mem_union.mpr (Or.inl (mem_powersetCard.mpr ⟨sub, triple A ha⟩))
  have tBound : T.card ≤ 4 + third.card := calc
    _ ≤ (R.powersetCard 3 ∪ third.image (fun z => insert z C)).card := card_le_card cover
    _ ≤ (R.powersetCard 3).card + (third.image (fun z => insert z C)).card := card_union_le _ _
    _ ≤ _ := by rw [card_powersetCard, r4]; exact Nat.add_le_add_left card_image_le _
  let candidates := third.powersetCard 2
  have dis {A : Finset Ground} (ha : A ∈ candidates) : Disjoint A C :=
    disjoint_of_subset_left ((mem_powersetCard.mp ha).1.trans (filter_subset _ _)) disjoint_sdiff_self_left
  have inj : Set.InjOn (fun A : Finset Ground => A ∪ C) candidates := by
    intro A ha B hb eq
    have eq' := congrArg (fun U : Finset Ground => U \ C) eq
    simpa only [union_sdiff_cancel_right (dis ha), union_sdiff_cancel_right (dis hb)] using eq'
  have fours : candidates.image (fun A => A ∪ C) ⊆ F.filter (fun A => A.card = 4) := by
    intro U hu
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨sub, h2⟩ := mem_powersetCard.mp ha
    have h4 : (A ∪ C).card = 4 := by rw [card_union_of_disjoint (dis ha), h2, c2]
    obtain ⟨a, b, _, eq⟩ := card_eq_two.mp h2
    have atT := (mem_filter.mp (sub (show a ∈ A by simp [eq]))).2
    have btT := (mem_filter.mp (sub (show b ∈ A by simp [eq]))).2
    have he : insert a C ∪ insert b C = A ∪ C := by
      ext v
      simp only [eq, mem_union, mem_insert, mem_singleton]
      tauto
    exact mem_filter.mpr ⟨he ▸ closed _ (hTF atT) _ (hTF btT), h4⟩
  have cnt := card_le_card fours
  rw [card_image_of_injOn inj] at cnt
  change (third.powersetCard 2).card ≤ _ at cnt
  rw [card_powersetCard] at cnt
  exact ⟨third.card, bound, tBound, cnt⟩

private theorem sparse_without_fours {F T : Family} (hTF : T ⊆ F)
    (triple : ∀ A ∈ T, A.card = 3) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noFour : ∀ A ∈ F, A.card ≠ 4)
    (K : Finset Family) (k2 : 2 ≤ K.card)
    (large : ∀ Q ∈ K, 1 < (incidenceClass T Q).card) : T.card ≤ 3 := by
  let B := K.biUnion (incidenceClass T)
  have dis : (↑K : Set Family).PairwiseDisjoint (incidenceClass T) :=
    fun _ _ _ _ hn => class_disjoint hn
  have occupied : 2 * K.card ≤ B.card := by
    change _ ≤ (K.biUnion (incidenceClass T)).card
    rw [card_biUnion dis]
    have h := sum_le_sum (s := K) (f := fun _ => 2) (g := fun Q => (incidenceClass T Q).card)
      (fun Q hQ => large Q hQ)
    simpa [Nat.mul_comm] using h
  have cap : B.card ≤ 6 := by simpa using card_le_univ B
  have sizeR : ((univ : Finset Ground) \ B).card ≤ 2 := by
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
    omega
  let group (Q : Family) := T.filter (fun A => incidenceClass T Q ⊆ A)
  have cover : T ⊆ K.biUnion group := by
    intro A ha
    have notAll : ¬ A ⊆ (univ : Finset Ground) \ B := by
      intro all
      have := card_le_card all
      have := triple A ha
      omega
    obtain ⟨x, hx, hn⟩ := not_subset.mp notAll
    have hxB : x ∈ B := by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hxB
    exact mem_biUnion.mpr ⟨Q, hQ, mem_filter.mpr ⟨ha, class_subset_of_point ha hx hxQ⟩⟩
  have one (Q : Family) (hQ : Q ∈ K) : (group Q).card ≤ 1 := by
    by_contra! hg
    obtain ⟨A, ha, D, hd, hne⟩ := one_lt_card.mp hg
    obtain ⟨haT, hsubA⟩ := mem_filter.mp ha
    obtain ⟨hdT, hsubD⟩ := mem_filter.mp hd
    have low := (large Q hQ).trans_le (card_le_card (subset_inter hsubA hsubD))
    have eqSizes := card_union_add_card_inter A D
    have a3 := triple A haT
    have d3 := triple D hdT
    have big : 3 < (A ∪ D).card := by
      by_contra! small
      exact hne ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
    exact noFour _ (closed A (hTF haT) D (hTF hdT)) (by omega)
  have bound : T.card ≤ K.card := calc
    _ ≤ (K.biUnion group).card := card_le_card cover
    _ ≤ ∑ Q ∈ K, (group Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ K, 1 := sum_le_sum one
    _ = _ := by simp
  omega

private theorem two_triples_join_four {A B U : Finset Ground} (hAU : A ⊆ U) (hBU : B ⊆ U)
    (ha : A.card = 3) (hb : B.card = 3) (hu : U.card = 4) (ne : A ≠ B) : A ∪ B = U := by
  apply eq_of_subset_of_card_le (union_subset hAU hBU)
  by_contra! small
  have := card_le_card (subset_union_left : A ⊆ A ∪ B)
  have hs : (A ∪ B).card = 3 := by omega
  exact ne ((eq_of_subset_of_card_le subset_union_left (by rw [ha, hs])).trans
    (eq_of_subset_of_card_le subset_union_right (by rw [hb, hs])).symm)

private theorem triple_to_four_count (F T : Family) (W : Finset Ground)
    (hTF : T ⊆ F) (hT : T ⊆ W.powersetCard 3)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (W.card - 3) * T.card ≤ Nat.choose W.card 4 + 3 * (F.filter (fun A => A.card = 4)).card := by
  let choices := W.powersetCard 4
  let inside (U : Finset Ground) := T.filter (· ⊆ U)
  have isFour : choices.filter (· ∈ F) ⊆ F.filter (fun A => A.card = 4) :=
    fun A hA => mem_filter.mpr ⟨(mem_filter.mp hA).2, (mem_powersetCard.mp (mem_filter.mp hA).1).2⟩
  have local_bound {U : Finset Ground} (hU : U ∈ choices) :
      (inside U).card ≤ 1 + (if U ∈ F then 3 else 0) := by
    have hu := (mem_powersetCard.mp hU).2
    have sub : inside U ⊆ U.powersetCard 3 := fun A hA =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, (mem_powersetCard.mp (hT (mem_filter.mp hA).1)).2⟩
    by_cases inF : U ∈ F
    · simp only [if_pos inF]
      have count := card_le_card sub
      rw [card_powersetCard, hu] at count
      exact count
    · simp only [if_neg inF, Nat.add_zero]
      by_contra! many
      obtain ⟨A, hA, B, hB, ne⟩ := one_lt_card.mp many
      obtain ⟨au, a3⟩ := mem_powersetCard.mp (sub hA)
      obtain ⟨bu, b3⟩ := mem_powersetCard.mp (sub hB)
      have eq := two_triples_join_four au bu a3 b3 hu ne
      exact inF (eq ▸ closed _ (hTF (mem_filter.mp hA).1) _ (hTF (mem_filter.mp hB).1))
  have count : (∑ U ∈ choices, (inside U).card) = (W.card - 3) * T.card := calc
    _ = ∑ U ∈ choices, ∑ A ∈ T, if A ⊆ U then (1 : ℕ) else 0 := by
      simp only [inside, ← sum_filter]
      simp
    _ = ∑ A ∈ T, ∑ U ∈ choices, if A ⊆ U then (1 : ℕ) else 0 := sum_comm
    _ = ∑ _A ∈ T, (W.card - 3) := by
      apply sum_congr rfl
      intro A hA
      obtain ⟨sub, a3⟩ := mem_powersetCard.mp (hT hA)
      rw [← sum_filter]
      simpa [choices, a3] using card_filter_powersetCard_subset A W 4 sub (by omega)
    _ = _ := by simp [Nat.mul_comm]
  have cost : (∑ U ∈ choices, (1 + if U ∈ F then (3 : ℕ) else 0)) =
      Nat.choose W.card 4 + 3 * (choices.filter (· ∈ F)).card := by
    rw [sum_add_distrib, ← sum_filter]
    simp [choices, card_powersetCard, Nat.mul_comm]
  rw [← count]
  apply (sum_le_sum (fun U hU => local_bound hU)).trans
  rw [cost]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 (card_le_card isFour)) _

private theorem four_subsets_present {F T : Family} {W : Finset Ground}
    (hW : W.card = 5) (hT : T ⊆ W.powersetCard 3) (hTF : T ⊆ F)
    (many : 8 ≤ T.card) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    W.powersetCard 4 ⊆ F := by
  have missing : (W.powersetCard 3 \ T).card ≤ 2 := by
    rw [card_sdiff_of_subset hT, card_powersetCard, hW]
    change 10 - T.card ≤ 2
    omega
  intro U hU
  obtain ⟨sub, hu⟩ := mem_powersetCard.mp hU
  let inside := U.powersetCard 3
  have included : inside ⊆ W.powersetCard 3 := fun A hA =>
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hA).1.trans sub, (mem_powersetCard.mp hA).2⟩
  have atMost : (inside \ T).card ≤ 2 :=
    (card_le_card (show inside \ T ⊆ W.powersetCard 3 \ T from fun A hA =>
      mem_sdiff.mpr ⟨included (mem_sdiff.mp hA).1, (mem_sdiff.mp hA).2⟩)).trans missing
  have exactN : inside.card = 4 := by
    change (U.powersetCard 3).card = 4
    rw [card_powersetCard, hu]
    decide
  have split := card_sdiff_add_card_inter inside T
  obtain ⟨A, hA, B, hB, ne⟩ := one_lt_card.mp (show 1 < (inside ∩ T).card by omega)
  obtain ⟨hAu, hA3⟩ := mem_powersetCard.mp (mem_inter.mp hA).1
  obtain ⟨hBu, hB3⟩ := mem_powersetCard.mp (mem_inter.mp hB).1
  have eq := two_triples_join_four hAu hBu hA3 hB3 hu ne
  exact eq ▸ closed A (hTF (mem_inter.mp hA).2) B (hTF (mem_inter.mp hB).2)

private theorem full_support_score {F T : Family} (hTF : T ⊆ F)
    (hT : ∀ A ∈ T, A.card = 3) (cover : ∀ x : Ground, ∃ A ∈ T, x ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    33 * T.card ≤ 129 + 17 * (F.filter (fun A => A.card = 4)).card +
      55 * (F.filter (fun A => A.card = 5)).card := by
  classical
  let g := (F.filter (fun A => A.card = 5)).card
  let h := (F.filter (fun A => A.card = 4)).card
  change 33 * T.card ≤ 129 + 17 * h + 55 * g
  have sub : T ⊆ (univ : Finset Ground).powersetCard 3 := fun A ha =>
    mem_powersetCard.mpr ⟨subset_univ A, hT A ha⟩
  have tv : 3 * T.card ≤ 30 + 5 * g :=
    TripleIncidence.three_to_five_count F T univ hTF sub closed
  have tf : 3 * T.card ≤ 15 + 3 * h := triple_to_four_count F T univ hTF sub closed
  by_cases dense : 17 ≤ T.card
  · omega
  by_cases enough : 4 ≤ g
  · omega
  let K := (minima T).filter (fun Q => 1 < (incidenceClass T Q).card)
  have large (Q : Family) (hQ : Q ∈ K) : 1 < (incidenceClass T Q).card := (mem_filter.mp hQ).2
  by_cases hK : K.Nonempty
  · obtain ⟨Q, hQ⟩ := hK
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (large Q hQ)
    have eq : support T x = support T y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    obtain ⟨d, d4, td, dF⟩ := duplicate_support_bounds hTF hT closed ne eq
    by_cases empty : g = 0
    · have split : minima T ⊆ K := by
        intro P hP
        have pos := card_pos.mpr (class_nonempty hP)
        have ne1 : (incidenceClass T P).card ≠ 1 := by
          intro e
          have some : 1 ≤ ((minima T).filter (fun R => (incidenceClass T R).card = 1)).card :=
            card_pos.mpr ⟨P, mem_filter.mpr ⟨hP, e⟩⟩
          have bound := singleton_count hTF closed
          change _ ≤ g at bound
          omega
        exact mem_filter.mpr ⟨hP, by omega⟩
      have k2 := (at_least_two_minima T hT cover).trans (card_le_card split)
      obtain ⟨W, loc, bound⟩ := count_from_large_classes T hT K large
      have few : T.card ≤ 4 := by
        have w2 : W.card ≤ 2 := by omega
        rw [Nat.choose_eq_zero_of_lt (by omega : W.card < 3), Nat.zero_add] at bound
        rcases (by omega : K.card = 2 ∨ K.card = 3) with e | e
        · rw [e] at bound
          have : max 1 W.card ≤ 2 := max_le (by decide) w2
          omega
        · have wz : W.card = 0 := by omega
          rw [e, wz] at bound
          exact bound.trans (by decide)
      by_cases hf : h = 0
      · have noFour (A) (hAF : A ∈ F) : A.card ≠ 4 := by
          intro a4
          have pos : 1 ≤ h := card_pos.mpr ⟨A, mem_filter.mpr ⟨hAF, a4⟩⟩
          omega
        have tiny := sparse_without_fours hTF hT closed noFour K k2 large
        omega
      · omega
    by_cases one : g = 1
    · by_cases small : T.card ≤ 6
      · omega
      rcases (by omega : d = 3 ∨ d = 4) with de | de
      · rw [de] at dF
        change 3 ≤ h at dF
        omega
      · rw [de] at dF
        change 6 ≤ h at dF
        omega
    · omega
  · have all : ∀ Q ∈ minima T, (incidenceClass T Q).card = 1 := by
      intro Q hQ
      have pos := card_pos.mpr (class_nonempty hQ)
      by_contra ne
      exact hK ⟨Q, mem_filter.mpr ⟨hQ, by omega⟩⟩
    obtain ⟨low, two, three⟩ := singleton_minima_bounds hTF hT cover closed all
    change 2 ≤ g at low
    change g ≤ 2 → T.card ≤ 6 at two
    change g ≤ 3 → T.card ≤ 13 at three
    by_cases small : g ≤ 2
    · have := two small
      omega
    · have := three (by omega)
      omega

private theorem exceptional_shape (F : Family) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (bad : 129 + 17 * (F.filter (fun A => A.card = 4)).card +
      55 * (F.filter (fun A => A.card = 5)).card < 33 * (F.filter (fun A => A.card = 3)).card) :
    ∃ U : Finset Ground, U.card = 5 ∧ U ∈ F ∧
      (F.filter (fun A => A.card = 3)) ⊆ U.powersetCard 3 ∧
      9 ≤ (F.filter (fun A => A.card = 3)).card ∧ U.powersetCard 4 ⊆ F := by
  let T := F.filter (fun A => A.card = 3)
  let U := T.biUnion id
  let g := (F.filter (fun A => A.card = 5)).card
  let h := (F.filter (fun A => A.card = 4)).card
  change 129 + 17 * h + 55 * g < 33 * T.card at bad
  have tf : T ⊆ F := filter_subset _ _
  have ht (A) (ha : A ∈ T) : A.card = 3 := (mem_filter.mp ha).2
  have sub : T ⊆ U.powersetCard 3 := fun A ha =>
    mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨A, ha, hx⟩, ht A ha⟩
  have total := card_le_card sub
  rw [card_powersetCard] at total
  have memb (ne : U.Nonempty) : U ∈ F := by
    apply mem_of_covered ne closed
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    exact ⟨A, tf hA, (mem_powersetCard.mp (sub hA)).1, hxA⟩
  have cap : U.card ≤ 6 := by simpa using card_le_univ U
  by_cases tiny : U.card ≤ 4
  · have upper : T.card ≤ 4 := total.trans (Nat.choose_le_choose 3 tiny)
    have e : U.card = 4 := by
      by_contra ne
      have low := total.trans (Nat.choose_le_choose 3 (show U.card ≤ 3 by omega))
      change T.card ≤ 1 at low
      omega
    have pos : 1 ≤ h := card_pos.mpr ⟨U, mem_filter.mpr ⟨memb (card_pos.mp (by omega)), e⟩⟩
    omega
  by_cases five : U.card = 5
  · have uF := memb (card_pos.mp (by omega))
    have g1 : 1 ≤ g := card_pos.mpr ⟨U, mem_filter.mpr ⟨uF, five⟩⟩
    have incidence := triple_to_four_count F T U tf sub closed
    rw [five] at incidence
    change 2 * T.card ≤ 5 + 3 * h at incidence
    have t8 : 8 ≤ T.card := by omega
    have fours := four_subsets_present five sub tf t8 closed
    have h5 : 5 ≤ h := by
      have hf : U.powersetCard 4 ⊆ F.filter (fun A => A.card = 4) := fun A hA =>
        mem_filter.mpr ⟨fours hA, (mem_powersetCard.mp hA).2⟩
      have h0 := card_le_card hf
      rw [card_powersetCard, five] at h0
      exact h0
    have t9 : 9 ≤ T.card := by omega
    exact ⟨U, five, uF, sub, t9, fours⟩
  · have u6 : U.card = 6 := by omega
    have ueq : U = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [u6])
    have cover (x : Ground) : ∃ A ∈ T, x ∈ A :=
      mem_biUnion.mp (show x ∈ U by rw [ueq]; exact mem_univ _)
    have score := full_support_score tf ht cover closed
    change _ ≤ 129 + 17 * h + 55 * g at score
    omega

private theorem counted_part_score (F : Family) (q : ℕ → ℕ)
    (hq : ∀ j, q j = (F.filter (fun A => A.card = j)).card) :
    (∑ A ∈ F, partLower A.card) =
      24 * (q 0 : ℤ) + 87 * (q 1 : ℤ) + (q 2 : ℤ) - 33 * (q 3 : ℤ) +
        17 * (q 4 : ℤ) + 55 * (q 5 : ℤ) + 105 * (q 6 : ℤ) := by
  have hsum : (∑ j ∈ range 7, (q j : ℤ) * partLower j) =
      ∑ A ∈ F, partLower A.card := by
    rw [← sum_fiberwise_of_maps_to' (t := range 7)
      (g := fun A : Finset Ground => A.card) (fun A _ => mem_range.mpr (by
        have : A.card ≤ 6 := by simpa using card_le_univ A
        omega)) partLower]
    simp [hq]
  rw [← hsum]
  simp only [sum_range_succ, sum_range_zero, zero_add, partLower]
  ring

private theorem smaller_outside_forces_fives (F T : Family) (U B : Finset Ground) (u : Ground)
    (u4 : U = univ.erase u) (u5 : U.card = 5) (uf : U ∈ F)
    (bf : B ∈ F) (b4 : B.card = 4) (ub : u ∈ B)
    (hT : T ⊆ U.powersetCard 3) (hTF : T ⊆ F) (many : 9 ≤ T.card)
    (closed : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F) :
    3 ≤ (F.filter (fun A => A.card = 5)).card := by
  have missing : (U.powersetCard 3 \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset hT, card_powersetCard, u5]
    change 10 - T.card ≤ 1
    omega
  let R := B ∩ U
  have restrict : R = B.erase u := by
    ext x
    simp [R, u4, and_comm]
  have r3 : R.card = 3 := by rw [restrict, card_erase_of_mem ub, b4]
  have difference : (U \ B).card = 2 := by
    have h := card_sdiff_add_card_inter U B
    rw [inter_comm, ← (show R = B ∩ U from rfl), r3, u5] at h
    omega
  obtain ⟨x, y, nxy, diff_eq⟩ := card_eq_two.mp difference
  have hx : x ∈ U \ B := by simp [diff_eq]
  have hy : y ∈ U \ B := by simp [diff_eq]
  have hB5 (z : Ground) (hz : z ∈ U \ B) : insert z B ∈ F ∧ (insert z B).card = 5 := by
    obtain ⟨zu, out⟩ := mem_sdiff.mp hz
    have count : 1 < (R.powersetCard 2).card := by rw [card_powersetCard, r3]; decide
    obtain ⟨D, hd, E, he, dne⟩ := one_lt_card.mp count
    have pair (Q : Finset Ground) (hq : Q ∈ R.powersetCard 2) : insert z Q ∈ U.powersetCard 3 := by
      obtain ⟨sub, h2⟩ := mem_powersetCard.mp hq
      have nmem : z ∉ Q := fun h => out (inter_subset_left (sub h))
      exact mem_powersetCard.mpr ⟨insert_subset zu (sub.trans inter_subset_right),
        by rw [card_insert_of_notMem nmem, h2]⟩
    have distinct : insert z D ≠ insert z E := by
      intro eq
      have hd' : z ∉ D := fun h => out (inter_subset_left ((mem_powersetCard.mp hd).1 h))
      have he' : z ∉ E := fun h => out (inter_subset_left ((mem_powersetCard.mp he).1 h))
      apply dne
      simpa only [erase_insert hd', erase_insert he'] using
        congrArg (fun S : Finset Ground => S.erase z) eq
    have some : insert z D ∈ T ∨ insert z E ∈ T := by
      by_contra! h
      have big := one_lt_card.mpr ⟨insert z D, mem_sdiff.mpr ⟨pair D hd, h.1⟩,
        insert z E, mem_sdiff.mpr ⟨pair E he, h.2⟩, distinct⟩
      omega
    have add_it (Q : Finset Ground) (hq : Q ∈ R.powersetCard 2) (hqt : insert z Q ∈ T) :
        insert z B ∈ F := by
      have qs : Q ⊆ B := (mem_powersetCard.mp hq).1.trans inter_subset_left
      have union : B ∪ insert z Q = insert z B := by
        ext k
        simp only [mem_union, mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inr h
          · exact Or.inl rfl
          · exact Or.inr (qs h)
        · rintro (rfl | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
      exact union ▸ closed B bf (insert z Q) (hTF hqt)
    refine ⟨some.elim (add_it D hd) (add_it E he), by rw [card_insert_of_notMem out, b4]⟩
  have hxF := hB5 x hx
  have hyF := hB5 y hy
  have xx : U ≠ insert x B := by
    intro eq
    have um : u ∈ U := eq.symm ▸ mem_insert_of_mem ub
    exact notMem_erase u _ (u4 ▸ um)
  have yy : U ≠ insert y B := by
    intro eq
    have um : u ∈ U := eq.symm ▸ mem_insert_of_mem ub
    exact notMem_erase u _ (u4 ▸ um)
  have xy : insert x B ≠ insert y B := by
    intro eq
    have hm : x ∈ insert y B := eq ▸ mem_insert_self _ _
    exact (mem_insert.mp hm).elim nxy (mem_sdiff.mp hx).2
  have inc : ({U, insert x B, insert y B} : Family) ⊆ F.filter (fun A => A.card = 5) := by
    intro S hS
    simp only [mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨uf, u5⟩
    · exact mem_filter.mpr hxF
    · exact mem_filter.mpr hyF
  have lb := card_le_card inc
  simpa [xx, yy, xy] using lb

private theorem sufficient_outside_condition (F : Family) (emp : ∅ ∈ F) (top : univ ∈ F)
    (closed : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F) :
    (0 ≤ ∑ A ∈ F, partLower A.card) ∨
      ∃ u : Ground, ∀ B ∈ F, u ∈ B → 5 ≤ B.card := by
  by_cases nonnegative : 0 ≤ ∑ A ∈ F, partLower A.card
  · exact Or.inl nonnegative
  right
  let q (j : ℕ) := (F.filter (fun A => A.card = j)).card
  have score := counted_part_score F q (fun _ => rfl)
  have zero : 1 ≤ q 0 := card_pos.mpr ⟨∅, mem_filter.mpr ⟨emp, card_empty⟩⟩
  have six : 1 ≤ q 6 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨top, by simp⟩⟩
  rw [score] at nonnegative
  have bad : 129 + 17 * q 4 + 55 * q 5 < 33 * q 3 := by omega
  obtain ⟨U, u5, uf, hT, many, fours⟩ := exceptional_shape F closed bad
  let T := F.filter (fun A => A.card = 3)
  change T ⊆ U.powersetCard 3 at hT
  change 9 ≤ T.card at many
  have t10 : q 3 ≤ 10 := by
    have x := card_le_card hT
    rw [card_powersetCard, u5] at x
    exact x
  have fewMissing : (U.powersetCard 3 \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset hT, card_powersetCard, u5]
    change 10 - T.card ≤ 1
    omega
  have h4 : 5 ≤ q 4 := by
    have h := card_le_card (show U.powersetCard 4 ⊆ F.filter (fun A => A.card = 4) from
      fun A ha => mem_filter.mpr ⟨fours ha, (mem_powersetCard.mp ha).2⟩)
    rw [card_powersetCard, u5] at h
    exact h
  have h5 : 1 ≤ q 5 := card_pos.mpr ⟨U, mem_filter.mpr ⟨uf, u5⟩⟩
  have complement : ((univ : Finset Ground) \ U).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, u5]
  obtain ⟨u, eu⟩ := card_eq_one.mp complement
  have avoid : u ∉ U := by
    have h : u ∈ (univ : Finset Ground) \ U := by simp [eu]
    exact (mem_sdiff.mp h).2
  have ueq : U = univ.erase u := eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ U, avoid⟩) (by
    rw [u5, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin])
  have noSmallFour (B) (hf : B ∈ F) (hu : u ∈ B) (bc : B.card = 4) : False := by
    have count : 3 ≤ q 5 := smaller_outside_forces_fives F T U B u ueq u5 uf hf bc hu
      hT (filter_subset _ _) many closed
    omega
  refine ⟨u, ?_⟩
  intro B hf ub
  have bp : 0 < B.card := card_pos.mpr ⟨u, ub⟩
  by_contra! small
  rcases (by omega : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4) with h | h | h | h
  · have one : 1 ≤ q 1 := card_pos.mpr ⟨B, mem_filter.mpr ⟨hf, h⟩⟩
    omega
  · have h' : (B.erase u).card = 1 := by rw [card_erase_of_mem ub, h]
    obtain ⟨x, ex⟩ := card_eq_one.mp h'
    have hx : x ∈ B.erase u := by simp [ex]
    have hu : x ≠ u := (mem_erase.mp hx).1
    have xu : x ∈ U := by rw [ueq]; exact mem_erase.mpr ⟨hu, mem_univ _⟩
    let C := (U.powersetCard 3).filter (fun V => ({x} : Finset Ground) ⊆ V)
    have c6 : C.card = 6 := by
      change ((U.powersetCard 3).filter (fun V => ({x} : Finset Ground) ⊆ V)).card = 6
      rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr xu) (by simp), u5, card_singleton]
      decide
    have diff : C \ T ⊆ U.powersetCard 3 \ T := fun V hv =>
      mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩
    have cLose := (card_le_card diff).trans fewMissing
    have cCard := card_sdiff_add_card_inter C T
    obtain ⟨A, ha⟩ := card_pos.mp (show 0 < (C ∩ T).card by omega)
    obtain ⟨hAC, hAT⟩ := mem_inter.mp ha
    obtain ⟨hAU, a3⟩ := mem_powersetCard.mp (mem_filter.mp hAC).1
    have xA := singleton_subset_iff.mp (mem_filter.mp hAC).2
    have ua : u ∉ A := fun hu' => avoid (hAU hu')
    have subset : B.erase u ⊆ A := by rw [ex]; exact singleton_subset_iff.mpr xA
    have eq : B ∪ A = insert u A := by
      ext z
      simp only [mem_union, mem_insert]
      constructor
      · rintro (hz | hz)
        · by_cases hu' : z = u
          · exact Or.inl hu'
          · exact Or.inr (subset (mem_erase.mpr ⟨hu', hz⟩))
        · exact Or.inr hz
      · rintro (rfl | hz)
        · exact Or.inl ub
        · exact Or.inr hz
    exact noSmallFour _ (closed B hf A (mem_filter.mp hAT).1) (mem_union.mpr (Or.inl ub))
      (by rw [eq, card_insert_of_notMem ua, a3])
  · exact avoid ((mem_powersetCard.mp (hT (mem_filter.mpr ⟨hf, h⟩))).1 ub)
  · exact noSmallFour B hf ub h

end SixParts

private theorem outside_family_condition (F : Finset (Finset (Fin 9))) (W O : Finset (Fin 9))
    (hO : O.card = 6) (hWF : W ∈ F) (hTop : univ ∈ F) (outside : O = univ \ W)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (0 ≤ ∑ B ∈ F.image (fun A => A \ W), partLower B.card) ∨
      (∃ u ∈ O, ∀ B ∈ F.image (fun A => A \ W), u ∈ B → 5 ≤ B.card) := by
  let parts := F.image (fun A => A \ W)
  have partSubset (A) (ha : A ∈ parts) : A ⊆ O := by
    obtain ⟨B, _, e⟩ := mem_image.mp ha
    rw [← e, outside]
    exact fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have partClosed (A) (ha : A ∈ parts) (B) (hb : B ∈ parts) : A ∪ B ∈ parts := by
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨X ∪ Y, closed X hx Y hy, union_sdiff_distrib X Y W⟩
  let e := (O.equivFinOfCardEq hO).symm
  let f : Fin 6 ↪ Fin 9 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let transfer (A : Finset (Fin 9)) : Finset (Fin 6) := univ.filter (fun i => f i ∈ A)
  have mapBack (A) (ha : A ⊆ O) : (transfer A).map f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      let i := e.symm ⟨x, ha hx⟩
      have eq : f i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, ha hx⟩)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hx⟩, eq⟩
  let P := parts.image transfer
  have inj : Set.InjOn transfer (↑parts : Set (Finset (Fin 9))) := by
    intro A ha B hb eq
    rw [← mapBack A (partSubset A ha), ← mapBack B (partSubset B hb), eq]
  have emp : ∅ ∈ P := by
    have he : (∅ : Finset (Fin 9)) ∈ parts := mem_image.mpr ⟨W, hWF, by simp⟩
    exact mem_image.mpr ⟨∅, he, by simp [transfer]⟩
  have top : univ ∈ P := by
    have he : O ∈ parts := mem_image.mpr ⟨univ, hTop, outside.symm⟩
    have tc : transfer O = univ := by
      ext x
      exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e x).property⟩⟩
    exact mem_image.mpr ⟨O, he, tc⟩
  have holds (A) (ha : A ∈ P) (B) (hb : B ∈ P) : A ∪ B ∈ P := by
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hb
    have eq : transfer (X ∪ Y) = transfer X ∪ transfer Y := by ext i; simp [transfer]
    exact mem_image.mpr ⟨X ∪ Y, partClosed X hx Y hy, eq⟩
  have cardEq (A) (ha : A ∈ parts) : (transfer A).card = A.card := by
    calc
      _ = ((transfer A).map f).card := (card_map f).symm
      _ = _ := congrArg card (mapBack A (partSubset A ha))
  rcases SixParts.sufficient_outside_condition P emp top holds with nonneg | ⟨u, large⟩
  · left
    change 0 ≤ ∑ A ∈ parts, partLower A.card
    change 0 ≤ ∑ B ∈ parts.image transfer, partLower B.card at nonneg
    rw [sum_image inj] at nonneg
    exact nonneg.trans_eq (sum_congr rfl (fun A ha => congrArg partLower (cardEq A ha)))
  · right
    refine ⟨f u, (e u).property, ?_⟩
    intro B hB hu
    have ht : transfer B ∈ P := mem_image_of_mem _ hB
    have mu : u ∈ transfer B := mem_filter.mpr ⟨mem_univ _, hu⟩
    exact (large _ ht mu).trans_eq (cardEq B hB)

private theorem adjacent_cardinal_saturation {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let a := (n - k) * (F.filter (fun A => A.card = k)).card
    let b := n.choose (k + 1) + k * (F.filter (fun A => A.card = k + 1)).card
    a ≤ b ∧ (a = b → ∀ U ∈ F, U.card = k + 1 → U.powersetCard k ⊆ F) := by
  let small := F.filter (fun A => A.card = k)
  let large := (univ : Finset (Fin n)).powersetCard (k + 1)
  let inside (U : Finset (Fin n)) := small.filter (· ⊆ U)
  have size_large : large.card = n.choose (k + 1) := by simp [large, card_powersetCard]
  have present : large.filter (· ∈ F) = F.filter (fun A => A.card = k + 1) := by
    ext U
    simp [large, and_comm]
  have local_bound {U : Finset (Fin n)} (hU : U ∈ large) :
      (inside U).card ≤ 1 + (if U ∈ F then k else 0) := by
    have hsize := (mem_powersetCard.mp hU).2
    have sub : inside U ⊆ U.powersetCard k := fun A hA =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp (mem_filter.mp hA).1).2⟩
    by_cases hu : U ∈ F
    · have h := card_le_card sub
      rw [card_powersetCard, hsize, Nat.choose_succ_self_right] at h
      simpa [hu, Nat.add_comm] using h
    · simp only [if_neg hu, Nat.add_zero]
      by_contra! big
      obtain ⟨A, hA, B, hB, ne⟩ := one_lt_card.mp big
      obtain ⟨au, ak⟩ := mem_powersetCard.mp (sub hA)
      obtain ⟨bu, bk⟩ := mem_powersetCard.mp (sub hB)
      have union : A ∪ B = U := by
        apply eq_of_subset_of_card_le (union_subset au bu)
        by_contra! tooSmall
        have h := card_le_card (subset_union_left : A ⊆ A ∪ B)
        have hs : (A ∪ B).card = k := by omega
        exact ne ((eq_of_subset_of_card_le subset_union_left (by rw [ak, hs])).trans
          (eq_of_subset_of_card_le subset_union_right (by rw [bk, hs])).symm)
      exact hu (union ▸ closed A (mem_filter.mp (mem_filter.mp hA).1).1
        B (mem_filter.mp (mem_filter.mp hB).1).1)
  have exact_count : (∑ U ∈ large, (inside U).card) = (n - k) * small.card := by
    calc
      _ = ∑ U ∈ large, ∑ A ∈ small, if A ⊆ U then (1 : ℕ) else 0 := by
        simp only [inside, ← sum_filter]
        simp
      _ = ∑ A ∈ small, ∑ U ∈ large, if A ⊆ U then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _A ∈ small, (n - k) := by
        apply sum_congr rfl
        intro A hA
        have ha := (mem_filter.mp hA).2
        rw [← sum_filter]
        simpa [large, ha] using card_filter_powersetCard_subset A (univ : Finset (Fin n))
          (k + 1) (subset_univ A) (by omega)
      _ = _ := by simp [Nat.mul_comm]
  have bound_count : (∑ U ∈ large, (1 + if U ∈ F then k else 0)) =
      n.choose (k + 1) + k * (F.filter (fun A => A.card = k + 1)).card := by
    rw [sum_add_distrib, ← sum_filter, present]
    simp [size_large, Nat.mul_comm]
  constructor
  · rw [← exact_count, ← bound_count]
    exact sum_le_sum (fun U hU => local_bound hU)
  intro equality U hU ucard
  have lu : U ∈ large := mem_powersetCard.mpr ⟨subset_univ _, ucard⟩
  have sat : (inside U).card = 1 + (if U ∈ F then k else 0) := by
    by_contra no
    have strict := sum_lt_sum (fun V hV => local_bound hV)
      ⟨U, lu, lt_of_le_of_ne (local_bound lu) no⟩
    rw [exact_count, bound_count, equality] at strict
    exact lt_irrefl _ strict
  have sub : inside U ⊆ U.powersetCard k := fun A hA =>
    mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp (mem_filter.mp hA).1).2⟩
  have eq : inside U = U.powersetCard k := eq_of_subset_of_card_le sub (by
    rw [card_powersetCard, ucard, Nat.choose_succ_self_right, sat, if_pos hU, Nat.add_comm])
  intro A hA
  rw [← eq] at hA
  exact (mem_filter.mp (mem_filter.mp hA).1).1

namespace SevenOutside

private abbrev Ground := Fin 7
private abbrev Family := Finset (Finset Ground)

private def complement (A : Finset Ground) : Finset Ground := univ \ A

private theorem complement_card (A : Finset Ground) : (complement A).card = 7 - A.card := by
  rw [complement, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]

private theorem complement_injective : Function.Injective complement := by
  intro A B equal
  have twice (X : Finset Ground) : complement (complement X) = X :=
    Finset.sdiff_sdiff_eq_self (subset_univ X)
  exact (twice A).symm.trans ((congrArg complement equal).trans (twice B))

private theorem complement_union (A B : Finset Ground) :
    complement (A ∪ B) = complement A ∩ complement B := by
  ext i
  simp [complement, not_or]

/-- In each group, two different triples intersect in exactly one point. -/
private def cells : Fin 6 → Family :=
  ![{{0, 1, 2}, {2, 5, 6}, {2, 3, 4}, {0, 4, 5}, {1, 3, 5}, {0, 3, 6}, {1, 4, 6}},
    {{0, 1, 3}, {1, 2, 4}, {1, 5, 6}, {0, 2, 5}, {0, 4, 6}, {2, 3, 6}, {3, 4, 5}},
    {{0, 2, 3}, {0, 1, 4}, {0, 5, 6}, {1, 3, 6}, {2, 4, 6}, {1, 2, 5}},
    {{1, 2, 3}, {3, 5, 6}, {0, 3, 4}, {0, 1, 5}, {0, 2, 6}, {2, 4, 5}},
    {{4, 5, 6}, {1, 3, 4}, {0, 2, 4}, {2, 3, 5}, {1, 2, 6}},
    {{0, 1, 6}, {1, 4, 5}, {3, 4, 6}, {0, 3, 5}}]

private theorem cells_cover : (univ : Finset (Fin 6)).biUnion cells = (univ : Finset Ground).powersetCard 3 := by
  decide +kernel

private theorem cells_intersection (i : Fin 6) :
    ∀ A ∈ cells i, ∀ B ∈ cells i, A ≠ B → (A ∩ B).card = 1 := by
  fin_cases i <;> decide +kernel

private theorem few_fours_without_sixes (F : Family)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (noSix : (F.filter (fun A => A.card = 6)).card = 0) :
    (F.filter (fun A => A.card = 4)).card ≤ 6 := by
  let Q := F.filter (fun A => A.card = 4)
  let C := Q.image complement
  let part (i : Fin 6) := (cells i).filter (· ∈ C)
  have sub : C ⊆ (univ : Finset (Fin 6)).biUnion part := by
    intro A ha
    obtain ⟨B, hb, eq⟩ := mem_image.mp ha
    have a3 : A.card = 3 := by
      rw [← eq, complement_card, (mem_filter.mp hb).2]
    have cover : A ∈ (univ : Finset (Fin 6)).biUnion cells :=
      cells_cover ▸ mem_powersetCard.mpr ⟨subset_univ _, a3⟩
    obtain ⟨i, hi, hAi⟩ := mem_biUnion.mp cover
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hAi, ha⟩⟩
  have one (i : Fin 6) : (part i).card ≤ 1 := by
    by_contra! more
    obtain ⟨A, ha, B, hb, ne⟩ := one_lt_card.mp more
    have intersect := cells_intersection i A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 ne
    obtain ⟨X, hx, rfl⟩ := mem_image.mp (mem_filter.mp ha).2
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp (mem_filter.mp hb).2
    rw [← complement_union, complement_card] at intersect
    have cap : (X ∪ Y).card ≤ 7 := by simpa using card_le_univ (X ∪ Y)
    have pos : 0 < (F.filter (fun A => A.card = 6)).card :=
      card_pos.mpr ⟨X ∪ Y, mem_filter.mpr ⟨closed X (mem_filter.mp hx).1 Y (mem_filter.mp hy).1, by omega⟩⟩
    omega
  have bound : C.card ≤ 6 := calc
    _ ≤ ((univ : Finset (Fin 6)).biUnion part).card := card_le_card sub
    _ ≤ ∑ i : Fin 6, (part i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 6, 1 := sum_le_sum (fun i _ => one i)
    _ = _ := by simp
  rwa [card_image_of_injective _ complement_injective] at bound

private theorem fives_contained_in_unique_six (F : Family) (V : Finset Ground)
    (v6 : V.card = 6)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (unique : ∀ A ∈ F, A.card = 6 → A = V)
    (count : 6 ≤ (F.filter (fun A => A.card = 5)).card) :
    ∀ B ∈ F, B.card = 5 → B ⊆ V := by
  intro B bF b5
  by_contra! notSub
  obtain ⟨u, hu⟩ := sdiff_nonempty.mpr notSub
  obtain ⟨uB, uNotV⟩ := mem_sdiff.mp hu
  let G := (F.filter (fun A => A.card = 5)).erase B
  let part (C : Finset Ground) := (complement C).erase u
  have countG : 5 ≤ G.card := by
    change 5 ≤ ((F.filter (fun A => A.card = 5)).erase B).card
    rw [card_erase_of_mem (mem_filter.mpr ⟨bF, b5⟩)]
    omega
  have different (X Y : Finset Ground) (x5 : X.card = 5) (y5 : Y.card = 5) (ne : X ≠ Y) :
      6 ≤ (X ∪ Y).card := by
    by_contra! small
    have low : 5 ≤ (X ∪ Y).card := x5 ▸ card_le_card subset_union_left
    have eq : (X ∪ Y).card = 5 := by omega
    exact ne ((eq_of_subset_of_card_le subset_union_left (by rw [x5, eq])).trans
      (eq_of_subset_of_card_le subset_union_right (by rw [y5, eq])).symm)
  have sub (C) (hc : C ∈ G) : part C ⊆ B.erase u := by
    obtain ⟨ne, hc'⟩ := mem_erase.mp hc
    obtain ⟨cF, c5⟩ := mem_filter.mp hc'
    have lower := different C B c5 b5 ne
    have cap : (C ∪ B).card ≤ 7 := by simpa using card_le_univ (C ∪ B)
    have union7 : (C ∪ B).card = 7 := by
      by_contra eq
      have ve := unique _ (closed C cF B bF) (by omega)
      exact uNotV (ve ▸ mem_union.mpr (Or.inr uB))
    have all : C ∪ B = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [union7])
    intro x hx
    obtain ⟨xne, xC⟩ := mem_erase.mp hx
    have xu : x ∈ C ∪ B := by rw [all]; exact mem_univ _
    exact mem_erase.mpr ⟨xne, (mem_union.mp xu).resolve_left (mem_sdiff.mp xC).2⟩
  have dis : (↑G : Set (Finset Ground)).PairwiseDisjoint part := by
    intro X hx Y hy ne
    obtain ⟨xF, x5⟩ := mem_filter.mp (mem_erase.mp hx).2
    obtain ⟨yF, y5⟩ := mem_filter.mp (mem_erase.mp hy).2
    apply disjoint_left.mpr
    intro z zx zy
    have zne : z ≠ u := (mem_erase.mp zx).1
    have neither : z ∉ X ∪ Y := by
      simpa [mem_union] using And.intro (mem_sdiff.mp (mem_erase.mp zx).2).2
        (mem_sdiff.mp (mem_erase.mp zy).2).2
    have bound : (X ∪ Y).card ≤ 6 := by
      have strict := card_lt_card (ssubset_of_subset_of_ne (subset_univ (X ∪ Y))
        (fun eq => neither (eq.symm ▸ mem_univ z)))
      have strict' : (X ∪ Y).card < 7 := by simpa using strict
      omega
    have lower := different X Y x5 y5 ne
    have ve := unique _ (closed X xF Y yF) (by omega)
    have all : V = univ.erase u := eq_of_subset_of_card_le
      (subset_erase.mpr ⟨subset_univ _, uNotV⟩) (by simp [v6])
    exact neither (by rw [ve, all]; exact mem_erase.mpr ⟨zne, mem_univ _⟩)
  have partNonempty (C) (hc : C ∈ G) : 1 ≤ (part C).card := by
    have c5 := (mem_filter.mp (mem_erase.mp hc).2).2
    have c2 : (complement C).card = 2 := by rw [complement_card, c5]
    by_cases uC : u ∈ complement C
    · change 1 ≤ ((complement C).erase u).card
      rw [card_erase_of_mem uC, c2]
    · change 1 ≤ ((complement C).erase u).card
      rw [erase_eq_of_notMem uC, c2]
      omega
  have cover : G.biUnion part ⊆ B.erase u := fun x hx => by
    obtain ⟨C, hc, hx⟩ := mem_biUnion.mp hx
    exact sub C hc hx
  have cap := card_le_card cover
  rw [card_biUnion dis, card_erase_of_mem uB, b5] at cap
  have lower : G.card ≤ ∑ C ∈ G, (part C).card := by
    simpa using sum_le_sum partNonempty
  omega

end SevenOutside

namespace SevenOutside

private theorem outside_score_or_top_only (F : Family)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let q (k : ℕ) := (F.filter (fun A => A.card = k)).card
    27 * q 4 ≤ 166 + 25 * q 5 + 68 * q 6 ∨
      ∃ u : Ground, ∀ B ∈ F, u ∈ B → B = univ := by
  let q (k : ℕ) := (F.filter (fun A => A.card = k)).card
  change 27 * q 4 ≤ 166 + 25 * q 5 + 68 * q 6 ∨ _
  obtain ⟨q4, saturates⟩ := adjacent_cardinal_saturation F 4 closed
  have q5 := (adjacent_cardinal_saturation F 5 closed).1
  change 3 * q 4 ≤ 21 + 4 * q 5 at q4
  change 2 * q 5 ≤ 7 + 5 * q 6 at q5
  by_cases score : 27 * q 4 ≤ 166 + 25 * q 5 + 68 * q 6
  · exact Or.inl score
  right
  have one : q 6 = 1 := by
    by_cases zero : q 6 = 0
    · have few := few_fours_without_sixes F closed zero
      change q 4 ≤ 6 at few
      omega
    · by_contra ne
      omega
  have high : q 5 = 6 ∧ q 4 = 15 := by
    have possibilities : q 5 ≤ 4 ∨ q 5 = 5 ∨ q 5 = 6 := by omega
    rcases possibilities with low | mid | top
    · omega
    · omega
    · exact ⟨top, by omega⟩
  obtain ⟨fiveCount, fourCount⟩ := high
  obtain ⟨V, sixes⟩ := card_eq_one.mp one
  have vData := mem_filter.mp (show V ∈ F.filter (fun A => A.card = 6) by rw [sixes]; simp)
  obtain ⟨_, v6⟩ := vData
  have unique (A) (hA : A ∈ F) (a6 : A.card = 6) : A = V :=
    mem_singleton.mp (sixes ▸ mem_filter.mpr ⟨hA, a6⟩)
  have fiveSubset (A) (hA : A ∈ F) (a5 : A.card = 5) : A ⊆ V :=
    fives_contained_in_unique_six F V v6 closed unique fiveCount.ge A hA a5
  have allFives : F.filter (fun A => A.card = 5) = V.powersetCard 5 := by
    apply eq_of_subset_of_card_le
    · intro A hA
      obtain ⟨af, a5⟩ := mem_filter.mp hA
      exact mem_powersetCard.mpr ⟨fiveSubset A af a5, a5⟩
    · rw [card_powersetCard, v6]
      change 6 ≤ q 5
      omega
  have sat : (7 - 4) * q 4 = Nat.choose 7 (4 + 1) + 4 * q 5 := by
    change 3 * q 4 = 21 + 4 * q 5
    omega
  have fourSub : V.powersetCard 4 ⊆ F.filter (fun A => A.card = 4) := by
    intro A hA
    obtain ⟨inV, a4⟩ := mem_powersetCard.mp hA
    obtain ⟨U, aU, uV, u5⟩ := exists_subsuperset_card_eq inV (by omega : A.card ≤ 5)
      (by omega : 5 ≤ V.card)
    have uf : U ∈ F := by
      have h : U ∈ V.powersetCard 5 := mem_powersetCard.mpr ⟨uV, u5⟩
      rw [← allFives] at h
      exact (mem_filter.mp h).1
    exact mem_filter.mpr ⟨saturates sat U uf u5 (mem_powersetCard.mpr ⟨aU, a4⟩), a4⟩
  have allFours : V.powersetCard 4 = F.filter (fun A => A.card = 4) := by
    apply eq_of_subset_of_card_le fourSub
    rw [card_powersetCard, v6]
    change q 4 ≤ 15
    omega
  have outsideOne : (complement V).card = 1 := by rw [complement_card, v6]
  obtain ⟨u, hu⟩ := card_eq_one.mp outsideOne
  have noU : u ∉ V := (mem_sdiff.mp (by simp [hu] : u ∈ complement V)).2
  have veq : V = univ.erase u :=
    eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ _, noU⟩) (by simp [v6])
  refine ⟨u, fun B bF bu => ?_⟩
  by_contra nonTop
  have b6 : B.card ≤ 6 := by
    have small := card_lt_card (ssubset_of_subset_of_ne (subset_univ B) nonTop)
    have strict : B.card < 7 := by simpa using small
    omega
  have notFive (A) (aF : A ∈ F) (a5 : A.card = 5) (au : u ∈ A) : False :=
    noU (fiveSubset A aF a5 au)
  rcases (by omega : B.card ≤ 3 ∨ B.card = 4 ∨ B.card = 5 ∨ B.card = 6) with small | e | e | e
  · have sub : B.erase u ⊆ V := by
      rw [veq]
      exact fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
    obtain ⟨D, bd, dv, d4⟩ := exists_subsuperset_card_eq sub
      (by rw [card_erase_of_mem bu]; omega : (B.erase u).card ≤ 4) (by omega : 4 ≤ V.card)
    have dF := (mem_filter.mp (fourSub (mem_powersetCard.mpr ⟨dv, d4⟩))).1
    have eq : B ∪ D = insert u D := by
      rw [← insert_erase bu, insert_union, union_eq_right.mpr bd]
    have join := closed B bF D dF
    rw [eq] at join
    exact notFive _ join (by rw [card_insert_of_notMem (fun hv => noU (dv hv)), d4])
      (mem_insert_self _ _)
  · have inside : B ∈ V.powersetCard 4 := allFours.symm ▸ mem_filter.mpr ⟨bF, e⟩
    exact noU ((mem_powersetCard.mp inside).1 bu)
  · exact notFive B bF e bu
  · exact noU (unique B bF e ▸ bu)

/-- Conservative contribution from each group of sets with the same outside part. -/
private def intersectingTenLower (b : ℕ) : ℤ :=
  (if b = 0 then 43 else 0) + (if b = 7 then 123 else 0) + (if b = 5 then 25 else 0) +
    (if b = 6 then 68 else 0) - (if b = 4 then 27 else 0)

private theorem nonnegative_or_top_only (F : Family) (empty : ∅ ∈ F) (top : univ ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (0 ≤ ∑ A ∈ F, intersectingTenLower A.card) ∨
      ∃ u : Ground, ∀ B ∈ F, u ∈ B → B = univ := by
  rcases outside_score_or_top_only F closed with score | other
  · left
    let q (k : ℕ) := (F.filter (fun A => A.card = k)).card
    have ep : 1 ≤ q 0 := card_pos.mpr ⟨∅, mem_filter.mpr ⟨empty, card_empty⟩⟩
    have tp : 1 ≤ q 7 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨top, by simp⟩⟩
    have sums : (∑ A ∈ F, intersectingTenLower A.card) =
        43 * (q 0 : ℤ) + 123 * (q 7 : ℤ) + 25 * (q 5 : ℤ) + 68 * (q 6 : ℤ) - 27 * (q 4 : ℤ) := by
      simp only [intersectingTenLower, sum_sub_distrib, sum_add_distrib, ← sum_filter]
      simp [q, mul_comm]
    change 27 * q 4 ≤ 166 + 25 * q 5 + 68 * q 6 at score
    rw [sums]
    omega
  · exact Or.inr other

end SevenOutside

private theorem ten_intersecting_transfer (F : Finset (Finset (Fin 10))) (W O : Finset (Fin 10))
    (hO : O.card = 7) (hWF : W ∈ F) (hTop : univ ∈ F) (outside : O = univ \ W)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (0 ≤ ∑ B ∈ F.image (fun A => A \ W), SevenOutside.intersectingTenLower B.card) ∨
      (∃ u ∈ O, ∀ B ∈ F.image (fun A => A \ W), u ∈ B → B = O) := by
  let parts := F.image (fun A => A \ W)
  have partSubset (A) (ha : A ∈ parts) : A ⊆ O := by
    obtain ⟨B, _, e⟩ := mem_image.mp ha
    rw [← e, outside]
    exact fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have partClosed (A) (ha : A ∈ parts) (B) (hb : B ∈ parts) : A ∪ B ∈ parts := by
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨X ∪ Y, closed X hx Y hy, union_sdiff_distrib X Y W⟩
  let e := (O.equivFinOfCardEq hO).symm
  let f : Fin 7 ↪ Fin 10 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let transfer (A : Finset (Fin 10)) : Finset (Fin 7) := univ.filter (fun i => f i ∈ A)
  have mapBack (A) (ha : A ⊆ O) : (transfer A).map f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      let i := e.symm ⟨x, ha hx⟩
      have eq : f i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, ha hx⟩)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hx⟩, eq⟩
  let P := parts.image transfer
  have inj : Set.InjOn transfer (↑parts : Set (Finset (Fin 10))) := by
    intro A ha B hb eq
    rw [← mapBack A (partSubset A ha), ← mapBack B (partSubset B hb), eq]
  have emp : ∅ ∈ P := by
    have he : (∅ : Finset (Fin 10)) ∈ parts := mem_image.mpr ⟨W, hWF, by simp⟩
    exact mem_image.mpr ⟨∅, he, by simp [transfer]⟩
  have top : univ ∈ P := by
    have he : O ∈ parts := mem_image.mpr ⟨univ, hTop, outside.symm⟩
    have tc : transfer O = univ := by
      ext x
      exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e x).property⟩⟩
    exact mem_image.mpr ⟨O, he, tc⟩
  have holds (A) (ha : A ∈ P) (B) (hb : B ∈ P) : A ∪ B ∈ P := by
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hb
    have eq : transfer (X ∪ Y) = transfer X ∪ transfer Y := by ext i; simp [transfer]
    exact mem_image.mpr ⟨X ∪ Y, partClosed X hx Y hy, eq⟩
  have cardEq (A) (ha : A ∈ parts) : (transfer A).card = A.card := by
    calc
      _ = ((transfer A).map f).card := (card_map f).symm
      _ = _ := congrArg card (mapBack A (partSubset A ha))
  rcases SevenOutside.nonnegative_or_top_only P emp top holds with nonneg | ⟨u, large⟩
  · left
    change 0 ≤ ∑ A ∈ parts, SevenOutside.intersectingTenLower A.card
    change 0 ≤ ∑ B ∈ parts.image transfer, SevenOutside.intersectingTenLower B.card at nonneg
    rw [sum_image inj] at nonneg
    exact nonneg.trans_eq (sum_congr rfl (fun A ha => congrArg SevenOutside.intersectingTenLower (cardEq A ha)))
  · right
    refine ⟨f u, (e u).property, ?_⟩
    intro B hB hu
    have ht : transfer B ∈ P := mem_image_of_mem _ hB
    have mu : u ∈ transfer B := mem_filter.mpr ⟨mem_univ _, hu⟩
    have eq := large _ ht mu
    have oMem : O ∈ parts := mem_image.mpr ⟨univ, hTop, outside.symm⟩
    have topEq : transfer O = univ := by
      ext x
      exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e x).property⟩⟩
    exact inj hB oMem (eq.trans topEq.symm)

private theorem intersecting_ten_fiber (b : Fin 8) :
    ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
      (∀ A ∈ G, (A.card + b.val = 0 ∨ 3 ≤ A.card + b.val) ∧
        (b.val ≠ 3 ∨ A.card ≠ 0)) →
      SevenOutside.intersectingTenLower b.val ≤
        ∑ A ∈ G, fiberContribution 3 7 13 (A.card + b.val) A.card b.val := by
  fin_cases b <;> decide +kernel

private theorem intersecting_six_fiber (b : Fin 7) :
    ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
      (∀ A ∈ G, (A.card + b.val = 0 ∨ 3 ≤ A.card + b.val) ∧
        (b.val ≠ 3 ∨ A.card ≠ 0)) →
      0 ≤ ∑ A ∈ G, fiberContribution 3 6 9 (A.card + b.val) A.card b.val := by
  fin_cases b <;> decide +kernel

private theorem intersecting_top_fiber :
    ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
      0 ≤ ∑ A ∈ G, fiberContribution 3 6 9 (A.card + 7) A.card 6 := by
  decide +kernel

private theorem ten_triple_pairwise_intersection (F : Finset (Finset (Fin 10)))
    (W : Finset (Fin 10)) (wF : W ∈ F) (w3 : W.card = 3)
    (cover : ∀ i : Fin 10, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (minimum : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card)
    (noDisjointTriple : ∀ A ∈ F, A.card = 3 → ¬ Disjoint W A) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let O := (univ : Finset (Fin 10)) \ W
  have o7 : O.card = 7 := by
    rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, w3]
  have dis : Disjoint W O := disjoint_left.mpr (fun _ hw ho => (mem_sdiff.mp ho).2 hw)
  let P := F.image (fun A => A \ W)
  have sub (B) (hb : B ∈ P) : B ⊆ O := by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hb
    exact fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have allowed (A) (aF : A ∈ F) : A.card = 0 ∨ 3 ≤ A.card := by
    by_cases nonempty : A.Nonempty
    · exact Or.inr (minimum A aF nonempty)
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp nonempty))
  have noThree (B) (hB : B ∈ P) (bf : B ∈ F) : B.card ≠ 3 := fun b3 =>
    noDisjointTriple B bf b3 (disjoint_of_subset_right (sub B hB) dis)
  have nonempty : W.Nonempty := card_pos.mp (by omega)
  rcases ten_intersecting_transfer F W O o7 wF (top_mem (by decide) cover closed) rfl closed with
    good | ⟨u, uO, topOnly⟩
  · have weights := weight_fibers (m := 7) (w := 13) F W O w3 wF o7.le dis closed
      (fun a => a = 0 ∨ 3 ≤ a) allowed (fun B => SevenOutside.intersectingTenLower B.card) (by
      intro B hB G full join size empty
      have b7 := (card_le_card (sub B hB)).trans o7.le
      rw [inter_eq_right.mpr (sub B hB)]
      apply intersecting_ten_fiber ⟨B.card, by omega⟩ G full join
      intro A hA
      refine ⟨size A hA, ?_⟩
      by_cases b3 : B.card = 3
      · exact Or.inr (fun eq => noThree B hB (empty (card_eq_zero.mp eq ▸ hA)) b3)
      · exact Or.inl b3)
    exact witness_of_nonnegative_weighted (w := 13) F W O nonempty (by decide) (good.trans weights)
  · let S := O.erase u
    have s6 : S.card = 6 := by rw [card_erase_of_mem uO, o7]
    have disS := disjoint_of_subset_right (erase_subset u O) dis
    have weights := weight_fibers (m := 6) (w := 9) F W S w3 wF s6.le disS closed
      (fun a => a = 0 ∨ 3 ≤ a) allowed (fun _ => 0) (by
      intro B hB G full join size empty
      by_cases ub : u ∈ B
      · rw [topOnly B hB ub, inter_eq_left.mpr (erase_subset _ _), s6, o7]
        exact intersecting_top_fiber G full join
      · have bs : B ⊆ S := fun x hx => mem_erase.mpr ⟨fun eq => ub (eq ▸ hx), sub B hB hx⟩
        have b6 := (card_le_card bs).trans s6.le
        rw [inter_eq_right.mpr bs]
        apply intersecting_six_fiber ⟨B.card, by omega⟩ G full join
        intro A hA
        refine ⟨size A hA, ?_⟩
        by_cases b3 : B.card = 3
        · exact Or.inr (fun eq => noThree B hB (empty (card_eq_zero.mp eq ▸ hA)) b3)
        · exact Or.inl b3)
    apply witness_of_nonnegative_weighted (w := 9) F W S nonempty (by decide)
    simpa using weights

namespace DisjointCase

private def rank (mask : ℕ) : ℕ := ((List.range 6).filter mask.testBit).length

private def contribution (b w inner : ℕ) : ℤ :=
  let total : ℤ := b + inner
  let inside : ℤ := inner
  let outside : ℤ := b
  w * (inside * total - (6 - inside) * (total + 1)) +
    outside * total - (4 - outside) * (total + 1)

private def singletonMask : ℕ := 4295033110

private def isSingleton (mask : ℕ) : Bool := singletonMask.testBit mask

private def permitted (b : ℕ) (allowEmpty : Bool) (mask : ℕ) : Bool :=
  let total := b + rank mask
  (total == 0 || decide (3 ≤ total)) && (allowEmpty || mask != 0)

/-- Candidates ordered by increasing rank and then the balance between the two triples. -/
private def priorityOrder : List ℕ :=
  [0, 1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48,
   11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56,
   27, 29, 30, 15, 43, 45, 46, 23, 51, 53, 54, 39, 57, 58, 60, 31, 47, 55, 59, 61, 62, 63]

private def pieces (mask : ℕ) : List ℕ := [mask, mask ||| 7, mask ||| 56]

private structure State where
  indices : List ℕ
  included : ℕ
  excluded : ℕ
  singletons : ℕ
  bound : ℤ
  deriving DecidableEq, Repr

private def mark (scores : Array ℤ) (state : State) (mask : ℕ) : State :=
  if state.included.testBit mask then state
  else {
    state with
    indices := mask :: state.indices
    included := state.included ||| 2 ^ mask
    singletons := state.singletons + (isSingleton mask).toNat
    bound := state.bound + max 0 (scores[mask]?.getD 0)
  }

private def grow (scores : Array ℤ) (state : State) (mask : ℕ) : State :=
  (pieces mask ++ state.indices.map (mask ||| ·)).foldl (mark scores) state

private def exclude (scores : Array ℤ) (state : State) (mask : ℕ) : State :=
  if state.excluded.testBit mask then state
  else {
    state with
    excluded := state.excluded ||| 2 ^ mask
    bound := state.bound - min 0 (scores[mask]?.getD 0)
  }

private def blockedBranch (cap : ℕ) (state : State) : Bool :=
  state.included &&& state.excluded != 0 || decide (cap < state.singletons)

private def value (scores : Array ℤ) (i : ℕ) : ℤ := scores[i]?.getD 0

private def owner (scores : Array ℤ) (i : ℕ) : ℕ :=
  if value scores (i ||| 56) ≤ value scores (i ||| 7) then i ||| 7 else i ||| 56

/-- The potential positive terms forced by a join with one of the two triples. -/
private def donorPoints : List ℕ := [7, 15, 23, 31, 39, 47, 55, 56, 57, 58, 59, 60, 61, 62, 63]

private def groupSources (scores : Array ℤ) (p : ℕ) : List ℕ :=
  (List.range 64).filter (fun i => decide (value scores i < 0) && owner scores i == p)

private def groupsFor (scores : Array ℤ) : List (ℕ × List ℕ) :=
  donorPoints.map (fun p => (p, groupSources scores p))

private def eligibleCredit (scores : Array ℤ) (state : State) (i : ℕ) : ℤ :=
  if state.included.testBit i || state.excluded.testBit i then 0 else -value scores i

private def groupCredit (scores : Array ℤ) (state : State) (g : ℕ × List ℕ) : ℤ :=
  if state.included.testBit g.1 then 0
  else min (max 0 (value scores g.1)) ((g.2.map (eligibleCredit scores state)).sum)

private def extraCredit (scores : Array ℤ) (groups : List (ℕ × List ℕ)) (state : State) : ℤ :=
  (groups.map (groupCredit scores state)).sum

private def checkFrom (scores : Array ℤ) (groups : List (ℕ × List ℕ)) (maxSingletons : ℕ) (target : ℤ) :
    List ℕ → State → Bool
  | [], state => decide (target ≤ state.bound + extraCredit scores groups state)
  | mask :: rest, state =>
    if target ≤ state.bound + extraCredit scores groups state then true
    else if state.included.testBit mask then checkFrom scores groups maxSingletons target rest state
    else
      let grown := grow scores state mask
      let keep := blockedBranch maxSingletons grown ||
        checkFrom scores groups maxSingletons target rest grown
      keep && checkFrom scores groups maxSingletons target rest (exclude scores state mask)

private structure SearchInput where
  scores : Array ℤ
  groups : List (ℕ × List ℕ)
  remaining : List ℕ
  state : State
  deriving DecidableEq, Repr

private def prepare (b w : ℕ) (allowEmpty : Bool) : SearchInput :=
  let indices := List.range 64
  let scores := (indices.map (fun i => contribution b w (rank i))).toArray
  let mandatory := if b == 0 then [7, 56, 63] else [63]
  let initial : State := {
    indices := [], included := 0, excluded := 0, singletons := 0
    bound := ∑ i ∈ range 64, min 0 (scores[i]?.getD 0)
  }
  let included := mandatory.foldl (mark scores) initial
  let state := (indices.filter (fun i => !(permitted b allowEmpty i))).foldl (exclude scores) included
  let remaining := priorityOrder.filter (fun i =>
    !state.included.testBit i && !state.excluded.testBit i && decide (scores[i]?.getD 0 < 0))
  ⟨scores, groupsFor scores, remaining, state⟩

private def check (b w maxSingletons : ℕ) (allowEmpty : Bool) (target : ℤ) : Bool :=
  let input := prepare b w allowEmpty
  checkFrom input.scores input.groups maxSingletons target input.remaining input.state

private def checkPrefixFrom (scores : Array ℤ) (groups : List (ℕ × List ℕ)) (cap : ℕ) (target : ℤ) :
    List Bool → List ℕ → State → Bool
  | [], rest, state => checkFrom scores groups cap target rest state
  | _ :: _, [], state => decide (target ≤ state.bound + extraCredit scores groups state)
  | bit :: choices, mask :: rest, state =>
    if target ≤ state.bound + extraCredit scores groups state then true
    else if state.included.testBit mask then checkPrefixFrom scores groups cap target choices rest state
    else if bit then
      let grown := grow scores state mask
      blockedBranch cap grown || checkPrefixFrom scores groups cap target choices rest grown
    else checkPrefixFrom scores groups cap target choices rest (exclude scores state mask)

private def prefixBits (n : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => (n % 2 == 1) :: prefixBits (n / 2) k

private def checkPrefix (b w cap : ℕ) (allowEmpty : Bool) (target : ℤ) (choices : List Bool) : Bool :=
  let input := prepare b w allowEmpty
  checkPrefixFrom input.scores input.groups cap target choices input.remaining input.state

private def lowerTerm (scores : Array ℤ) (state : State) (i : ℕ) : ℤ :=
  if value scores i < 0 then
    if state.excluded.testBit i then 0 else value scores i
  else if state.included.testBit i then value scores i else 0

private def singletonTerm (state : State) (i : ℕ) : ℕ :=
  (state.included.testBit i && isSingleton i).toNat

private structure Sound (scores : Array ℤ) (G : Finset ℕ) (state : State) : Prop where
  indices : ∀ i ∈ state.indices, i ∈ G
  present : ∀ i, state.included.testBit i = true → i ∈ G
  absent : ∀ i, state.excluded.testBit i = true → i ∉ G
  count : state.singletons = ∑ i ∈ range 64, singletonTerm state i
  lower : state.bound = ∑ i ∈ range 64, lowerTerm scores state i

private theorem bit_add {a p i : ℕ} :
    (a ||| 2 ^ p).testBit i = (a.testBit i || decide (p = i)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]

private theorem sum_point_update {M : Type*} [AddCommMonoid M] {f g : ℕ → M}
    {p : ℕ} {d : M} (p64 : p < 64) (point : g p = f p + d)
    (same : ∀ i, i ≠ p → g i = f i) :
    (∑ i ∈ range 64, g i) = (∑ i ∈ range 64, f i) + d := by
  have hp : p ∈ range 64 := mem_range.mpr p64
  rw [← sum_erase_add (range 64) g hp, ← sum_erase_add (range 64) f hp, point]
  have he : (∑ i ∈ (range 64).erase p, g i) = ∑ i ∈ (range 64).erase p, f i :=
    sum_congr rfl (fun i h => same i (mem_erase.mp h).1)
  rw [he, add_assoc]

private theorem markSound {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) {p : ℕ} (hp : p ∈ G) (p64 : p < 64) :
    Sound scores G (mark scores state p) := by
  by_cases exists' : state.included.testBit p = true
  · simpa [mark, exists'] using sound
  unfold mark
  rw [if_neg exists']
  let next : State := { state with
    indices := p :: state.indices
    included := state.included ||| 2 ^ p
    singletons := state.singletons + (isSingleton p).toNat
    bound := state.bound + max 0 (value scores p)
  }
  change Sound scores G next
  constructor
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | older
    · exact hp
    · exact sound.indices i older
  · intro i hi
    change (state.included ||| 2 ^ p).testBit i = true at hi
    rw [bit_add, Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with earlier | rfl
    · exact sound.present i earlier
    · exact hp
  · exact sound.absent
  · have up : (∑ i ∈ range 64, singletonTerm next i) =
        (∑ i ∈ range 64, singletonTerm state i) + (isSingleton p).toNat := by
      apply sum_point_update p64
      · simp [singletonTerm, next, exists']
      · intro i hi
        simp [singletonTerm, next, Ne.symm hi]
    simpa [next, sound.count] using up.symm
  · have up : (∑ i ∈ range 64, lowerTerm scores next i) =
        (∑ i ∈ range 64, lowerTerm scores state i) + max 0 (value scores p) := by
      apply sum_point_update p64
      · by_cases neg : value scores p < 0
        · simp [lowerTerm, next, neg, max_eq_left neg.le]
        · simp [lowerTerm, next, neg, max_eq_right (le_of_not_gt neg), exists']
      · intro i hi
        simp [lowerTerm, next, Ne.symm hi]
    simpa [next, sound.lower] using up.symm

private theorem excludeSound {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) {p : ℕ} (hp : p ∉ G) (p64 : p < 64) :
    Sound scores G (exclude scores state p) := by
  by_cases exists' : state.excluded.testBit p = true
  · simpa [exclude, exists'] using sound
  unfold exclude
  rw [if_neg exists']
  let next : State := { state with
    excluded := state.excluded ||| 2 ^ p
    bound := state.bound - min 0 (value scores p)
  }
  change Sound scores G next
  constructor
  · exact sound.indices
  · exact sound.present
  · intro i hi
    change (state.excluded ||| 2 ^ p).testBit i = true at hi
    rw [bit_add, Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with earlier | rfl
    · exact sound.absent i earlier
    · exact hp
  · exact sound.count
  · have up : (∑ i ∈ range 64, lowerTerm scores next i) =
        (∑ i ∈ range 64, lowerTerm scores state i) + (-min 0 (value scores p)) := by
      apply sum_point_update p64
      · by_cases neg : value scores p < 0
        · simp [lowerTerm, next, neg, min_eq_right neg.le, exists']
        · simp [lowerTerm, next, neg, min_eq_left (le_of_not_gt neg)]
      · intro i hi
        simp [lowerTerm, next, Ne.symm hi]
    simpa [next, sound.lower, sub_eq_add_neg] using up.symm

private theorem markListSound {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) (bounded : G ⊆ range 64) (L : List ℕ)
    (contained : ∀ i ∈ L, i ∈ G) : Sound scores G (L.foldl (mark scores) state) := by
  induction L generalizing state with
  | nil => exact sound
  | cons p L ih =>
    have pG := contained p (List.mem_cons_self ..)
    exact ih (markSound sound pG (mem_range.mp (bounded pG))) (fun i hi => contained i
      (List.mem_cons_of_mem _ hi))

private theorem excludeListSound {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) (L : List ℕ)
    (absent : ∀ i ∈ L, i ∉ G ∧ i < 64) : Sound scores G (L.foldl (exclude scores) state) := by
  induction L generalizing state with
  | nil => exact sound
  | cons p L ih =>
    have a := absent p (List.mem_cons_self ..)
    exact ih (excludeSound sound a.1 a.2) (fun i hi => absent i (List.mem_cons_of_mem _ hi))

private theorem growSound {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) (bounded : G ⊆ range 64)
    (join : ∀ p ∈ G, ∀ q ∈ G, p ||| q ∈ G)
    (halves : ∀ p ∈ G, (p ||| 7) ∈ G ∧ (p ||| 56) ∈ G)
    {p : ℕ} (hp : p ∈ G) : Sound scores G (grow scores state p) := by
  apply markListSound sound bounded
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact (halves p hp).1
    · exact (halves p hp).2
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact join p hp q (sound.indices q hq)

private theorem sum_only_family {M : Type*} [AddCommMonoid M] {G : Finset ℕ} (sub : G ⊆ range 64)
    (f : ℕ → M) : (∑ i ∈ range 64, if i ∈ G then f i else 0) = ∑ i ∈ G, f i := by
  rw [← sum_filter]
  congr 1
  ext i
  exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨sub h, h⟩⟩

private theorem lower_point {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) (i : ℕ) :
    lowerTerm scores state i ≤ if i ∈ G then value scores i else 0 := by
  by_cases present : i ∈ G
  · have h : state.excluded.testBit i = false := by
      cases e : state.excluded.testBit i <;> simp_all [sound.absent i]
    by_cases neg : value scores i < 0
    · simp [lowerTerm, neg, h, present]
    · simp [lowerTerm, neg, present]
      split_ifs <;> omega
  · have h : state.included.testBit i = false := by
      cases e : state.included.testBit i <;> simp_all [sound.present i]
    by_cases neg : value scores i < 0 <;> simp [lowerTerm, neg, h, present]
    split_ifs <;> omega

private theorem total_singletons {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) (sub : G ⊆ range 64) :
    state.singletons ≤ ∑ i ∈ G, (isSingleton i).toNat := by
  rw [sound.count, ← sum_only_family sub]
  apply sum_le_sum
  intro i _
  cases h : state.included.testBit i
  · simp [singletonTerm, h]
  · simp [singletonTerm, h, sound.present i h]

private theorem no_overlap {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) : state.included &&& state.excluded = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have h : (state.included.testBit i && state.excluded.testBit i) ≠ true := by
    intro both
    obtain ⟨hi, he⟩ : state.included.testBit i = true ∧ state.excluded.testBit i = true := by
      simpa only [Bool.and_eq_true] using both
    exact sound.absent i he (sound.present i hi)
  cases eq : state.included.testBit i && state.excluded.testBit i <;> simp_all

private theorem list_sum_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (L : List α) (h : L.Nodup) (f : α → M) :
    (L.map f).sum = ∑ x ∈ L.toFinset, f x := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp h
    have a : x ∉ L.toFinset := by simpa using absent
    simp [List.toFinset_cons, sum_insert, a, ih rest]

private def claim (scores : Array ℤ) (i : ℕ) : ℕ :=
  if value scores i < 0 then owner scores i else i

private def gap (scores : Array ℤ) (G : Finset ℕ) (state : State) (i : ℕ) : ℤ :=
  (if i ∈ G then value scores i else 0) - lowerTerm scores state i

private theorem gap_nonneg {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) (i : ℕ) : 0 ≤ gap scores G state i :=
  sub_nonneg.mpr (lower_point sound i)

private theorem claim_bounded (scores : Array ℤ) {i : ℕ} (hi : i < 64) : claim scores i < 64 := by
  unfold claim owner
  split_ifs
  · exact Nat.or_lt_two_pow hi (by decide : 7 < 2 ^ 6)
  · exact Nat.or_lt_two_pow hi (by decide : 56 < 2 ^ 6)
  · exact hi

private theorem owner_mem {scores : Array ℤ} {G : Finset ℕ}
    (halves : ∀ i ∈ G, (i ||| 7) ∈ G ∧ (i ||| 56) ∈ G) {i : ℕ} (hi : i ∈ G) :
    owner scores i ∈ G := by
  unfold owner
  split_ifs
  · exact (halves i hi).1
  · exact (halves i hi).2

private theorem group_credit_bound {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) (halves : ∀ i ∈ G, (i ||| 7) ∈ G ∧ (i ||| 56) ∈ G)
    {j : ℕ} (j64 : j < 64) :
    groupCredit scores state (j, groupSources scores j) ≤
      ∑ i ∈ (range 64).filter (fun i => claim scores i = j), gap scores G state i := by
  let target := (range 64).filter (fun i => claim scores i = j)
  have targetNonneg : 0 ≤ ∑ i ∈ target, gap scores G state i :=
    sum_nonneg (fun i _ => gap_nonneg sound i)
  by_cases marked : state.included.testBit j = true
  · simpa [groupCredit, marked] using targetNonneg
  by_cases nonpos : value scores j ≤ 0
  · have h : groupCredit scores state (j, groupSources scores j) ≤ 0 := by
      simpa [groupCredit, marked, max_eq_left nonpos] using
        (min_le_left (0 : ℤ) ((groupSources scores j).map (eligibleCredit scores state)).sum)
    exact h.trans targetNonneg
  have positive : 0 ≤ value scores j := by omega
  by_cases actual : j ∈ G
  · have belongs : j ∈ target := mem_filter.mpr ⟨mem_range.mpr j64, by
      simp [claim, not_lt.mpr positive]⟩
    calc
      _ ≤ value scores j := by
        simpa [groupCredit, marked, max_eq_right positive] using
          min_le_left (value scores j) ((groupSources scores j).map (eligibleCredit scores state)).sum
      _ = gap scores G state j := by simp [gap, lowerTerm, actual, marked, not_lt.mpr positive]
      _ ≤ _ := single_le_sum (fun i _ => gap_nonneg sound i) belongs
  let sources := groupSources scores j
  have sourceNodup : sources.Nodup := (List.nodup_range).filter _
  have props (i : ℕ) (hi : i ∈ sources.toFinset) : i < 64 ∧ value scores i < 0 ∧ owner scores i = j := by
    have h : i ∈ sources := List.mem_toFinset.mp hi
    have h' := List.mem_filter.mp h
    exact ⟨List.mem_range.mp h'.1, by simpa using h'.2⟩
  have included : sources.toFinset ⊆ target := by
    intro i hi
    obtain ⟨i64, neg, assoc⟩ := props i hi
    exact mem_filter.mpr ⟨mem_range.mpr i64, by simp [claim, neg, assoc]⟩
  calc
    _ ≤ (sources.map (eligibleCredit scores state)).sum := by
      unfold groupCredit
      simp only [if_neg marked]
      exact min_le_right _ _
    _ = ∑ i ∈ sources.toFinset, eligibleCredit scores state i :=
      list_sum_nodup sources sourceNodup _
    _ ≤ ∑ i ∈ sources.toFinset, gap scores G state i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨_, neg, owns⟩ := props i hi
      have absent : i ∉ G := fun h => actual (owns ▸ owner_mem halves h)
      by_cases skip : (state.included.testBit i || state.excluded.testBit i) = true
      · simpa [eligibleCredit, skip] using gap_nonneg sound i
      · have ei : state.excluded.testBit i = false := by
          cases e : state.excluded.testBit i <;> simp_all
        have ii : state.included.testBit i = false := by
          cases e : state.included.testBit i <;> simp_all
        simp [eligibleCredit, gap, lowerTerm, absent, neg, ei, ii]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg included (fun i _ _ => gap_nonneg sound i)

private theorem total_with_credit {scores : Array ℤ} {G : Finset ℕ} {state : State}
    (sound : Sound scores G state) (sub : G ⊆ range 64)
    (halves : ∀ i ∈ G, (i ||| 7) ∈ G ∧ (i ||| 56) ∈ G) :
    state.bound + extraCredit scores (groupsFor scores) state ≤ ∑ i ∈ G, value scores i := by
  let D := donorPoints.toFinset
  have donorSub : D ⊆ range 64 := by
    intro j hj
    exact mem_range.mpr ((show ∀ i ∈ donorPoints, i < 64 by decide +kernel) j (List.mem_toFinset.mp hj))
  have h : extraCredit scores (groupsFor scores) state ≤ ∑ i ∈ range 64, gap scores G state i := by
    calc
      _ = ∑ j ∈ D, groupCredit scores state (j, groupSources scores j) := by
        unfold extraCredit groupsFor
        rw [List.map_map]
        exact list_sum_nodup donorPoints (by decide +kernel) _
      _ ≤ ∑ j ∈ D, ∑ i ∈ (range 64).filter (fun i => claim scores i = j), gap scores G state i :=
        sum_le_sum (fun j hj => group_credit_bound sound halves (mem_range.mp (donorSub hj)))
      _ ≤ ∑ j ∈ range 64, ∑ i ∈ (range 64).filter (fun i => claim scores i = j), gap scores G state i :=
        sum_le_sum_of_subset_of_nonneg donorSub (fun j _ _ => sum_nonneg (fun i _ => gap_nonneg sound i))
      _ = _ := sum_fiberwise_of_maps_to (fun i hi => mem_range.mpr (claim_bounded scores (mem_range.mp hi))) _
  have sumGap : (∑ i ∈ range 64, gap scores G state i) =
      (∑ i ∈ G, value scores i) - state.bound := by
    unfold gap
    rw [sum_sub_distrib, sum_only_family sub, ← sound.lower]
  omega

private theorem checkFromSound {scores : Array ℤ} {G : Finset ℕ} {state : State}
    {cap : ℕ} {target : ℤ} (rest : List ℕ)
    (indices : ∀ p ∈ rest, p < 64)
    (sound : Sound scores G state) (sub : G ⊆ range 64)
    (join : ∀ p ∈ G, ∀ q ∈ G, p ||| q ∈ G)
    (halves : ∀ p ∈ G, (p ||| 7) ∈ G ∧ (p ||| 56) ∈ G)
    (singles : (∑ i ∈ G, (isSingleton i).toNat) ≤ cap)
    (passes : checkFrom scores (groupsFor scores) cap target rest state = true) :
    target ≤ ∑ i ∈ G, value scores i := by
  induction rest generalizing state with
  | nil =>
    have lower : target ≤ state.bound + extraCredit scores (groupsFor scores) state := by
      simpa [checkFrom] using passes
    exact lower.trans (total_with_credit sound sub halves)
  | cons p rest ih =>
    by_cases lower : target ≤ state.bound + extraCredit scores (groupsFor scores) state
    · exact lower.trans (total_with_credit sound sub halves)
    have pr : p < 64 := indices p (List.mem_cons_self ..)
    have tail : ∀ q ∈ rest, q < 64 := fun q h => indices q (List.mem_cons_of_mem _ h)
    by_cases exists' : state.included.testBit p = true
    · exact ih tail sound (by simpa [checkFrom, lower, exists'] using passes)
    have passBoth := passes
    simp only [checkFrom, if_neg lower, if_neg exists', Bool.and_eq_true] at passBoth
    by_cases member : p ∈ G
    · have gs := growSound sound sub join halves member
      have hCap : (grow scores state p).singletons ≤ cap := (total_singletons gs sub).trans singles
      have keep : checkFrom scores (groupsFor scores) cap target rest (grow scores state p) = true := by
        simpa [blockedBranch, no_overlap gs, not_lt.mpr hCap] using passBoth.1
      exact ih tail gs keep
    · exact ih tail (excludeSound sound member pr) passBoth.2

private theorem initial_sound (scores : Array ℤ) (G : Finset ℕ) :
    Sound scores G {
      indices := [], included := 0, excluded := 0, singletons := 0
      bound := ∑ i ∈ range 64, min 0 (value scores i)
    } := by
  constructor
  · simp
  · simp
  · simp
  · simp [singletonTerm]
  · dsimp only
    apply sum_congr rfl
    intro i _
    by_cases neg : value scores i < 0
    · simp [lowerTerm, neg, min_eq_right neg.le]
    · simp [lowerTerm, neg, min_eq_left (le_of_not_gt neg)]

private theorem score_value (i b w : ℕ) (low : i < 64) :
    value (((List.range 64).map (fun p => contribution b w (rank p))).toArray) i =
      contribution b w (rank i) := by
  simp [value, low]

private theorem checker_sound (b w cap : ℕ) (allowEmpty : Bool) (target : ℤ)
    (G : Finset ℕ) (sub : G ⊆ range 64) (top : 63 ∈ G)
    (base : b = 0 → 7 ∈ G ∧ 56 ∈ G)
    (closed : ∀ p ∈ G, ∀ q ∈ G, p ||| q ∈ G)
    (halves : ∀ p ∈ G, (p ||| 7) ∈ G ∧ (p ||| 56) ∈ G)
    (allow : ∀ p ∈ G, permitted b allowEmpty p = true)
    (singles : (∑ i ∈ G, (isSingleton i).toNat) ≤ cap)
    (passes : check b w cap allowEmpty target = true) :
    target ≤ ∑ i ∈ G, contribution b w (rank i) := by
  let indices := List.range 64
  let scores := (indices.map (fun i => contribution b w (rank i))).toArray
  let mandatory := if b == 0 then [7, 56, 63] else [63]
  let initial : State := {
    indices := [], included := 0, excluded := 0, singletons := 0
    bound := ∑ i ∈ range 64, min 0 (value scores i)
  }
  let started := mandatory.foldl (mark scores) initial
  let banned := indices.filter (fun i => !(permitted b allowEmpty i))
  let state := banned.foldl (exclude scores) started
  let remaining := priorityOrder.filter (fun i =>
    !state.included.testBit i && !state.excluded.testBit i && decide (value scores i < 0))
  have first : Sound scores G started := by
    apply markListSound (initial_sound scores G) sub
    intro i hi
    by_cases eq : b = 0
    · simp [mandatory, eq] at hi
      rcases hi with rfl | rfl | rfl
      · exact (base eq).1
      · exact (base eq).2
      · exact top
    · have i63 : i = 63 := by simpa [mandatory, eq] using hi
      exact i63 ▸ top
  have ready : Sound scores G state := by
    apply excludeListSound first
    intro i hi
    have h := List.mem_filter.mp hi
    exact ⟨fun iG => by simp [allow i iG] at h, List.mem_range.mp h.1⟩
  have rem : ∀ i ∈ remaining, i < 64 := by
    intro i hi
    exact (show ∀ p ∈ priorityOrder, p < 64 by decide +kernel) i (List.mem_filter.mp hi).1
  have low := checkFromSound remaining rem ready sub closed halves singles passes
  refine low.trans_eq (sum_congr rfl ?_)
  intro i iG
  exact score_value i b w (mem_range.mp (sub iG))

private def markPoint (A : Finset (Fin 6)) (n : ℕ) (i : Fin 6) : ℕ :=
  if i ∈ A then n ||| 2 ^ i.val else n

private def encode (A : Finset (Fin 6)) : ℕ :=
  (List.finRange 6).foldl (markPoint A) 0

private def firstHalf : Finset (Fin 6) := {0, 1, 2}

private def secondHalf : Finset (Fin 6) := {3, 4, 5}

private theorem fold_bits (A : Finset (Fin 6)) (k : ℕ) (L : List (Fin 6)) (base : ℕ) :
    (L.foldl (markPoint A) base).testBit k =
      (base.testBit k || L.any (fun i => decide (i ∈ A ∧ i.val = k))) := by
  induction L generalizing base with
  | nil => simp
  | cons i L ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases hi : i ∈ A
    · simp [markPoint, hi, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_assoc]
    · simp [markPoint, hi]

private theorem encode_members {A : Finset (Fin 6)} {k : ℕ} :
    (encode A).testBit k = true ↔ ∃ i ∈ A, i.val = k := by
  unfold encode
  rw [fold_bits]
  simp

private theorem encode_injective : Function.Injective encode := by
  intro A B eq
  ext i
  have mem (S : Finset (Fin 6)) : (encode S).testBit i.val = true ↔ i ∈ S := by
    rw [encode_members]
    constructor
    · rintro ⟨j, h, e⟩
      exact Fin.ext e ▸ h
    · exact fun h => ⟨i, h, rfl⟩
  rw [← mem A, eq, mem B]

private theorem encode_union (A B : Finset (Fin 6)) :
    encode (A ∪ B) = encode A ||| encode B := by
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or, Bool.or_eq_true, encode_members, encode_members, encode_members]
  simp [mem_union, exists_or, or_and_right]

set_option maxRecDepth 2048 in
private theorem encoding_bounds : ∀ A : Finset (Fin 6),
    encode A < 64 ∧ rank (encode A) = A.card ∧
    isSingleton (encode A) = decide (A.card = 1) := by
  decide +kernel

private theorem six_singletons (G : Finset (Finset (Fin 6))) :
    (G.filter (fun A => A.card = 1)).card ≤ 6 := by
  have sub : G.filter (fun A => A.card = 1) ⊆ (univ : Finset (Fin 6)).powersetCard 1 := by
    intro A hA
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hA).2⟩
  exact (card_le_card sub).trans_eq (by simp [card_powersetCard])

private theorem check_fiber_sound (b w cap : ℕ) (allowEmpty : Bool) (target : ℤ)
    (G : Finset (Finset (Fin 6)))
    (top : univ ∈ G) (base : b = 0 → firstHalf ∈ G ∧ secondHalf ∈ G)
    (closed : ∀ A ∈ G, ∀ C ∈ G, A ∪ C ∈ G)
    (halves : ∀ A ∈ G, A ∪ firstHalf ∈ G ∧ A ∪ secondHalf ∈ G)
    (size : ∀ A ∈ G, b + A.card = 0 ∨ 3 ≤ b + A.card)
    (allow : allowEmpty = false → ∅ ∉ G)
    (singles : (G.filter (fun A => A.card = 1)).card ≤ cap)
    (passes : check b w cap allowEmpty target = true) :
    target ≤ ∑ A ∈ G, contribution b w A.card := by
  classical
  let Gm := G.image encode
  have sub : Gm ⊆ range 64 := by
    intro n hn
    obtain ⟨A, _, rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (encoding_bounds A).1
  have topm : 63 ∈ Gm := mem_image.mpr ⟨univ, top, by decide +kernel⟩
  have left : encode firstHalf = 7 := by decide +kernel
  have right : encode secondHalf = 56 := by decide +kernel
  have basem (eq : b = 0) : 7 ∈ Gm ∧ 56 ∈ Gm :=
    ⟨mem_image.mpr ⟨firstHalf, (base eq).1, left⟩,
      mem_image.mpr ⟨secondHalf, (base eq).2, right⟩⟩
  have join : ∀ p ∈ Gm, ∀ q ∈ Gm, p ||| q ∈ Gm := by
    intro p hp q hq
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hq
    exact mem_image.mpr ⟨A ∪ C, closed A ha C hc, encode_union A C⟩
  have halfm : ∀ p ∈ Gm, (p ||| 7) ∈ Gm ∧ (p ||| 56) ∈ Gm := by
    intro p hp
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hp
    refine ⟨mem_image.mpr ⟨A ∪ firstHalf, (halves A ha).1, ?_⟩,
      mem_image.mpr ⟨A ∪ secondHalf, (halves A ha).2, ?_⟩⟩
    · rw [encode_union, left]
    · rw [encode_union, right]
  have legal : ∀ p ∈ Gm, permitted b allowEmpty p = true := by
    intro p hp
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hp
    have h := size A ha
    have nozero : allowEmpty = false → encode A ≠ 0 := by
      intro ae eq
      have e : encode A = encode ∅ := eq.trans (by decide +kernel)
      exact allow ae (encode_injective e ▸ ha)
    have split : (b = 0 ∧ A = ∅) ∨ 3 ≤ b + A.card := by simpa using h
    cases ae : allowEmpty
    · simpa [permitted, (encoding_bounds A).2.1, nozero ae] using split
    · simpa [permitted, (encoding_bounds A).2.1] using split
  have singm : (∑ i ∈ Gm, (isSingleton i).toNat) ≤ cap := by
    rw [sum_image encode_injective.injOn]
    have values : (∑ A ∈ G, (isSingleton (encode A)).toNat) =
        ∑ A ∈ G, if A.card = 1 then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro A _
      rw [(encoding_bounds A).2.2]
      split_ifs <;> simp_all
    rw [values]
    rw [← sum_filter]
    simpa using singles
  have low := checker_sound b w cap allowEmpty target Gm sub topm basem join halfm legal singm passes
  rw [sum_image encode_injective.injOn] at low
  simpa only [(encoding_bounds _).2.1] using low

private theorem outside_pair_supersets {α : Type*} [DecidableEq α]
    {O B : Finset α} (o4 : O.card = 4) (bSub : B ⊆ O) (b2 : B.card = 2) :
    ((O.powersetCard 3).filter (B ⊆ ·)).card = 2 := by
  have eq : (O.powersetCard 3).filter (B ⊆ ·) = (O \ B).image (fun x => insert x B) := by
    ext A
    constructor
    · intro h
      obtain ⟨inO, sub⟩ := mem_filter.mp h
      obtain ⟨aSub, a3⟩ := mem_powersetCard.mp inO
      have one : (A \ B).card = 1 := by
        rw [card_sdiff_of_subset sub, a3, b2]
      obtain ⟨x, diff⟩ := card_eq_one.mp one
      have hx : x ∈ O \ B := by
        have hxA : x ∈ A \ B := by simp [diff]
        exact mem_sdiff.mpr ⟨aSub (mem_sdiff.mp hxA).1, (mem_sdiff.mp hxA).2⟩
      refine mem_image.mpr ⟨x, hx, ?_⟩
      calc
        insert x B = {x} ∪ B := by rw [singleton_union]
        _ = (A \ B) ∪ B := by rw [diff]
        _ = A := sdiff_union_of_subset sub
    · intro h
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      obtain ⟨xO, xB⟩ := mem_sdiff.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset xO bSub, by rw [card_insert_of_notMem xB, b2]⟩, subset_insert _ _⟩
  have inj : Set.InjOn (fun x => insert x B) (↑(O \ B) : Set α) := by
    intro x hx y hy e
    change insert x B = insert y B at e
    have m : x ∈ insert y B := e ▸ mem_insert_self _ _
    exact (mem_insert.mp m).resolve_right (mem_sdiff.mp hx).2
  rw [eq, card_image_of_injOn inj, card_sdiff_of_subset bSub, o4, b2]

private theorem outside_triple_bound {α : Type*} [DecidableEq α]
    {O : Finset α} {R P : Finset (Finset α)} (o4 : O.card = 4)
    (rSub : R ⊆ O.powersetCard 2) (pSub : P ⊆ O.powersetCard 3)
    (joins : ∀ B ∈ R, ∀ C ∈ R, (B ∪ C).card = 3 → B ∪ C ∈ P) :
    R.card ≤ P.card + 2 := by
  let triples := O.powersetCard 3
  have tri4 : triples.card = 4 := by simp [triples, card_powersetCard, o4]
  have two (B : Finset α) (hB : B ∈ R) :
      (∑ T ∈ triples, if B ⊆ T then (1 : ℕ) else 0) = 2 := by
    obtain ⟨bt, b2⟩ := mem_powersetCard.mp (rSub hB)
    rw [← sum_filter]
    simpa [triples] using outside_pair_supersets o4 bt b2
  have max3 (T : Finset α) (hT : T ∈ triples) :
      ((R.filter (· ⊆ T))).card ≤ 3 := by
    have sub : R.filter (· ⊆ T) ⊆ T.powersetCard 2 := by
      intro B hB
      obtain ⟨br, bt⟩ := mem_filter.mp hB
      exact mem_powersetCard.mpr ⟨bt, (mem_powersetCard.mp (rSub br)).2⟩
    exact (card_le_card sub).trans_eq (by rw [card_powersetCard, (mem_powersetCard.mp hT).2]; decide)
  have max1 (T : Finset α) (hT : T ∈ triples) (out : T ∉ P) :
      (R.filter (· ⊆ T)).card ≤ 1 := by
    rw [card_le_one]
    intro B hb C hc
    by_contra! ne
    obtain ⟨bR, bT⟩ := mem_filter.mp hb
    obtain ⟨cR, cT⟩ := mem_filter.mp hc
    have b2 := (mem_powersetCard.mp (rSub bR)).2
    have c2 := (mem_powersetCard.mp (rSub cR)).2
    have t3 := (mem_powersetCard.mp hT).2
    have sub := union_subset bT cT
    have upper := (card_le_card sub).trans_eq t3
    have lower : 2 < (B ∪ C).card := by
      by_contra! low
      have bEq : B = B ∪ C := eq_of_subset_of_card_le subset_union_left (low.trans_eq b2.symm)
      have cEq : C = B ∪ C := eq_of_subset_of_card_le subset_union_right (low.trans_eq c2.symm)
      exact ne (bEq.trans cEq.symm)
    have size : (B ∪ C).card = 3 := by omega
    have eq : B ∪ C = T := eq_of_subset_of_card_le sub (t3.le.trans_eq size.symm)
    exact out (eq ▸ joins B bR C cR size)
  have bounds : (∑ B ∈ R, ∑ T ∈ triples, if B ⊆ T then (1 : ℕ) else 0) ≤ 4 + 2 * P.card := by
    rw [sum_comm]
    calc
      _ ≤ ∑ T ∈ triples, (1 + if T ∈ P then (2 : ℕ) else 0) := by
        apply sum_le_sum
        intro T hT
        rw [← sum_filter]
        simp only [sum_const, nsmul_eq_mul, mul_one]
        by_cases hP : T ∈ P
        · simpa [hP] using max3 T hT
        · simpa [hP] using max1 T hT hP
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        have f : triples.filter (· ∈ P) = P := by
          ext T
          exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨pSub h, h⟩⟩
        rw [f]
        simp [tri4, Nat.mul_comm]
  have eq : (∑ B ∈ R, ∑ T ∈ triples, if B ⊆ T then (1 : ℕ) else 0) =
      ∑ _B ∈ R, 2 := sum_congr rfl two
  have sumConst : (∑ _B ∈ R, (2 : ℕ)) = 2 * R.card := by simp [Nat.mul_comm]
  rw [eq, sumConst] at bounds
  omega

private theorem some_rich_pair_union {α : Type*} [DecidableEq α]
    {O : Finset α} {R : Finset (Finset α)} (o4 : O.card = 4)
    (rSub : R ⊆ O.powersetCard 2) (h : 3 ≤ R.card) :
    ∃ B ∈ R, ∃ C ∈ R, (B ∪ C).card = 3 := by
  by_contra! none
  have cap := outside_triple_bound (P := ∅) o4 rSub (empty_subset _) (by
    intro B hb C hc bc
    exact (none B hb C hc bc).elim)
  simp at cap
  omega

private theorem some_rich_pair_inside {α : Type*} [DecidableEq α]
    {O T T' : Finset α} {R : Finset (Finset α)} (o4 : O.card = 4)
    (rSub : R ⊆ O.powersetCard 2) (h : 2 ≤ R.card)
    (tSub : T ⊆ O) (tSub' : T' ⊆ O) (t3 : T.card = 3) (t3' : T'.card = 3)
    (different : T ≠ T') : ∃ B ∈ R, B ⊆ T ∨ B ⊆ T' := by
  by_contra! none
  have c : (O \ T).card = 1 := by rw [card_sdiff_of_subset tSub, o4, t3]
  have c' : (O \ T').card = 1 := by rw [card_sdiff_of_subset tSub', o4, t3']
  obtain ⟨x, hx⟩ := card_eq_one.mp c
  obtain ⟨y, hy⟩ := card_eq_one.mp c'
  have ne : x ≠ y := by
    intro eq
    apply different
    have diff : O \ T = O \ T' := by rw [hx, hy, eq]
    apply Finset.Subset.antisymm
    · intro a ha
      by_contra! outside
      have d : a ∈ O \ T' := mem_sdiff.mpr ⟨tSub ha, outside⟩
      exact (mem_sdiff.mp (diff.symm ▸ d)).2 ha
    · intro a ha
      by_contra! outside
      have d : a ∈ O \ T := mem_sdiff.mpr ⟨tSub' ha, outside⟩
      exact (mem_sdiff.mp (diff ▸ d)).2 ha
  have unique : R ⊆ ({({x, y} : Finset α)} : Finset (Finset α)) := by
    intro B hb
    obtain ⟨bO, b2⟩ := mem_powersetCard.mp (rSub hb)
    obtain ⟨notT, notT'⟩ := none B hb
    have inB {a : α} {D : Finset α} (eq : O \ D = {a}) (nSub : ¬ B ⊆ D) : a ∈ B := by
      by_contra! missing
      apply nSub
      intro p hp
      by_contra! pOut
      have ph : p ∈ O \ D := mem_sdiff.mpr ⟨bO hp, pOut⟩
      rw [eq, mem_singleton] at ph
      exact missing (ph ▸ hp)
    have sub : ({x, y} : Finset α) ⊆ B :=
      insert_subset (inB hx notT) (singleton_subset_iff.mpr (inB hy notT'))
    have two : ({x, y} : Finset α).card = 2 := by simp [ne]
    exact mem_singleton.mpr ((eq_of_subset_of_card_le sub (b2.le.trans_eq two.symm)).symm)
  have le := card_le_card unique
  simp at le
  omega

private def partsOn {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (U : Finset α) :
    Finset (Finset α) := F.image (fun A => A \ U)

private def onePointParts {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (U : Finset α) :
    Finset (Finset α) := (partsOn F U).filter (fun B => B.card = 1)

private def tripleCenters {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (U B : Finset α) :
    Finset α := U.filter (fun x => insert x B ∈ F)

private theorem same_outside_point_card {α : Type*} [DecidableEq α]
    {O T T' : Finset α} (o4 : O.card = 4)
    (tSub : T ⊆ O) (tSub' : T' ⊆ O) (t3 : T.card = 3) (t3' : T'.card = 3)
    (ne : T ≠ T') : (T' \ T).card = 1 := by
  have upper : (T' ∪ T).card ≤ 4 := (card_le_card (union_subset tSub' tSub)).trans_eq o4
  have low : 3 < (T' ∪ T).card := by
    by_contra! bad
    have h1 : T = T' ∪ T := eq_of_subset_of_card_le subset_union_right (bad.trans_eq t3.symm)
    have h2 : T' = T' ∪ T := eq_of_subset_of_card_le subset_union_left (bad.trans_eq t3'.symm)
    exact ne (h1.trans h2.symm)
  have add := card_union_add_card_inter T' T
  have diff := card_sdiff_add_card_inter T' T
  omega

private theorem pair_swap_with_two_centers {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {Q A O T B : Finset α} (o4 : O.card = 4)
    (aQ : Disjoint A Q) (outside : Disjoint (A ∪ Q) O)
    (tSub : T ⊆ O) (t3 : T.card = 3) (bT : B ⊆ T)
    (centers : 2 ≤ (tripleCenters F A B).card) :
    Disjoint Q T ∧ 2 ≤ (onePointParts F (Q ∪ T)).card ∧
      ∀ T' ∈ F, T' ⊆ O → T'.card = 3 → T ≠ T' →
        3 ≤ (onePointParts F (Q ∪ T)).card := by
  have h : 1 < (tripleCenters F A B).card := by omega
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp h
  have hxa : x ∈ A := (mem_filter.mp hx).1
  have hya : y ∈ A := (mem_filter.mp hy).1
  have qT : Disjoint Q T := disjoint_of_subset_left subset_union_right
    (disjoint_of_subset_right tSub outside)
  have contributes (z : α) (hz : z ∈ tripleCenters F A B) :
      {z} ∈ onePointParts F (Q ∪ T) := by
    obtain ⟨zA, zF⟩ := mem_filter.mp hz
    have zQ := disjoint_left.mp aQ zA
    have zO := disjoint_left.mp outside (mem_union_left _ zA)
    have zT : z ∉ T := fun zt => zO (tSub zt)
    have eq : insert z B \ (Q ∪ T) = {z} := by
      ext p
      simp only [mem_sdiff, mem_insert, mem_union, mem_singleton]
      constructor
      · rintro ⟨rfl | hb, out⟩
        · rfl
        · exact (out (Or.inr (bT hb))).elim
      · rintro rfl
        exact ⟨Or.inl rfl, not_or.mpr ⟨zQ, zT⟩⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_, zF, eq⟩, card_singleton _⟩
  have px := contributes x hx
  have py := contributes y hy
  have singNe : ({x} : Finset α) ≠ {y} :=
    fun eq => xy (mem_singleton.mp (eq ▸ mem_singleton_self x))
  have pairSub : ({({x} : Finset α), {y}} : Finset (Finset α)) ⊆ onePointParts F (Q ∪ T) :=
    insert_subset px (singleton_subset_iff.mpr py)
  refine ⟨qT, (by simpa [singNe] using card_le_card pairSub), ?_⟩
  intro T' tF tSub' t3' ne
  obtain ⟨z, zdiff⟩ := card_eq_one.mp (same_outside_point_card o4 tSub tSub' t3 t3' ne)
  have zT' : z ∈ T' := (mem_sdiff.mp (zdiff.symm ▸ mem_singleton_self z)).1
  have xz : x ≠ z := fun e => disjoint_left.mp outside (mem_union_left Q hxa) (tSub' (e.symm ▸ zT'))
  have yz : y ≠ z := fun e => disjoint_left.mp outside (mem_union_left Q hya) (tSub' (e.symm ▸ zT'))
  have projection : T' \ (Q ∪ T) = T' \ T := by
    ext p
    simp only [mem_sdiff, mem_union, not_or]
    constructor
    · rintro ⟨hT', _, nt⟩
      exact ⟨hT', nt⟩
    · rintro ⟨hT', nt⟩
      refine ⟨hT', fun hQ => disjoint_left.mp outside (mem_union_right A hQ) (tSub' hT'), nt⟩
  have pz : {z} ∈ onePointParts F (Q ∪ T) :=
    mem_filter.mpr ⟨mem_image.mpr ⟨_, tF, projection.trans zdiff⟩, card_singleton _⟩
  have singlesSub : ({({x} : Finset α), {y}, {z}} : Finset (Finset α)) ⊆ onePointParts F (Q ∪ T) :=
    insert_subset px (insert_subset py (singleton_subset_iff.mpr pz))
  simpa [singNe, xz, yz] using card_le_card singlesSub

private theorem pair_swap_from_rich {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {W V O T B : Finset α} (o4 : O.card = 4)
    (wF : W ∈ F) (vF : V ∈ F) (w3 : W.card = 3) (v3 : V.card = 3)
    (wv : Disjoint W V) (outside : Disjoint (W ∪ V) O)
    (tSub : T ⊆ O) (t3 : T.card = 3) (bT : B ⊆ T)
    (rich : 4 ≤ (tripleCenters F (W ∪ V) B).card) :
    ∃ Q ∈ F, Q.card = 3 ∧ Disjoint Q T ∧ 2 ≤ (onePointParts F (Q ∪ T)).card ∧
      ∀ T' ∈ F, T' ⊆ O → T'.card = 3 → T ≠ T' →
        3 ≤ (onePointParts F (Q ∪ T)).card := by
  have eq : tripleCenters F W B ∪ tripleCenters F V B = tripleCenters F (W ∪ V) B := by
    ext x
    simp only [tripleCenters, mem_union, mem_filter]
    tauto
  have h := card_union_le (tripleCenters F W B) (tripleCenters F V B)
  rw [eq] at h
  by_cases hw : 2 ≤ (tripleCenters F W B).card
  · exact ⟨V, vF, v3, pair_swap_with_two_centers o4 wv outside tSub t3 bT hw⟩
  have hv : 2 ≤ (tripleCenters F V B).card := by omega
  rw [union_comm] at outside
  exact ⟨W, wF, w3, pair_swap_with_two_centers o4 wv.symm outside tSub t3 bT hv⟩

private def largeCenterPairs {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (U : Finset α) : Finset (Finset α) :=
  (partsOn F U).filter (fun B => B.card = 2 ∧ 4 ≤ (tripleCenters F U B).card)

private def standaloneTriples {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (U : Finset α) : Finset (Finset α) :=
  (partsOn F U).filter (fun B => B.card = 3 ∧ B ∈ F)

private def extendedTriples {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (U : Finset α) : Finset (Finset α) :=
  (partsOn F U).filter (fun B => B.card = 3 ∧ B ∉ F)

private def partScoreEight {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (U O B : Finset α) : ℤ :=
  (if B = ∅ then 128 else 0) + (if B = O then 128 else 0) +
  (if B.card = 1 then 20 else 0) +
  (if B.card = 2 ∧ 4 ≤ (tripleCenters F U B).card then -96 else 0) +
  (if B.card = 3 ∧ B ∈ F then -7 else 0) +
  (if B.card = 3 ∧ B ∉ F then 180 else 0)

private def partScoreTen {α : Type*} [DecidableEq α] (O B : Finset α) : ℤ :=
  (if B = ∅ then 176 else 0) + (if B = O then 100 else 0) +
  (if B.card = 1 then 243 else 0) + (if B.card = 2 then -108 else 0) +
  (if B.card = 3 then -75 else 0)

private theorem score_filter {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p]
    (v : ℤ) : (∑ x ∈ S, if p x then v else 0) = ((S.filter p).card : ℤ) * v := by
  rw [← sum_filter]
  simp [nsmul_eq_mul]

private theorem part_sum_eight {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {U O : Finset α} (empty : ∅ ∈ partsOn F U) (all : O ∈ partsOn F U) :
    (∑ B ∈ partsOn F U, partScoreEight F U O B) = 256 + 20 * (onePointParts F U).card -
      96 * (largeCenterPairs F U).card - 7 * (standaloneTriples F U).card +
      180 * (extendedTriples F U).card := by
  unfold partScoreEight
  simp only [sum_add_distrib, sum_ite_eq', empty, all, if_true, score_filter]
  unfold onePointParts largeCenterPairs standaloneTriples extendedTriples
  ring

private theorem part_sum_ten {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {U O : Finset α} (empty : ∅ ∈ partsOn F U) (all : O ∈ partsOn F U) :
    (∑ B ∈ partsOn F U, partScoreTen O B) =
      276 + 243 * (onePointParts F U).card -
      108 * ((partsOn F U).filter (fun B => B.card = 2)).card -
      75 * ((partsOn F U).filter (fun B => B.card = 3)).card := by
  unfold partScoreTen
  simp only [sum_add_distrib, sum_ite_eq', empty, all, if_true, score_filter]
  unfold onePointParts
  ring

private theorem projection_closed {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (U : Finset α) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∀ B ∈ partsOn F U, ∀ C ∈ partsOn F U, B ∪ C ∈ partsOn F U := by
  intro B hb C hc
  obtain ⟨A, ha, rfl⟩ := mem_image.mp hb
  obtain ⟨D, hd, rfl⟩ := mem_image.mp hc
  exact mem_image.mpr ⟨A ∪ D, closed A ha D hd, union_sdiff_distrib _ _ _⟩

private theorem ten_part_score_nonneg {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {U O : Finset α} (o4 : O.card = 4)
    (sub : ∀ B ∈ partsOn F U, B ⊆ O)
    (empty : ∅ ∈ partsOn F U) (all : O ∈ partsOn F U)
    (single : 3 ≤ (onePointParts F U).card) :
    0 ≤ ∑ B ∈ partsOn F U, partScoreTen O B := by
  have cardinal (b : ℕ) : ((partsOn F U).filter (fun B => B.card = b)).card ≤ (4 : ℕ).choose b := by
    have contained : (partsOn F U).filter (fun B => B.card = b) ⊆ O.powersetCard b := by
      intro B hB
      exact mem_powersetCard.mpr ⟨sub B (mem_filter.mp hB).1, (mem_filter.mp hB).2⟩
    exact (card_le_card contained).trans_eq (by rw [card_powersetCard, o4])
  have two : ((partsOn F U).filter (fun B => B.card = 2)).card ≤ 6 := cardinal 2
  have three : ((partsOn F U).filter (fun B => B.card = 3)).card ≤ 4 := cardinal 3
  rw [part_sum_ten empty all]
  omega

private theorem eight_part_score_nonneg {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {W V O : Finset α} (o4 : O.card = 4) (wF : W ∈ F) (vF : V ∈ F)
    (w3 : W.card = 3) (v3 : V.card = 3) (dis : Disjoint W V) (outside : Disjoint (W ∪ V) O)
    (sub : ∀ B ∈ partsOn F (W ∪ V), B ⊆ O)
    (empty : ∅ ∈ partsOn F (W ∪ V)) (all : O ∈ partsOn F (W ∪ V))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (underThree : (onePointParts F (W ∪ V)).card < 3)
    (maximal : ∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → Disjoint A B →
      (onePointParts F (A ∪ B)).card ≤ (onePointParts F (W ∪ V)).card) :
    0 ≤ ∑ B ∈ partsOn F (W ∪ V), partScoreEight F (W ∪ V) O B := by
  let U := W ∪ V
  let P := (partsOn F U).filter (fun B => B.card = 3)
  let R := largeCenterPairs F U
  let I := standaloneTriples F U
  let J := extendedTriples F U
  have rSub : R ⊆ O.powersetCard 2 := by
    intro B hB
    obtain ⟨part, size, _⟩ := mem_filter.mp hB
    exact mem_powersetCard.mpr ⟨sub B part, size⟩
  have pSub : P ⊆ O.powersetCard 3 := by
    intro T hT
    exact mem_powersetCard.mpr ⟨sub T (mem_filter.mp hT).1, (mem_filter.mp hT).2⟩
  have r6 : R.card ≤ 6 := (card_le_card rSub).trans_eq (by rw [card_powersetCard, o4]; decide)
  have p4 : P.card ≤ 4 := (card_le_card pSub).trans_eq (by rw [card_powersetCard, o4]; decide)
  have split : I.card + J.card = P.card := by
    simpa [P, I, J, standaloneTriples, extendedTriples, filter_filter, and_assoc] using
      card_filter_add_card_filter_not (s := P) (p := fun B => B ∈ F)
  have pUnion (B : Finset α) (hB : B ∈ R) (C : Finset α) (hC : C ∈ R)
      (joined : (B ∪ C).card = 3) : B ∪ C ∈ P :=
    mem_filter.mpr ⟨projection_closed U closed B (mem_filter.mp hB).1 C (mem_filter.mp hC).1, joined⟩
  have spread := outside_triple_bound o4 rSub pSub pUnion
  rw [part_sum_eight empty all]
  change 0 ≤ (256 : ℤ) + 20 * (onePointParts F U).card - 96 * R.card - 7 * I.card + 180 * J.card
  by_cases few : R.card ≤ 2
  · omega
  have i1 : I.card ≤ 1 := by
    by_contra! many
    obtain ⟨T, ti, T', ti', diff⟩ := one_lt_card.mp many
    obtain ⟨tp, t3, tF⟩ := mem_filter.mp ti
    obtain ⟨tp', t3', tF'⟩ := mem_filter.mp ti'
    have tSub := sub T tp
    have tSub' := sub T' tp'
    obtain ⟨B, hB, inside⟩ := some_rich_pair_inside o4 rSub (by omega) tSub tSub' t3 t3' diff
    have cr := (mem_filter.mp hB).2.2
    rcases inside with inside | inside
    · obtain ⟨Q, qF, q3, qT, _, fresh⟩ :=
        pair_swap_from_rich o4 wF vF w3 v3 dis outside tSub t3 inside cr
      exact (not_le_of_gt underThree)
        ((fresh T' tF' tSub' t3' diff).trans (maximal Q qF T tF q3 t3 qT))
    · obtain ⟨Q, qF, q3, qT, _, fresh⟩ :=
        pair_swap_from_rich o4 wF vF w3 v3 dis outside tSub' t3' inside cr
      exact (not_le_of_gt underThree)
        ((fresh T tF tSub t3 diff.symm).trans (maximal Q qF T' tF' q3 t3' qT))
  by_cases s3 : R.card = 3
  · by_cases positive : 1 ≤ J.card
    · omega
    obtain ⟨B, hB, C, hC, size⟩ := some_rich_pair_union o4 rSub (by omega)
    have hU := pUnion B hB C hC size
    have tF : B ∪ C ∈ F := by
      by_contra! hF
      have hJ : B ∪ C ∈ J := mem_filter.mpr ⟨(mem_filter.mp hU).1, size, hF⟩
      exact positive (card_pos.mpr ⟨_, hJ⟩)
    obtain ⟨Q, qF, q3, qT, two, _⟩ := pair_swap_from_rich o4 wF vF w3 v3 dis outside
      (sub _ (mem_filter.mp hU).1) size subset_union_left (mem_filter.mp hB).2.2
    have atLeastTwo : 2 ≤ (onePointParts F U).card := two.trans (maximal Q qF _ tF q3 size qT)
    omega
  by_cases s4 : R.card = 4
  · omega
  omega

private theorem labelled_halves {n : ℕ} (W V : Finset (Fin n))
    (w3 : W.card = 3) (v3 : V.card = 3) (dis : Disjoint W V) :
    ∃ e : Fin 6 ≃ ↥(W ∪ V),
      (∀ i, (e i).val ∈ W ↔ i ∈ firstHalf) ∧ (∀ i, (e i).val ∈ V ↔ i ∈ secondHalf) := by
  let eW := (W.equivFinOfCardEq w3).symm
  let eV := (V.equivFinOfCardEq v3).symm
  let split : Fin (3 + 3) ≃ Fin 3 ⊕ Fin 3 := (@finSumFinEquiv 3 3).symm
  let e : Fin 6 ≃ ↥(W ∪ V) := split.trans
    ((eW.sumCongr eV).trans (Equiv.Finset.union W V dis))
  have left (i : Fin 3) : (e (Fin.castAdd 3 i)).val = (eW i).val := by
    have index : split (Fin.castAdd 3 i) = Sum.inl i := @finSumFinEquiv_symm_apply_castAdd 3 3 i
    simp only [e, Equiv.trans_apply, index]
    rfl
  have right (i : Fin 3) : (e (Fin.natAdd 3 i)).val = (eV i).val := by
    have index : split (Fin.natAdd 3 i) = Sum.inr i := @finSumFinEquiv_symm_apply_natAdd 3 3 i
    simp only [e, Equiv.trans_apply, index]
    rfl
  refine ⟨e, ?_, ?_⟩
  · intro i
    refine @Fin.addCases 3 3 (fun j => (e j).val ∈ W ↔ j ∈ firstHalf) ?_ ?_ i
    · intro j
      rw [left]
      have mem : (eW j).val ∈ W := (eW j).property
      have index : Fin.castAdd 3 j ∈ firstHalf := by fin_cases j <;> decide +kernel
      exact ⟨fun _ => index, fun _ => mem⟩
    · intro j
      rw [right]
      have miss : (eV j).val ∉ W := fun h => disjoint_left.mp dis h (eV j).property
      have index : Fin.natAdd 3 j ∉ firstHalf := by fin_cases j <;> decide +kernel
      exact ⟨fun h => (miss h).elim, fun h => (index h).elim⟩
  · intro i
    refine @Fin.addCases 3 3 (fun j => (e j).val ∈ V ↔ j ∈ secondHalf) ?_ ?_ i
    · intro j
      rw [left]
      have miss : (eW j).val ∉ V := disjoint_left.mp dis (eW j).property
      have index : Fin.castAdd 3 j ∉ secondHalf := by fin_cases j <;> decide +kernel
      exact ⟨fun h => (miss h).elim, fun h => (index h).elim⟩
    · intro j
      rw [right]
      have mem : (eV j).val ∈ V := (eV j).property
      have index : Fin.natAdd 3 j ∈ secondHalf := by fin_cases j <;> decide +kernel
      exact ⟨fun _ => index, fun _ => mem⟩

private theorem disjoint_fiber_weight (F : Finset (Finset (Fin 10))) (W V : Finset (Fin 10)) (w : ℕ)
    (w3 : W.card = 3) (v3 : V.card = 3) (dis : Disjoint W V) (wF : W ∈ F) (vF : V ∈ F)
    (closed : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (size : ∀ A ∈ F, A.card = 0 ∨ 3 ≤ A.card)
    (lower : Finset (Fin 10) → ℤ)
    (localLower : ∀ B ∈ partsOn F (W ∪ V), ∀ G : Finset (Finset (Fin 6)),
      univ ∈ G → (B.card = 0 → firstHalf ∈ G ∧ secondHalf ∈ G) →
      (∀ A ∈ G, ∀ D ∈ G, A ∪ D ∈ G) →
      (∀ A ∈ G, A ∪ firstHalf ∈ G ∧ A ∪ secondHalf ∈ G) →
      (∀ A ∈ G, B.card + A.card = 0 ∨ 3 ≤ B.card + A.card) →
      (B ∉ F → ∅ ∉ G) →
      (G.filter (fun A => A.card = 1)).card ≤ (tripleCenters F (W ∪ V) B).card →
      lower B ≤ ∑ A ∈ G, contribution B.card w A.card) :
    let U := W ∪ V
    let O := (univ : Finset (Fin 10)) \ U
    (∑ B ∈ partsOn F U, lower B) ≤
      (w : ℤ) * (∑ i ∈ U, balance F i) + ∑ i ∈ O, balance F i := by
  classical
  let U := W ∪ V
  let O := (univ : Finset (Fin 10)) \ U
  change (∑ B ∈ partsOn F U, lower B) ≤ (w : ℤ) * (∑ i ∈ U, balance F i) + ∑ i ∈ O, balance F i
  have u6 : U.card = 6 := by rw [card_union_of_disjoint dis, w3, v3]
  have o4 : O.card = 4 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, u6]
  obtain ⟨e, first, second⟩ := labelled_halves W V w3 v3 dis
  let emb : Fin 6 ↪ Fin 10 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let trace (A : Finset (Fin 10)) : Finset (Fin 6) := univ.filter (fun i => emb i ∈ A)
  have maps (A : Finset (Fin 10)) : (trace A).map emb = A ∩ U := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2, (e i).property⟩
    · intro hx
      obtain ⟨hA, hU⟩ := mem_inter.mp hx
      let i := e.symm ⟨x, hU⟩
      have hx' : emb i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hU⟩)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hx'.symm ▸ hA⟩, hx'⟩
  have traceCard (A : Finset (Fin 10)) : (trace A).card = (A ∩ U).card := by rw [← maps A, card_map]
  have joins (A D : Finset (Fin 10)) : trace (A ∪ D) = trace A ∪ trace D := by
    ext x
    simp [trace]
  have traceW : trace W = firstHalf := by
    ext i
    simpa [trace, emb] using first i
  have traceV : trace V = secondHalf := by
    ext i
    simpa [trace, emb] using second i
  have traceU : trace U = univ := by
    ext i
    exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e i).property⟩⟩
  have trace_point (i : Fin 6) : trace {emb i} = {i} := by
    ext j
    simp [trace, emb.injective.eq_iff]
  let weighted (A : Finset (Fin 10)) : ℤ := (w : ℤ) * partialBalance U A + partialBalance O A
  have body (B : Finset (Fin 10)) (hB : B ∈ partsOn F U) :
      lower B ≤ ∑ A ∈ F.filter (fun A => A \ U = B), weighted A := by
    let fiber := F.filter (fun A => A \ U = B)
    let G := fiber.image trace
    have top : univ ∈ G := by
      obtain ⟨A, ha, outside⟩ := mem_image.mp hB
      have f : A ∪ U ∈ fiber := mem_filter.mpr ⟨closed A ha U (closed W wF V vF),
        by simp [union_sdiff_distrib, outside]⟩
      exact mem_image.mpr ⟨A ∪ U, f, by rw [joins, traceU]; simp⟩
    have base (card : B.card = 0) : firstHalf ∈ G ∧ secondHalf ∈ G := by
      have eq := card_eq_zero.mp card
      exact ⟨mem_image.mpr ⟨W, mem_filter.mpr ⟨wF, by rw [eq]; exact sdiff_eq_empty_iff_subset.mpr subset_union_left⟩, traceW⟩,
        mem_image.mpr ⟨V, mem_filter.mpr ⟨vF, by rw [eq]; exact sdiff_eq_empty_iff_subset.mpr subset_union_right⟩, traceV⟩⟩
    have closedTrace (C : Finset (Fin 6)) (hc : C ∈ G) (D : Finset (Fin 6)) (hd : D ∈ G) :
        C ∪ D ∈ G := by
      obtain ⟨A, ha, rfl⟩ := mem_image.mp hc
      obtain ⟨Q, hq, rfl⟩ := mem_image.mp hd
      have mem : A ∪ Q ∈ fiber := mem_filter.mpr ⟨closed A (mem_filter.mp ha).1 Q (mem_filter.mp hq).1,
        by rw [union_sdiff_distrib, (mem_filter.mp ha).2, (mem_filter.mp hq).2, union_idempotent]⟩
      exact mem_image.mpr ⟨_, mem, joins A Q⟩
    have joinHalf (C : Finset (Fin 6)) (hc : C ∈ G) : C ∪ firstHalf ∈ G ∧ C ∪ secondHalf ∈ G := by
      obtain ⟨A, ha, rfl⟩ := mem_image.mp hc
      have add (T : Finset (Fin 10)) (tF : T ∈ F) (tU : T ⊆ U) : trace A ∪ trace T ∈ G := by
        exact mem_image.mpr ⟨A ∪ T, mem_filter.mpr ⟨closed A (mem_filter.mp ha).1 T tF, by
          rw [union_sdiff_distrib, (mem_filter.mp ha).2, sdiff_eq_empty_iff_subset.mpr tU, union_empty]⟩,
          joins _ _⟩
      exact ⟨traceW ▸ add W wF subset_union_left, traceV ▸ add V vF subset_union_right⟩
    have total (A : Finset (Fin 10)) (ha : A ∈ fiber) : A.card = B.card + (trace A).card := by
      have h := card_sdiff_add_card_inter A U
      rwa [(mem_filter.mp ha).2, ← traceCard A, eq_comm] at h
    have valid (T : Finset (Fin 6)) (ht : T ∈ G) : B.card + T.card = 0 ∨ 3 ≤ B.card + T.card := by
      obtain ⟨A, ha, rfl⟩ := mem_image.mp ht
      exact total A ha ▸ size A (mem_filter.mp ha).1
    have unique_parts (A : Finset (Fin 10)) (ha : A ∈ fiber) :
        A = B ∪ (trace A).map emb := by
      rw [maps, ← (mem_filter.mp ha).2, sdiff_union_inter]
    have noEmpty (nf : B ∉ F) (h : ∅ ∈ G) : False := by
      obtain ⟨A, ha, zero⟩ := mem_image.mp h
      have aEq := unique_parts A ha
      rw [zero, map_empty, union_empty] at aEq
      exact nf (aEq ▸ (mem_filter.mp ha).1)
    have centerSub : G.filter (fun C => C.card = 1) ⊆ (tripleCenters F U B).image
        (fun x => trace {x}) := by
      intro C hc
      obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_filter.mp hc).2
      obtain ⟨A, ha, eq⟩ := mem_image.mp (mem_filter.mp hc).1
      have aB := unique_parts A ha
      rw [eq, map_singleton, union_singleton] at aB
      have center : emb i ∈ tripleCenters F U B := mem_filter.mpr ⟨(e i).property, aB ▸ (mem_filter.mp ha).1⟩
      exact mem_image.mpr ⟨_, center, trace_point i⟩
    have centerCount := (card_le_card centerSub).trans card_image_le
    have inj : Set.InjOn trace (↑fiber : Set (Finset (Fin 10))) := by
      intro A ha D hd eq
      rw [unique_parts A ha, unique_parts D hd, eq]
    have member_contribution (A : Finset (Fin 10)) (ha : A ∈ fiber) :
        contribution B.card w (trace A).card = weighted A := by
      have eqO : O ∩ A = B := by
        rw [← (mem_filter.mp ha).2]
        ext x
        simp [O, and_comm]
      simp only [weighted, partial_balance_formula, u6, o4, inter_comm U A, ← traceCard A,
        eqO, contribution, total A ha]
      push_cast
      ring
    change lower B ≤ ∑ A ∈ fiber, weighted A
    calc
      _ ≤ ∑ C ∈ G, contribution B.card w C.card :=
        localLower B hB G top base closedTrace joinHalf valid noEmpty centerCount
      _ = ∑ A ∈ fiber, contribution B.card w (trace A).card := sum_image inj
      _ = _ := sum_congr rfl member_contribution
  calc
    _ ≤ ∑ B ∈ partsOn F U, ∑ A ∈ F.filter (fun A => A \ U = B), weighted A := sum_le_sum body
    _ = ∑ A ∈ F, weighted A := sum_fiberwise_of_maps_to (fun A ha => mem_image_of_mem _ ha) weighted
    _ = _ := by
      simp only [weighted, sum_add_distrib, ← mul_sum]
      congr 1 <;> simp only [partialBalance, balance] <;> rw [sum_comm]

private theorem check_prefix_complete {scores : Array ℤ} {groups : List (ℕ × List ℕ)} {cap : ℕ} {target : ℤ}
    (n : ℕ) (rest : List ℕ) (state : State)
    (verified : ∀ choices : List Bool, choices.length = n →
      checkPrefixFrom scores groups cap target choices rest state = true) :
    checkFrom scores groups cap target rest state = true := by
  induction n generalizing rest state with
  | zero =>
    exact verified [] rfl
  | succ n ih =>
    cases rest with
    | nil =>
      have h := verified (false :: List.replicate n false) (by simp)
      simpa [checkPrefixFrom, checkFrom] using h
    | cons p ps =>
      by_cases low : target ≤ state.bound + extraCredit scores groups state
      · simp [checkFrom, low]
      by_cases seen : state.included.testBit p = true
      · have recursive := ih ps state (by
          intro choices len
          have h := verified (false :: choices) (by simp [len])
          simpa [checkPrefixFrom, low, seen] using h)
        simpa [checkFrom, low, seen] using recursive
      let next := grow scores state p
      have skip := ih ps (exclude scores state p) (by
        intro choices len
        have h := verified (false :: choices) (by simp [len])
        simpa [checkPrefixFrom, low, seen] using h)
      have keep : (blockedBranch cap next || checkFrom scores groups cap target ps next) = true := by
        by_cases banned : blockedBranch cap next = true
        · simp [banned]
        have checked := ih ps next (by
          intro choices len
          have h := verified (true :: choices) (by simp [len])
          simpa [checkPrefixFrom, low, seen, next, banned] using h)
        simp [checked]
      simpa [checkFrom, low, seen, next, skip] using keep

private def prefixNumber : List Bool → ℕ
  | [] => 0
  | digit :: rest => digit.toNat + 2 * prefixNumber rest

private theorem prefix_number_bound (L : List Bool) : prefixNumber L < 2 ^ L.length := by
  induction L with
  | nil => decide
  | cons b L ih =>
    cases b <;> simp [prefixNumber, pow_succ] <;> omega

private theorem prefix_bits_number (L : List Bool) :
    prefixBits (prefixNumber L) L.length = L := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    cases b
    · have h : (0 + 2 * prefixNumber L) / 2 = prefixNumber L := by omega
      simp [prefixBits, prefixNumber, h, ih, Nat.mul_mod]
    · have h : (1 + 2 * prefixNumber L) / 2 = prefixNumber L := by omega
      simp [prefixBits, prefixNumber, h, ih, Nat.add_mod, Nat.mul_mod]

private theorem check_blocks (b w cap : ℕ) (allowEmpty : Bool) (target : ℤ)
    (verified : ∀ high low : Fin 16, checkPrefix b w cap allowEmpty target
      (prefixBits (16 * high.val + low.val) 8) = true) :
    check b w cap allowEmpty target = true := by
  apply check_prefix_complete 8
  intro choices len
  let n := prefixNumber choices
  have range : n < 256 := by simpa [n, len] using prefix_number_bound choices
  let high : Fin 16 := ⟨n / 16, by omega⟩
  let low : Fin 16 := ⟨n % 16, by omega⟩
  have equal : 16 * high.val + low.val = n := by dsimp [high, low]; omega
  have bits : prefixBits n 8 = choices := by simpa [n, len] using prefix_bits_number choices
  have h := verified high low
  rw [equal, bits] at h
  exact h

private def eightMinimum : ℕ → ℤ
  | 0 => 128
  | 1 => 20
  | 2 => -96
  | 3 => -7
  | 4 => 128
  | _ => 0

private def tenMinimum : ℕ → ℤ
  | 0 => 176
  | 1 => 243
  | 2 => -108
  | 3 => -75
  | 4 => 100
  | _ => 0

private structure DisjointChecks : Prop where
  eight : ∀ b : Fin 5, check b.val 8 6 true (eightMinimum b.val) = true
  ten : ∀ b : Fin 5, check b.val 10 6 true (tenMinimum b.val) = true
  fewerCenters : check 2 8 3 true 0 = true
  extended : check 3 8 6 false 180 = true

private theorem outside_card_conditions {α : Type*} [DecidableEq α] {O B : Finset α}
    (o4 : O.card = 4) (bO : B ⊆ O) :
    B.card ≤ 4 ∧ (B = ∅ ↔ B.card = 0) ∧ (B = O ↔ B.card = 4) := by
  refine ⟨(card_le_card bO).trans_eq o4, card_eq_zero.symm, ?_⟩
  constructor
  · intro eq
    exact (congrArg Finset.card eq).trans o4
  · intro card
    exact eq_of_subset_of_card_le bO (o4.le.trans_eq card.symm)

private theorem eight_local_bound (checked : DisjointChecks) (F : Finset (Finset (Fin 10)))
    {U O B : Finset (Fin 10)} (o4 : O.card = 4) (bO : B ⊆ O)
    (G : Finset (Finset (Fin 6)))
    (top : univ ∈ G) (base : B.card = 0 → firstHalf ∈ G ∧ secondHalf ∈ G)
    (closed : ∀ A ∈ G, ∀ D ∈ G, A ∪ D ∈ G)
    (halves : ∀ A ∈ G, A ∪ firstHalf ∈ G ∧ A ∪ secondHalf ∈ G)
    (size : ∀ A ∈ G, B.card + A.card = 0 ∨ 3 ≤ B.card + A.card)
    (notEmpty : B ∉ F → ∅ ∉ G)
    (centerBound : (G.filter (fun A => A.card = 1)).card ≤ (tripleCenters F U B).card) :
    partScoreEight F U O B ≤ ∑ A ∈ G, contribution B.card 8 A.card := by
  obtain ⟨b4, zero, four⟩ := outside_card_conditions o4 bO
  have ordinary : eightMinimum B.card ≤ ∑ A ∈ G, contribution B.card 8 A.card :=
    check_fiber_sound B.card 8 6 true _ G top base closed halves size
      (fun bad => False.elim ((by decide : true ≠ false) bad)) (six_singletons G)
      (checked.eight ⟨B.card, by omega⟩)
  have shapes : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
  rcases shapes with e | e | e | e | e
  · simpa [partScoreEight, zero, four, e, eightMinimum] using ordinary
  · simpa [partScoreEight, zero, four, e, eightMinimum] using ordinary
  · by_cases ample : 4 ≤ (tripleCenters F U B).card
    · simpa [partScoreEight, zero, four, e, ample, eightMinimum] using ordinary
    have h : 0 ≤ ∑ A ∈ G, contribution B.card 8 A.card := by
      apply check_fiber_sound B.card 8 3 true _ G top base closed halves size
        (fun bad => False.elim ((by decide : true ≠ false) bad)) (by omega)
      simpa [e] using checked.fewerCenters
    simpa [partScoreEight, zero, four, e, ample] using h
  · by_cases root : B ∈ F
    · simpa [partScoreEight, zero, four, e, root, eightMinimum] using ordinary
    have h : 180 ≤ ∑ A ∈ G, contribution B.card 8 A.card := by
      apply check_fiber_sound B.card 8 6 false _ G top base closed halves size
        (fun _ => notEmpty root) (six_singletons G)
      simpa [e] using checked.extended
    simpa [partScoreEight, zero, four, e, root] using h
  · simpa [partScoreEight, zero, four, e, eightMinimum] using ordinary

private theorem ten_local_bound (checked : DisjointChecks)
    {O B : Finset (Fin 10)} (o4 : O.card = 4) (bO : B ⊆ O)
    (G : Finset (Finset (Fin 6)))
    (top : univ ∈ G) (base : B.card = 0 → firstHalf ∈ G ∧ secondHalf ∈ G)
    (closed : ∀ A ∈ G, ∀ D ∈ G, A ∪ D ∈ G)
    (halves : ∀ A ∈ G, A ∪ firstHalf ∈ G ∧ A ∪ secondHalf ∈ G)
    (size : ∀ A ∈ G, B.card + A.card = 0 ∨ 3 ≤ B.card + A.card) :
    partScoreTen O B ≤ ∑ A ∈ G, contribution B.card 10 A.card := by
  obtain ⟨b4, zero, four⟩ := outside_card_conditions o4 bO
  have ordinary : tenMinimum B.card ≤ ∑ A ∈ G, contribution B.card 10 A.card :=
    check_fiber_sound B.card 10 6 true _ G top base closed halves size
      (fun bad => False.elim ((by decide : true ≠ false) bad)) (six_singletons G)
      (checked.ten ⟨B.card, by omega⟩)
  have shapes : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
  rcases shapes with e | e | e | e | e <;>
    simpa [partScoreTen, zero, four, e, tenMinimum] using ordinary

private theorem ten_disjoint_triples (checked : DisjointChecks)
    (F : Finset (Finset (Fin 10))) (topF : univ ∈ F)
    (closed : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (size : ∀ A ∈ F, A.card = 0 ∨ 3 ≤ A.card)
    (hasPair : ∃ W ∈ F, ∃ V ∈ F, W.card = 3 ∧ V.card = 3 ∧ Disjoint W V) :
    ∃ k : Fin 10, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  classical
  let pairs := (F ×ˢ F).filter (fun x => x.1.card = 3 ∧ x.2.card = 3 ∧ Disjoint x.1 x.2)
  have pairMem (W V : Finset (Fin 10)) (wF : W ∈ F) (vF : V ∈ F)
      (w3 : W.card = 3) (v3 : V.card = 3) (dis : Disjoint W V) : (W, V) ∈ pairs :=
    mem_filter.mpr ⟨mem_product.mpr ⟨wF, vF⟩, w3, v3, dis⟩
  have nonempty : pairs.Nonempty := by
    obtain ⟨W, wF, V, vF, w3, v3, dis⟩ := hasPair
    exact ⟨(W, V), pairMem W V wF vF w3 v3 dis⟩
  let gain (x : Finset (Fin 10) × Finset (Fin 10)) := (onePointParts F (x.1 ∪ x.2)).card
  obtain ⟨⟨W, V⟩, hWV, max⟩ := exists_max_image pairs gain nonempty
  obtain ⟨both, w3, v3, dis⟩ := mem_filter.mp hWV
  obtain ⟨wF, vF⟩ := mem_product.mp both
  let U := W ∪ V
  let O := (univ : Finset (Fin 10)) \ U
  have u6 : U.card = 6 := by rw [card_union_of_disjoint dis, w3, v3]
  have o4 : O.card = 4 := by rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, u6]
  have uNonempty : U.Nonempty := card_pos.mp (by omega)
  have outside : Disjoint U O :=
    disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp hx').2 hx)
  have empty : ∅ ∈ partsOn F U :=
    mem_image.mpr ⟨W, wF, sdiff_eq_empty_iff_subset.mpr subset_union_left⟩
  have all : O ∈ partsOn F U := mem_image.mpr ⟨univ, topF, rfl⟩
  have sub (B : Finset (Fin 10)) (hB : B ∈ partsOn F U) : B ⊆ O := by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hB
    exact fun x hx => mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
  by_cases h : 3 ≤ (onePointParts F U).card
  · have lower := ten_part_score_nonneg o4 sub empty all h
    have w := disjoint_fiber_weight F W V 10 w3 v3 dis wF vF closed size (partScoreTen O) (by
      intro B hB G top base union halves valid _ _
      exact ten_local_bound checked o4 (sub B hB) G top base union halves valid)
    exact witness_of_nonnegative_weighted F U O uNonempty (by decide) (lower.trans w)
  · have better (A : Finset (Fin 10)) (aF : A ∈ F) (D : Finset (Fin 10)) (dF : D ∈ F)
        (a3 : A.card = 3) (d3 : D.card = 3) (ad : Disjoint A D) :
        (onePointParts F (A ∪ D)).card ≤ (onePointParts F U).card :=
      max (A, D) (pairMem A D aF dF a3 d3 ad)
    have small : (onePointParts F (W ∪ V)).card < 3 := lt_of_not_ge h
    have lower := eight_part_score_nonneg o4 wF vF w3 v3 dis outside sub empty all closed small better
    have w := disjoint_fiber_weight F W V 8 w3 v3 dis wF vF closed size (partScoreEight F U O) (by
      intro B hB G top base union halves valid noEmpty single
      exact eight_local_bound checked F o4 (sub B hB) G top base union halves valid noEmpty single)
    exact witness_of_nonnegative_weighted F U O uNonempty (by decide) (lower.trans w)

private def input_eight0 : SearchInput :=
  ⟨#[-52, -80, -80, -76, -80, -76, -76, -40, -80, -76, -76, -40, -76, -40, -40, 28, -80, -76, -76, -40, -76, -40, -40, 28, -76, -40, -40, 28, -40, 28, 28, 128, -80, -76, -76, -40, -76, -40, -40, 28, -76, -40, -40, 28, -40, 28, 28, 128, -76, -40, -40, 28, -40, 28, 28, 128, -40, 28, 28, 128, 28, 128, 128, 260], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [0, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52], ⟨[63, 56, 7], 9295429630892703872, 282673290876798, 0, -592⟩⟩

private theorem prepare_eight0 : prepare 0 8 true = input_eight0 := by
  decide +kernel

private def input_eight1 : SearchInput :=
  ⟨#[-101, -111, -111, -89, -111, -89, -89, -35, -111, -89, -89, -35, -89, -35, -35, 51, -111, -89, -89, -35, -89, -35, -35, 51, -89, -35, -35, 51, -35, 51, 51, 169, -111, -89, -89, -35, -89, -35, -35, 51, -89, -35, -35, 51, -35, 51, 51, 169, -89, -35, -35, 51, -35, 51, 51, 169, -35, 51, 51, 169, 51, 169, 169, 319], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 4295033111, 0, -1716⟩⟩

private theorem prepare_eight1 : prepare 1 8 true = input_eight1 := by
  decide +kernel

private def input_eight2 : SearchInput :=
  ⟨#[-146, -138, -138, -98, -138, -98, -98, -26, -138, -98, -98, -26, -98, -26, -26, 78, -138, -98, -98, -26, -98, -26, -26, 78, -98, -26, -26, 78, -26, 78, 78, 214, -138, -98, -98, -26, -98, -26, -26, 78, -98, -26, -26, 78, -26, 78, 78, 214, -98, -26, -26, 78, -26, 78, 78, 214, -26, 78, 78, 214, 78, 214, 214, 382], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 1, 0, -2436⟩⟩

private theorem prepare_eight2 : prepare 2 8 true = input_eight2 := by
  decide +kernel

private def input_eight3 : SearchInput :=
  ⟨#[-187, -161, -161, -103, -161, -103, -103, -13, -161, -103, -103, -13, -103, -13, -13, 109, -161, -103, -103, -13, -103, -13, -13, 109, -103, -13, -13, 109, -13, 109, 109, 263, -161, -103, -103, -13, -103, -13, -13, 109, -103, -13, -13, 109, -13, 109, 109, 263, -103, -13, -13, 109, -13, 109, 109, 263, -13, 109, 109, 263, 109, 263, 263, 449], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [0, 1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 0, 0, -2509⟩⟩

private theorem prepare_eight3 : prepare 3 8 true = input_eight3 := by
  decide +kernel

private def input_eight4 : SearchInput :=
  ⟨#[-224, -180, -180, -104, -180, -104, -104, 4, -180, -104, -104, 4, -104, 4, 4, 144, -180, -104, -104, 4, -104, 4, 4, 144, -104, 4, 4, 144, 4, 144, 144, 316, -180, -104, -104, 4, -104, 4, 4, 144, -104, 4, 4, 144, 4, 144, 144, 316, -104, 4, 4, 144, 4, 144, 144, 316, 4, 144, 144, 316, 144, 316, 316, 520], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24]), (39, [32, 33, 34, 36]), (47, [40]), (55, [48]), (56, []), (57, [1]), (58, [2]), (59, [3]), (60, [4]), (61, [5]), (62, [6]), (63, [])], [0, 1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48], ⟨[63], 9223372036854775808, 0, 0, -2344⟩⟩

private theorem prepare_eight4 : prepare 4 8 true = input_eight4 := by
  decide +kernel

private def input_ten0 : SearchInput :=
  ⟨#[-64, -98, -98, -92, -98, -92, -92, -46, -98, -92, -92, -46, -92, -46, -46, 40, -98, -92, -92, -46, -92, -46, -46, 40, -92, -46, -46, 40, -46, 40, 40, 166, -98, -92, -92, -46, -92, -46, -46, 40, -92, -46, -46, 40, -46, 40, 40, 166, -92, -46, -46, 40, -46, 40, 40, 166, -46, 40, 40, 166, 40, 166, 166, 332], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [0, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52], ⟨[63, 56, 7], 9295429630892703872, 282673290876798, 0, -652⟩⟩

private theorem prepare_ten0 : prepare 0 10 true = input_ten0 := by
  decide +kernel

private def input_ten1 : SearchInput :=
  ⟨#[-125, -137, -137, -109, -137, -109, -109, -41, -137, -109, -109, -41, -109, -41, -41, 67, -137, -109, -109, -41, -109, -41, -41, 67, -109, -41, -41, 67, -41, 67, 67, 215, -137, -109, -109, -41, -109, -41, -41, 67, -109, -41, -41, 67, -41, 67, 67, 215, -109, -41, -41, 67, -41, 67, 67, 215, -41, 67, 67, 215, 67, 215, 215, 403], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 4295033111, 0, -2052⟩⟩

private theorem prepare_ten1 : prepare 1 10 true = input_ten1 := by
  decide +kernel

private def input_ten2 : SearchInput :=
  ⟨#[-182, -172, -172, -122, -172, -122, -122, -32, -172, -122, -122, -32, -122, -32, -32, 98, -172, -122, -122, -32, -122, -32, -32, 98, -122, -32, -32, 98, -32, 98, 98, 268, -172, -122, -122, -32, -122, -32, -32, 98, -122, -32, -32, 98, -32, 98, 98, 268, -122, -32, -32, 98, -32, 98, 98, 268, -32, 98, 98, 268, 98, 268, 268, 478], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 1, 0, -3024⟩⟩

private theorem prepare_ten2 : prepare 2 10 true = input_ten2 := by
  decide +kernel

private def input_ten3 : SearchInput :=
  ⟨#[-235, -203, -203, -131, -203, -131, -131, -19, -203, -131, -131, -19, -131, -19, -19, 133, -203, -131, -131, -19, -131, -19, -19, 133, -131, -19, -19, 133, -19, 133, 133, 325, -203, -131, -131, -19, -131, -19, -19, 133, -131, -19, -19, 133, -19, 133, 133, 325, -131, -19, -19, 133, -19, 133, 133, 325, -19, 133, 133, 325, 133, 325, 325, 557], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [0, 1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 0, 0, -3241⟩⟩

private theorem prepare_ten3 : prepare 3 10 true = input_ten3 := by
  decide +kernel

private def input_ten4 : SearchInput :=
  ⟨#[-284, -230, -230, -136, -230, -136, -136, -2, -230, -136, -136, -2, -136, -2, -2, 172, -230, -136, -136, -2, -136, -2, -2, 172, -136, -2, -2, 172, -2, 172, 172, 386, -230, -136, -136, -2, -136, -2, -2, 172, -136, -2, -2, 172, -2, 172, 172, 386, -136, -2, -2, 172, -2, 172, 172, 386, -2, 172, 172, 386, 172, 386, 386, 640], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [0, 1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 0, 0, -3104⟩⟩

private theorem prepare_ten4 : prepare 4 10 true = input_ten4 := by
  decide +kernel

private def input_few_centers : SearchInput :=
  ⟨#[-146, -138, -138, -98, -138, -98, -98, -26, -138, -98, -98, -26, -98, -26, -26, 78, -138, -98, -98, -26, -98, -26, -26, 78, -98, -26, -26, 78, -26, 78, 78, 214, -138, -98, -98, -26, -98, -26, -26, 78, -98, -26, -26, 78, -26, 78, 78, 214, -98, -26, -26, 78, -26, 78, 78, 214, -26, 78, 78, 214, 78, 214, 214, 382], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 1, 0, -2436⟩⟩

private theorem prepare_few_centers : prepare 2 8 true = input_few_centers := by
  decide +kernel

private def input_extended_triples : SearchInput :=
  ⟨#[-187, -161, -161, -103, -161, -103, -103, -13, -161, -103, -103, -13, -103, -13, -13, 109, -161, -103, -103, -13, -103, -13, -13, 109, -103, -13, -13, 109, -13, 109, 109, 263, -161, -103, -103, -13, -103, -13, -13, 109, -103, -13, -13, 109, -13, 109, 109, 263, -103, -13, -13, 109, -13, 109, 109, 263, -13, 109, 109, 263, 109, 263, 263, 449], [(7, [0]), (15, [8, 9, 10, 12]), (23, [16, 17, 18, 20]), (31, [24, 25, 26, 28]), (39, [32, 33, 34, 36]), (47, [40, 41, 42, 44]), (55, [48, 49, 50, 52]), (56, []), (57, [1]), (58, [2]), (59, [3, 11, 19, 35]), (60, [4]), (61, [5, 13, 21, 37]), (62, [6, 14, 22, 38]), (63, [7, 56])], [1, 2, 4, 8, 16, 32, 9, 10, 12, 17, 18, 20, 3, 5, 6, 33, 34, 36, 24, 40, 48, 11, 13, 14, 19, 21, 22, 25, 26, 28, 7, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56], ⟨[63], 9223372036854775808, 1, 0, -2322⟩⟩

private theorem prepare_extended_triples : prepare 3 8 false = input_extended_triples := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000000 in
private theorem verified : DisjointChecks := by
  have certified_eight0 : check 0 8 6 true 128 = true := by
    unfold check
    rw [prepare_eight0]
    decide +kernel
  have slice_eight1_0 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 0 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_1 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 1 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_2 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 2 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_3 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 3 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_4 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 4 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_5 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 5 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_6 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 6 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_7 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 7 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_8 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 8 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_9 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 9 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_10 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 10 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_11 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 11 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_12 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 12 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_13 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 13 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_14 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 14 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have slice_eight1_15 : ∀ low : Fin 16,
      checkPrefixFrom input_eight1.scores input_eight1.groups 6 20
      (prefixBits (16 * 15 + low.val) 8) input_eight1.remaining input_eight1.state = true := by
    decide +kernel
  have certified_eight1 : check 1 8 6 true 20 = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_eight1]
    fin_cases high
    · exact slice_eight1_0
    · exact slice_eight1_1
    · exact slice_eight1_2
    · exact slice_eight1_3
    · exact slice_eight1_4
    · exact slice_eight1_5
    · exact slice_eight1_6
    · exact slice_eight1_7
    · exact slice_eight1_8
    · exact slice_eight1_9
    · exact slice_eight1_10
    · exact slice_eight1_11
    · exact slice_eight1_12
    · exact slice_eight1_13
    · exact slice_eight1_14
    · exact slice_eight1_15
  have slice_eight2_0 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 0 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_1 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 1 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_eight2_2 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 2 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_eight2_3 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 3 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_eight2_4 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 4 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_5 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 5 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_6 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 6 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_7 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 7 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_8 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 8 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_9 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 9 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_10 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 10 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_11 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 11 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_12 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 12 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_13 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 13 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_14 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 14 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have slice_eight2_15 : ∀ low : Fin 16,
      checkPrefixFrom input_eight2.scores input_eight2.groups 6 (-96)
      (prefixBits (16 * 15 + low.val) 8) input_eight2.remaining input_eight2.state = true := by
    decide +kernel
  have certified_eight2 : check 2 8 6 true (-96) = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_eight2]
    fin_cases high
    · exact slice_eight2_0
    · exact slice_eight2_1
    · exact slice_eight2_2
    · exact slice_eight2_3
    · exact slice_eight2_4
    · exact slice_eight2_5
    · exact slice_eight2_6
    · exact slice_eight2_7
    · exact slice_eight2_8
    · exact slice_eight2_9
    · exact slice_eight2_10
    · exact slice_eight2_11
    · exact slice_eight2_12
    · exact slice_eight2_13
    · exact slice_eight2_14
    · exact slice_eight2_15
  have slice_eight3_0 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 0 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_1 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 1 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_eight3_2 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 2 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_3 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 3 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_4 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 4 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_5 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 5 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_6 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 6 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_7 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 7 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_8 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 8 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_9 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 9 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_10 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 10 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_11 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 11 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_12 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 12 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_13 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 13 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_14 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 14 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have slice_eight3_15 : ∀ low : Fin 16,
      checkPrefixFrom input_eight3.scores input_eight3.groups 6 (-7)
      (prefixBits (16 * 15 + low.val) 8) input_eight3.remaining input_eight3.state = true := by
    decide +kernel
  have certified_eight3 : check 3 8 6 true (-7) = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_eight3]
    fin_cases high
    · exact slice_eight3_0
    · exact slice_eight3_1
    · exact slice_eight3_2
    · exact slice_eight3_3
    · exact slice_eight3_4
    · exact slice_eight3_5
    · exact slice_eight3_6
    · exact slice_eight3_7
    · exact slice_eight3_8
    · exact slice_eight3_9
    · exact slice_eight3_10
    · exact slice_eight3_11
    · exact slice_eight3_12
    · exact slice_eight3_13
    · exact slice_eight3_14
    · exact slice_eight3_15
  have slice_eight4_0 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 0 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_1 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 1 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_2 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 2 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_3 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 3 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_4 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 4 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_5 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 5 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_6 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 6 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_7 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 7 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_8 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 8 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_9 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 9 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_10 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 10 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_11 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 11 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_12 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 12 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_13 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 13 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_14 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 14 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have slice_eight4_15 : ∀ low : Fin 16,
      checkPrefixFrom input_eight4.scores input_eight4.groups 6 128
      (prefixBits (16 * 15 + low.val) 8) input_eight4.remaining input_eight4.state = true := by
    decide +kernel
  have certified_eight4 : check 4 8 6 true 128 = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_eight4]
    fin_cases high
    · exact slice_eight4_0
    · exact slice_eight4_1
    · exact slice_eight4_2
    · exact slice_eight4_3
    · exact slice_eight4_4
    · exact slice_eight4_5
    · exact slice_eight4_6
    · exact slice_eight4_7
    · exact slice_eight4_8
    · exact slice_eight4_9
    · exact slice_eight4_10
    · exact slice_eight4_11
    · exact slice_eight4_12
    · exact slice_eight4_13
    · exact slice_eight4_14
    · exact slice_eight4_15
  have certified_ten0 : check 0 10 6 true 176 = true := by
    unfold check
    rw [prepare_ten0]
    decide +kernel
  have slice_ten1_0 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 0 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_1 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 1 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_2 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 2 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_3 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 3 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_4 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 4 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_5 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 5 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_6 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 6 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_7 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 7 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_8 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 8 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_9 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 9 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_10 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 10 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_11 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 11 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_12 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 12 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_13 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 13 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_14 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 14 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have slice_ten1_15 : ∀ low : Fin 16,
      checkPrefixFrom input_ten1.scores input_ten1.groups 6 243
      (prefixBits (16 * 15 + low.val) 8) input_ten1.remaining input_ten1.state = true := by
    decide +kernel
  have certified_ten1 : check 1 10 6 true 243 = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_ten1]
    fin_cases high
    · exact slice_ten1_0
    · exact slice_ten1_1
    · exact slice_ten1_2
    · exact slice_ten1_3
    · exact slice_ten1_4
    · exact slice_ten1_5
    · exact slice_ten1_6
    · exact slice_ten1_7
    · exact slice_ten1_8
    · exact slice_ten1_9
    · exact slice_ten1_10
    · exact slice_ten1_11
    · exact slice_ten1_12
    · exact slice_ten1_13
    · exact slice_ten1_14
    · exact slice_ten1_15
  have slice_ten2_0 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 0 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_1 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 1 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_ten2_2 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 2 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_ten2_3 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 3 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_ten2_4 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 4 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_5 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 5 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_6 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 6 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_7 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 7 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_8 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 8 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_9 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 9 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_10 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 10 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_11 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 11 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_12 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 12 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_13 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 13 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_14 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 14 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have slice_ten2_15 : ∀ low : Fin 16,
      checkPrefixFrom input_ten2.scores input_ten2.groups 6 (-108)
      (prefixBits (16 * 15 + low.val) 8) input_ten2.remaining input_ten2.state = true := by
    decide +kernel
  have certified_ten2 : check 2 10 6 true (-108) = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_ten2]
    fin_cases high
    · exact slice_ten2_0
    · exact slice_ten2_1
    · exact slice_ten2_2
    · exact slice_ten2_3
    · exact slice_ten2_4
    · exact slice_ten2_5
    · exact slice_ten2_6
    · exact slice_ten2_7
    · exact slice_ten2_8
    · exact slice_ten2_9
    · exact slice_ten2_10
    · exact slice_ten2_11
    · exact slice_ten2_12
    · exact slice_ten2_13
    · exact slice_ten2_14
    · exact slice_ten2_15
  have slice_ten3_0 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 0 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_1 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 1 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_2 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 2 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_3 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 3 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_4 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 4 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_5 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 5 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_6 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 6 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_7 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 7 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_8 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 8 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_9 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 9 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_10 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 10 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_11 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 11 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_12 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 12 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_13 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 13 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_14 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 14 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have slice_ten3_15 : ∀ low : Fin 16,
      checkPrefixFrom input_ten3.scores input_ten3.groups 6 (-75)
      (prefixBits (16 * 15 + low.val) 8) input_ten3.remaining input_ten3.state = true := by
    decide +kernel
  have certified_ten3 : check 3 10 6 true (-75) = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_ten3]
    fin_cases high
    · exact slice_ten3_0
    · exact slice_ten3_1
    · exact slice_ten3_2
    · exact slice_ten3_3
    · exact slice_ten3_4
    · exact slice_ten3_5
    · exact slice_ten3_6
    · exact slice_ten3_7
    · exact slice_ten3_8
    · exact slice_ten3_9
    · exact slice_ten3_10
    · exact slice_ten3_11
    · exact slice_ten3_12
    · exact slice_ten3_13
    · exact slice_ten3_14
    · exact slice_ten3_15
  have slice_ten4_0 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 0 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_1 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 1 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_2 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 2 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_3 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 3 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_4 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 4 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_5 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 5 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_6 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 6 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_7 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 7 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_8 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 8 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_9 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 9 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_10 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 10 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_11 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 11 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_12 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 12 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_13 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 13 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_14 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 14 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have slice_ten4_15 : ∀ low : Fin 16,
      checkPrefixFrom input_ten4.scores input_ten4.groups 6 100
      (prefixBits (16 * 15 + low.val) 8) input_ten4.remaining input_ten4.state = true := by
    decide +kernel
  have certified_ten4 : check 4 10 6 true 100 = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_ten4]
    fin_cases high
    · exact slice_ten4_0
    · exact slice_ten4_1
    · exact slice_ten4_2
    · exact slice_ten4_3
    · exact slice_ten4_4
    · exact slice_ten4_5
    · exact slice_ten4_6
    · exact slice_ten4_7
    · exact slice_ten4_8
    · exact slice_ten4_9
    · exact slice_ten4_10
    · exact slice_ten4_11
    · exact slice_ten4_12
    · exact slice_ten4_13
    · exact slice_ten4_14
    · exact slice_ten4_15
  have slice_few_centers_0 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 0 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_1 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 1 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_2 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 2 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_3 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 3 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_4 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 4 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_5 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 5 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_6 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 6 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    decide +kernel
  have slice_few_centers_7 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 7 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    decide +kernel
  have slice_few_centers_8 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 8 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_9 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 9 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_10 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 10 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    decide +kernel
  have slice_few_centers_11 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 11 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    decide +kernel
  have slice_few_centers_12 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 12 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_few_centers_13 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 13 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    decide +kernel
  have slice_few_centers_14 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 14 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    decide +kernel
  have slice_few_centers_15 : ∀ low : Fin 16,
      checkPrefixFrom input_few_centers.scores input_few_centers.groups 3 0
      (prefixBits (16 * 15 + low.val) 8) input_few_centers.remaining input_few_centers.state = true := by
    decide +kernel
  have certified_few_centers : check 2 8 3 true 0 = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_few_centers]
    fin_cases high
    · exact slice_few_centers_0
    · exact slice_few_centers_1
    · exact slice_few_centers_2
    · exact slice_few_centers_3
    · exact slice_few_centers_4
    · exact slice_few_centers_5
    · exact slice_few_centers_6
    · exact slice_few_centers_7
    · exact slice_few_centers_8
    · exact slice_few_centers_9
    · exact slice_few_centers_10
    · exact slice_few_centers_11
    · exact slice_few_centers_12
    · exact slice_few_centers_13
    · exact slice_few_centers_14
    · exact slice_few_centers_15
  have slice_extended_triples_0 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 0 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_1 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 1 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_extended_triples_2 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 2 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    intro low
    fin_cases low <;> decide +kernel
  have slice_extended_triples_3 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 3 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_4 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 4 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_5 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 5 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_6 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 6 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_7 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 7 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_8 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 8 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_9 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 9 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_10 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 10 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_11 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 11 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_12 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 12 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_13 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 13 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_14 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 14 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have slice_extended_triples_15 : ∀ low : Fin 16,
      checkPrefixFrom input_extended_triples.scores input_extended_triples.groups 6 180
      (prefixBits (16 * 15 + low.val) 8) input_extended_triples.remaining input_extended_triples.state = true := by
    decide +kernel
  have certified_extended_triples : check 3 8 6 false 180 = true := by
    apply check_blocks
    intro high
    unfold checkPrefix
    rw [prepare_extended_triples]
    fin_cases high
    · exact slice_extended_triples_0
    · exact slice_extended_triples_1
    · exact slice_extended_triples_2
    · exact slice_extended_triples_3
    · exact slice_extended_triples_4
    · exact slice_extended_triples_5
    · exact slice_extended_triples_6
    · exact slice_extended_triples_7
    · exact slice_extended_triples_8
    · exact slice_extended_triples_9
    · exact slice_extended_triples_10
    · exact slice_extended_triples_11
    · exact slice_extended_triples_12
    · exact slice_extended_triples_13
    · exact slice_extended_triples_14
    · exact slice_extended_triples_15
  constructor
  · intro b
    fin_cases b
    · exact certified_eight0
    · exact certified_eight1
    · exact certified_eight2
    · exact certified_eight3
    · exact certified_eight4
  · intro b
    fin_cases b
    · exact certified_ten0
    · exact certified_ten1
    · exact certified_ten2
    · exact certified_ten3
    · exact certified_ten4
  · exact certified_few_centers
  · exact certified_extended_triples

end DisjointCase

/-- The family contains two disjoint triples. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 11 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ B ∈ F, B.card = 3) →
    (∃ A ∈ F, ∃ B ∈ F, A.card = 3 ∧ B.card = 3 ∧ Disjoint A B) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

/-- The triples are pairwise intersecting. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 11 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ B ∈ F, B.card = 3) →
    (∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → ¬ Disjoint A B) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R1_H2_R1.H1 := by
  intro h1 h2 n F hn cover closed noDisjoint minimum residual
  by_cases nine : n = 9
  · subst n
    obtain ⟨W, hWF, hW⟩ := residual
    apply nine_triple_by_parts F W hW hWF closed
    · intro A hA
      by_cases hne : A.Nonempty
      · have bound := minimum A hA hne
        omega
      · have zero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
        omega
    · have outside : ((univ : Finset (Fin 9)) \ W).card = 6 := by
        rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
      exact outside_family_condition F W (univ \ W) outside hWF
        (top_mem (by decide) cover closed) rfl closed
  by_cases cross : ∃ A ∈ F, ∃ B ∈ F, A.card = 3 ∧ B.card = 3 ∧ Disjoint A B
  · by_cases ten : n = 10
    · subst n
      apply DisjointCase.ten_disjoint_triples DisjointCase.verified F
        (top_mem (by decide) cover closed) closed _ cross
      intro A hA
      by_cases nonempty : A.Nonempty
      · exact Or.inr (minimum A hA nonempty)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp nonempty))
    · exact h1 n F (by omega) cover closed noDisjoint minimum residual cross
  have pairwise (A) (hA : A ∈ F) (B) (hB : B ∈ F)
      (h3A : A.card = 3) (h3B : B.card = 3) : ¬ Disjoint A B :=
    fun dis => cross ⟨A, hA, B, hB, h3A, h3B, dis⟩
  by_cases ten : n = 10
  · subst n
    obtain ⟨W, hW, w3⟩ := residual
    exact ten_triple_pairwise_intersection F W hW w3 cover closed minimum (pairwise W hW · · w3)
  exact h2 n F (by omega) cover closed noDisjoint minimum residual pairwise

end OMA.R_mo_490051_R1_H2_R1_H1_R1

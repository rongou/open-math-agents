import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

/-! The missing heavy pairs form a triangle. Its three outside intersections
require three distinct one-secants through an interior point with only two. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

private def masks : Finset ℕ := ([3, 5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36] : List ℕ).toFinset

private def mask (S : Finset (Fin 6)) : ℕ := ∑ a ∈ S, 2 ^ a.val

private theorem mask_injective : Function.Injective mask := by
  intro S T h
  ext a
  have hbit := congrArg (fun n : ℕ => n.testBit a.val) h
  change (∑ x ∈ S, (2 : ℕ) ^ x.val).testBit a.val =
    (∑ x ∈ T, (2 : ℕ) ^ x.val).testBit a.val at hbit
  rw [bitmask_testBit, bitmask_testBit] at hbit
  simpa using hbit

private def leftRow (i : Fin 3) : Fin 6 := ![3, 3, 4] i
private def rightRow (i : Fin 3) : Fin 6 := ![4, 5, 5] i
private def edge (i : Fin 3) : Finset (Fin 6) := {leftRow i, rightRow i}

private theorem rows_ne : ∀ i, leftRow i ≠ rightRow i := by decide
private theorem edge_card : ∀ i, (edge i).card = 2 := by decide
private theorem edges_distinct : ∀ i j, i ≠ j → edge i ≠ edge j := by decide
private theorem edges_intersect : ∀ i j, (edge i ∩ edge j).Nonempty := by decide

set_option maxRecDepth 10000 in
private theorem edge_missing : ∀ (S : Finset (Fin 6)) (i : Fin 3),
    mask S ∈ masks → ¬ edge i ⊆ S := by decide

private theorem card_filter_sum {α β : Type} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter fun a : α => P (.inl a)).card +
      (univ.filter fun b : β => P (.inr b)).card := by
  rw [← card_disjSum]
  congr 1
  ext x
  cases x <;> simp

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨M, _, cols, rowPairs, colPairs, five, _, _, inside, outside, maxPair, e, hpat⟩
  let Row := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Point := Fin 19 ⊕ Fin 92
  let A (p : Point) : Finset (Fin 6) := univ.filter fun a => M (.inl a) p = true
  let B (p : Point) : Finset (Fin 37) := univ.filter fun b => M (.inr (.inl b)) p = true
  let C (p : Point) : Finset (Fin 68) := univ.filter fun c => M (.inr (.inr c)) p = true
  let D (p : Fin 19) := A (.inl p)
  let double : Finset (Fin 19) := univ.filter fun p => 2 ≤ (D p).card
  have hpattern : ((double.image D).image (fun S => mask (S.map e.toEmbedding))) = masks := hpat
  have hD : Set.InjOn D (double : Set (Fin 19)) := by
    intro p hp q _ heq
    have htwo := (mem_filter.mp hp).2
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (D p).card by omega)
    have hqa : a ∈ D q := heq ▸ ha
    have hqb : b ∈ D q := heq ▸ hb
    obtain ⟨pt, _, uniq⟩ := rowPairs (.inl a) (.inl b) (fun h => hab (Sum.inl.inj h))
    have hp' := uniq (.inl p) ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
    have hq' := uniq (.inl q) ⟨(mem_filter.mp hqa).2, (mem_filter.mp hqb).2⟩
    exact Sum.inl.inj (hp'.trans hq'.symm)
  have hdouble : double.card = 12 := by
    have hcard := card_image_of_injective (double.image D)
      (mask_injective.comp (map_injective e.toEmbedding))
    change ((double.image D).image (fun S => mask (S.map e.toEmbedding))).card =
      (double.image D).card at hcard
    rw [hpattern, card_image_of_injOn hD] at hcard
    have hmasks : masks.card = 12 := by decide
    omega
  have htotal : ∑ p : Fin 19, (D p).card = 30 := by
    calc
      ∑ p : Fin 19, (D p).card =
          ∑ p : Fin 19, ∑ a : Fin 6, if M (.inl a) (.inl p) = true then 1 else 0 := by
        refine sum_congr rfl fun p _ => ?_
        simp [D, A]
      _ = ∑ a : Fin 6, ∑ p : Fin 19, if M (.inl a) (.inl p) = true then 1 else 0 := sum_comm
      _ = 30 := by
        simp [five]
  -- With 12 doubles and 30 incidences, an interior point must miss every heavy row.
  obtain ⟨p₀, hp₀⟩ : ∃ p : Fin 19, (D p).card = 0 := by
    by_contra! hn
    have hsum : (∑ p : Fin 19, (1 + if 2 ≤ (D p).card then 1 else 0)) ≤
        ∑ p : Fin 19, (D p).card := by
      refine sum_le_sum fun p _ => ?_
      have hpos := hn p
      split <;> omega
    rw [sum_add_distrib, htotal] at hsum
    have hsumDouble : (∑ p : Fin 19, if 2 ≤ (D p).card then 1 else 0) = 12 := by
      simpa [double] using hdouble
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hsumDouble] at hsum
    omega
  have hp₀C : (C (.inl p₀)).card = 2 := by
    have hB := inside p₀
    change (B (.inl p₀)).card + 2 * (D p₀).card = 9 at hB
    have hcols := cols (.inl p₀)
    rw [card_filter_sum, card_filter_sum] at hcols
    change (D p₀).card + ((B (.inl p₀)).card + (C (.inl p₀)).card) = 11 at hcols
    omega
  let normalized (p : Point) := (A p).map e.toEmbedding
  have normalized_mem (a : Fin 6) (p : Point) : a ∈ normalized p ↔
      M (.inl (e.symm a)) p = true := by
    simp [normalized, A, mem_map_equiv]
  have intersection (i : Fin 3) : ∃ q : Fin 92, edge i ⊆ normalized (.inr q) := by
    have hne : (Sum.inl (e.symm (leftRow i)) : Row) ≠ Sum.inl (e.symm (rightRow i)) :=
      fun h => rows_ne i (e.symm.injective (Sum.inl.inj h))
    obtain ⟨p, ⟨hl, hr⟩, _⟩ := rowPairs _ _ hne
    have hsub : edge i ⊆ normalized p := by
      intro a ha
      simp only [edge, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact (normalized_mem _ _).2 hl
      · exact (normalized_mem _ _).2 hr
    cases p with
    | inr q => exact ⟨q, hsub⟩
    | inl p =>
      have hc := card_le_card hsub
      rw [edge_card, show normalized (.inl p) = (D p).map e.toEmbedding from rfl, card_map] at hc
      have hm : mask (normalized (.inl p)) ∈ masks := by
        rw [← hpattern]
        exact mem_image_of_mem _ (mem_image_of_mem D (mem_filter.mpr ⟨mem_univ _, hc⟩))
      exact (edge_missing _ _ hm hsub).elim
  choose q hq using intersection
  have hout (i : Fin 3) : (B (.inr (q i))).card = 0 ∧ normalized (.inr (q i)) = edge i := by
    have htwo := card_le_card (hq i)
    rw [edge_card] at htwo
    have hcard : (normalized (.inr (q i))).card = (A (.inr (q i))).card := card_map _
    have he := outside (q i)
    change (B (.inr (q i))).card + 2 * (A (.inr (q i))).card = 4 at he
    refine ⟨by omega, (eq_of_subset_of_card_le (hq i) ?_).symm⟩
    rw [edge_card]
    omega
  have q_injective : Function.Injective q := by
    intro i j h
    by_contra hne
    apply edges_distinct i j hne
    rw [← (hout i).2, ← (hout j).2, h]
  -- Each exterior point must join p₀ by a one-secant.
  have join (i : Fin 3) : ∃ c ∈ C (.inl p₀), M (.inr (.inr c)) (.inr (q i)) = true := by
    obtain ⟨l, ⟨h₀, hq⟩, _⟩ := colPairs (.inl p₀) (.inr (q i)) (by simp)
    rcases l with a | b | c
    · have ha : a ∈ D p₀ := mem_filter.mpr ⟨mem_univ _, h₀⟩
      have := card_pos.mpr ⟨a, ha⟩
      omega
    · have hb : b ∈ B (.inr (q i)) := mem_filter.mpr ⟨mem_univ _, hq⟩
      have := card_pos.mpr ⟨b, hb⟩
      have := (hout i).1
      omega
    · exact ⟨c, mem_filter.mpr ⟨mem_univ _, h₀⟩, hq⟩
  choose c hc hjoin using join
  have c_injective : Function.Injective c := by
    intro i j heq
    by_contra hne
    obtain ⟨a, ha⟩ := edges_intersect i j
    have hai : a ∈ normalized (.inr (q i)) := (hout i).2.symm ▸ (mem_inter.mp ha).1
    have haj : a ∈ normalized (.inr (q j)) := (hout j).2.symm ▸ (mem_inter.mp ha).2
    have hqne : (Sum.inr (q i) : Point) ≠ .inr (q j) := fun h => hne (q_injective (Sum.inr.inj h))
    obtain ⟨l, _, uniq⟩ := colPairs (.inr (q i)) (.inr (q j)) hqne
    have hheavy := uniq (.inl (e.symm a)) ⟨(normalized_mem _ _).1 hai, (normalized_mem _ _).1 haj⟩
    have hone := uniq (.inr (.inr (c i))) ⟨hjoin i, heq.symm ▸ hjoin j⟩
    cases hheavy.trans hone.symm
  have hle : (univ : Finset (Fin 3)).card ≤ (C (.inl p₀)).card :=
    card_le_card_of_injOn c (fun i _ => hc i) c_injective.injOn
  simp only [card_univ, Fintype.card_fin, hp₀C] at hle
  omega

-- Credit: @MBimrose
import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H3_R1
import Mathlib

/-! Closure of step `Erdos101.erdos_101.R20.H2.R3.H3.R1.H1` from its reduction `Erdos101.erdos_101.R20.H2.R3.H3.R1.H1.R2.lean` and its 2 proved children.
The reduction body and every child proof are inlined; nothing is assumed unproved.
-/

namespace OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R2

open EuclideanGeometry
open scoped Classical

/- Count incidences with multiplicity at most four and encode each line by
its second and third points. Two distinct points determine their line. -/
def H1 : Prop :=
  ∀ (η : ℝ) (T : Finset ℝ²), NonCollinearFor 5 (T : Set ℝ²) →
    Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²) →
    (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (T.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    ∃ A : Finset (AffineSubspace ℝ ℝ²), ∃ e : AffineSubspace ℝ ℝ² → ℝ² × ℝ²,
      η / 4 * (T.card : ℝ)^2 ≤ A.card ∧ Set.InjOn e (A : Set _) ∧
      ∀ L ∈ A, (e L).1 ∈ T ∧ (e L).2 ∈ T ∧ (e L).1 0 < (e L).2 0 ∧
        L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        ∀ t : ℝ, (e L).1 0 < t → t < (e L).2 0 →
          2 ≤ (T.filter fun p => p ∈ L ∧ p 0 < t).card ∧
          2 ≤ (T.filter fun p => p ∈ L ∧ t < p 0).card

/- In an ordered graph at most n k edges have rank gap at most k.
Each remaining edge crosses at least k gaps between consecutive vertices. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ (α β : Type) (V : Finset α) (x : α → ℝ) (A : Finset β) (e : β → α × α),
      N ≤ V.card → Set.InjOn x (V : Set α) → c * (V.card : ℝ)^2 ≤ A.card →
      Set.InjOn e (A : Set β) →
      (∀ a ∈ A, (e a).1 ∈ V ∧ (e a).2 ∈ V ∧ x (e a).1 < x (e a).2) →
      ∃ t : ℝ, δ * (V.card : ℝ)^2 ≤
        (A.filter fun a => x (e a).1 < t ∧ t < x (e a).2).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1.H1 := by
  classical
  intro encode cut η hη
  obtain ⟨δ, hδ, N, bound⟩ := cut (η / 4) (by positivity)
  refine ⟨δ, hδ, N, ?_⟩
  intro T size cap sep dense
  obtain ⟨A, e, count, inj, spec⟩ := encode η T cap sep dense
  obtain ⟨t, many⟩ := bound _ _ T (fun p => p 0) A e size sep count inj
    (fun a ha => ⟨(spec a ha).1, (spec a ha).2.1, (spec a ha).2.2.1⟩)
  refine ⟨t, _, many, ?_⟩
  intro L hL
  obtain ⟨mem, left, right⟩ := Finset.mem_filter.mp hL
  exact ⟨(spec L mem).2.2.2.1, (spec L mem).2.2.2.2 t left right⟩

end OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R2

namespace ASM1
/- Count point-line incidences and encode each line by its two middle points. -/

open EuclideanGeometry
open scoped Classical

private lemma four_card {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter fun p => p ∈ L).card = 4 := by
  have he : (↑(T.filter fun p => p ∈ L) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact h.2

private lemma ordered_four {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (sep : Set.InjOn (fun p : ℝ² => p 0) (T : Set ℝ²)) :
    ∃ f : Fin 4 → ℝ², (∀ i, f i ∈ T ∧ f i ∈ L) ∧ StrictMono (fun i => f i 0) := by
  classical
  let S := T.filter fun p => p ∈ L
  let X := S.image fun p => p 0
  have size : X.card = 4 :=
    (Finset.card_image_of_injOn (sep.mono (Finset.filter_subset _ _))).trans (four_card h)
  have liftPoint (i : Fin 4) := Finset.mem_image.mp (X.orderEmbOfFin_mem size i)
  choose f hf he using liftPoint
  refine ⟨f, fun i => Finset.mem_filter.mp (hf i), ?_⟩
  intro i j hij
  change f i 0 < f j 0
  rw [he i, he j]
  exact (X.orderEmbOfFin size).strictMono hij

theorem asm_solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R2.H1 := by
  classical
  intro η T _ sep dense
  have finiteLines : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
    apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact ⟨p, hp, q, hq, he⟩
  let A := finiteLines.toFinset
  have memA {L} : L ∈ A ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) := finiteLines.mem_toFinset
  let r := fun (p : ℝ²) (L : AffineSubspace ℝ ℝ²) => p ∈ L
  have lo (p) (hp : p ∈ T) : η * T.card ≤ ((A.bipartiteAbove r p).card : ℝ) := by
    obtain ⟨B, hb, hs⟩ := dense p hp
    apply hb.trans
    exact_mod_cast Finset.card_le_card (show B ⊆ A.bipartiteAbove r p from
      fun L hL => Finset.mem_filter.mpr ⟨memA.mpr (hs L hL).2, (hs L hL).1⟩)
  have hi (L) (hL : L ∈ A) : ((T.bipartiteBelow r L).card : ℝ) ≤ 4 := by
    exact_mod_cast (four_card (memA.mp hL)).le
  have bound := Finset.card_nsmul_le_card_nsmul r lo hi
  simp only [nsmul_eq_mul] at bound
  choose f hf ho using fun (L : A) => ordered_four (memA.mp L.property) sep
  let e (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² :=
    if h : L ∈ A then (f ⟨L,h⟩ 1, f ⟨L,h⟩ 2) else (0,0)
  have span (L : A) : line[ℝ, f L 1, f L 2] = L.val := by
    have hn : f L 1 ≠ f L 2 := fun he => (ho L (show (1 : Fin 4) < 2 by decide)).ne
      (congrArg (fun p : ℝ² => p 0) he)
    obtain ⟨⟨a, _, b, _, _, hab⟩, _⟩ := memA.mp L.property
    rw [← hab]
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne
    · exact hab.symm ▸ (hf L 1).2
    · exact hab.symm ▸ (hf L 2).2
    · exact hn
  refine ⟨A, e, by nlinarith, ?_, ?_⟩
  · intro L hL M hM he
    change L ∈ A at hL
    change M ∈ A at hM
    simp only [e, dif_pos hL, dif_pos hM, Prod.mk.injEq] at he
    exact (span ⟨L,hL⟩).symm.trans ((congrArg₂ (fun p q : ℝ² => line[ℝ, p, q]) he.1 he.2).trans (span ⟨M,hM⟩))
  · intro L hL
    let l : A := ⟨L,hL⟩
    simp only [e, dif_pos hL]
    refine ⟨(hf l 1).1, (hf l 2).1, ho l (by decide : (1 : Fin 4) < 2), memA.mp hL, ?_⟩
    intro t ht hu
    have left := ho l (by decide : (0 : Fin 4) < 1)
    have right := ho l (by decide : (2 : Fin 4) < 3)
    constructor
    · apply Finset.one_lt_card.mpr
      exact ⟨f l 0, Finset.mem_filter.mpr ⟨(hf l 0).1, (hf l 0).2, left.trans ht⟩,
        f l 1, Finset.mem_filter.mpr ⟨(hf l 1).1, (hf l 1).2, ht⟩,
        fun he => left.ne (congrArg (fun p : ℝ² => p 0) he)⟩
    · apply Finset.one_lt_card.mpr
      exact ⟨f l 2, Finset.mem_filter.mpr ⟨(hf l 2).1, (hf l 2).2, hu⟩,
        f l 3, Finset.mem_filter.mpr ⟨(hf l 3).1, (hf l 3).2, hu.trans right⟩,
        fun he => right.ne (congrArg (fun p : ℝ² => p 0) he)⟩
end ASM1

namespace ASM2
open Finset

private lemma ordered_pairs {β : Type} (B : Finset β) (y : β → ℝ)
    (hy : Set.InjOn y (B : Set β)) :
    B.card ^ 2 ≤ B.card + 2 * ∑ a ∈ B, (B.filter fun b => y b < y a).card := by
  classical
  let w (a b : β) : ℕ := if y b < y a then 1 else 0
  have per (a) (ha : a ∈ B) (b) (hb : b ∈ B) :
      1 ≤ (if a = b then 1 else 0) + w a b + w b a := by
    rcases lt_trichotomy (y a) (y b) with h | h | h
    · simp [w, h, h.asymm]
    · simp [hy ha hb h, w]
    · simp [w, h, h.asymm]
  have bound := sum_le_sum fun a ha => sum_le_sum fun b hb => per a ha b hb
  simp only [sum_add_distrib] at bound
  rw [sum_comm (f := fun a b => w b a)] at bound
  simpa [w, sum_boole, sq, two_mul, add_assoc] using bound

theorem asm_solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R2.H2 := by
  classical
  intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / c)
  refine ⟨c ^ 2 / 4, by positivity, N, ?_⟩
  intro α β V x A e hn hx hd he hs
  let B (u : α) := A.filter fun a => (e a).1 = u
  let C (t : ℝ) := A.filter fun a => x (e a).1 < t ∧ t < x (e a).2
  let W (a : β) := V.filter fun v => x (e a).1 < x v ∧ x v < x (e a).2
  have maps : (A : Set β).MapsTo (fun a => (e a).1) V := fun a ha => (hs a ha).1
  have total : A.card = ∑ u ∈ V, (B u).card := card_eq_sum_card_fiberwise maps
  have inj (u) : Set.InjOn (fun a => x (e a).2) (B u : Set β) := by
    intro a ha b hb hab
    obtain ⟨ha, hua⟩ := mem_filter.mp ha
    obtain ⟨hb, hub⟩ := mem_filter.mp hb
    exact he ha hb (Prod.ext (hua.trans hub.symm) (hx (hs a ha).2.1 (hs b hb).2.1 hab))
  have localBound (u) : (B u).card ^ 2 ≤ (B u).card + 2 * ∑ a ∈ B u, (W a).card := by
    apply (ordered_pairs (B u) _ (inj u)).trans
    gcongr with a ha
    apply card_le_card_of_injOn (fun b => (e b).2)
    · intro b hb
      obtain ⟨hbu, hlt⟩ := mem_filter.mp hb
      obtain ⟨hbA, hleft⟩ := mem_filter.mp hbu
      apply mem_filter.mpr
      exact ⟨(hs b hbA).2.1, by rw [(mem_filter.mp ha).2, ← hleft]; exact (hs b hbA).2.2, hlt⟩
    · intro b hb d hd' eq
      exact inj u (mem_filter.mp hb).1 (mem_filter.mp hd').1 (congrArg x eq)
  have swap : ∑ a ∈ A, (W a).card = ∑ v ∈ V, (C (x v)).card := by
    simp only [W, C, card_filter]
    rw [sum_comm]
  have bound := sum_le_sum (s := V) fun u _ => localBound u
  simp only [sum_add_distrib, ← mul_sum] at bound
  rw [← total, show (∑ u ∈ V, ∑ a ∈ B u, (W a).card) = ∑ a ∈ A, (W a).card from
    sum_fiberwise_of_maps_to maps _, swap] at bound
  have cs : A.card ^ 2 ≤ V.card * ∑ u ∈ V, (B u).card ^ 2 := by
    rw [total]
    exact sq_sum_le_card_mul_sum_sq
  have allBound := cs.trans (Nat.mul_le_mul_left V.card bound)
  have realBound : (A.card : ℝ)^2 ≤ V.card * (A.card + 2 * ∑ v ∈ V, ((C (x v)).card : ℝ)) := by
    exact_mod_cast allBound
  by_contra! fail
  have small : (∑ v ∈ V, ((C (x v)).card : ℝ)) ≤ V.card * (c ^ 2 / 4 * (V.card : ℝ)^2) := by
    simpa using sum_le_sum (s := V) fun v _ => (fail (x v)).le
  have hn' : 2 / c < (V.card : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hcn := (div_lt_iff₀ hc).mp hn'
  have vn : 0 < (V.card : ℝ) := lt_trans (by positivity : 0 < 2 / c) hn'
  have big : 2 * (V.card : ℝ) < A.card := by nlinarith [mul_lt_mul_of_pos_right hcn vn]
  have posA : 0 < (A.card : ℝ) := by linarith
  have sqd := mul_self_le_mul_self (by positivity : 0 ≤ c * (V.card : ℝ)^2) hd
  nlinarith [mul_le_mul_of_nonneg_left small vn.le, mul_lt_mul_of_pos_right big posA]
end ASM2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1.H1 :=
  OMA.R_Erdos101_erdos_101_R20_H2_R3_H3_R1_H1_R2.main ASM1.asm_solution ASM2.asm_solution

import OMAStatements.S_oeis_a328151
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a328151

open OMA.S_oeis_a328151 Finset

open Classical in
private lemma ordered_eq (m : ℕ) :
    numOrderedPosSumTwoSq m =
      2 * numDistinctPosSumTwoSq m + if ∃ c : ℕ, 1 ≤ c ∧ m = 2 * c ^ 2 then 1 else 0 := by
  unfold numOrderedPosSumTwoSq numDistinctPosSumTwoSq
  set B := Icc 1 m ×ˢ Icc 1 m
  set Slt := B.filter fun p => p.1 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m
  set Sgt := B.filter fun p => p.2 < p.1 ∧ p.1 ^ 2 + p.2 ^ 2 = m
  set Seq := B.filter fun p => p.1 = p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = m
  have hd1 : Disjoint Slt Sgt := disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [disjoint_left]; intro p h1 h2
    simp only [mem_union, Slt, Sgt, Seq, mem_filter] at h1 h2; rcases h1 with h1 | h1 <;> omega
  have hu : B.filter (fun p => p.1 ^ 2 + p.2 ^ 2 = m) = (Slt ∪ Sgt) ∪ Seq := by
    ext p; simp only [mem_union, Slt, Sgt, Seq, mem_filter]
    exact ⟨fun ⟨hp, hsq⟩ => by rcases lt_trichotomy p.1 p.2 with h | h | h <;> tauto, by tauto⟩
  have hgt : Sgt.card = Slt.card :=
    card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [Sgt, Slt, B, mem_filter, mem_product, mem_Icc] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by linarith⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq => ⟨(q.2, q.1), by simp only [Sgt, Slt, B, mem_filter, mem_product, mem_Icc] at hq ⊢; exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1, by linarith⟩, rfl⟩)
  have heq : Seq.card = if ∃ c : ℕ, 1 ≤ c ∧ m = 2 * c ^ 2 then 1 else 0 := by
    split_ifs with hex
    · rcases hex with ⟨c, hc1, rfl⟩
      have : Seq = {(c, c)} := by
        ext ⟨x, y⟩; simp only [Seq, B, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, hxy, hsq⟩ => ⟨by nlinarith, by nlinarith⟩,
          fun ⟨hx, hy⟩ => ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, by omega, by rw [hx, hy]; ring⟩⟩
      rw [this, card_singleton]
    · exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun ⟨x, y⟩ hp => by
        simp only [Seq, B, mem_filter, mem_product, mem_Icc] at hp
        exact hex ⟨x, hp.1.1.1, by rcases hp with ⟨_, rfl, hsq⟩; linarith⟩)
  rw [hu, card_union_of_disjoint hd2, card_union_of_disjoint hd1, hgt, heq]; ring

private lemma distinct_two_mul_sq (c : ℕ) :
    numDistinctPosSumTwoSq (2 * c ^ 2) = numDistinctPosSumTwoSq (c ^ 2) := by
  symm; unfold numDistinctPosSumTwoSq
  refine card_bij (fun p _ => (p.2 - p.1, p.2 + p.1)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hq
    simp only [mem_filter, mem_product, mem_Icc] at hq ⊢
    rcases hq with ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, hab, hsq⟩
    have hsq2 : (b - a) ^ 2 + (b + a) ^ 2 = 2 * c ^ 2 := by zify [hab.le] at hsq ⊢; linarith
    exact ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, by omega, hsq2⟩
  · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    simp only [mem_filter] at h1 h2; simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) (by omega)
  · intro ⟨x, y⟩ hp
    simp only [mem_filter, mem_product, mem_Icc] at hp
    rcases hp with ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hxy, hsq⟩
    have hsq_mod : ∀ z : ℕ, z ^ 2 % 2 = z % 2 := fun z => by
      rcases Nat.mod_two_eq_zero_or_one z with h | h <;> simp [pow_two, Nat.mul_mod, h]
    have hpar : x % 2 = y % 2 := by have := congrArg (· % 2) hsq; rw [Nat.add_mod, hsq_mod, hsq_mod] at this; omega
    have hsum : ((y - x) / 2) ^ 2 + ((y + x) / 2) ^ 2 = c ^ 2 := by
      have h4 : (2 * ((y - x) / 2)) ^ 2 + (2 * ((y + x) / 2)) ^ 2 = 4 * c ^ 2 := by
        rw [show 2 * ((y - x) / 2) = y - x by omega, show 2 * ((y + x) / 2) = y + x by omega]
        zify [hxy.le] at hsq ⊢; linarith
      nlinarith
    refine ⟨((y - x) / 2, (y + x) / 2), ?_, Prod.ext (by omega) (by omega)⟩
    simp only [mem_filter, mem_product, mem_Icc]
    exact ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, by omega, hsum⟩

open Classical in
theorem main_proof : type_of% @OMA.S_oeis_a328151.main := by
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · unfold A328151 A093195
    set S := { m : ℕ | numOrderedPosSumTwoSq m = 2 * k }
    set T := { m : ℕ | 1 ≤ m ∧ numDistinctPosSumTwoSq m = k }
    have hsub : S ⊆ T := fun m hm => by
      have hf := ordered_eq m; rw [show numOrderedPosSumTwoSq m = 2 * k from hm] at hf
      split_ifs at hf with hex
      · omega
      · refine ⟨?_, by omega⟩
        by_contra h0; obtain rfl : m = 0 := by omega
        have : numDistinctPosSumTwoSq 0 = 0 := by simp [numDistinctPosSumTwoSq]
        omega
    by_cases hT : T.Nonempty
    · have hm0 := Nat.sInf_mem hT
      have hnd : ¬ ∃ c : ℕ, 1 ≤ c ∧ sInf T = 2 * c ^ 2 := by
        rintro ⟨c, hc1, hmc⟩
        have : sInf T ≤ c ^ 2 := Nat.sInf_le ⟨by nlinarith, by rw [← distinct_two_mul_sq, ← hmc]; exact hm0.2⟩
        nlinarith
      have hmem : sInf T ∈ S := by
        show numOrderedPosSumTwoSq (sInf T) = 2 * k
        rw [ordered_eq, if_neg hnd, hm0.2, add_zero]
      exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun m hm => Nat.sInf_le (hsub hm))
    · have hTe : T = ∅ := Set.not_nonempty_iff_eq_empty.mp hT
      have hSe : S = ∅ := Set.subset_empty_iff.mp (hTe ▸ hsub)
      rw [hSe, hTe]
  · unfold A328151 A006339
    set S := { m : ℕ | numOrderedPosSumTwoSq m = 2 * k + 1 }
    set C := { c : ℕ | 1 ≤ c ∧ numDistinctPosSumTwoSq (c ^ 2) = k }
    have hS : S = (fun c => 2 * c ^ 2) '' C := by
      ext m; simp only [S, C, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · intro hm
        have hf := ordered_eq m; rw [hm] at hf
        split_ifs at hf with hex
        · rcases hex with ⟨c, hc1, rfl⟩
          exact ⟨c, ⟨hc1, by rw [← distinct_two_mul_sq]; omega⟩, rfl⟩
        · omega
      · rintro ⟨c, ⟨hc1, hdk⟩, rfl⟩
        rw [ordered_eq, if_pos ⟨c, hc1, rfl⟩, distinct_two_mul_sq, hdk]
    by_cases hC : C.Nonempty
    · have hmem : 2 * (sInf C) ^ 2 ∈ S := hS ▸ ⟨sInf C, Nat.sInf_mem hC, rfl⟩
      refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun m hm => ?_)
      rcases hS ▸ hm with ⟨c, hc, rfl⟩
      have := Nat.sInf_le hc; nlinarith
    · have hCe : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hC
      rw [hS, hCe, Set.image_empty]; simp

end OMA.P_oeis_a328151

theorem OMA.solution : type_of% @OMA.S_oeis_a328151.main := OMA.P_oeis_a328151.main_proof

import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R2
import Mathlib

namespace OMA.RatioFin

lemma tele (M : ℕ) (T : Finset ℕ) :
    (∀ p ∈ T, M + 1 ≤ p) → (M + 1) * ∏ p ∈ T, (1 + p) ≤ (M + 1 + T.card) * ∏ p ∈ T, p := by
  induction T using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hmax ih =>
    intro h
    have hnot : a ∉ s := fun hm => lt_irrefl a (hmax a hm)
    have ih' := ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    have hsub : s ⊆ Finset.Ico (M + 1) a := by
      intro p hp
      exact Finset.mem_Ico.mpr ⟨h p (Finset.mem_insert_of_mem hp), hmax p hp⟩
    have hcard : s.card ≤ a - (M + 1) := by
      have := Finset.card_le_card hsub
      simpa using this
    have ha : M + 1 ≤ a := h a (Finset.mem_insert_self a s)
    have hle : M + 1 + s.card ≤ a := by omega
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
    calc (M + 1) * ((1 + a) * ∏ p ∈ s, (1 + p))
        = (1 + a) * ((M + 1) * ∏ p ∈ s, (1 + p)) := by ring
      _ ≤ (1 + a) * ((M + 1 + s.card) * ∏ p ∈ s, p) := Nat.mul_le_mul_left _ ih'
      _ = ((1 + a) * (M + 1 + s.card)) * ∏ p ∈ s, p := by ring
      _ ≤ ((M + 1 + (s.card + 1)) * a) * ∏ p ∈ s, p := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (M + 1 + (s.card + 1)) * (a * ∏ p ∈ s, p) := by ring

lemma small_elt (A B K a : ℕ) (T : Finset ℕ) (hA : 0 < A) (hT : T.card ≤ K)
    (hpos : ∀ p ∈ T, 0 < p) (ha : 2 * A ≤ 2 ^ a)
    (heq : (1 + 2 ^ a) * A * (∏ p ∈ T, (1 + p)) = 2 ^ a * B * ∏ p ∈ T, p) :
    ∃ p ∈ T, p ≤ 4 * K * A := by
  by_contra hcon
  push Not at hcon
  have ht := tele (4 * K * A) T (fun p hp => hcon p hp)
  have hY : 0 < ∏ p ∈ T, p := Finset.prod_pos hpos
  have hYX : ∏ p ∈ T, p ≤ ∏ p ∈ T, (1 + p) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => by omega)
  generalize (∏ p ∈ T, (1 + p)) = X at *
  generalize (∏ p ∈ T, p) = Y at *
  generalize 2 ^ a = P at *
  have hX : 0 < X := lt_of_lt_of_le hY hYX
  rcases Nat.lt_or_ge A B with hAB | hBA
  · -- B ≥ A + 1
    have h1 : (4 * K * A + 1) * (P * B * Y) ≤ (1 + P) * A * ((4 * K * A + 1 + K) * Y) := by
      calc (4 * K * A + 1) * (P * B * Y) = (1 + P) * A * ((4 * K * A + 1) * X) := by
            rw [← heq]; ring
        _ ≤ (1 + P) * A * ((4 * K * A + 1 + T.card) * Y) := Nat.mul_le_mul_left _ ht
        _ ≤ (1 + P) * A * ((4 * K * A + 1 + K) * Y) := by
            apply Nat.mul_le_mul_left
            apply Nat.mul_le_mul_right
            omega
    have h2 : (4 * K * A + 1) * (P * B) ≤ (1 + P) * A * (4 * K * A + 1 + K) := by
      apply Nat.le_of_mul_le_mul_right _ hY
      calc (4 * K * A + 1) * (P * B) * Y = (4 * K * A + 1) * (P * B * Y) := by ring
        _ ≤ (1 + P) * A * ((4 * K * A + 1 + K) * Y) := h1
        _ = (1 + P) * A * (4 * K * A + 1 + K) * Y := by ring
    have h3 : (4 * K * A + 1) * (P * (A + 1)) ≤ (4 * K * A + 1) * (P * B) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAB)
    have h4 : (4 * K * A + 1) * (P * (A + 1)) ≤ (1 + P) * A * (4 * K * A + 1 + K) := h3.trans h2
    have hKA : 0 ≤ K * A := Nat.zero_le _
    have hKAP : K * A * (2 * A) ≤ K * A * P := Nat.mul_le_mul_left _ ha
    nlinarith
  · have h1 : P * B * Y ≤ P * A * X := Nat.mul_le_mul (Nat.mul_le_mul_left _ hBA) hYX
    have h2 : 0 < A * X := Nat.mul_pos hA hX
    nlinarith

lemma ratio_finite : ∀ (K A B : ℕ), 0 < A → 0 < B →
    {a : ℕ | ∃ T : Finset ℕ, T.card ≤ K ∧ (∀ p ∈ T, 0 < p) ∧
      (1 + 2^a) * A * (∏ p ∈ T, (1+p)) = 2^a * B * ∏ p ∈ T, p}.Finite := by
  intro K
  induction K with
  | zero =>
    intro A B hA _
    apply (Set.finite_Iio (2 * A)).subset
    rintro a ⟨T, hT, hpos, heq⟩
    by_contra hlt
    have hge : 2 * A ≤ a := not_lt.mp hlt
    have h2 : 2 * A ≤ 2 ^ a := hge.trans (Nat.lt_two_pow_self).le
    obtain ⟨p, hp, -⟩ := small_elt A B 0 a T hA hT hpos h2 heq
    have : T = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hT)
    simp [this] at hp
  | succ K ih =>
    intro A B hA hB
    have hfin : (Set.Iio (2 * A) ∪ ⋃ p ∈ ((Finset.Icc 1 (4 * (K + 1) * A) : Finset ℕ) : Set ℕ),
        {a : ℕ | ∃ T : Finset ℕ, T.card ≤ K ∧ (∀ q ∈ T, 0 < q) ∧
          (1 + 2^a) * (A * (1 + p)) * (∏ q ∈ T, (1+q)) = 2^a * (B * p) * ∏ q ∈ T, q}).Finite := by
      apply (Set.finite_Iio (2 * A)).union
      apply Set.Finite.biUnion (Finset.finite_toSet _)
      intro p hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_coe.mp hp)).1
      exact ih (A * (1 + p)) (B * p) (by positivity) (Nat.mul_pos hB hp1)
    apply hfin.subset
    rintro a ⟨T, hT, hpos, heq⟩
    by_cases hlt : a < 2 * A
    · exact Or.inl hlt
    · right
      have hge : 2 * A ≤ a := not_lt.mp hlt
      have h2 : 2 * A ≤ 2 ^ a := hge.trans (Nat.lt_two_pow_self).le
      obtain ⟨p, hp, hple⟩ := small_elt A B (K + 1) a T hA hT hpos h2 heq
      refine Set.mem_biUnion (x := p) (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos p hp, hple⟩)) ?_
      refine ⟨T.erase p, ?_, fun q hq => hpos q (Finset.mem_of_mem_erase hq), ?_⟩
      · rw [Finset.card_erase_of_mem hp]; omega
      · rw [← Finset.mul_prod_erase T (fun q => 1 + q) hp, ← Finset.mul_prod_erase T (fun q => q) hp] at heq
        calc (1 + 2 ^ a) * (A * (1 + p)) * ∏ q ∈ T.erase p, (1 + q)
            = (1 + 2 ^ a) * A * ((1 + p) * ∏ q ∈ T.erase p, (1 + q)) := by ring
          _ = 2 ^ a * B * (p * ∏ q ∈ T.erase p, q) := heq
          _ = 2 ^ a * (B * p) * ∏ q ∈ T.erase p, q := by ring

end OMA.RatioFin

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R2_H2_R2.H3 :=
  fun A B K hA hB => OMA.RatioFin.ratio_finite K A B hA hB

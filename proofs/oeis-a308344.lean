import OMAStatements.S_oeis_a308344

open OMA.S_oeis_a308344

namespace OMA.P_oeis_a308344

lemma mod6 {x : ℕ} (hx : x.Prime) (hx2 : (x + 2).Prime) (h3 : 3 < x) : x % 6 = 5 := by
  have d := hx.two_le
  have a : x % 2 = 1 := by
    by_contra hc
    rcases hx.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  have b : x % 3 ≠ 0 := by
    intro hc
    rcases hx.eq_one_or_self_of_dvd 3 (by omega) with h' | h' <;> omega
  have c : x % 3 ≠ 1 := by
    intro hc
    have h3d : 3 ∣ x + 2 := by omega
    rcases hx2.eq_one_or_self_of_dvd 3 h3d with h' | h' <;> omega
  omega

lemma nth0 : Nat.nth IsLesserTwinPrime 0 = 3 := by
  have h3 : IsLesserTwinPrime 3 := by unfold IsLesserTwinPrime; norm_num
  rw [Nat.nth_zero]
  apply le_antisymm (Nat.sInf_le h3)
  have hm : IsLesserTwinPrime (sInf (Set.ofPred IsLesserTwinPrime)) := by
    have := Nat.sInf_mem (s := Set.ofPred IsLesserTwinPrime) ⟨3, h3⟩
    exact this
  by_contra hlt
  rw [not_le] at hlt
  interval_cases h : sInf (Set.ofPred IsLesserTwinPrime) <;>
    (unfold IsLesserTwinPrime at hm; norm_num at hm)

lemma key (n : ℕ) :
    Nat.nth IsLesserTwinPrime (n + 1) = 6 * Nat.nth IsTwinRank n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [Nat.nth_eq_sInf IsLesserTwinPrime (n + 1), Nat.nth_eq_sInf IsTwinRank n]
  have hS : {x | IsLesserTwinPrime x ∧ ∀ k < n + 1, Nat.nth IsLesserTwinPrime k < x} =
      (fun m => 6 * m - 1) '' {m | IsTwinRank m ∧ ∀ k < n, Nat.nth IsTwinRank k < m} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨hp, hp2⟩, h⟩
      have h0 := h 0 (by omega)
      rw [nth0] at h0
      have h6 := mod6 hp hp2 h0
      refine ⟨(x + 1) / 6, ⟨⟨by omega, ?_, ?_⟩, fun k hk => ?_⟩, by omega⟩
      · have : 6 * ((x + 1) / 6) - 1 = x := by omega
        rw [this]; exact hp
      · have : 6 * ((x + 1) / 6) + 1 = x + 2 := by omega
        rw [this]; exact hp2
      · have := h (k + 1) (by omega)
        rw [ih k hk] at this
        omega
    · rintro ⟨m, ⟨⟨hm1, hp, hp2⟩, h⟩, rfl⟩
      refine ⟨⟨hp, ?_⟩, fun k hk => ?_⟩
      · have : 6 * m - 1 + 2 = 6 * m + 1 := by omega
        rw [this]; exact hp2
      · rcases k with _ | k
        · rw [nth0]; omega
        · rw [ih k (by omega)]
          have := h k (by omega)
          omega
  rw [hS]
  rcases Set.eq_empty_or_nonempty {m | IsTwinRank m ∧ ∀ k < n, Nat.nth IsTwinRank k < m} with
    he | hne
  · rw [he]; simp
  · rw [← Monotone.map_csInf (fun a b hab => by omega) hne]

end OMA.P_oeis_a308344

theorem OMA.solution : type_of% @OMA.S_oeis_a308344.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold A001359 A002822 A000326
  simp only [Nat.add_sub_cancel]
  rw [OMA.P_oeis_a308344.key k]
  rcases Nat.eq_zero_or_pos (Nat.nth IsTwinRank k) with h | h
  · rw [h]; norm_num
  · obtain ⟨t, ht⟩ : ∃ t, Nat.nth IsTwinRank k = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [ht]
    have e1 : 6 * (t + 1) - 1 = 6 * t + 5 := by omega
    have e2 : 3 * (t + 1) - 1 = 3 * t + 2 := by omega
    rw [e1, e2]
    have e3 : (6 * t + 5) ^ 2 - 1 = 12 * ((t + 1) * (3 * t + 2)) := by
      have : (6 * t + 5) ^ 2 = 12 * ((t + 1) * (3 * t + 2)) + 1 := by ring
      omega
    rw [e3, show (24 : ℕ) = 12 * 2 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num)]

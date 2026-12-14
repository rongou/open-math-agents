import OMAReductions.R_oeis_a257313_R1_H1_R1
import Mathlib

-- Problem: step H1 of reduction oeis-a257313.R1
-- Credit: @hiromarukai-maker

namespace H1Work
open OMA.S_oeis_a257313

lemma next_mem (l : List ℕ) {x : ℕ} (hl : l.getLastD 1 = x) (ho : Odd x) (h1 : 1 < x) :
    (∃ p : ℕ, p.Prime ∧ next l = p + 8) ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) x := by
  have hq : x.minFac.Prime := Nat.minFac_prime (by omega)
  have hq2 : x.minFac ≠ 2 := by
    intro h
    have hd := Nat.minFac_dvd x
    rw [h] at hd
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hd)
  have : NeZero x.minFac := ⟨hq.ne_zero⟩
  have hc : Nat.Coprime 8 x.minFac :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have hu : IsUnit (-8 : ZMod x.minFac) := by
    have := (ZMod.isUnit_iff_coprime 8 x.minFac).2 hc
    exact (by exact_mod_cast this : IsUnit (8 : ZMod x.minFac)).neg
  obtain ⟨p, ⟨hp, he⟩, hgt⟩ := (Nat.infinite_setOfPred_prime_and_eq_mod hu).exists_gt l.sum
  have hd : x.minFac ∣ p + 8 := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [he]; ring
  have hne : {m : ℕ | (∃ p : ℕ, p.Prime ∧ m = p + 8) ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 1)}.Nonempty := by
    refine ⟨p + 8, ⟨p, hp, rfl⟩, ?_, ?_⟩
    · intro hm
      have := List.single_le_sum (by simp) _ hm
      omega
    · rw [hl]
      exact lt_of_lt_of_le hq.one_lt
        (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd (Nat.minFac_dvd x)))
  have := Nat.sInf_mem hne
  rw [← hl]
  exact this

lemma inv : ∀ k, (L k).length = k + 2 ∧ Odd ((L k).getLastD 1) ∧ 1 < (L k).getLastD 1 ∧ (L k).Nodup ∧
    10 ∈ L k ∧ ∀ y ∈ L k, ∃ p : ℕ, p.Prime ∧ y = p + 8 := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [L], by simp [L]; decide, by simp [L], by simp [L], by simp [L], ?_⟩
    intro y hy
    simp [L] at hy
    rcases hy with rfl | rfl
    · exact ⟨2, by norm_num, rfl⟩
    · exact ⟨3, by norm_num, rfl⟩
  | succ k ih =>
    obtain ⟨hlen, ho, h1, hnd, h10, hall⟩ := ih
    obtain ⟨⟨p, hp, e⟩, hnot, -⟩ := next_mem (L k) rfl ho h1
    have hlast : (L (k + 1)).getLastD 1 = next (L k) := by simp [L]
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hnot (e ▸ h10)
    refine ⟨by simp [L, hlen], ?_, ?_, ?_, by simp [L, h10], ?_⟩
    · rw [hlast, e]
      exact (hp.odd_of_ne_two hp2).add_even (by decide)
    · rw [hlast, e]; omega
    · simp only [L]
      rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro u hu v hv
      simp at hv
      rintro rfl
      exact hnot (hv ▸ hu)
    · intro y hy
      simp only [L, List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hall y hy
      · exact ⟨p, hp, e⟩

lemma stable {i j k : ℕ} (hjk : j ≤ k) (hi : i < j + 2) : (L k).getD i 0 = (L j).getD i 0 := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [← ih]
    simp only [L]
    exact List.getD_append _ _ _ _ (by rw [(inv k).1]; omega)

lemma a_eq {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 2) : a n = (L k).getD (n - 1) 0 := by
  rcases le_total n k with h | h
  · exact (stable h (by omega)).symm
  · exact stable h (by omega)

lemma a_next (k : ℕ) : a (k + 3) = next (L k) := by
  rw [a_eq (k := k + 1) (by omega) (by omega)]
  simp only [L]
  rw [List.getD_append_right _ _ _ _ (by rw [(inv k).1]; omega)]
  simp [(inv k).1]

lemma a_last (k : ℕ) : (L k).getLastD 1 = a (k + 2) := by
  cases k with
  | zero => simp [a, L]
  | succ k => rw [a_next]; simp [L]

lemma mem {k y : ℕ} (hy : y ∈ L k) : ∃ n ≥ 1, a n = y := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hy
  have hi' := hi
  rw [(inv k).1] at hi'
  refine ⟨i + 1, by omega, ?_⟩
  rw [a_eq (k := k) (by omega) (by omega)]
  show (L k).getD i 0 = y
  rw [List.getD_eq_getElem _ _ hi]
  exact e

lemma a_mem {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k + 2) : a n ∈ L k := by
  have hl : n - 1 < (L k).length := by rw [(inv k).1]; omega
  rw [a_eq hn hk, List.getD_eq_getElem _ _ hl]
  exact List.getElem_mem hl

end H1Work

open OMA.S_oeis_a257313 H1Work in
theorem L10Leaf.rootMain : OMA.R_oeis_a257313_R1.H1 := by
  refine ⟨fun n hn => (inv n).2.2.2.2.2 _ (a_mem hn (by omega)), ?_, ?_⟩
  · intro m hm n hn h
    have hm' : 1 ≤ m := hm
    have hn' : 1 ≤ n := hn
    have hlm : m - 1 < (L (m + n)).length := by rw [(inv _).1]; omega
    have hln : n - 1 < (L (m + n)).length := by rw [(inv _).1]; omega
    rw [a_eq (k := m + n) hm' (by omega), a_eq (k := m + n) hn' (by omega),
      List.getD_eq_getElem _ _ hlm, List.getD_eq_getElem _ _ hln] at h
    have := ((inv (m + n)).2.2.2.1.getElem_inj_iff).1 h
    omega
  · intro n hn p hp hg hno
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    show a (k + 3) ≤ _
    rw [a_next]
    apply Nat.sInf_le
    refine ⟨⟨p, hp, rfl⟩, ?_, ?_⟩
    · intro hm
      obtain ⟨j, hj, e⟩ := mem hm
      exact hno j hj e
    · rw [a_last]; exact hg

theorem OMA.solution : OMA.R_oeis_a257313_R1_H1_R1.H2 := by
  exact L10Leaf.rootMain.2.2

import OMAStatements.S_oeis_a363875
import Mathlib
open OMA.S_oeis_a363875
private theorem ne_small (n : ℕ) (k : ℕ) (hk : k = 2 ∨ k = 5) : aliquot n ≠ k := by
  intro h
  unfold aliquot at h
  by_cases hn : n ≤ 1
  · interval_cases n <;> rcases hk with rfl | rfl <;> simp_all
  have h1 : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  let s := n.properDivisors.erase 1
  have hs := Finset.sum_erase_add n.properDivisors id h1
  change s.sum id + 1 = n.properDivisors.sum id at hs
  have low : ∀ a ∈ s, 2 ≤ a := by
    intro a ha
    have hp := Nat.pos_of_mem_properDivisors (Finset.mem_erase.mp ha).2
    have hd := (Finset.mem_erase.mp ha).1
    omega
  by_cases hh : s.Nonempty
  · obtain ⟨a, ha⟩ := hh
    have ht := Finset.sum_erase_add s id ha
    change (s.erase a).sum id + a = s.sum id at ht
    have la := low a ha
    by_cases hh' : (s.erase a).Nonempty
    · obtain ⟨b,hb⟩ := hh'
      have hle := Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le (id i)) hb
      change b ≤ (s.erase a).sum id at hle
      have lb := low b (Finset.mem_erase.mp hb).2
      have hab := (Finset.mem_erase.mp hb).1
      omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp hh'
      rw [he] at ht
      simp only [Finset.sum_empty, zero_add] at ht
      have ha4 : a = 4 := by omega
      rw [ha4] at ha he
      have h4 := Nat.mem_properDivisors.mp (Finset.mem_erase.mp ha).2
      have h2 : 2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide : 2 ∣ 4) h4.1, by omega⟩
      have hbad : 2 ∈ s.erase 4 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h2⟩⟩
      simpa [he] using hbad
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh] at hs
    simp only [Finset.sum_empty, zero_add] at hs
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a363875.main := by
  intro _
  have he : starts 2 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro n ⟨hn, t, ht⟩
    cases t with
    | zero => simp at ht; subst n; norm_num at hn
    | succ t => rw [Function.iterate_succ_apply'] at ht; exact ne_small _ _ (Or.inl rfl) ht
  have hf : starts 5 = {5} := by
    ext n
    constructor
    · rintro ⟨_,t,ht⟩
      cases t with
      | zero => exact ht
      | succ t => rw [Function.iterate_succ_apply'] at ht; exact (ne_small _ _ (Or.inr rfl) ht).elim
    · rintro (rfl : n = 5)
      exact ⟨by decide, 0, rfl⟩
  refine ⟨hf, ?_, ?_⟩
  · intro hall
    have hi := (hall 2 (by decide)).mp ⟨by decide, he⟩
    simpa [he] using hi
  · intro hall
    rcases hall 5 (by decide) with hm | hi
    · have hz := hm.2
      simp [hf] at hz
    · simpa [hf] using hi

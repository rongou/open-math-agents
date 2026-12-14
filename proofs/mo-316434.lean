import OMAStatements.S_mo_316434

open OMA.S_mo_316434
open Pointwise

private def powers {G : Type} [Group G] [DecidableEq G] (a : G) (n : ℕ) : Finset G :=
  (Finset.range n).image (fun k => a ^ k)

private theorem factor {G : Type} [Group G] [DecidableEq G] (n : ℕ) (a : G)
    (hn : 0 < n) (hi : Set.InjOn (fun k : ℕ => a ^ k) (Finset.range n : Set ℕ)) :
    ∃ L : List (Finset G), (∀ B ∈ L, IsCyclicSet B ∧ B.card.Prime ∧ B ⊆ powers a n) ∧
      L.prod = powers a n ∧ n = (L.map Finset.card).prod := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      refine ⟨[], ?_, ?_, by simp⟩
      · simp
      · simp [powers, Finset.range_one, Finset.singleton_one]
    obtain ⟨p, hp, q, hnp⟩ := Nat.exists_prime_and_dvd h1
    have hp0 := hp.pos
    have hp1 := hp.one_lt
    have hq : 0 < q := by
      by_contra! h
      have : q = 0 := by omega
      simp [this] at hnp
      omega
    have hqn : q < n := by
      rw [hnp]
      have h := Nat.mul_lt_mul_of_pos_right hp1 hq
      simpa using h
    have hpn : p ≤ n := by
      rw [hnp]
      have h := Nat.mul_le_mul_left p (show 1 ≤ q by omega)
      simpa using h
    have hib : Set.InjOn (fun k : ℕ => a ^ k) (Finset.range p : Set ℕ) := by
      intro i hi' j hj' he
      simp only [Finset.mem_coe, Finset.mem_range] at hi' hj'
      apply hi _ _ he <;> simp [Finset.mem_range] <;> omega
    have hic : Set.InjOn (fun k : ℕ => (a ^ p) ^ k) (Finset.range q : Set ℕ) := by
      intro i hi' j hj' he
      simp only [Finset.mem_coe, Finset.mem_range] at hi' hj'
      change (a ^ p) ^ i = (a ^ p) ^ j at he
      rw [← pow_mul, ← pow_mul] at he
      apply Nat.eq_of_mul_eq_mul_left hp0
      apply hi _ _ he
      · simpa [hnp] using Nat.mul_lt_mul_of_pos_left hi' hp0
      · simpa [hnp] using Nat.mul_lt_mul_of_pos_left hj' hp0
    have hcb : (powers a p).card = p := by
      unfold powers
      rw [Finset.card_image_of_injOn hib, Finset.card_range]
    have hcy : IsCyclicSet (powers a p) := by
      refine ⟨a, ?_, ?_⟩
      · unfold powers
        exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hp1, pow_one a⟩
      · rw [hcb]
        rfl
    have hsubb : powers a p ⊆ powers a n := by
      intro x hx
      obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi') hpn), rfl⟩
    have hsubc : powers (a ^ p) q ⊆ powers a n := by
      intro x hx
      obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_image.mpr ⟨p * i, Finset.mem_range.mpr ?_, pow_mul a p i⟩
      rw [hnp]
      exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hi') hp0
    have hmul : powers a p * powers (a ^ p) q = powers a n := by
      ext x
      constructor
      · intro hx
        obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_mul.mp hx
        obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨j, hj', rfl⟩ := Finset.mem_image.mp hc
        refine Finset.mem_image.mpr ⟨i + p * j, Finset.mem_range.mpr ?_, ?_⟩
        · have h := Nat.mul_le_mul_left p (show j + 1 ≤ q from Finset.mem_range.mp hj')
          rw [Nat.mul_succ] at h
          have := Finset.mem_range.mp hi'
          omega
        · rw [pow_add, pow_mul]
      · intro hx
        obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_mul.mpr ⟨a ^ (i % p), ?_, (a ^ p) ^ (i / p), ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (Nat.mod_lt i hp0), rfl⟩
        · refine Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr ?_, rfl⟩
          apply (Nat.div_lt_iff_lt_mul hp0).2
          rw [Nat.mul_comm, ← hnp]
          exact Finset.mem_range.mp hi'
        · rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    obtain ⟨L, hL, hprod, hcard⟩ := ih q hqn (a ^ p) hq hic
    refine ⟨powers a p :: L, ?_, ?_, ?_⟩
    · intro B hB
      rcases List.mem_cons.mp hB with rfl | hB
      · exact ⟨hcy, by rw [hcb]; exact hp, hsubb⟩
      · obtain ⟨hcy', hpr', hs'⟩ := hL B hB
        exact ⟨hcy', hpr', hs'.trans hsubc⟩
    · rw [List.prod_cons, hprod, hmul]
    · rw [List.map_cons, List.prod_cons, hcb, ← hcard, ← hnp]

theorem OMA.solution : type_of% @OMA.S_mo_316434.main := by
  intro G _ _ A hA
  obtain ⟨a, ha, he⟩ := hA
  have hn : 0 < A.card := Finset.card_pos.mpr ⟨a, ha⟩
  have hi : Set.InjOn (fun k : ℕ => a ^ k) (Finset.range A.card : Set ℕ) := by
    apply Finset.card_image_iff.mp
    rw [← he, Finset.card_range]
  obtain ⟨L, hL, hp, hc⟩ := factor A.card a hn hi
  have he' : A = powers a A.card := he
  rw [← he'] at hL hp
  exact ⟨L, hL, hp, hc⟩

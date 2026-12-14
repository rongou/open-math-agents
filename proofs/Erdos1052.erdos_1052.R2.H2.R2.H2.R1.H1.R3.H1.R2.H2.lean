import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2

/-!
# H2: unconditional shift odd-part trichotomy

Let `l` be a prime dividing `ordCompl[2] (1 + t)` for `t ∈ S`; then `l` is odd. If `l ∈ S`,
the merged unique-parent invariant `unique_parent_and_nonseed` makes `l` a non-seed shift
child of `t`, which is the third disjunct. If `l ∉ S`, then `l` divides `∏ (1 + p)` but not
`∏ p`, so the balance equation forces `l ∣ 2 ^ a * c`, and oddness gives `l ∣ c`: the second
disjunct. A nontrivial odd part always has such a prime.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.H2 := by
  intro c a hc ha S
  dsimp only
  intro hS hbal t ht
  by_cases hone : ordCompl[2] (1 + t) = 1
  · exact Or.inl hone
  obtain ⟨l, hl_prime, hl_dvd⟩ := Nat.exists_prime_and_dvd hone
  have hl_ne_two : l ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by positivity) hl_dvd
  have hl_dvd_1t : l ∣ 1 + t := hl_dvd.trans (Nat.ordCompl_dvd (1 + t) 2)
  have hc0 : c ≠ 0 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have hbal' :
      (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
        (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
    simpa only using hbal
  by_cases hlS : l ∈ S
  · have hlt : l ≠ t := by
      rintro rfl
      have h2 : l ∣ 1 := (Nat.dvd_add_self_right (m := l) (n := 1)).mp hl_dvd_1t
      have h3 := Nat.le_of_dvd one_pos h2
      have h4 := hl_prime.two_le
      omega
    obtain ⟨hns, -⟩ :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R3_H1_R2.unique_parent_and_nonseed
        (a := a) (c := c) (q := t) (x := l) (S := S) (by omega) hc hS hbal' ht hlS hl_dvd_1t
    exact Or.inr (Or.inr ⟨l, hlS, hlt, hns, hl_dvd⟩)
  · have hl_dvd_prod : l ∣ ∏ s ∈ S, (1 + s) :=
      dvd_trans hl_dvd_1t (Finset.dvd_prod_of_mem (fun s : ℕ => 1 + s) ht)
    have hl_dvd_u : l ∣ (∏ s ∈ (2 ^ a * c).primeFactors,
        (1 + s ^ (2 ^ a * c).factorization s)) * ∏ s ∈ S, (1 + s) :=
      dvd_mul_of_dvd_right hl_dvd_prod _
    have hl_dvd_rhs : l ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
      rw [← hbal']
      exact hl_dvd_u
    have hl_not_dvd_Q : ¬ l ∣ ∏ s ∈ S, s := by
      have h2 : ∀ s ∈ S, ¬ l ∣ s := by
        intro s hs hls
        exact hlS ((Nat.prime_dvd_prime_iff_eq hl_prime (hS s hs).1).mp hls ▸ hs)
      exact Prime.not_dvd_finsetProd hl_prime.prime h2
    have hl_dvd_2b : l ∣ 2 * (2 ^ a * c) := by
      rcases (Nat.Prime.dvd_mul hl_prime).mp hl_dvd_rhs with h | h
      · exact h
      · exact absurd h hl_not_dvd_Q
    have hl_dvd_b : l ∣ 2 ^ a * c := by
      rcases (Nat.Prime.dvd_mul hl_prime).mp hl_dvd_2b with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hl_prime Nat.prime_two).mp h) hl_ne_two
      · exact h
    have hl_dvd_c : l ∣ c := by
      rcases (Nat.Prime.dvd_mul hl_prime).mp hl_dvd_b with h | h
      · exact absurd
          ((Nat.prime_dvd_prime_iff_eq hl_prime Nat.prime_two).mp (hl_prime.dvd_of_dvd_pow h))
          hl_ne_two
      · exact h
    exact Or.inr (Or.inl ⟨l, Nat.mem_primeFactors.mpr ⟨hl_prime, hl_dvd_c, hc0⟩, hl_dvd⟩)

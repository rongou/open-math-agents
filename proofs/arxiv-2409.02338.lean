import OMAStatements.S_arxiv_2409_02338

private lemma odd_cheb_rec {ρ ρ' s : ℂ} (hadd : ρ + ρ' = s) (hmul : ρ * ρ' = 1)
    (hne : ρ - ρ' ≠ 0) (m : ℕ) :
    (ρ ^ (2 * (m + 2) + 1) - ρ' ^ (2 * (m + 2) + 1)) / (ρ - ρ') =
      (s ^ 2 - 2) * ((ρ ^ (2 * (m + 1) + 1) - ρ' ^ (2 * (m + 1) + 1)) / (ρ - ρ')) -
        (ρ ^ (2 * m + 1) - ρ' ^ (2 * m + 1)) / (ρ - ρ') := by
  have hsum2 : ρ ^ 2 + ρ' ^ 2 = s ^ 2 - 2 := by
    linear_combination (ρ + ρ' + s) * hadd - 2 * hmul
  have hmul2 : ρ ^ 2 * ρ' ^ 2 = 1 := by
    linear_combination (ρ * ρ' + 1) * hmul
  field_simp [hne]
  have hpow1 : ρ ^ (2 * (m + 2) + 1) = ρ ^ 4 * ρ ^ (2 * m + 1) := by ring
  have hpow2 : ρ' ^ (2 * (m + 2) + 1) = ρ' ^ 4 * ρ' ^ (2 * m + 1) := by ring
  have hpow3 : ρ ^ (2 * (m + 1) + 1) = ρ ^ 2 * ρ ^ (2 * m + 1) := by ring
  have hpow4 : ρ' ^ (2 * (m + 1) + 1) = ρ' ^ 2 * ρ' ^ (2 * m + 1) := by ring
  rw [hpow1, hpow2, hpow3, hpow4, ← hsum2]
  linear_combination (ρ' ^ (2 * m + 1) - ρ ^ (2 * m + 1)) * hmul2

private lemma odd_cheb_0 {ρ ρ' : ℂ} (hne : ρ - ρ' ≠ 0) :
    (ρ ^ (2 * 0 + 1) - ρ' ^ (2 * 0 + 1)) / (ρ - ρ') = 1 := by
  simp [div_self hne]

private lemma odd_cheb_1 {ρ ρ' s : ℂ} (hadd : ρ + ρ' = s) (hmul : ρ * ρ' = 1)
    (hne : ρ - ρ' ≠ 0) :
    (ρ ^ (2 * 1 + 1) - ρ' ^ (2 * 1 + 1)) / (ρ - ρ') = s ^ 2 - 1 := by
  field_simp [hne]
  linear_combination (ρ - ρ') * ((ρ + ρ' + s) * hadd - hmul)

private lemma ne_of_sq_ne_four {ρ ρ' s : ℂ} (hadd : ρ + ρ' = s) (hmul : ρ * ρ' = 1)
    (hs : s ^ 2 ≠ 4) : ρ - ρ' ≠ 0 := by
  intro h
  apply hs
  linear_combination -(ρ + ρ' + s) * hadd + 4 * hmul + (ρ - ρ') * h

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_02338.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk heven s hs ρ ρ' hadd hmul
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hne : ρ - ρ' ≠ 0 := ne_of_sq_ne_four hadd hmul (by rw [hs2]; norm_num)
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 2 := by
      rcases heven with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [hsub]
    suffices h : ∀ n : ℕ,
        (ρ ^ (2 * n + 1) - ρ' ^ (2 * n + 1)) / (ρ - ρ') =
          if n % 3 = 0 then 1 else if n % 3 = 1 then 0 else -1 by
      rw [h m]
      split_ifs <;> first | rfl | omega
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => rw [odd_cheb_0 hne]; simp
      | 1 => rw [odd_cheb_1 hadd hmul hne, hs2]; norm_num
      | n + 2 =>
        rw [odd_cheb_rec hadd hmul hne n, hs2, ih (n + 1) (by omega), ih n (by omega)]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h | h | h <;> simp [Nat.add_mod, h] <;> norm_num
  · intro k hk heven s hs ρ ρ' hadd hmul
    have hs2 : s ^ 2 = 2 := by
      rcases hs with rfl | rfl
      · norm_cast; exact Real.sq_sqrt (by norm_num)
      · rw [neg_sq]; norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ρ - ρ' ≠ 0 := ne_of_sq_ne_four hadd hmul (by rw [hs2]; norm_num)
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 2 := by
      rcases heven with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [hsub]
    suffices h : ∀ n : ℕ,
        (ρ ^ (2 * n + 1) - ρ' ^ (2 * n + 1)) / (ρ - ρ') =
          if n % 4 = 0 ∨ n % 4 = 1 then 1 else -1 by
      rw [h m]
      split_ifs <;> first | rfl | omega
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => rw [odd_cheb_0 hne]; simp
      | 1 => rw [odd_cheb_1 hadd hmul hne, hs2]; norm_num
      | n + 2 =>
        rw [odd_cheb_rec hadd hmul hne n, hs2, ih (n + 1) (by omega), ih n (by omega)]
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hmod with h | h | h | h <;> simp [Nat.add_mod, h] <;> norm_num
  · intro k hk heven s hs ρ ρ' hadd hmul
    have hs2 : s ^ 2 = 3 := by
      rcases hs with rfl | rfl
      · norm_cast; exact Real.sq_sqrt (by norm_num)
      · rw [neg_sq]; norm_cast; exact Real.sq_sqrt (by norm_num)
    have hne : ρ - ρ' ≠ 0 := ne_of_sq_ne_four hadd hmul (by rw [hs2]; norm_num)
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 2 := by
      rcases heven with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
    rw [hsub]
    suffices h : ∀ n : ℕ,
        (ρ ^ (2 * n + 1) - ρ' ^ (2 * n + 1)) / (ρ - ρ') =
          if n % 6 = 0 ∨ n % 6 = 2 then 1
          else if n % 6 = 1 then 2
          else if n % 6 = 3 ∨ n % 6 = 5 then -1
          else -2 by
      rw [h m]
      split_ifs <;> first | rfl | omega
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => rw [odd_cheb_0 hne]; simp
      | 1 => rw [odd_cheb_1 hadd hmul hne, hs2]; norm_num
      | n + 2 =>
        rw [odd_cheb_rec hadd hmul hne n, hs2, ih (n + 1) (by omega), ih n (by omega)]
        have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
        rcases hmod with h | h | h | h | h | h <;> simp [Nat.add_mod, h] <;> norm_num

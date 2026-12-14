import OMAStatements.S_oeis_a373321



open OMA.S_oeis_a373321

theorem small_all : ∀ n < 1000, 0 < n → ((∃ i ≤ (threeDigits n true).length,
        Nat.dist ((threeDigits n true).take i).sum ((threeDigits n true).drop i).sum = n)
      ↔ n ∈ listed) := by decide +kernel

theorem T_sum : ∀ m < 1000, ∀ b : Bool, (threeDigits m b).sum ≤ 401 := by decide +kernel

theorem mille_sum : mille.sum = 51 := by decide

theorem letters_sum (s : String) : (letters s).sum ≤ 26 * s.length := by
  have h := List.sum_le_card_nsmul (letters s) 26 (by
    intro x hx
    simp only [letters, List.mem_map] at hx
    obtain ⟨c, _, rfl⟩ := hx
    exact min_le_left _ _)
  have h2 : (letters s).sum ≤ s.toList.length * 26 := by simpa [letters] using h
  rw [String.length]; omega

theorem spelling_eq (scale : ℕ → String) (n k : ℕ) :
    spelling scale n k = if n = 0 then [] else spelling scale (n / 1000) (k + 1) ++ group scale (n % 1000) k := by
  rw [spelling]

theorem group_zero (scale : ℕ → String) (n : ℕ) :
    group scale n 0 = if n = 0 then [] else threeDigits n true := by
  unfold group; rfl

theorem group_one (scale : ℕ → String) (n : ℕ) :
    group scale n 1 = if n = 0 then [] else (if n = 1 then [] else threeDigits n false) ++ mille := by
  unfold group; rfl

theorem group_succ (scale : ℕ → String) (n k : ℕ) :
    group scale n (k + 2) = if n = 0 then [] else
      threeDigits n true ++ letters (scale (k + 2)) ++ (if n = 1 then [] else [19]) := by
  unfold group; rfl

theorem group0_sum (scale : ℕ → String) (n : ℕ) (hn : n < 1000) : (group scale n 0).sum ≤ 401 := by
  rw [group_zero]
  split_ifs
  · simp
  · exact T_sum n hn true

theorem group1_sum (scale : ℕ → String) (n : ℕ) (hn : n < 1000) : (group scale n 1).sum ≤ 452 := by
  rw [group_one]
  split_ifs with h0 h1
  · simp
  · simp [mille_sum]
  · rw [List.sum_append, mille_sum]
    have := T_sum n hn false
    omega

theorem group_sum (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (n k : ℕ) (hn : n < 1000) : (group scale n k).sum ≤ 1600 * (k + 1) := by
  match k with
  | 0 => have := group0_sum scale n hn; omega
  | 1 => have := group1_sum scale n hn; omega
  | k + 2 =>
    rw [group_succ]
    by_cases h0 : n = 0
    · simp [h0]
    · rw [if_neg h0]
      simp only [List.sum_append]
      have h1 := T_sum n hn true
      have h2 := letters_sum (scale (k + 2))
      have h3 := hs (k + 2) (by omega)
      have h4 : (if n = 1 then ([] : List ℕ) else [19]).sum ≤ 19 := by split_ifs <;> simp
      nlinarith

theorem spelling_sum (scale : ℕ → String) (hs : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) :
    ∀ h n k : ℕ, n < 1000 ^ h → (spelling scale n k).sum ≤ 1600 * h * (k + h) := by
  intro h
  induction h with
  | zero =>
    intro n k hn
    have : n = 0 := by simpa using hn
    subst this
    rw [spelling_eq]; simp
  | succ h ih =>
    intro n k hn
    rw [spelling_eq]
    split_ifs with h0
    · simp
    · rw [List.sum_append]
      have h1 := ih (n / 1000) (k + 1) (by
        rw [pow_succ] at hn
        omega)
      have h2 := group_sum scale hs (n % 1000) k (by omega)
      have : 1600 * h * (k + 1 + h) + 1600 * (k + 1) ≤ 1600 * (h + 1) * (k + (h + 1)) := by
        nlinarith
      omega

theorem dist_le_sum (l : List ℕ) (i : ℕ) : Nat.dist (l.take i).sum (l.drop i).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l i
  unfold Nat.dist
  omega

theorem log_bound (L : ℕ) (hL : 2 ≤ L) : 1600 * (L + 1) * (L + 1) < 1000 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ]
    nlinarith

theorem spelling_small (scale : ℕ → String) (n : ℕ) (h0 : 0 < n) (hn : n < 1000) :
    spelling scale n 0 = threeDigits n true := by
  rw [spelling_eq, if_neg (by omega)]
  have : n / 1000 = 0 := by omega
  rw [this, spelling_eq, if_pos rfl, List.nil_append, group_zero, Nat.mod_eq_of_lt hn, if_neg (by omega)]

theorem spelling_mid (scale : ℕ → String) (n : ℕ)
    (hn : n < 1000000) : (spelling scale n 0).sum ≤ 853 := by
  rw [spelling_eq]
  split_ifs with h0
  · simp
  · rw [List.sum_append]
    have h1 : (spelling scale (n / 1000) 1).sum ≤ 452 := by
      rw [spelling_eq]
      split_ifs with h2
      · simp
      · have : n / 1000 / 1000 = 0 := by omega
        rw [this, spelling_eq, if_pos rfl, List.nil_append]
        exact group1_sum scale (n / 1000 % 1000) (by omega)
    have h2 := group0_sum scale (n % 1000) (by omega)
    simp only [zero_add]
    omega

theorem main_proof : ∀ (scale : ℕ → String), (∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) →
    ∀ n : ℕ, 0 < n →
      ((∃ i ≤ (spelling scale n 0).length,
        Nat.dist ((spelling scale n 0).take i).sum ((spelling scale n 0).drop i).sum = n)
      ↔ n ∈ listed) := by
  intro scale hs n hn
  by_cases h1 : n < 1000
  · rw [spelling_small scale n hn h1]
    exact small_all n h1 hn
  · have hl : n ∉ listed := by
      have : ∀ x ∈ listed, x < 1000 := by decide
      intro hm
      have := this n hm
      omega
    simp only [hl, iff_false]
    rintro ⟨i, _, hi⟩
    have hd := dist_le_sum (spelling scale n 0) i
    rw [hi] at hd
    by_cases h2 : n < 1000000
    · have := spelling_mid scale n h2
      omega
    · have h2' : 1000000 ≤ n := by omega
      set L := Nat.log 1000 n with hL
      have hL2 : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
      have h3 : 1000 ^ L ≤ n := Nat.pow_log_le_self 1000 (by omega)
      have h4 : n < 1000 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h5 := spelling_sum scale hs (L + 1) n 0 h4
      have h6 := log_bound L hL2
      have : 1600 * (L + 1) * (0 + (L + 1)) = 1600 * (L + 1) * (L + 1) := by ring
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := main_proof

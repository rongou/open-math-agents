import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1

theorem OMA.solution :
    OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1.H1 := by
  intro hcore
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hmod⟩ := hcore (N + 1)
  refine ⟨n, ?_, by omega⟩
  have hfl : ⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_pow]
    constructor
    · rw [le_div_iff₀ h2pos]
      exact_mod_cast Nat.div_mul_le_self (3 ^ n) (2 ^ n)
    · rw [div_lt_iff₀ h2pos]
      have hlt : 3 ^ n < (3 ^ n / 2 ^ n + 1) * 2 ^ n := by
        have := Nat.lt_mul_div_succ (3 ^ n) (pow_pos (by norm_num : 0 < 2) n)
        linarith
      exact_mod_cast hlt
  rw [Set.mem_setOf_eq, hfl]
  have heven : Even (3 ^ n / 2 ^ n) := by
    rw [Nat.even_iff]
    have hdiv : 3 ^ n / 2 ^ n % 2 = 0 := by
      have h1 : 3 ^ n = 2 ^ (n + 1) * (3 ^ n / 2 ^ (n + 1)) + 3 ^ n % 2 ^ (n + 1) :=
        (Nat.div_add_mod (3 ^ n) (2 ^ (n + 1))).symm
      have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
      have hq : 3 ^ n / 2 ^ n = 2 * (3 ^ n / 2 ^ (n + 1)) := by
        have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
        calc 3 ^ n / 2 ^ n
            = (2 ^ n * (2 * (3 ^ n / 2 ^ (n + 1))) + 3 ^ n % 2 ^ (n + 1)) / 2 ^ n := by
              congr 1
              conv_lhs => rw [h1]
              rw [h2]
              ring
          _ = 2 * (3 ^ n / 2 ^ (n + 1)) + (3 ^ n % 2 ^ (n + 1)) / 2 ^ n :=
              Nat.mul_add_div hpos _ _
          _ = 2 * (3 ^ n / 2 ^ (n + 1)) := by rw [Nat.div_eq_of_lt hmod, add_zero]
      rw [hq]
      omega
    exact hdiv
  obtain ⟨k, hk⟩ := heven
  exact ⟨(k : ℤ), by exact_mod_cast hk⟩

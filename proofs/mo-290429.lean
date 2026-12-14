import OMAStatements.S_mo_290429

theorem OMA.solution : type_of% @OMA.S_mo_290429.main := by
  intro p _ R _ _
  refine ⟨?_, ?_⟩
  · intro n P hP
    ext x
    simp only [Ideal.mem_comap, iterateFrobenius_def]
    constructor
    · intro hx
      exact hP.mem_of_pow_mem (p ^ n) hx
    · intro hx
      have hpos : 0 < p ^ n := Nat.pow_pos (Fact.out : p.Prime).pos
      exact P.pow_mem_of_mem hx (p ^ n) hpos
  · intro n hn
    constructor
    · intro hinj
      refine ⟨fun x hx => ?_⟩
      rcases hx with ⟨k, hk⟩
      have hp : 1 < p := (Fact.out : p.Prime).one_lt
      have hpn : 1 < p ^ n := one_lt_pow₀ hp (Nat.ne_of_gt hn)
      have hle : k ≤ (p ^ n) ^ k := by
        calc k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
          _ ≤ (p ^ n) ^ k := Nat.pow_le_pow_left hpn k
      have hzero : x ^ ((p ^ n) ^ k) = 0 := by
        rw [← Nat.add_sub_of_le hle, pow_add, hk, zero_mul]
      have hiter : ∀ m : ℕ, x ^ ((p ^ n) ^ m) = 0 → x = 0 := by
        intro m
        induction m with
        | zero =>
          simp
        | succ m ih =>
          intro h
          apply ih
          apply hinj
          simp only [iterateFrobenius_def, map_zero]
          rw [← pow_mul, ← pow_succ]
          exact h
      exact hiter k hzero
    · intro hred
      rw [injective_iff_map_eq_zero]
      intro x hx
      rw [iterateFrobenius_def] at hx
      exact hred.eq_zero x ⟨p ^ n, hx⟩

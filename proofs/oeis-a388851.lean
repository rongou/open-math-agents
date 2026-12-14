import OMAStatements.S_oeis_a388851

open OMA.S_oeis_a388851

theorem OMA.solution : type_of% @OMA.S_oeis_a388851.main := by
  constructor
  · intro a n ha h
    have hn : ({m : ℕ | 0 < m ∧ ∃ z : ℕ, a.factorial * m = z ^ 2} : Set ℕ).Nonempty := by
      exact ⟨a.factorial, Nat.factorial_pos a, a.factorial, by ring⟩
    have hk : 0 < kernelFactor a ∧ ∃ z : ℕ, a.factorial * kernelFactor a = z ^ 2 :=
      Nat.sInf_mem hn
    obtain ⟨_, z, hz⟩ := hk
    let c := kernelFactor a * n ^ 2
    let b := c - 1
    have h' : a + 1 < c := h
    have hb : b + 1 = c := by dsimp [b]; omega
    have hab : a < b := by omega
    have hbc : b < c := by omega
    have hf : c.factorial = c * b.factorial := by
      rw [← hb, Nat.factorial_succ]
    change contains c
    refine ⟨a, b, z * n * b.factorial, ha, hab, hbc, ?_⟩
    rw [hf]
    calc
      a.factorial * b.factorial * (c * b.factorial) =
          (a.factorial * kernelFactor a) * n ^ 2 * b.factorial ^ 2 := by
            dsimp [c]; ring
      _ = (z * n * b.factorial) ^ 2 := by rw [hz]; ring
  · intro a u v x y ha huv hxy h
    let d := v * y ^ 2
    let c := d + 1
    let b := d - 1
    have h' : a + 1 < d := h
    have hb : b + 1 = d := by dsimp [b]; omega
    have hab : a < b := by omega
    have hbc : b < c := by dsimp [c]; omega
    have hc : c = u * x ^ 2 := hxy.symm
    have hf : d.factorial = d * b.factorial := by
      rw [← hb, Nat.factorial_succ]
    have hg : c.factorial = c * d.factorial := Nat.factorial_succ d
    change contains c
    refine ⟨a, b, u * v * x * y * b.factorial, ha, hab, hbc, ?_⟩
    rw [hg, hf, huv, hc]
    dsimp [d]
    ring

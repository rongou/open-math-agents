import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R1_H1_R2.H2 := by
  intro N k b s hk hs hlt hmem
  let x (j : ℕ) := (b+j*s) % (4*N+1)
  have bound (j : ℕ) (hj : j < k) : x j ≤ N := (Finset.mem_Icc.mp (hmem j hj)).2
  have step (j : ℕ) : x (j+1) = (x j + s) % (4*N+1) := by
    dsimp [x]
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.mod_add_mod]
  by_cases small : s ≤ 2*N
  · refine ⟨x 0, s, hs, ?_⟩
    intro j hj
    refine ⟨j, hj, ?_⟩
    change x 0 + j*s = x j
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < k := by omega
      have hb := bound j hj'
      rw [step, Nat.mod_eq_of_lt (by omega), Nat.succ_mul, ← Nat.add_assoc, ih hj']
  · let d := 4*N+1-s
    have hd : 0 < d := by dsimp [d]; omega
    have backward (j : ℕ) (hj : j+1 < k) : x (j+1) + d = x j := by
      have hb := bound j (by omega)
      have hn := bound (j+1) hj
      have wrap : 4*N+1 ≤ x j+s := by
        by_contra! h
        rw [step, Nat.mod_eq_of_lt h] at hn
        omega
      rw [step, Nat.mod_eq_sub_mod wrap, Nat.mod_eq_of_lt (by omega)]
      dsimp [d]
      omega
    refine ⟨x (k-1), d, hd, ?_⟩
    intro j hj
    refine ⟨k-1-j, by omega, ?_⟩
    change x (k-1) + j*d = x (k-1-j)
    induction j with
    | zero => simp
    | succ j ih =>
      have hi : k-1-(j+1)+1 = k-1-j := by omega
      have he := backward (k-1-(j+1)) (by omega)
      rw [hi] at he
      rw [Nat.succ_mul, ← Nat.add_assoc, ih (by omega)]
      exact he

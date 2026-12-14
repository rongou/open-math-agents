import OMAStatements.S_oeis_a121065

open OMA.S_oeis_a121065

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a121065.main) := by
  intro h
  let N : ℕ := 1000^8
  let f : ℕ → ℕ := fun _ => 0
  let M := (Finset.range (N+1)).sup (letterCount f)
  let K := M+1
  let g : ℕ → ℕ := fun _ => K
  let n := letterCount g N
  have hb (m : ℕ) (hm : m ≤ N) : letterCount f m ≤ M :=
    Finset.le_sup (f := letterCount f) (Finset.mem_range.mpr (by omega))
  have hn : K ≤ n := by
    change K ≤ letterCount g N
    unfold letterCount
    rw [if_neg (show N ≠ 0 by norm_num [N]),
      if_neg (show ¬ N < 1000^8 by simp [N])]
    rw [show N / 1000^8 = 1 by norm_num [N]]
    rw [higherEs]
    simp only [show 1 % 1000 = 1 by decide, one_ne_zero, if_false]
    change K ≤ lowEs N + (blockEs 1 + K +
      higherEs g (8+1) (Nat.log 1000 N) (1 / 1000))
    omega
  have hnM : M < n := by dsimp [K] at hn; omega
  have hn1 : 1 < n := by
    have hh := hb 0 (Nat.zero_le N)
    change 1 ≤ M at hh
    omega
  have hmem : N ∈ {m | letterCount g m = n} := rfl
  have hgN : leastWord g n ≤ N := csInf_le' hmem
  have hgm : letterCount g (leastWord g n) = n :=
    csInf_mem ⟨N, hmem⟩
  have hg0 : leastWord g n ≠ 0 := by
    intro he
    rw [he] at hgm
    change 1 = n at hgm
    omega
  let P : PowerSeries ℤ :=
    (PowerSeries.X - 1) * (1000 * PowerSeries.X^7 - 1)
  have hP : P ≠ 0 := by
    intro hh
    have he := congrArg PowerSeries.constantCoeff hh
    norm_num [P] at he
  have he : PowerSeries.mk (fun j => (leastWord f j : ℤ)) =
      PowerSeries.mk (fun j => (leastWord g j : ℤ)) :=
    mul_right_cancel₀ hP ((h f).2.trans (h g).2.symm)
  have hEq : leastWord f n = leastWord g n := by
    have hc := congrArg (PowerSeries.coeff n) he
    simp only [PowerSeries.coeff_mk] at hc
    exact_mod_cast hc
  have hf0 : leastWord f n ≠ 0 := hEq ▸ hg0
  have hfn : ({m | letterCount f m = n} : Set ℕ).Nonempty := by
    by_contra hh
    have hempty : ({m | letterCount f m = n} : Set ℕ) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hh
    apply hf0
    unfold leastWord
    rw [hempty, Nat.sInf_empty]
  have hfm : letterCount f (leastWord f n) = n := csInf_mem hfn
  have hle := hb (leastWord f n) (hEq.symm ▸ hgN)
  omega

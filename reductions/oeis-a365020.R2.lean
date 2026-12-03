import OMAStatements.S_oeis_a365020

namespace OMA.R_oeis_a365020_R2

open OMA.S_oeis_a365020

private theorem scale {d k : ℕ} (hk : 0 < k) (hd : d ∣ k) (ht : IsTerm d) :
    IsTerm k := by
  obtain ⟨b, rfl⟩ := hd
  obtain ⟨y, hy, hsum⟩ := ht
  refine ⟨fun i => y i * b, fun i => Nat.mul_pos (hy i) (by
    by_contra! hb
    have hz : b = 0 := by omega
    simp [hz] at hk), ?_⟩
  simp only [mul_pow, ← Finset.sum_mul, ← hsum]

private theorem bounded_coverage (n : ℕ) (hn₀ : 78 ≤ n) (hn₁ : n < 6084) :
    n.Prime ∨ 78 ≤ n / n.minFac ∨ ∃ d, d ∣ n ∧ IsTerm d := by
  let table : List (ℕ × (Fin 7 → ℕ)) :=
    [
      (23, ![1, 7, 8, 14, 15, 18, 20]),
      (26, ![3, 5, 5, 11, 19, 21, 22]),
      (30, ![5, 7, 8, 8, 10, 25, 27]),
      (34, ![1, 4, 5, 12, 13, 29, 30]),
      (35, ![6, 8, 12, 19, 23, 25, 32]),
      (38, ![1, 5, 5, 8, 18, 24, 37]),
      (40, ![1, 10, 10, 14, 29, 31, 35]),
      (41, ![9, 11, 11, 17, 18, 25, 40]),
      (42, ![4, 7, 12, 16, 25, 28, 40]),
      (46, ![2, 14, 16, 28, 30, 36, 40]),
      (49, ![14, 17, 23, 32, 34, 38, 41]),
      (51, ![11, 20, 24, 30, 31, 41, 44]),
      (52, ![6, 10, 10, 22, 38, 42, 44]),
      (53, ![6, 21, 24, 34, 34, 36, 48]),
      (54, ![2, 14, 15, 21, 30, 43, 49]),
      (55, ![3, 9, 13, 22, 37, 41, 50]),
      (56, ![11, 23, 24, 26, 27, 44, 51]),
      (57, ![4, 21, 24, 27, 38, 41, 52]),
      (58, ![6, 14, 18, 20, 25, 39, 56]),
      (59, ![2, 24, 27, 28, 34, 38, 56]),
      (60, ![10, 14, 16, 16, 20, 50, 54]),
      (61, ![1, 6, 9, 19, 45, 50, 51]),
      (62, ![10, 19, 32, 36, 45, 48, 52]),
      (63, ![13, 16, 17, 28, 32, 49, 58]),
      (64, ![2, 12, 28, 28, 37, 48, 59]),
      (67, ![9, 10, 13, 14, 29, 48, 64]),
      (68, ![2, 8, 10, 24, 26, 58, 60]),
      (69, ![4, 7, 23, 23, 48, 52, 62]),
      (70, ![12, 16, 24, 38, 46, 50, 64]),
      (71, ![20, 23, 31, 32, 35, 41, 69]),
      (72, ![9, 17, 21, 23, 27, 62, 63]),
      (73, ![8, 12, 30, 31, 50, 59, 63]),
      (74, ![13, 17, 24, 25, 25, 48, 72]),
      (75, ![5, 16, 19, 36, 57, 59, 63]),
      (76, ![2, 10, 10, 16, 36, 48, 74]),
      (81, ![6, 14, 23, 6, 47, 59, 76]),
      (85, ![13, 19, 40, 12, 46, 53, 82]),
      (86, ![24, 24, 26, 15, 31, 65, 81]),
      (87, ![22, 22, 23, 20, 43, 52, 85]),
      (88, ![6, 31, 33, 5, 50, 59, 84]),
      (91, ![3, 7, 30, 1, 31, 49, 90]),
      (93, ![10, 14, 29, 8, 56, 70, 86]),
      (94, ![17, 24, 44, 15, 46, 70, 88]),
      (95, ![37, 41, 42, 23, 65, 73, 84]),
      (96, ![6, 25, 30, 3, 37, 50, 95]),
      (99, ![34, 35, 44, 20, 50, 60, 96]),
      (100, ![22, 27, 29, 14, 37, 52, 99]),
      (111, ![27, 35, 41, 9, 53, 81, 105]),
      (117, ![2, 9, 39, 1, 41, 59, 116]),
      (119, ![4, 36, 39, 3, 45, 90, 112]),
      (121, ![19, 32, 66, 18, 91, 91, 104]),
      (125, ![23, 28, 56, 19, 67, 82, 120]),
      (129, ![9, 40, 46, 6, 59, 84, 125]),
      (132, ![15, 20, 22, 2, 74, 81, 128]),
      (133, ![15, 20, 41, 8, 45, 84, 130]),
      (135, ![28, 31, 34, 4, 46, 107, 125]),
      (141, ![34, 45, 45, 31, 51, 65, 140]),
      (143, ![33, 34, 67, 7, 73, 91, 138]),
      (145, ![22, 33, 47, 8, 68, 97, 140]),
      (154, ![9, 28, 55, 6, 60, 84, 152]),
      (155, ![27, 27, 43, 11, 63, 70, 154]),
      (169, ![5, 25, 74, 5, 83, 115, 162]),
      (185, ![31, 79, 91, 28, 94, 102, 180]),
      (187, ![21, 34, 56, 10, 119, 132, 175]),
      (195, ![68, 92, 93, 25, 96, 112, 189]),
      (203, ![34, 51, 51, 13, 59, 93, 202]),
      (209, ![14, 17, 84, 99, 113, 131, 201]),
      (215, ![46, 55, 62, 34, 88, 107, 213]),
      (217, ![53, 90, 91, 41, 96, 148, 208]),
      (221, ![30, 37, 75, 1, 76, 113, 219]),
      (231, ![19, 22, 32, 15, 62, 122, 229]),
      (235, ![27, 41, 71, 20, 84, 119, 233]),
      (247, ![38, 39, 39, 7, 67, 111, 246]),
      (259, ![57, 74, 75, 28, 102, 148, 255]),
      (289, ![54, 69, 96, 109, 111, 166, 284]),
      (301, ![17, 18, 23, 102, 102, 196, 293]),
      (319, ![29, 44, 83, 102, 111, 210, 310]),
      (323, ![55, 83, 89, 1, 106, 180, 319]),
      (325, ![29, 75, 90, 16, 116, 189, 320]),
      (329, ![6, 42, 81, 116, 122, 145, 327]),
      (341, ![12, 21, 26, 10, 88, 144, 340]),
      (361, ![17, 42, 92, 17, 114, 170, 359]),
      (377, ![25, 78, 90, 134, 172, 196, 372]),
      (403, ![10, 80, 83, 104, 106, 158, 402]),
      (407, ![1, 60, 66, 138, 163, 206, 403]),
      (473, ![1, 5, 44, 142, 200, 243, 468]),
      (481, ![8, 38, 56, 131, 162, 207, 479]),
      (493, ![2, 13, 86, 119, 128, 256, 489]),
      (517, ![39, 49, 56, 187, 267, 316, 503]),
      (527, ![32, 41, 47, 23, 52, 258, 524]),
      (551, ![33, 37, 88, 145, 226, 320, 542]),
      (559, ![23, 53, 86, 128, 131, 210, 558]),
      (589, ![37, 40, 52, 111, 112, 281, 586]),
      (611, ![11, 59, 90, 127, 275, 283, 606]),
      (629, ![37, 63, 77, 29, 164, 231, 628]),
      (703, ![47, 50, 71, 45, 373, 458, 679]),
      (731, ![5, 55, 69, 121, 145, 266, 730]),
      (799, ![8, 77, 80, 99, 285, 293, 797]),
      (817, ![32, 56, 64, 241, 410, 474, 800]),
      (841, ![8, 29, 94, 3, 169, 298, 840]),
      (893, ![13, 42, 54, 153, 178, 311, 892]),
      (899, ![10, 23, 43, 272, 290, 417, 894]),
      (961, ![1, 14, 32, 340, 350, 408, 956]),
      (1073, ![44, 79, 83, 201, 523, 587, 1056]),
      (1147, ![21, 64, 82, 189, 340, 416, 1145]),
      (1247, ![33, 54, 61, 342, 401, 462, 1244]),
      (1333, ![33, 51, 77, 109, 763, 965, 1255]),
      (1363, ![33, 85, 90, 308, 368, 622, 1357]),
      (1369, ![20, 52, 84, 298, 408, 1002, 1305]),
      (1457, ![16, 40, 78, 211, 313, 453, 1456]),
      (1591, ![36, 38, 94, 371, 497, 618, 1587]),
      (1739, ![25, 44, 62, 257, 390, 513, 1738]),
      (1849, ![15, 65, 70, 134, 432, 980, 1833]),
      (2021, ![12, 32, 40, 763, 851, 1415, 1938]),
      (2209, ![19, 92, 96, 419, 653, 1487, 2143])
    ]
  have valid : ∀ row ∈ table, (∀ i : Fin 7, 0 < row.2 i) ∧
      row.1 ^ 5 = ∑ i, row.2 i ^ 5 := by
    have h : (table.all fun row => decide ((∀ i : Fin 7, 0 < row.2 i) ∧
        row.1 ^ 5 = ∑ i, row.2 i ^ 5)) = true := by
      dsimp only [table]
      decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq] using h
  let keys : List ℕ := table.map Prod.fst
  have covers : ∀ i : Fin 6084, 78 ≤ i.val →
      i.val.Prime ∨ 78 ≤ i.val / i.val.minFac ∨ (∃ d ∈ keys, d ∣ i.val) := by
    have comp : (List.range 6006).all (fun i =>
      let m := i + 78
      decide (m.minFac = m) || decide (78 ≤ m / m.minFac) ||
        keys.any (fun d => decide (d ∣ m))) = true := by
      dsimp only [keys, table]
      decide +kernel
    intro i h
    have hmem : i.val - 78 ∈ List.range 6006 := List.mem_range.mpr (by omega)
    have hval := List.all_eq_true.mp comp _ hmem
    simp only [show i.val - 78 + 78 = i.val by omega, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true] at hval
    rcases hval with (hp | hq) | hh
    · exact Or.inl (Nat.prime_def_minFac.mpr ⟨by omega, hp⟩)
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hh)
  rcases covers ⟨n, hn₁⟩ hn₀ with hp | hq | ⟨d, hd, hdn⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl hq)
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hd
    obtain ⟨hpos, hsum⟩ := valid row hrow
    exact Or.inr (Or.inr ⟨row.1, hdn, row.2, hpos, hsum⟩)

private theorem prime_to_tail (hp : ∀ p, 78 ≤ p → p.Prime → IsTerm p) :
    ∀ n, 78 ≤ n → IsTerm n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hprime : n.Prime
    · exact hp n hn hprime
    have hfac : n.minFac ∣ n := Nat.minFac_dvd _
    have hdiv : n / n.minFac ∣ n := Nat.div_dvd_of_dvd hfac
    have hlt : n / n.minFac < n := Nat.div_lt_self (by omega)
      (Nat.minFac_prime (by omega)).one_lt
    by_cases hsmall : n < 6084
    · rcases bounded_coverage n hn hsmall with h | h | ⟨d, hd, ht⟩
      · exact (hprime h).elim
      · exact scale (by omega) hdiv (ih _ hlt h)
      · exact scale (by omega) hd ht
    · have hq : 78 ≤ n / n.minFac := by
        by_contra! hq
        have hle := Nat.minFac_le_div (by omega) hprime
        have hprod := Nat.mul_div_cancel' hfac
        have hbound : n.minFac * (n / n.minFac) ≤ 77 * 77 :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      exact scale (by omega) hdiv (ih _ hlt hq)

/-- Tail representations need only be proved at prime indices. -/
def H1 : Prop := ∀ p : ℕ, 78 ≤ p → p.Prime → IsTerm p

/-- Of the 78 natural indices below the tail, exactly 35 are terms. -/
def H2 : Prop := by
  classical
  exact Nat.count IsTerm 78 = 35

private theorem count_tail [DecidablePred IsTerm] (ht : ∀ n, 78 ≤ n → IsTerm n) :
    ∀ k, 78 ≤ k → Nat.count IsTerm k = Nat.count IsTerm 78 + (k - 78) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Nat.count_succ, if_pos (ht _ hk), ih]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365020.main := by
  classical
  intro h1 h2
  have ht := prime_to_tail h1
  refine ⟨ht, ?_⟩
  intro n hn
  have hN : 78 ≤ n + 42 := by omega
  unfold H2 at h2
  have hc : Nat.count IsTerm (n+42) = n-1 := by
    have he := count_tail ht (n+42) hN
    omega
  unfold a
  rw [← hc, Nat.nth_count (ht _ hN)]

theorem converse : (type_of% @OMA.S_oeis_a365020.main) → H1 ∧ H2 := by
  classical
  rintro ⟨ht, ha⟩
  refine ⟨fun p hp _ => ht p hp, ?_⟩
  unfold H2
  have h := ha 36 (by decide)
  change Nat.nth IsTerm 35 = 78 at h
  have hi : {n : ℕ | IsTerm n}.Infinite := (Set.Ici_infinite 78).mono ht
  rw [← h]
  exact Nat.count_nth_of_infinite hi 35

end OMA.R_oeis_a365020_R2

import OMAReductions.R_oeis_a335360_R1

open OMA.S_oeis_a335360

/-- Trial division up to `37` decides primality below `38 ^ 2 = 1444`. -/
abbrev P (p : ℕ) : Prop := 2 ≤ p ∧ ∀ m, 2 ≤ m → m ≤ 37 → m < p → ¬ m ∣ p

theorem k (p : ℕ) (h : p < 1444) : p.Prime ↔ P p := by
  rw [Nat.prime_def_lt']
  refine and_congr_right fun _ => ⟨fun H m a _ c => H m a c, fun H m hm hmp hd => ?_⟩
  obtain ⟨c, rfl⟩ := hd
  rcases Nat.lt_or_ge 37 m with h37 | h37
  · exact H c (by nlinarith) (by nlinarith) (by nlinarith) ⟨m, mul_comm _ _⟩
  · exact H m hm h37 hmp ⟨c, rfl⟩

theorem e (n : ℕ) (h : n < 1444) : G n = ((Finset.range (n + 1)).filter
    (fun p => P p ∧ p ≠ 2 ∧ P (n - p) ∧ n - p ≠ 2 ∧ p ≤ n - p)).card := by
  unfold G
  congr 1
  apply Finset.filter_congr
  intro p hp
  rw [Finset.mem_range] at hp
  rw [k p (by omega), k (n - p) (by omega)]

theorem OMA.solution : OMA.R_oeis_a335360_R1.H1 := by
  show 1 ≤ 353 ∧ G (4 * 353) < G (2 * 353)
  exact ⟨by norm_num, by rw [e 1412 (by norm_num), e 706 (by norm_num)]; decide +kernel⟩

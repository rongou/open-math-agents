import OMAStatements.S_oeis_a109812

-- Credit: @JohannesDav
namespace OMA.R_oeis_a109812_R2

open OMA.S_oeis_a109812

private def admissible (L : List ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ L ∧ m &&& L.getLast! = 0}

private noncomputable def pick (L : List ℕ) := sInf (admissible L)

private theorem step (n : ℕ) : terms (n + 1) = terms n ++ [pick (terms n)] := rfl

@[simp] theorem length_terms (n : ℕ) : (terms n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [step, ih]

private theorem indexed_step (n : ℕ) : a (n + 2) = pick (terms n) := by
  simp only [a, Nat.add_succ_sub_one, step, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp)]
  simp

theorem indexed_last (n : ℕ) : (terms n).getLast! = a (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => rw [indexed_step, step, List.getLast!_eq_getLast?_getD, List.getLast?_concat]; rfl

private theorem last_mem_terms (n : ℕ) : (terms n).getLast! ∈ terms n := by
  cases n with
  | zero => simp [terms]
  | succ n => simp [step]

theorem below_missing_power {k : ℕ} (hk : 0 < k) (n : ℕ)
    (missing : 2 ^ k ∉ terms n) : ∀ x ∈ terms n, x < 2 ^ k := by
  induction n with
  | zero =>
    intro x hx
    simp [terms] at hx
    subst x
    exact one_lt_pow₀ (by decide) (by omega)
  | succ n ih =>
    rw [step] at missing ⊢
    simp only [List.mem_append, List.mem_singleton, not_or] at missing
    have prev := ih missing.1
    have disj : 2 ^ k &&& (terms n).getLast! = 0 := by
      rw [Nat.two_pow_and, Nat.testBit_eq_false_of_lt (prev _ (last_mem_terms n))]
      simp
    have le : pick (terms n) ≤ 2 ^ k :=
      Nat.sInf_le (s := admissible (terms n)) ⟨Nat.one_le_two_pow, missing.1, disj⟩
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact prev _ hx
    · simp only [List.mem_singleton] at hx
      omega

theorem indexed_mem (n : ℕ) : a (n + 1) ∈ terms n := indexed_last n ▸ last_mem_terms n



/-- A sufficiently large excursion before each selected all-ones value turns
a linear upper bound into arbitrarily long relative delays. -/
theorem delay_of_excursions (a : ℕ → ℕ)
    (excursions : ∀ H : ℕ, ∃ k i T : ℕ, 1 ≤ i ∧ i < T ∧
      H * 2 ^ k ≤ a i ∧ a T = 2 ^ (k + 1) - 1)
    (upper : ∃ C : ℝ, ∀ i : ℕ, 1 ≤ i → (a i : ℝ) ≤ C * i) :
    ∀ D : ℝ, 0 < D → ∃ n : ℕ, 1 ≤ n ∧ D * a n < n := by
  obtain ⟨C, hc⟩ := upper
  intro D hd
  obtain ⟨H, hH⟩ := exists_nat_gt (2 * D * (max C 1))
  obtain ⟨k, i, T, hi, hit, hlarge, hT⟩ := excursions H
  have hscale : (0 : ℝ) < 2 ^ k := by positivity
  have hl : (H : ℝ) * 2 ^ k ≤ a i := by exact_mod_cast hlarge
  have hpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbig : (a T : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
    have hb : a T ≤ 2 ^ k * 2 := by rw [hT, pow_succ]; omega
    exact_mod_cast (by simpa [Nat.mul_comm] using hb : a T ≤ 2 * 2 ^ k)
  have hsmall := mul_lt_mul_of_pos_right hH hscale
  have hu := (hc i hi).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg i))
  have hx := lt_of_lt_of_le hsmall (hl.trans hu)
  have hi' : (i : ℝ) < T := by exact_mod_cast hit
  refine ⟨T, by omega, ?_⟩
  apply lt_trans _ hi'
  apply lt_of_mul_lt_mul_right (a := max C 1) _ (le_of_lt hpos)
  calc
    D * (a T : ℝ) * max C 1 ≤ D * (2 * 2 ^ k) * max C 1 := by gcongr
    _ = 2 * D * max C 1 * 2 ^ k := by ring
    _ < max C 1 * i := hx
    _ = i * max C 1 := mul_comm _ _


/-- A dyadic record requires at least a constant fraction of its value in visits. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ k n : ℕ, 2 ^ k ∈ terms n → 2 ^ k ≤ C * (n + 1)

/-- Before an all-ones term the running maximum can exceed an arbitrarily large
multiple of the largest power of two in that term. -/
def H2 : Prop :=
  ∀ H : ℕ, ∃ k i T : ℕ, 1 ≤ i ∧ i < T ∧ H * 2 ^ k ≤ a i ∧ a T = 2 ^ (k + 1) - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109812.main := by
  rintro ⟨C, capacity⟩ excursions
  have upper : ∃ B : ℝ, ∀ i : ℕ, 1 ≤ i → (a i : ℝ) ≤ B * i := by
    refine ⟨2 * (C + 1 : ℕ), ?_⟩
    intro i hi
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    let v := a (n + 1)
    let k := Nat.log 2 v
    by_cases hz : v = 0
    · change (v : ℝ) ≤ _
      rw [hz, Nat.cast_zero]
      positivity
    have lo : 2 ^ k ≤ v := Nat.pow_log_le_self 2 hz
    have hv := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
    change v < 2 ^ (k + 1) at hv
    rw [pow_succ] at hv
    have dy : 2 ^ k ≤ (C + 1) * (n + 1) := by
      by_cases hk : k = 0
      · rw [hk, pow_zero]; exact Nat.mul_pos (by omega) (by omega)
      · have seen : 2 ^ k ∈ terms n := by
          by_contra miss
          exact (not_lt_of_ge lo) (below_missing_power (by omega) n miss v (indexed_mem n))
        exact (capacity k n seen).trans (Nat.mul_le_mul_right _ (by omega))
    have bd : a (n+1) ≤ (2 * (C + 1)) * (n+1) := by change v ≤ _; nlinarith
    exact_mod_cast bd
  exact ⟨upper, delay_of_excursions a excursions upper⟩

end OMA.R_oeis_a109812_R2

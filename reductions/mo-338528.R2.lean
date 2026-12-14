import OMAStatements.S_mo_338528

-- Credit: @bigdegenenergy

namespace OMA.R_mo_338528_R2

open OMA.S_mo_338528 (u)

/-- The values from 0 through 9 have already saturated their fibers. -/
def H1 : Prop :=
  ∀ v : ℕ, v < 10 → Set.ncard {n : ℕ | u n = v} = 2

/-- Above the verified range, each height has arbitrarily late positions free of
nonhorizontal lines determined by earlier graph points. -/
def H2 : Prop :=
  ∀ v : ℕ, 10 ≤ v → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ j < n, ∀ i < j, u i ≠ u j →
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((v : ℤ) - u j) * ((j : ℤ) - i)

section

private theorem prefix_bound (n : ℕ) : ∃ b : ℕ, ∀ i < n, u i ≤ b := by
  induction n with
  | zero => exact ⟨0, fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨max b (u n), fun i hi => ?_⟩
    by_cases e : i = n
    · subst i
      exact le_max_right _ _
    · exact (hb i (by omega)).trans (le_max_left _ _)

/-- At each index the recursion takes the least *admissible* height. To see that
an admissible height exists, choose one high enough above the entire prefix. -/
private theorem greedy (n : ℕ) : IsLeast
    {m : ℕ | ∀ j < n, ∀ i < j,
      ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((m : ℤ) - u j) * ((j : ℤ) - i)}
    (u n) := by
  rw [u.eq_def n]
  refine ⟨Nat.sInf_mem ?_, fun m hm => Nat.sInf_le hm⟩
  obtain ⟨b, hb⟩ := prefix_bound n
  refine ⟨b + b * n + 1, ?_⟩
  intro j hj i hi
  have hb' : (u j : ℤ) ≤ b := by exact_mod_cast hb j hj
  have hd : 0 ≤ (n : ℤ) - j := by omega
  have he : 1 ≤ (j : ℤ) - i := by omega
  have hz : 0 ≤ (b : ℤ) + (b : ℤ) * n + 1 - u j := by
    have := mul_nonneg (show (0 : ℤ) ≤ b by positivity) (show (0 : ℤ) ≤ n by positivity)
    linarith
  push_cast
  apply ne_of_lt
  calc
    ((u j : ℤ) - u i) * ((n : ℤ) - j) ≤ (b : ℤ) * ((n : ℤ) - j) :=
      mul_le_mul_of_nonneg_right (by omega) hd
    _ ≤ (b : ℤ) * n := mul_le_mul_of_nonneg_left (by omega) (by positivity)
    _ < ((b : ℤ) + (b : ℤ) * n + 1 - u j) * 1 := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left he hz

private theorem not_three {i j n v : ℕ} (hij : i < j) (hjn : j < n)
    (hi : u i = v) (hj : u j = v) (hn : u n = v) : False := by
  have h := (greedy n).1 j hjn i hij
  exact h (by rw [hi, hj, hn, sub_self, zero_mul, zero_mul])

private theorem pair_ncard {v i j : ℕ} (hij : i < j) (hi : u i = v) (hj : u j = v) :
    Set.ncard {n : ℕ | u n = v} = 2 := by
  refine Set.ncard_eq_two.mpr ⟨i, j, hij.ne, ?_⟩
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    by_contra! h
    by_cases hni : n < i
    · exact not_three hni hij hn hi hj
    · by_cases hnj : n < j
      · exact not_three (by omega) hnj hi hn hj
      · exact not_three hij (by omega) hi hj hn
  · rintro (rfl | rfl) <;> assumption

private theorem pair_of_ncard {v : ℕ} (h : Set.ncard {n : ℕ | u n = v} = 2) :
    ∃ i j : ℕ, i < j ∧ u i = v ∧ u j = v := by
  obtain ⟨i, j, hne, he⟩ := Set.ncard_eq_two.mp h
  have hi : u i = v := by
    change i ∈ {n : ℕ | u n = v}
    rw [he]
    simp
  have hj : u j = v := by
    change j ∈ {n : ℕ | u n = v}
    rw [he]
    simp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j, hlt, hi, hj⟩
  · exact ⟨j, i, hgt, hj, hi⟩

private theorem cutoff (v : ℕ) (h : ∀ w < v, Set.ncard {n : ℕ | u n = w} = 2) :
    ∃ N : ℕ, ∀ w < v, ∃ i j : ℕ, i < j ∧ j < N ∧ u i = w ∧ u j = w := by
  induction v with
  | zero => exact ⟨0, fun w hw => by omega⟩
  | succ v ih =>
    obtain ⟨N, hN⟩ := ih (fun w hw => h w (by omega))
    obtain ⟨i, j, hij, hi, hj⟩ := pair_of_ncard (h v (by omega))
    refine ⟨max N (j + 1), fun w hw => ?_⟩
    by_cases e : w = v
    · subst w
      exact ⟨i, j, hij, (Nat.lt_succ_self _).trans_le (le_max_right _ _), hi, hj⟩
    · obtain ⟨a, b, hab, hb, ha, hbw⟩ := hN w (by omega)
      exact ⟨a, b, hab, hb.trans_le (le_max_left _ _), ha, hbw⟩

/-- Induct on the height. After the cutoff for the lower heights, a free
position at the current height must be selected unless it is horizontally
blocked. That horizontal obstruction already supplies the required pair. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_338528.main := by
  intro hsmall hfree v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_cases hv : v < 10
    · exact hsmall v hv
    by_cases hp : ∃ i j : ℕ, i < j ∧ u i = v ∧ u j = v
    · obtain ⟨i, j, hij, hi, hj⟩ := hp
      exact pair_ncard hij hi hj
    obtain ⟨N, hN⟩ := cutoff v ih
    have select (n : ℕ) (hn : N ≤ n)
        (hf : ∀ j < n, ∀ i < j, u i ≠ u j →
          ((u j : ℤ) - u i) * ((n : ℤ) - j) ≠ ((v : ℤ) - u j) * ((j : ℤ) - i)) :
        u n = v := by
      apply le_antisymm
      · apply (greedy n).2
        intro j hj i hi
        by_cases e : u i = u j
        · intro hit
          rw [e, sub_self, zero_mul] at hit
          have hji : (j : ℤ) - i ≠ 0 := by omega
          have hzero : (v : ℤ) - u j = 0 :=
            (mul_eq_zero.mp hit.symm).resolve_right hji
          have hjv : u j = v := by omega
          exact hp ⟨i, j, hi, e.trans hjv, hjv⟩
        · exact hf j hj i hi e
      · by_contra! hlt
        obtain ⟨i, j, hij, hj, hi, hjv⟩ := hN (u n) hlt
        exact not_three hij (hj.trans_le hn) hi hjv rfl
    obtain ⟨a, ha, hfa⟩ := hfree v (by omega) N
    obtain ⟨b, hb, hfb⟩ := hfree v (by omega) (a + 1)
    exact pair_ncard (show a < b by omega) (select a ha hfa) (select b (by omega) hfb)

end

end OMA.R_mo_338528_R2

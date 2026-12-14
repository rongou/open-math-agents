import OMAStatements.S_oeis_a335624

namespace OMA.R_oeis_a335624_R1

open OMA.S_oeis_a335624

def H1 : Prop := ∀ n : ℕ, ¬ 8 ∣ n → 0 < a n

def H2 : Prop := ∀ m : ℕ, m % 2 = 1 → a (8 * m) = 0 → m ∈ ({1, 3, 5, 43} : Finset ℕ)

def H3 : Prop := ∀ n : ℕ, a n ≤ a (16 * n) ∧ (2 ∣ n → a (16 * n) = a n)

def H4 : Prop := ∀ m ∈ ({1, 3, 5, 43} : Finset ℕ), a (8 * m) = 0

theorem a_zero_pos : 0 < a 0 := by
  have hfin : {t : ℕ × ℕ × ℕ × ℕ | P 0 t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply (Set.finite_singleton ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ))).subset
    rintro ⟨x, y, z, w⟩ ⟨-, h⟩
    dsimp only at h
    obtain ⟨hx, hy, hz, hw⟩ : x ^ 2 = 0 ∧ y ^ 2 = 0 ∧ z ^ 2 = 0 ∧ w ^ 2 = 0 := by omega
    rw [pow_eq_zero_iff two_ne_zero] at hx hy hz hw
    subst hx hy hz hw
    rfl
  exact (Set.ncard_pos hfin).mpr ⟨(0, 0, 0, 0), ⟨0, rfl⟩, rfl⟩

theorem zero_set (pos : H1) (core : H2) (scale : H3) :
    ∀ n : ℕ, a n = 0 → ∃ k m : ℕ, m ∈ ({1, 3, 5, 43} : Finset ℕ) ∧ n = 2 ^ (4 * k + 3) * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd h (Nat.pos_iff_ne_zero.mp a_zero_pos)
    by_cases h8 : 8 ∣ n
    · obtain ⟨q, rfl⟩ := h8
      rcases Nat.mod_two_eq_zero_or_one q with hq | hq
      · obtain ⟨r, rfl⟩ : 2 ∣ q := Nat.dvd_of_mod_eq_zero hq
        have e : 8 * (2 * r) = 16 * r := by ring
        rw [e] at h
        rcases Nat.mod_two_eq_zero_or_one r with hr | hr
        · have hr0 : a r = 0 := by
            rw [← (scale r).2 (Nat.dvd_of_mod_eq_zero hr)]
            exact h
          obtain ⟨k, m, hm, hk⟩ := ih r (by omega) hr0
          exact ⟨k + 1, m, hm, by rw [hk]; ring⟩
        · have hle := (scale r).1
          have hpos := pos r (by omega)
          omega
      · exact ⟨0, q, core q hq h, by ring⟩
    · exact absurd h (Nat.pos_iff_ne_zero.mp (pos n h8))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a335624.main := by
  intro pos core scale exc
  refine ⟨pos, fun n => ⟨zero_set pos core scale n, ?_⟩⟩
  rintro ⟨k, m, hm, rfl⟩
  induction k with
  | zero => simpa using exc m hm
  | succ k ihk =>
    have e : 2 ^ (4 * (k + 1) + 3) * m = 16 * (2 ^ (4 * k + 3) * m) := by ring
    rw [e, (scale (2 ^ (4 * k + 3) * m)).2 (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) m)]
    exact ihk

end OMA.R_oeis_a335624_R1

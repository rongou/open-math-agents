import OMAReductions.R_oeis_a120561_R1
import Mathlib

namespace A120561H1

open OMA.S_oeis_a120561

theorem rec2 (k : ℕ) : lucas (k + 2) = lucas (k + 1) + lucas k := by
  first
    | rfl
    | simp [lucas]

theorem recZ (k : ℕ) : (lucas (k + 2) : ℤ) = lucas (k + 1) + lucas k := by
  rw [rec2 k]
  push_cast
  ring

theorem lucas_pos : ∀ n : ℕ, 0 < lucas n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    rw [rec2 n]
    have := lucas_pos n
    omega

theorem lucas_lt (n : ℕ) : lucas (n + 1) < lucas (n + 2) := by
  rw [rec2 n]
  have := lucas_pos n
  omega

theorem mono {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : lucas a < lucas b := by
  have hs : StrictMono (fun n => lucas (n + 1)) :=
    strictMono_nat_of_lt_succ (fun n => lucas_lt n)
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  exact hs (by omega)

theorem ident : ∀ m n : ℕ,
    (lucas m : ℤ) * lucas (n + m) = lucas (n + 2 * m) + (-1) ^ m * lucas n
  | 0, n => by
    have h0 : lucas 0 = 2 := rfl
    simp only [h0, Nat.add_zero, Nat.mul_zero, pow_zero]
    push_cast
    ring
  | 1, n => by
    have h1 : lucas 1 = 1 := rfl
    simp only [h1, show n + 2 * 1 = n + 2 by ring, pow_one]
    rw [recZ n]
    push_cast
    ring
  | m + 2, n => by
    have h1 := ident (m + 1) (n + 1)
    rw [show n + 1 + (m + 1) = n + (m + 2) by ring,
      show n + 1 + 2 * (m + 1) = n + 2 * m + 3 by ring] at h1
    have h0 := ident m (n + 2)
    rw [show n + 2 + m = n + (m + 2) by ring,
      show n + 2 + 2 * m = n + 2 * m + 2 by ring] at h0
    have r1 := recZ m
    have r2 := recZ (n + 2 * m + 2)
    rw [show n + 2 * m + 2 + 2 = n + 2 * m + 4 by ring,
      show n + 2 * m + 2 + 1 = n + 2 * m + 3 by ring] at r2
    have r3 := recZ n
    rw [show n + 2 * (m + 2) = n + 2 * m + 4 by ring]
    linear_combination (lucas (n + (m + 2)) : ℤ) * r1 + h1 + h0 - r2 + (-1 : ℤ) ^ m * r3

theorem dvdL (m : ℕ) : ∀ j : ℕ, (lucas m : ℤ) ∣ lucas ((2 * j + 1) * m)
  | 0 => by simp
  | j + 1 => by
    have ih := dvdL m j
    have h := ident m ((2 * j + 1) * m)
    have e1 : (2 * (j + 1) + 1) * m = (2 * j + 1) * m + 2 * m := by ring
    have e : (lucas ((2 * j + 1) * m + 2 * m) : ℤ) =
        lucas m * lucas ((2 * j + 1) * m + m) - (-1) ^ m * lucas ((2 * j + 1) * m) := by
      linarith [h]
    rw [e1, e]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

end A120561H1

theorem OMA.solution : OMA.R_oeis_a120561_R1.H1 := by
  intro n hp
  by_cases hn0 : n = 0
  · exact Or.inr (Or.inl hn0)
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd n with ⟨k, hk⟩ | ⟨p, hpp, hpn, hpodd⟩
  · exact Or.inr (Or.inr ⟨k, hk⟩)
  by_cases hnp : n.Prime
  · exact Or.inl hnp
  exfalso
  obtain ⟨m, rfl⟩ := hpn
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn0 (Nat.mul_zero p)
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [Nat.mul_one] at hnp
    exact hnp hpp
  obtain ⟨j, hj⟩ := hpodd
  have hdvd : (OMA.S_oeis_a120561.lucas m : ℤ) ∣ OMA.S_oeis_a120561.lucas (p * m) := by
    rw [hj]
    exact A120561H1.dvdL m j
  have hdvd' : OMA.S_oeis_a120561.lucas m ∣ OMA.S_oeis_a120561.lucas (p * m) := by exact_mod_cast hdvd
  have h2 : OMA.S_oeis_a120561.lucas 2 = 3 := by decide
  have h3 : 3 ≤ OMA.S_oeis_a120561.lucas m := by
    rcases Nat.lt_or_ge 2 m with h | h
    · have := A120561H1.mono (by norm_num) h
      omega
    · have hm2 : m = 2 := by omega
      subst hm2
      omega
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hpm : m < p * m := by
    have := hpp.two_le
    nlinarith
  have hlt : OMA.S_oeis_a120561.lucas m < OMA.S_oeis_a120561.lucas (p * m) := A120561H1.mono (by omega) hpm
  rcases Nat.Prime.eq_one_or_self_of_dvd hp _ hdvd' with h | h <;> omega

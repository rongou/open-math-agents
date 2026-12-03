import OMAStatements.S_oeis_a337036

-- Problem: A337036: both conjectures are false
-- Credit: @renatocastro33
-- Counterexample: 54101, 56503, 69709 are primes and 1 + 54101^3 + 56503^3 = 69709^3.
-- For their product m the divisors that occur are exactly the first 4 of 8, and m is odd.

namespace OMA.A337036

open OMA.S_oeis_a337036

def m : ℕ := 54101 * 56503 * 69709

def S : Finset ℕ := {1, 54101, 56503, 69709, 3056868803, 3771326609, 3938767627, 213091267388327}

theorem mem_S (d : ℕ) : d ∈ m.divisors ↔ d ∈ S := by
  have p1 : Nat.Prime 54101 := by norm_num
  have p2 : Nat.Prime 56503 := by norm_num
  have p3 : Nat.Prime 69709 := by norm_num
  constructor
  · intro h
    have hd : d ∣ 54101 * 56503 * 69709 := Nat.dvd_of_mem_divisors h
    obtain ⟨u, c, hu, hc, rfl⟩ := (Nat.dvd_mul).mp hd
    obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).mp hu
    rcases (Nat.dvd_prime p1).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime p2).mp hb with rfl | rfl <;>
      rcases (Nat.dvd_prime p3).mp hc with rfl | rfl <;> decide +kernel
  · intro h
    rw [Nat.mem_divisors]
    refine ⟨?_, by norm_num [m]⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [m]

theorem only : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x ^ 3 + y ^ 3 + z ^ 3 = w ^ 3 →
    x ≤ 69709 ∧ y ≤ 69709 ∧ z ≤ 69709 ∧ w ≤ 69709 := by decide +kernel

theorem le_of_mem (d : ℕ) (h : d ∈ U m) : d ≤ 69709 := by
  unfold U at h
  rw [Finset.mem_filter] at h
  obtain ⟨-, x, hx, y, hy, z, hz, w, hw, e, hor⟩ := h
  rw [mem_S] at hx hy hz hw
  obtain ⟨b1, b2, b3, b4⟩ := only x hx y hy z hz w hw e
  rcases hor with rfl | rfl | rfl | rfl <;> assumption

theorem mem_of_le (d : ℕ) (h : d ∈ m.divisors) (hle : d ≤ 69709) : d ∈ U m := by
  unfold U
  rw [Finset.mem_filter]
  refine ⟨h, 1, (mem_S 1).mpr (by decide), 54101, (mem_S _).mpr (by decide), 56503,
    (mem_S _).mpr (by decide), 69709, (mem_S _).mpr (by decide), by norm_num, ?_⟩
  rw [mem_S] at h
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem term : IsTerm m := by
  refine ⟨⟨1, mem_of_le 1 ((mem_S 1).mpr (by decide)) (by norm_num)⟩, ?_, ?_⟩
  · intro h
    have hm : m ∈ m.divisors := Nat.mem_divisors_self m (by norm_num [m])
    rw [← h] at hm
    have := le_of_mem m hm
    norm_num [m] at this
  · intro d hd e he hle
    exact mem_of_le e he (hle.trans (le_of_mem d hd))

end OMA.A337036

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337036.main) := by
  intro h
  have := h.1 OMA.A337036.m OMA.A337036.term
  norm_num [OMA.A337036.m] at this

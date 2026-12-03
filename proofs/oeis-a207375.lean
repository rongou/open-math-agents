import OMAStatements.S_oeis_a207375
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace OMA.P_oeis_a207375

open OMA.S_oeis_a207375

private lemma lower_mem {n : ℕ} (hn : 1 ≤ n) :
    lowerCentral n ∈ n.divisors.filter fun d => d * d ≤ n := by
  have hne : (n.divisors.filter fun d => d * d ≤ n).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩, by omega⟩⟩
  obtain ⟨m, hm⟩ := Finset.max_of_nonempty hne
  rw [lowerCentral, hm]; exact Finset.mem_of_max hm

private lemma upper_mem {n : ℕ} (hn : 1 ≤ n) :
    upperCentral n ∈ n.divisors.filter fun d => n ≤ d * d := by
  have hne : (n.divisors.filter fun d => n ≤ d * d).Nonempty :=
    ⟨n, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩, by nlinarith⟩⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  rw [upperCentral, hm]; exact Finset.mem_of_min hm

private lemma upper_le {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n) (hsq : n ≤ d * d) :
    upperCentral n ≤ d := by
  have hmem : d ∈ n.divisors.filter fun x => n ≤ x * x :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, by omega⟩, hsq⟩
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty ⟨d, hmem⟩
  rw [upperCentral, hm]; exact Finset.min_le_of_eq hmem hm

private lemma upper_prime {p : ℕ} (hp : p.Prime) : upperCentral p = p := by
  have hm := Finset.mem_filter.mp (upper_mem hp.one_lt.le)
  rcases hp.eq_one_or_self_of_dvd _ (Nat.mem_divisors.mp hm.1).1 with h1 | h
  · have := hp.two_le; nlinarith
  · exact h

private lemma exists_prime_gt {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) :
    ∃ p : ℕ, 1 ≤ p ∧ p < n ∧ upperCentral n < upperCentral p := by
  set q := n.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqsq : q * q ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hqd : q * (n / q) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hle_half : upperCentral n ≤ n / 2 := by
    have h1 := upper_le (by omega) ⟨q, by rw [mul_comm, hqd]⟩ (by nlinarith : n ≤ (n / q) * (n / q))
    have hq2 : 2 ≤ q := hq.two_le
    have : 2 * (n / q) ≤ n := by nlinarith
    omega
  have hn4 : 4 ≤ n := by
    by_contra h; interval_cases n
    · exact hnp Nat.prime_two
    · exact hnp Nat.prime_three
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hpn : p < n := lt_of_le_of_ne (by omega) fun h => hnp (h ▸ hp)
  exact ⟨p, hp.one_lt.le, hpn, by rw [upper_prime hp]; omega⟩

theorem main_proof : type_of% @OMA.S_oeis_a207375.main := by
  have hlu : ∀ {n : ℕ}, 1 ≤ n → lowerCentral n ≤ upperCentral n := fun hn => by
    have h1 := (Finset.mem_filter.mp (lower_mem hn)).2
    have h2 := (Finset.mem_filter.mp (upper_mem hn)).2
    nlinarith
  refine ⟨fun _ => hlu, fun n hn => ?_, fun n hn => ⟨fun hrec => ?_, ?_⟩⟩
  · by_cases hp : n.Prime
    · have hl : lowerCentral n = 1 := by
        have hm := Finset.mem_filter.mp (lower_mem hp.one_lt.le)
        rcases hp.eq_one_or_self_of_dvd _ (Nat.mem_divisors.mp hm.1).1 with h1 | h
        · exact h1
        · have := hp.two_le; nlinarith
      have hu1 : upperCentral 1 = 1 :=
        Nat.eq_one_of_dvd_one (Nat.mem_divisors.mp (Finset.mem_filter.mp (upper_mem le_rfl)).1).1
      exact ⟨1, le_rfl, hp.one_lt, by rw [hl, hu1]⟩
    · obtain ⟨p, hp1, hpn, hlt⟩ := exists_prime_gt hn hp
      exact ⟨p, hp1, hpn, (hlu (by omega)).trans hlt.le⟩
  · by_cases hn1 : n = 1
    · exact Or.inl hn1
    · right; by_contra hnp
      obtain ⟨p, hp1, hpn, hlt⟩ := exists_prime_gt (by omega) hnp
      have := hrec p hp1 hpn; omega
  · rintro (rfl | hp) m hm1 hmlt
    · omega
    · rw [upper_prime hp]
      exact (upper_le hm1 (dvd_refl m) (by nlinarith)).trans_lt hmlt

end OMA.P_oeis_a207375

theorem OMA.solution : type_of% @OMA.S_oeis_a207375.main := OMA.P_oeis_a207375.main_proof

import OMAStatements.S_oeis_a296306
import Mathlib

open OMA.S_oeis_a296306 Finset Nat ArithmeticFunction

theorem A1 (k e m : ℕ) (hm : Odd m) :
    oddSum k (2 ^ e * m) = sigma k m ∧ sigma k (2 ^ e * m) = sigma k (2 ^ e) * sigma k m := by
  refine ⟨?_, isMultiplicative_sigma.map_mul_of_coprime (Coprime.pow_left e (coprime_two_left.2 hm))⟩
  rw [oddSum, sigma_apply]
  congr 1
  ext d
  simp only [mem_filter, mem_divisors]
  exact ⟨fun ⟨⟨hd, _⟩, hdo⟩ => ⟨(Coprime.pow_right e (coprime_two_right.2 hdo)).dvd_of_dvd_mul_left hd, hm.pos.ne'⟩,
    fun ⟨hd, _⟩ => ⟨⟨hd.mul_left _, by simp [hm.pos.ne']⟩, hm.of_dvd_nat hd⟩⟩

theorem A2 (e m : ℕ) (hm : Odd m) : a (2 ^ e * m) = geometric (e + 1) := by
  rw [a, (A1 2 e m hm).1, (A1 2 e m hm).2, Nat.mul_div_cancel _ (sigma_pos_iff.2 hm.pos),
    sigma_apply_prime_pow prime_two, geometric]
  simp_rw [pow_mul']
  exact geomSum_eq (by norm_num) _

theorem OMA.solution : type_of% @OMA.S_oeis_a296306.main := by
  refine ⟨fun k n hn => ?_, ⟨fun n hn => ?_, fun j hj => ?_⟩, fun h hh i hi hih => ?_⟩
  · obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hn.ne'
    rw [(A1 k e m hm).1, (A1 k e m hm).2]
    exact dvd_mul_left _ _
  · obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hn.ne'
    exact ⟨e + 1, by omega, A2 e m hm⟩
  · simpa [Nat.sub_add_cancel hj] using A2 (j - 1) 1 odd_one
  · obtain ⟨e, m, hm, rfl⟩ := exists_eq_two_pow_mul_odd hi.ne'
    have heh : e < h := (Nat.pow_lt_pow_iff_right (by norm_num)).1 ((Nat.le_mul_of_pos_right _ hm.pos).trans_lt hih)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le heh.le
    rw [pow_add] at hih ⊢
    rw [← Nat.mul_sub, A2 e m hm,
      A2 e _ (Nat.Even.sub_odd (Nat.lt_of_mul_lt_mul_left hih).le ((even_pow' (by omega)).2 even_two) hm)]

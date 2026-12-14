import OMAReductions.R_Erdos890_erdos_890_parts_a_R1

open Finset

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_a_R1.H2 := by
  classical
  intro k hk B
  let r (p : ℕ) : ZMod p := if p ≤ k then 1 else ((k.factorial ^ 2 : ℕ) : ZMod p)⁻¹
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset (fun p => (r p).val) id ((range (B+1)).filter Nat.Prime) (fun p hp => (mem_filter.1 hp).2.ne_zero) fun p hp q hq hpq => (Nat.coprime_primes (mem_filter.1 hp).2 (mem_filter.1 hq).2).2 hpq
  refine ⟨a, B.factorial, Nat.factorial_pos _, fun j p hp hB => ?_⟩
  have := Fact.mk hp
  have hmod : (a : ZMod p) + B.factorial * j = r p := by
    simpa [(ZMod.natCast_eq_zero_iff _ p).2 (hp.dvd_factorial.2 hB)] using (ZMod.natCast_eq_natCast_iff a _ p).2 (ha p (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩))
  simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hmod]
  have hi i (hi : 0 < i) (hik : i < k) : i ∣ k.factorial ^ 2 := (Nat.dvd_factorial hi hik.le).trans (dvd_pow_self _ two_ne_zero)
  by_cases hs : p ≤ k
  · refine ⟨by simp [r, hs], fun i h1 h2 => ?_⟩
    rw [(ZMod.natCast_eq_zero_iff _ p).2 ((hp.dvd_factorial.2 hs).trans (Nat.dvd_div_of_mul_dvd (by rw [sq]; exact mul_dvd_mul_right (Nat.dvd_factorial h1 h2.le) _)))]
    simp
  have hF : (k.factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => hs (hp.dvd_factorial.1 h)
  refine ⟨by simp [r, hs, hF], fun i h1 h2 => ?_⟩
  have h3 : ∀ m, 0 < m → m ≤ k → (m : ZMod p) ≠ 0 := fun m h h' => by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h'' => hs (by linarith [Nat.le_of_dvd h h''])
  rw [Nat.cast_div (hi i h1 h2) (h3 i h1 h2.le)]
  simp only [r, hs, if_false]
  rw [div_mul_eq_mul_div, mul_inv_cancel₀ (by simpa using hF), div_add_one (h3 i h1 h2.le)]
  exact div_ne_zero (by exact_mod_cast h3 (1 + i) (by omega) (by omega)) (h3 i h1 h2.le)

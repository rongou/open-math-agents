import OMAStatements.S_oeis_a016054

open Filter Topology
open OMA.S_oeis_a016054

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a016054.main) := by
  have hval : primeValues 4 = {5} := by
    ext v
    constructor
    · intro hv
      rcases hv with ⟨hvprime, p, hp, _, hvrep⟩
      by_cases hp2 : p = 2
      · subst p
        have hv5 : v = 5 := by
          norm_num [repunit] at hvrep
          exact_mod_cast hvrep
        exact Set.mem_singleton_iff.mpr hv5
      · exfalso
        have hp3 : 3 ≤ p := by
          have h := hp.two_le
          omega
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
        have hpform : p = 2 * k + 1 := by omega
        let n : ℕ := 2 ^ p
        have hn : 8 ≤ n := by
          dsimp [n]
          calc
            8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp3
        have hnpow : n = 2 * 4 ^ k := by
          dsimp [n]
          rw [hpform]
          calc
            2 ^ (2 * k + 1) = 2 ^ (2 * k) * 2 := by rw [pow_succ]
            _ = (2 ^ 2) ^ k * 2 := by rw [pow_mul]
            _ = 4 ^ k * 2 := by norm_num
            _ = 2 * 4 ^ k := by rw [Nat.mul_comm]
        have h3 : 3 ∣ n + 1 := by
          rw [hnpow]
          apply Nat.dvd_of_mod_eq_zero
          simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
        obtain ⟨c, hc⟩ := h3
        have hc3 : 3 ≤ c := by omega
        have hncast : (n : ℤ) = (2 : ℤ) ^ p := by
          simp [n]
        have hpow : (4 : ℤ) ^ p = (n : ℤ) ^ 2 := by
          rw [hncast]
          calc
            (4 : ℤ) ^ p = ((2 : ℤ) ^ 2) ^ p := by norm_num
            _ = (2 : ℤ) ^ (2 * p) := by rw [pow_mul]
            _ = (2 : ℤ) ^ (p * 2) := by rw [Nat.mul_comm 2 p]
            _ = ((2 : ℤ) ^ p) ^ 2 := by rw [pow_mul]
        have hrep : repunit 4 p = (((n - 1) * c : ℕ) : ℤ) := by
          have hn1 : 1 ≤ n := by omega
          have hcc : (n : ℤ) + 1 = 3 * (c : ℤ) := by
            exact_mod_cast hc
          have hid : (n : ℤ) ^ 2 - 1 =
              3 * (((n : ℤ) - 1) * (c : ℤ)) := by
            calc
              (n : ℤ) ^ 2 - 1 = ((n : ℤ) - 1) * ((n : ℤ) + 1) := by ring
              _ = 3 * (((n : ℤ) - 1) * (c : ℤ)) := by rw [hcc]; ring
          unfold repunit
          norm_num
          rw [hpow]
          rw [Nat.cast_sub hn1, Nat.cast_one]
          rw [hid]
          omega
        have hvnat : v = (n - 1) * c := by
          have hvi : (v : ℤ) = (((n - 1) * c : ℕ) : ℤ) := hvrep.trans hrep
          exact_mod_cast hvi
        have hdvd : n - 1 ∣ v := ⟨c, hvnat⟩
        have hone : n - 1 = 1 ∨ n - 1 = v :=
          hvprime.eq_one_or_self_of_dvd (n - 1) hdvd
        have hna : 7 ≤ n - 1 := by omega
        rcases hone with h | h
        · omega
        · nlinarith
    · intro hv
      have hv5 : v = 5 := Set.mem_singleton_iff.mp hv
      subst v
      refine ⟨by norm_num, 2, by norm_num, Or.inl (by norm_num), ?_⟩
      norm_num [repunit]
  have hne : (primeValues (4 : ℤ)).Nonempty := by
    rw [hval]
    exact ⟨5, by simp⟩
  have hcount (x : ℝ) (hx : 5 ≤ x) : primeCount 4 x = 1 := by
    unfold primeCount
    rw [hval]
    have hset : ({5} : Set ℕ) ∩ {v : ℕ | (v : ℝ) ≤ x} = {5} := by
      apply Set.inter_eq_left.mpr
      intro v hv
      have hv5 : v = 5 := Set.mem_singleton_iff.mp hv
      subst v
      simpa using hx
    rw [hset]
    simp
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlogb : Tendsto (Real.logb (4 : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 (fun A => ?_)
    have hev : ∀ᶠ x : ℝ in atTop, A * Real.log 4 ≤ Real.log x :=
      (tendsto_atTop.1 Real.tendsto_log_atTop) (A * Real.log 4)
    filter_upwards [hev] with x hx
    rw [Real.logb]
    exact (le_div_iff₀ hlog4).2 hx
  have hD : Tendsto (fun x : ℝ => Real.logb 4 (Real.logb 4 x)) atTop atTop := by
    simpa only [Function.comp_def] using hlogb.comp hlogb
  have hinv : Tendsto (fun x : ℝ => 1 / Real.logb 4 (Real.logb 4 x)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hD
  have hev :
      (fun x : ℝ => (primeCount 4 x : ℝ) / Real.logb 4 (Real.logb 4 x)) =ᶠ[atTop]
        (fun x : ℝ => 1 / Real.logb 4 (Real.logb 4 x)) := by
    filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx
    rw [hcount x hx]
    norm_num
  have hzero :
      Tendsto (fun x : ℝ => (primeCount 4 x : ℝ) / Real.logb 4 (Real.logb 4 x))
        atTop (𝓝 0) :=
    hinv.congr' hev.symm
  intro hconjecture
  have h := hconjecture (4 : ℤ) (by norm_num) hne
  norm_num at h
  have heq : Real.exp Real.eulerMascheroniConstant = 0 :=
    tendsto_nhds_unique h hzero
  have hpos := Real.exp_pos Real.eulerMascheroniConstant
  linarith

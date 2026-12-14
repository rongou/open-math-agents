import OMAStatements.S_mo_31836
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.DiophantineApproximation.Basic

open OMA.S_mo_31836

theorem OMA.solution : type_of% @OMA.S_mo_31836.main := by
  intro χ ε hε
  let t : ℝ := 2 * Real.pi
  have ht : 0 < t := by dsimp [t]; positivity
  let N : ℕ := ⌈t / ε⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (div_pos ht hε)
  have hN₁ : t / ε ≤ (N : ℝ) := Nat.le_ceil _
  have hN₂ : (N : ℝ) < t / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  let L := Nat.lcmUpto N
  have hL : 0 < L := Nat.lcmUpto_pos N
  let z := χ (L : ℚ)⁻¹
  let a : ℝ := Complex.arg (z : ℂ)
  have hz : Circle.exp a = z := by
    apply Circle.ext
    rw [Circle.coe_exp]
    have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h
  obtain ⟨k, hk, hkN, hp⟩ :=
    Real.exists_nat_abs_mul_sub_round_le (a / t) hN
  let j : ℤ := round ((k : ℝ) * (a / t))
  have hj : Circle.exp ((j : ℝ) * t) = 1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Circle.coe_one]
    convert Complex.exp_int_mul_two_pi_mul_I j using 1
    push_cast
    dsimp [t]
    push_cast
    ring
  have hangle : |(k : ℝ) * a - (j : ℝ) * t| < ε := by
    have he : (k : ℝ) * a - (j : ℝ) * t =
        t * ((k : ℝ) * (a / t) - (j : ℝ)) := by
      field_simp
    rw [he, abs_mul, abs_of_pos ht]
    have hmul := mul_le_mul_of_nonneg_left hp ht.le
    have hb : t * (1 / ((N : ℝ) + 1)) < ε := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)]
      have hh := (div_le_iff₀ hε).mp hN₁
      nlinarith
    exact hmul.trans_lt hb
  have hsmall : ‖((z ^ k : Circle) : ℂ) - 1‖ < ε := by
    have he : Circle.exp ((k : ℝ) * a - (j : ℝ) * t) = z ^ k := by
      rw [Circle.exp_sub, hj, div_one, Circle.exp_natCast_mul, hz]
    rw [← he, Circle.coe_exp, mul_comm]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_lt (by
      simpa [Real.norm_eq_abs] using hangle)
  have hd : k ∣ L := by
    change k ∣ (Finset.Icc 1 N).lcm id
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk, hkN⟩)
  obtain ⟨n, hn⟩ := hd
  have hnpos : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hn
    omega
  have hnL : n ≤ L := by
    rw [hn]
    exact Nat.le_mul_of_pos_left _ hk
  have hbound : (L : ℝ) ≤ Real.exp ((Real.log 4 + 4) * (t / ε + 1)) := by
    have hlog := Chebyshev.psi_le_const_mul_self (x := (N : ℝ)) (by positivity)
    rw [Chebyshev.psi_eq_log_lcmUpto] at hlog
    have hlog' : Real.log (L : ℝ) ≤ (Real.log 4 + 4) * (t / ε + 1) :=
      hlog.trans (mul_le_mul_of_nonneg_left hN₂.le (by positivity))
    rw [← Real.exp_log (show 0 < (L : ℝ) by exact_mod_cast hL)]
    exact Real.exp_le_exp.mpr hlog'
  refine ⟨n, hnpos, (show (n : ℝ) ≤ (L : ℝ) by exact_mod_cast hnL).trans hbound, ?_⟩
  have hq : (n : ℚ)⁻¹ = k • (L : ℚ)⁻¹ := by
    rw [hn, Nat.cast_mul, nsmul_eq_mul]
    field_simp
  rw [hq, χ.map_nsmul_eq_pow]
  exact hsmall

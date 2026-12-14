import OMAStatements.S_oeis_a133361

namespace A133361

open OMA.S_oeis_a133361 Filter Topology

def Good (k m : ℕ) : Prop :=
  2 * 10 ^ k ≤ m ∧ m < 10 ^ (k + 1) ∧ 1 ≤ m % 10 ∧ m % 10 ≤ 8

theorem step {k m : ℕ} (h : Good k m) : Good (k + 1) (reverse (9 * m)) := by
  obtain ⟨hm, hm', hr, hr'⟩ := h
  let t := 9 * m
  let p := 10 ^ (k + 1)
  have ht : p ≤ t := by dsimp [p, t]; rw [pow_succ]; omega
  have ht' : t < 9 * p := by dsimp [t, p]; omega
  have hlen : (Nat.digits 10 t).length = k + 2 := by
    have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) t).2 ht
    have hu := (Nat.digits_length_le_iff (k := k + 2) (by decide : 1 < 10) t).2
      (by change t < 10 ^ ((k + 1) + 1); rw [pow_succ]; change t < p * 10; omega)
    omega
  obtain ⟨u, l, hd⟩ : ∃ u l, Nat.digits 10 t = u :: l := by
    cases he : Nat.digits 10 t with
    | nil => simp [he] at hlen
    | cons u l => exact ⟨u, l, rfl⟩
  have hl : l.length = k + 1 := by simpa [hd] using hlen
  have hu : 2 ≤ u := by
    have hunit (r : ℕ) (ha : 1 ≤ r) (hb : r ≤ 8) : 2 ≤ (9 * r) % 10 := by
      interval_cases r <;> decide
    have hue : u = t % 10 := by
      simpa [hd] using (Nat.head!_digits (n := t) (by decide : 10 ≠ 1))
    rw [hue, show t % 10 = (9 * (m % 10)) % 10 from Nat.mul_mod 9 m 10]
    exact hunit _ hr hr'
  have hp : 0 < p := by positivity
  have hlead : t / p < 9 :=
    (Nat.div_lt_iff_lt_mul hp).2 (by simpa [Nat.mul_comm] using ht')
  have hend : reverse t % 10 = t / p := by
    have hi : 0 + (k + 1) + 1 = (Nat.digits 10 t).length := by omega
    have hm : t / 10 ^ (k + 1) < 10 := hlead.trans (by decide)
    rw [reverse, Nat.ofDigits_mod_eq_head!, List.head!_eq_getElem!,
      List.getElem!_eq_getElem?_getD, List.getElem?_reverse' hi]
    change ((Nat.digits 10 t)[k + 1]?).getD 0 % 10 = _
    rw [← List.getD_eq_getElem?_getD, Nat.getD_digits _ _ (by decide),
      Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hm]
  change Good (k + 1) (reverse t)
  refine ⟨?_, ?_, ?_⟩
  · rw [reverse, hd, Nat.ofDigits_reverse_cons, hl]
    have := Nat.mul_le_mul_left p hu
    change 2 * p ≤ Nat.ofDigits 10 l.reverse + p * u
    omega
  · have hdigs : ∀ x ∈ (Nat.digits 10 t).reverse, x < 10 := by
      intro x hx
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)
    simpa [reverse, hlen] using Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) hdigs
  · rw [hend]
    exact ⟨(Nat.le_div_iff_mul_le hp).2 (by simpa using ht), by omega⟩

theorem terms (j : ℕ) : Good (j + 2) (a (j + 4)) := by
  induction j with
  | zero => unfold Good; decide
  | succ j ih => exact step ih

theorem bounds {n : ℕ} (hn : 4 ≤ n) : 10 ^ (n - 2) ≤ a n ∧ a n ≤ 10 ^ n := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨hl, hu, _, _⟩ := terms j
  constructor
  · simp only [show j + 4 - 2 = j + 2 by omega]
    omega
  · exact hu.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem limit : Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 10) := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => (1 : ℝ) - 2 * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hi)
  have hc : Continuous (fun x : ℝ => (10 : ℝ) ^ x) := Real.continuous_const_rpow (by norm_num)
  have hlo : Tendsto (fun n : ℕ => (10 : ℝ) ^ (1 - 2 * (n : ℝ)⁻¹)) atTop (𝓝 10) := by
    simpa [Function.comp_def] using (hc.tendsto 1).comp he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hcast : (10 : ℝ) ^ (n - 2) ≤ (a n : ℝ) := by exact_mod_cast (bounds hn).1
    calc
      (10 : ℝ) ^ (1 - 2 * (n : ℝ)⁻¹) = ((10 : ℝ) ^ (n - 2)) ^ (1 / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        congr 1
        rw [Nat.cast_sub (by omega : 2 ≤ n)]
        push_cast
        field_simp [hn0]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hcast (by positivity)
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hcast : (a n : ℝ) ≤ (10 : ℝ) ^ n := by exact_mod_cast (bounds hn).2
    calc
      (a n : ℝ) ^ (1 / (n : ℝ)) ≤ ((10 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hcast (by positivity)
      _ = 10 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        simp [hn0]

end A133361

theorem OMA.solution : type_of% @OMA.S_oeis_a133361.main := A133361.limit

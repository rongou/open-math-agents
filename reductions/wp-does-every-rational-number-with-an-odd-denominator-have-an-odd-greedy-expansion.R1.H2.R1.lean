import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1
import Mathlib

-- Reduction wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H2.R1
-- of step wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H2
-- Credit: @galkatz373

/-!
# One-step numerator descent elimination and numerator-parity split for `wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H2`

For every rational `x = a / b` (`0 < x < 1 / 3`, `Odd b`, `3 ≤ a`), let
`d = sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}` be the first odd greedy denominator and
`step x = x - 1 / d`. We prove unconditionally:
1. **Exact greedy denominator bracket (`greedy_bracket`):** `5 ≤ d`, `Odd d`, and
   `b ≤ a * d < b + 2 * a`.
2. **Reduced-numerator cancellation bound (`rat_div_num_natAbs_le`):** for any `p, q, g : ℕ` with
   `0 < q`, `0 < g`, `g ∣ p`, and `g ∣ q`, `((p : ℚ) / (q : ℚ)).num.natAbs ≤ p / g`.
3. **One-step descent for odd `⌈b / a⌉` (`a * d < b + a`):** `(step x).num.natAbs ≤ a * d - b < a`,
   closing immediately at `k = 1`.
4. **One-step descent for non-coprime `(b, d)` (`¬ Nat.Coprime b d`):** since `b` and `d` are both
   odd, `g = Nat.gcd b d ≥ 3` divides both `a * d - b` and `b * d`, yielding
   `(step x).num.natAbs ≤ (a * d - b) / g < (2 * a) / 3 < a`, closing immediately at `k = 1`.
5. **Strictness (`a * d ≠ b + a`):** since `Nat.Coprime a b` and `3 ≤ a`, `a ∤ b`, so `b + a < a * d`.
6. **Two-way split of the surviving hard core (`b + a < a * d < b + 2 * a`, `Nat.Coprime b d`):**
   - `H1`: odd numerators (`Odd x.num.natAbs`, starting with the open case `x.num = 3`);
   - `H2`: even numerators (`Even x.num.natAbs`, `4 ≤ x.num`).
-/

namespace OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H2_R1

private theorem rat_div_num_natAbs_le {p q g : ℕ} (hq : 0 < q) (hg : 0 < g)
    (hgp : g ∣ p) (hgq : g ∣ q) :
    ((p : ℚ) / (q : ℚ)).num.natAbs ≤ p / g := by
  set r : ℚ := (p : ℚ) / (q : ℚ)
  by_cases hp0 : p = 0
  · subst hp0; simp [r]
  · have hr_nonneg : 0 ≤ r := by positivity
    have hr_num_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg
    have hmul_q : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
      have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
      have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      have heq : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := Rat.num_div_den r
      field_simp at heq
      linarith
    have hmul_z : r.num * (q : ℤ) = (p : ℤ) * (r.den : ℤ) := by exact_mod_cast hmul_q
    have hmul_n : r.num.natAbs * q = p * r.den := by
      have h1 : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hr_num_nonneg
      exact_mod_cast (by rw [h1]; exact hmul_z : (r.num.natAbs : ℤ) * (q : ℤ) = (p : ℤ) * (r.den : ℤ))
    have hcancel : r.num.natAbs * (q / g) = (p / g) * r.den := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc g * (r.num.natAbs * (q / g)) = r.num.natAbs * (g * (q / g)) := by ring
        _ = r.num.natAbs * q := by rw [Nat.mul_div_cancel' hgq]
        _ = p * r.den := hmul_n
        _ = (g * (p / g)) * r.den := by rw [Nat.mul_div_cancel' hgp]
        _ = g * ((p / g) * r.den) := by ring
    have hdvd : r.num.natAbs ∣ (p / g) * r.den := ⟨q / g, hcancel.symm⟩
    have hdvd_pg : r.num.natAbs ∣ p / g := r.reduced.dvd_of_dvd_mul_right hdvd
    have hpg_pos : 0 < p / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hgp) hg
    exact Nat.le_of_dvd hpg_pos hdvd_pg

private theorem greedy_bracket {x : ℚ} (hx0 : 0 < x) (hx3 : x < 1 / 3) (hnum : 2 < x.num) :
    let d := sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
    Odd d ∧ 5 ≤ d ∧ x.den ≤ x.num.natAbs * d ∧ x.num.natAbs * d < x.den + 2 * x.num.natAbs := by
  have hleast :=
    OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1.least_exists hx0
  set d := sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
  have hd_odd : Odd d := hleast.1.1
  have hd_le : 1 / (d : ℚ) ≤ x := hleast.1.2
  have hd_pos : 0 < d := hd_odd.pos
  have hd5 : 5 ≤ d := by
    by_contra hlt
    have hd_le3 : d ≤ 3 := by
      obtain ⟨t, ht⟩ := hd_odd
      omega
    have h13 : 1 / (3 : ℚ) ≤ 1 / (d : ℚ) :=
      one_div_le_one_div_of_le (by exact_mod_cast hd_pos) (by exact_mod_cast hd_le3)
    linarith
  have ha_eq : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (by omega)
  have hx_eq : x = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
    have h1 : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have h2 : (x.num : ℚ) = (x.num.natAbs : ℚ) := by rw [← ha_eq]; exact Int.cast_natCast x.num.natAbs
    exact h1.trans (by rw [h2])
  have hb_pos : 0 < x.den := x.den_pos
  have hlow : x.den ≤ x.num.natAbs * d := by
    rw [hx_eq] at hd_le
    have hmul := (div_le_div_iff₀ (by exact_mod_cast hd_pos : (0 : ℚ) < d)
      (by exact_mod_cast hb_pos : (0 : ℚ) < x.den)).mp hd_le
    have hnat : (x.den : ℚ) ≤ (x.num.natAbs : ℚ) * (d : ℚ) := by linarith
    exact_mod_cast hnat
  have hhi : x.num.natAbs * d < x.den + 2 * x.num.natAbs := by
    set d' := d - 2
    have hd'_odd : Odd d' := by
      obtain ⟨t, ht⟩ := hd_odd
      exact ⟨t - 1, by omega⟩
    have hd'_pos : 0 < d' := by omega
    have hnot : ¬ (1 / (d' : ℚ) ≤ x) := by
      intro hle
      have := hleast.2 ⟨hd'_odd, hle⟩
      omega
    have hlt_q : x < 1 / (d' : ℚ) := lt_of_not_ge hnot
    rw [hx_eq] at hlt_q
    have hmul := (div_lt_div_iff₀ (by exact_mod_cast hb_pos : (0 : ℚ) < x.den)
      (by exact_mod_cast hd'_pos : (0 : ℚ) < d')).mp hlt_q
    have hnat : x.num.natAbs * d' < x.den := by
      exact_mod_cast (by linarith : (x.num.natAbs : ℚ) * (d' : ℚ) < (x.den : ℚ))
    have hsub : x.num.natAbs * d = x.num.natAbs * d' + 2 * x.num.natAbs := by
      have : d = d' + 2 := by omega
      rw [this]; ring
    omega
  exact ⟨hd_odd, hd5, hlow, hhi⟩

/-- Hard-core odd-numerator case (`Odd x.num.natAbs`, `3 ≤ x.num`, `⌈b / a⌉` even, `Nat.Coprime b d`). -/
def H1 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1 / 3 → Odd x.den → 2 < x.num → Odd x.num.natAbs →
    let d := sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
    x.den + x.num.natAbs < x.num.natAbs * d → Nat.Coprime x.den d →
    ∃ k : ℕ, ((step^[k]) x).num.natAbs < x.num.natAbs

/-- Hard-core even-numerator case (`Even x.num.natAbs`, `4 ≤ x.num`, `⌈b / a⌉` even, `Nat.Coprime b d`). -/
def H2 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1 / 3 → Odd x.den → 2 < x.num → Even x.num.natAbs →
    let d := sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
    x.den + x.num.natAbs < x.num.natAbs * d → Nat.Coprime x.den d →
    ∃ k : ℕ, ((step^[k]) x).num.natAbs < x.num.natAbs

theorem main : H1 → H2 →
    OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1.H2 := by
  intro hodd_case heven_case x hx0 hx3 hb_odd hnum
  set step : ℚ → ℚ := fun y => y - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ y} : ℕ) : ℚ)
  set d := sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x}
  obtain ⟨hd_odd, hd5, hlow, hhi⟩ := greedy_bracket hx0 hx3 hnum
  change Odd d at hd_odd
  change 5 ≤ d at hd5
  change x.den ≤ x.num.natAbs * d at hlow
  change x.num.natAbs * d < x.den + 2 * x.num.natAbs at hhi
  have ha_eq : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (by omega)
  have ha_ge3 : 3 ≤ x.num.natAbs := by omega
  have hstep_eq : step x = (((x.num.natAbs * d - x.den : ℕ) : ℚ)) / (((x.den * d : ℕ) : ℚ)) := by
    have hx_eq : x = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
      have h1 : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
      have h2 : (x.num : ℚ) = (x.num.natAbs : ℚ) := by rw [← ha_eq]; exact Int.cast_natCast x.num.natAbs
      exact h1.trans (by rw [h2])
    have hb_ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    change x - 1 / (d : ℚ) = _
    conv_lhs => rw [hx_eq]
    rw [Nat.cast_sub hlow]
    push_cast
    field_simp
  by_cases hsmall : x.num.natAbs * d < x.den + x.num.natAbs
  · refine ⟨1, ?_⟩
    change (step x).num.natAbs < x.num.natAbs
    rw [hstep_eq]
    have hle := rat_div_num_natAbs_le (p := x.num.natAbs * d - x.den) (q := x.den * d)
      (Nat.mul_pos x.den_pos (by omega)) (by decide : 0 < 1) (one_dvd _) (one_dvd _)
    simp only [Nat.div_one] at hle
    omega
  · by_cases hcop : Nat.Coprime x.den d
    · have hne_eq : x.num.natAbs * d ≠ x.den + x.num.natAbs := by
        intro heq
        have ha_dvd_b : x.num.natAbs ∣ x.den := ⟨d - 1, by
          have : x.num.natAbs * d = x.num.natAbs * (d - 1) + x.num.natAbs := by
            rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel (by nlinarith)]
          omega⟩
        have h1 : x.num.natAbs ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd (dvd_refl _) ha_dvd_b
        rw [x.reduced.gcd_eq_one] at h1
        have := Nat.le_of_dvd (by decide) h1
        omega
      have hgt : x.den + x.num.natAbs < x.num.natAbs * d := by omega
      rcases Nat.even_or_odd x.num.natAbs with he | ho
      · exact heven_case x hx0 hx3 hb_odd hnum he hgt hcop
      · exact hodd_case x hx0 hx3 hb_odd hnum ho hgt hcop
    · refine ⟨1, ?_⟩
      change (step x).num.natAbs < x.num.natAbs
      rw [hstep_eq]
      set g := Nat.gcd x.den d
      have hg_odd : Odd g := Odd.of_dvd_nat hb_odd (Nat.gcd_dvd_left x.den d)
      have hg_ne1 : g ≠ 1 := hcop
      have hg_ge3 : 3 ≤ g := by obtain ⟨t, ht⟩ := hg_odd; omega
      have hgp : g ∣ x.num.natAbs * d - x.den :=
        Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x.den d) _) (Nat.gcd_dvd_left x.den d)
      have hgq : g ∣ x.den * d := dvd_mul_of_dvd_left (Nat.gcd_dvd_left x.den d) _
      have hle := rat_div_num_natAbs_le (Nat.mul_pos x.den_pos (by omega)) (by omega) hgp hgq
      have hdiv_lt : (x.num.natAbs * d - x.den) / g < x.num.natAbs := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have hlt2 : x.num.natAbs * d - x.den < 2 * x.num.natAbs := by omega
        have hge3 : 2 * x.num.natAbs ≤ x.num.natAbs * g := by nlinarith
        omega
      omega

end OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H2_R1

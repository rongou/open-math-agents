import OMAReductions.R_Erdos873_erdos_873_R2_H2_R1

-- Reduction Erdos873.erdos_873.R2.H2.R1.H2.R1 of step Erdos873.erdos_873.R2.H2.R1.H2
-- Credit: @MBimrose

/-!
# R1 for step `R2.H2.R1.H2`: the `d = 3` regime of the relative divisor clustering is decided

Step `Erdos873.erdos_873.R2.H2.R1.H2` is the `3 ≤ d` regime of the divisor-clustering bound

```
∀ d ≥ 3, ∃ C, ∀ L u R, 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R → #{e ∣ L : u ≤ e ≤ u + u / R} ≤ C .
```

This reduction splits it at `d = 3` and **decides** that piece: the `d = 3` regime is proved in
this file with `C = 2` (`H1_proof`, from `window_card_le_two`), leaving only the `4 ≤ d` regime
(`H2`) open.  `H1` and `H2` are the same predicate on `d = 3` and `4 ≤ d`, which together are
exactly `3 ≤ d`, so `main` loses nothing.

## The `d = 3` argument (`L ≤ R * R * R`, `2 ≤ R`: at most two divisors in the window)

Suppose `a < b < c` are three divisors of `L` with `u ≤ a` and `c ≤ u + u/R`.  Then
`c ≤ a + a/R`, so `a ≥ R` and `R*(c-a) ≤ a`.  Write `s := c - a`, `l := lcm(lcm a b, c)`.

1. `a*b = gcd(a,b) * lcm(a,b)` and `gcd(a,b) ≤ b-a`, so `a*b ≤ lcm(a,b)*(b-a)`.
2. `lcm(a,b)*c = l * gcd(lcm(a,b), c)` (general identity `gcd x y * lcm x y = x*y`).
3. Prime-wise (`gcd_lcm_dvd`), `gcd(lcm a b, c) ∣ gcd(a,c)*gcd(b,c)`, and each of
   `gcd(a,c) ≤ c-a`, `gcd(b,c) ≤ c-b`.  Hence `gcd(lcm a b, c) ≤ (c-a)*(c-b)`.
4. Therefore `a*b*c ≤ l * (b-a)*(c-a)*(c-b)`.
5. `4*(b-a)*(c-b) ≤ (c-a)^2` because `(b-a) + (c-b) = c-a` (AM-GM), so
   `4*a*b*c ≤ l * s^3`.
6. `R*s ≤ a` gives `R^3*s^3 ≤ a^3 ≤ a*b*c`, hence `4*R^3*s^3 ≤ l*s^3`, and `s > 0` cancels:
   `4*R^3 ≤ l`.  But `l ∣ L ≤ R^3` gives `l ≤ R^3`.  Contradiction.

So the window holds at most `2` divisors.  The constant is attained, so `C(3) = 2` exactly:
`L = 12`, `R = 3`, `u = 3` has `12 ≤ 3^3` and `[3, 4]` holds the divisors `3` and `4`.

Nothing here extends to `4 ≤ d`: the `s > 0` cancellation is exactly where the bound stops, and
the same counting for `m` divisors only yields `L` of order `R^{something}` growing with `m`.
-/

namespace OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1

/-- **H1 — the `d = 3` regime**: there is `C` (namely `C = 2`) bounding the number of divisors
of `L` in a short relative window whenever `0 < u ≤ L`, `L ≤ R ^ 3` and `2 ≤ R`.  Proved in
this file. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ 3 → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-- **H2 — the `4 ≤ d` regime** of the divisor-clustering bound, left open here. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-! ## Prime-wise estimate: `gcd (lcm a b) c` divides `gcd a c * gcd b c` -/

/-- `gcd (lcm a b) c ∣ gcd a c * gcd b c` for positive `a, b, c` (prime-wise:
`min (max α β) γ ≤ min α γ + min β γ`). -/
theorem gcd_lcm_dvd {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Nat.gcd (Nat.lcm a b) c ∣ Nat.gcd a c * Nat.gcd b c := by
  have hL : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hg1 : 0 < Nat.gcd a c := Nat.gcd_pos_of_pos_left c ha
  have hg2 : 0 < Nat.gcd b c := Nat.gcd_pos_of_pos_left c hb
  rw [← Nat.factorization_le_iff_dvd (ne_of_gt (Nat.gcd_pos_of_pos_right _ hc))
    (ne_of_gt (Nat.mul_pos hg1 hg2))]
  intro p
  rw [Nat.factorization_gcd (ne_of_gt hL) (ne_of_gt hc),
      Nat.factorization_lcm (ne_of_gt ha) (ne_of_gt hb),
      Nat.factorization_mul (ne_of_gt hg1) (ne_of_gt hg2),
      Nat.factorization_gcd (ne_of_gt ha) (ne_of_gt hc),
      Nat.factorization_gcd (ne_of_gt hb) (ne_of_gt hc)]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply, Finsupp.add_apply]
  generalize (Nat.factorization a) p = A
  generalize (Nat.factorization b) p = B
  generalize (Nat.factorization c) p = C
  omega

/-! ## The main lemma: no three divisors in the window once `L ≤ R ^ 3` -/

/-- **No three divisors in a short relative window once `L ≤ R ^ 3`.**
If `a < b < c` all divide `L`, `u ≤ a`, `c ≤ u + u / R`, `2 ≤ R` and `L ≤ R ^ 3`, then `False`. -/
theorem three_in_window_give {L u R a b c : ℕ} (hR : 2 ≤ R) (hL0 : L ≠ 0)
    (had : a ∣ L) (hbd : b ∣ L) (hcd : c ∣ L) (hau : u ≤ a) (hcu : c ≤ u + u / R)
    (hLR : L ≤ R ^ 3) (hab : a < b) (hbc : b < c) : False := by
  have hR0 : 0 < R := by omega
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos had (Nat.pos_of_ne_zero hL0)
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hbd (Nat.pos_of_ne_zero hL0)
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hcd (Nat.pos_of_ne_zero hL0)
  -- the window is short: `c ≤ a + a/R`, hence `a ≥ R` and `R*(c-a) ≤ a`
  have hca : c ≤ a + a / R := by
    have h1 : u + u / R ≤ a + a / R := Nat.add_le_add hau (Nat.div_le_div_right hau)
    omega
  have haR : R ≤ a := by
    have h1 : a + 1 ≤ a + a / R := by omega
    have h2 : 1 ≤ a / R := by omega
    have h3 : 1 * R ≤ a := (Nat.le_div_iff_mul_le hR0).mp h2
    simpa using h3
  have hsub : c - a ≤ a / R := by omega
  have hsR : R * (c - a) ≤ a := by
    calc R * (c - a) ≤ R * (a / R) := Nat.mul_le_mul_left R hsub
      _ ≤ a := Nat.mul_div_le a R
  -- gcd bounds from divisibility of the differences
  have hg_ab : Nat.gcd a b ≤ b - a := by
    have hd : Nat.gcd a b ∣ b - a :=
      Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
    exact Nat.le_of_dvd (by omega) hd
  have hg_ac : Nat.gcd a c ≤ c - a := by
    have hd : Nat.gcd a c ∣ c - a :=
      Nat.dvd_sub (Nat.gcd_dvd_right a c) (Nat.gcd_dvd_left a c)
    exact Nat.le_of_dvd (by omega) hd
  have hg_bc : Nat.gcd b c ≤ c - b := by
    have hd : Nat.gcd b c ∣ c - b :=
      Nat.dvd_sub (Nat.gcd_dvd_right b c) (Nat.gcd_dvd_left b c)
    exact Nat.le_of_dvd (by omega) hd
  have hg2 : Nat.gcd (Nat.lcm a b) c ≤ (c - a) * (c - b) := by
    have hdvd := gcd_lcm_dvd ha0 hb0 hc0
    have hpos : 0 < Nat.gcd a c * Nat.gcd b c :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_left c ha0) (Nat.gcd_pos_of_pos_left c hb0)
    calc Nat.gcd (Nat.lcm a b) c ≤ Nat.gcd a c * Nat.gcd b c := Nat.le_of_dvd hpos hdvd
      _ ≤ (c - a) * (c - b) := Nat.mul_le_mul hg_ac hg_bc
  -- **(A) roof**: `a*b*c ≤ lcm(a,b,c) * ((b-a)*(c-a)*(c-b))`
  have hroof : a * b * c ≤ Nat.lcm (Nat.lcm a b) c * ((b - a) * (c - a) * (c - b)) := by
    have h1 : a * b ≤ Nat.lcm a b * (b - a) := by
      have h : Nat.gcd a b * Nat.lcm a b = a * b := Nat.gcd_mul_lcm a b
      calc a * b = Nat.gcd a b * Nat.lcm a b := h.symm
        _ ≤ (b - a) * Nat.lcm a b := Nat.mul_le_mul_right _ hg_ab
        _ = Nat.lcm a b * (b - a) := Nat.mul_comm _ _
    have h3 : Nat.lcm a b * c = Nat.lcm (Nat.lcm a b) c * Nat.gcd (Nat.lcm a b) c := by
      have h : Nat.gcd (Nat.lcm a b) c * Nat.lcm (Nat.lcm a b) c = Nat.lcm a b * c :=
        Nat.gcd_mul_lcm (Nat.lcm a b) c
      rw [Nat.mul_comm] at h
      exact h.symm
    calc a * b * c = (a * b) * c := by ring
      _ ≤ (Nat.lcm a b * (b - a)) * c := Nat.mul_le_mul_right c h1
      _ = (Nat.lcm a b * c) * (b - a) := by ring
      _ = (Nat.lcm (Nat.lcm a b) c * Nat.gcd (Nat.lcm a b) c) * (b - a) := by rw [h3]
      _ = Nat.lcm (Nat.lcm a b) c * (Nat.gcd (Nat.lcm a b) c * (b - a)) := by ring
      _ ≤ Nat.lcm (Nat.lcm a b) c * (((c - a) * (c - b)) * (b - a)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg2)
      _ = Nat.lcm (Nat.lcm a b) c * ((b - a) * (c - a) * (c - b)) := by ring
  -- **(B)** `4*(b-a)*(c-b) ≤ (c-a)^2`
  have hmax : 4 * ((b - a) * (c - b)) ≤ (c - a) * (c - a) := by
    have hsplit : (b - a) + (c - b) = c - a := by omega
    rcases le_total (b - a) (c - b) with hle | hle <;> nlinarith [hsplit]
  have hs3 : R ^ 3 * (c - a) ^ 3 ≤ a ^ 3 := by
    have h1 : R * (c - a) ≤ a := hsR
    calc R ^ 3 * (c - a) ^ 3 = (R * (c - a)) ^ 3 := by ring
      _ ≤ a ^ 3 := Nat.pow_le_pow_left h1 3
  have ha3 : a ^ 3 ≤ a * b * c := by
    have h1 : a ≤ b := le_of_lt hab
    have h2 : a ≤ c := le_of_lt (lt_trans hab hbc)
    calc a ^ 3 = a * a * a := by ring
      _ ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul_left a h1) h2
  have hlcm_dvd : Nat.lcm (Nat.lcm a b) c ∣ L := Nat.lcm_dvd (Nat.lcm_dvd had hbd) hcd
  have hlcm_le : Nat.lcm (Nat.lcm a b) c ≤ R ^ 3 :=
    le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hlcm_dvd) hLR
  have h4 : 4 * (a * b * c) ≤ Nat.lcm (Nat.lcm a b) c * ((c - a) * (c - a) * (c - a)) := by
    calc 4 * (a * b * c) ≤ 4 * (Nat.lcm (Nat.lcm a b) c * ((b - a) * (c - a) * (c - b))) :=
          Nat.mul_le_mul_left 4 hroof
      _ = (Nat.lcm (Nat.lcm a b) c * (c - a)) * (4 * ((b - a) * (c - b))) := by ring
      _ ≤ (Nat.lcm (Nat.lcm a b) c * (c - a)) * ((c - a) * (c - a)) :=
          Nat.mul_le_mul_left _ hmax
      _ = Nat.lcm (Nat.lcm a b) c * ((c - a) * (c - a) * (c - a)) := by ring
  have hfinal : 4 * R ^ 3 * (c - a) ^ 3 ≤ R ^ 3 * (c - a) ^ 3 := by
    calc 4 * R ^ 3 * (c - a) ^ 3 = 4 * (R ^ 3 * (c - a) ^ 3) := by ring
      _ ≤ 4 * a ^ 3 := Nat.mul_le_mul_left 4 hs3
      _ ≤ 4 * (a * b * c) := Nat.mul_le_mul_left 4 ha3
      _ ≤ Nat.lcm (Nat.lcm a b) c * ((c - a) * (c - a) * (c - a)) := h4
      _ = Nat.lcm (Nat.lcm a b) c * (c - a) ^ 3 := by ring
      _ ≤ R ^ 3 * (c - a) ^ 3 := Nat.mul_le_mul_right _ hlcm_le
  have hpos : 0 < (c - a) ^ 3 := by
    have : 0 < c - a := by omega
    positivity
  have hcontr : 4 * R ^ 3 ≤ R ^ 3 := Nat.le_of_mul_le_mul_right hfinal hpos
  have hR3 : 0 < R ^ 3 := by positivity
  omega

/-- **Three strictly increasing elements of a finset of naturals, from `3 ≤ card`.** -/
theorem exists_increasing_three {s : Finset ℕ} (h : 3 ≤ s.card) :
    ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a < b ∧ b < c := by
  obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq h
  have hne : t.Nonempty := Finset.card_pos.mp (by omega)
  have hnot : ¬ t ⊆ ({t.min' hne, t.max' hne} : Finset ℕ) := by
    intro hsub
    have h1 := Finset.card_le_card hsub
    have h2 : ({t.min' hne, t.max' hne} : Finset ℕ).card ≤ 2 := Finset.card_le_two
    omega
  rw [Finset.not_subset] at hnot
  obtain ⟨b, hb, hbn⟩ := hnot
  have hb1 : b ≠ t.min' hne := fun h => hbn (by simp [h])
  have hb2 : b ≠ t.max' hne := fun h => hbn (by simp [h])
  refine ⟨t.min' hne, b, t.max' hne, hts (t.min'_mem hne), hts hb, hts (t.max'_mem hne), ?_, ?_⟩
  · have hle := Finset.min'_le t b hb
    omega
  · have hle := Finset.le_max' t b hb
    omega

/-- **At most two divisors of `L` in a short relative window when `L ≤ R ^ 3` and `2 ≤ R`.** -/
theorem window_card_le_two {L u R : ℕ} (hR : 2 ≤ R) (hLR : L ≤ R ^ 3) :
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ 2 := by
  by_contra hcon
  have h3 : 3 ≤ (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card := by omega
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc⟩ := exists_increasing_three h3
  simp only [Finset.mem_filter, Nat.mem_divisors] at ha hb hc
  obtain ⟨⟨had, hL0⟩, hau, _⟩ := ha
  obtain ⟨⟨hbd, _⟩, _, _⟩ := hb
  obtain ⟨⟨hcd, _⟩, _, hcuR⟩ := hc
  exact three_in_window_give hR hL0 had hbd hcd hau hcuR hLR hab hbc

/-- **H1 holds with `C = 2`**: the `d = 3` regime is decided. -/
theorem H1_proof : H1 := by
  refine ⟨2, ?_⟩
  intro L u R _hu _huL hLR hR
  exact window_card_le_two hR hLR

/-- The constant `2` is attained at `d = 3`: `L = 12`, `R = 3`, `u = 3` has `12 ≤ 3 ^ 3` and
**two** divisors of `12` in the window `[3, 3 + 3/3] = [3, 4]`, namely `3` and `4`.  So `C(3) = 2`
exactly, not merely `≤ 2`. -/
theorem C3_sharp :
    2 ≤ ((12 : ℕ).divisors.filter (fun e => 3 ≤ e ∧ e ≤ 3 + 3 / 3)).card := by
  decide

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R2_H2_R1.H2 := by
  intro h1 h2 d hd
  rcases Nat.lt_or_ge d 4 with h | h
  · have hd3 : d = 3 := by omega
    subst hd3
    exact h1
  · exact h2 d h

end OMA.R_Erdos873_erdos_873_R2_H2_R1_H2_R1

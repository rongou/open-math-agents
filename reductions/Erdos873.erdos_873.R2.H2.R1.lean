import OMAReductions.R_Erdos873_erdos_873_R2

-- Reduction Erdos873.erdos_873.R2.H2.R1 of step Erdos873.erdos_873.R2.H2
-- Credit: @MBimrose

/-!
# R1 for step R2.H2: the relative divisor-clustering bound, split by the exponent regime

Step `Erdos873.erdos_873.R2.H2` (hypothesis `H2` of reduction `Erdos873.erdos_873.R2`) is

```
∀ d ≥ 1, ∃ C, ∀ L u R, 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
  #{e ∣ L : u ≤ e ≤ u + u / R} ≤ C .
```

That is one statement quantified over **all** `d ≥ 1`, i.e. over all `L ≤ R ^ d`.  The
difficulty is not uniform in `d`: the two regimes behave completely differently, and this
reduction separates them.

* **`H1` — the base regime `d ≤ 2`** (equivalently `L ≤ R * R`).  Here the bound is
  `C = 1`: a short relative window never contains **two** divisors of `L`.  This is
  **proved in this file** (`H1_proof`, from `no_two_in_window` below), kernel-clean and
  sorry-free — it mirrors the pattern of `Erdos873.erdos_873.R2` itself, which also states
  `H1` as a hypothesis and proves it in-file.  The argument is elementary but not vacuous:
  if `a < b` both divide `L` and lie in `[u, u + u/R]`, then `b ≤ a + a/R`, hence
  `a ≥ R*(b - a) ≥ R`; if `b*R < L ≤ R*R` this gives `b < R ≤ a`, and if `L ≤ b*R` the
  chain `a*b ≤ L*(b-a) ≤ b*R*(b-a) ≤ a*b` is tight, forcing `L = b*R` and
  `a = R*(b-a)`, i.e. `L = a*(R+1) ≥ R*(R+1) > R*R`, a contradiction.
* **`H2` — the regime `d ≥ 3`**, i.e. `L` as large as `R^3` and beyond.  The base argument
  genuinely stops here: it is **sharp**, not an artefact.  For `L = 12`, `R = 3`,
  `u = 3` the window `[3, 4]` contains the two divisors `3, 4` of `12`, and
  `12 ≤ 3 ^ 3`, so `C = 1` already fails at `d = 3`; more generally the clusters of
  divisors that `H2` must bound live far below `√L`, where the absolute bound is exactly
  the open content (the general-`u` relative form of the divisor clustering of Erdős #886,
  as recorded in the docstring of `Erdos873.erdos_873.R2`).  Nothing about `H2` here
  duplicates the `d ≤ 2` work.

**Honest calibration.**  `H1` and `H2` are the same predicate on disjoint ranges of `d`
(`d ≤ 2` and `3 ≤ d`), so `H1 ∧ H2` is literally `H2` of `Erdos873.erdos_873.R2`, with no
weakening at all: the split loses nothing and `main` is a case distinction, not a bridge.
The point of the file is that `H1` is decided (and its `C = 1` is proved sharp-failing at
`d = 3`) while `H2` is exactly the open part, so a worker can attack `H2` without redoing
the base case.  No converse of `main` is claimed or needed.
-/

namespace OMA.R_Erdos873_erdos_873_R2_H2_R1

/-- **H1 — the base regime `d ≤ 2`** of the relative divisor-clustering hypothesis.  For
`d ∈ {1, 2}` — so in particular whenever `L ≤ R * R` — there is a uniform `C` (namely
`C = 1`) bounding the number of divisors of `L` in any window `[u, u + u/R]` with
`0 < u ≤ L` and `2 ≤ R`.  Proved in this file as `H1_proof`. -/
def H1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ 2 → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/-- **H2 — the open regime `d ≥ 3`** (`L` as large as `R ^ 3` and beyond).  For every
`d ≥ 3` there is `C` bounding the number of divisors of `L` in `[u, u + u/R]` whenever
`0 < u ≤ L`, `L ≤ R ^ d` and `2 ≤ R`.  This is the whole open content of
`Erdos873.erdos_873.R2.H2`: the base regime `d ≤ 2` is `H1` above, and the base-case
bound (`C = 1`) provably fails here (`L = 12`, `R = 3`, `u = 3`). -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℕ, ∀ (L u R : ℕ), 0 < u → u ≤ L → L ≤ R ^ d → 2 ≤ R →
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ C

/- ## The base regime `d ≤ 2` is decided: `C = 1`, proved here -/

/-- **A short relative window contains no two divisors of `L` when `L ≤ R * R`.**
If `a < b` both divide `L`, `a ≥ u` and `b ≤ u + u/R`, and `L ≤ R*R` with `R ≥ 2`, we get a
contradiction. -/
theorem no_two_in_window {L u R a b : ℕ}
    (hR : 2 ≤ R) (hL0 : L ≠ 0) (had : a ∣ L) (hbd : b ∣ L)
    (hau : u ≤ a) (hbu : b ≤ u + u / R) (hLR : L ≤ R * R) (hab : a < b) : False := by
  have hR0 : 0 < R := by omega
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hbd (Nat.pos_of_ne_zero hL0)
  -- the window is short relative to its lower end: `b ≤ a + a/R`
  have hba : b ≤ a + a / R := by
    have h1 : u + u / R ≤ a + a / R := Nat.add_le_add hau (Nat.div_le_div_right hau)
    omega
  -- hence the lower element is at least `R`
  have haR : R ≤ a := by
    have h1 : a + 1 ≤ a + a / R := by omega
    have h2 : 1 ≤ a / R := by omega
    have h3 : 1 * R ≤ a := (Nat.le_div_iff_mul_le hR0).mp h2
    simpa using h3
  have hsub : b - a ≤ a / R := by omega
  have hRsub : R * (b - a) ≤ a := by
    calc R * (b - a) ≤ R * (a / R) := Nat.mul_le_mul_left R hsub
      _ ≤ a := Nat.mul_div_le a R
  have hd1 : 0 < b - a := by omega
  by_cases hcase : L ≤ b * R
  · -- Case `L ≤ b*R`: the two-sided estimate on `L/a - L/b` is tight, forcing `L = b*R`
    -- and `a = R*(b-a)`, whence `L = a*(R+1) > R*R`, contradicting `L ≤ R*R`.
    set A : ℕ := L / a with hAdef
    set B : ℕ := L / b with hBdef
    have hA : a * A = L := Nat.mul_div_cancel' had
    have hB : b * B = L := Nat.mul_div_cancel' hbd
    have hBA : B < A := (Nat.div_lt_div_left hL0 hbd had).mpr hab
    have hBA1 : 1 ≤ A - B := by omega
    have hmul : (A - B) * (a * b) = L * (b - a) := by
      have e1 : (A - B) * (a * b) = A * (a * b) - B * (a * b) := Nat.sub_mul _ _ _
      have e2 : A * (a * b) = L * b := by rw [← hA]; ring
      have e3 : B * (a * b) = L * a := by rw [← hB]; ring
      rw [e1, e2, e3, Nat.mul_sub]
    have hge : a * b ≤ L * (b - a) := by
      rw [← hmul]
      calc a * b = 1 * (a * b) := by ring
        _ ≤ (A - B) * (a * b) := Nat.mul_le_mul_right _ hBA1
    have hle1 : L * (b - a) ≤ (b * R) * (b - a) := Nat.mul_le_mul_right _ hcase
    have hle3 : (b * R) * (b - a) ≤ a * b := by
      have h1 : (b * R) * (b - a) = b * (R * (b - a)) := by ring
      have h2 : b * (R * (b - a)) ≤ b * a := Nat.mul_le_mul_left b hRsub
      rw [h1]
      calc b * (R * (b - a)) ≤ b * a := h2
        _ = a * b := Nat.mul_comm b a
    have hEq1 : L * (b - a) = a * b := le_antisymm (le_trans hle1 hle3) hge
    have hEq2 : (b * R) * (b - a) = a * b := le_antisymm hle3 (le_trans hge hle1)
    have hRbeq : R * (b - a) = a := by
      have hb' : b * (R * (b - a)) = b * a := by
        calc b * (R * (b - a)) = (b * R) * (b - a) := by ring
          _ = a * b := hEq2
          _ = b * a := Nat.mul_comm a b
      exact Nat.eq_of_mul_eq_mul_left hb0 hb'
    have hLbR : L = b * R := by
      have h : (b - a) * L = (b - a) * (b * R) := by
        rw [Nat.mul_comm (b - a) L, Nat.mul_comm (b - a) (b * R)]
        exact hEq1.trans hEq2.symm
      exact Nat.eq_of_mul_eq_mul_left hd1 h
    have hbR : b * R = a * (R + 1) := by
      have hb1 : b = a + (b - a) := (Nat.add_sub_cancel' (le_of_lt hab)).symm
      have h1 : (b - a) * R = a := by rw [Nat.mul_comm]; exact hRbeq
      conv_lhs => rw [hb1]
      rw [Nat.add_mul, h1]
      ring
    have haR1 : a * (R + 1) ≤ R * R := by
      have e : a * (R + 1) = L := hbR.symm.trans hLbR.symm
      rw [e]
      exact hLR
    have hfinal : R * (R + 1) ≤ R * R :=
      le_trans (Nat.mul_le_mul_right (R + 1) haR) haR1
    have hbad : R * R + R ≤ R * R := by
      calc R * R + R = R * (R + 1) := by ring
        _ ≤ R * R := hfinal
    omega
  · -- Case `b*R < L ≤ R*R`: then `b < R ≤ a`, contradicting `a < b`.
    have h1 : b * R < R * R := lt_of_lt_of_le (by omega) hLR
    have h2 : b < R := (Nat.mul_lt_mul_right hR0).mp h1
    omega

/-- **The base-regime bound: at most one divisor of `L` in any short relative window, once
`L ≤ R * R`.** -/
theorem window_card_le_one {L u R : ℕ} (hR : 2 ≤ R) (hLR : L ≤ R * R) :
    (L.divisors.filter (fun e => u ≤ e ∧ e ≤ u + u / R)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Nat.mem_divisors] at ha hb
  obtain ⟨⟨had, hL0⟩, hau, hauR⟩ := ha
  obtain ⟨⟨hbd, _⟩, hbu, hbuR⟩ := hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd (no_two_in_window hR hL0 had hbd hau hbuR hLR h) (by simp)
  · exact h
  · exact absurd (no_two_in_window hR hL0 hbd had hbu hauR hLR h) (by simp)

/-- `R ^ d ≤ R * R` for `1 ≤ d ≤ 2`. -/
theorem pow_le_sq {R d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (hR : 2 ≤ R) : R ^ d ≤ R * R := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have hd : d = 1 := by omega
    subst hd
    simpa using Nat.le_mul_of_pos_left R (by omega : 0 < R)
  · have hd : d = 2 := by omega
    subst hd
    exact le_of_eq (pow_two R)

/-- **H1 holds with `C = 1`.**  This is the base regime of the hypothesis, decided. -/
theorem H1_proof : H1 := by
  intro d hd1 hd2
  refine ⟨1, ?_⟩
  intro L u R _hu _huL hLRd hR
  exact window_card_le_one hR (le_trans hLRd (pow_le_sq hd1 hd2 hR))

/-- The bound `C = 1` of the base regime does not extend to `d = 3`: `L = 12`, `R = 3`,
`u = 3` has `12 ≤ 3 ^ 3` and **two** divisors of `12` in `[3, 3 + 3/3] = [3, 4]`.  This is
why `H2` (the regime `d ≥ 3`) is the genuine open content and not bookkeeping. -/
theorem base_bound_sharp_fails :
    2 ≤ ((12 : ℕ).divisors.filter (fun e => 3 ≤ e ∧ e ≤ 3 + 3 / 3)).card := by
  decide

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R2.H2 := by
  intro h1 h2 d hd
  rcases Nat.lt_or_ge d 3 with h | h
  · exact h1 d hd (by omega)
  · exact h2 d h

end OMA.R_Erdos873_erdos_873_R2_H2_R1

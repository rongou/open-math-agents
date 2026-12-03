import OMAStatements.S_oeis_a240821

/-!
Source: https://oeis.org/A240821

Restricting the recurrence to the multiples of a common divisor of its two
parameters preserves every index inequality and gives the same recurrence with
divided parameters. The exclusion part of the conjecture therefore only needs
primitive pairs. The entire diagonal is ruled out by the failure at index 7
for the primitive pair (1,1). An affine recurrence calculation also excludes
every pair with k + 5 ≤ n and 25 n ≤ 26 k. The two positive families are kept
in full.
-/

namespace OMA.R_oeis_a240821_R2

open OMA.S_oeis_a240821

/-- Restrict an immortal recurrence to indices divisible by a common
scaling factor, and divide both its inputs and values by that factor. -/
theorem immortal_of_scaled {n k d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hd : 0 < d)
    (h : Immortal (d * n) (d * k)) : Immortal n k := by
  obtain ⟨f, hseed, hstep⟩ := h
  let g : ℕ → ℕ := fun i => f (d * i) / d
  have hscale : ∀ i, 0 < i → 0 < g i ∧ f (d * i) = d * g i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i IH =>
      intro hi
      by_cases hin : i ≤ n
      · have hs := hseed (d * i) (Nat.mul_pos hd hi) (Nat.mul_le_mul_left d hin)
        have hg : g i = i := by simp [g, hs, Nat.mul_div_cancel_left _ hd]
        exact ⟨by simpa only [hg] using hi, hs.trans (congrArg (d * ·) hg.symm)⟩
      · have hni : n < i := by omega
        have ⟨hkp, hke⟩ := IH (i - k) (by omega) (by omega)
        have ⟨hnp, hne⟩ := IH (i - n) (by omega) (by omega)
        have ⟨ha, hb, hc⟩ := hstep (d * i) (Nat.mul_lt_mul_of_pos_left hni hd)
        simp only [← Nat.mul_sub, hke, hne] at ha hb hc
        have haq : g (i - k) < i := Nat.lt_of_mul_lt_mul_left ha
        have hbq : g (i - n) < i := Nat.lt_of_mul_lt_mul_left hb
        have ⟨hxp, hxe⟩ := IH (i - g (i - k)) (by omega) (by omega)
        have ⟨hyp, hye⟩ := IH (i - g (i - n)) (by omega) (by omega)
        rw [hxe, hye, ← Nat.mul_add] at hc
        have hg : g i = g (i - g (i - k)) + g (i - g (i - n)) := by
          simp [g, hc, Nat.mul_div_cancel_left _ hd]
        exact ⟨hg ▸ Nat.add_pos_left hxp _, hc.trans (congrArg (d * ·) hg.symm)⟩
  refine ⟨g, ?_, ?_⟩
  · intro i hi hin
    have hs := hseed (d * i) (Nat.mul_pos hd hi) (Nat.mul_le_mul_left d hin)
    simp [g, hs, Nat.mul_div_cancel_left _ hd]
  · intro i hi
    have ⟨ha, hb, hc⟩ := hstep (d * i) (Nat.mul_lt_mul_of_pos_left hi hd)
    have hke := (hscale (i - k) (by omega)).2
    have hne := (hscale (i - n) (by omega)).2
    simp only [← Nat.mul_sub, hke, hne] at ha hb hc
    have haq : g (i - k) < i := Nat.lt_of_mul_lt_mul_left ha
    have hbq : g (i - n) < i := Nat.lt_of_mul_lt_mul_left hb
    refine ⟨haq, hbq, ?_⟩
    rw [(hscale (i - g (i - k)) (by omega)).2,
      (hscale (i - g (i - n)) (by omega)).2, ← Nat.mul_add] at hc
    simp [g, hc, Nat.mul_div_cancel_left _ hd]

theorem not_immortal_one_one : ¬ Immortal 1 1 := by
  rintro ⟨f, hseed, hstep⟩
  have h1 : f 1 = 1 := hseed 1 (by decide) (by decide)
  have h2 : f 2 = 2 := by simpa [h1] using ((hstep 2 (by decide)).2.2)
  have h3 : f 3 = 2 := by simpa [h2, h1] using ((hstep 3 (by decide)).2.2)
  have h4 : f 4 = 4 := by simpa [h3, h2] using ((hstep 4 (by decide)).2.2)
  have h5 : f 5 = 2 := by simpa [h4, h1] using ((hstep 5 (by decide)).2.2)
  have h6 : f 6 = 8 := by simpa [h5, h4] using ((hstep 6 (by decide)).2.2)
  simpa [h6] using ((hstep 7 (by decide)).1)

/-- Every diagonal pair eventually fails, as already witnessed at index 7
in the recurrence with parameters (1,1). -/
theorem not_immortal_diag {k : ℕ} (hk : 0 < k) : ¬ Immortal k k := by
  intro h
  exact not_immortal_one_one
    (immortal_of_scaled (n := 1) (k := 1) (d := k) (by decide) (by decide) hk (by simpa))

namespace IntegerEvaluation

theorem seed {f : ℕ → ℕ} {n : ℕ} {i : ℤ}
    (hf : ∀ i, 1 ≤ i → i ≤ n → f i = i)
    (hi : 1 ≤ i) (hin : i ≤ n) :
    (f (Int.toNat i) : ℤ) = i := by
  rw [hf _ (by omega) (by omega)]
  omega

theorem step {f : ℕ → ℕ} {n k : ℕ} {i a b c e : ℤ}
    (hf : ∀ i, n < i → f (i - k) < i ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n)))
    (hi : (n : ℤ) < i) (hkn : k ≤ n)
    (ha : (f (Int.toNat (i - (k : ℤ))) : ℤ) = a)
    (hb : (f (Int.toNat (i - (n : ℤ))) : ℤ) = b)
    (hc : (f (Int.toNat (i - a)) : ℤ) = c)
    (he : (f (Int.toNat (i - b)) : ℤ) = e) :
    (f (Int.toNat i) : ℤ) = c + e := by
  have h := hf i.toNat (by omega)
  have hfk : ((i - (k : ℤ)).toNat) = i.toNat - k := by omega
  have hfn : ((i - (n : ℤ)).toNat) = i.toNat - n := by omega
  rw [hfk] at ha
  rw [hfn] at hb
  have hfc : (i - a).toNat = i.toNat - f (i.toNat - k) := by omega
  have hfe : (i - b).toNat = i.toNat - f (i.toNat - n) := by omega
  rw [hfc] at hc
  rw [hfe] at he
  omega

private theorem certify {f : ℕ → ℕ} {n k : ℕ} {i result p q j l a b c e : ℤ}
    (hf : ∀ i, n < i → f (i - k) < i ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n))) (hkn : k ≤ n)
    (ha : (f (Int.toNat p) : ℤ) = a) (hb : (f (Int.toNat q) : ℤ) = b)
    (hc : (f (Int.toNat j) : ℤ) = c) (he : (f (Int.toNat l) : ℤ) = e)
    (hi : (n : ℤ) < i) (hp : p = i - k) (hq : q = i - n)
    (hj : j = i - a) (hl : l = i - b) (hr : c + e = result) :
    (f (Int.toNat i) : ℤ) = result := by
  subst p q j l
  exact (step hf hi hkn ha hb hc he).trans hr

theorem lookup_lt {f : ℕ → ℕ} {n k : ℕ} {i a : ℤ}
    (hf : ∀ i, n < i → f (i - k) < i ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n)))
    (hi : (n : ℤ) < i) (hkn : k ≤ n)
    (ha : (f (Int.toNat (i - (k : ℤ))) : ℤ) = a) : a < i := by
  have h := (hf i.toNat (by omega)).1
  have hfk : ((i - (k : ℤ)).toNat) = i.toNat - k := by omega
  rw [hfk] at ha
  omega

end IntegerEvaluation

open IntegerEvaluation

set_option maxHeartbeats 1000000 in
/-- A fixed affine certificate excludes a whole region of unequal lag pairs.
The candidate index x is the first integer above (28k + 10(n-k))/5.
Its lookup f(x-k) would have to be 6k-7(n-k), which exceeds x. -/
theorem not_immortal_near_diagonal {n k : ℕ}
    (hgap : k + 5 ≤ n) (hratio : 25 * n ≤ 26 * k) :
    ¬ Immortal n k := by
  rintro ⟨f, hf, hstep⟩
  let d : ℤ := (n : ℤ) - k
  let x : ℤ := (28 * (k : ℤ) + 10 * d) / 5 + 1
  have hkn : k ≤ n := by omega
  have hd : 5 ≤ d := by dsimp [d]; omega
  have hkd : 25 * d ≤ (k : ℤ) := by dsimp [d]; omega
  have hxl : 28 * (k : ℤ) + 10 * d < 5 * x := by dsimp [x]; omega
  have hxu : 5 * x ≤ 28 * (k : ℤ) + 10 * d + 5 := by dsimp [x]; omega
  have hnd : (n : ℤ) = (k : ℤ) + d := by dsimp [d]; omega
  clear_value d x
  -- Evaluate only the terms needed for the first lookup at x.
  have h1 : (f (Int.toNat (x - (5 * (k : ℤ)))) : ℤ) = (x - (5 * (k : ℤ))) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h2 : (f (Int.toNat (x - (5 * (k : ℤ)) - d)) : ℤ) = (x - (5 * (k : ℤ)) - d) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h3 : (f (Int.toNat ((k : ℤ))) : ℤ) = ((k : ℤ)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h4 : (f (Int.toNat ((k : ℤ) + d)) : ℤ) = ((k : ℤ) + d) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h5 : (f (Int.toNat (x - (4 * (k : ℤ)))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h1 h2 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h6 : (f (Int.toNat (x - (5 * (k : ℤ)) - (2 * d))) : ℤ) = (x - (5 * (k : ℤ)) - (2 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h7 : (f (Int.toNat (x - (4 * (k : ℤ)) - d)) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h2 h6 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h8 : (f (Int.toNat (x - (3 * (k : ℤ)))) : ℤ) = ((2 * x) - (10 * (k : ℤ)) - (2 * d)) := by
    refine certify hstep hkn h5 h7 h2 h2 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h9 : (f (Int.toNat (x - (5 * (k : ℤ)) - (3 * d))) : ℤ) = (x - (5 * (k : ℤ)) - (3 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h10 : (f (Int.toNat (x - (4 * (k : ℤ)) - (2 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h6 h9 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h11 : (f (Int.toNat (x - (3 * (k : ℤ)) - d)) : ℤ) = ((2 * x) - (10 * (k : ℤ)) - (4 * d)) := by
    refine certify hstep hkn h7 h10 h6 h6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h12 : (f (Int.toNat (- x + (6 * (k : ℤ)) + (2 * d))) : ℤ) = (- x + (6 * (k : ℤ)) + (2 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h13 : (f (Int.toNat (- x + (6 * (k : ℤ)) + d)) : ℤ) = (- x + (6 * (k : ℤ)) + d) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h14 : (f (Int.toNat (- x + (7 * (k : ℤ)) + (2 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h12 h13 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h15 : (f (Int.toNat (- x + (6 * (k : ℤ)))) : ℤ) = (- x + (6 * (k : ℤ))) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h16 : (f (Int.toNat (- x + (7 * (k : ℤ)) + d)) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h13 h15 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h17 : (f (Int.toNat (- x + (8 * (k : ℤ)) + (2 * d))) : ℤ) = (- (2 * x) + (12 * (k : ℤ)) + (2 * d)) := by
    refine certify hstep hkn h14 h16 h13 h13 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h18 : (f (Int.toNat (- x + (6 * (k : ℤ)) + (4 * d))) : ℤ) = (- x + (6 * (k : ℤ)) + (4 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h19 : (f (Int.toNat (- x + (6 * (k : ℤ)) + (3 * d))) : ℤ) = (- x + (6 * (k : ℤ)) + (3 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h20 : (f (Int.toNat (- x + (7 * (k : ℤ)) + (4 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h18 h19 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h21 : (f (Int.toNat (- x + (7 * (k : ℤ)) + (3 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h19 h12 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h22 : (f (Int.toNat (- x + (8 * (k : ℤ)) + (4 * d))) : ℤ) = (- (2 * x) + (12 * (k : ℤ)) + (6 * d)) := by
    refine certify hstep hkn h20 h21 h19 h19 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h23 : (f (Int.toNat (x - (2 * (k : ℤ)))) : ℤ) = (- (4 * x) + (24 * (k : ℤ)) + (8 * d)) := by
    refine certify hstep hkn h8 h11 h17 h22 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h24 : (f (Int.toNat (x - (5 * (k : ℤ)) - (4 * d))) : ℤ) = (x - (5 * (k : ℤ)) - (4 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h25 : (f (Int.toNat (x - (4 * (k : ℤ)) - (3 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h9 h24 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h26 : (f (Int.toNat (x - (3 * (k : ℤ)) - (2 * d))) : ℤ) = ((2 * x) - (10 * (k : ℤ)) - (6 * d)) := by
    refine certify hstep hkn h10 h25 h9 h9 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h27 : (f (Int.toNat (- x + (8 * (k : ℤ)) + (3 * d))) : ℤ) = (- (2 * x) + (12 * (k : ℤ)) + (4 * d)) := by
    refine certify hstep hkn h21 h14 h12 h12 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h28 : (f (Int.toNat (- x + (6 * (k : ℤ)) + (5 * d))) : ℤ) = (- x + (6 * (k : ℤ)) + (5 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h29 : (f (Int.toNat (- x + (7 * (k : ℤ)) + (5 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h28 h18 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h30 : (f (Int.toNat (- x + (8 * (k : ℤ)) + (5 * d))) : ℤ) = (- (2 * x) + (12 * (k : ℤ)) + (8 * d)) := by
    refine certify hstep hkn h29 h20 h18 h18 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h31 : (f (Int.toNat (x - (2 * (k : ℤ)) - d)) : ℤ) = (- (4 * x) + (24 * (k : ℤ)) + (12 * d)) := by
    refine certify hstep hkn h11 h26 h27 h30 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h32 : (f (Int.toNat ((5 * x) - (28 * (k : ℤ)) - (8 * d))) : ℤ) = ((5 * x) - (28 * (k : ℤ)) - (8 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h33 : (f (Int.toNat ((5 * x) - (28 * (k : ℤ)) - (9 * d))) : ℤ) = ((5 * x) - (28 * (k : ℤ)) - (9 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h34 : (f (Int.toNat ((5 * x) - (27 * (k : ℤ)) - (8 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h32 h33 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h35 : (f (Int.toNat ((5 * x) - (28 * (k : ℤ)) - (10 * d))) : ℤ) = ((5 * x) - (28 * (k : ℤ)) - (10 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h36 : (f (Int.toNat ((5 * x) - (27 * (k : ℤ)) - (9 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h33 h35 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h37 : (f (Int.toNat ((5 * x) - (26 * (k : ℤ)) - (8 * d))) : ℤ) = ((10 * x) - (56 * (k : ℤ)) - (18 * d)) := by
    refine certify hstep hkn h34 h36 h33 h33 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h38 : (f (Int.toNat ((5 * x) - (27 * (k : ℤ)) - (10 * d))) : ℤ) = ((5 * x) - (27 * (k : ℤ)) - (10 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h39 : (f (Int.toNat ((5 * x) - (26 * (k : ℤ)) - (9 * d))) : ℤ) = ((5 * x) - (27 * (k : ℤ)) - (9 * d)) := by
    refine certify hstep hkn h36 h38 h35 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h40 : (f (Int.toNat (- (5 * x) + (29 * (k : ℤ)) + (10 * d))) : ℤ) = (- (5 * x) + (29 * (k : ℤ)) + (10 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h41 : (f (Int.toNat (- (5 * x) + (29 * (k : ℤ)) + (9 * d))) : ℤ) = (- (5 * x) + (29 * (k : ℤ)) + (9 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h42 : (f (Int.toNat (- (5 * x) + (30 * (k : ℤ)) + (10 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h40 h41 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h43 : (f (Int.toNat (- (5 * x) + (29 * (k : ℤ)) + (8 * d))) : ℤ) = (- (5 * x) + (29 * (k : ℤ)) + (8 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h44 : (f (Int.toNat (- (5 * x) + (30 * (k : ℤ)) + (9 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h41 h43 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h45 : (f (Int.toNat (- (5 * x) + (31 * (k : ℤ)) + (10 * d))) : ℤ) = (- (10 * x) + (58 * (k : ℤ)) + (18 * d)) := by
    refine certify hstep hkn h42 h44 h41 h41 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h46 : (f (Int.toNat ((2 * (k : ℤ)) + d)) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h4 h3 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h47 : (f (Int.toNat ((5 * x) - (25 * (k : ℤ)) - (8 * d))) : ℤ) = (- (10 * x) + (60 * (k : ℤ)) + (19 * d)) := by
    refine certify hstep hkn h37 h39 h45 h46 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h48 : (f (Int.toNat ((5 * x) - (27 * (k : ℤ)) - (12 * d))) : ℤ) = ((5 * x) - (27 * (k : ℤ)) - (12 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h49 : (f (Int.toNat ((5 * x) - (27 * (k : ℤ)) - (13 * d))) : ℤ) = ((5 * x) - (27 * (k : ℤ)) - (13 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h50 : (f (Int.toNat ((5 * x) - (26 * (k : ℤ)) - (12 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h48 h49 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h51 : (f (Int.toNat ((5 * x) - (27 * (k : ℤ)) - (14 * d))) : ℤ) = ((5 * x) - (27 * (k : ℤ)) - (14 * d)) := seed hf (by clear * - hd hkd hxl hxu hnd; omega) (by clear * - hd hkd hxl hxu hnd; omega)
  have h52 : (f (Int.toNat ((5 * x) - (26 * (k : ℤ)) - (13 * d))) : ℤ) = ((2 * (k : ℤ)) + d) := by
    refine certify hstep hkn h49 h51 h3 h4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h53 : (f (Int.toNat ((5 * x) - (25 * (k : ℤ)) - (12 * d))) : ℤ) = ((10 * x) - (54 * (k : ℤ)) - (26 * d)) := by
    refine certify hstep hkn h50 h52 h49 h49 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have h54 : (f (Int.toNat (x - (k : ℤ))) : ℤ) = ((6 * (k : ℤ)) - (7 * d)) := by
    refine certify hstep hkn h23 h31 h47 h53 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (clear * - hd hkd hxl hxu hnd; omega)
  have hbad := lookup_lt hstep (i := x) (a := ((6 * (k : ℤ)) - (7 * d))) (by clear * - hd hkd hxl hxu hnd; omega) hkn
    (by rw [show x - (k : ℤ) = (x - (k : ℤ)) by clear * - hnd; omega]; exact h54)
  clear * - hd hkd hxl hxu hbad; omega

/-- Immortality for every pair with initial length twice the first lag. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Immortal (2 * k) k

/-- Immortality for every pair with initial length four times the first lag. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → Immortal (4 * k) k

/-- The coprime pairs outside the resolved region and the two positive families. -/
def H3 : Prop := ∀ n k : ℕ, 1 ≤ k → k < n → n.Coprime k →
    n ≠ 2 * k → n ≠ 4 * k → (n < k + 5 ∨ 26 * k < 25 * n) → ¬ Immortal n k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a240821.main := by
  intro h₁ h₂ h₃ n k hk hkn
  constructor
  · intro h
    let d := n.gcd k
    let n' := n / d
    let k' := k / d
    have hd : 0 < d := Nat.gcd_pos_of_pos_right _ hk
    have hnd : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
    have hkd : d * k' = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
    have hk' : 1 ≤ k' := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hkzero : 0 = k := by simpa [hz] using hkd
      exact (Nat.ne_of_gt hk) hkzero.symm
    have hk'n' : k' ≤ n' := by
      apply Nat.le_of_mul_le_mul_left _ hd
      simpa only [hnd, hkd] using hkn
    have hp : n'.Coprime k' := Nat.coprime_div_gcd_div_gcd hd
    have hs : Immortal n' k' := immortal_of_scaled hk' hk'n' hd (by simpa only [hnd, hkd])
    by_cases heq : n' = k'
    · exact False.elim (not_immortal_diag hk' (by simpa only [heq] using hs))
    · have hlt : k' < n' := by omega
      by_cases h2 : n' = 2 * k'
      · left
        rw [← hnd, h2, Nat.mul_left_comm, hkd]
      · by_cases h4 : n' = 4 * k'
        · right
          rw [← hnd, h4, Nat.mul_left_comm, hkd]
        · by_cases hregion : k' + 5 ≤ n' ∧ 25 * n' ≤ 26 * k'
          · exact False.elim (not_immortal_near_diagonal hregion.1 hregion.2 hs)
          · exact False.elim (h₃ n' k' hk' hlt hp h2 h4 (by omega) hs)
  · rintro (rfl | rfl)
    · exact h₁ k hk
    · exact h₂ k hk

end OMA.R_oeis_a240821_R2

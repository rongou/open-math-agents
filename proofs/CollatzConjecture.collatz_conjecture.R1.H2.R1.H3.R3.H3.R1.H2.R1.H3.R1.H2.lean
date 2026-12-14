import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1

/-!
# Finite Collatz stopping-time verification on `[900000, 1200000)`

Proves `CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R1.H2.R1.H3.R1.H2` via a 16-step mod-1024 affine Terras sieve (eliminating 960 of 1024
residues unconditionally for `n >= 600000`) and ten `2^5`-block compressed-step kernel checks
over the 64 surviving mod-1024 classes.
Credit: @gmarisi
-/

open CollatzConjecture

private def cstep2 (x : ℕ) : ℕ :=
  if Nat.beq (x % 2) 0 then x / 2 else (3 * x + 1) / 2

private lemma cstep2_sound (x : ℕ) : ∃ s : ℕ, collatzStep^[s] x = cstep2 x := by
  unfold cstep2
  cases h : Nat.beq (x % 2) 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : x % 2 ≠ 0 := by intro he; rw [he] at h; simp at h
    have ho : ¬ Even x := by rw [Nat.even_iff]; omega
    have hev : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
    refine ⟨2, ?_⟩
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, collatzStep, ho, hev,
      ↓reduceIte]
  · simp only [↓reduceIte]
    have he : Even x := Nat.even_iff.mpr (Nat.beq_eq.mp h)
    refine ⟨1, ?_⟩
    simp only [Function.iterate_one, collatzStep, he, ↓reduceIte]

private def dropsBelow (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => Nat.blt x target
  | fuel + 1, x => if Nat.blt x target then true else dropsBelow target fuel (cstep2 x)

private lemma dropsBelow_sound (target : ℕ) : ∀ fuel x : ℕ,
    dropsBelow target fuel x = true → ∃ i : ℕ, collatzStep^[i] x < target
  | 0, x, h => by
    simp only [dropsBelow, Nat.blt_eq] at h
    exact ⟨0, h⟩
  | fuel + 1, x, h => by
    simp only [dropsBelow] at h
    cases hx : Nat.blt x target
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨s, hs⟩ := cstep2_sound x
      obtain ⟨i, hi⟩ := dropsBelow_sound target fuel (cstep2 x) h
      refine ⟨i + s, ?_⟩
      rw [Function.iterate_add_apply, hs]
      exact hi
    · exact ⟨0, Nat.blt_eq.mp hx⟩

private def terr1024Check : ℕ → ℕ → ℕ → Bool
  | 0, a, b => Nat.blt a 1024 && Nat.blt b ((1024 - a) * 585)
  | k + 1, a, b =>
    if Nat.blt a 1024 then Nat.blt b ((1024 - a) * 585)
    else if Nat.beq (a % 2) 1 then false
    else if Nat.beq (b % 2) 0 then terr1024Check k (a / 2) (b / 2)
    else terr1024Check k (3 * a) (3 * b + 1)

private lemma terr1024Check_sound (q : ℕ) (hq : 585 ≤ q) : ∀ k a b : ℕ,
    terr1024Check k a b = true → ∃ s : ℕ, collatzStep^[s] (a * q + b) < 1024 * q
  | 0, a, b, h => by
    simp only [terr1024Check, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨ha, hb⟩ := h
    refine ⟨0, ?_⟩
    simp only [Function.iterate_zero, id_eq]
    have hmul : (1024 - a) * 585 ≤ (1024 - a) * q := Nat.mul_le_mul_left _ hq
    have hprod : a * q + (1024 - a) * q = 1024 * q := by
      rw [← Nat.add_mul, Nat.add_sub_of_le ha.le]
    omega
  | k + 1, a, b, h => by
    unfold terr1024Check at h
    cases ha : Nat.blt a 1024
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases ha2 : Nat.beq (a % 2) 1
      · simp only [ha2, Bool.false_eq_true, ↓reduceIte] at h
        have haeven : a % 2 = 0 := by
          have hne : a % 2 ≠ 1 := by intro he; rw [he] at ha2; simp at ha2
          omega
        cases hb2 : Nat.beq (b % 2) 0
        · simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
          have hbodd : b % 2 = 1 := by
            have hne : b % 2 ≠ 0 := by intro he; rw [he] at hb2; simp at hb2
            omega
          have hodd : ¬ Even (a * q + b) := by
            rw [Nat.even_iff]
            have : (a * q) % 2 = 0 := by rw [Nat.mul_mod, haeven]; simp
            omega
          obtain ⟨s, hs⟩ := terr1024Check_sound q hq k (3 * a) (3 * b + 1) h
          refine ⟨s + 1, ?_⟩
          rw [Function.iterate_add_apply, Function.iterate_one]
          have hstep : collatzStep (a * q + b) = 3 * a * q + (3 * b + 1) := by
            simp only [collatzStep, hodd, ↓reduceIte]
            ring
          rw [hstep]
          exact hs
        · simp only [hb2, ↓reduceIte] at h
          have hbeven : b % 2 = 0 := Nat.beq_eq.mp hb2
          have hev : Even (a * q + b) := by
            rw [Nat.even_iff]
            have : (a * q) % 2 = 0 := by rw [Nat.mul_mod, haeven]; simp
            omega
          obtain ⟨s, hs⟩ := terr1024Check_sound q hq k (a / 2) (b / 2) h
          refine ⟨s + 1, ?_⟩
          rw [Function.iterate_add_apply, Function.iterate_one]
          have hdiv1 : a = 2 * (a / 2) := by omega
          have hdiv2 : b = 2 * (b / 2) := by omega
          have hsum : a * q + b = 2 * (a / 2 * q + b / 2) := by
            conv_lhs => rw [hdiv1, hdiv2]
            ring
          have hstep : collatzStep (a * q + b) = a / 2 * q + b / 2 := by
            simp only [collatzStep, hev, ↓reduceIte]
            rw [hsum, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          rw [hstep]
          exact hs
      · simp only [ha2, ↓reduceIte, Bool.false_eq_true] at h
    · simp only [ha, ↓reduceIte, Nat.blt_eq] at h
      have ha' : a < 1024 := Nat.blt_eq.mp ha
      refine ⟨0, ?_⟩
      simp only [Function.iterate_zero, id_eq]
      have hmul : (1024 - a) * 585 ≤ (1024 - a) * q := Nat.mul_le_mul_left _ hq
      have hprod : a * q + (1024 - a) * q = 1024 * q := by
        rw [← Nat.add_mul, Nat.add_sub_of_le ha'.le]
      omega

private def surv64 : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

private def checkMod1024 : Bool :=
  (List.range 1024).all fun r =>
    if surv64.elem r then true else terr1024Check 16 1024 r

private lemma checkMod1024_ok : checkMod1024 = true := by decide +kernel

private def checkBlock (f : ℕ → Bool) : ℕ → ℕ → Bool
  | lo, 0 => f lo
  | lo, d + 1 => checkBlock f lo d && checkBlock f (lo + 2 ^ d) d

private lemma checkBlock_sound {f : ℕ → Bool} : ∀ d lo q : ℕ,
    checkBlock f lo d = true → lo ≤ q → q < lo + 2 ^ d → f q = true
  | 0, lo, q, h, h1, h2 => by
    have hq : q = lo := by omega
    simpa [checkBlock, hq] using h
  | d + 1, lo, q, h, h1, h2 => by
    simp only [checkBlock, Bool.and_eq_true] at h
    by_cases hlt : q < lo + 2 ^ d
    · exact checkBlock_sound d lo q h.1 h1 hlt
    · exact checkBlock_sound d (lo + 2 ^ d) q h.2 (by omega) (by rw [pow_succ'] at h2; omega)

private def checkQ (q : ℕ) : Bool :=
  surv64.all fun r =>
    let n := 1024 * q + r
    if Nat.blt n 900000 || Nat.ble 1200000 n then true
    else dropsBelow n 229 n

private lemma chunk0_ok : checkBlock checkQ 878 5 = true := by decide +kernel
private lemma chunk1_ok : checkBlock checkQ 910 5 = true := by decide +kernel
private lemma chunk2_ok : checkBlock checkQ 942 5 = true := by decide +kernel
private lemma chunk3_ok : checkBlock checkQ 974 5 = true := by decide +kernel
private lemma chunk4_ok : checkBlock checkQ 1006 5 = true := by decide +kernel
private lemma chunk5_ok : checkBlock checkQ 1038 5 = true := by decide +kernel
private lemma chunk6_ok : checkBlock checkQ 1070 5 = true := by decide +kernel
private lemma chunk7_ok : checkBlock checkQ 1102 5 = true := by decide +kernel
private lemma chunk8_ok : checkBlock checkQ 1134 5 = true := by decide +kernel
private lemma chunk9_ok : checkBlock checkQ 1166 5 = true := by decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R1.H2 := by
  intro n hlo hhi _
  have hrlt : n % 1024 < 1024 := Nat.mod_lt n (by decide)
  by_cases hmem : surv64.elem (n % 1024) = true
  · have hq : checkQ (n / 1024) = true := by
      by_cases hc0 : n / 1024 < 910
      · exact checkBlock_sound 5 878 (n / 1024) chunk0_ok (by omega) (by omega)
      ·
        by_cases hc1 : n / 1024 < 942
        · exact checkBlock_sound 5 910 (n / 1024) chunk1_ok (by omega) (by omega)
        ·
          by_cases hc2 : n / 1024 < 974
          · exact checkBlock_sound 5 942 (n / 1024) chunk2_ok (by omega) (by omega)
          ·
            by_cases hc3 : n / 1024 < 1006
            · exact checkBlock_sound 5 974 (n / 1024) chunk3_ok (by omega) (by omega)
            ·
              by_cases hc4 : n / 1024 < 1038
              · exact checkBlock_sound 5 1006 (n / 1024) chunk4_ok (by omega) (by omega)
              ·
                by_cases hc5 : n / 1024 < 1070
                · exact checkBlock_sound 5 1038 (n / 1024) chunk5_ok (by omega) (by omega)
                ·
                  by_cases hc6 : n / 1024 < 1102
                  · exact checkBlock_sound 5 1070 (n / 1024) chunk6_ok (by omega) (by omega)
                  ·
                    by_cases hc7 : n / 1024 < 1134
                    · exact checkBlock_sound 5 1102 (n / 1024) chunk7_ok (by omega) (by omega)
                    ·
                      by_cases hc8 : n / 1024 < 1166
                      · exact checkBlock_sound 5 1134 (n / 1024) chunk8_ok (by omega) (by omega)
                      ·
                        exact checkBlock_sound 5 1166 (n / 1024) chunk9_ok (by omega) (by omega)
    have hmem' : n % 1024 ∈ surv64 := List.elem_iff.mp hmem
    have hr := List.all_eq_true.mp hq (n % 1024) hmem'
    have hdiv : 1024 * (n / 1024) + n % 1024 = n := Nat.div_add_mod n 1024
    dsimp only at hr
    rw [hdiv] at hr
    have h1 : Nat.blt n 900000 = false := by
      cases hc : Nat.blt n 900000
      · rfl
      · have := Nat.blt_eq.mp hc; omega
    have h2 : Nat.ble 1200000 n = false := by
      cases hc : Nat.ble 1200000 n
      · rfl
      · have := Nat.ble_eq.mp hc; omega
    rw [h1, h2] at hr
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hr
    exact dropsBelow_sound n 229 n hr
  · have hchk := List.all_eq_true.mp checkMod1024_ok (n % 1024) (List.mem_range.mpr hrlt)
    simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hchk
    obtain ⟨s, hs⟩ := terr1024Check_sound (n / 1024) (by omega) 16 1024 (n % 1024) hchk
    have hdiv : 1024 * (n / 1024) + n % 1024 = n := Nat.div_add_mod n 1024
    rw [hdiv] at hs
    exact ⟨s, lt_of_lt_of_le hs (by omega)⟩

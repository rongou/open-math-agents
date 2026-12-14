import OMAReductions.R_oeis_a245396_R1

/-!
Finite prime-gap certificate.
Reduction credit: @goldjoshua81-dev.
Apache-2.0.
-/

namespace A245396Finite

open OMA.S_oeis_a245396

private theorem cert_sound (n p q : ℕ) (hn : 0 < n) (hp : 0 < p)
    (hc : q ^ n < p ^ (n + 1)) :
    (q : ℝ) < (p : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 ≤ (q : ℝ) / p := by positivity
  have hcR : (q : ℝ) ^ n < (p : ℝ) ^ (n + 1) := by exact_mod_cast hc
  have hr : ((q : ℝ) / p) ^ n < p := by
    rw [div_pow, div_lt_iff₀ (pow_pos hpR _)]
    simpa only [pow_succ, mul_comm] using hcR
  have hroot := Real.rpow_lt_rpow (pow_nonneg hx n) hr
    (inv_pos.mpr hnR)
  rw [Real.pow_rpow_inv_natCast hx (Nat.ne_of_gt hn)] at hroot
  rw [Real.rpow_add hpR, Real.rpow_one]
  simpa only [one_div, mul_comm] using (div_lt_iff₀ hpR).mp hroot

-- Below 170², every composite has a prime factor at most 169.
private def primeTest (p : ℕ) : Bool :=
  if p ≤ 169 then decide (p.Prime ∧ p < 28900)
  else decide (p.Coprime (Nat.factorial 169) ∧ p < 28900)

private theorem primeTest_iff (p : ℕ) :
    primeTest p = true ↔ p.Prime ∧ p < 28900 := by
  unfold primeTest
  split
  · exact decide_eq_true_iff
  · rename_i h
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨hc, hb⟩
      refine ⟨?_, hb⟩
      by_contra hnp
      have hf := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
      have hm := Nat.mul_le_mul (show 170 ≤ p.minFac by omega)
        (show 170 ≤ p.minFac by omega)
      rw [sq] at hsq
      omega
    · rintro ⟨hp, hb⟩
      exact ⟨hp.coprime_factorial_of_lt (by omega), hb⟩

private def nextP : ℕ → ℕ → ℕ
  | 0, p => p + 1
  | f + 1, p =>
      if primeTest (p + 1) = true then p + 1
      else nextP f (p + 1)

private theorem next_spec (f p : ℕ) :
    p < nextP f p ∧
      ∀ r : ℕ, p < r → r < nextP f p → r < 28900 →
        ¬ r.Prime := by
  induction f generalizing p with
  | zero =>
    simp only [nextP]
    exact ⟨by omega, by intro r hr hs; omega⟩
  | succ f ih =>
    rw [nextP]
    split
    · exact ⟨by omega, by intro r hr hs; omega⟩
    · rename_i h
      obtain ⟨hl, hg⟩ := ih (p + 1)
      refine ⟨by omega, ?_⟩
      intro r hr hs hb hp
      by_cases he : r = p + 1
      · subst r
        exact h ((primeTest_iff _).2 ⟨hp, hb⟩)
      · exact hg r (by omega) hs hb hp

private theorem nth_prime (i : ℕ) :
    (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem next_eq (i p : ℕ)
    (hp : Nat.nth Nat.Prime i = p)
    (hq : primeTest (nextP 64 p) = true) :
    Nat.nth Nat.Prime (i + 1) = nextP 64 p := by
  have hq' := (primeTest_iff _).1 hq
  obtain ⟨hgt, hgap⟩ := next_spec 64 p
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlt : p < Nat.nth Nat.Prime (i + 1) := by
    rw [← hp]
    exact hmono (Nat.lt_succ_self i)
  apply le_antisymm
  · by_contra! h
    have h' := Nat.le_nth_of_lt_nth_succ h hq'.1
    omega
  · by_contra! h
    exact hgap _ hlt h (h.trans hq'.2) (nth_prime _)

private def gapOK (i : ℕ) : Prop :=
  (Nat.nth Nat.Prime (i + 1) : ℝ) <
    (Nat.nth Nat.Prime i : ℝ) ^ (1 + 1 / ((i + 1 : ℕ) : ℝ))

private def run : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, p => some p
  | f + 1, i, p =>
      let q := nextP 64 p
      if primeTest q = true ∧ q ^ (i + 1) < p ^ (i + 1 + 1)
      then run f (i + 1) q
      else none

private theorem run_sound (f i p z : ℕ)
    (hp : Nat.nth Nat.Prime i = p)
    (hr : run f i p = some z) :
    Nat.nth Nat.Prime (i + f) = z ∧
      ∀ k : ℕ, k < f → gapOK (i + k) := by
  induction f generalizing i p with
  | zero =>
    have hz : p = z := by simpa only [run, Option.some.injEq] using hr
    exact ⟨by simpa only [Nat.add_zero, hp] using hz,
      fun k hk => by omega⟩
  | succ f ih =>
    let q := nextP 64 p
    change (if primeTest q = true ∧ q ^ (i + 1) < p ^ (i + 1 + 1)
        then run f (i + 1) q else none) = some z at hr
    by_cases hc : primeTest q = true ∧ q ^ (i + 1) < p ^ (i + 1 + 1)
    · rw [if_pos hc] at hr
      have hq : Nat.nth Nat.Prime (i + 1) = q :=
        next_eq i p hp hc.1
      have hpos : 0 < p := by
        rw [← hp]
        exact (nth_prime i).pos
      obtain ⟨he, hall⟩ := ih (i + 1) q hq hr
      refine ⟨?_, ?_⟩
      · rw [show i + (f + 1) = i + 1 + f by omega]
        exact he
      · intro k hk
        cases k with
        | zero =>
          unfold gapOK
          simp only [Nat.add_zero, hp, hq]
          exact cert_sound (i + 1) p q (by omega)
            hpos hc.2
        | succ k =>
          rw [show i + k.succ = i + 1 + k by omega]
          exact hall k (by omega)
    · rw [if_neg hc] at hr
      cases hr

private def anchor (j : ℕ) : ℕ :=
  ([2, 547, 1229, 1993, 2749, 3581, 4421, 5281,
    6143, 7001, 7927, 8837, 9739, 10663, 11677,
    12569, 13513, 14533, 15413, 16411, 17393,
    18329, 19427, 20359, 21391, 22343, 23327,
    24317, 25409, 26407, 27457] : List ℕ).getD j 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem block (j : Fin 30) :
    run 100 (100 * j.val) (anchor j.val) =
      some (anchor (j.val + 1)) := by
  fin_cases j <;> decide +kernel

private theorem anchor_sound (j : ℕ) (hj : j ≤ 30) :
    Nat.nth Nat.Prime (100 * j) = anchor j := by
  induction j with
  | zero =>
    simp [anchor, Nat.nth_prime_zero_eq_two]
  | succ j ih =>
    have hh : j < 30 := by omega
    have he := (run_sound 100 (100 * j) (anchor j)
      (anchor (j + 1)) (ih (by omega)) (block ⟨j, hh⟩)).1
    rw [show 100 * j.succ = 100 * j + 100 by omega]
    exact he

private theorem gap_in_range (k : ℕ) (hk : k < 3000) :
    gapOK k := by
  let j := k / 100
  have hj : j < 30 := by
    dsimp [j]
    omega
  have h := (run_sound 100 (100 * j) (anchor j)
    (anchor (j + 1)) (anchor_sound j hj.le)
    (block ⟨j, hj⟩)).2 (k % 100) (by omega)
  have he : 100 * j + k % 100 = k := by
    dsimp [j]
    omega
  simpa only [he] using h

end A245396Finite

open OMA.S_oeis_a245396

theorem OMA.solution : OMA.R_oeis_a245396_R1.H1 := by
  intro n hn hb
  have h := A245396Finite.gap_in_range (n - 1) (by omega)
  unfold A245396Finite.gapOK at h
  rw [show n - 1 + 1 = n by omega] at h
  simpa only [pr, Nat.add_sub_cancel] using h

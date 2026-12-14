import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2
import Mathlib

/-!
# An all-split-prime reduction of the A105751 rational orbit bound

For (p=5) the scaled rational sum is a unit. Hensel's lemma then
reduces the remaining estimate to separation from a moving root.
For split primes above five the two derivative estimates are kept.

This combines the derivative and moving-root arguments into a single
reduction of the rational orbit step from PR #121844.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R3

open Finset Filter

section RationalDerivative

theorem unit_circle (u v : ℕ → ℚ) (hu : u 0 = 1) (hv : v 0 = 0)
    (step : ∀ n : ℕ, let k : ℚ := (n : ℚ) + 1
      (1 + k^2) * u (n+1) = (1 - k^2) * u n - 2*k*v n ∧
      (1 + k^2) * v (n+1) = 2*k*u n + (1 - k^2) * v n) (n : ℕ) :
    u n ^ 2 + v n ^ 2 = 1 := by
  induction n with
  | zero => simp [hu, hv]
  | succ n ih =>
    let k : ℚ := n + 1
    have hk : (1 + k^2)^2 ≠ 0 := by positivity
    obtain ⟨hx, hy⟩ := step n
    apply mul_left_cancel₀ hk
    calc
      _ = ((1 + k^2) * u (n+1))^2 + ((1 + k^2) * v (n+1))^2 := by ring
      _ = (1 + k^2)^2 * (u n^2 + v n^2) := by
        dsimp [k]
        rw [hx, hy]
        ring
      _ = _ := by rw [ih]

variable {p : ℕ} [Fact p.Prime]

theorem val_parts (p : ℕ) [Fact p.Prime] (x : ℚ) :
    (padicValInt p x.num : ℤ) = max (padicValRat p x) 0 ∧
    (padicValNat p x.den : ℤ) = max (-padicValRat p x) 0 := by
  have hp : p.Prime := Fact.out
  have h : padicValInt p x.num = 0 ∨ padicValNat p x.den = 0 := by
    by_cases hd : p ∣ x.den
    · left
      change padicValNat p x.num.natAbs = 0
      apply padicValNat.eq_zero_of_not_dvd
      intro hn
      have hdvd := Nat.dvd_gcd hn hd
      rw [x.reduced.gcd_eq_one] at hdvd
      exact hp.ne_one (Nat.eq_one_of_dvd_one hdvd)
    · exact Or.inr (padicValNat.eq_zero_of_not_dvd hd)
  unfold padicValRat
  omega

theorem circle_denominator (hp : 2 < p) (u v : ℚ) (hc : u^2 + v^2 = 1) :
    padicValInt p (1-u).num = 2 * padicValNat p (v / (1-u)).den := by
  by_cases hu : 1-u = 0
  · simp [hu]
  let t := v / (1-u)
  have hid : (1-u) * (t^2 + 1) = 2 := by
    dsimp [t]
    field_simp
    nlinarith
  have hn : t^2 + 1 ≠ 0 := by positivity
  have htwo : padicValRat p 2 = 0 := by
    have h : ¬p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
    simpa using (show padicValRat p (↑(2 : ℕ)) = 0 by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd h]
      simp)
  have hprod := padicValRat.mul (p := p) hu hn
  rw [hid, htwo] at hprod
  have hnum := (val_parts p (1-u)).1
  have hden := (val_parts p t).2
  change padicValInt p (1-u).num = 2 * padicValNat p t.den
  have hs : padicValRat p (t^2) = 2 * padicValRat p t := by
    rw [padicValRat.pow]
    norm_num
  have ho : padicValRat p 1 = 0 := by simp
  by_cases ht : padicValRat p t < 0
  · have ht0 : t ≠ 0 := by
      intro h
      simp [h] at ht
    have he := padicValRat.add_eq_of_lt (p := p) hn (pow_ne_zero 2 ht0)
      one_ne_zero (by omega)
    omega
  · have he := padicValRat.min_le_padicValRat_add (p := p) hn
    omega

theorem translate_den (p : ℕ) [Fact p.Prime] (z k : ℚ)
    (hk : 0 ≤ padicValRat p k) :
    padicValNat p (z-k).den = padicValNat p z.den := by
  have h1 := (val_parts p (z-k)).2
  have h2 := (val_parts p z).2
  by_cases hz : z = 0
  · rw [hz, zero_sub]
    rw [hz, zero_sub, padicValRat.neg] at h1
    rw [hz, padicValRat.zero] at h2
    omega
  by_cases ht : z-k = 0
  · rw [ht, sub_eq_zero.mp ht]
    rw [ht, padicValRat.zero] at h1
    rw [sub_eq_zero.mp ht] at h2
    omega
  have ha := padicValRat.min_le_padicValRat_add (p := p)
    (show z + -k ≠ 0 by rwa [← sub_eq_add_neg])
  rw [padicValRat.neg, ← sub_eq_add_neg] at ha
  have hb := padicValRat.min_le_padicValRat_add (p := p)
    (show z-k+k ≠ 0 by rwa [sub_add_cancel])
  rw [sub_add_cancel] at hb
  omega

theorem scale_den (p : ℕ) [Fact p.Prime] (s t : ℚ) (hs : s ≠ 0)
    (hs0 : 0 ≤ padicValRat p s) :
    padicValNat p (s*t).den = padicValNat p t.den - padicValInt p s.num := by
  by_cases ht : t = 0
  · simp [ht]
  have h := (val_parts p (s*t)).2
  rw [padicValRat.mul hs ht] at h
  have ht' := (val_parts p t).2
  have hs' := (val_parts p s).1
  omega

/-- A and B are the coordinates of the product of 1+kix at x=1.
    D and E are their derivatives there, using the product rule. -/
theorem product_derivative (A B D E : ℕ → ℚ) (hd : D 0 = 0) (he : E 0 = 0)
    (step : ∀ n : ℕ, let k : ℚ := (n : ℚ)+1
      A (n+1) = A n - k*B n ∧ B (n+1) = B n + k*A n ∧
      D (n+1) = D n - k*E n - k*B n ∧ E (n+1) = E n + k*D n + k*A n)
    (n : ℕ) :
    D n = (∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) * A n - (∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) * B n ∧
    E n = (∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) * B n + (∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) * A n := by
  induction n with
  | zero => simp [hd, he]
  | succ n ih =>
    obtain ⟨ha, hb, hd', he'⟩ := step n
    have hs : (∑ k ∈ range (n+1+1), (k : ℚ) / (1+(k : ℚ)^2)) = (∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) + ((n : ℚ)+1)/(1+((n : ℚ)+1)^2) := by

      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
    have hr : (∑ k ∈ range (n+1+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) = (∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) + ((n : ℚ)+1)^2/(1+((n : ℚ)+1)^2) := by

      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one]
    rw [hd', he', ha, hb, ih.1, ih.2, hs, hr]
    constructor <;> field_simp <;> ring

/-- Exact loss of depth on passing to the scaled logarithmic derivative.
    Both valuations on the right are natural numbers. -/
theorem log_derivative_depth (p : ℕ) [Fact p.Prime] (A B E q : ℚ) (n : ℕ)
    (hb : B ≠ 0) (he : E = (∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) * B + (∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) * A)
    (hs : q*(∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)) ≠ 0) (hs0 : 0 ≤ padicValRat p (q*(∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2))))
    (hr0 : 0 ≤ padicValRat p (q*(∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)))) :
    padicValNat p (q*E/B).den =
      padicValNat p (A/B).den - padicValInt p (q*(∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2))).num := by
  have h : q*E/B = (q*(∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)))*(A/B) - (-(q*(∑ k ∈ range (n+1), (k : ℚ)^2 / (1+(k : ℚ)^2)))) := by
    rw [he]
    field_simp
    ring
  rw [h, translate_den p _ _ (by rw [padicValRat.neg]; exact hr0),
    scale_den p _ _ hs hs0]

/-- Clearing the largest depth among the individual norms suffices for
    both rational sums, even if cancellation raises their valuations. -/
theorem scaled_sum_integral (p : ℕ) [Fact p.Prime] (m n : ℕ)
    (h : ∀ k ≤ n, padicValNat p (1+k^2) ≤ m) (f : ℕ → ℕ)
    (hf : f 0 = 0) (hpos : ∀ k : ℕ, 0 < k → 0 < f k) :
    0 ≤ padicValRat p ((p : ℚ)^m *
      ∑ k ∈ range (n+1), (f k : ℚ) / (1+(k : ℚ)^2)) := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    have hrest := ih (fun k hk => h k (by omega))
    have hterm : 0 ≤ padicValRat p ((p : ℚ)^m *
        ((f (n+1) : ℚ) / (1+((n+1 : ℕ) : ℚ)^2))) := by
      have hp' := hp.pos
      have hk := hpos (n+1) (by omega)
      have hc : (1 : ℚ) + ((n+1 : ℕ) : ℚ)^2 = ↑(1+(n+1)^2 : ℕ) := by simp
      rw [hc, padicValRat.mul (by positivity) (by positivity),
        padicValRat.div (by positivity) (by positivity), padicValRat.pow,
        padicValRat.self hp.one_lt, padicValRat.of_nat, padicValRat.of_nat, mul_one]
      have := h (n+1) (by omega)
      omega
    rw [Finset.sum_range_succ, mul_add]
    apply le_trans (le_min hrest hterm)
    apply padicValRat.min_le_padicValRat_add
    have hp' := hp.pos
    have hk := hpos (n+1) (by omega)
    positivity

theorem derivative_depth_at_scale (p : ℕ) [Fact p.Prime] (m n : ℕ)
    (hall : ∀ k ≤ n+1, padicValNat p (1+k^2) ≤ m)
    (A B D E : ℕ → ℚ) (hd : D 0 = 0) (he : E 0 = 0)
    (step : ∀ j : ℕ, let k : ℚ := (j : ℚ)+1
      A (j+1) = A j - k*B j ∧ B (j+1) = B j + k*A j ∧
      D (j+1) = D j - k*E j - k*B j ∧ E (j+1) = E j + k*D j + k*A j)
    (hb : B (n+1) ≠ 0) :
    padicValNat p ((p : ℚ)^m * E (n+1) / B (n+1)).den =
      padicValNat p (A (n+1) / B (n+1)).den -
        padicValInt p ((p : ℚ)^m * (∑ k ∈ range (n+1+1), (k : ℚ) / (1+(k : ℚ)^2))).num := by
  have hp : p.Prime := Fact.out
  have hp' := hp.pos
  apply log_derivative_depth p _ _ _ _ _ hb (product_derivative A B D E hd he step (n+1)).2
  · rw [Finset.sum_range_succ]
    positivity
  · exact scaled_sum_integral p m (n+1) hall (fun k => k) rfl (fun _ hk => hk)
  · have hr : (∑ k ∈ range (n+1+1), (k : ℚ)^2 / (1+(k : ℚ)^2)) =
        ∑ k ∈ range (n+1+1), (↑(k^2 : ℕ) : ℚ) / (1+(k : ℚ)^2) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.cast_pow]
    rw [hr]
    exact scaled_sum_integral p m (n+1) hall (fun k => k^2) (by decide)
      (fun _ hk => by positivity)

lemma coords_exist :
    ∃ A B D E : ℕ → ℚ, A 0 = 1 ∧ B 0 = 0 ∧ D 0 = 0 ∧ E 0 = 0 ∧
      (∀ j : ℕ, let k : ℚ := (j : ℚ) + 1
        A (j+1) = A j - k*B j ∧ B (j+1) = B j + k*A j ∧
        D (j+1) = D j - k*E j - k*B j ∧ E (j+1) = E j + k*D j + k*A j) := by
  let s : ℕ → (ℚ × ℚ) × (ℚ × ℚ) :=
    Nat.rec (motive := fun _ => (ℚ × ℚ) × (ℚ × ℚ)) ((1, 0), (0, 0)) (fun j z =>
      let k : ℚ := (j : ℚ) + 1
      ((z.1.1 - k*z.1.2, z.1.2 + k*z.1.1),
       (z.2.1 - k*z.2.2 - k*z.1.2, z.2.2 + k*z.2.1 + k*z.1.1)))
  refine ⟨fun n => (s n).1.1, fun n => (s n).1.2, fun n => (s n).2.1,
    fun n => (s n).2.2, rfl, rfl, rfl, rfl, ?_⟩
  intro j
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma coords_chart (u v A B : ℕ → ℚ) (hu : u 0 = 1) (hv : v 0 = 0)
    (ha : A 0 = 1) (hb : B 0 = 0)
    (step : ∀ n : ℕ, let k : ℚ := (n : ℚ) + 1
      (1 + k^2) * u (n+1) = (1 - k^2) * u n - 2*k*v n ∧
      (1 + k^2) * v (n+1) = 2*k*u n + (1 - k^2) * v n)
    (hab : ∀ n : ℕ, let k : ℚ := (n : ℚ) + 1
      A (n+1) = A n - k*B n ∧ B (n+1) = B n + k*A n)
    (n : ℕ) : (B n = 0 → u n = 1) ∧ v n / (1-u n) = A n / B n := by
  have hinv : ∀ m : ℕ,
      0 < A m^2 + B m^2 ∧
      (A m^2 + B m^2) * u m = A m^2 - B m^2 ∧
      (A m^2 + B m^2) * v m = 2*A m*B m := by
    intro m
    induction m with
    | zero => simp [ha, hb, hu, hv]
    | succ m ih =>
      obtain ⟨hq, h1, h2⟩ := ih
      let k : ℚ := (m : ℚ) + 1
      obtain ⟨hsu, hsv⟩ := step m
      obtain ⟨hA, hB⟩ := hab m
      have hq' : A (m+1)^2 + B (m+1)^2 =
          (1+k^2) * (A m^2+B m^2) := by
        rw [hA, hB]
        dsimp [k]
        ring
      have h1' : (A (m+1)^2+B (m+1)^2) * u (m+1) =
          A (m+1)^2-B (m+1)^2 := by
        rw [hq']
        calc
          (1+k^2) * (A m^2+B m^2) * u (m+1) =
              (A m^2+B m^2) * ((1+k^2)*u (m+1)) := by ring
          _ = (A m^2+B m^2) * ((1-k^2)*u m-2*k*v m) := by rw [hsu]
          _ = (A m^2-B m^2)*(1-k^2)-4*k*A m*B m := by
            linear_combination (1-k^2)*h1 - 2*k*h2
          _ = A (m+1)^2-B (m+1)^2 := by
            rw [hA, hB]
            dsimp only [k]
            ring
      have h2' : (A (m+1)^2+B (m+1)^2) * v (m+1) =
          2*A (m+1)*B (m+1) := by
        rw [hq']
        calc
          (1+k^2) * (A m^2+B m^2) * v (m+1) =
              (A m^2+B m^2) * ((1+k^2)*v (m+1)) := by ring
          _ = (A m^2+B m^2) * (2*k*u m+(1-k^2)*v m) := by rw [hsv]
          _ = 2*k*(A m^2-B m^2)+2*(1-k^2)*A m*B m := by
            linear_combination 2*k*h1 + (1-k^2)*h2
          _ = 2*A (m+1)*B (m+1) := by
            rw [hA, hB]
            dsimp only [k]
            ring
      refine ⟨?_, h1', h2'⟩
      rw [hq']
      exact mul_pos (by positivity) hq
  obtain ⟨hq, h1, h2⟩ := hinv n
  have hqne : A n^2+B n^2 ≠ 0 := ne_of_gt hq
  have hd : (A n^2+B n^2)*(1-u n) = 2*B n^2 := by
    linear_combination -h1
  have hz (hB : B n = 0) : u n = 1 := by
    have hzero : (A n^2+B n^2)*(1-u n) = 0 := by simpa [hB] using hd
    linarith [(mul_eq_zero.mp hzero).resolve_left hqne]
  refine ⟨hz, ?_⟩
  by_cases hB : B n = 0
  · simp [hz hB, hB]
  · have hden : 1-u n ≠ 0 := by
      intro h
      rw [h, mul_zero] at hd
      exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 hB)) hd.symm
    apply (div_eq_div_iff hden hB).2
    apply mul_left_cancel₀ hqne
    linear_combination B n * h2 + A n * h1

end RationalDerivative

section SumFiveArithmetic

private lemma hensel_neg_one_succ (k : ℕ) : ∃ r : ℕ, 5 ^ (k + 1) ∣ r ^ 2 + 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction k with
  | zero => exact ⟨2, by norm_num⟩
  | succ k ih =>
    obtain ⟨r, c, hc⟩ := ih
    have hnr : ¬ 5 ∣ r := by
      intro h
      have h5 : 5 ∣ r ^ 2 + 1 := dvd_trans (dvd_pow_self 5 (Nat.succ_ne_zero k)) ⟨c, hc⟩
      have h1 : 5 ∣ 1 := (Nat.dvd_add_right (dvd_pow h (by decide))).mp h5
      omega
    have h2r : (2 * (r : ZMod 5)) ≠ 0 := by
      intro h
      have h5 : 5 ∣ 2 * r := (ZMod.natCast_eq_zero_iff (2 * r) 5).mp (by push_cast; exact h)
      exact hnr ((Nat.Prime.dvd_mul (by decide)).mp h5 |>.resolve_left (by decide))
    let x : ℕ := ((-(c : ZMod 5)) / (2 * (r : ZMod 5))).val
    have hx : (2 * r * x + c : ZMod 5) = 0 := by
      have hxv : (x : ZMod 5) = -(c : ZMod 5) / (2 * (r : ZMod 5)) := ZMod.natCast_zmod_val _
      push_cast
      rw [hxv, mul_div_cancel₀ _ h2r, neg_add_cancel]
    obtain ⟨d, hd⟩ := (ZMod.natCast_eq_zero_iff (2 * r * x + c) 5).mp (by simpa using hx)
    refine ⟨r + x * 5 ^ (k + 1), d + x ^ 2 * 5 ^ k, ?_⟩
    have hpow : 5 ^ (k + 1 + 1) = 5 ^ (k + 1) * 5 := pow_succ 5 (k + 1)
    have hpow2 : (5 ^ (k + 1)) ^ 2 = 5 ^ (k + 1 + 1) * 5 ^ k := by
      rw [← pow_mul, ← pow_add, show (k + 1) * 2 = k + 1 + 1 + k by omega]
    calc
      (r + x * 5 ^ (k + 1)) ^ 2 + 1
          = (r ^ 2 + 1) + 2 * r * x * 5 ^ (k + 1) + x ^ 2 * (5 ^ (k + 1)) ^ 2 := by ring
      _ = 5 ^ (k + 1) * (2 * r * x + c) + x ^ 2 * (5 ^ (k + 1)) ^ 2 := by rw [hc]; ring
      _ = 5 ^ (k + 1) * (5 * d) + x ^ 2 * (5 ^ (k + 1 + 1) * 5 ^ k) := by rw [hd, hpow2]
      _ = 5 ^ (k + 1 + 1) * (d + x ^ 2 * 5 ^ k) := by rw [hpow]; ring

private lemma critical_table_five (i j : Fin 5) (α : ZMod 5)
    (hpos : 0 < i.val + j.val) (hle : i.val + j.val ≤ 4)
    (hij : i.val ≤ j.val + 1) (hji : j.val ≤ i.val + 1)
    (h1 : ∀ l : Fin 5, l.val < i.val → α + (l.val : ZMod 5) ≠ 0)
    (h2 : ∀ l : Fin 5, l.val < j.val → α - 1 - (l.val : ZMod 5) ≠ 0) :
    (∑ l ∈ range i.val, (α + (l : ZMod 5))⁻¹) -
      (∑ l ∈ range j.val, (α - 1 - (l : ZMod 5))⁻¹) ≠ 0 := by
  have hsum_eq (m : ℕ) (hm : m ≤ 2) (f : ℕ → ZMod 5) :
      ∑ l ∈ range m, f l = if m = 0 then 0 else if m = 1 then f 0 else f 0 + f 1 := by
    rcases m with _ | _ | _ | m'
    · simp
    · simp
    · simp [Finset.sum_range_succ]
    · omega
  rw [hsum_eq i.val (by omega), hsum_eq j.val (by omega)]
  revert i j α hpos hle hij hji h1 h2
  decide +kernel

private lemma mod_pow_five_roots {m r k : ℕ} (hm : 1 ≤ m) (hr : 5 ^ (m + 1) ∣ r ^ 2 + 1) :
    5 ^ m ∣ 1 + k ^ 2 ↔ k % 5 ^ m = r % 5 ^ m ∨ k % 5 ^ m = 5 ^ m - r % 5 ^ m := by
  let q := 5 ^ m
  let b := r % q
  have hq0 : 0 < q := by positivity
  have h5q : 5 ∣ q := dvd_pow_self 5 (by omega)
  have hqr : q ∣ r ^ 2 + 1 := dvd_trans (pow_dvd_pow 5 (Nat.le_succ m)) hr
  have hnr : ¬ 5 ∣ r := by
    intro h
    have h5 : 5 ∣ r ^ 2 + 1 := dvd_trans h5q hqr
    have h1 : 5 ∣ 1 := (Nat.dvd_add_right (dvd_pow h (by decide))).mp h5
    omega
  have hb_lt : b < q := Nat.mod_lt r hq0
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    exact hnr (dvd_trans h5q (Nat.dvd_of_mod_eq_zero hb0))
  have hb'_lt : q - b < q := by omega
  have hbz : (b : ZMod q) = (r : ZMod q) := (ZMod.natCast_mod r q)
  have hb'z : ((q - b : ℕ) : ZMod q) = -(r : ZMod q) := by
    have hsum : b + (q - b) = q := by omega
    have hz : ((b + (q - b) : ℕ) : ZMod q) = 0 := by rw [hsum]; simp
    push_cast at hz
    rw [hbz] at hz
    exact eq_neg_of_add_eq_zero_right hz
  constructor
  · intro hk
    have hpz : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
    have hkz : (5 : ℤ) ^ m ∣ 1 + (k : ℤ) ^ 2 := by exact_mod_cast hk
    have hrz : (5 : ℤ) ^ m ∣ 1 + (r : ℤ) ^ 2 := by
      have hqr' : 5 ^ m ∣ 1 + r ^ 2 := by rw [Nat.add_comm]; exact hqr
      exact_mod_cast hqr'
    have hprod : (5 : ℤ) ^ m ∣ ((k : ℤ) - r) * ((k : ℤ) + r) := by
      rw [show ((k : ℤ) - r) * ((k : ℤ) + r) = (1 + (k : ℤ) ^ 2) - (1 + (r : ℤ) ^ 2) by ring]
      exact dvd_sub hkz hrz
    have hpr : ¬ (5 : ℤ) ∣ (r : ℤ) := by exact_mod_cast hnr
    have hpTwo : ¬ (5 : ℤ) ∣ (2 : ℤ) := by decide
    have not_both (hsub : (5 : ℤ) ∣ (k : ℤ) - r) (hadd : (5 : ℤ) ∣ (k : ℤ) + r) : False := by
      have htwoR : (5 : ℤ) ∣ 2 * (r : ℤ) := by
        rw [show (2 : ℤ) * r = ((k : ℤ) + r) - ((k : ℤ) - r) by ring]
        exact dvd_sub hadd hsub
      exact (hpz.dvd_or_dvd htwoR).elim hpTwo hpr
    have hqZ : (q : ℤ) = (5 : ℤ) ^ m := Nat.cast_pow 5 m
    by_cases hsub : (5 : ℤ) ∣ (k : ℤ) - r
    · left
      have hdvd := hpz.pow_dvd_of_dvd_mul_right m (not_both hsub) hprod
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) - r) q).mpr (hqZ ▸ hdvd)
      push_cast at hzero
      have hkz' : (k : ZMod q) = (r : ZMod q) := sub_eq_zero.mp hzero
      rw [← hbz] at hkz'
      have hmod := (ZMod.natCast_eq_natCast_iff' k b q).mp hkz'
      rwa [Nat.mod_eq_of_lt hb_lt] at hmod
    · right
      have hdvd := hpz.pow_dvd_of_dvd_mul_left m hsub hprod
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd ((k : ℤ) + r) q).mpr (hqZ ▸ hdvd)
      push_cast at hzero
      have hkz' : (k : ZMod q) = -(r : ZMod q) := eq_neg_of_add_eq_zero_left hzero
      rw [← hb'z] at hkz'
      have hmod := (ZMod.natCast_eq_natCast_iff' k (q - b) q).mp hkz'
      rwa [Nat.mod_eq_of_lt hb'_lt] at hmod
  · intro h
    have hsq : ((1 + k ^ 2 : ℕ) : ZMod q) = 0 := by
      have hrz : ((1 + r ^ 2 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff (1 + r ^ 2) q).mpr (by rw [Nat.add_comm]; exact hqr)
      rcases h with hk | hk
      · have hkz : (k : ZMod q) = (r : ZMod q) := by
          rw [← ZMod.natCast_mod k q, hk, ZMod.natCast_mod]
        push_cast
        rw [hkz]
        simpa using hrz
      · have hkz : (k : ZMod q) = -(r : ZMod q) := by
          rw [← ZMod.natCast_mod k q, hk, hb'z]
        push_cast
        rw [hkz, neg_sq]
        simpa using hrz
    exact (ZMod.natCast_eq_zero_iff (1 + k ^ 2) q).mp hsq

private lemma range_mod_count_bij (n q b : ℕ) (hq : 0 < q) (_hb : b < q) :
    ∀ l : ℕ, l < (n + q - b) / q ↔ b + l * q < n + 1 := by
  intro l
  rw [Nat.lt_div_iff_mul_lt hq]
  omega

private lemma sum_five_unit_frac (n : ℕ) (hn : 2 ≤ n) :
    let m := (range (n + 1)).sup (fun k => padicValNat 5 (1 + k ^ 2))
    let s := ∑ k ∈ range (n + 1), (k : ℚ) / (1 + (k : ℚ) ^ 2)
    ∃ M U : ℕ, 0 < M ∧ 0 < U ∧ ¬ 5 ∣ M ∧ ¬ 5 ∣ U ∧
      (5 : ℚ) ^ m * s = (M : ℚ) / (U : ℚ) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro m s
  have hm1 : 1 ≤ m := by
    have h2 : padicValNat 5 (1 + 2 ^ 2) ≤ m :=
      Finset.le_sup (f := fun k => padicValNat 5 (1 + k ^ 2)) (mem_range.mpr (by omega))
    have hv2 : padicValNat 5 (1 + 2 ^ 2) = 1 := by
      rw [show 1 + 2 ^ 2 = 5 by norm_num, padicValNat.self (by decide)]
    omega
  let q : ℕ := 5 ^ m
  have hq0 : 0 < q := by positivity
  have h5q : 5 ∣ q := dvd_pow_self 5 (by omega)
  have hq_odd : q % 2 = 1 := by
    have : (5 : ℕ) ^ m % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    exact this
  let v (k : ℕ) : ℕ := padicValNat 5 (1 + k ^ 2)
  let u (k : ℕ) : ℕ := (1 + k ^ 2) / 5 ^ (v k)
  have hvk_le (k : ℕ) (hk : k ∈ range (n + 1)) : v k ≤ m :=
    Finset.le_sup (f := v) hk
  have hdk (k : ℕ) : 1 + k ^ 2 = 5 ^ (v k) * u k := by
    have hdvd : 5 ^ (v k) ∣ 1 + k ^ 2 :=
      (padicValNat_dvd_iff_le (by positivity : 1 + k ^ 2 ≠ 0)).mpr le_rfl
    exact (Nat.mul_div_cancel' hdvd).symm
  have hunk (k : ℕ) : ¬ 5 ∣ u k := by
    intro h
    have hpow : 5 ^ (v k + 1) ∣ 1 + k ^ 2 := by
      rw [hdk k, pow_succ]
      exact mul_dvd_mul_left _ h
    have hle := (padicValNat_dvd_iff_le (by positivity : 1 + k ^ 2 ≠ 0)).mp hpow
    change v k + 1 ≤ v k at hle
    omega
  let U : ℕ := ∏ k ∈ range (n + 1), u k
  have hU_ndvd : ¬ 5 ∣ U := by
    intro h
    obtain ⟨k, hk, hkd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp (by decide)) u).mp h
    exact hunk k hkd
  have hU_pos : 0 < U := Finset.prod_pos fun k _ => by
    have := hdk k
    have hpos : 0 < 1 + k ^ 2 := by positivity
    exact Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at this; omega
  let M : ℕ := ∑ k ∈ range (n + 1), k * 5 ^ (m - v k) * (∏ j ∈ (range (n + 1)).erase k, u j)
  have hfrac : (5 : ℚ) ^ m * s = (M : ℚ) / (U : ℚ) := by
    have hU0 : (U : ℚ) ≠ 0 := by exact_mod_cast hU_pos.ne'
    apply (eq_div_iff hU0).2
    dsimp only [s, M]
    rw [Finset.mul_sum, Finset.sum_mul]
    push_cast
    apply Finset.sum_congr rfl
    intro k hk
    have hu_prod : (∏ j ∈ (range (n + 1)).erase k, (u j : ℚ)) * (u k : ℚ) = (U : ℚ) := by
      dsimp only [U]
      push_cast
      exact Finset.prod_erase_mul (range (n + 1)) (fun j => (u j : ℚ)) hk
    have hle : v k ≤ m := hvk_le k hk
    have hdkq : (1 : ℚ) + (k : ℚ) ^ 2 = (5 : ℚ) ^ (v k) * (u k : ℚ) := by
      exact_mod_cast hdk k
    have hpowm : (5 : ℚ) ^ m = (5 : ℚ) ^ (m - v k) * (5 : ℚ) ^ (v k) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    have h1k : (1 : ℚ) + (k : ℚ) ^ 2 ≠ 0 := by positivity
    have huk0 : (u k : ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdkq
      exact h1k hdkq
    rw [← hu_prod]
    field_simp [h1k, huk0]
    rw [hdkq, hpowm]
    ring
  -- Express M mod 5 in terms of the critical indices S = {k ≤ n | v k = m}.
  let S : Finset ℕ := (range (n + 1)).filter (fun k => v k = m)
  have hM_mod5 : (M : ZMod 5) =
      (U : ZMod 5) * ∑ k ∈ S, (k : ZMod 5) / (u k : ZMod 5) := by
    rw [Finset.mul_sum]
    dsimp only [M]
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hvm : v k = m
    · rw [if_pos hvm, hvm, Nat.sub_self, pow_zero]
      have hu_prod : (u k : ZMod 5) * (∏ j ∈ (range (n + 1)).erase k, (u j : ZMod 5)) = (U : ZMod 5) := by
        dsimp only [U]
        push_cast
        rw [mul_comm]
        exact Finset.prod_erase_mul (range (n + 1)) (fun j => (u j : ZMod 5)) hk
      have hukz : (u k : ZMod 5) ≠ 0 := by
        intro h
        exact hunk k ((ZMod.natCast_eq_zero_iff (u k) 5).mp h)
      rw [← hu_prod]
      field_simp [hukz]
    · have hlt : v k < m := lt_of_le_of_ne (hvk_le k hk) hvm
      have h5z : (5 : ZMod 5) = 0 := by decide
      have h5pow : (5 : ZMod 5) ^ (m - v k) = 0 := by
        rw [h5z, zero_pow (by omega)]
      rw [if_neg hvm, h5pow]
      simp
  -- Hensel root r with 5^(m+1) ∣ r^2 + 1
  obtain ⟨r, hr⟩ := hensel_neg_one_succ m
  have hqr : q ∣ r ^ 2 + 1 := dvd_trans (pow_dvd_pow 5 (Nat.le_succ m)) hr
  have hnr : ¬ 5 ∣ r := by
    intro h
    have h5 : 5 ∣ r ^ 2 + 1 := dvd_trans h5q hqr
    have h1 : 5 ∣ 1 := (Nat.dvd_add_right (dvd_pow h (by decide))).mp h5
    omega
  have hrz : (r : ZMod 5) ≠ 0 := by
    intro h
    exact hnr ((ZMod.natCast_eq_zero_iff r 5).mp h)
  let b : ℕ := r % q
  let b' : ℕ := q - b
  have hb_lt : b < q := Nat.mod_lt r hq0
  have hb_pos : 0 < b := by
    by_contra h
    exact hnr (dvd_trans h5q (Nat.dvd_of_mod_eq_zero (by omega)))
  have hb'_lt : b' < q := by omega
  have hb'_pos : 0 < b' := by omega
  have hbb' : b ≠ b' := by omega
  let S₁ : Finset ℕ := (range (n + 1)).filter (fun k => k % q = b)
  let S₂ : Finset ℕ := (range (n + 1)).filter (fun k => k % q = b')
  have hS_eq : S = S₁ ∪ S₂ := by
    ext k
    simp only [S, S₁, S₂, mem_union, mem_filter, mem_range]
    constructor
    · rintro ⟨hk, hvm⟩
      have hqd : q ∣ 1 + k ^ 2 := by
        dsimp only [q]
        rw [← hvm]
        exact (padicValNat_dvd_iff_le (by positivity)).mpr le_rfl
      rcases (mod_pow_five_roots hm1 hr).mp hqd with hmod | hmod
      · exact Or.inl ⟨hk, hmod⟩
      · exact Or.inr ⟨hk, hmod⟩
    · rintro (⟨hk, hmod⟩ | ⟨hk, hmod⟩)
      · refine ⟨hk, le_antisymm (hvk_le k (mem_range.mpr hk)) ?_⟩
        exact (padicValNat_dvd_iff_le (by positivity)).mp ((mod_pow_five_roots hm1 hr).mpr (Or.inl hmod))
      · refine ⟨hk, le_antisymm (hvk_le k (mem_range.mpr hk)) ?_⟩
        exact (padicValNat_dvd_iff_le (by positivity)).mp ((mod_pow_five_roots hm1 hr).mpr (Or.inr hmod))
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (mem_filter.mp hk1).2
    have h2 := (mem_filter.mp hk2).2
    exact hbb' (h1.symm.trans h2)
  let i : ℕ := (n + q - b) / q
  let j : ℕ := (n + q - b') / q
  have hS1_sum (f : ℕ → ZMod 5) : ∑ k ∈ S₁, f k = ∑ l ∈ range i, f (b + l * q) := by
    symm
    refine Finset.sum_bij (fun l _ => b + l * q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro l hl
      rw [mem_range] at hl
      have hlt := (range_mod_count_bij n q b hq0 hb_lt l).mp hl
      refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]
    · intro l₁ _ l₂ _ heq
      have hmul : l₁ * q = l₂ * q := by omega
      exact mul_right_cancel₀ hq0.ne' hmul
    · intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      rw [mem_range] at hk1
      refine ⟨k / q, mem_range.mpr ?_, ?_⟩
      · rw [range_mod_count_bij n q b hq0 hb_lt]
        have hdiv : b + (k / q) * q = k := by
          have := Nat.div_add_mod k q
          rw [hk2] at this
          linarith
        omega
      · have := Nat.div_add_mod k q
        rw [hk2] at this
        linarith
  have hS2_sum (f : ℕ → ZMod 5) : ∑ k ∈ S₂, f k = ∑ l ∈ range j, f (b' + l * q) := by
    symm
    refine Finset.sum_bij (fun l _ => b' + l * q) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro l hl
      rw [mem_range] at hl
      have hlt := (range_mod_count_bij n q b' hq0 hb'_lt l).mp hl
      refine mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb'_lt]
    · intro l₁ _ l₂ _ heq
      have hmul : l₁ * q = l₂ * q := by omega
      exact mul_right_cancel₀ hq0.ne' hmul
    · intro k hk
      obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
      rw [mem_range] at hk1
      refine ⟨k / q, mem_range.mpr ?_, ?_⟩
      · rw [range_mod_count_bij n q b' hq0 hb'_lt]
        have hdiv : b' + (k / q) * q = k := by
          have := Nat.div_add_mod k q
          rw [hk2] at this
          linarith
        omega
      · have := Nat.div_add_mod k q
        rw [hk2] at this
        linarith
  have hS_sum (f : ℕ → ZMod 5) :
      ∑ k ∈ S, f k = (∑ l ∈ range i, f (b + l * q)) + (∑ l ∈ range j, f (b' + l * q)) := by
    rw [hS_eq, Finset.sum_union hS_disj, hS1_sum, hS2_sum]
  -- Evaluate 2 * (k / u k) in ZMod 5 on both branches.
  obtain ⟨c, hc⟩ := hr
  have hdvd_ba : (q : ℤ) ∣ (b : ℤ) - r := by
    refine ⟨-((r / q : ℕ) : ℤ), ?_⟩
    have hdiv : q * (r / q) + b = r := Nat.div_add_mod r q
    have hdivZ : (q : ℤ) * ((r / q : ℕ) : ℤ) + (b : ℤ) = (r : ℤ) := by exact_mod_cast hdiv
    linarith
  let a : ℤ := ((b : ℤ) - r) / (q : ℤ)
  have hba : (b : ℤ) = (r : ℤ) + a * (q : ℤ) := by
    have := Int.ediv_mul_cancel hdvd_ba
    linarith
  have hb'a : (b' : ℤ) = -(r : ℤ) + (1 - a) * (q : ℤ) := by
    have : (b' : ℤ) = (q : ℤ) - b := by dsimp only [b']; omega
    rw [this, hba]
    ring
  let α : ZMod 5 := (a : ZMod 5)
  have hqz : (q : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff q 5).mpr h5q
  have hbr1 (l : ℕ) (hl : l < i) :
      α + (l : ZMod 5) ≠ 0 ∧
      2 * ((↑(b + l * q) : ZMod 5) / (u (b + l * q) : ZMod 5)) = (α + (l : ZMod 5))⁻¹ := by
    let k := b + l * q
    have hk_lt : k < n + 1 := (range_mod_count_bij n q b hq0 hb_lt l).mp hl
    have hvm : v k = m := by
      have hkS : k ∈ S := hS_eq ▸ mem_union_left S₂ (mem_filter.mpr ⟨mem_range.mpr hk_lt, by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]⟩)
      exact (mem_filter.mp hkS).2
    have hqu : (q : ℤ) * (u k : ℤ) = 1 + (k : ℤ) ^ 2 := by
      have := hdk k
      rw [hvm] at this
      exact_mod_cast this.symm
    have hkz_int : (k : ℤ) = (r : ℤ) + (a + l) * (q : ℤ) := by
      dsimp only [k]
      push_cast
      rw [hba]
      ring
    have hu_eq : (q : ℤ) * (u k : ℤ) =
        (q : ℤ) * (5 * (c : ℤ) + 2 * (r : ℤ) * (a + l) + (a + l) ^ 2 * (q : ℤ)) := by
      rw [hqu, hkz_int]
      have hcr : 1 + (r : ℤ) ^ 2 = (q : ℤ) * (5 * (c : ℤ)) := by
        have : 5 ^ (m + 1) = q * 5 := by rw [pow_succ]
        rw [this] at hc
        exact_mod_cast (by linarith : 1 + r ^ 2 = q * (5 * c))
      calc
        1 + ((r : ℤ) + (a + l) * q) ^ 2
            = (1 + (r : ℤ) ^ 2) + 2 * (r : ℤ) * (a + l) * q + (a + l) ^ 2 * q * q := by ring
        _ = (q : ℤ) * (5 * (c : ℤ)) + 2 * (r : ℤ) * (a + l) * q + (a + l) ^ 2 * q * q := by rw [hcr]
        _ = _ := by ring
    have hu_int : (u k : ℤ) = 5 * (c : ℤ) + 2 * (r : ℤ) * (a + l) + (a + l) ^ 2 * (q : ℤ) :=
      mul_left_cancel₀ (by exact_mod_cast hq0.ne') hu_eq
    have huz : (u k : ZMod 5) = 2 * (r : ZMod 5) * (α + (l : ZMod 5)) := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hu_int
      push_cast at this
      rw [show (5 : ZMod 5) = 0 by decide, hqz] at this
      simpa [α] using this
    have huz0 : (u k : ZMod 5) ≠ 0 := by
      intro h
      exact hunk k ((ZMod.natCast_eq_zero_iff (u k) 5).mp h)
    have hα0 : α + (l : ZMod 5) ≠ 0 := by
      intro h
      rw [h, mul_zero] at huz
      exact huz0 huz
    have hk_mod : (k : ZMod 5) = (r : ZMod 5) := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hkz_int
      push_cast at this
      rw [hqz] at this
      simpa using this
    refine ⟨hα0, ?_⟩
    rw [hk_mod, huz]
    field_simp [hrz, hα0]
    rw [div_self (by decide)]
  have hbr2 (l : ℕ) (hl : l < j) :
      α - 1 - (l : ZMod 5) ≠ 0 ∧
      2 * ((↑(b' + l * q) : ZMod 5) / (u (b' + l * q) : ZMod 5)) = -(α - 1 - (l : ZMod 5))⁻¹ := by
    let k := b' + l * q
    have hk_lt : k < n + 1 := (range_mod_count_bij n q b' hq0 hb'_lt l).mp hl
    have hvm : v k = m := by
      have hkS : k ∈ S := hS_eq ▸ mem_union_right S₁ (mem_filter.mpr ⟨mem_range.mpr hk_lt, by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb'_lt]⟩)
      exact (mem_filter.mp hkS).2
    have hqu : (q : ℤ) * (u k : ℤ) = 1 + (k : ℤ) ^ 2 := by
      have := hdk k
      rw [hvm] at this
      exact_mod_cast this.symm
    have hkz_int : (k : ℤ) = -(r : ℤ) + (1 - a + l) * (q : ℤ) := by
      dsimp only [k]
      push_cast
      rw [hb'a]
      ring
    have hu_eq : (q : ℤ) * (u k : ℤ) =
        (q : ℤ) * (5 * (c : ℤ) - 2 * (r : ℤ) * (1 - a + l) + (1 - a + l) ^ 2 * (q : ℤ)) := by
      rw [hqu, hkz_int]
      have hcr : 1 + (r : ℤ) ^ 2 = (q : ℤ) * (5 * (c : ℤ)) := by
        have : 5 ^ (m + 1) = q * 5 := by rw [pow_succ]
        rw [this] at hc
        exact_mod_cast (by linarith : 1 + r ^ 2 = q * (5 * c))
      calc
        1 + (-(r : ℤ) + (1 - a + l) * q) ^ 2
            = (1 + (r : ℤ) ^ 2) - 2 * (r : ℤ) * (1 - a + l) * q + (1 - a + l) ^ 2 * q * q := by ring
        _ = (q : ℤ) * (5 * (c : ℤ)) - 2 * (r : ℤ) * (1 - a + l) * q + (1 - a + l) ^ 2 * q * q := by rw [hcr]
        _ = _ := by ring
    have hu_int : (u k : ℤ) = 5 * (c : ℤ) - 2 * (r : ℤ) * (1 - a + l) + (1 - a + l) ^ 2 * (q : ℤ) :=
      mul_left_cancel₀ (by exact_mod_cast hq0.ne') hu_eq
    have huz : (u k : ZMod 5) = 2 * (r : ZMod 5) * (α - 1 - (l : ZMod 5)) := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hu_int
      push_cast at this
      rw [show (5 : ZMod 5) = 0 by decide, hqz] at this
      rw [this]
      dsimp only [α]
      ring
    have huz0 : (u k : ZMod 5) ≠ 0 := by
      intro h
      exact hunk k ((ZMod.natCast_eq_zero_iff (u k) 5).mp h)
    have hα0 : α - 1 - (l : ZMod 5) ≠ 0 := by
      intro h
      rw [h, mul_zero] at huz
      exact huz0 huz
    have hk_mod : (k : ZMod 5) = -(r : ZMod 5) := by
      have := congrArg (Int.cast : ℤ → ZMod 5) hkz_int
      push_cast at this
      rw [hqz] at this
      simpa using this
    refine ⟨hα0, ?_⟩
    rw [hk_mod, huz]
    field_simp [hrz, hα0]
    rw [div_self (by decide)]
  -- Bounds on i and j: 0 < i + j, |i - j| <= 1, i + j <= 4.
  have hij_pos : 0 < i + j := by
    have hne : (range (n + 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
    obtain ⟨k0, hk0, hmax⟩ := Finset.exists_mem_eq_sup (range (n + 1)) hne v
    have hk0S : k0 ∈ S := mem_filter.mpr ⟨hk0, hmax.symm⟩
    have hcard : 0 < S.card := Finset.card_pos.mpr ⟨k0, hk0S⟩
    have hi_card : i = S₁.card := by
      rw [← Finset.card_range i]
      refine Finset.card_bij (fun l _ => b + l * q) ?_ ?_ ?_
      · intro l hl
        rw [mem_range] at hl
        refine mem_filter.mpr ⟨mem_range.mpr ((range_mod_count_bij n q b hq0 hb_lt l).mp hl), ?_⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb_lt]
      · intro l₁ _ l₂ _ heq
        exact mul_right_cancel₀ hq0.ne' (by omega)
      · intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        rw [mem_range] at hk1
        refine ⟨k / q, mem_range.mpr ((range_mod_count_bij n q b hq0 hb_lt _).mpr ?_), ?_⟩
        · have := Nat.div_add_mod k q; rw [hk2, mul_comm] at this; omega
        · have := Nat.div_add_mod k q; rw [hk2] at this; linarith
    have hj_card : j = S₂.card := by
      rw [← Finset.card_range j]
      refine Finset.card_bij (fun l _ => b' + l * q) ?_ ?_ ?_
      · intro l hl
        rw [mem_range] at hl
        refine mem_filter.mpr ⟨mem_range.mpr ((range_mod_count_bij n q b' hq0 hb'_lt l).mp hl), ?_⟩
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb'_lt]
      · intro l₁ _ l₂ _ heq
        exact mul_right_cancel₀ hq0.ne' (by omega)
      · intro k hk
        obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
        rw [mem_range] at hk1
        refine ⟨k / q, mem_range.mpr ((range_mod_count_bij n q b' hq0 hb'_lt _).mpr ?_), ?_⟩
        · have := Nat.div_add_mod k q; rw [hk2, mul_comm] at this; omega
        · have := Nat.div_add_mod k q; rw [hk2] at this; linarith
    rw [hS_eq, Finset.card_union_of_disjoint hS_disj, ← hi_card, ← hj_card] at hcard
    exact hcard
  have hij_le : i ≤ j + 1 := by
    have hnum : n + q - b ≤ (n + q - b') + q := by omega
    calc
      i ≤ ((n + q - b') + q) / q := Nat.div_le_div_right hnum
      _ = j + 1 := Nat.add_div_right _ hq0
  have hji_le : j ≤ i + 1 := by
    have hnum : n + q - b' ≤ (n + q - b) + q := by omega
    calc
      j ≤ ((n + q - b) + q) / q := Nat.div_le_div_right hnum
      _ = i + 1 := Nat.add_div_right _ hq0
  have hij_sum : i + j ≤ 4 := by
    by_contra h
    have h5 : 5 ≤ i + j := by omega
    let x : ZMod 5 := -(α - (j : ZMod 5))
    have hx_lt : x.val < 5 := ZMod.val_lt x
    have hxz : (x.val : ZMod 5) = x := ZMod.natCast_zmod_val x
    by_cases hxj : x.val < j
    · let l := j - 1 - x.val
      have hl : l < j := by omega
      have hlz : (l : ZMod 5) = (j : ZMod 5) - 1 - x := by
        have hsub : x.val + 1 ≤ j := by omega
        have : l + (x.val + 1) = j := by omega
        have hz := congrArg (Nat.cast : ℕ → ZMod 5) this
        push_cast at hz
        rw [hxz] at hz
        linear_combination hz
      have hne := (hbr2 l hl).1
      apply hne
      rw [hlz]
      dsimp only [x]
      ring
    · let l := x.val - j
      have hl : l < i := by omega
      have hlz : (l : ZMod 5) = x - (j : ZMod 5) := by
        have : l + j = x.val := by omega
        have hz := congrArg (Nat.cast : ℕ → ZMod 5) this
        push_cast at hz
        rw [hxz] at hz
        linear_combination hz
      have hne := (hbr1 l hl).1
      apply hne
      rw [hlz]
      dsimp only [x]
      ring
  have h2sum_ne : 2 * (∑ k ∈ S, (k : ZMod 5) / (u k : ZMod 5)) ≠ 0 := by
    rw [hS_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hs1 : (∑ l ∈ range i, 2 * ((↑(b + l * q) : ZMod 5) / (u (b + l * q) : ZMod 5))) =
        ∑ l ∈ range i, (α + (l : ZMod 5))⁻¹ := by
      apply Finset.sum_congr rfl
      intro l hl
      exact (hbr1 l (mem_range.mp hl)).2
    have hs2 : (∑ l ∈ range j, 2 * ((↑(b' + l * q) : ZMod 5) / (u (b' + l * q) : ZMod 5))) =
        -(∑ l ∈ range j, (α - 1 - (l : ZMod 5))⁻¹) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      exact (hbr2 l (mem_range.mp hl)).2
    rw [hs1, hs2, ← sub_eq_add_neg]
    exact critical_table_five ⟨i, by omega⟩ ⟨j, by omega⟩ α hij_pos hij_sum hij_le hji_le
      (fun l hl => (hbr1 l.val hl).1) (fun l hl => (hbr2 l.val hl).1)
  have hM_ndvd : ¬ 5 ∣ M := by
    intro h
    have hMz : (M : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff M 5).mpr h
    rw [hM_mod5] at hMz
    have hUz : (U : ZMod 5) ≠ 0 := fun hz => hU_ndvd ((ZMod.natCast_eq_zero_iff U 5).mp hz)
    have hsum0 : ∑ k ∈ S, (k : ZMod 5) / (u k : ZMod 5) = 0 :=
      (mul_eq_zero.mp hMz).resolve_left hUz
    apply h2sum_ne
    rw [hsum0, mul_zero]
  have hM_pos : 0 < M := by
    by_contra h
    have h0 : M = 0 := by omega
    exact hM_ndvd (h0 ▸ dvd_zero 5)
  exact ⟨M, U, hM_pos, hU_pos, hM_ndvd, hU_ndvd, hfrac⟩

private lemma sum_five_num_val_zero (n : ℕ) (hn : 2 ≤ n) :
    let m := (range (n + 1)).sup (fun k => padicValNat 5 (1 + k ^ 2))
    let s := ∑ k ∈ range (n + 1), (k : ℚ) / (1 + (k : ℚ) ^ 2)
    padicValInt 5 ((5 : ℚ) ^ m * s).num = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro m s
  obtain ⟨M, U, hM_pos, hU_pos, hM_ndvd, hU_ndvd, hfrac⟩ := sum_five_unit_frac n hn
  change (5 : ℚ) ^ m * s = (M : ℚ) / (U : ℚ) at hfrac

  have hval_rat : padicValRat 5 ((5 : ℚ) ^ m * s) = 0 := by
    rw [hfrac, padicValRat.div (by exact_mod_cast hM_pos.ne') (by exact_mod_cast hU_pos.ne'),
      padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd hM_ndvd, padicValNat.eq_zero_of_not_dvd hU_ndvd]
    simp
  have hpart := (val_parts
    5 ((5 : ℚ) ^ m * s)).1
  rw [hval_rat] at hpart
  omega

private lemma sum_five_unit_quot [Fact (Nat.Prime 5)] (n : ℕ) (hn : 2 ≤ n) :
    let m := (range (n + 1)).sup (fun k => padicValNat 5 (1 + k ^ 2))
    ∃ M U : ℕ, 0 < M ∧ 0 < U ∧ ¬ 5 ∣ M ∧ ¬ 5 ∣ U ∧
      (5 : ℚ_[5]) ^ m * ∑ k ∈ range (n + 1), (k : ℚ_[5]) / (1 + (k : ℚ_[5]) ^ 2) =
        (M : ℚ_[5]) / (U : ℚ_[5]) := by
  intro m
  obtain ⟨M, U, hM_pos, hU_pos, hM_ndvd, hU_ndvd, hfrac⟩ := sum_five_unit_frac n hn
  refine ⟨M, U, hM_pos, hU_pos, hM_ndvd, hU_ndvd, ?_⟩
  change (5 : ℚ) ^ m * (∑ k ∈ range (n + 1), (k : ℚ) / (1 + (k : ℚ) ^ 2)) =
    (M : ℚ) / (U : ℚ) at hfrac
  have hcast := congrArg (fun z : ℚ => (z : ℚ_[5])) hfrac
  push_cast at hcast
  exact hcast

end SumFiveArithmetic

section HenselHelpers

open Polynomial

private lemma hensel_norm_at_zero {p : ℕ} [Fact p.Prime] (c₀ c₁ : ℤ_[p])
    (Q : Polynomial ℤ_[p]) (h₀ : ‖c₀‖ < 1) (h₁ : ‖c₁‖ = 1) :
    ∃ z : ℤ_[p], c₀ + z * (c₁ + z * Q.eval z) = 0 ∧ ‖z‖ = ‖c₀‖ := by
  let G : Polynomial ℤ_[p] := C c₀ + X * (C c₁ + X * Q)
  have hg₀ : G.aeval (0 : ℤ_[p]) = c₀ := by simp [G]
  have hg₁ : G.derivative.aeval (0 : ℤ_[p]) = c₁ := by
    simp [G, Polynomial.derivative_mul]
  have hnorm : ‖G.aeval (0 : ℤ_[p])‖ < ‖G.derivative.aeval (0 : ℤ_[p])‖ ^ 2 := by
    simpa only [hg₀, hg₁, h₁, one_pow] using h₀
  obtain ⟨z, hz, hzsmall, _, _⟩ := hensels_lemma hnorm
  have hz_lt : ‖z‖ < 1 := by simpa only [sub_zero, hg₁, h₁] using hzsmall
  have hzq_lt : ‖z * Q.eval z‖ < ‖c₁‖ := by
    rw [norm_mul, h₁]
    calc
      ‖z‖ * ‖Q.eval z‖ ≤ ‖z‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ < 1 := by simpa only [mul_one] using hz_lt
  have hunit : ‖c₁ + z * Q.eval z‖ = 1 := by
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hzq_lt), max_eq_left hzq_lt.le, h₁]
  have hz_eq : c₀ + z * (c₁ + z * Q.eval z) = 0 := by
    simpa [G, Polynomial.aeval_def] using hz
  refine ⟨z, hz_eq, ?_⟩
  have hc : z * (c₁ + z * Q.eval z) = -c₀ := eq_neg_of_add_eq_zero_right hz_eq
  simpa only [norm_mul, hunit, mul_one, norm_neg] using congrArg norm hc

private lemma hensel_coefficients_at_zero {p : ℕ} [Fact p.Prime] (G : Polynomial ℤ_[p])
    (h₀ : ‖G.coeff 0‖ < 1) (h₁ : ‖G.coeff 1‖ = 1) :
    ∃ z : ℤ_[p], G.eval z = 0 ∧ ‖z‖ = ‖G.coeff 0‖ := by
  obtain ⟨z, hz, hnorm⟩ := hensel_norm_at_zero (G.coeff 0) (G.coeff 1) G.divX.divX h₀ h₁
  refine ⟨z, ?_, hnorm⟩
  have hG : C (G.coeff 0) + X * (C (G.coeff 1) + X * G.divX.divX) = G := calc
    _ = X * (X * G.divX.divX + C (G.divX.coeff 0)) + C (G.coeff 0) := by
      simp only [Polynomial.coeff_divX, zero_add]
      ring
    _ = X * G.divX + C (G.coeff 0) := by rw [Polynomial.X_mul_divX_add]
    _ = G := Polynomial.X_mul_divX_add G
  rw [← hG]
  simpa using hz

private lemma hensel_normalized_products {p : ℕ} [Fact p.Prime] (P Q : Polynomial ℤ_[p])
    (R : ℤ_[p]) (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1)
    (hR : ‖1 - R‖ < 1) (hlinear : ‖P.coeff 1 - Q.coeff 1‖ = 1) :
    ∃ z : ℤ_[p], P.eval z = R * Q.eval z ∧ ‖z‖ = ‖1 - R‖ := by
  let G := P - C R * Q
  have hG₀ : G.coeff 0 = 1 - R := by simp [G, hP, hQ]
  have hG₁ : G.coeff 1 = (P.coeff 1 - Q.coeff 1) + (1 - R) * Q.coeff 1 := by
    simp only [G, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    ring
  have hsmall : ‖(1 - R) * Q.coeff 1‖ < ‖P.coeff 1 - Q.coeff 1‖ := by
    rw [norm_mul, hlinear]
    calc
      ‖1 - R‖ * ‖Q.coeff 1‖ ≤ ‖1 - R‖ * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
      _ < 1 := by simpa only [mul_one] using hR
  have hunit : ‖G.coeff 1‖ = 1 := by
    rw [hG₁, PadicInt.norm_add_eq_max_of_ne (ne_of_gt hsmall), max_eq_left hsmall.le, hlinear]
  obtain ⟨z, hz, hnorm⟩ := hensel_coefficients_at_zero G (hG₀ ▸ hR) hunit
  refine ⟨z, ?_, hnorm.trans (congrArg norm hG₀)⟩
  simpa [G, sub_eq_zero] using hz

private lemma normalized_linear_product_coeffs {R ι : Type*} [CommRing R]
    (s : Finset ι) (u : ι → R) :
    let P := ∏ i ∈ s, (1 + C (u i) * X)
    P.coeff 0 = 1 ∧ P.coeff 1 = ∑ i ∈ s, u i := by
  classical
  have h :
      (∏ i ∈ s, (1 + C (u i) * X)).eval 0 = 1 ∧
      (∏ i ∈ s, (1 + C (u i) * X)).derivative.eval 0 = ∑ i ∈ s, u i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      constructor
      · simp [ih.1]
      · simp [Polynomial.derivative_mul, ih.1, ih.2]
  simpa only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Nat.cast_zero, zero_add, mul_one] using h

private lemma normalized_linear_coefficient {p : ℕ} [Fact p.Prime] (a b d q : ℤ_[p])
    (ha : (a : ℚ_[p]) ≠ 0) (hdepth : ‖q‖ ≤ ‖a * b‖) :
    ∃ x : ℤ_[p], (x : ℚ_[p]) = (q : ℚ_[p]) * (d : ℚ_[p]) / (a : ℚ_[p]) := by
  have hab : ‖a * b‖ ≤ ‖a‖ := by
    rw [norm_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one b) (norm_nonneg a)
  have hqd : ‖q‖ * ‖d‖ ≤ ‖q‖ := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (PadicInt.norm_le_one d) (norm_nonneg q)
  have hnorm : ‖(q : ℚ_[p]) * (d : ℚ_[p]) / (a : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div, norm_mul, (div_le_iff₀ (norm_pos_iff.mpr ha))]
    simpa only [PadicInt.padic_norm_e_of_padicInt, one_mul] using
      hqd.trans (hdepth.trans hab)
  exact ⟨⟨_, hnorm⟩, rfl⟩

private lemma split_product_coordinates {R : Type*} [CommRing R] {r : R} (hr : r ^ 2 = -1)
    (A B : ℕ → R) (ha : A 0 = 1) (hb : B 0 = 0)
    (step : ∀ n : ℕ, let k : R := (n : R) + 1
      A (n + 1) = A n - k * B n ∧ B (n + 1) = B n + k * A n) (n : ℕ) :
    (∏ k ∈ Finset.range (n + 1), (1 + (k : R) * r)) = A n + r * B n := by
  induction n with
  | zero => simp [ha, hb]
  | succ n ih =>
    obtain ⟨hA, hB⟩ := step n
    rw [Finset.prod_range_succ, ih, hA, hB]
    simp only [Nat.cast_add, Nat.cast_one]
    linear_combination ((n : R) + 1) * B n * hr

private lemma split_coefficient_difference {K : Type*} [Field K] {r : K} (hr : r ^ 2 = -1)
    (k q : K) (hk : 1 + k ^ 2 ≠ 0) :
    q * (k * r) / (1 + k * r) - q * (-(k * r)) / (1 - k * r) =
      2 * r * q * k / (1 + k ^ 2) := by
  have hprod : (1 + k * r) * (1 - k * r) = 1 + k ^ 2 := by
    linear_combination -(k ^ 2) * hr
  have hn := mul_ne_zero_iff.mp (hprod.symm ▸ hk)
  rw [← hprod]
  field_simp [hn.1, hn.2]
  <;> ring

private lemma clear_normalized_product {K ι : Type*} [Field K] (s : Finset ι)
    (a b : ι → K) (x : K) (ha : ∀ i ∈ s, a i ≠ 0) :
    (∏ i ∈ s, a i) * (∏ i ∈ s, (1 + (b i / a i) * x)) =
      ∏ i ∈ s, (a i + b i * x) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  field_simp [ha i hi]
  <;> ring

private lemma norm_root_transport {p : ℕ} [Fact p.Prime] (r q z : ℤ_[p])
    (hr : r ^ 2 = -1) (hz : ‖z‖ < 1) :
    ‖(r : ℚ_[p]) - (r : ℚ_[p]) / (1 + (q : ℚ_[p]) * (z : ℚ_[p]))‖ = ‖q‖ * ‖z‖ := by
  have hr_unit : ‖r‖ = 1 := by
    have h : ‖r‖ ^ 2 = 1 := by simpa [norm_pow] using congrArg norm hr
    nlinarith [norm_nonneg r]
  have hsmall : ‖q * z‖ < 1 := by
    rw [norm_mul]
    calc
      ‖q‖ * ‖z‖ ≤ 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one q) (norm_nonneg z)
      _ < 1 := by simpa only [one_mul] using hz
  have hu : ‖(1 : ℤ_[p]) + q * z‖ = 1 := by
    have hlt : ‖q * z‖ < ‖(1 : ℤ_[p])‖ := by simpa only [norm_one] using hsmall
    rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt), max_eq_left hlt.le, norm_one]
  have hu' : ‖(1 : ℚ_[p]) + (q : ℚ_[p]) * (z : ℚ_[p])‖ = 1 := by
    exact hu
  have hn : (1 : ℚ_[p]) + (q : ℚ_[p]) * (z : ℚ_[p]) ≠ 0 := by
    intro h
    simpa [h] using hu'
  have hquot :
      (r : ℚ_[p]) - (r : ℚ_[p]) / (1 + (q : ℚ_[p]) * (z : ℚ_[p])) =
        (r : ℚ_[p]) * (q : ℚ_[p]) * (z : ℚ_[p]) / (1 + (q : ℚ_[p]) * (z : ℚ_[p])) := by
    field_simp [hn]
    <;> ring
  rw [hquot]
  simp only [norm_div, norm_mul, hu', PadicInt.padic_norm_e_of_padicInt, hr_unit, one_mul,
    div_one]

private lemma padic_five_sqrt_neg_one [Fact (Nat.Prime 5)] : ∃ r : ℤ_[5], r ^ 2 = -1 := by
  have h₀ : ‖(5 : ℤ_[5])‖ < 1 := by
    apply (PadicInt.norm_lt_one_iff_dvd _).2
    exact dvd_refl _
  have h₁ : ‖(4 : ℤ_[5])‖ = 1 := by
    exact (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 4)).2 (by decide)
  obtain ⟨z, hz, _⟩ := hensel_norm_at_zero (5 : ℤ_[5]) (4 : ℤ_[5]) 1 h₀ h₁
  simp only [Polynomial.eval_one] at hz
  refine ⟨2 + z, ?_⟩
  linear_combination hz

end HenselHelpers

section Helpers

private lemma coords_eq_gaussianInt (A B : ℕ → ℚ) (ha : A 0 = 1) (hb : B 0 = 0)
    (hab : ∀ j : ℕ, let k : ℚ := (j : ℚ) + 1
      A (j + 1) = A j - k * B j ∧ B (j + 1) = B j + k * A j) :
    ∀ n : ℕ,
      let z := ∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)
      A n = (z.re : ℚ) ∧ B n = (z.im : ℚ) := by
  intro n
  induction n with
  | zero => simp [ha, hb]
  | succ n ih =>
    obtain ⟨hA, hB⟩ := hab n
    have hz : ∏ k ∈ range (n + 2), (⟨1, (k : ℤ)⟩ : GaussianInt) =
        (∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)) * ⟨1, ((n + 1 : ℕ) : ℤ)⟩ :=
      Finset.prod_range_succ _ (n + 1)
    dsimp only at ih ⊢
    rw [hz, Zsqrtd.re_mul, Zsqrtd.im_mul]
    push_cast
    rw [hA, hB, ih.1, ih.2]
    constructor <;> ring

private lemma padicValNat_int_div_den_pos (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hpos : 0 < padicValNat p ((a : ℚ) / (b : ℚ)).den) :
    a ≠ 0 ∧ b ≠ 0 ∧ padicValInt p a < padicValInt p b ∧
      padicValNat p ((a : ℚ) / (b : ℚ)).den = padicValInt p b - padicValInt p a := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at hpos
  have hb0 : b ≠ 0 := by
    intro h
    simp [h] at hpos
  have hval_int (c : ℤ) : padicValRat p (c : ℚ) = (padicValInt p c : ℤ) := by
    unfold padicValRat
    simp
  have hparts := (val_parts
    p ((a : ℚ) / (b : ℚ))).2
  rw [padicValRat.div (by exact_mod_cast ha0) (by exact_mod_cast hb0), hval_int, hval_int] at hparts
  refine ⟨ha0, hb0, ?_, ?_⟩ <;> omega

private lemma real_pow_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (d : ℕ) : a ^ d ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ]; nlinarith

private lemma real_pow_lt_one_of_pos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {d : ℕ} (hd : 0 < d) :
    a ^ d < 1 := by
  cases d with
  | zero => omega
  | succ d =>
    rw [pow_succ]
    have := real_pow_le_one ha0 ha1.le d
    nlinarith

private lemma real_pow_le_pow_of_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {k m : ℕ} (hkm : k ≤ m) : a ^ m ≤ a ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [pow_add]
  have hd : a ^ d ≤ 1 := real_pow_le_one ha0 ha1 d
  nlinarith [pow_nonneg ha0 k]

private lemma padicInt_eq_of_coe_eq {p : ℕ} [Fact p.Prime] {a b : ℤ_[p]}
    (h : (a : ℚ_[p]) = (b : ℚ_[p])) : a = b := by
  apply sub_eq_zero.mp
  rw [← norm_eq_zero, ← PadicInt.padic_norm_e_of_padicInt]
  have hsub : ((a - b : ℤ_[p]) : ℚ_[p]) = (a : ℚ_[p]) - (b : ℚ_[p]) := rfl
  rw [hsub, h, sub_self, norm_zero]

private lemma padicInt_coe_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℤ_[p]) :
    ((∑ i ∈ s, f i : ℤ_[p]) : ℚ_[p]) = ∑ i ∈ s, (f i : ℚ_[p]) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    change (f i : ℚ_[p]) + ((∑ x ∈ s, f x : ℤ_[p]) : ℚ_[p]) = (f i : ℚ_[p]) + ∑ x ∈ s, (f x : ℚ_[p])
    rw [ih]

private lemma padicInt_coe_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℤ_[p]) :
    ((∏ i ∈ s, f i : ℤ_[p]) : ℚ_[p]) = ∏ i ∈ s, (f i : ℚ_[p]) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    change (f i : ℚ_[p]) * ((∏ x ∈ s, f x : ℤ_[p]) : ℚ_[p]) = (f i : ℚ_[p]) * ∏ x ∈ s, (f x : ℚ_[p])
    rw [ih]

private lemma padicInt_coe_pow {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (m : ℕ) :
    ((x ^ m : ℤ_[p]) : ℚ_[p]) = (x : ℚ_[p]) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ]
    change ((x ^ m : ℤ_[p]) : ℚ_[p]) * (x : ℚ_[p]) = (x : ℚ_[p]) ^ m * (x : ℚ_[p])
    rw [ih]

private lemma padicInt_coe_nat {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ((n : ℤ_[p]) : ℚ_[p]) = (n : ℚ_[p]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    change ((n : ℤ_[p]) : ℚ_[p]) + ((1 : ℤ_[p]) : ℚ_[p]) = (n : ℚ_[p]) + 1
    rw [ih]
    rfl

private lemma padicInt_int_norm_one [Fact (Nat.Prime 5)] {u : ℤ} (hu : ¬ (5 : ℤ) ∣ u) :
    ‖(u : ℤ_[5])‖ = 1 := by
  have hnat : u = (u.natAbs : ℤ) ∨ u = -(u.natAbs : ℤ) := by omega
  have hndvd : ¬ 5 ∣ u.natAbs := by
    intro h5
    apply hu
    have h5z : (5 : ℤ) ∣ (u.natAbs : ℤ) := by exact_mod_cast h5
    rcases hnat with heq | heq
    · rwa [heq]
    · rw [heq]; exact dvd_neg.mpr h5z
  have h1 : ‖((u.natAbs : ℕ) : ℤ_[5])‖ = 1 :=
    (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := u.natAbs)).2
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 hndvd)
  rcases hnat with heq | heq
  · rw [heq, Int.cast_natCast]; exact h1
  · rw [heq, Int.cast_neg, Int.cast_natCast, norm_neg]; exact h1

private lemma padicInt_int_norm_pow [Fact (Nat.Prime 5)] {c : ℤ} (hc : c ≠ 0) :
    ‖(c : ℤ_[5])‖ = ‖(5 : ℤ_[5])‖ ^ (padicValInt 5 c) := by
  let h := padicValInt 5 c
  have hdvd : (5 : ℤ) ^ h ∣ c :=
    (padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) h c).mpr (Or.inr le_rfl)
  let u : ℤ := c / (5 : ℤ) ^ h
  have hcu : c = (5 : ℤ) ^ h * u := (Int.mul_ediv_cancel' hdvd).symm
  have hu : ¬ (5 : ℤ) ∣ u := by
    intro h5
    have hpow : (5 : ℤ) ^ (h + 1) ∣ c := by
      rw [hcu, pow_succ]
      exact mul_dvd_mul_left _ h5
    have hle := ((padicValInt_dvd_iff_of_ne_one (p := 5) (by decide) (h + 1) c).mp hpow).resolve_left hc
    change h + 1 ≤ h at hle
    omega
  have hcu_padic : (c : ℤ_[5]) = (5 : ℤ_[5]) ^ h * (u : ℤ_[5]) := by
    have := congrArg (Int.cast : ℤ → ℤ_[5]) hcu
    push_cast at this
    exact this
  rw [hcu_padic, norm_mul, norm_pow, padicInt_int_norm_one hu, mul_one]

private lemma padicInt_nat_norm_pow [Fact (Nat.Prime 5)] {c : ℕ} (hc : c ≠ 0) :
    ‖(c : ℤ_[5])‖ = ‖(5 : ℤ_[5])‖ ^ (padicValNat 5 c) := by
  let h := padicValNat 5 c
  have hdvd : 5 ^ h ∣ c := (padicValNat_dvd_iff_le hc).mpr le_rfl
  let u : ℕ := c / 5 ^ h
  have hcu : c = 5 ^ h * u := (Nat.mul_div_cancel' hdvd).symm
  have hu : ¬ 5 ∣ u := by
    intro h5
    have hpow : 5 ^ (h + 1) ∣ c := by
      rw [hcu, pow_succ]
      exact mul_dvd_mul_left _ h5
    have hle := (padicValNat_dvd_iff_le hc).mp hpow
    change h + 1 ≤ h at hle
    omega
  have hcu_padic : (c : ℤ_[5]) = (5 : ℤ_[5]) ^ h * (u : ℤ_[5]) := by
    have := congrArg (Nat.cast : ℕ → ℤ_[5]) hcu
    push_cast at this
    exact this
  have hu1 : ‖(u : ℤ_[5])‖ = 1 :=
    (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := u)).2
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).2 hu)
  rw [hcu_padic, norm_mul, norm_pow, hu1, mul_one]

private lemma padicInt_dvd_of_norm_eq [Fact (Nat.Prime 5)] {x : ℤ_[5]} {k : ℕ}
    (hnorm : ‖x‖ = ‖(5 : ℤ_[5])‖ ^ k) :
    (5 : ℤ_[5]) ^ k ∣ x := by
  have h5_ne : ((5 : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
    rw [show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) by norm_num, padicInt_coe_nat]
    exact Nat.cast_ne_zero.mpr (by decide)
  have h5k_ne : (((5 : ℤ_[5]) ^ k : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
    rw [padicInt_coe_pow]
    exact pow_ne_zero k h5_ne
  have h5k_norm_ne : ‖(5 : ℤ_[5])‖ ^ k ≠ 0 := by
    rw [← norm_pow, ← PadicInt.padic_norm_e_of_padicInt]
    exact (norm_pos_iff.mpr h5k_ne).ne'
  have hquot_norm : ‖(x : ℚ_[5]) / (((5 : ℤ_[5]) ^ k : ℤ_[5]) : ℚ_[5])‖ ≤ 1 := by
    rw [norm_div, PadicInt.padic_norm_e_of_padicInt, PadicInt.padic_norm_e_of_padicInt,
      norm_pow, hnorm, div_self h5k_norm_ne]
  let c : ℤ_[5] := ⟨(x : ℚ_[5]) / (((5 : ℤ_[5]) ^ k : ℤ_[5]) : ℚ_[5]), hquot_norm⟩
  have hcx : (x : ℚ_[5]) = (((5 : ℤ_[5]) ^ k * c : ℤ_[5]) : ℚ_[5]) := by
    change (x : ℚ_[5]) = (((5 : ℤ_[5]) ^ k : ℤ_[5]) : ℚ_[5]) *
      ((x : ℚ_[5]) / (((5 : ℤ_[5]) ^ k : ℤ_[5]) : ℚ_[5]))
    exact (mul_div_cancel₀ _ h5k_ne).symm
  exact ⟨c, padicInt_eq_of_coe_eq hcx⟩

private lemma eval_normalized_linear_prod {R ι : Type*} [CommRing R]
    (s : Finset ι) (u : ι → R) (z : R) :
    (∏ i ∈ s, (1 + Polynomial.C (u i) * Polynomial.X)).eval z =
      ∏ i ∈ s, (1 + u i * z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Polynomial.eval_mul, ih]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]

private lemma prod_range_succ_drop_zero {M : Type*} [CommMonoid M] (f : ℕ → M)
    (hf0 : f 0 = 1) (n : ℕ) :
    ∏ k ∈ range (n + 1), f k = ∏ k ∈ range n, f (k + 1) := by
  induction n with
  | zero => simp [hf0]
  | succ n ih =>
    calc
      (∏ k ∈ range (n + 1 + 1), f k) = (∏ k ∈ range (n + 1), f k) * f (n + 1) :=
        Finset.prod_range_succ f (n + 1)
      _ = (∏ k ∈ range n, f (k + 1)) * f (n + 1) := congrArg (· * f (n + 1)) ih
      _ = ∏ k ∈ range (n + 1), f (k + 1) := (Finset.prod_range_succ (fun k => f (k + 1)) n).symm

private lemma normalized_coeffs_exist [Fact (Nat.Prime 5)] (j m : ℕ)
    (hall : ∀ k ≤ j + 1, padicValNat 5 (1 + k ^ 2) ≤ m) (r : ℤ_[5]) (hr : r ^ 2 = -1) :
    let q : ℤ_[5] := (5 : ℤ_[5]) ^ m
    ∃ uPlus uMinus : ℕ → ℤ_[5], ∀ k ∈ range (j + 2),
      (uPlus k : ℚ_[5]) = (q : ℚ_[5]) * ((k : ℚ_[5]) * (r : ℚ_[5])) / (1 + (k : ℚ_[5]) * (r : ℚ_[5])) ∧
      (uMinus k : ℚ_[5]) = (q : ℚ_[5]) * (-((k : ℚ_[5]) * (r : ℚ_[5]))) / (1 - (k : ℚ_[5]) * (r : ℚ_[5])) := by
  intro q
  have h5_le : ‖(5 : ℤ_[5])‖ ≤ 1 := PadicInt.norm_le_one _
  have h5_nn : 0 ≤ ‖(5 : ℤ_[5])‖ := norm_nonneg _
  have hex : ∀ k ∈ range (j + 2), ∃ xp xm : ℤ_[5],
      (xp : ℚ_[5]) = (q : ℚ_[5]) * ((k : ℚ_[5]) * (r : ℚ_[5])) / (1 + (k : ℚ_[5]) * (r : ℚ_[5])) ∧
      (xm : ℚ_[5]) = (q : ℚ_[5]) * (-((k : ℚ_[5]) * (r : ℚ_[5]))) / (1 - (k : ℚ_[5]) * (r : ℚ_[5])) := by
    intro k hk
    have hk_le : k ≤ j + 1 := by rw [mem_range] at hk; omega
    let a : ℤ_[5] := 1 + (k : ℤ_[5]) * r
    let b : ℤ_[5] := 1 - (k : ℤ_[5]) * r
    have hprod : a * b = ((1 + k ^ 2 : ℕ) : ℤ_[5]) := by
      dsimp only [a, b]
      push_cast
      linear_combination -((k : ℤ_[5]) ^ 2) * hr
    have hba : b * a = ((1 + k ^ 2 : ℕ) : ℤ_[5]) := by rw [mul_comm, hprod]
    have hprod_p : (a : ℚ_[5]) * (b : ℚ_[5]) = ((1 + k ^ 2 : ℕ) : ℚ_[5]) := by
      have := congrArg (fun x : ℤ_[5] => (x : ℚ_[5])) hprod
      change (a : ℚ_[5]) * (b : ℚ_[5]) = (((1 + k ^ 2 : ℕ) : ℤ_[5]) : ℚ_[5]) at this
      rwa [padicInt_coe_nat] at this
    have hne_p : ((1 + k ^ 2 : ℕ) : ℚ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have ha_ne : (a : ℚ_[5]) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hprod_p
      exact hne_p hprod_p.symm
    have hb_ne : (b : ℚ_[5]) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hprod_p
      exact hne_p hprod_p.symm
    have hnorm_ab : ‖a * b‖ = ‖(5 : ℤ_[5])‖ ^ (padicValNat 5 (1 + k ^ 2)) := by
      rw [hprod]
      exact padicInt_nat_norm_pow (by positivity)
    have hdepth : ‖q‖ ≤ ‖a * b‖ := by
      rw [hnorm_ab]
      dsimp only [q]
      rw [norm_pow]
      exact real_pow_le_pow_of_le_one h5_nn h5_le (hall k hk_le)
    have hdepth' : ‖q‖ ≤ ‖b * a‖ := by rwa [mul_comm]
    obtain ⟨xp, hxp⟩ := normalized_linear_coefficient a b ((k : ℤ_[5]) * r) q ha_ne hdepth
    obtain ⟨xm, hxm⟩ := normalized_linear_coefficient b a (-((k : ℤ_[5]) * r)) q hb_ne hdepth'
    have hkr : (((k : ℤ_[5]) * r : ℤ_[5]) : ℚ_[5]) = (k : ℚ_[5]) * (r : ℚ_[5]) := by
      change (((k : ℤ_[5]) : ℚ_[5]) * (r : ℚ_[5])) = _
      rw [padicInt_coe_nat]
    refine ⟨xp, xm, ?_, ?_⟩
    · change (xp : ℚ_[5]) = (q : ℚ_[5]) * (((k : ℤ_[5]) * r : ℤ_[5]) : ℚ_[5]) /
        (1 + (((k : ℤ_[5]) * r : ℤ_[5]) : ℚ_[5])) at hxp
      rwa [hkr] at hxp
    · change (xm : ℚ_[5]) = (q : ℚ_[5]) * -(((k : ℤ_[5]) * r : ℤ_[5]) : ℚ_[5]) /
        (1 - (((k : ℤ_[5]) * r : ℤ_[5]) : ℚ_[5])) at hxm
      rwa [hkr] at hxm
  refine ⟨fun k => if hk : k ∈ range (j + 2) then (hex k hk).choose else 0,
    fun k => if hk : k ∈ range (j + 2) then (hex k hk).choose_spec.choose else 0, ?_⟩
  intro k hk
  simp only [dif_pos hk]
  exact (hex k hk).choose_spec.choose_spec

end Helpers

section Conditions

/-- Sublinear valuation of the normalized rational sum of k/(1+k²) for split primes above five. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → 5 < p → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let m := (range (n+1)).sup (fun k => padicValNat p (1+k^2))
    let s := ∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)
    ((p : ℚ)-1) * (padicValInt p ((p : ℚ)^m * s).num : ℚ) ≤ δ * n

/-- Moving-root separation bound at `p = 5`: for any `5`-adic square root `r` of `-1`,
any root `α` of `F_n(X)` in the critical disk `r + 5^(M+1) ℤ_[5]` satisfies
`4 * (v_5(r - α) - M) ≤ δ * n` eventually whenever the imaginary part `B_n` is nonzero. -/
def H2 : Prop :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  ∀ r : ℤ_[5], r ^ 2 = -1 → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let B : ℤ := (∏ k ∈ range (n + 1), (⟨1, (k : ℤ)⟩ : GaussianInt)).im
    let M : ℕ := (range (n + 1)).sup (fun k => padicValNat 5 (1 + k ^ 2))
    B ≠ 0 → ∀ α : ℤ_[5],
      (∏ k ∈ range n, (((k + 1 : ℕ) : ℤ_[5]) - α)) =
        (-1 : ℤ_[5]) ^ n * (∏ k ∈ range n, (((k + 1 : ℕ) : ℤ_[5]) + α)) →
      (5 : ℤ_[5]) ^ (M + 1) ∣ r - α →
      ∃ L : ℕ, (4 : ℚ) * (L : ℚ) ≤ δ * (n : ℚ) ∧ ¬ ((5 : ℤ_[5]) ^ (M + L + 1) ∣ r - α)

/-- Sublinear denominator valuation of the scaled logarithmic derivative for split primes `p > 5`. -/
def H3 : Prop :=
  ∀ A B D E : ℕ → ℚ, A 0 = 1 → B 0 = 0 → D 0 = 0 → E 0 = 0 →
    (∀ j : ℕ, let k : ℚ := (j : ℚ) + 1
      A (j + 1) = A j - k * B j ∧ B (j + 1) = B j + k * A j ∧
      D (j + 1) = D j - k * E j - k * B j ∧ E (j + 1) = E j + k * D j + k * A j) →
    ∀ p : ℕ, p.Prime → p % 4 = 1 → 5 < p → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let m := (range (n + 1)).sup (fun k => padicValNat p (1 + k ^ 2))
      ((p : ℚ) - 1) * (padicValNat p ((p : ℚ) ^ m * E n / B n).den : ℚ) ≤ δ * n

end Conditions

private theorem moving_root_derivative : H2 → H3 →
    ∀ A B D E : ℕ → ℚ, A 0 = 1 → B 0 = 0 → D 0 = 0 → E 0 = 0 →
    (∀ j : ℕ, let k : ℚ := (j : ℚ)+1
      A (j+1) = A j - k*B j ∧ B (j+1) = B j + k*A j ∧
      D (j+1) = D j - k*E j - k*B j ∧ E (j+1) = E j + k*D j + k*A j) →
    ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let m := (range (n+1)).sup (fun k => padicValNat p (1+k^2))
      ((p : ℚ)-1) * (padicValNat p ((p : ℚ)^m * E n / B n).den : ℚ) ≤ δ * n := by
  intro h1 h2 A B D E ha hb hd he hstep p hp hmod δ hδ
  have hp2 := hp.two_le
  rcases (by omega : p = 5 ∨ 5 < p) with rfl | hgt5
  · let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    obtain ⟨r, hr⟩ := padic_five_sqrt_neg_one
    have hr_unit : ‖r‖ = 1 := by
      have h : ‖r‖ ^ 2 = 1 := by simpa [norm_pow] using congrArg norm hr
      nlinarith [norm_nonneg r]
    have h5_lt : ‖(5 : ℤ_[5])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_refl _)
    have h5_ne : ((5 : ℤ_[5]) : ℚ_[5]) ≠ 0 := by
      rw [show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) by norm_num, padicInt_coe_nat]
      exact Nat.cast_ne_zero.mpr (by decide)
    have h5_pos : 0 < ‖(5 : ℤ_[5])‖ := by
      rw [← PadicInt.padic_norm_e_of_padicInt]
      exact norm_pos_iff.mpr h5_ne
    have hsep := h1 r hr δ hδ
    filter_upwards [hsep, eventually_ge_atTop 2] with n hsep_n hn2
    cases n with
    | zero => omega
    | succ j =>
      let m := (range (j + 2)).sup (fun k => padicValNat 5 (1 + k ^ 2))
      change ((5 : ℚ) - 1) * (padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den : ℚ)
        ≤ δ * ((j + 1 : ℕ) : ℚ)
      by_cases hbzero : B (j + 1) = 0
      · rw [hbzero, div_zero]
        simp only [show (0 : ℚ).den = 1 by rfl, padicValNat_one_right, Nat.cast_zero, mul_zero]
        positivity
      have hall (k : ℕ) (hk : k ≤ j + 1) : padicValNat 5 (1 + k ^ 2) ≤ m :=
        Finset.le_sup (f := fun k => padicValNat 5 (1 + k ^ 2)) (mem_range.mpr (by omega))
      have hdepth := derivative_depth_at_scale
        5 m j hall A B D E hd he hstep hbzero
      have hle_e : padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den ≤
          padicValNat 5 (A (j + 1) / B (j + 1)).den := by
        simpa only [Nat.cast_ofNat] using (hdepth.le.trans (Nat.sub_le _ _))
      by_cases he0 : padicValNat 5 (A (j + 1) / B (j + 1)).den = 0
      · have h0 : padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den = 0 := by omega
        rw [h0]
        simp only [Nat.cast_zero, mul_zero]
        positivity
      have he_pos : 0 < padicValNat 5 (A (j + 1) / B (j + 1)).den := Nat.pos_of_ne_zero he0
      let A_int (k : ℕ) : ℤ := (∏ i ∈ range (k + 1), (⟨1, (i : ℤ)⟩ : GaussianInt)).re
      let B_int (k : ℕ) : ℤ := (∏ i ∈ range (k + 1), (⟨1, (i : ℤ)⟩ : GaussianInt)).im
      have hcoords := coords_eq_gaussianInt A B ha hb (fun k => ⟨(hstep k).1, (hstep k).2.1⟩) (j + 1)
      have hAB_eq : A (j + 1) / B (j + 1) = (A_int (j + 1) : ℚ) / (B_int (j + 1) : ℚ) := by
        rw [hcoords.1, hcoords.2]
      rw [hAB_eq] at he_pos
      obtain ⟨hZre, hZim, hlt_val, he_eq⟩ := padicValNat_int_div_den_pos 5 he_pos
      let h := padicValInt 5 (A_int (j + 1))
      let e := padicValNat 5 ((A_int (j + 1) : ℚ) / (B_int (j + 1) : ℚ)).den
      have he_pos' : 0 < e := he_pos
      have hval_im : padicValInt 5 (B_int (j + 1)) = h + e := by dsimp [h, e]; omega
      have hZre_norm : ‖(A_int (j + 1) : ℤ_[5])‖ = ‖(5 : ℤ_[5])‖ ^ h := padicInt_int_norm_pow hZre
      have hZim_norm : ‖(B_int (j + 1) : ℤ_[5])‖ = ‖(5 : ℤ_[5])‖ ^ (h + e) := by
        rw [← hval_im]
        exact padicInt_int_norm_pow hZim
      let a_split : ℤ_[5] := (A_int (j + 1) : ℤ_[5]) + r * (B_int (j + 1) : ℤ_[5])
      let b_split : ℤ_[5] := (A_int (j + 1) : ℤ_[5]) - r * (B_int (j + 1) : ℤ_[5])
      have hlt_rim : ‖r * (B_int (j + 1) : ℤ_[5])‖ < ‖(A_int (j + 1) : ℤ_[5])‖ := by
        rw [norm_mul, hr_unit, one_mul, hZre_norm, hZim_norm, pow_add]
        have h5e_lt : ‖(5 : ℤ_[5])‖ ^ e < 1 := real_pow_lt_one_of_pos h5_pos.le h5_lt he_pos'
        nlinarith [pow_pos h5_pos h]
      have ha_norm : ‖a_split‖ = ‖(5 : ℤ_[5])‖ ^ h := by
        dsimp only [a_split]
        rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt_rim), max_eq_left hlt_rim.le, hZre_norm]
      have hb_norm : ‖b_split‖ = ‖(5 : ℤ_[5])‖ ^ h := by
        dsimp only [b_split]
        rw [sub_eq_add_neg]
        have hlt_neg : ‖-(r * (B_int (j + 1) : ℤ_[5]))‖ < ‖(A_int (j + 1) : ℤ_[5])‖ := by
          simpa only [norm_neg] using hlt_rim
        rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt_neg), max_eq_left hlt_neg.le, hZre_norm]
      have ha_ne : (a_split : ℚ_[5]) ≠ 0 := by
        intro h0
        have hn0 : ‖(a_split : ℚ_[5])‖ = 0 := by rw [h0, norm_zero]
        rw [PadicInt.padic_norm_e_of_padicInt, ha_norm] at hn0
        linarith [pow_pos h5_pos h]
      have hR_le : ‖(b_split : ℚ_[5]) / (a_split : ℚ_[5])‖ ≤ 1 := by
        rw [norm_div, PadicInt.padic_norm_e_of_padicInt, PadicInt.padic_norm_e_of_padicInt,
          ha_norm, hb_norm, div_self (pow_pos h5_pos h).ne']
      let R : ℤ_[5] := ⟨(b_split : ℚ_[5]) / (a_split : ℚ_[5]), hR_le⟩
      have hR_coe : (R : ℚ_[5]) = (b_split : ℚ_[5]) / (a_split : ℚ_[5]) := rfl
      have h1R_eq : ((1 - R : ℤ_[5]) : ℚ_[5]) =
          (2 : ℚ_[5]) * (r : ℚ_[5]) * ((B_int (j + 1) : ℤ_[5]) : ℚ_[5]) / (a_split : ℚ_[5]) := by
        have hsub : ((1 - R : ℤ_[5]) : ℚ_[5]) = 1 - (R : ℚ_[5]) := rfl
        rw [hsub, hR_coe]
        have ha_sub : (a_split : ℚ_[5]) - (b_split : ℚ_[5]) =
            (2 : ℚ_[5]) * (r : ℚ_[5]) * ((B_int (j + 1) : ℤ_[5]) : ℚ_[5]) := by
          change ((A_int (j + 1) : ℤ_[5]) : ℚ_[5]) + (r : ℚ_[5]) * ((B_int (j + 1) : ℤ_[5]) : ℚ_[5]) -
              (((A_int (j + 1) : ℤ_[5]) : ℚ_[5]) - (r : ℚ_[5]) * ((B_int (j + 1) : ℤ_[5]) : ℚ_[5])) = _
          ring
        field_simp [ha_ne]
        exact ha_sub
      have h1R_norm : ‖1 - R‖ = ‖(5 : ℤ_[5])‖ ^ e := by
        have h2_norm : ‖(2 : ℚ_[5])‖ = 1 := by
          have h2 := (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 2)).2 (by decide)
          rw [← PadicInt.padic_norm_e_of_padicInt, padicInt_coe_nat] at h2
          simpa only [Nat.cast_ofNat] using h2
        rw [← PadicInt.padic_norm_e_of_padicInt, h1R_eq, norm_div, norm_mul, norm_mul,
          h2_norm, PadicInt.padic_norm_e_of_padicInt, PadicInt.padic_norm_e_of_padicInt,
          PadicInt.padic_norm_e_of_padicInt, hr_unit, one_mul, one_mul, hZim_norm, ha_norm,
          pow_add, mul_div_cancel_left₀ _ (pow_pos h5_pos h).ne']
      have h1R_lt : ‖1 - R‖ < 1 := by
        rw [h1R_norm]
        exact real_pow_lt_one_of_pos h5_pos.le h5_lt he_pos'
      let q : ℤ_[5] := (5 : ℤ_[5]) ^ m
      obtain ⟨uPlus, uMinus, hu_spec⟩ := normalized_coeffs_exist j m hall r hr
      let P : Polynomial ℤ_[5] := ∏ k ∈ range (j + 2), (1 + Polynomial.C (uPlus k) * Polynomial.X)
      let Q : Polynomial ℤ_[5] := ∏ k ∈ range (j + 2), (1 + Polynomial.C (uMinus k) * Polynomial.X)
      have hP_coeffs := normalized_linear_product_coeffs (range (j + 2)) uPlus
      have hQ_coeffs := normalized_linear_product_coeffs (range (j + 2)) uMinus
      obtain ⟨M_sum, U_sum, _, _, hM_ndvd, hU_ndvd, hsum_eq⟩ := sum_five_unit_quot (j + 1) hn2
      have hr2 : (r : ℚ_[5]) ^ 2 = -1 := by
        rw [← padicInt_coe_pow, hr]
        rfl
      have hlinear : ‖P.coeff 1 - Q.coeff 1‖ = 1 := by
        have hlin_eq : ((P.coeff 1 - Q.coeff 1 : ℤ_[5]) : ℚ_[5]) =
            (2 : ℚ_[5]) * (r : ℚ_[5]) * ((M_sum : ℚ_[5]) / (U_sum : ℚ_[5])) := by
          have hsub : ((P.coeff 1 - Q.coeff 1 : ℤ_[5]) : ℚ_[5]) =
              ((P.coeff 1 : ℤ_[5]) : ℚ_[5]) - ((Q.coeff 1 : ℤ_[5]) : ℚ_[5]) := rfl
          rw [hsub, hP_coeffs.2, hQ_coeffs.2, padicInt_coe_sum, padicInt_coe_sum,
            ← Finset.sum_sub_distrib]
          have hterm :
              ∑ k ∈ range (j + 2), ((uPlus k : ℚ_[5]) - (uMinus k : ℚ_[5])) =
                ∑ k ∈ range (j + 2),
                  (2 : ℚ_[5]) * (r : ℚ_[5]) * (q : ℚ_[5]) * (k : ℚ_[5]) / (1 + (k : ℚ_[5]) ^ 2) := by
            apply Finset.sum_congr rfl
            intro k hk
            obtain ⟨hup, hum⟩ := hu_spec k hk
            rw [hup, hum]
            have h1k_cast : ((1 + k ^ 2 : ℕ) : ℚ_[5]) = (1 : ℚ_[5]) + (k : ℚ_[5]) ^ 2 := by
              push_cast
              rfl
            have hk_ne : (1 : ℚ_[5]) + (k : ℚ_[5]) ^ 2 ≠ 0 :=
              h1k_cast ▸ Nat.cast_ne_zero.mpr (by positivity)
            exact split_coefficient_difference hr2 (k : ℚ_[5]) (q : ℚ_[5]) hk_ne
          rw [hterm]
          have hq_coe : (q : ℚ_[5]) = (5 : ℚ_[5]) ^ m := by
            dsimp only [q]
            rw [padicInt_coe_pow, show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) by norm_num, padicInt_coe_nat]
            norm_num
          have hfactor :
              (∑ k ∈ range (j + 2),
                  (2 : ℚ_[5]) * (r : ℚ_[5]) * (q : ℚ_[5]) * (k : ℚ_[5]) / (1 + (k : ℚ_[5]) ^ 2)) =
                (2 : ℚ_[5]) * (r : ℚ_[5]) *
                  ((5 : ℚ_[5]) ^ m * ∑ k ∈ range (j + 2), (k : ℚ_[5]) / (1 + (k : ℚ_[5]) ^ 2)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            rw [hq_coe]
            ring
          rw [hfactor]
          exact congrArg ((2 : ℚ_[5]) * (r : ℚ_[5]) * ·) hsum_eq
        have h2_norm : ‖(2 : ℚ_[5])‖ = 1 := by
          have h2 := (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 2)).2 (by decide)
          rw [← PadicInt.padic_norm_e_of_padicInt, padicInt_coe_nat] at h2
          simpa only [Nat.cast_ofNat] using h2
        have hM_norm : ‖(M_sum : ℚ_[5])‖ = 1 := by
          have hM := (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := M_sum)).2
            ((Nat.Prime.coprime_iff_not_dvd hp).2 hM_ndvd)
          rwa [← PadicInt.padic_norm_e_of_padicInt, padicInt_coe_nat] at hM
        have hU_norm : ‖(U_sum : ℚ_[5])‖ = 1 := by
          have hU := (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := U_sum)).2
            ((Nat.Prime.coprime_iff_not_dvd hp).2 hU_ndvd)
          rwa [← PadicInt.padic_norm_e_of_padicInt, padicInt_coe_nat] at hU
        rw [← PadicInt.padic_norm_e_of_padicInt, hlin_eq, norm_mul, norm_mul, norm_div,
          h2_norm, PadicInt.padic_norm_e_of_padicInt, hr_unit, hM_norm, hU_norm]
        norm_num
      obtain ⟨z, hz_eq, hz_norm⟩ := hensel_normalized_products P Q R hP_coeffs.1 hQ_coeffs.1 h1R_lt hlinear
      have hz_lt : ‖z‖ < 1 := hz_norm ▸ h1R_lt
      have hA0_int : (A_int 0 : ℤ_[5]) = 1 := by simp [A_int]
      have hB0_int : (B_int 0 : ℤ_[5]) = 0 := by simp [B_int]
      have hstep_int (k : ℕ) :
          let kk : ℤ_[5] := (k : ℤ_[5]) + 1
          (A_int (k + 1) : ℤ_[5]) = (A_int k : ℤ_[5]) - kk * (B_int k : ℤ_[5]) ∧
          (B_int (k + 1) : ℤ_[5]) = (B_int k : ℤ_[5]) + kk * (A_int k : ℤ_[5]) := by
        have hz_prod : ∏ i ∈ range (k + 2), (⟨1, (i : ℤ)⟩ : GaussianInt) =
            (∏ i ∈ range (k + 1), (⟨1, (i : ℤ)⟩ : GaussianInt)) * ⟨1, ((k + 1 : ℕ) : ℤ)⟩ :=
          Finset.prod_range_succ _ (k + 1)
        dsimp only [A_int, B_int]
        rw [hz_prod, Zsqrtd.re_mul, Zsqrtd.im_mul]
        push_cast
        constructor <;> ring
      have ha_prod_int : ∏ k ∈ range (j + 2), (1 + (k : ℤ_[5]) * r) = a_split :=
        split_product_coordinates hr (fun k => (A_int k : ℤ_[5])) (fun k => (B_int k : ℤ_[5]))
          hA0_int hB0_int hstep_int (j + 1)
      have hb_prod_int : ∏ k ∈ range (j + 2), (1 - (k : ℤ_[5]) * r) = b_split := by
        have hneg := split_product_coordinates (r := -r) (by linear_combination hr)
          (fun k => (A_int k : ℤ_[5])) (fun k => (B_int k : ℤ_[5])) hA0_int hB0_int hstep_int (j + 1)
        have h1 : ∏ k ∈ range (j + 2), (1 - (k : ℤ_[5]) * r) =
            ∏ k ∈ range (j + 2), (1 + (k : ℤ_[5]) * (-r)) := by
          apply Finset.prod_congr rfl
          intro k _
          ring
        rw [h1, hneg]
        dsimp only [b_split]
        ring
      have ha_prod : (a_split : ℚ_[5]) = ∏ k ∈ range (j + 2), (1 + (k : ℚ_[5]) * (r : ℚ_[5])) := by
        rw [← ha_prod_int, padicInt_coe_prod]
        apply Finset.prod_congr rfl
        intro k _
        change (1 : ℚ_[5]) + ((k : ℤ_[5]) : ℚ_[5]) * (r : ℚ_[5]) = _
        rw [padicInt_coe_nat]
      have hb_prod : (b_split : ℚ_[5]) = ∏ k ∈ range (j + 2), (1 - (k : ℚ_[5]) * (r : ℚ_[5])) := by
        rw [← hb_prod_int, padicInt_coe_prod]
        apply Finset.prod_congr rfl
        intro k _
        change (1 : ℚ_[5]) - ((k : ℤ_[5]) : ℚ_[5]) * (r : ℚ_[5]) = _
        rw [padicInt_coe_nat]
      let x : ℚ_[5] := 1 + (q : ℚ_[5]) * (z : ℚ_[5])
      have ha_clear :
          (a_split : ℚ_[5]) * ((P.eval z : ℤ_[5]) : ℚ_[5]) =
            ∏ k ∈ range (j + 2), (1 + (k : ℚ_[5]) * ((r : ℚ_[5]) * x)) := by
        have hP_eval : ((P.eval z : ℤ_[5]) : ℚ_[5]) =
            ∏ k ∈ range (j + 2), (1 + (uPlus k : ℚ_[5]) * (z : ℚ_[5])) := by
          dsimp only [P]
          rw [eval_normalized_linear_prod, padicInt_coe_prod]
          apply Finset.prod_congr rfl
          intro k _
          rfl
        have hP_div :
            (∏ k ∈ range (j + 2), (1 + (uPlus k : ℚ_[5]) * (z : ℚ_[5]))) =
              ∏ k ∈ range (j + 2),
                (1 + ((q : ℚ_[5]) * ((k : ℚ_[5]) * (r : ℚ_[5])) /
                  (1 + (k : ℚ_[5]) * (r : ℚ_[5]))) * (z : ℚ_[5])) := by
          apply Finset.prod_congr rfl
          intro k hk
          rw [(hu_spec k hk).1]
        have hfac_ne : ∀ k ∈ range (j + 2), (1 : ℚ_[5]) + (k : ℚ_[5]) * (r : ℚ_[5]) ≠ 0 := by
          intro k _
          have h1k_cast : ((1 + k ^ 2 : ℕ) : ℚ_[5]) = (1 : ℚ_[5]) + (k : ℚ_[5]) ^ 2 := by
            push_cast
            rfl
          have hk_ne : (1 : ℚ_[5]) + (k : ℚ_[5]) ^ 2 ≠ 0 :=
            h1k_cast ▸ Nat.cast_ne_zero.mpr (by positivity)
          have hmul : (1 + (k : ℚ_[5]) * (r : ℚ_[5])) * (1 - (k : ℚ_[5]) * (r : ℚ_[5])) =
              1 + (k : ℚ_[5]) ^ 2 := by linear_combination -((k : ℚ_[5]) ^ 2) * hr2
          intro h0
          rw [h0, zero_mul] at hmul
          exact hk_ne hmul.symm
        rw [ha_prod, hP_eval, hP_div, clear_normalized_product (range (j + 2))
          (fun k => 1 + (k : ℚ_[5]) * (r : ℚ_[5]))
          (fun k => (q : ℚ_[5]) * ((k : ℚ_[5]) * (r : ℚ_[5]))) (z : ℚ_[5]) hfac_ne]
        apply Finset.prod_congr rfl
        intro k _
        dsimp only [x]
        ring
      have hb_clear :
          (b_split : ℚ_[5]) * ((Q.eval z : ℤ_[5]) : ℚ_[5]) =
            ∏ k ∈ range (j + 2), (1 - (k : ℚ_[5]) * ((r : ℚ_[5]) * x)) := by
        have hQ_eval : ((Q.eval z : ℤ_[5]) : ℚ_[5]) =
            ∏ k ∈ range (j + 2), (1 + (uMinus k : ℚ_[5]) * (z : ℚ_[5])) := by
          dsimp only [Q]
          rw [eval_normalized_linear_prod, padicInt_coe_prod]
          apply Finset.prod_congr rfl
          intro k _
          rfl
        have hQ_div :
            (∏ k ∈ range (j + 2), (1 + (uMinus k : ℚ_[5]) * (z : ℚ_[5]))) =
              ∏ k ∈ range (j + 2),
                (1 + (-((q : ℚ_[5]) * ((k : ℚ_[5]) * (r : ℚ_[5]))) /
                  (1 - (k : ℚ_[5]) * (r : ℚ_[5]))) * (z : ℚ_[5])) := by
          apply Finset.prod_congr rfl
          intro k hk
          rw [(hu_spec k hk).2, mul_neg]
        have hfac_ne : ∀ k ∈ range (j + 2), (1 : ℚ_[5]) - (k : ℚ_[5]) * (r : ℚ_[5]) ≠ 0 := by
          intro k _
          have h1k_cast : ((1 + k ^ 2 : ℕ) : ℚ_[5]) = (1 : ℚ_[5]) + (k : ℚ_[5]) ^ 2 := by
            push_cast
            rfl
          have hk_ne : (1 : ℚ_[5]) + (k : ℚ_[5]) ^ 2 ≠ 0 :=
            h1k_cast ▸ Nat.cast_ne_zero.mpr (by positivity)
          have hmul : (1 + (k : ℚ_[5]) * (r : ℚ_[5])) * (1 - (k : ℚ_[5]) * (r : ℚ_[5])) =
              1 + (k : ℚ_[5]) ^ 2 := by linear_combination -((k : ℚ_[5]) ^ 2) * hr2
          intro h0
          rw [h0, mul_zero] at hmul
          exact hk_ne hmul.symm
        rw [hb_prod, hQ_eval, hQ_div, clear_normalized_product (range (j + 2))
          (fun k => 1 - (k : ℚ_[5]) * (r : ℚ_[5]))
          (fun k => -((q : ℚ_[5]) * ((k : ℚ_[5]) * (r : ℚ_[5])))) (z : ℚ_[5]) hfac_ne]
        apply Finset.prod_congr rfl
        intro k _
        dsimp only [x]
        ring
      have hprod_eq :
          ∏ k ∈ range (j + 2), (1 + (k : ℚ_[5]) * ((r : ℚ_[5]) * x)) =
            ∏ k ∈ range (j + 2), (1 - (k : ℚ_[5]) * ((r : ℚ_[5]) * x)) := by
        rw [← ha_clear, ← hb_clear]
        have hPQ : ((P.eval z : ℤ_[5]) : ℚ_[5]) = (R : ℚ_[5]) * ((Q.eval z : ℤ_[5]) : ℚ_[5]) := by
          have := congrArg (fun w : ℤ_[5] => (w : ℚ_[5])) hz_eq
          exact this
        rw [hPQ, ← mul_assoc, hR_coe, mul_div_cancel₀ _ ha_ne]
      have hx_norm : ‖x‖ = 1 := by
        have hqz_lt : ‖q * z‖ < 1 := by
          rw [norm_mul]
          calc
            ‖q‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (PadicInt.norm_le_one q) (norm_nonneg z)
            _ < 1 := by simpa only [one_mul] using hz_lt
        have hlt1 : ‖q * z‖ < ‖(1 : ℤ_[5])‖ := by simpa only [norm_one] using hqz_lt
        have hu1 : ‖(1 : ℤ_[5]) + q * z‖ = 1 := by
          rw [PadicInt.norm_add_eq_max_of_ne (ne_of_gt hlt1), max_eq_left hlt1.le, norm_one]
        exact hu1
      have hx_ne : x ≠ 0 := by
        intro h0
        simpa [h0] using hx_norm
      have hα_le : ‖(r : ℚ_[5]) / x‖ ≤ 1 := by
        rw [norm_div, hx_norm, div_one, PadicInt.padic_norm_e_of_padicInt, hr_unit]
      let α : ℤ_[5] := ⟨(r : ℚ_[5]) / x, hα_le⟩
      have hα_coe : (α : ℚ_[5]) = (r : ℚ_[5]) / x := rfl
      have hα_root :
          (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℤ_[5]) - α)) =
            (-1 : ℤ_[5]) ^ (j + 1) * (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℤ_[5]) + α)) := by
        have hdrop1 :
            ∏ k ∈ range (j + 2), (1 + (k : ℚ_[5]) * ((r : ℚ_[5]) * x)) =
              ∏ k ∈ range (j + 1), (1 + ((k + 1 : ℕ) : ℚ_[5]) * ((r : ℚ_[5]) * x)) :=
          prod_range_succ_drop_zero (fun k => 1 + (k : ℚ_[5]) * ((r : ℚ_[5]) * x)) (by simp) (j + 1)
        have hdrop2 :
            ∏ k ∈ range (j + 2), (1 - (k : ℚ_[5]) * ((r : ℚ_[5]) * x)) =
              ∏ k ∈ range (j + 1), (1 - ((k + 1 : ℕ) : ℚ_[5]) * ((r : ℚ_[5]) * x)) :=
          prod_range_succ_drop_zero (fun k => 1 - (k : ℚ_[5]) * ((r : ℚ_[5]) * x)) (by simp) (j + 1)
        rw [hdrop1, hdrop2] at hprod_eq
        have hmul1 :
            ((r : ℚ_[5]) * x) ^ (j + 1) *
                (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℚ_[5]) - (α : ℚ_[5]))) =
              ∏ k ∈ range (j + 1), (1 + ((k + 1 : ℕ) : ℚ_[5]) * ((r : ℚ_[5]) * x)) := by
          have hpow :
              ((r : ℚ_[5]) * x) ^ (j + 1) = ∏ _k ∈ range (j + 1), ((r : ℚ_[5]) * x) := by
            simp only [Finset.prod_const, Finset.card_range]
          rw [hpow, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro k _
          rw [hα_coe, mul_sub, show (r : ℚ_[5]) * x * ((r : ℚ_[5]) / x) = (r : ℚ_[5]) ^ 2 by
            field_simp [hx_ne] <;> ring, hr2]
          ring
        have hmul2 :
            (-((r : ℚ_[5]) * x)) ^ (j + 1) *
                (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℚ_[5]) + (α : ℚ_[5]))) =
              ∏ k ∈ range (j + 1), (1 - ((k + 1 : ℕ) : ℚ_[5]) * ((r : ℚ_[5]) * x)) := by
          have hpow :
              (-((r : ℚ_[5]) * x)) ^ (j + 1) = ∏ _k ∈ range (j + 1), (-((r : ℚ_[5]) * x)) := by
            simp only [Finset.prod_const, Finset.card_range]
          rw [hpow, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro k _
          rw [hα_coe, mul_add, show -((r : ℚ_[5]) * x) * ((r : ℚ_[5]) / x) = -((r : ℚ_[5]) ^ 2) by
            field_simp [hx_ne] <;> ring, hr2]
          ring
        have hrx_ne : (r : ℚ_[5]) * x ≠ 0 := by
          apply mul_ne_zero _ hx_ne
          intro h0
          have : ‖(r : ℚ_[5])‖ = 0 := by rw [h0, norm_zero]
          rw [PadicInt.padic_norm_e_of_padicInt, hr_unit] at this
          norm_num at this
        have hpow_ne : ((r : ℚ_[5]) * x) ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hrx_ne
        have hneg_pow : (-((r : ℚ_[5]) * x)) ^ (j + 1) =
            (-1 : ℚ_[5]) ^ (j + 1) * ((r : ℚ_[5]) * x) ^ (j + 1) := by
          rw [show -((r : ℚ_[5]) * x) = (-1 : ℚ_[5]) * ((r : ℚ_[5]) * x) by ring, mul_pow]
        have hcomb :
            ((r : ℚ_[5]) * x) ^ (j + 1) *
                (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℚ_[5]) - (α : ℚ_[5]))) =
              ((r : ℚ_[5]) * x) ^ (j + 1) *
                ((-1 : ℚ_[5]) ^ (j + 1) *
                  (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℚ_[5]) + (α : ℚ_[5])))) := by
          calc
            _ = ∏ k ∈ range (j + 1), (1 + ((k + 1 : ℕ) : ℚ_[5]) * ((r : ℚ_[5]) * x)) := hmul1
            _ = ∏ k ∈ range (j + 1), (1 - ((k + 1 : ℕ) : ℚ_[5]) * ((r : ℚ_[5]) * x)) := hprod_eq
            _ = (-((r : ℚ_[5]) * x)) ^ (j + 1) *
                  (∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℚ_[5]) + (α : ℚ_[5]))) := hmul2.symm
            _ = _ := by rw [hneg_pow]; ring
        have hpadic_eq := mul_left_cancel₀ hpow_ne hcomb
        apply padicInt_eq_of_coe_eq
        have hcoe_mul :
            (((-1 : ℤ_[5]) ^ (j + 1) *
                ∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℤ_[5]) + α) : ℤ_[5]) : ℚ_[5]) =
              (((-1 : ℤ_[5]) ^ (j + 1) : ℤ_[5]) : ℚ_[5]) *
                ((∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℤ_[5]) + α) : ℤ_[5]) : ℚ_[5]) := rfl
        rw [padicInt_coe_prod, hcoe_mul, padicInt_coe_pow, padicInt_coe_prod]
        have heq_lhs :
            (∏ k ∈ range (j + 1), ((((k + 1 : ℕ) : ℤ_[5]) - α : ℤ_[5]) : ℚ_[5])) =
              ∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℚ_[5]) - (α : ℚ_[5])) := by
          apply Finset.prod_congr rfl
          intro k _
          change (((k + 1 : ℕ) : ℤ_[5]) : ℚ_[5]) - (α : ℚ_[5]) = _
          rw [padicInt_coe_nat]
        have heq_rhs :
            ((((-1 : ℤ_[5]) : ℚ_[5]) ^ (j + 1)) *
                ∏ k ∈ range (j + 1), ((((k + 1 : ℕ) : ℤ_[5]) + α : ℤ_[5]) : ℚ_[5])) =
              (-1 : ℚ_[5]) ^ (j + 1) *
                ∏ k ∈ range (j + 1), (((k + 1 : ℕ) : ℚ_[5]) + (α : ℚ_[5])) := by
          have hm1 : ((-1 : ℤ_[5]) : ℚ_[5]) = -1 := rfl
          rw [hm1]
          congr 1
        rw [heq_lhs, heq_rhs]
        exact hpadic_eq
      have hrα_norm : ‖r - α‖ = ‖(5 : ℤ_[5])‖ ^ (m + e) := by
        have htr := norm_root_transport r q z hr hz_lt
        have hsub : ((r - α : ℤ_[5]) : ℚ_[5]) = (r : ℚ_[5]) - (r : ℚ_[5]) / (1 + (q : ℚ_[5]) * (z : ℚ_[5])) := by
          change (r : ℚ_[5]) - (α : ℚ_[5]) = _
          rw [hα_coe]
        rw [← PadicInt.padic_norm_e_of_padicInt, hsub, htr]
        dsimp only [q]
        rw [norm_pow, hz_norm, h1R_norm, pow_add]
      have hme_dvd : (5 : ℤ_[5]) ^ (m + e) ∣ r - α := padicInt_dvd_of_norm_eq hrα_norm
      have hm1_dvd : (5 : ℤ_[5]) ^ (m + 1) ∣ r - α :=
        dvd_trans (pow_dvd_pow (5 : ℤ_[5]) (by omega : m + 1 ≤ m + e)) hme_dvd
      obtain ⟨L, hL_bound, hL_ndvd⟩ := hsep_n hZim α hα_root hm1_dvd
      have he_le_L : e ≤ L := by
        by_contra! hgt
        exact hL_ndvd (dvd_trans (pow_dvd_pow (5 : ℤ_[5]) (by omega : m + L + 1 ≤ m + e)) hme_dvd)
      have hfinal : padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den ≤ L := by
        rw [hAB_eq] at hle_e
        exact le_trans hle_e he_le_L
      calc
        ((5 : ℚ) - 1) * (padicValNat 5 ((5 : ℚ) ^ m * E (j + 1) / B (j + 1)).den : ℚ)
            ≤ 4 * (L : ℚ) := by
              rw [show (5 : ℚ) - 1 = 4 by norm_num]
              exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfinal) (by norm_num)
        _ ≤ δ * ((j + 1 : ℕ) : ℚ) := hL_bound
  · exact h2 A B D E ha hb hd he hstep p hp hmod hgt5 δ hδ

private theorem orbit_bound_of_derivative (hsum : H1)
    (hder : ∀ A B D E : ℕ → ℚ, A 0 = 1 → B 0 = 0 → D 0 = 0 → E 0 = 0 →
    (∀ j : ℕ, let k : ℚ := (j : ℚ)+1
      A (j+1) = A j - k*B j ∧ B (j+1) = B j + k*A j ∧
      D (j+1) = D j - k*E j - k*B j ∧ E (j+1) = E j + k*D j + k*A j) →
    ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ δ : ℚ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      let m := (range (n+1)).sup (fun k => padicValNat p (1+k^2))
      ((p : ℚ)-1) * (padicValNat p ((p : ℚ)^m * E n / B n).den : ℚ) ≤ δ * n) :
    OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2.H2 := by
  intro u v hu hv huv p hp hmod ε hε
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, B, D, E, ha, hb, hd, he, hstep⟩ := coords_exist
  have hab (n : ℕ) := And.intro (hstep n).1 (hstep n).2.1
  have hchart := coords_chart u v A B hu hv ha hb huv hab
  have hcircle := unit_circle u v hu hv huv
  have hp2 : 2 < p := by have := hp.two_le; omega
  have hp0 : 0 ≤ (p : ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast hp.one_lt.le)
  have hs : ∀ᶠ n : ℕ in atTop,
      let m := (range (n+1)).sup (fun k => padicValNat p (1+k^2))
      let s := ∑ k ∈ range (n+1), (k : ℚ) / (1+(k : ℚ)^2)
      ((p : ℚ)-1) * (padicValInt p ((p : ℚ)^m * s).num : ℚ) ≤ (ε/4) * n := by
    have hpmin := hp.two_le
    rcases (by omega : p = 5 ∨ 5 < p) with rfl | hgt
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hz := sum_five_num_val_zero n hn
      dsimp only at hz
      simp only [Nat.cast_ofNat]
      rw [hz, Nat.cast_zero, mul_zero]
      positivity
    · exact hsum p hp hmod hgt (ε/4) (by positivity)
  have ht := hder A B D E ha hb hd he hstep p hp hmod (ε/4) (by positivity)
  filter_upwards [hs, ht, eventually_ge_atTop 1] with n hs ht hn
  cases n with
  | zero => omega
  | succ j =>
    let m := (range (j+1+1)).sup (fun k => padicValNat p (1+k^2))
    let s := ∑ k ∈ range (j+1+1), (k : ℚ) / (1+(k : ℚ)^2)
    let a := padicValInt p ((p : ℚ)^m * s).num
    let b := padicValNat p ((p : ℚ)^m * E (j+1) / B (j+1)).den
    let e := padicValNat p (A (j+1) / B (j+1)).den
    change ((p : ℚ)-1) * (a : ℚ) ≤ (ε/4) * ↑(j+1 : ℕ) at hs
    change ((p : ℚ)-1) * (b : ℚ) ≤ (ε/4) * ↑(j+1 : ℕ) at ht
    by_cases hzero : B (j+1) = 0
    · rw [(hchart (j+1)).1 hzero]
      simp <;> positivity
    have hall (k : ℕ) (hk : k ≤ j+1) : padicValNat p (1+k^2) ≤ m :=
      Finset.le_sup (f := fun k => padicValNat p (1+k^2))
        (Finset.mem_range.mpr (by omega : k < j+1+1))
    have heq : b = e-a :=
      derivative_depth_at_scale p m j hall A B D E hd he hstep hzero
    have hle : (e : ℚ) ≤ (a : ℚ) + b := by
      exact_mod_cast (show e ≤ a+b by omega)
    have hcoord : padicValInt p (1-u (j+1)).num = 2*e := by
      rw [circle_denominator hp2 _ _ (hcircle _), (hchart _).2]
    rw [hcoord, Nat.cast_mul, Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left hle hp0]

theorem main : H1 → H2 → H3 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2.H2 :=
  fun hsum h5 habove => orbit_bound_of_derivative hsum (moving_root_derivative h5 habove)

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R2_H2_R3

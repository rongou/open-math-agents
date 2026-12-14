import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1_H1_R1
import Mathlib

/-! Low heights `n ^ 2 ≤ t ^ 3`: at least `15t/64` of the integers `n+1, …, n+t` are `t`-smooth.

`(t-1)!` divides `(n+1)⋯(n+t)` and is `t`-smooth, so it divides the smooth component of the product.
Each non-smooth `n+j` has a prime factor `≥ t` outside its smooth component. Hence
`t ^ B · (t-1)! ≤ (n+t) ^ t` for the number `B` of non-smooth positions. For `t ≥ 2 ^ 32`,
`(t-1)! ^ 64 ≥ t ^ (49t)` and `(n+t) ^ 64 ≤ t ^ 98`, so `64 B ≤ 49 t`. The smooth positions
are their own smooth components, so their labels are distinct. All estimates are over `ℕ`.

The lemmas below are the elementary part (`ThmA_Factorial`) of the merged proof
`proofs/Erdos461.erdos_461.R2.H1.lean`, stated for `Erdos461.smoothComponent` and `Erdos461.f`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos461.erdos_461.R2.H1.lean

namespace OMA.Erdos461LowHeight

open Finset Erdos461
open scoped BigOperators

lemma list_prod_pos' (w : List ℕ) (h : ∀ p ∈ w, 0 < p) : 0 < w.prod := by
  induction w with
  | nil => simp
  | cons p w ih =>
    simp only [List.prod_cons]
    exact Nat.mul_pos (h p (by simp)) (ih (fun r hr => h r (by simp [hr])))

lemma list_mem_dvd_prod' (w : List ℕ) (p : ℕ) (hp : p ∈ w) : p ∣ w.prod := by
  induction w with
  | nil => simp at hp
  | cons r w ih =>
    simp only [List.mem_cons] at hp
    rw [List.prod_cons]
    rcases hp with rfl | hp
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih hp) _

lemma dvd_smoothComponent (t d m : ℕ) (hm : m ≠ 0) (hd : d ∣ m)
    (hsmall : ∀ p ∈ d.primeFactorsList, p < t) : d ∣ smoothComponent t m := by
  have hd0 : d ≠ 0 := by
    intro h; subst d; exact hm (by simpa using hd)
  have hs := (Nat.primeFactorsList_sublist_of_dvd hd hm).filter (· < t)
  have he : d.primeFactorsList.filter (· < t) = d.primeFactorsList := by
    apply List.filter_eq_self.mpr
    intro p hp
    simpa using hsmall p hp
  rw [he] at hs
  have hh := hs.prod_dvd_prod
  rwa [Nat.prod_primeFactorsList hd0] at hh

private def roughLow (t m : ℕ) : ℕ :=
  (m.primeFactorsList.filter (fun p => t ≤ p)).prod

private lemma low_list_split (t : ℕ) (l : List ℕ) :
    (l.filter (· < t)).prod * (l.filter (fun p => t ≤ p)).prod = l.prod := by
  have he : l.filter (fun p => t ≤ p) = l.filter (fun p => !(decide (p < t))) := by
    apply List.filter_congr
    intro p hp
    by_cases h : p < t
    · have h' : ¬ t ≤ p := Nat.not_le_of_lt h
      simp [h,h']
    · have h' : t ≤ p := Nat.le_of_not_gt h
      simp [h,h']
  rw [he, ← List.prod_append]
  exact (List.filter_append_perm (fun p : ℕ => p < t) l).prod_eq

private lemma low_split (t m : ℕ) (hm : m ≠ 0) :
    smoothComponent t m * roughLow t m = m := by
  unfold smoothComponent roughLow
  rw [low_list_split, Nat.prod_primeFactorsList hm]

private lemma low_smooth_pos (t m : ℕ) : 0 < smoothComponent t m := by
  unfold smoothComponent
  apply list_prod_pos'
  intro p hp
  exact Nat.pos_of_mem_primeFactorsList (List.mem_filter.mp hp).1

private lemma low_rough_pos (t m : ℕ) : 0 < roughLow t m := by
  unfold roughLow
  apply list_prod_pos'
  intro p hp
  exact Nat.pos_of_mem_primeFactorsList (List.mem_filter.mp hp).1

/-- A non-smooth positive integer has a prime factor at least `t` in its complementary part. -/
lemma low_bad_mul (t m : ℕ) (hm : m ≠ 0)
    (hbad : smoothComponent t m ≠ m) : t * smoothComponent t m ≤ m := by
  have hsplit := low_split t m hm
  have hne : m.primeFactorsList.filter (fun p => t ≤ p) ≠ [] := by
    intro hnil
    have hr : roughLow t m = 1 := by simp only [roughLow, hnil, List.prod_nil]
    rw [hr, mul_one] at hsplit
    exact hbad hsplit
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hne
  have hpt : t ≤ p := by simpa using (List.mem_filter.mp hp).2
  have hd : p ∣ roughLow t m := by
    unfold roughLow
    exact list_mem_dvd_prod' _ p hp
  have htr := hpt.trans (Nat.le_of_dvd (low_rough_pos t m) hd)
  calc
    t * smoothComponent t m ≤ roughLow t m * smoothComponent t m :=
      Nat.mul_le_mul_right _ htr
    _ = m := by rw [mul_comm, hsplit]

/-- Multiplicativity of the strict smooth component on positive integers. -/
lemma low_smooth_mul (t a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    smoothComponent t (a*b) = smoothComponent t a * smoothComponent t b := by
  unfold smoothComponent
  have hp := Nat.perm_primeFactorsList_mul ha hb
  have hp' := List.Perm.filter (fun p : ℕ => p < t) hp
  have he := hp'.prod_eq
  simpa only [List.filter_append, List.prod_append] using he

private lemma low_smooth_one (t : ℕ) : smoothComponent t 1 = 1 := by
  simp only [smoothComponent, Nat.primeFactorsList_one, List.filter_nil, List.prod_nil]

private def lowIntervalProd (n l : ℕ) : ℕ :=
  ∏ j ∈ range l, (n+1+j)

private def lowBadCount (t n l : ℕ) : ℕ :=
  ∑ j ∈ range l, if smoothComponent t (n+1+j) = n+1+j then 0 else 1

private lemma lowIntervalProd_succ (n l : ℕ) :
    lowIntervalProd n (l+1) = lowIntervalProd n l * (n+1+l) := by
  unfold lowIntervalProd
  rw [Finset.prod_range_succ]

private lemma lowIntervalProd_pos (n l : ℕ) : 0 < lowIntervalProd n l := by
  induction l with
  | zero => simp only [lowIntervalProd, range_zero, prod_empty] <;> decide
  | succ l ih =>
    rw [lowIntervalProd_succ]
    exact Nat.mul_pos ih (by omega)

private lemma lowBadCount_succ (t n l : ℕ) :
    lowBadCount t n (l+1) = lowBadCount t n l +
      (if smoothComponent t (n+1+l) = n+1+l then 0 else 1) := by
  unfold lowBadCount
  rw [Finset.sum_range_succ]

/-- Multiply the inequality for every bad integer, using the multiplicativity of the smooth
component. -/
private lemma low_prod_bad (t n l : ℕ) :
    t^(lowBadCount t n l) * smoothComponent t (lowIntervalProd n l) ≤ lowIntervalProd n l := by
  induction l with
  | zero =>
    simp only [lowBadCount, lowIntervalProd, range_zero, sum_empty, prod_empty,
      pow_zero, low_smooth_one, mul_one] <;> exact le_rfl
  | succ l ih =>
    rw [lowBadCount_succ, lowIntervalProd_succ,
      low_smooth_mul t _ _ (Nat.ne_of_gt (lowIntervalProd_pos n l)) (by omega)]
    by_cases hg : smoothComponent t (n+1+l) = n+1+l
    · rw [if_pos hg, add_zero, hg]
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ih
    · rw [if_neg hg, pow_succ]
      have hb := low_bad_mul t (n+1+l) (by omega) hg
      calc
        _ = (t^(lowBadCount t n l) * smoothComponent t (lowIntervalProd n l)) *
            (t * smoothComponent t (n+1+l)) := by ring
        _ ≤ _ := Nat.mul_le_mul ih hb

private lemma lowIntervalProd_asc (n l : ℕ) :
    lowIntervalProd n l = (n+1).ascFactorial l := by
  induction l with
  | zero => simp only [lowIntervalProd, range_zero, prod_empty, Nat.ascFactorial_zero]
  | succ l ih => rw [lowIntervalProd_succ, ih, Nat.ascFactorial_succ, mul_comm]

private lemma low_factorial_dvd (n t : ℕ) : (t-1).factorial ∣ lowIntervalProd n t := by
  rw [lowIntervalProd_asc]
  exact (Nat.factorial_dvd_factorial (Nat.sub_le t 1)).trans
    (Nat.factorial_dvd_ascFactorial (n+1) t)

private lemma low_factorial_smooth (n t : ℕ) :
    (t-1).factorial ∣ smoothComponent t (lowIntervalProd n t) := by
  apply dvd_smoothComponent t _ _ (Nat.ne_of_gt (lowIntervalProd_pos n t))
    (low_factorial_dvd n t)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactorsList hp
  have hle := hprime.dvd_factorial.mp (Nat.dvd_of_mem_primeFactorsList hp)
  have hp0 := hprime.pos
  omega

private lemma lowIntervalProd_le (n t : ℕ) : lowIntervalProd n t ≤ (n+t)^t := by
  have h : ∀ l : ℕ, l ≤ t → lowIntervalProd n l ≤ (n+t)^l := by
    intro l
    induction l with
    | zero =>
      intro hl
      simp only [lowIntervalProd, range_zero, prod_empty, pow_zero] <;> exact le_rfl
    | succ l ih =>
      intro hl
      rw [lowIntervalProd_succ, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) (by omega)
  exact h t le_rfl

/-- The factorial inequality `t ^ B · (t-1)! ≤ (n+t) ^ t`. -/
private lemma low_factorial_ineq (n t : ℕ) :
    t^(lowBadCount t n t) * (t-1).factorial ≤ (n+t)^t := by
  have hF := Nat.le_of_dvd (low_smooth_pos t (lowIntervalProd n t))
    (low_factorial_smooth n t)
  exact (Nat.mul_le_mul_left _ hF).trans ((low_prod_bad t n t).trans (lowIntervalProd_le n t))

/-- Integer-power version of `(t-1)! ≥ t ^ (49t/64)`, with `a = t/16+1` and `l = t-1-a`:
then `8l ≥ 7t` and `t ^ 7 ≤ a ^ 8`. -/
lemma low_factorial_power (t : ℕ) (ht : 2^32 ≤ t) :
    t^(49*t) ≤ (t-1).factorial^64 := by
  have ht32 : 32 ≤ t := (by norm_num : (32:ℕ) ≤ 2^32).trans ht
  have htpos : 0 < t := by omega
  let a := t/16+1
  let l := t-1-a
  have ha : a ≤ t-1 := by dsimp [a]; omega
  have ha0 : 0 < a := by dsimp [a]; omega
  have hl : 7*t ≤ 8*l := by dsimp [l,a]; omega
  have hta : t ≤ 16*a := by dsimp [a]; omega
  have hpow : t^7 ≤ a^8 := by
    have hh : t^8 ≤ (16*a)^8 := Nat.pow_le_pow_left hta 8
    have h16 : (16:ℕ)^8 = 2^32 := by norm_num
    rw [mul_pow, h16] at hh
    have hh' : t*t^7 ≤ t*a^8 := by
      calc
        _ = t^8 := by ring
        _ ≤ 2^32*a^8 := hh
        _ ≤ _ := Nat.mul_le_mul_right _ ht
    exact Nat.le_of_mul_le_mul_left hh' htpos
  have hFac0 : 1 ≤ a.factorial := Nat.factorial_pos a
  have hFac : a^l ≤ (t-1).factorial := by
    have hh : a.factorial*a^l ≤ (t-1).factorial :=
      Nat.factorial_mul_pow_sub_le_factorial ha
    exact (by simpa only [one_mul] using Nat.mul_le_mul_right (a^l) hFac0 :
      a^l ≤ a.factorial*a^l).trans hh
  calc
    t^(49*t) ≤ t^(7*(8*l)) := Nat.pow_le_pow_right htpos (by omega)
    _ = (t^7)^(8*l) := by rw [pow_mul]
    _ ≤ (a^8)^(8*l) := Nat.pow_le_pow_left hpow _
    _ = (a^l)^64 := by simp only [← pow_mul]; congr 1 <;> omega
    _ ≤ _ := Nat.pow_le_pow_left hFac 64

/-- Integer-power version of `n+t ≤ t ^ (49/32)`. -/
private lemma low_height_power (t n : ℕ) (ht : 2^32 ≤ t) (hn : n^2 ≤ t^3) :
    (n+t)^64 ≤ t^98 := by
  have ht32 : 32 ≤ t := (by norm_num : (32:ℕ) ≤ 2^32).trans ht
  have ht1 : 1 ≤ t := by omega
  have htt : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  let m := max n t
  have hm : m^2 ≤ t^3 := by
    dsimp [m]
    rcases le_total n t with h | h
    · rw [max_eq_right h]; exact htt
    · rw [max_eq_left h]; exact hn
  have hsum : n+t ≤ 2*m := by
    have h1 : n ≤ m := le_max_left _ _
    have h2 : t ≤ m := le_max_right _ _
    omega
  have ht2 : (2:ℕ)^64 ≤ t^2 := by
    calc
      _ = ((2:ℕ)^32)^2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left ht 2
  calc
    (n+t)^64 ≤ (2*m)^64 := Nat.pow_le_pow_left hsum _
    _ = 2^64*(m^2)^32 := by rw [mul_pow, ← pow_mul] <;> norm_num
    _ ≤ 2^64*(t^3)^32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ ≤ t^2*(t^3)^32 := Nat.mul_le_mul_right _ ht2
    _ = t^98 := by rw [← pow_mul, ← pow_add] <;> norm_num

/-- The number of bad positions is at most `49t/64`. -/
private lemma low_bad_bound (t n : ℕ) (ht : 2^32 ≤ t) (hn : n^2 ≤ t^3) :
    64*lowBadCount t n t ≤ 49*t := by
  have hF := low_factorial_power t ht
  have hH := low_height_power t n ht hn
  have hI := Nat.pow_le_pow_left (low_factorial_ineq n t) 64
  simp only [mul_pow, ← pow_mul] at hI
  have hpow : t^(lowBadCount t n t*64 + 49*t) ≤ t^(98*t) := by
    calc
      _ = t^(lowBadCount t n t*64)*t^(49*t) := by rw [pow_add]
      _ ≤ t^(lowBadCount t n t*64)*(t-1).factorial^64 := Nat.mul_le_mul_left _ hF
      _ ≤ (n+t)^(t*64) := hI
      _ = ((n+t)^64)^t := by rw [← pow_mul, Nat.mul_comm t 64]
      _ ≤ (t^98)^t := Nat.pow_le_pow_left hH _
      _ = _ := by rw [pow_mul]
  have ht2 : 2 ≤ t := (by norm_num : (2:ℕ) ≤ 2^32).trans ht
  have hExp := (Nat.pow_le_pow_iff_right (show 1<t by omega)).mp hpow
  omega

/-- Every good index contributes a different smooth component to `f`. -/
private lemma low_good_le_f (n t : ℕ) :
    ((range t).filter (fun j => smoothComponent t (n+1+j) = n+1+j)).card ≤ f n t := by
  classical
  let G := (range t).filter (fun j => smoothComponent t (n+1+j) = n+1+j)
  have hinj : Set.InjOn (fun j : ℕ => n+1+j) (↑G : Set ℕ) := by
    intro i hi j hj he
    change n+1+i = n+1+j at he
    omega
  change G.card ≤ f n t
  rw [← Finset.card_image_of_injOn hinj]
  unfold f
  apply Finset.card_le_card
  intro m hm
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hjR,hjS⟩ := Finset.mem_filter.mp hj
  have hjlt := Finset.mem_range.mp hjR
  apply Finset.mem_image.mpr
  refine ⟨n+1+j, Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hjS⟩

private lemma low_good_bad_card (n t : ℕ) :
    ((range t).filter (fun j => smoothComponent t (n+1+j) = n+1+j)).card +
      lowBadCount t n t = t := by
  have hb : lowBadCount t n t =
      ((range t).filter (fun j => smoothComponent t (n+1+j) ≠ n+1+j)).card := by
    unfold lowBadCount
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : smoothComponent t (n+1+j) = n+1+j
    · rw [if_pos h, if_neg (show ¬ smoothComponent t (n+1+j) ≠ n+1+j from fun hn => hn h)]
    · rw [if_neg h, if_pos h]
  rw [hb]
  have hh := Finset.card_filter_add_card_filter_not (s := range t)
    (fun j => smoothComponent t (n+1+j) = n+1+j)
  simpa only [Finset.card_range] using hh

/-- Lower range, with a fully natural statement. -/
theorem low_range : ∀ t n : ℕ, 2^32 ≤ t → n ^ 2 ≤ t ^ 3 → 15 * t ≤ 64 * f n t := by
  intro t n ht hn
  have hbad := low_bad_bound t n ht hn
  have hcard := low_good_bad_card n t
  have hgood := low_good_le_f n t
  omega

end OMA.Erdos461LowHeight

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1.H1 := by
  refine ⟨15 / 64, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 32)] with t ht n hn
  have h := OMA.Erdos461LowHeight.low_range t n ht hn
  have hR : (15 : ℝ) * (t : ℝ) ≤ 64 * (Erdos461.f n t : ℝ) := by exact_mod_cast h
  linarith

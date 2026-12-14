import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction of step `Erdos461.erdos_461.R1.H1.R1.H1` by height, at `t^{3/2}`

The step `R1.H1.R1.H1` asks for the uniform linear bound `f(n,t) ≥ c·t` on the quadratic heights
`n ≤ t²`.  We split those heights at `n = t^{3/2}`:

* `H1`, low heights `n² ≤ t³`: PROVABLE elementarily.  `t!` divides the product of the `t`
  consecutive integers `n+1, …, n+t`, and every prime `p < t` keeps its full multiplicity in the
  `t`-smooth components, so `t ∣ t! ∣ t·∏_{j≤t} s_t(n+j)` and `∏_{j≤t} s_t(n+j) ≥ t!/t`.  A position
  whose `t`-smooth component is smaller than the number itself has `t`-rough part `≥ t`, so for `B`
  such positions `t^B ≤ t(n+t)^t/t!`; with `n² ≤ t³` this gives `n+t ≤ 2t^{3/2}`, whence
  `B log t ≤ ½t log t + t(1+log 2) + log t`, i.e. `B ≤ (7/8)t` for large `t`.  The remaining
  `t - B ≥ t/8` positions are `t`-smooth, and for those `s_t(n+j) = n+j` are pairwise distinct, so
  `f(n,t) ≥ t/8`.  (Formal proof: `proofs/Erdos461.erdos_461.R1.H1.R1.H1.R1.H1.lean`.)
* `H2`, high heights `t^3 < n^2` (still `n ≤ t^2`): the genuinely hard band. There `n + t` is of
  size `t^2` and the elementary argument above degenerates (it only yields `B ≤ t + o(t)`). The
  literature does NOT settle this band: Friedlander–Lagarias (J. Number Theory 25 (1987),
  Theorem 2.4) gives `≫ t` smooth integers in a window only under the height restriction
  `n + t ≤ t^{43/30}`, and in the range `x ≤ y^2` the available results are existence statements
  for a *single* suitable `y`, not a lower bound that holds in every window `(n, n+t]` with
  `n ≤ t^2`. Hence `H2` is a genuinely open piece of `R1.H1.R1.H1`, strictly weaker because `n` is
  restricted to `n > t^{3/2}` (whereas `R1.H1.R1.H1` asks for all `n ≤ t^2`).
-/

-- Reduction Erdos461.erdos_461.R1.H1.R1.H1.R1 of step Erdos461.erdos_461.R1.H1.R1.H1
-- Splits the quadratic-height uniform linear bound at `n = t^{3/2}` into the low band (provable
-- elementarily) and the high band (open; Friedlander–Lagarias / second-difference test).

namespace OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1

open Filter Erdos461

/-- Low heights `n^2 ≤ t^3`: the linear bound, provable elementarily. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ^ 2 ≤ t ^ 3 → c * (t : ℝ) ≤ (f n t : ℝ)

/-- High heights `t^3 < n^2` (inside `n ≤ t^2`): the open band. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t ^ 3 < n ^ 2 → n ≤ t ^ 2 →
    c * (t : ℝ) ≤ (f n t : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos461_erdos_461_R1_H1_R1.H1 := by
  rintro ⟨c₁, hc₁, ev₁⟩ ⟨c₂, hc₂, ev₂⟩
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [ev₁, ev₂] with t h₁ h₂ n hn
  rcases le_or_gt (n ^ 2) (t ^ 3) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg t)).trans (h₁ n h)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg t)).trans (h₂ n h hn)

end OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1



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

theorem Erdos461_erdos_461_R1_H1_R1_H1_case1Proof : OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1.H1 := by
  refine ⟨15 / 64, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 ^ 32)] with t ht n hn
  have h := OMA.Erdos461LowHeight.low_range t n ht hn
  have hR : (15 : ℝ) * (t : ℝ) ≤ 64 * (Erdos461.f n t : ℝ) := by exact_mod_cast h
  linarith




/-! The theta form of the prime number theorem is adapted from the merged
Erdős 30 proof by @ldy985 and its standalone extraction by @marcusbuffett.
Partial summation in Mathlib gives an error of smaller order than x/log x. -/
-- ATTRIBUTION. The proof of θ(x) ~ x (sections PNTX_Base … PNTX_Conseq below, the weak prime number
-- theorem via the Wiener–Ikehara tauberian theorem) is ported from the PrimeNumberTheoremAnd project,
--   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
-- by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
-- Files used: Mathlib/Algebra/Notation/Support.lean, Mathlib/Analysis/Asymptotics/Asymptotics.lean,
-- Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Sobolev.lean, Fourier.lean, SmoothExistence.lean,
-- Wiener.lean (up to WeakPNT) and parts of Consequences.lean. Modifications: blueprint annotations,
-- attributes and option settings removed and the call sites adjusted; the proofs of second_fourier and
-- limiting_cor_aux rewritten; four unproved and unused lemmas of Wiener.lean deleted.

section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

end Function


open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']


theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics


open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]



end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]



noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)


lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp



lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx



lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring


lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f




noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]



lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this



lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith



-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_setOf_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end PNTX_Wiener

-- Ported from PrimeNumberTheoremAnd: Consequences.lean (selected lemmas up to chebyshev_asymptotic), followed by the new proof of H1
section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_setOf_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNTConseq
end PNTX_Conseq

section ThmA_KL

/-!
# Kusmin–Landau, discrete form

If the increments `Δ m = g (m+1) - g m` lie in `[δ, 1 - δ]` and are nondecreasing, then
`‖∑_{m < K+2} e(g m)‖ ≤ 2 / δ`, where `e(x) = exp(2πix)`.
-/

open Complex Finset

namespace ThmA

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Jordan: `sin (π Δ) ≥ 2 δ` for `Δ ∈ [δ, 1 - δ]`. -/
lemma sin_pi_ge {δ Δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ Δ) (h2 : Δ ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * Δ) := by
  rcases le_total Δ (1 / 2) with h | h
  · have := Real.mul_le_sin (x := Real.pi * Δ) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hpi : 2 / Real.pi * (Real.pi * Δ) = 2 * Δ := by field_simp
    linarith
  · have e : Real.sin (Real.pi * Δ) = Real.sin (Real.pi * (1 - Δ)) := by
      rw [show Real.pi * (1 - Δ) = Real.pi - Real.pi * Δ by ring, Real.sin_pi_sub]
    have := Real.mul_le_sin (x := Real.pi * (1 - Δ)) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hpi : 2 / Real.pi * (Real.pi * (1 - Δ)) = 2 * (1 - Δ) := by field_simp
    linarith

/-- `ζ = -1/2 - (i/2) cot θ` inverts `e(θ/π) - 1`. -/
lemma zeta_mul (θ : ℝ) (hs : Real.sin θ ≠ 0) :
    (-(1 / 2 : ℂ) - (I / 2) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ)) *
      (Complex.exp (((2 * θ : ℝ) : ℂ) * I) - 1) = 1 := by
  have e : Complex.exp (((2 * θ : ℝ) : ℂ) * I) =
      ((2 * (Real.cos θ * Real.cos θ) - 1 : ℝ) : ℂ) + ((2 * Real.sin θ * Real.cos θ : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul, Real.sin_two_mul]
    push_cast
    ring
  have hsc := Real.sin_sq_add_cos_sq θ
  have hk : (Real.cos θ / Real.sin θ) * Real.sin θ = Real.cos θ := div_mul_cancel₀ _ hs
  rw [e]
  generalize Real.cos θ / Real.sin θ = k at hk ⊢
  generalize Real.cos θ = c at hk hsc ⊢
  generalize Real.sin θ = s at hk hsc ⊢
  apply Complex.ext
  · simp
    linear_combination c * hk
  · simp
    linear_combination s * hk - k * hsc

/-- Summation by parts, in the shape used below. -/
lemma abel_identity (ζ z : ℕ → ℂ) (K : ℕ) :
    ∑ m ∈ range (K + 1), ζ m * (z (m + 1) - z m) =
      ζ K * z (K + 1) - ζ 0 * z 0 - ∑ m ∈ range K, (ζ (m + 1) - ζ m) * z (m + 1) := by
  induction K with
  | zero => simp; ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma cot_sub_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < Real.pi) :
    0 ≤ Real.cos a / Real.sin a - Real.cos b / Real.sin b := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi (by linarith) hb
  have key : Real.cos a / Real.sin a - Real.cos b / Real.sin b = Real.sin (b - a) / (Real.sin a * Real.sin b) := by
    rw [Real.sin_sub]
    field_simp
  rw [key]
  apply div_nonneg _ (by positivity)
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

lemma abs_cot_le {δ Δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ Δ) (h2 : Δ ≤ 1 - δ) :
    |Real.cos (Real.pi * Δ) / Real.sin (Real.pi * Δ)| ≤ 1 / (2 * δ) := by
  have hs := sin_pi_ge hδ.le h1 h2
  have hs0 : 0 < Real.sin (Real.pi * Δ) := by linarith
  rw [abs_div, abs_of_pos hs0, div_le_div_iff₀ hs0 (by linarith)]
  have := Real.abs_cos_le_one (Real.pi * Δ)
  nlinarith

/-- **Kusmin–Landau** (discrete form). -/
theorem kusmin_landau (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (K : ℕ)
    (hΔ : ∀ m ≤ K, δ ≤ g (m + 1) - g m ∧ g (m + 1) - g m ≤ 1 - δ)
    (hmono : ∀ m < K, g (m + 1) - g m ≤ g (m + 2) - g (m + 1)) :
    ‖∑ m ∈ range (K + 2), ee (g m)‖ ≤ 2 / δ := by
  set Δ : ℕ → ℝ := fun m => g (m + 1) - g m with hΔdef
  set c : ℕ → ℝ := fun m => Real.cos (Real.pi * Δ m) / Real.sin (Real.pi * Δ m) with hc
  set ζ : ℕ → ℂ := fun m => -(1 / 2 : ℂ) - (I / 2) * ((c m : ℝ) : ℂ) with hζ
  set z : ℕ → ℂ := fun m => ee (g m) with hz
  have hsin : ∀ m ≤ K, 2 * δ ≤ Real.sin (Real.pi * Δ m) := fun m hm =>
    sin_pi_ge hδ.le (hΔ m hm).1 (hΔ m hm).2
  -- `z m = ζ m * (z (m+1) - z m)` for `m ≤ K`
  have hzeta : ∀ m ≤ K, z m = ζ m * (z (m + 1) - z m) := by
    intro m hm
    have hs : Real.sin (Real.pi * Δ m) ≠ 0 := by linarith [hsin m hm]
    have h1 : z (m + 1) = z m * ee (Δ m) := by
      simp only [hz, hΔdef, ← ee_add]
      congr 1
      ring
    have h2 : ee (Δ m) = Complex.exp (((2 * (Real.pi * Δ m) : ℝ) : ℂ) * I) := by
      unfold ee
      congr 3
      ring
    rw [h1, show z m * ee (Δ m) - z m = z m * (ee (Δ m) - 1) by ring, h2]
    have := zeta_mul (Real.pi * Δ m) hs
    calc z m = z m * ((-(1 / 2 : ℂ) - (I / 2) * ((c m : ℝ) : ℂ)) *
          (Complex.exp (((2 * (Real.pi * Δ m) : ℝ) : ℂ) * I) - 1)) := by rw [this, mul_one]
      _ = _ := by simp only [hζ]; ring
  have hsum : ∑ m ∈ range (K + 2), z m =
      ∑ m ∈ range (K + 1), ζ m * (z (m + 1) - z m) + z (K + 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    exact hzeta m (by simpa [Nat.lt_succ_iff] using hm)
  have hnz : ∀ m, ‖z m‖ = 1 := fun m => norm_ee _
  -- bounds on `ζ`
  have hζn : ∀ m ≤ K, ‖ζ m‖ ≤ 1 / (2 * δ) := by
    intro m hm
    have hcm := abs_cot_le hδ (hΔ m hm).1 (hΔ m hm).2
    calc ‖ζ m‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(I / 2) * ((c m : ℝ) : ℂ)‖ := by
          simp only [hζ]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
      _ = 1 / 2 + |c m| / 2 := by
          have hI : ‖(I / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
          have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hI, h2]
          ring
      _ ≤ 1 / (2 * δ) := by
          have : 1 / 2 ≤ 1 / (4 * δ) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
          have e : 1 / (2 * δ) = 1 / (4 * δ) + 1 / (4 * δ) := by field_simp; ring
          rw [e]
          have : |c m| / 2 ≤ 1 / (4 * δ) := by
            rw [show 1 / (4 * δ) = (1 / (2 * δ)) / 2 by field_simp; ring]
            linarith
          linarith
  have hdiff : ∀ m < K, ‖ζ (m + 1) - ζ m‖ = (c m - c (m + 1)) / 2 := by
    intro m hm
    have hnn : 0 ≤ c m - c (m + 1) := by
      have h1 := (hΔ m hm.le).1
      have h2 := (hΔ (m + 1) hm).2
      have hmo := hmono m hm
      exact cot_sub_nonneg (by nlinarith [Real.pi_pos]) (by
        have : Δ m ≤ Δ (m + 1) := by simpa [hΔdef] using hmo
        nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have : ζ (m + 1) - ζ m = (I / 2) * (((c m - c (m + 1) : ℝ)) : ℂ) := by
      simp only [hζ]; push_cast; ring
    have hI : ‖(I / 2 : ℂ)‖ = 1 / 2 := by rw [norm_div, Complex.norm_I]; norm_num
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, hI]
    ring
  have htel : ∑ m ∈ range K, ‖ζ (m + 1) - ζ m‖ ≤ 1 / (2 * δ) := by
    rw [Finset.sum_congr rfl (fun m hm => hdiff m (Finset.mem_range.1 hm))]
    rw [← Finset.sum_div, Finset.sum_range_sub' (fun m => c m)]
    have h0 := abs_cot_le hδ (hΔ 0 (Nat.zero_le _)).1 (hΔ 0 (Nat.zero_le _)).2
    have hK := abs_cot_le hδ (hΔ K le_rfl).1 (hΔ K le_rfl).2
    have : c 0 - c K ≤ 1 / (2 * δ) + 1 / (2 * δ) := by
      have := abs_le.1 h0; have := abs_le.1 hK
      simp only [hc] at *
      linarith
    linarith
  rw [show (∑ m ∈ range (K + 2), ee (g m)) = ∑ m ∈ range (K + 2), z m from rfl, hsum, abel_identity]
  calc ‖ζ K * z (K + 1) - ζ 0 * z 0 - ∑ m ∈ range K, (ζ (m + 1) - ζ m) * z (m + 1) + z (K + 1)‖
      ≤ ‖ζ K‖ + ‖ζ 0‖ + ∑ m ∈ range K, ‖ζ (m + 1) - ζ m‖ + 1 := by
        have hA : ‖ζ K * z (K + 1) - ζ 0 * z 0‖ ≤ ‖ζ K‖ + ‖ζ 0‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul, hnz, hnz, mul_one, mul_one]
        have hB : ‖∑ m ∈ range K, (ζ (m + 1) - ζ m) * z (m + 1)‖ ≤
            ∑ m ∈ range K, ‖ζ (m + 1) - ζ m‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [norm_mul, hnz, mul_one]
        have h1 := norm_add_le (ζ K * z (K + 1) - ζ 0 * z 0 -
          ∑ m ∈ range K, (ζ (m + 1) - ζ m) * z (m + 1)) (z (K + 1))
        have h2 := norm_sub_le (ζ K * z (K + 1) - ζ 0 * z 0)
          (∑ m ∈ range K, (ζ (m + 1) - ζ m) * z (m + 1))
        rw [hnz] at h1
        linarith
    _ ≤ 1 / (2 * δ) + 1 / (2 * δ) + 1 / (2 * δ) + 1 / (2 * δ) := by
        have := hζn K le_rfl
        have := hζn 0 (Nat.zero_le _)
        have : (1 : ℝ) ≤ 1 / (2 * δ) := by rw [le_div_iff₀ (by linarith)]; linarith
        linarith
    _ = 2 / δ := by field_simp; ring

end ThmA

end ThmA_KL

section ThmA_VDC2

/-!
# Discrete second-difference test

`fd g m = g (m+1) - g m`. If `lam ≤ fd (fd g) m ≤ A lam` whenever `m + 2 ≤ N`, then
`‖∑_{m<N} e(g m)‖ ≤ 12 (A N √lam + 1/√lam)`.
-/

open Complex Finset

namespace ThmA

/-- Forward difference. -/
def fd (g : ℕ → ℝ) : ℕ → ℝ := fun m => g (m + 1) - g m

lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show (((2 * Real.pi * (k : ℝ) : ℝ)) : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma ee_sub_int (x : ℝ) (k : ℤ) : ee (x - k) = ee x := by
  rw [sub_eq_add_neg, ee_add, show -(k : ℝ) = ((-k : ℤ) : ℝ) by push_cast; ring, ee_int, mul_one]

lemma norm_sum_ee_le (s : Finset ℕ) (g : ℕ → ℝ) : ‖∑ m ∈ s, ee (g m)‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ee]

/-- Kusmin–Landau on a segment `s, s+1, …, s+L-1`, increments shifted by an integer `j`. -/
lemma kl_segment (g : ℕ → ℝ) (j : ℤ) (s L : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (h : ∀ i, i + 1 < L → δ ≤ fd g (s + i) - j ∧ fd g (s + i) - j ≤ 1 - δ)
    (hmono : ∀ i, i + 2 < L → fd g (s + i) ≤ fd g (s + i + 1)) :
    ‖∑ i ∈ range L, ee (g (s + i))‖ ≤ 2 / δ := by
  rcases Nat.lt_or_ge L 2 with hL | hL
  · refine (norm_sum_ee_le _ _).trans ?_
    rw [Finset.card_range]
    have : (L : ℝ) ≤ 1 := by exact_mod_cast (by omega : L ≤ 1)
    have : (1 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 2 := ⟨L - 2, by omega⟩
  have key := kusmin_landau (fun i => g (s + i) - (j : ℝ) * ((s + i : ℕ) : ℝ)) hδ hδ2 K
    (fun m hm => by
      have := h m (by omega)
      simp only [fd] at this
      rw [show s + (m + 1) = s + m + 1 by ring]
      constructor
      · push_cast; nlinarith [this.1]
      · push_cast; nlinarith [this.2])
    (fun m hm => by
      have := hmono m (by omega)
      simp only [fd] at this
      push_cast
      have e1 : s + m + 1 + 1 = s + (m + 2) := by ring
      have e2 : s + m + 1 = s + (m + 1) := by ring
      rw [e1, e2] at this
      nlinarith [this])
  refine le_of_eq_of_le (congrArg norm (Finset.sum_congr rfl fun i _ => ?_)) key
  rw [show (j : ℝ) * ((s + i : ℕ) : ℝ) = (((j * (s + i : ℕ) : ℤ)) : ℝ) by push_cast; ring, ee_sub_int]

/-- A finset of naturals closed under betweenness is an interval. -/
lemma finset_eq_Icc_of_convex (S : Finset ℕ) (hS : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ∀ m, a ≤ m → m ≤ b → m ∈ S) :
    S = Finset.Icc (S.min' hS) (S.max' hS) := by
  ext m
  constructor
  · intro hm
    exact Finset.mem_Icc.2 ⟨S.min'_le m hm, S.le_max' m hm⟩
  · intro hm
    rw [Finset.mem_Icc] at hm
    exact hc _ (S.min'_mem hS) _ (S.max'_mem hS) m hm.1 hm.2

/-- Telescoping lower bound from second differences. -/
lemma fd_growth (g : ℕ → ℝ) (N : ℕ) {lam : ℝ} (h : ∀ m, m + 2 ≤ N → lam ≤ fd (fd g) m) :
    ∀ a k, a + k + 1 ≤ N → fd g a + k * lam ≤ fd g (a + k) := by
  intro a k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := h (a + k) (by omega)
    simp only [fd] at h1 h2 ⊢
    rw [show a + (k + 1) = a + k + 1 by ring]
    push_cast
    linarith

lemma fd_growth_upper (g : ℕ → ℝ) (N : ℕ) {μ : ℝ} (h : ∀ m, m + 2 ≤ N → fd (fd g) m ≤ μ) :
    ∀ a k, a + k + 1 ≤ N → fd g (a + k) ≤ fd g a + k * μ := by
  intro a k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := h (a + k) (by omega)
    simp only [fd] at h1 h2 ⊢
    rw [show a + (k + 1) = a + k + 1 by ring]
    push_cast
    linarith

/-- **Discrete second-difference test.** -/
theorem vdc2 (g : ℕ → ℝ) (N : ℕ) {lam A : ℝ} (hlam : 0 < lam) (hA : 1 ≤ A)
    (h : ∀ m, m + 2 ≤ N → lam ≤ fd (fd g) m ∧ fd (fd g) m ≤ A * lam) :
    ‖∑ m ∈ range N, ee (g m)‖ ≤ 12 * (A * N * Real.sqrt lam + 1 / Real.sqrt lam) := by
  have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have triv := norm_sum_ee_le (range N) g
  rw [Finset.card_range] at triv
  rcases lt_or_ge (1 / 4) lam with hbig | hsmall
  · -- trivial range
    have : (1 / 2 : ℝ) < Real.sqrt lam := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) hbig
    have h1 : 1 ≤ A * Real.sqrt lam * 2 := by nlinarith
    have : (N : ℝ) ≤ A * N * Real.sqrt lam * 2 := by nlinarith [mul_le_mul_of_nonneg_left h1 hN]
    have : 0 < 1 / Real.sqrt lam := by positivity
    nlinarith
  -- main range: δ = √lam ≤ 1/2
  set δ := Real.sqrt lam with hδdef
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδdef, show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hsmall
  have hδlam : δ * δ = lam := Real.mul_self_sqrt hlam.le
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0; simp; positivity
  set Δ := fd g with hΔ
  have hlow : ∀ m, m + 2 ≤ N → lam ≤ fd Δ m := fun m hm => (h m hm).1
  have hup : ∀ m, m + 2 ≤ N → fd Δ m ≤ A * lam := fun m hm => (h m hm).2
  -- monotonicity of `Δ` on `[0, N-1]`
  have hmono : ∀ a b, a ≤ b → b + 1 ≤ N → Δ a ≤ Δ b := by
    intro a b hab hb
    have := fd_growth g N hlow a (b - a) (by omega)
    rw [show a + (b - a) = b by omega] at this
    have : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) * lam := by positivity
    linarith
  have hgap : ∀ a b, a ≤ b → b + 1 ≤ N → ((b - a : ℕ) : ℝ) * lam ≤ Δ b - Δ a := by
    intro a b hab hb
    have := fd_growth g N hlow a (b - a) (by omega)
    rw [show a + (b - a) = b by omega] at this
    linarith
  set key : ℕ → ℤ := fun m => ⌊Δ m + δ⌋ with hkey
  have hkey_mono : ∀ a b, a ≤ b → b + 1 ≤ N → key a ≤ key b := fun a b hab hb =>
    Int.floor_le_floor (by linarith [hmono a b hab hb])
  -- fiber decomposition
  rw [← Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem key hm)]
  have hfiber : ∀ j ∈ (range N).image key,
      ‖∑ m ∈ (range N).filter (fun m => key m = j), ee (g m)‖ ≤ 2 / lam * δ + 1 + 2 / δ := by
    intro j _
    set F := (range N).filter (fun m => key m = j) with hF
    rw [← Finset.sum_filter_add_sum_filter_not F (fun m => Δ m < j + δ)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · -- bad part: few points
      refine (norm_sum_ee_le _ _).trans ?_
      set B := F.filter (fun m => Δ m < j + δ)
      rcases B.eq_empty_or_nonempty with hB | hB
      · rw [hB]; simp; positivity
      have hmem : ∀ m ∈ B, m < N ∧ j - δ ≤ Δ m ∧ Δ m < j + δ := by
        intro m hm
        simp only [B, hF, Finset.mem_filter, Finset.mem_range] at hm
        refine ⟨hm.1.1, ?_, hm.2⟩
        have := Int.floor_le (Δ m + δ)
        rw [show ⌊Δ m + δ⌋ = j from hm.1.2] at this
        linarith
      have hmin := hmem _ (B.min'_mem hB)
      have hmax := hmem _ (B.max'_mem hB)
      have hle : B.min' hB ≤ B.max' hB := B.min'_le _ (B.max'_mem hB)
      have hg := hgap _ _ hle (by omega)
      have hcard : B.card ≤ B.max' hB - B.min' hB + 1 := by
        calc B.card ≤ (Finset.Icc (B.min' hB) (B.max' hB)).card :=
              Finset.card_le_card (fun m hm => Finset.mem_Icc.2 ⟨B.min'_le m hm, B.le_max' m hm⟩)
          _ = _ := by rw [Nat.card_Icc]; omega
      have hdiff : ((B.max' hB - B.min' hB : ℕ) : ℝ) * lam < 2 * δ := by linarith
      have : ((B.max' hB - B.min' hB : ℕ) : ℝ) ≤ 2 / lam * δ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith
      calc (B.card : ℝ) ≤ ((B.max' hB - B.min' hB + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        _ ≤ 2 / lam * δ + 1 := by push_cast; linarith
    · -- good part: an interval, Kusmin–Landau
      set G := F.filter (fun m => ¬ Δ m < j + δ)
      rcases G.eq_empty_or_nonempty with hG | hG
      · rw [hG]; simp; positivity
      have hmem : ∀ m ∈ G, m < N ∧ key m = j ∧ j + δ ≤ Δ m := by
        intro m hm
        simp only [G, hF, Finset.mem_filter, Finset.mem_range, not_lt] at hm
        exact ⟨hm.1.1, hm.1.2, hm.2⟩
      have hconv : ∀ a ∈ G, ∀ b ∈ G, ∀ m, a ≤ m → m ≤ b → m ∈ G := by
        intro a ha b hb m ham hmb
        obtain ⟨ha1, ha2, ha3⟩ := hmem a ha
        obtain ⟨hb1, hb2, hb3⟩ := hmem b hb
        have k1 := hkey_mono a m ham (by omega)
        have k2 := hkey_mono m b hmb (by omega)
        have d1 := hmono a m ham (by omega)
        simp only [G, hF, Finset.mem_filter, Finset.mem_range, not_lt]
        exact ⟨⟨by omega, by omega⟩, by linarith⟩
      rw [finset_eq_Icc_of_convex G hG hconv]
      set a := G.min' hG
      set b := G.max' hG
      have hab : a ≤ b := G.min'_le _ (G.max'_mem hG)
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine kl_segment g j a (b + 1 - a) (Real.sqrt_pos.2 hlam) hδ2 ?_ ?_
      · intro i hi
        have hm : a + i ∈ G := hconv a (G.min'_mem hG) b (G.max'_mem hG) _ (by omega) (by omega)
        obtain ⟨h1, h2, h3⟩ := hmem _ hm
        have := Int.lt_floor_add_one (Δ (a + i) + δ)
        rw [show ⌊Δ (a + i) + δ⌋ = j from h2] at this
        constructor
        · show δ ≤ Δ (a + i) - j; linarith
        · show Δ (a + i) - j ≤ 1 - δ; linarith
      · intro i hi
        have hb := (hmem b (G.max'_mem hG)).1
        exact hmono _ _ (by omega) (by omega)
  -- number of fibers
  have himage : ((range N).image key).card ≤ (key (N - 1) - key 0 + 1).toNat := by
    calc ((range N).image key).card ≤ (Finset.Icc (key 0) (key (N - 1))).card := by
          apply Finset.card_le_card
          intro j hj
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hj
          rw [Finset.mem_range] at hm
          exact Finset.mem_Icc.2 ⟨hkey_mono 0 m (Nat.zero_le _) (by omega),
            hkey_mono m (N - 1) (by omega) (by omega)⟩
      _ = _ := by rw [Int.card_Icc]; congr 1; ring
  have hspan : ((key (N - 1) - key 0 + 1 : ℤ) : ℝ) ≤ A * lam * N + 2 := by
    have hu := fd_growth_upper g N hup 0 (N - 1) (by omega)
    rw [zero_add] at hu
    have f1 := Int.floor_le (Δ (N - 1) + δ)
    have f2 := Int.lt_floor_add_one (Δ 0 + δ)
    have : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have : 0 ≤ A * lam := by positivity
    push_cast
    simp only [hkey] at f1 f2 ⊢
    nlinarith
  have hcardR : (((range N).image key).card : ℝ) ≤ A * lam * N + 2 := by
    have hnn : 0 ≤ key (N - 1) - key 0 + 1 := by
      have := hkey_mono 0 (N - 1) (Nat.zero_le _) (by omega); omega
    calc (((range N).image key).card : ℝ) ≤ (((key (N - 1) - key 0 + 1).toNat : ℕ) : ℝ) := by
          exact_mod_cast himage
      _ = ((key (N - 1) - key 0 + 1 : ℤ) : ℝ) := by
          rw [show (((key (N - 1) - key 0 + 1).toNat : ℕ) : ℝ) =
            (((key (N - 1) - key 0 + 1).toNat : ℤ) : ℝ) by push_cast; rfl, Int.toNat_of_nonneg hnn]
      _ ≤ _ := hspan
  calc ‖∑ j ∈ (range N).image key, ∑ m ∈ (range N).filter (fun m => key m = j), ee (g m)‖
      ≤ ∑ j ∈ (range N).image key, (2 / lam * δ + 1 + 2 / δ) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hfiber)
    _ = ((range N).image key).card * (2 / lam * δ + 1 + 2 / δ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (A * lam * N + 2) * (2 / lam * δ + 1 + 2 / δ) := by
        apply mul_le_mul_of_nonneg_right hcardR; positivity
    _ ≤ 12 * (A * N * δ + 1 / δ) := by
        have hδpos : 0 < δ := hsq
        have e1 : 2 / lam * δ = 2 / δ := by rw [← hδlam]; field_simp
        have e2 : (1 : ℝ) ≤ 1 / (2 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
        rw [e1]
        have e3 : (2 / δ + 1 + 2 / δ) ≤ 5 / δ := by
          have : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδpos]; linarith
          have : 2 / δ + 1 + 2 / δ ≤ 2 / δ + 1 / δ + 2 / δ := by linarith
          linarith [show 2 / δ + 1 / δ + 2 / δ = 5 / δ by ring]
        calc (A * lam * N + 2) * (2 / δ + 1 + 2 / δ) ≤ (A * lam * N + 2) * (5 / δ) := by
              apply mul_le_mul_of_nonneg_left e3; positivity
          _ = 5 * (A * N * δ) + 10 / δ := by rw [← hδlam]; field_simp; ring
          _ ≤ 12 * (A * N * δ + 1 / δ) := by
              have : 0 ≤ A * N * δ := by positivity
              have : 0 ≤ 1 / δ := by positivity
              have e4 : 10 / δ = 10 * (1 / δ) := by ring
              rw [e4]
              linarith

end ThmA

end ThmA_VDC2

section ThmA_WVDC

/-!
# Weyl–van der Corput inequality (A-process), discrete

For `‖z m‖ ≤ 1` and `1 ≤ H ≤ N`:
`‖∑_{m<N} z m‖^2 ≤ (2N/H) (N + 2 ∑_{1≤h<H} ‖∑_{m<N-h} z (m+h) * conj (z m)‖)`.
-/

open Complex Finset

namespace ThmA

/-- Correlation `∑_{m < N - h} z (m+h) conj (z m)`. -/
noncomputable def corr (z : ℕ → ℂ) (N h : ℕ) : ℂ :=
  ∑ m ∈ range (N - h), z (m + h) * (starRingEnd ℂ) (z m)

/-- `z` placed at positions `[H, N + H)`, zero elsewhere. -/
noncomputable def pad (z : ℕ → ℂ) (N H : ℕ) : ℕ → ℂ :=
  fun k => if H ≤ k ∧ k < N + H then z (k - H) else 0

lemma pad_zero {z : ℕ → ℂ} {N H k : ℕ} (hk : ¬ (H ≤ k ∧ k < N + H)) : pad z N H k = 0 := by
  simp [pad, hk]

lemma norm_pad_le {z : ℕ → ℂ} (hz : ∀ m, ‖z m‖ ≤ 1) (N H k : ℕ) : ‖pad z N H k‖ ≤ 1 := by
  unfold pad; split_ifs
  · exact hz _
  · simp

/-- Shifted sums of the padded sequence all equal `∑ z`. -/
lemma pad_shift_sum (z : ℕ → ℂ) (N H r : ℕ) (hr : r ≤ H) :
    ∑ n ∈ range (N + H), pad z N H (n + r) = ∑ m ∈ range N, z m := by
  have e1 : ∑ n ∈ range (N + H), pad z N H (n + r) = ∑ k ∈ Ico r (r + (N + H)), pad z N H k := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    exact Finset.sum_congr rfl fun n _ => by rw [add_comm]
  have e2 : ∑ k ∈ Ico r (r + (N + H)), pad z N H k = ∑ k ∈ Ico H (H + N), pad z N H k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro k _ hk
      rw [Finset.mem_Ico] at hk
      exact pad_zero (by omega)
  rw [e1, e2, Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  simp only [pad]
  rw [if_pos (by omega)]
  congr 1
  omega

/-- Correlations of the padded sequence. -/
lemma pad_corr (z : ℕ → ℂ) (N H r r' : ℕ) (hr : r' ≤ r) (hrH : r ≤ H) :
    ∑ n ∈ range (N + H), pad z N H (n + r) * (starRingEnd ℂ) (pad z N H (n + r')) =
      corr z N (r - r') := by
  obtain ⟨h, hh⟩ : ∃ h, r - r' = h := ⟨_, rfl⟩
  rw [hh]
  have e1 : ∑ n ∈ range (N + H), pad z N H (n + r) * (starRingEnd ℂ) (pad z N H (n + r')) =
      ∑ k ∈ Ico r' (r' + (N + H)), pad z N H (k + h) * (starRingEnd ℂ) (pad z N H k) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show r' + n + h = n + r by omega, add_comm r' n]
  have e2 : ∑ k ∈ Ico r' (r' + (N + H)), pad z N H (k + h) * (starRingEnd ℂ) (pad z N H k) =
      ∑ k ∈ Ico H (H + (N - h)), pad z N H (k + h) * (starRingEnd ℂ) (pad z N H k) := by
    symm
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_Ico] at hk ⊢
      omega
    · intro k _ hk
      rw [Finset.mem_Ico] at hk
      by_cases h1 : H ≤ k ∧ k < N + H
      · rw [pad_zero (z := z) (N := N) (H := H) (k := k + h) (by omega), zero_mul]
      · rw [pad_zero h1, map_zero, mul_zero]
  rw [e1, e2, Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left, corr]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  simp only [pad]
  rw [if_pos (by omega), if_pos (by omega)]
  have e3 : H + m + h - H = m + h := by omega
  have e4 : H + m - H = m := by omega
  rw [e3, e4]

/-- Pairs at distance `h`: at most two `r'` per `r`. -/
lemma sum_dist_le (f : ℕ → ℝ) (hf : ∀ h, 0 ≤ f h) (H : ℕ) (r : ℕ) (hr : r < H) :
    ∑ r' ∈ range H, f (Nat.dist r r') ≤ f 0 + 2 * ∑ h ∈ Ico 1 H, f h := by
  rw [← Finset.sum_range_add_sum_Ico (fun r' => f (Nat.dist r r')) (show r + 1 ≤ H by omega)]
  have h1 : ∑ r' ∈ range (r + 1), f (Nat.dist r r') = ∑ h ∈ range (r + 1), f h := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 1
    unfold Nat.dist
    omega
  have h2 : ∑ r' ∈ Ico (r + 1) H, f (Nat.dist r r') = ∑ h ∈ Ico 1 (H - r), f h := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    rw [show H - r - 1 = H - (r + 1) by omega]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    unfold Nat.dist
    omega
  have h3 : ∑ h ∈ range (r + 1), f h ≤ f 0 + ∑ h ∈ Ico 1 H, f h := by
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ range r, f (i + 1) = ∑ h ∈ Ico 1 (r + 1), f h := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [add_tsub_cancel_right]
      exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
    have hsub : ∑ h ∈ Ico 1 (r + 1), f h ≤ ∑ h ∈ Ico 1 H, f h :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun h hh => by rw [Finset.mem_Ico] at hh ⊢; omega) (fun h _ _ => hf h)
    linarith
  have h4 : ∑ h ∈ Ico 1 (H - r), f h ≤ ∑ h ∈ Ico 1 H, f h :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun h hh => by rw [Finset.mem_Ico] at hh ⊢; omega) (fun h _ _ => hf h)
  rw [h1, h2]
  linarith

lemma norm_sq_eq_re (A : ℂ) : ‖A‖ ^ 2 = (A * (starRingEnd ℂ) A).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **Weyl–van der Corput inequality.** -/
theorem weyl_vdc (z : ℕ → ℂ) (hz : ∀ m, ‖z m‖ ≤ 1) (N H : ℕ) (hH : 1 ≤ H) (hHN : H ≤ N) :
    ‖∑ m ∈ range N, z m‖ ^ 2 ≤ 2 * N / H * (N + 2 * ∑ h ∈ Ico 1 H, ‖corr z N h‖) := by
  set S := ∑ m ∈ range N, z m with hS
  set b := pad z N H with hb
  set A : ℕ → ℂ := fun n => ∑ r ∈ range H, b (n + r) with hAdef
  have hHS : (H : ℂ) * S = ∑ n ∈ range (N + H), A n := by
    simp only [hAdef]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun r hr => pad_shift_sum z N H r (Finset.mem_range.1 hr).le]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Cauchy–Schwarz
  have hCS : ‖(H : ℂ) * S‖ ^ 2 ≤ (N + H) * ∑ n ∈ range (N + H), ‖A n‖ ^ 2 := by
    rw [hHS]
    calc ‖∑ n ∈ range (N + H), A n‖ ^ 2 ≤ (∑ n ∈ range (N + H), ‖A n‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (range (N + H)).card * ∑ n ∈ range (N + H), ‖A n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by rw [Finset.card_range]; push_cast; ring
  -- expand the squares
  set f : ℕ → ℝ := fun h => ‖corr z N h‖ with hf
  have hpair : ∀ r ∈ range H, ∀ r' ∈ range H,
      ‖∑ n ∈ range (N + H), b (n + r) * (starRingEnd ℂ) (b (n + r'))‖ = f (Nat.dist r r') := by
    intro r hr r' hr'
    rw [Finset.mem_range] at hr hr'
    rcases le_total r' r with hle | hle
    · rw [pad_corr z N H r r' hle hr.le]
      simp only [hf]
      congr 2
      unfold Nat.dist; omega
    · have := pad_corr z N H r' r hle hr'.le
      have e : ∑ n ∈ range (N + H), b (n + r) * (starRingEnd ℂ) (b (n + r')) =
          (starRingEnd ℂ) (∑ n ∈ range (N + H), b (n + r') * (starRingEnd ℂ) (b (n + r))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, Complex.conj_conj, mul_comm]
      rw [e, Complex.norm_conj, this]
      simp only [hf]
      congr 2
      unfold Nat.dist; omega
  have hexp : ∑ n ∈ range (N + H), ‖A n‖ ^ 2 ≤
      ∑ r ∈ range H, ∑ r' ∈ range H, f (Nat.dist r r') := by
    have e : ∑ n ∈ range (N + H), ‖A n‖ ^ 2 =
        (∑ r ∈ range H, ∑ r' ∈ range H,
          ∑ n ∈ range (N + H), b (n + r) * (starRingEnd ℂ) (b (n + r'))).re := by
      rw [Finset.sum_congr rfl fun n _ => norm_sq_eq_re (A n), ← Complex.re_sum]
      congr 1
      simp only [hAdef, map_sum, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
    rw [e]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r' hr' => hpair r hr r' hr'))
  have hf0 : f 0 ≤ N := by
    simp only [hf, corr, Nat.sub_zero, add_zero]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ range N, ‖z m * (starRingEnd ℂ) (z m)‖ ≤ ∑ m ∈ range N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, Complex.norm_conj]
          have := hz m
          nlinarith [norm_nonneg (z m)]
      _ = N := by simp
  have hfnn : ∀ h, 0 ≤ f h := fun h => norm_nonneg _
  have hrows : ∑ r ∈ range H, ∑ r' ∈ range H, f (Nat.dist r r') ≤
      H * (N + 2 * ∑ h ∈ Ico 1 H, f h) := by
    calc ∑ r ∈ range H, ∑ r' ∈ range H, f (Nat.dist r r') ≤
          ∑ r ∈ range H, (f 0 + 2 * ∑ h ∈ Ico 1 H, f h) :=
          Finset.sum_le_sum fun r hr => sum_dist_le f hfnn H r (Finset.mem_range.1 hr)
      _ = H * (f 0 + 2 * ∑ h ∈ Ico 1 H, f h) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ H * (N + 2 * ∑ h ∈ Ico 1 H, f h) := by gcongr
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hNH : (N : ℝ) + H ≤ 2 * N := by
    have : (H : ℝ) ≤ N := by exact_mod_cast hHN
    linarith
  have hT : 0 ≤ (N : ℝ) + 2 * ∑ h ∈ Ico 1 H, f h := by
    have := Finset.sum_nonneg fun h (_ : h ∈ Ico 1 H) => hfnn h
    positivity
  have key : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ (2 * N) * (H * (N + 2 * ∑ h ∈ Ico 1 H, f h)) := by
    have e : ‖(H : ℂ) * S‖ ^ 2 = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by
      rw [norm_mul, Complex.norm_natCast]; ring
    rw [← e]
    calc ‖(H : ℂ) * S‖ ^ 2 ≤ (N + H) * ∑ n ∈ range (N + H), ‖A n‖ ^ 2 := hCS
      _ ≤ (N + H) * (H * (N + 2 * ∑ h ∈ Ico 1 H, f h)) := by
          gcongr
          exact hexp.trans hrows
      _ ≤ (2 * N) * (H * (N + 2 * ∑ h ∈ Ico 1 H, f h)) := by
          gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
  nlinarith

end ThmA

end ThmA_WVDC

section ThmA_VDCq

/-!
# Discrete `q`-th difference test (van der Corput), by induction with the A-process

`αq q = 1/(2^q - 2)`, `βq q = 4/2^q`. If `λ ≤ fd^[q] g m ≤ A λ` for `m + q ≤ N`, then
`‖∑_{m<N} e(g m)‖ ≤ C (N λ^{αq q} + N^{1 - βq q} λ^{-αq q})`, with `C = C(q, A)`.
-/

open Complex Finset

namespace ThmA

noncomputable def αq (q : ℕ) : ℝ := 1 / ((2 : ℝ) ^ q - 2)
noncomputable def βq (q : ℕ) : ℝ := 4 / (2 : ℝ) ^ q

lemma two_pow_ge (q : ℕ) (hq : 2 ≤ q) : (4 : ℝ) ≤ 2 ^ q := by
  have : (2 : ℝ) ^ 2 ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  norm_num at this; linarith

lemma αq_pos (q : ℕ) (hq : 2 ≤ q) : 0 < αq q := by
  unfold αq; have := two_pow_ge q hq; apply div_pos one_pos; linarith

lemma αq_le (q : ℕ) (hq : 2 ≤ q) : αq q ≤ 1 / 2 := by
  unfold αq; have := two_pow_ge q hq
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

lemma βq_pos (q : ℕ) : 0 < βq q := by unfold βq; positivity

lemma βq_le (q : ℕ) (hq : 2 ≤ q) : βq q ≤ 1 := by
  unfold βq; have := two_pow_ge q hq
  rw [div_le_one (by positivity)]; linarith

lemma αq_two : αq 2 = 1 / 2 := by unfold αq; norm_num
lemma βq_two : βq 2 = 1 := by unfold βq; norm_num

lemma αq_succ (q : ℕ) (hq : 2 ≤ q) : αq (q + 1) = αq q / (2 * (1 + αq q)) := by
  unfold αq
  have h4 := two_pow_ge q hq
  have h1 : (2 : ℝ) ^ q - 2 ≠ 0 := by linarith
  have h2 : (2 : ℝ) ^ (q + 1) - 2 ≠ 0 := by rw [pow_succ]; linarith
  have h3 : (2 : ℝ) ^ q - 2 + 1 ≠ 0 := by linarith
  have h5 : (-1 + (2 : ℝ) ^ q) ≠ 0 := by linarith
  rw [pow_succ]
  rw [pow_succ] at h2
  have e : (-1 + (2 : ℝ) ^ q)⁻¹ * (-1 + 2 ^ q) = 1 := inv_mul_cancel₀ h5
  field_simp
  linear_combination e

lemma βq_succ (q : ℕ) : βq (q + 1) = βq q / 2 := by
  unfold βq; rw [pow_succ]; field_simp

/-! ### Iterated differences -/

lemma fd_iter_succ (g : ℕ → ℝ) (q m : ℕ) : fd^[q + 1] g m = fd^[q] g (m + 1) - fd^[q] g m := by
  rw [Function.iterate_succ_apply']; rfl

lemma fd_iter_sub (f g : ℕ → ℝ) (q : ℕ) :
    fd^[q] (fun m => f m - g m) = fun m => fd^[q] f m - fd^[q] g m := by
  induction q with
  | zero => rfl
  | succ q ih =>
    funext m
    rw [fd_iter_succ, fd_iter_succ, fd_iter_succ, ih]
    ring

lemma fd_iter_shift (g : ℕ → ℝ) (h q : ℕ) :
    fd^[q] (fun m => g (m + h)) = fun m => fd^[q] g (m + h) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    funext m
    rw [fd_iter_succ, fd_iter_succ, ih]
    simp only
    rw [show m + 1 + h = m + h + 1 by ring]

lemma fd_iter_tele (g : ℕ → ℝ) (q m h : ℕ) :
    fd^[q] g (m + h) - fd^[q] g m = ∑ i ∈ range h, fd^[q + 1] g (m + i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ← ih, fd_iter_succ, show m + (h + 1) = m + h + 1 by ring]
    ring

lemma ee_conj (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-! ### A sum of negative powers -/

lemma bernoulli_step (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    (n : ℝ) ^ (1 - α) + (1 - α) * ((n : ℝ) + 1) ^ (-α) ≤ ((n : ℝ) + 1) ^ (1 - α) := by
  set x : ℝ := (n : ℝ) + 1 with hx
  have hxpos : 0 < x := by positivity
  have hb := rpow_one_add_le_one_add_mul_self (s := -1 / x) (p := 1 - α)
    (by rw [neg_div, neg_le_neg_iff, div_le_one hxpos]; simp [hx]) (by linarith) (by linarith)
  have hn : (n : ℝ) = x * (1 + -1 / x) := by field_simp; ring
  have hm : (n : ℝ) ^ (1 - α) = x ^ (1 - α) * (1 + -1 / x) ^ (1 - α) := by
    rw [hn, Real.mul_rpow hxpos.le (by rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hxpos]; simp [hx])]
  have hr : x ^ (1 - α) / x = x ^ (-α) := by
    rw [← Real.rpow_sub_one hxpos.ne']; congr 1; ring
  have hxr : 0 ≤ x ^ (1 - α) := Real.rpow_nonneg hxpos.le _
  rw [hm]
  calc x ^ (1 - α) * (1 + -1 / x) ^ (1 - α) + (1 - α) * x ^ (-α)
      ≤ x ^ (1 - α) * (1 + (1 - α) * (-1 / x)) + (1 - α) * x ^ (-α) := by gcongr
    _ = x ^ (1 - α) - (1 - α) * (x ^ (1 - α) / x) + (1 - α) * x ^ (-α) := by ring
    _ = x ^ (1 - α) := by rw [hr]; ring

lemma sum_rpow_neg (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-α) ≤ (n : ℝ) ^ (1 - α) / (1 - α) := by
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hb := bernoulli_step α h0 h1 n
    have h1α : 0 < 1 - α := by linarith
    push_cast
    rw [le_div_iff₀ h1α]
    rw [le_div_iff₀ h1α] at ih
    nlinarith

lemma sum_Ico_rpow_neg (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (H : ℕ) :
    ∑ h ∈ Ico 1 H, (h : ℝ) ^ (-α) ≤ (H : ℝ) ^ (1 - α) / (1 - α) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have e : ∑ k ∈ range (H - 1), ((1 + k : ℕ) : ℝ) ^ (-α) = ∑ k ∈ range (H - 1), ((k : ℝ) + 1) ^ (-α) :=
    Finset.sum_congr rfl fun k _ => by push_cast; ring_nf
  rw [e]
  refine (sum_rpow_neg α h0 h1 (H - 1)).trans ?_
  gcongr
  omega

/-! ### The induction -/

lemma vdcq_two (A : ℝ) (hA : 1 ≤ A) (g : ℕ → ℝ) (N : ℕ) (lam : ℝ) (hlam : 0 < lam)
    (h : ∀ m, m + 2 ≤ N → lam ≤ fd^[2] g m ∧ fd^[2] g m ≤ A * lam) :
    ‖∑ m ∈ range N, ee (g m)‖ ≤
      12 * A * ((N : ℝ) * lam ^ (αq 2) + (N : ℝ) ^ (1 - βq 2) * lam ^ (-(αq 2))) := by
  have key := vdc2 g N hlam hA h
  rw [αq_two, βq_two, sub_self, Real.rpow_zero, one_mul]
  have hs : Real.sqrt lam = lam ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow lam
  have hs' : 1 / Real.sqrt lam = lam ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_neg hlam.le, hs, one_div]
  rw [hs', hs] at key
  have h1 : 0 ≤ (N : ℝ) * lam ^ (1 / 2 : ℝ) := by positivity
  have h2 : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := by positivity
  have h3 : A * N * lam ^ (1 / 2 : ℝ) = A * ((N : ℝ) * lam ^ (1 / 2 : ℝ)) := by ring
  rw [h3] at key
  nlinarith

/-- **Discrete `q`-th difference test.** -/
theorem vdcq (q : ℕ) (hq : 2 ≤ q) : ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (g : ℕ → ℝ) (N : ℕ) (lam : ℝ), 0 < lam →
      (∀ m, m + q ≤ N → lam ≤ fd^[q] g m ∧ fd^[q] g m ≤ A * lam) →
      ‖∑ m ∈ range N, ee (g m)‖ ≤
        C * ((N : ℝ) * lam ^ (αq q) + (N : ℝ) ^ (1 - βq q) * lam ^ (-(αq q))) := by
  induction q, hq using Nat.le_induction with
  | base =>
    intro A hA
    exact ⟨12 * A, by linarith, fun g N lam hlam h => vdcq_two A hA g N lam hlam h⟩
  | succ q hq ih =>
    intro A hA
    obtain ⟨C₀, hC₀, hC⟩ := ih A hA
    refine ⟨8 * (1 + C₀), by linarith, fun g N lam hlam hg => ?_⟩
    have hα0 : 0 < αq q := αq_pos q hq
    have hα2 : αq q ≤ 1 / 2 := αq_le q hq
    have hβ0 : 0 < βq q := βq_pos q
    have hβ1 : βq q ≤ 1 := βq_le q hq
    rw [αq_succ q hq, βq_succ q]
    set α := αq q with hαdef
    set β := βq q with hβdef
    set c := α / (1 + α) with hc
    have hc0 : 0 < c := by positivity
    have ha' : α / (2 * (1 + α)) = c / 2 := by rw [hc]; field_simp
    rw [ha']
    set S := ∑ m ∈ range N, ee (g m) with hS
    set u := (N : ℝ) * lam ^ (c / 2) with hu
    set v := (N : ℝ) ^ (1 - β / 2) * lam ^ (-(c / 2)) with hv
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    have htriv : ‖S‖ ≤ N := by
      have := norm_sum_ee_le (range N) g; simpa using this
    have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rcases le_or_gt 1 lam with hl1 | hl1
    · -- `λ ≥ 1`: trivial
      have : (N : ℝ) ≤ u := by
        have : 1 ≤ lam ^ (c / 2) := Real.one_le_rpow hl1 (by positivity)
        exact le_mul_of_one_le_right hNn this
      have : u + v ≤ 8 * (1 + C₀) * (u + v) := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    set w := lam ^ c with hw
    have hwpos : 0 < w := Real.rpow_pos_of_pos hlam _
    set X := lam ^ (-c) with hX
    have hXw : X = w⁻¹ := by rw [hX, Real.rpow_neg hlam.le]
    have hX1 : 1 ≤ X := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hl1.le (by linarith)
    rcases lt_or_ge (N : ℝ) X with hNX | hNX
    · -- `X > N`: trivial again
      rcases Nat.eq_zero_or_pos N with hN0 | hNpos
      · have : S = 0 := by rw [hS, hN0]; simp
        rw [this, norm_zero]; positivity
      have hNpos' : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hlv : (N : ℝ) ^ (1 / 2 : ℝ) ≤ lam ^ (-(c / 2)) := by
        have e : lam ^ (-(c / 2)) = X ^ (1 / 2 : ℝ) := by
          rw [hX, ← Real.rpow_mul hlam.le]; congr 1; ring
        rw [e]; exact Real.rpow_le_rpow hNn hNX.le (by norm_num)
      have hNβ : (N : ℝ) ^ (β / 2) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le (show (1 : ℝ) ≤ N by exact_mod_cast hNpos) with h1 | h1
        · rw [← h1]; simp
        · exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
      have hvN : (N : ℝ) ≤ v := by
        have e : (N : ℝ) = (N : ℝ) ^ (1 - β / 2) * (N : ℝ) ^ (β / 2) := by
          rw [← Real.rpow_add hNpos']; simp
        calc (N : ℝ) = (N : ℝ) ^ (1 - β / 2) * (N : ℝ) ^ (β / 2) := e
          _ ≤ (N : ℝ) ^ (1 - β / 2) * lam ^ (-(c / 2)) := by
              gcongr; exact hNβ.trans hlv
      have : u + v ≤ 8 * (1 + C₀) * (u + v) := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    -- main case: `1 ≤ X ≤ N`
    set H := ⌊X⌋₊ with hH
    have hH1 : 1 ≤ H := Nat.le_floor (by simpa using hX1)
    have hHX : (H : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hHN : H ≤ N := by exact_mod_cast hHX.trans hNX
    have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    have hHpos : (0 : ℝ) < H := by linarith
    have hXH : X ≤ 2 * H := by
      have := Nat.lt_floor_add_one X
      linarith
    have hNpos' : (0 : ℝ) < N := by
      have : (H : ℝ) ≤ N := by exact_mod_cast hHN
      linarith
    -- the A-process
    have hW := weyl_vdc (fun m => ee (g m)) (fun m => (norm_ee _).le) N H hH1 hHN
    -- the differenced sums
    set P := ((H : ℝ) * lam) ^ α with hP
    set Q := ((H : ℝ) * lam) ^ (-α) with hQ
    have hcorr : ∀ h ∈ Ico 1 H, ‖corr (fun m => ee (g m)) N h‖ ≤
        C₀ * ((N : ℝ) * ((h : ℝ) * lam) ^ α + (N : ℝ) ^ (1 - β) * ((h : ℝ) * lam) ^ (-α)) := by
      intro h hh
      rw [Finset.mem_Ico] at hh
      set gh : ℕ → ℝ := fun m => g (m + h) - g m with hgh
      have hdiff : ∀ m, m + q ≤ N - h →
          (h : ℝ) * lam ≤ fd^[q] gh m ∧ fd^[q] gh m ≤ A * ((h : ℝ) * lam) := by
        intro m hm
        have e : fd^[q] gh m = ∑ i ∈ range h, fd^[q + 1] g (m + i) := by
          rw [hgh, fd_iter_sub (fun m => g (m + h)) g q, fd_iter_shift]
          exact fd_iter_tele g q m h
        rw [e]
        have hb : ∀ i ∈ range h, lam ≤ fd^[q + 1] g (m + i) ∧ fd^[q + 1] g (m + i) ≤ A * lam := by
          intro i hi
          rw [Finset.mem_range] at hi
          exact hg (m + i) (by omega)
        constructor
        · have := Finset.card_nsmul_le_sum (range h) (fun i => fd^[q + 1] g (m + i)) lam
            (fun i hi => (hb i hi).1)
          rw [Finset.card_range, nsmul_eq_mul] at this
          linarith
        · have := Finset.sum_le_card_nsmul (range h) (fun i => fd^[q + 1] g (m + i)) (A * lam)
            (fun i hi => (hb i hi).2)
          rw [Finset.card_range, nsmul_eq_mul] at this
          linarith
      have hhpos : (0 : ℝ) < (h : ℝ) * lam := by
        have : (1 : ℝ) ≤ h := by exact_mod_cast hh.1
        positivity
      have key := hC gh (N - h) ((h : ℝ) * lam) hhpos hdiff
      have e2 : corr (fun m => ee (g m)) N h = ∑ m ∈ range (N - h), ee (gh m) := by
        simp only [corr, hgh]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [ee_conj, ← ee_add]
        congr 1
      rw [e2]
      refine key.trans ?_
      have hNh : ((N - h : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N h
      have p1 : ((N - h : ℕ) : ℝ) ^ (1 - β) ≤ (N : ℝ) ^ (1 - β) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hNh (by linarith)
      have x0 : 0 ≤ ((h : ℝ) * lam) ^ α := by positivity
      have y0 : 0 ≤ ((h : ℝ) * lam) ^ (-α) := by positivity
      have := mul_le_mul_of_nonneg_right hNh x0
      have := mul_le_mul_of_nonneg_right p1 y0
      have hC0 : 0 ≤ C₀ := by linarith
      gcongr
    -- summing over `h`
    have hsumP : ∑ h ∈ Ico 1 H, ((h : ℝ) * lam) ^ α ≤ H * P := by
      calc ∑ h ∈ Ico 1 H, ((h : ℝ) * lam) ^ α ≤ ∑ h ∈ Ico 1 H, P := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [Finset.mem_Ico] at hh
            have : (h : ℝ) ≤ H := by exact_mod_cast hh.2.le
            exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right this hlam.le) hα0.le
        _ = (H - 1 : ℕ) * P := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ H * P := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le H 1) (by positivity)
    have hsumQ : ∑ h ∈ Ico 1 H, ((h : ℝ) * lam) ^ (-α) ≤ 2 * Q * H := by
      have e : ∀ h ∈ Ico 1 H, ((h : ℝ) * lam) ^ (-α) = (h : ℝ) ^ (-α) * lam ^ (-α) := by
        intro h _; rw [Real.mul_rpow (Nat.cast_nonneg _) hlam.le]
      rw [Finset.sum_congr rfl e, ← Finset.sum_mul]
      have hs := sum_Ico_rpow_neg α hα0.le (by linarith) H
      have hQH : Q * H = (H : ℝ) ^ (1 - α) * lam ^ (-α) := by
        rw [hQ, Real.mul_rpow hHpos.le hlam.le]
        rw [show (1 - α) = -α + 1 by ring, Real.rpow_add_one hHpos.ne']
        ring
      have h2 : (H : ℝ) ^ (1 - α) / (1 - α) ≤ 2 * (H : ℝ) ^ (1 - α) := by
        rw [div_le_iff₀ (by linarith)]
        have h0 : 0 ≤ (H : ℝ) ^ (1 - α) := by positivity
        have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - α) by linarith) h0
        linarith
      have hl0 : 0 ≤ lam ^ (-α) := by positivity
      calc (∑ h ∈ Ico 1 H, (h : ℝ) ^ (-α)) * lam ^ (-α) ≤ (2 * (H : ℝ) ^ (1 - α)) * lam ^ (-α) := by
            gcongr; exact hs.trans h2
        _ = 2 * Q * H := by rw [mul_assoc 2 Q, hQH]; ring
    have hsumC : ∑ h ∈ Ico 1 H, ‖corr (fun m => ee (g m)) N h‖ ≤
        C₀ * ((N : ℝ) * (H * P) + (N : ℝ) ^ (1 - β) * (2 * Q * H)) := by
      calc ∑ h ∈ Ico 1 H, ‖corr (fun m => ee (g m)) N h‖
          ≤ ∑ h ∈ Ico 1 H, C₀ * ((N : ℝ) * ((h : ℝ) * lam) ^ α +
              (N : ℝ) ^ (1 - β) * ((h : ℝ) * lam) ^ (-α)) := Finset.sum_le_sum hcorr
        _ = C₀ * ((N : ℝ) * ∑ h ∈ Ico 1 H, ((h : ℝ) * lam) ^ α +
              (N : ℝ) ^ (1 - β) * ∑ h ∈ Ico 1 H, ((h : ℝ) * lam) ^ (-α)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ C₀ * ((N : ℝ) * (H * P) + (N : ℝ) ^ (1 - β) * (2 * Q * H)) := by
            have : (0 : ℝ) ≤ (N : ℝ) ^ (1 - β) := by positivity
            gcongr
    -- estimates for `P`, `Q`, `1/H` in terms of `w`
    have hXlam : (X * lam) ^ α = w := by
      rw [hX, hw, ← Real.rpow_add_one hlam.ne', ← Real.rpow_mul hlam.le]
      congr 1; rw [hc]; field_simp; ring
    have hP' : P ≤ w := by
      rw [hP, ← hXlam]
      exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hHX hlam.le) hα0.le
    have hQ' : Q ≤ 2 * w⁻¹ := by
      have h1 : X * lam / 2 ≤ (H : ℝ) * lam := by
        have := mul_le_mul_of_nonneg_right hXH hlam.le
        linarith
      have h2 : Q ≤ (X * lam / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      have h3 : (X * lam / 2) ^ (-α) = (2 : ℝ) ^ α * w⁻¹ := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), Real.rpow_neg (by positivity),
          hXlam, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
        ring
      have h4 : (2 : ℝ) ^ α ≤ 2 := by
        calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have hw0 : 0 ≤ w⁻¹ := by positivity
      calc Q ≤ (X * lam / 2) ^ (-α) := h2
        _ = (2 : ℝ) ^ α * w⁻¹ := h3
        _ ≤ 2 * w⁻¹ := mul_le_mul_of_nonneg_right h4 hw0
    have hinvH : (1 : ℝ) / H ≤ 2 * w := by
      rw [div_le_iff₀ hHpos]
      have h1 : X * w = 1 := by rw [hXw]; field_simp
      have := mul_le_mul_of_nonneg_right hXH hwpos.le
      linarith
    -- identities for `u²`, `v²`
    have hu2 : u ^ 2 = (N : ℝ) ^ 2 * w := by
      rw [hu, mul_pow, ← Real.rpow_natCast (lam ^ (c / 2)), ← Real.rpow_mul hlam.le]
      congr 2; push_cast; ring
    have hNβ : (N : ℝ) * (N : ℝ) ^ (1 - β) = ((N : ℝ) ^ (1 - β / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - β / 2)), ← Real.rpow_mul hNn,
        show (1 - β / 2) * ((2 : ℕ) : ℝ) = 1 + (1 - β) by push_cast; ring,
        Real.rpow_add hNpos', Real.rpow_one]
    have hv2 : v ^ 2 = (N : ℝ) * (N : ℝ) ^ (1 - β) * w⁻¹ := by
      rw [hv, mul_pow, hNβ, ← Real.rpow_natCast (lam ^ (-(c / 2))), ← Real.rpow_mul hlam.le,
        hw, ← Real.rpow_neg hlam.le]
      congr 2; push_cast; ring
    -- the final chain
    have hN2 : (N : ℝ) * (N : ℝ) ^ (1 - β) ≥ 0 := by positivity
    have hsq : ‖S‖ ^ 2 ≤ (4 + 4 * C₀) * u ^ 2 + 16 * C₀ * v ^ 2 := by
      have hT := hsumC
      have hS2 : ‖S‖ ^ 2 ≤ 2 * N / H * (N + 2 * (C₀ * ((N : ℝ) * (H * P) +
          (N : ℝ) ^ (1 - β) * (2 * Q * H)))) := by
        refine hW.trans ?_
        gcongr
      have e : 2 * N / H * ((N : ℝ) + 2 * (C₀ * ((N : ℝ) * (H * P) + (N : ℝ) ^ (1 - β) * (2 * Q * H)))) =
          2 * (N : ℝ) ^ 2 * (1 / H) + 4 * C₀ * (N : ℝ) ^ 2 * P + 8 * C₀ * ((N : ℝ) * (N : ℝ) ^ (1 - β)) * Q := by
        field_simp; ring
      rw [e] at hS2
      rw [hu2, hv2]
      have hC0 : 0 ≤ C₀ := by linarith
      have hN2' : 0 ≤ (N : ℝ) ^ 2 := by positivity
      calc ‖S‖ ^ 2 ≤ 2 * (N : ℝ) ^ 2 * (1 / H) + 4 * C₀ * (N : ℝ) ^ 2 * P +
            8 * C₀ * ((N : ℝ) * (N : ℝ) ^ (1 - β)) * Q := hS2
        _ ≤ 2 * (N : ℝ) ^ 2 * (2 * w) + 4 * C₀ * (N : ℝ) ^ 2 * w +
            8 * C₀ * ((N : ℝ) * (N : ℝ) ^ (1 - β)) * (2 * w⁻¹) := by gcongr
        _ = (4 + 4 * C₀) * ((N : ℝ) ^ 2 * w) + 16 * C₀ * ((N : ℝ) * (N : ℝ) ^ (1 - β) * w⁻¹) := by ring
    have h1C : (1 : ℝ) + C₀ ≤ (1 + C₀) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
    have hC1 : (4 + 4 * C₀) ≤ (8 * (1 + C₀)) ^ 2 := by
      rw [mul_pow]; norm_num; linarith
    have hC2 : 16 * C₀ ≤ (8 * (1 + C₀)) ^ 2 := by
      rw [mul_pow]; norm_num; linarith
    have hfin : ‖S‖ ^ 2 ≤ (8 * (1 + C₀) * (u + v)) ^ 2 := by
      have : (4 + 4 * C₀) * u ^ 2 + 16 * C₀ * v ^ 2 ≤ (8 * (1 + C₀)) ^ 2 * (u ^ 2 + v ^ 2) := by
        have := mul_le_mul_of_nonneg_right hC1 (sq_nonneg u)
        have := mul_le_mul_of_nonneg_right hC2 (sq_nonneg v)
        linarith
      have : u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by
        have := mul_nonneg hu0 hv0
        have e : (u + v) ^ 2 = u ^ 2 + 2 * (u * v) + v ^ 2 := by ring
        linarith
      calc ‖S‖ ^ 2 ≤ (8 * (1 + C₀)) ^ 2 * (u ^ 2 + v ^ 2) := by linarith
        _ ≤ (8 * (1 + C₀)) ^ 2 * (u + v) ^ 2 := by gcongr
        _ = _ := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hfin

end ThmA

end ThmA_VDCq

section ThmA_Fejer

open Complex Finset
open scoped BigOperators

namespace ThmA

/-!
  Fejer minorant for [1-s,1), by a finite grid of translates.
  Intended toolchain: leanprover/lean4:v4.33.1, Mathlib v4.33.1.
  This source is a proof candidate, not a compiler-checked artifact.
  CHECK marks calls whose exact elaboration must be checked on that toolchain.
  No derivative test, Vaaler or Erdős–Turán theorem is used.

  We use the pair-count version of the Fejer coefficients, rather than
  explicitly evaluating the count as L - |h|.  It gives exactly the same
  kernel, and its nonnegativity, upper bound and value at zero suffice.
-/

@[simp] private lemma ee_zero : ee 0 = 1 := by simp [ee]

noncomputable section

private def dirichlet (L : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range L, ee ((j : ℝ) * x)

private def kernel (L : ℕ) (x : ℝ) : ℝ :=
  ‖dirichlet L x‖ ^ 2 / (L : ℝ)

private def distZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

private lemma dirichlet_mul (L : ℕ) (x : ℝ) :
    (1 - ee x) * dirichlet L x = 1 - ee ((L : ℝ) * x) := by
  induction L with
  | zero => simp [dirichlet]
  | succ L ih =>
    have hd : dirichlet (L + 1) x = dirichlet L x + ee ((L : ℝ) * x) := by
      simp [dirichlet, Finset.sum_range_succ]
    have he : ee (((L + 1 : ℕ) : ℝ) * x) = ee ((L : ℝ) * x) * ee x := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ee_add]
    rw [hd, mul_add, ih, he]
    ring

private lemma norm_dirichlet_le (L : ℕ) (x : ℝ) : ‖dirichlet L x‖ ≤ (L : ℝ) := by
  calc
    ‖dirichlet L x‖ ≤ ∑ j ∈ range L, ‖ee ((j : ℝ) * x)‖ := by
      unfold dirichlet
      exact norm_sum_le _ _ -- CHECK
    _ = (L : ℝ) := by simp [norm_ee]

/-- The chord lower bound, including the integer case. -/
private lemma chord_bound (x : ℝ) : 4 * distZ x ≤ ‖1 - ee x‖ := by
  let y : ℝ := x - (round x : ℝ)
  have hy : |y| ≤ (1 : ℝ) / 2 := by
    exact abs_sub_round x
  have he : ee x = ee y := by
    calc
      ee x = ee (y + (round x : ℝ)) := by congr 1; dsimp [y]; ring
      _ = ee y * ee (round x : ℝ) := ee_add _ _
      _ = ee y := by rw [ee_int, mul_one]
  have harg : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
  have hsin : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    calc
      2 * |y| = 2 / Real.pi * |Real.pi * y| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero] <;> ring
      _ ≤ |Real.sin (Real.pi * y)| := Real.mul_abs_le_abs_sin harg
  have hsq : ‖1 - ee y‖ ^ 2 = 4 * Real.sin (Real.pi * y) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      ee, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring]
    have htrig := Real.sin_sq_add_cos_sq (2 * (Real.pi * y))
    have hcos := Real.cos_two_mul_eq_one_sub (Real.pi * y)
    nlinarith
  have hsquare : |Real.sin (Real.pi * y)| ^ 2 = Real.sin (Real.pi * y) ^ 2 := by
    exact sq_abs _ -- CHECK
  have hsin2 : (2 * |y|) ^ 2 ≤ |Real.sin (Real.pi * y)| ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hsin)
      (show 0 ≤ |Real.sin (Real.pi * y)| + 2 * |y| by positivity)
    nlinarith
  rw [he]
  change 4 * |y| ≤ ‖1 - ee y‖
  by_contra! hbad
  have hm := mul_pos (sub_pos.mpr hbad)
    (show 0 < 4 * |y| + ‖1 - ee y‖ by
      have hn := norm_nonneg (1 - ee y)
      linarith)
  nlinarith

/-- The geometric sum estimate requires positive distance to the integers. -/
private lemma geometric_norm_le (L : ℕ) (x : ℝ) (hx : 0 < distZ x) :
    ‖dirichlet L x‖ ≤ 1 / (2 * distZ x) := by
  have hprod : ‖1 - ee x‖ * ‖dirichlet L x‖ = ‖1 - ee ((L : ℝ) * x)‖ := by
    rw [← norm_mul, dirichlet_mul]
  have hnum : ‖1 - ee ((L : ℝ) * x)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖ee ((L : ℝ) * x)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_ee, norm_one]; norm_num
  have hm := mul_le_mul_of_nonneg_right (chord_bound x) (norm_nonneg (dirichlet L x))
  apply (le_div_iff₀ (show 0 < 2 * distZ x by positivity)).2
  nlinarith

private lemma kernel_nonneg (L : ℕ) (x : ℝ) : 0 ≤ kernel L x := by
  unfold kernel
  positivity

private lemma kernel_le (L : ℕ) (hL : 0 < L) (x : ℝ) : kernel L x ≤ (L : ℝ) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hn := norm_dirichlet_le L x
  have hm := mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ (L : ℝ) + ‖dirichlet L x‖ by positivity)
  unfold kernel
  apply (div_le_iff₀ hl).2
  nlinarith

private lemma kernel_tail (L : ℕ) (hL : 0 < L) (x : ℝ) (hx : 0 < distZ x) :
    kernel L x ≤ 1 / (4 * (L : ℝ) * distZ x ^ 2) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hn := geometric_norm_le L x hx
  have hm := mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ 1 / (2 * distZ x) + ‖dirichlet L x‖ by positivity)
  have hsq : ‖dirichlet L x‖ ^ 2 ≤ (1 / (2 * distZ x)) ^ 2 := by nlinarith
  calc
    kernel L x ≤ (1 / (2 * distZ x)) ^ 2 / (L : ℝ) := by
      exact div_le_div_of_nonneg_right hsq hl.le
    _ = 1 / (4 * (L : ℝ) * distZ x ^ 2) := by
      field_simp [hl.ne', hx.ne'] <;> ring

/-! Fourier expansion by the count of pairs with fixed difference. -/

private def freqs (L : ℕ) : Finset ℤ :=
  Icc (-((L - 1 : ℕ) : ℤ)) ((L - 1 : ℕ) : ℤ)

private lemma zero_mem_freqs (L : ℕ) : (0 : ℤ) ∈ freqs L := by
  simp [freqs]

private def pairCount (L : ℕ) (h : ℤ) : ℝ :=
  ∑ i ∈ range L, ∑ j ∈ range L, if (i : ℤ) - (j : ℤ) = h then 1 else 0

private lemma pairCount_nonneg (L : ℕ) (h : ℤ) : 0 ≤ pairCount L h := by
  unfold pairCount
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> norm_num

private lemma innerCount_le (L i : ℕ) (h : ℤ) :
    (∑ j ∈ range L, if (i : ℤ) - (j : ℤ) = h then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases hex : ∃ j ∈ range L, (i : ℤ) - (j : ℤ) = h
  · obtain ⟨j, hj, hjh⟩ := hex
    rw [Finset.sum_eq_single j]
    · simp [hjh]
    · intro l hl hlj
      have hne : (i : ℤ) - (l : ℤ) ≠ h := by
        intro hh
        apply hlj
        omega
      simp [hne]
    · intro hnot
      exact (hnot hj).elim
  · have hh : ∀ j ∈ range L, (i : ℤ) - (j : ℤ) ≠ h := by
      intro j hj he
      exact hex ⟨j, hj, he⟩
    calc
      _ = ∑ j ∈ range L, (0 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [hh j hj]
      _ ≤ 1 := by simp

private lemma pairCount_le (L : ℕ) (h : ℤ) : pairCount L h ≤ (L : ℝ) := by
  calc
    pairCount L h ≤ ∑ i ∈ range L, (1 : ℝ) := by
      exact Finset.sum_le_sum (fun i _ => innerCount_le L i h)
    _ = (L : ℝ) := by simp

private lemma pairCount_zero (L : ℕ) : pairCount L 0 = (L : ℝ) := by
  classical
  unfold pairCount
  calc
    _ = ∑ i ∈ range L, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        have hn : (i : ℤ) - (j : ℤ) ≠ 0 := by omega
        simp [hn]
      · intro hn
        exact (hn hi).elim
    _ = _ := by simp

private def weight (L : ℕ) (h : ℤ) : ℝ := pairCount L h / (L : ℝ)

private lemma weight_nonneg (L : ℕ) (h : ℤ) : 0 ≤ weight L h :=
  div_nonneg (pairCount_nonneg L h) (by positivity)

private lemma weight_le_one (L : ℕ) (hL : 0 < L) (h : ℤ) : weight L h ≤ 1 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  unfold weight
  apply (div_le_iff₀ hl).2
  simpa using pairCount_le L h

private lemma weight_zero (L : ℕ) (hL : 0 < L) : weight L 0 = 1 := by
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  simp [weight, pairCount_zero, hl]

private lemma dirichlet_square (L : ℕ) (x : ℝ) :
    ((‖dirichlet L x‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ range L, ∑ j ∈ range L, ee ((((i : ℤ) - (j : ℤ) : ℤ) : ℝ) * x) := by
  calc
    _ = dirichlet L x * (starRingEnd ℂ) (dirichlet L x) := by
      rw [Complex.sq_norm, Complex.mul_conj]
    _ = _ := by
      unfold dirichlet
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [ee_conj, ← ee_add]
      congr 1
      push_cast
      ring

private lemma pairCount_fourier (L : ℕ) (x : ℝ) :
    (∑ h ∈ freqs L, (pairCount L h : ℂ) * ee ((h : ℝ) * x)) =
      ((‖dirichlet L x‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [dirichlet_square]
  calc
    _ = ∑ h ∈ freqs L, ∑ i ∈ range L, ∑ j ∈ range L,
        if (i : ℤ) - (j : ℤ) = h then ee ((h : ℝ) * x) else 0 := by
      apply Finset.sum_congr rfl
      intro h hh
      simp only [pairCount, Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      split_ifs <;> simp
    _ = ∑ i ∈ range L, ∑ j ∈ range L, ∑ h ∈ freqs L,
        if (i : ℤ) - (j : ℤ) = h then ee ((h : ℝ) * x) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hd : (i : ℤ) - (j : ℤ) ∈ freqs L := by
        simp only [freqs, Finset.mem_Icc]
        omega
      rw [Finset.sum_eq_single ((i : ℤ) - (j : ℤ))]
      · simp
      · intro h hh hn
        have hne : (i : ℤ) - (j : ℤ) ≠ h := Ne.symm hn
        simp [hne]
      · intro hn
        exact (hn hd).elim

/-- Fourier formula for the Fejer kernel, with the equivalent pair-count weights. -/
private lemma fejer_fourier (L : ℕ) (x : ℝ) :
    (∑ h ∈ freqs L, (weight L h : ℂ) * ee ((h : ℝ) * x)) = (kernel L x : ℂ) := by
  calc
    _ = (∑ h ∈ freqs L, (pairCount L h : ℂ) * ee ((h : ℝ) * x)) / (L : ℂ) := by
      rw [Finset.sum_div] -- CHECK
      apply Finset.sum_congr rfl
      intro h hh
      simp only [weight, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    _ = _ := by rw [pairCount_fourier]; simp [kernel]

/-! Translates and the exact full-grid partition of unity. -/

private def rawCoeff (L B : ℕ) (z : ℕ → ℝ) (h : ℤ) : ℂ :=
  ((weight L h / (L : ℝ) : ℝ) : ℂ) *
    ∑ j ∈ range B, ee (-(h : ℝ) * z j)

private def average (L B : ℕ) (z : ℕ → ℝ) (u : ℝ) : ℝ :=
  (∑ j ∈ range B, kernel L (u - z j)) / (L : ℝ)

private lemma rawCoeff_zero (L B : ℕ) (hL : 0 < L) (z : ℕ → ℝ) :
    rawCoeff L B z 0 = (((B : ℝ) / (L : ℝ) : ℝ) : ℂ) := by
  simp [rawCoeff, weight_zero L hL, div_eq_mul_inv, mul_comm]

private lemma rawCoeff_bound (L B : ℕ) (hL : 0 < L) (z : ℕ → ℝ) (h : ℤ) :
    ‖rawCoeff L B z h‖ ≤ (B : ℝ) / (L : ℝ) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hn : ‖∑ j ∈ range B, ee (-(h : ℝ) * z j)‖ ≤ (B : ℝ) := by
    calc
      _ ≤ ∑ j ∈ range B, ‖ee (-(h : ℝ) * z j)‖ := norm_sum_le _ _ -- CHECK
      _ = _ := by simp [norm_ee]
  rw [rawCoeff, norm_mul, Complex.norm_of_nonneg (div_nonneg (weight_nonneg L h) hl.le)]
  calc
    _ ≤ (1 / (L : ℝ)) * (B : ℝ) := by
      apply mul_le_mul (div_le_div_of_nonneg_right (weight_le_one L hL h) hl.le) hn
      · exact norm_nonneg _
      · positivity
    _ = _ := by ring

private lemma raw_expansion (L B : ℕ) (z : ℕ → ℝ) (u : ℝ) :
    (∑ h ∈ freqs L, rawCoeff L B z h * ee ((h : ℝ) * u)) =
      (average L B z u : ℂ) := by
  calc
    _ = ∑ h ∈ freqs L, ∑ j ∈ range B,
        (weight L h : ℂ) * ee ((h : ℝ) * (u - z j)) / (L : ℂ) := by
      apply Finset.sum_congr rfl
      intro h hh
      simp only [rawCoeff, Complex.ofReal_div, Complex.ofReal_natCast,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [show (h : ℝ) * (u - z j) = -(h : ℝ) * z j + (h : ℝ) * u by ring,
        ee_add]
      ring
    _ = ∑ j ∈ range B, ∑ h ∈ freqs L,
        (weight L h : ℂ) * ee ((h : ℝ) * (u - z j)) / (L : ℂ) := Finset.sum_comm
    _ = ∑ j ∈ range B, (kernel L (u - z j) : ℂ) / (L : ℂ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← Finset.sum_div, fejer_fourier] -- CHECK
    _ = _ := by rw [← Finset.sum_div]; simp [average]

private lemma ee_ne_one_of_small (x : ℝ) (hx : |x| < 1) (hx0 : x ≠ 0) : ee x ≠ 1 := by
  intro he
  have hc := chord_bound x
  rw [he, sub_self, norm_zero] at hc
  have hd : distZ x = 0 := by
    have hn : 0 ≤ distZ x := abs_nonneg _
    linarith
  have hxr : x = (round x : ℝ) := by
    change |x - (round x : ℝ)| = 0 at hd
    exact sub_eq_zero.mp (abs_eq_zero.mp hd)
  have hh : |(round x : ℝ)| < 1 := by rw [← hxr]; exact hx
  have hh' := abs_lt.mp hh
  have ha : (-1 : ℤ) < round x := by exact_mod_cast hh'.1
  have hb : round x < (1 : ℤ) := by exact_mod_cast hh'.2
  have hz : round x = 0 := by omega
  apply hx0
  simpa [hz] using hxr

private lemma grid_sum_zero (L : ℕ) (hL : 0 < L) (h : ℤ)
    (hh : h ∈ freqs L) (hh0 : h ≠ 0) :
    (∑ j ∈ range L, ee (-(h : ℝ) * ((j : ℝ) / (L : ℝ)))) = 0 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  let x : ℝ := -(h : ℝ) / (L : ℝ)
  have hh' : -((L - 1 : ℕ) : ℤ) ≤ h ∧ h ≤ ((L - 1 : ℕ) : ℤ) := by
    simpa [freqs] using hh
  have hlt : h < (L : ℤ) := by omega
  have hgt : -(L : ℤ) < h := by omega
  have hrlt : (h : ℝ) < (L : ℝ) := by exact_mod_cast hlt
  have hrgt : -(L : ℝ) < (h : ℝ) := by exact_mod_cast hgt
  have hx : |x| < 1 := by
    apply abs_lt.mpr
    dsimp [x]
    constructor
    · apply (lt_div_iff₀ hl).2
      linarith
    · apply (div_lt_iff₀ hl).2
      linarith
  have hhr : (h : ℝ) ≠ 0 := by exact_mod_cast hh0
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr hhr) hl.ne'
  have hn : 1 - ee x ≠ 0 := sub_ne_zero.mpr (Ne.symm (ee_ne_one_of_small x hx hx0))
  have hxL : (L : ℝ) * x = ((-h : ℤ) : ℝ) := by
    dsimp [x]
    push_cast
    field_simp [hl.ne'] <;> ring
  have ht := dirichlet_mul L x
  rw [hxL, ee_int, sub_self] at ht
  have hd : dirichlet L x = 0 := (mul_eq_zero.mp ht).resolve_left hn
  calc
    _ = dirichlet L x := by
      unfold dirichlet
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      dsimp [x]
      ring
    _ = 0 := hd

/-- Full-grid identity: translates by 0,1/L,...,(L-1)/L sum to L. -/
private lemma full_grid (L : ℕ) (hL : 0 < L) (u : ℝ) :
    average L L (fun j => (j : ℝ) / (L : ℝ)) u = 1 := by
  classical
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have hsum : (∑ h ∈ freqs L,
      rawCoeff L L (fun j => (j : ℝ) / (L : ℝ)) h * ee ((h : ℝ) * u)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [rawCoeff_zero L L hL, hl]
    · intro h hh hh0
      unfold rawCoeff
      rw [grid_sum_zero L hL h hh hh0, mul_zero, zero_mul]
    · intro hn
      exact (hn (zero_mem_freqs L)).elim
  have he := (raw_expansion L L (fun j => (j : ℝ) / (L : ℝ)) u).symm.trans hsum
  have hre := congrArg Complex.re he
  simpa using hre

private lemma average_le_one (L B : ℕ) (hL : 0 < L) (hB : B ≤ L) (a u : ℝ) :
    average L B (fun j => a + (j : ℝ) / (L : ℝ)) u ≤ 1 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    _ = average L B (fun j => (j : ℝ) / (L : ℝ)) (u - a) := by
      unfold average
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      ring
    _ ≤ average L L (fun j => (j : ℝ) / (L : ℝ)) (u - a) := by
      unfold average
      apply div_le_div_of_nonneg_right _ hl.le
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hB) -- CHECK
      intro j hj hjnot
      exact kernel_nonneg _ _
    _ = 1 := full_grid L hL _

/-! Outside the arc, each selected translate is small. -/

private lemma distance_outside (s u z : ℝ) (hs : 0 < s)
    (hzlo : -s / 2 ≤ z) (hzhi : z ≤ -3 * s / 8)
    (hu : Int.fract u < 1 - s) : s / 4 ≤ distZ (u - z) := by
  have hf0 := Int.fract_nonneg u
  have hlo : s / 4 ≤ Int.fract u - z := by linarith
  have hhi : Int.fract u - z ≤ 1 - s / 4 := by linarith
  have hf : Int.fract (u - z) = Int.fract u - z := by
    apply Int.fract_eq_iff.mpr -- CHECK
    refine ⟨by linarith, by linarith, ⟨⌊u⌋, ?_⟩⟩
    simp only [Int.fract]
    ring
  unfold distZ
  rw [abs_sub_round_eq_min, hf]
  exact le_min hlo (by linarith)

private lemma kernel_outside (L : ℕ) (hL : 0 < L) (s u z : ℝ) (hs : 0 < s)
    (hLs : 64 ≤ (L : ℝ) * s ^ 2)
    (hzlo : -s / 2 ≤ z) (hzhi : z ≤ -3 * s / 8)
    (hu : Int.fract u < 1 - s) : kernel L (u - z) ≤ 1 / 16 := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hd := distance_outside s u z hs hzlo hzhi hu
  have hdpos : 0 < distZ (u - z) := by linarith
  have hn : s ^ 2 / 16 ≤ distZ (u - z) ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hd)
      (show 0 ≤ distZ (u - z) + s / 4 by linarith)
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hn hl.le
  have hden : 16 ≤ 4 * (L : ℝ) * distZ (u - z) ^ 2 := by nlinarith
  calc
    _ ≤ 1 / (4 * (L : ℝ) * distZ (u - z) ^ 2) := kernel_tail L hL _ hdpos
    _ ≤ 1 / 16 := by
      have hd2 : 0 < 4 * (L : ℝ) * distZ (u - z) ^ 2 := by positivity
      apply (div_le_div_iff₀ hd2 (by norm_num : (0 : ℝ) < 16)).2
      linarith

private lemma average_outside (L B : ℕ) (hL : 0 < L) (z : ℕ → ℝ) (s u : ℝ)
    (hs : 0 < s) (hLs : 64 ≤ (L : ℝ) * s ^ 2)
    (hz : ∀ j ∈ range B, -s / 2 ≤ z j ∧ z j ≤ -3 * s / 8)
    (hu : Int.fract u < 1 - s) : average L B z u ≤ (B : ℝ) / (16 * (L : ℝ)) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  calc
    _ ≤ (∑ j ∈ range B, (1 / 16 : ℝ)) / (L : ℝ) := by
      unfold average
      apply div_le_div_of_nonneg_right _ hl.le
      apply Finset.sum_le_sum
      intro j hj
      exact kernel_outside L hL s u (z j) hs hLs (hz j hj).1 (hz j hj).2 hu
    _ = _ := by simp <;> field_simp [hl.ne'] <;> ring

/-! Subtract the constant mass/2. -/

private def minorCoeff (L B : ℕ) (z : ℕ → ℝ) (h : ℤ) : ℂ :=
  rawCoeff L B z h - if h = 0 then (((B : ℝ) / (2 * (L : ℝ)) : ℝ) : ℂ) else 0

private lemma minorCoeff_zero (L B : ℕ) (hL : 0 < L) (z : ℕ → ℝ) :
    minorCoeff L B z 0 = (((B : ℝ) / (2 * (L : ℝ)) : ℝ) : ℂ) := by
  have hl : (L : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  simp only [minorCoeff, if_pos rfl, rawCoeff_zero L B hL]
  push_cast
  field_simp [hl] <;> ring

private lemma minorCoeff_bound (L B : ℕ) (hL : 0 < L) (z : ℕ → ℝ) (h : ℤ) :
    ‖minorCoeff L B z h‖ ≤ (B : ℝ) / (L : ℝ) := by
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  by_cases hh : h = 0
  · subst h
    rw [minorCoeff_zero L B hL, Complex.norm_of_nonneg (by positivity)]
    apply (div_le_div_iff₀ (by positivity) hl).2
    nlinarith [show 0 ≤ (B : ℝ) * (L : ℝ) by positivity]
  · simp only [minorCoeff, if_neg hh, sub_zero]
    exact rawCoeff_bound L B hL z h

private lemma minor_expansion (L B : ℕ) (z : ℕ → ℝ) (u : ℝ) :
    (∑ h ∈ freqs L, minorCoeff L B z h * ee ((h : ℝ) * u)) =
      ((average L B z u - (B : ℝ) / (2 * (L : ℝ)) : ℝ) : ℂ) := by
  classical
  have hc : (∑ h ∈ freqs L,
      (if h = 0 then (((B : ℝ) / (2 * (L : ℝ)) : ℝ) : ℂ) else 0) * ee ((h : ℝ) * u)) =
      (((B : ℝ) / (2 * (L : ℝ)) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro h hh hh0
      simp [hh0]
    · intro hn
      exact (hn (zero_mem_freqs L)).elim
  simp only [minorCoeff, sub_mul, Finset.sum_sub_distrib, raw_expansion, hc, Complex.ofReal_sub]

/-- Mиноранта Фейера для интервала `[1 - s, 1)` на окружности. -/
theorem fejer_minorant : ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
    ∃ M : ℕ, (M : ℝ) ≤ C / s ^ 2 ∧ ∃ c : ℤ → ℂ,
      s / C ≤ (c 0).re ∧ (∀ h, ‖c h‖ ≤ s) ∧
      ∀ u : ℝ, (∑ h ∈ Finset.Icc (-(M : ℤ)) M, c h * ee (h * u)).re ≤
        (if 1 - s ≤ Int.fract u then 1 else 0) := by
  classical
  refine ⟨81, by norm_num, ?_⟩
  intro s hs hs2
  let B : ℕ := ⌈8 / s⌉₊
  let L : ℕ := B ^ 2
  let z : ℕ → ℝ := fun j => -s / 2 + (j : ℝ) / (L : ℝ)
  have hB_lower : 8 / s ≤ (B : ℝ) := Nat.le_ceil _
  have hB_upper0 : (B : ℝ) < 8 / s + 1 := Nat.ceil_lt_add_one (by positivity) -- CHECK
  have hB_upper : (B : ℝ) ≤ 9 / s := by
    have h1 : (1 : ℝ) ≤ 1 / s := by
      apply (le_div_iff₀ hs).2
      linarith
    have h9 : (9 : ℝ) / s = 8 / s + 1 / s := by ring
    linarith
  have hb : 0 < (B : ℝ) := lt_of_lt_of_le (by positivity : 0 < 8 / s) hB_lower
  have hBn : 0 < B := by exact_mod_cast hb
  have hLn : 0 < L := by
    dsimp [L]
    exact pow_pos hBn _
  have hl : 0 < (L : ℝ) := by exact_mod_cast hLn
  have hL_eq : (L : ℝ) = (B : ℝ) ^ 2 := by simp [L]
  have hBL : B ≤ L := by
    have hh : (B : ℝ) ≤ (L : ℝ) := by
      have hb1n : 1 ≤ B := by omega
      have hb1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hb1n
      rw [hL_eq]
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb1)]
    exact_mod_cast hh
  have hBs_lo : 8 ≤ (B : ℝ) * s := (div_le_iff₀ hs).1 hB_lower
  have hBs_hi : (B : ℝ) * s ≤ 9 := (le_div_iff₀ hs).1 hB_upper
  have hLs_lo : 64 ≤ (L : ℝ) * s ^ 2 := by
    rw [hL_eq]
    have hm := mul_nonneg (sub_nonneg.mpr hBs_lo)
      (show 0 ≤ (B : ℝ) * s + 8 by positivity)
    nlinarith
  have hLs_hi : (L : ℝ) * s ^ 2 ≤ 81 := by
    rw [hL_eq]
    have hm := mul_nonneg (sub_nonneg.mpr hBs_hi)
      (show 0 ≤ 9 + (B : ℝ) * s by positivity)
    nlinarith
  have hmass : (B : ℝ) / (L : ℝ) = 1 / (B : ℝ) := by
    rw [hL_eq]
    field_simp [hb.ne'] <;> ring
  have hmass_lo : s / 9 ≤ (B : ℝ) / (L : ℝ) := by
    rw [hmass]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) hb).2
    nlinarith
  have hmass_hi : (B : ℝ) / (L : ℝ) ≤ s / 8 := by
    rw [hmass]
    apply (div_le_div_iff₀ hb (by norm_num : (0 : ℝ) < 8)).2
    nlinarith
  have hz : ∀ j ∈ range B, -s / 2 ≤ z j ∧ z j ≤ -3 * s / 8 := by
    intro j hj
    have hjr : (j : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hj))
    have hjlo : 0 ≤ (j : ℝ) / (L : ℝ) := by positivity
    have hjhi : (j : ℝ) / (L : ℝ) ≤ s / 8 :=
      (div_le_div_of_nonneg_right hjr hl.le).trans hmass_hi
    dsimp [z]
    constructor <;> linarith
  refine ⟨L - 1, ?_, minorCoeff L B z, ?_, ?_, ?_⟩
  · have hM : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.sub_le L 1)
    apply hM.trans
    exact (le_div_iff₀ (sq_pos_of_pos hs)).2 hLs_hi
  · rw [minorCoeff_zero L B hLn, Complex.ofReal_re]
    have he : (B : ℝ) / (2 * (L : ℝ)) = ((B : ℝ) / (L : ℝ)) / 2 := by field_simp [hl.ne'] <;> ring
    rw [he]
    linarith
  · intro h
    exact (minorCoeff_bound L B hLn z h).trans (hmass_hi.trans (by linarith))
  · intro u
    change (∑ h ∈ freqs L, minorCoeff L B z h * ee ((h : ℝ) * u)).re ≤ _
    rw [minor_expansion, Complex.ofReal_re]
    by_cases hu : 1 - s ≤ Int.fract u
    · rw [if_pos hu]
      have hQ : average L B z u ≤ 1 := average_le_one L B hLn hBL (-s / 2) u
      have hp : 0 ≤ (B : ℝ) / (2 * (L : ℝ)) := by positivity
      linarith
    · rw [if_neg hu]
      have hQ := average_outside L B hLn z s u hs hLs_lo hz (lt_of_not_ge hu)
      have hp : 0 ≤ (B : ℝ) / (L : ℝ) := by positivity
      have he1 : (B : ℝ) / (16 * (L : ℝ)) = ((B : ℝ) / (L : ℝ)) / 16 := by field_simp [hl.ne'] <;> ring
      have he2 : (B : ℝ) / (2 * (L : ℝ)) = ((B : ℝ) / (L : ℝ)) / 2 := by field_simp [hl.ne'] <;> ring
      rw [he1] at hQ
      rw [he2]
      linarith

end
end ThmA

end ThmA_Fejer

section ThmA_Recip

open Complex Finset
open scoped BigOperators

namespace ThmA

noncomputable section

/-!
# Reciprocal phases and the discrete q-th difference test

The denominator of the q-th forward difference of C/x is

    D_q(x) = ∏_{i=0}^q (x+i).

We prove the exact formula, normalize the sign of the
difference, and apply the existing theorem `vdcq`.

No continuous differentiation is used.
-/

/-- Denominator of the q-th forward difference of a reciprocal. -/
def recipDen (q : ℕ) (x : ℝ) : ℝ :=
  ∏ i ∈ range (q + 1), (x + (i : ℝ))

@[simp]
lemma recipDen_zero (x : ℝ) :
    recipDen 0 x = x := by
  simp [recipDen]

/-- Add the last factor. -/
lemma recipDen_succ_right (q : ℕ) (x : ℝ) :
    recipDen (q + 1) x =
      recipDen q x * (x + ((q + 1 : ℕ) : ℝ)) := by
  unfold recipDen
  rw [Finset.prod_range_succ]

/-- Add the first factor instead. -/
lemma recipDen_succ_left (q : ℕ) (x : ℝ) :
    recipDen (q + 1) x =
      x * recipDen q (x + 1) := by
  induction q with
  | zero =>
    rw [recipDen_succ_right, recipDen_zero, recipDen_zero]
    norm_num
  | succ q ih =>
    rw [recipDen_succ_right (q + 1) x]
    rw [ih]
    rw [recipDen_succ_right q (x + 1)]
    push_cast
    ring

lemma recipDen_pos (q : ℕ) (x : ℝ) (hx : 0 < x) :
    0 < recipDen q x := by
  induction q with
  | zero =>
    simpa using hx
  | succ q ih =>
    rw [recipDen_succ_right]
    exact mul_pos ih (by positivity)

lemma recipDen_ne_zero (q : ℕ) (x : ℝ) (hx : 0 < x) :
    recipDen q x ≠ 0 :=
  (recipDen_pos q x hx).ne'

/-! ## Exact forward differences -/

/-- The elementary rational identity behind the induction. -/
private lemma recipDen_diff
    (q : ℕ) (x B : ℝ) (hx : 0 < x) :
    B / recipDen q (x + 1) - B / recipDen q x =
      -((q : ℝ) + 1) * B / recipDen (q + 1) x := by
  have hD₁ : recipDen q (x + 1) ≠ 0 :=
    recipDen_ne_zero q (x + 1) (by linarith)
  have hD₂ : recipDen q x ≠ 0 :=
    recipDen_ne_zero q x hx
  have hxq : x + ((q + 1 : ℕ) : ℝ) ≠ 0 := by
    positivity

  have hfirst :
      B / recipDen q (x + 1) =
        B * x / recipDen (q + 1) x := by
    rw [recipDen_succ_left]
    field_simp [hx.ne', hD₁] <;> ring

  have hlast :
      B / recipDen q x =
        B * (x + ((q + 1 : ℕ) : ℝ)) /
          recipDen (q + 1) x := by
    rw [recipDen_succ_right]
    field_simp [hD₂, hxq] <;> ring

  rw [hfirst, hlast, ← sub_div]
  congr 1
  push_cast
  ring

/-- Exact q-th forward difference of the reciprocal phase.

The hypothesis `0 < v0` ensures that every denominator
occurring in the proof is strictly positive.
-/
theorem fd_iter_recip
    (q : ℕ) (C v0 : ℝ) (hv0 : 0 < v0) (m : ℕ) :
    fd^[q] (fun j : ℕ => C / (v0 + (j : ℝ))) m =
      ((-1 : ℝ) ^ q * (q.factorial : ℝ) * C) /
        recipDen q (v0 + (m : ℝ)) := by
  induction q generalizing m with
  | zero =>
    simp [recipDen]
  | succ q ih =>
    rw [fd_iter_succ, ih (m + 1), ih m]

    have hshift :
        v0 + ((m + 1 : ℕ) : ℝ) =
          (v0 + (m : ℝ)) + 1 := by
      push_cast
      ring

    rw [hshift]

    have hx : 0 < v0 + (m : ℝ) := by
      positivity

    rw [recipDen_diff q (v0 + (m : ℝ))
      ((-1 : ℝ) ^ q * (q.factorial : ℝ) * C) hx]

    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

/-! ## Bounds for the product denominator -/

/-- If all q+1 factors belong to [lo,hi], bound their product. -/
lemma recipDen_bounds
    (q : ℕ) (x lo hi : ℝ)
    (hlo : 0 ≤ lo)
    (hxlo : lo ≤ x)
    (hxhi : x + (q : ℝ) ≤ hi) :
    lo ^ (q + 1) ≤ recipDen q x ∧
      recipDen q x ≤ hi ^ (q + 1) := by
  constructor
  · calc
      lo ^ (q + 1) =
          ∏ i ∈ range (q + 1), lo := by simp
      _ ≤ recipDen q x := by
        unfold recipDen
        -- CHECK: signature of Finset.prod_le_prod.
        apply Finset.prod_le_prod
        · intro i hi
          exact hlo
        · intro i hi
          have hi0 : (0 : ℝ) ≤ (i : ℝ) := by
            positivity
          linarith
  · calc
      recipDen q x ≤
          ∏ i ∈ range (q + 1), hi := by
        unfold recipDen
        -- CHECK: signature of Finset.prod_le_prod.
        apply Finset.prod_le_prod
        · intro i hi
          have hi0 : (0 : ℝ) ≤ (i : ℝ) := by
            positivity
          linarith
        · intro i hi
          have hiq : i ≤ q := by
            have := Finset.mem_range.mp hi
            omega
          have hiqR : (i : ℝ) ≤ (q : ℝ) := by
            exact_mod_cast hiq
          linarith
      _ = hi ^ (q + 1) := by simp

/-- The denominator bounds needed for a sum over range V. -/
lemma recipDen_segment_bounds
    (q V m : ℕ) (v0 : ℝ) (hv0 : 0 < v0)
    (hm : m + q ≤ V) :
    v0 ^ (q + 1) ≤ recipDen q (v0 + (m : ℝ)) ∧
      recipDen q (v0 + (m : ℝ)) ≤
        (v0 + (V : ℝ) + (q : ℝ)) ^ (q + 1) := by
  apply recipDen_bounds
  · exact hv0.le
  · have hm0 : (0 : ℝ) ≤ (m : ℝ) := by
      positivity
    linarith
  · have hmV : m ≤ V := by omega
    have hmVR : (m : ℝ) ≤ (V : ℝ) := by
      exact_mod_cast hmV
    linarith

/-! ## Absolute value of reciprocal exponential sums -/

/-- Changing the sign of the reciprocal coefficient
conjugates the exponential sum. -/
lemma recip_sum_neg
    (C v0 : ℝ) (V : ℕ) :
    ‖∑ m ∈ range V, ee ((-C) / (v0 + (m : ℝ)))‖ =
      ‖∑ m ∈ range V, ee (C / (v0 + (m : ℝ)))‖ := by
  have h :
      (∑ m ∈ range V, ee ((-C) / (v0 + (m : ℝ)))) =
        (starRingEnd ℂ)
          (∑ m ∈ range V, ee (C / (v0 + (m : ℝ)))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [ee_conj, neg_div]
  rw [h, Complex.norm_conj]

/-- The square of the sign (-1)^q is one. -/
private lemma recip_sign_sq (q : ℕ) :
    (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by
  rw [← mul_pow]
  norm_num

/-- The sign (-1)^q is either 1 or -1. -/
private lemma recip_sign_cases (q : ℕ) :
    (-1 : ℝ) ^ q = 1 ∨ (-1 : ℝ) ^ q = -1 := by
  have hsq := recip_sign_sq q
  have hz :
      ((-1 : ℝ) ^ q - 1) *
        ((-1 : ℝ) ^ q + 1) = 0 := by
    calc
      _ = (-1 : ℝ) ^ q * (-1 : ℝ) ^ q - 1 := by
        ring
      _ = 0 := by rw [hsq]; norm_num
  rcases mul_eq_zero.mp hz with h | h
  · left
    linarith
  · right
    linarith

/-- The normalized reciprocal coefficient differs from C
only by a possible sign. -/
private lemma recip_normalized_coeff_cases
    (q : ℕ) (C : ℝ) :
    (-1 : ℝ) ^ q * |C| = C ∨
      (-1 : ℝ) ^ q * |C| = -C := by
  rcases recip_sign_cases q with hsign | hsign
  · by_cases hC : 0 ≤ C
    · left
      simp [hsign, abs_of_nonneg hC]
    · right
      simp [hsign, abs_of_neg (lt_of_not_ge hC)]
  · by_cases hC : 0 ≤ C
    · right
      simp [hsign, abs_of_nonneg hC]
    · left
      simp [hsign, abs_of_neg (lt_of_not_ge hC)]

/-- Choosing the sign for which the q-th difference is positive
does not change the norm of the sum. -/
lemma recip_normalized_sum_norm
    (q V : ℕ) (C v0 : ℝ) :
    ‖∑ m ∈ range V,
        ee (((-1 : ℝ) ^ q * |C|) /
          (v0 + (m : ℝ)))‖ =
      ‖∑ m ∈ range V,
        ee (C / (v0 + (m : ℝ)))‖ := by
  rcases recip_normalized_coeff_cases q C with h | h
  · rw [h]
  · rw [h]
    exact recip_sum_neg C v0 V

/-- The sign-normalized phase has positive q-th difference. -/
lemma fd_iter_recip_normalized
    (q : ℕ) (C v0 : ℝ) (hv0 : 0 < v0) (m : ℕ) :
    fd^[q]
      (fun j : ℕ =>
        ((-1 : ℝ) ^ q * |C|) / (v0 + (j : ℝ))) m =
      ((q.factorial : ℝ) * |C|) /
        recipDen q (v0 + (m : ℝ)) := by
  rw [fd_iter_recip q ((-1 : ℝ) ^ q * |C|) v0 hv0 m]
  congr 1
  calc
    (-1 : ℝ) ^ q * (q.factorial : ℝ) *
        ((-1 : ℝ) ^ q * |C|) =
      ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) *
        ((q.factorial : ℝ) * |C|) := by ring
    _ = _ := by rw [recip_sign_sq, one_mul]

/-! ## The derivative-test parameter -/

/-- Conservative lower bound for the q-th difference
throughout a reciprocal segment. -/
def recipLam (q V : ℕ) (C v0 : ℝ) : ℝ :=
  (q.factorial : ℝ) * |C| /
    (v0 + (V : ℝ) + (q : ℝ)) ^ (q + 1)

lemma recipLam_pos
    (q V : ℕ) (C v0 : ℝ)
    (hC : C ≠ 0) (hv0 : 0 < v0) :
    0 < recipLam q V C v0 := by
  unfold recipLam
  have hf : 0 < (q.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos q
  have hc : 0 < |C| := abs_pos.mpr hC
  have hU : 0 < v0 + (V : ℝ) + (q : ℝ) := by
    positivity
  exact div_pos (mul_pos hf hc) (pow_pos hU _)

/-- Uniform lower and upper bounds for the normalized difference.

The ratio assumption is separated from `vdcq` so that
A can be chosen independently of V and C.
-/
lemma fd_iter_recip_between
    (q V : ℕ) (C v0 A : ℝ)
    (hC : C ≠ 0)
    (hv0 : 0 < v0)
    (hRatio :
      ((v0 + (V : ℝ) + (q : ℝ)) / v0) ^ (q + 1) ≤ A)
    (m : ℕ) (hm : m + q ≤ V) :
    recipLam q V C v0 ≤
        fd^[q]
          (fun j : ℕ =>
            ((-1 : ℝ) ^ q * |C|) /
              (v0 + (j : ℝ))) m ∧
      fd^[q]
          (fun j : ℕ =>
            ((-1 : ℝ) ^ q * |C|) /
              (v0 + (j : ℝ))) m ≤
        A * recipLam q V C v0 := by
  rw [fd_iter_recip_normalized q C v0 hv0 m]

  let U : ℝ := v0 + (V : ℝ) + (q : ℝ)
  let T : ℝ := (q.factorial : ℝ) * |C|
  let d : ℝ := recipDen q (v0 + (m : ℝ))
  let lam : ℝ := recipLam q V C v0

  have hU : 0 < U := by
    dsimp [U]
    positivity

  have hT : 0 < T := by
    dsimp [T]
    have hf : 0 < (q.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos q
    exact mul_pos hf (abs_pos.mpr hC)

  have hd : 0 < d := by
    dsimp [d]
    exact recipDen_pos q _ (by positivity)

  have hlowpow : 0 < v0 ^ (q + 1) :=
    pow_pos hv0 _

  have huppow : 0 < U ^ (q + 1) :=
    pow_pos hU _

  have hlam : 0 < lam :=
    recipLam_pos q V C v0 hC hv0

  have hden :
      v0 ^ (q + 1) ≤ d ∧
        d ≤ U ^ (q + 1) := by
    exact recipDen_segment_bounds q V m v0 hv0 hm

  have hscale :
      U ^ (q + 1) ≤ A * v0 ^ (q + 1) := by
    have h :
        (U / v0) ^ (q + 1) ≤ A := hRatio
    rw [div_pow] at h
    exact (div_le_iff₀ hlowpow).mp h

  have hlam_def : lam = T / U ^ (q + 1) := by
    rfl

  have hmul :
      lam * U ^ (q + 1) = T := by
    rw [hlam_def]
    field_simp [huppow.ne']

  change lam ≤ T / d ∧ T / d ≤ A * lam

  constructor
  · rw [hlam_def]
    exact div_le_div_of_nonneg_left hT.le hd hden.2
  · calc
      T / d ≤ T / v0 ^ (q + 1) :=
        div_le_div_of_nonneg_left
          hT.le hlowpow hden.1
      _ ≤ A * lam := by
        apply (div_le_iff₀ hlowpow).2
        calc
          T = lam * U ^ (q + 1) := hmul.symm
          _ ≤ lam * (A * v0 ^ (q + 1)) :=
            mul_le_mul_of_nonneg_left hscale hlam.le
          _ = (A * lam) * v0 ^ (q + 1) := by ring

/-! ## Application of the existing discrete vdcq theorem -/

/-- Reciprocal-phase version of the discrete q-th difference test.

Crucially, K depends only on q and A.
It is chosen before V, C and v0.
-/
theorem recip_vdc
    (q : ℕ) (hq : 2 ≤ q)
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (V : ℕ) (C v0 : ℝ),
        C ≠ 0 →
        0 < v0 →
        ((v0 + (V : ℝ) + (q : ℝ)) / v0) ^
            (q + 1) ≤ A →
        ‖∑ m ∈ range V,
            ee (C / (v0 + (m : ℝ)))‖ ≤
          K * ((V : ℝ) * (recipLam q V C v0) ^ (αq q) +
            (V : ℝ) ^ (1 - βq q) *
              (recipLam q V C v0) ^ (-(αq q))) := by
  obtain ⟨K, hK, htest⟩ := vdcq q hq A hA

  refine ⟨K, hK, ?_⟩
  intro V C v0 hC hv0 hRatio

  let g : ℕ → ℝ :=
    fun m =>
      ((-1 : ℝ) ^ q * |C|) /
        (v0 + (m : ℝ))

  let lam : ℝ := recipLam q V C v0

  have hlam : 0 < lam :=
    recipLam_pos q V C v0 hC hv0

  have hg :
      ∀ m, m + q ≤ V →
        lam ≤ fd^[q] g m ∧
          fd^[q] g m ≤ A * lam := by
    intro m hm
    exact fd_iter_recip_between
      q V C v0 A hC hv0 hRatio m hm

  have hbound := htest g V lam hlam hg

  have hnorm :
      ‖∑ m ∈ range V, ee (g m)‖ =
        ‖∑ m ∈ range V,
          ee (C / (v0 + (m : ℝ)))‖ := by
    exact recip_normalized_sum_norm q V C v0

  rw [hnorm] at hbound
  exact hbound

/-! ## Specialization to dyadic blocks -/

/-- In a dyadic block v=V+1,...,2V, with V≥q,
the denominator ratio is bounded by 3. -/
lemma recip_block_ratio
    (q V : ℕ) (hqV : q ≤ V) :
    ((((V : ℝ) + 1) + (V : ℝ) + (q : ℝ)) /
        ((V : ℝ) + 1)) ^ (q + 1) ≤
      (3 : ℝ) ^ (q + 1) := by
  have hV : (0 : ℝ) < (V : ℝ) + 1 := by
    positivity

  have hqVR : (q : ℝ) ≤ (V : ℝ) := by
    exact_mod_cast hqV

  have hratio :
      (((V : ℝ) + 1) + (V : ℝ) + (q : ℝ)) /
          ((V : ℝ) + 1) ≤ 3 := by
    apply (div_le_iff₀ hV).2
    linarith

  have hratio0 :
      0 ≤ (((V : ℝ) + 1) + (V : ℝ) + (q : ℝ)) /
        ((V : ℝ) + 1) := by positivity

  -- CHECK: monotonicity of natural powers.
  exact pow_le_pow_left₀ hratio0 hratio _

/-- The convenient parameter for the dyadic reciprocal sum. -/
def recipBlockLam (q V : ℕ) (C : ℝ) : ℝ :=
  recipLam q V C ((V : ℝ) + 1)

lemma recipBlockLam_eq
    (q V : ℕ) (C : ℝ) :
    recipBlockLam q V C =
      (q.factorial : ℝ) * |C| /
        (2 * (V : ℝ) + 1 + (q : ℝ)) ^ (q + 1) := by
  unfold recipBlockLam recipLam
  rw [show (V : ℝ) + 1 + (V : ℝ) + (q : ℝ) =
      2 * (V : ℝ) + 1 + (q : ℝ) by ring]

lemma recipBlockLam_pos
    (q V : ℕ) (C : ℝ) (hC : C ≠ 0) :
    0 < recipBlockLam q V C := by
  unfold recipBlockLam
  exact recipLam_pos q V C _ hC (by positivity)

/-- Uniform bound for all sufficiently long dyadic blocks.

The constant K depends only on q because A=3^(q+1).
-/
theorem recip_block_vdc
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (V : ℕ) (C : ℝ),
        q ≤ V →
        C ≠ 0 →
        ‖∑ m ∈ range V,
            ee (C / ((V : ℝ) + 1 + (m : ℝ)))‖ ≤
          K * ((V : ℝ) * (recipBlockLam q V C) ^ (αq q) +
            (V : ℝ) ^ (1 - βq q) *
              (recipBlockLam q V C) ^ (-(αq q))) := by
  have hA : (1 : ℝ) ≤ (3 : ℝ) ^ (q + 1) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (q + 1) := by simp
      _ ≤ (3 : ℝ) ^ (q + 1) := by
        -- CHECK: monotonicity of natural powers.
        exact pow_le_pow_left₀
          (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (1 : ℝ) ≤ 3) _

  obtain ⟨K, hK, htest⟩ :=
    recip_vdc q hq ((3 : ℝ) ^ (q + 1)) hA

  refine ⟨K, hK, ?_⟩
  intro V C hqV hC

  have hv0 : (0 : ℝ) < (V : ℝ) + 1 := by
    positivity

  exact htest V C ((V : ℝ) + 1)
    hC hv0 (recip_block_ratio q V hqV)

/-! ## Reindexing the sum from range V to Ioc V (2*V) -/

/-- Dyadic block reindexing. -/
lemma sum_dyadic_eq_range
    {G : Type*} [AddCommMonoid G]
    (V : ℕ) (F : ℕ → G) :
    (∑ v ∈ Ioc V (2 * V), F v) =
      ∑ m ∈ range V, F (V + 1 + m) := by
  have hs : Ioc V (2 * V) = Ico (V + 1) (2 * V + 1) := by
    ext v
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hs, Finset.sum_Ico_eq_sum_range]
  have hlen : 2 * V + 1 - (V + 1) = V := by
    omega
  rw [hlen]

/-- Reciprocal exponential sum in the notation of the blocks. -/
lemma recip_sum_Ioc_eq_range
    (V : ℕ) (C : ℝ) :
    (∑ v ∈ Ioc V (2 * V), ee (C / (v : ℝ))) =
      ∑ m ∈ range V,
        ee (C / ((V : ℝ) + 1 + (m : ℝ))) := by
  rw [sum_dyadic_eq_range]
  apply Finset.sum_congr rfl
  intro m hm
  push_cast
  rfl

/-- Public interface for the subsequent bilinear estimates. -/
theorem recip_Ioc_vdc
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (V : ℕ) (C : ℝ),
        q ≤ V →
        C ≠ 0 →
        ‖∑ v ∈ Ioc V (2 * V),
            ee (C / (v : ℝ))‖ ≤
          K * ((V : ℝ) * (recipBlockLam q V C) ^ (αq q) +
            (V : ℝ) ^ (1 - βq q) *
              (recipBlockLam q V C) ^ (-(αq q))) := by
  obtain ⟨K, hK, htest⟩ := recip_block_vdc q hq
  refine ⟨K, hK, ?_⟩
  intro V C hqV hC
  rw [recip_sum_Ioc_eq_range]
  exact htest V C hqV hC

end

end ThmA

end ThmA_Recip

section ThmA_Bilinear

open Complex Finset
open scoped BigOperators

namespace ThmA

noncomputable section

/-!
# Weighted bilinear exponential sums

For finite sets Rs and Vs, real weights 0 ≤ A(v) ≤ D,
and real phases g(r,v), we prove

  |∑_v A(v) ∑_r e(g(r,v))|²
    ≤ D² |Vs| ∑_{r,r'} |∑_v e(g(r,v)-g(r',v))|.

We then specialize to

  Vs = Ioc V (2*V),
  g(r,v) = Y/(r*v).

Finally, the diagonal and off-diagonal terms are separated.
-/

/-! ## General weighted Cauchy–Schwarz -/

/-- Complex Cauchy–Schwarz in the form needed below.

This uses the same Mathlib lemma as the already compiled
Weyl–van der Corput module.
-/
lemma bilinear_cs
    (Vs : Finset ℕ) (z : ℕ → ℂ) :
    ‖∑ v ∈ Vs, z v‖ ^ 2 ≤
      (Vs.card : ℝ) * ∑ v ∈ Vs, ‖z v‖ ^ 2 := by
  calc
    ‖∑ v ∈ Vs, z v‖ ^ 2 ≤
        (∑ v ∈ Vs, ‖z v‖) ^ 2 := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (Vs.card : ℝ) *
        ∑ v ∈ Vs, ‖z v‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq

/-- Bound the squared norm after multiplying by real weights. -/
lemma bilinear_weight_square
    (Vs : Finset ℕ)
    (A : ℕ → ℝ)
    (D : ℝ)
    (hD : 0 ≤ D)
    (hA : ∀ v ∈ Vs, 0 ≤ A v ∧ A v ≤ D)
    (U : ℕ → ℂ) :
    (∑ v ∈ Vs, ‖(A v : ℂ) * U v‖ ^ 2) ≤
      D ^ 2 * ∑ v ∈ Vs, ‖U v‖ ^ 2 := by
  have hp :
      ∀ v ∈ Vs,
        ‖(A v : ℂ) * U v‖ ≤ D * ‖U v‖ := by
    intro v hv
    rw [norm_mul, Complex.norm_of_nonneg (hA v hv).1]
    exact mul_le_mul_of_nonneg_right
      (hA v hv).2 (norm_nonneg _)

  calc
    (∑ v ∈ Vs, ‖(A v : ℂ) * U v‖ ^ 2) ≤
        ∑ v ∈ Vs, (D * ‖U v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro v hv
      have h := hp v hv
      gcongr
    _ = D ^ 2 * ∑ v ∈ Vs, ‖U v‖ ^ 2 := by
      simp only [mul_pow, Finset.mul_sum]

/-! ## Expansion of the unweighted square -/

/-- Exact expansion of the second moment into pair correlations. -/
lemma bilinear_square_expansion
    (Rs Vs : Finset ℕ)
    (g : ℕ → ℕ → ℝ) :
    (∑ v ∈ Vs,
      ‖∑ r ∈ Rs, ee (g r v)‖ ^ 2) =
      (∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
        ∑ v ∈ Vs, ee (g r₁ v - g r₂ v)).re := by
  classical

  let U : ℕ → ℂ := fun v =>
    ∑ r ∈ Rs, ee (g r v)

  change (∑ v ∈ Vs, ‖U v‖ ^ 2) = _

  rw [Finset.sum_congr rfl
    (fun v _ => norm_sq_eq_re (U v))]
  rw [← Complex.re_sum]

  congr 1

  simp only [U, map_sum, Finset.sum_mul_sum]

  rw [Finset.sum_comm]

  apply Finset.sum_congr rfl
  intro r₁ hr₁

  rw [Finset.sum_comm]

  apply Finset.sum_congr rfl
  intro r₂ hr₂

  apply Finset.sum_congr rfl
  intro v hv

  rw [ee_conj, ← ee_add, ← sub_eq_add_neg]

/-- Bound the unweighted second moment by the sum of
the norms of its pair correlations. -/
lemma bilinear_square_le_correlations
    (Rs Vs : Finset ℕ)
    (g : ℕ → ℕ → ℝ) :
    (∑ v ∈ Vs,
      ‖∑ r ∈ Rs, ee (g r v)‖ ^ 2) ≤
      ∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
        ‖∑ v ∈ Vs, ee (g r₁ v - g r₂ v)‖ := by
  rw [bilinear_square_expansion]

  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_

  apply Finset.sum_le_sum
  intro r₁ hr₁

  exact norm_sum_le _ _

/-! ## General bilinear inequality -/

/-- Weighted bilinear exponential-sum inequality.

No primality or arithmetic property of Rs and Vs is needed.

This is the abstract form of Steps 14–15 of
the written proof of Theorem A.
-/
theorem bilinear_weighted
    (Rs Vs : Finset ℕ)
    (A : ℕ → ℝ)
    (D : ℝ)
    (hD : 0 ≤ D)
    (hA : ∀ v ∈ Vs, 0 ≤ A v ∧ A v ≤ D)
    (g : ℕ → ℕ → ℝ) :
    ‖∑ v ∈ Vs,
        (A v : ℂ) * ∑ r ∈ Rs, ee (g r v)‖ ^ 2 ≤
      D ^ 2 * (Vs.card : ℝ) *
        ∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
          ‖∑ v ∈ Vs, ee (g r₁ v - g r₂ v)‖ := by
  let U : ℕ → ℂ := fun v =>
    ∑ r ∈ Rs, ee (g r v)

  let z : ℕ → ℂ := fun v =>
    (A v : ℂ) * U v

  have hCS :
      ‖∑ v ∈ Vs, z v‖ ^ 2 ≤
        (Vs.card : ℝ) * ∑ v ∈ Vs, ‖z v‖ ^ 2 :=
    bilinear_cs Vs z

  have hweights :
      (∑ v ∈ Vs, ‖z v‖ ^ 2) ≤
        D ^ 2 * ∑ v ∈ Vs, ‖U v‖ ^ 2 :=
    bilinear_weight_square Vs A D hD hA U

  have hcorr :
      (∑ v ∈ Vs, ‖U v‖ ^ 2) ≤
        ∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
          ‖∑ v ∈ Vs, ee (g r₁ v - g r₂ v)‖ :=
    bilinear_square_le_correlations Rs Vs g

  have hcard : 0 ≤ (Vs.card : ℝ) := by
    positivity

  have hD2 : 0 ≤ D ^ 2 := sq_nonneg D

  change ‖∑ v ∈ Vs, z v‖ ^ 2 ≤ _

  calc
    ‖∑ v ∈ Vs, z v‖ ^ 2 ≤
        (Vs.card : ℝ) * ∑ v ∈ Vs, ‖z v‖ ^ 2 :=
      hCS
    _ ≤ (Vs.card : ℝ) *
        (D ^ 2 * ∑ v ∈ Vs, ‖U v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hweights hcard
    _ = D ^ 2 * (Vs.card : ℝ) *
        ∑ v ∈ Vs, ‖U v‖ ^ 2 := by ring
    _ ≤ D ^ 2 * (Vs.card : ℝ) *
        ∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
          ‖∑ v ∈ Vs, ee (g r₁ v - g r₂ v)‖ :=
      mul_le_mul_of_nonneg_left hcorr
        (mul_nonneg hD2 hcard)

/-! ## Specialization to dyadic reciprocal blocks -/

/-- The dyadic integer interval (V,2V] has cardinality V.

We use the reindexing lemma from Recip instead of relying
on a separate cardinality lemma for Ioc.
-/
lemma card_dyadic_Ioc (V : ℕ) :
    (Ioc V (2 * V)).card = V := by
  have h := sum_dyadic_eq_range V (fun _ : ℕ => (1 : ℕ))
  simpa using h

/-- Algebraic identity for reciprocal phase differences. -/
lemma reciprocal_phase_sub
    (Y : ℝ)
    (r₁ r₂ v : ℕ)
    (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂)
    (hv : 0 < v) :
    Y / ((r₁ : ℝ) * (v : ℝ)) -
        Y / ((r₂ : ℝ) * (v : ℝ)) =
      (Y * (1 / (r₁ : ℝ) - 1 / (r₂ : ℝ))) /
        (v : ℝ) := by
  have hr₁R : 0 < (r₁ : ℝ) := by
    exact_mod_cast hr₁
  have hr₂R : 0 < (r₂ : ℝ) := by
    exact_mod_cast hr₂
  have hvR : 0 < (v : ℝ) := by
    exact_mod_cast hv

  field_simp [hr₁R.ne', hr₂R.ne', hvR.ne'] <;> ring

/-- The precise bilinear inequality requested for the block. -/
theorem bilinear_Ioc
    (Rs : Finset ℕ)
    (V : ℕ)
    (A : ℕ → ℝ)
    (D Y : ℝ)
    (hD : 0 ≤ D)
    (hR : ∀ r ∈ Rs, 0 < r)
    (hA : ∀ v ∈ Ioc V (2 * V), 0 ≤ A v ∧ A v ≤ D) :
    ‖∑ v ∈ Ioc V (2 * V),
        (A v : ℂ) *
          ∑ r ∈ Rs, ee (Y / ((r : ℝ) * (v : ℝ)))‖ ^ 2 ≤
      D ^ 2 * (V : ℝ) *
        ∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
          ‖∑ v ∈ Ioc V (2 * V),
            ee ((Y * (1 / (r₁ : ℝ) - 1 / (r₂ : ℝ))) /
              (v : ℝ))‖ := by
  let g : ℕ → ℕ → ℝ :=
    fun r v => Y / ((r : ℝ) * (v : ℝ))

  have hbound :=
    bilinear_weighted Rs (Ioc V (2 * V))
      A D hD hA g

  rw [card_dyadic_Ioc] at hbound

  have hcorr :
      (∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
        ‖∑ v ∈ Ioc V (2 * V),
          ee (g r₁ v - g r₂ v)‖) =
        ∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
          ‖∑ v ∈ Ioc V (2 * V),
            ee ((Y * (1 / (r₁ : ℝ) - 1 / (r₂ : ℝ))) /
              (v : ℝ))‖ := by
    apply Finset.sum_congr rfl
    intro r₁ hr₁
    apply Finset.sum_congr rfl
    intro r₂ hr₂

    congr 1

    apply Finset.sum_congr rfl
    intro v hv

    have hvpos : 0 < v := by
      have hvV := (Finset.mem_Ioc.mp hv).1
      omega

    change ee (Y / ((r₁ : ℝ) * (v : ℝ)) -
      Y / ((r₂ : ℝ) * (v : ℝ))) = _

    rw [reciprocal_phase_sub Y r₁ r₂ v
      (hR r₁ hr₁) (hR r₂ hr₂) hvpos]

  rw [hcorr] at hbound

  exact hbound

/-! ## Public notation for the assembly module -/

/-- The weighted sum of reciprocal phases on one block. -/
def bilinearBlock
    (Rs : Finset ℕ)
    (V : ℕ)
    (A : ℕ → ℝ)
    (Y : ℝ) : ℂ :=
  ∑ v ∈ Ioc V (2 * V),
    (A v : ℂ) *
      ∑ r ∈ Rs, ee (Y / ((r : ℝ) * (v : ℝ)))

/-- The coefficient of the reciprocal phase
associated with a pair of rows. -/
def bilinearPairCoeff
    (Y : ℝ) (r₁ r₂ : ℕ) : ℝ :=
  Y * (1 / (r₁ : ℝ) - 1 / (r₂ : ℝ))

/-- The pair correlation, as a nonnegative real number. -/
def bilinearCorr
    (V : ℕ) (Y : ℝ) (r₁ r₂ : ℕ) : ℝ :=
  ‖∑ v ∈ Ioc V (2 * V),
    ee (bilinearPairCoeff Y r₁ r₂ / (v : ℝ))‖

lemma bilinearCorr_nonneg
    (V : ℕ) (Y : ℝ) (r₁ r₂ : ℕ) :
    0 ≤ bilinearCorr V Y r₁ r₂ :=
  norm_nonneg _

/-- The pair coefficient does not vanish off the diagonal
when the rows and Y are positive/nonzero. -/
lemma bilinearPairCoeff_ne_zero
    (Y : ℝ) (hY : Y ≠ 0)
    (r₁ r₂ : ℕ)
    (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂)
    (hne : r₁ ≠ r₂) :
    bilinearPairCoeff Y r₁ r₂ ≠ 0 := by
  have hr₁R : 0 < (r₁ : ℝ) := by
    exact_mod_cast hr₁
  have hr₂R : 0 < (r₂ : ℝ) := by
    exact_mod_cast hr₂

  have hneR : (r₁ : ℝ) ≠ (r₂ : ℝ) := by
    exact_mod_cast hne

  unfold bilinearPairCoeff

  apply mul_ne_zero hY
  apply sub_ne_zero.mpr

  intro h

  have hcross :=
    (div_eq_div_iff hr₁R.ne' hr₂R.ne').mp h

  apply hneR
  linarith

/-- The weighted block inequality in the short notation. -/
theorem bilinearBlock_le_corr
    (Rs : Finset ℕ)
    (V : ℕ)
    (A : ℕ → ℝ)
    (D Y : ℝ)
    (hD : 0 ≤ D)
    (hR : ∀ r ∈ Rs, 0 < r)
    (hA : ∀ v ∈ Ioc V (2 * V), 0 ≤ A v ∧ A v ≤ D) :
    ‖bilinearBlock Rs V A Y‖ ^ 2 ≤
      D ^ 2 * (V : ℝ) *
        ∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
          bilinearCorr V Y r₁ r₂ := by
  simpa only [bilinearBlock, bilinearCorr, bilinearPairCoeff]
    using bilinear_Ioc Rs V A D Y hD hR hA

/-! ## Diagonal and off-diagonal terms -/

/-- The diagonal correlation is exactly V. -/
lemma bilinearCorr_diag
    (V : ℕ) (Y : ℝ) (r : ℕ) :
    bilinearCorr V Y r r = (V : ℝ) := by
  have hphase : bilinearPairCoeff Y r r = 0 := by
    simp [bilinearPairCoeff]

  have hzero : ee 0 = 1 := by
    simp [ee]

  calc
    bilinearCorr V Y r r =
        ‖∑ v ∈ Ioc V (2 * V), (1 : ℂ)‖ := by
      unfold bilinearCorr
      simp only [hphase, zero_div, hzero]
    _ = ‖((Ioc V (2 * V)).card : ℂ)‖ := by
      simp
    _ = (V : ℝ) := by
      rw [Complex.norm_natCast, card_dyadic_Ioc]

/-- Bound each row of a correlation matrix by its
diagonal plus a uniform bound for all other entries.

We deliberately allow one extra off-diagonal term.
This avoids introducing card(Rs)-1 into the estimates.
-/
lemma bilinearCorr_row_bound
    (Rs : Finset ℕ)
    (V : ℕ)
    (Y eps : ℝ)
    (heps : 0 ≤ eps)
    (hoff :
      ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs,
        r₁ ≠ r₂ →
          bilinearCorr V Y r₁ r₂ ≤ (V : ℝ) * eps)
    (r : ℕ) (hr : r ∈ Rs) :
    (∑ r' ∈ Rs, bilinearCorr V Y r r') ≤
      (V : ℝ) +
        (Rs.card : ℝ) * ((V : ℝ) * eps) := by
  classical

  have hVe : 0 ≤ (V : ℝ) * eps :=
    mul_nonneg (Nat.cast_nonneg _) heps

  have hdiag :
      (∑ r' ∈ Rs,
        if r' = r then (V : ℝ) else 0) =
          (V : ℝ) := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' hr' hne
      simp [hne]
    · intro hn
      exact (hn hr).elim

  calc
    (∑ r' ∈ Rs, bilinearCorr V Y r r') ≤
        ∑ r' ∈ Rs,
          ((if r' = r then (V : ℝ) else 0) +
            (V : ℝ) * eps) := by
      apply Finset.sum_le_sum
      intro r' hr'

      by_cases h : r' = r
      · subst r'
        rw [if_pos rfl, bilinearCorr_diag]
        linarith
      · rw [if_neg h, zero_add]
        exact hoff r hr r' hr' (Ne.symm h)
    _ = (V : ℝ) +
        (Rs.card : ℝ) * ((V : ℝ) * eps) := by
      rw [Finset.sum_add_distrib, hdiag,
        Finset.sum_const, nsmul_eq_mul]

/-- Sum the row bounds. -/
lemma bilinearCorr_sum_bound
    (Rs : Finset ℕ)
    (V : ℕ)
    (Y eps : ℝ)
    (heps : 0 ≤ eps)
    (hoff :
      ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs,
        r₁ ≠ r₂ →
          bilinearCorr V Y r₁ r₂ ≤ (V : ℝ) * eps) :
    (∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
      bilinearCorr V Y r₁ r₂) ≤
        (Rs.card : ℝ) * (V : ℝ) +
          (Rs.card : ℝ) ^ 2 * (V : ℝ) * eps := by
  calc
    (∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
      bilinearCorr V Y r₁ r₂) ≤
        ∑ r₁ ∈ Rs,
          ((V : ℝ) +
            (Rs.card : ℝ) * ((V : ℝ) * eps)) := by
      apply Finset.sum_le_sum
      intro r₁ hr₁
      exact bilinearCorr_row_bound Rs V Y eps
        heps hoff r₁ hr₁
    _ = (Rs.card : ℝ) * (V : ℝ) +
          (Rs.card : ℝ) ^ 2 * (V : ℝ) * eps := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Replace the cardinality of Rs by an upper bound R. -/
lemma bilinearCorr_sum_bound_card
    (Rs : Finset ℕ)
    (R V : ℕ)
    (Y eps : ℝ)
    (hcard : Rs.card ≤ R)
    (heps : 0 ≤ eps)
    (hoff :
      ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs,
        r₁ ≠ r₂ →
          bilinearCorr V Y r₁ r₂ ≤ (V : ℝ) * eps) :
    (∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
      bilinearCorr V Y r₁ r₂) ≤
        (R : ℝ) * (V : ℝ) +
          (R : ℝ) ^ 2 * (V : ℝ) * eps := by
  have hc : (Rs.card : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast hcard

  have hc2 : (Rs.card : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    gcongr

  have h1 :
      (Rs.card : ℝ) * (V : ℝ) ≤
        (R : ℝ) * (V : ℝ) :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

  have h2 :
      (Rs.card : ℝ) ^ 2 * (V : ℝ) * eps ≤
        (R : ℝ) ^ 2 * (V : ℝ) * eps := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc2
        (Nat.cast_nonneg _))
      heps

  exact (bilinearCorr_sum_bound Rs V Y eps heps hoff).trans
    (add_le_add h1 h2)

/-! ## Final second-moment bound -/

/-- The exact estimate used in Step 22 of the written proof:

  |S|² ≤ D² (R V² + R² V² eps),

provided each off-diagonal reciprocal correlation
has norm at most V*eps.
-/
theorem bilinearBlock_sq_bound
    (Rs : Finset ℕ)
    (R V : ℕ)
    (A : ℕ → ℝ)
    (D Y eps : ℝ)
    (hD : 0 ≤ D)
    (heps : 0 ≤ eps)
    (hcard : Rs.card ≤ R)
    (hR : ∀ r ∈ Rs, 0 < r)
    (hA :
      ∀ v ∈ Ioc V (2 * V),
        0 ≤ A v ∧ A v ≤ D)
    (hoff :
      ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs,
        r₁ ≠ r₂ →
          bilinearCorr V Y r₁ r₂ ≤ (V : ℝ) * eps) :
    ‖bilinearBlock Rs V A Y‖ ^ 2 ≤
      D ^ 2 *
        ((R : ℝ) * (V : ℝ) ^ 2 +
          (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * eps) := by
  have hmain :=
    bilinearBlock_le_corr Rs V A D Y hD hR hA

  have hcorr :=
    bilinearCorr_sum_bound_card Rs R V Y eps
      hcard heps hoff

  have hfactor :
      0 ≤ D ^ 2 * (V : ℝ) := by
    positivity

  calc
    ‖bilinearBlock Rs V A Y‖ ^ 2 ≤
        D ^ 2 * (V : ℝ) *
          ∑ r₁ ∈ Rs, ∑ r₂ ∈ Rs,
            bilinearCorr V Y r₁ r₂ := hmain
    _ ≤ D ^ 2 * (V : ℝ) *
        ((R : ℝ) * (V : ℝ) +
          (R : ℝ) ^ 2 * (V : ℝ) * eps) :=
      mul_le_mul_of_nonneg_left hcorr hfactor
    _ = D ^ 2 *
        ((R : ℝ) * (V : ℝ) ^ 2 +
          (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * eps) := by
      ring

/-! ## Uniform application of the reciprocal test -/

/-- Apply the reciprocal exponential-sum estimate
simultaneously to all off-diagonal pairs.

K is chosen before Rs, V, Y and the pair of rows.
This uniformity is essential for Layer.lean.
-/
theorem bilinear_offdiag_vdc
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (Rs : Finset ℕ) (V : ℕ) (Y : ℝ),
        q ≤ V →
        Y ≠ 0 →
        (∀ r ∈ Rs, 0 < r) →
        ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs,
          r₁ ≠ r₂ →
          bilinearCorr V Y r₁ r₂ ≤
            K * ((V : ℝ) *
              (recipBlockLam q V
                (bilinearPairCoeff Y r₁ r₂)) ^ (αq q) +
              (V : ℝ) ^ (1 - βq q) *
                (recipBlockLam q V
                  (bilinearPairCoeff Y r₁ r₂)) ^ (-(αq q))) := by
  obtain ⟨K, hK, htest⟩ := recip_Ioc_vdc q hq

  refine ⟨K, hK, ?_⟩

  intro Rs V Y hqV hY hR r₁ hr₁ r₂ hr₂ hne

  have hC :
      bilinearPairCoeff Y r₁ r₂ ≠ 0 :=
    bilinearPairCoeff_ne_zero Y hY r₁ r₂
      (hR r₁ hr₁) (hR r₂ hr₂) hne

  unfold bilinearCorr

  exact htest V (bilinearPairCoeff Y r₁ r₂) hqV hC

/-! ## Extracting a square-root saving -/

/-- Abstract final step.

If 1/R ≤ d and eps ≤ E*d, the second moment gives

  |S|² ≤ D² (1+E) R² V² d.

This separates the analytic exponent calculations from
the finite-sum arguments.
-/
theorem bilinearBlock_sq_saving
    (Rs : Finset ℕ)
    (R V : ℕ)
    (A : ℕ → ℝ)
    (D Y eps d E : ℝ)
    (hD : 0 ≤ D)
    (heps : 0 ≤ eps)
    (hd : 0 ≤ d)
    (hE : 0 ≤ E)
    (hRpos : 0 < R)
    (hcard : Rs.card ≤ R)
    (hR : ∀ r ∈ Rs, 0 < r)
    (hA :
      ∀ v ∈ Ioc V (2 * V),
        0 ≤ A v ∧ A v ≤ D)
    (hoff :
      ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs,
        r₁ ≠ r₂ →
          bilinearCorr V Y r₁ r₂ ≤ (V : ℝ) * eps)
    (hdiag : 1 / (R : ℝ) ≤ d)
    (herr : eps ≤ E * d) :
    ‖bilinearBlock Rs V A Y‖ ^ 2 ≤
      D ^ 2 * (1 + E) *
        (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * d := by
  have hmain :=
    bilinearBlock_sq_bound Rs R V A D Y eps
      hD heps hcard hR hA hoff

  have hRp : 0 < (R : ℝ) := by
    exact_mod_cast hRpos

  have hfactor :
      0 ≤ (R : ℝ) ^ 2 * (V : ℝ) ^ 2 := by
    positivity

  have hrewrite :
      (R : ℝ) * (V : ℝ) ^ 2 =
        ((R : ℝ) ^ 2 * (V : ℝ) ^ 2) *
          (1 / (R : ℝ)) := by
    field_simp [hRp.ne'] <;> ring

  have hdiag' :
      (R : ℝ) * (V : ℝ) ^ 2 ≤
        ((R : ℝ) ^ 2 * (V : ℝ) ^ 2) * d := by
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left hdiag hfactor

  have hoff' :
      (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * eps ≤
        ((R : ℝ) ^ 2 * (V : ℝ) ^ 2) * (E * d) :=
    mul_le_mul_of_nonneg_left herr hfactor

  calc
    ‖bilinearBlock Rs V A Y‖ ^ 2 ≤
        D ^ 2 *
          ((R : ℝ) * (V : ℝ) ^ 2 +
            (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * eps) := hmain
    _ ≤ D ^ 2 *
        (((R : ℝ) ^ 2 * (V : ℝ) ^ 2) * d +
          ((R : ℝ) ^ 2 * (V : ℝ) ^ 2) * (E * d)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hdiag' hoff') (sq_nonneg D)
    _ = D ^ 2 * (1 + E) *
        (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * d := by
      ring

/-- Extract the square root without losing any additional
power beyond the usual factor 1/2 in the exponent. -/
theorem bilinearBlock_norm_saving
    (Rs : Finset ℕ)
    (R V : ℕ)
    (A : ℕ → ℝ)
    (D Y eps d E : ℝ)
    (hD : 0 ≤ D)
    (heps : 0 ≤ eps)
    (hd : 0 ≤ d)
    (hE : 0 ≤ E)
    (hRpos : 0 < R)
    (hcard : Rs.card ≤ R)
    (hR : ∀ r ∈ Rs, 0 < r)
    (hA :
      ∀ v ∈ Ioc V (2 * V),
        0 ≤ A v ∧ A v ≤ D)
    (hoff :
      ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs,
        r₁ ≠ r₂ →
          bilinearCorr V Y r₁ r₂ ≤ (V : ℝ) * eps)
    (hdiag : 1 / (R : ℝ) ≤ d)
    (herr : eps ≤ E * d) :
    ‖bilinearBlock Rs V A Y‖ ≤
      D * Real.sqrt (1 + E) *
        (R : ℝ) * (V : ℝ) * Real.sqrt d := by
  have hmain :=
    bilinearBlock_sq_saving Rs R V A D Y eps d E
      hD heps hd hE hRpos hcard hR hA hoff hdiag herr

  have hE1 : 0 ≤ 1 + E := by
    linarith

  have hsqE : Real.sqrt (1 + E) ^ 2 = 1 + E :=
    Real.sq_sqrt hE1

  have hsqd : Real.sqrt d ^ 2 = d :=
    Real.sq_sqrt hd

  have hrewrite :
      (D * Real.sqrt (1 + E) *
        (R : ℝ) * (V : ℝ) * Real.sqrt d) ^ 2 =
          D ^ 2 * (1 + E) *
            (R : ℝ) ^ 2 * (V : ℝ) ^ 2 * d := by
    calc
      _ = D ^ 2 * Real.sqrt (1 + E) ^ 2 *
          (R : ℝ) ^ 2 * (V : ℝ) ^ 2 *
            Real.sqrt d ^ 2 := by ring
      _ = _ := by rw [hsqE, hsqd]

  rw [← hrewrite] at hmain

  exact le_of_pow_le_pow_left₀
    two_ne_zero (by positivity) hmain

end

end ThmA

end ThmA_Bilinear

section ThmA_Primes

open Finset Filter Asymptotics
open scoped BigOperators Topology Asymptotics

namespace ThmA
noncomputable section

/-- The only prime-distribution hypothesis used in this development. -/
abbrev ThetaPNT : Prop := Chebyshev.theta ~[atTop] (id : ℝ → ℝ)

/-- Primes in a half-open real interval. -/
def primesIoc (x y : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊y⌋₊).filter (fun p => x < (p : ℝ))

lemma mem_primesIoc {x y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p ∈ primesIoc x y ↔ Nat.Prime p ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [primesIoc, mem_filter, Nat.mem_primesLE]
  rw [Nat.le_floor_iff hy] -- CHECK
  tauto

/-- The strict band in the original statement. -/
def primeBand (t : ℕ) (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊(t : ℝ) ^ b⌋₊).filter
    (fun p => (t : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) < (t : ℝ) ^ b)

lemma mem_primeBand {t p : ℕ} {a b : ℝ} :
    p ∈ primeBand t a b ↔
      Nat.Prime p ∧ (t : ℝ) ^ a < (p : ℝ) ∧ (p : ℝ) < (t : ℝ) ^ b := by
  simp only [primeBand, mem_filter, Nat.mem_primesLE]
  rw [Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)] -- CHECK
  constructor
  · rintro ⟨⟨_, hp⟩, ha, hb⟩
    exact ⟨hp, ha, hb⟩
  · rintro ⟨hp, ha, hb⟩
    exact ⟨⟨hb.le, hp⟩, ha, hb⟩

def reciprocalMass (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

lemma reciprocalMass_nonneg (P : Finset ℕ) : 0 ≤ reciprocalMass P := by
  unfold reciprocalMass
  exact sum_nonneg (fun _ _ => by positivity)

lemma reciprocalMass_mono {P Q : Finset ℕ} (h : P ⊆ Q) :
    reciprocalMass P ≤ reciprocalMass Q := by
  unfold reciprocalMass
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

lemma theta_eventual_bounds (hθ : ThetaPNT) :
    ∀ᶠ x : ℝ in atTop, 7/8 * x ≤ Chebyshev.theta x ∧
      Chebyshev.theta x ≤ 9/8 * x := by
  have hn : ∀ᶠ x : ℝ in atTop, (id x : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (lt_of_lt_of_le zero_lt_one hx).ne'
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hn).mp hθ
  have hlo := ht.eventually (lt_mem_nhds (show (7/8 : ℝ) < 1 by norm_num))
  have hhi := ht.eventually (gt_mem_nhds (show (1 : ℝ) < 9/8 by norm_num))
  filter_upwards [hlo, hhi, eventually_ge_atTop (1 : ℝ)] with x hl hh hx
  have hx0 : 0 < x := by linarith
  change (7/8 : ℝ) < Chebyshev.theta x / x at hl
  change Chebyshev.theta x / x < (9/8 : ℝ) at hh
  exact ⟨((lt_div_iff₀ hx0).mp hl).le, ((div_lt_iff₀ hx0).mp hh).le⟩

lemma theta_difference (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (∑ p ∈ primesIoc x y, Real.log (p : ℝ)) =
      Chebyshev.theta y - Chebyshev.theta x := by
  have hy : 0 ≤ y := hx.trans hxy
  have hs : Nat.primesLE ⌊y⌋₊ =
      Nat.primesLE ⌊x⌋₊ ∪ primesIoc x y := by
    ext p
    simp only [mem_union, Nat.mem_primesLE, mem_primesIoc hy]
    rw [Nat.le_floor_iff hx, Nat.le_floor_iff hy] -- CHECK
    constructor
    · rintro ⟨hp, hpr⟩
      by_cases h : (p : ℝ) ≤ x
      · exact Or.inl ⟨h, hpr⟩
      · exact Or.inr ⟨hpr, lt_of_not_ge h, hp⟩
    · rintro (⟨hp, hpr⟩ | ⟨hpr, _, hp⟩)
      · exact ⟨hp.trans hxy, hpr⟩
      · exact ⟨hp, hpr⟩
  have hd : Disjoint (Nat.primesLE ⌊x⌋₊) (primesIoc x y) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h₁ := (Nat.mem_primesLE.mp hp).1
    have h₂ := ((mem_primesIoc hy).mp hq).2.1
    have h₃ := (Nat.le_floor_iff hx).mp h₁
    exact (not_lt_of_ge h₃) h₂
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
    hs, Finset.sum_union hd]
  ring

/-- A single doubling interval contributes at least 1/(8 log T).
The weak constants deliberately leave slack. -/
lemma doubling_mass (x T : ℝ) (hx : 1 ≤ x) (hT : 2*x ≤ T)
    (hl : 7/8 * (2*x) ≤ Chebyshev.theta (2*x))
    (hu : Chebyshev.theta x ≤ 9/8*x) :
    1 / (8 * Real.log T) ≤ reciprocalMass (primesIoc x (2*x)) := by
  have hT1 : 1 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos hT1
  have hx0 : 0 < x := by linarith
  have hθ : x/2 ≤ ∑ p ∈ primesIoc x (2*x), Real.log (p : ℝ) := by
    rw [theta_difference x (2*x) hx0.le (by linarith)]
    linarith
  have hs : (∑ p ∈ primesIoc x (2*x), Real.log (p : ℝ)) ≤
      (2*x * Real.log T) * reciprocalMass (primesIoc x (2*x)) := by
    unfold reciprocalMass
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpr, _, hpU⟩ := (mem_primesIoc (by positivity : 0 ≤ 2*x)).mp hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlogp : Real.log (p : ℝ) ≤ Real.log T :=
      Real.log_le_log hp0 (hpU.trans hT)
    calc
      Real.log (p : ℝ) ≤ Real.log T := hlogp
      _ = ((p : ℝ) * Real.log T) * (1 / (p : ℝ)) := by
        field_simp [hp0.ne']
      _ ≤ (2*x * Real.log T) * (1 / (p : ℝ)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpU hlog.le) (by positivity)
  have hden : 0 < 2*x * Real.log T := by positivity
  have hdiv := (div_le_iff₀ hden).mpr (hθ.trans (hs.trans_eq (mul_comm _ _)))
  have he : x/2 / (2*x*Real.log T) = 1/(4*Real.log T) := by
    field_simp [hx0.ne', hlog.ne'] <;> ring
  rw [he] at hdiv
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (show 4*Real.log T ≤ 8*Real.log T by linarith)).trans hdiv

lemma primesIoc_split (x y z : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z) :
    reciprocalMass (primesIoc x z) =
      reciprocalMass (primesIoc x y) + reciprocalMass (primesIoc y z) := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have he : primesIoc x z = primesIoc x y ∪ primesIoc y z := by
    ext p
    simp only [mem_union, mem_primesIoc hy, mem_primesIoc hz]
    constructor
    · rintro ⟨hp, hpx, hpz⟩
      by_cases h : (p : ℝ) ≤ y
      · exact Or.inl ⟨hp, hpx, h⟩
      · exact Or.inr ⟨hp, lt_of_not_ge h, hpz⟩
    · rintro (⟨hp, hpx, hpy⟩ | ⟨hp, hpy, hpz⟩)
      · exact ⟨hp, hpx, hpy.trans hyz⟩
      · exact ⟨hp, hxy.trans_lt hpy, hpz⟩
  have hd : Disjoint (primesIoc x y) (primesIoc y z) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge ((mem_primesIoc hy).mp hp).2.2)
      ((mem_primesIoc hz).mp hq).2.1
  unfold reciprocalMass
  rw [he, sum_union hd]

lemma many_doublings (X T : ℝ) (m : ℕ) (hX : 1 ≤ X)
    (hT : X * (2:ℝ)^m ≤ T) (hT1 : 1 < T)
    (hθ : ∀ x ≥ X, 7/8*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 9/8*x) :
    (m : ℝ) / (8 * Real.log T) ≤ reciprocalMass (primesIoc X (X * (2:ℝ)^m)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_div]
    exact reciprocalMass_nonneg _
  | succ m ih =>
    let x := X * (2:ℝ)^m
    have hx : X ≤ x := by
      dsimp [x]
      calc
        X = X*1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by linarith)
    have he : X * (2:ℝ)^(m+1) = 2*x := by dsimp [x]; rw [pow_succ]; ring
    have h2x : 2*x ≤ T := by rw [← he]; exact hT
    have hx1 : 1 ≤ x := hX.trans hx
    have hxT : x ≤ T := (show x ≤ 2*x by linarith).trans h2x
    have hprev := ih hxT
    have hstep := doubling_mass x T hx1 h2x (hθ (2*x) (by linarith)).1 (hθ x hx).2
    rw [he, primesIoc_split X x (2*x) (by linarith) hx (by linarith)]
    push_cast
    rw [add_div]
    exact add_le_add hprev hstep

/-- Fixed power band has positive reciprocal mass. No Mertens input. -/
theorem primes_band_mass (hθ : ThetaPNT) (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, c ≤ reciprocalMass (primeBand t a b) := by
  let d : ℝ := (b-a)/2
  have hd : 0 < d := by dsimp [d]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨U, hU⟩ := eventually_atTop.1 (theta_eventual_bounds hθ)
  refine ⟨d/(16*Real.log 2), by positivity, ?_⟩
  have hcast : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hX : Tendsto (fun t : ℕ => (t : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp hcast -- CHECK
  have hlog : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp hcast
  filter_upwards [eventually_ge_atTop (2:ℕ), hX.eventually_ge_atTop (max 1 U),
    hlog.eventually_ge_atTop (2*Real.log 2/d)] with t ht hXt hlt
  let T : ℝ := t
  let X : ℝ := T^a
  let z : ℝ := d*Real.log T/Real.log 2
  let m : ℕ := ⌊z⌋₊
  have hT : 1 < T := by dsimp [T]; exact_mod_cast (show 1 < t by omega)
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hlT := Real.log_pos hT
  have hz : 2 ≤ z := by
    dsimp [z]
    apply (le_div_iff₀ hlog2).2
    have hh := (div_le_iff₀ hd).mp hlt
    linarith
  have hmlo : z/2 ≤ (m : ℝ) := by
    have hh : z < (m : ℝ)+1 := Nat.lt_floor_add_one z -- CHECK
    linarith
  have hmhi : (m : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hpow : (2:ℝ)^m ≤ T^d := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos hT0]
    apply Real.exp_le_exp.mpr
    have hh := (le_div_iff₀ hlog2).mp hmhi
    linarith only [hh]
  have hXd : X*(2:ℝ)^m ≤ T^(a+d) := by
    dsimp [X]
    rw [Real.rpow_add hT0]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)
  have hstrict : X*(2:ℝ)^m < T^b := hXd.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt hT (by dsimp [d]; linarith))
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXt
  have hXT : X*(2:ℝ)^m ≤ T := hstrict.le.trans
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT.le hb.le)
  have hθX : ∀ x ≥ X, 7/8*x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ 9/8*x :=
    fun x hx => hU x ((le_max_right 1 U).trans (hXt.trans hx))
  have hm := many_doublings X T m hX1 hXT hT hθX
  have hs : primesIoc X (X*(2:ℝ)^m) ⊆ primeBand t a b := by
    intro p hp
    obtain ⟨hpr, hpl, hpu⟩ := (mem_primesIoc (by positivity : 0 ≤ X*(2:ℝ)^m)).mp hp
    exact mem_primeBand.mpr ⟨hpr, hpl, hpu.trans_lt hstrict⟩
  apply le_trans _ (hm.trans (reciprocalMass_mono hs))
  apply (le_div_iff₀ (by positivity : 0 < 8*Real.log T)).2
  have he : d/(16*Real.log 2) * (8*Real.log T) = z/2 := by
    dsimp [z]
    field_simp [hlog2.ne'] <;> ring
  rw [he]
  exact hmlo

end
end ThmA

end ThmA_Primes

section ThmA_Count

open Finset Filter
open scoped BigOperators

namespace ThmA

-- Exactly the definitions from formal-conjectures.
def smoothComponent (t n : ℕ) : ℕ := (n.primeFactorsList.filter (· < t)).prod
def f (n t : ℕ) : ℕ := ((Finset.Icc (n + 1) (n + t)).image (smoothComponent t)).card

noncomputable section

lemma smoothComponent_dvd (t m : ℕ) (hm : m ≠ 0) : smoothComponent t m ∣ m := by
  unfold smoothComponent
  conv_rhs => rw [← Nat.prod_primeFactorsList hm]
  exact List.Sublist.prod_dvd_prod (List.filter_sublist (l := m.primeFactorsList))

lemma dvd_smoothComponent (t d m : ℕ) (hm : m ≠ 0) (hd : d ∣ m)
    (hsmall : ∀ p ∈ d.primeFactorsList, p < t) : d ∣ smoothComponent t m := by
  have hd0 : d ≠ 0 := by
    intro h; subst d; exact hm (by simpa using hd)
  have hs := (Nat.primeFactorsList_sublist_of_dvd hd hm).filter (· < t)
  have he : d.primeFactorsList.filter (· < t) = d.primeFactorsList := by
    apply List.filter_eq_self.mpr -- CHECK
    intro p hp
    simpa using hsmall p hp
  rw [he] at hs
  have hh := hs.prod_dvd_prod
  rwa [Nat.prod_primeFactorsList hd0] at hh

/-- The ordered words, including repetitions, of a given length. -/
def consEmbedding : ℕ × List ℕ ↪ List ℕ where
  toFun x := x.1 :: x.2
  inj' := by
    rintro ⟨p,l⟩ ⟨r,w⟩ h
    simp at h
    exact Prod.ext h.1 h.2

def words (P : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (P ×ˢ words P k).map consEmbedding

lemma mem_words {P : Finset ℕ} {k : ℕ} {w : List ℕ} :
    w ∈ words P k ↔ w.length = k ∧ ∀ p ∈ w, p ∈ P := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    constructor
    · intro hw
      change w ∈ (P ×ˢ words P k).map consEmbedding at hw
      obtain ⟨⟨r,z⟩,hrz,he⟩ := mem_map.mp hw
      obtain ⟨hr,hz⟩ := mem_product.mp hrz
      change r::z = w at he
      subst w
      obtain ⟨hlen,hall⟩ := ih.mp hz
      refine ⟨by simp [hlen],?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with he | hp
      · subst p; exact hr
      · exact hall p hp
    · rintro ⟨hlen,hall⟩
      cases w with
      | nil => simp at hlen
      | cons r z =>
        have hr : r ∈ P := hall r (by simp)
        have hz : z ∈ words P k := ih.mpr ⟨by simpa using hlen, fun p hp => hall p (by simp [hp])⟩
        change r::z ∈ (P ×ˢ words P k).map consEmbedding
        exact mem_map.mpr ⟨(r,z),mem_product.mpr ⟨hr,hz⟩,rfl⟩

lemma card_words (P : Finset ℕ) (k : ℕ) : (words P k).card = P.card ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih => simp [words, ih, pow_succ, mul_comm]

lemma sum_words_succ {G : Type*} [AddCommMonoid G] (P : Finset ℕ) (k : ℕ)
    (F : List ℕ → G) :
    (∑ w ∈ words P (k+1), F w) = ∑ r ∈ P, ∑ w ∈ words P k, F (r::w) := by
  rw [words, Finset.sum_map, Finset.sum_product]
  rfl

lemma words_mono {P Q : Finset ℕ} (h : P ⊆ Q) (k : ℕ) : words P k ⊆ words Q k := by
  intro w hw
  obtain ⟨hl,ha⟩ := mem_words.mp hw
  exact mem_words.mpr ⟨hl,fun p hp => h (ha p hp)⟩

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

lemma list_prod_bounds (w : List ℕ) (lo hi : ℝ) (hlo : 0 ≤ lo)
    (h : ∀ p ∈ w, lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi) :
    lo ^ w.length ≤ (w.prod : ℝ) ∧ (w.prod : ℝ) ≤ hi ^ w.length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    obtain ⟨hpL,hpU⟩ := h p (by simp)
    obtain ⟨hwL,hwU⟩ := ih (fun r hr => h r (by simp [hr]))
    have hhi : 0 ≤ hi := hlo.trans (hpL.trans hpU)
    simp only [List.prod_cons, List.length_cons, Nat.cast_mul, pow_succ]
    constructor
    · simpa [mul_comm] using mul_le_mul hwL hpL hlo (by positivity : 0 ≤ (w.prod : ℝ))
    · simpa [mul_comm] using mul_le_mul hwU hpU (by positivity : 0 ≤ (p : ℝ)) (by positivity : 0 ≤ hi ^ w.length)

lemma words_prod_bounds (P : Finset ℕ) (k : ℕ) (lo hi : ℝ) (hlo : 0 ≤ lo)
    (hP : ∀ p ∈ P, lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi)
    (w : List ℕ) (hw : w ∈ words P k) :
    lo ^ k ≤ (w.prod : ℝ) ∧ (w.prod : ℝ) ≤ hi ^ k := by
  obtain ⟨hl,ha⟩ := mem_words.mp hw
  simpa [hl] using list_prod_bounds w lo hi hlo (fun p hp => hP p (ha p hp))

lemma words_prod_smooth (P : Finset ℕ) (k t : ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p < t) (w : List ℕ) (hw : w ∈ words P k) :
    ∀ p ∈ w.prod.primeFactorsList, p < t := by
  obtain ⟨_,ha⟩ := mem_words.mp hw
  have hpr : ∀ p ∈ w, Nat.Prime p := fun p hp => (hP p (ha p hp)).1
  have hperm := Nat.primeFactorsList_unique (n := w.prod) (l := w) rfl hpr
  intro p hp
  exact (hP p (ha p (hperm.mem_iff.mpr hp))).2 -- CHECK orientation of Perm

lemma word_mass (P : Finset ℕ) (k : ℕ) :
    (∑ w ∈ words P k, (1 : ℝ)/(w.prod : ℝ)) = reciprocalMass P ^ k := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    rw [sum_words_succ, pow_succ, mul_comm (reciprocalMass P ^ k), reciprocalMass, Finset.sum_mul]
    apply sum_congr rfl
    intro r hr
    change (∑ w ∈ words P k, (1:ℝ)/((r::w).prod:ℝ)) =
      (1/(r:ℝ)) * reciprocalMass P ^ k
    rw [← ih, Finset.mul_sum]
    apply sum_congr rfl
    intro w hw
    simp only [List.prod_cons, Nat.cast_mul]
    simp only [one_div, mul_inv]

/-- Filtered large prime factors of a number, retaining multiplicity. -/
def largeFactors (m : ℕ) (L : ℝ) : List ℕ := m.primeFactorsList.filter (fun p => L ≤ (p : ℝ))

lemma largeFactors_length_le (m J : ℕ) (L : ℝ) (hm : m ≠ 0)
    (hL : 1 < L) (hsize : (m : ℝ) < L ^ (J+1)) :
    (largeFactors m L).length ≤ J := by
  let w := largeFactors m L
  have hs : w.Sublist m.primeFactorsList := List.filter_sublist
  have hd : w.prod ∣ m := by
    rw [← Nat.prod_primeFactorsList hm]
    exact hs.prod_dvd_prod
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hp : (w.prod : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hmpos hd
  have hb : ∀ p ∈ w, L ≤ (p : ℝ) ∧ (p : ℝ) ≤ (m : ℝ) := by
    intro p h
    have hh := List.mem_filter.mp h
    exact ⟨by simpa using hh.2, by exact_mod_cast Nat.le_of_mem_primeFactorsList hh.1⟩
  have hlow := (list_prod_bounds w L (m:ℝ) (by linarith) hb).1
  by_contra! hbad
  have hpow : L^(J+1) ≤ L^w.length := pow_le_pow_right₀ hL.le (by show J + 1 ≤ (largeFactors m L).length; omega)
  exact (not_lt_of_ge (hpow.trans (hlow.trans hp))) hsize

/-- The words with product dividing m are contained in the words on its
large prime factors. Thus at most J^k such words occur. -/
lemma words_dvd_card_le (P : Finset ℕ) (k m J : ℕ) (L : ℝ)
    (hm : m ≠ 0) (hL : 1 < L) (hsize : (m : ℝ) < L ^ (J+1))
    (hP : ∀ p ∈ P, Nat.Prime p ∧ L ≤ (p : ℝ)) :
    ((words P k).filter (fun w => w.prod ∣ m)).card ≤ J^k := by
  let Q := (largeFactors m L).toFinset
  have hQ : Q.card ≤ J :=
    (List.toFinset_card_le _).trans (largeFactors_length_le m J L hm hL hsize) -- CHECK
  have hsub : (words P k).filter (fun w => w.prod ∣ m) ⊆ words Q k := by
    intro w hw
    obtain ⟨hw,hd⟩ := mem_filter.mp hw
    obtain ⟨hlen,ha⟩ := mem_words.mp hw
    apply mem_words.mpr
    refine ⟨hlen,?_⟩
    intro p hp
    have hpr := hP p (ha p hp)
    have hpdiv : p ∣ m := (list_mem_dvd_prod' w p hp).trans hd
    have hmem := (Nat.mem_primeFactorsList_iff_dvd hm hpr.1).mpr hpdiv
    change p ∈ (largeFactors m L).toFinset
    simp only [List.mem_toFinset, largeFactors, List.mem_filter]
    exact ⟨hmem, by simpa using hpr.2⟩
  exact (card_le_card hsub).trans (by rw [card_words]; exact Nat.pow_le_pow_left hQ k)

lemma heavy_inj (n t : ℕ) : Set.InjOn (smoothComponent t)
    {m : ℕ | m ∈ Icc (n+1) (n+t) ∧ t < smoothComponent t m} := by
  intro m hm l hl he
  have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm.1).1; omega
  have hl0 : l ≠ 0 := by have := (mem_Icc.mp hl.1).1; omega
  have hd₁ := smoothComponent_dvd t m hm0
  have hd₂ := smoothComponent_dvd t l hl0
  rw [← he] at hd₂
  have hs : t < smoothComponent t m := hm.2
  have hmI := mem_Icc.mp hm.1
  have hlI := mem_Icc.mp hl.1
  rcases le_total m l with h | h
  · have hd := Nat.dvd_sub hd₂ hd₁
    by_contra hne
    have hpos : 0 < l-m := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega
  · have hd := Nat.dvd_sub hd₁ hd₂
    by_contra hne
    have hpos : 0 < m-l := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega

/-- Number of incidences for the ordered prime tuples. -/
def incidence (P : Finset ℕ) (k n t : ℕ) : ℕ :=
  ∑ w ∈ words P k, ((Icc (n+1) (n+t)).filter (fun m => w.prod ∣ m)).card

/-- Double counting reduces the desired theorem to a lower bound for incidence. -/
theorem incidence_le_f (P : Finset ℕ) (k n t J : ℕ) (L : ℝ)
    (hL : 1 < L)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p < t ∧ L ≤ (p : ℝ))
    (hprod : ∀ w ∈ words P k, t < w.prod)
    (hsize : ((n+t : ℕ) : ℝ) < L ^ (J+1)) :
    incidence P k n t ≤ J^k * f n t := by
  classical
  let I := Icc (n+1) (n+t)
  let W := words P k
  let H := I.filter (fun m => t < smoothComponent t m)
  have hcard : H.card ≤ f n t := by
    have hinj : Set.InjOn (smoothComponent t) (↑H : Set ℕ) := by
      intro x hx y hy he
      exact heavy_inj n t (mem_filter.mp hx) (mem_filter.mp hy) he
    rw [← Finset.card_image_of_injOn hinj]
    exact card_le_card (image_subset_image (filter_subset _ _))
  have hex : ∀ m ∈ I, ((W.filter (fun w => w.prod ∣ m)).card) ≤
      if m ∈ H then J^k else 0 := by
    intro m hm
    have hmI := mem_Icc.mp hm
    have hm0 : m ≠ 0 := by omega
    by_cases h : m ∈ H
    · rw [if_pos h]
      exact words_dvd_card_le P k m J L hm0 hL
        ((by exact_mod_cast hmI.2 : (m:ℝ) ≤ ((n+t:ℕ):ℝ)).trans_lt hsize)
        (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2⟩)
    · rw [if_neg h]
      have he : W.filter (fun w => w.prod ∣ m) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hw,hd⟩ := mem_filter.mp hw
        have hs := dvd_smoothComponent t w.prod m hm0 hd
          (words_prod_smooth P k t (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) w hw)
        have hsc0 : 0 < smoothComponent t m := by
          unfold smoothComponent
          apply list_prod_pos'
          intro p hp
          exact Nat.pos_of_mem_primeFactorsList (List.mem_filter.mp hp).1
        exact h (mem_filter.mpr ⟨hm,(hprod w hw).trans_le (Nat.le_of_dvd hsc0 hs)⟩)
      simp [he]
  unfold incidence
  change (∑ w ∈ W, (I.filter (fun m => w.prod ∣ m)).card) ≤ _
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ m ∈ I, (W.filter (fun w => w.prod ∣ m)).card := by simp only [Finset.card_filter]
    _ ≤ ∑ m ∈ I, if m ∈ H then J^k else 0 := sum_le_sum hex
    _ = H.card * J^k := by
      rw [← Finset.sum_filter]
      have he : I.filter (fun m => m ∈ H) = H := by
        ext m; simp only [H, mem_filter]; tauto
      rw [he]; simp
    _ ≤ J^k * f n t := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hcard

/-- The fractional part of n/d is exactly the normalized remainder. -/
lemma fract_nat_div (n d : ℕ) (hd : 0 < d) :
    Int.fract ((n:ℝ)/(d:ℝ)) = (n%d:ℕ)/(d:ℝ) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hmod : ((n%d:ℕ):ℝ) < (d:ℝ) := by exact_mod_cast Nat.mod_lt n hd
  have he : (n:ℝ)/(d:ℝ) = (n/d:ℕ) + (n%d:ℕ)/(d:ℝ) := by
    have hh : ((n%d:ℕ):ℝ) + (d:ℝ)*(n/d:ℕ) = (n:ℝ) := by exact_mod_cast Nat.mod_add_div n d
    field_simp [hdR.ne'] <;> linarith only [hh]
  rw [he, add_comm, Int.fract_add_natCast]
  exact Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hdR).mpr hmod⟩

lemma exists_multiple_iff_fract (n t d : ℕ) (hd : t < d) :
    (∃ m ∈ Icc (n+1) (n+t), d ∣ m) ↔
      1 - (t:ℝ)/(d:ℝ) ≤ Int.fract ((n:ℝ)/(d:ℝ)) := by
  have hd0 : 0 < d := by omega
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd0
  rw [fract_nat_div n d hd0]
  have he : (1 - (t:ℝ)/(d:ℝ) ≤ (n%d:ℕ)/(d:ℝ)) ↔ d ≤ t + n%d := by
    rw [show (1:ℝ) = (d:ℝ)/(d:ℝ) by exact (div_self hdR.ne').symm, ← sub_div, div_le_div_iff_of_pos_right hdR]
    constructor <;> intro h
    · exact_mod_cast (show (d:ℝ) ≤ (t:ℝ)+(n%d:ℕ) by linarith)
    · have h' : (d:ℝ) ≤ (t:ℝ)+(n%d:ℕ) := by exact_mod_cast h
      linarith
  rw [he]
  have hmod := Nat.mod_lt n hd0
  have hdiv := Nat.mod_add_div n d
  constructor
  · rintro ⟨m,hm,⟨j,rfl⟩⟩
    have hj : n/d < j := by
      by_contra! h
      have hh := Nat.mul_le_mul_left d h
      have hi := (mem_Icc.mp hm).1
      omega
    have hh := Nat.mul_le_mul_left d (show n/d+1 ≤ j by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    have hi := (mem_Icc.mp hm).2
    omega
  · intro h
    refine ⟨d*(n/d+1), mem_Icc.mpr ⟨?_,?_⟩, dvd_mul_right _ _⟩ <;>
      rw [Nat.mul_add, Nat.mul_one] <;> omega

lemma multiple_card_lower (n t d : ℕ) (hd : t < d) (s : ℝ)
    (hs : s ≤ (t:ℝ)/(d:ℝ)) :
    (if 1-s ≤ Int.fract ((n:ℝ)/(d:ℝ)) then (1:ℝ) else 0) ≤
      (((Icc (n+1) (n+t)).filter (fun m => d ∣ m)).card : ℝ) := by
  split_ifs with h
  · obtain ⟨m,hm,hdm⟩ := (exists_multiple_iff_fract n t d hd).mpr (by linarith)
    have hpos := Finset.card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,hdm⟩⟩
    exact_mod_cast hpos
  · positivity

end
end ThmA

end ThmA_Count

section ThmA_Layer

open Complex Finset Filter Asymptotics
open scoped BigOperators Topology Asymptotics

namespace ThmA
noncomputable section

/-! Dyadic bookkeeping, block minorization, uniform reciprocal estimates,
and the final layer theorem. -/

/-- The block of an integer m≥2 is (2^i,2^(i+1)]. -/
def blockIndex (m : ℕ) : ℕ := Nat.log 2 (m-1)
def blockBase (i : ℕ) : ℕ := 2^i

def blockIndices {X : Type*} (S : Finset X) (v : X → ℕ) : Finset ℕ :=
  S.image (fun w => blockIndex (v w))

def blockSlice {X : Type*} (S : Finset X) (v : X → ℕ) (i : ℕ) : Finset X :=
  S.filter (fun w => blockIndex (v w) = i)

lemma blockIndex_spec (m : ℕ) (hm : 2 ≤ m) :
    blockBase (blockIndex m) < m ∧ m ≤ 2*blockBase (blockIndex m) := by
  have h₁ := Nat.pow_log_le_self 2 (show m-1 ≠ 0 by omega)
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m-1)
  rw [pow_succ] at h₂
  unfold blockBase blockIndex
  omega

lemma slice_mem_Ioc {X : Type*} (S : Finset X) (v : X → ℕ) (i : ℕ)
    (h : ∀ w ∈ S, 2 ≤ v w) (w : X) (hw : w ∈ blockSlice S v i) :
    v w ∈ Ioc (blockBase i) (2*blockBase i) := by
  obtain ⟨hwS,hi⟩ := mem_filter.mp hw
  have hh := blockIndex_spec (v w) (h w hwS)
  rw [hi] at hh
  exact mem_Ioc.mpr hh

lemma sum_blockSlices {X G : Type*} [AddCommMonoid G] (S : Finset X) (v : X → ℕ) (F : X → G) :
    (∑ i ∈ blockIndices S v, ∑ w ∈ blockSlice S v i, F w) = ∑ w ∈ S, F w := by
  classical
  apply Finset.sum_fiberwise_of_maps_to
  intro w hw
  exact mem_image.mpr ⟨w,hw,rfl⟩

lemma sum_twoSlices {X Z G : Type*} [AddCommMonoid G]
    (S : Finset X) (W : Finset Z) (r : X → ℕ) (v : Z → ℕ) (F : X → Z → G) :
    (∑ i ∈ blockIndices S r, ∑ j ∈ blockIndices W v,
      ∑ x ∈ blockSlice S r i, ∑ z ∈ blockSlice W v j, F x z) =
        ∑ x ∈ S, ∑ z ∈ W, F x z := by
  classical
  calc
    _ = ∑ i ∈ blockIndices S r, ∑ x ∈ blockSlice S r i,
          ∑ j ∈ blockIndices W v, ∑ z ∈ blockSlice W v j, F x z := by
      apply sum_congr rfl
      intro i hi
      rw [sum_comm]
    _ = _ := by
      simp only [sum_blockSlices]

lemma block_bounds {X : Type*} (S : Finset X) (v : X → ℕ) (i : ℕ) (lo hi : ℝ)
    (h : ∀ w ∈ S, 2 ≤ v w ∧ lo ≤ (v w:ℝ) ∧ (v w:ℝ) ≤ hi)
    (hi' : i ∈ blockIndices S v) :
    lo/2 ≤ (blockBase i:ℝ) ∧ (blockBase i:ℝ) ≤ hi := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi'
  obtain ⟨hm,hlo,hhi⟩ := h w hw
  obtain ⟨hr,hr'⟩ := blockIndex_spec (v w) hm
  have hrR : (blockBase (blockIndex (v w)):ℝ) ≤ (v w:ℝ) := by exact_mod_cast hr.le
  have hr'R : (v w:ℝ) ≤ 2*(blockBase (blockIndex (v w)):ℝ) := by exact_mod_cast hr'
  exact ⟨by linarith, hrR.trans hhi⟩

lemma blockBase_pos (i : ℕ) : 0 < blockBase i := by unfold blockBase; positivity

lemma sum_range_block_sq (j : ℕ) :
    (∑ i ∈ range (j+1), (blockBase i:ℝ)^2) ≤ 2*(blockBase j:ℝ)^2 := by
  induction j with
  | zero => norm_num [blockBase]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have he : (blockBase (j+1):ℝ) = 2*(blockBase j:ℝ) := by
      simp [blockBase, pow_succ, mul_comm]
    rw [he]
    linarith only [ih, sq_nonneg (blockBase j:ℝ),
      show (2*(blockBase j:ℝ))^2 = 4*(blockBase j:ℝ)^2 by ring]

/-- Sum of squares of dyadic bases is geometric, not logarithmic. -/
lemma sum_blocks_sq (S : Finset ℕ) (U : ℝ) (hU : 0 ≤ U)
    (h : ∀ i ∈ S, (blockBase i:ℝ) ≤ U) :
    (∑ i ∈ S, (blockBase i:ℝ)^2) ≤ 2*U^2 := by
  classical
  by_cases hs : S.Nonempty
  · let j := S.max' hs
    have hj : j ∈ S := S.max'_mem hs
    have hsub : S ⊆ range (j+1) := by
      intro i hi
      have hh := S.le_max' i hi
      exact mem_range.mpr (by omega)
    calc
      _ ≤ ∑ i ∈ range (j+1), (blockBase i:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 2*(blockBase j:ℝ)^2 := sum_range_block_sq j
      _ ≤ 2*U^2 := by gcongr; exact h j hj
  · have he := not_nonempty_iff_eq_empty.mp hs
    simp [he] <;> positivity

lemma sum_block_products_sq (I J : Finset ℕ) (U W : ℝ) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hI : ∀ i ∈ I, (blockBase i:ℝ) ≤ U)
    (hJ : ∀ j ∈ J, (blockBase j:ℝ) ≤ W) :
    (∑ i ∈ I, ∑ j ∈ J, ((blockBase i:ℝ)*(blockBase j:ℝ))^2) ≤ 4*U^2*W^2 := by
  have he : (∑ i ∈ I, ∑ j ∈ J, ((blockBase i:ℝ)*(blockBase j:ℝ))^2) =
      (∑ i ∈ I, (blockBase i:ℝ)^2) * (∑ j ∈ J, (blockBase j:ℝ)^2) := by
    simp only [mul_pow, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  calc
    _ ≤ (2*U^2)*(2*W^2) := mul_le_mul (sum_blocks_sq I U hU hI)
      (sum_blocks_sq J W hW hJ) (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-! Tuple fibers and block exponential sums. -/

def tupleWeight (W : Finset (List ℕ)) (v : ℕ) : ℝ := ((W.filter (fun w => w.prod = v)).card:ℝ)

lemma tupleWeight_nonneg (W : Finset (List ℕ)) (v : ℕ) : 0 ≤ tupleWeight W v := by
  unfold tupleWeight; positivity

lemma tupleWeight_le (P : Finset ℕ) (k : ℕ) (W : Finset (List ℕ)) (hW : W ⊆ words P k)
    (hP : ∀ p ∈ P, Nat.Prime p) (v : ℕ) : tupleWeight W v ≤ ((k^k:ℕ):ℝ) := by
  classical
  let F := W.filter (fun w => w.prod = v)
  by_cases hf : F.Nonempty
  · obtain ⟨w,hw⟩ := hf
    obtain ⟨hwW,hprod⟩ := mem_filter.mp hw
    obtain ⟨hlen,hall⟩ := mem_words.mp (hW hwW)
    have hpr : ∀ p ∈ w, Nat.Prime p := fun p hp => hP p (hall p hp)
    have hperm := Nat.primeFactorsList_unique hprod hpr -- CHECK
    have hlenV : v.primeFactorsList.length = k := hperm.length_eq.symm.trans hlen
    let Q := v.primeFactorsList.toFinset
    have hQ : Q.card ≤ k := (List.toFinset_card_le _).trans (le_of_eq hlenV)
    have hsub : F ⊆ words Q k := by
      intro z hz
      obtain ⟨hzW,hzprod⟩ := mem_filter.mp hz
      obtain ⟨hzlen,hzall⟩ := mem_words.mp (hW hzW)
      have hzperm := Nat.primeFactorsList_unique hzprod (fun p hp => hP p (hzall p hp))
      exact mem_words.mpr ⟨hzlen,fun p hp => List.mem_toFinset.mpr (hzperm.mem_iff.mp hp)⟩
    have hh : F.card ≤ k^k := (card_le_card hsub).trans (by rw [card_words]; exact Nat.pow_le_pow_left hQ k)
    change (F.card:ℝ) ≤ ((k^k:ℕ):ℝ)
    exact_mod_cast hh
  · have he := not_nonempty_iff_eq_empty.mp hf
    change (F.card:ℝ) ≤ _
    simp [he] <;> positivity

lemma tuple_fiber_sum (W : Finset (List ℕ)) (Vs : Finset ℕ) (hW : ∀ w ∈ W, w.prod ∈ Vs)
    (F : ℕ → ℂ) :
    (∑ w ∈ W, F w.prod) = ∑ v ∈ Vs, (tupleWeight W v:ℂ)*F v := by
  classical
  calc
    _ = ∑ v ∈ Vs, ∑ w ∈ W.filter (fun w => w.prod=v), F w.prod :=
      (Finset.sum_fiberwise_of_maps_to hW (fun w => F w.prod)).symm
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      calc
        _ = ∑ w ∈ W.filter (fun w => w.prod=v), F v := by
          apply sum_congr rfl
          intro w hw
          rw [(mem_filter.mp hw).2]
        _ = _ := by simp [tupleWeight, nsmul_eq_mul]

lemma pair_sum_eq_bilinear (Rs : Finset ℕ) (W : Finset (List ℕ)) (V : ℕ)
    (hW : ∀ w ∈ W, w.prod ∈ Ioc V (2*V)) (Y : ℝ) :
    (∑ r ∈ Rs, ∑ w ∈ W, ee (Y/((r:ℝ)*(w.prod:ℝ)))) =
      bilinearBlock Rs V (tupleWeight W) Y := by
  unfold bilinearBlock
  rw [Finset.sum_comm]
  calc
    _ = ∑ v ∈ Ioc V (2*V), (tupleWeight W v:ℂ) *
          ∑ r ∈ Rs, ee (Y/((r:ℝ)*(v:ℝ))) :=
      tuple_fiber_sum W _ hW _

/-! Block lower bound. We deliberately retain the precise R^2 V^2 error
so that the later sum over powers of two is geometric. -/

def multipleCount (n t d : ℕ) : ℝ := (((Icc (n+1) (n+t)).filter (fun m => d ∣ m)).card:ℝ)

def blockInc (Rs : Finset ℕ) (W : Finset (List ℕ)) (n t : ℕ) : ℝ :=
  ∑ r ∈ Rs, ∑ w ∈ W, multipleCount n t (r*w.prod)

def blockMain (Rs : Finset ℕ) (W : Finset (List ℕ)) (t : ℕ) : ℝ :=
  ∑ r ∈ Rs, ∑ w ∈ W, (t:ℝ)/((r:ℝ)*(w.prod:ℝ))

def blockS (Rs : Finset ℕ) (W : Finset (List ℕ)) (n : ℕ) (h : ℤ) : ℂ :=
  ∑ r ∈ Rs, ∑ w ∈ W, ee ((h:ℝ)*((n:ℝ)/((r:ℝ)*(w.prod:ℝ))))

lemma blockS_neg (Rs : Finset ℕ) (W : Finset (List ℕ)) (n : ℕ) (h : ℤ) :
    ‖blockS Rs W n (-h)‖ = ‖blockS Rs W n h‖ := by
  have he : blockS Rs W n (-h) = (starRingEnd ℂ) (blockS Rs W n h) := by
    simp only [blockS, map_sum]
    apply sum_congr rfl
    intro r hr
    apply sum_congr rfl
    intro w hw
    rw [ee_conj, Int.cast_neg, neg_mul]
  rw [he, Complex.norm_conj]

lemma blockS_bilinear (Rs : Finset ℕ) (W : Finset (List ℕ)) (V n : ℕ) (h : ℤ)
    (hW : ∀ w ∈ W, w.prod ∈ Ioc V (2*V)) :
    blockS Rs W n h = bilinearBlock Rs V (tupleWeight W) ((h:ℝ)*(n:ℝ)) := by
  rw [← pair_sum_eq_bilinear Rs W V hW]
  unfold blockS
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro w hw
  rw [mul_div_assoc]

lemma blockMain_le (Rs : Finset ℕ) (W : Finset (List ℕ)) (t R V : ℕ)
    (hR : 0 < R) (hV : 0 < V)
    (hr : ∀ r ∈ Rs, R < r ∧ r ≤ 2*R)
    (hw : ∀ w ∈ W, V < w.prod ∧ w.prod ≤ 2*V) :
    blockMain Rs W t ≤ (Rs.card:ℝ)*(W.card:ℝ)*((t:ℝ)/((R:ℝ)*(V:ℝ))) := by
  have hterm : ∀ r ∈ Rs, ∀ w ∈ W,
      (t:ℝ)/((r:ℝ)*(w.prod:ℝ)) ≤ (t:ℝ)/((R:ℝ)*(V:ℝ)) := by
    intro r hr' w hw'
    have hRr : (R:ℝ) ≤ (r:ℝ) := by exact_mod_cast (hr r hr').1.le
    have hVw : (V:ℝ) ≤ (w.prod:ℝ) := by exact_mod_cast (hw w hw').1.le
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    exact mul_le_mul hRr hVw (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold blockMain
  calc
    _ ≤ ∑ r ∈ Rs, ∑ w ∈ W, (t:ℝ)/((R:ℝ)*(V:ℝ)) :=
      sum_le_sum (fun r hr' => sum_le_sum (fun w hw' => hterm r hr' w hw'))
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- A block minorant with a uniform positive-frequency bound H. -/
lemma block_minorization (Rs : Finset ℕ) (W : Finset (List ℕ)) (n t R V M : ℕ)
    (C0 s H : ℝ) (c : ℤ → ℂ)
    (ht : 0 < t) (hR : 0 < R) (hV : 0 < V)
    (hC : 1 ≤ C0) (hs : 0 < s) (hH : 0 ≤ H)
    (hsdef : s = (t:ℝ)/(4*(R:ℝ)*(V:ℝ)))
    (hr : ∀ r ∈ Rs, R < r ∧ r ≤ 2*R)
    (hw : ∀ w ∈ W, V < w.prod ∧ w.prod ≤ 2*V)
    (hd : ∀ r ∈ Rs, ∀ w ∈ W, t < r*w.prod)
    (hM : (M:ℝ) ≤ C0/s^2)
    (hc0 : s/C0 ≤ (c 0).re) (hc : ∀ h, ‖c h‖ ≤ s)
    (hminor : ∀ u : ℝ, (∑ h ∈ Icc (-(M:ℤ)) M, c h * ee (h*u)).re ≤
      (if 1-s ≤ Int.fract u then 1 else 0))
    (hexp : ∀ h : ℤ, 0 < h → h ≤ (M:ℤ) → ‖blockS Rs W n h‖ ≤ H) :
    blockInc Rs W n t ≥ blockMain Rs W t/(4*C0) - 2*C0*H/s := by
  classical
  have hCpos : 0 < C0 := by linarith
  let F := Icc (-(M:ℤ)) (M:ℤ)
  have h0F : (0:ℤ) ∈ F := by simp [F]
  have hcard : (F.erase 0).card = 2*M := by
    rw [Finset.card_erase_of_mem h0F]
    simp [F, Int.card_Icc] <;> omega -- CHECK
  have hfreq : ∀ h ∈ F.erase 0, ‖blockS Rs W n h‖ ≤ H := by
    intro h hh
    obtain ⟨hn,hm⟩ := mem_erase.mp hh
    have hb := mem_Icc.mp hm
    by_cases hp : 0 < h
    · exact hexp h hp hb.2
    · rw [← neg_neg h, blockS_neg]
      exact hexp (-h) (by omega) (by omega)
  have hsum : (∑ h ∈ F, c h * blockS Rs W n h).re ≤ blockInc Rs W n t := by
    have he : (∑ h ∈ F, c h * blockS Rs W n h) =
        ∑ r ∈ Rs, ∑ w ∈ W, ∑ h ∈ F,
          c h * ee ((h:ℝ)*((n:ℝ)/((r:ℝ)*(w.prod:ℝ)))) := by
      simp only [blockS, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro r hr'
      rw [Finset.sum_comm]
    rw [he, Complex.re_sum]
    unfold blockInc
    apply sum_le_sum
    intro r hr'
    rw [Complex.re_sum]
    apply sum_le_sum
    intro w hw'
    have hd' := hd r hr' w hw'
    have hrU : (r:ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast (hr r hr').2
    have hwU : (w.prod:ℝ) ≤ 2*(V:ℝ) := by exact_mod_cast (hw w hw').2
    have hden : (r:ℝ)*(w.prod:ℝ) ≤ 4*(R:ℝ)*(V:ℝ) := by
      calc
        _ ≤ (2*(R:ℝ))*(2*(V:ℝ)) := mul_le_mul hrU hwU (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
    have hdpos : 0 < (r:ℝ)*(w.prod:ℝ) := by
      exact_mod_cast (show 0 < r*w.prod by omega)
    have hss : s ≤ (t:ℝ)/((r:ℝ)*(w.prod:ℝ)) := by
      rw [hsdef]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hdpos hden
    have hml := multiple_card_lower n t (r*w.prod) hd' s (by simpa only [Nat.cast_mul] using hss)
    exact (hminor _).trans (by simpa only [Nat.cast_mul, multipleCount] using hml)
  have hmain : (c 0 * blockS Rs W n 0).re = (c 0).re*((Rs.card:ℝ)*(W.card:ℝ)) := by
    simp [blockS, ee, Complex.mul_re, nsmul_eq_mul] <;> ring
  have htail : -(2*(M:ℝ)*s*H) ≤ (∑ h ∈ F.erase 0, c h * blockS Rs W n h).re := by
    rw [Complex.re_sum]
    calc
      _ = ∑ h ∈ F.erase 0, -(s*H) := by rw [sum_const, nsmul_eq_mul, hcard]; push_cast; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro h hh
        have hn : ‖c h * blockS Rs W n h‖ ≤ s*H := by
          rw [norm_mul]
          exact mul_le_mul (hc h) (hfreq h hh) (norm_nonneg _) hs.le
        have hre : -(c h * blockS Rs W n h).re ≤ ‖c h * blockS Rs W n h‖ := by
          simpa using Complex.re_le_norm (-(c h * blockS Rs W n h))
        linarith
  have hspl := Finset.sum_erase_add _ (fun h => c h * blockS Rs W n h) h0F -- CHECK
  have hre := congrArg Complex.re hspl
  rw [Complex.add_re, hmain] at hre
  have hMerr : 2*(M:ℝ)*s*H ≤ 2*C0*H/s := by
    calc
      _ ≤ 2*(C0/s^2)*s*H := by gcongr
      _ = _ := by field_simp [hs.ne']
  have hcard0 : 0 ≤ (Rs.card:ℝ)*(W.card:ℝ) := by positivity
  have hmain0 := mul_le_mul_of_nonneg_right hc0 hcard0
  have hmass := blockMain_le Rs W t R V hR hV hr hw
  have hmass' : blockMain Rs W t/(4*C0) ≤ s/C0*((Rs.card:ℝ)*(W.card:ℝ)) := by
    calc
      _ ≤ ((Rs.card:ℝ)*(W.card:ℝ)*((t:ℝ)/((R:ℝ)*(V:ℝ))))/(4*C0) :=
        div_le_div_of_nonneg_right hmass (by linarith)
      _ = _ := by rw [hsdef]; ring
  linarith only [hsum, hre, htail, hMerr, hmain0, hmass']

/-! Numerical exponents. The tail has length k=2q-1. -/

def bandXi (q : ℕ) : ℝ := αq q / 100
def bandA (q : ℕ) : ℝ := (1+bandXi q)/(2*(q:ℝ))
def bandB (q : ℕ) : ℝ := (1+2*bandXi q)/(2*(q:ℝ))
def bandEta (q : ℕ) : ℝ := αq q/5
def tailLength (q : ℕ) : ℕ := 2*q-1

private lemma q_two_pow (q : ℕ) (hq : 3 ≤ q) : 2*(q:ℝ)+2 ≤ (2:ℝ)^q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases h : 3 ≤ q
    · have hh := ih h
      rw [pow_succ]
      push_cast
      have hqR : 0 ≤ (q:ℝ) := by positivity
      linarith
    · have hq2 : q=2 := by omega
      subst q
      norm_num

private lemma alpha_bounds3 (q : ℕ) (hq : 3 ≤ q) :
    0 < αq q ∧ αq q ≤ 1/6 ∧ (q:ℝ)*αq q ≤ 1/2 ∧ 3*αq q ≤ βq q := by
  have hqp : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hpow : (8:ℝ) ≤ 2^q := by
    have hh := q_two_pow q hq
    linarith
  have hden : 0 < (2:ℝ)^q-2 := by linarith
  have hden2 : 0 < (2:ℝ)^q := by positivity
  refine ⟨αq_pos q (by omega), ?_, ?_, ?_⟩
  · unfold αq
    apply (div_le_div_iff₀ hden (by norm_num : (0:ℝ)<6)).2
    linarith
  · unfold αq
    rw [mul_one_div]
    apply (div_le_iff₀ hden).2
    linarith only [q_two_pow q hq]
  · unfold αq βq
    rw [mul_one_div]
    apply (div_le_div_iff₀ hden hden2).2
    linarith

lemma tailLength_cast (q : ℕ) (hq : 3 ≤ q) : (tailLength q:ℝ) = 2*(q:ℝ)-1 := by
  unfold tailLength
  rw [Nat.cast_sub (by omega : 1 ≤ 2*q)]
  push_cast
  ring

lemma layer_exponents (q : ℕ) (hq : 3 ≤ q) :
    let a := bandA q; let b := bandB q; let xi := bandXi q
    let k : ℝ := tailLength q
    0 < a ∧ a < b ∧ b < 1 ∧ 0 < xi ∧
      (k+1)*a = 1+xi ∧ (k+1)*b = 1+2*xi ∧
      αq q ≤ a ∧ 5/6 ≤ k*a ∧
      (q:ℝ)+4*xi-a-((q:ℝ)+1)*(k*a) ≤ -9/20 ∧
      -7/4 ≤ (q:ℝ)-1-2*b-((q:ℝ)+1)*(k*b) ∧
      2*αq q/5 ≤ (k*a)*βq q-2*αq q ∧
      4*xi < bandEta q := by
  dsimp only
  let Q : ℝ := q
  let xi := bandXi q
  let a := bandA q
  let b := bandB q
  let k : ℝ := tailLength q
  obtain ⟨hα,hα6,hqα,hβα⟩ := alpha_bounds3 q hq
  have hQ3 : 3 ≤ Q := by show (3:ℝ) ≤ (q:ℝ); exact_mod_cast hq
  have hQ0 : 0 < Q := by linarith
  have hk : k=2*Q-1 := tailLength_cast q hq
  have hxi : 0 < xi := by dsimp [xi,bandXi]; positivity
  have hxi6 : xi ≤ 1/600 := by dsimp [xi,bandXi]; linarith
  have haDef : a=(1+xi)/(2*Q) := rfl
  have hbDef : b=(1+2*xi)/(2*Q) := rfl
  have ha : 0 < a := by rw [haDef]; positivity
  have hab : a < b := by
    rw [haDef,hbDef]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hb : b < 1 := by
    rw [hbDef,div_lt_one (by positivity)]
    linarith
  have hka : (k+1)*a=1+xi := by
    rw [hk,haDef]; field_simp [hQ0.ne'] <;> ring
  have hkb : (k+1)*b=1+2*xi := by
    rw [hk,hbDef]; field_simp [hQ0.ne'] <;> ring
  have hαa : αq q ≤ a := by
    rw [haDef]
    apply (le_div_iff₀ (by positivity : 0<2*Q)).2
    change Q*αq q ≤ 1/2 at hqα
    linarith only [hxi,hqα,show αq q*(2*Q)=2*(Q*αq q) by ring]
  have hhalf : (1:ℝ)/(2*Q) ≤ 1/6 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<6)).2
    linarith
  have hkpos : 0 ≤ k := by rw [hk]; linarith
  have hka0 : 5/6 ≤ k*a := by
    have h1 : 1/(2*Q) ≤ a := by rw [haDef]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have he : k*(1/(2*Q))=1-1/(2*Q) := by rw [hk]; field_simp [hQ0.ne'] <;> ring
    have hh := mul_le_mul_of_nonneg_left h1 hkpos
    rw [he] at hh
    linarith
  have hEplus : Q+4*xi-a-(Q+1)*(k*a) = -1/2+(7/2-Q)*xi := by
    rw [hk,haDef]
    field_simp [hQ0.ne'] <;> ring
  have hEminus : Q-1-2*b-(Q+1)*(k*b) =
      -3/2-1/(2*Q)-2*xi*(Q+1/2+1/(2*Q)) := by
    rw [hk,hbDef]
    field_simp [hQ0.ne'] <;> ring
  have hEplus_le : Q+4*xi-a-(Q+1)*(k*a) ≤ -9/20 := by
    rw [hEplus]
    have hh := mul_le_mul_of_nonneg_right (show 7/2-Q ≤ (1:ℝ)/2 by linarith) hxi.le
    linarith
  have hEminus_ge : -7/4 ≤ Q-1-2*b-(Q+1)*(k*b) := by
    rw [hEminus]
    have h1 : Q*xi ≤ 1/200 := by
      change Q*αq q ≤ 1/2 at hqα
      dsimp [xi,bandXi]
      linarith only [hqα,show Q*(αq q/100)=Q*αq q/100 by ring]
    have h2 := mul_le_mul_of_nonneg_left (show 1/2+1/(2*Q) ≤ (2:ℝ)/3 by linarith) hxi.le
    linarith only [h1,h2,hxi6,hhalf,
      show 2*xi*(Q+1/2+1/(2*Q))=2*(Q*xi)+2*(xi*(1/2+1/(2*Q))) by ring]
  have hgamma : 2*αq q/5 ≤ (k*a)*βq q-2*αq q := by
    have h1 := mul_le_mul_of_nonneg_right hka0 (βq_pos q).le
    linarith only [h1,hβα,hα]
  have hη : 4*xi < bandEta q := by dsimp [xi,bandXi,bandEta]; linarith
  exact ⟨ha,hab,hb,hxi,hka,hkb,hαa,hka0,hEplus_le,hEminus_ge,hgamma,hη⟩

/-! Real-power utilities. Keep the conversions explicit. -/

lemma eventually_rpow_ge (e : ℝ) (he : 0 < e) (C : ℝ) :
    ∀ᶠ t : ℕ in atTop, C ≤ (t:ℝ)^e := by
  have hcast : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ((tendsto_rpow_atTop he).comp hcast).eventually_ge_atTop C -- CHECK

private lemma rp_mul_nat (T a : ℝ) (m : ℕ) (hT : 0 < T) :
    (T^a)^m = T^(a*(m:ℝ)) := by
  rw [← Real.rpow_natCast, Real.rpow_mul hT.le]

private lemma rp_div (T a b : ℝ) (hT : 0 < T) : T^a / T^b = T^(a-b) := by
  rw [Real.rpow_sub hT]

private lemma rp_one_div (T a : ℝ) (hT : 0 < T) : 1/T^a = T^(-a) := by
  rw [Real.rpow_neg hT.le, one_div]

private lemma rp_add (T a b : ℝ) (hT : 0 < T) : T^a*T^b = T^(a+b) :=
  (Real.rpow_add hT a b).symm

private lemma rp_mono (T a b : ℝ) (hT : 1 ≤ T) (hab : a ≤ b) : T^a ≤ T^b :=
  Real.rpow_le_rpow_of_exponent_le hT hab

private lemma rp_pos (T e : ℝ) (hT : 0 < T) : 0 < T^e := Real.rpow_pos_of_pos hT _

/-- Upper and lower reciprocal derivative bounds for one pair, with all
constant absorption hypotheses made explicit. -/
lemma block_lam_bounds (q V r₁ r₂ n : ℕ) (h : ℤ) (M : ℕ) (T a b xi C0 : ℝ)
    (hq : 3 ≤ q) (hT : 1 < T)
    (ha : 0 < a) (hb : 0 < b) (hxi : 0 < xi) (hC : 1 ≤ C0)
    (hVq : q ≤ V)
    (hVlo : T^((tailLength q:ℝ)*a)/2 ≤ (V:ℝ))
    (hVhi : (V:ℝ) ≤ T^((tailLength q:ℝ)*b))
    (hr₁ : T^a ≤ (r₁:ℝ) ∧ (r₁:ℝ) ≤ T^b)
    (hr₂ : T^a ≤ (r₂:ℝ) ∧ (r₂:ℝ) ≤ T^b)
    (hne : r₁ ≠ r₂)
    (hn : T^((q:ℝ)-1) ≤ (n:ℝ) ∧ (n:ℝ) ≤ T^(q:ℝ))
    (hh : 0 < h) (hhM : h ≤ (M:ℤ)) (hM : (M:ℝ) ≤ 16*C0*T^(4*xi))
    (hEplus : (q:ℝ)+4*xi-a-((q:ℝ)+1)*((tailLength q:ℝ)*a) ≤ -9/20)
    (hEminus : -7/4 ≤ (q:ℝ)-1-2*b-((q:ℝ)+1)*((tailLength q:ℝ)*b))
    (hAbsU : 16*C0*(q.factorial:ℝ) ≤ T^((1:ℝ)/20))
    (hAbsL : (4:ℝ)^(q+1)/(q.factorial:ℝ) ≤ T^((1:ℝ)/4)) :
    T^(-2:ℝ) ≤ recipBlockLam q V (bilinearPairCoeff ((h:ℝ)*(n:ℝ)) r₁ r₂) ∧
      recipBlockLam q V (bilinearPairCoeff ((h:ℝ)*(n:ℝ)) r₁ r₂) ≤ T^(-2/5:ℝ) := by
  have hT0 : 0 < T := by linarith
  have hCpos : 0 < C0 := by linarith
  let u := (tailLength q:ℝ)*a
  let v := (tailLength q:ℝ)*b
  let Q : ℝ := q
  let N : ℝ := n
  let H : ℝ := h
  let r : ℝ := r₁
  let r' : ℝ := r₂
  let U : ℝ := 2*(V:ℝ)+1+Q
  let F : ℝ := q.factorial
  let L : ℝ := recipBlockLam q V (bilinearPairCoeff (H*N) r₁ r₂)
  have hf : 0 < F := by dsimp [F]; exact_mod_cast Nat.factorial_pos q
  have hr : 0 < r := (rp_pos T a hT0).trans_le hr₁.1
  have hr' : 0 < r' := (rp_pos T a hT0).trans_le hr₂.1
  have hH : 1 ≤ H := by dsimp [H]; exact_mod_cast (show (1:ℤ) ≤ h by omega)
  have hHM : H ≤ (M:ℝ) := by dsimp [H]; exact_mod_cast hhM
  have hN : 0 < N := (rp_pos T (Q-1) hT0).trans_le hn.1
  have hQ : 3 ≤ Q := by show (3:ℝ) ≤ (q:ℝ); exact_mod_cast hq
  have hV : Q ≤ (V:ℝ) := by show (q:ℝ) ≤ (V:ℝ); exact_mod_cast hVq
  have hU : 0 < U := by dsimp [U]; positivity
  have hUlo : T^u ≤ U := by dsimp [U,u] at *; linarith only [hVlo,hQ]
  have hUhi : U ≤ 4*T^v := by dsimp [U,v] at *; linarith only [hVhi,hV,hQ]
  have hdiffU : |1/r-1/r'| ≤ 1/T^a := by
    have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (rp_pos T a hT0) hr₁.1
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (rp_pos T a hT0) hr₂.1
    exact abs_le.mpr ⟨by linarith only [h₂,show 0≤1/r by positivity],
      by linarith only [h₁,show 0≤1/r' by positivity]⟩
  have hgap : (1:ℝ) ≤ |r'-r| := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · have hhR : r+1 ≤ r' := by dsimp [r,r']; exact_mod_cast (show r₁+1≤r₂ by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hhR : r'+1 ≤ r := by dsimp [r,r']; exact_mod_cast (show r₂+1≤r₁ by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hdiffL : 1/T^(2*b) ≤ |1/r-1/r'| := by
    have he : 1/r-1/r'=(r'-r)/(r*r') := by field_simp [hr.ne',hr'.ne'] <;> ring
    rw [he,abs_div,abs_of_pos (mul_pos hr hr')]
    calc
      _ = 1/(T^b*T^b) := by rw [rp_add T b b hT0,show b+b=2*b by ring]
      _ ≤ 1/(r*r') := div_le_div_of_nonneg_left (by norm_num) (mul_pos hr hr')
        (mul_le_mul hr₁.2 hr₂.2 hr'.le (by positivity))
      _ ≤ _ := div_le_div_of_nonneg_right hgap (by positivity)
  have hLdef : L = F*(H*N*|1/r-1/r'|)/U^(q+1) := by
    dsimp [L,F,H,N,r,r',U,Q]
    rw [recipBlockLam_eq]
    unfold bilinearPairCoeff
    rw [abs_mul,abs_mul,abs_of_nonneg (by exact_mod_cast hh.le : (0:ℝ)≤(h:ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n)]
  have hUpperPow : T^(u*(Q+1)) ≤ U^(q+1) := by
    have hh := pow_le_pow_left₀ (rp_pos T u hT0).le hUlo (q+1)
    rw [rp_mul_nat T u (q+1) hT0] at hh
    push_cast at hh
    exact hh
  have hLowerPow : U^(q+1) ≤ (4:ℝ)^(q+1)*T^(v*(Q+1)) := by
    have hh := pow_le_pow_left₀ hU.le hUhi (q+1)
    rw [mul_pow,rp_mul_nat T v (q+1) hT0] at hh
    push_cast at hh
    exact hh
  have hnumU : F*(H*N*|1/r-1/r'|) ≤ 16*C0*F*T^(Q+4*xi-a) := by
    have he : 16*C0*F*T^(Q+4*xi-a) = F*((16*C0*T^(4*xi))*T^Q*(1/T^a)) := by
      rw [rp_one_div T a hT0]
      calc
        _ = 16*C0*F*((T^Q*T^(4*xi))*T^(-a)) := by
          rw [rp_add T Q (4*xi) hT0,rp_add T (Q+4*xi) (-a) hT0]
          rw [show Q+4*xi+(-a)=Q+4*xi-a by ring]
        _ = _ := by ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hf.le
    apply mul_le_mul _ hdiffU (abs_nonneg _) (by positivity)
    exact mul_le_mul (hHM.trans hM) hn.2 hN.le (by positivity)
  have hnumL : F*T^(Q-1-2*b) ≤ F*(H*N*|1/r-1/r'|) := by
    have he : T^(Q-1-2*b) = (1:ℝ)*T^(Q-1)*(1/T^(2*b)) := by
      rw [one_mul, rp_one_div T (2*b) hT0, rp_add T (Q-1) (-(2*b)) hT0]
      congr 1 <;> ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hf.le
    apply mul_le_mul _ hdiffL (by positivity) (by positivity)
    exact mul_le_mul hH hn.1 (by positivity) (by linarith)
  show T^(-2:ℝ) ≤ L ∧ L ≤ T^(-2/5:ℝ)
  constructor
  · rw [hLdef]
    calc
      T^(-2:ℝ) ≤ F/(4:ℝ)^(q+1)*T^(-7/4:ℝ) := by
        have hInv : 1/T^((1:ℝ)/4) ≤ F/(4:ℝ)^(q+1) := by
          have hp : 0 < (4:ℝ)^(q+1) := by positivity
          apply (div_le_div_iff₀ (rp_pos T _ hT0) hp).2
          have hh := (div_le_iff₀ hf).mp hAbsL
          linarith only [hh,show T^((1:ℝ)/4)*F=F*T^((1:ℝ)/4) by ring]
        calc
          _ = (1/T^((1:ℝ)/4))*T^(-7/4:ℝ) := by
            rw [rp_one_div T _ hT0,rp_add T _ _ hT0]; congr 1 <;> norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right hInv (by positivity)
      _ ≤ F/(4:ℝ)^(q+1)*T^(Q-1-2*b-v*(Q+1)) := by
        apply mul_le_mul_of_nonneg_left (rp_mono T _ _ hT.le _) (by positivity)
        dsimp [Q,v]
        linarith only [hEminus,show ((tailLength q:ℝ)*b)*((q:ℝ)+1)=((q:ℝ)+1)*((tailLength q:ℝ)*b) by ring]
      _ = (F*T^(Q-1-2*b))/((4:ℝ)^(q+1)*T^(v*(Q+1))) := by
        rw [← rp_div T _ _ hT0]
        ring
      _ ≤ _ := by
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hU _) hLowerPow |>.trans
          (div_le_div_of_nonneg_right hnumL (by positivity))
  · rw [hLdef]
    calc
      _ ≤ (16*C0*F*T^(Q+4*xi-a))/U^(q+1) := div_le_div_of_nonneg_right hnumU (by positivity)
      _ ≤ (16*C0*F*T^(Q+4*xi-a))/T^(u*(Q+1)) :=
        div_le_div_of_nonneg_left (by positivity) (rp_pos T _ hT0) hUpperPow
      _ = 16*C0*F*T^(Q+4*xi-a-u*(Q+1)) := by rw [mul_div_assoc, rp_div T _ _ hT0]
      _ ≤ 16*C0*F*T^(-9/20:ℝ) := by
        apply mul_le_mul_of_nonneg_left (rp_mono T _ _ hT.le _) (by positivity)
        dsimp [Q,u]
        linarith only [hEplus,show ((tailLength q:ℝ)*a)*((q:ℝ)+1)=((q:ℝ)+1)*((tailLength q:ℝ)*a) by ring]
      _ ≤ T^((1:ℝ)/20)*T^(-9/20:ℝ) := mul_le_mul_of_nonneg_right hAbsU (by positivity)
      _ = _ := by rw [rp_add T _ _ hT0]; congr 1 <;> norm_num

/-- The two terms in the reciprocal test are at most 3 V t^(-2 alpha/5). -/
lemma derivative_terms (q V : ℕ) (T u lam : ℝ) (hq : 3 ≤ q) (hV : 0 < V)
    (hT : 1 < T) (hVlo : T^u/2 ≤ (V:ℝ))
    (hLamLo : T^(-2:ℝ) ≤ lam) (hLamHi : lam ≤ T^(-2/5:ℝ))
    (hgamma : 2*αq q/5 ≤ u*βq q-2*αq q) :
    (V:ℝ)*lam^(αq q)+(V:ℝ)^(1-βq q)*lam^(-(αq q)) ≤
      3*(V:ℝ)*T^(-2*αq q/5) := by
  have hT0 : 0 < T := by linarith
  have hV0 : 0 < (V:ℝ) := by exact_mod_cast hV
  have hα := αq_pos q (by omega)
  have hβ := βq_pos q
  have hβ1 := βq_le q (by omega)
  have hlam : 0 < lam := (rp_pos T _ hT0).trans_le hLamLo
  have h1 : lam^(αq q) ≤ T^(-2*αq q/5) := by
    calc
      _ ≤ (T^(-2/5:ℝ))^(αq q) := Real.rpow_le_rpow hlam.le hLamHi hα.le
      _ = _ := by rw [← Real.rpow_mul hT0.le]; congr 1 <;> ring
  have h2 : lam^(-(αq q)) ≤ T^(2*αq q) := by
    calc
      _ ≤ (T^(-2:ℝ))^(-(αq q)) := Real.rpow_le_rpow_of_nonpos (rp_pos T _ hT0) hLamLo (by linarith)
      _ = _ := by rw [← Real.rpow_mul hT0.le]; congr 1 <;> ring
  have hvb : (V:ℝ)^(-(βq q)) ≤ 2*T^(-u*βq q) := by
    calc
      _ ≤ (T^u/2)^(-(βq q)) := Real.rpow_le_rpow_of_nonpos (by positivity) hVlo (by linarith)
      _ = (2:ℝ)^(βq q)*T^(-u*βq q) := by
        rw [Real.div_rpow (by positivity) (by norm_num : (0:ℝ)≤2), ← Real.rpow_mul hT0.le,
          Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
        rw [show u*(-βq q)=-u*βq q by ring]
        field_simp [(rp_pos 2 (βq q) (by norm_num)).ne'] <;> ring
      _ ≤ 2*T^(-u*βq q) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hβ1
  have hp : (V:ℝ)^(1-βq q) = (V:ℝ)*(V:ℝ)^(-βq q) := by
    rw [sub_eq_add_neg, Real.rpow_add hV0, Real.rpow_one]
  have h3 : (V:ℝ)^(1-βq q)*lam^(-αq q) ≤ 2*(V:ℝ)*T^(-2*αq q/5) := by
    rw [hp]
    calc
      _ ≤ ((V:ℝ)*(2*T^(-u*βq q)))*T^(2*αq q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hvb hV0.le) h2 (by positivity) (by positivity)
      _ = 2*(V:ℝ)*T^(-u*βq q+2*αq q) := by
        rw [← rp_add T _ _ hT0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rp_mono T _ _ hT.le (by linarith)) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h1 hV0.le
  linarith only [h3,h4,show 3*(V:ℝ)*T^(-2*αq q/5)=
    (V:ℝ)*T^(-2*αq q/5)+2*(V:ℝ)*T^(-2*αq q/5) by ring]

/-- Convert the second-moment bound into the desired uniform norm bound. -/
lemma block_norm_from_corr (Rs : Finset ℕ) (R V : ℕ) (W : Finset (List ℕ))
    (D K T eta Y : ℝ) (hD : 0 ≤ D) (hK : 1 ≤ K) (hT : 1 < T)
    (hR : 0 < R) (hcard : Rs.card ≤ R) (hr : ∀ r ∈ Rs, 0 < r)
    (hw : ∀ v ∈ Ioc V (2*V), tupleWeight W v ≤ D)
    (hdiag : 1/(R:ℝ) ≤ 2*T^(-2*eta))
    (hoff : ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs, r₁ ≠ r₂ →
      bilinearCorr V Y r₁ r₂ ≤ (V:ℝ)*(3*K*T^(-2*eta))) :
    ‖bilinearBlock Rs V (tupleWeight W) Y‖ ≤
      D*Real.sqrt (2+3*K)*(R:ℝ)*(V:ℝ)*T^(-eta) := by
  have hT0 : 0 < T := by linarith
  have hKpos : 0 < K := by linarith
  have hsq := bilinearBlock_sq_bound Rs R V (tupleWeight W) D Y (3*K*T^(-2*eta))
    hD (by positivity) hcard hr (fun v hv => ⟨tupleWeight_nonneg W v, hw v hv⟩) hoff
  have hRp : 0 < (R:ℝ) := by exact_mod_cast hR
  have hfactor : 0 ≤ (R:ℝ)^2*(V:ℝ)^2 := by positivity
  have hdiag' : (R:ℝ)*(V:ℝ)^2 ≤ ((R:ℝ)^2*(V:ℝ)^2)*(2*T^(-2*eta)) := by
    calc
      _ = ((R:ℝ)^2*(V:ℝ)^2)*(1/(R:ℝ)) := by field_simp [hRp.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiag hfactor
  have hsq' : ‖bilinearBlock Rs V (tupleWeight W) Y‖^2 ≤
      D^2*((2+3*K)*((R:ℝ)^2*(V:ℝ)^2)*T^(-2*eta)) := by
    calc
      _ ≤ D^2*((R:ℝ)*(V:ℝ)^2+(R:ℝ)^2*(V:ℝ)^2*(3*K*T^(-2*eta))) := hsq
      _ ≤ D^2*(((R:ℝ)^2*(V:ℝ)^2)*(2*T^(-2*eta))+(R:ℝ)^2*(V:ℝ)^2*(3*K*T^(-2*eta))) :=
        mul_le_mul_of_nonneg_left (add_le_add hdiag' le_rfl) (sq_nonneg D)
      _ = _ := by ring
  have he : (D*Real.sqrt (2+3*K)*(R:ℝ)*(V:ℝ)*T^(-eta))^2 =
      D^2*((2+3*K)*((R:ℝ)^2*(V:ℝ)^2)*T^(-2*eta)) := by
    have hpow : (T^(-eta))^2 = T^(-2*eta) := by
      rw [rp_mul_nat T _ 2 hT0]; congr 1 <;> push_cast <;> ring
    simp only [mul_pow, Real.sq_sqrt (by linarith : 0≤2+3*K), hpow]
    ring
  rw [← he] at hsq'
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'

/-- Sum of the main terms over all words, with the first prime split off. -/
lemma all_blockMain (P : Finset ℕ) (k t : ℕ) :
    blockMain P (words P k) t = (t:ℝ)*(reciprocalMass P)^(k+1) := by
  unfold blockMain
  rw [← word_mass, sum_words_succ, Finset.mul_sum]
  apply sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro w hw
  simp [List.prod_cons, Nat.cast_mul, div_eq_mul_inv, mul_assoc] <;> ring

lemma all_blockInc (P : Finset ℕ) (k n t : ℕ) :
    blockInc P (words P k) n t = (incidence P (k+1) n t:ℝ) := by
  unfold incidence blockInc
  push_cast
  rw [sum_words_succ]
  rfl

/-- Abstract assembly over all occupied dyadic blocks. -/
lemma assemble_blocks (P : Finset ℕ) (k n t : ℕ) (C0 B T eta U Wmax : ℝ)
    (hC : 1 ≤ C0) (hB : 0 ≤ B) (hT : 0 < T) (hTt : T=(t:ℝ))
    (hU : 0 ≤ U) (hWmax : 0 ≤ Wmax)
    (hI : ∀ i ∈ blockIndices P id, (blockBase i:ℝ) ≤ U)
    (hJ : ∀ j ∈ blockIndices (words P k) List.prod, (blockBase j:ℝ) ≤ Wmax)
    (hblock : ∀ i ∈ blockIndices P id, ∀ j ∈ blockIndices (words P k) List.prod,
      blockMain (blockSlice P id i) (blockSlice (words P k) List.prod j) t/(4*C0) -
        (8*C0*B*T^(-eta)/T)*((blockBase i:ℝ)*(blockBase j:ℝ))^2 ≤
      blockInc (blockSlice P id i) (blockSlice (words P k) List.prod j) n t) :
    (t:ℝ)*reciprocalMass P^(k+1)/(4*C0) -
      (32*C0*B*T^(-eta)/T)*U^2*Wmax^2 ≤ (incidence P (k+1) n t:ℝ) := by
  classical
  have hCpos : 0 < C0 := by linarith
  let I := blockIndices P id
  let J := blockIndices (words P k) List.prod
  let Rs := fun i => blockSlice P id i
  let Ws := fun j => blockSlice (words P k) List.prod j
  let err := 8*C0*B*T^(-eta)/T
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hsum : (∑ i ∈ I, ∑ j ∈ J,
      (blockMain (Rs i) (Ws j) t/(4*C0) - err*((blockBase i:ℝ)*(blockBase j:ℝ))^2)) ≤
      ∑ i ∈ I, ∑ j ∈ J, blockInc (Rs i) (Ws j) n t :=
    sum_le_sum (fun i hi => sum_le_sum (fun j hj => hblock i hi j hj))
  have hmain : (∑ i ∈ I, ∑ j ∈ J, blockMain (Rs i) (Ws j) t) =
      (t:ℝ)*reciprocalMass P^(k+1) := by
    rw [← all_blockMain P k t]
    exact sum_twoSlices P (words P k) id List.prod (fun r w => (t:ℝ)/((r:ℝ)*(w.prod:ℝ)))
  have hinc : (∑ i ∈ I, ∑ j ∈ J, blockInc (Rs i) (Ws j) n t) =
      (incidence P (k+1) n t:ℝ) := by
    rw [← all_blockInc P k n t]
    exact sum_twoSlices P (words P k) id List.prod (fun r w => multipleCount n t (r*w.prod))
  have herror : err*(∑ i ∈ I, ∑ j ∈ J, ((blockBase i:ℝ)*(blockBase j:ℝ))^2) ≤
      (32*C0*B*T^(-eta)/T)*U^2*Wmax^2 := by
    calc
      _ ≤ err*(4*U^2*Wmax^2) := mul_le_mul_of_nonneg_left
        (sum_block_products_sq I J U Wmax hU hWmax hI hJ) herr
      _ = _ := by dsimp [err]; ring
  simp only [sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  rw [hmain,hinc] at hsum
  linarith only [hsum,herror]

/-- One analytic block. The finite-set data and all exponent inequalities
are hypotheses here; the final theorem supplies them uniformly. -/
lemma analytic_block (q n t R V : ℕ) (P Rs : Finset ℕ) (W : Finset (List ℕ))
    (C0 K : ℝ) (hq : 3 ≤ q) (hC : 1 ≤ C0) (hK : 1 ≤ K)
    (hminor : ∀ s : ℝ, 0 < s → s ≤ 1/2 →
      ∃ M : ℕ, (M:ℝ) ≤ C0/s^2 ∧ ∃ c : ℤ → ℂ,
        s/C0 ≤ (c 0).re ∧ (∀ h, ‖c h‖ ≤ s) ∧
        ∀ u : ℝ, (∑ h ∈ Icc (-(M:ℤ)) M, c h * ee (h*u)).re ≤
          (if 1-s ≤ Int.fract u then 1 else 0))
    (htest : ∀ (V : ℕ) (C : ℝ), q ≤ V → C ≠ 0 →
      ‖∑ v ∈ Ioc V (2*V), ee (C/(v:ℝ))‖ ≤
        K*((V:ℝ)*(recipBlockLam q V C)^(αq q)+
          (V:ℝ)^(1-βq q)*(recipBlockLam q V C)^(-(αq q))))
    (ht : 2 ≤ t) (hnlo : t^(q-1) ≤ n) (hnhi : n ≤ t^q)
    (hP : P = primeBand t (bandA q) (bandB q))
    (hRs : Rs ⊆ P) (hWs : W ⊆ words P (tailLength q))
    (hRpos : 0 < R) (hVpos : q ≤ V)
    (hr : ∀ r ∈ Rs, R < r ∧ r ≤ 2*R)
    (hw : ∀ w ∈ W, V < w.prod ∧ w.prod ≤ 2*V)
    (hRlo : (t:ℝ)^(bandA q)/2 ≤ (R:ℝ))
    (hRhi : (R:ℝ) ≤ (t:ℝ)^(bandB q))
    (hVlo : (t:ℝ)^((tailLength q:ℝ)*bandA q)/2 ≤ (V:ℝ))
    (hVhi : (V:ℝ) ≤ (t:ℝ)^((tailLength q:ℝ)*bandB q))
    (hXi : 2 ≤ (t:ℝ)^(bandXi q))
    (hAbsU : 16*C0*(q.factorial:ℝ) ≤ (t:ℝ)^((1:ℝ)/20))
    (hAbsL : (4:ℝ)^(q+1)/(q.factorial:ℝ) ≤ (t:ℝ)^((1:ℝ)/4)) :
    let B : ℝ := ((tailLength q ^ tailLength q:ℕ):ℝ)*Real.sqrt (2+3*K)
    blockMain Rs W t/(4*C0) -
      (8*C0*B*(t:ℝ)^(-bandEta q)/(t:ℝ))*((R:ℝ)*(V:ℝ))^2 ≤ blockInc Rs W n t := by
  dsimp only
  have hCpos : 0 < C0 := by linarith
  have hKpos : 0 < K := by linarith
  let a := bandA q
  let b := bandB q
  let xi := bandXi q
  let eta := bandEta q
  let k := tailLength q
  let D : ℝ := (k^k:ℕ)
  let B := D*Real.sqrt (2+3*K)
  let u := (k:ℝ)*a
  let v := (k:ℝ)*b
  obtain ⟨ha,hab,hb,hxi,hka,hkb,hαa,hka0,hEplus,hEminus,hgamma,hη⟩ := layer_exponents q hq
  have hT : 1 < (t:ℝ) := by exact_mod_cast (show 1<t by omega)
  have hT0 : 0 < (t:ℝ) := by linarith
  have hV : 0 < V := by omega
  have hRp : 0 < (R:ℝ) := by exact_mod_cast hRpos
  have hVp : 0 < (V:ℝ) := by exact_mod_cast hV
  have hα := αq_pos q (by omega)
  have hB : 0 ≤ B := by dsimp [B,D]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hPbound : ∀ r ∈ P, Nat.Prime r ∧ (t:ℝ)^a ≤ (r:ℝ) ∧ (r:ℝ) ≤ (t:ℝ)^b := by
    intro r hr'
    rw [hP] at hr'
    obtain ⟨hp,hl,hu⟩ := mem_primeBand.mp hr'
    exact ⟨hp,hl.le,hu.le⟩
  have hWbounds : ∀ w ∈ W, (t:ℝ)^u ≤ (w.prod:ℝ) ∧ (w.prod:ℝ) ≤ (t:ℝ)^v := by
    intro w hw'
    have hh := words_prod_bounds P k ((t:ℝ)^a) ((t:ℝ)^b) (by positivity)
      (fun p hp => (hPbound p hp).2) w (hWs hw')
    rw [rp_mul_nat (t:ℝ) a k hT0, rp_mul_nat (t:ℝ) b k hT0] at hh
    simpa [u,v,mul_comm] using hh
  have ha_u : a+u=1+xi := by
    change ((k:ℝ)+1)*a=1+xi at hka
    dsimp [u]; linarith only [hka,show ((k:ℝ)+1)*a=a+(k:ℝ)*a by ring]
  have hb_v : b+v=1+2*xi := by
    change ((k:ℝ)+1)*b=1+2*xi at hkb
    dsimp [v]; linarith only [hkb,show ((k:ℝ)+1)*b=b+(k:ℝ)*b by ring]
  have hRVlo : (t:ℝ)^(1+xi) ≤ 4*(R:ℝ)*(V:ℝ) := by
    calc
      _ = (t:ℝ)^a*(t:ℝ)^u := by rw [rp_add (t:ℝ) a u hT0,ha_u]
      _ ≤ (2*(R:ℝ))*(2*(V:ℝ)) := mul_le_mul (by linarith only [hRlo]) (by linarith only [hVlo]) (by positivity) (by positivity)
      _ = _ := by ring
  have hRVhi : (R:ℝ)*(V:ℝ) ≤ (t:ℝ)^(1+2*xi) := by
    calc
      _ ≤ (t:ℝ)^b*(t:ℝ)^v := mul_le_mul hRhi hVhi hVp.le (by positivity)
      _ = _ := by rw [rp_add (t:ℝ) b v hT0,hb_v]
  let s := (t:ℝ)/(4*(R:ℝ)*(V:ℝ))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ≤ 1/2 := by
    have hh : (t:ℝ)*2 ≤ 4*(R:ℝ)*(V:ℝ) := by
      calc
        _ ≤ (t:ℝ)*(t:ℝ)^xi := mul_le_mul_of_nonneg_left hXi hT0.le
        _ = (t:ℝ)^(1+xi) := by rw [Real.rpow_add hT0,Real.rpow_one]
        _ ≤ _ := hRVlo
    dsimp [s]
    apply (div_le_iff₀ (by positivity : 0<4*(R:ℝ)*(V:ℝ))).2
    linarith only [hh]
  obtain ⟨M,hM,c,hc0,hc,hmi⟩ := hminor s hs hs2
  have hInvs : 1/s ≤ 4*(t:ℝ)^(2*xi) := by
    calc
      _ = 4*((R:ℝ)*(V:ℝ))/(t:ℝ) := by dsimp [s]; field_simp [hT0.ne',hRp.ne',hVp.ne']
      _ ≤ 4*(t:ℝ)^(1+2*xi)/(t:ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRVhi (by norm_num)) hT0.le
      _ = _ := by
        rw [Real.rpow_add hT0,Real.rpow_one]
        field_simp [hT0.ne']
  have hMbound : (M:ℝ) ≤ 16*C0*(t:ℝ)^(4*xi) := by
    calc
      _ ≤ C0/s^2 := hM
      _ = C0*(1/s)^2 := by ring
      _ ≤ C0*(4*(t:ℝ)^(2*xi))^2 := by gcongr
      _ = _ := by
        rw [mul_pow,rp_mul_nat (t:ℝ) (2*xi) 2 hT0]
        have he : 2*xi*((2:ℕ):ℝ)=4*xi := by push_cast; ring
        rw [he]; ring
  have hd : ∀ r ∈ Rs, ∀ w ∈ W, t < r*w.prod := by
    intro r hr' w hw'
    have hh : (t:ℝ)^(1+xi) ≤ (r:ℝ)*(w.prod:ℝ) := by
      rw [← ha_u,Real.rpow_add hT0]
      exact mul_le_mul (hPbound r (hRs hr')).2.1 (hWbounds w hw').1 (by positivity) (Nat.cast_nonneg _)
    have hh2 : 2*(t:ℝ) ≤ (t:ℝ)^(1+xi) := by
      rw [Real.rpow_add hT0,Real.rpow_one]
      calc
        _ = (t:ℝ)*2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hXi hT0.le
    have hh3 : (t:ℝ) < (r:ℝ)*(w.prod:ℝ) := lt_of_lt_of_le (by linarith) (hh2.trans hh)
    exact_mod_cast hh3
  have hcard : Rs.card ≤ R := by
    have hh : Rs ⊆ Ioc R (2*R) := fun r hr' => mem_Ioc.mpr (hr r hr')
    simpa only [card_dyadic_Ioc] using card_le_card hh
  have hrowpos : ∀ r ∈ Rs, 0 < r := fun r hr' => lt_trans hRpos (hr r hr').1
  have hweights : ∀ z ∈ Ioc V (2*V), tupleWeight W z ≤ D := by
    intro z hz
    exact tupleWeight_le P k W hWs (fun p hp => (hPbound p hp).1) z
  have hdiag : 1/(R:ℝ) ≤ 2*(t:ℝ)^(-2*eta) := by
    calc
      _ ≤ 1/((t:ℝ)^a/2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hRlo
      _ = 2*(t:ℝ)^(-a) := by rw [Real.rpow_neg hT0.le]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (rp_mono (t:ℝ) _ _ hT.le _) (by norm_num)
        dsimp [eta,bandEta]
        linarith only [hαa,hα]
  have hnl : (t:ℝ)^((q:ℝ)-1) ≤ (n:ℝ) := by
    have hcast : ((q-1:ℕ):ℝ)=(q:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
    rw [← hcast,Real.rpow_natCast]
    exact_mod_cast hnlo
  have hnh : (n:ℝ) ≤ (t:ℝ)^(q:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hnhi
  have hnpos : 0 < (n:ℝ) := (rp_pos (t:ℝ) _ hT0).trans_le hnl
  have hexp : ∀ h : ℤ, 0 < h → h ≤ (M:ℤ) →
      ‖blockS Rs W n h‖ ≤ B*(R:ℝ)*(V:ℝ)*(t:ℝ)^(-eta) := by
    intro h hh hhM
    let Y : ℝ := (h:ℝ)*(n:ℝ)
    have hY : Y ≠ 0 := by
      have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
      dsimp [Y]; positivity
    have hoff : ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs, r₁ ≠ r₂ →
        bilinearCorr V Y r₁ r₂ ≤ (V:ℝ)*(3*K*(t:ℝ)^(-2*eta)) := by
      intro r₁ hr₁ r₂ hr₂ hne
      let C := bilinearPairCoeff Y r₁ r₂
      have hCne : C ≠ 0 := bilinearPairCoeff_ne_zero Y hY r₁ r₂ (hrowpos r₁ hr₁) (hrowpos r₂ hr₂) hne
      have htest' := htest V C hVpos hCne
      have hlam := block_lam_bounds q V r₁ r₂ n h M (t:ℝ) a b xi C0 hq hT
        ha (ha.trans hab) hxi hC hVpos hVlo hVhi (hPbound r₁ (hRs hr₁)).2 (hPbound r₂ (hRs hr₂)).2
        hne ⟨hnl,hnh⟩ hh hhM hMbound hEplus hEminus hAbsU hAbsL
      have hterms := derivative_terms q V (t:ℝ) u (recipBlockLam q V C) hq hV hT hVlo hlam.1 hlam.2 hgamma
      have hbound := mul_le_mul_of_nonneg_left hterms (show 0≤K by linarith)
      calc
        _ ≤ K*((V:ℝ)*(recipBlockLam q V C)^(αq q)+(V:ℝ)^(1-βq q)*(recipBlockLam q V C)^(-(αq q))) := htest'
        _ ≤ K*(3*(V:ℝ)*(t:ℝ)^(-2*αq q/5)) := hbound
        _ = _ := by
          have he : -2*αq q/5 = -2*eta := by dsimp [eta,bandEta]; ring
          rw [he]; ring
    rw [blockS_bilinear Rs W V n h (fun w hw' => mem_Ioc.mpr (hw w hw'))]
    exact block_norm_from_corr Rs R V W D K (t:ℝ) eta Y hD hK hT hRpos hcard hrowpos hweights hdiag hoff
  let H := B*(R:ℝ)*(V:ℝ)*(t:ℝ)^(-eta)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hfin := block_minorization Rs W n t R V M C0 s H c (by omega) hRpos hV hC hs hH rfl hr hw hd hM hc0 hc hmi hexp
  have herr : 2*C0*H/s = (8*C0*B*(t:ℝ)^(-eta)/(t:ℝ))*((R:ℝ)*(V:ℝ))^2 := by
    dsimp [H,s]
    field_simp [hT0.ne',hRp.ne',hVp.ne'] <;> ring
  rw [herr] at hfin
  exact hfin

/-! Final theorem. PNT is a hypothesis, never an additional axiom. -/

theorem layer (hθ : ThetaPNT) (q : ℕ) (hq : 3 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in Filter.atTop,
      ∀ n : ℕ, t^(q-1) ≤ n → n ≤ t^q → c*(t:ℝ) ≤ (f n t:ℝ) := by
  classical
  let a := bandA q
  let b := bandB q
  let xi := bandXi q
  let eta := bandEta q
  let k := tailLength q
  let u := (k:ℝ)*a
  let v := (k:ℝ)*b
  obtain ⟨ha,hab,hb,hxi,hka,hkb,hαa,hka0,hEplus,hEminus,hgamma,hη⟩ := layer_exponents q hq
  obtain ⟨C0,hC,hminor⟩ := fejer_minorant
  obtain ⟨K,hK,htest⟩ := recip_Ioc_vdc q (by omega)
  have hCpos : 0 < C0 := by linarith
  have hKpos : 0 < K := by linarith
  obtain ⟨mu,hmu,hmass⟩ := primes_band_mass hθ a b ha hab hb
  let B : ℝ := ((k^k:ℕ):ℝ)*Real.sqrt (2+3*K)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hu : 0 < u := by change 5/6 ≤ u at hka0; linarith
  have hδ : 0 < eta-4*xi := by change 4*xi<eta at hη; linarith
  obtain ⟨J,hJ⟩ := exists_nat_gt (((q:ℝ)+1)/a)
  have hJ' : (q:ℝ)+1 < a*((J:ℝ)+1) := by
    have hh := (div_lt_iff₀ ha).mp hJ
    have hh' : 0 < a := ha
    linarith only [hh,hh',show a*((J:ℝ)+1)=(J:ℝ)*a+a by ring]
  have hJpos : 0 < J := by
    by_contra! h
    have hz : J=0 := by omega
    rw [hz] at hJ
    have hpos : 0 < ((q:ℝ)+1)/a := by positivity
    simp at hJ
    linarith
  let c : ℝ := mu^(k+1)/(8*C0*(J:ℝ)^(k+1))
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), hmass,
    eventually_rpow_ge xi hxi 2,
    eventually_rpow_ge u hu (2*(q:ℝ)),
    eventually_rpow_ge (1/20) (by norm_num) (16*C0*(q.factorial:ℝ)),
    eventually_rpow_ge (1/4) (by norm_num) ((4:ℝ)^(q+1)/(q.factorial:ℝ)),
    eventually_rpow_ge (eta-4*xi) hδ (256*C0^2*B/mu^(k+1))]
    with t ht hmassT hXi hU hAbsU hAbsL hErr
  intro n hnlo hnhi
  let P := primeBand t a b
  let W := words P k
  have hT : 1 < (t:ℝ) := by exact_mod_cast (show 1<t by omega)
  have hT0 : 0 < (t:ℝ) := by linarith
  have hP : ∀ p ∈ P, Nat.Prime p ∧ (t:ℝ)^a ≤ (p:ℝ) ∧ (p:ℝ) ≤ (t:ℝ)^b := by
    intro p hp
    obtain ⟨hpr,hlo,hhi⟩ := mem_primeBand.mp hp
    exact ⟨hpr,hlo.le,hhi.le⟩
  have hPsmall : ∀ p ∈ P, Nat.Prime p ∧ p < t ∧ (t:ℝ)^a ≤ (p:ℝ) := by
    intro p hp
    obtain ⟨hpr,hlo,hhi⟩ := mem_primeBand.mp hp
    have hh : (p:ℝ)<(t:ℝ) := hhi.trans (by simpa using Real.rpow_lt_rpow_of_exponent_lt hT hb)
    exact ⟨hpr,by exact_mod_cast hh,hlo.le⟩
  have hPblock : ∀ p ∈ P, 2≤p ∧ (t:ℝ)^a ≤ (p:ℝ) ∧ (p:ℝ) ≤ (t:ℝ)^b := by
    intro p hp
    exact ⟨(hP p hp).1.two_le,(hP p hp).2⟩
  have hWblock : ∀ w ∈ W, 2≤w.prod ∧ (t:ℝ)^u ≤ (w.prod:ℝ) ∧ (w.prod:ℝ) ≤ (t:ℝ)^v := by
    intro w hw
    have hh := words_prod_bounds P k ((t:ℝ)^a) ((t:ℝ)^b) (by positivity) (fun p hp => (hP p hp).2) w hw
    rw [rp_mul_nat (t:ℝ) a k hT0,rp_mul_nat (t:ℝ) b k hT0] at hh
    have hlow : (t:ℝ)^u ≤ (w.prod:ℝ) := by simpa [u,mul_comm] using hh.1
    have hhigh : (w.prod:ℝ) ≤ (t:ℝ)^v := by simpa [v,mul_comm] using hh.2
    have htwo : (2:ℝ) ≤ (w.prod:ℝ) := by
      have hqR : (3:ℝ)≤q := by exact_mod_cast hq
      exact (show (2:ℝ)≤2*(q:ℝ) by linarith).trans (hU.trans hlow)
    exact ⟨by exact_mod_cast htwo,hlow,hhigh⟩
  have hI : ∀ i ∈ blockIndices P id, (blockBase i:ℝ) ≤ (t:ℝ)^b :=
    fun i hi => (block_bounds P id i ((t:ℝ)^a) ((t:ℝ)^b) hPblock hi).2
  have hW : ∀ j ∈ blockIndices W List.prod, (blockBase j:ℝ) ≤ (t:ℝ)^v :=
    fun j hj => (block_bounds W List.prod j ((t:ℝ)^u) ((t:ℝ)^v) hWblock hj).2
  have hblock : ∀ i ∈ blockIndices P id, ∀ j ∈ blockIndices W List.prod,
      blockMain (blockSlice P id i) (blockSlice W List.prod j) t/(4*C0) -
        (8*C0*B*(t:ℝ)^(-eta)/(t:ℝ))*((blockBase i:ℝ)*(blockBase j:ℝ))^2 ≤
      blockInc (blockSlice P id i) (blockSlice W List.prod j) n t := by
    intro i hi j hj
    let R := blockBase i
    let V := blockBase j
    let Rs := blockSlice P id i
    let Ws := blockSlice W List.prod j
    have hRb := block_bounds P id i ((t:ℝ)^a) ((t:ℝ)^b) hPblock hi
    have hVb := block_bounds W List.prod j ((t:ℝ)^u) ((t:ℝ)^v) hWblock hj
    have hqV : q ≤ V := by
      have hh : (q:ℝ)≤(V:ℝ) := by linarith only [hU,hVb.1]
      exact_mod_cast hh
    have hr : ∀ r ∈ Rs, R < r ∧ r ≤ 2*R := by
      intro r hr'
      exact mem_Ioc.mp (slice_mem_Ioc P id i (fun r hr'' => (hPblock r hr'').1) r hr')
    have hw : ∀ w ∈ Ws, V < w.prod ∧ w.prod ≤ 2*V := by
      intro w hw'
      exact mem_Ioc.mp (slice_mem_Ioc W List.prod j (fun w hw'' => (hWblock w hw'').1) w hw')
    exact analytic_block q n t R V P Rs Ws C0 K hq hC hK hminor htest ht hnlo hnhi rfl
      (filter_subset _ _) (filter_subset _ _) (blockBase_pos i) hqV hr hw hRb.1 hRb.2 hVb.1 hVb.2 hXi hAbsU hAbsL
  have hinc := assemble_blocks P k n t C0 B (t:ℝ) eta ((t:ℝ)^b) ((t:ℝ)^v)
    hC hB hT0 rfl (by positivity) (by positivity) hI hW hblock
  have hbv : b+v=1+2*xi := by
    change ((k:ℝ)+1)*b=1+2*xi at hkb
    dsimp [v]
    linarith only [hkb,show ((k:ℝ)+1)*b=b+(k:ℝ)*b by ring]
  have hpower : ((t:ℝ)^b)^2*((t:ℝ)^v)^2 = (t:ℝ)^(2+4*xi) := by
    rw [← mul_pow,rp_add (t:ℝ) b v hT0,hbv,rp_mul_nat (t:ℝ) (1+2*xi) 2 hT0]
    congr 1 <;> push_cast <;> ring
  have he : (32*C0*B*(t:ℝ)^(-eta)/(t:ℝ))*((t:ℝ)^b)^2*((t:ℝ)^v)^2 =
      32*C0*B*(t:ℝ)*(t:ℝ)^(-(eta-4*xi)) := by
    calc
      _ = (32*C0*B/(t:ℝ))*((t:ℝ)^(-eta)*(((t:ℝ)^b)^2*((t:ℝ)^v)^2)) := by ring
      _ = (32*C0*B/(t:ℝ))*(t:ℝ)^(-eta+(2+4*xi)) := by rw [hpower,rp_add (t:ℝ) _ _ hT0]
      _ = _ := by
        have he' : -eta+(2+4*xi) = 2+(-(eta-4*xi)) := by ring
        rw [he',Real.rpow_add hT0,Real.rpow_two]
        field_simp [hT0.ne']
  rw [he] at hinc
  have herr : 32*C0*B*(t:ℝ)*(t:ℝ)^(-(eta-4*xi)) ≤ mu^(k+1)*(t:ℝ)/(8*C0) := by
    have hm : 0 < mu^(k+1) := pow_pos hmu _
    have hCpos : 0 < C0 := by linarith
    have hp : 0 < (t:ℝ)^(eta-4*xi) := rp_pos (t:ℝ) _ hT0
    have hh := (div_le_iff₀ hm).mp hErr
    have hh' : 32*C0*B / (t:ℝ)^(eta-4*xi) ≤ mu^(k+1)/(8*C0) := by
      apply (div_le_div_iff₀ hp (by positivity : 0<8*C0)).2
      calc
        _ = 256*C0^2*B := by ring
        _ ≤ (t:ℝ)^(eta-4*xi)*mu^(k+1) := hh
        _ = _ := by ring
    rw [Real.rpow_neg hT0.le]
    calc
      _ = (t:ℝ)*(32*C0*B/(t:ℝ)^(eta-4*xi)) := by ring
      _ ≤ (t:ℝ)*(mu^(k+1)/(8*C0)) := mul_le_mul_of_nonneg_left hh' hT0.le
      _ = _ := by ring
  have hmasspow : mu^(k+1) ≤ reciprocalMass P^(k+1) := pow_le_pow_left₀ hmu.le hmassT _
  have hmain : (t:ℝ)*mu^(k+1)/(4*C0) ≤ (t:ℝ)*reciprocalMass P^(k+1)/(4*C0) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmasspow hT0.le) (by positivity)
  have hincLo : mu^(k+1)*(t:ℝ)/(8*C0) ≤ (incidence P (k+1) n t:ℝ) := by
    change (t:ℝ)*reciprocalMass P^(k+1)/(4*C0) - _ ≤ _ at hinc
    linarith only [hinc,herr,hmain,
      show (t:ℝ)*mu^(k+1)/(4*C0)=2*(mu^(k+1)*(t:ℝ)/(8*C0)) by ring]
  have haK : a*((k+1:ℕ):ℝ)=1+xi := by
    push_cast
    change ((k:ℝ)+1)*a=1+xi at hka
    linarith only [hka,show a*((k:ℝ)+1)=((k:ℝ)+1)*a by ring]
  have hprod : ∀ w ∈ words P (k+1), t < w.prod := by
    intro w hw
    have hh := (words_prod_bounds P (k+1) ((t:ℝ)^a) ((t:ℝ)^b) (by positivity)
      (fun p hp => (hP p hp).2) w hw).1
    rw [rp_mul_nat (t:ℝ) a (k+1) hT0,haK,Real.rpow_add hT0,Real.rpow_one] at hh
    have htwo : 2*(t:ℝ) ≤ (w.prod:ℝ) := by
      exact (show 2*(t:ℝ) ≤ (t:ℝ)*(t:ℝ)^xi by rw [mul_comm 2 (t:ℝ)]; exact mul_le_mul_of_nonneg_left hXi hT0.le).trans hh
    exact_mod_cast (show (t:ℝ) < (w.prod:ℝ) by linarith)
  have hsize : ((n+t:ℕ):ℝ) < ((t:ℝ)^a)^(J+1) := by
    have hnR : (n:ℝ) ≤ (t:ℝ)^q := by exact_mod_cast hnhi
    have hTq : (t:ℝ) ≤ (t:ℝ)^q := by
      calc
        (t:ℝ) = (t:ℝ)^(1:ℝ) := (Real.rpow_one (t:ℝ)).symm
        _ ≤ (t:ℝ)^(q:ℝ) := rp_mono (t:ℝ) 1 (q:ℝ) hT.le (by exact_mod_cast (show 1≤q by omega))
        _ = (t:ℝ)^q := Real.rpow_natCast (t:ℝ) q
    have hsum : ((n+t:ℕ):ℝ) ≤ 2*(t:ℝ)^q := by push_cast; linarith
    calc
      _ ≤ 2*(t:ℝ)^q := hsum
      _ ≤ (t:ℝ)*(t:ℝ)^q := mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (2:ℝ)≤(t:ℝ)) (by positivity)
      _ = (t:ℝ)^((q:ℝ)+1) := by rw [Real.rpow_add hT0,Real.rpow_one,Real.rpow_natCast]; ring
      _ < ((t:ℝ)^a)^(J+1) := by
        rw [rp_mul_nat (t:ℝ) a (J+1) hT0]
        apply Real.rpow_lt_rpow_of_exponent_lt hT
        push_cast
        exact hJ'
  have hL : 1 < (t:ℝ)^a := by simpa using Real.rpow_lt_rpow_of_exponent_lt hT ha
  have hcount := incidence_le_f P (k+1) n t J ((t:ℝ)^a) hL hPsmall hprod hsize
  have hcountR : (incidence P (k+1) n t:ℝ) ≤ (J:ℝ)^(k+1)*(f n t:ℝ) := by exact_mod_cast hcount
  have hJpow : 0 < (J:ℝ)^(k+1) := by positivity
  have hmul := hincLo.trans hcountR
  apply le_of_mul_le_mul_left ?_ hJpow
  calc
    (J:ℝ)^(k+1)*(c*(t:ℝ)) = mu^(k+1)*(t:ℝ)/(8*C0) := by
      dsimp [c]
      field_simp [hJpow.ne',show C0≠0 by linarith] <;> ring
    _ ≤ _ := hmul

end
end ThmA

end ThmA_Layer

section ThmA_Factorial

open Finset
open scoped BigOperators

namespace ThmA

/-! Elementary lower range. Everything in this file is over natural
numbers: in particular, no asymptotic or real-power estimates are used.
The threshold is 2^32. -/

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

/-- A non-smooth positive integer has a prime factor at least t
in its complementary part. -/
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

/-- Multiply the inequality for every bad integer, using the
multiplicativity of the smooth component. -/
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

/-- The factorial inequality from the written proof. -/
private lemma low_factorial_ineq (n t : ℕ) :
    t^(lowBadCount t n t) * (t-1).factorial ≤ (n+t)^t := by
  have hF := Nat.le_of_dvd (low_smooth_pos t (lowIntervalProd n t))
    (low_factorial_smooth n t)
  exact (Nat.mul_le_mul_left _ hF).trans ((low_prod_bad t n t).trans (lowIntervalProd_le n t))

/-- Integer-power version of (t-1)! ≥ t^(49t/64).
Use a=t/16+1 and l=t-1-a.  Then 8*l≥7*t,
and t^7≤a^8. -/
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
    exact (by simpa only [one_mul] using Nat.mul_le_mul_right (a^l) hFac0 : a^l ≤ a.factorial*a^l).trans hh
  calc
    t^(49*t) ≤ t^(7*(8*l)) := Nat.pow_le_pow_right htpos (by omega)
    _ = (t^7)^(8*l) := by rw [pow_mul]
    _ ≤ (a^8)^(8*l) := Nat.pow_le_pow_left hpow _
    _ = (a^l)^64 := by simp only [← pow_mul]; congr 1 <;> omega
    _ ≤ _ := Nat.pow_le_pow_left hFac 64

/-- Integer-power version of n+t≤t^(49/32). -/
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

/-- The number of bad positions is at most 49t/64. -/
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

/-- Every good index contributes a different smooth component to f. -/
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

/-- Lower range, with a fully natural statement and no PNT hypothesis. -/
theorem low_range : ∃ t0 : ℕ, ∀ t n : ℕ, t0 ≤ t → n ^ 2 ≤ t ^ 3 → 15 * t ≤ 64 * f n t := by
  refine ⟨2^32, ?_⟩
  intro t n ht hn
  have hbad := low_bad_bound t n ht hn
  have hcard := low_good_bad_card n t
  have hgood := low_good_le_f n t
  omega

end ThmA

end ThmA_Factorial

section ThmA_LayerTwo

open Complex Finset Filter Asymptotics
open scoped BigOperators Topology Asymptotics

namespace ThmA
noncomputable section

/-! Order two: only the analytic exponent estimates and final height
condition are changed. All dyadic and finite-sum lemmas are imported
from the user's compiled Layer.lean. -/

private lemma rp_mul_nat_two (T a : ℝ) (m : ℕ) (hT : 0 < T) :
    (T^a)^m = T^(a*(m:ℝ)) := by
  rw [← Real.rpow_natCast, Real.rpow_mul hT.le]

private lemma rp_div_two (T a b : ℝ) (hT : 0 < T) : T^a / T^b = T^(a-b) := by
  rw [Real.rpow_sub hT]

private lemma rp_one_div_two (T a : ℝ) (hT : 0 < T) : 1/T^a = T^(-a) := by
  rw [Real.rpow_neg hT.le, one_div]

private lemma rp_add_two (T a b : ℝ) (hT : 0 < T) : T^a*T^b = T^(a+b) :=
  (Real.rpow_add hT a b).symm

private lemma rp_mono_two (T a b : ℝ) (hT : 1 ≤ T) (hab : a ≤ b) : T^a ≤ T^b :=
  Real.rpow_le_rpow_of_exponent_le hT hab

private lemma rp_pos_two (T e : ℝ) (hT : 0 < T) : 0 < T^e := Real.rpow_pos_of_pos hT _

/-- All order-two exponent comparisons are rational. -/
lemma layer_exponents_two (q : ℕ) (hq : q = 2) :
    0 < bandA q ∧ bandA q < bandB q ∧ bandB q < 1 ∧ 0 < bandXi q ∧
    ((tailLength q:ℝ)+1)*bandA q = 1+bandXi q ∧
    ((tailLength q:ℝ)+1)*bandB q = 1+2*bandXi q ∧
    (1/10:ℝ) ≤ bandA q ∧ (603/800:ℝ) ≤ (tailLength q:ℝ)*bandA q ∧
    (q:ℝ)+4*bandXi q-bandA q-((q:ℝ)+1)*((tailLength q:ℝ)*bandA q) ≤ -197/400 ∧
    -511/400 ≤ (q:ℝ)-1/2-2*bandB q-((q:ℝ)+1)*((tailLength q:ℝ)*bandB q) ∧
    4*bandXi q < (1/20:ℝ) := by
  subst q
  norm_num [bandA,bandB,bandXi,tailLength,αq]

/-- Convert the integer square inequality to the lower height condition. -/
private lemma height_two (t n : ℕ) (ht : 0 < t) (hn : t^3 ≤ n^2) :
    (t:ℝ)^(3/2:ℝ) ≤ (n:ℝ) := by
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  have hnR : (t:ℝ)^3 ≤ (n:ℝ)^2 := by exact_mod_cast hn
  have he : ((t:ℝ)^(3/2:ℝ))^2 = (t:ℝ)^3 := by
    rw [rp_mul_nat_two (t:ℝ) _ 2 htR]
    rw [show (3/2:ℝ)*((2:ℕ):ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [← he] at hnR
  exact le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg _) hnR

lemma block_lam_bounds_two (q V r₁ r₂ n : ℕ) (h : ℤ) (M : ℕ) (T a b xi C0 : ℝ)
    (hq : 2 ≤ q) (hT : 1 < T)
    (ha : 0 < a) (hb : 0 < b) (hxi : 0 < xi) (hC : 1 ≤ C0)
    (hVq : q ≤ V)
    (hVlo : T^((tailLength q:ℝ)*a)/2 ≤ (V:ℝ))
    (hVhi : (V:ℝ) ≤ T^((tailLength q:ℝ)*b))
    (hr₁ : T^a ≤ (r₁:ℝ) ∧ (r₁:ℝ) ≤ T^b)
    (hr₂ : T^a ≤ (r₂:ℝ) ∧ (r₂:ℝ) ≤ T^b)
    (hne : r₁ ≠ r₂)
    (hn : T^((q:ℝ)-1/2) ≤ (n:ℝ) ∧ (n:ℝ) ≤ T^(q:ℝ))
    (hh : 0 < h) (hhM : h ≤ (M:ℤ)) (hM : (M:ℝ) ≤ 16*C0*T^(4*xi))
    (hEplus : (q:ℝ)+4*xi-a-((q:ℝ)+1)*((tailLength q:ℝ)*a) ≤ -197/400)
    (hEminus : -511/400 ≤ (q:ℝ)-1/2-2*b-((q:ℝ)+1)*((tailLength q:ℝ)*b))
    (hAbsU : 16*C0*(q.factorial:ℝ) ≤ T^((37:ℝ)/400))
    (hAbsL : (4:ℝ)^(q+1)/(q.factorial:ℝ) ≤ T^((9:ℝ)/400)) :
    T^(-13/10:ℝ) ≤ recipBlockLam q V (bilinearPairCoeff ((h:ℝ)*(n:ℝ)) r₁ r₂) ∧
      recipBlockLam q V (bilinearPairCoeff ((h:ℝ)*(n:ℝ)) r₁ r₂) ≤ T^(-2/5:ℝ) := by
  have hT0 : 0 < T := by linarith
  have hCpos : 0 < C0 := by linarith
  let u := (tailLength q:ℝ)*a
  let v := (tailLength q:ℝ)*b
  let U : ℝ := 2*(V:ℝ)+1+(q:ℝ)
  have hf : 0 < (q.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hr : 0 < (r₁:ℝ) := (rp_pos_two T a hT0).trans_le hr₁.1
  have hr' : 0 < (r₂:ℝ) := (rp_pos_two T a hT0).trans_le hr₂.1
  have hH : 1 ≤ (h:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ h by omega)
  have hHM : (h:ℝ) ≤ (M:ℝ) := by exact_mod_cast hhM
  have hN : 0 < (n:ℝ) := (rp_pos_two T ((q:ℝ)-1/2) hT0).trans_le hn.1
  have hQ : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hV : (q:ℝ) ≤ (V:ℝ) := by exact_mod_cast hVq
  have hU : 0 < U := by dsimp [U]; positivity
  have hUlo : T^u ≤ U := by dsimp [U,u] at *; linarith only [hVlo,hQ]
  have hUhi : U ≤ 4*T^v := by dsimp [U,v] at *; linarith only [hVhi,hV,hQ]
  have hdiffU : |1/(r₁:ℝ)-1/(r₂:ℝ)| ≤ 1/T^a := by
    have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (rp_pos_two T a hT0) hr₁.1
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (rp_pos_two T a hT0) hr₂.1
    exact abs_le.mpr ⟨by linarith only [h₂,show 0≤1/(r₁:ℝ) by positivity],
      by linarith only [h₁,show 0≤1/(r₂:ℝ) by positivity]⟩
  have hgap : (1:ℝ) ≤ |(r₂:ℝ)-(r₁:ℝ)| := by
    rcases lt_or_gt_of_ne hne with hh | hh
    · have hhR : (r₁:ℝ)+1 ≤ (r₂:ℝ) := by exact_mod_cast (show r₁+1≤r₂ by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hhR : (r₂:ℝ)+1 ≤ (r₁:ℝ) := by exact_mod_cast (show r₂+1≤r₁ by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hdiffL : 1/T^(2*b) ≤ |1/(r₁:ℝ)-1/(r₂:ℝ)| := by
    have he : 1/(r₁:ℝ)-1/(r₂:ℝ)=((r₂:ℝ)-(r₁:ℝ))/((r₁:ℝ)*(r₂:ℝ)) := by field_simp [hr.ne',hr'.ne'] <;> ring
    rw [he,abs_div,abs_of_pos (mul_pos hr hr')]
    calc
      _ = 1/(T^b*T^b) := by rw [rp_add_two T b b hT0,show b+b=2*b by ring]
      _ ≤ 1/((r₁:ℝ)*(r₂:ℝ)) := div_le_div_of_nonneg_left (by norm_num) (mul_pos hr hr')
        (mul_le_mul hr₁.2 hr₂.2 hr'.le (by positivity))
      _ ≤ _ := div_le_div_of_nonneg_right hgap (by positivity)
  have hLdef : recipBlockLam q V (bilinearPairCoeff ((h:ℝ)*(n:ℝ)) r₁ r₂) = (q.factorial:ℝ)*((h:ℝ)*(n:ℝ)*|1/(r₁:ℝ)-1/(r₂:ℝ)|)/U^(q+1) := by
    dsimp only [U]
    rw [recipBlockLam_eq]
    unfold bilinearPairCoeff
    rw [abs_mul,abs_mul,abs_of_nonneg (by exact_mod_cast hh.le : (0:ℝ)≤(h:ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n)]
  have hUpperPow : T^(u*((q:ℝ)+1)) ≤ U^(q+1) := by
    have hh := pow_le_pow_left₀ (rp_pos_two T u hT0).le hUlo (q+1)
    rw [rp_mul_nat_two T u (q+1) hT0] at hh
    push_cast at hh
    exact hh
  have hLowerPow : U^(q+1) ≤ (4:ℝ)^(q+1)*T^(v*((q:ℝ)+1)) := by
    have hh := pow_le_pow_left₀ hU.le hUhi (q+1)
    rw [mul_pow,rp_mul_nat_two T v (q+1) hT0] at hh
    push_cast at hh
    exact hh
  have hnumU : (q.factorial:ℝ)*((h:ℝ)*(n:ℝ)*|1/(r₁:ℝ)-1/(r₂:ℝ)|) ≤ 16*C0*(q.factorial:ℝ)*T^((q:ℝ)+4*xi-a) := by
    have he : 16*C0*(q.factorial:ℝ)*T^((q:ℝ)+4*xi-a) = (q.factorial:ℝ)*((16*C0*T^(4*xi))*T^(q:ℝ)*(1/T^a)) := by
      rw [rp_one_div_two T a hT0]
      calc
        _ = 16*C0*(q.factorial:ℝ)*((T^(q:ℝ)*T^(4*xi))*T^(-a)) := by
          rw [rp_add_two T (q:ℝ) (4*xi) hT0,rp_add_two T ((q:ℝ)+4*xi) (-a) hT0]
          rw [show (q:ℝ)+4*xi+(-a)=(q:ℝ)+4*xi-a by ring]
        _ = _ := by ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hf.le
    apply mul_le_mul _ hdiffU (abs_nonneg _) (by positivity)
    exact mul_le_mul (hHM.trans hM) hn.2 hN.le (by positivity)
  have hnumL : (q.factorial:ℝ)*T^((q:ℝ)-1/2-2*b) ≤ (q.factorial:ℝ)*((h:ℝ)*(n:ℝ)*|1/(r₁:ℝ)-1/(r₂:ℝ)|) := by
    have he : T^((q:ℝ)-1/2-2*b) = (1:ℝ)*T^((q:ℝ)-1/2)*(1/T^(2*b)) := by
      rw [one_mul, rp_one_div_two T (2*b) hT0, rp_add_two T ((q:ℝ)-1/2) (-(2*b)) hT0]
      congr 1 <;> ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hf.le
    apply mul_le_mul _ hdiffL (by positivity) (by positivity)
    exact mul_le_mul hH hn.1 (by positivity) (by linarith)
  constructor
  · rw [hLdef]
    calc
      T^(-13/10:ℝ) ≤ (q.factorial:ℝ)/(4:ℝ)^(q+1)*T^(-511/400:ℝ) := by
        have hInv : 1/T^((9:ℝ)/400) ≤ (q.factorial:ℝ)/(4:ℝ)^(q+1) := by
          have hp : 0 < (4:ℝ)^(q+1) := by positivity
          apply (div_le_div_iff₀ (rp_pos_two T _ hT0) hp).2
          have hh := (div_le_iff₀ hf).mp hAbsL
          linarith only [hh,show T^((9:ℝ)/400)*(q.factorial:ℝ)=(q.factorial:ℝ)*T^((9:ℝ)/400) by ring]
        calc
          _ = (1/T^((9:ℝ)/400))*T^(-511/400:ℝ) := by
            rw [rp_one_div_two T _ hT0,rp_add_two T _ _ hT0]; congr 1 <;> norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right hInv (by positivity)
      _ ≤ (q.factorial:ℝ)/(4:ℝ)^(q+1)*T^((q:ℝ)-1/2-2*b-v*((q:ℝ)+1)) := by
        apply mul_le_mul_of_nonneg_left (rp_mono_two T _ _ hT.le _) (by positivity)
        dsimp only [v]
        linarith only [hEminus,show ((tailLength q:ℝ)*b)*((q:ℝ)+1)=((q:ℝ)+1)*((tailLength q:ℝ)*b) by ring]
      _ = ((q.factorial:ℝ)*T^((q:ℝ)-1/2-2*b))/((4:ℝ)^(q+1)*T^(v*((q:ℝ)+1))) := by
        rw [← rp_div_two T _ _ hT0]
        ring
      _ ≤ _ := by
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hU _) hLowerPow |>.trans
          (div_le_div_of_nonneg_right hnumL (by positivity))
  · rw [hLdef]
    calc
      _ ≤ (16*C0*(q.factorial:ℝ)*T^((q:ℝ)+4*xi-a))/U^(q+1) := div_le_div_of_nonneg_right hnumU (by positivity)
      _ ≤ (16*C0*(q.factorial:ℝ)*T^((q:ℝ)+4*xi-a))/T^(u*((q:ℝ)+1)) :=
        div_le_div_of_nonneg_left (by positivity) (rp_pos_two T _ hT0) hUpperPow
      _ = 16*C0*(q.factorial:ℝ)*T^((q:ℝ)+4*xi-a-u*((q:ℝ)+1)) := by rw [mul_div_assoc, rp_div_two T _ _ hT0]
      _ ≤ 16*C0*(q.factorial:ℝ)*T^(-197/400:ℝ) := by
        apply mul_le_mul_of_nonneg_left (rp_mono_two T _ _ hT.le _) (by positivity)
        dsimp only [u]
        linarith only [hEplus,show ((tailLength q:ℝ)*a)*((q:ℝ)+1)=((q:ℝ)+1)*((tailLength q:ℝ)*a) by ring]
      _ ≤ T^((37:ℝ)/400)*T^(-197/400:ℝ) := mul_le_mul_of_nonneg_right hAbsU (by positivity)
      _ = _ := by rw [rp_add_two T _ _ hT0]; congr 1 <;> norm_num

/-- The order-two test, with the sharper lower bound on lam. -/
lemma derivative_terms_two (q V : ℕ) (T u lam : ℝ) (hq : q = 2) (hV : 0 < V)
    (hT : 1 < T) (hVlo : T^u/2 ≤ (V:ℝ))
    (hLamLo : T^(-13/10:ℝ) ≤ lam) (hLamHi : lam ≤ T^(-2/5:ℝ))
    (hgamma : (603/800:ℝ) ≤ u) :
    (V:ℝ)*lam^(αq q)+(V:ℝ)^(1-βq q)*lam^(-(αq q)) ≤
      3*(V:ℝ)*T^(-1/10:ℝ) := by
  have hT0 : 0 < T := by linarith
  have hV0 : 0 < (V:ℝ) := by exact_mod_cast hV
  have hlam : 0 < lam := (rp_pos_two T _ hT0).trans_le hLamLo
  have ha : αq q = (1/2:ℝ) := by rw [hq]; norm_num [αq]
  have hb : βq q = (1:ℝ) := by rw [hq]; norm_num [βq]
  rw [ha,hb,sub_self,Real.rpow_zero,one_mul]
  have h1 : lam^(1/2:ℝ) ≤ T^(-1/10:ℝ) := by
    calc
      _ ≤ (T^(-2/5:ℝ))^(1/2:ℝ) := Real.rpow_le_rpow hlam.le hLamHi (by norm_num)
      _ = T^(-1/5:ℝ) := by rw [← Real.rpow_mul hT0.le] <;> norm_num
      _ ≤ _ := rp_mono_two T _ _ hT.le (by norm_num)
  have h2 : lam^(-(1/2:ℝ)) ≤ T^(13/20:ℝ) := by
    calc
      _ ≤ (T^(-13/10:ℝ))^(-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (rp_pos_two T _ hT0) hLamLo (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hT0.le] <;> norm_num
  have h3 : T^(13/20:ℝ) ≤ 2*(V:ℝ)*T^(-1/10:ℝ) := by
    calc
      _ ≤ T^(u+(-1/10)) := rp_mono_two T _ _ hT.le (by linarith)
      _ = T^u*T^(-1/10:ℝ) := by rw [Real.rpow_add hT0]
      _ ≤ (2*(V:ℝ))*T^(-1/10:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hVlo]) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left h1 hV0.le
  linarith only [h4,h2.trans h3,show 3*(V:ℝ)*T^(-1/10:ℝ) =
    (V:ℝ)*T^(-1/10:ℝ)+2*(V:ℝ)*T^(-1/10:ℝ) by ring]

lemma analytic_block_two (q n t R V : ℕ) (P Rs : Finset ℕ) (W : Finset (List ℕ))
    (C0 K : ℝ) (hq : q = 2) (hC : 1 ≤ C0) (hK : 1 ≤ K)
    (hminor : ∀ s : ℝ, 0 < s → s ≤ 1/2 →
      ∃ M : ℕ, (M:ℝ) ≤ C0/s^2 ∧ ∃ c : ℤ → ℂ,
        s/C0 ≤ (c 0).re ∧ (∀ h, ‖c h‖ ≤ s) ∧
        ∀ u : ℝ, (∑ h ∈ Icc (-(M:ℤ)) M, c h * ee (h*u)).re ≤
          (if 1-s ≤ Int.fract u then 1 else 0))
    (htest : ∀ (V : ℕ) (C : ℝ), q ≤ V → C ≠ 0 →
      ‖∑ v ∈ Ioc V (2*V), ee (C/(v:ℝ))‖ ≤
        K*((V:ℝ)*(recipBlockLam q V C)^(αq q)+
          (V:ℝ)^(1-βq q)*(recipBlockLam q V C)^(-(αq q))))
    (ht : 2 ≤ t) (hnlo : t^3 ≤ n^2) (hnhi : n ≤ t^q)
    (hP : P = primeBand t (bandA q) (bandB q))
    (hRs : Rs ⊆ P) (hWs : W ⊆ words P (tailLength q))
    (hRpos : 0 < R) (hVpos : q ≤ V)
    (hr : ∀ r ∈ Rs, R < r ∧ r ≤ 2*R)
    (hw : ∀ w ∈ W, V < w.prod ∧ w.prod ≤ 2*V)
    (hRlo : (t:ℝ)^(bandA q)/2 ≤ (R:ℝ))
    (hRhi : (R:ℝ) ≤ (t:ℝ)^(bandB q))
    (hVlo : (t:ℝ)^((tailLength q:ℝ)*bandA q)/2 ≤ (V:ℝ))
    (hVhi : (V:ℝ) ≤ (t:ℝ)^((tailLength q:ℝ)*bandB q))
    (hXi : 2 ≤ (t:ℝ)^(bandXi q))
    (hAbsU : 16*C0*(q.factorial:ℝ) ≤ (t:ℝ)^((37:ℝ)/400))
    (hAbsL : (4:ℝ)^(q+1)/(q.factorial:ℝ) ≤ (t:ℝ)^((9:ℝ)/400)) :
    let B : ℝ := ((tailLength q ^ tailLength q:ℕ):ℝ)*Real.sqrt (2+3*K)
    blockMain Rs W t/(4*C0) -
      (8*C0*B*(t:ℝ)^(-(1/20:ℝ))/(t:ℝ))*((R:ℝ)*(V:ℝ))^2 ≤ blockInc Rs W n t := by
  dsimp only
  have hCpos : 0 < C0 := by linarith
  have hKpos : 0 < K := by linarith
  let a := bandA q
  let b := bandB q
  let xi := bandXi q
  let eta : ℝ := 1/20
  let k := tailLength q
  let D : ℝ := (k^k:ℕ)
  let B := D*Real.sqrt (2+3*K)
  let u := (k:ℝ)*a
  let v := (k:ℝ)*b
  obtain ⟨ha,hab,hb,hxi,hka,hkb,hαa,hka0,hEplus,hEminus,hη⟩ := layer_exponents_two q hq
  have hT : 1 < (t:ℝ) := by exact_mod_cast (show 1<t by omega)
  have hT0 : 0 < (t:ℝ) := by linarith
  have hV : 0 < V := by omega
  have hRp : 0 < (R:ℝ) := by exact_mod_cast hRpos
  have hVp : 0 < (V:ℝ) := by exact_mod_cast hV
  have hB : 0 ≤ B := by dsimp [B,D]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hPbound : ∀ r ∈ P, Nat.Prime r ∧ (t:ℝ)^a ≤ (r:ℝ) ∧ (r:ℝ) ≤ (t:ℝ)^b := by
    intro r hr'
    rw [hP] at hr'
    obtain ⟨hp,hl,hu⟩ := mem_primeBand.mp hr'
    exact ⟨hp,hl.le,hu.le⟩
  have hWbounds : ∀ w ∈ W, (t:ℝ)^u ≤ (w.prod:ℝ) ∧ (w.prod:ℝ) ≤ (t:ℝ)^v := by
    intro w hw'
    have hh := words_prod_bounds P k ((t:ℝ)^a) ((t:ℝ)^b) (by positivity)
      (fun p hp => (hPbound p hp).2) w (hWs hw')
    rw [rp_mul_nat_two (t:ℝ) a k hT0, rp_mul_nat_two (t:ℝ) b k hT0] at hh
    simpa [u,v,mul_comm] using hh
  have ha_u : a+u=1+xi := by
    change ((k:ℝ)+1)*a=1+xi at hka
    dsimp [u]; linarith only [hka,show ((k:ℝ)+1)*a=a+(k:ℝ)*a by ring]
  have hb_v : b+v=1+2*xi := by
    change ((k:ℝ)+1)*b=1+2*xi at hkb
    dsimp [v]; linarith only [hkb,show ((k:ℝ)+1)*b=b+(k:ℝ)*b by ring]
  have hRVlo : (t:ℝ)^(1+xi) ≤ 4*(R:ℝ)*(V:ℝ) := by
    calc
      _ = (t:ℝ)^a*(t:ℝ)^u := by rw [rp_add_two (t:ℝ) a u hT0,ha_u]
      _ ≤ (2*(R:ℝ))*(2*(V:ℝ)) := mul_le_mul (by linarith only [hRlo]) (by linarith only [hVlo]) (by positivity) (by positivity)
      _ = _ := by ring
  have hRVhi : (R:ℝ)*(V:ℝ) ≤ (t:ℝ)^(1+2*xi) := by
    calc
      _ ≤ (t:ℝ)^b*(t:ℝ)^v := mul_le_mul hRhi hVhi hVp.le (by positivity)
      _ = _ := by rw [rp_add_two (t:ℝ) b v hT0,hb_v]
  let s := (t:ℝ)/(4*(R:ℝ)*(V:ℝ))
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ≤ 1/2 := by
    have hh : (t:ℝ)*2 ≤ 4*(R:ℝ)*(V:ℝ) := by
      calc
        _ ≤ (t:ℝ)*(t:ℝ)^xi := mul_le_mul_of_nonneg_left hXi hT0.le
        _ = (t:ℝ)^(1+xi) := by rw [Real.rpow_add hT0,Real.rpow_one]
        _ ≤ _ := hRVlo
    dsimp [s]
    apply (div_le_iff₀ (by positivity : 0<4*(R:ℝ)*(V:ℝ))).2
    linarith only [hh]
  obtain ⟨M,hM,c,hc0,hc,hmi⟩ := hminor s hs hs2
  have hInvs : 1/s ≤ 4*(t:ℝ)^(2*xi) := by
    calc
      _ = 4*((R:ℝ)*(V:ℝ))/(t:ℝ) := by dsimp [s]; field_simp [hT0.ne',hRp.ne',hVp.ne']
      _ ≤ 4*(t:ℝ)^(1+2*xi)/(t:ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRVhi (by norm_num)) hT0.le
      _ = _ := by
        rw [Real.rpow_add hT0,Real.rpow_one]
        field_simp [hT0.ne']
  have hMbound : (M:ℝ) ≤ 16*C0*(t:ℝ)^(4*xi) := by
    calc
      _ ≤ C0/s^2 := hM
      _ = C0*(1/s)^2 := by ring
      _ ≤ C0*(4*(t:ℝ)^(2*xi))^2 := by gcongr
      _ = _ := by
        rw [mul_pow,rp_mul_nat_two (t:ℝ) (2*xi) 2 hT0]
        have he : 2*xi*((2:ℕ):ℝ)=4*xi := by push_cast; ring
        rw [he]; ring
  have hd : ∀ r ∈ Rs, ∀ w ∈ W, t < r*w.prod := by
    intro r hr' w hw'
    have hh : (t:ℝ)^(1+xi) ≤ (r:ℝ)*(w.prod:ℝ) := by
      rw [← ha_u,Real.rpow_add hT0]
      exact mul_le_mul (hPbound r (hRs hr')).2.1 (hWbounds w hw').1 (by positivity) (Nat.cast_nonneg _)
    have hh2 : 2*(t:ℝ) ≤ (t:ℝ)^(1+xi) := by
      rw [Real.rpow_add hT0,Real.rpow_one]
      calc
        _ = (t:ℝ)*2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hXi hT0.le
    have hh3 : (t:ℝ) < (r:ℝ)*(w.prod:ℝ) := lt_of_lt_of_le (by linarith) (hh2.trans hh)
    exact_mod_cast hh3
  have hcard : Rs.card ≤ R := by
    have hh : Rs ⊆ Ioc R (2*R) := fun r hr' => mem_Ioc.mpr (hr r hr')
    simpa only [card_dyadic_Ioc] using card_le_card hh
  have hrowpos : ∀ r ∈ Rs, 0 < r := fun r hr' => lt_trans hRpos (hr r hr').1
  have hweights : ∀ z ∈ Ioc V (2*V), tupleWeight W z ≤ D := by
    intro z hz
    exact tupleWeight_le P k W hWs (fun p hp => (hPbound p hp).1) z
  have hdiag : 1/(R:ℝ) ≤ 2*(t:ℝ)^(-2*eta) := by
    calc
      _ ≤ 1/((t:ℝ)^a/2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hRlo
      _ = 2*(t:ℝ)^(-a) := by rw [Real.rpow_neg hT0.le]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (rp_mono_two (t:ℝ) _ _ hT.le _) (by norm_num)
        dsimp [eta]
        change (1/10:ℝ) ≤ a at hαa
        linarith only [hαa]
  have hnl : (t:ℝ)^((q:ℝ)-1/2) ≤ (n:ℝ) := by
    rw [hq,show ((2:ℕ):ℝ)-1/2=(3/2:ℝ) by norm_num]
    exact height_two t n (by omega) hnlo
  have hnh : (n:ℝ) ≤ (t:ℝ)^(q:ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hnhi
  have hnpos : 0 < (n:ℝ) := (rp_pos_two (t:ℝ) _ hT0).trans_le hnl
  have hexp : ∀ h : ℤ, 0 < h → h ≤ (M:ℤ) →
      ‖blockS Rs W n h‖ ≤ B*(R:ℝ)*(V:ℝ)*(t:ℝ)^(-eta) := by
    intro h hh hhM
    let Y : ℝ := (h:ℝ)*(n:ℝ)
    have hY : Y ≠ 0 := by
      have hhR : 0 < (h:ℝ) := by exact_mod_cast hh
      dsimp [Y]; positivity
    have hoff : ∀ r₁ ∈ Rs, ∀ r₂ ∈ Rs, r₁ ≠ r₂ →
        bilinearCorr V Y r₁ r₂ ≤ (V:ℝ)*(3*K*(t:ℝ)^(-2*eta)) := by
      intro r₁ hr₁ r₂ hr₂ hne
      let C := bilinearPairCoeff Y r₁ r₂
      have hCne : C ≠ 0 := bilinearPairCoeff_ne_zero Y hY r₁ r₂ (hrowpos r₁ hr₁) (hrowpos r₂ hr₂) hne
      have htest' := htest V C hVpos hCne
      have hlam := block_lam_bounds_two q V r₁ r₂ n h M (t:ℝ) a b xi C0 (by omega) hT
        ha (ha.trans hab) hxi hC hVpos hVlo hVhi (hPbound r₁ (hRs hr₁)).2 (hPbound r₂ (hRs hr₂)).2
        hne ⟨hnl,hnh⟩ hh hhM hMbound hEplus hEminus hAbsU hAbsL
      have hterms := derivative_terms_two q V (t:ℝ) u (recipBlockLam q V C) hq hV hT hVlo hlam.1 hlam.2 hka0
      have hbound := mul_le_mul_of_nonneg_left hterms (show 0≤K by linarith)
      calc
        _ ≤ K*((V:ℝ)*(recipBlockLam q V C)^(αq q)+(V:ℝ)^(1-βq q)*(recipBlockLam q V C)^(-(αq q))) := htest'
        _ ≤ K*(3*(V:ℝ)*(t:ℝ)^(-1/10:ℝ)) := hbound
        _ = _ := by
          have he : (-1/10:ℝ) = -2*eta := by norm_num [eta]
          rw [he]; ring
    rw [blockS_bilinear Rs W V n h (fun w hw' => mem_Ioc.mpr (hw w hw'))]
    exact block_norm_from_corr Rs R V W D K (t:ℝ) eta Y hD hK hT hRpos hcard hrowpos hweights hdiag hoff
  let H := B*(R:ℝ)*(V:ℝ)*(t:ℝ)^(-eta)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hfin := block_minorization Rs W n t R V M C0 s H c (by omega) hRpos hV hC hs hH rfl hr hw hd hM hc0 hc hmi hexp
  have herr : 2*C0*H/s = (8*C0*B*(t:ℝ)^(-eta)/(t:ℝ))*((R:ℝ)*(V:ℝ))^2 := by
    dsimp [H,s]
    field_simp [hT0.ne',hRp.ne',hVp.ne'] <;> ring
  rw [herr] at hfin
  exact hfin

private theorem layer_two_aux (hθ : ThetaPNT) (q : ℕ) (hq : q = 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in Filter.atTop,
      ∀ n : ℕ, t^3 ≤ n^2 → n ≤ t^q → c*(t:ℝ) ≤ (f n t:ℝ) := by
  classical
  let a := bandA q
  let b := bandB q
  let xi := bandXi q
  let eta : ℝ := 1/20
  let k := tailLength q
  let u := (k:ℝ)*a
  let v := (k:ℝ)*b
  obtain ⟨ha,hab,hb,hxi,hka,hkb,hαa,hka0,hEplus,hEminus,hη⟩ := layer_exponents_two q hq
  obtain ⟨C0,hC,hminor⟩ := fejer_minorant
  obtain ⟨K,hK,htest⟩ := recip_Ioc_vdc q (by omega)
  have hCpos : 0 < C0 := by linarith
  have hKpos : 0 < K := by linarith
  obtain ⟨mu,hmu,hmass⟩ := primes_band_mass hθ a b ha hab hb
  let B : ℝ := ((k^k:ℕ):ℝ)*Real.sqrt (2+3*K)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hu : 0 < u := by change (603/800:ℝ) ≤ u at hka0; linarith
  have hδ : 0 < eta-4*xi := by change 4*xi<eta at hη; linarith
  let J : ℕ := 12
  have hJ' : (q:ℝ)+1 < a*((J:ℝ)+1) := by
    dsimp [a,J]
    rw [hq]
    norm_num [bandA,bandXi,αq]
  have hJpos : 0 < J := by norm_num [J]
  let c : ℝ := mu^(k+1)/(8*C0*(J:ℝ)^(k+1))
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ), hmass,
    eventually_rpow_ge xi hxi 2,
    eventually_rpow_ge u hu (2*(q:ℝ)),
    eventually_rpow_ge (37/400) (by norm_num) (16*C0*(q.factorial:ℝ)),
    eventually_rpow_ge (9/400) (by norm_num) ((4:ℝ)^(q+1)/(q.factorial:ℝ)),
    eventually_rpow_ge (eta-4*xi) hδ (256*C0^2*B/mu^(k+1))]
    with t ht hmassT hXi hU hAbsU hAbsL hErr
  intro n hnlo hnhi
  let P := primeBand t a b
  let W := words P k
  have hT : 1 < (t:ℝ) := by exact_mod_cast (show 1<t by omega)
  have hT0 : 0 < (t:ℝ) := by linarith
  have hP : ∀ p ∈ P, Nat.Prime p ∧ (t:ℝ)^a ≤ (p:ℝ) ∧ (p:ℝ) ≤ (t:ℝ)^b := by
    intro p hp
    obtain ⟨hpr,hlo,hhi⟩ := mem_primeBand.mp hp
    exact ⟨hpr,hlo.le,hhi.le⟩
  have hPsmall : ∀ p ∈ P, Nat.Prime p ∧ p < t ∧ (t:ℝ)^a ≤ (p:ℝ) := by
    intro p hp
    obtain ⟨hpr,hlo,hhi⟩ := mem_primeBand.mp hp
    have hh : (p:ℝ)<(t:ℝ) := hhi.trans (by simpa using Real.rpow_lt_rpow_of_exponent_lt hT hb)
    exact ⟨hpr,by exact_mod_cast hh,hlo.le⟩
  have hPblock : ∀ p ∈ P, 2≤p ∧ (t:ℝ)^a ≤ (p:ℝ) ∧ (p:ℝ) ≤ (t:ℝ)^b := by
    intro p hp
    exact ⟨(hP p hp).1.two_le,(hP p hp).2⟩
  have hWblock : ∀ w ∈ W, 2≤w.prod ∧ (t:ℝ)^u ≤ (w.prod:ℝ) ∧ (w.prod:ℝ) ≤ (t:ℝ)^v := by
    intro w hw
    have hh := words_prod_bounds P k ((t:ℝ)^a) ((t:ℝ)^b) (by positivity) (fun p hp => (hP p hp).2) w hw
    rw [rp_mul_nat_two (t:ℝ) a k hT0,rp_mul_nat_two (t:ℝ) b k hT0] at hh
    have hlow : (t:ℝ)^u ≤ (w.prod:ℝ) := by simpa [u,mul_comm] using hh.1
    have hhigh : (w.prod:ℝ) ≤ (t:ℝ)^v := by simpa [v,mul_comm] using hh.2
    have htwo : (2:ℝ) ≤ (w.prod:ℝ) := by
      have hqR : (2:ℝ)≤q := by rw [hq]; norm_num
      exact (show (2:ℝ)≤2*(q:ℝ) by linarith).trans (hU.trans hlow)
    exact ⟨by exact_mod_cast htwo,hlow,hhigh⟩
  have hI : ∀ i ∈ blockIndices P id, (blockBase i:ℝ) ≤ (t:ℝ)^b :=
    fun i hi => (block_bounds P id i ((t:ℝ)^a) ((t:ℝ)^b) hPblock hi).2
  have hW : ∀ j ∈ blockIndices W List.prod, (blockBase j:ℝ) ≤ (t:ℝ)^v :=
    fun j hj => (block_bounds W List.prod j ((t:ℝ)^u) ((t:ℝ)^v) hWblock hj).2
  have hblock : ∀ i ∈ blockIndices P id, ∀ j ∈ blockIndices W List.prod,
      blockMain (blockSlice P id i) (blockSlice W List.prod j) t/(4*C0) -
        (8*C0*B*(t:ℝ)^(-eta)/(t:ℝ))*((blockBase i:ℝ)*(blockBase j:ℝ))^2 ≤
      blockInc (blockSlice P id i) (blockSlice W List.prod j) n t := by
    intro i hi j hj
    let R := blockBase i
    let V := blockBase j
    let Rs := blockSlice P id i
    let Ws := blockSlice W List.prod j
    have hRb := block_bounds P id i ((t:ℝ)^a) ((t:ℝ)^b) hPblock hi
    have hVb := block_bounds W List.prod j ((t:ℝ)^u) ((t:ℝ)^v) hWblock hj
    have hqV : q ≤ V := by
      have hh : (q:ℝ)≤(V:ℝ) := by linarith only [hU,hVb.1]
      exact_mod_cast hh
    have hr : ∀ r ∈ Rs, R < r ∧ r ≤ 2*R := by
      intro r hr'
      exact mem_Ioc.mp (slice_mem_Ioc P id i (fun r hr'' => (hPblock r hr'').1) r hr')
    have hw : ∀ w ∈ Ws, V < w.prod ∧ w.prod ≤ 2*V := by
      intro w hw'
      exact mem_Ioc.mp (slice_mem_Ioc W List.prod j (fun w hw'' => (hWblock w hw'').1) w hw')
    exact analytic_block_two q n t R V P Rs Ws C0 K hq hC hK hminor htest ht hnlo hnhi rfl
      (filter_subset _ _) (filter_subset _ _) (blockBase_pos i) hqV hr hw hRb.1 hRb.2 hVb.1 hVb.2 hXi hAbsU hAbsL
  have hinc := assemble_blocks P k n t C0 B (t:ℝ) eta ((t:ℝ)^b) ((t:ℝ)^v)
    hC hB hT0 rfl (by positivity) (by positivity) hI hW hblock
  have hbv : b+v=1+2*xi := by
    change ((k:ℝ)+1)*b=1+2*xi at hkb
    dsimp [v]
    linarith only [hkb,show ((k:ℝ)+1)*b=b+(k:ℝ)*b by ring]
  have hpower : ((t:ℝ)^b)^2*((t:ℝ)^v)^2 = (t:ℝ)^(2+4*xi) := by
    rw [← mul_pow,rp_add_two (t:ℝ) b v hT0,hbv,rp_mul_nat_two (t:ℝ) (1+2*xi) 2 hT0]
    congr 1 <;> push_cast <;> ring
  have he : (32*C0*B*(t:ℝ)^(-eta)/(t:ℝ))*((t:ℝ)^b)^2*((t:ℝ)^v)^2 =
      32*C0*B*(t:ℝ)*(t:ℝ)^(-(eta-4*xi)) := by
    calc
      _ = (32*C0*B/(t:ℝ))*((t:ℝ)^(-eta)*(((t:ℝ)^b)^2*((t:ℝ)^v)^2)) := by ring
      _ = (32*C0*B/(t:ℝ))*(t:ℝ)^(-eta+(2+4*xi)) := by rw [hpower,rp_add_two (t:ℝ) _ _ hT0]
      _ = _ := by
        have he' : -eta+(2+4*xi) = 2+(-(eta-4*xi)) := by ring
        rw [he',Real.rpow_add hT0,Real.rpow_two]
        field_simp [hT0.ne']
  rw [he] at hinc
  have herr : 32*C0*B*(t:ℝ)*(t:ℝ)^(-(eta-4*xi)) ≤ mu^(k+1)*(t:ℝ)/(8*C0) := by
    have hm : 0 < mu^(k+1) := pow_pos hmu _
    have hCpos : 0 < C0 := by linarith
    have hp : 0 < (t:ℝ)^(eta-4*xi) := rp_pos_two (t:ℝ) _ hT0
    have hh := (div_le_iff₀ hm).mp hErr
    have hh' : 32*C0*B / (t:ℝ)^(eta-4*xi) ≤ mu^(k+1)/(8*C0) := by
      apply (div_le_div_iff₀ hp (by positivity : 0<8*C0)).2
      calc
        _ = 256*C0^2*B := by ring
        _ ≤ (t:ℝ)^(eta-4*xi)*mu^(k+1) := hh
        _ = _ := by ring
    rw [Real.rpow_neg hT0.le]
    calc
      _ = (t:ℝ)*(32*C0*B/(t:ℝ)^(eta-4*xi)) := by ring
      _ ≤ (t:ℝ)*(mu^(k+1)/(8*C0)) := mul_le_mul_of_nonneg_left hh' hT0.le
      _ = _ := by ring
  have hmasspow : mu^(k+1) ≤ reciprocalMass P^(k+1) := pow_le_pow_left₀ hmu.le hmassT _
  have hmain : (t:ℝ)*mu^(k+1)/(4*C0) ≤ (t:ℝ)*reciprocalMass P^(k+1)/(4*C0) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmasspow hT0.le) (by positivity)
  have hincLo : mu^(k+1)*(t:ℝ)/(8*C0) ≤ (incidence P (k+1) n t:ℝ) := by
    change (t:ℝ)*reciprocalMass P^(k+1)/(4*C0) - _ ≤ _ at hinc
    linarith only [hinc,herr,hmain,
      show (t:ℝ)*mu^(k+1)/(4*C0)=2*(mu^(k+1)*(t:ℝ)/(8*C0)) by ring]
  have haK : a*((k+1:ℕ):ℝ)=1+xi := by
    push_cast
    change ((k:ℝ)+1)*a=1+xi at hka
    linarith only [hka,show a*((k:ℝ)+1)=((k:ℝ)+1)*a by ring]
  have hprod : ∀ w ∈ words P (k+1), t < w.prod := by
    intro w hw
    have hh := (words_prod_bounds P (k+1) ((t:ℝ)^a) ((t:ℝ)^b) (by positivity)
      (fun p hp => (hP p hp).2) w hw).1
    rw [rp_mul_nat_two (t:ℝ) a (k+1) hT0,haK,Real.rpow_add hT0,Real.rpow_one] at hh
    have htwo : 2*(t:ℝ) ≤ (w.prod:ℝ) := by
      exact (show 2*(t:ℝ) ≤ (t:ℝ)*(t:ℝ)^xi by rw [mul_comm 2 (t:ℝ)]; exact mul_le_mul_of_nonneg_left hXi hT0.le).trans hh
    exact_mod_cast (show (t:ℝ) < (w.prod:ℝ) by linarith)
  have hsize : ((n+t:ℕ):ℝ) < ((t:ℝ)^a)^(J+1) := by
    have hnR : (n:ℝ) ≤ (t:ℝ)^q := by exact_mod_cast hnhi
    have hTq : (t:ℝ) ≤ (t:ℝ)^q := by
      calc
        (t:ℝ) = (t:ℝ)^(1:ℝ) := (Real.rpow_one (t:ℝ)).symm
        _ ≤ (t:ℝ)^(q:ℝ) := rp_mono_two (t:ℝ) 1 (q:ℝ) hT.le (by exact_mod_cast (show 1≤q by omega))
        _ = (t:ℝ)^q := Real.rpow_natCast (t:ℝ) q
    have hsum : ((n+t:ℕ):ℝ) ≤ 2*(t:ℝ)^q := by push_cast; linarith
    calc
      _ ≤ 2*(t:ℝ)^q := hsum
      _ ≤ (t:ℝ)*(t:ℝ)^q := mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (2:ℝ)≤(t:ℝ)) (by positivity)
      _ = (t:ℝ)^((q:ℝ)+1) := by rw [Real.rpow_add hT0,Real.rpow_one,Real.rpow_natCast]; ring
      _ < ((t:ℝ)^a)^(J+1) := by
        rw [rp_mul_nat_two (t:ℝ) a (J+1) hT0]
        apply Real.rpow_lt_rpow_of_exponent_lt hT
        push_cast
        exact hJ'
  have hL : 1 < (t:ℝ)^a := by simpa using Real.rpow_lt_rpow_of_exponent_lt hT ha
  have hcount := incidence_le_f P (k+1) n t J ((t:ℝ)^a) hL hPsmall hprod hsize
  have hcountR : (incidence P (k+1) n t:ℝ) ≤ (J:ℝ)^(k+1)*(f n t:ℝ) := by exact_mod_cast hcount
  have hJpow : 0 < (J:ℝ)^(k+1) := by positivity
  have hmul := hincLo.trans hcountR
  apply le_of_mul_le_mul_left ?_ hJpow
  calc
    (J:ℝ)^(k+1)*(c*(t:ℝ)) = mu^(k+1)*(t:ℝ)/(8*C0) := by
      dsimp [c]
      field_simp [hJpow.ne',show C0≠0 by linarith] <;> ring
    _ ≤ _ := hmul


/-- Linear estimate on the upper part of the quadratic range. -/
theorem layer_two (hθ : ThetaPNT) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in Filter.atTop,
    ∀ n : ℕ, t ^ 3 ≤ n ^ 2 → n ≤ t ^ 2 → c * (t : ℝ) ≤ (f n t : ℝ) :=
  layer_two_aux hθ 2 rfl

end
end ThmA

end ThmA_LayerTwo

section ThmA_H1

open Filter
open scoped Topology

namespace ThmA

/-- The complete lower range, without a smooth-number distribution input. -/
theorem h1_low (hθ : ThetaPNT) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in Filter.atTop,
    ∀ n : ℕ, n ≤ t ^ 2 → c * (t : ℝ) ≤ (f n t : ℝ) := by
  obtain ⟨t0, hlow⟩ := low_range
  obtain ⟨c2, hc2, hhigh⟩ := layer_two hθ
  refine ⟨min (15/64:ℝ) c2, lt_min (by norm_num) hc2, ?_⟩
  filter_upwards [eventually_ge_atTop t0, hhigh] with t ht htHigh
  intro n hn
  by_cases h : n^2 ≤ t^3
  · have hh := hlow t n ht h
    have hhR : (15:ℝ)*(t:ℝ) ≤ 64*(f n t:ℝ) := by exact_mod_cast hh
    calc
      _ ≤ (15/64:ℝ)*(t:ℝ) := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
      _ ≤ _ := by linarith only [hhR]
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans
      (htHigh n (by omega) hn)

end ThmA

end ThmA_H1


/- ## The step `R1.H1.R1.H1.R1.H2`: the band `t^3 < n^2`, `n ≤ t^2`, is the upper part of the
quadratic range, covered by `ThmA.layer_two` (the bilinear argument with the second-difference test,
which needs only `t^3 ≤ n^2`). The prime number theorem in theta form is supplied by
`chebyshev_asymptotic`. `ThmA.f` is a verbatim copy of `Erdos461.f`. Everything above is the merged
proof `proofs/Erdos461.erdos_461.R2.H1.lean` without its final adapter. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos461.erdos_461.R2.H1.lean

theorem Erdos461_erdos_461_R1_H1_R1_H1_case2Proof : OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1.H2 := by
  obtain ⟨c, hc, h⟩ := ThmA.layer_two chebyshev_asymptotic
  exact ⟨c, hc, h.mono fun t ht n hn hn2 => ht n hn.le hn2⟩



theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1.H1 :=
  OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1.main Erdos461_erdos_461_R1_H1_R1_H1_case1Proof Erdos461_erdos_461_R1_H1_R1_H1_case2Proof

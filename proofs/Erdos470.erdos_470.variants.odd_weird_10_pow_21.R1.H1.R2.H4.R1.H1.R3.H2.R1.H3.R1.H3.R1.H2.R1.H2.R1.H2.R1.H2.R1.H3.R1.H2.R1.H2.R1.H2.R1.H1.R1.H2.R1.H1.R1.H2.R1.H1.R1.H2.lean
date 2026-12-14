import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @AllInStride
/- This is a formalization of a subcase of Fang's bound for odd weird numbers
   (https://arxiv.org/abs/2207.12906). Overlapping scaled divisors give a
   greedy covering of all but small excesses. An exact arithmetic sieve,
   using the last prime linearly when possible, rules out the residual gaps. -/


/-
# Small-excess coverage for the fixed `41²` prefix

The fixed prefix contains `3^3 * 7`, hence `189 ∣ n`.  If the divisor-sum
excess `E` is positive, even, and at most `18`, then the only values which
are not subset sums of the four proper divisors `1, 3, 7, 9` are
`2, 6, 14, 18`.  Every represented excess makes `n` pseudoperfect by
taking the complementary proper divisors, contradicting `n.Weird`.

The complementary-divisor argument is adapted from work by `bdolan02` in
the following Open Math Agents proofs:

* https://github.com/lefttosolve2/open-math-agents/pull/235310
* https://github.com/lefttosolve2/open-math-agents/pull/235023

In particular, see the `pseudoperfect_of_complement` lemma reused by the
later 3/7-branch proof at
https://github.com/lefttosolve2/open-math-agents/blob/823c119b334d39c521ba9383ccf6c8c97cb6f1af/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.lean
-/

namespace Erdos470FortyOne

open Finset ArithmeticFunction

/-- A subset of the proper divisors whose sum is the excess complements to a
subset summing to `n`.  This is the small specialization of the cited
`bdolan02` complement argument. -/
private lemma pseudoperfect_of_excess_subset {n E : ℕ}
    (hn : 0 < n)
    (hproper : (∑ d ∈ n.properDivisors, d) = n + E)
    {s : Finset ℕ} (hsub : s ⊆ n.properDivisors) (hsum : ∑ d ∈ s, d = E) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have hsplit := sum_sdiff (f := fun d : ℕ => d) hsub
  omega

def Represented (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ d ∈ s, d = x

/-- Greedy coverage engine.  A finite checked prefix plus a divisor between
half of `x` and `x - 19` for every larger `x` covers the whole interval.
The strict half bound makes successive chosen divisors strictly decrease,
so the resulting sum really is a finset sum. -/
theorem represented_of_dense_descent {S : Finset ℕ} {X : ℕ}
    (hbase : ∀ x, 19 ≤ x → x < 500 → Represented S x)
    (hdense : ∀ x, 500 ≤ x → x ≤ X →
      ∃ d ∈ S, d ≤ x - 19 ∧ x - d < d) :
    ∀ x, 19 ≤ x → x ≤ X → Represented S x := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
      intro hx19 hxX
      by_cases hx500 : x < 500
      · exact hbase x hx19 hx500
      · obtain ⟨d, hdS, hdtop, hdhalf⟩ := hdense x (by omega) hxX
        have hdr19 : 19 ≤ x - d := by omega
        have hdrx : x - d < x := by
          have hdpos : 0 < d := by omega
          omega
        obtain ⟨s, hsS, hsum⟩ := ih (x - d) hdrx hdr19 (by omega)
        have hdnot : d ∉ s := by
          intro hds
          have hdle : d ≤ ∑ a ∈ s, a :=
            Finset.single_le_sum (f := fun a : ℕ => a) (fun _ _ => Nat.zero_le _) hds
          omega
        refine ⟨insert d s, insert_subset hdS hsS, ?_⟩
        rw [sum_insert hdnot, hsum]
        omega

private def prefixDivisors : List ℕ :=
  [1, 3, 7, 9, 19, 21, 23, 27, 41, 57, 63]

/-- Capped subset-sum dynamic program.  Capping keeps the executable
certificate linear in the target interval rather than exponential in the
number of divisors. -/
private def reachable (cap : ℕ) : List ℕ → Finset ℕ
  | [] => {0}
  | d :: ds =>
      let old := reachable cap ds
      old ∪ (old.image (d + ·)).filter (· ≤ cap)

private lemma mem_reachable_is_represented {cap x : ℕ} {ds : List ℕ}
    (hnd : ds.Nodup) (hx : x ∈ reachable cap ds) :
    Represented ds.toFinset x := by
  induction ds generalizing x with
  | nil =>
      simp only [reachable, mem_singleton] at hx
      subst x
      exact ⟨∅, empty_subset _, by simp⟩
  | cons d ds ih =>
      have hdmem : d ∉ ds := (List.nodup_cons.mp hnd).1
      have hnd' : ds.Nodup := (List.nodup_cons.mp hnd).2
      simp only [reachable, mem_union, mem_filter, mem_image] at hx
      rcases hx with hx | ⟨⟨y, hy, rfl⟩, _⟩
      · obtain ⟨s, hs, hsum⟩ := ih hnd' hx
        exact ⟨s, hs.trans (by simp), hsum⟩
      · obtain ⟨s, hs, hsum⟩ := ih hnd' hy
        have hdnot : d ∉ s := fun h => hdmem (List.mem_toFinset.mp (hs h))
        refine ⟨insert d s, ?_, ?_⟩
        · simpa only [List.toFinset_cons] using insert_subset_insert d hs
        · rw [sum_insert hdnot, hsum]

private lemma prefix_check :
    ∀ x ∈ Finset.Icc 19 252, x ∈ reachable 252 prefixDivisors := by
  decide +kernel

private lemma represented_mono {S T : Finset ℕ} {x : ℕ}
    (hST : S ⊆ T) (hx : Represented S x) : Represented T x := by
  obtain ⟨s, hs, hsum⟩ := hx
  exact ⟨s, hs.trans hST, hsum⟩

/-- Append one coin to an already covered interval.  The inequality on `a`
is precisely what makes the translated old interval overlap the old one. -/
private lemma represented_insert_interval {S : Finset ℕ} {L U a : ℕ}
    (hcov : ∀ x, L ≤ x → x ≤ U → Represented S x)
    (hLpos : 0 < L) (hLU : L ≤ U) (ha : a ∉ S) (haU : a ≤ U - L + 1) :
    ∀ x, L ≤ x → x ≤ U + a → Represented (insert a S) x := by
  intro x hxL hxU
  by_cases hxold : x ≤ U
  · exact represented_mono (subset_insert a S) (hcov x hxL hxold)
  · have hale : a ≤ x := by omega
    have hxaL : L ≤ x - a := by omega
    have hxaU : x - a ≤ U := by omega
    obtain ⟨s, hs, hsum⟩ := hcov (x - a) hxaL hxaU
    have hanot : a ∉ s := fun h => ha (hs h)
    refine ⟨insert a s, insert_subset_insert a hs, ?_⟩
    rw [sum_insert hanot, hsum]
    omega

/-- The fixed divisor prefix covers every sum from `19` through `499`.
The kernel certificate checks the capped interval through `252`, and four
interval insertions transport it beyond the requested endpoint. -/
theorem cover_prefix {n : ℕ} (hd : 138838833 ∣ n) (hn : 138838833 < n) :
    ∀ x, 19 ≤ x → x < 500 → Represented n.properDivisors x := by
  let S0 := prefixDivisors.toFinset
  let S1 := insert 69 S0
  let S2 := insert 123 S1
  let S3 := insert 133 S2
  let S4 := insert 161 S3
  have hprefix : S4 ⊆ n.properDivisors := by
    intro d hdm
    have hdD : d ∣ 138838833 := by
      simp only [S4, S3, S2, S1, S0, prefixDivisors, mem_insert,
        List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact Nat.mem_properDivisors.mpr
      ⟨hdD.trans hd, lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) hdD) hn⟩
  have h0 : ∀ x, 19 ≤ x → x ≤ 252 → Represented S0 x := by
    intro x hx19 hx252
    exact mem_reachable_is_represented (by decide : prefixDivisors.Nodup)
      (prefix_check x (Finset.mem_Icc.mpr ⟨hx19, hx252⟩))
  have h1 : ∀ x, 19 ≤ x → x ≤ 321 → Represented S1 x := by
    exact represented_insert_interval (S := S0) (L := 19) (U := 252) (a := 69)
      h0 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h2 : ∀ x, 19 ≤ x → x ≤ 444 → Represented S2 x := by
    exact represented_insert_interval (S := S1) (L := 19) (U := 321) (a := 123)
      h1 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h3 : ∀ x, 19 ≤ x → x ≤ 577 → Represented S3 x := by
    exact represented_insert_interval (S := S2) (L := 19) (U := 444) (a := 133)
      h2 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h4 : ∀ x, 19 ≤ x → x ≤ 738 → Represented S4 x := by
    exact represented_insert_interval (S := S3) (L := 19) (U := 577) (a := 161)
      h3 (by norm_num) (by norm_num) (by decide) (by norm_num)
  intro x hx19 hx500
  exact represented_mono hprefix (h4 x hx19 (by omega))

/-- Once a divisor-density certificate is available, this packages the
greedy coverage and complement argument into the desired strict excess
bound.  `S` is normally a checked family of divisors generated from the
fixed prefix. -/
theorem excess_le_eighteen_of_dense_divisors {n E : ℕ} {S : Finset ℕ}
    (hw : n.Weird)
    (hsigma : sigma 1 n = 2 * n + E)
    (hS : S ⊆ n.properDivisors)
    (hbase : ∀ x, 19 ≤ x → x < 500 → Represented S x)
    (hdense : ∀ x, 500 ≤ x → x ≤ E →
      ∃ d ∈ S, d ≤ x - 19 ∧ x - d < d) :
    E ≤ 18 := by
  by_contra hE
  have hn : 0 < n := hw.1.pos
  have hproper : (∑ d ∈ n.properDivisors, d) = n + E := by
    have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply, hsigma] at hdiv
    omega
  obtain ⟨s, hsS, hsum⟩ :=
    represented_of_dense_descent hbase hdense E (by omega) le_rfl
  apply hw.2
  exact pseudoperfect_of_excess_subset hn hproper (hsS.trans hS) hsum

private lemma small_divisors_are_proper {n : ℕ} (h189 : 189 ∣ n) (hn : 0 < n) :
    ({1, 3, 7, 9} : Finset ℕ) ⊆ n.properDivisors := by
  obtain ⟨k, rfl⟩ := h189
  have hk : 0 < k := by omega
  intro d hd
  simp only [mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
  · exact Nat.mem_properDivisors.mpr ⟨by omega, by nlinarith⟩
  · exact Nat.mem_properDivisors.mpr ⟨by omega, by nlinarith⟩
  · exact Nat.mem_properDivisors.mpr ⟨by omega, by nlinarith⟩

/-- Coverage lemma for row 14.  The arithmetic/sieve part only has to provide
the exact excess equation, positivity, evenness, and the sharp upper bound
`E ≤ 18`; the slot data supplies `189 ∣ n`. -/
theorem excess_mem_of_small_even {n E : ℕ}
    (h189 : 189 ∣ n)
    (hw : n.Weird)
    (hsigma : sigma 1 n = 2 * n + E)
    (hEpos : 0 < E)
    (hEle : E ≤ 18)
    (hEven : Even E) :
    E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18 := by
  have hn : 0 < n := hw.1.pos
  have hproper : (∑ d ∈ n.properDivisors, d) = n + E := by
    have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply, hsigma] at hdiv
    omega
  have hsmall := small_divisors_are_proper h189 hn
  have notPseudo := hw.2
  rcases hEven with ⟨k, hk⟩
  by_contra hexceptional
  have hcases : E = 4 ∨ E = 8 ∨ E = 10 ∨ E = 12 ∨ E = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {1, 3}) hn hproper
      ((by decide : ({1, 3} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {1, 7}) hn hproper
      ((by decide : ({1, 7} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {1, 9}) hn hproper
      ((by decide : ({1, 9} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {3, 9}) hn hproper
      ((by decide : ({3, 9} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)
  · apply notPseudo
    exact pseudoperfect_of_excess_subset (s := {7, 9}) hn hproper
      ((by decide : ({7, 9} : Finset ℕ) ⊆ {1, 3, 7, 9}).trans hsmall) (by decide)


end Erdos470FortyOne


namespace W470

def Bad (n s : ℕ) : Prop :=
  s = 2 * n + 2 ∨ s = 2 * n + 6 ∨ s = 2 * n + 14 ∨ s = 2 * n + 18

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => geo p j * p + 1

def number (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => x.1 ^ x.2).prod

def total (fs : List (ℕ × ℕ)) : ℕ :=
  (fs.map fun x => geo x.1 x.2).prod

private theorem geo_pos (p e : ℕ) : 0 < geo p e := by
  cases e <;> simp [geo]

private theorem pow_pos_of {p e : ℕ} (hp : 0 < p) : 0 < p ^ e := by
  positivity

private theorem geo_ge_pow {p e : ℕ} (_hp : 0 < p) : p ^ e ≤ geo p e := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
      rw [geo, pow_succ]
      exact Nat.mul_le_mul_right p ih |>.trans (Nat.le_add_right _ _)

private theorem geo_gt_pow {p e : ℕ} (hp : 0 < p) (he : 0 < e) :
    p ^ e < geo p e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  rw [geo, pow_succ]
  have h := geo_ge_pow (p := p) (e := j) hp
  nlinarith

private theorem geo_tel {p e : ℕ} (hp : 0 < p) :
    geo p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [geo, Nat.sub_add_cancel hp]
  | succ e ih =>
      rw [geo, pow_succ]
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp
      nlinarith

private theorem geo_ratio {p e lo : ℕ} (hl : 2 ≤ lo) (hp : lo ≤ p) (_he : 0 < e) :
    geo p e * (lo - 1) < p ^ e * lo := by
  have hp0 : 0 < p := by omega
  have hlo0 : 0 < lo := by omega
  have hbasic : geo p e * (p - 1) < p ^ e * p := by
    have ht := geo_tel (p := p) (e := e) hp0
    rw [pow_succ] at ht
    omega
  have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm lo p]
    omega
  have h1 := Nat.mul_le_mul_left (geo p e) hcross
  have h2 := Nat.mul_lt_mul_of_pos_left hbasic hlo0
  have h3 : geo p e * (p * (lo - 1)) < p ^ e * (p * lo) := by
    nlinarith
  have h3' : p * (geo p e * (lo - 1)) < p * (p ^ e * lo) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using h3
  exact (Nat.mul_lt_mul_left hp0).mp h3'

private theorem total_pos (fs : List (ℕ × ℕ)) : 0 < total fs := by
  induction fs with
  | nil => simp [total]
  | cons x fs ih =>
      simp only [total, List.map_cons, List.prod_cons]
      exact Nat.mul_pos (geo_pos _ _) ih

private theorem number_pos (fs : List (ℕ × ℕ))
    (hp : ∀ x ∈ fs, 0 < x.1) : 0 < number fs := by
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      simp only [number, List.map_cons, List.prod_cons]
      exact Nat.mul_pos (pow_pos_of (hp x (by simp)))
        (ih (fun y hy => hp y (by simp [hy])))

private theorem total_ge_number (fs : List (ℕ × ℕ))
    (hp : ∀ x ∈ fs, 0 < x.1) : number fs ≤ total fs := by
  induction fs with
  | nil => simp [number, total]
  | cons x fs ih =>
      simp only [number, total, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul (geo_ge_pow (hp x (by simp)))
        (ih (fun y hy => hp y (by simp [hy])))

private theorem total_gt_number (fs : List (ℕ × ℕ)) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, 0 < x.1 ∧ 0 < x.2) : number fs < total fs := by
  cases fs with
  | nil => contradiction
  | cons x fs =>
      simp only [number, total, List.map_cons, List.prod_cons]
      have hx := hp x (by simp)
      have htailp : ∀ y ∈ fs, 0 < y.1 := fun y hy => (hp y (by simp [hy])).1
      have htail := total_ge_number fs htailp
      have hpos := number_pos fs htailp
      have hfirst := Nat.mul_lt_mul_of_pos_right (geo_gt_pow hx.1 hx.2) hpos
      have hsecond := Nat.mul_le_mul_left (geo x.1 x.2) htail
      exact hfirst.trans_le hsecond

private theorem ratio_list (fs : List (ℕ × ℕ)) {lo : ℕ} (hl : 2 ≤ lo)
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2) (hne : fs ≠ []) :
    total fs * (lo - 1) ^ fs.length < number fs * lo ^ fs.length := by
  cases fs with
  | nil => contradiction
  | cons x fs =>
      have hx := hp x (by simp)
      have hf := geo_ratio hl hx.1 hx.2
      have htail : total fs * (lo - 1) ^ fs.length ≤
          number fs * lo ^ fs.length := by
        by_cases hempty : fs = []
        · subst fs
          simp [number, total]
        · exact (ratio_list fs hl (fun y hy => hp y (by simp [hy])) hempty).le
      have htpos : 0 < total fs * (lo - 1) ^ fs.length := by
        exact Nat.mul_pos (total_pos fs) (pow_pos (by omega) _)
      have hfirst := Nat.mul_lt_mul_of_pos_right hf htpos
      have hsecond := Nat.mul_le_mul_left (x.1 ^ x.2 * lo) htail
      have hstep := hfirst.trans_le hsecond
      simpa [number, total, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hstep

private theorem lo_pow_le_number (fs : List (ℕ × ℕ)) {lo : ℕ} (hl : 1 ≤ lo)
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2) :
    lo ^ fs.length ≤ number fs := by
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      rcases x with ⟨p, e⟩
      have hx := hp (p, e) (by simp)
      cases e with
      | zero => omega
      | succ j =>
          have hpow : lo ≤ p ^ (j + 1) := by
            rw [pow_succ]
            have hj : 1 ≤ p ^ j := one_le_pow₀ (by omega)
            nlinarith
          have htail := ih (fun y hy => hp y (by simp [hy]))
          have hm : lo ^ fs.length * lo ≤ number fs * p ^ (j + 1) :=
            Nat.mul_le_mul htail hpow
          simpa [number, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hm

theorem prune {N S lo : ℕ} (fs : List (ℕ × ℕ)) (hn : 10 ≤ N) (hs : 20 ≤ S)
    (ha : 27 ∣ N) (hl : 45 ≤ lo) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2)
    (hb : Bad (N * number fs) (S * total fs)) :
    ¬ 27 ∣ S ∧ S < 2 * N ∧
      2 * N * (lo - 1) ^ fs.length < S * lo ^ fs.length ∧
      N * lo ^ fs.length ≤ N * number fs := by
  have hp0 : ∀ x ∈ fs, 0 < x.1 := fun x hx => by have := (hp x hx).1; omega
  have hPpos := number_pos fs hp0
  have hTP := total_gt_number fs hne (fun x hx => ⟨hp0 x hx, (hp x hx).2⟩)
  have hratio := ratio_list fs (by omega) hp hne
  have hloP := lo_pow_le_number fs (by omega) hp
  simp only [Bad] at hb
  have hbase : 27 ∣ 2 * (N * number fs) := by
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ha (number fs)) 2
  have hnS : ¬ 27 ∣ S := by
    intro hS
    have hleft : 27 ∣ S * total fs := dvd_mul_of_dvd_left hS _
    rcases hb with h | h | h | h <;> rw [h] at hleft
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
    · have hc := Nat.dvd_sub hleft hbase
      norm_num at hc
  have hbadgt : 2 * N * number fs < S * total fs := by
    rcases hb with h | h | h | h <;> rw [h] <;> simp [mul_assoc]
  have hSN : S < 2 * N := by
    by_contra h
    have hmul := Nat.mul_le_mul_right (total fs) (show 2 * N ≤ S by omega)
    have hone : number fs + 1 ≤ total fs := by omega
    have hgap := Nat.mul_le_mul_left (2 * N) hone
    have hlarge := hgap.trans (hmul)
    simp only [mul_add, mul_one] at hlarge
    rcases hb with h | h | h | h <;> nlinarith
  have hmain : 2 * N * (lo - 1) ^ fs.length < S * lo ^ fs.length := by
    have hpowpos : 0 < (lo - 1) ^ fs.length := pow_pos (by omega) _
    have h1 := Nat.mul_lt_mul_of_pos_right hbadgt hpowpos
    have h2 := Nat.mul_lt_mul_of_pos_left hratio (by omega : 0 < S)
    have h2' : S * total fs * (lo - 1) ^ fs.length <
        S * number fs * lo ^ fs.length := by
      simpa [mul_assoc] using h2
    have h3raw := h1.trans h2'
    have h3 : (2 * N * (lo - 1) ^ fs.length) * number fs <
        (S * lo ^ fs.length) * number fs := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using h3raw
    exact (Nat.mul_lt_mul_right hPpos).mp h3
  exact ⟨hnS, hSN, hmain, Nat.mul_le_mul_left N hloP⟩




private def badB (n s : ℕ) : Bool :=
  decide (s = 2*n+2 ∨ s = 2*n+6 ∨ s = 2*n+14 ∨ s = 2*n+18)

private def bound : ℕ := 10^21

private def linearOK (N S : ℕ) : Bool :=
  let d := 2*N-S
  decide ((S-2) % d ≠ 0 ∧ (S-6) % d ≠ 0 ∧
    (S-14) % d ≠ 0 ∧ (S-18) % d ≠ 0)

/-- A deliberately fuel-bounded scan.  It succeeds only after reaching the
square size cutoff, so exhausting the fuel can never certify a gap. -/
private def scan (N S : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, p =>
      if N*p^2 < bound then
        !badB (N*p^2) (S*geo p 2) && scan N S fuel (p+1)
      else true

def guardLast (N S lo : ℕ) : Bool :=
  decide (S < 2*N) && linearOK N S &&
    (decide (bound ≤ N*lo^2) ||
      (decide (bound ≤ N*lo^3) && scan N S 4096 lo))

private theorem scan_ok {N S q p fuel : ℕ} (hqp : q ≤ p)
    (hsmall : N*p^2 < bound) (hscan : scan N S fuel q = true) :
    ¬ Bad (N*p^2) (S*geo p 2) := by
  induction fuel generalizing q with
  | zero => simp [scan] at hscan
  | succ fuel ih =>
      rw [scan] at hscan
      split at hscan
      next hqsmall =>
        rw [Bool.and_eq_true] at hscan
        by_cases heq : q = p
        · subst q
          simpa [badB, Bad] using hscan.1
        · have hqp' : q < p := lt_of_le_of_ne hqp heq
          exact ih hqp'.succ_le hscan.2
      next hqbig =>
        have hpow : q^2 ≤ p^2 := Nat.pow_le_pow_left hqp 2
        have hmul := Nat.mul_le_mul_left N hpow
        have hcut : bound ≤ N*q^2 := Nat.le_of_not_gt hqbig
        exact (not_lt_of_ge (hcut.trans hmul) hsmall).elim

private theorem linear_dvd {N S p c : ℕ} (hc : c ≤ S) (_hSN : S ≤ 2*N)
    (h : S*(p+1) = 2*(N*p)+c) : 2*N-S ∣ S-c := by
  refine ⟨p, ?_⟩
  have heq : S*p+S = 2*N*p+c := by
    calc
      S*p+S = S*(p+1) := by ring
      _ = 2*(N*p)+c := h
      _ = 2*N*p+c := by ring
  rw [Nat.sub_mul]
  omega

private theorem pow_two_le {p j : ℕ} (hp : 0 < p) (hj : 2 ≤ j) : p^2 ≤ p^j := by
  exact Nat.pow_le_pow_right hp hj

private theorem pow_three_le {lo p j : ℕ} (hlo : 0 < lo) (hp : lo ≤ p) (hj : 3 ≤ j) :
    lo^3 ≤ p^j := by
  exact (Nat.pow_le_pow_left hp 3).trans (Nat.pow_le_pow_right (by omega) hj)

theorem guardLast_ok {N S lo p j : ℕ} (_hn : 10 ≤ N) (hs : 20 ≤ S)
    (hl : 45 ≤ lo) (hp : lo ≤ p) (hj : 0 < j)
    (hlt : N * p^j < 10^21) (hcheck : guardLast N S lo = true) :
    ¬ Bad (N*p^j) (S*geo p j) := by
  have hlt' : N*p^j < bound := by simpa [bound] using hlt
  simp only [guardLast, Bool.and_eq_true, Bool.or_eq_true] at hcheck
  rcases hcheck with ⟨⟨hSN, hlinear⟩, hhigh⟩
  have hSN' : S < 2*N := of_decide_eq_true hSN
  by_cases hj1 : j = 1
  · subst j
    have hlin : (S-2) % (2*N-S) ≠ 0 ∧ (S-6) % (2*N-S) ≠ 0 ∧
        (S-14) % (2*N-S) ≠ 0 ∧ (S-18) % (2*N-S) ≠ 0 := by
      simpa [linearOK] using hlinear
    intro hbad
    simp only [Bad, geo, pow_one, one_mul] at hbad
    rcases hbad with hbad | hbad | hbad | hbad
    · apply hlin.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.2.1
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
    · apply hlin.2.2.2
      exact Nat.mod_eq_zero_of_dvd (linear_dvd (by omega) hSN'.le hbad)
  · have hj2 : 2 ≤ j := by omega
    rcases hhigh with hsquare | hscan
    · have hsquare' : bound ≤ N*lo^2 := of_decide_eq_true hsquare
      have hlo2 : lo^2 ≤ p^j :=
        (Nat.pow_le_pow_left hp 2).trans (pow_two_le (by omega) hj2)
      have := Nat.mul_le_mul_left N hlo2
      exact (not_lt_of_ge (hsquare'.trans this) hlt').elim
    · rcases hscan with ⟨hcube, hscan⟩
      have hcube' : bound ≤ N*lo^3 := of_decide_eq_true hcube
      have hjlt : j < 3 := by
        by_contra! hj3
        have hpow := pow_three_le (by omega) hp (by omega : 3 ≤ j)
        have := Nat.mul_le_mul_left N hpow
        exact (not_lt_of_ge (hcube'.trans this) hlt').elim
      have hjeq : j = 2 := by omega
      subst j
      exact scan_ok hp hlt' hscan

/-- Unit-step scan for exponents.  Exhaustion fails. -/
def scanTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanTo stop accept fuel (i+1))

theorem scanTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanTo] at ok
  | succ fuel ih =>
    simp only [scanTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · exact ih ok.2 hx (fun i hi => hn i (by omega))

/-- Prime scan specialized to odd positions.  All fixed cutoffs are odd. -/
def scanOddTo (stop accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, i => stop i || (accept i && scanOddTo stop accept fuel (i+2))

theorem scanOddTo_hit {stop accept : ℕ → Bool} {fuel lo x : ℕ}
    (ok : scanOddTo stop accept fuel lo = true) (hx : lo ≤ x)
    (hlo : Odd lo) (hxo : Odd x)
    (hn : ∀ i, lo ≤ i → i ≤ x → stop i = false) : accept x = true := by
  induction fuel generalizing lo with
  | zero => simp [scanOddTo] at ok
  | succ fuel ih =>
    simp only [scanOddTo, hn lo le_rfl hx, Bool.false_or, Bool.and_eq_true] at ok
    rcases hx.eq_or_lt with rfl | hx
    · exact ok.1
    · have hx2 : lo + 2 ≤ x := by
        rcases hlo with ⟨a, ha⟩
        rcases hxo with ⟨b, hb⟩
        omega
      have hlo2 : Odd (lo + 2) := by
        rcases hlo with ⟨a, ha⟩
        use a + 1
        omega
      exact ih ok.2 hx2 hlo2 (fun i hi => hn i (by omega))

def skip (p : ℕ) : Bool :=
  p%3 == 0 || p%5 == 0 || p%7 == 0 || p%11 == 0 || p%13 == 0

lemma skip_prime {p : ℕ} (hp : p.Prime) (h : 45 ≤ p) : skip p = false := by
  have q (j : ℕ) (h1 : 2 ≤ j) (h2 : j < 45) : p%j ≠ 0 := by
    intro hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h|h <;> omega
  simp [skip,q 3 (by decide) (by decide),q 5 (by decide) (by decide),
        q 7 (by decide) (by decide),q 11 (by decide) (by decide),
        q 13 (by decide) (by decide)]

def doneBox (t N S lo : ℕ) : Bool :=
  decide (10^21 ≤ N * lo^t) || decide (S * lo^t ≤ 2*N*(lo-1)^t)


/-- Both terms in the excess are divisible by the gcd of the two prefix
coefficients, no matter how many prime powers are left. -/
private def impossibleGap (N S : ℕ) : Bool :=
  let g := Nat.gcd (2*N) S
  decide (¬g ∣ 2 ∧ ¬g ∣ 6 ∧ ¬g ∣ 14 ∧ ¬g ∣ 18)

private theorem possibleGap {N S x y : ℕ} (h : Bad (N*x) (S*y)) :
    impossibleGap N S = false := by
  let g := Nat.gcd (2*N) S
  have hd : g ∣ 2 * (N*x) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hs : g ∣ S*y := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have gap {e : ℕ} (he : S*y = 2*(N*x) + e) : g ∣ e :=
    (Nat.dvd_add_right hd).mp (he ▸ hs)
  apply decide_eq_false
  intro hg
  rcases h with h|h|h|h
  · exact hg.1 (gap h)
  · exact hg.2.1 (gap h)
  · exact hg.2.2.1 (gap h)
  · exact hg.2.2.2 (gap h)

/-- A Euclidean witness.  Soundness uses only its checked remainders, not the
    fact that it is an inverse (and therefore also covers the non-coprime case). -/
private def coefficient (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel+1, a, x, b, y =>
    if b == 0 then x
    else coefficient m fuel b y (a%b) ((x + m - ((a/b)*y)%m)%m)

private def remainderWitness (N S : ℕ) : ℕ :=
  coefficient (2*N) 96 (2*N) 0 (S%(2*N)) 1

private def remainderGuard (N S : ℕ) : Bool :=
  let m := 2*N
  let u := remainderWitness N S
  let cap := 4 * (bound / N)
  decide ((u*S % m) * cap < u*2 % m ∧
    (u*S % m) * cap < u*6 % m ∧
    (u*S % m) * cap < u*14 % m ∧
    (u*S % m) * cap < u*18 % m)

/-- The cheap gcd test remains useful when `S < N`; at `N ≤ S`, add the
    stronger Euclidean-remainder certificate. -/
private def impossibleHead (N S : ℕ) : Bool :=
  impossibleGap N S || (decide (N ≤ S) && remainderGuard N S)

def walk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, N, S, lo =>
      S%27 == 0 || decide (2*N ≤ S) || doneBox 1 N S lo || guardLast N S lo
  | t+2, N, S, lo =>
      impossibleHead N S || decide (2*N ≤ S) ||
      scanOddTo (doneBox (t+2) N S) (fun p => skip p ||
        scanTo (fun j => decide (10^21 ≤ N * p^j * p^(t+1)))
          (fun j => walk (t+1) (N*p^j) (S*geo p j) (p+2)) 10 1) 5300 lo

def fixed : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], N, S => walk 4 N S 45
  | (p,m)::xs, N,S =>
      scanTo (fun j => decide (10^21 ≤ N*p^j * number xs * 45^4))
        (fun j => fixed xs (N*p^j) (S*geo p j)) 18 m

def slots : List (ℕ × ℕ) := [(3,3),(7,1),(19,1),(23,1),(43,1)]
def Ready : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | lo, (p,j)::xs => lo ≤ p ∧ p.Prime ∧ Odd p ∧ 0 < j ∧ Ready (p+2) xs

lemma ready_all {lo z : ℕ} {fs : List (ℕ × ℕ)} (hr : Ready lo fs) (hz : z ≤ lo) :
    ∀ x ∈ fs, z ≤ x.1 ∧ 0 < x.2 := by
  induction fs generalizing lo with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨p,j⟩
    obtain ⟨hp,_,_,hj,ht⟩ := hr
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨hz.trans hp,hj⟩
    · exact ih ht (by omega) x hx

lemma n_cons (p j : ℕ) (fs : List (ℕ × ℕ)) :
    number ((p,j)::fs) = p^j * number fs := by simp [number]

lemma s_cons (p j : ℕ) (fs : List (ℕ × ℕ)) :
    total ((p,j)::fs) = geo p j * total fs := by simp [total]

lemma not_done {N S lo : ℕ} {fs : List (ℕ × ℕ)} (hn : 10 ≤ N) (hs : 20 ≤ S)
    (ha : 27 ∣ N) (hl : 45 ≤ lo) (hne : fs ≠ [])
    (hp : ∀ x ∈ fs, lo ≤ x.1 ∧ 0 < x.2)
    (hlt : N * number fs < 10^21) (hb : Bad (N * number fs) (S * total fs)) :
    doneBox fs.length N S lo = false := by
  obtain ⟨_,_,hj,hv⟩ := prune fs hn hs ha (by omega) hne hp hb
  rw [doneBox, decide_eq_false (Nat.not_le.mpr (hv.trans_lt hlt)),
    decide_eq_false (Nat.not_le.mpr hj)]
  rfl

private theorem remainderGuard_false {N S R T : ℕ}
    (hn : 10 ≤ N) (hNS : N ≤ S) (hR : 0 < R)
    (hlt : N * R < bound) (hb : Bad (N*R) (S*T)) :
    remainderGuard N S = false := by
  let m := 2*N
  let u := remainderWitness N S
  have hm : 0 < m := by simp [m]; omega
  have hRcap : R ≤ bound / N := by
    apply (Nat.le_div_iff_mul_le (by omega)).2
    simpa [mul_comm] using hlt.le
  apply Bool.eq_false_iff.mpr
  intro hg
  simp only [remainderGuard, decide_eq_true_eq] at hg
  have bad {E : ℕ} (hE : E ≤ 18) (heq : S*T = 2*(N*R)+E)
      (hcert : (u*S % m) * (4*(bound/N)) < u*E % m) : False := by
    have hNT : N*T ≤ N*(4*R) := by
      calc
        N*T ≤ S*T := Nat.mul_le_mul_right T hNS
        _ = 2*(N*R)+E := heq
        _ ≤ N*(4*R) := by nlinarith
    have hT : T ≤ 4*R := Nat.le_of_mul_le_mul_left hNT (by omega)
    have hTcap : T ≤ 4*(bound/N) :=
      hT.trans (Nat.mul_le_mul_left 4 hRcap)
    have hcong : ((u*S % m)*T) % m = u*E % m := by
      calc
        ((u*S % m)*T) % m = (u*S*T) % m := by
          exact Nat.mod_mul_mod _ _ _
        _ = (u*(S*T)) % m := by simp [mul_assoc]
        _ = (u*(2*(N*R)+E)) % m := by rw [heq]
        _ = u*E % m := by
          have htwo : 2*(N*R) = m*R := by simp [m]; ring
          rw [htwo]
          simp [Nat.mul_add, Nat.add_mod, Nat.mul_mod]
    have hstrict : (u*S % m)*T < u*E % m :=
      (Nat.mul_le_mul_left (u*S % m) hTcap).trans_lt hcert
    have hleft : (u*S % m)*T < m :=
      hstrict.trans (Nat.mod_lt _ hm)
    rw [Nat.mod_eq_of_lt hleft] at hcong
    omega
  rcases hb with hb | hb | hb | hb
  · exact bad (by omega) hb hg.1
  · exact bad (by omega) hb hg.2.1
  · exact bad (by omega) hb hg.2.2.1
  · exact bad (by omega) hb hg.2.2.2

private theorem possibleHead {N S : ℕ} {fs : List (ℕ × ℕ)}
    (hn : 10 ≤ N) (hpos : 0 < number fs)
    (hlt : N * number fs < bound)
    (hb : Bad (N * number fs) (S * total fs)) :
    impossibleHead N S = false := by
  simp only [impossibleHead, possibleGap hb, Bool.false_or]
  by_cases hNS : N ≤ S
  · simp only [decide_eq_true hNS, Bool.true_and]
    exact remainderGuard_false hn hNS hpos hlt hb
  · simp [hNS]

theorem walk_ok {N S lo : ℕ} (fs : List (ℕ × ℕ))
    (hn : 10 ≤ N) (hs : 20 ≤ S) (ha : 27 ∣ N) (hl : 45 ≤ lo)
    (ho : Odd lo) (hr : Ready lo fs) (hlt : N * number fs < 10^21)
    (ok : walk fs.length N S lo = true) : ¬ Bad (N * number fs) (S * total fs) := by
  intro hb
  induction fs generalizing N S lo with
  | nil => simp [walk] at ok
  | cons x xs ih =>
    rcases x with ⟨p,j⟩
    have hne : (p,j)::xs ≠ [] := List.cons_ne_nil _ _
    have hA := ready_all hr le_rfl
    obtain ⟨h27,hsn,_,_⟩ := prune _ hn hs ha (by omega) hne hA hb
    have h27' : S % 27 ≠ 0 := fun he => h27 (Nat.dvd_of_mod_eq_zero he)
    obtain ⟨hlo,hp,hop,hj,hrest⟩ := hr
    have h45 := hl.trans hlo
    have hcut (i : ℕ) (hi : lo ≤ i) (hpi : i ≤ p) :
        doneBox ((p,j)::xs).length N S i = false := by
      apply not_done hn hs ha (hl.trans hi) hne _ hlt hb
      exact ready_all
        (show Ready i ((p,j)::xs) from ⟨hpi,hp,hop,hj,hrest⟩) le_rfl
    cases xs with
    | nil =>
      have hzero := hcut lo le_rfl hlo
      rw [List.length_cons, List.length_nil] at ok hzero
      rw [walk] at ok
      simp only [beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at ok
      have hoc : guardLast N S lo = true := by
        rcases ok with ((h|h)|h)|h
        · exact (h27' h).elim
        · exact (Nat.not_le.mpr hsn h).elim
        · simp [hzero] at h
        · exact h
      simp only [n_cons, s_cons, show number [] = 1 by rfl,
        show total [] = 1 by rfl, Nat.mul_one] at hlt hb
      exact guardLast_ok hn hs (by omega) hlo hj hlt hoc hb
    | cons y ys =>
      have hnn : 10 ≤ N * p^j :=
        hn.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
      have hss : 20 ≤ S * geo p j :=
        hs.trans (Nat.le_mul_of_pos_right _ (geo_pos p j))
      have haa : 27 ∣ N * p^j := dvd_mul_of_dvd_left ha _
      have hll : 45 ≤ p+2 := by omega
      have hop2 : Odd (p+2) := by
        rcases hop with ⟨a, ha⟩
        use a+1
        omega
      have hg := possibleHead hn (number_pos _ (fun z hz => by
        have hz' := hA z hz
        omega)) hlt hb
      rw [n_cons, ← Nat.mul_assoc] at hlt hb
      rw [s_cons, ← Nat.mul_assoc] at hb
      rw [List.length_cons,List.length_cons,walk] at ok
      simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
      rcases ok with (h|h)|ok
      · simp [hg] at h
      · exact Nat.not_le.mpr hsn h
      have step := scanOddTo_hit ok hlo ho hop hcut
      rw [skip_prime hp h45, Bool.false_or] at step
      have hpAll := ready_all hrest (show p ≤ p+2 by omega)
      have hpow :=
        (prune (y::ys) hnn hss haa (by omega) (List.cons_ne_nil _ _) hpAll hb).2.2.2
      have hjcut := hpow.trans_lt hlt
      rw [List.length_cons] at hjcut
      have step2 := scanTo_hit step hj (by
        intro i _ hi
        have hi' := Nat.mul_le_mul_left N (Nat.pow_le_pow_right hp.pos hi)
        have hi'' := (Nat.mul_le_mul_right (p^(ys.length+1)) hi').trans_lt hjcut
        exact decide_eq_false (Nat.not_le.mpr hi''))
      exact ih hnn hss haa hll hop2 hrest hlt step2 hb

def Fits (s x : ℕ × ℕ) : Prop := s.1 = x.1 ∧ 1 ≤ x.1 ∧ s.2 ≤ x.2

lemma fits_bound {ds xs : List (ℕ × ℕ)} (h : List.Forall₂ Fits ds xs) :
    number ds ≤ number xs := by
  induction h with
  | nil => exact le_rfl
  | @cons x y ds xs hf _ ih =>
    rcases x with ⟨p,m⟩
    rcases y with ⟨q,e⟩
    obtain ⟨hp,hq,he⟩ := hf
    change p = q at hp
    subst q
    rw [n_cons,n_cons]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hq he) ih

theorem fixed_ok {N S : ℕ} {ds xs ys : List (ℕ × ℕ)}
    (hfit : List.Forall₂ Fits ds xs) (hr : Ready 45 ys) (hy : ys.length = 4)
    (hn : 10 ≤ N * number xs) (hs : 20 ≤ S * total xs)
    (ha : 27 ∣ N * number xs)
    (hlt : N * number xs * number ys < 10^21)
    (ok : fixed ds N S = true) :
    ¬ Bad (N * number xs * number ys) (S * total xs * total ys) := by
  intro hb
  have hne : ys ≠ [] := by rintro rfl; simp at hy
  have hbound :=
    (prune ys hn hs ha (show 45 ≤ 45 by decide) hne
      (ready_all hr le_rfl) hb).2.2.2
  rw [hy] at hbound
  have hsize := hbound.trans_lt hlt
  clear hbound
  induction hfit generalizing N S with
  | nil =>
    simp only [show number [] = 1 by rfl, show total [] = 1 by rfl,
      Nat.mul_one] at *
    rw [fixed, ← hy] at ok
    exact walk_ok ys hn hs ha le_rfl (by decide) hr hlt ok hb
  | @cons x y ds xs hf ht ih =>
    rcases x with ⟨p,m⟩
    rcases y with ⟨q,e⟩
    obtain ⟨hp,hq,he⟩ := hf
    change p = q at hp
    subst q
    change m ≤ e at he
    simp only [n_cons,s_cons,← Nat.mul_assoc] at hn hs ha hlt hb hsize
    rw [fixed] at ok
    have step := scanTo_hit ok he (by
      intro i _ hi
      have hstep := Nat.mul_le_mul
        (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hq hi)) (fits_bound ht)
      exact decide_eq_false
        (Nat.not_le.mpr ((Nat.mul_le_mul_right (45^4) hstep).trans_lt hsize)))
    exact ih hn hs ha hlt step hb hsize

private theorem geo_eq_sum (p e : ℕ) :
    geo p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [geo]
  | succ e ih =>
      rw [geo, geom_sum_succ, ← ih]
      ac_rfl

private theorem coprime_tail {p e : ℕ} (hp : p.Prime) :
    ∀ (fs : List (ℕ × ℕ)),
      (∀ x ∈ fs, x.1.Prime ∧ p < x.1) →
      Nat.Coprime (p^e) (number fs) := by
  intro fs
  induction fs with
  | nil => simp [number]
  | cons x fs ih =>
      intro h
      have hx := h x (List.mem_cons_self ..)
      have htail : ∀ y ∈ fs, y.1.Prime ∧ p < y.1 :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [number, List.map_cons, List.prod_cons]
      exact ((Nat.coprime_primes hp hx.1).mpr (by omega)).pow e x.2 |>.mul_right (ih htail)

theorem sigma_list (fs : List (ℕ × ℕ))
    (h : ∀ x ∈ fs, x.1.Prime)
    (hp : fs.Pairwise (fun x y => x.1 < y.1)) :
    ArithmeticFunction.sigma 1 (number fs) = total fs := by
  induction fs with
  | nil => simp [number, total]
  | cons x fs ih =>
      have hx : x.1.Prime := h x (List.mem_cons_self ..)
      have hpair := List.pairwise_cons.mp hp
      have htail : ∀ y ∈ fs, y.1.Prime :=
        fun y hy => h y (List.mem_cons_of_mem _ hy)
      have hcop : Nat.Coprime (x.1^x.2) (number fs) :=
        coprime_tail hx fs (fun y hy => ⟨htail y hy, hpair.1 y hy⟩)
      change ArithmeticFunction.sigma 1 (x.1^x.2 * number fs) =
        geo x.1 x.2 * total fs
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        ih htail hpair.2, ArithmeticFunction.sigma_one_apply_prime_pow hx,
        geo_eq_sum]

theorem even_total (fs : List (ℕ × ℕ)) (h : (7,1) ∈ fs) : Even (total fs) := by
  induction fs with
  | nil => simp at h
  | cons x fs ih =>
      rw [List.mem_cons] at h
      simp only [total, List.map_cons, List.prod_cons]
      rcases h with rfl | h
      · exact (by norm_num [geo] : Even (geo 7 1)).mul_right _
      · exact (ih h).mul_left _



open ArithmeticFunction

private theorem deficient_sigma_lt {d : ℕ} (h : d.Deficient) :
    sigma 1 d < 2*d := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simpa [two_mul] using Nat.add_lt_add_right h d

private theorem sigma_prime_pow_succ {p k : ℕ} (hp : p.Prime) :
    sigma 1 (p^(k+1)) = p * sigma 1 (p^k) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, geom_sum_succ]

theorem modest {n E p : ℕ} (hn : 0 < n) (hp : p.Prime) (hp41 : 41 ≤ p)
    (hd : p ∣ n) (hmin : ∀ d ∈ n.properDivisors, d.Deficient)
    (he : sigma 1 n = 2*n + E) : 20 * E < n := by
  let e := n.factorization p
  let m := ordCompl[p] n
  have hepos : 0 < e := hp.factorization_pos_of_dvd hn.ne' hd
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hepos.ne'
  have hsplit : p^(k+1) * m = n := by
    simpa [e, hk, m] using Nat.ordProj_mul_ordCompl_eq_self n p
  have hmpos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm
    have hz : n = 0 := by rw [← hsplit, hm, mul_zero]
    omega
  let d := p^k * m
  have hdpos : 0 < d := Nat.mul_pos (pow_pos hp.pos k) hmpos
  have hnform : p*d = n := by
    rw [← hsplit]
    simp only [d, pow_succ]
    ring
  have hdn : d ∣ n := ⟨p, by rw [← hnform, mul_comm]⟩
  have hdlt : d < n := by
    have hh := Nat.mul_lt_mul_of_pos_right hp.one_lt hdpos
    simpa [hnform] using hh
  have hdef : d.Deficient := hmin d (Nat.mem_properDivisors.mpr ⟨hdn, hdlt⟩)
  have hsigDlt : sigma 1 d < 2*d := deficient_sigma_lt hdef
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hn.ne'
  have hsigN : sigma 1 n = sigma 1 (p^(k+1)) * sigma 1 m := by
    rw [← hsplit]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left (k+1))
  have hsigD : sigma 1 d = sigma 1 (p^k) * sigma 1 m := by
    dsimp only [d]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)
  have hsigpk : 1 ≤ sigma 1 (p^k) :=
    sigma_pos 1 _ (pow_ne_zero k hp.ne_zero)
  have hlocal : sigma 1 (p^(k+1)) ≤ (p+1) * sigma 1 (p^k) := by
    rw [sigma_prime_pow_succ hp]
    nlinarith
  have hsigle : sigma 1 n ≤ (p+1) * sigma 1 d := by
    rw [hsigN, hsigD]
    calc
      _ ≤ ((p+1) * sigma 1 (p^k)) * sigma 1 m :=
        Nat.mul_le_mul_right _ hlocal
      _ = _ := by ring
  have hE : E < 2*d := by
    rw [he] at hsigle
    have hstrict := hsigle.trans_lt (Nat.mul_lt_mul_of_pos_left hsigDlt (by omega))
    rw [← hnform] at hstrict
    nlinarith
  calc
    20*E < 20*(2*d) := Nat.mul_lt_mul_of_pos_left hE (by omega)
    _ = 40*d := by ring
    _ < p*d := Nat.mul_lt_mul_of_pos_right (by omega) hdpos
    _ = n := hnform



def Dense (n : ℕ) : Prop :=
  ∀ x u : ℕ, 60 * u ≤ x → 20 * x ≤ n * u →
    ∃ d : ℕ, d ∣ n ∧ d * u ≤ x ∧ 7 * x ≤ 13 * (d * u)

private def GoodChain (n : ℕ) : List ℕ → Prop
  | [] => False
  | [d] => d ∣ n
  | d :: e :: ds => d ∣ n ∧ 7 * e ≤ 13 * d ∧ GoodChain n (e :: ds)

private def lastD (d : ℕ) : List ℕ → ℕ
  | [] => d
  | e :: ds => lastD e ds

private theorem chain_cover {n x u d : ℕ} (ds : List ℕ)
    (hg : GoodChain n (d :: ds)) (hlo : d * u ≤ x)
    (hhi : x ≤ lastD d ds * u) :
    ∃ q : ℕ, q ∣ n ∧ q * u ≤ x ∧ 7 * x ≤ 13 * (q * u) := by
  induction ds generalizing d with
  | nil =>
      simp only [GoodChain, lastD] at hg hhi
      exact ⟨d, hg, hlo, by nlinarith⟩
  | cons e ds ih =>
      simp only [GoodChain] at hg
      by_cases hnow : 7 * x ≤ 13 * (d * u)
      · exact ⟨d, hg.1, hlo, hnow⟩
      · apply ih (d := e) hg.2.2
        · have hlink := Nat.mul_le_mul_right u hg.2.1
          have hlink' : 7 * (e * u) ≤ 13 * (d * u) := by
            simpa [mul_assoc] using hlink
          have hstrict : 13 * (d * u) < 7 * x := by omega
          have := hlink'.trans_lt hstrict
          omega
        · exact hhi

private def startChain : List ℕ :=
  [57, 69, 123, 207, 369, 621, 1107, 1681, 3059, 5453, 9177, 16359,
   27531, 49077, 82593, 147231, 270641, 483759, 862353, 1128771,
   2012157, 3386313, 6036471, 7307307]

private theorem startChain_good : GoodChain 138838833 startChain := by
  norm_num [startChain, GoodChain]

theorem start_dense : Dense 138838833 := by
  intro x u hlo hhi
  have hstart : 57 * u ≤ x := by nlinarith
  have hend : x ≤ 7307307 * u := by
    have hc : 138838833 ≤ 20 * 7307307 := by norm_num
    have hcu := Nat.mul_le_mul_right u hc
    have htrans := hhi.trans hcu
    nlinarith
  exact chain_cover (n := 138838833) (d := 57) startChain.tail
    startChain_good hstart hend

theorem grow_dense {n p : ℕ} (h : Dense n) (_hp : 0 < p)
    (hsmall : 1200 * p ≤ n) : Dense (n * p) := by
  intro x u hlo hhi
  by_cases hlarge : 60 * (p * u) ≤ x
  · have hupp : 20 * x ≤ n * (p * u) := by
      simpa [mul_assoc] using hhi
    obtain ⟨d, hd, hdx, hr⟩ := h x (p * u) hlarge hupp
    refine ⟨d * p, ?_, ?_, ?_⟩
    · exact Nat.mul_dvd_mul_right hd p
    · simpa [mul_assoc, mul_left_comm, mul_comm] using hdx
    · simpa [mul_assoc, mul_left_comm, mul_comm] using hr
  · have hupp : 20 * x ≤ n * u := by
      have hxlt : x < 60 * (p * u) := by omega
      have hx20 : 20 * x ≤ 1200 * (p * u) := by omega
      have hn := Nat.mul_le_mul_right u hsmall
      nlinarith
    obtain ⟨d, hd, hdx, hr⟩ := h x u hlo hupp
    exact ⟨d, hd.trans (dvd_mul_right n p), hdx, hr⟩

theorem dense_step {n x : ℕ} (h : Dense n) (hx : 500 ≤ x)
    (hb : 20 * x ≤ n) :
    ∃ d ∈ n.properDivisors, d ≤ x - 19 ∧ x - d < d := by
  have hlo : 60 * 1 ≤ x - 19 := by omega
  have hhi : 20 * (x - 19) ≤ n * 1 := by omega
  obtain ⟨d, hd, hdx, hr⟩ := h (x - 19) 1 hlo hhi
  simp only [mul_one] at hd hdx hr
  have hdn : d < n := by nlinarith
  have htwice : x < 2 * d := by
    by_contra hnot
    have : 2 * d ≤ x := by omega
    omega
  refine ⟨d, Nat.mem_properDivisors.mpr ⟨hd, hdn⟩, hdx, ?_⟩
  omega







def Fortified (m : ℕ) : Prop := Dense m ∧ 4800000000 ≤ m

lemma fort_pow {m p : ℕ} (h : Fortified m) (hp : 0 < p) (hpc : p ≤ 2000000)
    (e : ℕ) : Fortified (m * p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    obtain ⟨hd,hb⟩ := ih
    exact ⟨grow_dense hd hp (by omega), hb.trans (Nat.le_mul_of_pos_right _ hp)⟩

lemma covered_number {n h p q r t a z b c f i j k l : ℕ}
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hh : h = 43 ∨ h = 47)
    (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t)
    (hn : n = 3^a * 7^z * 19^b * 23^c * 41^2 * h^f * p^i * q^j * r^k * t^l)
    (hlt : n < 10^21) :
    138838833 ∣ n ∧ 138838833 < n ∧ t ∣ n ∧ Dense n := by
  have hhlo : 43 ≤ h := by rcases hh with rfl | rfl <;> omega
  have hhhi : h ≤ 47 := by rcases hh with rfl | rfl <;> omega
  have hh' : 0 < h := by omega
  have hp' : 0 < p := by omega
  have hq' : 0 < q := by omega
  have hr' : 0 < r := by omega
  have ht' : 0 < t := by omega
  have hbase : 138838833 * h * p * q * r * t ≤ n := by
    rw [hn]
    have step : 3^3 * 7^1 * 19^1 * 23^1 * 41^2 * h^1 * p^1 * q^1 * r^1 * t^1 ≤
        3^a * 7^z * 19^b * 23^c * 41^2 * h^f * p^i * q^j * r^k * t^l := by
      gcongr <;> omega
    simpa only [pow_one,
      show 3^3 * 7 * 19 * 23 * 41^2 = (138838833:ℕ) by decide] using step
  have ht2 : 138838833 * 43 * 45 * 45 * 45 * t ≤ n := by
    apply le_trans _ hbase
    gcongr <;> omega
  have tmax : t ≤ 2000000 := by omega
  have pmax : p < 10000 := by
    by_contra! hpbig
    have h' : 138838833 * 43 * 10000 * 10000 * 10000 * 10000 ≤ n := by
      apply le_trans _ hbase
      gcongr <;> omega
    omega
  have hdiv : t ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hz
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le hf
  have hshape : n =
      138838833*h*3^a*7^z*19^b*23^c*h^f*p^i*q^j*r^k*t^l := by
    rw [hn]
    simp only [pow_add, pow_one]
    ring
  have hx : 138838833 ∣ n := by
    rw [hshape]
    exact ⟨h*3^a*7^z*19^b*23^c*h^f*p^i*q^j*r^k*t^l, by ring⟩
  refine ⟨hx, by omega, hdiv, ?_⟩
  have h0 : Fortified (138838833*h) :=
    ⟨grow_dense start_dense hh' (by omega), by nlinarith⟩
  have h1 := fort_pow h0 (by decide : 0 < 3) (by decide) a
  have h2 := fort_pow h1 (by decide : 0 < 7) (by decide) z
  have h3 := fort_pow h2 (by decide : 0 < 19) (by decide) b
  have h4 := fort_pow h3 (by decide : 0 < 23) (by decide) c
  have h5 := fort_pow h4 hh' (by omega) f
  have h6 := fort_pow h5 hp' (by omega) i
  have h7 := fort_pow h6 hq' (by omega) j
  have h8 := fort_pow h7 hr' (by omega) k
  rw [hshape]
  exact (fort_pow h8 ht' tmax l).1



private lemma geo_one_even {p : ℕ} (hp : Odd p) : Even (geo p 1) := by
  simpa [geo] using hp.add_one

set_option maxHeartbeats 600000 in
lemma tail_even {n h p q r t a z b c f i j k l : ℕ}
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hf : 1 ≤ f) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hh : h = 43 ∨ h = 47)
    (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pt : t.Prime)
    (hn : n = 3^a * 7^z * 19^b * 23^c * 41^2 * h^f * p^i * q^j * r^k * t^l)
    (hlt : n < 10^21) :
    Even (total [(3,a),(7,z),(19,b),(23,c),(41,2),(h,f),(p,i),(q,j),(r,k),(t,l)]) := by
  have hhex : 43 ≤ h := by rcases hh with rfl | rfl <;> omega
  have hq45 : 45 ≤ q := by omega
  have hr45 : 45 ≤ r := by omega
  have ht45 : 45 ≤ t := by omega
  have hone : i = 1 ∨ j = 1 ∨ k = 1 ∨ l = 1 := by
    by_contra hnone
    have hi2 : 2 ≤ i := by omega
    have hj2 : 2 ≤ j := by omega
    have hk2 : 2 ≤ k := by omega
    have hl2 : 2 ≤ l := by omega
    have hbig : 138838833 * 43 * 45^8 ≤ n := by
      rw [hn]
      have hs :
          3^3 * 7^1 * 19^1 * 23^1 * 41^2 * 43^1 *
              45^2 * 45^2 * 45^2 * 45^2 ≤
            3^a * 7^z * 19^b * 23^c * 41^2 * h^f *
              p^i * q^j * r^k * t^l := by
        gcongr <;> omega
      norm_num [pow_succ] at hs ⊢
      exact hs
    norm_num at hbig hlt
    omega
  rcases hone with hi1 | hj1 | hk1 | hl1
  · have he : Even (geo p i) := by
      rw [hi1]
      exact geo_one_even (pp.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo 23 c * geo 41 2 * geo h f
    let B := geo q j * geo r k * geo t l
    have hev : Even (A * geo p i * B) := (he.mul_left A).mul_right B
    simpa [total, A, B, mul_assoc] using hev
  · have he : Even (geo q j) := by
      rw [hj1]
      exact geo_one_even (pq.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo 23 c * geo 41 2 * geo h f * geo p i
    let B := geo r k * geo t l
    have hev : Even (A * geo q j * B) := (he.mul_left A).mul_right B
    simpa [total, A, B, mul_assoc] using hev
  · have he : Even (geo r k) := by
      rw [hk1]
      exact geo_one_even (pr.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo 23 c * geo 41 2 * geo h f *
      geo p i * geo q j
    have hev : Even (A * geo r k * geo t l) := (he.mul_left A).mul_right (geo t l)
    simpa [total, A, mul_assoc] using hev
  · have he : Even (geo t l) := by
      rw [hl1]
      exact geo_one_even (pt.odd_of_ne_two (by omega))
    let A := geo 3 a * geo 7 z * geo 19 b * geo 23 c * geo 41 2 * geo h f *
      geo p i * geo q j * geo r k
    have hev : Even (A * geo t l) := he.mul_left A
    simpa [total, A, mul_assoc] using hev

open ArithmeticFunction Erdos470FortyOne

set_option maxHeartbeats 2600000 in
theorem exclude_row {p q r t a z b c f i j k l : ℕ}
    (cert : fixed slots 1681 1723 = true)
    (ha : 3 ≤ a) (hz : 1 ≤ z) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hp : 45 ≤ p) (hpq : p < q) (hqr : q < r) (hrt : r < t)
    (pp : p.Prime) (pq : q.Prime) (pr : r.Prime) (pt : t.Prime) :
    let fs : List (ℕ × ℕ) :=
      [(3,a),(7,z),(19,b),(23,c),(41,2),(43,f),(p,i),(q,j),(r,k),(t,l)]
    let n := number fs
    (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1) →
    n < 10^21 → n.Weird → (∀ v ∈ n.properDivisors, v.Deficient) → False := by
  intro fs n hpw hlt hw hmin
  have hn : n =
      3^a * 7^z * 19^b * 23^c * 41^2 * 43^f * p^i * q^j * r^k * t^l := by
    simp [n,fs,number,mul_assoc]
  obtain ⟨hbase,hbig,htdiv,hden⟩ :=
    covered_number ha hz hb hc hf hi hj hk hl (h := 43) (by decide) (by omega)
      hpq hqr hrt hn hlt
  have hsig : sigma 1 n = total fs := sigma_list fs hpw.1 hpw.2
  have hav : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  obtain ⟨E,heq⟩ := Nat.exists_eq_add_of_le hav.le
  have hE : 0 < E := by omega
  have hEv : Even E := by
    have htot : Even (total fs) := by
      exact tail_even ha hz hb hc hf hi hj hk hl (h := 43) (by decide) (by omega)
        hpq hqr hrt pp pq pr pt hn hlt
    obtain ⟨w,hw'⟩ := htot
    rw [hsig] at heq
    exact ⟨w-n, by omega⟩
  have hsize := modest hw.1.pos pt (by omega) htdiv hmin heq
  have hem := Erdos470FortyOne.excess_le_eighteen_of_dense_divisors hw heq
    (Finset.Subset.refl _) (Erdos470FortyOne.cover_prefix hbase hbig)
    (fun x hx hxE => W470.dense_step hden hx (by omega))
  have h189 : 189 ∣ n := dvd_trans (by decide : 189 ∣ 138838833) hbase
  have hbad : Bad n (sigma 1 n) := by
    rcases Erdos470FortyOne.excess_mem_of_small_even h189 hw heq hE hem hEv with
      h | h | h | h
    · exact .inl (heq.trans (congrArg (2*n + ·) h))
    · exact .inr (.inl (heq.trans (congrArg (2*n + ·) h)))
    · exact .inr (.inr (.inl (heq.trans (congrArg (2*n + ·) h))))
    · exact .inr (.inr (.inr (heq.trans (congrArg (2*n + ·) h))))
  let xs : List (ℕ × ℕ) := [(3,a),(7,z),(19,b),(23,c),(43,f)]
  let ys : List (ℕ × ℕ) := [(p,i),(q,j),(r,k),(t,l)]
  have hfit : List.Forall₂ Fits slots xs :=
    .cons ⟨rfl,by norm_num,ha⟩ (.cons ⟨rfl,by norm_num,hz⟩
      (.cons ⟨rfl,by norm_num,hb⟩ (.cons ⟨rfl,by norm_num,hc⟩
      (.cons ⟨rfl,by norm_num,hf⟩ .nil))))
  have op := pp.odd_of_ne_two (by omega)
  have oq := pq.odd_of_ne_two (by omega)
  have orr := pr.odd_of_ne_two (by omega)
  have ot := pt.odd_of_ne_two (by omega)
  have gap {x y : ℕ} (hx : Odd x) (hy : Odd y) (hlt : x < y) : x+2 ≤ y := by
    obtain ⟨aa,rfl⟩ := hx
    obtain ⟨bb,rfl⟩ := hy
    omega
  have hready : Ready 45 ys :=
    ⟨hp,pp,op,hi,gap op oq hpq,pq,oq,hj,gap oq orr hqr,pr,orr,hk,
      gap orr ot hrt,pt,ot,hl,trivial⟩
  have nn : n = 1681 * number xs * number ys := by
    simp [n,fs,number,xs,ys]; ring
  have ss : sigma 1 n = 1723 * total xs * total ys := by
    rw [hsig]
    simp [total,fs,xs,ys,show geo 41 2 = 1723 by rfl]; ring
  have nlo : 10 ≤ 1681 * number xs := by
    exact le_trans (by decide : 10 ≤ 1681 * number slots)
      (Nat.mul_le_mul_left 1681 (fits_bound hfit))
  have slo : 20 ≤ 1723 * total xs := by
    have hs' := total_gt_number xs (by simp [xs]) (by simp [xs]; omega)
    omega
  have nh : 27 ∣ 1681 * number xs := by
    have h3 : 27 ∣ 3^a := pow_dvd_pow 3 (by omega : 3 ≤ a)
    exact dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left h3 (number [(7,z),(19,b),(23,c),(43,f)])) _
  rw [ss,nn] at hbad
  rw [nn] at hlt
  exact fixed_ok hfit hready rfl nlo slo nh hlt cert hbad

end W470

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem verified_search : W470.fixed W470.slots 1681 1723 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro xs ys h hpw
  obtain ⟨hs,ht,hL⟩ := h
  rcases xs with _ | ⟨⟨p0,a⟩, _ | ⟨⟨p1,z⟩, _ | ⟨⟨p2,b⟩, _ | ⟨⟨p3,c⟩, _ |
    ⟨⟨p4,w⟩, _ | ⟨⟨p5,f⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-,rfl,ha⟩,⟨-,rfl,hz⟩,⟨-,rfl,hb⟩,⟨-,rfl,hc⟩,
    ⟨-,rfl,-,hw⟩,⟨-,rfl,hf⟩⟩ := hs
  subst w
  rcases ys with _ | ⟨⟨p,i⟩, _ | ⟨⟨q,j⟩, _ | ⟨⟨r,k⟩, _ | ⟨⟨t,l⟩, _ |
    ⟨_,_⟩⟩⟩⟩⟩ <;> simp at hL
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hp,_,pp,_,hi,hq,_,pq,_,hj,hr,_,pr,_,hk,ht,_,pt,_,hl,_⟩ := ht
  exact W470.exclude_row verified_search ha hz hb hc hf hi hj hk hl hp (by omega) (by omega)
    (by omega) pp pq pr pt hpw

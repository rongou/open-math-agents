import OMAReductions.R_oeis_a077371_R1

-- Step oeis-a077371.R1.H1: hypothesis H1 of reduction oeis-a077371.R1
-- Credit: @YevhenDiachenko0 (the reduction to the sieve, the index bound and the witness set)
-- The modular sieve (namespace InnerDigits: miss, lifts, middle, early, test, sieve, period,
-- fibPeriod, matchMod, passes, impossible) is copied from the merged root proof:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a077371.lean (author @NONO6202)
-- Its lemma `impossible` rules out F_i = 10 F_j + a 10^(6+u) + b (b = F_i mod 10, 0 < a < 10)
-- for every j, so in the unit equation the power of ten sits at place t <= 5; then
-- F_n = 10 F_m + c with c <= 900009 forces n <= 36, and S is the explicit finite set of
-- (a-b) d 10^t (a-1)^n over n <= 36, t <= 5, d <= 9, with u = a^n (since (a-1) a = 1).

open OMA.S_oeis_a077371 Nat


/-!
# A modular sieve for Fibonacci numbers with Fibonacci interiors

For m ≥ 6 write F_i = 10 F_j + a 10^m + b where b = F_i mod 10.
Work at three precision levels. The triples below give the modulus,
a period for both Fibonacci indices, and a period for m starting at 6.
* 832040 = 8·5·11·31·61, 60, 60
* 2213344 = 32·7·41·241, 240, 60
* 102464 = 64·1601, 480, 600

Only the first level uses all residues. The second and third tests lift
only surviving residues, without requiring the moduli to divide each other.
-/
namespace InnerDigits

def miss (M a b i j k : ℕ) : Bool :=
  fib i % M != (10*fib j+a*10^(6+k)+b) % M

def lifts (a b i j k : ℕ) : Bool :=
  (List.range 2).all fun r => (List.range 2).all fun s =>
    (List.range 10).all fun t =>
      miss 102464 a b (i+240*r) (j+240*s) (k+60*t)

def middle (a b i j k : ℕ) : Bool :=
  (List.range 4).all fun r => (List.range 4).all fun s =>
    miss 2213344 a b (i+60*r) (j+60*s) k ||
      lifts a b (i+60*r) (j+60*s) k

def early (a b i j : ℕ) : Bool :=
  (fib i % 8 != (10*fib j + b) % 8) ||
  ((fib i % 11 != (10*fib j+a+b) % 11) &&
   (fib i % 11 != (10*fib j+a*10+b) % 11))

def test (a : ℕ) : Bool :=
  (List.range 60).all fun i => (List.range 60).all fun j =>
    let b := fib i % 10
    early a b i j || (List.range 60).all fun k =>
      miss 832040 a b i j k || middle a b i j k

set_option maxHeartbeats 6000000 in
lemma sieve : (List.range 9).all (fun d => test (d+1)) = true := by
  decide +kernel

lemma period (f : ℕ → ℕ) {M t : ℕ} (h : ∀ r, f (r+t) ≡ f r [MOD M]) (i : ℕ) :
    f (i%t) ≡ f i [MOD M] := by
  have aux (r q : ℕ) : f r ≡ f (r+t*q) [MOD M] := by
    induction q with
    | zero => simp; exact Nat.ModEq.refl _
    | succ q ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact ih.trans (h _).symm
  simpa only [Nat.mod_add_div] using aux (i%t) (i/t)

lemma fibPeriod (M t : ℕ) (z : fib t ≡ 0 [MOD M]) (o : fib (t+1) ≡ 1 [MOD M])
    (i : ℕ) : fib (i%t) ≡ fib i [MOD M] := by
  apply period fib _ i
  intro r
  induction r using Nat.twoStepInduction with
  | zero => simpa using z
  | one => simpa [add_comm] using o
  | more n ih ih' =>
    rw [show n+2+t=n+t+2 by omega,fib_add_two,fib_add_two (n:=n)]
    rw [show n+1+t=n+t+1 by omega] at ih'
    exact ih.add ih'

lemma matchMod (M t s : ℕ) (z : fib t ≡ 0 [MOD M]) (o : fib (t+1) ≡ 1 [MOD M])
    (p : 10^(6+s) ≡ 10^6 [MOD M]) {i j a b u : ℕ}
    (eq : fib i = 10*fib j + a*10^(6+u) + b) :
    miss M a b (i%t) (j%t) (u%s) = false := by
  have f := fibPeriod M t z o
  have g : 10^(6+u%s) ≡ 10^(6+u) [MOD M] := by
    apply period (fun n => 10^(6+n)) _ u
    intro r
    rw [show 6+(r+s)=6+s+r by omega,pow_add,pow_add 10 6 r]
    exact p.mul_right (10^r)
  have h : fib (i%t) ≡ 10*fib (j%t)+a*10^(6+u%s)+b [MOD M] := by
    apply (f i).trans
    rw [eq]
    exact (((f j).symm.mul_left 10).add (g.symm.mul_left a)).add_right b
  unfold Nat.ModEq at h
  simp [miss,h]

lemma passes {a b i j k : ℕ} (hk : k < 60) (h : miss 832040 a b i j k = false) :
    early a b i j = false := by
  have he : fib i ≡ 10*fib j+a*10^(6+k)+b [MOD 832040] := by
    simpa [miss,Nat.ModEq] using h
  have tab : (List.range 60).all (fun r =>
      10^(6+r)%8 == 0 && (10^(6+r)%11 == 1 || 10^(6+r)%11 == 10)) = true := by
    decide +kernel
  have hh := List.all_eq_true.mp tab k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
  have e8 := he.of_dvd (by decide : 8 ∣ 832040)
  have e11 := he.of_dvd (by decide : 11 ∣ 832040)
  have aux (M c : ℕ) (e : fib i ≡ 10*fib j+a*10^(6+k)+b [MOD M])
      (pow : 10^(6+k) ≡ c [MOD M]) : fib i % M = (10*fib j+a*c+b)%M :=
    e.trans (((pow.mul_left a).add_left (10*fib j)).add_right b)
  have x := aux 8 0 e8 hh.1
  simp only [mul_zero,add_zero] at x
  rcases hh.2 with h1|h10
  · have y := aux 11 1 e11 h1
    rw [mul_one] at y
    simp [early,x,y]
  · simp [early,x,aux 11 10 e11 h10]

set_option maxHeartbeats 2000000 in
lemma impossible {i j a b u : ℕ} (ha : 0 < a) (ax : a < 10) (last : fib i % 10 = b)
    (eq : fib i = 10*fib j + a*10^(6+u) + b) : False := by
  have h0 := matchMod 832040 60 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) eq
  have h1 := matchMod 2213344 240 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) eq
  have h2 := matchMod 102464 480 600 (by decide +kernel) (by decide +kernel) (by decide +kernel) eq
  have digit : fib (i%60) % 10 = b := Eq.trans
    ((fibPeriod 832040 60 (by decide +kernel) (by decide +kernel) i).of_dvd
      (by decide : 10 ∣ 832040)) last
  have w : test a = true := by
    have u' := List.all_eq_true.mp sieve (a-1) (List.mem_range.mpr (by omega))
    simpa only [Nat.sub_add_cancel ha] using u'
  have v := List.all_eq_true.mp (List.all_eq_true.mp w (i%60)
    (List.mem_range.mpr (by omega))) (j%60) (List.mem_range.mpr (by omega))
  simp only [digit,passes (by omega : u%60 < 60) h0,Bool.false_or] at v
  have z := List.all_eq_true.mp v (u%60) (List.mem_range.mpr (by omega))
  simp only [h0,Bool.false_or] at z
  have y := List.all_eq_true.mp (List.all_eq_true.mp z (i%240/60)
    (List.mem_range.mpr (by omega))) (j%240/60) (List.mem_range.mpr (by omega))
  rw [show i%60+60*(i%240/60)=i%240 by omega,show j%60+60*(j%240/60)=j%240 by omega,
    h1,Bool.false_or] at y
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp y (i%480/240)
    (List.mem_range.mpr (by omega))) (j%480/240) (List.mem_range.mpr (by omega)))
    (u%600/60) (List.mem_range.mpr (by omega))
  rw [show i%240+240*(i%480/240)=i%480 by omega,show j%240+240*(j%480/240)=j%480 by omega,
    show u%60+60*(u%600/60)=u%600 by omega,h2] at t
  contradiction

end InnerDigits

namespace W13A077371
open Nat OMA.R_oeis_a077371_R1

theorem fib_succ_le (k : ℕ) (hk : 1 ≤ k) : fib (k+1) ≤ 2 * fib k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show j + 1 + 1 = j + 2 by rfl, fib_add_two]
  have := fib_mono (show j ≤ j + 1 by omega)
  omega

/-- If `F_n = 10 F_m + c` with `c ≤ 900009`, then `n ≤ 36`. -/
theorem fib_window {n m c : ℕ} (h : fib n = 10 * fib m + c) (hc : c ≤ 900009) : n ≤ 36 := by
  by_contra! hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have h2 : fib (k+2) = fib k + fib (k+1) := fib_add_two
  have h3 : fib (k+3) = fib (k+1) + fib (k+2) := fib_add_two
  have h4 : fib (k+4) = fib (k+2) + fib (k+3) := fib_add_two
  have h5 : fib (k+5) = fib (k+3) + fib (k+4) := fib_add_two
  have h6 : fib (k+6) = fib (k+4) + fib (k+5) := fib_add_two
  have hk1 : fib (k+1) ≤ 2 * fib k := fib_succ_le k (by omega)
  have big : 1346269 ≤ fib k := by
    have := fib_mono (show 31 ≤ k by omega)
    have h31 : fib 31 = 1346269 := by decide +kernel
    omega
  by_cases hm : m ≤ k + 1
  · have := fib_mono hm
    omega
  · have := fib_mono (show k + 2 ≤ m by omega)
    have pos : 0 < fib (k+1) := fib_pos.mpr (by omega)
    omega

theorem im_diff_mul (z : ℤ) :
    (((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - ⟨1, -1⟩) * (z : QuadraticAlgebra ℚ 1 1)).im = 2 * z := by
  rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  ring

/-- Binet: the unit equation in `ℚ(√5)` is the integer equation `F_n = 10 F_m + X + e`. -/
theorem int_eq {n m X e : ℕ}
    (h : (⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1)^n - (⟨1, -1⟩ : QuadraticAlgebra ℚ 1 1)^n
      - 10*((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1)^m - (⟨1, -1⟩ : QuadraticAlgebra ℚ 1 1)^m)
      - ((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - ⟨1, -1⟩)*(e : QuadraticAlgebra ℚ 1 1)
      = ((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - ⟨1, -1⟩)*(X : QuadraticAlgebra ℚ 1 1)) :
    fib n = 10 * fib m + X + e := by
  have ha : (⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1)^2 = ⟨0, 1⟩ + 1 := by
    ext <;> norm_num [pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hb : (⟨1, -1⟩ : QuadraticAlgebra ℚ 1 1)^2 = ⟨1, -1⟩ + 1 := by
    ext <;> norm_num [pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  rw [quadratic_binet _ _ ha hb, quadratic_binet _ _ ha hb] at h
  have hK : ((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - ⟨1, -1⟩) *
      ((((fib n : ℤ) - 10 * (fib m : ℤ) - (e : ℤ) - (X : ℤ) : ℤ)) : QuadraticAlgebra ℚ 1 1) = 0 := by
    push_cast
    linear_combination h
  have him := congrArg QuadraticAlgebra.im hK
  rw [im_diff_mul, QuadraticAlgebra.im_zero] at him
  have hz : ((fib n : ℤ) - 10 * (fib m : ℤ) - (e : ℤ) - (X : ℤ) : ℤ) = 0 := by
    have hq : (((fib n : ℤ) - 10 * (fib m : ℤ) - (e : ℤ) - (X : ℤ) : ℤ) : ℚ) = 0 := by linarith
    exact_mod_cast hq
  omega

theorem unit_inv : ((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - 1) * ⟨0, 1⟩ = 1 := by
  ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The witness for `(n, t, d)`: `(a-b) * (d*10^t) * (a-1)^n`, where `(a-1)*a = 1`. -/
noncomputable def f (p : (ℕ × ℕ) × ℕ) : QuadraticAlgebra ℚ 1 1 :=
  ((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - ⟨1, -1⟩) * ((p.2 * 10^p.1.2 : ℕ) : QuadraticAlgebra ℚ 1 1) *
      ((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - 1)^p.1.1

/-- The finite set `S`: witnesses for `n ≤ 36`, `t ≤ 5`, `d ≤ 9`. -/
noncomputable def W : Finset (QuadraticAlgebra ℚ 1 1) :=
  ((Finset.range 37 ×ˢ Finset.range 6) ×ˢ Finset.range 10).image f

theorem W_mem {n t d : ℕ} (hn : n ≤ 36) (ht : t < 6) (hd : d < 10) : f ((n, t), d) ∈ W := by
  simp only [W, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  exact ⟨((n, t), d), ⟨⟨show n < 37 by omega, ht⟩, hd⟩, rfl⟩

theorem W_eq (n t d : ℕ) :
    ((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - ⟨1, -1⟩) * ((d*10^t : ℕ) : QuadraticAlgebra ℚ 1 1) =
      f ((n, t), d) * (⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1)^n := by
  unfold f
  rw [mul_assoc _ (((⟨0, 1⟩ : QuadraticAlgebra ℚ 1 1) - 1)^n), ← mul_pow, unit_inv, one_pow, mul_one]

/-- The root's modular sieve: a power of ten at place `≥ 6` is impossible, whatever `F_m` is. -/
theorem small_place {n m t d e : ℕ} (hd : 0 < d) (hd' : d < 10) (he : e < 10)
    (h : fib n = 10 * fib m + d*10^t + e) : t < 6 := by
  by_contra! ht
  obtain ⟨u, rfl⟩ : ∃ u, t = 6 + u := ⟨t - 6, by omega⟩
  have dv : 10 ∣ d * 10^(6+u) := Dvd.dvd.mul_left (dvd_pow_self 10 (by omega)) d
  exact InnerDigits.impossible (i := n) (j := m) (u := u) hd hd' (b := e) (by omega) (by omega)

theorem bounds {n m t d e : ℕ} (hd : 0 < d) (hd' : d < 10) (he : e < 10)
    (h : fib n = 10 * fib m + d*10^t + e) : n ≤ 36 ∧ t < 6 := by
  have ht : t < 6 := small_place hd hd' he h
  have hc : d*10^t ≤ 9*10^5 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact ⟨fib_window (m := m) (c := d*10^t + e) (by omega) (by omega), ht⟩

set_option maxRecDepth 100000 in
theorem h1 : OMA.R_oeis_a077371_R1.H1 := by
  unfold OMA.R_oeis_a077371_R1.H1
  intro a b
  refine ⟨W, ?_⟩
  intro n m t d hd hd' heq
  have hfib : fib n = 10 * fib m + d*10^t + 0 :=
    int_eq (X := d*10^t) (e := 0) (by rw [Nat.cast_zero, mul_zero, sub_zero]; exact heq)
  obtain ⟨hn, ht⟩ := bounds hd hd' (by omega) hfib
  have hz := W_mem hn ht hd'
  have hw := W_eq n t d
  exact ⟨f ((n, t), d), hz, a^n, by simp, hw⟩

end W13A077371

theorem OMA.solution : OMA.R_oeis_a077371_R1.H1 := W13A077371.h1

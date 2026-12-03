import OMAStatements.S_oeis_a265733
import Mathlib

/-!
The candidate n-digit primes are a repunit and single-digit changes to it.
Sieve the changes by the product of all 17 primes at most 271 for which
10^720 = 1 modulo 9p (the factor 9 also handles the repunit).
For each length residue n mod 720 the sieve depends only on the digit
position mod 720. Count all complete blocks and the remaining prefix.
The two hypotheses cover only lengths for which this upper bound
still exceeds 4n. The normalization and sizes 1, 2, and 3 are checked.
-/

namespace OMA.R_oeis_a265733_R1
open Finset

private def rep : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * rep n

private lemma rep_formula (n : ℕ) : 9 * rep n + 1 = 10 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep, pow_succ, ← ih]
    ring

private def raw (n i d : ℕ) : ℤ :=
  (rep n : ℤ) + ((d : ℤ) - 1) * (10 : ℤ)^i

private lemma ofDigits_all_ones (l : List ℕ) (hl : l.length ≤ l.count 1) :
    @Nat.ofDigits ℕ _ 10 l = rep l.length := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at hl
      simp only [Nat.ofDigits, List.length_cons, rep]
      rw [ih (by omega)]
      rfl
    · rw [List.length_cons, List.count_cons_of_ne hd] at hl
      have h := List.count_le_length (a := 1) (l := l)
      omega

private lemma ofDigits_almost_ones (l : List ℕ) (hl : l.length ≤ l.count 1 + 1)
    (hr : ∀ d ∈ l, d < 10) :
    (@Nat.ofDigits ℕ _ 10 l : ℤ) = rep l.length ∨
      ∃ i d : ℕ, i < l.length ∧ d < 10 ∧ d ≠ 1 ∧
        (@Nat.ofDigits ℕ _ 10 l : ℤ) = raw l.length i d := by
  induction l with
  | nil => exact Or.inl rfl
  | cons d l ih =>
    by_cases hd : d = 1
    · subst d
      simp only [List.length_cons, List.count_cons_self] at hl
      rcases ih (by omega) (fun x hx => hr x (List.mem_cons_of_mem _ hx)) with h | ⟨i,v,hi,hv,hv1,h⟩
      · left
        simp only [Nat.ofDigits, List.length_cons, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, h]
      · right
        refine ⟨i+1,v,by simp; omega,hv,hv1,?_⟩
        simp only [Nat.ofDigits, List.length_cons, raw, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, h, pow_succ]
        ring
    · right
      rw [List.length_cons, List.count_cons_of_ne hd] at hl
      refine ⟨0,d,by simp,hr d (List.mem_cons_self),hd,?_⟩
      simp only [Nat.ofDigits, List.length_cons, raw, rep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, pow_zero, mul_one]
      have ht := congrArg (fun x : ℕ => (x : ℤ)) (ofDigits_all_ones l (by omega))
      change (d : ℤ) + 10 * (@Nat.ofDigits ℕ _ 10 l : ℤ) = _
      rw [ht]
      ring

private def modulus : ℕ := 7010469897851959709466739443
private def period : ℕ := 720

private lemma rep_add (a b : ℕ) : rep (a+b) = rep a + 10^a*rep b := by
  have ha := rep_formula a
  have hb := rep_formula b
  have hab := rep_formula (a+b)
  rw [pow_add, ← ha, ← hb] at hab
  nlinarith

set_option maxRecDepth 10000 in
private lemma period_rep : rep period % modulus = 0 := by
  decide

private lemma period_pow : 10 ^ period % modulus = 1 := by
  rw [← rep_formula, Nat.add_mod, Nat.mul_mod, period_rep]
  norm_num [modulus]

private lemma mod_period_rep (n : ℕ) : (rep n : ℤ) ≡ (rep (n % period) : ℤ) [ZMOD (modulus : ℤ)] := by
  have hmod : ∀ k : ℕ, rep (period*k) % modulus = 0 := by
    intro k
    induction k with
    | zero => simp [rep]
    | succ k ih =>
      rw [Nat.mul_succ, rep_add, Nat.add_mod, Nat.mul_mod, ih, period_rep]
      simp
  have hn : n % period + period * (n / period) = n := Nat.mod_add_div _ _
  have h : rep n % modulus = rep (n % period) % modulus := by
    conv_lhs => rw [← hn, rep_add, Nat.add_mod, Nat.mul_mod, hmod]
    simp
  exact_mod_cast h

private lemma mod_period_pow (i : ℕ) : (10 : ℤ)^i ≡ (10 : ℤ)^(i % period) [ZMOD (modulus : ℤ)] := by
  have hn : i % period + period * (i / period) = i := Nat.mod_add_div _ _
  have hperiod : (10 : ℤ)^period ≡ 1 [ZMOD (modulus : ℤ)] := by exact_mod_cast period_pow
  conv_lhs => rw [← hn, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (Int.ModEq.refl ((10 : ℤ)^(i % period))).mul (hperiod.pow _)

private def ok (r i d : ℕ) : Bool :=
  ((raw r i d).gcd (modulus : ℤ)) == 1

private lemma ok_period (n i d : ℕ) : ok n i d = ok (n % period) (i % period) d := by
  have hp := (mod_period_rep n).add ((Int.ModEq.refl ((d : ℤ) - 1)).mul (mod_period_pow i))
  have he : (raw n i d) % (modulus : ℤ) = raw (n % period) (i % period) d % (modulus : ℤ) := hp
  simp only [ok, ← Int.gcd_emod (raw n i d), he, Int.gcd_emod]

private def surviving (r m : ℕ) : ℕ :=
  ∑ i ∈ range m, ((range 10).filter (fun d => d ≠ 1 ∧ ok r (i % period) d)).card

private lemma surviving_add_period (r q t : ℕ) :
    surviving r (period*q+t) = q * surviving r period + surviving r t := by
  let f (i : ℕ) := ((range 10).filter (fun d => d ≠ 1 ∧ ok r (i % period) d)).card
  have shift (k i : ℕ) : f (period*k+i) = f i := by
    simp [f, Nat.add_mod]
  have blocks : (∑ i ∈ range (period*q), f i) = q * surviving r period := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, sum_range_add, ih, Nat.succ_mul]
      simp only [shift]
      rfl
  change (∑ i ∈ range (period*q+t), f i) = _
  rw [sum_range_add, blocks]
  simp only [shift]
  rfl

private lemma prime_coprime_modulus {p : ℕ} (hp : p.Prime) (h : 271 < p) :
    p.Coprime modulus := by
  have hq (q : ℕ) (hqp : q < p) (hq : 0 < q) : p.Coprime q := by
    apply (hp.coprime_iff_not_dvd).2
    exact Nat.not_dvd_of_pos_of_lt hq hqp
  change p.Coprime (3*7*11*13*17*19*31*37*41*61*73*101*137*181*211*241*271)
  repeat' apply Nat.Coprime.mul_right
  all_goals apply hq <;> omega

private lemma card_bound (n : ℕ) (hn : 4 ≤ n) :
    OMA.S_oeis_a265733.a n ≤ 1 + surviving (n % period) n := by
  let r := n % period
  let good := ((range n) ×ˢ range 10).filter (fun (i,d) => d ≠ 1 ∧ ok r (i % period) d)
  let image := good.image (fun (i,d) => (raw n i d).toNat)
  have hcard : good.card = surviving r n := by
    unfold good surviving
    rw [card_filter, sum_product]
    simp_rw [card_filter]
  unfold OMA.S_oeis_a265733.a
  calc
    _ ≤ (insert (rep n) image).card := by
      apply card_le_card
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpm,hprime,hcount⟩
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hpm
      have hd : (Nat.digits 10 p).length = n := by
        have h1 := (Nat.digits_length_le_iff (by decide : 1 < 10) p).2 hhi
        have h2 := (Nat.lt_digits_length_iff (by decide : 1 < 10) p).2 hlo
        omega
      have hdl : (Nat.digits 10 p).length ≤ (Nat.digits 10 p).count 1 + 1 := by omega
      rcases ofDigits_almost_ones (Nat.digits 10 p) hdl
        (fun d hm => Nat.digits_lt_base (by decide : 1 < 10) hm) with h | ⟨i,d,hi,hd',hd1,he⟩
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at h
        rw [Nat.ofDigits_digits, hd] at h
        exact mem_insert.mpr (Or.inl (by exact_mod_cast h))
      · change (@Nat.ofDigits ℕ _ 10 (Nat.digits 10 p) : ℤ) = _ at he
        rw [Nat.ofDigits_digits, hd] at he
        have hpbig : 271 < p := by
          have hpow : 10^3 ≤ 10^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hc := (prime_coprime_modulus hprime hpbig).gcd_eq_one
        have hok : ok r (i % period) d := by
          rw [show r = n % period from rfl, ← ok_period n i d]
          simp [ok, ← he, Int.gcd_natCast_natCast, hc]
        apply mem_insert_of_mem
        apply mem_image.mpr
        refine ⟨(i,d), ?_, ?_⟩
        · simpa [good,mem_filter,mem_product,mem_range,hd] using
            (show (i < n ∧ d < 10) ∧ d ≠ 1 ∧ ok r (i % period) d from ⟨⟨by omega,hd'⟩,hd1,hok⟩)
        · simp [← he]
    _ ≤ image.card + 1 := card_insert_le _ _
    _ ≤ 1 + surviving r n := by
      have h := card_image_le (s := good) (f := fun (i,d) => (raw n i d).toNat)
      change image.card ≤ good.card at h
      omega

private lemma covered {n : ℕ} (hn : period ≤ n)
    (hs : surviving (n % period) period ≤ 4*period)
    (ht : surviving (n % period) period + surviving (n % period) (n % period) + 1 ≤
      4 * (period + n % period)) : OMA.S_oeis_a265733.a n ≤ 4*n := by
  let r := n % period
  let q := n / period
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by decide : 0 < period)).2 (by simpa using hn)
  have h : period*q+r=n := by simpa [r,q,add_comm] using Nat.mod_add_div n period
  have hb := card_bound n (by unfold period at hn; omega)
  change OMA.S_oeis_a265733.a n ≤ 1 + surviving r n at hb
  have hb' : OMA.S_oeis_a265733.a n ≤ 1 + (q * surviving r period + surviving r r) := by
    rw [← surviving_add_period, h]
    exact hb
  change surviving r period ≤ 4*period at hs
  change surviving r period + surviving r r + 1 ≤ 4*(period+r) at ht
  have hmul := Nat.mul_le_mul_left (q-1) hs
  have hq' : q - 1 + 1 = q := by omega
  have he (u : ℕ) : q*u = (q-1)*u+u := by
    nth_rw 1 [← hq']
    rw [add_mul, one_mul]
  calc
    OMA.S_oeis_a265733.a n ≤ 1 + (q * surviving r period + surviving r r) := hb'
    _ ≤ (q-1)*(4*period) + 4*(period+r) := by rw [he]; omega
    _ = q*(4*period)+4*r := by rw [he]; ring
    _ = 4*n := by rw [← h]; ring


private def bound (n : ℕ) : ℕ :=
  1 + (n / period) * surviving (n % period) period + surviving (n % period) (n % period)

private lemma bound_holds (n : ℕ) (hn : 4 ≤ n) : OMA.S_oeis_a265733.a n ≤ bound n := by
  have h := card_bound n hn
  have he : surviving (n % period) n =
      (n / period) * surviving (n % period) period + surviving (n % period) (n % period) := by
    rw [← surviving_add_period, add_comm (period * (n / period)), Nat.mod_add_div]
  unfold bound
  rw [he] at h
  omega

open OMA.S_oeis_a265733 (a r)

private lemma small_one : a 1 = 4 := by decide
private lemma small_two : a 2 = 8 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private lemma small_three : a 3 = 10 := by
  have h : (Ico 100 1000).filter (fun p =>
      p.Prime ∧ 2 ≤ (Nat.digits 10 p).count 1) =
      (Ico 100 1000).filter (fun p => 2 ≤ (Nat.digits 10 p).count 1 ∧ p.Prime) := by
    ext p
    simp only [mem_filter, and_comm (a := p.Prime)]
  change ((Ico 100 1000).filter (fun p =>
      p.Prime ∧ 2 ≤ (Nat.digits 10 p).count 1)).card = 10
  rw [h]
  decide

/-- Only lengths where the periodic small-prime upper bound is above
the proposed maximum remain. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n < period → 4*n < bound n → a n ≤ 4*n

/-- The unbounded residual after the residue-class sieve. -/
def H2 : Prop := ∀ n : ℕ, period ≤ n → 4*n < bound n → a n ≤ 4*n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265733.main := by
  intro h1 h2 n hn
  by_cases hn' : n < 4
  · interval_cases n <;> norm_num [r, small_one, small_two, small_three]
  · have ha : a n ≤ 4*n := by
      by_cases ht : 4*n < bound n
      · by_cases hn'' : n < period
        · exact h1 n (by omega) hn'' ht
        · exact h2 n (by omega) ht
      · exact (bound_holds n (by omega)).trans (by omega)
    have hn0 : (0:ℚ) < (n:ℚ) := by exact_mod_cast (show 0<n by omega)
    have hcast : (a n : ℚ) ≤ 4*(n:ℚ) := by exact_mod_cast ha
    unfold r
    rw [small_two]
    simp only [zero_pow (show n-1 ≠ 0 by omega), add_zero]
    norm_num
    apply (div_le_iff₀ (by positivity : (0:ℚ) < 9 * (n:ℚ))).2
    linarith

end OMA.R_oeis_a265733_R1

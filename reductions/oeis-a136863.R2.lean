import OMAStatements.S_oeis_a136863
-- Credit: @DYLAN-IGDB

/-!
If a nontrivial normalized n and its square have the allowed decimal digits,
the square of its decimal reversal has a forbidden digit. This eliminates all
palindromes at once. The two remaining forbidden-square claims distinguish
the suffixes 01 and 71 and both explicitly require the failed reversed square.
-/
namespace OMA.R_oeis_a136863_R2
open OMA.S_oeis_a136863

private theorem units_one :
    let digit (v j : Nat) := v / 10^j % 10
    let Allowed (d : Nat) := d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 7
    let Admissible (v : Nat) := ∀ j, Allowed (digit v j)
    ∀ {x : Nat} (hn : digit x 0 ≠ 0) (hx : Admissible x)
    (hsq : Admissible (x^2)),
    digit x 0 = 1 := by
  intro digit Allowed Admissible x hn hx hsq
  have hu := hx 0
  have hs := hsq 0
  simp only [digit, Nat.pow_zero, Nat.div_one, Allowed] at *
  rw [Nat.pow_two, Nat.mul_mod] at hs
  rcases hu with e|e|e|e <;> simp_all

private theorem tens_seven :
    let digit (v j : Nat) := v / 10^j % 10
    let Allowed (d : Nat) := d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 7
    let Admissible (v : Nat) := ∀ j, Allowed (digit v j)
    ∀ {x : Nat} (hu : x%10=1) (hn : digit x 1 ≠ 0)
    (hx : Admissible x) (hs : Admissible (x^2)),
    digit x 1 = 7 := by
  intro digit Allowed Admissible x hu hn hx hs
  have dh := hx 1
  have ds := hs 1
  have hm := @Nat.mod_mul 10 10 x
  have hq := @Nat.mod_mul 10 10 (x^2)
  have hm₂ := Nat.mul_mod x x 100
  simp only [digit, Nat.pow_one, Allowed] at *
  change (x*x)%100 = _ at hm₂
  rw [←Nat.pow_two] at hm₂
  rcases dh with e|e|e|e
  · omega
  · have h : x%100=11 := by omega
    rw [h] at hm₂
    omega
  · have h : x%100=41 := by omega
    rw [h] at hm₂
    omega
  · exact e

set_option maxHeartbeats 5000000 in
private theorem reversal_exclusion :
    let digit (v j : Nat) := v / 10^j % 10
    let Allowed (d : Nat) := d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 7
    let Admissible (v : Nat) := ∀ j, Allowed (digit v j)
    let DecimalReversal (v w k : Nat) := 10^k ≤ v ∧ v < 10^(k+1) ∧ 10^k ≤ w ∧ w < 10^(k+1) ∧ ∀ j, j ≤ k → digit w (k-j) = digit v j
    ∀ {x y h : Nat}, DecimalReversal x y h → 1 < x → Admissible x → Admissible (x^2) → ¬ Admissible (y^2) := by
  intro digit Allowed Admissible DecimalReversal
  let carry (v j : Nat) := (2 * (v % 10^j) - 1) / 10^j
  have carry_lt_two (x i : Nat) : carry x i < 2 := by
    have h := Nat.mod_lt x (Nat.pow_pos (n := i) (by decide : (0:Nat) < 10))
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 (by omega)
  have next_carry_zero {x i : Nat} (hd : digit x i = 0) :
      carry x (i+1) = 0 := by
    have hr := Nat.mod_lt x (Nat.pow_pos (n := i) (by decide : (0:Nat) < 10))
    unfold digit at hd
    unfold carry
    rw [Nat.pow_succ, Nat.mod_mul, hd]
    simp only [Nat.mul_zero, Nat.add_zero]
    apply Nat.div_eq_of_lt; omega
  have next_carry_one {x i : Nat} (hd : digit x i = 7) :
      carry x (i+1) = 1 := by
    have hr := Nat.mod_lt x (Nat.pow_pos (n := i) (by decide : (0:Nat) < 10))
    unfold digit at hd
    unfold carry
    rw [Nat.pow_succ, Nat.mod_mul, hd]
    apply Nat.div_eq_of_lt_le <;> omega
  have column {x a i w : Nat} (hu : x%10=1) (hi : 0 < i) (hle : i ≤ 2*a)
      (h : x^2 + 1 = 10^(2*a)*w + 2*x) :
      digit (x^2) i = (10^(2*a-i)*w + 2*digit x i + carry x i)%10 := by
    clear carry_lt_two next_carry_zero next_carry_one
    let r := 10^i
    let q := x/r
    let b := x%r
    have hr : 0 < r := Nat.pow_pos (by decide)
    have h10 : (10:Nat) ∣ r := Nat.pow_dvd_pow 10 (show 1 ≤ i by omega)
    have hb : 0 < b := by
      have hmod := Nat.mod_mod_of_dvd x h10
      change b%10=x%10 at hmod
      by_cases hz : b=0
      · simp [hz,hu] at hmod
      · omega
    have hsplit : b+r*q=x := Nat.mod_add_div x r
    have hpow : 10^(2*a) = r*10^(2*a-i) := by
      change 10^(2*a) = 10^i*10^(2*a-i)
      rw [← Nat.pow_add]; congr 1; omega
    have gen : r*(10^(2*a-i)*w + 2*q) + 2*b = 10^(2*a)*w + 2*x := by
      rw [hpow, ← hsplit]; grind
    have rep : x^2 = r*(10^(2*a-i)*w + 2*q) + (2*b-1) := by omega
    change x^2/r%10 = (10^(2*a-i)*w+2*(q%10)+(2*b-1)/r)%10
    rw [rep, Nat.mul_add_div hr]
    omega
  have low_options {d c : Nat} (hd : Allowed d) (hc : c < 2)
      (hs : Allowed ((2*d+c)%10)) : (d=0 ∨ d=7) ∧ (d=7 → c=0) := by
    clear carry_lt_two next_carry_zero next_carry_one column
    unfold Allowed at *; omega
  have reversal_low {x a : Nat} (ha : 2 ≤ a) (hunits : x%10^a=1)
      (hna : digit x a ≠ 0) (had : Admissible x) (hsq : Admissible (x^2)) :
      digit x a = 7 ∧ digit x (a+1)=0 ∧
      (digit x (2*a-1)=7 → digit x (2*a-2)=0) ∧
      ((digit x (2*a-1)=0 ∧ digit x (2*a)=1) ∨
       (digit x (2*a-1)=0 ∧ digit x (2*a)=4) ∨
       (digit x (2*a-1)=7 ∧ digit x (2*a)=0) ∨
       (digit x (2*a-1)=7 ∧ digit x (2*a)=7)) := by
    let u := x/10^a
    have hx : x = 10^a*u+1 := by
      have h := Nat.mod_add_div x (10^a)
      dsimp only [u]; omega
    have hu : x%10=1 := by
      have hv := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (show 1 ≤ a by omega))
      simpa [hunits] using hv.symm
    have hK : 10^(2*a) = 10^a*10^a := by
      rw [← Nat.pow_add]; congr 1; omega
    have hexp : x^2+1 = 10^(2*a)*u^2 + 2*x := by rw [hx,hK]; grind
    have low (i : Nat) (hi : 0 < i) (hi' : i < 2*a) :
        (digit x i=0 ∨ digit x i=7) ∧ (digit x i=7 → carry x i=0) := by
      have h := column hu hi (by omega : i ≤ 2*a) hexp
      have hp : 10^(2*a-i) = 10*10^(2*a-i-1) := by
        calc
          10^(2*a-i) = 10^((2*a-i-1)+1) := by congr 1; omega
          _ = _ := by rw [Nat.pow_succ,Nat.mul_comm]
      rw [hp, Nat.mul_assoc 10] at h
      have hs := hsq i
      rw [h] at hs
      have hsame : (10*(10^(2*a-i-1)*u^2) + 2*digit x i + carry x i)%10 =
          (2*digit x i + carry x i)%10 := by omega
      rw [hsame] at hs
      exact low_options (had i) (carry_lt_two x i) hs
    have ha7 : digit x a=7 := (low a (by omega) (by omega)).1.resolve_left hna
    have sep (j : Nat) (hj : 0 < j) (hj' : j+1 < 2*a)
        (hd : digit x j=7) : digit x (j+1)=0 := by
      have c := next_carry_one hd
      have h := low (j+1) (by omega) hj'
      rcases h.1 with hz|h7
      · exact hz
      · have := h.2 h7; omega
    have prev (he : digit x (2*a-1)=7) : digit x (2*a-2)=0 := by
      rcases (low (2*a-2) (by omega) (by omega)).1 with hz|hz
      · exact hz
      · have hn := sep (2*a-2) (by omega) (by omega) hz
        rw [show 2*a-2+1=2*a-1 by omega] at hn; omega
    refine ⟨ha7, sep a (by omega) (by omega) ha7, prev, ?_⟩
    have he := (low (2*a-1) (by omega) (by omega)).1
    have hc := column hu (by omega : 0 < 2*a) (Nat.le_refl _) hexp
    simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul] at hc
    have usq : u^2%10=9 := by
      change u%10=7 at ha7
      rw [Nat.pow_two, Nat.mul_mod, ha7]
    have hg := hsq (2*a)
    rw [hc] at hg
    have hd := had (2*a)
    have ei : 2*a-1+1=2*a := by omega
    rcases he with hz|hz
    · have cc := next_carry_zero hz
      rw [ei] at cc
      unfold Allowed at hg hd
      omega
    · have cc := next_carry_one hz
      rw [ei] at cc
      unfold Allowed at hg hd
      omega
  have error_bounds {B T r : Nat} (hB : 0 < B)
      (hlo : 7*B ≤ T) (hhi : 90*T ≤ 637*B) (hrem : 9*r ≤ 7*B) :
      49 ≤ (T*T+2*B*r)/(B*B) ∧ (T*T+2*B*r)/(B*B) < 52 := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low
    have hBB : 0 < B*B := Nat.mul_pos hB hB
    constructor
    · apply (Nat.le_div_iff_mul_le hBB).2
      calc
        49*(B*B) = (7*B)*(7*B) := by grind
        _ ≤ T*T := Nat.mul_le_mul hlo hlo
        _ ≤ _ := by omega
    · apply (Nat.div_lt_iff_lt_mul hBB).2
      have hs := Nat.mul_le_mul hhi hhi
      have hr := Nat.mul_le_mul_left (1800*B) hrem
      have hs' : 8100*(T*T) ≤ 405769*(B*B) := by grind
      have hr' : 16200*(B*r) ≤ 12600*(B*B) := by grind
      have h : 8100*(T*T+2*B*r) < 8100*(52*(B*B)) := by grind
      omega
  have square_high_block {A B T : Nat} (hB : 0 < B)
      (hlo : 7*B ≤ T) (hhi : 90*T ≤ 637*B) (hrem : 9*(A*T%B) ≤ 7*B) :
      ∃ K, 49 ≤ K ∧ K < 52 ∧
        ((A*B+T)^2)/(B*B) = A*A + 2*(A*T/B) + K := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low
    let M := A*T/B
    let r := A*T%B
    have hdiv : r + B*M = A*T := Nat.mod_add_div _ _
    have he : (A*B+T)^2 = B*B*(A*A+2*M) + (T*T+2*B*r) := by
      have h := congrArg (fun u : Nat => 2*B*u) hdiv
      grind
    have ⟨h₁,h₂⟩ := error_bounds hB hlo hhi hrem
    refine ⟨(T*T+2*B*r)/(B*B),h₁,h₂,?_⟩
    rw [he, Nat.mul_add_div (Nat.mul_pos hB hB)]
  have suffix_table {H M K : Nat} (hH : H%1000=0)
      (h₁ : 49 ≤ K) (h₂ : K < 52)
      (hM : M%100=1 ∨ M%100=4 ∨ M%100=70 ∨ M%1000=77) :
      ¬ Allowed ((H+2*M+K)/10%10) ∨ ¬ Allowed ((H+2*M+K)/100%10) := by
    unfold Allowed
    rcases hM with h | h | h | h <;> omega
  have square_power_mod {a : Nat} (ha : 2 ≤ a) : (10^a*10^a)%1000=0 := by
    have hx : 2*a = (2*a-3)+3 := by omega
    have he : 10^a*10^a = 10^(2*a) := by rw [← Nat.pow_add]; congr 1; omega
    rw [he, hx, Nat.pow_add, Nat.mul_mod]
    simp
  have forbidden_high_digit {a b T : Nat} (ha : 2 ≤ a)
      (hlo : 7*10^b ≤ T) (hhi : 90*T ≤ 637*10^b)
      (hrem : 9*((10^a*T)%10^b) ≤ 7*10^b)
      (hM : (10^a*T/10^b)%100=1 ∨ (10^a*T/10^b)%100=4 ∨
            (10^a*T/10^b)%100=70 ∨ (10^a*T/10^b)%1000=77) :
      ¬ Allowed (digit ((10^a*10^b+T)^2) (2*b+1)) ∨
      ¬ Allowed (digit ((10^a*10^b+T)^2) (2*b+2)) := by
    have ⟨K,h₁,h₂,hq⟩ := square_high_block (Nat.pow_pos (by decide)) hlo hhi hrem
    have hA := square_power_mod ha
    have ht := suffix_table hA h₁ h₂ hM
    have hpow : 10^(2*b)=10^b*10^b := by rw [← Nat.pow_add]; congr 1; omega
    rw [← hq, ← hpow] at ht
    simpa only [digit, Nat.pow_add, Nat.div_div_eq_div_mul,
      show 10^1=(10:Nat) by decide, show 10^2=(100:Nat) by decide] using ht
  have remainder_bound {y : Nat} (hy : Admissible y) (b : Nat) :
      9*(y%10^b) ≤ 7*10^b := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low error_bounds square_high_block suffix_table square_power_mod forbidden_high_digit
    induction b with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      have hd := hy i
      unfold Allowed digit at hd
      have hd7 : y/10^i%10 ≤ 7 := by omega
      have hm := Nat.mul_le_mul_left (10^i) hd7
      rw [Nat.pow_succ, Nat.mod_mul]
      grind
  have shifted_remainder_bound {y : Nat} (hy : Admissible y) (a b : Nat) :
      9*((10^a*y)%10^b) ≤ 7*10^b := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low error_bounds square_high_block suffix_table square_power_mod forbidden_high_digit
    by_cases hab : a ≤ b
    · have hB : 10^b = 10^a*10^(b-a) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hB, Nat.mul_mod_mul_left]
      have hm := Nat.mul_le_mul_left (10^a) (remainder_bound hy (b-a))
      grind
    · have hd := Nat.dvd_trans (Nat.pow_dvd_pow 10 (show b ≤ a by omega))
          (Nat.dvd_mul_right (10^a) y)
      rw [Nat.mod_eq_zero_of_dvd hd]
      omega
  have prefix_estimates {y a b : Nat} (hb : 1 ≤ b) (hy : Admissible y)
      (hprefix : y/10^(b-1)=10^(a+1)+70) :
      let T := y-10^a*10^b
      y=10^a*10^b+T ∧ 7*10^b ≤ T ∧ 90*T ≤ 637*10^b ∧
        9*((10^a*T)%10^b) ≤ 7*10^b := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low error_bounds square_high_block suffix_table square_power_mod forbidden_high_digit
    let R := y%10^(b-1)
    have hB : 10^b = 10^(b-1)*10 := by
      rw [← Nat.pow_succ]; congr 1; omega
    have hpos := Nat.mod_add_div y (10^(b-1))
    rw [hprefix, Nat.pow_succ] at hpos
    have he : y=10^a*10^b+7*10^b+R := by
      rw [hB]; dsimp only [R]; grind
    have hR := remainder_bound hy (b-1)
    have ht : y-10^a*10^b = 7*10^b+R := by omega
    dsimp only
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [ht,hB]
      dsimp only [R]
      omega
    · have hmod : (10^a*(y-10^a*10^b))%10^b = (10^a*y)%10^b := by
        have heq : (10^a*y) = 10^a*(y-10^a*10^b) + 10^b*(10^a*10^a) := by
          rw [ht,he]; grind
        rw [heq, Nat.add_mul_mod_self_left]
      rw [hmod]
      exact shifted_remainder_bound hy a b
  have digit_add_power {m i k : Nat} (hi : i < k) :
      digit (10^k+m) i = digit m i := by
    have hp : 10^k = 10^i * (10*10^(k-i-1)) := by
      calc
        10^k = 10^(i+(1+(k-i-1))) := by congr 1; omega
        _ = _ := by rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    unfold digit
    rw [hp, Nat.mul_add_div (Nat.pow_pos (by decide))]
    omega
  have reversal_window_digit {x y h a i : Nat} (rev : DecimalReversal x y h)
      (ha : 2*a ≤ h) (hi : i < 2*a) :
      digit (10^a*(y-10^h)/10^(h-a)) i = digit x (2*a-i) := by
    let s := h-2*a
    let t := y-10^h
    let m := 10^a*t/10^(h-a)
    have hB : 10^(h-a) = 10^a*10^s := by
      rw [← Nat.pow_add]; dsimp only [s]; congr 1; omega
    have hR : m = t/10^s := by
      unfold m; rw [hB, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
    have hh : 10^h = 10^s * 10^(2*a) := by
      rw [← Nat.pow_add]; dsimp only [s]; congr 1; omega
    have hy : y = 10^s*10^(2*a)+t := by
      rw [← hh]; exact (Nat.add_sub_of_le rev.2.2.1).symm
    have hp : y/10^s = 10^(2*a)+m := by
      calc
        y/10^s = (10^s*10^(2*a)+t)/10^s := congrArg (· /10^s) hy
        _ = _ := by rw [Nat.mul_add_div (Nat.pow_pos (by decide)), hR]
    have hd : digit y (s+i) = digit (y/10^s) i := by
      simp only [digit, Nat.pow_add, Nat.div_div_eq_div_mul]
    have hj : h-(2*a-i)=s+i := by dsimp only [s]; omega
    have hr := rev.2.2.2.2 (2*a-i) (by omega)
    rw [hj, hd, hp, digit_add_power hi] at hr
    exact hr
  have reversal_blocks {x y h a : Nat} (rev : DecimalReversal x y h)
      (ha : 2 ≤ a) (hlen : 2*a ≤ h) :
      let m := 10^a*(y-10^h)/10^(h-a)
      m%100 = 10*digit x (2*a-1)+digit x (2*a) ∧
      (digit x (2*a-2)=0 → m%1000 = 10*digit x (2*a-1)+digit x (2*a)) := by
    let m := 10^a*(y-10^h)/10^(h-a)
    have h0 := reversal_window_digit rev hlen (by omega : 0 < 2*a)
    have h1 := reversal_window_digit rev hlen (by omega : 1 < 2*a)
    have h2 := reversal_window_digit rev hlen (by omega : 2 < 2*a)
    change m/1%10 = digit x (2*a-0) at h0
    change m/10%10 = digit x (2*a-1) at h1
    change m/100%10 = digit x (2*a-2) at h2
    simp only [Nat.div_one, Nat.sub_zero] at h0
    have hTwo : m%100 = 10*digit x (2*a-1)+digit x (2*a) := by
      rw [show 100 = 10*10 by decide, Nat.mod_mul, h0, h1, Nat.add_comm]
    refine ⟨hTwo, ?_⟩
    intro hz
    change m%1000=_
    rw [show 1000=100*10 by decide, Nat.mod_mul, h2, hz, Nat.mul_zero, Nat.add_zero, hTwo]
  have append_digit (y k : Nat) :
      y / 10^k = 10 * (y / 10^(k+1)) + digit y k := by
    have ht := Nat.mod_add_div (y / 10^k) 10
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    unfold digit
    omega
  have reversal_prefix {y h a : Nat} (ha : 2 ≤ a) (hh : 2*a ≤ h)
      (hlen : y < 10^(h+1)) (htop : digit y h = 1)
      (hzero : ∀ i, 0 < i → i < a → digit y (h-i) = 0)
      (hseven : digit y (h-a) = 7) (hnext : digit y (h-(a+1)) = 0) :
      y / 10^(h-a-1) = 10^(a+1) + 70 := by
    have hbound : y / 10^h < 10 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2
      simpa [Nat.pow_succ, Nat.mul_comm] using hlen
    have hfirst : y / 10^h = 1 := by
      unfold digit at htop
      rwa [Nat.mod_eq_of_lt hbound] at htop
    have hprefix (i : Nat) : i < a → y / 10^(h-i) = 10^i := by
      induction i with
      | zero =>
        intro _
        simpa using hfirst
      | succ i ih =>
        intro hi
        have hp := ih (by omega)
        have hs := append_digit y (h-(i+1))
        rw [show h-(i+1)+1 = h-i by omega, hp,
          hzero (i+1) (by omega) hi] at hs
        simpa [Nat.pow_succ, Nat.mul_comm] using hs
    have hs := append_digit y (h-a)
    rw [show h-a+1 = h-(a-1) by omega, hprefix (a-1) (by omega), hseven] at hs
    have hp : 10 * 10^(a-1) = (10:Nat)^a := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
      congr 1
      omega
    rw [hp] at hs
    have ht := append_digit y (h-(a+1))
    rw [show h-(a+1)+1 = h-a by omega, hs, hnext] at ht
    rw [show h-a-1 = h-(a+1) by omega, ht, Nat.pow_succ]
    omega
  have leading_digit {x h : Nat} (hl : 10^h ≤ x) (hu : x < 10^(h+1)) :
      0 < digit x h ∧ x / 10^h = digit x h := by
    have hp : 0 < 10^h := Nat.pow_pos (by decide)
    have h₁ : 1 ≤ x / 10^h := (Nat.le_div_iff_mul_le hp).2 (by simpa)
    have h₂ : x / 10^h < 10 := (Nat.div_lt_iff_lt_mul hp).2 (by
      simpa [Nat.pow_succ, Nat.mul_comm] using hu)
    simp only [digit, Nat.mod_eq_of_lt h₂]
    exact ⟨h₁,True.intro⟩
  have above_top {x h j : Nat} (hu : x < 10^(h+1)) (hj : h < j) :
      digit x j = 0 := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < (10:Nat)) (show h+1 ≤ j by omega)
    simp [digit, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hu hp)]
  have local_units_one {x : Nat} (hn : digit x 0 ≠ 0) (hx : Admissible x)
      (hsq : Admissible (x^2)) : digit x 0 = 1 := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low error_bounds square_high_block suffix_table square_power_mod forbidden_high_digit remainder_bound shifted_remainder_bound prefix_estimates digit_add_power reversal_window_digit reversal_blocks append_digit reversal_prefix leading_digit above_top
    have hu := hx 0
    have hs := hsq 0
    simp only [digit, Nat.pow_zero, Nat.div_one, Allowed] at *
    rw [Nat.pow_two, Nat.mul_mod] at hs
    rcases hu with e|e|e|e <;> simp_all
  have first_digit {x k : Nat} (hu : x % 10 = 1) (hk : x % 10^(k+1) ≠ 1) :
      ∃ a, 0 < a ∧ a ≤ k ∧ x % 10^a = 1 ∧ digit x a ≠ 0 := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low error_bounds square_high_block suffix_table square_power_mod forbidden_high_digit remainder_bound shifted_remainder_bound prefix_estimates digit_add_power reversal_window_digit reversal_blocks append_digit reversal_prefix leading_digit above_top local_units_one
    induction k with
    | zero => simp_all
    | succ k ih =>
      by_cases eq : x % 10^(k+1) = 1
      · refine ⟨k+1, by omega, by omega, eq, ?_⟩
        intro h
        unfold digit at h
        apply hk
        rw [Nat.pow_succ, Nat.mod_mul, h, Nat.mul_zero, Nat.add_zero, eq]
      · obtain ⟨a,h₁,h₂,h₃,h₄⟩ := ih eq
        exact ⟨a,h₁,by omega,h₃,h₄⟩
  have zero_before {x a i : Nat} (h : x % 10^a = 1) (hi : 0 < i) (hia : i < a) :
      digit x i=0 := by
    have hm := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 10 (show i+1 ≤ a by omega))
    have hp := Nat.pow_le_pow_right (by decide : 0 < (10:Nat)) (show 1 ≤ i by omega)
    have hpp : 1 < 10^(i+1) := Nat.one_lt_pow (by omega) (by decide)
    rw [h, Nat.mod_eq_of_lt hpp, Nat.pow_succ, Nat.mod_mul] at hm
    by_cases hn : digit x i=0
    · exact hn
    exfalso
    have hh := Nat.mul_le_mul_left (10^i) (show 1 ≤ x/10^i%10 by
      change x/10^i%10 ≠ 0 at hn; omega)
    simp only [Nat.mul_one, Nat.pow_one] at hh hp
    omega
  have local_tens_seven {x : Nat} (hu : x%10=1) (hn : digit x 1 ≠ 0)
      (hx : Admissible x) (hs : Admissible (x^2)) : digit x 1 = 7 := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low error_bounds square_high_block suffix_table square_power_mod forbidden_high_digit remainder_bound shifted_remainder_bound prefix_estimates digit_add_power reversal_window_digit reversal_blocks append_digit reversal_prefix leading_digit above_top local_units_one first_digit zero_before
    have dh := hx 1
    have ds := hs 1
    have hm := @Nat.mod_mul 10 10 x
    have hq := @Nat.mod_mul 10 10 (x^2)
    have hm₂ := Nat.mul_mod x x 100
    simp only [digit, Nat.pow_one, Allowed] at *
    change (x*x)%100 = _ at hm₂
    rw [←Nat.pow_two] at hm₂
    rcases dh with e|e|e|e
    · omega
    · have h : x%100=11 := by omega
      rw [h] at hm₂
      omega
    · have h : x%100=41 := by omega
      rw [h] at hm₂
      omega
    · exact e
  have starts_seventeen {y h : Nat} (hh : 0 < h) (hy : y/10^h=1)
      (hd : digit y (h-1)=7) (hs : Admissible (y^2)) : False := by
    clear carry_lt_two next_carry_zero next_carry_one column low_options reversal_low error_bounds square_high_block suffix_table square_power_mod forbidden_high_digit remainder_bound shifted_remainder_bound prefix_estimates digit_add_power reversal_window_digit reversal_blocks append_digit reversal_prefix leading_digit above_top local_units_one first_digit zero_before local_tens_seven
    let B := 10^(h-1)
    have hb : 0 < B := Nat.pow_pos (by decide)
    have hp : 10^h=B*10 := by
      change 10^h=10^(h-1)*10
      rw [←Nat.pow_succ]; congr 1; omega
    have hdiv : (y/B)/10 = 1 := by rwa [Nat.div_div_eq_div_mul, ←hp]
    change y/B%10=7 at hd
    have h17 : y/B=17 := by omega
    have hlo : 17*B ≤ y := (Nat.le_div_iff_mul_le hb).1 (by omega)
    have hhi : y < 18*B := (Nat.div_lt_iff_lt_mul hb).1 (by omega)
    have hs₁ := Nat.mul_le_mul hlo hlo
    have hs₂ := Nat.mul_le_mul (Nat.le_of_lt hhi) (Nat.le_of_lt hhi)
    have hBB := Nat.mul_pos hb hb
    have pw : 10^(2*h)=100*(B*B) := by
      rw [show 2*h=h+h by omega, Nat.pow_add, hp]; grind
    have ha : 2 ≤ y^2/10^(2*h) :=
      (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (by rw [pw]; grind)
    have hb' : y^2/10^(2*h) < 4 :=
      (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 (by rw [pw]; grind)
    have hy' := hs (2*h)
    unfold Allowed digit at hy'
    omega
  have reversed_allowed {x y h : Nat} (rev : DecimalReversal x y h)
      (hx : Admissible x) : Admissible y := by
    intro j
    by_cases hj : j ≤ h
    · have hm := rev.2.2.2.2 (h-j) (by omega)
      rw [show h-(h-j)=j by omega] at hm
      rw [hm]; exact hx _
    · rw [above_top rev.2.2.2.1 (by omega : h < j)]
      exact Or.inl rfl
  have finish_reversal {x y h : Nat} (rev : DecimalReversal x y h)
      (hn : 1 < x) (hx : Admissible x) (hsx : Admissible (x^2)) :
      ¬ Admissible (y^2) := by
    intro hsy
    have hy := reversed_allowed rev hx
    have xl := leading_digit rev.1 rev.2.1
    have yl := leading_digit rev.2.2.1 rev.2.2.2.1
    have m₀ := rev.2.2.2.2 0 (Nat.zero_le _)
    have mh := rev.2.2.2.2 h (Nat.le_refl _)
    simp only [Nat.sub_zero] at m₀
    simp only [Nat.sub_self] at mh
    have x₀ := local_units_one (x:=x) (by omega) hx hsx
    have y₀ := local_units_one (x:=y) (by omega) hy hsy
    have xtop : digit x h=1 := by omega
    have ytop : digit y h=1 := by omega
    have ux : x%10=1 := by simpa [digit] using x₀
    have large : x%10^(h+1) ≠ 1 := by rw [Nat.mod_eq_of_lt rev.2.1]; omega
    obtain ⟨a,ha,ah,root,nonzero⟩ := first_digit ux large
    by_cases eq : a=1
    · subst a
      have hd := rev.2.2.2.2 1 ah
      rw [local_tens_seven ux nonzero hx hsx] at hd
      exact starts_seventeen (by omega) (by omega) hd hsy
    have ha₂ : 2 ≤ a := by omega
    obtain ⟨seven,next,prev,casesED⟩ := reversal_low ha₂ root nonzero hx hsx
    have len : 2*a ≤ h := by
      by_cases hh : 2*a ≤ h
      · exact hh
      exfalso
      have d₀ := above_top rev.2.1 (by omega : h < 2*a)
      have d₁ : digit x (2*a-1) ≠ 7 := by
        by_cases same : 2*a-1=h
        · rw [same,xtop]; decide
        · rw [above_top rev.2.1 (by omega : h < 2*a-1)]; decide
      rcases casesED with e|e|e|e <;> omega
    have zeros (i : Nat) (hi : 0 < i) (hi' : i < a) : digit y (h-i)=0 := by
      rw [rev.2.2.2.2 i (by omega), zero_before root hi hi']
    have hp := reversal_prefix ha₂ len rev.2.2.2.1 ytop zeros
      ((rev.2.2.2.2 a ah).trans seven) ((rev.2.2.2.2 (a+1) (by omega)).trans next)
    let b := h-a
    let T := y-10^a*10^b
    have pow : 10^a*10^b=10^h := by
      rw [←Nat.pow_add]; congr 1; dsimp [b]; omega
    obtain ⟨repr,lo,up,rem⟩ := prefix_estimates (a:=a) (b:=b)
      (by dsimp [b]; omega) hy hp
    have ⟨two,three⟩ := reversal_blocks rev ha₂ len
    let M := 10^a*T/10^b
    have t₂ : M%100 = 10*digit x (2*a-1)+digit x (2*a) := by
      simpa only [M,T,pow,b] using two
    have t₃ : digit x (2*a-2)=0 → M%1000 = 10*digit x (2*a-1)+digit x (2*a) := by
      simpa only [M,T,pow,b] using three
    have choices : M%100=1 ∨ M%100=4 ∨ M%100=70 ∨ M%1000=77 := by
      rcases casesED with e|e|e|e
      · omega
      · omega
      · omega
      · have := t₃ (prev e.1); omega
    have bad := forbidden_high_digit ha₂ lo up rem choices
    change y=10^a*10^b+T at repr
    change ¬ Allowed (digit ((10^a*10^b+T)^2) (2*b+1)) ∨
      ¬ Allowed (digit ((10^a*10^b+T)^2) (2*b+2)) at bad
    rw [←repr] at bad
    exact bad.elim (fun f => f (hsy _)) (fun f => f (hsy _))
  exact @finish_reversal

private theorem digit_of_uses {n : ℕ} (hn : UsesDigits n) (j : ℕ) :
    n/10^j%10=0 ∨ n/10^j%10=1 ∨ n/10^j%10=4 ∨ n/10^j%10=7 := by
  have div_one {x : ℕ} (hx : UsesDigits x) : UsesDigits (x/10) := by
    by_cases hz : x=0
    · simpa [hz] using hx
    · intro d hd
      apply hx
      rw [Nat.digits_eq_cons_digits_div (by decide) hz]
      exact List.mem_cons_of_mem _ hd
  have div_many (i : ℕ) : UsesDigits (n/10^i) := by
    induction i with
    | zero => simpa using hn
    | succ k ih => simpa only [pow_succ, ← Nat.div_div_eq_div_mul] using div_one ih
  let z := n/10^j
  change z%10=0 ∨ z%10=1 ∨ z%10=4 ∨ z%10=7
  by_cases hz : z=0
  · simp [hz]
  · have hm : z%10 ∈ Nat.digits 10 z := by
      rw [Nat.digits_eq_cons_digits_div (by decide) hz]
      simp
    simpa only [Finset.mem_insert,Finset.mem_singleton] using div_many j _ hm

/-- A normalized candidate ending in 01, whose reverse already fails, has a forbidden square digit. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 100 = 1 → UsesDigits n →
    (∀ y h : ℕ, 10^h ≤ n → n < 10^(h+1) → 10^h ≤ y → y < 10^(h+1) →
      (∀ i ≤ h, y/10^(h-i)%10 = n/10^i%10) → ¬ UsesDigits (y^2)) →
    ¬ UsesDigits (n^2)

/-- A candidate ending in 71 with the same reversal obstruction is exhausted by 1071. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 1071 → n % 100 = 71 → UsesDigits n →
    (∀ y h : ℕ, 10^h ≤ n → n < 10^(h+1) → 10^h ≤ y → y < 10^(h+1) →
      (∀ i ≤ h, y/10^(h-i)%10 = n/10^i%10) → ¬ UsesDigits (y^2)) →
    ¬ UsesDigits (n^2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a136863.main := by
  intro one seven
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hin,hsq,hunit⟩
    by_cases h1 : n=1
    · exact Or.inl h1
    by_cases h1071 : n=1071
    · exact Or.inr h1071
    exfalso
    have hn : 1 < n := by
      have h0 : n ≠ 0 := by rintro rfl; exact hunit (dvd_zero _)
      omega
    have obstruction (y h : ℕ) (hnl : 10^h ≤ n) (hnu : n < 10^(h+1))
        (hyl : 10^h ≤ y) (hyu : y < 10^(h+1))
        (mirror : ∀ i ≤ h, y/10^(h-i)%10 = n/10^i%10) : ¬ UsesDigits (y^2) := by
      intro hy
      exact reversal_exclusion (x:=n) (y:=y) (h:=h) ⟨hnl,hnu,hyl,hyu,mirror⟩ hn
        (digit_of_uses hin) (digit_of_uses hsq) (digit_of_uses hy)
    have un : n%10=1 := by
      have nz : n / 10^0 % 10 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hunit
      simpa using units_one (x:=n) nz (digit_of_uses hin) (digit_of_uses hsq)
    have hundred := @Nat.mod_mul 10 10 n
    by_cases tz : n/10%10=0
    · exact one n hn (by omega) hin obstruction hsq
    · have hv : n/10%10=7 := by
        apply tens_seven (x:=n) un _ (digit_of_uses hin) (digit_of_uses hsq)
        simpa using tz
      exact seven n h1071 (by omega) hin obstruction hsq
  · rintro (rfl|rfl) <;> unfold UsesDigits <;> decide

end OMA.R_oeis_a136863_R2

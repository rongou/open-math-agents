import OMAReductions.R_OeisA212844_conjecture_R1_H1_R1

/-!
For a(n) = 2^(n+2) mod n, a modulus n = 2^t+1 gives an explicit odd
residue whenever n+2 = (2s+1)t+r and r<t. The parent reduction uses this
with t=5·16^(j+1). Here a congruence modulo 2q yields a general family
with t=q·2^m. In particular, t=3·4^(j+1) supplies a different family.
Its members with exponent index 3i+1 also evade the earlier h+4 divisor
test, because 29 divides h+4 while no odd power of 2 is -1 modulo 29.

The two elementary signed-residue lemmas below are adapted from the parent
reduction OeisA212844.conjecture.R1.H1.R1. The new exponent family and its
separation from the previous cases are proved below.
Source: https://oeis.org/A212844
Credit: @ashikul
-/

namespace OMA.R_OeisA212844_conjecture_R1_H1_R1_H2_R1

private theorem negate_residue {n x : Nat} (hx : 0 < x) (hxn : x < n) :
    (n - 1) * x % n = n - x := by
  cases x with
  | zero => omega
  | succ k =>
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_sub_mod, Nat.mod_eq_of_lt (by omega : k < n)]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
      (Nat.le_mul_of_pos_left _ (by omega))

private theorem signed_remainder {n t s r : Nat} (hn : n = 2 ^ t + 1)
    (he : n + 2 = (2 * s + 1) * t + r) (hr : 2 ^ r < n) :
    2 ^ (n + 2) % n = n - 2 ^ r := by
  have htpos : 0 < 2 ^ t := Nat.pow_pos (by decide)
  have hrpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have ht : 2 ^ t = n - 1 := by omega
  have hn1 : 1 < n := by omega
  have hsquare : 2 ^ (t + t) % n = 1 := by
    rw [Nat.pow_add, ht, negate_residue (by omega) (by omega)]
    omega
  have hcycles : (2 ^ (t + t)) ^ s % n = 1 := by
    rw [Nat.pow_mod, hsquare, Nat.one_pow, Nat.mod_eq_of_lt hn1]
  have hexp : n + 2 = (t + t) * s + (t + r) := by
    rw [he, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm t s,
      Nat.mul_assoc, Nat.two_mul]
    omega
  rw [hexp, Nat.pow_add, Nat.pow_mul, Nat.mul_mod, hcycles, Nat.one_mul,
    Nat.mod_mod, Nat.pow_add, ht, negate_residue hrpos hr]


theorem signedTarget_occurs {h : Nat} (hh : (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ h=2^t+1-2^r)) :
    ∃ n : Nat, 1 ≤ n ∧ 2 ^ (n+2) % n = h := by
  obtain ⟨t,s,r,hrt,he,rfl⟩ := hh
  refine ⟨2^t+1, Nat.le_add_left 1 _, signed_remainder rfl (by simpa only [Nat.add_assoc] using he) ?_⟩
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) hrt
  omega

/-- A quotient modulo 2q puts 2^t+3 in the odd half of a period of length 2t. -/
theorem scaled_target (q m : Nat) (hm : m ≤ q * 2^m) (hr : 2^m+3 < q*2^m)
    (hres : 2 ^ (q*2^m-m) % (2*q) = q+1) :
    (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ (2 ^ (q * 2^m) + 1 - 2 ^ (2^m+3))=2^t+1-2^r) := by
  let u := 2^m
  let s := 2^(q*u-m)/(2*q)
  have hdiv := Nat.mod_add_div (2^(q*u-m)) (2*q)
  change 2^(q*u-m) % (2*q) = q+1 at hres
  rw [hres] at hdiv
  change q+1+2*q*s = 2^(q*u-m) at hdiv
  refine ⟨q*u,s,u+3,hr,?_,rfl⟩
  have hexp : 2^(q*u) = u * 2^(q*u-m) := by
    dsimp only [u]
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hexp, ← hdiv]
  grind

private theorem half_modulus_pow (q x : Nat) (hq : 1 < q)
    (ho : q % 2 = 1) (hx : x % (2*q) = q+1) (j : Nat) :
    x^(j+1) % (2*q) = q+1 := by
  have hqsmall : q+1 < 2*q := by omega
  have idem : (q+1)*(q+1) % (2*q) = q+1 := by
    have split : q+1=2*(q/2+1) := by omega
    have eq : (q+1)*(q+1) = (2*q)*(q/2+1)+(q+1) := by
      calc
        (q+1)*(q+1) = q*(q+1)+(q+1) := by rw [Nat.add_mul, Nat.one_mul]
        _ = (2*q)*(q/2+1)+(q+1) := by
          exact congrArg (fun z => z+(q+1)) (by rw [show q*(q+1)=q*(2*(q/2+1)) from congrArg (q * ·) split]; grind)
    rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt hqsmall]
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, hx, idem]

/-- Any 2^b which is 1 above an odd multiple of q supplies the required residue.
The two divisibility hypotheses make t-m a positive multiple of b. -/
theorem exponent_family (q b m : Nat) (hq : 1 < q) (ho : q%2=1)
    (hpow : 2^b % (2*q) = q+1) (hb : b ∣ m) (hu : b ∣ 2^m)
    (hlt : m < q*2^m) (hr : 2^m+3 < q*2^m) :
    (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ (2^(q*2^m)+1-2^(2^m+3))=2^t+1-2^r) := by
  apply scaled_target q m (Nat.le_of_lt hlt) hr
  have ht : b ∣ q*2^m := Nat.dvd_mul_left_of_dvd hu q
  obtain ⟨j,hj⟩ := Nat.dvd_sub ht hb
  cases j with
  | zero => simp at hj; omega
  | succ j =>
    rw [hj, Nat.pow_mul]
    exact half_modulus_pow q (2^b) hq ho hpow j

theorem three_family (j : Nat) :
    (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ (2^(3*4^(j+1))+1-2^(4^(j+1)+3))=2^t+1-2^r) := by
  have base : 2^(2*(j+1)) = 4^(j+1) := by rw [Nat.pow_mul]
  rw [← base]
  apply exponent_family 3 2 (2*(j+1)) (by decide) (by decide) (by decide)
  · exact Nat.dvd_mul_right .. 
  · rw [base, Nat.pow_succ]
    exact ⟨4^j*2, by omega⟩
  · have growth := Nat.lt_two_pow_self (n:=2*(j+1))
    omega
  · rw [base, Nat.pow_succ]
    have := Nat.pow_pos (n:=j) (by decide : 0 < 4)
    omega

private theorem reduce_exponent (a q k e : Nat) (hq : 1 < q) (h : a^k % q = 1) :
    a^e % q = a^(e%k) % q := by
  calc
    a^e % q = (a^(e%k) * (a^k)^(e/k)) % q := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mod_add_div]
    _ = a^(e%k) % q := by
      have hpow : (a^k)^(e/k) % q = 1 := by
        rw [Nat.pow_mod, h, Nat.one_pow, Nat.mod_eq_of_lt hq]
      rw [Nat.mul_mod, hpow, Nat.mul_one, Nat.mod_mod]

private theorem four_residue (i : Nat) : 4^(3*i+1) % 28 = 4 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 3*(i+1)+1=(3*i+1)+3 by omega, Nat.pow_add, Nat.mul_mod, ih]

private theorem odd_power_29 (e : Nat) (he : e%2=1) : 2^e%29 ≠ 28 := by
  rw [reduce_exponent 2 29 28 e (by decide) (by decide)]
  have htable : ∀ i : Fin 28, i.val%2=1 → 2^i.val%29≠28 := by decide +kernel
  apply htable ⟨e%28, Nat.mod_lt _ (by decide)⟩
  change e%28%2=1
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 28),he]

/-- Every third member survives the parent's h+4 divisibility test. -/
theorem misses_divisor_test (i : Nat) :
    let u := 4^(3*i+1)
    let h := 2^(3*u)+1-2^(u+3)
    ¬ h+4 ∣ 2^(h+4)+1 := by
  let u := 4^(3*i+1)
  let h := 2^(3*u)+1-2^(u+3)
  change ¬ h+4 ∣ 2^(h+4)+1
  have hu : u%28=4 := four_residue i
  have hu4 : 4 ≤ u := by have := Nat.mod_le u 28; omega
  have hre : u+3 < 3*u := by omega
  have hpow : 2^(u+3) < 2^(3*u) := Nat.pow_lt_pow_right (by decide) hre
  have eq : h+2^(u+3)=2^(3*u)+1 := by dsimp [h]; omega
  have er : (3*u)%28=12 := by rw [Nat.mul_mod,hu]
  have eu : (u+3)%28=7 := by rw [Nat.add_mod,hu]
  have hr29 : 2^(3*u)%29=7 := by
    rw [reduce_exponent 2 29 28 _ (by decide) (by decide), er] <;> decide
  have hu29 : 2^(u+3)%29=12 := by
    rw [reduce_exponent 2 29 28 _ (by decide) (by decide), eu] <;> decide
  have eh := congrArg (fun n => n%29) eq
  change (h+2^(u+3))%29=(2^(3*u)+1)%29 at eh
  rw [Nat.add_mod h, Nat.add_mod (2^(3*u)), hr29,hu29] at eh
  have h29 : 29 ∣ h+4 := Nat.dvd_of_mod_eq_zero (by omega)
  have evenpow (n : Nat) (hn : 0<n) : 2^n%2=0 := by
    cases n with | zero => omega | succ n => simp [Nat.pow_succ]
  have eh2 := congrArg (fun n => n%2) eq
  change (h+2^(u+3))%2=(2^(3*u)+1)%2 at eh2
  rw [Nat.add_mod h,Nat.add_mod (2^(3*u)),evenpow _ (by omega), evenpow _ (by omega)] at eh2
  have ho : (h+4)%2=1 := by omega
  intro hd
  have d := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h29 hd)
  rw [Nat.add_mod] at d
  exact odd_power_29 _ ho (by omega)


private theorem binary_window (t r : Nat) (hr : r<t) :
    2^(t-1)<2^t+1-2^r ∧ 2^t+1-2^r≤2^t := by
  cases t with
  | zero => omega
  | succ k =>
    have hl := Nat.pow_le_pow_right (by decide : 0<2) (by omega : r≤k)
    have hp := Nat.pow_pos (n:=r) (by decide : 0<2)
    simp only [Nat.succ_sub_one,Nat.pow_succ]
    omega

private theorem leading_exponent {t r T R : Nat} (hr : r<t) (hR : R<T)
    (he : 2^t+1-2^r=2^T+1-2^R) : t=T := by
  obtain ⟨hl,hu⟩ := binary_window t r hr
  obtain ⟨hL,hU⟩ := binary_window T R hR
  by_cases h : t<T
  · have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : t≤T-1)
    omega
  by_cases h : T<t
  · have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : T≤t-1)
    omega
  omega

/-- The leading binary exponent distinguishes every new three-family member from the old five-family. -/
theorem distinct_from_five (j k : Nat) :
    2^(3*4^(j+1))+1-2^(4^(j+1)+3) ≠ 2^(5*16^(k+1))+1-2^(16^(k+1)+3) := by
  intro eq
  have hj := Nat.pow_pos (n:=j) (by decide : 0<4)
  have hk := Nat.pow_pos (n:=k) (by decide : 0<16)
  have smaller4 : 4^(j+1)+3<3*4^(j+1) := by rw [Nat.pow_succ]; omega
  have smaller16 : 16^(k+1)+3<5*16^(k+1) := by rw [Nat.pow_succ]; omega
  have H := leading_exponent smaller4 smaller16 eq
  have Hmod := congrArg (fun x => x%3) H
  change (3*4^(j+1))%3=(5*16^(k+1))%3 at Hmod
  rw [Nat.mul_mod 3, Nat.mul_mod 5, Nat.pow_mod 16] at Hmod
  simp at Hmod


/-- The remaining large targets ending in binary 001, after removing all
representations supplied by an odd multiple of the exponent. -/
def H1 : Prop := ∀ h : ℕ, Odd h → 300 < h → h % 8 = 1 → ¬ (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ h=2^t+1-2^r) →
  (¬ h+4 ∣ 2^(h+4)+1) →
  (∀ v : ℕ, 0 < v → ∃ m : ℕ, 1 ≤ m ∧ OeisA212844.a m = 2^v*h) →
  ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = h

/-- The remaining three odd residue classes modulo eight. -/
def H2 : Prop := ∀ h : ℕ, Odd h → 300 < h → h % 8 ≠ 1 → ¬ (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ h=2^t+1-2^r) →
  (¬ h+4 ∣ 2^(h+4)+1) →
  (∀ v : ℕ, 0 < v → ∃ m : ℕ, 1 ≤ m ∧ OeisA212844.a m = 2^v*h) →
  ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = h

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 h ho hlarge _ hdiv hlifts
  by_cases hs : (∃ t s r : Nat, r<t ∧ 2^t+3=(2*s+1)*t+r ∧ h=2^t+1-2^r)
  · exact signedTarget_occurs hs
  by_cases h8 : h % 8 = 1
  · exact h1 h ho hlarge h8 hs hdiv hlifts
  · exact h2 h ho hlarge h8 hs hdiv hlifts

end OMA.R_OeisA212844_conjecture_R1_H1_R1_H2_R1

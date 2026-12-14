import OMAReductions.R_oeis_a392732_R1

namespace SunDisc

-- A proper divisor contributes its full size to the sum of totients
-- over the proper divisors of m.
theorem gap (m n d : ℕ) (hn : 1000000 ≤ n) (hlt : m < 4*n)
    (h1 : ¬ Nat.Prime (4*n-1)) (h5 : ¬ Nat.Prime (4*n-5))
    (hd : Odd d) (he : Nat.totient m = 2*d) : d + 5 ≤ 2*n := by
  by_contra h
  obtain ⟨r, hr⟩ := hd
  have hm : 25 < m := by have := Nat.totient_le m; omega
  by_cases hp : m.Prime
  · rw [Nat.totient_prime hp] at he
    have cases_m : m = 4*n-1 ∨ m = 4*n-5 := by omega
    rcases cases_m with h' | h'
    · exact h1 (h' ▸ hp)
    · exact h5 (h' ▸ hp)
  obtain ⟨u, hu⟩ := Nat.minFac_dvd m
  have hf := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
  have hfu : m.minFac ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m.minFac by omega)
    rw [← hu, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hp
  have ub : 6 ≤ u := by
    by_contra hsmall
    have : m.minFac * u ≤ 5 * 5 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have ult : u < m := by
    have := Nat.mul_le_mul_right u hf
    omega
  have hmd : u ∣ m := ⟨m.minFac, hu.trans (Nat.mul_comm _ _)⟩
  have hsub : insert m u.divisors ⊆ m.divisors := by
    exact Finset.insert_subset (Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩)
      (Nat.divisors_subset_of_dvd (by omega) hmd)
  have hnot : m ∉ u.divisors := by
    intro hu'
    exact (not_le.mpr ult) (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hu').1)
  have hsum := Finset.sum_le_sum_of_subset (f := Nat.totient) hsub
  rw [Finset.sum_insert hnot, Nat.sum_totient, Nat.sum_totient] at hsum
  omega

end SunDisc

namespace SunDisc

theorem factors (m k : ℕ) (hk : 4 ≤ k) (hm : 0 < m) (hlt : m < 4*2^k)
    (hn : 1000000 ≤ 2^k) (h1 : ¬ Nat.Prime (4*2^k-1)) (h5 : ¬ Nat.Prime (4*2^k-5)) :
    ∃ A d : ℕ, 4 ∣ A ∧ 0 < A ∧ A ≤ 2^k ∧ Odd d ∧ A*d < 8*2^k ∧
      (A = 4 → d + 5 ≤ 2*2^k) ∧
      (∀ t : ℕ, t ∣ Nat.totient m → ¬ 2^k ∣ t → t ∣ A / 2 * d) := by
  have pos := Nat.totient_pos.mpr hm
  have small := Nat.totient_le m
  obtain ⟨b,d,hd,he⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  by_cases bz : b = 0
  · rw [bz,pow_zero,one_mul] at he
    have h : m.totient = 1 := Nat.odd_totient_iff_eq_one.mp (he.symm ▸ hd)
    refine ⟨4,1,by decide,by decide,by omega,by decide,by omega,by omega,?_⟩
    intro t ht _
    rw [h] at ht
    rw [Nat.eq_one_of_dvd_one ht]
    exact one_dvd _
  let a := min b (k-1)
  have ha : 1 ≤ a := by unfold a; omega
  have hab : a ≤ b := min_le_left _ _
  have hak : a+1 ≤ k := by unfold a; omega
  refine ⟨2^(a+1),d, pow_dvd_pow 2 (show 2 ≤ a+1 by omega),by positivity,
    Nat.pow_le_pow_right (by decide) hak,hd,?_,?_,?_⟩
  · rw [pow_succ, mul_right_comm]
    have h := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) hab)
    omega
  · intro eq
    have hb : b = 1 := by
      by_contra h
      have h8 : 2^3 ≤ 2^(a+1) :=
        Nat.pow_le_pow_right (by decide) (by unfold a; omega)
      omega
    rw [hb,pow_one] at he
    exact gap m (2^k) d hn hlt h1 h5 hd he
  · intro t ht ht'
    rw [pow_succ,Nat.mul_div_cancel]
    obtain ⟨e,w,hw,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (ne_zero_of_dvd_ne_zero pos.ne' ht)
    rw [he] at ht
    have hwb : w ∣ d := ((Nat.coprime_two_right.mpr hw).pow_right b).dvd_of_dvd_mul_left
      (dvd_trans (dvd_mul_left _ _) ht)
    have heb : e ≤ b := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (((Nat.coprime_two_left.mpr hd).pow_left e).dvd_of_dvd_mul_right
        (dvd_trans (dvd_mul_right _ _) ht))
    have hek : e < k := lt_of_not_ge fun h =>
      ht' (dvd_trans (pow_dvd_pow 2 h) (dvd_mul_right _ _))
    exact Nat.mul_dvd_mul (pow_dvd_pow 2 (by unfold a; omega)) hwb
    all_goals decide

end SunDisc

namespace SunDisc

-- The two factors of twice the difference are i-j and i+j-1.
private theorem from_factors {n s A d x y : ℕ} (hs : 1 ≤ s) (ha : 4 ∣ A)
    (hx : 0 < x) (hgap : x + 2*s ≤ y) (hsum : x + y + 1 ≤ 2*n)
    (hodd : Odd (x+y)) (hdvd : A*d ∣ x*y) :
    ∃ i j : ℕ, s ≤ j ∧ j < i ∧ i ≤ n ∧ A / 2 * d ∣ i*(i-1)/2 - j*(j-1)/2 := by
  let i := (x+y+1)/2
  let j := (y-x+1)/2
  obtain ⟨u,hu⟩ := hodd
  have hji : j+x = i := by unfold i j; omega
  have hy : y+1 = i+j := by unfold i j; omega
  have hj : s ≤ j := by unfold j; omega
  refine ⟨i,j,hj,by omega,by unfold i; omega,?_⟩
  have hxy : i*i+j = j*j+i+x*y := by
    have hy' : y+1 = j+x+j := by omega
    rw [← hji]
    nlinarith only [congrArg (fun a : ℕ => x*a) hy']
  obtain ⟨k,hk⟩ := hdvd
  refine ⟨k, ?_⟩
  have ha' : A = 2*(A/2) := by omega
  have he : x*y = 2*(A/2*d*k) := by
    rw [hk]
    conv_lhs => rw [ha']
    ring
  have hjj : j ≤ j*j := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one]
  omega

theorem collision (n s A d : ℕ) (hn : 1000000 ≤ n) (hs : 1 ≤ s) (hsn : 100*s ≤ n)
    (ha : 4 ∣ A) (hap : 0 < A) (han : A ≤ n) (hd : Odd d)
    (hprod : A*d < 8*n) (hext : A = 4 → d + 5 ≤ 2*n) :
    ∃ i j : ℕ, s ≤ j ∧ j < i ∧ i ≤ n ∧ A / 2 * d ∣ i*(i-1)/2 - j*(j-1)/2 := by
  have hsum : A + d + 1 ≤ 2*n := by
    by_cases h : A = 4
    · have := hext h
      omega
    have h8 := Nat.mul_le_mul_right d (show 8 ≤ A by omega)
    omega
  obtain ⟨u,hu⟩ := hd
  have hxy : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ x+y = A+d ∧ x*y = A*d := by
    rcases le_total A d with h|h
    · exact ⟨A,d,hap,h,rfl,rfl⟩
    · exact ⟨d,A,by omega,h,add_comm d A,mul_comm d A⟩
  obtain ⟨x,y,hx,hxy,hadd,hmul⟩ := hxy
  have hodd : Odd (x+y) := ⟨A/2+u,by omega⟩
  by_cases hg : x + 2*s ≤ y
  · exact from_factors hs ha hx hg (by omega) hodd (dvd_of_eq hmul.symm)
  -- Both factors are small. Enlarge the second by an odd multiple so
  -- the earlier index is still beyond the prescribed initial segment.
  have hsmall : 100*x ≤ n := by
    by_contra! h
    have hy : 800 ≤ y := by omega
    have hbound := Nat.mul_le_mul_left x hy
    omega
  have hy : 0 < y := by omega
  let k := 2*s/y
  have hk : k*y ≤ 2*s := Nat.div_mul_le_self _ _
  have hk' : 2*s < k*y+y := by
    have h := Nat.mod_add_div (2*s) y
    rw [mul_comm y] at h
    have hmod := Nat.mod_lt (2*s) hy
    unfold k
    omega
  let z := (2*k+3)*y
  have hz : z = 2*(k*y)+3*y := by unfold z; ring
  have hodd' : Odd (x+z) := by
    obtain ⟨a,he⟩ := hodd
    exact ⟨a+k*y+y, by omega⟩
  refine from_factors hs ha hx (y := z) (by omega) (by omega) hodd' ?_
  refine ⟨2*k+3, ?_⟩
  rw [← hmul]
  unfold z
  ring

end SunDisc

namespace SunDisc

private theorem scale_growth (k : ℕ) (hk : 25 ≤ k) :
    1000000 ≤ 2^k ∧ 100*(k+4) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ]
    omega

private theorem proper_factor {a b : ℕ} (ha : 1 < a) (hab : a < b) (h : a ∣ b) :
    ¬ Nat.Prime b := by
  intro hp
  rcases (Nat.dvd_prime hp).mp h with h1|h2 <;> omega

-- 2^12 ≡ 1 modulo 3, 5 and 7. One progression supplies all five
-- composite values needed to rule out exceptional periods.
theorem scale (t : ℕ) (ht : 2 ≤ t) :
    let k := 12*t+1
    let n := 2^k
    1000000 ≤ n ∧ 100*(k+4) ≤ n ∧
      (∀ p : ℕ, p.Prime → p < 4*n → ¬ n ∣ p-1) ∧
      ¬ Nat.Prime (4*n-1) ∧ ¬ Nat.Prime (4*n-5) := by
  let k := 12*t+1
  let n := 2^k
  have hk : 25 ≤ k := by unfold k; omega
  obtain ⟨hn,hg⟩ := scale_growth k hk
  change 1000000 ≤ n at hn
  have hmod : n % 105 = 2 := by
    unfold n k
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  refine ⟨hn,hg,?_,?_,?_⟩
  · intro p hp hlt hdiv
    change p < 4*n at hlt
    change n ∣ p-1 at hdiv
    obtain ⟨r,hr⟩ := hdiv
    have hr4 : r < 4 := by
      by_contra! h
      have hle := Nat.mul_le_mul_left n h
      omega
    have hp2 := hp.two_le
    interval_cases r <;> norm_num at hr
    · omega
    · exact proper_factor (a := 3) (by decide) (by omega) (by omega) hp
    · exact proper_factor (a := 5) (by decide) (by omega) (by omega) hp
    · exact proper_factor (a := 7) (by decide) (by omega) (by omega) hp
  · change ¬ Nat.Prime (4*n-1)
    exact proper_factor (a := 7) (by decide) (by omega) (by omega)
  · change ¬ Nat.Prime (4*n-5)
    exact proper_factor (a := 3) (by decide) (by omega) (by omega)

end SunDisc

open OMA.S_oeis_a392732

namespace SunDisc

-- The first squaring gives valuation three, and each further
-- squaring raises it by exactly one.
private theorem dyadic_factor (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3)
    (s : ℕ) (hs : 1 ≤ s) :
    ∃ z : ℤ, c ^ (2^s : ℕ) = 1 + (2 : ℤ)^(s+2) * (2*z+1) := by
  induction s, hs using Nat.le_induction with
  | base =>
    rcases hc with h | h
    · obtain ⟨t, ht⟩ : ∃ t : ℤ, c = 8*t + 3 := ⟨c / 8, by omega⟩
      refine ⟨4*t^2 + 3*t, ?_⟩
      rw [ht]
      norm_num
      ring
    · obtain ⟨t, ht⟩ : ∃ t : ℤ, c = -(8*t + 3) := ⟨(-c) / 8, by omega⟩
      refine ⟨4*t^2 + 3*t, ?_⟩
      rw [ht]
      norm_num
      ring
  | succ s _ ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + 2^s * (2*z+1)^2, ?_⟩
    rw [pow_succ (2 : ℕ) s, pow_mul, hz]
    ring

private theorem dyadic_period (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3)
    (s : ℕ) (hs : 1 ≤ s) :
    c^(2^s : ℕ) ≡ 1 [ZMOD ((2 : ℤ)^(s+2))] := by
  obtain ⟨z, hz⟩ := dyadic_factor c hc s hs
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd, hz, add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem two_power (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3) (k : ℕ) (hk : 4 ≤ k) :
    c^(2^(k-1) : ℕ) ≡ 1 [ZMOD ((2 : ℤ)^(k+1))] := by
  have h := dyadic_period c hc (k-1) (by omega)
  rwa [show k-1+2 = k+1 by omega] at h

private theorem dyadic_order (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3)
    (k : ℕ) (hk : 4 ≤ k) :
    orderOf (c : ZMod (4*2^k)) = 2^k ∧ IsOfFinOrder (c : ZMod (4*2^k)) := by
  have cast (t : ℕ) :
      (c : ZMod (4*2^k)) ^ t = 1 ↔ c^t ≡ 1 [ZMOD ((2 : ℤ)^(k+2))] := by
    have h : ((4*2^k : ℕ) : ℤ) = (2 : ℤ)^(k+2) := by push_cast; ring
    rw [← h, ← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one]
  have hfull := (cast (2^k)).mpr (dyadic_period c hc k (by omega))
  have hhalf : ¬ (c : ZMod (4*2^k)) ^ (2^(k-1) : ℕ) = 1 := by
    intro h
    have hd := Int.modEq_iff_dvd.mp ((cast _).mp h).symm
    obtain ⟨z, hz⟩ := dyadic_factor c hc (k-1) (by omega)
    rw [hz, add_sub_cancel_left, show k+2 = (k-1+2)+1 by omega,
      pow_succ (2 : ℤ) (k-1+2)] at hd
    have he : (2 : ℤ) ∣ 2*z+1 :=
      Int.dvd_of_mul_dvd_mul_left (by positivity : (2 : ℤ)^(k-1+2) ≠ 0) hd
    omega
  refine ⟨?_, isOfFinOrder_iff_pow_eq_one.mpr ⟨2^k, by positivity, hfull⟩⟩
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := orderOf_eq_prime_pow hhalf (by rw [show k-1+1 = k by omega]; exact hfull)
  rwa [show k-1+1 = k by omega] at h

private theorem tri_double (i : ℕ) : 2 * (i * (i-1) / 2) = i * (i-1) := by
  apply Nat.mul_div_cancel'
  rcases (show 2 ∣ i ∨ 2 ∣ i-1 by omega) with h | h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right h _

-- The factors of twice the difference have opposite parity and are
-- both strictly between zero and the modulus 2^(k+1).
private theorem tri_distinct {i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 2^k) :
    ¬ i*(i-1)/2 ≡ j*(j-1)/2 [MOD 2^k] := by
  intro h
  have eq : 2 * (i*(i-1)/2) + (j-i)*(j+i-1) = 2 * (j*(j-1)/2) := by
    rw [tri_double, tri_double]
    zify [hi, hij.le, show 1 ≤ j by omega, show 1 ≤ j+i by omega]
    ring
  have hd : 2^(k+1) ∣ (j-i)*(j+i-1) := by
    rw [show (j-i)*(j+i-1) = 2 * (j*(j-1)/2 - i*(i-1)/2) by omega, pow_succ']
    exact mul_dvd_mul_left 2 h.dvd'
  rcases (show ¬ 2 ∣ j-i ∨ ¬ 2 ∣ j+i-1 by omega) with h1 | h2
  · have hle := Nat.le_of_dvd (show 0 < j+i-1 by omega)
      (Nat.prime_two.prime.pow_dvd_of_dvd_mul_left _ h1 hd)
    rw [pow_succ] at hle
    omega
  · have hle := Nat.le_of_dvd (show 0 < j-i by omega)
      (Nat.prime_two.prime.pow_dvd_of_dvd_mul_right _ h2 hd)
    rw [pow_succ] at hle
    omega

theorem upper (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3) (k : ℕ) (hk : 4 ≤ k) :
    Separates c (2^k) (4*2^k) := by
  intro i hi j hj hne he
  obtain ⟨ho, hf⟩ := dyadic_order c hc k hk
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_pow] at he
  have hm := hf.pow_eq_pow_iff_modEq.mp he
  rw [ho] at hm
  obtain ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact tri_distinct hi1 h hjk hm
  · exact tri_distinct hj1 h hik hm.symm

end SunDisc

namespace SunDisc

private theorem period_unit {c : ℤ} {d : ℕ} (hc : Nat.Coprime c.natAbs d) :
    c ^ Nat.totient d ≡ 1 [ZMOD (d : ℤ)] := by
  have h := (ZMod.isUnit_iff_coprime c.natAbs d).mpr hc
  have hu : IsUnit (c : ZMod d) := by
    rcases Int.natAbs_eq c with he | he
    · rw [he, Int.cast_natCast]
      exact h
    · rw [he, Int.cast_neg, Int.cast_natCast]
      exact h.neg
  obtain ⟨u,hu⟩ := hu
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, ← hu]
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
    congrArg (fun w : (ZMod d)ˣ => (w : ZMod d)) (ZMod.pow_totient u)

private theorem period_shift {c d : ℤ} {t x y : ℕ} (ht : c ^ t ≡ 1 [ZMOD d])
    (hxy : x ≤ y) (hd : t ∣ y-x) : c^y ≡ c^x [ZMOD d] := by
  obtain ⟨z,hz⟩ := hd
  have hy : y = x + t*z := by omega
  rw [hy, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using (ht.pow z).mul_left (c^x)

theorem period (m k L : ℕ) (c : ℤ) (hm : 0 < m) (hlt : m < 4*2^k) (hk : 4 ≤ k)
    (h2 : c^(2^(k-1):ℕ) ≡ 1 [ZMOD ((2:ℤ)^(k+1))])
    (hL : ∀ t : ℕ, t ∣ Nat.totient m → ¬ 2^k ∣ t → t ∣ L)
    (hp : ∀ p : ℕ, p.Prime → p ∣ m → ¬ 2^k ∣ p-1)
    (x y : ℕ) (hx : k+2 ≤ x) (hxy : x ≤ y) (he : L ∣ y-x) :
    c^y ≡ c^x [ZMOD (m:ℤ)] := by
  rw [Int.modEq_iff_dvd, Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e pp hd
  cases e with
  | zero => simp
  | succ e =>
    have hbound : e ≤ k := by
      by_contra! h
      have hle : 2^(k+2) ≤ p^(e+1) :=
        (Nat.pow_le_pow_left pp.two_le (k+2)).trans
          (Nat.pow_le_pow_right pp.pos (by omega))
      rw [pow_add, show (2:ℕ)^2 = 4 by decide] at hle
      have := Nat.le_of_dvd hm hd
      omega
    have hphi := Nat.totient_dvd_of_dvd hd
    by_cases hbig : 2^k ∣ Nat.totient (p^(e+1))
    · have heq : p = 2 := by
        by_contra hne
        have hcop : Nat.Coprime (2^k) (p^e) :=
          (((Nat.coprime_primes Nat.prime_two pp).mpr (Ne.symm hne)).pow_left k).pow_right e
        rw [Nat.totient_prime_pow_succ pp] at hbig
        exact hp p pp ((dvd_pow_self p (Nat.succ_ne_zero e)).trans hd)
          (hcop.dvd_of_dvd_mul_left hbig)
      have hb := hbig.trans hphi
      subst p
      rw [Nat.totient_prime_pow_succ Nat.prime_two] at hbig
      norm_num at hbig
      have heq : e = k := le_antisymm hbound
        ((Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hbig)
      subst e
      have hsmall : ¬ (2:ℕ)^k ∣ 2^(k-1) := by
        rw [Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt]
        omega
      have hdiv := hL (2^(k-1)) ((pow_dvd_pow 2 (Nat.sub_le k 1)).trans hb) hsmall
      rw [← Int.natCast_dvd, ← Int.modEq_iff_dvd]
      push_cast
      exact period_shift h2 hxy (hdiv.trans he)
    · by_cases hpc : p ∣ c.natAbs
      · rw [← Int.natCast_dvd, Nat.cast_pow]
        have hdv : (p:ℤ)^(e+1) ∣ c^(e+1) := pow_dvd_pow_of_dvd (Int.natCast_dvd.mpr hpc) _
        exact dvd_sub (hdv.trans (pow_dvd_pow c (show e+1 ≤ x by omega)))
          (hdv.trans (pow_dvd_pow c (show e+1 ≤ y by omega)))
      · have hcop := (pp.coprime_iff_not_dvd.mpr hpc).symm.pow_right (e+1)
        rw [← Int.natCast_dvd, ← Int.modEq_iff_dvd]
        exact period_shift (period_unit hcop) hxy ((hL _ hphi hbig).trans he)

end SunDisc

namespace SunDisc
open OMA.S_oeis_a392732

-- The first separating modulus is exactly four times the length on this subsequence.
theorem exact_value (c : ℤ) (hc : c % 8 = 3 ∨ (-c) % 8 = 3) (t : ℕ) (ht : 2 ≤ t) :
    let k := 12*t+1
    D c (2^k) = 4*2^k := by
  let k := 12*t+1
  have hk : 4 ≤ k := by unfold k; omega
  obtain ⟨hn,hs,hp,h1,h5⟩ := scale t ht
  apply OMA.R_oeis_a392732_R1.D_eq_of (by positivity) (upper c hc k hk)
  intro m hlt hm hsep
  obtain ⟨A,d,ha,hap,han,hd,hprod,hext,hL⟩ := factors m k hk hm hlt hn h1 h5
  obtain ⟨i,j,hj,hji,hi,he⟩ :=
    collision (2^k) (k+4) A d hn (by omega) hs ha hap han hd hprod hext
  apply hsep i (Finset.mem_Icc.mpr ⟨by omega,hi⟩) j
    (Finset.mem_Icc.mpr ⟨by omega,hji.le.trans hi⟩) hji.ne'
  have hx : k+2 ≤ j*(j-1)/2 := by
    have h := Nat.mul_le_mul_left j (show 2 ≤ j-1 by omega)
    omega
  exact period m k (A/2*d) c hm hlt hk (two_power c hc k hk) hL
    (fun p pp hpm => hp p pp ((Nat.le_of_dvd hm hpm).trans_lt hlt))
    (j*(j-1)/2) (i*(i-1)/2) hx
    (Nat.div_le_div_right (Nat.mul_le_mul hji.le (Nat.sub_le_sub_right hji.le 1))) he

end SunDisc

theorem OMA.solution : OMA.R_oeis_a392732_R1.H3 := by
  intro c hc hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  let k := 12*(B+2)+1
  have he : OMA.S_oeis_a392732.D c (2^k) = 4*2^k :=
    SunDisc.exact_value c hc (B+2) (by omega)
  have hle : 4*2^k ≤ B :=
    hB ⟨⟨2+k,by norm_num [pow_add]⟩, 2^k, by positivity, he⟩
  have hbig : k < 2^k := Nat.lt_two_pow_self
  have hBk : B ≤ k := by unfold k; omega
  omega

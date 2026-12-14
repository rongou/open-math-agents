import OMAStatements.S_mo_312795

namespace OMA.S_mo_312795.Proof

open Finset Polynomial

/-! ### Section 1: Basic ZMod p and rational reduction helpers -/

lemma zz09 {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) : p % 2 = 1 := by
  have hp := (Fact.out : p.Prime)
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact hodd

lemma zz11 {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 1) : 3 < p := by
  have hp := (Fact.out : p.Prime).two_le
  omega

lemma zz0m {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma zz0n {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma zz1h {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) : (4 : ZMod p) ≠ 0 := by
  have h2 := zz0m (p := p) hp2
  have : (4 : ZMod p) = 2 * 2 := by norm_num
  rw [this]
  exact mul_ne_zero h2 h2

lemma zz01 {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp h
  have hle := Nat.le_of_dvd hk0 hdvd
  omega

lemma zz0f {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    ∀ k ≤ (p - 1) / 2,
      ((2 * k).choose k : ZMod p) = (-4 : ZMod p) ^ k * (((p - 1) / 2).choose k : ZMod p) := by
  set n := (p - 1) / 2
  have h2n : 2 * n + 1 = p := by
    have hodd := zz09 hp2
    omega
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_le : k ≤ n := by omega
    have ih' := ih hk_le
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
    have h1 : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      have hmul : (2 * k + 2) * (2 * k + 1).choose k = (k + 1) * (2 * k + 2).choose (k + 1) := by
        have := Nat.add_one_mul_choose_eq (2 * k + 1) k
        linarith
      have hmul2 : (2 * k + 1) * (2 * k).choose k = (k + 1) * (2 * k + 1).choose (k + 1) := by
        have := Nat.add_one_mul_choose_eq (2 * k) k
        linarith
      have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        rw [Nat.choose_symm_of_eq_add (show 2 * k + 1 = (k + 1) + k by omega)]
      have heq : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [heq]
      nlinarith
    have h2 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
      have := Nat.choose_succ_right_eq n k
      linarith
    have h1z : ((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p) =
        (2 * (2 * (k : ZMod p) + 1)) * ((2 * k).choose k : ZMod p) := by
      have h := congr_arg (Nat.cast (R := ZMod p)) h1
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h ⊢
      exact h
    have h2z : ((k + 1 : ℕ) : ZMod p) * (n.choose (k + 1) : ZMod p) =
        ((n - k : ℕ) : ZMod p) * (n.choose k : ZMod p) := by
      have h := congr_arg (Nat.cast (R := ZMod p)) h2
      simp only [Nat.cast_mul] at h
      exact h
    have hnk : ((n - k : ℕ) : ZMod p) * (-4 : ZMod p) = 2 * (2 * (k : ZMod p) + 1) := by
      have hsub : ((n - k : ℕ) : ZMod p) = (n : ZMod p) - (k : ZMod p) := by
        rw [Nat.cast_sub hk_le]
      have h2nz : (2 : ZMod p) * (n : ZMod p) + 1 = 0 := by
        have : ((2 * n + 1 : ℕ) : ZMod p) = 0 := by
          rw [h2n, ZMod.natCast_self]
        push_cast at this
        exact this
      rw [hsub]
      linear_combination -2 * h2nz
    apply mul_left_cancel₀ hk1_ne
    rw [h1z, ih']
    calc (2 * (2 * (k : ZMod p) + 1)) * ((-4 : ZMod p) ^ k * (n.choose k : ZMod p))
        = (-4 : ZMod p) ^ k * (((n - k : ℕ) : ZMod p) * (-4 : ZMod p)) * (n.choose k : ZMod p) := by
          rw [hnk]; ring
      _ = (-4 : ZMod p) ^ (k + 1) * (((n - k : ℕ) : ZMod p) * (n.choose k : ZMod p)) := by
          rw [pow_succ]; ring
      _ = (-4 : ZMod p) ^ (k + 1) * (((k + 1 : ℕ) : ZMod p) * (n.choose (k + 1) : ZMod p)) := by
          rw [← h2z]
      _ = ((k + 1 : ℕ) : ZMod p) * ((-4 : ZMod p) ^ (k + 1) * (n.choose (k + 1) : ZMod p)) := by
          ring

/-! ### Section 2: p-integral rationals and reduceRat homomorphism properties -/

def pInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)

lemma zz1k {p : ℕ} [Fact p.Prime] {a : ℤ} {b : ℕ} (hb : ¬ (p ∣ b)) :
    reduceRat p ((a : ℚ) / (b : ℚ)) = (a : ZMod p) / (b : ZMod p) := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero p)
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hqb : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb0' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    field_simp at hq
    linarith
  have hqb_int : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hqb
  have hqden_ndvd : ¬ (p ∣ q.den) := by
    intro hpd
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hdvd_lhs : (p : ℤ) ∣ q.num * (b : ℤ) := by
      rw [hqb_int]
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) a
    have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
    rcases hp_prime.dvd_or_dvd hdvd_lhs with hpn | hpb
    · have hpn' : p ∣ q.num.natAbs := Int.natCast_dvd.mp hpn
      have hdvd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpn' hpd
      exact (Fact.out : p.Prime).not_dvd_one hdvd1
    · exact hb (Int.natCast_dvd_natCast.mp hpb)
  have hbz : (b : ZMod p) ≠ 0 := by
    intro h
    exact hb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hqz : (q.den : ZMod p) ≠ 0 := by
    intro h
    exact hqden_ndvd ((ZMod.natCast_eq_zero_iff q.den p).mp h)
  have hqb_zmod : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have h := congr_arg (Int.cast (R := ZMod p)) hqb_int
    push_cast at h
    exact h
  unfold reduceRat
  rw [div_eq_div_iff hqz hbz]
  exact hqb_zmod

lemma pInt_of_div {p : ℕ} [Fact p.Prime] {a : ℤ} {b : ℕ} (hb : ¬ (p ∣ b)) :
    pInt p ((a : ℚ) / (b : ℚ)) := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hb (dvd_zero p)
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hqb : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
    have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hb0' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb0
    field_simp at hq
    linarith
  have hqb_int : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hqb
  intro hpd
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd_lhs : (p : ℤ) ∣ q.num * (b : ℤ) := by
    rw [hqb_int]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) a
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  rcases hp_prime.dvd_or_dvd hdvd_lhs with hpn | hpb
  · have hpn' : p ∣ q.num.natAbs := Int.natCast_dvd.mp hpn
    have hdvd1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpn' hpd
    exact (Fact.out : p.Prime).not_dvd_one hdvd1
  · exact hb (Int.natCast_dvd_natCast.mp hpb)

lemma zz00 (p : ℕ) [Fact p.Prime] (n : ℕ) : pInt p (n : ℚ) := by
  unfold pInt
  simp [(Fact.out : p.Prime).not_dvd_one]

lemma zz1m (p : ℕ) [Fact p.Prime] (n : ℤ) : pInt p (n : ℚ) := by
  unfold pInt
  simp [(Fact.out : p.Prime).not_dvd_one]

lemma pInt_zero (p : ℕ) [Fact p.Prime] : pInt p 0 := by
  simpa using zz1m p 0

lemma pInt_one (p : ℕ) [Fact p.Prime] : pInt p 1 := by
  simpa using zz1m p 1

lemma zz08 (p : ℕ) [Fact p.Prime] : pInt p (-1 : ℚ) := by
  simpa using zz1m p (-1)

lemma pInt_three (p : ℕ) [Fact p.Prime] : pInt p (3 : ℚ) := by
  simpa using zz00 p 3

lemma zz12 (p : ℕ) [Fact p.Prime] : pInt p (-3 : ℚ) := by
  simpa using zz1m p (-3)

lemma pInt_four (p : ℕ) [Fact p.Prime] : pInt p (4 : ℚ) := by
  simpa using zz00 p 4

lemma zz02 (p : ℕ) [Fact p.Prime] : pInt p (-4 : ℚ) := by
  simpa using zz1m p (-4)

lemma pInt_add {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x + y) := by
  have hxy : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    have hd1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hd2 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hd1, hd2]
  rw [hxy]
  exact pInt_of_div (fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hx hy)

lemma pInt_neg {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) : pInt p (-x) := by
  unfold pInt at hx ⊢
  simpa using hx

lemma pInt_sub {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x - y) := by
  rw [sub_eq_add_neg]
  exact pInt_add hx (pInt_neg hy)

lemma pInt_mul {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x * y) := by
  have hxy : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  rw [hxy]
  exact pInt_of_div (fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hx hy)

lemma pInt_pow {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) (n : ℕ) : pInt p (x ^ n) := by
  induction n with
  | zero => simpa using pInt_one p
  | succ n ih => rw [pow_succ]; exact pInt_mul ih hx

lemma zz06 {p : ℕ} [Fact p.Prime] {x : ℚ} {n : ℕ} (hx : pInt p x) (hn : ¬ (p ∣ n)) :
    pInt p (x / (n : ℚ)) := by
  have hxn : x / (n : ℚ) = (x.num : ℚ) / ((x.den * n : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast
    ring
  rw [hxn]
  exact pInt_of_div (fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hx hn)

lemma pInt_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) : pInt p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pInt_zero p
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact pInt_add (hf a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))

lemma zz15 {p : ℕ} [Fact p.Prime] (n : ℤ) : reduceRat p (n : ℚ) = (n : ZMod p) := by
  unfold reduceRat
  simp

lemma zz03 {p : ℕ} [Fact p.Prime] (n : ℕ) : reduceRat p (n : ℚ) = (n : ZMod p) := by
  unfold reduceRat
  simp

lemma zz1c {p : ℕ} [Fact p.Prime] : reduceRat p 0 = 0 := by
  simpa using zz15 (p := p) 0

lemma zz0e {p : ℕ} [Fact p.Prime] : reduceRat p 1 = 1 := by
  simpa using zz15 (p := p) 1

lemma zz0z {p : ℕ} [Fact p.Prime] : reduceRat p (-1 : ℚ) = (-1 : ZMod p) := by
  simpa using zz15 (p := p) (-1)

lemma zz0r {p : ℕ} [Fact p.Prime] : reduceRat p (3 : ℚ) = (3 : ZMod p) := by
  simpa using zz03 (p := p) 3

lemma zz17 {p : ℕ} [Fact p.Prime] : reduceRat p (-3 : ℚ) = (-3 : ZMod p) := by
  simpa using zz15 (p := p) (-3)

lemma reduceRat_four {p : ℕ} [Fact p.Prime] : reduceRat p (4 : ℚ) = (4 : ZMod p) := by
  simpa using zz03 (p := p) 4

lemma zz0j {p : ℕ} [Fact p.Prime] : reduceRat p (-4 : ℚ) = (-4 : ZMod p) := by
  simpa using zz15 (p := p) (-4)

lemma zz0h {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    reduceRat p (x + y) = reduceRat p x + reduceRat p y := by
  have hxy : x + y = ((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℚ) /
      ((x.den * y.den : ℕ) : ℚ) := by
    have hd1 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    have hd2 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    field_simp [hd1, hd2]
  rw [hxy, zz1k (fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hx hy)]
  unfold reduceRat
  have hxd : (x.den : ZMod p) ≠ 0 := fun h => hx ((ZMod.natCast_eq_zero_iff x.den p).mp h)
  have hyd : (y.den : ZMod p) ≠ 0 := fun h => hy ((ZMod.natCast_eq_zero_iff y.den p).mp h)
  push_cast
  field_simp [hxd, hyd]

lemma zz1n {p : ℕ} [Fact p.Prime] (x : ℚ) :
    reduceRat p (-x) = -reduceRat p x := by
  unfold reduceRat
  simp [neg_div]

lemma zz0v {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    reduceRat p (x - y) = reduceRat p x - reduceRat p y := by
  rw [sub_eq_add_neg, zz0h hx (pInt_neg hy), zz1n, ← sub_eq_add_neg]

lemma zz04 {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    reduceRat p (x * y) = reduceRat p x * reduceRat p y := by
  have hxy : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    push_cast
    ring
  rw [hxy, zz1k (fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hx hy)]
  unfold reduceRat
  push_cast
  ring

lemma zz07 {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) (n : ℕ) :
    reduceRat p (x ^ n) = (reduceRat p x) ^ n := by
  induction n with
  | zero => simpa using zz0e (p := p)
  | succ n ih => rw [pow_succ, pow_succ, zz04 (pInt_pow hx n) hx, ih]

lemma zz05 {p : ℕ} [Fact p.Prime] {x : ℚ} {n : ℕ}
    (hx : pInt p x) (hn : ¬ (p ∣ n)) :
    reduceRat p (x / (n : ℚ)) = reduceRat p x / (n : ZMod p) := by
  have hxn : x / (n : ℚ) = (x.num : ℚ) / ((x.den * n : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast
    ring
  rw [hxn, zz1k (fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hx hn)]
  unfold reduceRat
  push_cast
  ring

lemma zz0a {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) :
    reduceRat p (∑ i ∈ s, f i) = ∑ i ∈ s, reduceRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zz1c (p := p)
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    rw [zz0h (hf a (mem_insert_self a s))
      (pInt_sum s f (fun i hi => hf i (mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (mem_insert_of_mem hi))]

lemma pInt_prod {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) : pInt p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pInt_one p
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact pInt_mul (hf a (mem_insert_self a s))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))

lemma zz16 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) :
    reduceRat p (∏ i ∈ s, f i) = ∏ i ∈ s, reduceRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zz0e (p := p)
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    rw [zz04 (hf a (mem_insert_self a s))
      (pInt_prod s f (fun i hi => hf i (mem_insert_of_mem hi)))]
    rw [ih (fun i hi => hf i (mem_insert_of_mem hi))]

lemma pInt_div_three {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) (h3 : ¬ (p ∣ 3)) :
    pInt p (x / 3) := by
  have : x / 3 = x / ((3 : ℕ) : ℚ) := by norm_num
  rw [this]
  exact zz06 hx h3

lemma reduceRat_div_three {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) (h3 : ¬ (p ∣ 3)) :
    reduceRat p (x / 3) = reduceRat p x / (3 : ZMod p) := by
  have : x / 3 = x / ((3 : ℕ) : ℚ) := by norm_num
  rw [this, zz05 hx h3]
  norm_num

lemma pInt_div_four {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) (h4 : ¬ (p ∣ 4)) :
    pInt p (x / 4) := by
  have : x / 4 = x / ((4 : ℕ) : ℚ) := by norm_num
  rw [this]
  exact zz06 hx h4

lemma reduceRat_div_four {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) (h4 : ¬ (p ∣ 4)) :
    reduceRat p (x / 4) = reduceRat p x / (4 : ZMod p) := by
  have : x / 4 = x / ((4 : ℕ) : ℚ) := by norm_num
  rw [this, zz05 hx h4]
  norm_num

lemma zz0i {R : Type*} [CommSemiring R] (k : ℕ) :
    (∏ j ∈ Icc 1 k, (j : R)) = (k.factorial : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]
    push_cast; ring

lemma prod_descFactorial {R : Type*} [CommSemiring R] (r i : ℕ) (hi : i ≤ r) :
    (∏ j ∈ Icc 1 i, ((r + 1 - j : ℕ) : R)) = (r.descFactorial i : R) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih (by omega), Nat.descFactorial_succ]
    have : r + 1 - (k + 1) = r - k := by omega
    rw [this]; push_cast; ring

lemma pInt_bernoulli {p : ℕ} [Fact p.Prime] : ∀ k ≤ p - 2, pInt p (_root_.bernoulli k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0
      simpa using pInt_one p
    · have hrec : ∑ j ∈ range (k + 1), ((k + 1).choose j : ℚ) * _root_.bernoulli j = 0 := by
        have h := _root_.sum_bernoulli (k + 1)
        have hne1 : k + 1 ≠ 1 := by omega
        rw [if_neg hne1] at h
        exact h
      rw [sum_range_succ] at hrec
      have hch : ((k + 1).choose k : ℚ) = (k + 1 : ℕ) := by
        rw [Nat.choose_succ_self_right]
      rw [hch] at hrec
      have hsol : _root_.bernoulli k =
          (-(∑ j ∈ range k, ((k + 1).choose j : ℚ) * _root_.bernoulli j)) / ((k + 1 : ℕ) : ℚ) := by
        have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp [hk1]
        linarith
      rw [hsol]
      apply zz06
      · apply pInt_neg
        apply pInt_sum
        intro j hj
        have hjk : j < k := mem_range.mp hj
        exact pInt_mul (zz00 p _) (ih j hjk (by omega))
      · intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        have hp2 := (Fact.out : p.Prime).two_le
        omega

lemma zz10 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≤ p - 2)
    {x y : ℚ} (hx : pInt p x) (hy : pInt p y) (hxy : reduceRat p x = reduceRat p y) :
    reduceRat p ((Polynomial.bernoulli n).eval x) =
      reduceRat p ((Polynomial.bernoulli n).eval y) := by
  have heval (z : ℚ) (hz : pInt p z) :
      reduceRat p ((Polynomial.bernoulli n).eval z) =
        ∑ i ∈ range (n + 1),
          reduceRat p (_root_.bernoulli i) * (n.choose i : ZMod p) * (reduceRat p z) ^ (n - i) := by
    rw [Polynomial.bernoulli, eval_finsetSum]
    rw [zz0a]
    · apply sum_congr rfl
      intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [eval_monomial]
      have hbi : pInt p (_root_.bernoulli i) := pInt_bernoulli i (by omega)
      rw [zz04 (pInt_mul hbi (zz00 p _)) (pInt_pow hz _)]
      rw [zz04 hbi (zz00 p _), zz03, zz07 hz]
    · intro i hi
      have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [eval_monomial]
      exact pInt_mul (pInt_mul (pInt_bernoulli i (by omega)) (zz00 p _)) (pInt_pow hz _)
  rw [heval x hx, heval y hy, hxy]

/-! ### Section 3: Harmonic sums in ZMod p -/

lemma zz0s {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) :
    (∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹) = 0 := by
  have h1 : (∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹) =
      ∑ k ∈ Icc 1 (p - 1), ((p - k : ℕ) : ZMod p)⁻¹ := by
    refine sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Icc] at hk ⊢; omega
    · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
    · intro b hb; rw [mem_Icc] at hb; exact ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [mem_Icc] at hk; rw [Nat.sub_sub_self (by omega)]
  have h2 : ∀ k ∈ Icc 1 (p - 1), ((p - k : ℕ) : ZMod p)⁻¹ = -(k : ZMod p)⁻¹ := by
    intro k hk
    rw [mem_Icc] at hk
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, inv_neg]
  rw [sum_congr rfl h2, sum_neg_distrib] at h1
  have h2ne := zz0m (p := p) hp2
  have : (2 : ZMod p) * (∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp this).resolve_left h2ne

lemma zz0x {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹) = 0 := by
  have hpow : ∀ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ = (k : ZMod p) ^ (p - 3) := by
    intro k hk
    rw [mem_Icc] at hk
    have hk0 : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
    have hflt : (k : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hk0
    have hmul : (k : ZMod p) ^ 2 * (k : ZMod p) ^ (p - 3) = 1 := by
      rw [← pow_add]
      have : 2 + (p - 3) = p - 1 := by omega
      rw [this, hflt]
    exact inv_eq_of_mul_eq_one_right (by rw [hmul])
  rw [sum_congr rfl hpow]
  have hfaul := Polynomial.sum_range_pow_eq_bernoulli_sub p (p - 3)
  have hodd : Odd (p - 2) := by
    have := zz09 (by omega : 2 < p)
    exact Nat.odd_iff.mpr (by omega)
  have hb0 : _root_.bernoulli (p - 2) = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
  have hsucc : (p - 3).succ = p - 2 := by omega
  rw [hsucc, hb0, sub_zero] at hfaul
  have hp_cast : ((p - 3 : ℕ) : ℚ) + 1 = ((p - 2 : ℕ) : ℚ) := by
    have : p - 3 + 1 = p - 2 := by omega
    exact_mod_cast this
  rw [hp_cast] at hfaul
  have hred := congr_arg (reduceRat p) hfaul
  have hsum_int : pInt p (∑ k ∈ range p, (k : ℚ) ^ (p - 3)) :=
    pInt_sum _ _ (fun k _ => pInt_pow (zz00 p k) _)
  rw [zz04 (zz00 p _) hsum_int, zz03,
    zz0a _ _ (fun k _ => pInt_pow (zz00 p k) _)] at hred
  have hrhs : reduceRat p ((Polynomial.bernoulli (p - 2)).eval (p : ℚ)) = 0 := by
    rw [zz10 (le_refl _) (zz00 p p) (pInt_zero p)
      (by rw [zz03, zz1c, ZMod.natCast_self])]
    rw [Polynomial.bernoulli_eval_zero, hb0, zz1c]
  rw [hrhs] at hred
  have hpm2_ne : ((p - 2 : ℕ) : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
  have hsum0 : (∑ k ∈ range p, reduceRat p ((k : ℚ) ^ (p - 3))) = 0 :=
    (mul_eq_zero.mp hred).resolve_left hpm2_ne
  have hsplit : range p = insert 0 (Icc 1 (p - 1)) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hsplit, sum_insert (by simp)] at hsum0
  have h0 : reduceRat p (((0 : ℕ) : ℚ) ^ (p - 3)) = 0 := by
    simp [zero_pow (by omega : p - 3 ≠ 0), zz1c]
  rw [h0, zero_add] at hsum0
  convert hsum0 using 2 with k
  rw [zz07 (zz00 p k), zz03]

lemma zz0w {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ k ∈ Icc 1 ((p - 1) / 2), ((k : ZMod p) ^ 2)⁻¹) = 0 := by
  have hall := zz0x (p := p) hp3
  set n := (p - 1) / 2
  have h2n : 2 * n = p - 1 := by
    have := zz09 (by omega : 2 < p); omega
  have hsplit : Icc 1 (p - 1) = Icc 1 n ∪ Icc (n + 1) (p - 1) := by
    ext k; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 n) (Icc (n + 1) (p - 1)) := by
    rw [disjoint_left]; intro k h1 h2; rw [mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdisj] at hall
  have hsymm : (∑ k ∈ Icc (n + 1) (p - 1), ((k : ZMod p) ^ 2)⁻¹) =
      ∑ k ∈ Icc 1 n, ((k : ZMod p) ^ 2)⁻¹ := by
    refine sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Icc] at hk ⊢; omega
    · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
    · intro b hb; rw [mem_Icc] at hb; exact ⟨p - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mem_Icc] at hk
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_sq]
  rw [hsymm, ← two_mul] at hall
  exact (mul_eq_zero.mp hall).resolve_left (zz0m (by omega))

/-! ### Section 4: Polynomial derivative uniqueness and tildeP machinery in (ZMod p)[X] -/

lemma zz1d {p : ℕ} [Fact p.Prime] {A B : (ZMod p)[X]}
    (hA : A.natDegree < p) (hB : B.natDegree < p)
    (hder : Polynomial.derivative A = Polynomial.derivative B)
    (h0 : A.eval 0 = B.eval 0) : A = B := by
  ext k
  by_cases hk0 : k = 0
  · subst hk0
    simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  · by_cases hkp : k < p
    · have hc := congr_arg (fun P => P.coeff (k - 1)) hder
      simp only [Polynomial.coeff_derivative] at hc
      have hk1 : k - 1 + 1 = k := by omega
      have hk1z : ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) := by
        have := congr_arg (Nat.cast (R := ZMod p)) hk1
        simpa using this
      rw [hk1, hk1z] at hc
      have hkne : (k : ZMod p) ≠ 0 := zz01 (by omega) hkp
      exact mul_right_cancel₀ hkne hc
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

lemma zz0g {p : ℕ} [Fact p.Prime] {A B : (ZMod p)[X]}
    (hA : A.natDegree ≤ p) (hB : B.natDegree < p)
    (hder : Polynomial.derivative A = Polynomial.derivative B)
    (h0 : A.eval 0 = B.eval 0) :
    A = B + C (A.coeff p) * X ^ p := by
  ext k
  by_cases hk0 : k = 0
  · subst hk0
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simp [Polynomial.coeff_zero_eq_eval_zero, h0, hp0]
  · by_cases hkp : k < p
    · have hc := congr_arg (fun P => P.coeff (k - 1)) hder
      simp only [Polynomial.coeff_derivative] at hc
      have hk1 : k - 1 + 1 = k := by omega
      have hk1z : ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) := by
        have := congr_arg (Nat.cast (R := ZMod p)) hk1
        simpa using this
      rw [hk1, hk1z] at hc
      have hkne : (k : ZMod p) ≠ 0 := zz01 (by omega) hkp
      have heq : A.coeff k = B.coeff k := mul_right_cancel₀ hkne hc
      simp [heq, Nat.ne_of_lt hkp]
    · by_cases hkeq : k = p
      · subst hkeq
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hB]
      · have hgt : p < k := by omega
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < k),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k),
              Nat.ne_of_gt hgt]

noncomputable def tildeP (p : ℕ) (P : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ k ∈ Icc 1 ((p - 1) / 2), C (P.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k)

lemma zz1b {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (P : (ZMod p)[X]) :
    (tildeP p P).natDegree ≤ p - 1 := by
  unfold tildeP
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk => ?_⟩
  rw [mem_Icc] at hk
  have h1 : (C (P.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k)).natDegree ≤
      (C (P.coeff k) * X ^ k).natDegree + ((1 + X) ^ (p - 1 - 2 * k)).natDegree :=
    Polynomial.natDegree_mul_le
  have h2 : (C (P.coeff k) * X ^ k).natDegree ≤ k := by
    calc (C (P.coeff k) * X ^ k).natDegree
        ≤ (C (P.coeff k)).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ = k := zero_add k
  have h3 : ((1 + X : (ZMod p)[X]) ^ (p - 1 - 2 * k)).natDegree ≤ p - 1 - 2 * k := by
    calc ((1 + X : (ZMod p)[X]) ^ (p - 1 - 2 * k)).natDegree
        ≤ (p - 1 - 2 * k) * (1 + X : (ZMod p)[X]).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (p - 1 - 2 * k) * 1 := by
          have : (1 + X : (ZMod p)[X]).natDegree ≤ 1 := by
            compute_degree!
          exact Nat.mul_le_mul_left _ this
      _ = p - 1 - 2 * k := mul_one _
  change (C (P.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k)).natDegree ≤ p - 1
  omega

lemma zz1j {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X]) :
    (tildeP p P).eval 0 = 0 := by
  unfold tildeP
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  apply sum_eq_zero
  intro k hk
  rw [mem_Icc] at hk
  rw [zero_pow (by omega)]
  ring

lemma aeval_tildeP {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (P : (ZMod p)[X]) (hPdeg : P.natDegree ≤ (p - 1) / 2) (hP0 : P.eval 0 = 0)
    (t u : R) (hu : (1 + t) * u = 1) :
    aeval t (tildeP p P) = (1 + t) ^ (p - 1) * aeval (t * u ^ 2) P := by
  have h2n : 2 * ((p - 1) / 2) = p - 1 := by
    have := zz09 hp2; omega
  rw [tildeP, map_sum]
  have hP_eq : P = ∑ k ∈ Icc 1 ((p - 1) / 2), C (P.coeff k) * X ^ k := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    have hsplit : range (P.natDegree + 1) = insert 0 (Icc 1 P.natDegree) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp)]
    have hc0 : P.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using hP0
    rw [hc0, map_zero, zero_mul, zero_add]
    apply sum_subset (Icc_subset_Icc_right hPdeg)
    intro k hk hnot
    rw [mem_Icc] at hk hnot
    have hgt : P.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero, zero_mul]
  conv_rhs => rw [hP_eq, map_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  simp only [map_mul, map_pow, aeval_C, aeval_X, map_add, map_one]
  have hexp : p - 1 = (p - 1 - 2 * k) + 2 * k := by omega
  calc algebraMap (ZMod p) R (P.coeff k) * t ^ k * (1 + t) ^ (p - 1 - 2 * k)
      = algebraMap (ZMod p) R (P.coeff k) * t ^ k * (1 + t) ^ (p - 1 - 2 * k) *
          ((1 + t) * u) ^ (2 * k) := by rw [hu, one_pow, mul_one]
    _ = (1 + t) ^ ((p - 1 - 2 * k) + 2 * k) *
          (algebraMap (ZMod p) R (P.coeff k) * (t * u ^ 2) ^ k) := by
        rw [pow_add, mul_pow, mul_pow, ← pow_mul]
        ring
    _ = (1 + t) ^ (p - 1) * (algebraMap (ZMod p) R (P.coeff k) * (t * u ^ 2) ^ k) := by
        rw [← hexp]

lemma zz0p {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (P : (ZMod p)[X]) :
    X * Polynomial.derivative ((1 + X) * tildeP p P) =
      (1 - X) * ∑ k ∈ Icc 1 ((p - 1) / 2),
        C ((k : ZMod p) * P.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k) := by
  have hmul : (1 + X) * tildeP p P =
      ∑ k ∈ Icc 1 ((p - 1) / 2), C (P.coeff k) * X ^ k * (1 + X) ^ (p - 2 * k) := by
    rw [tildeP, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [mem_Icc] at hk
    have hexp : p - 2 * k = (p - 1 - 2 * k) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  rw [hmul, map_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [mem_Icc] at hk
  have h2k_lt : 2 * k < p := by omega
  have hexp : p - 2 * k = (p - 1 - 2 * k) + 1 := by omega
  have hd1 : Polynomial.derivative (1 + X : (ZMod p)[X]) = 1 := by simp
  have hcast : C ((p - 2 * k : ℕ) : ZMod p) = C (-(2 * (k : ZMod p))) := by
    congr 1
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    push_cast
    rfl
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, hd1]
  rw [hcast]
  have hpow : (1 + X : (ZMod p)[X]) ^ (p - 2 * k) =
      (1 + X) ^ (p - 1 - 2 * k) * (1 + X) := by
    rw [hexp, pow_succ]
  have hpow2 : (1 + X : (ZMod p)[X]) ^ (p - 2 * k - 1) = (1 + X) ^ (p - 1 - 2 * k) := by
    have : p - 2 * k - 1 = p - 1 - 2 * k := by omega
    rw [this]
  have hxk : (X : (ZMod p)[X]) * X ^ (k - 1) = X ^ k := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  rw [hpow, hpow2]
  simp only [map_mul, map_neg, map_natCast, map_ofNat]
  calc X * (C (P.coeff k) * (↑k * X ^ (k - 1)) * ((1 + X) ^ (p - 1 - 2 * k) * (1 + X)) +
        C (P.coeff k) * X ^ k * (-(2 * ↑k) * (1 + X) ^ (p - 1 - 2 * k)))
      = C (P.coeff k) * ↑k * (X * X ^ (k - 1)) * (1 + X) ^ (p - 1 - 2 * k) * (1 + X) -
        2 * C (P.coeff k) * ↑k * X ^ k * X * (1 + X) ^ (p - 1 - 2 * k) := by ring
    _ = C (P.coeff k) * ↑k * X ^ k * (1 + X) ^ (p - 1 - 2 * k) * (1 + X) -
        2 * C (P.coeff k) * ↑k * X ^ k * X * (1 + X) ^ (p - 1 - 2 * k) := by rw [hxk]
    _ = (1 - X) * (↑k * C (P.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k)) := by ring

/-! ### Section 5: Cube root of unity ring R_p = (ZMod p)[X] / (X^2 + X + 1) -/

abbrev OmegaRing (p : ℕ) := AdjoinRoot (X ^ 2 + X + 1 : (ZMod p)[X])

noncomputable def om (p : ℕ) : OmegaRing p := AdjoinRoot.root (X ^ 2 + X + 1 : (ZMod p)[X])

lemma zz0l (p : ℕ) : (om p) ^ 2 + om p + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : (ZMod p)[X])
  simpa [om] using h

lemma om_cube (p : ℕ) : (om p) ^ 3 = 1 := by
  have h := zz0l p
  linear_combination (om p - 1) * h

lemma one_add_om (p : ℕ) : 1 + om p = -(om p) ^ 2 := by
  have h := zz0l p
  linear_combination h

lemma zz18 (p : ℕ) : (1 + om p) * (-om p) = 1 := by
  rw [one_add_om]
  linear_combination om_cube p

lemma om_mul_neg_om_sq (p : ℕ) : om p * (-om p) ^ 2 = 1 := by
  linear_combination om_cube p

lemma one_add_om_sq (p : ℕ) : 1 + (om p) ^ 2 = -om p := by
  have h := zz0l p
  linear_combination h

lemma zz1f (p : ℕ) : (1 + (om p) ^ 2) * (-(om p) ^ 2) = 1 := by
  rw [one_add_om_sq]
  linear_combination om_cube p

lemma om_sq_mul_neg_om_sq_sq (p : ℕ) : (om p) ^ 2 * (-(om p) ^ 2) ^ 2 = 1 := by
  have h3 := om_cube p
  calc (om p) ^ 2 * (-(om p) ^ 2) ^ 2 = ((om p) ^ 3) ^ 2 := by ring
    _ = 1 := by rw [h3, one_pow]

lemma zz0c {p : ℕ} [Fact p.Prime] :
    Function.Injective (algebraMap (ZMod p) (OmegaRing p)) := by
  intro a b hab
  have hsub : AdjoinRoot.of (X ^ 2 + X + 1 : (ZMod p)[X]) (a - b) = 0 := by
    change algebraMap (ZMod p) (OmegaRing p) (a - b) = 0
    rw [map_sub, hab, sub_self]
  have hdvd : (X ^ 2 + X + 1 : (ZMod p)[X]) ∣ C (a - b) := by
    rwa [← AdjoinRoot.mk_C, AdjoinRoot.mk_eq_zero] at hsub
  by_contra hne
  have hne0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hle := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hne0)
  have hdeg2 : (X ^ 2 + X + 1 : (ZMod p)[X]).natDegree = 2 := by compute_degree!
  rw [hdeg2, Polynomial.natDegree_C] at hle
  omega

lemma neg_three_pow_half {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (-3 : ZMod p) ^ ((p - 1) / 2) = if p % 3 = 1 then 1 else -1 := by
  apply zz0c
  set w := om p
  set d : OmegaRing p := 2 * w + 1
  have hdsq : d ^ 2 = algebraMap (ZMod p) (OmegaRing p) (-3) := by
    have h := zz0l p
    have : algebraMap (ZMod p) (OmegaRing p) (-3) = (-3 : OmegaRing p) := by
      rw [map_neg, map_ofNat]
    rw [this]
    linear_combination 4 * h
  have h2n : 2 * ((p - 1) / 2) = p - 1 := by
    have := zz09 (by omega : 2 < p); omega
  have hpow : algebraMap (ZMod p) (OmegaRing p) ((-3 : ZMod p) ^ ((p - 1) / 2)) = d ^ (p - 1) := by
    rw [map_pow, ← hdsq, ← pow_mul, h2n]
  have hchar : CharP (OmegaRing p) p := charP_of_injective_algebraMap zz0c p
  have hdp : d ^ p = 2 * w ^ p + 1 := by
    calc (2 * w + 1) ^ p = (2 * w) ^ p + 1 ^ p := add_pow_char _ _ p
      _ = 2 ^ p * w ^ p + 1 := by rw [mul_pow, one_pow]
      _ = 2 * w ^ p + 1 := by
        have h2p : (2 : OmegaRing p) ^ p = 2 := by
          have h2z : (2 : ZMod p) ^ p = 2 := ZMod.pow_card (2 : ZMod p)
          have hmap := congr_arg (algebraMap (ZMod p) (OmegaRing p)) h2z
          rw [map_pow, map_ofNat] at hmap
          exact hmap
        rw [h2p]
  have hd_mul : d * d ^ (p - 1) = d ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hd_mul_d : d * d = algebraMap (ZMod p) (OmegaRing p) (-3) := by
    rw [← sq, hdsq]
  have hwp : w ^ p = if p % 3 = 1 then w else w ^ 2 := by
    have hp_mod : p % 3 = 1 ∨ p % 3 = 2 := by
      have h3ndvd : ¬ (3 ∣ p) := by
        intro hd
        rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h <;> omega
      omega
    have hdiv : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
    have hred : w ^ p = w ^ (p % 3) := by
      calc w ^ p = w ^ (3 * (p / 3) + p % 3) := congr_arg (w ^ ·) hdiv
        _ = (w ^ 3) ^ (p / 3) * w ^ (p % 3) := by rw [pow_add, pow_mul]
        _ = w ^ (p % 3) := by rw [om_cube, one_pow, one_mul]
    rw [hred]
    rcases hp_mod with h1 | h2
    · simp [h1]
    · simp [h2]
  have hneg3_ne : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr (zz0n hp3)
  have hmul_eq : algebraMap (ZMod p) (OmegaRing p) (-3) *
      algebraMap (ZMod p) (OmegaRing p) ((-3 : ZMod p) ^ ((p - 1) / 2)) =
      algebraMap (ZMod p) (OmegaRing p) (-3) *
      algebraMap (ZMod p) (OmegaRing p) (if p % 3 = 1 then 1 else -1) := by
    rw [hpow, ← hd_mul_d, mul_assoc, hd_mul, hdp, hwp]
    split_ifs with h1
    · simp [d]
    · have h := zz0l p
      simp only [map_neg, map_one, mul_neg, mul_one]
      have : 2 * w ^ 2 + 1 = -d := by
        dsimp [d]; linear_combination 2 * h
      rw [this, mul_neg]
  have hmul_eq' : (-3 : ZMod p) * (-3 : ZMod p) ^ ((p - 1) / 2) =
      (-3 : ZMod p) * (if p % 3 = 1 then 1 else -1) := by
    apply zz0c
    rw [map_mul, map_mul]
    exact hmul_eq
  have hfin := mul_left_cancel₀ hneg3_ne hmul_eq'
  exact congr_arg (algebraMap (ZMod p) (OmegaRing p)) hfin

lemma zz1i (p k : ℕ) :
    (om p) ^ k + (om p) ^ (2 * k) = if 3 ∣ k then 2 else -1 := by
  have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  have h1 : (om p) ^ k = (om p) ^ (k % 3) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, om_cube, one_pow, one_mul]
  have h2 : (om p) ^ (2 * k) = (om p) ^ (2 * (k % 3)) := by
    have : 2 * k = 3 * (2 * (k / 3)) + 2 * (k % 3) := by omega
    rw [this, pow_add, pow_mul, om_cube, one_pow, one_mul]
  rw [h1, h2]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h0 | h1' | h2'
  · have hd : 3 ∣ k := Nat.dvd_of_mod_eq_zero h0
    simp [h0, hd]; ring
  · have hnd : ¬ (3 ∣ k) := by omega
    simp only [h1', hnd, ↓reduceIte, pow_one, mul_one]
    linear_combination zz0l p
  · have hnd : ¬ (3 ∣ k) := by omega
    simp only [h2', hnd, ↓reduceIte]
    have h4 : (om p) ^ 4 = om p := by
      calc (om p) ^ 4 = (om p) ^ 3 * om p := by ring
        _ = om p := by rw [om_cube, one_mul]
    rw [show 2 * 2 = 4 from rfl, h4]
    linear_combination zz0l p

lemma om_sub_om_sq_mul_cancel {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    {a b : ZMod p}
    (h1 : algebraMap (ZMod p) (OmegaRing p) a + algebraMap (ZMod p) (OmegaRing p) b * om p = 0)
    (h2 : algebraMap (ZMod p) (OmegaRing p) a + algebraMap (ZMod p) (OmegaRing p) b * (om p) ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  have hsub : algebraMap (ZMod p) (OmegaRing p) b * (om p - (om p) ^ 2) = 0 := by
    linear_combination h1 - h2
  have hsq : (om p - (om p) ^ 2) ^ 2 = algebraMap (ZMod p) (OmegaRing p) (-3) := by
    have h := zz0l p
    have h3 := om_cube p
    have : algebraMap (ZMod p) (OmegaRing p) (-3) = (-3 : OmegaRing p) := by
      rw [map_neg, map_ofNat]
    rw [this]
    linear_combination (om p - 2) * h3 + h
  have hb3 : algebraMap (ZMod p) (OmegaRing p) (b * (-3)) = 0 := by
    rw [map_mul, ← hsq]
    linear_combination (om p - (om p) ^ 2) * hsub
  have hb3' : b * (-3) = 0 := by
    apply zz0c
    simpa using hb3
  have hb : b = 0 := (mul_eq_zero.mp hb3').resolve_right (neg_ne_zero.mpr (zz0n hp3))
  have ha : a = 0 := by
    apply zz0c
    simpa [hb] using h1
  exact ⟨ha, hb⟩

/-! ### Section 6: Finite polylogarithms L1, L2 and Lemma A (sum C(2k,k)/k = 0) -/

lemma zz1l {p : ℕ} [Fact p.Prime] :
    ∀ j ≤ p - 1, ((p - 1).choose j : ZMod p) = (-1 : ZMod p) ^ j := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hrec : (p - 1).choose j + (p - 1).choose (j + 1) = p.choose (j + 1) := by
      have := Nat.choose_succ_succ (p - 1) j
      have hp1 : (p - 1).succ = p := by
        have := (Fact.out : p.Prime).pos; omega
      rw [hp1] at this
      linarith
    have hdvd : p ∣ p.choose (j + 1) :=
      (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
    have hz : ((p.choose (j + 1) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hrecz : ((p - 1).choose j : ZMod p) + ((p - 1).choose (j + 1) : ZMod p) = 0 := by
      have : (((p - 1).choose j + (p - 1).choose (j + 1) : ℕ) : ZMod p) = 0 := by
        rw [hrec, hz]
      push_cast at this
      exact this
    rw [ih (by omega)] at hrecz
    rw [pow_succ]
    linear_combination hrecz

lemma sum_Icc_choose_p_div_p {p : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    {R : Type*} [CommRing R] [Algebra (ZMod p) R] (z : R) :
    ∀ k ∈ Icc 1 (p - 1),
      algebraMap (ZMod p) R (((p.choose k / p : ℕ) : ZMod p)) =
        algebraMap (ZMod p) R ((-1 : ZMod p) ^ (k - 1) / (k : ZMod p)) := by
  intro k hk
  rw [mem_Icc] at hk
  congr 1
  have hdvd : p ∣ p.choose k := (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
  have hmul : k * p.choose k = p * (p - 1).choose (k - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
    have hp1 : p - 1 + 1 = p := by omega
    have hk1 : k - 1 + 1 = k := by omega
    rw [hp1, hk1] at h1
    linarith
  have hdiv : k * (p.choose k / p) = (p - 1).choose (k - 1) := by
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have : p * (k * (p.choose k / p)) = p * (p - 1).choose (k - 1) := by
      calc p * (k * (p.choose k / p)) = k * (p * (p.choose k / p)) := by ring
        _ = k * p.choose k := by rw [Nat.mul_div_cancel' hdvd]
        _ = p * (p - 1).choose (k - 1) := hmul
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  have hpm1 : ((p - 1).choose (k - 1) : ZMod p) = (-1 : ZMod p) ^ (k - 1) :=
    zz1l (p := p) (k - 1) (by omega)
  have hk_ne : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
  have hdivz : (k : ZMod p) * ((p.choose k / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (k - 1) := by
    have h := congr_arg (Nat.cast (R := ZMod p)) hdiv
    push_cast at h
    rw [h, hpm1]
  rw [eq_div_iff hk_ne, mul_comm]
  exact hdivz

lemma L1_neg_om_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ k ∈ Icc 1 (p - 1), algebraMap (ZMod p) (OmegaRing p) ((k : ZMod p)⁻¹) * (-om p) ^ k) = 0 := by
  -- Work in Z[X]/(X^2+X+1): (1 + X)^p = 1 + X^p + p * sum_{k=1}^{p-1} (C(p,k)/p) X^k
  set fZ : ℤ[X] := X ^ 2 + X + 1
  set RZ := AdjoinRoot fZ
  set wZ : RZ := AdjoinRoot.root fZ
  have hwZ_sq : wZ ^ 2 + wZ + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root fZ
    simpa [wZ, fZ] using h
  have hwZ_cube : wZ ^ 3 = 1 := by linear_combination (wZ - 1) * hwZ_sq
  have h1wZ : 1 + wZ = -wZ ^ 2 := by linear_combination hwZ_sq
  have hp_odd : Odd p := Nat.odd_iff.mpr (zz09 (by omega))
  have hpowZ : (1 + wZ) ^ p = -wZ ^ (2 * p) := by
    rw [h1wZ, neg_pow, hp_odd.neg_one_pow, neg_one_mul, ← pow_mul]
  have hwp_sum : 1 + wZ ^ p + wZ ^ (2 * p) = 0 := by
    have h3ndvd : ¬ (3 ∣ p) := by
      intro hd
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hdiv : p = 3 * (p / 3) + p % 3 := (Nat.div_add_mod p 3).symm
    have h1 : wZ ^ p = wZ ^ (p % 3) := by
      conv_lhs => rw [hdiv, pow_add, pow_mul, hwZ_cube, one_pow, one_mul]
    have h2 : wZ ^ (2 * p) = wZ ^ (2 * (p % 3)) := by
      have : 2 * p = 3 * (2 * (p / 3)) + 2 * (p % 3) := by omega
      rw [this, pow_add, pow_mul, hwZ_cube, one_pow, one_mul]
    rw [h1, h2]
    have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hmod with h | h
    · simp only [h, pow_one, mul_one]; linear_combination hwZ_sq
    · simp only [h]
      have h4 : wZ ^ 4 = wZ := by
        calc wZ ^ 4 = wZ ^ 3 * wZ := by ring
          _ = wZ := by rw [hwZ_cube, one_mul]
      rw [show 2 * 2 = 4 from rfl, h4]
      linear_combination hwZ_sq
  have hbin : (1 + wZ) ^ p = 1 + wZ ^ p +
      (p : RZ) * ∑ k ∈ Icc 1 (p - 1), ((p.choose k / p : ℕ) : RZ) * wZ ^ k := by
    rw [add_comm, add_pow]
    have hsplit : range (p + 1) = insert 0 (insert p (Icc 1 (p - 1))) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp; omega)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one]
    rw [mul_sum]
    have hterm : ∀ k ∈ Icc 1 (p - 1),
        wZ ^ k * (p.choose k : RZ) =
          (p : RZ) * (((p.choose k / p : ℕ) : RZ) * wZ ^ k) := by
      intro k hk
      rw [mem_Icc] at hk
      have hdvd : p ∣ p.choose k := (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
      have heq : (p.choose k : RZ) = (p : RZ) * ((p.choose k / p : ℕ) : RZ) := by
        have h := congr_arg (Nat.cast (R := RZ)) (Nat.mul_div_cancel' hdvd).symm
        rw [Nat.cast_mul] at h; exact h
      rw [heq]; ring
    rw [sum_congr rfl hterm]
    ring
  have hp_mul_zero : (p : RZ) * ∑ k ∈ Icc 1 (p - 1), ((p.choose k / p : ℕ) : RZ) * wZ ^ k = 0 := by
    have h := hbin.symm.trans hpowZ
    linear_combination h - hwp_sum
  -- Since RZ is a free Z-module (monic fZ), multiplication by p is injective on RZ
  have hsumZ_zero : ∑ k ∈ Icc 1 (p - 1), ((p.choose k / p : ℕ) : RZ) * wZ ^ k = 0 := by
    -- Lift to ℤ[X]: p * Q is divisible by monic X^2 + X + 1, so Q is divisible by X^2 + X + 1
    set Q : ℤ[X] := ∑ k ∈ Icc 1 (p - 1), C ((p.choose k / p : ℕ) : ℤ) * X ^ k
    have hmk : AdjoinRoot.mk fZ Q = ∑ k ∈ Icc 1 (p - 1), ((p.choose k / p : ℕ) : RZ) * wZ ^ k := by
      dsimp only [Q, wZ]
      rw [map_sum]
      apply sum_congr rfl; intro k _
      rw [map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_natCast]
    rw [← hmk] at hp_mul_zero ⊢
    have hpQ : AdjoinRoot.mk fZ (C (p : ℤ) * Q) = 0 := by
      simpa [map_mul] using hp_mul_zero
    rw [AdjoinRoot.mk_eq_zero] at hpQ ⊢
    rcases hpQ with ⟨R, hR⟩
    have hfZ_monic : fZ.Monic := by
      dsimp [fZ]; monicity!
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hR_dvd : ∀ i, (p : ℤ) ∣ R.coeff i := by
      have hmap : (fZ.map (Int.castRingHom (ZMod p))) * (R.map (Int.castRingHom (ZMod p))) = 0 := by
        rw [← Polynomial.map_mul, ← hR, Polynomial.map_mul, Polynomial.map_C]
        simp
      have hfZ_map_ne : fZ.map (Int.castRingHom (ZMod p)) ≠ 0 := by
        intro h
        have hlc := congr_arg Polynomial.leadingCoeff h
        have hmon : (fZ.map (Int.castRingHom (ZMod p))).Monic := hfZ_monic.map _
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_zero] at hlc
        exact one_ne_zero hlc
      have hR_map_zero : R.map (Int.castRingHom (ZMod p)) = 0 :=
        (mul_eq_zero.mp hmap).resolve_left hfZ_map_ne
      intro i
      have hc := congr_arg (fun P => P.coeff i) hR_map_zero
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
    set R' : ℤ[X] := ∑ i ∈ range (R.natDegree + 1), C (R.coeff i / (p : ℤ)) * X ^ i
    refine ⟨R', ?_⟩
    have hR_eq : R = C (p : ℤ) * R' := by
      dsimp only [R']
      rw [mul_sum]
      conv_lhs => rw [R.as_sum_range_C_mul_X_pow]
      apply sum_congr rfl
      intro i _
      rw [← mul_assoc, ← map_mul, Int.mul_ediv_cancel' (hR_dvd i)]
    have hmul_eq : C (p : ℤ) * Q = C (p : ℤ) * (fZ * R') := by
      calc C (p : ℤ) * Q = fZ * R := hR
        _ = fZ * (C (p : ℤ) * R') := by rw [hR_eq]
        _ = C (p : ℤ) * (fZ * R') := by ring
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hp0) hmul_eq
  -- Map hsumZ_zero from RZ to OmegaRing p via AdjoinRoot.lift
  let φ : RZ →+* OmegaRing p :=
    AdjoinRoot.lift (Int.castRingHom (OmegaRing p)) (om p) (by
      have h := zz0l p
      simpa [fZ] using h)
  have hφ_wZ : φ wZ = om p := AdjoinRoot.lift_root _
  have hmapped := congr_arg φ hsumZ_zero
  rw [map_sum, map_zero] at hmapped
  have hterm : ∀ k ∈ Icc 1 (p - 1),
      φ (((p.choose k / p : ℕ) : RZ) * wZ ^ k) =
        - (algebraMap (ZMod p) (OmegaRing p) ((k : ZMod p)⁻¹) * (-om p) ^ k) := by
    intro k hk
    rw [map_mul, map_pow, hφ_wZ, map_natCast]
    have hcast : ((p.choose k / p : ℕ) : OmegaRing p) =
        algebraMap (ZMod p) (OmegaRing p) ((p.choose k / p : ℕ) : ZMod p) := by simp
    rw [hcast, sum_Icc_choose_p_div_p (p := p) (by omega) (om p) k hk]
    rw [mem_Icc] at hk
    rw [div_eq_mul_inv, map_mul, map_pow, map_neg, map_one]
    conv_rhs => rw [neg_pow]
    have hpow : (-1 : OmegaRing p) ^ (k - 1) = -((-1 : OmegaRing p) ^ k) := by
      cases k with
      | zero => omega
      | succ k' => simp [pow_succ]
    rw [hpow]
    ring
  rw [sum_congr rfl hterm, sum_neg_distrib, neg_eq_zero] at hmapped
  exact hmapped

lemma zz0u {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ k ∈ Icc 1 ((p - 1) / 2), ((2 * k).choose k : ZMod p) / (k : ZMod p)) = 0 := by
  set n := (p - 1) / 2
  have h2n : 2 * n = p - 1 := by
    have := zz09 (by omega : 2 < p); omega
  -- Define F(w) = sum_{k=1}^n C(2k,k)/k * w^k in (ZMod p)[X]
  set F : (ZMod p)[X] := ∑ k ∈ Icc 1 n, C (((2 * k).choose k : ZMod p) / (k : ZMod p)) * X ^ k
  have hFdeg : F.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    rw [mem_Icc] at hk
    calc (C (((2 * k).choose k : ZMod p) / (k : ZMod p)) * X ^ k).natDegree
        ≤ (C _).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ ≤ n := by omega
  have hF0 : F.eval 0 = 0 := by
    simp only [F, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    apply sum_eq_zero; intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
  have hFcoeff : ∀ k ∈ Icc 1 n, F.coeff k = ((2 * k).choose k : ZMod p) / (k : ZMod p) := by
    intro k hk
    simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hnot; exact absurd hk hnot
  -- Compute X * ((1+X) * tildeP F)' = 2 * sum_{j=1}^{p-1} (-1)^{j-1} X^j
  set S : (ZMod p)[X] := ∑ m ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * X ^ m
  have hSdeg : S.natDegree < p := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨(Fact.out : p.Prime).pos, fun m hm => ?_⟩
    rw [mem_Icc] at hm
    calc (C _ * X ^ m).natDegree ≤ (C _).natDegree + (X ^ m).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + m := by simp
      _ < p := by omega
  have hS0 : S.eval 0 = 0 := by
    simp only [S, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    apply sum_eq_zero; intro m hm; rw [mem_Icc] at hm; rw [zero_pow (by omega), mul_zero]
  have hder : Polynomial.derivative ((1 + X) * tildeP p F) = Polynomial.derivative S := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : (ZMod p)[X]) ≠ 0)
    rw [zz0p (by omega) F]
    have hsum1 : ∑ k ∈ Icc 1 n, C ((k : ZMod p) * F.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k) =
        (1 - X) ^ (p - 1) - (1 + X) ^ (p - 1) := by
      have hterm : ∀ k ∈ Icc 1 n,
          C ((k : ZMod p) * F.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k) =
            C ((n.choose k : ZMod p)) * ((-4 * X) ^ k * ((1 + X) ^ 2) ^ (n - k)) := by
        intro k hk
        rw [mem_Icc] at hk
        have hk_ne : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        rw [hFcoeff k (mem_Icc.mpr hk), mul_div_cancel₀ _ hk_ne,
          zz0f (by omega) k hk.2]
        have hexp : p - 1 - 2 * k = 2 * (n - k) := by omega
        rw [hexp, pow_mul, mul_pow, map_mul, map_pow, map_neg, map_ofNat]
        ring
      rw [sum_congr rfl hterm]
      have hbin : ((-4 * X) + (1 + X) ^ 2 : (ZMod p)[X]) ^ n =
          ∑ k ∈ range (n + 1), C (n.choose k : ZMod p) * ((-4 * X) ^ k * ((1 + X) ^ 2) ^ (n - k)) := by
        rw [add_pow]
        apply sum_congr rfl
        intro k _
        rw [map_natCast]; ring
      have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, sum_insert (by simp)] at hbin
      simp only [Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, one_mul, Nat.sub_zero] at hbin
      have hlhs : ((-4 * X) + (1 + X) ^ 2 : (ZMod p)[X]) ^ n = (1 - X) ^ (p - 1) := by
        have : (-4 * X + (1 + X) ^ 2 : (ZMod p)[X]) = (1 - X) ^ 2 := by ring
        rw [this, ← pow_mul, h2n]
      have h0 : ((1 + X : (ZMod p)[X]) ^ 2) ^ n = (1 + X) ^ (p - 1) := by
        rw [← pow_mul, h2n]
      rw [hlhs, h0] at hbin
      linear_combination -hbin
    rw [hsum1]
    -- Compute (1 - X) * ((1 - X)^(p-1) - (1 + X)^(p-1)) = 2 * sum_{m=1}^{p-1} (-1)^{m-1} X^m
    have h1mX : (1 - X : (ZMod p)[X]) * (1 - X) ^ (p - 1) = 1 - X ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), sub_pow_char, one_pow]
    have h1pX : (1 + X : (ZMod p)[X]) ^ (p - 1) = ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j := by
      rw [add_comm, add_pow]
      have hlen : p - 1 + 1 = p := by omega
      rw [hlen]
      apply sum_congr rfl
      intro j hj
      have hj_le : j ≤ p - 1 := by have := mem_range.mp hj; omega
      have hch : ((p - 1).choose j : (ZMod p)[X]) = (-1 : (ZMod p)[X]) ^ j := by
        have := zz1l (p := p) j hj_le
        have hmap := congr_arg C this
        simpa using hmap
      rw [one_pow, mul_one, hch]; ring
    have hrhs : X * Polynomial.derivative S =
        ∑ m ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (m - 1)) * X ^ m := by
      simp only [S, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, mul_sum]
      apply sum_congr rfl
      intro m hm
      rw [mem_Icc] at hm
      have hm_ne : (m : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
      have hxm : (X : (ZMod p)[X]) * X ^ (m - 1) = X ^ m := by
        cases m with
        | zero => omega
        | succ m' => simp [pow_succ']
      calc X * (C (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (↑m * X ^ (m - 1)))
          = C (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p) * (m : ZMod p)) * (X * X ^ (m - 1)) := by
            rw [map_mul, map_natCast]; ring
        _ = C (2 * (-1 : ZMod p) ^ (m - 1)) * X ^ m := by rw [div_mul_cancel₀ _ hm_ne, hxm]
    rw [hrhs, mul_sub, h1mX, h1pX]
    -- Show (1 - X^p) - (1 - X) * sum_{j=0}^{p-1} (-X)^j = 2 * sum_{m=1}^{p-1} (-1)^{m-1} X^m
    have htel : (1 - X) * ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j =
        1 - X ^ p - ∑ m ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (m - 1)) * X ^ m := by
      have h1 : (1 - X) * ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j =
          (∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j) -
          (∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ (j + 1)) := by
        rw [sub_mul, one_mul, mul_sum]
        congr 1; apply sum_congr rfl; intro j _; rw [pow_succ']; ring
      rw [h1]
      have hs1 : ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j =
          1 + ∑ m ∈ Icc 1 (p - 1), (-1 : (ZMod p)[X]) ^ m * X ^ m := by
        rw [show range p = insert 0 (Icc 1 (p - 1)) by ext k; simp only [mem_range, mem_insert, mem_Icc]; omega,
          sum_insert (by simp)]; simp
      have hs2 : ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ (j + 1) =
          X ^ p + ∑ m ∈ Icc 1 (p - 1), (-1 : (ZMod p)[X]) ^ (m - 1) * X ^ m := by
        rw [show range p = insert (p - 1) (range (p - 1)) by ext k; simp only [mem_range, mem_insert]; omega,
          sum_insert (by simp)]
        have heven : Even (p - 1) := Nat.even_iff.mpr (by have := zz09 (by omega : 2 < p); omega)
        rw [heven.neg_one_pow, one_mul, show p - 1 + 1 = p by omega]
        congr 1
        refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
        · intro j _; simp
      rw [hs1, hs2]
      have hcomb : (∑ m ∈ Icc 1 (p - 1), (-1 : (ZMod p)[X]) ^ m * X ^ m) -
          (∑ m ∈ Icc 1 (p - 1), (-1 : (ZMod p)[X]) ^ (m - 1) * X ^ m) =
          -(∑ m ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (m - 1)) * X ^ m) := by
        rw [← sum_sub_distrib, ← sum_neg_distrib]
        apply sum_congr rfl; intro m hm
        rw [mem_Icc] at hm
        have hneg : (-1 : (ZMod p)[X]) ^ m = -((-1 : (ZMod p)[X]) ^ (m - 1)) := by
          cases m with | zero => omega | succ m' => simp [pow_succ]
        rw [hneg, map_mul, map_ofNat, map_pow, map_neg, map_one]; ring
      linear_combination hcomb
    rw [htel]
    ring
  have hdeg_lhs : ((1 + X) * tildeP p F).natDegree ≤ p := by
    calc ((1 + X) * tildeP p F).natDegree
        ≤ (1 + X : (ZMod p)[X]).natDegree + (tildeP p F).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + (p - 1) := Nat.add_le_add (by compute_degree!) (zz1b (by omega) F)
      _ = p := by omega
  have heval0 : ((1 + X) * tildeP p F).eval 0 = S.eval 0 := by
    simp [zz1j, hS0]
  have hpoly := zz0g hdeg_lhs hSdeg hder heval0
  -- Show coeff p = 0 by evaluating at X = -1
  have hc0 : ((1 + X) * tildeP p F).coeff p = 0 := by
    have hev := congr_arg (Polynomial.eval (-1 : ZMod p)) hpoly
    simp only [eval_mul, eval_add, eval_one, eval_X, add_neg_cancel, zero_mul, eval_C, eval_pow] at hev
    have hSm1 : S.eval (-1) = 0 := by
      simp only [S, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      have hterm : ∀ m ∈ Icc 1 (p - 1),
          2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p) * (-1 : ZMod p) ^ m =
            (-2 : ZMod p) * (m : ZMod p)⁻¹ := by
        intro m hm
        rw [mem_Icc] at hm
        have hpow : (-1 : ZMod p) ^ (m - 1) * (-1 : ZMod p) ^ m = -1 := by
          rw [← pow_add]
          have : Odd (m - 1 + m) := ⟨m - 1, by omega⟩
          exact this.neg_one_pow
        calc 2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p) * (-1 : ZMod p) ^ m
            = 2 * ((-1 : ZMod p) ^ (m - 1) * (-1 : ZMod p) ^ m) * (m : ZMod p)⁻¹ := by
              rw [div_eq_mul_inv]; ring
          _ = (-2 : ZMod p) * (m : ZMod p)⁻¹ := by rw [hpow]; ring
      rw [sum_congr rfl hterm, ← mul_sum, zz0s (by omega), mul_zero]
    have hp_odd : Odd p := Nat.odd_iff.mpr (zz09 (by omega))
    rw [hSm1, zero_add, hp_odd.neg_one_pow, mul_neg_one] at hev
    exact neg_eq_zero.mp hev.symm
  rw [hc0, map_zero, zero_mul, add_zero] at hpoly
  -- Evaluate hpoly at om p in OmegaRing p
  have hev := congr_arg (aeval (om p)) hpoly
  rw [map_mul, aeval_tildeP (by omega) F hFdeg hF0 (om p) (-om p) (zz18 p)] at hev
  rw [om_mul_neg_om_sq] at hev
  have hlhs : aeval (om p) (1 + X : (ZMod p)[X]) * ((1 + om p) ^ (p - 1) * aeval 1 F) =
      (1 + om p) ^ p * algebraMap (ZMod p) (OmegaRing p) (F.eval 1) := by
    simp only [map_add, map_one, aeval_X, aeval_one]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simp [Polynomial.eval_map]
  rw [hlhs] at hev
  have hrhs : aeval (om p) S = 0 := by
    simp only [S, map_sum, map_mul, map_pow, aeval_C, aeval_X]
    have hterm : ∀ m ∈ Icc 1 (p - 1),
        algebraMap (ZMod p) (OmegaRing p) (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) *
          (om p) ^ m =
          (-2 : OmegaRing p) *
            (algebraMap (ZMod p) (OmegaRing p) ((m : ZMod p)⁻¹) * (-om p) ^ m) := by
      intro m hm
      rw [mem_Icc] at hm
      rw [div_eq_mul_inv, map_mul, map_mul, map_pow, map_neg, map_one, map_ofNat]
      conv_rhs => rw [neg_pow]
      have hpow : (-1 : OmegaRing p) ^ (m - 1) = -((-1 : OmegaRing p) ^ m) := by
        cases m with
        | zero => omega
        | succ m' => simp [pow_succ]
      rw [hpow]; ring
    rw [sum_congr rfl hterm, ← mul_sum, L1_neg_om_eq_zero hp3, mul_zero]
  rw [hrhs] at hev
  -- (1 + om p)^p is a unit, so F.eval 1 = 0
  have hunit : (-om p) ^ p * (1 + om p) ^ p = 1 := by
    rw [← mul_pow, mul_comm, zz18, one_pow]
  have hF1 : algebraMap (ZMod p) (OmegaRing p) (F.eval 1) = 0 := by
    calc algebraMap (ZMod p) (OmegaRing p) (F.eval 1)
        = ((-om p) ^ p * (1 + om p) ^ p) * algebraMap (ZMod p) (OmegaRing p) (F.eval 1) := by
          rw [hunit, one_mul]
      _ = (-om p) ^ p * ((1 + om p) ^ p * algebraMap (ZMod p) (OmegaRing p) (F.eval 1)) := by ring
      _ = 0 := by rw [hev, mul_zero]
  have hF1' : F.eval 1 = 0 := zz0c (by simpa using hF1)
  simpa [F, eval_finsetSum] using hF1'

/-! ### Section 7: Exact rational polynomial integration helpers -/

noncomputable def polyIntQ (P : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ range (P.natDegree + 1), C (P.coeff i / ((i + 1 : ℕ) : ℚ)) * X ^ (i + 1)

lemma zz0t (P : ℚ[X]) : Polynomial.derivative (polyIntQ P) = P := by
  unfold polyIntQ
  rw [map_sum]
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  apply sum_congr rfl
  intro i _
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Nat.add_sub_cancel]
  rw [← mul_assoc, ← map_mul]
  have hi : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hi]

lemma zz0k (P : ℚ[X]) : (polyIntQ P).eval 0 = 0 := by
  unfold polyIntQ
  simp [eval_finsetSum]

lemma zz0b {A B : ℚ[X]}
    (hder : Polynomial.derivative A = Polynomial.derivative B)
    (h0 : A.eval 0 = B.eval 0) : A = B := by
  ext k
  cases k with
  | zero => simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  | succ k' =>
    have hc := congr_arg (fun P => P.coeff k') hder
    simp only [Polynomial.coeff_derivative] at hc
    have hk : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_right_cancel₀ (by exact_mod_cast hk) hc

lemma polyIntQ_add (P Q : ℚ[X]) : polyIntQ (P + Q) = polyIntQ P + polyIntQ Q := by
  apply zz0b
  · simp [zz0t]
  · simp [zz0k]

lemma polyIntQ_sub (P Q : ℚ[X]) : polyIntQ (P - Q) = polyIntQ P - polyIntQ Q := by
  apply zz0b
  · simp [zz0t]
  · simp [zz0k]

lemma zz0o (c : ℚ) (P : ℚ[X]) : polyIntQ (C c * P) = C c * polyIntQ P := by
  apply zz0b
  · simp [zz0t]
  · simp [zz0k]

lemma zz0y {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) :
    polyIntQ (∑ i ∈ s, f i) = ∑ i ∈ s, polyIntQ (f i) := by
  apply zz0b
  · simp [zz0t]
  · simp [zz0k, eval_finsetSum]

lemma zz19 (k : ℕ) : polyIntQ (X ^ k : ℚ[X]) = C (1 / ((k + 1 : ℕ) : ℚ)) * X ^ (k + 1) := by
  apply zz0b
  · simp only [zz0t, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Nat.add_sub_cancel]
    rw [← mul_assoc, ← map_mul]
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [one_div_mul_cancel hk, map_one, one_mul]
  · simp [zz0k]

lemma polyIntQ_comp_affine (P : ℚ[X]) (a b : ℚ) (ha : a ≠ 0) :
    (polyIntQ P).comp (C a * X + C b) - C ((polyIntQ P).eval b) =
      C a * polyIntQ (P.comp (C a * X + C b)) := by
  apply zz0b
  · simp only [Polynomial.derivative_sub, Polynomial.derivative_comp, Polynomial.derivative_C,
      Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      zz0t, zero_mul, zero_add, mul_one, add_zero, sub_zero]
  · simp [zz0k]

lemma zz0q (P : ℚ[X]) (a b x0 x1 : ℚ) (ha : a ≠ 0) :
    (polyIntQ P).eval (a * x1 + b) - (polyIntQ P).eval (a * x0 + b) =
      a * ((polyIntQ (P.comp (C a * X + C b))).eval x1 -
           (polyIntQ (P.comp (C a * X + C b))).eval x0) := by
  have h := polyIntQ_comp_affine P a b ha
  have h1 := congr_arg (Polynomial.eval x1) h
  have h0 := congr_arg (Polynomial.eval x0) h
  simp only [eval_sub, eval_comp, eval_add, eval_mul, eval_C, eval_X] at h1 h0
  linarith

/-! ### Section 8: Part 1 Proof -/

lemma zz0d (n : ℕ) (x : ℚ) :
    (∑ k ∈ Icc 1 n, (n.choose k : ℚ) * x ^ k / (k : ℚ)) =
      ∑ j ∈ Icc 1 n, ((1 + x) ^ j - 1) / (j : ℚ) := by
  set A : ℚ[X] := ∑ k ∈ Icc 1 n, C ((n.choose k : ℚ) / (k : ℚ)) * X ^ k
  set B : ℚ[X] := ∑ j ∈ Icc 1 n, C (1 / (j : ℚ)) * ((1 + X) ^ j - 1)
  have hAB : A = B := by
    apply zz0b
    · apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : ℚ[X]) ≠ 0)
      have hA : X * Polynomial.derivative A = (1 + X) ^ n - 1 := by
        simp only [A, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
          zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, mul_sum]
        have hterm : ∀ k ∈ Icc 1 n,
            X * (C ((n.choose k : ℚ) / (k : ℚ)) * (C (k : ℚ) * X ^ (k - 1))) =
              C (n.choose k : ℚ) * X ^ k := by
          intro k hk
          rw [mem_Icc] at hk
          have hkpos : 0 < k := hk.1
          have hk0 : (k : ℚ) ≠ 0 := by positivity
          have hxk : (X : ℚ[X]) * X ^ (k - 1) = X ^ k := by
            cases k with | zero => omega | succ k' => simp [pow_succ']
          calc X * (C ((n.choose k : ℚ) / (k : ℚ)) * (C (k : ℚ) * X ^ (k - 1)))
              = C ((n.choose k : ℚ) / (k : ℚ) * (k : ℚ)) * (X * X ^ (k - 1)) := by
                rw [map_mul]; ring
            _ = C (n.choose k : ℚ) * X ^ k := by rw [div_mul_cancel₀ _ hk0, hxk]
        rw [sum_congr rfl hterm]
        rw [add_comm, add_pow]
        have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
          ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hsplit, sum_insert (by simp)]
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
        have hcongr : ∑ k ∈ Icc 1 n, X ^ k * (n.choose k : ℚ[X]) =
            ∑ k ∈ Icc 1 n, C (n.choose k : ℚ) * X ^ k := by
          apply sum_congr rfl; intro k _; rw [map_natCast]; ring
        rw [hcongr]; ring
      have hB : X * Polynomial.derivative B = (1 + X) ^ n - 1 := by
        simp only [B, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
          zero_add, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
          Polynomial.derivative_one, Polynomial.derivative_X, zero_add, mul_one, sub_zero, mul_sum]
        have hterm : ∀ j ∈ Icc 1 n,
            X * (C (1 / (j : ℚ)) * (C (j : ℚ) * (1 + X) ^ (j - 1))) =
              ((1 + X) ^ j - (1 + X) ^ (j - 1)) := by
          intro j hj
          rw [mem_Icc] at hj
          have hjpos : 0 < j := hj.1
          have hj0 : (j : ℚ) ≠ 0 := by positivity
          have hpow : (1 + X : ℚ[X]) ^ j = (1 + X) ^ (j - 1) * (1 + X) := by
            cases j with | zero => omega | succ j' => simp [pow_succ]
          calc X * (C (1 / (j : ℚ)) * (C (j : ℚ) * (1 + X) ^ (j - 1)))
              = C (1 / (j : ℚ) * (j : ℚ)) * (X * (1 + X) ^ (j - 1)) := by
                rw [map_mul]; ring
            _ = X * (1 + X) ^ (j - 1) := by rw [one_div_mul_cancel hj0, map_one, one_mul]
            _ = (1 + X) ^ j - (1 + X) ^ (j - 1) := by rw [hpow]; ring
        rw [sum_congr rfl hterm]
        have htel : ∀ m, ∑ j ∈ Icc 1 m, ((1 + X : ℚ[X]) ^ j - (1 + X) ^ (j - 1)) = (1 + X) ^ m - 1 := by
          intro m
          induction m with
          | zero => simp
          | succ m' ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
            ring
        exact htel n
      rw [hA, hB]
    · simp only [A, B, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_add,
        eval_one]
      have hA0 : ∀ k ∈ Icc 1 n, (n.choose k : ℚ) / (k : ℚ) * (0 : ℚ) ^ k = 0 := by
        intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
      have hB0 : ∀ j ∈ Icc 1 n, 1 / (j : ℚ) * ((1 + 0 : ℚ) ^ j - 1) = 0 := by
        intro j _; simp
      rw [sum_eq_zero hA0, sum_eq_zero hB0]
  have hev := congr_arg (Polynomial.eval x) hAB
  simp only [A, B, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_add,
    eval_one] at hev
  convert hev using 2 with k
  · ring
  · ring

lemma zz1o (r : ℕ) :
    (∑ i ∈ range (r + 1), (r.choose i : ℚ) * 3 ^ i * (∑ j ∈ Icc 1 (r - i), (1 : ℚ) / (j : ℚ))) =
      4 ^ r * (∑ j ∈ Icc 1 r, (1 : ℚ) / (j : ℚ)) -
      4 ^ r * (∑ j ∈ Icc 1 r, ((3 / 4 : ℚ) ^ j) / (j : ℚ)) := by
  -- Use polyIntQ of (4^r - (3 + X)^r) / (1 - X) from 0 to 1
  have h1 : ∀ k ∈ range (r + 1),
      (∑ j ∈ Icc 1 k, (1 : ℚ) / (j : ℚ)) =
        (polyIntQ (∑ j ∈ range k, X ^ j)).eval 1 := by
    intro k _
    rw [zz0y, eval_finsetSum]
    refine sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
    · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
    · intro b hb; rw [mem_range] at hb; exact ⟨b + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [mem_Icc] at hj
      rw [zz19]
      have hj1 : j - 1 + 1 = j := by omega
      rw [hj1]
      simp
  -- Flip index i -> r - i
  have hflip : (∑ i ∈ range (r + 1), (r.choose i : ℚ) * 3 ^ i *
      (∑ j ∈ Icc 1 (r - i), (1 : ℚ) / (j : ℚ))) =
      ∑ k ∈ range (r + 1), (r.choose k : ℚ) * 3 ^ (r - k) *
        (∑ j ∈ Icc 1 k, (1 : ℚ) / (j : ℚ)) := by
    refine sum_bij (fun i _ => r - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_range] at hi ⊢; omega
    · intro a ha b hb hab; rw [mem_range] at ha hb; omega
    · intro b hb; rw [mem_range] at hb; exact ⟨r - b, mem_range.mpr (by omega), by omega⟩
    · intro i hi
      rw [mem_range] at hi
      rw [Nat.choose_symm (by omega), Nat.sub_sub_self (by omega)]
  rw [hflip]
  have hL : (∑ k ∈ range (r + 1), (r.choose k : ℚ) * 3 ^ (r - k) *
      (∑ j ∈ Icc 1 k, (1 : ℚ) / (j : ℚ))) =
      (polyIntQ (∑ k ∈ range (r + 1), C ((r.choose k : ℚ) * 3 ^ (r - k)) *
        (∑ j ∈ range k, X ^ j))).eval 1 := by
    rw [zz0y, eval_finsetSum]
    apply sum_congr rfl
    intro k hk
    rw [zz0o, eval_mul, eval_C, ← h1 k hk]
  rw [hL]
  -- Simplify the integrand polynomial: (1 - X) * P = 4^r - (3 + X)^r
  set P : ℚ[X] := ∑ k ∈ range (r + 1), C ((r.choose k : ℚ) * 3 ^ (r - k)) * (∑ j ∈ range k, X ^ j)
  set Q : ℚ[X] := ∑ j ∈ range r, C ((4 : ℚ) ^ (r - 1 - j)) * (3 + X) ^ j
  have hPQ : P = Q := by
    apply mul_left_cancel₀ (show (1 - X : ℚ[X]) ≠ 0 by
      intro h; have := congr_arg (Polynomial.eval 0) h; norm_num at this)
    have hP : (1 - X) * P = C ((4 : ℚ) ^ r) - (3 + X) ^ r := by
      rw [mul_sum]
      have hterm : ∀ k ∈ range (r + 1),
          (1 - X) * (C ((r.choose k : ℚ) * 3 ^ (r - k)) * ∑ j ∈ range k, X ^ j) =
            C ((r.choose k : ℚ) * 3 ^ (r - k)) * (1 - X ^ k) := by
        intro k _
        have hgeom : (1 - X : ℚ[X]) * ∑ j ∈ range k, X ^ j = 1 - X ^ k := by
          rw [mul_comm, geom_sum_mul_neg]
        calc (1 - X) * (C ((r.choose k : ℚ) * 3 ^ (r - k)) * ∑ j ∈ range k, X ^ j)
            = C ((r.choose k : ℚ) * 3 ^ (r - k)) * ((1 - X) * ∑ j ∈ range k, X ^ j) := by ring
          _ = C ((r.choose k : ℚ) * 3 ^ (r - k)) * (1 - X ^ k) := by rw [hgeom]
      rw [sum_congr rfl hterm]
      simp_rw [mul_sub, mul_one, sum_sub_distrib]
      have hs1 : ∑ k ∈ range (r + 1), C ((r.choose k : ℚ) * 3 ^ (r - k)) = C ((4 : ℚ) ^ r) := by
        rw [← map_sum]
        congr 1
        have h := add_pow (1 : ℚ) 3 r
        rw [show (1 : ℚ) + 3 = 4 by norm_num] at h
        rw [h]
        apply sum_congr rfl; intro k _; ring
      have hs2 : ∑ k ∈ range (r + 1), C ((r.choose k : ℚ) * 3 ^ (r - k)) * X ^ k = (3 + X) ^ r := by
        conv_rhs => rw [add_comm, add_pow]
        apply sum_congr rfl; intro k _
        simp only [map_mul, map_natCast, map_pow, map_ofNat]; ring
      rw [hs1, hs2]
    have hQ : (1 - X) * Q = C ((4 : ℚ) ^ r) - (3 + X) ^ r := by
      rw [mul_sum]
      have hterm : ∀ j ∈ range r,
          (1 - X) * (C ((4 : ℚ) ^ (r - 1 - j)) * (3 + X) ^ j) =
            C ((4 : ℚ) ^ (r - j)) * (3 + X) ^ j - C ((4 : ℚ) ^ (r - 1 - j)) * (3 + X) ^ (j + 1) := by
        intro j hj
        rw [mem_range] at hj
        have hexp : r - j = (r - 1 - j) + 1 := by omega
        rw [hexp, pow_succ, pow_succ, map_mul, map_ofNat]
        ring
      rw [sum_congr rfl hterm]
      -- Telescoping sum
      have htel : ∀ m ≤ r,
          ∑ j ∈ range m, (C ((4 : ℚ) ^ (r - j)) * (3 + X) ^ j -
            C ((4 : ℚ) ^ (r - 1 - j)) * (3 + X) ^ (j + 1)) =
            C ((4 : ℚ) ^ r) - C ((4 : ℚ) ^ (r - m)) * (3 + X) ^ m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m' ih =>
          intro hm
          rw [sum_range_succ, ih (by omega)]
          have : r - 1 - m' = r - (m' + 1) := by omega
          rw [this]; ring
      simpa using htel r (le_refl r)
    rw [hP, hQ]
  rw [hPQ]
  -- Evaluate (polyIntQ Q).eval 1
  have hQ_eval : (polyIntQ Q).eval 1 =
      ∑ j ∈ range r, (4 : ℚ) ^ (r - 1 - j) * ((4 : ℚ) ^ (j + 1) - 3 ^ (j + 1)) / ((j + 1 : ℕ) : ℚ) := by
    rw [zz0y, eval_finsetSum]
    apply sum_congr rfl
    intro j _
    rw [zz0o, eval_mul, eval_C]
    have hcomp := zz0q (X ^ j : ℚ[X]) 1 3 0 1 one_ne_zero
    simp only [one_mul, zero_add, zz19, eval_mul, eval_C, eval_pow, eval_X] at hcomp
    have hcomp_eq : (X ^ j : ℚ[X]).comp (C 1 * X + C 3) = (3 + X) ^ j := by
      simp only [Polynomial.pow_comp, Polynomial.X_comp, map_one, one_mul, map_ofNat]
      rw [add_comm]
    rw [hcomp_eq, zz0k, sub_zero] at hcomp
    rw [← hcomp]
    have h4 : (1 + 3 : ℚ) = 4 := by norm_num
    rw [h4]; ring
  rw [hQ_eval]
  -- Reindex j -> j + 1 in Icc 1 r
  have hreidx : (∑ j ∈ range r, (4 : ℚ) ^ (r - 1 - j) *
      ((4 : ℚ) ^ (j + 1) - 3 ^ (j + 1)) / ((j + 1 : ℕ) : ℚ)) =
      ∑ k ∈ Icc 1 r, (4 ^ r * (1 / (k : ℚ)) - 4 ^ r * ((3 / 4 : ℚ) ^ k / (k : ℚ))) := by
    refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
    · intro a _ b _ hab; omega
    · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [mem_range] at hj
      have hexp : (4 : ℚ) ^ (r - 1 - j) * (4 : ℚ) ^ (j + 1) = (4 : ℚ) ^ r := by
        rw [← pow_add]; congr 1; omega
      have hdiv : (4 : ℚ) ^ (r - 1 - j) = (4 : ℚ) ^ r / (4 : ℚ) ^ (j + 1) := by
        rw [eq_div_iff (by positivity)]; exact hexp
      rw [hdiv, div_pow]
      field_simp
  rw [hreidx, sum_sub_distrib, ← mul_sum, ← mul_sum]

lemma zz1g (a b : ℕ) :
    (polyIntQ (X ^ a * (1 - X) ^ b : ℚ[X])).eval 1 =
      1 / (((a + b + 1) * (a + b).choose b : ℕ) : ℚ) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Nat.choose_self, mul_one]
    have h := zz0q (X ^ b : ℚ[X]) (-1) 1 0 1 (by norm_num)
    have hcomp : (X ^ b : ℚ[X]).comp (C (-1) * X + C 1) = (1 - X) ^ b := by
      simp [sub_eq_add_neg, add_comm]
    rw [hcomp, zz0k, sub_zero, zz19] at h
    simp only [mul_one, mul_zero, zero_add, neg_add_cancel, eval_mul, eval_C, eval_pow, eval_X,
      zero_pow (by omega : b + 1 ≠ 0), mul_zero, one_pow, mul_one] at h
    linarith
  | succ a ih =>
    -- Integration by parts: d/dX (X^{a+1} (1-X)^{b+1}) = (a+1) X^a (1-X)^{b+1} - (b+1) X^{a+1} (1-X)^b
    have hder : Polynomial.derivative (X ^ (a + 1) * (1 - X) ^ (b + 1) : ℚ[X]) =
        C ((a + 1 : ℕ) : ℚ) * (X ^ a * (1 - X) ^ (b + 1)) -
        C ((b + 1 : ℕ) : ℚ) * (X ^ (a + 1) * (1 - X) ^ b) := by
      have hd1 : Polynomial.derivative (1 - X : ℚ[X]) = -1 := by simp
      simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
        mul_one, hd1, Nat.add_sub_cancel, map_natCast]
      ring
    have heq : X ^ (a + 1) * (1 - X) ^ (b + 1) =
        C ((a + 1 : ℕ) : ℚ) * polyIntQ (X ^ a * (1 - X) ^ (b + 1)) -
        C ((b + 1 : ℕ) : ℚ) * polyIntQ (X ^ (a + 1) * (1 - X) ^ b) := by
      apply zz0b
      · rw [hder]; simp [zz0t]
      · simp [zz0k]
    have hev := congr_arg (Polynomial.eval 1) heq
    simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one, sub_self,
      zero_pow (by omega : b + 1 ≠ 0), mul_zero, eval_C] at hev
    rw [ih (b + 1)] at hev
    have hch : (b + 1) * (a + (b + 1)).choose (b + 1) = (a + 1) * (a + 1 + b).choose b := by
      have h2 : a + 1 + b = a + b + 1 := by omega
      have h3 : a + (b + 1) = a + b + 1 := by omega
      rw [h2, h3]
      have h4 := Nat.choose_succ_right_eq (a + b + 1) b
      have h5 : a + b + 1 - b = a + 1 := by omega
      rw [h5] at h4
      linarith
    have hb1_ne : ((b + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hden1 : (((a + (b + 1) + 1) * (a + (b + 1)).choose (b + 1) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega)
        (Nat.ne_of_gt (Nat.choose_pos (by omega))))
    have hden2 : (((a + 1 + b + 1) * (a + 1 + b).choose b : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega)
        (Nat.ne_of_gt (Nat.choose_pos (by omega))))
    have hch_q : ((a + 1 : ℕ) : ℚ) * (((a + 1 + b + 1) * (a + 1 + b).choose b : ℕ) : ℚ) =
        ((b + 1 : ℕ) : ℚ) * (((a + (b + 1) + 1) * (a + (b + 1)).choose (b + 1) : ℕ) : ℚ) := by
      have : (a + 1) * ((a + 1 + b + 1) * (a + 1 + b).choose b) =
          (b + 1) * ((a + (b + 1) + 1) * (a + (b + 1)).choose (b + 1)) := by
        have hsum : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
        rw [hsum]
        calc (a + 1) * ((a + (b + 1) + 1) * (a + 1 + b).choose b)
            = (a + (b + 1) + 1) * ((a + 1) * (a + 1 + b).choose b) := by ring
          _ = (a + (b + 1) + 1) * ((b + 1) * (a + (b + 1)).choose (b + 1)) := by rw [← hch]
          _ = (b + 1) * ((a + (b + 1) + 1) * (a + (b + 1)).choose (b + 1)) := by ring
      exact_mod_cast this
    have hev' : ((b + 1 : ℕ) : ℚ) * (polyIntQ (X ^ (a + 1) * (1 - X) ^ b)).eval 1 =
        ((a + 1 : ℕ) : ℚ) / (((a + (b + 1) + 1) * (a + (b + 1)).choose (b + 1) : ℕ) : ℚ) := by
      rw [mul_one_div] at hev
      linarith
    apply mul_left_cancel₀ hb1_ne
    rw [hev', mul_one_div, div_eq_div_iff hden1 hden2]
    exact hch_q

lemma zz14 (m : ℕ) :
    let r := 2 * m
    (∑ i ∈ range (r + 1), (r.choose i : ℚ) * 3 ^ i * (∑ j ∈ Icc 1 (r - i), (1 : ℚ) / (j : ℚ))) +
    (∑ s ∈ Icc 1 m, ((-1 : ℚ) ^ s * 3 ^ (r + s)) / ((s * (r + s).choose r : ℕ) : ℚ)) -
    4 ^ r * (∑ j ∈ Icc 1 r, (1 : ℚ) / (j : ℚ)) =
      -(4 : ℚ) ^ r *
        ((polyIntQ (∑ k ∈ Icc 1 (3 * m),
          C (-(((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k)) * X ^ (k - 1))).eval 1 -
         (polyIntQ (∑ k ∈ Icc 1 (3 * m),
          C (-(((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k)) * X ^ (k - 1))).eval (1 / 4)) := by
  intro r
  -- Rewrite LHS using zz1o:
  -- LHS = -4^r * sum_{j=1}^r (3/4)^j / j + sum_{s=1}^m (-1)^s 3^{r+s} / (s C(r+s, r))
  rw [zz1o r]
  have hlhs_simp : (4 : ℚ) ^ r * (∑ j ∈ Icc 1 r, (1 : ℚ) / (j : ℚ)) -
      4 ^ r * (∑ j ∈ Icc 1 r, ((3 / 4 : ℚ) ^ j) / (j : ℚ)) +
      (∑ s ∈ Icc 1 m, ((-1 : ℚ) ^ s * 3 ^ (r + s)) / ((s * (r + s).choose r : ℕ) : ℚ)) -
      4 ^ r * (∑ j ∈ Icc 1 r, (1 : ℚ) / (j : ℚ)) =
      -(4 : ℚ) ^ r * (∑ j ∈ Icc 1 r, ((3 / 4 : ℚ) ^ j) / (j : ℚ)) +
      3 ^ r * (∑ s ∈ Icc 1 m, (-3 : ℚ) ^ s / ((s * (r + s).choose r : ℕ) : ℚ)) := by
    have h3s : (3 : ℚ) ^ r * (∑ s ∈ Icc 1 m, (-3 : ℚ) ^ s / ((s * (r + s).choose r : ℕ) : ℚ)) =
        ∑ s ∈ Icc 1 m, ((-1 : ℚ) ^ s * 3 ^ (r + s)) / ((s * (r + s).choose r : ℕ) : ℚ) := by
      rw [mul_sum]
      apply sum_congr rfl; intro s _
      rw [pow_add, show (-3 : ℚ) = (-1) * 3 by norm_num, mul_pow]; ring
    rw [h3s]; ring
  rw [hlhs_simp]
  set Bpoly : ℚ[X] := (1 - X) ^ r * ∑ s ∈ Icc 1 m, C ((-3 : ℚ) ^ s) * X ^ (s - 1)
  have hBsum : (∑ s ∈ Icc 1 m, (-3 : ℚ) ^ s / ((s * (r + s).choose r : ℕ) : ℚ)) =
      (polyIntQ Bpoly).eval 1 := by
    have hBexp : Bpoly = ∑ s ∈ Icc 1 m, C ((-3 : ℚ) ^ s) * (X ^ (s - 1) * (1 - X) ^ r) := by
      dsimp only [Bpoly]; rw [mul_sum]; apply sum_congr rfl; intro s _; ring
    rw [hBexp, zz0y, eval_finsetSum]
    apply sum_congr rfl
    intro s hs
    rw [mem_Icc] at hs
    rw [zz0o, eval_mul, eval_C, zz1g (s - 1) r]
    have h1 : s - 1 + r + 1 = r + s := by omega
    have h2 : s - 1 + r = r + s - 1 := by omega
    have hch : (r + s) * (r + s - 1).choose r = s * (r + s).choose r := by
      have hsym1 : (r + s - 1).choose r = (r + s - 1).choose (s - 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      have hsym2 : (r + s).choose r = (r + s).choose s :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hsym1, hsym2]
      have hmul := Nat.add_one_mul_choose_eq (r + s - 1) (s - 1)
      have hp1 : r + s - 1 + 1 = r + s := by omega
      have hs1 : s - 1 + 1 = s := by omega
      rw [hp1, hs1] at hmul
      linarith
    rw [h1, h2, hch]; ring
  rw [hBsum]
  -- Also express sum_{j=1}^r (3/4)^j / j via polyIntQ of sum_{j=0}^{r-1} X^j at 3/4
  -- Now compare using the affine substitution t = (4/3)*(1 - w), i.e. w = 1 - (3/4)*t!
  -- Define Rpoly(w) = sum_{k=1}^{3m} C(-((1-X)^r*(1-4X)^m).coeff k) * X^{k-1}
  set Rpoly : ℚ[X] := ∑ k ∈ Icc 1 (3 * m),
    C (-(((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k)) * X ^ (k - 1)
  have hXR : X * Rpoly = 1 - (1 - X) ^ r * (1 - 4 * X) ^ m := by
    set G : ℚ[X] := (1 - X) ^ r * (1 - 4 * X) ^ m
    have hGdeg : G.natDegree ≤ 3 * m := by
      calc G.natDegree ≤ ((1 - X : ℚ[X]) ^ r).natDegree + ((1 - 4 * X : ℚ[X]) ^ m).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ r * (1 - X : ℚ[X]).natDegree + m * (1 - 4 * X : ℚ[X]).natDegree :=
            Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
        _ ≤ r * 1 + m * 1 := by
            apply Nat.add_le_add
            · exact Nat.mul_le_mul_left _ (by compute_degree!)
            · exact Nat.mul_le_mul_left _ (by compute_degree!)
        _ = 3 * m := by omega
    have hG0 : G.coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simp [G]
    rw [mul_sum]
    have hterm : ∀ k ∈ Icc 1 (3 * m), X * (C (-(G.coeff k)) * X ^ (k - 1)) = -(C (G.coeff k) * X ^ k) := by
      intro k hk
      rw [mem_Icc] at hk
      have hxk : (X : ℚ[X]) * X ^ (k - 1) = X ^ k := by
        cases k with | zero => omega | succ k' => simp [pow_succ']
      rw [map_neg]; calc X * (-C (G.coeff k) * X ^ (k - 1)) = -(C (G.coeff k) * (X * X ^ (k - 1))) := by ring
        _ = -(C (G.coeff k) * X ^ k) := by rw [hxk]
    rw [sum_congr rfl hterm, sum_neg_distrib]
    have hGsum : G = 1 + ∑ k ∈ Icc 1 (3 * m), C (G.coeff k) * X ^ k := by
      conv_lhs => rw [G.as_sum_range_C_mul_X_pow]
      have hsplit : range (G.natDegree + 1) = insert 0 (Icc 1 G.natDegree) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, sum_insert (by simp), hG0, map_one, pow_zero, mul_one]
      congr 1
      apply sum_subset (Icc_subset_Icc_right hGdeg)
      intro k hk hnot
      rw [mem_Icc] at hk hnot
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
    linear_combination hGsum
  have hsubst := zz0q Rpoly (3 / 4) (1 / 4) 0 1 (by norm_num)
  have h1 : (3 / 4 : ℚ) * 1 + 1 / 4 = 1 := by norm_num
  have h0 : (3 / 4 : ℚ) * 0 + 1 / 4 = 1 / 4 := by norm_num
  rw [h1, h0, zz0k, sub_zero] at hsubst
  rw [hsubst]
  have hpoly_id : C ((4 : ℚ) ^ r * (3 / 4)) * Rpoly.comp (C (3 / 4) * X + C (1 / 4)) =
      C ((4 : ℚ) ^ r * (3 / 4)) * (∑ j ∈ range r, (C (3 / 4) * (1 - X)) ^ j) -
        C ((3 : ℚ) ^ r) * Bpoly := by
    apply mul_left_cancel₀ (show (1 + 3 * X : ℚ[X]) ≠ 0 by
      intro h; have := congr_arg (Polynomial.eval 0) h; norm_num at this)
    have hcompXR := congr_arg (fun P => P.comp (C (3 / 4) * X + C (1 / 4))) hXR
    simp only [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.pow_comp, Polynomial.ofNat_comp] at hcompXR
    have h1w : (1 - (C (3 / 4 : ℚ) * X + C (1 / 4))) = C (3 / 4) * (1 - X) := by
      have : C (3 / 4 : ℚ) + C (1 / 4 : ℚ) = 1 := by rw [← map_add]; norm_num
      linear_combination -this
    have h14w : (1 - ((4 : ℕ) : ℚ[X]) * (C (3 / 4 : ℚ) * X + C (1 / 4))) = C (-3) * X := by
      have h43 : ((4 : ℕ) : ℚ[X]) * C (3 / 4) = 3 := by
        rw [← map_natCast C 4, ← map_mul, show ((4 : ℕ) : ℚ) * (3 / 4) = 3 by norm_num, map_ofNat]
      have h41 : ((4 : ℕ) : ℚ[X]) * C (1 / 4) = 1 := by
        rw [← map_natCast C 4, ← map_mul, show ((4 : ℕ) : ℚ) * (1 / 4) = 1 by norm_num, map_one]
      rw [map_neg, map_ofNat]
      linear_combination -h43 * X - h41
    rw [h1w, h14w] at hcompXR
    have h1p3X : (1 + 3 * X : ℚ[X]) = C 4 * (C (3 / 4) * X + C (1 / 4)) := by
      have h43 : C (4 : ℚ) * C (3 / 4) = 3 := by
        rw [← map_mul, show (4 : ℚ) * (3 / 4) = 3 by norm_num, map_ofNat]
      have h41 : C (4 : ℚ) * C (1 / 4) = 1 := by
        rw [← map_mul, show (4 : ℚ) * (1 / 4) = 1 by norm_num, map_one]
      linear_combination -h43 * X - h41
    have hLHS : (1 + 3 * X) * (C ((4 : ℚ) ^ r * (3 / 4)) * Rpoly.comp (C (3 / 4) * X + C (1 / 4))) =
        C 3 * (C ((4 : ℚ) ^ r) - C ((3 : ℚ) ^ r) * (1 - X) ^ r * (C (-3) * X) ^ m) := by
      calc (1 + 3 * X) * (C ((4 : ℚ) ^ r * (3 / 4)) * Rpoly.comp (C (3 / 4) * X + C (1 / 4)))
          = C ((4 : ℚ) ^ r * (3 / 4)) * C 4 *
              ((C (3 / 4) * X + C (1 / 4)) * Rpoly.comp (C (3 / 4) * X + C (1 / 4))) := by
            rw [h1p3X]; ring
        _ = C ((4 : ℚ) ^ r * 3) * (1 - (C (3 / 4) * (1 - X)) ^ r * (C (-3) * X) ^ m) := by
            rw [hcompXR, ← map_mul]
            congr 1; ring
        _ = C 3 * (C ((4 : ℚ) ^ r) - C ((3 : ℚ) ^ r) * (1 - X) ^ r * (C (-3) * X) ^ m) := by
            rw [mul_pow, ← map_pow]
            have h43r : C ((4 : ℚ) ^ r * 3) * C ((3 / 4 : ℚ) ^ r) = C 3 * C ((3 : ℚ) ^ r) := by
              rw [← map_mul, ← map_mul]; congr 1; rw [div_pow]; field_simp
            have h43' : C ((4 : ℚ) ^ r * 3) = C 3 * C ((4 : ℚ) ^ r) := by
              rw [← map_mul]; ring_nf
            rw [mul_sub, mul_one, h43']
            have : C 3 * C ((4 : ℚ) ^ r) * (C ((3 / 4 : ℚ) ^ r) * (1 - X) ^ r * (C (-3) * X) ^ m) =
                C 3 * (C ((3 : ℚ) ^ r) * (1 - X) ^ r * (C (-3) * X) ^ m) := by
              have h4r : C ((4 : ℚ) ^ r) * C ((3 / 4 : ℚ) ^ r) = C ((3 : ℚ) ^ r) := by
                rw [← map_mul]; congr 1; rw [div_pow]; field_simp
              linear_combination C 3 * (1 - X) ^ r * (C (-3) * X) ^ m * h4r
            rw [this]; ring
    have hgeom1 : (1 + 3 * X) * (C ((4 : ℚ) ^ r * (3 / 4)) *
        ∑ j ∈ range r, (C (3 / 4) * (1 - X)) ^ j) =
        C 3 * (C ((4 : ℚ) ^ r) - C ((3 : ℚ) ^ r) * (1 - X) ^ r) := by
      have hfactor : (1 - C (3 / 4 : ℚ) * (1 - X)) = C (1 / 4) * (1 + 3 * X) := by
        have h1 : C (1 / 4 : ℚ) + C (3 / 4 : ℚ) = 1 := by rw [← map_add]; norm_num
        have h2 : C (1 / 4 : ℚ) * 3 = C (3 / 4 : ℚ) := by
          rw [← map_ofNat C 3, ← map_mul]; norm_num
        linear_combination -h1 - h2 * X
      have hg : (1 - C (3 / 4 : ℚ) * (1 - X)) * ∑ j ∈ range r, (C (3 / 4) * (1 - X)) ^ j =
          1 - (C (3 / 4) * (1 - X)) ^ r := by
        rw [mul_comm, geom_sum_mul_neg]
      rw [hfactor] at hg
      calc (1 + 3 * X) * (C ((4 : ℚ) ^ r * (3 / 4)) * ∑ j ∈ range r, (C (3 / 4) * (1 - X)) ^ j)
          = C ((4 : ℚ) ^ r * 3) * (C (1 / 4) * (1 + 3 * X) *
              ∑ j ∈ range r, (C (3 / 4) * (1 - X)) ^ j) := by
            have : C ((4 : ℚ) ^ r * 3) * C (1 / 4 : ℚ) = C ((4 : ℚ) ^ r * (3 / 4)) := by
              rw [← map_mul]; congr 1; ring
            rw [← this]; ring
        _ = C ((4 : ℚ) ^ r * 3) * (1 - (C (3 / 4) * (1 - X)) ^ r) := by rw [hg]
        _ = C 3 * (C ((4 : ℚ) ^ r) - C ((3 : ℚ) ^ r) * (1 - X) ^ r) := by
            rw [mul_pow, ← map_pow, mul_sub, mul_one]
            have h43' : C ((4 : ℚ) ^ r * 3) = C 3 * C ((4 : ℚ) ^ r) := by
              rw [← map_mul]; ring_nf
            have h4r : C ((4 : ℚ) ^ r) * C ((3 / 4 : ℚ) ^ r) = C ((3 : ℚ) ^ r) := by
              rw [← map_mul]; congr 1; rw [div_pow]; field_simp
            rw [h43']
            linear_combination -C 3 * (1 - X) ^ r * h4r
    have hgeom2 : (1 + 3 * X) * (C ((3 : ℚ) ^ r) * Bpoly) =
        C (-3) * C ((3 : ℚ) ^ r) * (1 - X) ^ r * (1 - (C (-3) * X) ^ m) := by
      have hg : (1 + 3 * X) * ∑ s ∈ Icc 1 m, C ((-3 : ℚ) ^ s) * X ^ (s - 1) =
          C (-3) * (1 - (C (-3) * X) ^ m) := by
        have hre : ∑ s ∈ Icc 1 m, C ((-3 : ℚ) ^ s) * X ^ (s - 1) =
            C (-3) * ∑ j ∈ range m, (C (-3) * X) ^ j := by
          rw [mul_sum]
          refine sum_bij (fun s _ => s - 1) ?_ ?_ ?_ ?_
          · intro s hs; rw [mem_Icc] at hs; rw [mem_range]; omega
          · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
          · intro b hb; rw [mem_range] at hb; exact ⟨b + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro s hs
            rw [mem_Icc] at hs
            rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, ← pow_succ', Nat.sub_add_cancel hs.1]
        rw [hre]
        have h1m : (1 - C (-3 : ℚ) * X) = 1 + 3 * X := by
          rw [map_neg, map_ofNat]; ring
        have hgs : (1 - C (-3 : ℚ) * X) * ∑ j ∈ range m, (C (-3) * X) ^ j =
            1 - (C (-3) * X) ^ m := by
          rw [mul_comm, geom_sum_mul_neg]
        rw [h1m] at hgs
        calc (1 + 3 * X : ℚ[X]) * (C (-3 : ℚ) * ∑ j ∈ range m, (C (-3 : ℚ) * X) ^ j)
            = C (-3 : ℚ) * ((1 + 3 * X : ℚ[X]) * ∑ j ∈ range m, (C (-3 : ℚ) * X) ^ j) := by ring
          _ = C (-3 : ℚ) * (1 - (C (-3 : ℚ) * X) ^ m) := by rw [hgs]
      calc (1 + 3 * X : ℚ[X]) * (C ((3 : ℚ) ^ r) * Bpoly)
          = C ((3 : ℚ) ^ r) * (1 - X) ^ r *
              ((1 + 3 * X : ℚ[X]) * ∑ s ∈ Icc 1 m, C ((-3 : ℚ) ^ s) * X ^ (s - 1)) := by
            dsimp [Bpoly]; ring
        _ = C (-3 : ℚ) * C ((3 : ℚ) ^ r) * (1 - X) ^ r * (1 - (C (-3 : ℚ) * X) ^ m) := by rw [hg]; ring
    rw [hLHS]
    conv_rhs => rw [mul_sub, hgeom1, hgeom2]
    rw [map_neg]
    ring
  -- Integrate both sides of hpoly_id from 0 to 1
  have hint := congr_arg (fun P => (polyIntQ P).eval 1) hpoly_id
  simp only [zz0o, polyIntQ_sub, eval_mul, eval_sub, eval_C] at hint
  -- Compute (polyIntQ (sum_{j=0}^{r-1} (C(3/4)*(1-X))^j)).eval 1 = (4/3) * sum_{j=1}^r (3/4)^j / j
  have hlog : (4 : ℚ) ^ r * (3 / 4) *
      (polyIntQ (∑ j ∈ range r, (C (3 / 4) * (1 - X)) ^ j)).eval 1 =
      (4 : ℚ) ^ r * (∑ j ∈ Icc 1 r, ((3 / 4 : ℚ) ^ j) / (j : ℚ)) := by
    rw [zz0y, eval_finsetSum]
    have hterm : ∀ j ∈ range r,
        (polyIntQ ((C (3 / 4 : ℚ) * (1 - X)) ^ j)).eval 1 =
          (4 / 3 : ℚ) * ((3 / 4 : ℚ) ^ (j + 1) / ((j + 1 : ℕ) : ℚ)) := by
      intro j _
      have hc := zz0q (X ^ j : ℚ[X]) (-3 / 4) (3 / 4) 0 1 (by norm_num)
      have hcomp : (X ^ j : ℚ[X]).comp (C (-3 / 4 : ℚ) * X + C (3 / 4)) =
          (C (3 / 4) * (1 - X)) ^ j := by
        simp only [Polynomial.pow_comp, Polynomial.X_comp]
        congr 1
        rw [show (-3 / 4 : ℚ) = -(3 / 4) by norm_num, map_neg]
        ring
      rw [hcomp, zz0k, sub_zero, zz19] at hc
      simp only [mul_one, mul_zero, zero_add, eval_mul, eval_C, eval_pow, eval_X] at hc
      have hz : (-3 / 4 : ℚ) + 3 / 4 = 0 := by norm_num
      rw [hz, zero_pow (by omega : j + 1 ≠ 0), mul_zero] at hc
      have hdiv : 1 / ((j + 1 : ℕ) : ℚ) * (3 / 4 : ℚ) ^ (j + 1) =
          (3 / 4 : ℚ) ^ (j + 1) / ((j + 1 : ℕ) : ℚ) := by ring
      rw [hdiv] at hc
      linarith
    rw [sum_congr rfl hterm, ← mul_sum]
    have hre : (∑ j ∈ range r, (3 / 4 : ℚ) ^ (j + 1) / ((j + 1 : ℕ) : ℚ)) =
        ∑ k ∈ Icc 1 r, (3 / 4 : ℚ) ^ k / (k : ℚ) := by
      refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hre]; ring
  rw [hlog] at hint
  linarith

lemma H_3m_add_H_2m_sub_H_m {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 1) :
    let m := (p - 1) / 6
    (∑ j ∈ Icc 1 (3 * m), (j : ZMod p)⁻¹) +
    (∑ j ∈ Icc 1 (2 * m), (j : ZMod p)⁻¹) -
    (∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹) = 0 := by
  intro m
  have hp3 := zz11 h3
  have hp : p = 6 * m + 1 := by
    have hodd := zz09 (p := p) (by omega)
    omega
  have h2ne := zz0m (p := p) (by omega)
  have h3ne := zz0n hp3
  -- Split Icc 1 (3m) by j mod 3: 3k, 3k+1, 3k+2
  have hsplit : ∑ j ∈ Icc 1 (3 * m), (j : ZMod p)⁻¹ =
      (∑ k ∈ Icc 1 m, ((3 * k : ℕ) : ZMod p)⁻¹) +
      (∑ k ∈ range m, ((3 * k + 1 : ℕ) : ZMod p)⁻¹) +
      (∑ k ∈ range m, ((3 * k + 2 : ℕ) : ZMod p)⁻¹) := by
    have h1 : ∑ k ∈ range m, (((3 * k + 1 : ℕ) : ZMod p)⁻¹ + ((3 * k + 2 : ℕ) : ZMod p)⁻¹ +
        ((3 * (k + 1) : ℕ) : ZMod p)⁻¹) = ∑ j ∈ Icc 1 (3 * m), (j : ZMod p)⁻¹ := by
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [sum_range_succ, ih]
        have hIcc : Icc 1 (3 * (m' + 1)) =
            insert (3 * m' + 3) (insert (3 * m' + 2) (insert (3 * m' + 1) (Icc 1 (3 * m')))) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        rw [hIcc, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp)]
        ring
    rw [← h1, sum_add_distrib, sum_add_distrib]
    have hshift : ∑ k ∈ range m, ((3 * (k + 1) : ℕ) : ZMod p)⁻¹ =
        ∑ k ∈ Icc 1 m, ((3 * k : ℕ) : ZMod p)⁻¹ := by
      refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hshift]; ring
  have hpiece0 : ∑ k ∈ Icc 1 m, ((3 * k : ℕ) : ZMod p)⁻¹ =
      (3 : ZMod p)⁻¹ * ∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹ := by
    rw [mul_sum]; apply sum_congr rfl; intro k _; push_cast; rw [mul_inv]
  have hpiece1 : ∑ k ∈ range m, ((3 * k + 1 : ℕ) : ZMod p)⁻¹ =
      -(3 : ZMod p)⁻¹ * ((∑ j ∈ Icc 1 (2 * m), (j : ZMod p)⁻¹) -
        (∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹)) := by
    have hbij : ∑ k ∈ range m, ((3 * k + 1 : ℕ) : ZMod p)⁻¹ =
        -(3 : ZMod p)⁻¹ * ∑ j ∈ Icc (m + 1) (2 * m), (j : ZMod p)⁻¹ := by
      rw [mul_sum]
      refine sum_bij (fun k _ => 2 * m - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
      · intro a ha b hb hab; rw [mem_range] at ha hb; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨2 * m - b, mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [mem_range] at hk
        have hrel : ((3 * k + 1 : ℕ) : ZMod p) = -(3 : ZMod p) * ((2 * m - k : ℕ) : ZMod p) := by
          have : 3 * k + 1 + 3 * (2 * m - k) = p := by omega
          have hz : ((3 * k + 1 + 3 * (2 * m - k) : ℕ) : ZMod p) = 0 := by
            rw [this, ZMod.natCast_self]
          push_cast at hz ⊢
          linear_combination hz
        rw [hrel, mul_inv, inv_neg]
    rw [hbij]
    have hIcc : Icc 1 (2 * m) = Icc 1 m ∪ Icc (m + 1) (2 * m) := by
      ext j; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 m) (Icc (m + 1) (2 * m)) := by
      rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
    rw [hIcc, sum_union hdisj]; ring
  have hpiece2 : ∑ k ∈ range m, ((3 * k + 2 : ℕ) : ZMod p)⁻¹ =
      -(2 : ZMod p) * (3 : ZMod p)⁻¹ *
        ((∑ j ∈ Icc 1 (2 * m), (j : ZMod p)⁻¹) -
         (2 : ZMod p)⁻¹ * (∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹)) := by
    have hodd : ∑ k ∈ range m, ((3 * k + 2 : ℕ) : ZMod p)⁻¹ =
        -(2 : ZMod p) * (3 : ZMod p)⁻¹ * ∑ k ∈ range m, ((2 * k + 1 : ℕ) : ZMod p)⁻¹ := by
      rw [mul_sum]
      refine sum_bij (fun k _ => m - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk ⊢; omega
      · intro a ha b hb hab; rw [mem_range] at ha hb; omega
      · intro b hb; rw [mem_range] at hb; exact ⟨m - 1 - b, mem_range.mpr (by omega), by omega⟩
      · intro k hk
        rw [mem_range] at hk
        have hrel : (2 : ZMod p) * ((3 * k + 2 : ℕ) : ZMod p) =
            -(3 : ZMod p) * ((2 * (m - 1 - k) + 1 : ℕ) : ZMod p) := by
          have : 2 * (3 * k + 2) + 3 * (2 * (m - 1 - k) + 1) = p := by omega
          have hz : ((2 * (3 * k + 2) + 3 * (2 * (m - 1 - k) + 1) : ℕ) : ZMod p) = 0 := by
            rw [this, ZMod.natCast_self]
          push_cast at hz ⊢
          linear_combination hz
        have hdiv : ((3 * k + 2 : ℕ) : ZMod p) =
            -(3 : ZMod p) * (2 : ZMod p)⁻¹ * ((2 * (m - 1 - k) + 1 : ℕ) : ZMod p) := by
          apply mul_left_cancel₀ h2ne
          rw [hrel]; field_simp [h2ne]
        rw [hdiv, mul_inv, mul_inv, inv_neg, inv_inv]; ring
    rw [hodd]
    have hevodd : ∑ j ∈ Icc 1 (2 * m), (j : ZMod p)⁻¹ =
        (∑ k ∈ range m, ((2 * k + 1 : ℕ) : ZMod p)⁻¹) +
        (2 : ZMod p)⁻¹ * (∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹) := by
      have h1 : ∑ k ∈ range m, (((2 * k + 1 : ℕ) : ZMod p)⁻¹ + ((2 * (k + 1) : ℕ) : ZMod p)⁻¹) =
          ∑ j ∈ Icc 1 (2 * m), (j : ZMod p)⁻¹ := by
        induction m with
        | zero => simp
        | succ m' ih =>
          rw [sum_range_succ, ih]
          have hIcc : Icc 1 (2 * (m' + 1)) =
              insert (2 * m' + 2) (insert (2 * m' + 1) (Icc 1 (2 * m'))) := by
            ext j; simp only [mem_Icc, mem_insert]; omega
          rw [hIcc, sum_insert (by simp), sum_insert (by simp)]
          ring
      rw [← h1, sum_add_distrib]
      congr 1
      rw [mul_sum]
      refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
      · intro a _ b _ hab; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
      · intro k _; push_cast; rw [mul_inv]
    rw [hevodd]; ring
  rw [hsplit, hpiece0, hpiece1, hpiece2]
  field_simp [h2ne, h3ne]
  ring

noncomputable def homog {p : ℕ} (A : (ZMod p)[X]) (d : ℕ) (u v : (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ k ∈ range (d + 1), C (A.coeff k) * u ^ k * v ^ (d - k)

lemma homog_sub {p : ℕ} (A B : (ZMod p)[X]) (d : ℕ) (u v : (ZMod p)[X]) :
    homog (A - B) d u v = homog A d u v - homog B d u v := by
  simp only [homog, coeff_sub, map_sub, sub_mul, sum_sub_distrib]

lemma homog_mul {p : ℕ} (A B : (ZMod p)[X]) (dA dB : ℕ)
    (hA : A.natDegree ≤ dA) (hB : B.natDegree ≤ dB) (u v : (ZMod p)[X]) :
    homog (A * B) (dA + dB) u v = homog A dA u v * homog B dB u v := by
  simp only [homog, sum_mul, mul_sum]
  simp_rw [Polynomial.coeff_mul, map_sum, sum_mul]
  rw [Finset.sum_sigma']
  have h2 : ∑ j ∈ range (dB + 1), ∑ i ∈ range (dA + 1),
      C (A.coeff i) * u ^ i * v ^ (dA - i) * (C (B.coeff j) * u ^ j * v ^ (dB - j)) =
      ∑ ij ∈ range (dA + 1) ×ˢ range (dB + 1),
        C (A.coeff ij.1 * B.coeff ij.2) * u ^ (ij.1 + ij.2) * v ^ (dA + dB - (ij.1 + ij.2)) := by
    rw [Finset.sum_comm, Finset.sum_product]
    apply sum_congr rfl; intro i hi
    apply sum_congr rfl; intro j hj
    rw [mem_range] at hi hj
    rw [map_mul, pow_add]
    have hexp : (dA - i) + (dB - j) = dA + dB - (i + j) := by omega
    rw [← hexp, pow_add]; ring
  rw [h2]
  symm
  refine Finset.sum_bij_ne_zero (fun ij _ _ => ⟨ij.1 + ij.2, ij⟩) ?_ ?_ ?_ ?_
  · intro ij hij _
    rw [mem_product, mem_range, mem_range] at hij
    rw [mem_sigma, mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
    dsimp only
    exact ⟨by omega, rfl⟩
  · intro a _ _ b _ _ hab
    exact congr_arg Sigma.snd hab
  · intro x hx hne
    rw [mem_sigma, mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hi : x.2.1 ≤ dA := by
      by_contra hgt
      have : A.coeff x.2.1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact hne (by simp [this])
    have hj : x.2.2 ≤ dB := by
      by_contra hgt
      have : B.coeff x.2.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      exact hne (by simp [this])
    refine ⟨x.2, mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_, ?_⟩
    · intro h0; exact hne (by simpa [hx.2] using h0)
    · ext
      · exact hx.2
      · rfl
  · intro ij _ _
    rfl

lemma homog_pow {p : ℕ} (A : (ZMod p)[X]) (d n : ℕ) (hA : A.natDegree ≤ d) (u v : (ZMod p)[X]) :
    homog (A ^ n) (n * d) u v = (homog A d u v) ^ n := by
  induction n with
  | zero => simp [homog]
  | succ n ih =>
    have hdeg : (A ^ n).natDegree ≤ n * d :=
      Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left n hA)
    have hmul : (n + 1) * d = n * d + d := by ring
    rw [pow_succ, pow_succ, hmul, homog_mul (A ^ n) A (n * d) d hdeg hA, ih]

set_option maxHeartbeats 2000000 in
lemma zz1e {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 1) :
    let m := (p - 1) / 6
    let D : (ZMod p)[X] := (1 - 4 * X) ^ (3 * m) - (1 - X) ^ (2 * m) * (1 - 4 * X) ^ m
    let Q : (ZMod p)[X] := ∑ k ∈ Icc 1 (3 * m), C (D.coeff k / (k : ZMod p)) * X ^ k
    Q.eval 1 = Q.eval ((4 : ZMod p)⁻¹) := by
  intro m D Q
  have hp3 := zz11 h3
  have hp : p = 6 * m + 1 := by
    have := zz09 (by omega : 2 < p); omega
  have h3m : 3 * m = (p - 1) / 2 := by omega
  have hQdeg : Q.natDegree ≤ (p - 1) / 2 := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    rw [mem_Icc] at hk
    calc (C _ * X ^ k).natDegree ≤ (C _).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ ≤ (p - 1) / 2 := by omega
  have hQ0 : Q.eval 0 = 0 := by
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    apply sum_eq_zero; intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
  have hQcoeff : ∀ k ∈ Icc 1 (3 * m), Q.coeff k = D.coeff k / (k : ZMod p) := by
    intro k hk
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro hnot; exact absurd hk hnot
  set S : (ZMod p)[X] :=
    X + (∑ k ∈ Icc 1 (2 * m), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k : ℕ) : ZMod p)) * X ^ (3 * k)) -
        (∑ k ∈ Icc 1 (2 * m - 1), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)) * X ^ (3 * k + 1))
  have hSdeg : S.natDegree < p := by
    have h1 : (X : (ZMod p)[X]).natDegree < p := by simp; omega
    have h2 : (∑ k ∈ Icc 1 (2 * m), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k : ℕ) : ZMod p)) * X ^ (3 * k)).natDegree < p := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨(Fact.out : p.Prime).pos, fun k hk => ?_⟩
      rw [mem_Icc] at hk
      calc (C _ * X ^ (3 * k)).natDegree ≤ (C _).natDegree + (X ^ (3 * k)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + 3 * k := by simp
        _ < p := by omega
    have h3s : (∑ k ∈ Icc 1 (2 * m - 1), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)) * X ^ (3 * k + 1)).natDegree < p := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨(Fact.out : p.Prime).pos, fun k hk => ?_⟩
      rw [mem_Icc] at hk
      calc (C _ * X ^ (3 * k + 1)).natDegree ≤ (C _).natDegree + (X ^ (3 * k + 1)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + (3 * k + 1) := by simp
        _ < p := by omega
    exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ((Polynomial.natDegree_add_le _ _).trans_lt (max_lt h1 h2)) h3s)
  have hS0 : S.eval 0 = 0 := by
    simp only [S, eval_sub, eval_add, eval_X, eval_finsetSum, eval_mul, eval_C, eval_pow]
    have ha : ∀ k ∈ Icc 1 (2 * m),
        (-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k : ℕ) : ZMod p) * (0 : ZMod p) ^ (3 * k) = 0 := by
      intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
    have hb : ∀ k ∈ Icc 1 (2 * m - 1),
        (-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p) * (0 : ZMod p) ^ (3 * k + 1) = 0 := by
      intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
    rw [sum_eq_zero ha, sum_eq_zero hb]; ring
  have hder : Polynomial.derivative ((1 + X) * tildeP p Q) = Polynomial.derivative S := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : (ZMod p)[X]) ≠ 0)
    rw [zz0p (by omega) Q]
    have hD0 : D.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; simp [D]
    have hclear : ∑ k ∈ Icc 1 ((p - 1) / 2), C ((k : ZMod p) * Q.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k) =
        (1 - X) ^ (6 * m) - (1 - X ^ 3) ^ (2 * m) := by
      rw [← h3m]
      have hterm : ∀ k ∈ Icc 1 (3 * m),
          C ((k : ZMod p) * Q.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k) =
            C (D.coeff k) * X ^ k * ((1 + X) ^ 2) ^ (3 * m - k) := by
        intro k hk
        rw [mem_Icc] at hk
        have hk_ne : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        rw [hQcoeff k (mem_Icc.mpr hk), mul_div_cancel₀ _ hk_ne]
        have hexp : p - 1 - 2 * k = 2 * (3 * m - k) := by omega
        rw [hexp, pow_mul]
      rw [sum_congr rfl hterm]
      have hhom_eq : ∑ k ∈ Icc 1 (3 * m), C (D.coeff k) * X ^ k * ((1 + X) ^ 2) ^ (3 * m - k) =
          homog D (3 * m) X ((1 + X) ^ 2) := by
        unfold homog
        have hsplit : range (3 * m + 1) = insert 0 (Icc 1 (3 * m)) := by
          ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hsplit, sum_insert (by simp), hD0, map_zero, zero_mul, zero_mul, zero_add]
      rw [hhom_eq]
      have hd1 : (1 - 4 * X : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree!
      have hd2 : (1 - X : (ZMod p)[X]).natDegree ≤ 1 := by compute_degree!
      have hhom1 : homog (1 - 4 * X : (ZMod p)[X]) 1 X ((1 + X) ^ 2) = (1 - X) ^ 2 := by
        simp [homog, sum_range_succ, Polynomial.coeff_one, map_ofNat]; ring
      have hhom2 : homog (1 - X : (ZMod p)[X]) 1 X ((1 + X) ^ 2) = 1 + X + X ^ 2 := by
        simp [homog, sum_range_succ, Polynomial.coeff_one]; ring
      dsimp only [D]
      rw [homog_sub]
      have hA : homog ((1 - 4 * X : (ZMod p)[X]) ^ (3 * m)) (3 * m) X ((1 + X) ^ 2) = (1 - X) ^ (6 * m) := by
        have := homog_pow (1 - 4 * X : (ZMod p)[X]) 1 (3 * m) hd1 X ((1 + X) ^ 2)
        rw [mul_one, hhom1, ← pow_mul] at this
        simpa [show 2 * (3 * m) = 6 * m by ring] using this
      have hB : homog ((1 - X : (ZMod p)[X]) ^ (2 * m) * (1 - 4 * X) ^ m) (3 * m) X ((1 + X) ^ 2) =
          (1 - X ^ 3) ^ (2 * m) := by
        have hdeg1 : ((1 - X : (ZMod p)[X]) ^ (2 * m)).natDegree ≤ 2 * m :=
          Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (2 * m) hd2)
        have hdeg2 : ((1 - 4 * X : (ZMod p)[X]) ^ m).natDegree ≤ m :=
          Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m hd1)
        have hm3 : 3 * m = 2 * m + m := by ring
        rw [hm3, homog_mul _ _ (2 * m) m hdeg1 hdeg2]
        have hp1 := homog_pow (1 - X : (ZMod p)[X]) 1 (2 * m) hd2 X ((1 + X) ^ 2)
        have hp2 := homog_pow (1 - 4 * X : (ZMod p)[X]) 1 m hd1 X ((1 + X) ^ 2)
        rw [mul_one, hhom2] at hp1
        rw [mul_one, hhom1, ← pow_mul] at hp2
        rw [hp1, hp2, ← mul_pow]
        congr 1; ring
      rw [hA, hB]
    rw [hclear]
    have hlhs_exp : (1 - X : (ZMod p)[X]) * ((1 - X) ^ (6 * m) - (1 - X ^ 3) ^ (2 * m)) =
        1 - X ^ p - (1 - X) * (1 - X ^ 3) ^ (2 * m) := by
      rw [mul_sub, ← pow_succ', show 6 * m + 1 = p by omega, sub_pow_char, one_pow]
    rw [hlhs_exp]
    -- Compute X * S' = 1 - X^p - (1 - X)*(1 - X^3)^{2m}
    have hXS' : X * Polynomial.derivative S =
        X + (∑ k ∈ Icc 1 (2 * m), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p)) * X ^ (3 * k)) -
            (∑ k ∈ Icc 1 (2 * m - 1), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p)) * X ^ (3 * k + 1)) := by
      dsimp only [S]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_add, Polynomial.derivative_X,
        map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_pow, mul_one, mul_sub, mul_add, mul_sum]
      congr 1
      · congr 1
        apply sum_congr rfl
        intro k hk
        rw [mem_Icc] at hk
        have h3k_ne : ((3 * k : ℕ) : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        have hxk : (X : (ZMod p)[X]) * X ^ (3 * k - 1) = X ^ (3 * k) := by
          have : 3 * k = (3 * k - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        calc X * (C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k : ℕ) : ZMod p)) *
              (↑(3 * k) * X ^ (3 * k - 1)))
            = C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k : ℕ) : ZMod p) *
                ((3 * k : ℕ) : ZMod p)) * (X * X ^ (3 * k - 1)) := by
              rw [map_mul, map_natCast]; ring
          _ = C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p)) * X ^ (3 * k) := by
              rw [div_mul_cancel₀ _ h3k_ne, hxk]
      · apply sum_congr rfl
        intro k hk
        rw [mem_Icc] at hk
        have h3k1_ne : ((3 * k + 1 : ℕ) : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        simp only [Nat.add_sub_cancel]
        calc X * (C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)) *
              (↑(3 * k + 1) * X ^ (3 * k)))
            = C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p) *
                ((3 * k + 1 : ℕ) : ZMod p)) * (X * X ^ (3 * k)) := by
              rw [map_mul, map_natCast]; ring
          _ = C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p)) * X ^ (3 * k + 1) := by
              rw [div_mul_cancel₀ _ h3k1_ne, ← pow_succ']
    rw [hXS']
    -- Expand (1 - X^3)^{2m} by binomial theorem
    have hbin : (1 - X ^ 3 : (ZMod p)[X]) ^ (2 * m) =
        1 - ∑ k ∈ Icc 1 (2 * m), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p)) * X ^ (3 * k) := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      have hsplit : range (2 * m + 1) = insert 0 (Icc 1 (2 * m)) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, sum_insert (by simp)]
      simp only [pow_zero, one_pow, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one]
      have hterm : ∀ k ∈ Icc 1 (2 * m),
          (-X ^ 3 : (ZMod p)[X]) ^ k * ((2 * m).choose k : (ZMod p)[X]) =
            -(C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p)) * X ^ (3 * k)) := by
        intro k hk
        rw [mem_Icc] at hk
        rw [neg_pow, ← pow_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
        have hneg : (-1 : (ZMod p)[X]) ^ k = -((-1 : (ZMod p)[X]) ^ (k - 1)) := by
          cases k with | zero => omega | succ k' => simp [pow_succ]
        rw [hneg]; ring
      rw [sum_congr rfl hterm, sum_neg_distrib, ← sub_eq_add_neg]
    rw [hbin]
    -- Split k = 2m off from X * sum_{k=1}^{2m} ...
    have h2m_pos : 1 ≤ 2 * m := by omega
    have hsplit2m : Icc 1 (2 * m) = insert (2 * m) (Icc 1 (2 * m - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hXsum : X * ∑ k ∈ Icc 1 (2 * m), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p)) * X ^ (3 * k) =
        -X ^ p + ∑ k ∈ Icc 1 (2 * m - 1), C ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p)) * X ^ (3 * k + 1) := by
      rw [hsplit2m, sum_insert (by simp; omega), mul_add, mul_sum]
      have htop : X * (C ((-1 : ZMod p) ^ (2 * m - 1) * ((2 * m).choose (2 * m) : ZMod p)) * X ^ (3 * (2 * m))) = -X ^ p := by
        have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
        rw [hodd.neg_one_pow, Nat.choose_self, Nat.cast_one, mul_one, map_neg, map_one]
        have hexp : (X : (ZMod p)[X]) * X ^ (3 * (2 * m)) = X ^ p := by
          rw [← pow_succ']; congr 1; omega
        linear_combination -hexp
      rw [htop]
      congr 1
      apply sum_congr rfl; intro k _
      rw [show X ^ (3 * k + 1) = X * X ^ (3 * k) by rw [pow_succ']]; ring
    linear_combination -hXsum
  have hdeg_lhs : ((1 + X) * tildeP p Q).natDegree ≤ p := by
    calc ((1 + X) * tildeP p Q).natDegree
        ≤ (1 + X : (ZMod p)[X]).natDegree + (tildeP p Q).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 1 + (p - 1) := Nat.add_le_add (by compute_degree!) (zz1b (by omega) Q)
      _ = p := by omega
  have heval0 : ((1 + X) * tildeP p Q).eval 0 = S.eval 0 := by
    simp [zz1j, hS0]
  have hpoly := zz0g hdeg_lhs hSdeg hder heval0
  set c : ZMod p := ((1 + X) * tildeP p Q).coeff p
  set U : ZMod p := ∑ k ∈ Icc 1 (2 * m), (-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k : ℕ) : ZMod p)
  set V : ZMod p := 1 - ∑ k ∈ Icc 1 (2 * m - 1), (-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)
  -- Evaluate hpoly at 1 in ZMod p
  have hev1 : (2 : ZMod p) * Q.eval ((4 : ZMod p)⁻¹) = U + (V + c) := by
    have h := congr_arg (aeval (1 : ZMod p)) hpoly
    have h2ne := zz0m (p := p) (by omega)
    have hu : (1 + (1 : ZMod p)) * (2 : ZMod p)⁻¹ = 1 := by
      rw [show (1 : ZMod p) + 1 = 2 by ring, mul_inv_cancel₀ h2ne]
    rw [map_mul, aeval_tildeP (by omega) Q hQdeg hQ0 1 ((2 : ZMod p)⁻¹) hu] at h
    have h14 : (1 : ZMod p) * ((2 : ZMod p)⁻¹) ^ 2 = (4 : ZMod p)⁻¹ := by
      rw [one_mul, inv_pow, show (2 : ZMod p) ^ 2 = 4 by norm_num]
    rw [h14] at h
    have h2p : (1 + (1 : ZMod p)) * (1 + (1 : ZMod p)) ^ (p - 1) = 2 := by
      rw [show (1 : ZMod p) + 1 = 2 by ring, ZMod.pow_card_sub_one_eq_one h2ne, mul_one]
    have hlhs : aeval (1 : ZMod p) (1 + X : (ZMod p)[X]) * ((1 + (1 : ZMod p)) ^ (p - 1) * aeval ((4 : ZMod p)⁻¹) Q) =
        2 * Q.eval ((4 : ZMod p)⁻¹) := by
      simp only [map_add, map_one, aeval_X]
      rw [← mul_assoc, h2p, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      simp
    rw [hlhs] at h
    have hrhs : aeval (1 : ZMod p) (S + C c * X ^ p) = U + (V + c) := by
      simp only [S, map_add, map_sub, map_mul, map_pow, map_sum, aeval_X, aeval_C, one_pow, mul_one,
        Algebra.algebraMap_self, RingHom.id_apply]
      dsimp only [U, V]; ring
    rw [hrhs] at h
    exact h
  -- Evaluate hpoly at om p and (om p)^2 in OmegaRing p
  have hev_om (z : OmegaRing p) (hz3 : z ^ 3 = 1) (hz1 : 1 + z = -z ^ 2) (u : OmegaRing p)
      (hu : (1 + z) * u = 1) (hzu : z * u ^ 2 = 1) :
      algebraMap (ZMod p) (OmegaRing p) (Q.eval 1 - U) +
        algebraMap (ZMod p) (OmegaRing p) (Q.eval 1 - (V + c)) * z = 0 := by
    have h := congr_arg (aeval z) hpoly
    rw [map_mul, aeval_tildeP (by omega) Q hQdeg hQ0 z u hu, hzu] at h
    have hzp : z ^ p = z := by
      calc z ^ p = z ^ (6 * m + 1) := congr_arg (z ^ ·) hp
        _ = (z ^ 3) ^ (2 * m) * z := by rw [pow_succ, show 6 * m = 3 * (2 * m) by ring, pow_mul]
        _ = z := by rw [hz3, one_pow, one_mul]
    have h1zp : (1 + z) * (1 + z) ^ (p - 1) = 1 + z := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hz1, neg_pow]
      have hp_odd : Odd p := Nat.odd_iff.mpr (zz09 (by omega))
      rw [hp_odd.neg_one_pow, neg_one_mul, ← pow_mul, show 2 * p = p * 2 by ring, pow_mul, hzp, ← hz1]
    have hlhs : aeval z (1 + X : (ZMod p)[X]) * ((1 + z) ^ (p - 1) * aeval 1 Q) =
        (1 + z) * algebraMap (ZMod p) (OmegaRing p) (Q.eval 1) := by
      rw [map_add, map_one, aeval_X, ← mul_assoc, h1zp]
      rw [Polynomial.aeval_def, ← map_one (algebraMap (ZMod p) (OmegaRing p)), Polynomial.eval₂_at_apply]
    rw [hlhs] at h
    have hrhs : aeval z (S + C c * X ^ p) =
        algebraMap (ZMod p) (OmegaRing p) U +
        algebraMap (ZMod p) (OmegaRing p) (V + c) * z := by
      simp only [S, map_add, map_sub, map_mul, map_pow, map_sum, aeval_X, aeval_C, hzp]
      have hsum1 : ∑ k ∈ Icc 1 (2 * m),
          algebraMap (ZMod p) (OmegaRing p)
            ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k : ℕ) : ZMod p)) *
          z ^ (3 * k) = algebraMap (ZMod p) (OmegaRing p) U := by
        rw [map_sum]
        apply sum_congr rfl; intro k _
        rw [pow_mul, hz3, one_pow, mul_one]
      have hsum2 : ∑ k ∈ Icc 1 (2 * m - 1),
          algebraMap (ZMod p) (OmegaRing p)
            ((-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)) *
          z ^ (3 * k + 1) =
          algebraMap (ZMod p) (OmegaRing p)
            (∑ k ∈ Icc 1 (2 * m - 1),
              (-1 : ZMod p) ^ (k - 1) * ((2 * m).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)) * z := by
        rw [map_sum, sum_mul]
        apply sum_congr rfl; intro k _
        have hzk : z ^ (3 * k + 1) = z := by rw [pow_succ, pow_mul, hz3, one_pow, one_mul]
        rw [hzk]
      rw [hsum1, hsum2]
      dsimp only [V]
      simp only [map_add, map_sub, map_one]
      ring
    rw [hrhs] at h
    simp only [map_sub]
    linear_combination h
  have h1 := hev_om (om p) (om_cube p) (one_add_om p) (-om p) (zz18 p) (om_mul_neg_om_sq p)
  have h2 := hev_om ((om p) ^ 2)
    (by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow])
    (by
      have h4 : ((om p) ^ 2) ^ 2 = om p := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, om_cube, one_mul]
      rw [h4, one_add_om_sq])
    (-(om p) ^ 2) (zz1f p) (om_sq_mul_neg_om_sq_sq p)
  rcases om_sub_om_sq_mul_cancel hp3 h1 h2 with ⟨hQU, hQVc⟩
  have hQU' : Q.eval 1 = U := sub_eq_zero.mp hQU
  have hQVc' : Q.eval 1 = V + c := sub_eq_zero.mp hQVc
  rw [← hQU', ← hQVc'] at hev1
  have h2eq : (2 : ZMod p) * Q.eval ((4 : ZMod p)⁻¹) = 2 * Q.eval 1 := by
    linear_combination hev1
  exact (mul_left_cancel₀ (zz0m (by omega)) h2eq).symm

lemma zz13 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (c d : ι → ℚ) (hc_int : ∀ i ∈ s, pInt p (c i)) (hd_int : ∀ i ∈ s, pInt p (d i))
    (hc_ne : ∀ i ∈ s, reduceRat p (c i) ≠ 0) :
    pInt p (((∏ i ∈ s, (c i + (p : ℚ) * d i)) - ∏ i ∈ s, c i) / (p : ℚ)) ∧
    reduceRat p (((∏ i ∈ s, (c i + (p : ℚ) * d i)) - ∏ i ∈ s, c i) / (p : ℚ)) =
      (∏ i ∈ s, reduceRat p (c i)) * ∑ i ∈ s, reduceRat p (d i) / reduceRat p (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [pInt_zero, zz1c]
  | insert a s ha ih =>
    have hci_s : ∀ i ∈ s, pInt p (c i) := fun i hi => hc_int i (mem_insert_of_mem hi)
    have hdi_s : ∀ i ∈ s, pInt p (d i) := fun i hi => hd_int i (mem_insert_of_mem hi)
    have hcn_s : ∀ i ∈ s, reduceRat p (c i) ≠ 0 := fun i hi => hc_ne i (mem_insert_of_mem hi)
    have hca : pInt p (c a) := hc_int a (mem_insert_self a s)
    have hda : pInt p (d a) := hd_int a (mem_insert_self a s)
    have hcan : reduceRat p (c a) ≠ 0 := hc_ne a (mem_insert_self a s)
    rcases ih hci_s hdi_s hcn_s with ⟨ih_int, ih_val⟩
    set P1 := ∏ i ∈ s, (c i + (p : ℚ) * d i)
    set P0 := ∏ i ∈ s, c i
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hsplit : (((c a + (p : ℚ) * d a) * P1) - c a * P0) / (p : ℚ) =
        c a * ((P1 - P0) / (p : ℚ)) + d a * P1 := by
      field_simp [hp0]; ring
    rw [prod_insert ha, prod_insert ha, hsplit]
    have hP1_int : pInt p P1 :=
      pInt_prod s _ (fun i hi => pInt_add (hci_s i hi) (pInt_mul (zz00 p p) (hdi_s i hi)))
    have hP1_red : reduceRat p P1 = ∏ i ∈ s, reduceRat p (c i) := by
      rw [zz16 s _ (fun i hi => pInt_add (hci_s i hi) (pInt_mul (zz00 p p) (hdi_s i hi)))]
      apply prod_congr rfl
      intro i hi
      rw [zz0h (hci_s i hi) (pInt_mul (zz00 p p) (hdi_s i hi)),
        zz04 (zz00 p p) (hdi_s i hi), zz03, ZMod.natCast_self,
        zero_mul, add_zero]
    refine ⟨pInt_add (pInt_mul hca ih_int) (pInt_mul hda hP1_int), ?_⟩
    rw [zz0h (pInt_mul hca ih_int) (pInt_mul hda hP1_int),
      zz04 hca ih_int, zz04 hda hP1_int, ih_val, hP1_red,
      prod_insert ha, sum_insert ha]
    field_simp [hcan]
    ring

set_option maxHeartbeats 800000 in
lemma part1 {p : ℕ} [Fact p.Prime] (h3 : p % 3 = 1) :
    (∑ k ∈ (range ((p - 1) / 2 + 1)).erase ((p - 1) / 3),
      ((2 * k).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)) = 0 := by
  have hp3 := zz11 h3
  set m := (p - 1) / 6
  have hp : p = 6 * m + 1 := by
    have := zz09 (by omega : 2 < p); omega
  set n := (p - 1) / 2
  set r := (p - 1) / 3
  have hn : n = 3 * m := by omega
  have hr : r = 2 * m := by omega
  -- Step 1: Replace C(2k,k) by (-4)^k C(n,k)
  have hS1_eq : (∑ k ∈ (range (n + 1)).erase r,
      ((2 * k).choose k : ZMod p) / ((3 * k + 1 : ℕ) : ZMod p)) =
      ∑ k ∈ (range (n + 1)).erase r,
        ((-4 : ZMod p) ^ k * (n.choose k : ZMod p)) / ((3 * k + 1 : ℕ) : ZMod p) := by
    apply sum_congr rfl
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
    rw [zz0f (by omega) k hk_le]
  rw [hS1_eq]
  -- Step 2: Rational recurrence for I_k = sum_{j=0}^k C(k,j) (-4)^j / (3j+1)
  let I : ℕ → ℚ := fun k => ∑ j ∈ range (k + 1), (k.choose j : ℚ) * (-4 : ℚ) ^ j / ((3 * j + 1 : ℕ) : ℚ)
  have hI_rec : ∀ k, ((3 * (k + 1) + 1 : ℕ) : ℚ) * I (k + 1) =
      ((3 * (k + 1) : ℕ) : ℚ) * I k + (-3 : ℚ) ^ (k + 1) := by
    intro k
    dsimp only [I]
    rw [mul_sum, mul_sum, sum_range_succ]
    have hsplit : ∑ j ∈ range (k + 1), ((3 * (k + 1) + 1 : ℕ) : ℚ) *
        (((k + 1).choose j : ℚ) * (-4 : ℚ) ^ j / ((3 * j + 1 : ℕ) : ℚ)) -
        ∑ j ∈ range (k + 1), ((3 * (k + 1) : ℕ) : ℚ) *
        ((k.choose j : ℚ) * (-4 : ℚ) ^ j / ((3 * j + 1 : ℕ) : ℚ)) =
        ∑ j ∈ range (k + 1), ((k + 1).choose j : ℚ) * (-4 : ℚ) ^ j := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hch : (k + 1 - j) * (k + 1).choose j = (k + 1) * k.choose j := by
        have hsym1 : (k + 1).choose (k + 1 - j) = (k + 1).choose j := Nat.choose_symm (by omega)
        have hsym2 : k.choose (k - j) = k.choose j := Nat.choose_symm hj_le
        have hm := Nat.add_one_mul_choose_eq k (k - j)
        have heq1 : k - j + 1 = k + 1 - j := by omega
        rw [heq1, hsym1, hsym2] at hm
        linarith
      have hch_q : ((k + 1 - j : ℕ) : ℚ) * ((k + 1).choose j : ℚ) =
          ((k + 1 : ℕ) : ℚ) * (k.choose j : ℚ) := by exact_mod_cast hch
      have h3j_ne : ((3 * j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hsub_q : ((k + 1 - j : ℕ) : ℚ) = (k : ℚ) + 1 - (j : ℚ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub_q] at hch_q
      push_cast at h3j_ne hch_q ⊢
      rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff h3j_ne]
      linear_combination 3 * (-4 : ℚ) ^ j * hch_q
    have hbin : ∑ j ∈ range (k + 1 + 1), ((k + 1).choose j : ℚ) * (-4 : ℚ) ^ j = (-3 : ℚ) ^ (k + 1) := by
      have h := add_pow (-4 : ℚ) 1 (k + 1)
      rw [show (-4 : ℚ) + 1 = -3 by norm_num] at h
      rw [h]; apply sum_congr rfl; intro j _; ring
    rw [sum_range_succ] at hbin
    have htop : ((3 * (k + 1) + 1 : ℕ) : ℚ) *
        (((k + 1).choose (k + 1) : ℚ) * (-4 : ℚ) ^ (k + 1) / ((3 * (k + 1) + 1 : ℕ) : ℚ)) =
        ((k + 1).choose (k + 1) : ℚ) * (-4 : ℚ) ^ (k + 1) := by
      have hne : ((3 * (k + 1) + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp [hne]
    rw [htop]
    linarith
  -- Step 3: Multiply by a_k = prod_{j=1}^k (3j - 2)/(3j)
  let a : ℕ → ℚ := fun k => ∏ j ∈ Icc 1 k, ((3 * j - 2 : ℕ) : ℚ) / ((3 * j : ℕ) : ℚ)
  have ha_I : ∀ k, a k * ((3 * k + 1 : ℕ) : ℚ) * I k = ∑ i ∈ range (k + 1), a i * (-3 : ℚ) ^ i := by
    intro k
    induction k with
    | zero => simp [a, I]
    | succ k ih =>
      rw [sum_range_succ, ← ih]
      have ha_succ : a (k + 1) = a k * (((3 * k + 1 : ℕ) : ℚ) / ((3 * (k + 1) : ℕ) : ℚ)) := by
        dsimp only [a]
        rw [Finset.prod_Icc_succ_top (by omega)]
        congr 2
      have h3k1_ne : ((3 * (k + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      calc a (k + 1) * ((3 * (k + 1) + 1 : ℕ) : ℚ) * I (k + 1)
          = a (k + 1) * (((3 * (k + 1) + 1 : ℕ) : ℚ) * I (k + 1)) := by ring
        _ = a (k + 1) * (((3 * (k + 1) : ℕ) : ℚ) * I k + (-3 : ℚ) ^ (k + 1)) := by rw [hI_rec]
        _ = a (k + 1) * ((3 * (k + 1) : ℕ) : ℚ) * I k + a (k + 1) * (-3 : ℚ) ^ (k + 1) := by ring
        _ = a k * ((3 * k + 1 : ℕ) : ℚ) * I k + a (k + 1) * (-3 : ℚ) ^ (k + 1) := by
            rw [ha_succ]; field_simp [h3k1_ne]
  -- Step 4: Express a_n * (3n+1) / p and split I_n
  set S1Q : ℚ := ∑ k ∈ (range (n + 1)).erase r,
    (n.choose k : ℚ) * (-4 : ℚ) ^ k / ((3 * k + 1 : ℕ) : ℚ)
  have hk_ndvd : ∀ k ∈ (range (n + 1)).erase r, ¬ (p ∣ 3 * k + 1) := by
    intro k hk ⟨q, hq⟩
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
    have hk_ne : k ≠ r := ne_of_mem_erase hk
    have hq1 : q = 1 := by nlinarith
    subst hq1; omega
  have hS1Q_int : pInt p S1Q :=
    pInt_sum _ _ (fun k hk =>
      zz06 (pInt_mul (zz00 p _) (pInt_pow (zz02 p) k)) (hk_ndvd k hk))
  have hS1Q_red : reduceRat p S1Q =
      ∑ k ∈ (range (n + 1)).erase r,
        ((-4 : ZMod p) ^ k * (n.choose k : ZMod p)) / ((3 * k + 1 : ℕ) : ZMod p) := by
    rw [zz0a _ _ (fun k hk =>
      zz06 (pInt_mul (zz00 p _) (pInt_pow (zz02 p) k)) (hk_ndvd k hk))]
    apply sum_congr rfl
    intro k hk
    rw [zz05 (pInt_mul (zz00 p _) (pInt_pow (zz02 p) k)) (hk_ndvd k hk),
      zz04 (zz00 p _) (pInt_pow (zz02 p) k),
      zz03, zz07 (zz02 p), zz0j]
    ring
  rw [← hS1Q_red]
  have hIn_split : I n = (n.choose r : ℚ) * (-4 : ℚ) ^ r / (p : ℚ) + S1Q := by
    dsimp only [I, S1Q]
    rw [← Finset.add_sum_erase _ _ (mem_range.mpr (by omega : r < n + 1))]
    congr 1; congr 1; exact_mod_cast (show 3 * r + 1 = p by omega)
  -- Define C_n := a_n * (3n+1) / p
  set Cn : ℚ := a n * ((3 * n + 1 : ℕ) : ℚ) / (p : ℚ)
  have hp0_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- Rewrite Cn = (prod_{j=1}^r (p - 3j)) * (prod_{j=1}^m (p + 3j)) / (3^n * n!)
  have hCn_prod : Cn =
      ((∏ j ∈ Icc 1 r, ((p : ℚ) - 3 * (j : ℚ))) *
       (∏ j ∈ Icc 1 m, ((p : ℚ) + 3 * (j : ℚ)))) /
      ((3 : ℚ) ^ n * (n.factorial : ℚ)) := by
    have hprod_num : a n * ((3 * n + 1 : ℕ) : ℚ) =
        (∏ j ∈ Icc 1 (n + 1), ((3 * j - 2 : ℕ) : ℚ)) / ((3 : ℚ) ^ n * (n.factorial : ℚ)) := by
      dsimp only [a]
      rw [Finset.prod_div_distrib, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
      have hden : (∏ j ∈ Icc 1 n, ((3 * j : ℕ) : ℚ)) = (3 : ℚ) ^ n * (n.factorial : ℚ) := by
        have h1 : ∀ j ∈ Icc 1 n, ((3 * j : ℕ) : ℚ) = 3 * (j : ℚ) := by intro j _; push_cast; ring
        rw [prod_congr rfl h1, prod_mul_distrib, prod_const, Nat.card_Icc,
          show n + 1 - 1 = n by omega, zz0i]
      rw [hden, show 3 * (n + 1) - 2 = 3 * n + 1 by omega]
      ring
    -- Split prod_{j=1}^{n+1} (3j - 2) into j in 1..r, j = r+1 (= p), and j in r+2..n+1
    have hsplit_p : ∏ j ∈ Icc 1 (n + 1), ((3 * j - 2 : ℕ) : ℚ) =
        (p : ℚ) * ((∏ j ∈ Icc 1 r, ((p : ℚ) - 3 * (j : ℚ))) *
                   (∏ j ∈ Icc 1 m, ((p : ℚ) + 3 * (j : ℚ)))) := by
      have hU : Icc 1 (n + 1) = insert (r + 1) (Icc 1 r ∪ Icc (r + 2) (n + 1)) := by
        ext j; simp only [mem_Icc, mem_insert, mem_union]; omega
      have hnot : r + 1 ∉ Icc 1 r ∪ Icc (r + 2) (n + 1) := by simp
      have hdisj : Disjoint (Icc 1 r) (Icc (r + 2) (n + 1)) := by
        rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
      rw [hU, prod_insert hnot, prod_union hdisj]
      have hp_eq : ((3 * (r + 1) - 2 : ℕ) : ℚ) = (p : ℚ) := by
        exact_mod_cast (show 3 * (r + 1) - 2 = p by omega)
      rw [hp_eq]
      congr 1
      congr 1
      · refine prod_bij (fun j _ => r + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro x hx y hy hxy; rw [mem_Icc] at hx hy; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨r + 1 - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [mem_Icc] at hj
          have : (3 * j - 2 : ℕ) + 3 * (r + 1 - j) = p := by omega
          have hq : ((3 * j - 2 : ℕ) : ℚ) + 3 * ((r + 1 - j : ℕ) : ℚ) = (p : ℚ) := by
            exact_mod_cast this
          linarith
      · refine prod_bij (fun j _ => j - (r + 1)) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_Icc] at hj ⊢; omega
        · intro x hx y hy hxy; rw [mem_Icc] at hx hy; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨b + (r + 1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          rw [mem_Icc] at hj
          have : 3 * j - 2 = p + 3 * (j - (r + 1)) := by omega
          exact_mod_cast this
    dsimp only [Cn]
    rw [hprod_num, hsplit_p]
    field_simp [hp0_q]
  -- Properties of Cn mod p and mod p^2
  have hden_ndvd : ¬ (p ∣ 3 ^ n * n.factorial) := by
    intro hdvd
    rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h3d | hfd
    · have := (Fact.out : p.Prime).dvd_of_dvd_pow h3d
      have hle := Nat.le_of_dvd (by norm_num) this; omega
    · have := ((Fact.out : p.Prime).dvd_factorial.mp hfd)
      omega
  have hCn_int : pInt p Cn := by
    rw [hCn_prod]
    have hnum_int : pInt p ((∏ j ∈ Icc 1 r, ((p : ℚ) - 3 * (j : ℚ))) *
        (∏ j ∈ Icc 1 m, ((p : ℚ) + 3 * (j : ℚ)))) := by
      apply pInt_mul
      · apply pInt_prod
        intro j _; exact pInt_sub (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j))
      · apply pInt_prod
        intro j _; exact pInt_add (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j))
    have : ((3 : ℚ) ^ n * (n.factorial : ℚ)) = ((3 ^ n * n.factorial : ℕ) : ℚ) := by push_cast; rfl
    rw [this]
    exact zz06 hnum_int hden_ndvd
  -- Reduce Cn mod p: Cn = (-1)^r / C(n, r) != 0 in ZMod p!
  have hCn_red : reduceRat p Cn = (-1 : ZMod p) ^ r / (n.choose r : ZMod p) := by
    rw [hCn_prod]
    have hnum_int1 : pInt p (∏ j ∈ Icc 1 r, ((p : ℚ) - 3 * (j : ℚ))) :=
      pInt_prod _ _
        (fun j _ => pInt_sub (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)))
    have hnum_int2 : pInt p (∏ j ∈ Icc 1 m, ((p : ℚ) + 3 * (j : ℚ))) :=
      pInt_prod _ _
        (fun j _ => pInt_add (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)))
    have hden_cast : ((3 : ℚ) ^ n * (n.factorial : ℚ)) = ((3 ^ n * n.factorial : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hden_cast, zz05 (pInt_mul hnum_int1 hnum_int2) hden_ndvd,
      zz04 hnum_int1 hnum_int2,
      zz16 _ _ (fun j _ => pInt_sub (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j))),
      zz16 _ _ (fun j _ => pInt_add (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)))]
    have hp1 : ∏ j ∈ Icc 1 r, reduceRat p ((p : ℚ) - 3 * (j : ℚ)) = (-3 : ZMod p) ^ r * (r.factorial : ZMod p) := by
      have hterm : ∀ j ∈ Icc 1 r, reduceRat p ((p : ℚ) - 3 * (j : ℚ)) = (-3 : ZMod p) * (j : ZMod p) := by
        intro j _
        rw [zz0v (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)),
          zz03, ZMod.natCast_self, zero_sub,
          zz04 (pInt_three p) (zz00 p j), zz0r, zz03]
        ring
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, Nat.card_Icc, show r + 1 - 1 = r by omega,
        zz0i]
    have hp2 : ∏ j ∈ Icc 1 m, reduceRat p ((p : ℚ) + 3 * (j : ℚ)) = (3 : ZMod p) ^ m * (m.factorial : ZMod p) := by
      have hterm : ∀ j ∈ Icc 1 m, reduceRat p ((p : ℚ) + 3 * (j : ℚ)) = (3 : ZMod p) * (j : ZMod p) := by
        intro j _
        rw [zz0h (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)),
          zz03, ZMod.natCast_self, zero_add,
          zz04 (pInt_three p) (zz00 p j), zz0r, zz03]
      rw [prod_congr rfl hterm, prod_mul_distrib, prod_const, Nat.card_Icc, show m + 1 - 1 = m by omega,
        zz0i]
    rw [hp1, hp2]
    have hch_fac : n.choose r * r.factorial * m.factorial = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n)
      rwa [show n - r = m by omega] at this
    have hch_ne : (n.choose r : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ n.choose r := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hfac_dvd : p ∣ n.factorial := hch_fac ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have := (Fact.out : p.Prime).dvd_factorial.mp hfac_dvd
      omega
    have hden_ne : ((3 ^ n * n.factorial : ℕ) : ZMod p) ≠ 0 := by
      intro h0; exact hden_ndvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    rw [div_eq_div_iff hden_ne hch_ne]
    push_cast
    have hch_z : (n.choose r : ZMod p) * (r.factorial : ZMod p) * (m.factorial : ZMod p) =
        (n.factorial : ZMod p) := by
      have h := congr_arg (Nat.cast (R := ZMod p)) hch_fac
      push_cast at h; exact h
    have h3n : (-3 : ZMod p) ^ r * (3 : ZMod p) ^ m = (-1 : ZMod p) ^ r * (3 : ZMod p) ^ n := by
      rw [show (-3 : ZMod p) = (-1) * 3 by ring, mul_pow, mul_assoc, ← pow_add, show r + m = n by omega]
    calc (-3 : ZMod p) ^ r * (r.factorial : ZMod p) * ((3 : ZMod p) ^ m * (m.factorial : ZMod p)) *
          (n.choose r : ZMod p)
        = ((-3 : ZMod p) ^ r * (3 : ZMod p) ^ m) *
          ((n.choose r : ZMod p) * (r.factorial : ZMod p) * (m.factorial : ZMod p)) := by ring
      _ = (-1 : ZMod p) ^ r * ((3 : ZMod p) ^ n * (n.factorial : ZMod p)) := by
          rw [h3n, hch_z]; ring
  have hCn_ne : reduceRat p Cn ≠ 0 := by
    rw [hCn_red]
    apply div_ne_zero
    · exact pow_ne_zero r (by norm_num)
    · intro h0
      have hdvd : p ∣ n.choose r := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hch_fac : n.choose r * r.factorial * m.factorial = n.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n)
        rwa [show n - r = m by omega] at this
      have := (Fact.out : p.Prime).dvd_factorial.mp (hch_fac ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _)
      omega
  -- Step 5: Compute reduceRat p (Cn * S1Q) = 0!
  apply mul_left_cancel₀ hCn_ne
  rw [mul_zero, ← zz04 hCn_int hS1Q_int]
  have hCn_S1Q : Cn * S1Q =
      ((∑ i ∈ range (r + 1), a i * (-3 : ℚ) ^ i) - (4 : ℚ) ^ r) / (p : ℚ) +
      (∑ i ∈ Icc (r + 1) n, a i * (-3 : ℚ) ^ i / (p : ℚ)) -
      (Cn * (n.choose r : ℚ) * (-4 : ℚ) ^ r - (4 : ℚ) ^ r) / (p : ℚ) := by
    have hmain := ha_I n
    rw [hIn_split] at hmain
    have hsplit_sum : ∑ i ∈ range (n + 1), a i * (-3 : ℚ) ^ i =
        (∑ i ∈ range (r + 1), a i * (-3 : ℚ) ^ i) + (∑ i ∈ Icc (r + 1) n, a i * (-3 : ℚ) ^ i) := by
      have hU : range (n + 1) = range (r + 1) ∪ Icc (r + 1) n := by
        ext i; simp only [mem_range, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (range (r + 1)) (Icc (r + 1) n) := by
        rw [disjoint_left]; intro i h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
      rw [hU, sum_union hdisj]
    rw [hsplit_sum] at hmain
    rw [← sum_div]
    have hCn_def : a n * ((3 * n + 1 : ℕ) : ℚ) = Cn * (p : ℚ) := by
      dsimp only [Cn]; field_simp [hp0_q]
    rw [hCn_def] at hmain
    field_simp [hp0_q] at hmain ⊢
    linarith
  rw [hCn_S1Q]
  -- Evaluate each of the 3 pieces mod p!
  -- Piece 1: ((sum_{i=0}^r a_i * (-3)^i) - 4^r) / p
  have hP1 : pInt p (((∑ i ∈ range (r + 1), a i * (-3 : ℚ) ^ i) - (4 : ℚ) ^ r) / (p : ℚ)) ∧
      reduceRat p (((∑ i ∈ range (r + 1), a i * (-3 : ℚ) ^ i) - (4 : ℚ) ^ r) / (p : ℚ)) =
        -(3 : ZMod p)⁻¹ * ∑ i ∈ range (r + 1),
          (r.choose i : ZMod p) * (3 : ZMod p) ^ i *
            ((∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹) - (∑ j ∈ Icc 1 (r - i), (j : ZMod p)⁻¹)) := by
    have h4r : (4 : ℚ) ^ r = ∑ i ∈ range (r + 1), (r.choose i : ℚ) * (3 : ℚ) ^ i := by
      have h := add_pow (3 : ℚ) 1 r
      rw [show (3 : ℚ) + 1 = 4 by norm_num] at h
      rw [h]; apply sum_congr rfl; intro i _; ring
    rw [h4r, ← sum_sub_distrib, sum_div]
    have hterm : ∀ i ∈ range (r + 1),
        pInt p ((a i * (-3 : ℚ) ^ i - (r.choose i : ℚ) * (3 : ℚ) ^ i) / (p : ℚ)) ∧
        reduceRat p ((a i * (-3 : ℚ) ^ i - (r.choose i : ℚ) * (3 : ℚ) ^ i) / (p : ℚ)) =
          -(3 : ZMod p)⁻¹ * ((r.choose i : ZMod p) * (3 : ZMod p) ^ i *
            ((∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹) - (∑ j ∈ Icc 1 (r - i), (j : ZMod p)⁻¹))) := by
      intro i hi
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
      -- Rewrite a_i * (-3)^i = ((-1)^i / i!) * prod_{j=1}^i (p - 3*(r + 1 - j))
      have hai : a i * (-3 : ℚ) ^ i =
          ((-1 : ℚ) ^ i * (∏ j ∈ Icc 1 i, (-3 * ((r + 1 - j : ℕ) : ℚ) + (p : ℚ) * 1))) /
            (i.factorial : ℚ) := by
        dsimp only [a]
        rw [Finset.prod_div_distrib]
        have hden : ∏ j ∈ Icc 1 i, ((3 * j : ℕ) : ℚ) = (3 : ℚ) ^ i * (i.factorial : ℚ) := by
          have h1 : ∀ j ∈ Icc 1 i, ((3 * j : ℕ) : ℚ) = 3 * (j : ℚ) := by intro j _; push_cast; ring
          rw [prod_congr rfl h1, prod_mul_distrib, prod_const, Nat.card_Icc, show i + 1 - 1 = i by omega,
            zz0i]
        have hnum : ∏ j ∈ Icc 1 i, ((3 * j - 2 : ℕ) : ℚ) =
            ∏ j ∈ Icc 1 i, (-3 * ((r + 1 - j : ℕ) : ℚ) + (p : ℚ) * 1) := by
          apply prod_congr rfl; intro j hj; rw [mem_Icc] at hj
          have : (3 * j - 2 : ℕ) + 3 * (r + 1 - j) = p := by omega
          have hq : ((3 * j - 2 : ℕ) : ℚ) + 3 * ((r + 1 - j : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast this
          linarith
        rw [hden, hnum, show (-3 : ℚ) = (-1) * 3 by norm_num, mul_pow]
        have h3i : (3 : ℚ) ^ i ≠ 0 := by positivity
        field_simp [h3i]
      have h0prod : (∏ j ∈ Icc 1 i, (-3 * ((r + 1 - j : ℕ) : ℚ))) =
          (-3 : ℚ) ^ i * ((r.choose i : ℚ) * (i.factorial : ℚ)) := by
        rw [prod_mul_distrib, prod_const, Nat.card_Icc, show i + 1 - 1 = i by omega,
          prod_descFactorial r i hi_le, Nat.descFactorial_eq_factorial_mul_choose]
        push_cast; ring
      have hdiff_eq : (a i * (-3 : ℚ) ^ i - (r.choose i : ℚ) * (3 : ℚ) ^ i) / (p : ℚ) =
          ((-1 : ℚ) ^ i * (((∏ j ∈ Icc 1 i, (-3 * ((r + 1 - j : ℕ) : ℚ) + (p : ℚ) * 1)) -
            ∏ j ∈ Icc 1 i, (-3 * ((r + 1 - j : ℕ) : ℚ))) / (p : ℚ))) / (i.factorial : ℚ) := by
        rw [hai, h0prod]
        have hif : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hneg : (-1 : ℚ) ^ i * (-3 : ℚ) ^ i = (3 : ℚ) ^ i := by
          rw [← mul_pow]; norm_num
        field_simp [hif, hp0_q]
        linear_combination (r.choose i : ℚ) * (i.factorial : ℚ) * hneg
      rw [hdiff_eq]
      have hprod_lem := zz13 (p := p) (Icc 1 i)
        (fun j => -3 * ((r + 1 - j : ℕ) : ℚ)) (fun _ => 1)
        (fun j _ => pInt_mul (zz12 p) (zz00 p _))
        (fun _ _ => pInt_one p)
        (fun j hj => by
          rw [mem_Icc] at hj
          rw [zz04 (zz12 p) (zz00 p _), zz17, zz03]
          exact mul_ne_zero (neg_ne_zero.mpr (zz0n hp3))
            (zz01 (by omega) (by omega)))
      have hif_ndvd : ¬ (p ∣ i.factorial) := by
        intro h; have := (Fact.out : p.Prime).dvd_factorial.mp h; omega
      refine ⟨zz06 (pInt_mul (pInt_pow (zz08 p) i) hprod_lem.1) hif_ndvd, ?_⟩
      rw [zz05 (pInt_mul (pInt_pow (zz08 p) i) hprod_lem.1) hif_ndvd,
        zz04 (pInt_pow (zz08 p) i) hprod_lem.1,
        zz07 (zz08 p), zz0z, hprod_lem.2]
      have hprod_z : ∏ j ∈ Icc 1 i, reduceRat p (-3 * ((r + 1 - j : ℕ) : ℚ)) =
          (-3 : ZMod p) ^ i * ((r.choose i : ZMod p) * (i.factorial : ZMod p)) := by
        have ht : ∀ j ∈ Icc 1 i, reduceRat p (-3 * ((r + 1 - j : ℕ) : ℚ)) =
            (-3 : ZMod p) * ((r + 1 - j : ℕ) : ZMod p) := by
          intro j _
          rw [zz04 (zz12 p) (zz00 p _), zz17, zz03]
        rw [prod_congr rfl ht, prod_mul_distrib, prod_const, Nat.card_Icc, show i + 1 - 1 = i by omega,
          prod_descFactorial r i hi_le, Nat.descFactorial_eq_factorial_mul_choose]
        push_cast; ring
      have hsum_z : ∑ j ∈ Icc 1 i, reduceRat p 1 / reduceRat p (-3 * ((r + 1 - j : ℕ) : ℚ)) =
          -(3 : ZMod p)⁻¹ * ((∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹) - (∑ j ∈ Icc 1 (r - i), (j : ZMod p)⁻¹)) := by
        have ht : ∀ j ∈ Icc 1 i, reduceRat p 1 / reduceRat p (-3 * ((r + 1 - j : ℕ) : ℚ)) =
            -(3 : ZMod p)⁻¹ * ((r + 1 - j : ℕ) : ZMod p)⁻¹ := by
          intro j _
          rw [zz0e, zz04 (zz12 p) (zz00 p _),
            zz17, zz03, one_div, mul_inv, inv_neg]
        rw [sum_congr rfl ht, ← mul_sum]
        congr 1
        have hbij : ∑ j ∈ Icc 1 i, ((r + 1 - j : ℕ) : ZMod p)⁻¹ =
            ∑ j ∈ Icc (r - i + 1) r, (j : ZMod p)⁻¹ := by
          refine sum_bij (fun j _ => r + 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_Icc] at hj ⊢; omega
          · intro x hx y hy hxy; rw [mem_Icc] at hx hy; omega
          · intro b hb; rw [mem_Icc] at hb; exact ⟨r + 1 - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j _; rfl
        rw [hbij]
        have hU : Icc 1 r = Icc 1 (r - i) ∪ Icc (r - i + 1) r := by
          ext j; simp only [mem_Icc, mem_union]; omega
        have hdisj : Disjoint (Icc 1 (r - i)) (Icc (r - i + 1) r) := by
          rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
        rw [hU, sum_union hdisj]; ring
      rw [hprod_z, hsum_z]
      have hif_ne : (i.factorial : ZMod p) ≠ 0 := fun h => hif_ndvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have hneg : (-1 : ZMod p) ^ i * (-3 : ZMod p) ^ i = (3 : ZMod p) ^ i := by
        rw [← mul_pow]; norm_num
      rw [div_eq_iff hif_ne]
      linear_combination -(3 : ZMod p)⁻¹ * (r.choose i : ZMod p) * (i.factorial : ZMod p) *
        ((∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹) - ∑ j ∈ Icc 1 (r - i), (j : ZMod p)⁻¹) * hneg
    refine ⟨pInt_sum _ _ (fun i hi => (hterm i hi).1), ?_⟩
    rw [zz0a _ _ (fun i hi => (hterm i hi).1), sum_congr rfl (fun i hi => (hterm i hi).2),
      ← mul_sum]
  -- Piece 2: sum_{i=r+1}^n a_i * (-3)^i / p
  have hP2 : pInt p (∑ i ∈ Icc (r + 1) n, a i * (-3 : ℚ) ^ i / (p : ℚ)) ∧
      reduceRat p (∑ i ∈ Icc (r + 1) n, a i * (-3 : ℚ) ^ i / (p : ℚ)) =
        (3 : ZMod p)⁻¹ * ∑ s ∈ Icc 1 m,
          ((-1 : ZMod p) ^ s * (3 : ZMod p) ^ (r + s)) / (((s * (r + s).choose r : ℕ) : ZMod p)) := by
    have hterm : ∀ i ∈ Icc (r + 1) n,
        pInt p (a i * (-3 : ℚ) ^ i / (p : ℚ)) ∧
        reduceRat p (a i * (-3 : ℚ) ^ i / (p : ℚ)) =
          (3 : ZMod p)⁻¹ * (((-1 : ZMod p) ^ (i - r) * (3 : ZMod p) ^ i) /
            ((((i - r) * i.choose r : ℕ) : ZMod p))) := by
      intro i hi
      rw [mem_Icc] at hi
      set s := i - r
      have hs1 : 1 ≤ s := by omega
      have hsm : s ≤ m := by omega
      -- a_i * (-3)^i / p = (-1)^i / i! * prod_{j=1}^r (p - 3j) * prod_{j=1}^{s-1} (p + 3j)
      have hai : a i * (-3 : ℚ) ^ i / (p : ℚ) =
          ((-1 : ℚ) ^ i * ((∏ j ∈ Icc 1 r, ((p : ℚ) - 3 * (j : ℚ))) *
            (∏ j ∈ Icc 1 (s - 1), ((p : ℚ) + 3 * (j : ℚ))))) / (i.factorial : ℚ) := by
        dsimp only [a]
        rw [Finset.prod_div_distrib]
        have hden : ∏ j ∈ Icc 1 i, ((3 * j : ℕ) : ℚ) = (3 : ℚ) ^ i * (i.factorial : ℚ) := by
          have h1 : ∀ j ∈ Icc 1 i, ((3 * j : ℕ) : ℚ) = 3 * (j : ℚ) := by intro j _; push_cast; ring
          rw [prod_congr rfl h1, prod_mul_distrib, prod_const, Nat.card_Icc, show i + 1 - 1 = i by omega,
            zz0i]
        have hnum : ∏ j ∈ Icc 1 i, ((3 * j - 2 : ℕ) : ℚ) =
            (p : ℚ) * ((∏ j ∈ Icc 1 r, ((p : ℚ) - 3 * (j : ℚ))) *
              (∏ j ∈ Icc 1 (s - 1), ((p : ℚ) + 3 * (j : ℚ)))) := by
          have hU : Icc 1 i = insert (r + 1) (Icc 1 r ∪ Icc (r + 2) i) := by
            ext j; simp only [mem_Icc, mem_insert, mem_union]; omega
          have hnot : r + 1 ∉ Icc 1 r ∪ Icc (r + 2) i := by simp
          have hdisj : Disjoint (Icc 1 r) (Icc (r + 2) i) := by
            rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
          rw [hU, prod_insert hnot, prod_union hdisj]
          have hp_eq : ((3 * (r + 1) - 2 : ℕ) : ℚ) = (p : ℚ) := by
            exact_mod_cast (show 3 * (r + 1) - 2 = p by omega)
          rw [hp_eq]
          congr 1; congr 1
          · refine prod_bij (fun j _ => r + 1 - j) ?_ ?_ ?_ ?_
            · intro j hj; rw [mem_Icc] at hj ⊢; omega
            · intro x hx y hy hxy; rw [mem_Icc] at hx hy; omega
            · intro b hb; rw [mem_Icc] at hb; exact ⟨r + 1 - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj
              rw [mem_Icc] at hj
              have : (3 * j - 2 : ℕ) + 3 * (r + 1 - j) = p := by omega
              have hq : ((3 * j - 2 : ℕ) : ℚ) + 3 * ((r + 1 - j : ℕ) : ℚ) = (p : ℚ) := by exact_mod_cast this
              linarith
          · refine prod_bij (fun j _ => j - (r + 1)) ?_ ?_ ?_ ?_
            · intro j hj; rw [mem_Icc] at hj ⊢; omega
            · intro x hx y hy hxy; rw [mem_Icc] at hx hy; omega
            · intro b hb; rw [mem_Icc] at hb; exact ⟨b + (r + 1), mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj
              rw [mem_Icc] at hj
              have : 3 * j - 2 = p + 3 * (j - (r + 1)) := by omega
              exact_mod_cast this
        rw [hden, hnum, show (-3 : ℚ) = (-1) * 3 by norm_num, mul_pow]
        have h3i : (3 : ℚ) ^ i ≠ 0 := by positivity
        field_simp [h3i, hp0_q]
      rw [hai]
      have hif_ndvd : ¬ (p ∣ i.factorial) := by
        intro h; have := (Fact.out : p.Prime).dvd_factorial.mp h; omega
      have hnum_int1 : pInt p (∏ j ∈ Icc 1 r, ((p : ℚ) - 3 * (j : ℚ))) :=
        pInt_prod _ _
          (fun j _ => pInt_sub (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)))
      have hnum_int2 : pInt p (∏ j ∈ Icc 1 (s - 1), ((p : ℚ) + 3 * (j : ℚ))) :=
        pInt_prod _ _
          (fun j _ => pInt_add (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)))
      refine ⟨zz06 (pInt_mul (pInt_pow (zz08 p) i) (pInt_mul hnum_int1 hnum_int2)) hif_ndvd, ?_⟩
      rw [zz05 (pInt_mul (pInt_pow (zz08 p) i) (pInt_mul hnum_int1 hnum_int2)) hif_ndvd,
        zz04 (pInt_pow (zz08 p) i) (pInt_mul hnum_int1 hnum_int2),
        zz04 hnum_int1 hnum_int2, zz07 (zz08 p), zz0z,
        zz16 _ _ (fun j _ => pInt_sub (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j))),
        zz16 _ _ (fun j _ => pInt_add (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)))]
      have hp1 : ∏ j ∈ Icc 1 r, reduceRat p ((p : ℚ) - 3 * (j : ℚ)) = (-3 : ZMod p) ^ r * (r.factorial : ZMod p) := by
        have ht : ∀ j ∈ Icc 1 r, reduceRat p ((p : ℚ) - 3 * (j : ℚ)) = (-3 : ZMod p) * (j : ZMod p) := by
          intro j _
          rw [zz0v (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)),
            zz03, ZMod.natCast_self, zero_sub,
            zz04 (pInt_three p) (zz00 p j), zz0r, zz03]; ring
        rw [prod_congr rfl ht, prod_mul_distrib, prod_const, Nat.card_Icc, show r + 1 - 1 = r by omega,
          zz0i]
      have hp2 : ∏ j ∈ Icc 1 (s - 1), reduceRat p ((p : ℚ) + 3 * (j : ℚ)) =
          (3 : ZMod p) ^ (s - 1) * ((s - 1).factorial : ZMod p) := by
        have ht : ∀ j ∈ Icc 1 (s - 1), reduceRat p ((p : ℚ) + 3 * (j : ℚ)) = (3 : ZMod p) * (j : ZMod p) := by
          intro j _
          rw [zz0h (zz00 p p) (pInt_mul (pInt_three p) (zz00 p j)),
            zz03, ZMod.natCast_self, zero_add,
            zz04 (pInt_three p) (zz00 p j), zz0r, zz03]
        rw [prod_congr rfl ht, prod_mul_distrib, prod_const, Nat.card_Icc, show s - 1 + 1 - 1 = s - 1 by omega,
          zz0i]
      rw [hp1, hp2]
      have hfac_rel : i.choose r * r.factorial * (s * (s - 1).factorial) = i.factorial := by
        have h1 : s * (s - 1).factorial = s.factorial := Nat.mul_factorial_pred (by omega)
        rw [h1]
        exact Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ i)
      have hif_ne : (i.factorial : ZMod p) ≠ 0 := fun h => hif_ndvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
      have h3ne := zz0n hp3
      have hden_ne : (((s * i.choose r : ℕ) : ZMod p)) ≠ 0 := by
        intro h0
        have hdvd : p ∣ s * i.choose r := (ZMod.natCast_eq_zero_iff _ _).mp h0
        have hfd : p ∣ i.factorial := by
          rw [← hfac_rel]
          have : i.choose r * r.factorial * (s * (s - 1).factorial) =
              (s * i.choose r) * (r.factorial * (s - 1).factorial) := by ring
          rw [this]; exact dvd_mul_of_dvd_left hdvd _
        have := (Fact.out : p.Prime).dvd_factorial.mp hfd; omega
      have hfac_z : (i.choose r : ZMod p) * (r.factorial : ZMod p) *
          ((s : ZMod p) * ((s - 1).factorial : ZMod p)) = (i.factorial : ZMod p) := by
        have h := congr_arg (Nat.cast (R := ZMod p)) hfac_rel
        push_cast at h; exact h
      have h3exp : (3 : ZMod p) * (3 : ZMod p) ^ r * (3 : ZMod p) ^ (s - 1) = (3 : ZMod p) ^ i := by
        rw [mul_assoc, ← pow_add, ← pow_succ']
        congr 1; omega
      have hneg : (-1 : ZMod p) ^ i * (-1 : ZMod p) ^ r = (-1 : ZMod p) ^ s := by
        rw [← pow_add]
        have : i + r = s + 2 * r := by omega
        rw [this, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      have hden_ne' : (3 : ZMod p) * ((s * i.choose r : ℕ) : ZMod p) ≠ 0 := mul_ne_zero h3ne hden_ne
      rw [show (-3 : ZMod p) = (-1) * 3 by ring, mul_pow,
        show (3 : ZMod p)⁻¹ * ((-1 : ZMod p) ^ s * (3 : ZMod p) ^ i / ((s * i.choose r : ℕ) : ZMod p)) =
          ((-1 : ZMod p) ^ s * (3 : ZMod p) ^ i) / ((3 : ZMod p) * ((s * i.choose r : ℕ) : ZMod p)) by
          rw [inv_mul_eq_div, div_div, mul_comm ((s * i.choose r : ℕ) : ZMod p) (3 : ZMod p)],
        div_eq_div_iff hif_ne hden_ne']
      push_cast
      calc (-1 : ZMod p) ^ i * (((-1 : ZMod p) ^ r * (3 : ZMod p) ^ r * (r.factorial : ZMod p)) *
            ((3 : ZMod p) ^ (s - 1) * ((s - 1).factorial : ZMod p))) *
            ((3 : ZMod p) * ((s : ZMod p) * (i.choose r : ZMod p)))
          = ((-1 : ZMod p) ^ i * (-1 : ZMod p) ^ r) * ((3 : ZMod p) * (3 : ZMod p) ^ r * (3 : ZMod p) ^ (s - 1)) *
            ((i.choose r : ZMod p) * (r.factorial : ZMod p) * ((s : ZMod p) * ((s - 1).factorial : ZMod p))) := by ring
        _ = (-1 : ZMod p) ^ s * (3 : ZMod p) ^ i * (i.factorial : ZMod p) := by rw [hneg, h3exp, hfac_z]
    refine ⟨pInt_sum _ _ (fun i hi => (hterm i hi).1), ?_⟩
    rw [zz0a _ _ (fun i hi => (hterm i hi).1), sum_congr rfl (fun i hi => (hterm i hi).2),
      ← mul_sum]
    congr 1
    refine sum_bij (fun i _ => i - r) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Icc] at hi ⊢; omega
    · intro x hx y hy hxy; rw [mem_Icc] at hx hy; omega
    · intro s hs; rw [mem_Icc] at hs; exact ⟨r + s, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rw [mem_Icc] at hi
      rw [show r + (i - r) = i by omega]
  -- Piece 3: (Cn * C(n,r) * (-4)^r - 4^r) / p
  have hP3 : pInt p ((Cn * (n.choose r : ℚ) * (-4 : ℚ) ^ r - (4 : ℚ) ^ r) / (p : ℚ)) ∧
      reduceRat p ((Cn * (n.choose r : ℚ) * (-4 : ℚ) ^ r - (4 : ℚ) ^ r) / (p : ℚ)) =
        (3 : ZMod p)⁻¹ * (4 : ZMod p) ^ r *
          ((∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹) - (∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹)) := by
    have hch_fac : n.choose r * r.factorial * m.factorial = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ n)
      rwa [show n - r = m by omega] at this
    -- Rewrite Cn * C(n,r) * (-4)^r - 4^r via zz13 on Icc 1 r ⊕ Icc 1 m
    set P1 := ∏ j ∈ Icc 1 r, (-3 * (j : ℚ) + (p : ℚ) * 1)
    set P2 := ∏ j ∈ Icc 1 m, (3 * (j : ℚ) + (p : ℚ) * 1)
    set Q1 := ∏ j ∈ Icc 1 r, (-3 * (j : ℚ))
    set Q2 := ∏ j ∈ Icc 1 m, (3 * (j : ℚ))
    have hQ1 : Q1 = (-3 : ℚ) ^ r * (r.factorial : ℚ) := by
      dsimp only [Q1]
      rw [prod_mul_distrib, prod_const, Nat.card_Icc, show r + 1 - 1 = r by omega,
        zz0i]
    have hQ2 : Q2 = (3 : ℚ) ^ m * (m.factorial : ℚ) := by
      dsimp only [Q2]
      rw [prod_mul_distrib, prod_const, Nat.card_Icc, show m + 1 - 1 = m by omega,
        zz0i]
    have hQ12 : Q1 * Q2 * (n.choose r : ℚ) * (-4 : ℚ) ^ r =
        (4 : ℚ) ^ r * ((3 : ℚ) ^ n * (n.factorial : ℚ)) := by
      rw [hQ1, hQ2]
      have hch_q : (n.choose r : ℚ) * (r.factorial : ℚ) * (m.factorial : ℚ) = (n.factorial : ℚ) := by
        exact_mod_cast hch_fac
      have h34 : (-3 : ℚ) ^ r * (3 : ℚ) ^ m * (-4 : ℚ) ^ r = (4 : ℚ) ^ r * (3 : ℚ) ^ n := by
        rw [show (-3 : ℚ) = (-1) * 3 by norm_num, show (-4 : ℚ) = (-1) * 4 by norm_num,
          mul_pow, mul_pow]
        have hneg : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
        have h3n : (3 : ℚ) ^ r * (3 : ℚ) ^ m = (3 : ℚ) ^ n := by rw [← pow_add, show r + m = n by omega]
        calc (-1 : ℚ) ^ r * (3 : ℚ) ^ r * (3 : ℚ) ^ m * ((-1 : ℚ) ^ r * (4 : ℚ) ^ r)
            = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ r) * ((3 : ℚ) ^ r * (3 : ℚ) ^ m) * (4 : ℚ) ^ r := by ring
          _ = (4 : ℚ) ^ r * (3 : ℚ) ^ n := by rw [hneg, h3n]; ring
      calc (-3 : ℚ) ^ r * (r.factorial : ℚ) * ((3 : ℚ) ^ m * (m.factorial : ℚ)) *
            (n.choose r : ℚ) * (-4 : ℚ) ^ r
          = ((-3 : ℚ) ^ r * (3 : ℚ) ^ m * (-4 : ℚ) ^ r) *
            ((n.choose r : ℚ) * (r.factorial : ℚ) * (m.factorial : ℚ)) := by ring
        _ = (4 : ℚ) ^ r * ((3 : ℚ) ^ n * (n.factorial : ℚ)) := by rw [h34, hch_q]; ring
    have hP1P2 : (Cn * (n.choose r : ℚ) * (-4 : ℚ) ^ r - (4 : ℚ) ^ r) / (p : ℚ) =
        (((P1 - Q1) / (p : ℚ) * P2 + Q1 * ((P2 - Q2) / (p : ℚ))) *
          (n.choose r : ℚ) * (-4 : ℚ) ^ r) / ((3 ^ n * n.factorial : ℕ) : ℚ) := by
      have hCn_eq : Cn = (P1 * P2) / ((3 : ℚ) ^ n * (n.factorial : ℚ)) := by
        rw [hCn_prod]
        congr 1; congr 1
        · apply prod_congr rfl; intro j _; ring
        · apply prod_congr rfl; intro j _; ring
      rw [hCn_eq]
      have hden0 : ((3 : ℚ) ^ n * (n.factorial : ℚ)) ≠ 0 := by positivity
      push_cast
      field_simp [hden0, hp0_q]
      linear_combination hQ12
    rw [hP1P2]
    have hl1 := zz13 (p := p) (Icc 1 r)
      (fun j => -3 * (j : ℚ)) (fun _ => 1)
      (fun j _ => pInt_mul (zz12 p) (zz00 p j))
      (fun _ _ => pInt_one p)
      (fun j hj => by
        rw [mem_Icc] at hj
        rw [zz04 (zz12 p) (zz00 p j), zz17, zz03]
        exact mul_ne_zero (neg_ne_zero.mpr (zz0n hp3))
          (zz01 (by omega) (by omega)))
    have hl2 := zz13 (p := p) (Icc 1 m)
      (fun j => 3 * (j : ℚ)) (fun _ => 1)
      (fun j _ => pInt_mul (pInt_three p) (zz00 p j))
      (fun _ _ => pInt_one p)
      (fun j hj => by
        rw [mem_Icc] at hj
        rw [zz04 (pInt_three p) (zz00 p j), zz0r, zz03]
        exact mul_ne_zero (zz0n hp3) (zz01 (by omega) (by omega)))
    have hP2_int : pInt p P2 :=
      pInt_prod _ _
        (fun j _ => pInt_add (pInt_mul (pInt_three p) (zz00 p j))
          (pInt_mul (zz00 p p) (pInt_one p)))
    have hQ1_int : pInt p Q1 :=
      pInt_prod _ _
        (fun j _ => pInt_mul (zz12 p) (zz00 p j))
    have hnum_int : pInt p (((P1 - Q1) / (p : ℚ) * P2 + Q1 * ((P2 - Q2) / (p : ℚ))) *
        (n.choose r : ℚ) * (-4 : ℚ) ^ r) :=
      pInt_mul (pInt_mul (pInt_add (pInt_mul hl1.1 hP2_int) (pInt_mul hQ1_int hl2.1))
        (zz00 p _)) (pInt_pow (zz02 p) r)
    refine ⟨zz06 hnum_int hden_ndvd, ?_⟩
    rw [zz05 hnum_int hden_ndvd,
      zz04 (pInt_mul (pInt_add (pInt_mul hl1.1 hP2_int) (pInt_mul hQ1_int hl2.1))
        (zz00 p _)) (pInt_pow (zz02 p) r),
      zz04 (pInt_add (pInt_mul hl1.1 hP2_int) (pInt_mul hQ1_int hl2.1)) (zz00 p _),
      zz0h (pInt_mul hl1.1 hP2_int) (pInt_mul hQ1_int hl2.1),
      zz04 hl1.1 hP2_int, zz04 hQ1_int hl2.1,
      hl1.2, hl2.2, zz03, zz07 (zz02 p), zz0j]
    have hP2_red : reduceRat p P2 = ∏ j ∈ Icc 1 m, reduceRat p (3 * (j : ℚ)) := by
      rw [zz16 _ _ (fun j _ => pInt_add (pInt_mul (pInt_three p) (zz00 p j))
        (pInt_mul (zz00 p p) (pInt_one p)))]
      apply prod_congr rfl; intro j _
      rw [zz0h (pInt_mul (pInt_three p) (zz00 p j))
        (pInt_mul (zz00 p p) (pInt_one p)),
        zz04 (zz00 p p) (pInt_one p), zz03, ZMod.natCast_self,
        zero_mul, add_zero]
    have hQ1_red : reduceRat p Q1 = ∏ j ∈ Icc 1 r, reduceRat p (-3 * (j : ℚ)) :=
      zz16 _ _ (fun j _ => pInt_mul (zz12 p) (zz00 p j))
    have hQ12_red : (∏ j ∈ Icc 1 r, reduceRat p (-3 * (j : ℚ))) *
        (∏ j ∈ Icc 1 m, reduceRat p (3 * (j : ℚ))) *
        (n.choose r : ZMod p) * (-4 : ZMod p) ^ r =
        (4 : ZMod p) ^ r * ((3 ^ n * n.factorial : ℕ) : ZMod p) := by
      have hQ12_eq := congr_arg (reduceRat p) hQ12
      have hQ2_int : pInt p Q2 :=
        pInt_prod _ _
          (fun j _ => pInt_mul (pInt_three p) (zz00 p j))
      have hQ2_red : reduceRat p Q2 = ∏ j ∈ Icc 1 m, reduceRat p (3 * (j : ℚ)) :=
        zz16 _ _ (fun j _ => pInt_mul (pInt_three p) (zz00 p j))
      rw [zz04 (pInt_mul (pInt_mul hQ1_int hQ2_int) (zz00 p _)) (pInt_pow (zz02 p) r),
        zz04 (pInt_mul hQ1_int hQ2_int) (zz00 p _),
        zz04 hQ1_int hQ2_int, hQ1_red, hQ2_red, zz03,
        zz07 (zz02 p), zz0j,
        zz04 (pInt_pow (pInt_four p) r) (pInt_mul (pInt_pow (pInt_three p) n) (zz00 p _)),
        zz07 (pInt_four p), reduceRat_four,
        zz04 (pInt_pow (pInt_three p) n) (zz00 p _),
        zz07 (pInt_three p), zz0r, zz03] at hQ12_eq
      push_cast at hQ12_eq ⊢
      exact hQ12_eq
    have hs1 : ∑ j ∈ Icc 1 r, reduceRat p 1 / reduceRat p (-3 * (j : ℚ)) =
        -(3 : ZMod p)⁻¹ * ∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      rw [zz0e, zz04 (zz12 p) (zz00 p j),
        zz17, zz03, one_div, mul_inv, inv_neg]
    have hs2 : ∑ j ∈ Icc 1 m, reduceRat p 1 / reduceRat p (3 * (j : ℚ)) =
        (3 : ZMod p)⁻¹ * ∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      rw [zz0e, zz04 (pInt_three p) (zz00 p j),
        zz0r, zz03, one_div, mul_inv]
    rw [hP2_red, hQ1_red, hs1, hs2]
    have hden_ne : ((3 ^ n * n.factorial : ℕ) : ZMod p) ≠ 0 :=
      fun h => hden_ndvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
    rw [div_eq_iff hden_ne]
    calc ((∏ j ∈ Icc 1 r, reduceRat p (-3 * (j : ℚ))) * (-(3 : ZMod p)⁻¹ * ∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹) *
            (∏ j ∈ Icc 1 m, reduceRat p (3 * (j : ℚ))) +
          (∏ j ∈ Icc 1 r, reduceRat p (-3 * (j : ℚ))) *
            ((∏ j ∈ Icc 1 m, reduceRat p (3 * (j : ℚ))) * ((3 : ZMod p)⁻¹ * ∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹))) *
          (n.choose r : ZMod p) * (-4 : ZMod p) ^ r
        = ((∏ j ∈ Icc 1 r, reduceRat p (-3 * (j : ℚ))) * (∏ j ∈ Icc 1 m, reduceRat p (3 * (j : ℚ))) *
            (n.choose r : ZMod p) * (-4 : ZMod p) ^ r) *
          ((3 : ZMod p)⁻¹ * ((∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹) - ∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹)) := by ring
      _ = (3 : ZMod p)⁻¹ * (4 : ZMod p) ^ r *
          ((∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹) - ∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹) *
          ((3 ^ n * n.factorial : ℕ) : ZMod p) := by rw [hQ12_red]; ring
  -- Combine Pieces 1, 2, 3!
  rw [zz0v (pInt_add hP1.1 hP2.1) hP3.1, zz0h hP1.1 hP2.1, hP1.2, hP2.2, hP3.2]
  -- Simplify using zz14 m!
  have h4r_z : (4 : ZMod p) ^ r = ∑ i ∈ range (r + 1), (r.choose i : ZMod p) * (3 : ZMod p) ^ i := by
    have h := add_pow (3 : ZMod p) 1 r
    rw [show (3 : ZMod p) + 1 = 4 by ring] at h
    rw [h]; apply sum_congr rfl; intro i _; ring
  have hP1_simp : -(3 : ZMod p)⁻¹ * ∑ i ∈ range (r + 1),
      (r.choose i : ZMod p) * (3 : ZMod p) ^ i *
        ((∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹) - ∑ j ∈ Icc 1 (r - i), (j : ZMod p)⁻¹) =
      (3 : ZMod p)⁻¹ * ((∑ i ∈ range (r + 1), (r.choose i : ZMod p) * (3 : ZMod p) ^ i *
        (∑ j ∈ Icc 1 (r - i), (j : ZMod p)⁻¹)) -
        (4 : ZMod p) ^ r * (∑ j ∈ Icc 1 r, (j : ZMod p)⁻¹)) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, ← h4r_z]; ring
  rw [hP1_simp]
  -- Reduce zz14 m mod p!
  have hrat := congr_arg (reduceRat p) (zz14 m)
  rw [← hr] at hrat
  -- Check pInt of both sides of zz14 m
  have hH_int : ∀ k ≤ r, pInt p (∑ j ∈ Icc 1 k, (1 : ℚ) / (j : ℚ)) := fun k hk =>
    pInt_sum _ _ (fun j hj => zz06 (pInt_one p) (by
      rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))
  have hH_red : ∀ k ≤ r, reduceRat p (∑ j ∈ Icc 1 k, (1 : ℚ) / (j : ℚ)) =
      ∑ j ∈ Icc 1 k, (j : ZMod p)⁻¹ := fun k hk => by
    rw [zz0a _ _ (fun j hj => zz06 (pInt_one p) (by
      rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))]
    apply sum_congr rfl; intro j hj
    rw [zz05 (pInt_one p) (by
      rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega),
      zz0e, one_div]
  have hL1_int : pInt p (∑ i ∈ range (r + 1), (r.choose i : ℚ) * 3 ^ i *
      (∑ j ∈ Icc 1 (r - i), (1 : ℚ) / (j : ℚ))) :=
    pInt_sum _ _ (fun i _ => pInt_mul (pInt_mul (zz00 p _) (pInt_pow (pInt_three p) i))
      (hH_int _ (by omega)))
  have hL2_int : pInt p (∑ s ∈ Icc 1 m, ((-1 : ℚ) ^ s * 3 ^ (r + s)) / ((s * (r + s).choose r : ℕ) : ℚ)) :=
    pInt_sum _ _ (fun s hs => by
      rw [mem_Icc] at hs
      apply zz06 (pInt_mul (pInt_pow (zz08 p) s) (pInt_pow (pInt_three p) _))
      intro hdvd
      have hfac : (r + s).choose r * r.factorial * s.factorial = (r + s).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ r + s)
        rwa [Nat.add_sub_cancel_left] at this
      have hfd : p ∣ (r + s).factorial := by
        rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with hsd | hcd
        · have := Nat.le_of_dvd (by omega) hsd; omega
        · rw [← hfac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hcd _) _
      have := (Fact.out : p.Prime).dvd_factorial.mp hfd; omega)
  have hL3_int : pInt p (4 ^ r * (∑ j ∈ Icc 1 r, (1 : ℚ) / (j : ℚ))) :=
    pInt_mul (pInt_pow (pInt_four p) r) (hH_int r (le_refl r))
  rw [zz0v (pInt_add hL1_int hL2_int) hL3_int, zz0h hL1_int hL2_int,
    zz04 (pInt_pow (pInt_four p) r) (hH_int r (le_refl r)),
    zz07 (pInt_four p), reduceRat_four, hH_red r (le_refl r)] at hrat
  have hL1_red : reduceRat p (∑ i ∈ range (r + 1), (r.choose i : ℚ) * 3 ^ i *
      (∑ j ∈ Icc 1 (r - i), (1 : ℚ) / (j : ℚ))) =
      ∑ i ∈ range (r + 1), (r.choose i : ZMod p) * (3 : ZMod p) ^ i *
        (∑ j ∈ Icc 1 (r - i), (j : ZMod p)⁻¹) := by
    rw [zz0a _ _ (fun i _ => pInt_mul (pInt_mul (zz00 p _) (pInt_pow (pInt_three p) i))
      (hH_int _ (by omega)))]
    apply sum_congr rfl; intro i _
    rw [zz04 (pInt_mul (zz00 p _) (pInt_pow (pInt_three p) i)) (hH_int _ (by omega)),
      zz04 (zz00 p _) (pInt_pow (pInt_three p) i),
      zz03, zz07 (pInt_three p), zz0r, hH_red _ (by omega)]
  have hL2_red : reduceRat p (∑ s ∈ Icc 1 m, ((-1 : ℚ) ^ s * 3 ^ (r + s)) / ((s * (r + s).choose r : ℕ) : ℚ)) =
      ∑ s ∈ Icc 1 m, ((-1 : ZMod p) ^ s * (3 : ZMod p) ^ (r + s)) / ((s * (r + s).choose r : ℕ) : ZMod p) := by
    rw [zz0a]
    · apply sum_congr rfl; intro s hs
      rw [mem_Icc] at hs
      have hnd : ¬ (p ∣ s * (r + s).choose r) := by
        intro hdvd
        have hfac : (r + s).choose r * r.factorial * s.factorial = (r + s).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ r + s)
          rwa [Nat.add_sub_cancel_left] at this
        rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with hsd | hcd
        · have := Nat.le_of_dvd (by omega) hsd; omega
        · have := (Fact.out : p.Prime).dvd_factorial.mp (hfac ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hcd _) _)
          omega
      rw [zz05 (pInt_mul (pInt_pow (zz08 p) s) (pInt_pow (pInt_three p) _)) hnd,
        zz04 (pInt_pow (zz08 p) s) (pInt_pow (pInt_three p) _),
        zz07 (zz08 p), zz0z,
        zz07 (pInt_three p), zz0r]
    · intro s hs
      rw [mem_Icc] at hs
      apply zz06 (pInt_mul (pInt_pow (zz08 p) s) (pInt_pow (pInt_three p) _))
      intro hdvd
      have hfac : (r + s).choose r * r.factorial * s.factorial = (r + s).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ r + s)
        rwa [Nat.add_sub_cancel_left] at this
      rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with hsd | hcd
      · have := Nat.le_of_dvd (by omega) hsd; omega
      · have := (Fact.out : p.Prime).dvd_factorial.mp (hfac ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hcd _) _)
        omega
  rw [hL1_red, hL2_red] at hrat
  -- Evaluate RHS of hrat in ZMod p
  set RintQ : ℚ[X] := polyIntQ (∑ k ∈ Icc 1 (3 * m),
    C (-(((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k)) * X ^ (k - 1))
  have hRintQ_eq : RintQ = ∑ k ∈ Icc 1 (3 * m),
      C (-(((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k) / (k : ℚ)) * X ^ k := by
    dsimp only [RintQ]
    rw [zz0y]
    apply sum_congr rfl; intro k hk
    rw [mem_Icc] at hk
    rw [zz0o, zz19, show k - 1 + 1 = k by omega, ← mul_assoc, ← map_mul]
    congr 2; ring
  have hcoeff_map : ∀ k, reduceRat p (((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k) =
      (((1 - X) ^ r * (1 - 4 * X) ^ m : (ZMod p)[X]).coeff k) ∧
      pInt p (((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k) := by
    intro k
    set GZ : ℤ[X] := (1 - X) ^ r * (1 - 4 * X) ^ m
    have hGQ : ((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]) = GZ.map (Int.castRingHom ℚ) := by
      simp [GZ]
    have hGF : ((1 - X) ^ r * (1 - 4 * X) ^ m : (ZMod p)[X]) = GZ.map (Int.castRingHom (ZMod p)) := by
      simp [GZ]
    rw [hGQ, hGF, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ⟨zz15 _, zz1m p _⟩
  set P1poly : (ZMod p)[X] := ∑ k ∈ Icc 1 (3 * m),
    C (-(((1 - X) ^ r * (1 - 4 * X) ^ m : (ZMod p)[X]).coeff k) / (k : ZMod p)) * X ^ k
  have hRint_eval (x : ℚ) (hx : pInt p x) :
      pInt p (RintQ.eval x) ∧ reduceRat p (RintQ.eval x) = P1poly.eval (reduceRat p x) := by
    rw [hRintQ_eq, eval_finsetSum]
    have ht : ∀ k ∈ Icc 1 (3 * m),
        pInt p (-(((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k) / (k : ℚ) * x ^ k) ∧
        reduceRat p (-(((1 - X) ^ r * (1 - 4 * X) ^ m : ℚ[X]).coeff k) / (k : ℚ) * x ^ k) =
          -(((1 - X) ^ r * (1 - 4 * X) ^ m : (ZMod p)[X]).coeff k) / (k : ZMod p) *
            (reduceRat p x) ^ k := by
      intro k hk
      rw [mem_Icc] at hk
      have hnd : ¬ (p ∣ k) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
      have hc := hcoeff_map k
      refine ⟨pInt_mul (zz06 (pInt_neg hc.2) hnd) (pInt_pow hx k), ?_⟩
      rw [zz04 (zz06 (pInt_neg hc.2) hnd) (pInt_pow hx k),
        zz05 (pInt_neg hc.2) hnd, zz1n, hc.1, zz07 hx k]
    refine ⟨pInt_sum _ _ (fun k hk => by simpa [eval_mul, eval_C, eval_pow, eval_X] using (ht k hk).1), ?_⟩
    rw [zz0a _ _ (fun k hk => by simpa [eval_mul, eval_C, eval_pow, eval_X] using (ht k hk).1)]
    simp only [P1poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact sum_congr rfl (fun k hk => (ht k hk).2)
  have h1_int := hRint_eval 1 (pInt_one p)
  have h4ndvd : ¬ (p ∣ 4) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have hq_int := hRint_eval (1 / 4) (pInt_div_four (pInt_one p) h4ndvd)
  have hq_red : reduceRat p (1 / 4 : ℚ) = (4 : ZMod p)⁻¹ := by
    rw [reduceRat_div_four (pInt_one p) h4ndvd, zz0e, one_div]
  rw [zz04 (pInt_neg (pInt_pow (pInt_four p) r)) (pInt_sub h1_int.1 hq_int.1),
    zz1n, zz07 (pInt_four p), reduceRat_four,
    zz0v h1_int.1 hq_int.1, h1_int.2, hq_int.2, zz0e, hq_red] at hrat
  -- Now relate P1poly.eval 1 - P1poly.eval (4⁻¹) to H_{3m} via zz1e!
  set P0poly : (ZMod p)[X] := ∑ k ∈ Icc 1 (3 * m),
    C (-(((1 - 4 * X) ^ (3 * m) : (ZMod p)[X]).coeff k) / (k : ZMod p)) * X ^ k
  have hQdiff : P1poly.eval 1 - P1poly.eval ((4 : ZMod p)⁻¹) =
      P0poly.eval 1 - P0poly.eval ((4 : ZMod p)⁻¹) := by
    have hQ := zz1e (p := p) h3
    dsimp only at hQ
    have hsub : P1poly - P0poly =
        ∑ k ∈ Icc 1 (3 * m),
          C ((((1 - 4 * X) ^ (3 * m) - (1 - X) ^ (2 * m) * (1 - 4 * X) ^ m : (ZMod p)[X]).coeff k) /
            (k : ZMod p)) * X ^ k := by
      dsimp only [P1poly, P0poly]
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro k _
      rw [← sub_mul, ← map_sub, Polynomial.coeff_sub, hr]
      congr 1; ring
    have hev1 := congr_arg (Polynomial.eval (1 : ZMod p)) hsub
    have hevq := congr_arg (Polynomial.eval ((4 : ZMod p)⁻¹)) hsub
    simp only [eval_sub] at hev1 hevq
    linear_combination hev1 - hevq + hQ
  -- Compute P0poly.eval 1 - P0poly.eval (4⁻¹) = -sum_{k=1}^{3m} (-3)^k / k = -H_{3m}!
  have hP0_eval : P0poly.eval 1 - P0poly.eval ((4 : ZMod p)⁻¹) =
      -(∑ j ∈ Icc 1 (3 * m), (j : ZMod p)⁻¹) := by
    -- Over Q: sum_{k=1}^n -C(n,k)*(-4)^k / k * (1 - 4^{-k}) = -sum_{k=1}^n C(n,k)*(-4)^k/k + sum_{k=1}^n C(n,k)*(-1)^k/k
    -- By zz0d at x = -4 and x = -1:
    --   sum C(n,k)*(-4)^k/k = sum ((-3)^j - 1)/j
    --   sum C(n,k)*(-1)^k/k = sum (0^j - 1)/j = -H_n
    -- Wait: at x = -4, sum C(n,k)*(-4)^k/k = sum C(2k,k)/k = 0 mod p (Lemma A)!
    -- So P0poly.eval 1 - P0poly.eval (4⁻¹) = 0 + (-H_n) = -H_n!!
    have hcoeff0 : ∀ k ∈ Icc 1 (3 * m),
        (((1 - 4 * X) ^ (3 * m) : (ZMod p)[X]).coeff k) = ((3 * m).choose k : ZMod p) * (-4 : ZMod p) ^ k := by
      intro k hk
      rw [mem_Icc] at hk
      rw [sub_eq_add_neg, add_comm, add_pow, finsetSum_coeff]
      rw [sum_eq_single k]
      · have h4 : (-(4 * X) : (ZMod p)[X]) = C (-4 : ZMod p) * X := by
          rw [map_neg, map_ofNat]; ring
        rw [one_pow, mul_one, h4, mul_pow, ← map_pow, ← map_natCast C]
        rw [show (C ((-4 : ZMod p) ^ k) * X ^ k) * C ((3 * m).choose k : ZMod p) =
          C (((3 * m).choose k : ZMod p) * (-4 : ZMod p) ^ k) * X ^ k by rw [map_mul]; ring]
        rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
      · intro b _ hbk
        have h4 : (-(4 * X) : (ZMod p)[X]) = C (-4 : ZMod p) * X := by
          rw [map_neg, map_ofNat]; ring
        rw [one_pow, mul_one, h4, mul_pow, ← map_pow, ← map_natCast C]
        rw [show (C ((-4 : ZMod p) ^ b) * X ^ b) * C ((3 * m).choose b : ZMod p) =
          C (((3 * m).choose b : ZMod p) * (-4 : ZMod p) ^ b) * X ^ b by rw [map_mul]; ring]
        rw [coeff_C_mul, coeff_X_pow, if_neg hbk.symm, mul_zero]
      · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
    have h1 : P0poly.eval 1 = 0 := by
      simp only [P0poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      have ht : ∀ k ∈ Icc 1 (3 * m),
          -(((1 - 4 * X) ^ (3 * m) : (ZMod p)[X]).coeff k) / (k : ZMod p) =
            -(((2 * k).choose k : ZMod p) / (k : ZMod p)) := by
        intro k hk
        rw [hcoeff0 k hk, ← hn, mul_comm ((n.choose k : ZMod p)),
          ← zz0f (by omega) k (by have := (mem_Icc.mp hk).2; omega), neg_div]
      rw [sum_congr rfl ht, sum_neg_distrib, ← hn, zz0u hp3, neg_zero]
    have hq : P0poly.eval ((4 : ZMod p)⁻¹) = ∑ j ∈ Icc 1 (3 * m), (j : ZMod p)⁻¹ := by
      simp only [P0poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      have ht : ∀ k ∈ Icc 1 (3 * m),
          -(((1 - 4 * X) ^ (3 * m) : (ZMod p)[X]).coeff k) / (k : ZMod p) * ((4 : ZMod p)⁻¹) ^ k =
            -(((3 * m).choose k : ZMod p) * (-1 : ZMod p) ^ k / (k : ZMod p)) := by
        intro k hk
        rw [hcoeff0 k hk]
        have h4 : (-4 : ZMod p) ^ k * ((4 : ZMod p)⁻¹) ^ k = (-1 : ZMod p) ^ k := by
          rw [← mul_pow, show (-4 : ZMod p) * (4 : ZMod p)⁻¹ = -1 by
            rw [neg_mul, mul_inv_cancel₀ (zz1h (by omega))]]
        calc -(((3 * m).choose k : ZMod p) * (-4 : ZMod p) ^ k) / (k : ZMod p) * ((4 : ZMod p)⁻¹) ^ k
            = -(((3 * m).choose k : ZMod p) * ((-4 : ZMod p) ^ k * ((4 : ZMod p)⁻¹) ^ k) / (k : ZMod p)) := by ring
          _ = -(((3 * m).choose k : ZMod p) * (-1 : ZMod p) ^ k / (k : ZMod p)) := by rw [h4]
      rw [sum_congr rfl ht, sum_neg_distrib]
      have hQid := congr_arg (reduceRat p) (zz0d (3 * m) (-1))
      rw [zz0a _ _ (fun k hk => zz06 (pInt_mul (zz00 p _) (pInt_pow (zz08 p) k))
            (by rw [mem_Icc] at hk; intro h; have := Nat.le_of_dvd (by omega) h; omega)),
          zz0a _ _ (fun j hj => zz06 (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz08 p)) j) (pInt_one p))
            (by rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))] at hQid
      have hL_eq : ∑ k ∈ Icc 1 (3 * m), reduceRat p (((3 * m).choose k : ℚ) * (-1 : ℚ) ^ k / (k : ℚ)) =
          ∑ k ∈ Icc 1 (3 * m), ((3 * m).choose k : ZMod p) * (-1 : ZMod p) ^ k / (k : ZMod p) := by
        apply sum_congr rfl; intro k hk
        have hnd : ¬ (p ∣ k) := by rw [mem_Icc] at hk; intro h; have := Nat.le_of_dvd (by omega) h; omega
        rw [zz05 (pInt_mul (zz00 p _) (pInt_pow (zz08 p) k)) hnd,
          zz04 (zz00 p _) (pInt_pow (zz08 p) k),
          zz03, zz07 (zz08 p), zz0z]
      have hR_eq : ∑ j ∈ Icc 1 (3 * m), reduceRat p (((1 + (-1 : ℚ)) ^ j - 1) / (j : ℚ)) =
          -(∑ j ∈ Icc 1 (3 * m), (j : ZMod p)⁻¹) := by
        rw [← sum_neg_distrib]
        apply sum_congr rfl; intro j hj
        rw [mem_Icc] at hj
        have hnd : ¬ (p ∣ j) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
        rw [add_neg_cancel, zero_pow (by omega), zero_sub, zz05 (pInt_neg (pInt_one p)) hnd,
          zz1n, zz0e, neg_div, one_div]
      rw [hL_eq, hR_eq] at hQid
      rw [hQid, neg_neg]
    rw [h1, hq, zero_sub]
  -- Finish Part 1 using H_3m_add_H_2m_sub_H_m!
  have hHrel := H_3m_add_H_2m_sub_H_m (p := p) h3
  change (∑ j ∈ Icc 1 (3 * m), (j : ZMod p)⁻¹) +
    (∑ j ∈ Icc 1 (2 * m), (j : ZMod p)⁻¹) -
    (∑ j ∈ Icc 1 m, (j : ZMod p)⁻¹) = 0 at hHrel
  rw [← hr] at hHrel
  rw [hQdiff, hP0_eval] at hrat
  linear_combination (3 : ZMod p)⁻¹ * hrat + (3 : ZMod p)⁻¹ * (4 : ZMod p) ^ r * hHrel

/-! ### Section 9: Part 2 Proof -/

lemma sum_choose_div_k_sq_eq_double_Q (n : ℕ) (x : ℚ) :
    (∑ k ∈ Icc 1 n, (n.choose k : ℚ) * x ^ k / ((k : ℚ) ^ 2)) =
      ∑ j ∈ Icc 1 n, (1 / (j : ℚ)) * ∑ r ∈ Icc 1 j, ((1 + x) ^ r - 1) / (r : ℚ) := by
  set A : ℚ[X] := ∑ k ∈ Icc 1 n, C ((n.choose k : ℚ) / ((k : ℚ) ^ 2)) * X ^ k
  set B : ℚ[X] := ∑ j ∈ Icc 1 n, C (1 / (j : ℚ)) *
    ∑ r ∈ Icc 1 j, C (1 / (r : ℚ)) * ((1 + X) ^ r - 1)
  have hAB : A = B := by
    apply zz0b
    · apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : ℚ[X]) ≠ 0)
      have hA : X * Polynomial.derivative A =
          ∑ k ∈ Icc 1 n, C ((n.choose k : ℚ) / (k : ℚ)) * X ^ k := by
        simp only [A, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
          zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, mul_sum]
        apply sum_congr rfl; intro k hk
        rw [mem_Icc] at hk
        have hkpos : 0 < k := hk.1
        have hk0 : (k : ℚ) ≠ 0 := by positivity
        have hxk : (X : ℚ[X]) * X ^ (k - 1) = X ^ k := by
          cases k with | zero => omega | succ k' => simp [pow_succ']
        calc X * (C ((n.choose k : ℚ) / (k : ℚ) ^ 2) * (↑k * X ^ (k - 1)))
            = C ((n.choose k : ℚ) / (k : ℚ) ^ 2 * (k : ℚ)) * (X * X ^ (k - 1)) := by
              rw [map_mul, map_natCast]; ring
          _ = C ((n.choose k : ℚ) / (k : ℚ)) * X ^ k := by rw [hxk]; congr 2; field_simp [hk0]
      have hB : X * Polynomial.derivative B =
          ∑ j ∈ Icc 1 n, C (1 / (j : ℚ)) * ((1 + X) ^ j - 1) := by
        simp only [B, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
          zero_add, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
          Polynomial.derivative_one, Polynomial.derivative_X, zero_add, mul_one, sub_zero]
        rw [mul_sum]
        apply sum_congr rfl; intro j _
        have hinner : X * ∑ r ∈ Icc 1 j, C (1 / (r : ℚ)) * (C (r : ℚ) * (1 + X) ^ (r - 1)) =
            (1 + X) ^ j - 1 := by
          rw [mul_sum]
          have ht : ∀ r ∈ Icc 1 j,
              X * (C (1 / (r : ℚ)) * (C (r : ℚ) * (1 + X) ^ (r - 1))) =
                (1 + X) ^ r - (1 + X) ^ (r - 1) := by
            intro r hr
            rw [mem_Icc] at hr
            have hrpos : 0 < r := hr.1
            have hr0 : (r : ℚ) ≠ 0 := by positivity
            have hpow : (1 + X : ℚ[X]) ^ r = (1 + X) ^ (r - 1) * (1 + X) := by
              cases r with | zero => omega | succ r' => simp [pow_succ]
            calc X * (C (1 / (r : ℚ)) * (C (r : ℚ) * (1 + X) ^ (r - 1)))
                = C (1 / (r : ℚ) * (r : ℚ)) * (X * (1 + X) ^ (r - 1)) := by
                  rw [map_mul]; ring
              _ = X * (1 + X) ^ (r - 1) := by rw [one_div_mul_cancel hr0, map_one, one_mul]
              _ = (1 + X) ^ r - (1 + X) ^ (r - 1) := by rw [hpow]; ring
          rw [sum_congr rfl ht]
          have htel : ∀ m, ∑ r ∈ Icc 1 m, ((1 + X : ℚ[X]) ^ r - (1 + X) ^ (r - 1)) = (1 + X) ^ m - 1 := by
            intro m
            induction m with
            | zero => simp
            | succ m' ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
          exact htel j
        calc X * (C (1 / (j : ℚ)) * ∑ r ∈ Icc 1 j, C (1 / (r : ℚ)) * (C (r : ℚ) * (1 + X) ^ (r - 1)))
            = C (1 / (j : ℚ)) * (X * ∑ r ∈ Icc 1 j, C (1 / (r : ℚ)) * (C (r : ℚ) * (1 + X) ^ (r - 1))) := by ring
          _ = C (1 / (j : ℚ)) * ((1 + X) ^ j - 1) := by rw [hinner]
      rw [hA, hB]
      -- Equal by zz0d (evaluate at every rational point, or polynomial equality)
      apply Polynomial.funext
      intro t
      simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_add, eval_one]
      have h := zz0d n t
      convert h using 2 with k
      · ring
      · ring
    · simp only [A, B, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_add, eval_one]
      have hA0 : ∀ k ∈ Icc 1 n, (n.choose k : ℚ) / (k : ℚ) ^ 2 * (0 : ℚ) ^ k = 0 := by
        intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
      have hB0 : ∀ j ∈ Icc 1 n, 1 / (j : ℚ) * ∑ r ∈ Icc 1 j, 1 / (r : ℚ) * ((1 + 0 : ℚ) ^ r - 1) = 0 := by
        intro j _; simp
      rw [sum_eq_zero hA0, sum_eq_zero hB0]
  have hev := congr_arg (Polynomial.eval x) hAB
  simp only [A, B, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_add, eval_one] at hev
  convert hev using 2 with k
  · ring
  · congr 1; apply sum_congr rfl; intro r _; ring

lemma zz1a (n : ℕ) (x : ℚ) (hx0 : x ≠ 0) (hx1 : 1 + x ≠ 0) :
    let c := 1 + x
    let a := c / x
    let H : ℕ → ℚ := fun k => ∑ j ∈ Icc 1 k, (1 : ℚ) / (j : ℚ)
    let L1 : ℕ → ℚ → ℚ := fun k u => ∑ r ∈ Icc 1 k, u ^ r / (r : ℚ)
    (∑ k ∈ Icc 1 n, (∑ j ∈ Icc 1 k, x ^ j * (n.choose j : ℚ) / (j : ℚ)) /
      (x ^ k * (k : ℚ) * (n.choose k : ℚ))) =
    ∑ m ∈ Icc 1 n, (1 / (m : ℚ)) *
      ((H (n + 1) - H (n + 1 - m)) - (c ^ m - 1) / (((n + 1 : ℕ) : ℚ) * x ^ (n + 1)) +
        (c ^ m * (L1 (n + 1 - m) c + L1 (n + 1) a) - (L1 (n + 1) c + L1 (n + 1) a)) / c ^ (n + 1)) := by
  intro c a H L1
  -- Express LHS via zz1g: 1 / (k * C(n, k)) = (polyIntQ (X^{k-1} * (1-X)^{n-k})).eval 1
  have hbeta : ∀ k ∈ Icc 1 n,
      (1 : ℚ) / ((k : ℚ) * (n.choose k : ℚ)) =
        (polyIntQ (X ^ (k - 1) * (1 - X) ^ (n - k) : ℚ[X])).eval 1 := by
    intro k hk
    rw [mem_Icc] at hk
    rw [zz1g (k - 1) (n - k)]
    have h1 : k - 1 + (n - k) + 1 = n := by omega
    have h2 : k - 1 + (n - k) = n - 1 := by omega
    rw [h1, h2]
    have hch : n * (n - 1).choose (n - k) = k * n.choose k := by
      have hsym : (n - 1).choose (n - k) = (n - 1).choose (k - 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hsym]
      have hm := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hn1, hk1] at hm
      linarith
    have hch_q : ((n * (n - 1).choose (n - k) : ℕ) : ℚ) = (k : ℚ) * (n.choose k : ℚ) := by
      rw [hch]; push_cast; rfl
    rw [hch_q]
  -- Swap sums and collect into a single polyIntQ!
  set Integrand : ℚ[X] :=
    ∑ j ∈ Icc 1 n, C (x ^ j * (n.choose j : ℚ) / (j : ℚ)) *
      ∑ k ∈ Icc j n, C (x⁻¹ ^ k) * (X ^ (k - 1) * (1 - X) ^ (n - k))
  have hLHS_int : (∑ k ∈ Icc 1 n, (∑ j ∈ Icc 1 k, x ^ j * (n.choose j : ℚ) / (j : ℚ)) /
      (x ^ k * (k : ℚ) * (n.choose k : ℚ))) = (polyIntQ Integrand).eval 1 := by
    dsimp only [Integrand]
    rw [zz0y, eval_finsetSum]
    have hR : ∑ j ∈ Icc 1 n, (polyIntQ (C (x ^ j * (n.choose j : ℚ) / (j : ℚ)) *
        ∑ k ∈ Icc j n, C (x⁻¹ ^ k) * (X ^ (k - 1) * (1 - X) ^ (n - k)))).eval 1 =
        ∑ j ∈ Icc 1 n, ∑ k ∈ Icc j n,
          (x ^ j * (n.choose j : ℚ) / (j : ℚ)) / (x ^ k * (k : ℚ) * (n.choose k : ℚ)) := by
      apply sum_congr rfl; intro j hj
      rw [mem_Icc] at hj
      rw [zz0o, zz0y, eval_mul, eval_C, eval_finsetSum, mul_sum]
      apply sum_congr rfl; intro k hk
      rw [mem_Icc] at hk
      rw [zz0o, eval_mul, eval_C, ← hbeta k (mem_Icc.mpr ⟨by omega, hk.2⟩), inv_pow]
      ring
    rw [hR]
    -- Swap sums over 1 <= j <= k <= n
    have hL : ∑ k ∈ Icc 1 n, (∑ j ∈ Icc 1 k, x ^ j * (n.choose j : ℚ) / (j : ℚ)) /
        (x ^ k * (k : ℚ) * (n.choose k : ℚ)) =
        ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 1 k,
          (x ^ j * (n.choose j : ℚ) / (j : ℚ)) / (x ^ k * (k : ℚ) * (n.choose k : ℚ)) := by
      apply sum_congr rfl; intro k _; rw [sum_div]
    rw [hL]
    -- Both are sums over (j, k) with 1 <= j <= k <= n
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_sigma, mem_Icc, mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.1, hp.2.2.trans hp.1.2⟩, ⟨hp.2.2, hp.1.2⟩⟩
    · intro p1 _ p2 _ h; cases p1; cases p2; simp_all
    · intro q hq
      rw [mem_sigma, mem_Icc, mem_Icc] at hq
      exact ⟨⟨q.2, q.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq.1.1.trans hq.2.1, hq.2.2⟩, mem_Icc.mpr ⟨hq.1.1, hq.2.1⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [hLHS_int]
  -- Now construct the polynomial P_m(t) for each m in 1..n such that:
  --   t * (1 - a*t) * P_m(t) = (1-t)^{n+1-m} - (1-t)^{n+1} - (t/x)^{n+1} * (c^m - 1)
  -- and Integrand = sum_{m=1}^n C(1/m) * P_m!
  -- Actually, even cleaner: write P_m = P1_m + P2_m explicitly via partial fractions:
  --   P1_m(t) = ((1-t)^{n+1-m} - (1-t)^{n+1} - (t/x)^{n+1} * (c^m - 1)) / t  (explicit polynomial!)
  --   P2_m(t) = a * ((1-t)^{n+1-m} - (1-t)^{n+1} - (t/x)^{n+1} * (c^m - 1)) / (1 - a*t)  (explicit polynomial!)
  let P1 : ℕ → ℚ[X] := fun m =>
    (∑ r ∈ Icc (n + 2 - m) (n + 1), (1 - X) ^ (r - 1)) - C ((c ^ m - 1) / x ^ (n + 1)) * X ^ n
  let P2 : ℕ → ℚ[X] := fun m =>
    C (a / c ^ (n + 1)) *
      (C (c ^ m) * ((∑ r ∈ range (n + 1 - m), (C c * (1 - X)) ^ r) +
                     (∑ r ∈ range (n + 1), (C a * X) ^ r)) -
       ((∑ r ∈ range (n + 1), (C c * (1 - X)) ^ r) +
        (∑ r ∈ range (n + 1), (C a * X) ^ r)))
  -- Wait: check sign in P2!
  -- Recall w = 1 - a*t, so:
  --   1 - t = (1 + x*w)/c => c*(1 - t) = 1 + x*w
  --   t/x = (1 - w)/c => c*(t/x) = 1 - w = a*t!
  -- Wait: (c*(1-t))^k - 1 = (1 + x*w)^k - 1 is divisible by w = 1 - a*t:
  --   ((c*(1-t))^k - 1) / (1 - a*t) = ((1 + x*w)^k - 1) / w = x * sum_{r=0}^{k-1} (1 + x*w)^r
  --                                 = x * sum_{r=0}^{k-1} (c*(1-t))^r!
  --   And (1 - (a*t)^k) / (1 - a*t) = sum_{r=0}^{k-1} (a*t)^r!
  -- So N_m(t) / (1 - a*t) = (1/c^{n+1}) * [ c^m * (x * sum_{r=0}^{n-m} (c*(1-t))^r + sum_{r=0}^n (a*t)^r)
  --                                       - (x * sum_{r=0}^n (c*(1-t))^r + sum_{r=0}^n (a*t)^r) ]!
  let Q2 : ℕ → ℚ[X] := fun m =>
    C (a / c ^ (n + 1)) *
      (C (c ^ m) * (C x * (∑ r ∈ range (n + 1 - m), (C c * (1 - X)) ^ r) +
                     (∑ r ∈ range (n + 1), (C a * X) ^ r)) -
       (C x * (∑ r ∈ range (n + 1), (C c * (1 - X)) ^ r) +
        (∑ r ∈ range (n + 1), (C a * X) ^ r)))
  have hP_eq : Integrand = ∑ m ∈ Icc 1 n, C (1 / (m : ℚ)) * (P1 m + Q2 m) := by
    have hfactor_ne : X * (1 - C a * X : ℚ[X]) ≠ 0 := by
      apply mul_ne_zero Polynomial.X_ne_zero
      intro h; have := congr_arg (Polynomial.eval 0) h; norm_num at this
    apply mul_left_cancel₀ hfactor_ne
    -- Compute LHS: X * (1 - a*X) * Integrand
    have hL : X * (1 - C a * X) * Integrand =
        ∑ m ∈ Icc 1 n, C (1 / (m : ℚ)) *
          ((1 - X) ^ (n + 1 - m) - (1 - X) ^ (n + 1) - C ((c ^ m - 1) / x ^ (n + 1)) * X ^ (n + 1)) := by
      have hgeom : ∀ j ∈ Icc 1 n,
          X * (1 - C a * X) * ∑ k ∈ Icc j n, C (x⁻¹ ^ k) * (X ^ (k - 1) * (1 - X) ^ (n - k)) =
            C (x⁻¹ ^ j) * X ^ j * (1 - X) ^ (n + 1 - j) - C (x⁻¹ ^ (n + 1)) * X ^ (n + 1) := by
        intro j hj
        rw [mem_Icc] at hj
        have h1ma : (1 - C a * X : ℚ[X]) = (1 - X) - C x⁻¹ * X := by
          have ha_eq : a = 1 + x⁻¹ := by dsimp only [a, c]; field_simp [hx0]; ring
          rw [ha_eq, map_add, map_one]; ring
        rw [h1ma, mul_sum]
        have ht : ∀ k ∈ Icc j n,
            X * ((1 - X) - C x⁻¹ * X) * (C (x⁻¹ ^ k) * (X ^ (k - 1) * (1 - X) ^ (n - k))) =
              C (x⁻¹ ^ k) * X ^ k * (1 - X) ^ (n + 1 - k) -
              C (x⁻¹ ^ (k + 1)) * X ^ (k + 1) * (1 - X) ^ (n - k) := by
          intro k hk
          rw [mem_Icc] at hk
          have hxk : (X : ℚ[X]) * X ^ (k - 1) = X ^ k := by
            cases k with | zero => omega | succ k' => simp [pow_succ']
          have h1x : (1 - X : ℚ[X]) * (1 - X : ℚ[X]) ^ (n - k) = (1 - X : ℚ[X]) ^ (n + 1 - k) := by
            rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']
          rw [pow_succ, map_mul, pow_succ]
          calc X * ((1 - X) - C x⁻¹ * X) * (C (x⁻¹ ^ k) * (X ^ (k - 1) * (1 - X) ^ (n - k)))
              = C (x⁻¹ ^ k) * (X * X ^ (k - 1)) * ((1 - X) * (1 - X) ^ (n - k)) -
                C (x⁻¹ ^ k) * C x⁻¹ * ((X * X ^ (k - 1)) * X) * (1 - X) ^ (n - k) := by ring
            _ = C (x⁻¹ ^ k) * X ^ k * (1 - X) ^ (n + 1 - k) -
                C (x⁻¹ ^ k) * C x⁻¹ * (X ^ k * X) * (1 - X) ^ (n - k) := by rw [hxk, h1x]
        rw [sum_congr rfl ht]
        -- Telescoping sum from j to n
        have htel : ∀ r, j ≤ r → r ≤ n →
            ∑ k ∈ Icc j r, (C (x⁻¹ ^ k) * X ^ k * (1 - X) ^ (n + 1 - k) -
              C (x⁻¹ ^ (k + 1)) * X ^ (k + 1) * (1 - X) ^ (n - k)) =
            C (x⁻¹ ^ j) * X ^ j * (1 - X) ^ (n + 1 - j) -
            C (x⁻¹ ^ (r + 1)) * X ^ (r + 1) * (1 - X) ^ (n - r) := by
          intro r
          induction r with
          | zero => intro h1 _; omega
          | succ r' ih =>
            intro h1 h2
            by_cases hjeq : j = r' + 1
            · subst hjeq; simp
            · rw [Finset.sum_Icc_succ_top h1, ih (by omega) (by omega)]
              have : n + 1 - (r' + 1) = n - r' := by omega
              rw [this]; ring
        simpa using htel n hj.2 (le_refl n)
      dsimp only [Integrand]
      rw [mul_sum]
      have ht : ∀ j ∈ Icc 1 n,
          X * (1 - C a * X) * (C (x ^ j * (n.choose j : ℚ) / (j : ℚ)) *
            ∑ k ∈ Icc j n, C (x⁻¹ ^ k) * (X ^ (k - 1) * (1 - X) ^ (n - k))) =
            C ((n.choose j : ℚ) / (j : ℚ)) * X ^ j * (1 - X) ^ (n + 1 - j) -
            C ((n.choose j : ℚ) * x ^ j / (j : ℚ) / x ^ (n + 1)) * X ^ (n + 1) := by
        intro j hj
        calc X * (1 - C a * X) * (C (x ^ j * (n.choose j : ℚ) / (j : ℚ)) *
              ∑ k ∈ Icc j n, C (x⁻¹ ^ k) * (X ^ (k - 1) * (1 - X) ^ (n - k)))
            = C (x ^ j * (n.choose j : ℚ) / (j : ℚ)) *
              (X * (1 - C a * X) * ∑ k ∈ Icc j n, C (x⁻¹ ^ k) * (X ^ (k - 1) * (1 - X) ^ (n - k))) := by ring
          _ = C (x ^ j * (n.choose j : ℚ) / (j : ℚ)) *
              (C (x⁻¹ ^ j) * X ^ j * (1 - X) ^ (n + 1 - j) - C (x⁻¹ ^ (n + 1)) * X ^ (n + 1)) := by
              rw [hgeom j hj]
          _ = C ((n.choose j : ℚ) / (j : ℚ)) * X ^ j * (1 - X) ^ (n + 1 - j) -
              C ((n.choose j : ℚ) * x ^ j / (j : ℚ) / x ^ (n + 1)) * X ^ (n + 1) := by
              rw [mul_sub]
              congr 1
              · rw [← mul_assoc, ← mul_assoc, ← map_mul]
                congr 2; rw [inv_pow]; field_simp [hx0]
              · rw [← mul_assoc, ← map_mul]
                congr 2; rw [inv_pow]; field_simp [hx0]
      rw [sum_congr rfl ht, sum_sub_distrib]
      -- Simplify first sum using zz0d!
      have hfirst : ∑ j ∈ Icc 1 n, C ((n.choose j : ℚ) / (j : ℚ)) * X ^ j * (1 - X) ^ (n + 1 - j) =
          ∑ m ∈ Icc 1 n, C (1 / (m : ℚ)) * ((1 - X) ^ (n + 1 - m) - (1 - X) ^ (n + 1)) := by
        apply Polynomial.funext; intro t
        by_cases ht1 : 1 - t = 0
        · have ht_eq : t = 1 := by linarith
          subst ht_eq
          simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one,
            sub_self]
          have h1 : ∀ j ∈ Icc 1 n, (n.choose j : ℚ) / (j : ℚ) * 1 ^ j * (0 : ℚ) ^ (n + 1 - j) = 0 := by
            intro j hj; rw [mem_Icc] at hj; rw [zero_pow (by omega), mul_zero]
          have h2 : ∀ m ∈ Icc 1 n, 1 / (m : ℚ) * ((0 : ℚ) ^ (n + 1 - m) - (0 : ℚ) ^ (n + 1)) = 0 := by
            intro m hm; rw [mem_Icc] at hm; rw [zero_pow (by omega), zero_pow (by omega)]; ring
          rw [sum_eq_zero h1, sum_eq_zero h2]
        · simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
          have hid := zz0d n (t / (1 - t))
          have h1p : 1 + t / (1 - t) = (1 - t)⁻¹ := by field_simp [ht1]; ring
          rw [h1p] at hid
          have hmul := congr_arg (fun v => (1 - t) ^ (n + 1) * v) hid
          rw [mul_sum, mul_sum] at hmul
          have hL_eq : ∑ j ∈ Icc 1 n, (n.choose j : ℚ) / (j : ℚ) * t ^ j * (1 - t) ^ (n + 1 - j) =
              ∑ j ∈ Icc 1 n, (1 - t) ^ (n + 1) * ((n.choose j : ℚ) * (t / (1 - t)) ^ j / (j : ℚ)) := by
            apply sum_congr rfl; intro j hj
            rw [mem_Icc] at hj
            rw [div_pow]
            have hexp : (1 - t) ^ (n + 1) = (1 - t) ^ (n + 1 - j) * (1 - t) ^ j := by
              rw [← pow_add]; congr 1; omega
            rw [hexp]; field_simp [ht1]
          have hR_eq : ∑ j ∈ Icc 1 n, (1 - t) ^ (n + 1) * (((1 - t)⁻¹ ^ j - 1) / (j : ℚ)) =
              ∑ m ∈ Icc 1 n, 1 / (m : ℚ) * ((1 - t) ^ (n + 1 - m) - (1 - t) ^ (n + 1)) := by
            apply sum_congr rfl; intro j hj
            rw [mem_Icc] at hj
            rw [inv_pow]
            have hexp : (1 - t) ^ (n + 1) = (1 - t) ^ (n + 1 - j) * (1 - t) ^ j := by
              rw [← pow_add]; congr 1; omega
            rw [hexp]; field_simp [ht1]
          rw [hL_eq, hmul, hR_eq]
      have hsecond : ∑ j ∈ Icc 1 n, C ((n.choose j : ℚ) * x ^ j / (j : ℚ) / x ^ (n + 1)) * X ^ (n + 1) =
          ∑ m ∈ Icc 1 n, C (1 / (m : ℚ)) * (C ((c ^ m - 1) / x ^ (n + 1)) * X ^ (n + 1)) := by
        rw [← sum_mul, ← map_sum, ← sum_div, zz0d n x]
        rw [sum_div, map_sum, sum_mul]
        apply sum_congr rfl; intro m _
        rw [← mul_assoc, ← map_mul]; congr 2; dsimp only [c]; ring
      rw [hfirst, hsecond, ← sum_sub_distrib]
      apply sum_congr rfl; intro m _; ring
    -- Compute RHS: X * (1 - a*X) * sum C(1/m) * (P1 m + Q2 m)
    have hR : X * (1 - C a * X) * ∑ m ∈ Icc 1 n, C (1 / (m : ℚ)) * (P1 m + Q2 m) =
        ∑ m ∈ Icc 1 n, C (1 / (m : ℚ)) *
          ((1 - X) ^ (n + 1 - m) - (1 - X) ^ (n + 1) - C ((c ^ m - 1) / x ^ (n + 1)) * X ^ (n + 1)) := by
      rw [mul_sum]
      apply sum_congr rfl; intro m hm
      rw [mem_Icc] at hm
      -- Show X * P1 m = N_m and (1 - a*X) * Q2 m = a * N_m!
      set Nm : ℚ[X] := (1 - X) ^ (n + 1 - m) - (1 - X) ^ (n + 1) - C ((c ^ m - 1) / x ^ (n + 1)) * X ^ (n + 1)
      have hXP1 : X * P1 m = Nm := by
        dsimp only [P1, Nm]
        rw [mul_sub]
        congr 1
        · rw [mul_sum]
          have ht : ∀ r ∈ Icc (n + 2 - m) (n + 1),
              X * (1 - X : ℚ[X]) ^ (r - 1) = (1 - X : ℚ[X]) ^ (r - 1) - (1 - X : ℚ[X]) ^ r := by
            intro r hr; rw [mem_Icc] at hr
            have hpow : (1 - X : ℚ[X]) ^ r = (1 - X) ^ (r - 1) * (1 - X) := by
              cases r with | zero => omega | succ r' => simp [pow_succ]
            rw [hpow]; ring
          rw [sum_congr rfl ht]
          have htel : ∀ k, n + 2 - m ≤ k →
              ∑ r ∈ Icc (n + 2 - m) k, ((1 - X : ℚ[X]) ^ (r - 1) - (1 - X) ^ r) =
                (1 - X) ^ (n + 1 - m) - (1 - X) ^ k := by
            intro k
            induction k with
            | zero => intro h; omega
            | succ k' ih =>
              intro h
              by_cases heq : n + 2 - m = k' + 1
              · rw [heq, Finset.Icc_self, sum_singleton, show k' + 1 - 1 = k' by omega,
                  show n + 1 - m = k' by omega]
              · rw [Finset.sum_Icc_succ_top h, ih (by omega), show k' + 1 - 1 = k' by omega]; ring
          exact htel (n + 1) (by omega)
        · rw [show X ^ (n + 1) = X * X ^ n by rw [pow_succ']]; ring
      have h1aQ2 : (1 - C a * X) * Q2 m = C a * Nm := by
        dsimp only [Q2, Nm]
        have hg1 : ∀ k, (1 - C a * X) * (C x * ∑ r ∈ range k, (C c * (1 - X)) ^ r) =
            (C c * (1 - X)) ^ k - 1 := by
          intro k
          have hf : (1 - C a * X : ℚ[X]) * C x = C c * (1 - X) - 1 := by
            have hax : a * x = c := by dsimp only [a]; field_simp [hx0]
            have hc1 : c - 1 = x := by dsimp only [c]; ring
            calc (1 - C a * X) * C x = C x - C (a * x) * X := by rw [map_mul]; ring
              _ = C (c - 1) - C c * X := by rw [hax, hc1]
              _ = C c * (1 - X) - 1 := by rw [map_sub, map_one]; ring
          calc (1 - C a * X) * (C x * ∑ r ∈ range k, (C c * (1 - X)) ^ r)
              = ((1 - C a * X) * C x) * ∑ r ∈ range k, (C c * (1 - X)) ^ r := by ring
            _ = (C c * (1 - X) - 1) * ∑ r ∈ range k, (C c * (1 - X)) ^ r := by rw [hf]
            _ = (C c * (1 - X)) ^ k - 1 := by rw [mul_comm, geom_sum_mul]
        have hg2 : ∀ k, (1 - C a * X) * ∑ r ∈ range k, (C a * X) ^ r = 1 - (C a * X) ^ k := by
          intro k; rw [mul_comm, geom_sum_mul_neg]
        have hstep : (1 - C a * X) * (C (a / c ^ (n + 1)) *
            (C (c ^ m) * (C x * (∑ r ∈ range (n + 1 - m), (C c * (1 - X)) ^ r) +
                           (∑ r ∈ range (n + 1), (C a * X) ^ r)) -
             (C x * (∑ r ∈ range (n + 1), (C c * (1 - X)) ^ r) +
              (∑ r ∈ range (n + 1), (C a * X) ^ r)))) =
            C (a / c ^ (n + 1)) *
              (C (c ^ m) * ((C c * (1 - X)) ^ (n + 1 - m) - (C a * X) ^ (n + 1)) -
               ((C c * (1 - X)) ^ (n + 1) - (C a * X) ^ (n + 1))) := by
          have h1 := hg1 (n + 1 - m)
          have h2 := hg1 (n + 1)
          have h3 := hg2 (n + 1)
          linear_combination C (a / c ^ (n + 1)) * C (c ^ m) * (h1 + h3) - C (a / c ^ (n + 1)) * (h2 + h3)
        rw [hstep]
        simp only [mul_pow, ← map_pow]
        have hc_ne : c ^ (n + 1) ≠ 0 := pow_ne_zero _ hx1
        have hcm1 : C (a / c ^ (n + 1)) * (C (c ^ m) * C (c ^ (n + 1 - m))) = C a := by
          rw [← map_mul, ← map_mul]; congr 1
          rw [← pow_add, show m + (n + 1 - m) = n + 1 by omega]; field_simp [hc_ne]
        have hcn1 : C (a / c ^ (n + 1)) * C (c ^ (n + 1)) = C a := by
          rw [← map_mul]; congr 1; field_simp [hc_ne]
        have han1 : C (a / c ^ (n + 1)) * C (a ^ (n + 1)) = C a * C (1 / x ^ (n + 1)) := by
          rw [← map_mul, ← map_mul]; congr 1
          dsimp only [a]; rw [div_pow]; field_simp [hc_ne, hx0]
        have hcm_a : C (a / c ^ (n + 1)) * (C (c ^ m) * C (a ^ (n + 1))) =
            C a * C (c ^ m / x ^ (n + 1)) := by
          rw [← map_mul, ← map_mul, ← map_mul]; congr 1
          dsimp only [a]; rw [div_pow]; field_simp [hc_ne, hx0]
        have hsub_c : C ((c ^ m - 1) / x ^ (n + 1)) = C (c ^ m / x ^ (n + 1)) - C (1 / x ^ (n + 1)) := by
          rw [← map_sub]; congr 1; ring
        rw [hsub_c]
        linear_combination (1 - X) ^ (n + 1 - m) * hcm1 - (1 - X) ^ (n + 1) * hcn1 -
          X ^ (n + 1) * hcm_a + X ^ (n + 1) * han1
      have hcomb : X * (1 - C a * X) * (P1 m + Q2 m) = Nm := by
        linear_combination (1 - C a * X) * hXP1 + X * h1aQ2
      calc X * (1 - C a * X) * (C (1 / (m : ℚ)) * (P1 m + Q2 m))
          = C (1 / (m : ℚ)) * (X * (1 - C a * X) * (P1 m + Q2 m)) := by ring
        _ = C (1 / (m : ℚ)) * Nm := by rw [hcomb]
    rw [hL, hR]
  rw [hP_eq, zz0y, eval_finsetSum]
  apply sum_congr rfl; intro m hm
  rw [mem_Icc] at hm
  rw [zz0o, polyIntQ_add, eval_mul, eval_add, eval_C]
  congr 1
  -- Evaluate (polyIntQ (P1 m)).eval 1 and (polyIntQ (Q2 m)).eval 1!
  have hP1_ev : (polyIntQ (P1 m)).eval 1 =
      (H (n + 1) - H (n + 1 - m)) - (c ^ m - 1) / (((n + 1 : ℕ) : ℚ) * x ^ (n + 1)) := by
    dsimp only [P1]
    rw [polyIntQ_sub, zz0y, zz0o, zz19, eval_sub, eval_finsetSum,
      eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_X, one_pow, mul_one]
    congr 1
    · have ht : ∀ r ∈ Icc (n + 2 - m) (n + 1),
          (polyIntQ ((1 - X : ℚ[X]) ^ (r - 1))).eval 1 = 1 / (r : ℚ) := by
        intro r hr
        rw [mem_Icc] at hr
        have h := zz1g 0 (r - 1)
        simp only [pow_zero, one_mul, zero_add, Nat.choose_self, mul_one,
          show r - 1 + 1 = r by omega] at h
        exact h
      rw [sum_congr rfl ht]
      dsimp only [H]
      have hU : Icc 1 (n + 1) = Icc 1 (n + 1 - m) ∪ Icc (n + 2 - m) (n + 1) := by
        ext r; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 (n + 1 - m)) (Icc (n + 2 - m) (n + 1)) := by
        rw [disjoint_left]; intro r h1 h2; rw [mem_Icc] at h1 h2; omega
      rw [hU, sum_union hdisj]; ring
    · ring
  have hQ2_ev : (polyIntQ (Q2 m)).eval 1 =
      (c ^ m * (L1 (n + 1 - m) c + L1 (n + 1) a) - (L1 (n + 1) c + L1 (n + 1) a)) / c ^ (n + 1) := by
    dsimp only [Q2]
    have hint_c : ∀ k, (polyIntQ (C x * ∑ r ∈ range k, (C c * (1 - X)) ^ r)).eval 1 =
        (x / c) * L1 k c := by
      intro k
      rw [zz0o, zz0y, eval_mul, eval_C, eval_finsetSum]
      have ht : ∀ r ∈ range k, (polyIntQ ((C c * (1 - X)) ^ r)).eval 1 =
          c ^ r / ((r + 1 : ℕ) : ℚ) := by
        intro r _
        rw [mul_pow, ← map_pow, zz0o, eval_mul, eval_C]
        have h := zz1g 0 r
        simp only [pow_zero, one_mul, zero_add, Nat.choose_self, mul_one] at h
        rw [h]; ring
      rw [sum_congr rfl ht]
      dsimp only [L1]
      have hre : ∑ r ∈ range k, c ^ r / ((r + 1 : ℕ) : ℚ) =
          (1 / c) * ∑ r ∈ Icc 1 k, c ^ r / (r : ℚ) := by
        rw [mul_sum]
        refine sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
        · intro r hr; rw [mem_range] at hr; rw [mem_Icc]; omega
        · intro u _ v _ huv; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
        · intro r _
          have hc0 : c ≠ 0 := hx1
          rw [pow_succ]; field_simp [hc0]
      rw [hre]; ring
    have hint_a : ∀ k, (polyIntQ (∑ r ∈ range k, (C a * X) ^ r)).eval 1 =
        (1 / a) * L1 k a := by
      intro k
      rw [zz0y, eval_finsetSum]
      have ht : ∀ r ∈ range k, (polyIntQ ((C a * X) ^ r)).eval 1 =
          a ^ r / ((r + 1 : ℕ) : ℚ) := by
        intro r _
        rw [mul_pow, ← map_pow, zz0o, zz19, eval_mul, eval_mul, eval_C, eval_C,
          eval_pow, eval_X, one_pow, mul_one]; ring
      rw [sum_congr rfl ht]
      dsimp only [L1]
      have ha0 : a ≠ 0 := div_ne_zero hx1 hx0
      rw [mul_sum]
      refine sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [mem_range] at hr; rw [mem_Icc]; omega
      · intro u _ v _ huv; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
      · intro r _
        rw [pow_succ]; field_simp [ha0]
    rw [zz0o, polyIntQ_sub, zz0o, polyIntQ_add, polyIntQ_add,
      eval_mul, eval_sub, eval_mul, eval_add, eval_add, eval_C, eval_C,
      hint_c, hint_c, hint_a]
    have ha_xc : a * (x / c) = 1 := by dsimp only [a, c]; field_simp [hx0, hx1]
    have ha_inv : a * (1 / a) = 1 := by
      have ha0 : a ≠ 0 := div_ne_zero hx1 hx0
      field_simp [ha0]
    have hc_ne : c ^ (n + 1) ≠ 0 := pow_ne_zero _ hx1
    field_simp [hc_ne]
    linear_combination (c ^ m * L1 (n + 1 - m) c - L1 (n + 1) c) * ha_xc +
      (c ^ m * L1 (n + 1) a - L1 (n + 1) a) * ha_inv
  rw [hP1_ev, hQ2_ev]

lemma poly_G_add_G_one_sub {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    let H : ℕ → ZMod p := fun k => ∑ j ∈ Icc 1 k, (j : ZMod p)⁻¹
    let G : (ZMod p)[X] := ∑ k ∈ Icc 1 (p - 1), C (H (k - 1) / (k : ZMod p)) * X ^ k
    let L2 : (ZMod p)[X] := ∑ k ∈ Icc 1 (p - 1), C (((k : ZMod p) ^ 2)⁻¹) * X ^ k
    G + G.comp (1 - X) = -(L2 + L2.comp (1 - X)) := by
  intro H G L2
  set L1 : (ZMod p)[X] := ∑ k ∈ Icc 1 (p - 1), C ((k : ZMod p)⁻¹) * X ^ k
  -- First show L1.comp (1 - X) = L1!
  have hL1_sym : L1.comp (1 - X) = L1 := by
    have hL1_bin : L1 = ∑ k ∈ Icc 1 (p - 1), C ((-1 : ZMod p) ^ (k - 1) * ((p.choose k / p : ℕ) : ZMod p)) * X ^ k := by
      dsimp only [L1]
      apply sum_congr rfl; intro k hk
      have h := sum_Icc_choose_p_div_p (p := p) (by omega) (0 : ZMod p) k hk
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
      rw [h]
      have hneg : (-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1) = 1 := by
        rw [← mul_pow]; norm_num
      congr 1; rw [div_eq_mul_inv, ← mul_assoc, hneg, one_mul]
    -- Lift to ℤ[X]: p * (1 - X)^p ... i.e. L1_Z(X) = (1 - X^p - (1-X)^p)/p satisfies L1_Z(1 - X) = L1_Z(X)!
    set L1Z : ℤ[X] := ∑ k ∈ Icc 1 (p - 1), C ((-1 : ℤ) ^ (k - 1) * ((p.choose k / p : ℕ) : ℤ)) * X ^ k
    have hpL1Z : C (p : ℤ) * L1Z = 1 - X ^ p - (1 - X) ^ p := by
      have hpow : (1 - X : ℤ[X]) ^ p = 1 - X ^ p +
          ∑ k ∈ Icc 1 (p - 1), (-1 : ℤ[X]) ^ k * X ^ k * (p.choose k : ℤ[X]) := by
        rw [sub_eq_add_neg, add_comm, add_pow]
        have hsplit : range (p + 1) = insert 0 (insert p (Icc 1 (p - 1))) := by
          ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hsplit, sum_insert (by simp; omega), sum_insert (by simp; omega)]
        have hp_odd : Odd p := Nat.odd_iff.mpr (zz09 (by omega))
        simp only [pow_zero, one_pow, one_mul, mul_one, Nat.choose_zero_right, Nat.choose_self,
          Nat.cast_one]
        rw [neg_pow, hp_odd.neg_one_pow, neg_one_mul]
        have hterm : ∀ k ∈ Icc 1 (p - 1),
            (-X : ℤ[X]) ^ k * (p.choose k : ℤ[X]) = (-1 : ℤ[X]) ^ k * X ^ k * (p.choose k : ℤ[X]) := by
          intro k _; rw [neg_pow]
        rw [sum_congr rfl hterm]
        ring
      rw [hpow, mul_sum]
      have ht : ∀ k ∈ Icc 1 (p - 1),
          C (p : ℤ) * (C ((-1 : ℤ) ^ (k - 1) * ((p.choose k / p : ℕ) : ℤ)) * X ^ k) =
            -((-1 : ℤ[X]) ^ k * X ^ k * (p.choose k : ℤ[X])) := by
        intro k hk
        rw [mem_Icc] at hk
        have hdvd : p ∣ p.choose k := (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
        have heq : (p : ℤ) * ((p.choose k / p : ℕ) : ℤ) = (p.choose k : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        have hneg : (-1 : ℤ[X]) ^ k = -((-1 : ℤ[X]) ^ (k - 1)) := by
          cases k with | zero => omega | succ k' => simp [pow_succ]
        rw [← mul_assoc, ← map_mul, show (p : ℤ) * ((-1 : ℤ) ^ (k - 1) * ((p.choose k / p : ℕ) : ℤ)) =
          (-1 : ℤ) ^ (k - 1) * ((p : ℤ) * ((p.choose k / p : ℕ) : ℤ)) by ring, heq,
          map_mul, map_pow, map_neg, map_one, map_natCast, hneg]
        ring
      rw [sum_congr rfl ht, sum_neg_distrib]
      ring
    have hL1Z_sym : L1Z.comp (1 - X) = L1Z := by
      have hp0 : (C (p : ℤ) : ℤ[X]) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      apply mul_left_cancel₀ hp0
      have hcomp := congr_arg (fun P => P.comp (1 - X)) hpL1Z
      simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.one_comp,
        Polynomial.pow_comp, Polynomial.X_comp, sub_sub_cancel] at hcomp
      rw [hcomp, hpL1Z]; ring
    have hmap : L1Z.map (Int.castRingHom (ZMod p)) = L1 := by
      rw [hL1_bin]
      dsimp only [L1Z]
      rw [Polynomial.map_sum]
      apply sum_congr rfl; intro k _
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    have h1m : (1 - X : (ZMod p)[X]) = (1 - X : ℤ[X]).map (Int.castRingHom (ZMod p)) := by simp
    rw [← hmap, h1m, ← Polynomial.map_comp, hL1Z_sym]
  -- Derivatives: (1 - X) * G' = L1, X * L2' = L1
  have hGder : (1 - X) * Polynomial.derivative G = L1 := by
    have hG' : Polynomial.derivative G = ∑ k ∈ Icc 1 (p - 1), C (H (k - 1)) * X ^ (k - 1) := by
      simp only [G, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_pow, Polynomial.derivative_X, mul_one]
      apply sum_congr rfl; intro k hk
      rw [mem_Icc] at hk
      have hk_ne : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
      calc C (H (k - 1) / (k : ZMod p)) * (↑k * X ^ (k - 1))
          = C (H (k - 1) / (k : ZMod p) * (k : ZMod p)) * X ^ (k - 1) := by
            rw [map_mul, map_natCast]; ring
        _ = C (H (k - 1)) * X ^ (k - 1) := by rw [div_mul_cancel₀ _ hk_ne]
    rw [hG', sub_mul, one_mul, mul_sum]
    have hshift : ∑ k ∈ Icc 1 (p - 1), C (H (k - 1)) * X ^ (k - 1) =
        ∑ k ∈ Icc 1 (p - 2), C (H k) * X ^ k := by
      have hsplit : Icc 1 (p - 1) = insert 1 (Icc 2 (p - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hH0 : H 0 = 0 := by simp [H]
      rw [show 1 - 1 = 0 by omega, hH0, map_zero, zero_mul, zero_add]
      refine sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Icc] at hk ⊢; omega
      · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
      · intro b hb; rw [mem_Icc] at hb; exact ⟨b + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; rfl
    have hshift2 : ∑ k ∈ Icc 1 (p - 1), X * (C (H (k - 1)) * X ^ (k - 1)) =
        ∑ k ∈ Icc 1 (p - 1), C (H (k - 1)) * X ^ k := by
      apply sum_congr rfl; intro k hk
      rw [mem_Icc] at hk
      have hxk : (X : (ZMod p)[X]) * X ^ (k - 1) = X ^ k := by
        cases k with | zero => omega | succ k' => simp [pow_succ']
      calc X * (C (H (k - 1)) * X ^ (k - 1)) = C (H (k - 1)) * (X * X ^ (k - 1)) := by ring
        _ = C (H (k - 1)) * X ^ k := by rw [hxk]
    rw [hshift, hshift2]
    have hHp1 : H (p - 1) = 0 := zz0s (by omega)
    have hadd_top : ∑ k ∈ Icc 1 (p - 2), C (H k) * X ^ k = ∑ k ∈ Icc 1 (p - 1), C (H k) * X ^ k := by
      rw [show Icc 1 (p - 1) = insert (p - 1) (Icc 1 (p - 2)) by ext k; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp; omega), hHp1, map_zero, zero_mul, zero_add]
    rw [hadd_top, ← sum_sub_distrib]
    dsimp only [L1]
    apply sum_congr rfl; intro k hk
    rw [mem_Icc] at hk
    have hHdiff : H k - H (k - 1) = (k : ZMod p)⁻¹ := by
      dsimp only [H]
      rw [show Icc 1 k = insert k (Icc 1 (k - 1)) by ext j; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp; omega)]; ring
    rw [← sub_mul, ← map_sub, hHdiff]
  have hL2der : X * Polynomial.derivative L2 = L1 := by
    simp only [L2, L1, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
      zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, mul_sum]
    apply sum_congr rfl; intro k hk
    rw [mem_Icc] at hk
    have hk_ne : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
    have hxk : (X : (ZMod p)[X]) * X ^ (k - 1) = X ^ k := by
      cases k with | zero => omega | succ k' => simp [pow_succ']
    calc X * (C (((k : ZMod p) ^ 2)⁻¹) * (↑k * X ^ (k - 1)))
        = C (((k : ZMod p) ^ 2)⁻¹ * (k : ZMod p)) * (X * X ^ (k - 1)) := by
          rw [map_mul, map_natCast]; ring
      _ = C ((k : ZMod p)⁻¹) * X ^ k := by rw [hxk]; congr 2; field_simp [hk_ne]
  -- Apply zz1d!
  have hGdeg : G.natDegree < p := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨(Fact.out : p.Prime).pos, fun k hk => ?_⟩
    rw [mem_Icc] at hk
    calc (C _ * X ^ k).natDegree ≤ (C _).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ < p := by omega
  have hL2deg : L2.natDegree < p := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨(Fact.out : p.Prime).pos, fun k hk => ?_⟩
    rw [mem_Icc] at hk
    calc (C _ * X ^ k).natDegree ≤ (C _).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ < p := by omega
  have hdeg_comp (P : (ZMod p)[X]) (hP : P.natDegree < p) : (P.comp (1 - X)).natDegree < p := by
    calc (P.comp (1 - X)).natDegree ≤ P.natDegree * (1 - X : (ZMod p)[X]).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ (by compute_degree!)
      _ < p := by omega
  apply zz1d
  · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hGdeg (hdeg_comp G hGdeg))
  · rw [Polynomial.natDegree_neg]
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hL2deg (hdeg_comp L2 hL2deg))
  · -- Multiply by X * (1 - X) to compare derivatives!
    have hne : X * (1 - X : (ZMod p)[X]) ≠ 0 := by
      apply mul_ne_zero Polynomial.X_ne_zero
      intro h; have := congr_arg (Polynomial.eval 0) h; norm_num at this
    apply mul_left_cancel₀ hne
    have hd1 : Polynomial.derivative (1 - X : (ZMod p)[X]) = -1 := by simp
    simp only [Polynomial.derivative_add, Polynomial.derivative_neg, Polynomial.derivative_comp, hd1,
      mul_neg, mul_one]
    have hG_comp : X * (Polynomial.derivative G).comp (1 - X) = L1 := by
      have hc := congr_arg (fun P => P.comp (1 - X)) hGder
      simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp,
        sub_sub_cancel] at hc
      rw [hc, hL1_sym]
    have hL2_comp : (1 - X) * (Polynomial.derivative L2).comp (1 - X) = L1 := by
      have hc := congr_arg (fun P => P.comp (1 - X)) hL2der
      simp only [Polynomial.mul_comp, Polynomial.X_comp] at hc
      rw [hc, hL1_sym]
    linear_combination X * hGder - (1 - X) * hG_comp + (1 - X) * hL2der - X * hL2_comp
  · -- Evaluate at 0: G(0) = 0, L2(0) = 0, L2(1) = H2(p-1) = 0, G(1) = (H(p-1)^2 - H2(p-1))/2 = 0!
    simp only [eval_add, eval_neg, eval_comp, eval_sub, eval_one, eval_X, sub_zero]
    have hG0 : G.eval 0 = 0 := by
      simp only [G, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply sum_eq_zero; intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
    have hL20 : L2.eval 0 = 0 := by
      simp only [L2, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply sum_eq_zero; intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
    have hL21 : L2.eval 1 = 0 := by
      simp only [L2, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      exact zz0x hp3
    have hG1 : G.eval 1 = 0 := by
      simp only [G, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      have h2G : 2 * ∑ k ∈ Icc 1 (p - 1), H (k - 1) / (k : ZMod p) =
          (H (p - 1)) ^ 2 - ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ := by
        have hstep : ∀ N, 2 * ∑ k ∈ Icc 1 N, H (k - 1) / (k : ZMod p) =
            (H N) ^ 2 - ∑ k ∈ Icc 1 N, ((k : ZMod p) ^ 2)⁻¹ := by
          intro N
          induction N with
          | zero => simp [H]
          | succ N' ih =>
            rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), mul_add, ih]
            have hHN : H (N' + 1) = H N' + ((N' + 1 : ℕ) : ZMod p)⁻¹ := by
              dsimp only [H]; rw [Finset.sum_Icc_succ_top (by omega)]
            rw [hHN, Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]; ring
        exact hstep (p - 1)
      dsimp only [H] at h2G
      rw [zz0s (by omega), zz0x hp3] at h2G
      have : 2 * ∑ k ∈ Icc 1 (p - 1), H (k - 1) / (k : ZMod p) = 0 := by simpa using h2G
      exact (mul_eq_zero.mp this).resolve_left (zz0m (by omega))
    rw [hG0, hG1, hL20, hL21]; ring

lemma H2_sixth_eq_five_H2_third {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ j ∈ Icc 1 (p / 6), ((j : ZMod p) ^ 2)⁻¹) =
      5 * (∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹) := by
  have hp_odd := zz09 (by omega : 2 < p)
  have h3ndvd : ¬ (3 ∣ p) := by
    intro hd; rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  set a := p / 3
  set b := p / 6
  set n := (p - 1) / 2
  have ha_eq : a = 2 * b ∨ a = 2 * b + 1 := by omega
  have h2_ne := zz0m (p := p) (by omega)
  have h4_ne := zz1h (p := p) (by omega)
  -- Split Icc 1 a into even (2*j for j in 1..b) and odd (2*j+1 for j in 0..a-b-1)
  have hsplit : ∑ k ∈ Icc 1 a, ((k : ZMod p) ^ 2)⁻¹ =
      (4 : ZMod p)⁻¹ * (∑ j ∈ Icc 1 b, ((j : ZMod p) ^ 2)⁻¹) +
      (∑ j ∈ range (a - b), (((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹) := by
    have hpart : Icc 1 a = (Icc 1 b).image (fun j => 2 * j) ∪ (range (a - b)).image (fun j => 2 * j + 1) := by
      ext k; simp only [mem_Icc, mem_union, mem_image, mem_range]
      constructor
      · intro hk
        by_cases he : k % 2 = 0
        · left; exact ⟨k / 2, ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨k / 2, by omega, by omega⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
    have hdisj : Disjoint ((Icc 1 b).image (fun j => 2 * j)) ((range (a - b)).image (fun j => 2 * j + 1)) := by
      rw [disjoint_left]; intro k h1 h2
      rw [mem_image] at h1 h2
      rcases h1 with ⟨j1, _, rfl⟩; rcases h2 with ⟨j2, _, h⟩; omega
    rw [hpart, sum_union hdisj, sum_image (fun x _ y _ h => by omega),
      sum_image (fun x _ y _ h => by omega)]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    push_cast; rw [mul_pow, mul_inv, show (2 : ZMod p) ^ 2 = 4 by norm_num]
  -- Pair odd 2*j+1 with p - (2*j+1) = 2*(n - j) where n - j runs over Icc (a + 1) n!
  have hodd : ∑ j ∈ range (a - b), (((2 * j + 1 : ℕ) : ZMod p) ^ 2)⁻¹ =
      (4 : ZMod p)⁻¹ * ∑ k ∈ Icc (a + 1) n, ((k : ZMod p) ^ 2)⁻¹ := by
    rw [mul_sum]
    refine sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
    · intro x hx y hy hxy; rw [mem_range] at hx hy; omega
    · intro k hk; rw [mem_Icc] at hk; exact ⟨n - k, mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [mem_range] at hj
      have hrel : ((2 * j + 1 : ℕ) : ZMod p) = -((2 : ZMod p) * ((n - j : ℕ) : ZMod p)) := by
        have : 2 * j + 1 + 2 * (n - j) = p := by omega
        have hz : ((2 * j + 1 + 2 * (n - j) : ℕ) : ZMod p) = 0 := by rw [this, ZMod.natCast_self]
        push_cast at hz ⊢; linear_combination hz
      rw [hrel, neg_sq, mul_pow, mul_inv, show (2 : ZMod p) ^ 2 = 4 by norm_num]
  have htail : ∑ k ∈ Icc (a + 1) n, ((k : ZMod p) ^ 2)⁻¹ = -(∑ k ∈ Icc 1 a, ((k : ZMod p) ^ 2)⁻¹) := by
    have hU : Icc 1 n = Icc 1 a ∪ Icc (a + 1) n := by ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 a) (Icc (a + 1) n) := by
      rw [disjoint_left]; intro k h1 h2; rw [mem_Icc] at h1 h2; omega
    have hall := zz0w (p := p) hp3
    rw [show (p - 1) / 2 = n from rfl, hU, sum_union hdisj] at hall
    linear_combination hall
  rw [hodd, htail] at hsplit
  have h4mul : (4 : ZMod p) * (∑ k ∈ Icc 1 a, ((k : ZMod p) ^ 2)⁻¹) =
      (∑ j ∈ Icc 1 b, ((j : ZMod p) ^ 2)⁻¹) - (∑ k ∈ Icc 1 a, ((k : ZMod p) ^ 2)⁻¹) := by
    have h := congr_arg (fun v => (4 : ZMod p) * v) hsplit
    field_simp [h4_ne] at h
    simp only [one_div] at h
    linear_combination h
  linear_combination -h4mul

set_option maxHeartbeats 800000 in
lemma sum_choose_div_k_sq_eq_H2_third {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ k ∈ Icc 1 ((p - 1) / 2), ((2 * k).choose k : ZMod p) / ((k : ZMod p) ^ 2)) =
      ∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹ := by
  set n := (p - 1) / 2
  have h2n : 2 * n = p - 1 := by
    have := zz09 (by omega : 2 < p); omega
  set H : ℕ → ZMod p := fun k => ∑ j ∈ Icc 1 k, (j : ZMod p)⁻¹
  set F : (ZMod p)[X] := ∑ k ∈ Icc 1 n, C (((2 * k).choose k : ZMod p) / (k : ZMod p)) * X ^ k
  set F2 : (ZMod p)[X] := ∑ k ∈ Icc 1 n, C (((2 * k).choose k : ZMod p) / ((k : ZMod p) ^ 2)) * X ^ k
  -- First recall (1 + X) * tildeP p F = 2 * sum_{m=1}^{p-1} (-1)^{m-1} / m * X^m
  -- Hence tildeP p F = 2 * sum_{k=1}^{p-1} (-1)^{k-1} H k * X^k!
  set TF : (ZMod p)[X] := ∑ k ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (k - 1) * H k) * X ^ k
  have hTF_eq : tildeP p F = TF := by
    -- Prove (1 + X) * tildeP p F = (1 + X) * TF
    have h1pX_ne : (1 + X : (ZMod p)[X]) ≠ 0 := by
      intro h; have := congr_arg (Polynomial.eval 0) h; norm_num at this
    apply mul_left_cancel₀ h1pX_ne
    -- Both have degree <= p, eval 0 = 0, and same derivative, and eval (-1) = 0!
    set S : (ZMod p)[X] := ∑ m ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * X ^ m
    have hTF_S : (1 + X) * TF = S := by
      rw [add_mul, one_mul, mul_sum]
      have hHp1 : H (p - 1) = 0 := zz0s (by omega)
      have hXTF : ∑ k ∈ Icc 1 (p - 1), X * (C (2 * (-1 : ZMod p) ^ (k - 1) * H k) * X ^ k) =
          ∑ k ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (k - 2) * H (k - 1)) * X ^ k := by
        have htop : Icc 1 (p - 1) = insert (p - 1) (Icc 1 (p - 2)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        conv_lhs => rw [htop, sum_insert (by simp; omega), hHp1, mul_zero, map_zero, zero_mul, mul_zero, zero_add]
        have hbot : Icc 1 (p - 1) = insert 1 (Icc 2 (p - 1)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        conv_rhs => rw [hbot, sum_insert (by simp)]
        have hH0 : H 0 = 0 := by simp [H]
        rw [show 1 - 1 = 0 by omega, hH0, mul_zero, map_zero, zero_mul, zero_add]
        refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Icc] at hk ⊢; omega
        · intro a _ b _ h; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [mem_Icc] at hk
          rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega, pow_succ']
          ring
      rw [hXTF, ← sum_add_distrib]
      dsimp only [S]
      apply sum_congr rfl; intro k hk
      rw [mem_Icc] at hk
      rw [← add_mul, ← map_add]
      congr 2
      by_cases hk1 : k = 1
      · subst hk1; simp [H]
      · have hneg : (-1 : ZMod p) ^ (k - 2) = -((-1 : ZMod p) ^ (k - 1)) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ]; ring
        have hHdiff : H k - H (k - 1) = (k : ZMod p)⁻¹ := by
          dsimp only [H]
          rw [show Icc 1 k = insert k (Icc 1 (k - 1)) by ext j; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp; omega)]; ring
        rw [hneg, div_eq_mul_inv]
        linear_combination 2 * (-1 : ZMod p) ^ (k - 1) * hHdiff
    rw [hTF_S]
    -- Show (1 + X) * tildeP p F = S (exact same argument as zz0u)
    have hFcoeff : ∀ k ∈ Icc 1 n, F.coeff k = ((2 * k).choose k : ZMod p) / (k : ZMod p) := by
      intro k hk
      simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hnot; exact absurd hk hnot
    have hSdeg : S.natDegree < p := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨(Fact.out : p.Prime).pos, fun m hm => ?_⟩
      rw [mem_Icc] at hm
      calc (C _ * X ^ m).natDegree ≤ (C _).natDegree + (X ^ m).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + m := by simp
        _ < p := by omega
    have hS0 : S.eval 0 = 0 := by
      simp only [S, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply sum_eq_zero; intro m hm; rw [mem_Icc] at hm; rw [zero_pow (by omega), mul_zero]
    have hder : Polynomial.derivative ((1 + X) * tildeP p F) = Polynomial.derivative S := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : (ZMod p)[X]) ≠ 0)
      rw [zz0p (by omega) F]
      have hsum1 : ∑ k ∈ Icc 1 n, C ((k : ZMod p) * F.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k) =
          (1 - X) ^ (p - 1) - (1 + X) ^ (p - 1) := by
        have hterm : ∀ k ∈ Icc 1 n,
            C ((k : ZMod p) * F.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k) =
              C ((n.choose k : ZMod p)) * ((-4 * X) ^ k * ((1 + X) ^ 2) ^ (n - k)) := by
          intro k hk
          rw [mem_Icc] at hk
          have hk_ne : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
          rw [hFcoeff k (mem_Icc.mpr hk), mul_div_cancel₀ _ hk_ne,
            zz0f (by omega) k hk.2]
          have hexp : p - 1 - 2 * k = 2 * (n - k) := by omega
          rw [hexp, pow_mul, mul_pow, map_mul, map_pow, map_neg, map_ofNat]; ring
        rw [sum_congr rfl hterm]
        have hbin : ((-4 * X) + (1 + X) ^ 2 : (ZMod p)[X]) ^ n =
            ∑ k ∈ range (n + 1), C (n.choose k : ZMod p) * ((-4 * X) ^ k * ((1 + X) ^ 2) ^ (n - k)) := by
          rw [add_pow]; apply sum_congr rfl; intro k _; rw [map_natCast]; ring
        have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
          ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hsplit, sum_insert (by simp)] at hbin
        simp only [Nat.choose_zero_right, Nat.cast_one, map_one, pow_zero, one_mul, Nat.sub_zero] at hbin
        have hlhs : ((-4 * X) + (1 + X) ^ 2 : (ZMod p)[X]) ^ n = (1 - X) ^ (p - 1) := by
          rw [show (-4 * X + (1 + X) ^ 2 : (ZMod p)[X]) = (1 - X) ^ 2 by ring, ← pow_mul, h2n]
        have h0 : ((1 + X : (ZMod p)[X]) ^ 2) ^ n = (1 + X) ^ (p - 1) := by rw [← pow_mul, h2n]
        rw [hlhs, h0] at hbin; linear_combination -hbin
      rw [hsum1]
      have h1mX : (1 - X : (ZMod p)[X]) * (1 - X) ^ (p - 1) = 1 - X ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega), sub_pow_char, one_pow]
      have h1pX : (1 + X : (ZMod p)[X]) ^ (p - 1) = ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j := by
        rw [add_comm, add_pow, show p - 1 + 1 = p by omega]
        apply sum_congr rfl; intro j hj
        have hj_le : j ≤ p - 1 := by have := mem_range.mp hj; omega
        have hch : ((p - 1).choose j : (ZMod p)[X]) = (-1 : (ZMod p)[X]) ^ j := by
          have := congr_arg C (zz1l (p := p) j hj_le)
          simpa using this
        rw [one_pow, mul_one, hch]; ring
      have hrhs : X * Polynomial.derivative S =
          ∑ m ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (m - 1)) * X ^ m := by
        simp only [S, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, mul_sum]
        apply sum_congr rfl; intro m hm
        rw [mem_Icc] at hm
        have hm_ne : (m : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        have hxm : (X : (ZMod p)[X]) * X ^ (m - 1) = X ^ m := by
          cases m with | zero => omega | succ m' => simp [pow_succ']
        calc X * (C (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p)) * (↑m * X ^ (m - 1)))
            = C (2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p) * (m : ZMod p)) * (X * X ^ (m - 1)) := by
              rw [map_mul, map_natCast]; ring
          _ = C (2 * (-1 : ZMod p) ^ (m - 1)) * X ^ m := by rw [div_mul_cancel₀ _ hm_ne, hxm]
      rw [hrhs, mul_sub, h1mX, h1pX]
      -- Same coefficient check as zz0u:
      have htel : (1 - X) * ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j =
          1 - X ^ p - ∑ m ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (m - 1)) * X ^ m := by
        have h1 : (1 - X) * ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j =
            (∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j) -
            (∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ (j + 1)) := by
          rw [sub_mul, one_mul, mul_sum]
          congr 1; apply sum_congr rfl; intro j _; rw [pow_succ']; ring
        rw [h1]
        have hs1 : ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ j =
            1 + ∑ m ∈ Icc 1 (p - 1), (-1 : (ZMod p)[X]) ^ m * X ^ m := by
          rw [show range p = insert 0 (Icc 1 (p - 1)) by ext k; simp only [mem_range, mem_insert, mem_Icc]; omega,
            sum_insert (by simp)]; simp
        have hs2 : ∑ j ∈ range p, (-1 : (ZMod p)[X]) ^ j * X ^ (j + 1) =
            X ^ p + ∑ m ∈ Icc 1 (p - 1), (-1 : (ZMod p)[X]) ^ (m - 1) * X ^ m := by
          rw [show range p = insert (p - 1) (range (p - 1)) by ext k; simp only [mem_range, mem_insert]; omega,
            sum_insert (by simp)]
          have heven : Even (p - 1) := Nat.even_iff.mpr (by have := zz09 (by omega : 2 < p); omega)
          rw [heven.neg_one_pow, one_mul, show p - 1 + 1 = p by omega]
          congr 1
          refine sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
          · intro a _ b _ h; omega
          · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_range.mpr (by omega), by omega⟩
          · intro j _; simp
        rw [hs1, hs2]
        have hcomb : (∑ m ∈ Icc 1 (p - 1), (-1 : (ZMod p)[X]) ^ m * X ^ m) -
            (∑ m ∈ Icc 1 (p - 1), (-1 : (ZMod p)[X]) ^ (m - 1) * X ^ m) =
            -(∑ m ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (m - 1)) * X ^ m) := by
          rw [← sum_sub_distrib, ← sum_neg_distrib]
          apply sum_congr rfl; intro m hm
          rw [mem_Icc] at hm
          have hneg : (-1 : (ZMod p)[X]) ^ m = -((-1 : (ZMod p)[X]) ^ (m - 1)) := by
            cases m with | zero => omega | succ m' => simp [pow_succ]
          rw [hneg, map_mul, map_ofNat, map_pow, map_neg, map_one]; ring
        linear_combination hcomb
      rw [htel]; ring
    have hdeg_lhs : ((1 + X) * tildeP p F).natDegree ≤ p := by
      calc ((1 + X) * tildeP p F).natDegree
          ≤ (1 + X : (ZMod p)[X]).natDegree + (tildeP p F).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + (p - 1) := Nat.add_le_add (by compute_degree!) (zz1b (by omega) F)
        _ = p := by omega
    have hpoly := zz0g hdeg_lhs hSdeg hder
      (by simp [zz1j, hS0])
    have hc0 : ((1 + X) * tildeP p F).coeff p = 0 := by
      have hev := congr_arg (Polynomial.eval (-1 : ZMod p)) hpoly
      simp only [eval_mul, eval_add, eval_one, eval_X, add_neg_cancel, zero_mul, eval_C, eval_pow] at hev
      have hSm1 : S.eval (-1) = 0 := by
        simp only [S, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
        have ht : ∀ m ∈ Icc 1 (p - 1),
            2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p) * (-1 : ZMod p) ^ m = (-2 : ZMod p) * (m : ZMod p)⁻¹ := by
          intro m hm; rw [mem_Icc] at hm
          have hpow : (-1 : ZMod p) ^ (m - 1) * (-1 : ZMod p) ^ m = -1 := by
            rw [← pow_add]; exact (show Odd (m - 1 + m) from ⟨m - 1, by omega⟩).neg_one_pow
          calc 2 * (-1 : ZMod p) ^ (m - 1) / (m : ZMod p) * (-1 : ZMod p) ^ m
              = 2 * ((-1 : ZMod p) ^ (m - 1) * (-1 : ZMod p) ^ m) * (m : ZMod p)⁻¹ := by rw [div_eq_mul_inv]; ring
            _ = (-2 : ZMod p) * (m : ZMod p)⁻¹ := by rw [hpow]; ring
        rw [sum_congr rfl ht, ← mul_sum, zz0s (by omega), mul_zero]
      have hp_odd : Odd p := Nat.odd_iff.mpr (zz09 (by omega))
      rw [hSm1, zero_add, hp_odd.neg_one_pow, mul_neg_one] at hev
      exact neg_eq_zero.mp hev.symm
    rw [hc0, map_zero, zero_mul, add_zero] at hpoly
    exact hpoly
  -- Now prove (1 + X) * tildeP p F2 = S2!
  set S2 : (ZMod p)[X] := ∑ k ∈ Icc 1 (p - 1),
    C ((-1 : ZMod p) ^ (k - 1) * (2 * ((k : ZMod p) ^ 2)⁻¹ + 4 * H (k - 1) / (k : ZMod p))) * X ^ k
  have hS2_eq : (1 + X) * tildeP p F2 = S2 := by
    have hF2coeff : ∀ k ∈ Icc 1 n, F2.coeff k = ((2 * k).choose k : ZMod p) / ((k : ZMod p) ^ 2) := by
      intro k hk
      simp only [F2, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hnot; exact absurd hk hnot
    have hFcoeff : ∀ k ∈ Icc 1 n, F.coeff k = ((2 * k).choose k : ZMod p) / (k : ZMod p) := by
      intro k hk
      simp only [F, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hnot; exact absurd hk hnot
    have hS2deg : S2.natDegree < p := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨(Fact.out : p.Prime).pos, fun k hk => ?_⟩
      rw [mem_Icc] at hk
      calc (C _ * X ^ k).natDegree ≤ (C _).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + k := by
          rw [Polynomial.natDegree_C]
          exact Nat.add_le_add (le_refl 0) (Polynomial.natDegree_X_pow_le k)
        _ < p := by omega
    have hS20 : S2.eval 0 = 0 := by
      simp only [S2, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      apply sum_eq_zero; intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
    have hder : Polynomial.derivative ((1 + X) * tildeP p F2) = Polynomial.derivative S2 := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero : (X : (ZMod p)[X]) ≠ 0)
      rw [zz0p (by omega) F2]
      have hsum_F : ∑ k ∈ Icc 1 n, C ((k : ZMod p) * F2.coeff k) * X ^ k * (1 + X) ^ (p - 1 - 2 * k) =
          tildeP p F := by
        unfold tildeP
        apply sum_congr rfl; intro k hk
        rw [mem_Icc] at hk
        have hk_ne : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        rw [hF2coeff k (mem_Icc.mpr hk), hFcoeff k (mem_Icc.mpr hk)]
        congr 2; field_simp [hk_ne]
      rw [hsum_F, hTF_eq]
      -- Compute (1 - X) * TF = X * S2'!
      have hXS2' : X * Polynomial.derivative S2 =
          ∑ k ∈ Icc 1 (p - 1),
            C ((-1 : ZMod p) ^ (k - 1) * (2 * (k : ZMod p)⁻¹ + 4 * H (k - 1))) * X ^ k := by
        simp only [S2, map_sum, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
          zero_add, Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, mul_sum]
        apply sum_congr rfl; intro k hk
        rw [mem_Icc] at hk
        have hk_ne : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        have hxk : (X : (ZMod p)[X]) * X ^ (k - 1) = X ^ k := by
          cases k with | zero => omega | succ k' => simp [pow_succ']
        calc X * (C ((-1 : ZMod p) ^ (k - 1) * (2 * ((k : ZMod p) ^ 2)⁻¹ + 4 * H (k - 1) / (k : ZMod p))) *
              (↑k * X ^ (k - 1)))
            = C ((-1 : ZMod p) ^ (k - 1) * (2 * ((k : ZMod p) ^ 2)⁻¹ + 4 * H (k - 1) / (k : ZMod p)) *
                (k : ZMod p)) * (X * X ^ (k - 1)) := by
              simp only [map_mul, map_natCast]; ring
          _ = C ((-1 : ZMod p) ^ (k - 1) * (2 * (k : ZMod p)⁻¹ + 4 * H (k - 1))) * X ^ k := by
              rw [hxk]; congr 2; field_simp [hk_ne]
      rw [hXS2', sub_mul, one_mul, mul_sum]
      have hHp1 : H (p - 1) = 0 := zz0s (by omega)
      have hXTF : ∑ k ∈ Icc 1 (p - 1), X * (C (2 * (-1 : ZMod p) ^ (k - 1) * H k) * X ^ k) =
          ∑ k ∈ Icc 1 (p - 1), C (2 * (-1 : ZMod p) ^ (k - 2) * H (k - 1)) * X ^ k := by
        have htop : Icc 1 (p - 1) = insert (p - 1) (Icc 1 (p - 2)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        conv_lhs => rw [htop, sum_insert (by simp; omega), hHp1, mul_zero, map_zero, zero_mul, mul_zero, zero_add]
        have hbot : Icc 1 (p - 1) = insert 1 (Icc 2 (p - 1)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        conv_rhs => rw [hbot, sum_insert (by simp)]
        have hH0 : H 0 = 0 := by simp [H]
        rw [show 1 - 1 = 0 by omega, hH0, mul_zero, map_zero, zero_mul, zero_add]
        refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_Icc] at hk ⊢; omega
        · intro a _ b _ h; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨b - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          rw [mem_Icc] at hk
          rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega, pow_succ']; ring
      rw [hXTF, ← sum_sub_distrib]
      apply sum_congr rfl; intro k hk
      rw [mem_Icc] at hk
      rw [← sub_mul, ← map_sub]
      congr 1
      by_cases hk1 : k = 1
      · subst hk1; simp [H]
      · have hneg : (-1 : ZMod p) ^ (k - 2) = -((-1 : ZMod p) ^ (k - 1)) := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this, pow_succ]; ring
        have hHk : H k = H (k - 1) + (k : ZMod p)⁻¹ := by
          dsimp only [H]
          rw [show Icc 1 k = insert k (Icc 1 (k - 1)) by ext j; simp only [mem_Icc, mem_insert]; omega,
            sum_insert (by simp; omega)]; ring
        rw [hneg, hHk]; ring
    have hdeg_lhs : ((1 + X) * tildeP p F2).natDegree ≤ p := by
      calc ((1 + X) * tildeP p F2).natDegree
          ≤ (1 + X : (ZMod p)[X]).natDegree + (tildeP p F2).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + (p - 1) := Nat.add_le_add (by compute_degree!) (zz1b (by omega) F2)
        _ = p := by omega
    have hpoly := zz0g hdeg_lhs hS2deg hder
      (by simp [zz1j, hS20])
    have hc0 : ((1 + X) * tildeP p F2).coeff p = 0 := by
      have hev := congr_arg (Polynomial.eval (-1 : ZMod p)) hpoly
      simp only [eval_mul, eval_add, eval_one, eval_X, add_neg_cancel, zero_mul, eval_C, eval_pow] at hev
      have hS2m1 : S2.eval (-1) = 0 := by
        simp only [S2, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
        have ht : ∀ k ∈ Icc 1 (p - 1),
            (-1 : ZMod p) ^ (k - 1) * (2 * ((k : ZMod p) ^ 2)⁻¹ + 4 * H (k - 1) / (k : ZMod p)) *
              (-1 : ZMod p) ^ k =
              -(2 * ((k : ZMod p) ^ 2)⁻¹ + 4 * (H (k - 1) / (k : ZMod p))) := by
          intro k hk; rw [mem_Icc] at hk
          have hpow : (-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ k = -1 := by
            rw [← pow_add]; exact (show Odd (k - 1 + k) from ⟨k - 1, by omega⟩).neg_one_pow
          calc (-1 : ZMod p) ^ (k - 1) * (2 * ((k : ZMod p) ^ 2)⁻¹ + 4 * H (k - 1) / (k : ZMod p)) *
                (-1 : ZMod p) ^ k
              = ((-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ k) *
                (2 * ((k : ZMod p) ^ 2)⁻¹ + 4 * (H (k - 1) / (k : ZMod p))) := by ring
            _ = -(2 * ((k : ZMod p) ^ 2)⁻¹ + 4 * (H (k - 1) / (k : ZMod p))) := by rw [hpow]; ring
        rw [sum_congr rfl ht, sum_neg_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
        have hstep : ∀ N, 2 * ∑ k ∈ Icc 1 N, H (k - 1) / (k : ZMod p) =
            (H N) ^ 2 - ∑ k ∈ Icc 1 N, ((k : ZMod p) ^ 2)⁻¹ := by
          intro N
          induction N with
          | zero => simp [H]
          | succ N' ih =>
            rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), mul_add, ih]
            have hHN : H (N' + 1) = H N' + ((N' + 1 : ℕ) : ZMod p)⁻¹ := by
              dsimp only [H]; rw [Finset.sum_Icc_succ_top (by omega)]
            rw [hHN, Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]; ring
        have h4G := congr_arg (fun v => (2 : ZMod p) * v) (hstep (p - 1))
        dsimp only [H] at h4G
        rw [zz0s (by omega)] at h4G
        rw [zz0x hp3] at h4G ⊢
        linear_combination -h4G
      have hp_odd : Odd p := Nat.odd_iff.mpr (zz09 (by omega))
      rw [hS2m1, zero_add, hp_odd.neg_one_pow, mul_neg_one] at hev
      exact neg_eq_zero.mp hev.symm
    rw [hc0, map_zero, zero_mul, add_zero] at hpoly
    exact hpoly
  -- Express S2 in terms of L2(-X) and G(-X)!
  set G : (ZMod p)[X] := ∑ k ∈ Icc 1 (p - 1), C (H (k - 1) / (k : ZMod p)) * X ^ k
  set L2 : (ZMod p)[X] := ∑ k ∈ Icc 1 (p - 1), C (((k : ZMod p) ^ 2)⁻¹) * X ^ k
  have hS2_GL2 : S2 = -2 * L2.comp (-X) - 4 * G.comp (-X) := by
    simp only [S2, L2, G, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, neg_mul, mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    apply sum_congr rfl; intro k hk
    rw [mem_Icc] at hk
    have hneg : (-X : (ZMod p)[X]) ^ k = C (-((-1 : ZMod p) ^ (k - 1))) * X ^ k := by
      rw [neg_pow, map_neg, map_pow, map_neg, map_one]
      have : (-1 : (ZMod p)[X]) ^ k = -((-1 : (ZMod p)[X]) ^ (k - 1)) := by
        cases k with | zero => omega | succ k' => simp [pow_succ]
      rw [this]
    rw [hneg]
    simp only [map_mul, map_add, map_neg, map_ofNat, div_eq_mul_inv]
    ring
  -- Evaluate hS2_eq at om p and (om p)^2 and ADD!
  have hF2deg : F2.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk => ?_⟩
    rw [mem_Icc] at hk
    calc (C _ * X ^ k).natDegree ≤ (C _).natDegree + (X ^ k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + k := by simp
      _ ≤ n := by omega
  have hF20 : F2.eval 0 = 0 := by
    simp only [F2, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    apply sum_eq_zero; intro k hk; rw [mem_Icc] at hk; rw [zero_pow (by omega), mul_zero]
  have hev1 := congr_arg (aeval (om p)) hS2_eq
  have hev2 := congr_arg (aeval ((om p) ^ 2)) hS2_eq
  rw [map_mul, aeval_tildeP (by omega) F2 hF2deg hF20 (om p) (-om p) (zz18 p),
    om_mul_neg_om_sq] at hev1
  rw [map_mul, aeval_tildeP (by omega) F2 hF2deg hF20 ((om p) ^ 2) (-(om p) ^ 2)
    (zz1f p), om_sq_mul_neg_om_sq_sq] at hev2
  have hlhs1 : aeval (om p) (1 + X : (ZMod p)[X]) * ((1 + om p) ^ (p - 1) * aeval 1 F2) =
      -(om p) ^ (2 * p) * algebraMap (ZMod p) (OmegaRing p) (F2.eval 1) := by
    rw [map_add, map_one, aeval_X, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), one_add_om, neg_pow]
    have hp_odd : Odd p := Nat.odd_iff.mpr (zz09 (by omega))
    rw [hp_odd.neg_one_pow, neg_one_mul, ← pow_mul]
    rw [Polynomial.aeval_def, ← map_one (algebraMap (ZMod p) (OmegaRing p)), Polynomial.eval₂_at_apply]
  have hlhs2 : aeval ((om p) ^ 2) (1 + X : (ZMod p)[X]) * ((1 + (om p) ^ 2) ^ (p - 1) * aeval 1 F2) =
      -(om p) ^ p * algebraMap (ZMod p) (OmegaRing p) (F2.eval 1) := by
    rw [map_add, map_one, aeval_X, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega), one_add_om_sq, neg_pow]
    have hp_odd : Odd p := Nat.odd_iff.mpr (zz09 (by omega))
    rw [hp_odd.neg_one_pow, neg_one_mul]
    rw [Polynomial.aeval_def, ← map_one (algebraMap (ZMod p) (OmegaRing p)), Polynomial.eval₂_at_apply]
  rw [hlhs1] at hev1
  rw [hlhs2] at hev2
  have hsum_lhs : (-(om p) ^ (2 * p) + -(om p) ^ p) = 1 := by
    have h3ndvd : ¬ (3 ∣ p) := by
      intro hd; rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have h := zz1i p p
    rw [if_neg h3ndvd] at h
    linear_combination -h
  have hadd : algebraMap (ZMod p) (OmegaRing p) (F2.eval 1) =
      aeval (om p) S2 + aeval ((om p) ^ 2) S2 := by
    calc algebraMap (ZMod p) (OmegaRing p) (F2.eval 1)
        = (-(om p) ^ (2 * p) + -(om p) ^ p) * algebraMap (ZMod p) (OmegaRing p) (F2.eval 1) := by
          rw [hsum_lhs, one_mul]
      _ = aeval (om p) S2 + aeval ((om p) ^ 2) S2 := by linear_combination hev1 + hev2
  -- Simplify RHS using poly_G_add_G_one_sub at z = -om p (note 1 - (-om p) = -(om p)^2)!
  rw [hS2_GL2] at hadd
  simp only [map_sub, map_mul, map_neg, map_ofNat, Polynomial.aeval_comp, aeval_X] at hadd
  have hG_sym := congr_arg (aeval (-om p)) (poly_G_add_G_one_sub (p := p) hp3)
  simp only [map_add, map_neg, Polynomial.aeval_comp, map_sub, map_one, aeval_X] at hG_sym
  have h1m : (1 - -om p : OmegaRing p) = -(om p) ^ 2 := by
    rw [sub_neg_eq_add, one_add_om]
  rw [h1m] at hG_sym
  have hF2_L2 : algebraMap (ZMod p) (OmegaRing p) (F2.eval 1) =
      2 * (aeval (-om p) L2 + aeval (-(om p) ^ 2) L2) := by
    linear_combination hadd - 4 * hG_sym
  -- Evaluate 2 * (L2(-om p) + L2(-(om p)^2)) explicitly using zz1i!
  have hL2_eval : 2 * (aeval (-om p) L2 + aeval (-(om p) ^ 2) L2) =
      algebraMap (ZMod p) (OmegaRing p) (∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹) := by
    simp only [L2, map_sum, map_mul, map_pow, aeval_C, aeval_X, ← sum_add_distrib]
    have ht : ∀ k ∈ Icc 1 (p - 1),
        algebraMap (ZMod p) (OmegaRing p) (((k : ZMod p) ^ 2)⁻¹) * (-om p) ^ k +
        algebraMap (ZMod p) (OmegaRing p) (((k : ZMod p) ^ 2)⁻¹) * (-(om p) ^ 2) ^ k =
        algebraMap (ZMod p) (OmegaRing p)
          (((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k * (if 3 ∣ k then 2 else -1)) := by
      intro k _
      have h1 : (-om p) ^ k = (-1 : OmegaRing p) ^ k * (om p) ^ k := neg_pow (om p) k
      have h2 : (-(om p) ^ 2) ^ k = (-1 : OmegaRing p) ^ k * (om p) ^ (2 * k) := by
        rw [neg_pow, ← pow_mul, mul_comm]
      rw [h1, h2]
      calc algebraMap (ZMod p) (OmegaRing p) (((k : ZMod p) ^ 2)⁻¹) * ((-1 : OmegaRing p) ^ k * (om p) ^ k) +
            algebraMap (ZMod p) (OmegaRing p) (((k : ZMod p) ^ 2)⁻¹) * ((-1 : OmegaRing p) ^ k * (om p) ^ (2 * k))
          = algebraMap (ZMod p) (OmegaRing p) (((k : ZMod p) ^ 2)⁻¹) * (-1 : OmegaRing p) ^ k *
              ((om p) ^ k + (om p) ^ (2 * k)) := by ring
        _ = algebraMap (ZMod p) (OmegaRing p)
              (((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k * (if 3 ∣ k then 2 else -1)) := by
            rw [zz1i p k]
            split_ifs <;> simp only [map_mul, map_pow, map_neg, map_one, map_ofNat]
    rw [sum_congr rfl ht, ← map_sum,
      show (2 : OmegaRing p) = algebraMap (ZMod p) (OmegaRing p) 2 by rw [map_ofNat],
      ← map_mul, ← map_sum]
    congr 1
    -- Split sum_{k=1}^{p-1} (-1)^k * (if 3|k then 2 else -1) / k^2 = 3 * sum_{3|k} (-1)^k / k^2 - sum (-1)^k / k^2
    have hsplit_3 : ∑ k ∈ Icc 1 (p - 1),
        ((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k * (if 3 ∣ k then (2 : ZMod p) else -1) =
        3 * (∑ k ∈ (Icc 1 (p - 1)).filter (3 ∣ ·), ((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k) -
        (∑ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k) := by
      have hite : ∀ k ∈ Icc 1 (p - 1),
          ((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k * (if 3 ∣ k then (2 : ZMod p) else -1) =
            (if 3 ∣ k then 3 * (((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k) else 0) -
            ((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k := by
        intro k _; split_ifs <;> ring
      rw [sum_congr rfl hite, sum_sub_distrib, ← Finset.sum_filter, ← mul_sum]
    rw [hsplit_3]
    -- Show sum_{k=1}^{p-1} (-1)^k / k^2 = 0!
    have halt_all : ∑ k ∈ Icc 1 (p - 1), ((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k = 0 := by
      have hite : ∀ k ∈ Icc 1 (p - 1),
          ((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k =
            (if 2 ∣ k then 2 * ((k : ZMod p) ^ 2)⁻¹ else 0) - ((k : ZMod p) ^ 2)⁻¹ := by
        intro k _
        by_cases h2 : 2 ∣ k
        · rcases h2 with ⟨j, rfl⟩
          simp [pow_mul]; ring
        · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
          simp [h2, hodd.neg_one_pow]
      rw [sum_congr rfl hite, sum_sub_distrib, ← Finset.sum_filter, ← mul_sum,
        zz0x hp3, sub_zero]
      have hbij : ∑ k ∈ (Icc 1 (p - 1)).filter (2 ∣ ·), ((k : ZMod p) ^ 2)⁻¹ =
          (4 : ZMod p)⁻¹ * ∑ j ∈ Icc 1 ((p - 1) / 2), ((j : ZMod p) ^ 2)⁻¹ := by
        rw [mul_sum]
        refine sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
        · intro k hk; rw [mem_filter, mem_Icc] at hk; rw [mem_Icc]; omega
        · intro a ha b hb hab; rw [mem_filter] at ha hb; omega
        · intro j hj; rw [mem_Icc] at hj
          exact ⟨2 * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩, by omega⟩
        · intro k hk
          rw [mem_filter] at hk
          rcases hk.2 with ⟨j, rfl⟩
          rw [Nat.mul_div_cancel_left j (by norm_num)]
          push_cast; rw [mul_pow, mul_inv, show (2 : ZMod p) ^ 2 = 4 by norm_num]
      rw [hbij, zz0w hp3, mul_zero, mul_zero]
    rw [halt_all, sub_zero]
    -- Reindex k = 3*j for j in Icc 1 (p/3)!
    have hbij3 : ∑ k ∈ (Icc 1 (p - 1)).filter (3 ∣ ·), ((k : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ k =
        (9 : ZMod p)⁻¹ * ∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ j := by
      have h3ndvd : ¬ (3 ∣ p) := by
        intro hd; rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h <;> omega
      rw [mul_sum]
      refine sum_bij (fun k _ => k / 3) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_filter, mem_Icc] at hk; rw [mem_Icc]; omega
      · intro a ha b hb hab; rw [mem_filter] at ha hb; omega
      · intro j hj; rw [mem_Icc] at hj
        exact ⟨3 * j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩, by omega⟩
      · intro k hk
        rw [mem_filter] at hk
        rcases hk.2 with ⟨j, rfl⟩
        rw [Nat.mul_div_cancel_left j (by norm_num)]
        have hneg3 : (-1 : ZMod p) ^ (3 * j) = (-1 : ZMod p) ^ j := by
          rw [pow_mul, show (-1 : ZMod p) ^ 3 = -1 by ring]
        rw [hneg3]; push_cast; rw [mul_pow, mul_inv, show (3 : ZMod p) ^ 2 = 9 by norm_num]; ring
    rw [hbij3]
    -- Split sum_{j=1}^{p/3} (-1)^j / j^2 = (1/2) * H2(p/6) - H2(p/3) = (3/2) * H2(p/3)!
    have halt3 : ∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ j =
        (2 : ZMod p)⁻¹ * (∑ j ∈ Icc 1 (p / 6), ((j : ZMod p) ^ 2)⁻¹) -
        (∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹) := by
      have hite : ∀ j ∈ Icc 1 (p / 3),
          ((j : ZMod p) ^ 2)⁻¹ * (-1 : ZMod p) ^ j =
            (if 2 ∣ j then 2 * ((j : ZMod p) ^ 2)⁻¹ else 0) - ((j : ZMod p) ^ 2)⁻¹ := by
        intro j _
        by_cases h2 : 2 ∣ j
        · rcases h2 with ⟨i, rfl⟩; simp [pow_mul]; ring
        · have hodd : Odd j := Nat.odd_iff.mpr (by omega)
          simp [h2, hodd.neg_one_pow]
      rw [sum_congr rfl hite, sum_sub_distrib, ← Finset.sum_filter, ← mul_sum]
      congr 1
      have hbij2 : ∑ j ∈ (Icc 1 (p / 3)).filter (2 ∣ ·), ((j : ZMod p) ^ 2)⁻¹ =
          (4 : ZMod p)⁻¹ * ∑ i ∈ Icc 1 (p / 6), ((i : ZMod p) ^ 2)⁻¹ := by
        rw [mul_sum]
        refine sum_bij (fun j _ => j / 2) ?_ ?_ ?_ ?_
        · intro j hj; rw [mem_filter, mem_Icc] at hj; rw [mem_Icc]; omega
        · intro a ha b hb hab; rw [mem_filter] at ha hb; omega
        · intro i hi; rw [mem_Icc] at hi
          exact ⟨2 * i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨i, rfl⟩⟩, by omega⟩
        · intro j hj
          rw [mem_filter] at hj
          rcases hj.2 with ⟨i, rfl⟩
          rw [Nat.mul_div_cancel_left i (by norm_num)]
          push_cast; rw [mul_pow, mul_inv, show (2 : ZMod p) ^ 2 = 4 by norm_num]
      rw [hbij2, ← mul_assoc]
      congr 1
      have h2ne := zz0m (p := p) (by omega)
      have h4ne := zz1h (p := p) (by omega)
      field_simp [h2ne, h4ne]; ring
    rw [halt3, H2_sixth_eq_five_H2_third hp3]
    have h2ne := zz0m (p := p) (by omega)
    have h3ne := zz0n hp3
    have h9ne : (9 : ZMod p) ≠ 0 := by
      rw [show (9 : ZMod p) = 3 * 3 by norm_num]; exact mul_ne_zero h3ne h3ne
    field_simp [h2ne, h3ne, h9ne]
    ring
  rw [hL2_eval] at hF2_L2
  have hF2_eq := zz0c hF2_L2
  simpa [F2, eval_finsetSum] using hF2_eq

lemma bernoulli_eval_one_third_eq {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    reduceRat p (((Polynomial.bernoulli (p - 2)).eval (1 / 3)) / 3) =
      (2 : ZMod p) / 3 * (if p % 3 = 1 then 1 else -1) *
        (∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹) := by
  have hp_odd : Odd (p - 2) := Nat.odd_iff.mpr (by have := zz09 (by omega : 2 < p); omega)
  have hb0 : _root_.bernoulli (p - 2) = 0 := bernoulli_eq_zero_of_odd hp_odd (by omega)
  have h3ndvd : ¬ (3 ∣ p) := by
    intro hd; rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have h3ne := zz0n hp3
  have h2ne := zz0m (p := p) (by omega)
  -- pInt of (bernoulli (p - 2)).eval (1 / 3)
  have h3ndvd_p : ¬ (p ∣ 3) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have h13_int : pInt p (1 / 3 : ℚ) := pInt_div_three (pInt_one p) h3ndvd_p
  have hb13_int : pInt p ((Polynomial.bernoulli (p - 2)).eval (1 / 3)) := by
    rw [Polynomial.bernoulli, eval_finsetSum]
    apply pInt_sum; intro i hi
    have hi_le : i ≤ p - 2 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [eval_monomial]
    exact pInt_mul (pInt_mul (pInt_bernoulli i hi_le) (zz00 p _)) (pInt_pow h13_int _)
  rw [reduceRat_div_three hb13_int h3ndvd_p]
  -- Use sum_range_pow_eq_bernoulli_sub (p / 3 + 1) (p - 3)
  set N := p / 3 + 1
  have hfaul := Polynomial.sum_range_pow_eq_bernoulli_sub N (p - 3)
  have hsucc : (p - 3).succ = p - 2 := by omega
  rw [hsucc, hb0, sub_zero] at hfaul
  have hpm2_cast : ((p - 3 : ℕ) : ℚ) + 1 = ((p - 2 : ℕ) : ℚ) := by
    exact_mod_cast (show p - 3 + 1 = p - 2 by omega)
  rw [hpm2_cast] at hfaul
  have hred := congr_arg (reduceRat p) hfaul
  have hsum_int : pInt p (∑ k ∈ range N, (k : ℚ) ^ (p - 3)) :=
    pInt_sum _ _ (fun k _ => pInt_pow (zz00 p k) _)
  rw [zz04 (zz00 p _) hsum_int, zz03,
    zz0a _ _ (fun k _ => pInt_pow (zz00 p k) _)] at hred
  have hpm2_z : ((p - 2 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]; norm_num
  rw [hpm2_z] at hred
  have hsum_inv : (∑ k ∈ range N, reduceRat p ((k : ℚ) ^ (p - 3))) =
      ∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹ := by
    have hsplit : range N = insert 0 (Icc 1 (p / 3)) := by
      ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zz1c, zero_add]
    apply sum_congr rfl; intro j hj
    rw [mem_Icc] at hj
    rw [zz07 (zz00 p j), zz03]
    have hj0 : (j : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
    have hflt : (j : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hj0
    have hmul : (j : ZMod p) ^ 2 * (j : ZMod p) ^ (p - 3) = 1 := by
      rw [← pow_add, show 2 + (p - 3) = p - 1 by omega, hflt]
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  rw [hsum_inv] at hred
  -- Now compare (N : ZMod p) with 1/3 or 2/3 depending on p % 3!
  have h13_red : reduceRat p (1 / 3 : ℚ) = (3 : ZMod p)⁻¹ := by
    rw [reduceRat_div_three (pInt_one p) h3ndvd_p, zz0e, one_div]
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · simp only [h1, ↓reduceIte, mul_one]
    have hN_red : reduceRat p (N : ℚ) = reduceRat p (1 - 1 / 3 : ℚ) := by
      rw [zz03, zz0v (pInt_one p) h13_int, zz0e, h13_red]
      have h3N : (3 : ZMod p) * (N : ZMod p) = 2 := by
        have : 3 * N = p + 2 := by omega
        have hz := congr_arg (Nat.cast (R := ZMod p)) this
        push_cast at hz; rw [ZMod.natCast_self, zero_add] at hz; exact hz
      apply mul_left_cancel₀ h3ne
      rw [h3N, mul_sub, mul_one, mul_inv_cancel₀ h3ne]; ring
    have hB_eq : reduceRat p ((Polynomial.bernoulli (p - 2)).eval (N : ℚ)) =
        -reduceRat p ((Polynomial.bernoulli (p - 2)).eval (1 / 3)) := by
      rw [zz10 (le_refl _) (zz00 p N)
        (pInt_sub (pInt_one p) h13_int) hN_red,
        Polynomial.bernoulli_eval_one_sub, hp_odd.neg_one_pow, neg_one_mul, zz1n]
    rw [hB_eq] at hred
    have : reduceRat p ((Polynomial.bernoulli (p - 2)).eval (1 / 3)) =
        2 * ∑ j ∈ Icc 1 (p / 3), ((j : ZMod p) ^ 2)⁻¹ := by linear_combination hred
    rw [this]; ring
  · have hne1 : p % 3 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hN_red : reduceRat p (N : ℚ) = reduceRat p (1 / 3 : ℚ) := by
      rw [zz03, h13_red]
      have h3N : (3 : ZMod p) * (N : ZMod p) = 1 := by
        have : 3 * N = p + 1 := by omega
        have hz := congr_arg (Nat.cast (R := ZMod p)) this
        push_cast at hz; rw [ZMod.natCast_self, zero_add] at hz; exact hz
      apply mul_left_cancel₀ h3ne
      rw [h3N, mul_inv_cancel₀ h3ne]
    have hB_eq : reduceRat p ((Polynomial.bernoulli (p - 2)).eval (N : ℚ)) =
        reduceRat p ((Polynomial.bernoulli (p - 2)).eval (1 / 3)) :=
      zz10 (le_refl _) (zz00 p N) h13_int hN_red
    rw [hB_eq] at hred
    rw [← hred]; ring

lemma part2 {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) :
    (∑ k ∈ Icc 1 ((p - 1) / 2),
      (∑ j ∈ Icc 1 k, ((2 * j).choose j : ZMod p) / (j : ZMod p)) /
        ((k * (2 * k).choose k : ℕ) : ZMod p)) =
      reduceRat p (((Polynomial.bernoulli (p - 2)).eval (1 / 3)) / 3) := by
  set n := (p - 1) / 2
  have hp_odd := zz09 (by omega : 2 < p)
  have h2n : 2 * n + 1 = p := by omega
  have h3ne := zz0n hp3
  have h2ne := zz0m (p := p) (by omega)
  have h4ne := zz1h (p := p) (by omega)
  -- Step 1: Replace C(2k,k) by (-4)^k C(n,k) and apply zz1a n (-4)
  have hLHS_rat : (∑ k ∈ Icc 1 n,
      (∑ j ∈ Icc 1 k, ((2 * j).choose j : ZMod p) / (j : ZMod p)) /
        ((k * (2 * k).choose k : ℕ) : ZMod p)) =
      reduceRat p (∑ k ∈ Icc 1 n, (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) /
        ((-4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ))) := by
    have hnd_den : ∀ k ∈ Icc 1 n, ¬ (p ∣ 4 ^ k * k * n.choose k) := by
      intro k hk hdvd
      rw [mem_Icc] at hk
      have hfac : n.choose k * k.factorial * (n - k).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial hk.2
      rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h1 | hch
      · rcases (Fact.out : p.Prime).dvd_mul.mp h1 with h4 | hk'
        · have := (Fact.out : p.Prime).dvd_of_dvd_pow h4
          have := Nat.le_of_dvd (by norm_num) this; omega
        · have := Nat.le_of_dvd (by omega) hk'; omega
      · have := (Fact.out : p.Prime).dvd_factorial.mp (hfac ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hch _) _)
        omega
    have hterm_int : ∀ k ∈ Icc 1 n,
        pInt p ((∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) /
          ((-4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ))) := by
      intro k hk
      rw [mem_Icc] at hk
      have hkpos : 0 < k := hk.1
      have hinner_int : pInt p (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) :=
        pInt_sum _ _ (fun j hj => zz06 (pInt_mul (pInt_pow (zz02 p) j) (zz00 p _))
          (by rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))
      have heq : (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) /
          ((-4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ)) =
          ((-1 : ℚ) ^ k * (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ))) /
            ((4 ^ k * k * n.choose k : ℕ) : ℚ) := by
        have hden0 : ((4 ^ k * k * n.choose k : ℕ) : ℚ) ≠ 0 := by
          push_cast
          exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk.2)))
        have hden1 : ((-4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (by positivity))
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk.2)))
        rw [div_eq_div_iff hden1 hden0]
        push_cast
        have h4 : (-4 : ℚ) ^ k = (-1 : ℚ) ^ k * (4 : ℚ) ^ k := by
          rw [← mul_pow]; norm_num
        have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
        rw [h4]
        calc (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) *
              ((4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ))
            = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) *
              ((∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) *
                ((4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ))) := by rw [hsq, one_mul]
          _ = (-1 : ℚ) ^ k * (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) *
              ((-1 : ℚ) ^ k * (4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ)) := by ring
      rw [heq]
      exact zz06 (pInt_mul (pInt_pow (zz08 p) k) hinner_int) (hnd_den k (mem_Icc.mpr hk))
    rw [zz0a _ _ hterm_int]
    apply sum_congr rfl; intro k hk
    rw [mem_Icc] at hk
    have hkpos : 0 < k := hk.1
    have hinner_int : pInt p (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) :=
      pInt_sum _ _ (fun j hj => zz06 (pInt_mul (pInt_pow (zz02 p) j) (zz00 p _))
        (by rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))
    have heq : (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) /
        ((-4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ)) =
        ((-1 : ℚ) ^ k * (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ))) /
          ((4 ^ k * k * n.choose k : ℕ) : ℚ) := by
      have hden0 : ((4 ^ k * k * n.choose k : ℕ) : ℚ) ≠ 0 := by
        push_cast
        exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk.2)))
      have hden1 : ((-4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (by positivity))
          (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk.2)))
      rw [div_eq_div_iff hden1 hden0]
      push_cast
      have h4 : (-4 : ℚ) ^ k = (-1 : ℚ) ^ k * (4 : ℚ) ^ k := by
        rw [← mul_pow]; norm_num
      have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [h4]
      calc (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) *
            ((4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ))
          = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) *
            ((∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) *
              ((4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ))) := by rw [hsq, one_mul]
        _ = (-1 : ℚ) ^ k * (∑ j ∈ Icc 1 k, (-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) *
            ((-1 : ℚ) ^ k * (4 : ℚ) ^ k * (k : ℚ) * (n.choose k : ℚ)) := by ring
    rw [heq, zz05 (pInt_mul (pInt_pow (zz08 p) k) hinner_int) (hnd_den k (mem_Icc.mpr hk)),
      zz04 (pInt_pow (zz08 p) k) hinner_int,
      zz07 (zz08 p), zz0z,
      zz0a _ _ (fun j hj => zz06 (pInt_mul (pInt_pow (zz02 p) j) (zz00 p _))
        (by rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))]
    have hinner_red : ∑ j ∈ Icc 1 k, reduceRat p ((-4 : ℚ) ^ j * (n.choose j : ℚ) / (j : ℚ)) =
        ∑ j ∈ Icc 1 k, ((2 * j).choose j : ZMod p) / (j : ZMod p) := by
      apply sum_congr rfl; intro j hj
      rw [mem_Icc] at hj
      have hnd : ¬ (p ∣ j) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
      rw [zz05 (pInt_mul (pInt_pow (zz02 p) j) (zz00 p _)) hnd,
        zz04 (pInt_pow (zz02 p) j) (zz00 p _),
        zz07 (zz02 p), zz0j, zz03,
        ← zz0f (by omega) j (by omega)]
    rw [hinner_red]
    have hden_ne : ((4 ^ k * k * n.choose k : ℕ) : ZMod p) ≠ 0 :=
      fun h => hnd_den k (mem_Icc.mpr hk) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have hden_ne2 : ((k * (2 * k).choose k : ℕ) : ZMod p) ≠ 0 := by
      push_cast
      rw [zz0f (by omega) k hk.2, show (-4 : ZMod p) = (-1) * 4 by ring, mul_pow]
      have hden_ne' : (4 : ZMod p) ^ k * (k : ZMod p) * (n.choose k : ZMod p) ≠ 0 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hden_ne
      exact mul_ne_zero (zz01 (by omega) (by omega))
        (mul_ne_zero (mul_ne_zero (pow_ne_zero k (by norm_num)) (pow_ne_zero k h4ne))
          (fun h => hden_ne' (by simp [show (n.choose k : ZMod p) = 0 from h])))
    rw [div_eq_div_iff hden_ne2 hden_ne]
    push_cast
    rw [zz0f (by omega) k hk.2, show (-4 : ZMod p) = (-1) * 4 by ring, mul_pow]
    have hsq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by rw [← mul_pow]; norm_num
    calc (∑ j ∈ Icc 1 k, ((2 * j).choose j : ZMod p) / (j : ZMod p)) *
          ((4 : ZMod p) ^ k * (k : ZMod p) * (n.choose k : ZMod p))
        = ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) *
          ((∑ j ∈ Icc 1 k, ((2 * j).choose j : ZMod p) / (j : ZMod p)) *
            ((4 : ZMod p) ^ k * (k : ZMod p) * (n.choose k : ZMod p))) := by rw [hsq, one_mul]
      _ = (-1 : ZMod p) ^ k * (∑ j ∈ Icc 1 k, ((2 * j).choose j : ZMod p) / (j : ZMod p)) *
          ((k : ZMod p) * ((-1 : ZMod p) ^ k * (4 : ZMod p) ^ k * (n.choose k : ZMod p))) := by ring
  rw [hLHS_rat, zz1a n (-4) (by norm_num) (by norm_num)]
  -- Reduce the RHS of zz1a mod p!
  set H : ℕ → ZMod p := fun k => ∑ j ∈ Icc 1 k, (j : ZMod p)⁻¹
  set L1c : ℕ → ZMod p := fun k => ∑ r ∈ Icc 1 k, (-3 : ZMod p) ^ r / (r : ZMod p)
  set L1a : ℕ → ZMod p := fun k => ∑ r ∈ Icc 1 k, ((3 : ZMod p) / 4) ^ r / (r : ZMod p)
  have hH_int : ∀ k ≤ n + 1, pInt p (∑ j ∈ Icc 1 k, (1 : ℚ) / (j : ℚ)) := fun k hk =>
    pInt_sum _ _ (fun j hj => zz06 (pInt_one p) (by
      rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))
  have hH_red : ∀ k ≤ n + 1, reduceRat p (∑ j ∈ Icc 1 k, (1 : ℚ) / (j : ℚ)) = H k := fun k hk => by
    rw [zz0a _ _ (fun j hj => zz06 (pInt_one p) (by
      rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))]
    apply sum_congr rfl; intro j hj
    rw [zz05 (pInt_one p) (by
      rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega), zz0e, one_div]
  have hL1c_int : ∀ k ≤ n + 1, pInt p (∑ r ∈ Icc 1 k, (1 + (-4 : ℚ)) ^ r / (r : ℚ)) := fun k hk =>
    pInt_sum _ _ (fun r hr => zz06 (pInt_pow (pInt_add (pInt_one p) (zz02 p)) r)
      (by rw [mem_Icc] at hr; intro h; have := Nat.le_of_dvd (by omega) h; omega))
  have hL1c_red : ∀ k ≤ n + 1, reduceRat p (∑ r ∈ Icc 1 k, (1 + (-4 : ℚ)) ^ r / (r : ℚ)) = L1c k := fun k hk => by
    rw [zz0a _ _ (fun r hr => zz06 (pInt_pow (pInt_add (pInt_one p) (zz02 p)) r)
      (by rw [mem_Icc] at hr; intro h; have := Nat.le_of_dvd (by omega) h; omega))]
    apply sum_congr rfl; intro r hr
    rw [zz05 (pInt_pow (pInt_add (pInt_one p) (zz02 p)) r)
      (by rw [mem_Icc] at hr; intro h; have := Nat.le_of_dvd (by omega) h; omega),
      zz07 (pInt_add (pInt_one p) (zz02 p)),
      zz0h (pInt_one p) (zz02 p), zz0e, zz0j]
    rw [show (1 : ZMod p) + -4 = -3 by ring]
  have h4ndvd_p : ¬ (p ∣ 4) := by intro h; have := Nat.le_of_dvd (by norm_num) h; omega
  have h34_int : pInt p ((1 + (-4 : ℚ)) / (-4 : ℚ)) := by
    have : (1 + (-4 : ℚ)) / (-4 : ℚ) = (3 : ℚ) / 4 := by norm_num
    rw [this]; exact pInt_div_four (pInt_three p) h4ndvd_p
  have h34_red : reduceRat p ((1 + (-4 : ℚ)) / (-4 : ℚ)) = (3 : ZMod p) / 4 := by
    have : (1 + (-4 : ℚ)) / (-4 : ℚ) = (3 : ℚ) / 4 := by norm_num
    rw [this, reduceRat_div_four (pInt_three p) h4ndvd_p, zz0r]
  have hL1a_int : ∀ k ≤ n + 1, pInt p (∑ r ∈ Icc 1 k, ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ)) := fun k hk =>
    pInt_sum _ _ (fun r hr => zz06 (pInt_pow h34_int r)
      (by rw [mem_Icc] at hr; intro h; have := Nat.le_of_dvd (by omega) h; omega))
  have hL1a_red : ∀ k ≤ n + 1, reduceRat p (∑ r ∈ Icc 1 k, ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ)) = L1a k := fun k hk => by
    rw [zz0a _ _ (fun r hr => zz06 (pInt_pow h34_int r)
      (by rw [mem_Icc] at hr; intro h; have := Nat.le_of_dvd (by omega) h; omega))]
    apply sum_congr rfl; intro r hr
    rw [zz05 (pInt_pow h34_int r) (by rw [mem_Icc] at hr; intro h; have := Nat.le_of_dvd (by omega) h; omega),
      zz07 h34_int, h34_red]
  have hnd_n1x : ¬ (p ∣ (n + 1) * 4 ^ (n + 1)) := by
    intro hdvd
    rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h1 | h4
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := (Fact.out : p.Prime).dvd_of_dvd_pow h4
      have := Nat.le_of_dvd (by norm_num) this; omega
  have hnd_3n1 : ¬ (p ∣ 3 ^ (n + 1)) := by
    intro hdvd
    have := (Fact.out : p.Prime).dvd_of_dvd_pow hdvd
    have := Nat.le_of_dvd (by norm_num) this; omega
  have hm_int : ∀ m ∈ Icc 1 n,
      pInt p ((1 / (m : ℚ)) *
        (((∑ j ∈ Icc 1 (n + 1), (1 : ℚ) / (j : ℚ)) - ∑ j ∈ Icc 1 (n + 1 - m), (1 : ℚ) / (j : ℚ)) -
          ((1 + (-4 : ℚ)) ^ m - 1) / (((n + 1 : ℕ) : ℚ) * (-4 : ℚ) ^ (n + 1)) +
          ((1 + (-4 : ℚ)) ^ m * ((∑ r ∈ Icc 1 (n + 1 - m), (1 + (-4 : ℚ)) ^ r / (r : ℚ)) +
            ∑ r ∈ Icc 1 (n + 1), ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ)) -
            ((∑ r ∈ Icc 1 (n + 1), (1 + (-4 : ℚ)) ^ r / (r : ℚ)) +
              ∑ r ∈ Icc 1 (n + 1), ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ))) /
            (1 + (-4 : ℚ)) ^ (n + 1))) := by
    intro m hm
    rw [mem_Icc] at hm
    have hm_nd : ¬ (p ∣ m) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
    apply pInt_mul (zz06 (pInt_one p) hm_nd)
    apply pInt_add
    · apply pInt_sub (pInt_sub (hH_int _ (le_refl _)) (hH_int _ (by omega)))
      have heq : ((1 + (-4 : ℚ)) ^ m - 1) / (((n + 1 : ℕ) : ℚ) * (-4 : ℚ) ^ (n + 1)) =
          ((-1 : ℚ) ^ (n + 1) * ((1 + (-4 : ℚ)) ^ m - 1)) / (((n + 1) * 4 ^ (n + 1) : ℕ) : ℚ) := by
        rw [show (-4 : ℚ) = (-1) * 4 by norm_num, mul_pow]
        have hneg : ((-1 : ℚ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        push_cast
        have hne1 : (-1 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hne1]
        linear_combination -((1 + (-4 : ℚ)) ^ m - 1) * hneg
      rw [heq]
      exact zz06 (pInt_mul (pInt_pow (zz08 p) _)
        (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m) (pInt_one p))) hnd_n1x
    · set numQ := (1 + (-4 : ℚ)) ^ m * ((∑ r ∈ Icc 1 (n + 1 - m), (1 + (-4 : ℚ)) ^ r / (r : ℚ)) +
            ∑ r ∈ Icc 1 (n + 1), ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ)) -
            ((∑ r ∈ Icc 1 (n + 1), (1 + (-4 : ℚ)) ^ r / (r : ℚ)) +
              ∑ r ∈ Icc 1 (n + 1), ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ))
      have hnum_int : pInt p numQ := pInt_sub
        (pInt_mul (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m)
          (pInt_add (hL1c_int _ (by omega)) (hL1a_int _ (le_refl _))))
        (pInt_add (hL1c_int _ (le_refl _)) (hL1a_int _ (le_refl _)))
      have heq : numQ / (1 + (-4 : ℚ)) ^ (n + 1) =
          ((-1 : ℚ) ^ (n + 1) * numQ) / ((3 ^ (n + 1) : ℕ) : ℚ) := by
        rw [show (1 + (-4 : ℚ)) = (-1) * 3 by norm_num, mul_pow]
        have hneg : ((-1 : ℚ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        have hne1 : (-1 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        push_cast; field_simp [hne1]
        linear_combination -numQ * hneg
      rw [heq]
      exact zz06 (pInt_mul (pInt_pow (zz08 p) _) hnum_int) hnd_3n1
  rw [zz0a _ _ hm_int]
  have hm_red : ∀ m ∈ Icc 1 n,
      reduceRat p ((1 / (m : ℚ)) *
        (((∑ j ∈ Icc 1 (n + 1), (1 : ℚ) / (j : ℚ)) - ∑ j ∈ Icc 1 (n + 1 - m), (1 : ℚ) / (j : ℚ)) -
          ((1 + (-4 : ℚ)) ^ m - 1) / (((n + 1 : ℕ) : ℚ) * (-4 : ℚ) ^ (n + 1)) +
          ((1 + (-4 : ℚ)) ^ m * ((∑ r ∈ Icc 1 (n + 1 - m), (1 + (-4 : ℚ)) ^ r / (r : ℚ)) +
            ∑ r ∈ Icc 1 (n + 1), ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ)) -
            ((∑ r ∈ Icc 1 (n + 1), (1 + (-4 : ℚ)) ^ r / (r : ℚ)) +
              ∑ r ∈ Icc 1 (n + 1), ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ))) /
            (1 + (-4 : ℚ)) ^ (n + 1))) =
      (m : ZMod p)⁻¹ *
        ((H (n + 1) - H (n + 1 - m)) - ((-3 : ZMod p) ^ m - 1) / (((n + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (n + 1)) +
          ((-3 : ZMod p) ^ m * (L1c (n + 1 - m) + L1a (n + 1)) - (L1c (n + 1) + L1a (n + 1))) /
            (-3 : ZMod p) ^ (n + 1)) := by
    intro m hm
    rw [mem_Icc] at hm
    have hm_nd : ¬ (p ∣ m) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
    -- Reduce each sub-expression
    set t1Q := (∑ j ∈ Icc 1 (n + 1), (1 : ℚ) / (j : ℚ)) - ∑ j ∈ Icc 1 (n + 1 - m), (1 : ℚ) / (j : ℚ)
    set t2Q := ((1 + (-4 : ℚ)) ^ m - 1) / (((n + 1 : ℕ) : ℚ) * (-4 : ℚ) ^ (n + 1))
    set numQ := (1 + (-4 : ℚ)) ^ m * ((∑ r ∈ Icc 1 (n + 1 - m), (1 + (-4 : ℚ)) ^ r / (r : ℚ)) +
            ∑ r ∈ Icc 1 (n + 1), ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ)) -
            ((∑ r ∈ Icc 1 (n + 1), (1 + (-4 : ℚ)) ^ r / (r : ℚ)) +
              ∑ r ∈ Icc 1 (n + 1), ((1 + (-4 : ℚ)) / (-4 : ℚ)) ^ r / (r : ℚ))
    set t3Q := numQ / (1 + (-4 : ℚ)) ^ (n + 1)
    have ht1_int : pInt p t1Q := pInt_sub (hH_int _ (le_refl _)) (hH_int _ (by omega))
    have ht2_eq : t2Q = ((-1 : ℚ) ^ (n + 1) * ((1 + (-4 : ℚ)) ^ m - 1)) / (((n + 1) * 4 ^ (n + 1) : ℕ) : ℚ) := by
      dsimp only [t2Q]
      rw [show (-4 : ℚ) = (-1) * 4 by norm_num, mul_pow]
      have hneg : ((-1 : ℚ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hne1 : (-1 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast; field_simp [hne1]
      linear_combination -((1 + (-4 : ℚ)) ^ m - 1) * hneg
    have ht2_int : pInt p t2Q := by
      rw [ht2_eq]
      exact zz06 (pInt_mul (pInt_pow (zz08 p) _)
        (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m) (pInt_one p))) hnd_n1x
    have hnum_int : pInt p numQ := pInt_sub
      (pInt_mul (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m)
        (pInt_add (hL1c_int _ (by omega)) (hL1a_int _ (le_refl _))))
      (pInt_add (hL1c_int _ (le_refl _)) (hL1a_int _ (le_refl _)))
    have ht3_eq : t3Q = ((-1 : ℚ) ^ (n + 1) * numQ) / ((3 ^ (n + 1) : ℕ) : ℚ) := by
      dsimp only [t3Q]
      rw [show (1 + (-4 : ℚ)) = (-1) * 3 by norm_num, mul_pow]
      have hneg : ((-1 : ℚ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hne1 : (-1 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast; field_simp [hne1]; linear_combination -numQ * hneg
    have ht3_int : pInt p t3Q := by
      rw [ht3_eq]; exact zz06 (pInt_mul (pInt_pow (zz08 p) _) hnum_int) hnd_3n1
    rw [zz04 (zz06 (pInt_one p) hm_nd) (pInt_add (pInt_sub ht1_int ht2_int) ht3_int),
      zz05 (pInt_one p) hm_nd, zz0e, one_div,
      zz0h (pInt_sub ht1_int ht2_int) ht3_int, zz0v ht1_int ht2_int]
    congr 1
    have ht1_red : reduceRat p t1Q = H (n + 1) - H (n + 1 - m) := by
      dsimp only [t1Q]
      rw [zz0v (hH_int _ (le_refl _)) (hH_int _ (by omega)), hH_red _ (le_refl _), hH_red _ (by omega)]
    have ht2_red : reduceRat p t2Q =
        ((-3 : ZMod p) ^ m - 1) / (((n + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (n + 1)) := by
      rw [ht2_eq, zz05 (pInt_mul (pInt_pow (zz08 p) _)
          (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m) (pInt_one p))) hnd_n1x,
        zz04 (pInt_pow (zz08 p) _)
          (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m) (pInt_one p)),
        zz07 (zz08 p), zz0z,
        zz0v (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m) (pInt_one p),
        zz07 (pInt_add (pInt_one p) (zz02 p)),
        zz0h (pInt_one p) (zz02 p), zz0e, zz0j]
      have hden1 : ((n + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (n + 1) ≠ 0 :=
        mul_ne_zero (zz01 (by omega) (by omega))
          (pow_ne_zero _ (neg_ne_zero.mpr h4ne))
      have hden2 : (((n + 1) * 4 ^ (n + 1) : ℕ) : ZMod p) ≠ 0 :=
        fun h => hnd_n1x ((ZMod.natCast_eq_zero_iff _ _).mp h)
      rw [div_eq_div_iff hden2 hden1]
      push_cast
      rw [show (1 : ZMod p) + -4 = -3 by ring, show (-4 : ZMod p) = (-1) * 4 by ring, mul_pow]
      have hsq : (-1 : ZMod p) ^ (n + 1) * (-1 : ZMod p) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ZMod p) ^ (n + 1) * ((-3 : ZMod p) ^ m - 1) *
            (((n : ZMod p) + 1) * ((-1 : ZMod p) ^ (n + 1) * (4 : ZMod p) ^ (n + 1)))
          = ((-1 : ZMod p) ^ (n + 1) * (-1 : ZMod p) ^ (n + 1)) *
            (((-3 : ZMod p) ^ m - 1) * (((n : ZMod p) + 1) * (4 : ZMod p) ^ (n + 1))) := by ring
        _ = ((-3 : ZMod p) ^ m - 1) * (((n : ZMod p) + 1) * (4 : ZMod p) ^ (n + 1)) := by rw [hsq, one_mul]
    have ht3_red : reduceRat p t3Q =
        ((-3 : ZMod p) ^ m * (L1c (n + 1 - m) + L1a (n + 1)) - (L1c (n + 1) + L1a (n + 1))) /
          (-3 : ZMod p) ^ (n + 1) := by
      rw [ht3_eq, zz05 (pInt_mul (pInt_pow (zz08 p) _) hnum_int) hnd_3n1,
        zz04 (pInt_pow (zz08 p) _) hnum_int,
        zz07 (zz08 p), zz0z]
      have hnum_red : reduceRat p numQ =
          (-3 : ZMod p) ^ m * (L1c (n + 1 - m) + L1a (n + 1)) - (L1c (n + 1) + L1a (n + 1)) := by
        dsimp only [numQ]
        rw [zz0v
            (pInt_mul (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m)
              (pInt_add (hL1c_int _ (by omega)) (hL1a_int _ (le_refl _))))
            (pInt_add (hL1c_int _ (le_refl _)) (hL1a_int _ (le_refl _))),
          zz04 (pInt_pow (pInt_add (pInt_one p) (zz02 p)) m)
            (pInt_add (hL1c_int _ (by omega)) (hL1a_int _ (le_refl _))),
          zz07 (pInt_add (pInt_one p) (zz02 p)),
          zz0h (pInt_one p) (zz02 p), zz0e, zz0j,
          zz0h (hL1c_int _ (by omega)) (hL1a_int _ (le_refl _)),
          zz0h (hL1c_int _ (le_refl _)) (hL1a_int _ (le_refl _)),
          hL1c_red _ (by omega), hL1a_red _ (le_refl _), hL1c_red _ (le_refl _)]
        rw [show (1 : ZMod p) + -4 = -3 by ring]
      rw [hnum_red]
      have hden1 : (-3 : ZMod p) ^ (n + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr h3ne)
      have hden2 : ((3 ^ (n + 1) : ℕ) : ZMod p) ≠ 0 :=
        fun h => hnd_3n1 ((ZMod.natCast_eq_zero_iff _ _).mp h)
      rw [div_eq_div_iff hden2 hden1]
      push_cast
      rw [show (-3 : ZMod p) ^ (n + 1) = (-1 : ZMod p) ^ (n + 1) * (3 : ZMod p) ^ (n + 1) by
        rw [← mul_pow]; ring]
      have hsq : (-1 : ZMod p) ^ (n + 1) * (-1 : ZMod p) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      calc (-1 : ZMod p) ^ (n + 1) *
            ((-3 : ZMod p) ^ m * (L1c (n + 1 - m) + L1a (n + 1)) - (L1c (n + 1) + L1a (n + 1))) *
            ((-1 : ZMod p) ^ (n + 1) * (3 : ZMod p) ^ (n + 1))
          = ((-1 : ZMod p) ^ (n + 1) * (-1 : ZMod p) ^ (n + 1)) *
            (((-3 : ZMod p) ^ m * (L1c (n + 1 - m) + L1a (n + 1)) - (L1c (n + 1) + L1a (n + 1))) *
              (3 : ZMod p) ^ (n + 1)) := by ring
        _ = ((-3 : ZMod p) ^ m * (L1c (n + 1 - m) + L1a (n + 1)) - (L1c (n + 1) + L1a (n + 1))) *
            (3 : ZMod p) ^ (n + 1) := by rw [hsq, one_mul]
    rw [ht1_red, ht2_red, ht3_red]
  rw [sum_congr rfl hm_red]
  -- Now simplify using L1c n = H n (from zz0u)!
  have hL1c_eq_Hn : L1c n = H n := by
    have hid := congr_arg (reduceRat p) (zz0d n (-4))
    rw [zz0a _ _ (fun k hk => zz06 (pInt_mul (zz00 p _) (pInt_pow (zz02 p) k))
          (by rw [mem_Icc] at hk; intro h; have := Nat.le_of_dvd (by omega) h; omega)),
        zz0a _ _ (fun j hj => zz06 (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) j) (pInt_one p))
          (by rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))] at hid
    have hL_eq : ∑ k ∈ Icc 1 n, reduceRat p ((n.choose k : ℚ) * (-4 : ℚ) ^ k / (k : ℚ)) = 0 := by
      have ht : ∀ k ∈ Icc 1 n, reduceRat p ((n.choose k : ℚ) * (-4 : ℚ) ^ k / (k : ℚ)) =
          ((2 * k).choose k : ZMod p) / (k : ZMod p) := by
        intro k hk
        have hnd : ¬ (p ∣ k) := by rw [mem_Icc] at hk; intro h; have := Nat.le_of_dvd (by omega) h; omega
        rw [zz05 (pInt_mul (zz00 p _) (pInt_pow (zz02 p) k)) hnd,
          zz04 (zz00 p _) (pInt_pow (zz02 p) k),
          zz03, zz07 (zz02 p), zz0j,
          mul_comm (n.choose k : ZMod p), ← zz0f (by omega) k (mem_Icc.mp hk).2]
      rw [sum_congr rfl ht]
      exact zz0u hp3
    have hR_eq : ∑ j ∈ Icc 1 n, reduceRat p (((1 + (-4 : ℚ)) ^ j - 1) / (j : ℚ)) = L1c n - H n := by
      dsimp only [L1c, H]
      rw [← sum_sub_distrib]
      apply sum_congr rfl; intro j hj
      have hnd : ¬ (p ∣ j) := by rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega
      rw [zz05 (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) j) (pInt_one p)) hnd,
        zz0v (pInt_pow (pInt_add (pInt_one p) (zz02 p)) j) (pInt_one p),
        zz07 (pInt_add (pInt_one p) (zz02 p)),
        zz0h (pInt_one p) (zz02 p), zz0e, zz0j]
      rw [show (1 : ZMod p) + -4 = -3 by ring, sub_div, one_div]
    rw [hL_eq, hR_eq] at hid
    exact (sub_eq_zero.mp hid.symm)
  -- Separate the 3 pieces of the sum in ZMod p
  have hsum_split : ∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ *
      ((H (n + 1) - H (n + 1 - m)) - ((-3 : ZMod p) ^ m - 1) / (((n + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (n + 1)) +
        ((-3 : ZMod p) ^ m * (L1c (n + 1 - m) + L1a (n + 1)) - (L1c (n + 1) + L1a (n + 1))) /
          (-3 : ZMod p) ^ (n + 1)) =
      (∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * (H (n + 1) - H (n + 1 - m))) -
      (L1c n - H n) / (((n + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (n + 1)) +
      ((∑ m ∈ Icc 1 n, (-3 : ZMod p) ^ m / (m : ZMod p) * L1c (n + 1 - m)) +
        L1a (n + 1) * (L1c n - H n) - L1c (n + 1) * H n) / (-3 : ZMod p) ^ (n + 1) := by
    have ht : ∀ m ∈ Icc 1 n,
        (m : ZMod p)⁻¹ *
          ((H (n + 1) - H (n + 1 - m)) - ((-3 : ZMod p) ^ m - 1) / (((n + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (n + 1)) +
            ((-3 : ZMod p) ^ m * (L1c (n + 1 - m) + L1a (n + 1)) - (L1c (n + 1) + L1a (n + 1))) /
              (-3 : ZMod p) ^ (n + 1)) =
        (m : ZMod p)⁻¹ * (H (n + 1) - H (n + 1 - m)) -
        (((-3 : ZMod p) ^ m / (m : ZMod p) - (m : ZMod p)⁻¹) / (((n + 1 : ℕ) : ZMod p) * (-4 : ZMod p) ^ (n + 1))) +
        (((-3 : ZMod p) ^ m / (m : ZMod p) * L1c (n + 1 - m) +
          L1a (n + 1) * ((-3 : ZMod p) ^ m / (m : ZMod p) - (m : ZMod p)⁻¹) -
          L1c (n + 1) * (m : ZMod p)⁻¹) / (-3 : ZMod p) ^ (n + 1)) := by
      intro m _; ring
    rw [sum_congr rfl ht, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_div,
      sum_sub_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib]
  rw [hsum_split, hL1c_eq_Hn, sub_self, zero_div, sub_zero, mul_zero, add_zero]
  -- Simplify each piece!
  have hL1c_succ : L1c (n + 1) = H n + (-3 : ZMod p) ^ (n + 1) / ((n + 1 : ℕ) : ZMod p) := by
    dsimp only [L1c]
    rw [Finset.sum_Icc_succ_top (by omega)]
    exact congr_arg (· + _) hL1c_eq_Hn
  have hH_succ : H (n + 1) = H n + ((n + 1 : ℕ) : ZMod p)⁻¹ := by
    dsimp only [H]; rw [Finset.sum_Icc_succ_top (by omega)]
  -- Piece A: sum_{m=1}^n (1/m) * (H (n+1) - H (n+1-m)) = H (n+1) * H n - 2 * sum_{k=2}^{n+1} H (k-1) / k
  -- = H (n+1) * H n - (H (n+1)^2 - H2 (n+1)) = -H n / (n+1)!
  have hPieceA : ∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * (H (n + 1) - H (n + 1 - m)) =
      -(H n) / ((n + 1 : ℕ) : ZMod p) := by
    have h1 : ∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * (H (n + 1) - H (n + 1 - m)) =
        H (n + 1) * H n - ∑ m ∈ Icc 1 n, (m : ZMod p)⁻¹ * H (n + 1 - m) := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
      dsimp only [H]; ring
    rw [h1]
    have hdouble : ∀ (a : ZMod p),
        ∑ m ∈ Icc 1 n, (a ^ m / (m : ZMod p)) * (∑ r ∈ Icc 1 (n + 1 - m), a ^ r / (r : ZMod p)) =
          2 * ∑ k ∈ Icc 2 (n + 1), a ^ k * H (k - 1) / (k : ZMod p) := by
      intro a
      have hL_exp : ∑ m ∈ Icc 1 n, (a ^ m / (m : ZMod p)) * (∑ r ∈ Icc 1 (n + 1 - m), a ^ r / (r : ZMod p)) =
          ∑ m ∈ Icc 1 n, ∑ r ∈ Icc 1 (n + 1 - m), (a ^ m / (m : ZMod p)) * (a ^ r / (r : ZMod p)) := by
        apply sum_congr rfl; intro m _; rw [mul_sum]
      rw [hL_exp, Finset.sum_sigma']
      have hR : 2 * ∑ k ∈ Icc 2 (n + 1), a ^ k * H (k - 1) / (k : ZMod p) =
          ∑ k ∈ Icc 2 (n + 1), ∑ m ∈ Icc 1 (k - 1), a ^ k / ((m : ZMod p) * ((k - m : ℕ) : ZMod p)) := by
        rw [mul_sum]
        apply sum_congr rfl; intro k hk
        rw [mem_Icc] at hk
        have hpart : ∀ m ∈ Icc 1 (k - 1),
            a ^ k / ((m : ZMod p) * ((k - m : ℕ) : ZMod p)) =
              (a ^ k / (k : ZMod p)) * ((m : ZMod p)⁻¹ + ((k - m : ℕ) : ZMod p)⁻¹) := by
          intro m hm; rw [mem_Icc] at hm
          have hm0 : (m : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
          have hkm0 : ((k - m : ℕ) : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
          have hk0 : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
          have hadd : (m : ZMod p) + ((k - m : ℕ) : ZMod p) = (k : ZMod p) := by
            have h := congr_arg (Nat.cast (R := ZMod p)) (show m + (k - m) = k by omega)
            push_cast at h; exact h
          field_simp [hm0, hkm0, hk0]
          linear_combination a ^ k * hadd.symm
        rw [sum_congr rfl hpart, ← mul_sum, sum_add_distrib]
        have hsym : ∑ m ∈ Icc 1 (k - 1), ((k - m : ℕ) : ZMod p)⁻¹ = H (k - 1) := by
          dsimp only [H]
          refine sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
          · intro m hm; rw [mem_Icc] at hm ⊢; omega
          · intro u hu v hv huv; rw [mem_Icc] at hu hv; omega
          · intro b hb; rw [mem_Icc] at hb; exact ⟨k - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hsym]; dsimp only [H]; ring
      rw [hR, Finset.sum_sigma']
      refine sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rw [mem_sigma, mem_Icc, mem_Icc] at hp ⊢
        dsimp only
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro p1 hp1 p2 hp2 h
        cases p1 with | mk m1 r1 =>
        cases p2 with | mk m2 r2 =>
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        have hm : m1 = m2 := h.2
        have hr : r1 = r2 := by omega
        subst hm; subst hr; rfl
      · intro q hq
        rw [mem_sigma, mem_Icc, mem_Icc] at hq
        have hq1 : 1 ≤ q.2 ∧ q.2 ≤ n := ⟨hq.2.1, by omega⟩
        have hq2 : 1 ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ n + 1 - q.2 := ⟨by omega, by omega⟩
        exact ⟨⟨q.2, q.1 - q.2⟩, mem_sigma.mpr ⟨mem_Icc.mpr hq1, mem_Icc.mpr hq2⟩,
          by ext <;> simp [Nat.add_sub_of_le (by omega : q.2 ≤ q.1)]⟩
      · intro p hp
        rw [mem_sigma, mem_Icc, mem_Icc] at hp
        rw [Nat.add_sub_cancel_left, pow_add]; ring
    have hA_d := hdouble 1
    simp only [one_pow, one_div, one_mul] at hA_d
    rw [hA_d]
    have h2H : ∀ N, 2 * ∑ k ∈ Icc 2 N, H (k - 1) / (k : ZMod p) =
        (H N) ^ 2 - ∑ k ∈ Icc 1 N, ((k : ZMod p) ^ 2)⁻¹ := by
      intro N
      induction N with
      | zero => simp [H]
      | succ N' ih =>
        by_cases hN0 : N' = 0
        · subst hN0; simp [H]
        · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N' + 1), Finset.sum_Icc_succ_top (by omega),
            mul_add, ih]
          have hHN : H (N' + 1) = H N' + ((N' + 1 : ℕ) : ZMod p)⁻¹ := by
            dsimp only [H]; rw [Finset.sum_Icc_succ_top (by omega)]
          rw [hHN, Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]; ring
    rw [h2H (n + 1), Finset.sum_Icc_succ_top (by omega), zz0w hp3, zero_add,
      hH_succ, ← inv_pow, div_eq_mul_inv]
    ring
  -- Piece C: sum_{m=1}^n (-3)^m/m * L1c(n+1-m) = 2 * sum_{k=2}^{n+1} (-3)^k * H(k-1) / k
  have hPieceC : ∑ m ∈ Icc 1 n, (-3 : ZMod p) ^ m / (m : ZMod p) * L1c (n + 1 - m) =
      2 * ∑ k ∈ Icc 2 (n + 1), (-3 : ZMod p) ^ k * H (k - 1) / (k : ZMod p) := by
    dsimp only [L1c]
    have hL_exp : ∑ m ∈ Icc 1 n, (-3 : ZMod p) ^ m / (m : ZMod p) * (∑ r ∈ Icc 1 (n + 1 - m), (-3 : ZMod p) ^ r / (r : ZMod p)) =
        ∑ m ∈ Icc 1 n, ∑ r ∈ Icc 1 (n + 1 - m), ((-3 : ZMod p) ^ m / (m : ZMod p)) * ((-3 : ZMod p) ^ r / (r : ZMod p)) := by
      apply sum_congr rfl; intro m _; rw [mul_sum]
    rw [hL_exp, Finset.sum_sigma']
    have hR : 2 * ∑ k ∈ Icc 2 (n + 1), (-3 : ZMod p) ^ k * H (k - 1) / (k : ZMod p) =
        ∑ k ∈ Icc 2 (n + 1), ∑ m ∈ Icc 1 (k - 1), (-3 : ZMod p) ^ k / ((m : ZMod p) * ((k - m : ℕ) : ZMod p)) := by
      rw [mul_sum]
      apply sum_congr rfl; intro k hk
      rw [mem_Icc] at hk
      have hpart : ∀ m ∈ Icc 1 (k - 1),
          (-3 : ZMod p) ^ k / ((m : ZMod p) * ((k - m : ℕ) : ZMod p)) =
            ((-3 : ZMod p) ^ k / (k : ZMod p)) * ((m : ZMod p)⁻¹ + ((k - m : ℕ) : ZMod p)⁻¹) := by
        intro m hm; rw [mem_Icc] at hm
        have hm0 : (m : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        have hkm0 : ((k - m : ℕ) : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        have hk0 : (k : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
        have hadd : (m : ZMod p) + ((k - m : ℕ) : ZMod p) = (k : ZMod p) := by
          have h := congr_arg (Nat.cast (R := ZMod p)) (show m + (k - m) = k by omega)
          push_cast at h; exact h
        field_simp [hm0, hkm0, hk0]
        linear_combination (-3 : ZMod p) ^ k * hadd.symm
      rw [sum_congr rfl hpart, ← mul_sum, sum_add_distrib]
      have hsym : ∑ m ∈ Icc 1 (k - 1), ((k - m : ℕ) : ZMod p)⁻¹ = H (k - 1) := by
        dsimp only [H]
        refine sum_bij (fun m _ => k - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [mem_Icc] at hm ⊢; omega
        · intro u hu v hv huv; rw [mem_Icc] at hu hv; omega
        · intro b hb; rw [mem_Icc] at hb; exact ⟨k - b, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hsym]; dsimp only [H]; ring
    rw [hR, Finset.sum_sigma']
    refine sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      rw [mem_sigma, mem_Icc, mem_Icc] at hp ⊢
      dsimp only
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro p1 _ p2 _ h
      cases p1 with | mk m1 r1 =>
      cases p2 with | mk m2 r2 =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      have hm : m1 = m2 := h.2
      have hr : r1 = r2 := by omega
      subst hm; subst hr; rfl
    · intro q hq
      rw [mem_sigma, mem_Icc, mem_Icc] at hq
      have hq1 : 1 ≤ q.2 ∧ q.2 ≤ n := ⟨hq.2.1, by omega⟩
      have hq2 : 1 ≤ q.1 - q.2 ∧ q.1 - q.2 ≤ n + 1 - q.2 := ⟨by omega, by omega⟩
      exact ⟨⟨q.2, q.1 - q.2⟩, mem_sigma.mpr ⟨mem_Icc.mpr hq1, mem_Icc.mpr hq2⟩,
        by ext <;> simp [Nat.add_sub_of_le (by omega : q.2 ≤ q.1)]⟩
    · intro p hp
      rw [mem_sigma, mem_Icc, mem_Icc] at hp
      rw [Nat.add_sub_cancel_left, pow_add]; ring
  rw [hPieceA, hPieceC, hL1c_succ]
  -- Split k = n + 1 off from hPieceC!
  have hn1 : 2 ≤ n + 1 := by omega
  rw [Finset.sum_Icc_succ_top hn1, Nat.add_sub_cancel]
  -- Now relate 2 * sum_{k=2}^n (-3)^k * H(k-1) / k - (H n)^2 to -2 * sum C(2k,k) / k^2!
  have hEuler : 2 * (∑ k ∈ Icc 2 n, (-3 : ZMod p) ^ k * H (k - 1) / (k : ZMod p)) - (H n) ^ 2 =
      -2 * ∑ k ∈ Icc 1 n, ((2 * k).choose k : ZMod p) / ((k : ZMod p) ^ 2) := by
    have hid := congr_arg (reduceRat p) (sum_choose_div_k_sq_eq_double_Q n (-4))
    rw [zz0a _ _ (fun k hk => by
          rw [mem_Icc] at hk
          have : (k : ℚ) ^ 2 = ((k * k : ℕ) : ℚ) := by push_cast; ring
          rw [this]
          exact zz06 (pInt_mul (zz00 p _) (pInt_pow (zz02 p) k))
            (fun h => by
              rcases (Fact.out : p.Prime).dvd_mul.mp h with h1 | h1 <;>
              · have := Nat.le_of_dvd (by omega) h1; omega)),
        zz0a _ _ (fun j hj => pInt_mul (zz06 (pInt_one p) (by
          rw [mem_Icc] at hj; intro h; have := Nat.le_of_dvd (by omega) h; omega))
          (pInt_sum _ _ (fun r hr => zz06
            (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) r) (pInt_one p))
            (by rw [mem_Icc] at hj hr; intro h; have := Nat.le_of_dvd (by omega) h; omega))))] at hid
    have hL_eq : ∑ k ∈ Icc 1 n, reduceRat p ((n.choose k : ℚ) * (-4 : ℚ) ^ k / (k : ℚ) ^ 2) =
        ∑ k ∈ Icc 1 n, ((2 * k).choose k : ZMod p) / ((k : ZMod p) ^ 2) := by
      apply sum_congr rfl; intro k hk
      rw [mem_Icc] at hk
      have hkk : (k : ℚ) ^ 2 = ((k * k : ℕ) : ℚ) := by push_cast; ring
      have hnd : ¬ (p ∣ k * k) := fun h => by
        rcases (Fact.out : p.Prime).dvd_mul.mp h with h1 | h1 <;>
        · have := Nat.le_of_dvd (by omega) h1; omega
      rw [hkk, zz05 (pInt_mul (zz00 p _) (pInt_pow (zz02 p) k)) hnd,
        zz04 (zz00 p _) (pInt_pow (zz02 p) k),
        zz03, zz07 (zz02 p), zz0j,
        mul_comm (n.choose k : ZMod p), ← zz0f (by omega) k hk.2]
      push_cast; rw [sq]
    have hR_eq : ∑ j ∈ Icc 1 n, reduceRat p ((1 / (j : ℚ)) * ∑ r ∈ Icc 1 j, ((1 + (-4 : ℚ)) ^ r - 1) / (r : ℚ)) =
        ∑ j ∈ Icc 1 n, (j : ZMod p)⁻¹ * ∑ r ∈ Icc 1 j, ((-3 : ZMod p) ^ r - 1) / (r : ZMod p) := by
      apply sum_congr rfl; intro j hj
      rw [mem_Icc] at hj
      have hj_nd : ¬ (p ∣ j) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
      have hinner_int : pInt p (∑ r ∈ Icc 1 j, ((1 + (-4 : ℚ)) ^ r - 1) / (r : ℚ)) :=
        pInt_sum _ _ (fun r hr => zz06
          (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) r) (pInt_one p))
          (by rw [mem_Icc] at hr; intro h; have := Nat.le_of_dvd (by omega) h; omega))
      rw [zz04 (zz06 (pInt_one p) hj_nd) hinner_int,
        zz05 (pInt_one p) hj_nd, zz0e, one_div,
        zz0a _ _ (fun r hr => zz06
          (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) r) (pInt_one p))
          (by rw [mem_Icc] at hr; intro h; have := Nat.le_of_dvd (by omega) h; omega))]
      congr 1; apply sum_congr rfl; intro r hr
      rw [mem_Icc] at hr
      have hr_nd : ¬ (p ∣ r) := by intro h; have := Nat.le_of_dvd (by omega) h; omega
      rw [zz05 (pInt_sub (pInt_pow (pInt_add (pInt_one p) (zz02 p)) r) (pInt_one p)) hr_nd,
        zz0v (pInt_pow (pInt_add (pInt_one p) (zz02 p)) r) (pInt_one p),
        zz07 (pInt_add (pInt_one p) (zz02 p)),
        zz0h (pInt_one p) (zz02 p), zz0e, zz0j]
      rw [show (1 : ZMod p) + -4 = -3 by ring]
    rw [hL_eq, hR_eq] at hid
    -- Swap sums in hid: sum_{1 <= r <= j <= n} ((-3)^r - 1)/(r*j) = sum_{r=1}^n ((-3)^r - 1)/r * (H n - H(r-1))
    have hswap : ∑ j ∈ Icc 1 n, (j : ZMod p)⁻¹ * ∑ r ∈ Icc 1 j, ((-3 : ZMod p) ^ r - 1) / (r : ZMod p) =
        ∑ r ∈ Icc 1 n, (((-3 : ZMod p) ^ r - 1) / (r : ZMod p)) * (H n - H (r - 1)) := by
      have h1 : ∀ r ∈ Icc 1 n, H n - H (r - 1) = ∑ j ∈ Icc r n, (j : ZMod p)⁻¹ := by
        intro r hr; rw [mem_Icc] at hr; dsimp only [H]
        have hU : Icc 1 n = Icc 1 (r - 1) ∪ Icc r n := by ext j; simp only [mem_Icc, mem_union]; omega
        have hdisj : Disjoint (Icc 1 (r - 1)) (Icc r n) := by
          rw [disjoint_left]; intro j h1 h2; rw [mem_Icc] at h1 h2; omega
        rw [hU, sum_union hdisj]; ring
      have hL_exp : ∑ j ∈ Icc 1 n, (j : ZMod p)⁻¹ * ∑ r ∈ Icc 1 j, ((-3 : ZMod p) ^ r - 1) / (r : ZMod p) =
          ∑ j ∈ Icc 1 n, ∑ r ∈ Icc 1 j, (j : ZMod p)⁻¹ * (((-3 : ZMod p) ^ r - 1) / (r : ZMod p)) := by
        apply sum_congr rfl; intro j _; rw [mul_sum]
      have hR_exp : ∑ r ∈ Icc 1 n, (((-3 : ZMod p) ^ r - 1) / (r : ZMod p)) * (H n - H (r - 1)) =
          ∑ r ∈ Icc 1 n, ∑ j ∈ Icc r n, (((-3 : ZMod p) ^ r - 1) / (r : ZMod p)) * (j : ZMod p)⁻¹ := by
        apply sum_congr rfl; intro r hr; rw [h1 r hr, mul_sum]
      rw [hL_exp, hR_exp, Finset.sum_sigma', Finset.sum_sigma']
      refine sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp; rw [mem_sigma, mem_Icc, mem_Icc] at hp ⊢
        exact ⟨⟨hp.2.1, hp.2.2.trans hp.1.2⟩, ⟨hp.2.2, hp.1.2⟩⟩
      · intro p1 _ p2 _ h; cases p1; cases p2; simp_all
      · intro q hq; rw [mem_sigma, mem_Icc, mem_Icc] at hq
        exact ⟨⟨q.2, q.1⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hq.1.1.trans hq.2.1, hq.2.2⟩, mem_Icc.mpr ⟨hq.1.1, hq.2.1⟩⟩, rfl⟩
      · intro _ _; ring
    rw [hswap] at hid
    have hexp : ∑ r ∈ Icc 1 n, (((-3 : ZMod p) ^ r - 1) / (r : ZMod p)) * (H n - H (r - 1)) =
        (L1c n - H n) * H n - (∑ r ∈ Icc 1 n, (-3 : ZMod p) ^ r * H (r - 1) / (r : ZMod p)) +
          (∑ r ∈ Icc 1 n, H (r - 1) / (r : ZMod p)) := by
      have ht : ∀ r ∈ Icc 1 n,
          (((-3 : ZMod p) ^ r - 1) / (r : ZMod p)) * (H n - H (r - 1)) =
            ((-3 : ZMod p) ^ r / (r : ZMod p) - (r : ZMod p)⁻¹) * H n -
            (-3 : ZMod p) ^ r * H (r - 1) / (r : ZMod p) + H (r - 1) / (r : ZMod p) := by
        intro r _; ring
      rw [sum_congr rfl ht, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_sub_distrib]
    rw [hexp, hL1c_eq_Hn, sub_self, zero_mul, zero_sub] at hid
    have hsum_drop1 : ∑ r ∈ Icc 1 n, (-3 : ZMod p) ^ r * H (r - 1) / (r : ZMod p) =
        ∑ k ∈ Icc 2 n, (-3 : ZMod p) ^ k * H (k - 1) / (k : ZMod p) := by
      have hU : Icc 1 n = insert 1 (Icc 2 n) := by ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hU, sum_insert (by simp)]
      have hH0 : H 0 = 0 := by simp [H]
      rw [show 1 - 1 = 0 by omega, hH0, mul_zero, zero_div, zero_add]
    have h2H : 2 * ∑ r ∈ Icc 1 n, H (r - 1) / (r : ZMod p) = (H n) ^ 2 := by
      have hstep : ∀ N, 2 * ∑ r ∈ Icc 1 N, H (r - 1) / (r : ZMod p) =
          (H N) ^ 2 - ∑ r ∈ Icc 1 N, ((r : ZMod p) ^ 2)⁻¹ := by
        intro N
        induction N with
        | zero => simp [H]
        | succ N' ih =>
          rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), mul_add, ih]
          have hHN : H (N' + 1) = H N' + ((N' + 1 : ℕ) : ZMod p)⁻¹ := by
            dsimp only [H]; rw [Finset.sum_Icc_succ_top (by omega)]
          rw [hHN, Nat.add_sub_cancel, div_eq_mul_inv, ← inv_pow]; ring
      rw [hstep n, zz0w hp3, sub_zero]
    rw [hsum_drop1] at hid
    linear_combination 2 * hid + h2H
  -- Final assembly!
  have hc3_ne : (-3 : ZMod p) ^ (n + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr h3ne)
  have hclean : -(H n) / ((n + 1 : ℕ) : ZMod p) +
      (2 * ((∑ k ∈ Icc 2 n, (-3 : ZMod p) ^ k * H (k - 1) / (k : ZMod p)) +
            (-3 : ZMod p) ^ (n + 1) * H n / ((n + 1 : ℕ) : ZMod p)) -
        (H n + (-3 : ZMod p) ^ (n + 1) / ((n + 1 : ℕ) : ZMod p)) * H n) /
        (-3 : ZMod p) ^ (n + 1) =
      (2 * (∑ k ∈ Icc 2 n, (-3 : ZMod p) ^ k * H (k - 1) / (k : ZMod p)) - (H n) ^ 2) /
        (-3 : ZMod p) ^ (n + 1) := by
    have hn1_ne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := zz01 (by omega) (by omega)
    field_simp [hc3_ne, hn1_ne]; ring
  rw [hclean, hEuler, sum_choose_div_k_sq_eq_H2_third hp3, bernoulli_eval_one_third_eq hp3]
  rw [pow_succ, neg_three_pow_half hp3]
  split_ifs with h1
  · field_simp [h3ne]
  · field_simp [h3ne]

end OMA.S_mo_312795.Proof

theorem OMA.solution : type_of% @OMA.S_mo_312795.main := by
  refine ⟨?_, ?_⟩
  · intro p _ h3
    exact OMA.S_mo_312795.Proof.part1 h3
  · intro p _ hp3
    exact OMA.S_mo_312795.Proof.part2 hp3

